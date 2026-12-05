module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17166.MetricRecovery
public import Papers.arxiv_2601_17166.DiffusionCalculus
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.MeasureTheory.Measure.Glue

/-!
# Recovering the Levi–Civita Connection and Reference Measure from Diffusion

Formalization of Sections 4.3 (`thm:recover-connection`, `subsec:recover-connection`) and 4.4
(`thm:recover-measure`, `subsec:recover-measure`) of Amandip Sangha, *Recovering Riemannian
Geometry from Diffusion* (`arXiv:2601.17166v1`):

1. **Levi–Civita connection (`thm:recover-connection`)**: existence and uniqueness of
   `recoveredConnection`, the coordinate Koszul formulas for Christoffel symbols
   (`\eqref{eq:Koszul-Christoffel-4p5}`, `\eqref{eq:Christoffel}`), and the intrinsic Koszul
   identity via `Γ` (`\eqref{eq:Koszul-Gamma-4p5}`, `\eqref{eq:Koszul-Gamma}`).
2. **Reference measure & drift (`thm:recover-measure`)**: pointwise algebra and product rule for
   `P.generator` on all of `C^∞(M)`, the derivation `generatorLaplaceDiff` (`B := L - Δ_g`) and
   unique smooth drift vector field `driftVectorField` (`Z`), existence and smoothness of the
   positive density `recoveredMeasureDensity` (`ρ`) with `μ = ρ · dvol_g`, `L = weightedLaplacian
   (-log ∘ ρ)`, `Z = ∇ log ρ`, and uniqueness up to positive constants on connected components.

## Formalization notes

* Section 4.3 (`\eqref{eq:Koszul-Gamma-4p5}` lines 899–901, `\eqref{eq:Koszul-Gamma}` lines
  1145–1154): for smooth functions `f, g, h` (written `f, p, q` in `intrinsic_koszul_gamma`), the
  source writes `⟨∇_{∇f} ∇g, ∇h⟩_g = (1/2) (Γ(f, Γ(g, h)) + Γ(g, Γ(f, h)) - Γ(h, Γ(f, g)))`,
  which omits the nonvanishing Lie-bracket terms `[∇f, ∇g]`, `[∇f, ∇h]`, `[∇g, ∇h]` in the
  Koszul formula. Expanding `Γ(a, Γ(b, c)) = Hess b(∇a, ∇c) + Hess c(∇a, ∇b)` and using
  symmetry of the Hessian shows that the source right-hand side equals `⟨∇_{∇f} ∇h, ∇g⟩_g`, while
  the true identity is
  `⟨∇_{∇f} ∇g, ∇h⟩_g = (1/2) (Γ(f, Γ(g, h)) + Γ(h, Γ(f, g)) - Γ(g, Γ(f, h)))`.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Recovering the Levi–Civita connection (Section 4.3, `thm:recover-connection`) -/

section ConnectionRecovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- **Theorem 4.4:** the Levi–Civita connection on `TM`
associated with the recovered Riemannian metric `recoveredMetric C hpos`. -/
def recoveredConnection (hpos : HasPosDefCometric C) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection I M

/-- Unfolding lemma for `recoveredConnection`. -/
theorem recoveredConnection_def (hpos : HasPosDefCometric C) :
    recoveredConnection C hpos =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      CovariantDerivative.leviCivitaConnection I M := by rfl

/-- `recoveredConnection C hpos` is a Levi–Civita connection for `recoveredMetric C hpos`. -/
theorem recoveredConnection_isLeviCivita (hpos : HasPosDefCometric C) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    (recoveredConnection C hpos).IsLeviCivitaConnection := by
  intro _; rw [recoveredConnection_def]
  exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I

/-- `recoveredConnection C hpos` is metric-compatible with `recoveredMetric C hpos`. -/
theorem recoveredConnection_isMetricCompatible (hpos : HasPosDefCometric C) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    (recoveredConnection C hpos).IsMetricCompatible (M := M) (V := TangentSpace I) := by
  intro _; exact (recoveredConnection_isLeviCivita C hpos).isMetricCompatible

/-- `recoveredConnection C hpos` is torsion-free. -/
theorem recoveredConnection_torsion (hpos : HasPosDefCometric C) :
    (recoveredConnection C hpos).torsion = 0 := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  exact (recoveredConnection_isLeviCivita C hpos).torsion

/-- `recoveredConnection C hpos` is a `C^∞` covariant derivative. -/
theorem contMDiffCovariantDerivative_recoveredConnection (hpos : HasPosDefCometric C) :
    CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  rw [recoveredConnection_def]; infer_instance

/-- Any two Levi–Civita connections for `recoveredMetric C hpos` have zero difference form. -/
theorem recoveredConnection_difference_eq_zero (hpos : HasPosDefCometric C)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov' : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      cov'.IsLeviCivitaConnection) :
    cov'.difference (recoveredConnection C hpos) = 0 := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  exact hcov'.difference_eq_zero (recoveredConnection_isLeviCivita C hpos)

/-- **Uniqueness of the recovered Levi–Civita connection (Theorem 4.4):** any Levi–Civita
connection `cov'` for `recoveredMetric C hpos` agrees with `recoveredConnection C hpos` on
differentiable vector fields. -/
theorem recoveredConnection_unique (hpos : HasPosDefCometric C)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov' : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      cov'.IsLeviCivitaConnection)
    {x : M} {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace I x) :
    cov' Y x X₀ = recoveredConnection C hpos Y x X₀ := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  exact hcov'.uniqueness I (recoveredConnection_isLeviCivita C hpos) hY X₀

/-- **Coordinate Koszul Christoffel formula (`\eqref{eq:Koszul-Christoffel-4p5}`,
`\eqref{eq:Christoffel}`):** in `chartLocalFrame α` on `(chartAt H α).source`, the Christoffel
symbols of `recoveredConnection C hpos` are determined by `(localCometricMatrix C α)⁻¹` and
`localCometricMatrix C α`. -/
theorem christoffelSymbol_recoveredConnection_eq_mvfderiv (hpos : HasPosDefCometric C)
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) (i j k : Fin (Module.finrank ℝ E)) :
    TauCeti.Manifold.christoffelSymbol I (Module.finBasis ℝ E)
        (trivializationAt E (TangentSpace I) α) (recoveredConnection C hpos).toFun i j k x =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E), localCometricMatrix C α x k l *
        (mvfderiv I (fun y ↦ (localCometricMatrix C α y)⁻¹ j l) x
            (Riemannian.Tensor.chartLocalFrame (I := I) α i x) +
          mvfderiv I (fun y ↦ (localCometricMatrix C α y)⁻¹ i l) x
            (Riemannian.Tensor.chartLocalFrame (I := I) α j x) -
          mvfderiv I (fun y ↦ (localCometricMatrix C α y)⁻¹ i j) x
            (Riemannian.Tensor.chartLocalFrame (I := I) α l x)) := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) α
  let F := Riemannian.Tensor.chartLocalFrame (I := I) α
  have hx_triv : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  have hx_ext : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hF_md (m : Fin (Module.finrank ℝ E)) : MDiffAt (fun y ↦ TotalSpace.mk' E y (F m y)) x :=
    ((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := 1) α m).contMDiffAt
      (e.open_baseSet.mem_nhds hx_triv)).mdifferentiableAt one_ne_zero
  have hbr (a c : Fin (Module.finrank ℝ E)) : VectorField.mlieBracket I (F a) (F c) x = 0 := by
    dsimp only [F]; rw [Riemannian.Tensor.chartLocalFrame_def]
    exact TauCeti.Manifold.mlieBracket_localFrame_trivializationAt b α hx_ext a c
  have hgram_eq (a c : Fin (Module.finrank ℝ E)) :
      (fun y ↦ inner ℝ (F a y) (F c y)) =ᶠ[𝓝 x] fun y ↦ (localCometricMatrix C α y)⁻¹ a c := by
    filter_upwards [(chartAt H α).open_source.mem_nhds hx] with y hy
    rw [← Riemannian.Tensor.chartGramMatrix_apply (I := I) α,
      chartGramMatrix_recoveredMetric C hpos α hy]
  have hkoszul (l : Fin (Module.finrank ℝ E)) :
      2 * inner ℝ ((recoveredConnection C hpos).toFun (F j) x (F i x)) (F l x) =
        mvfderiv I (fun y ↦ (localCometricMatrix C α y)⁻¹ j l) x (F i x) +
          mvfderiv I (fun y ↦ (localCometricMatrix C α y)⁻¹ i l) x (F j x) -
          mvfderiv I (fun y ↦ (localCometricMatrix C α y)⁻¹ i j) x (F l x) := by
    have h2 := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul (I := I) (M := M)
      (hF_md i) (hF_md j) (hF_md l)
    rw [← recoveredConnection_def C hpos] at h2
    have hsymm : (fun y ↦ (localCometricMatrix C α y)⁻¹ l i) =
        fun y ↦ (localCometricMatrix C α y)⁻¹ i l := funext fun y ↦ by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun (localCometricMatrix_symm C α y).inv i) l
    rw [h2, TauCeti.Manifold.koszul_apply, hbr i j, hbr i l, hbr j l,
      inner_zero_left, inner_zero_left, inner_zero_left,
      (hgram_eq j l).mvfderiv_eq, (hgram_eq l i).mvfderiv_eq, (hgram_eq i j).mvfderiv_eq,
      hsymm]
    simp only [add_zero, sub_zero]
  have hinner_exp (l : Fin (Module.finrank ℝ E)) :
      inner ℝ ((recoveredConnection C hpos).toFun (F j) x (F i x)) (F l x) =
        ∑ m, TauCeti.Manifold.christoffelSymbol I b e (recoveredConnection C hpos).toFun i j m x *
          Riemannian.Tensor.chartGramMatrix (I := I) α x m l := by
    have hexp := TauCeti.Manifold.covariantDerivative_localFrame_eq_sum_christoffelSymbol b
      (e := e) (x := x) (cov := (recoveredConnection C hpos).toFun) i j
    dsimp only [e, b] at hexp; simp only [← Riemannian.Tensor.chartLocalFrame_def] at hexp
    rw [hexp, sum_inner]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [real_inner_smul_left, Riemannian.Tensor.chartGramMatrix_apply]
  have hinv_sum :
      ∑ l, localCometricMatrix C α x k l *
          inner ℝ ((recoveredConnection C hpos).toFun (F j) x (F i x)) (F l x) =
        TauCeti.Manifold.christoffelSymbol I b e (recoveredConnection C hpos).toFun i j k x := by
    simp_rw [hinner_exp, Finset.mul_sum]; rw [Finset.sum_comm]
    have hrow (m) : ∑ l, localCometricMatrix C α x k l *
          (TauCeti.Manifold.christoffelSymbol I b e (recoveredConnection C hpos).toFun i j m x *
            Riemannian.Tensor.chartGramMatrix (I := I) α x m l) =
        TauCeti.Manifold.christoffelSymbol I b e (recoveredConnection C hpos).toFun i j m x *
          ((Riemannian.Tensor.chartInvGramMatrix (I := I) α x *
            Riemannian.Tensor.chartGramMatrix (I := I) α x) k m) := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← chartInvGramMatrix_recoveredMetric C hpos α hx,
        Riemannian.Tensor.chartGramMatrix_apply, real_inner_comm,
        ← Riemannian.Tensor.chartGramMatrix_apply]; ring
    simp_rw [hrow, Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix (I := I) α hx,
      Matrix.one_apply]; simp
  rw [← hinv_sum]
  have hmul : ∑ l, localCometricMatrix C α x k l *
        (2 * inner ℝ ((recoveredConnection C hpos).toFun (F j) x (F i x)) (F l x)) =
      2 * ∑ l, localCometricMatrix C α x k l *
        inner ℝ ((recoveredConnection C hpos).toFun (F j) x (F i x)) (F l x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hkoszul] at hmul; linarith

/-- **Coordinate Koszul Christoffel formula in model-space partial derivatives:** on
`(chartAt H α).source`, the Christoffel symbols of `recoveredConnection C hpos` equal
`(1 / 2) ∑ l, G^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})` written with `fderiv ℝ` of
`(localCometricMatrix C α)⁻¹ ∘ (extChartAt I α).symm`. -/
theorem christoffelSymbol_recoveredConnection_eq_fderiv (hpos : HasPosDefCometric C)
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) (i j k : Fin (Module.finrank ℝ E)) :
    TauCeti.Manifold.christoffelSymbol I (Module.finBasis ℝ E)
        (trivializationAt E (TangentSpace I) α) (recoveredConnection C hpos).toFun i j k x =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E), localCometricMatrix C α x k l *
        (fderiv ℝ ((fun y ↦ (localCometricMatrix C α y)⁻¹ j l) ∘ (extChartAt I α).symm)
            (extChartAt I α x) (Module.finBasis ℝ E i) +
          fderiv ℝ ((fun y ↦ (localCometricMatrix C α y)⁻¹ i l) ∘ (extChartAt I α).symm)
            (extChartAt I α x) (Module.finBasis ℝ E j) -
          fderiv ℝ ((fun y ↦ (localCometricMatrix C α y)⁻¹ i j) ∘ (extChartAt I α).symm)
            (extChartAt I α x) (Module.finBasis ℝ E l)) := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  rw [christoffelSymbol_recoveredConnection_eq_mvfderiv C hpos α hx i j k]
  have hmd (a c : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ (localCometricMatrix C α y)⁻¹ a c) x :=
    (((by simpa only [TangentBundle.trivializationAt_baseSet] using
      Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) (n := ∞) α a c :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ Riemannian.Tensor.chartGramMatrix (I := I) α y a c)
        (chartAt H α).source).contMDiffAt
      ((chartAt H α).open_source.mem_nhds hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((chartAt H α).open_source.mem_nhds hx) fun y hy ↦
        congrFun (congrFun (chartGramMatrix_recoveredMetric C hpos α hy).symm a) c)
      ).mdifferentiableAt (by simp)
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Riemannian.Tensor.mvfderiv_chartLocalFrame α hx (hmd j l) i,
    Riemannian.Tensor.mvfderiv_chartLocalFrame α hx (hmd i l) j,
    Riemannian.Tensor.mvfderiv_chartLocalFrame α hx (hmd i j) l]

/-- **Intrinsic Koszul identity via `Γ` (`\eqref{eq:Koszul-Gamma-4p5}`,
`\eqref{eq:Koszul-Gamma}`, repaired signs):** for all `f, p, q ∈ C^∞(M)` and `x : M`,
`⟨∇_{∇f} ∇p, ∇q⟩_g = (1/2) (Γ(f, Γ(p, q)) + Γ(q, Γ(f, p)) - Γ(p, Γ(f, q)))`.
See `Formalization notes` in the module header regarding the variable ordering in the source. -/
theorem intrinsic_koszul_gamma (hpos : HasPosDefCometric C)
    {f p q : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ) ∞ q) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    inner ℝ ((recoveredConnection C hpos) (TauCeti.Manifold.mgradient I p) x
        (TauCeti.Manifold.mgradient I f x)) (TauCeti.Manifold.mgradient I q x) =
      (1 / 2 : ℝ) * (C.gamma f (C.gamma p q) x + C.gamma q (C.gamma f p) x -
        C.gamma p (C.gamma f q) x) := by
  intro _
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hmc := recoveredConnection_isMetricCompatible C hpos
  rw [recoveredConnection_def C hpos] at hmc ⊢; dsimp only at hmc ⊢
  let grad := TauCeti.Manifold.mgradient I (M := M)
  have hmd {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) : MDiffAt (T% (grad a)) x :=
    (TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using ha) x).mdifferentiableAt
      (by simp)
  have hpair (a b c : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
      (hc : ContMDiff I 𝓘(ℝ) ∞ c) :
      C.gamma a (C.gamma b c) x = TauCeti.Manifold.hessian I b x (grad a x) (grad c x) +
        TauCeti.Manifold.hessian I c x (grad a x) (grad b x) := by
    rw [gamma_eq_inner_mgradient_recoveredMetric C hpos ha (C.gamma_smooth hb hc) x,
      TauCeti.Manifold.inner_mgradient_right]
    have hfun : C.gamma b c = fun y ↦ inner ℝ (grad b y) (grad c y) :=
      funext (gamma_eq_inner_mgradient_recoveredMetric C hpos hb hc)
    rw [hfun, hmc.mvfderiv_inner_eq (grad a) (hmd hb) (hmd hc),
      TauCeti.Manifold.hessian_def, TauCeti.Manifold.hessian_def, real_inner_comm (grad b x)]
  have hs {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (u v : TangentSpace I x) :
      TauCeti.Manifold.hessian I a x u v = TauCeti.Manifold.hessian I a x v u :=
    TauCeti.Manifold.hessian_symm (I := I) x (ha.of_le (by simp)).contMDiffAt u v
  rw [hpair f p q hf hp hq, hpair q f p hq hf hp, hpair p f q hp hf hq,
    hs hf (grad q x) (grad p x), hs hp (grad q x) (grad f x), hs hq (grad p x) (grad f x),
    ← TauCeti.Manifold.hessian_def]
  ring

end ConnectionRecovery

/-! ### 2. Pointwise algebra and Leibniz rule for `P.generator` on `C^∞(M)` -/

section L2GeneratorLin

private lemma l2Generator_add {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hu : inL2GeneratorDomain T u) (hv : inL2GeneratorDomain T v) :
    l2Generator T (u + v) = l2Generator T u + l2Generator T v := by
  refine l2Generator_eq_of_tendsto ?_
  rw [show (fun t : ℝ ↦ t⁻¹ • (T t (u + v) - (u + v))) =
      fun t : ℝ ↦ t⁻¹ • (T t u - u) + t⁻¹ • (T t v - v) from
    (funext fun t ↦ by rw [map_add, add_sub_add_comm, smul_add])]
  exact (tendsto_l2Generator hu).add (tendsto_l2Generator hv)

private lemma l2Generator_smul {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (c : ℝ) {u : Lp ℝ 2 μ}
    (hu : inL2GeneratorDomain T u) :
    l2Generator T (c • u) = c • l2Generator T u := by
  refine l2Generator_eq_of_tendsto ?_
  rw [show (fun t : ℝ ↦ t⁻¹ • (T t (c • u) - c • u)) =
      fun t : ℝ ↦ c • (t⁻¹ • (T t u - u)) from
    (funext fun t ↦ by rw [map_smul, ← smul_sub, smul_comm])]
  exact tendsto_const_nhds.smul (tendsto_l2Generator hu)

end L2GeneratorLin

section GeneratorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ}

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] in
private lemma generator_add_core {f h : M → ℝ} (hf : f ∈ P.core) (hh : h ∈ P.core) :
    P.generator (f + h) = P.generator f + P.generator h := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  have htoLp : (P.core_memLp (P.core_add hf hh)).toLp (f + h) =
      (P.core_memLp hf).toLp f + (P.core_memLp hh).toLp h := by
    ext1; filter_upwards [(P.core_memLp (P.core_add hf hh)).coeFn_toLp,
      Lp.coeFn_add ((P.core_memLp hf).toLp f) ((P.core_memLp hh).toLp h),
      (P.core_memLp hf).coeFn_toLp, (P.core_memLp hh).coeFn_toLp] with x a b c d
    simp only [a, b, Pi.add_apply, c, d]
  refine ((P.generator_smooth (P.core_smooth (P.core_add hf hh))).continuous.ae_eq_iff_eq μ
    ((P.generator_smooth (P.core_smooth hf)).continuous.add
      (P.generator_smooth (P.core_smooth hh)).continuous)).1 ?_
  have h1 := (P.core_l2Generator_ae (P.core_add hf hh)).symm
  rw [htoLp, l2Generator_add (P.core_inDomain hf) (P.core_inDomain hh)] at h1
  filter_upwards [h1, P.core_l2Generator_ae hf, P.core_l2Generator_ae hh,
    Lp.coeFn_add (l2Generator P.l2Semigroup ((P.core_memLp hf).toLp f))
      (l2Generator P.l2Semigroup ((P.core_memLp hh).toLp h))] with x a b c d
  rw [a, d, Pi.add_apply, b, c, Pi.add_apply]

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] in
private lemma generator_smul_core (c : ℝ) {f : M → ℝ} (hf : f ∈ P.core) :
    P.generator (c • f) = c • P.generator f := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  have htoLp : (P.core_memLp (P.core_smul c hf)).toLp (c • f) = c • (P.core_memLp hf).toLp f := by
    ext1; filter_upwards [(P.core_memLp (P.core_smul c hf)).coeFn_toLp,
      Lp.coeFn_smul c ((P.core_memLp hf).toLp f), (P.core_memLp hf).coeFn_toLp] with x a b d
    simp only [a, b, Pi.smul_apply, d]
  have hc : Continuous (c • P.generator f) :=
    continuous_const.smul (P.generator_smooth (P.core_smooth hf)).continuous
  refine ((P.generator_smooth (P.core_smooth (P.core_smul c hf))).continuous.ae_eq_iff_eq μ hc).1 ?_
  have h1 := (P.core_l2Generator_ae (P.core_smul c hf)).symm
  rw [htoLp, l2Generator_smul c (P.core_inDomain hf)] at h1
  filter_upwards [h1, P.core_l2Generator_ae hf,
    Lp.coeFn_smul c (l2Generator P.l2Semigroup ((P.core_memLp hf).toLp f))] with x a b d
  rw [a, d, Pi.smul_apply, b, Pi.smul_apply]

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
private lemma exists_cutoff_eq_one_nhds (x : M) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 x] (1 : M → ℝ) := by
  obtain ⟨χ, hχ_sm, hχ_cpct, _, V, hV_open, hxV, hχ_one⟩ :=
    exists_contMDiff_hasCompactSupport_eq_one_nhds I (isCompact_singleton (x := x))
  exact ⟨χ, hχ_sm, hχ_cpct,
    Filter.eventually_of_mem (hV_open.mem_nhds (hxV (mem_singleton x))) hχ_one⟩

/-- `P.generator` vanishes on constant functions everywhere on `M`. -/
theorem FirstOrderDiffusionCalculus.generator_const (C : FirstOrderDiffusionCalculus P) (c : ℝ) :
    P.generator (fun _ : M ↦ c) = 0 := by
  ext x; obtain ⟨χ, hχ_sm, hχ_cpct, hχ_one⟩ := exists_cutoff_eq_one_nhds (I := I) x
  have hχ_core : χ ∈ P.core := P.cc_mem_core hχ_sm hχ_cpct
  have hχ1 : χ =ᶠ[𝓝 x] fun _ : M ↦ (1 : ℝ) := hχ_one
  have hcχ_eq : c • χ =ᶠ[𝓝 x] fun _ : M ↦ c := by filter_upwards [hχ1] with y hy; simp [hy]
  have hχ2 : χ * χ =ᶠ[𝓝 x] fun _ : M ↦ (1 : ℝ) := by filter_upwards [hχ1] with y hy; simp [hy]
  have h1_loc : P.generator χ x = P.generator (fun _ : M ↦ (1 : ℝ)) x :=
    P.generator_local hχ_sm contMDiff_const hχ1
  have hform := C.gamma_eq_generator_formula hχ_core hχ_core x
  have hγ : C.gamma χ χ x = 0 := by
    rw [C.gamma_jet_mvfderiv hχ_sm contMDiff_const hχ_sm contMDiff_const
      hχ1.mvfderiv_eq hχ1.mvfderiv_eq, C.gamma_const_left (1 : ℝ) contMDiff_const, Pi.zero_apply]
  rw [hγ, P.generator_local (hχ_sm.mul hχ_sm) (contMDiff_const (c := (1 : ℝ))) hχ2,
    h1_loc, hχ1.self_of_nhds] at hform
  have hcχ_sm : ContMDiff I 𝓘(ℝ) ∞ (c • χ) :=
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hχ_sm
  rw [P.generator_local contMDiff_const hcχ_sm hcχ_eq.symm, generator_smul_core c hχ_core,
    Pi.smul_apply, smul_eq_mul, h1_loc, show P.generator (fun _ : M ↦ (1 : ℝ)) x = 0 by linarith,
    mul_zero, Pi.zero_apply]

/-- Pointwise additivity of `P.generator` on all of `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.generator_add (_C : FirstOrderDiffusionCalculus P)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    P.generator (f + h) = P.generator f + P.generator h := by
  ext x; obtain ⟨χ, hχ_sm, hχ_cpct, hχ_one⟩ := exists_cutoff_eq_one_nhds (I := I) x
  have hf_eq : χ * f =ᶠ[𝓝 x] f := by filter_upwards [hχ_one] with y hy; simp [hy]
  have hh_eq : χ * h =ᶠ[𝓝 x] h := by filter_upwards [hχ_one] with y hy; simp [hy]
  rw [P.generator_local (hf.add hh) ((hχ_sm.mul hf).add (hχ_sm.mul hh)) (hf_eq.add hh_eq).symm,
    generator_add_core (P.cc_mem_core (hχ_sm.mul hf) hχ_cpct.mul_right)
      (P.cc_mem_core (hχ_sm.mul hh) hχ_cpct.mul_right), Pi.add_apply, Pi.add_apply,
    P.generator_local (hχ_sm.mul hf) hf hf_eq, P.generator_local (hχ_sm.mul hh) hh hh_eq]

/-- Pointwise real scalar homogeneity of `P.generator` on all of `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.generator_smul (_C : FirstOrderDiffusionCalculus P)
    (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    P.generator (c • f) = c • P.generator f := by
  ext x; obtain ⟨χ, hχ_sm, hχ_cpct, hχ_one⟩ := exists_cutoff_eq_one_nhds (I := I) x
  have hf_eq : χ * f =ᶠ[𝓝 x] f := by filter_upwards [hχ_one] with y hy; simp [hy]
  have hcf_sm : ContMDiff I 𝓘(ℝ) ∞ (c • f) :=
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hf
  have hcχf_sm : ContMDiff I 𝓘(ℝ) ∞ (c • (χ * f)) :=
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul (hχ_sm.mul hf)
  rw [P.generator_local hcf_sm hcχf_sm (hf_eq.const_smul c).symm,
    generator_smul_core c (P.cc_mem_core (hχ_sm.mul hf) hχ_cpct.mul_right),
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    P.generator_local (hχ_sm.mul hf) hf hf_eq]

/-- Pointwise negation for `P.generator` on all of `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.generator_neg (C : FirstOrderDiffusionCalculus P)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) : P.generator (-f) = -P.generator f := by
  rw [← neg_one_smul ℝ f, C.generator_smul (-1) hf, neg_one_smul]

/-- Pointwise subtraction for `P.generator` on all of `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.generator_sub (C : FirstOrderDiffusionCalculus P)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    P.generator (f - h) = P.generator f - P.generator h := by
  have hneg : ContMDiff I 𝓘(ℝ) ∞ (-h) := hh.neg
  rw [sub_eq_add_neg, C.generator_add hf hneg, C.generator_neg hh, sub_eq_add_neg]

/-- Finite-sum linearity of `P.generator` on `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.generator_finset_sum (C : FirstOrderDiffusionCalculus P)
    {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) (x : M) :
    P.generator (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, P.generator (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_apply] using congrFun (C.generator_const 0) x
  | insert a s ha ih =>
      rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y from
          funext fun _ ↦ Finset.sum_insert ha,
        C.generator_add (hf a (Finset.mem_insert_self a s))
          (ContMDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Pi.add_apply,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Product rule for `P.generator` on all of `C^∞(M)`:**
`L(f h)(x) = f(x) L h(x) + h(x) L f(x) + 2 Γ(f, h)(x)`. -/
theorem FirstOrderDiffusionCalculus.generator_mul (C : FirstOrderDiffusionCalculus P)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    P.generator (f * h) x =
      f x * P.generator h x + h x * P.generator f x + 2 * C.gamma f h x := by
  obtain ⟨χ, hχ_sm, hχ_cpct, hχ_one⟩ := exists_cutoff_eq_one_nhds (I := I) x
  have hf_eq : χ * f =ᶠ[𝓝 x] f := by filter_upwards [hχ_one] with y hy; simp [hy]
  have hh_eq : χ * h =ᶠ[𝓝 x] h := by filter_upwards [hχ_one] with y hy; simp [hy]
  have hform := C.gamma_eq_generator_formula (P.cc_mem_core (hχ_sm.mul hf) hχ_cpct.mul_right)
    (P.cc_mem_core (hχ_sm.mul hh) hχ_cpct.mul_right) x
  rw [P.generator_local (hf.mul hh) ((hχ_sm.mul hf).mul (hχ_sm.mul hh)) (hf_eq.mul hh_eq).symm,
    ← P.generator_local (hχ_sm.mul hf) hf hf_eq, ← P.generator_local (hχ_sm.mul hh) hh hh_eq,
    ← hf_eq.self_of_nhds, ← hh_eq.self_of_nhds, ← C.gamma_jet_mvfderiv (hχ_sm.mul hf) hf
      (hχ_sm.mul hh) hh hf_eq.mvfderiv_eq hh_eq.mvfderiv_eq]; linarith

/-- **Proposition 2.4 on all of `C^∞(M)`:**
`Γ(f, h)(x) = (1 / 2) * (L(f h)(x) - f(x) L h(x) - h(x) L f(x))`. -/
theorem FirstOrderDiffusionCalculus.gamma_eq_generator_formula_smooth
    (C : FirstOrderDiffusionCalculus P) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    C.gamma f h x =
      (1 / 2 : ℝ) * (P.generator (f * h) x - f x * P.generator h x - h x * P.generator f x) := by
  rw [C.generator_mul hf hh x]; ring

omit [I.Boundaryless] [BorelSpace M] in
private lemma integral_gamma_eq_neg_of_left_cpct_of_ibp (C : FirstOrderDiffusionCalculus P)
    {ν : Measure M}
    (hν_ibp : ∀ {v u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → ContMDiff I 𝓘(ℝ) ∞ u →
      HasCompactSupport v → HasCompactSupport u →
      ∫ x, C.gamma v u x ∂ν = -∫ x, v x * P.generator u x ∂ν)
    {v u : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ∫ x, C.gamma v u x ∂ν = -∫ x, v x * P.generator u x ∂ν := by
  obtain ⟨χ, hχ_sm, hχ_cpct, _, V, hV_open, hKV, hχ_one⟩ :=
    exists_contMDiff_hasCompactSupport_eq_one_nhds I hvc.isCompact
  let u' : M → ℝ := χ * u; have hu'_sm : ContMDiff I 𝓘(ℝ) ∞ u' := hχ_sm.mul hu
  have hev {x : M} (hx : x ∈ tsupport v) : u' =ᶠ[𝓝 x] u :=
    Filter.eventually_of_mem (hV_open.mem_nhds (hKV hx)) fun y hy ↦ by
      dsimp only [u']; rw [Pi.mul_apply, hχ_one y hy, one_mul]
  have hγ_eq : (fun x ↦ C.gamma v u x) = fun x ↦ C.gamma v u' x := funext fun x ↦ by
    by_cases hx : x ∈ tsupport v
    · exact C.gamma_jet_mvfderiv hv hv hu hu'_sm rfl (hev hx).mvfderiv_eq.symm
    · have hv0 : mvfderiv I v x = mvfderiv I (fun _ : M ↦ (0 : ℝ)) x := by
        simpa only [show (0 : M → ℝ) = fun _ ↦ 0 from rfl] using
          (notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq
      rw [C.gamma_jet_mvfderiv hv contMDiff_const hu hu hv0 rfl,
        C.gamma_jet_mvfderiv hv contMDiff_const hu'_sm hu'_sm hv0 rfl,
        C.gamma_const_left 0 hu, C.gamma_const_left 0 hu'_sm]
  have hL_eq : (fun x ↦ v x * P.generator u x) = fun x ↦ v x * P.generator u' x := funext fun x ↦ by
    by_cases hx : x ∈ tsupport v
    · rw [P.generator_local hu hu'_sm (hev hx).symm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hγ_eq, hL_eq]; exact hν_ibp hv hu'_sm hvc hχ_cpct.mul_right

/-- **Dirichlet integration by parts with one compactly supported factor:** for `v ∈ C_c^∞(M)`
and any `u ∈ C^∞(M)` (not necessarily compactly supported),
`∫ x, Γ(v, u)(x) dμ = - ∫ x, v(x) * L u(x) dμ`. -/
theorem FirstOrderDiffusionCalculus.integral_gamma_eq_neg_integral_mul_generator_of_left_cpct
    (C : FirstOrderDiffusionCalculus P) {v u : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ∫ x, C.gamma v u x ∂μ = -∫ x, v x * P.generator u x ∂μ :=
  integral_gamma_eq_neg_of_left_cpct_of_ibp C
    (fun hv' hu' hvc' huc' ↦ C.integral_gamma_eq_neg_integral_mul_generator hv' hu' hvc' huc')
    hv hvc hu

end GeneratorAlgebra

/-! ### 3. The derivation `B = L - Δ_g` and drift vector field `Z` (Section 4.4, Claim 1) -/

section DriftField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- The first-order differential operator `B := L - Δ_g` comparing the diffusion generator `L`
with the Laplace–Beltrami operator `Δ_g` of `recoveredMetric C hpos`. -/
def generatorLaplaceDiff (hpos : HasPosDefCometric C) (f : M → ℝ) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  P.generator f x - TauCeti.Manifold.laplaceBeltrami I f x

omit [SigmaCompactSpace M] [BorelSpace M] in
/-- Unfolding lemma for `generatorLaplaceDiff`. -/
theorem generatorLaplaceDiff_def (hpos : HasPosDefCometric C) (f : M → ℝ) (x : M) :
    generatorLaplaceDiff C hpos f x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      P.generator f x - TauCeti.Manifold.laplaceBeltrami I f x := by
  rfl

omit [SigmaCompactSpace M] [BorelSpace M] in
/-- Smoothness of `generatorLaplaceDiff C hpos f` for `f ∈ C^∞(M)`. -/
theorem contMDiff_generatorLaplaceDiff (hpos : HasPosDefCometric C) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (generatorLaplaceDiff C hpos f) := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (P.generator_smooth hf).sub (TauCeti.Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞)
    (k := ∞) (by decide) (by decide) (hf.of_le (by decide)))

/-- `generatorLaplaceDiff C hpos` vanishes on constants (`\eqref{eq:4p7-derivation}`). -/
theorem generatorLaplaceDiff_const (hpos : HasPosDefCometric C) (c : ℝ) (x : M) :
    generatorLaplaceDiff C hpos (fun _ : M ↦ c) x = 0 := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp_rw [generatorLaplaceDiff_def]
  rw [C.generator_const c, Pi.zero_apply, TauCeti.Manifold.laplaceBeltrami_const, sub_zero]

/-- Additivity of `generatorLaplaceDiff C hpos` on `C^∞(M)`. -/
theorem generatorLaplaceDiff_add (hpos : HasPosDefCometric C) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    generatorLaplaceDiff C hpos (f + h) x =
      generatorLaplaceDiff C hpos f x + generatorLaplaceDiff C hpos h x := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp_rw [generatorLaplaceDiff_def]; rw [C.generator_add hf hh, Pi.add_apply,
    TauCeti.Manifold.laplaceBeltrami_add I (hf.of_le (by simp)) (hh.of_le (by simp)) x]; ring

/-- Scalar homogeneity of `generatorLaplaceDiff C hpos` on `C^∞(M)`. -/
theorem generatorLaplaceDiff_smul (hpos : HasPosDefCometric C) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    generatorLaplaceDiff C hpos (c • f) x = c * generatorLaplaceDiff C hpos f x := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp_rw [generatorLaplaceDiff_def]; rw [C.generator_smul c hf, Pi.smul_apply, smul_eq_mul,
    TauCeti.Manifold.laplaceBeltrami_smul I c (hf.of_le (by simp)) x]; ring

/-- Subtraction for `generatorLaplaceDiff C hpos` on `C^∞(M)`. -/
theorem generatorLaplaceDiff_sub (hpos : HasPosDefCometric C) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    generatorLaplaceDiff C hpos (f - h) x =
      generatorLaplaceDiff C hpos f x - generatorLaplaceDiff C hpos h x := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp_rw [generatorLaplaceDiff_def]; rw [C.generator_sub hf hh, Pi.sub_apply,
    TauCeti.Manifold.laplaceBeltrami_sub I (hf.of_le (by simp)) (hh.of_le (by simp)) x]; ring

/-- Finite-sum linearity of `generatorLaplaceDiff C hpos` on `C^∞(M)`. -/
theorem generatorLaplaceDiff_finset_sum (hpos : HasPosDefCometric C) {ι : Type*} (s : Finset ι)
    {f : ι → M → ℝ} (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) (x : M) :
    generatorLaplaceDiff C hpos (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, generatorLaplaceDiff C hpos (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using generatorLaplaceDiff_const C hpos 0 x
  | insert a s ha ih =>
      have hsplit : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y :=
        funext fun y ↦ Finset.sum_insert ha
      rw [hsplit, generatorLaplaceDiff_add C hpos (hf a (Finset.mem_insert_self a s))
          (ContMDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Leibniz rule for `B := L - Δ_g` (`\eqref{eq:4p7-derivation}`):**
`B(f h)(x) = f(x) B(h)(x) + h(x) B(f)(x)` for all `f, h ∈ C^∞(M)`. -/
theorem generatorLaplaceDiff_mul (hpos : HasPosDefCometric C) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    generatorLaplaceDiff C hpos (f * h) x =
      f x * generatorLaplaceDiff C hpos h x + h x * generatorLaplaceDiff C hpos f x := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp_rw [generatorLaplaceDiff_def]; rw [C.generator_mul hf hh x,
    TauCeti.Manifold.laplaceBeltrami_mul I (hf.of_le (by simp)) (hh.of_le (by simp)) x,
    gamma_eq_inner_mgradient_recoveredMetric C hpos hf hh x]; ring

omit [SigmaCompactSpace M] [BorelSpace M] in
/-- Locality of `generatorLaplaceDiff C hpos`: if `f = h` near `x`, then `B f x = B h x`. -/
theorem generatorLaplaceDiff_local (hpos : HasPosDefCometric C) {f h : M → ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (heq : f =ᶠ[𝓝 x] h) :
    generatorLaplaceDiff C hpos f x = generatorLaplaceDiff C hpos h x := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad_eq : (fun y ↦ TauCeti.Manifold.mgradient I f y) =ᶠ[𝓝 x]
      fun y ↦ TauCeti.Manifold.mgradient I h y := by
    filter_upwards [heq.eventually_nhds] with y hy
    rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def,
      Filter.EventuallyEq.mvfderiv_eq hy]
  have hmd {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
      MDiffAt (T% (TauCeti.Manifold.mgradient I a)) x :=
    (TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using ha) x).mdifferentiableAt
      (by simp)
  have hcov_eq :=
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hmd hf) (hmd hh) Filter.univ_mem hgrad_eq
  simp_rw [generatorLaplaceDiff_def]; rw [P.generator_local hf hh heq,
    TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.laplaceBeltrami_def,
    TauCeti.Manifold.divergence_def, TauCeti.Manifold.divergence_def, hcov_eq]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma exists_hadamard_decomp {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M}
    (hfx : f x = 0) (hdf : mvfderiv I f x = 0) :
    ∃ (u v : Fin (Module.finrank ℝ E) → M → ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i)) ∧ (∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i)) ∧
      (∀ i, u i x = 0) ∧ (∀ i, v i x = 0) ∧
      f =ᶠ[𝓝 x] fun y ↦ ∑ i, u i y * v i y := by
  classical
  let φ := extChartAt I x; let z₀ := φ x; let b := Module.finBasis ℝ E
  have hx_src : x ∈ φ.source := mem_extChartAt_source x
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hx_src))
  let U₀ := ball z₀ r; let F : E → ℝ := f ∘ φ.symm
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F U₀ := contMDiffOn_iff_contDiffOn.mp
    (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x).mono hball_sub))
  have hDF_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U₀ :=
    hF_sm.fderiv_of_isOpen isOpen_ball (m := (⊤ : ℕ∞)) (by rw [ENat.coe_top_add_one])
  let g (i : Fin (Module.finrank ℝ E)) (z : E) : ℝ :=
    ∫ t in (0 : ℝ)..1, fderiv ℝ F (z₀ + t • (z - z₀)) (b i)
  have hseg_mem : ∀ z ∈ U₀, ∀ t ∈ [[(0 : ℝ), 1]], z₀ + t • (z - z₀) ∈ U₀ := fun z hz t ht ↦ by
    rw [uIcc_of_le (zero_le_one (α := ℝ))] at ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_iff_norm.mp hz)
  have hg_sm (i) : ContDiffOn ℝ (⊤ : ℕ∞) (g i) U₀ := by
    refine ContDiffOn.parametric_intervalIntegral (μ := volume) (a := (0 : ℝ)) (b := 1)
      isOpen_ball ?_
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ z₀ + p.2 • (p.1 - z₀))
        (U₀ ×ˢ [[(0 : ℝ), 1]]) :=
      (contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))).contDiffOn
    exact (hDF_sm.comp hmap fun p hp ↦ hseg_mem p.1 hp.1 p.2 hp.2).clm_apply contDiffOn_const
  have hFz₀ : fderiv ℝ F z₀ = 0 :=
    (TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := f) (x := x)).symm.trans hdf
  have hgz₀ (i) : g i z₀ = 0 := by simp [g, hFz₀]
  have hF_ftc : ∀ z ∈ U₀, F z = ∑ i, b.coord i (z - z₀) * g i z := fun z hz ↦ by
    have hcomp_c : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (z₀ + t • (z - z₀))) (Icc (0 : ℝ) 1) :=
      hDF_sm.continuousOn.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ hseg_mem z hz t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
    have hint_i (i) : IntervalIntegrable
        (fun t ↦ b.coord i (z - z₀) * fderiv ℝ F (z₀ + t • (z - z₀)) (b i)) volume 0 1 :=
      (continuousOn_const.mul (hcomp_c.clm_apply
        (continuousOn_const (c := b i)))).intervalIntegrable_of_Icc (zero_le_one (α := ℝ))
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ ↦ F (z₀ + s • (z - z₀)))
        (fderiv ℝ F (z₀ + t • (z - z₀)) (z - z₀)) t := fun t ht ↦
      ((hF_sm.contDiffAt (isOpen_ball.mem_nhds (hseg_mem z hz t ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
        (by simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcomp_c.clm_apply continuousOn_const).intervalIntegrable_of_Icc (zero_le_one (α := ℝ)))
    have hexp (t : ℝ) : fderiv ℝ F (z₀ + t • (z - z₀)) (z - z₀) =
        ∑ i, b.coord i (z - z₀) * fderiv ℝ F (z₀ + t • (z - z₀)) (b i) := by
      conv_lhs => arg 2; rw [← b.sum_repr (z - z₀)]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← b.coord_apply]
    rw [show F (z₀ + (1 : ℝ) • (z - z₀)) = F z by simp,
      show F (z₀ + (0 : ℝ) • (z - z₀)) = 0 by simp [F, z₀, φ.left_inv hx_src, hfx],
      sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_congr (fun t _ ↦ hexp t),
      intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  choose u₀ hu₀_sm _ hu₀_eq _ using
    fun i ↦ exists_contMDiff_hasCompactSupport_eq_coord (I := I) x (mem_chart_source H x) i
  let u (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ := u₀ i y - u₀ i x
  let χE : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχE_sub : closedBall z₀ χE.rOut ⊆ U₀ := closedBall_subset_ball (show r / 2 < r by linarith)
  let wv (i : Fin (Module.finrank ℝ E)) (z : E) : ℝ := if z ∈ U₀ then χE z * g i z else 0
  have hwv_sm (i) : ContDiff ℝ ∞ (wv i) := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : z ∈ U₀
    · refine (χE.contDiffAt.mul
        ((hg_sm i).contDiffAt (isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦
          ite_eq_left_iff.mpr fun hnot ↦ absurd hy hnot)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (fun h ↦ hz (hχE_sub h))] with y hy
      simp [wv, image_eq_zero_of_notMem_tsupport (χE.tsupport_eq ▸ hy)]
  have hwv_supp (i) : tsupport (wv i) ⊆ closedBall z₀ χE.rOut := closure_minimal (fun z hz ↦
    by_contra fun hnot ↦ hz (by
      simp [wv, image_eq_zero_of_notMem_tsupport (χE.tsupport_eq ▸ hnot)])) isClosed_closedBall
  choose v hv_sm _ _ hv_eq using fun i ↦
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x) (hwv_sm i)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ χE.rOut)
        ((subset_tsupport _).trans (hwv_supp i))) ((hwv_supp i).trans (hχE_sub.trans hball_sub))
  have hsrc_in : ∀ᶠ y in 𝓝 x, y ∈ φ.source := (isOpen_extChartAt_source x).mem_nhds hx_src
  have hball_in : ∀ᶠ y in 𝓝 x, φ y ∈ ball z₀ χE.rIn :=
    ((continuousOn_extChartAt x).continuousAt hsrc_in).eventually (ball_mem_nhds z₀ χE.rIn_pos)
  refine ⟨u, v, fun i ↦ (hu₀_sm i).sub contMDiff_const, hv_sm, fun i ↦ sub_self _, fun i ↦ ?_, ?_⟩
  · have h1 := hv_eq i z₀ (φ.map_source hx_src)
    change v i (φ.symm z₀) = wv i z₀ at h1; rw [φ.left_inv hx_src] at h1; simp [h1, wv, hgz₀ i]
  · filter_upwards [hsrc_in, hball_in, eventually_all.mpr hu₀_eq] with y hy_src hy_ball hy_u₀
    have hy_U₀ : φ y ∈ U₀ :=
      hχE_sub (ball_subset_closedBall (ball_subset_ball χE.rIn_lt_rOut.le hy_ball))
    rw [show f y = F (φ y) by change f y = f (φ.symm (φ y)); rw [φ.left_inv hy_src],
      hF_ftc (φ y) hy_U₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huy : u i y = b.coord i (φ y - z₀) := by
      dsimp only [u]
      rw [hy_u₀ i, (hu₀_eq i).self_of_nhds, b.coord_apply, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    have h1 := hv_eq i (φ y) (hball_sub hy_U₀)
    change v i (φ.symm (φ y)) = wv i (φ y) at h1; rw [φ.left_inv hy_src] at h1
    simp only [wv, ite_eq_left_iff.mpr fun h ↦ absurd hy_U₀ h,
      χE.one_of_mem_closedBall (ball_subset_closedBall hy_ball), one_mul] at h1
    rw [huy, h1]

/-- First-order jet dependence of `generatorLaplaceDiff C hpos`: if `f ∈ C^∞(M)` has
`mvfderiv I f x = 0`, then `B f x = 0`. -/
theorem generatorLaplaceDiff_eq_zero_of_mvfderiv_eq_zero (hpos : HasPosDefCometric C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} (hdf : mvfderiv I f x = 0) :
    generatorLaplaceDiff C hpos f x = 0 := by
  let f₀ : M → ℝ := f - fun _ ↦ f x
  have hf₀_sm : ContMDiff I 𝓘(ℝ) ∞ f₀ := hf.sub contMDiff_const
  obtain ⟨u, v, hu_sm, hv_sm, hux, hvx, heq⟩ := exists_hadamard_decomp (I := I) hf₀_sm
    (sub_self (f x)) (by
      change mvfderiv I (f - fun _ ↦ f x) x = 0
      rw [mvfderiv_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const, mvfderiv_const,
        sub_zero, hdf])
  have hB_f₀ : generatorLaplaceDiff C hpos f x = generatorLaplaceDiff C hpos f₀ x := by
    rw [generatorLaplaceDiff_sub C hpos hf contMDiff_const x,
      generatorLaplaceDiff_const C hpos (f x) x, sub_zero]
  rw [hB_f₀, generatorLaplaceDiff_local C hpos hf₀_sm
      (ContMDiff.sum fun i _ ↦ (hu_sm i).mul (hv_sm i)) heq,
    generatorLaplaceDiff_finset_sum C hpos Finset.univ (fun i _ ↦ (hu_sm i).mul (hv_sm i)) x]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [generatorLaplaceDiff_mul C hpos (hu_sm i) (hv_sm i) x, hux i, hvx i, zero_mul, zero_mul,
      add_zero]

/-- If two smooth functions have equal differentials at `x`, then `B f x = B h x`. -/
theorem generatorLaplaceDiff_jet_mvfderiv (hpos : HasPosDefCometric C) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) {x : M}
    (hjet : mvfderiv I f x = mvfderiv I h x) :
    generatorLaplaceDiff C hpos f x = generatorLaplaceDiff C hpos h x := by
  have hsub : mvfderiv I (f - h) x = 0 := by
    rw [mvfderiv_sub (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)),
      hjet, sub_self]
  have h0 := generatorLaplaceDiff_eq_zero_of_mvfderiv_eq_zero C hpos (hf.sub hh) hsub
  change generatorLaplaceDiff C hpos (f - h) x = 0 at h0
  rw [generatorLaplaceDiff_sub C hpos hf hh x] at h0; exact sub_eq_zero.mp h0

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private noncomputable def localJetRep (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : M → ℝ :=
  Classical.choose (exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x α)

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma localJetRep_smooth (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (localJetRep (I := I) x α) :=
  (Classical.choose_spec (exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x α)).1

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma localJetRep_mvfderiv (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    mvfderiv I (localJetRep (I := I) x α) x = α :=
  (Classical.choose_spec (exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x α)).2.2.2

private noncomputable def driftDualFunctional (hpos : HasPosDefCometric C) (x : M) :
    Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ) where
  toFun α := generatorLaplaceDiff C hpos (localJetRep (I := I) x α) x
  map_add' α₁ α₂ := by
    have h1 := localJetRep_smooth (I := I) (M := M) x α₁
    have h2 := localJetRep_smooth (I := I) (M := M) x α₂
    rw [generatorLaplaceDiff_jet_mvfderiv C hpos (localJetRep_smooth x _) (h1.add h2) (by
      rw [mvfderiv_add (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
        localJetRep_mvfderiv, localJetRep_mvfderiv, localJetRep_mvfderiv]),
      generatorLaplaceDiff_add C hpos h1 h2 x]
  map_smul' c α := by
    have ha := localJetRep_smooth (I := I) (M := M) x α
    have hca : ContMDiff I 𝓘(ℝ) ∞ (c • localJetRep (I := I) x α) :=
      (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul ha
    rw [generatorLaplaceDiff_jet_mvfderiv C hpos (localJetRep_smooth x _) hca (by
      rw [TauCeti.mvfderiv_const_smul_field, localJetRep_mvfderiv, localJetRep_mvfderiv]),
      generatorLaplaceDiff_smul C hpos c ha x, RingHom.id_apply, smul_eq_mul]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private noncomputable def tangentDblEquiv (x : M) :
    TangentSpace I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let toAlg : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).symm
  (Module.evalEquiv ℝ (TangentSpace I x)).trans (LinearEquiv.dualMap toAlg)

/-- The unique smooth drift vector field `Z` representing the derivation `B := L - Δ_g`
(`\eqref{eq:4p7-Z-def}`): characterized at each `x` by `df_x(Z x) = B(f)(x)`, equivalently
`B(f)(x) = ⟨Z(x), ∇f(x)⟩_g`. -/
def driftVectorField (hpos : HasPosDefCometric C) (x : M) : TangentSpace I x :=
  (tangentDblEquiv (I := I) x).symm (driftDualFunctional C hpos x)

/-- Evaluation of any covector `α : T_x^* M` realized by `df(x) = α` on `driftVectorField C hpos x`
equals `B(f)(x)`. -/
theorem apply_driftVectorField_of_mvfderiv (hpos : HasPosDefCometric C) {x : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {α : TangentSpace I x →L[ℝ] ℝ} (hdf : mvfderiv I f x = α) :
    α (driftVectorField C hpos x) = generatorLaplaceDiff C hpos f x := by
  have h1 : tangentDblEquiv (I := I) x (driftVectorField C hpos x) = driftDualFunctional C hpos x :=
    (tangentDblEquiv (I := I) x).apply_symm_apply _
  have h2 : α (driftVectorField C hpos x) = driftDualFunctional C hpos x α := by
    simpa [tangentDblEquiv] using LinearMap.congr_fun h1 α
  rw [h2]
  exact generatorLaplaceDiff_jet_mvfderiv C hpos (localJetRep_smooth x α) hf
    ((localJetRep_mvfderiv x α).trans hdf.symm)

/-- Directional derivative identity (`\eqref{eq:4p7-Z-def}`): for all `f ∈ C^∞(M)` and `x : M`,
`B f x = df_x(Z x)`. -/
theorem generatorLaplaceDiff_eq_mvfderiv_driftVectorField (hpos : HasPosDefCometric C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    generatorLaplaceDiff C hpos f x = mvfderiv I f x (driftVectorField C hpos x) :=
  (apply_driftVectorField_of_mvfderiv C hpos hf rfl).symm

/-- **Riemannian inner-product representation of `B := L - Δ_g` (`\eqref{eq:4p7-Z-def}`):**
for all `f ∈ C^∞(M)` and `x : M`, `B f x = ⟨Z(x), ∇f(x)⟩_g`. -/
theorem generatorLaplaceDiff_eq_inner_mgradient_driftVectorField (hpos : HasPosDefCometric C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    generatorLaplaceDiff C hpos f x =
      inner ℝ (driftVectorField C hpos x) (TauCeti.Manifold.mgradient I f x) := by
  intro _
  rw [generatorLaplaceDiff_eq_mvfderiv_driftVectorField C hpos hf x,
    TauCeti.Manifold.inner_mgradient_right]

/-- **Generator drift decomposition (`\eqref{eq:4p7-L-split}`):**
`L f(x) = Δ_g f(x) + ⟨Z(x), ∇f(x)⟩_g` for all `f ∈ C^∞(M)` and `x : M`. -/
theorem generator_eq_laplaceBeltrami_add_inner_driftVectorField (hpos : HasPosDefCometric C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    P.generator f x = TauCeti.Manifold.laplaceBeltrami I f x +
      inner ℝ (driftVectorField C hpos x) (TauCeti.Manifold.mgradient I f x) := by
  intro _; rw [← generatorLaplaceDiff_eq_inner_mgradient_driftVectorField C hpos hf x,
    generatorLaplaceDiff_def]; dsimp only; ring

/-- Local coordinate expansion of `driftVectorField C hpos` (`main.tex` lines 1346–1347): if
`u i ∈ C^∞(M)` realizes `du_i(y) = dx^i_y`, then `Z(y) = ∑ i, B(u_i)(y) ∂_i|_y`. -/
theorem driftVectorField_eq_sum_chartLocalFrame (hpos : HasPosDefCometric C) (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) {u : Fin (Module.finrank ℝ E) → M → ℝ}
    (hu_sm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i))
    (hu_d : ∀ i, mvfderiv I (u i) y = chartCoordCovector (I := I) α i y) :
    driftVectorField C hpos y =
      ∑ i, generatorLaplaceDiff C hpos (u i) y •
        Riemannian.Tensor.chartLocalFrame (I := I) α i y := by
  rw [(Module.finBasis ℝ E).eq_sum_repr_continuousLinearMapAt_smul_localFrame
    (e := trivializationAt E (TangentSpace I) α)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)
    (driftVectorField C hpos y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Riemannian.Tensor.chartLocalFrame_def α]; congr 1
  have hmv : mvfderiv I (extChartAt I α) y (driftVectorField C hpos y) =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y
        (driftVectorField C hpos y) := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact congrArg (fun L : TangentSpace I y →L[ℝ] E ↦ L _)
      (TangentBundle.continuousLinearMapAt_trivializationAt hy).symm
  rw [← hmv, ← chartCoordCovector_apply, ← hu_d i,
    ← generatorLaplaceDiff_eq_mvfderiv_driftVectorField C hpos (hu_sm i) y]

/-- Smoothness (`C^∞`) of the drift vector field `driftVectorField C hpos` on `M`. -/
theorem contMDiff_driftVectorField (hpos : HasPosDefCometric C) :
    ContMDiff I I.tangent ∞ (T% (driftVectorField C hpos)) := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x₀; have hx₀ := mem_chart_source H x₀
  choose u hu_sm _ _ hu_d using
    fun i ↦ exists_contMDiff_hasCompactSupport_eq_coord (I := I) x₀ hx₀ i
  have hframe (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent ∞
      (T% (Riemannian.Tensor.chartLocalFrame (I := I) x₀ i)) x₀ :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x₀ i).contMDiffAt
      ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx₀))
  refine (ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦
    ((contMDiff_generatorLaplaceDiff C hpos (hu_sm i)) x₀).smul_section
      (hframe i)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds hx₀, eventually_all.mpr hu_d] with y hy hy_d
  exact congrArg (TotalSpace.mk' E y)
    (driftVectorField_eq_sum_chartLocalFrame C hpos x₀ hy hu_sm hy_d)

/-- **Uniqueness of the drift vector field:** any vector field `Z'` satisfying
`B f x = ⟨Z'(x), ∇f(x)⟩_g` for all `f ∈ C^∞(M)` equals `driftVectorField C hpos`. -/
theorem driftVectorField_unique (hpos : HasPosDefCometric C)
    (Z' : (x : M) → TangentSpace I x)
    (hZ' : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      generatorLaplaceDiff C hpos f x = inner ℝ (Z' x) (TauCeti.Manifold.mgradient I f x)) :
    Z' = driftVectorField C hpos := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  ext x; refine ext_inner_right ℝ fun w ↦ ?_
  let α : TangentSpace I x →L[ℝ] ℝ := (Riemannian.Tensor.rieszDual (I := I) x).symm w
  have hgrad : TauCeti.Manifold.mgradient I (localJetRep (I := I) x α) x = w := by
    rw [TauCeti.Manifold.mgradient_def, localJetRep_mvfderiv]
    exact LinearIsometryEquiv.apply_symm_apply _ w
  rw [← hgrad, ← hZ' (localJetRep_smooth x α) x,
    generatorLaplaceDiff_eq_inner_mgradient_driftVectorField C hpos (localJetRep_smooth x α) x]

end DriftField

/-! ### 4. Density and reference measure recovery (Section 4.4, Claim 2 & Theorem 4.7) -/

section MeasureRecovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [I.Boundaryless]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] in
private lemma eq_of_setLIntegral_ofReal_eq_open {ν : Measure M}
    [Measure.IsOpenPosMeasure ν] [IsLocallyFiniteMeasure ν] {U : Set M} (hU : IsOpen U)
    {f g : M → ℝ} (hf_cont : ContinuousOn f U) (hg_cont : ContinuousOn g U)
    (hf_nn : ∀ x ∈ U, 0 ≤ f x) (hg_nn : ∀ x ∈ U, 0 ≤ g x)
    (heq : ∀ ⦃V : Set M⦄, IsOpen V → V ⊆ U →
      ∫⁻ x in V, ENNReal.ofReal (f x) ∂ν = ∫⁻ x in V, ENNReal.ofReal (g x) ∂ν) :
    ∀ x ∈ U, f x = g x := by
  have hle : ∀ (a b : M → ℝ), ContinuousOn a U → ContinuousOn b U → (∀ x ∈ U, 0 ≤ b x) →
      (∀ ⦃V : Set M⦄, IsOpen V → V ⊆ U →
        ∫⁻ x in V, ENNReal.ofReal (a x) ∂ν = ∫⁻ x in V, ENNReal.ofReal (b x) ∂ν) →
      ∀ x ∈ U, a x ≤ b x := fun a b ha_c hb_c hb_nn hab_eq x hx ↦ by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨W, hW_mem, hW_fin⟩ := ν.finiteAt_nhds x
    obtain ⟨W', hW'_sub, hW'_open, hxW'⟩ := _root_.mem_nhds_iff.mp hW_mem
    let ε := (a x - b x) / 3
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem
      ((ha_c.continuousAt (hU.mem_nhds hx)).eventually
        (Ioi_mem_nhds (show a x - ε < a x by dsimp [ε]; linarith)))
      ((hb_c.continuousAt (hU.mem_nhds hx)).eventually
        (Iio_mem_nhds (show b x < b x + ε by dsimp [ε]; linarith))))
      (inter_mem (hU.mem_nhds hx) (hW'_open.mem_nhds hxW')))
    have hlt_ε : ENNReal.ofReal (b x + ε) < ENNReal.ofReal (a x - ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by dsimp [ε]; linarith [hb_nn x hx, hlt])).2
        (by dsimp [ε]; linarith)
    have hstrict :
        ∫⁻ y in V, ENNReal.ofReal (b y) ∂ν < ∫⁻ y in V, ENNReal.ofReal (a y) ∂ν :=
      calc ∫⁻ y in V, ENNReal.ofReal (b y) ∂ν
          ≤ ∫⁻ _ in V, ENNReal.ofReal (b x + ε) ∂ν := setLIntegral_mono' hV_open.measurableSet
            fun y hy ↦ ENNReal.ofReal_le_ofReal (hV_sub hy).1.2.le
        _ = ν V * ENNReal.ofReal (b x + ε) := by rw [setLIntegral_const, mul_comm]
        _ < ν V * ENNReal.ofReal (a x - ε) := ENNReal.mul_lt_mul_right
            (hV_open.measure_pos ν ⟨x, hxV⟩).ne'
            ((measure_mono (hV_sub.trans (inter_subset_right.trans
              (inter_subset_right.trans hW'_sub)))).trans_lt hW_fin).ne hlt_ε
        _ = ∫⁻ _ in V, ENNReal.ofReal (a x - ε) ∂ν := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ y in V, ENNReal.ofReal (a y) ∂ν := setLIntegral_mono' hV_open.measurableSet
            fun y hy ↦ ENNReal.ofReal_le_ofReal (hV_sub hy).1.1.le
    exact hstrict.ne
      (hab_eq hV_open (hV_sub.trans (inter_subset_right.trans inter_subset_left))).symm
  exact fun x hx ↦ le_antisymm (hle f g hf_cont hg_cont hg_nn heq x hx)
    (hle g f hg_cont hf_cont hf_nn (fun V hV hVU ↦ (heq hV hVU).symm) x hx)

private noncomputable def chartDensityOfSmooth (hpos : HasPosDefCometric C) {ν : Measure M}
    (hν : IsSmoothPositiveMeasure I ν) (α x : M) : ℝ :=
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  ((isSmoothPositiveMeasure_def I ν).1 hν α).choose x / TauCeti.chartVolumeDensity (I := I) α x

omit [SigmaCompactSpace M] [BorelSpace M] in
private lemma chartDensityOfSmooth_pos (hpos : HasPosDefCometric C) {ν : Measure M}
    (hν : IsSmoothPositiveMeasure I ν) (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    0 < chartDensityOfSmooth C hpos hν α x := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  exact div_pos (((isSmoothPositiveMeasure_def I ν).1 hν α).choose_spec.2.1 x hx)
    (TauCeti.chartVolumeDensity_pos α
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx))

omit [SigmaCompactSpace M] [BorelSpace M] in
private lemma contMDiffOn_chartDensityOfSmooth (hpos : HasPosDefCometric C) {ν : Measure M}
    (hν : IsSmoothPositiveMeasure I ν) (α : M) :
    ContMDiffOn I 𝓘(ℝ) ∞ (chartDensityOfSmooth C hpos hν α) (chartAt H α).source := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hcv_sm : ContMDiffOn I 𝓘(ℝ) ∞ (TauCeti.chartVolumeDensity (I := I) α)
      (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := ∞) α
  have hfun : chartDensityOfSmooth C hpos hν α = fun x ↦
      ((isSmoothPositiveMeasure_def I ν).1 hν α).choose x *
        (TauCeti.chartVolumeDensity (I := I) α x)⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [hfun]
  exact ((isSmoothPositiveMeasure_def I ν).1 hν α).choose_spec.1.mul (hcv_sm.inv₀ fun x hx ↦
    (TauCeti.chartVolumeDensity_pos α
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).ne')

private lemma measure_eq_setLIntegral_chartDensityOfSmooth (hpos : HasPosDefCometric C)
    {ν : Measure M} (hν : IsSmoothPositiveMeasure I ν) (α : M) {s : Set M}
    (hs : MeasurableSet s) (hs_sub : s ⊆ (chartAt H α).source) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ν s = ∫⁻ x in s, ENNReal.ofReal (chartDensityOfSmooth C hpos hν α x)
      ∂TauCeti.riemannianVolume I M := by
  intro _ _
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  have hw := ((isSmoothPositiveMeasure_def I ν).1 hν α).choose_spec
  rw [TauCeti.setLIntegral_riemannianVolume_of_subset hs_sub hs, hw.2.2 hs hs_sub]
  refine setLIntegral_congr_fun (hs.image_extChartAt α (by rwa [extChartAt_source])) fun y hy ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hy
  rw [(extChartAt I α).left_inv (by rw [extChartAt_source]; exact hs_sub hz)]
  have hcv_pos : 0 < TauCeti.chartVolumeDensity (I := I) α z :=
    TauCeti.chartVolumeDensity_pos α
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hs_sub hz)
  rw [← ENNReal.ofReal_mul hcv_pos.le]
  congr 1; dsimp only [chartDensityOfSmooth]; field_simp [hcv_pos.ne']

private lemma chartDensityOfSmooth_overlap (hpos : HasPosDefCometric C) {ν : Measure M}
    (hν : IsSmoothPositiveMeasure I ν) (α β : M) {x : M}
    (hxα : x ∈ (chartAt H α).source) (hxβ : x ∈ (chartAt H β).source) :
    chartDensityOfSmooth C hpos hν α x = chartDensityOfSmooth C hpos hν β x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  refine eq_of_setLIntegral_ofReal_eq_open (ν := TauCeti.riemannianVolume I M)
    ((chartAt H α).open_source.inter (chartAt H β).open_source)
    ((contMDiffOn_chartDensityOfSmooth C hpos hν α).continuousOn.mono inter_subset_left)
    ((contMDiffOn_chartDensityOfSmooth C hpos hν β).continuousOn.mono inter_subset_right)
    (fun y hy ↦ (chartDensityOfSmooth_pos C hpos hν α hy.1).le)
    (fun y hy ↦ (chartDensityOfSmooth_pos C hpos hν β hy.2).le) (fun V hV hVU ↦ ?_) x ⟨hxα, hxβ⟩
  rw [← measure_eq_setLIntegral_chartDensityOfSmooth C hpos hν α hV.measurableSet
      (hVU.trans inter_subset_left),
    ← measure_eq_setLIntegral_chartDensityOfSmooth C hpos hν β hV.measurableSet
      (hVU.trans inter_subset_right)]

private noncomputable def densityOfSmoothMeasure (hpos : HasPosDefCometric C) {ν : Measure M}
    (hν : IsSmoothPositiveMeasure I ν) (x : M) : ℝ :=
  chartDensityOfSmooth C hpos hν x x

private lemma contMDiff_densityOfSmoothMeasure (hpos : HasPosDefCometric C) {ν : Measure M}
    (hν : IsSmoothPositiveMeasure I ν) :
    ContMDiff I 𝓘(ℝ) ∞ (densityOfSmoothMeasure C hpos hν) := fun α ↦
  ((contMDiffOn_chartDensityOfSmooth C hpos hν α).contMDiffAt
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))).congr_of_eventuallyEq
    (by filter_upwards [(chartAt H α).open_source.mem_nhds (mem_chart_source H α)] with y hy
        exact chartDensityOfSmooth_overlap C hpos hν y α (mem_chart_source H y) hy)

private lemma measure_eq_withDensity_densityOfSmoothMeasure (hpos : HasPosDefCometric C)
    {ν : Measure M} (hν : IsSmoothPositiveMeasure I ν) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ν = (TauCeti.riemannianVolume I M).withDensity
      (fun x ↦ ENNReal.ofReal (densityOfSmoothMeasure C hpos hν x)) := by
  intro _ _
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x : M ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  refine Measure.ext_of_biUnion_eq_univ ht hcover fun α _ ↦ ?_
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter (chartAt H α).open_source.measurableSet),
    measure_eq_setLIntegral_chartDensityOfSmooth C hpos hν α
      (hs.inter (chartAt H α).open_source.measurableSet) inter_subset_right]
  exact setLIntegral_congr_fun (hs.inter (chartAt H α).open_source.measurableSet) fun y hy ↦
    congrArg ENNReal.ofReal
      (chartDensityOfSmooth_overlap C hpos hν α y hy.2 (mem_chart_source H y))

/-- **Recovered measure density `ρ` (Theorem 4.7):** the smooth
strictly positive Radon–Nikodym density of `μ` with respect to `riemannianVolume I M` of
`recoveredMetric C hpos`. -/
def recoveredMeasureDensity (hpos : HasPosDefCometric C) (x : M) : ℝ :=
  densityOfSmoothMeasure C hpos P.smoothMeasure x

omit [SigmaCompactSpace M] [BorelSpace M] in
/-- Unfolding lemma for `recoveredMeasureDensity`. -/
theorem recoveredMeasureDensity_def (hpos : HasPosDefCometric C) (x : M) :
    recoveredMeasureDensity C hpos x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      ((isSmoothPositiveMeasure_def I μ).1 P.smoothMeasure x).choose x /
        TauCeti.chartVolumeDensity (I := I) x x := by
  rfl

omit [SigmaCompactSpace M] [BorelSpace M] in
/-- Strict positivity of `recoveredMeasureDensity C hpos`: `0 < ρ(x)` for every `x ∈ M`. -/
theorem recoveredMeasureDensity_pos (hpos : HasPosDefCometric C) (x : M) :
    0 < recoveredMeasureDensity C hpos x :=
  chartDensityOfSmooth_pos C hpos P.smoothMeasure x (mem_chart_source H x)

/-- Smoothness (`C^∞(M)`) of `recoveredMeasureDensity C hpos`. -/
theorem contMDiff_recoveredMeasureDensity (hpos : HasPosDefCometric C) :
    ContMDiff I 𝓘(ℝ) ∞ (recoveredMeasureDensity C hpos) :=
  contMDiff_densityOfSmoothMeasure C hpos P.smoothMeasure

/-- **Theorem 4.7, Part 1 (`\eqref{eq:4p7-density}`):** `μ` equals `ρ · dvol_g`, where `vol_g` is
the Riemannian volume measure of `recoveredMetric C hpos` and `ρ = recoveredMeasureDensity C hpos`.
-/
theorem measure_eq_withDensity_recoveredMeasureDensity (hpos : HasPosDefCometric C) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    μ = (TauCeti.riemannianVolume I M).withDensity
      (fun x ↦ ENNReal.ofReal (recoveredMeasureDensity C hpos x)) :=
  measure_eq_withDensity_densityOfSmoothMeasure C hpos P.smoothMeasure

private lemma generator_eq_weightedLaplacian_of_density (hpos : HasPosDefCometric C)
    {ν : Measure M}
    (hν_ibp : ∀ {v u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → ContMDiff I 𝓘(ℝ) ∞ u →
      HasCompactSupport v → HasCompactSupport u →
      ∫ x, C.gamma v u x ∂ν = -∫ x, v x * P.generator u x ∂ν)
    {ρ' : M → ℝ} (hρ'_sm : ContMDiff I 𝓘(ℝ) 1 ρ') (hρ'_pos : ∀ x, 0 < ρ' x)
    (hν_eq : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ν = (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (ρ' x)))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x₀ : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    P.generator u x₀ =
      TauCeti.Manifold.weightedLaplacian I (fun y ↦ -Real.log (ρ' y)) u x₀ := by
  dsimp only
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let f_pot : M → ℝ := fun y ↦ -Real.log (ρ' y)
  have hf_pot_sm : ContMDiff I 𝓘(ℝ) 1 f_pot := fun y ↦
    ((Real.contDiffAt_log.2 (hρ'_pos y).ne').comp_contMDiffAt (hρ'_sm y)).neg
  have hexp (y : M) : Real.exp (-f_pot y) = ρ' y := by
    simp only [f_pot, neg_neg, Real.exp_log (hρ'_pos y)]
  have hzero_int (w v : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
      (hv_sm : ContMDiff I 𝓘(ℝ) ∞ v) (hvc : HasCompactSupport v) :
      ∫ y, v y * (P.generator w y - TauCeti.Manifold.weightedLaplacian I f_pot w y) * ρ' y
        ∂TauCeti.riemannianVolume I M = 0 := by
    have hdens (F : M → ℝ) :
        ∫ y, F y ∂ν = ∫ y, F y * ρ' y ∂TauCeti.riemannianVolume I M := by
      have hρ'_meas : Measurable (fun y ↦ ENNReal.ofReal (ρ' y)) :=
        (ENNReal.continuous_ofReal.comp hρ'_sm.continuous).measurable
      rw [hν_eq, integral_withDensity_eq_integral_toReal_smul hρ'_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hρ'_pos y).le, smul_eq_mul, mul_comm])
    have hν_int := integral_gamma_eq_neg_of_left_cpct_of_ibp C hν_ibp hv_sm hvc hw
    rw [hdens, hdens] at hν_int
    have hγ_eq : (fun y ↦ C.gamma v w y * ρ' y) = fun y ↦
        inner ℝ (TauCeti.Manifold.mgradient I w y) (TauCeti.Manifold.mgradient I v y) *
          Real.exp (-f_pot y) := funext fun y ↦ by
      rw [gamma_eq_inner_mgradient_recoveredMetric C hpos hv_sm hw y, real_inner_comm, hexp y]
    have hgreen := TauCeti.Manifold.integral_mul_weightedLaplacian hf_pot_sm
      (hw.of_le (by simp)) (hv_sm.of_le (by simp)) hvc
    rw [hγ_eq] at hν_int; simp_rw [hexp] at hν_int hgreen
    have hi1 : Integrable (fun y ↦ v y * P.generator w y * ρ' y) (TauCeti.riemannianVolume I M) :=
      ((hv_sm.continuous.mul (P.generator_smooth hw).continuous).mul
        hρ'_sm.continuous).integrable_of_hasCompactSupport hvc.mul_right.mul_right
    have hi2 : Integrable (fun y ↦ v y * TauCeti.Manifold.weightedLaplacian I f_pot w y * ρ' y)
        (TauCeti.riemannianVolume I M) :=
      ((hv_sm.continuous.mul (TauCeti.Manifold.continuous_weightedLaplacian hf_pot_sm
        (hw.of_le (by simp)))).mul hρ'_sm.continuous).integrable_of_hasCompactSupport
        hvc.mul_right.mul_right
    rw [show (fun y ↦ v y * (P.generator w y - TauCeti.Manifold.weightedLaplacian I f_pot w y) *
          ρ' y) = fun y ↦ v y * P.generator w y * ρ' y -
            v y * TauCeti.Manifold.weightedLaplacian I f_pot w y * ρ' y from funext fun _ ↦ by ring,
      integral_sub hi1 hi2]; linarith
  have hle_zero : ∀ {w : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ w →
      P.generator w x₀ ≤ TauCeti.Manifold.weightedLaplacian I f_pot w x₀ := fun {w} hw ↦ by
    by_contra hpos_w; rw [not_le, ← sub_pos] at hpos_w
    have hD_cont : Continuous (fun y ↦
        P.generator w y - TauCeti.Manifold.weightedLaplacian I f_pot w y) :=
      (P.generator_smooth hw).continuous.sub
        (TauCeti.Manifold.continuous_weightedLaplacian hf_pot_sm (hw.of_le (by simp)))
    obtain ⟨b, hb_sub, hb_img⟩ :=
      TauCeti.exists_contDiffBump_extChartAt_subset (I := I) (isOpen_lt continuous_const hD_cont)
        hpos_w
    obtain ⟨v, hv_sm, hv_cpct, hv_supp, hv_eq⟩ :=
      TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x₀)
        (b.contDiff : ContDiff ℝ ∞ (b : E → ℝ)) (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (extChartAt I x₀ x₀) b.rOut)
          (b.support_eq ▸ ball_subset_closedBall)) (b.tsupport_eq ▸ hb_sub)
    have hv_x₀ : v x₀ = 1 := by
      have hsrc := mem_extChartAt_source (I := I) x₀
      rw [← (extChartAt I x₀).left_inv hsrc, hv_eq _ ((extChartAt I x₀).map_source hsrc)]
      exact b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    have hint_nn : ∀ y : M, 0 ≤ v y *
        (P.generator w y - TauCeti.Manifold.weightedLaplacian I f_pot w y) * ρ' y := fun y ↦ by
      by_cases hy : y ∈ tsupport v
      · obtain ⟨z, hz, rfl⟩ := b.tsupport_eq ▸ hv_supp hy
        have hvy : 0 ≤ v ((extChartAt I x₀).symm z) := by rw [hv_eq z (hb_sub hz)]; exact b.nonneg
        exact mul_nonneg (mul_nonneg hvy (hb_img ⟨z, hz, rfl⟩).le) (hρ'_pos _).le
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
    have hint_cont : Continuous (fun y ↦
        v y * (P.generator w y - TauCeti.Manifold.weightedLaplacian I f_pot w y) * ρ' y) :=
      (hv_sm.continuous.mul hD_cont).mul hρ'_sm.continuous
    have hpt0 := congrFun ((hint_cont.ae_eq_iff_eq (TauCeti.riemannianVolume I M)
      continuous_zero).mp ((integral_eq_zero_iff_of_nonneg hint_nn
        (hint_cont.integrable_of_hasCompactSupport hv_cpct.mul_right.mul_right)).mp
        (hzero_int w v hw hv_sm hv_cpct))) x₀
    rw [Pi.zero_apply, hv_x₀, one_mul] at hpt0
    exact (mul_pos hpos_w (hρ'_pos x₀)).ne' hpt0
  refine le_antisymm (hle_zero hu) ?_
  have hneg := hle_zero (w := -u) hu.neg
  rw [C.generator_neg hu, Pi.neg_apply,
    TauCeti.Manifold.weightedLaplacian_neg f_pot (hu.of_le (by simp)) x₀] at hneg
  linarith

/-- **Theorem 4.7, Part 2 (weighted Laplacian representation):** for all `u ∈ C^∞(M)` and `x : M`,
`L u(x) = Δ_{-log ρ} u(x)`. -/
theorem generator_eq_weightedLaplacian (hpos : HasPosDefCometric C) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    P.generator u x = TauCeti.Manifold.weightedLaplacian I
      (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) u x :=
  generator_eq_weightedLaplacian_of_density C hpos
    (fun hv hu' hvc huc ↦ C.integral_gamma_eq_neg_integral_mul_generator hv hu' hvc huc)
    ((contMDiff_recoveredMeasureDensity C hpos).of_le (by simp))
    (recoveredMeasureDensity_pos C hpos)
    (measure_eq_withDensity_recoveredMeasureDensity C hpos) hu x

/-- **Theorem 4.7, Part 2 (`\eqref{eq:L-drift}`):** for all `u ∈ C^∞(M)` and `x : M`,
`L u(x) = Δ_g u(x) + ⟨∇ log ρ(x), ∇u(x)⟩_g`. -/
theorem generator_eq_laplaceBeltrami_add_inner_log_density (hpos : HasPosDefCometric C)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    P.generator u x = TauCeti.Manifold.laplaceBeltrami I u x +
      inner ℝ
        (TauCeti.Manifold.mgradient I (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x)
        (TauCeti.Manifold.mgradient I u x) := by
  intro _
  rw [generator_eq_weightedLaplacian C hpos hu x, TauCeti.Manifold.weightedLaplacian_def,
    show TauCeti.Manifold.mgradient I
        (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x =
      -TauCeti.Manifold.mgradient I (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x from
      TauCeti.Manifold.mgradient_neg,
    inner_neg_left, sub_neg_eq_add]

/-- **Identification of the drift vector field (`Z = ∇ log ρ`):** everywhere on `M`,
`driftVectorField C hpos x = mgradient I (Real.log ∘ recoveredMeasureDensity C hpos) x`. -/
theorem driftVectorField_eq_mgradient_log_density (hpos : HasPosDefCometric C) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    driftVectorField C hpos x =
      TauCeti.Manifold.mgradient I (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x := by
  intro _
  exact congrFun (driftVectorField_unique C hpos
    (fun y ↦ TauCeti.Manifold.mgradient I (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y)
    fun {f} hf y ↦ by
      rw [generatorLaplaceDiff_def]; dsimp only
      rw [generator_eq_laplaceBeltrami_add_inner_log_density C hpos hf y]; ring).symm x

/-- **Exact uniqueness of the density for `μ`:** any continuous nonnegative function `ρ'`
satisfying `μ = (riemannianVolume I M).withDensity (ENNReal.ofReal ∘ ρ')` coincides pointwise with
`recoveredMeasureDensity C hpos`. -/
theorem eq_recoveredMeasureDensity_of_withDensity_eq (hpos : HasPosDefCometric C)
    {ρ' : M → ℝ} (hρ'_cont : Continuous ρ') (hρ'_nn : ∀ x, 0 ≤ ρ' x)
    (hμ_eq : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      μ = (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (ρ' x)))
    (x : M) :
    ρ' x = recoveredMeasureDensity C hpos x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  refine eq_of_setLIntegral_ofReal_eq_open (ν := TauCeti.riemannianVolume I M)
    isOpen_univ hρ'_cont.continuousOn
    (contMDiff_recoveredMeasureDensity C hpos).continuous.continuousOn
    (fun y _ ↦ hρ'_nn y) (fun y _ ↦ (recoveredMeasureDensity_pos C hpos y).le)
    (fun V hV _ ↦ ?_) x (mem_univ x)
  rw [← withDensity_apply _ hV.measurableSet, ← withDensity_apply _ hV.measurableSet,
    ← hμ_eq, ← measure_eq_withDensity_recoveredMeasureDensity C hpos]

/-- **Connected-component uniqueness from the generator:** if `ρ' : M → ℝ` is `C^1`, strictly
positive, and represents `P.generator` as `weightedLaplacian I (-Real.log ∘ ρ')`, then the
ratio `ρ' / recoveredMeasureDensity C hpos` is locally constant on `M`. -/
theorem isLocallyConstant_div_recoveredMeasureDensity_of_generator_eq
    (hpos : HasPosDefCometric C) {ρ' : M → ℝ} (hρ'_sm : ContMDiff I 𝓘(ℝ) 1 ρ')
    (hρ'_pos : ∀ x, 0 < ρ' x)
    (hgen : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      P.generator u x = TauCeti.Manifold.weightedLaplacian I (fun y ↦ -Real.log (ρ' y)) u x) :
    IsLocallyConstant (fun x ↦ ρ' x / recoveredMeasureDensity C hpos x) := by
  let _ : RiemannianBundle (TangentSpace I) := ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let ρ := recoveredMeasureDensity C hpos
  have hlog1_sm : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ Real.log (ρ' y)) := fun y ↦
    (Real.contDiffAt_log.2 (hρ'_pos y).ne').comp_contMDiffAt (hρ'_sm y)
  have hlog2_sm : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ Real.log (ρ y)) := fun y ↦
    (Real.contDiffAt_log.2 (recoveredMeasureDensity_pos C hpos y).ne').comp_contMDiffAt
      ((contMDiff_recoveredMeasureDensity C hpos).of_le (by simp) y)
  let ψ : M → ℝ := fun x ↦ Real.log (ρ' x) - Real.log (ρ x)
  have hgrad_eq : (fun y ↦ TauCeti.Manifold.mgradient I (fun z ↦ Real.log (ρ' z)) y) =
      fun y ↦ TauCeti.Manifold.mgradient I (fun z ↦ Real.log (ρ z)) y := by
    have h1 := driftVectorField_unique C hpos
      (fun y ↦ TauCeti.Manifold.mgradient I (fun z ↦ Real.log (ρ' z)) y) fun {u} hu y ↦ by
      rw [generatorLaplaceDiff_def]; dsimp only
      rw [hgen hu y, TauCeti.Manifold.weightedLaplacian_def,
        show TauCeti.Manifold.mgradient I (fun z ↦ -Real.log (ρ' z)) y =
          -TauCeti.Manifold.mgradient I (fun z ↦ Real.log (ρ' z)) y from
          TauCeti.Manifold.mgradient_neg,
        inner_neg_left, sub_neg_eq_add]; ring
    ext y; exact (congrFun h1 y).trans (driftVectorField_eq_mgradient_log_density C hpos y)
  have hmf_zero : ∀ x : M, mfderiv I 𝓘(ℝ) ψ x = 0 := fun x ↦ by
    have hgrad_zero : TauCeti.Manifold.mgradient I ψ x = 0 := by
      change TauCeti.Manifold.mgradient I
        ((fun y ↦ Real.log (ρ' y)) - (fun y ↦ Real.log (ρ y))) x = 0
      rw [sub_eq_add_neg, TauCeti.Manifold.mgradient_add (hlog1_sm.mdifferentiable one_ne_zero)
          (hlog2_sm.mdifferentiable one_ne_zero).neg, Pi.add_apply,
        TauCeti.Manifold.mgradient_neg, congrFun hgrad_eq x, add_neg_cancel]
    have hmv : mvfderiv I ψ x = 0 := TauCeti.Manifold.mgradient_eq_zero_iff.mp hgrad_zero
    ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) hmv
  rw [show (fun x ↦ ρ' x / ρ x) = Real.exp ∘ ψ from funext fun x ↦ ((Real.exp_sub _ _).trans
    (by rw [Real.exp_log (hρ'_pos x), Real.exp_log (recoveredMeasureDensity_pos C hpos x)])).symm]
  exact (((hlog1_sm.sub hlog2_sm).mdifferentiable one_ne_zero).isLocallyConstant_of_mfderiv_eq_zero
    hmf_zero).comp Real.exp

/-- **Connected-component normalization of `ρ'` and `μ'`:** on each connected component
`connectedComponent x`, any `C^1` positive density `ρ'` representing `P.generator` as
`weightedLaplacian I (-Real.log ∘ ρ')` is a positive constant multiple of `recoveredMeasureDensity`,
and `(riemannianVolume I M).withDensity (ENNReal.ofReal ∘ ρ')` is that constant multiple of `μ`
on `connectedComponent x`. -/
theorem connectedComponent_eq_of_generator_eq (hpos : HasPosDefCometric C) {ρ' : M → ℝ}
    (hρ'_sm : ContMDiff I 𝓘(ℝ) 1 ρ') (hρ'_pos : ∀ x, 0 < ρ' x)
    (hgen : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      P.generator u x = TauCeti.Manifold.weightedLaplacian I (fun y ↦ -Real.log (ρ' y)) u x)
    (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (∀ y ∈ connectedComponent x,
      ρ' y = (ρ' x / recoveredMeasureDensity C hpos x) * recoveredMeasureDensity C hpos y) ∧
    ((TauCeti.riemannianVolume I M).withDensity (fun y ↦ ENNReal.ofReal (ρ' y))).restrict
        (connectedComponent x) =
      ENNReal.ofReal (ρ' x / recoveredMeasureDensity C hpos x) •
        μ.restrict (connectedComponent x) := by
  intro _ _
  have hloc := isLocallyConstant_div_recoveredMeasureDensity_of_generator_eq C hpos hρ'_sm hρ'_pos
    hgen
  set c := ρ' x / recoveredMeasureDensity C hpos x
  have hc_pos : 0 < c := div_pos (hρ'_pos x) (recoveredMeasureDensity_pos C hpos x)
  have hy_eq : ∀ y ∈ connectedComponent x, ρ' y = c * recoveredMeasureDensity C hpos y :=
    fun y hy ↦ by
      have hcy :=
        hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
      dsimp only [c]; rw [← hcy, div_mul_cancel₀ _ (recoveredMeasureDensity_pos C hpos y).ne']
  refine ⟨hy_eq, ?_⟩
  have hρ_meas : Measurable (fun y ↦ ENNReal.ofReal (recoveredMeasureDensity C hpos y)) :=
    (ENNReal.continuous_ofReal.comp
      (contMDiff_recoveredMeasureDensity C hpos).continuous).measurable
  have hcc_meas : MeasurableSet (connectedComponent x) := isClosed_connectedComponent.measurableSet
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter hcc_meas), measure_eq_withDensity_recoveredMeasureDensity C hpos,
    withDensity_apply _ (hs.inter hcc_meas), smul_eq_mul, ← lintegral_const_mul _ hρ_meas]
  exact setLIntegral_congr_fun (hs.inter hcc_meas) fun y hy ↦ by
    rw [hy_eq y hy.2, ENNReal.ofReal_mul hc_pos.le]

/-- **Global uniqueness up to a positive multiplicative constant (Theorem 4.7, preconnected case):**
when `[PreconnectedSpace M]`, any `C^1` positive density `ρ'` representing `P.generator` as
`weightedLaplacian I (-Real.log ∘ ρ')` satisfies `ρ' = c * ρ` and
`(riemannianVolume I M).withDensity (ENNReal.ofReal ∘ ρ') = ENNReal.ofReal c • μ` for some
`c > 0`. -/
theorem exists_const_mul_recoveredMeasureDensity_of_preconnected [PreconnectedSpace M]
    (hpos : HasPosDefCometric C) {ρ' : M → ℝ} (hρ'_sm : ContMDiff I 𝓘(ℝ) 1 ρ')
    (hρ'_pos : ∀ x, 0 < ρ' x)
    (hgen : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      P.generator u x = TauCeti.Manifold.weightedLaplacian I (fun y ↦ -Real.log (ρ' y)) u x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∃ c : ℝ, 0 < c ∧ (∀ x : M, ρ' x = c * recoveredMeasureDensity C hpos x) ∧
      (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (ρ' x)) =
        ENNReal.ofReal c • μ := by
  intro _ _
  rcases isEmpty_or_nonempty M with hM | hne
  · refine ⟨1, zero_lt_one, fun x ↦ (hM.false x).elim, ?_⟩
    ext s _; simp [Measure.eq_zero_of_isEmpty]
  · obtain ⟨x₀⟩ := hne
    have hcc := connectedComponent_eq_of_generator_eq C hpos hρ'_sm hρ'_pos hgen x₀
    exact ⟨ρ' x₀ / recoveredMeasureDensity C hpos x₀,
      div_pos (hρ'_pos x₀) (recoveredMeasureDensity_pos C hpos x₀),
      fun x ↦ hcc.1 x (PreconnectedSpace.connectedComponent_eq_univ x₀ ▸ mem_univ x),
      by simpa only [PreconnectedSpace.connectedComponent_eq_univ x₀, Measure.restrict_univ]
        using hcc.2⟩

/-- **Connected-component uniqueness among all smooth positive symmetric measures (Theorem 4.7):**
any smooth positive measure `ν` on `M` satisfying the Dirichlet integration-by-parts identity
`∫ Γ(v, u) dν = - ∫ v L u dν` on `C_c^∞(M)` agrees with a positive constant multiple of `μ` on
each connected component. -/
theorem measure_unique_on_connectedComponent_of_symmetric (hpos : HasPosDefCometric C)
    {ν : Measure M} (hν_pos : IsSmoothPositiveMeasure I ν)
    (hν_ibp : ∀ {v u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → ContMDiff I 𝓘(ℝ) ∞ u →
      HasCompactSupport v → HasCompactSupport u →
      ∫ x, C.gamma v u x ∂ν = -∫ x, v x * P.generator u x ∂ν) (x : M) :
    ∃ c : ℝ, 0 < c ∧
      ν.restrict (connectedComponent x) = ENNReal.ofReal c • μ.restrict (connectedComponent x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let ρ' := densityOfSmoothMeasure C hpos hν_pos
  have hρ'_sm : ContMDiff I 𝓘(ℝ) 1 ρ' :=
    (contMDiff_densityOfSmoothMeasure C hpos hν_pos).of_le (by simp)
  have hρ'_pos : ∀ y, 0 < ρ' y :=
    fun y ↦ chartDensityOfSmooth_pos C hpos hν_pos y (mem_chart_source H y)
  have hν_eq := measure_eq_withDensity_densityOfSmoothMeasure C hpos hν_pos
  refine ⟨ρ' x / recoveredMeasureDensity C hpos x,
    div_pos (hρ'_pos x) (recoveredMeasureDensity_pos C hpos x), ?_⟩
  rw [hν_eq]
  exact (connectedComponent_eq_of_generator_eq C hpos hρ'_sm hρ'_pos
    (fun {u} hu y ↦ generator_eq_weightedLaplacian_of_density C hpos hν_ibp hρ'_sm hρ'_pos hν_eq hu
      y) x).2

/-- **Global uniqueness of the reference measure up to normalization (Theorem 4.7):** when
`[PreconnectedSpace M]`, any smooth positive measure `ν` satisfying the Dirichlet
integration-by-parts identity `∫ Γ(v, u) dν = - ∫ v L u dν` on `C_c^∞(M)` equals
`ENNReal.ofReal c • μ` for some `c > 0`. -/
theorem measure_unique_of_symmetric_of_preconnected [PreconnectedSpace M]
    (hpos : HasPosDefCometric C) {ν : Measure M} (hν_pos : IsSmoothPositiveMeasure I ν)
    (hν_ibp : ∀ {v u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → ContMDiff I 𝓘(ℝ) ∞ u →
      HasCompactSupport v → HasCompactSupport u →
      ∫ x, C.gamma v u x ∂ν = -∫ x, v x * P.generator u x ∂ν) :
    ∃ c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • μ := by
  rcases isEmpty_or_nonempty M with hM | hne
  · refine ⟨1, zero_lt_one, ?_⟩; ext s _; simp [Measure.eq_zero_of_isEmpty]
  · obtain ⟨x₀⟩ := hne
    obtain ⟨c, hc_pos, hcc⟩ :=
      measure_unique_on_connectedComponent_of_symmetric C hpos hν_pos hν_ibp x₀
    exact ⟨c, hc_pos, by
      simpa only [PreconnectedSpace.connectedComponent_eq_univ x₀, Measure.restrict_univ] using hcc⟩

end MeasureRecovery
end Papers.arxiv_2601_17166

end
