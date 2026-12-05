module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.StabilityEnvelope
public import Papers.arxiv_2602_03330.StationarySpectral
public import Papers.arxiv_2602_03330.ExtremalPrinciple
public import Papers.arxiv_2602_03330.Minimizer
public import TauCeti.Analysis.PDE.DirichletProblem
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Elliptic Dirichlet Application with Moving Localized Sources

Formalizes the elliptic Dirichlet reconstruction application (Example 3.4 of `arXiv:2602.03330v2`,
`SIMA__11_.tex`, together with the localized-mollifier instantiation from `arXiv:2602.03330v1`)
under standard Lean axioms:
1. **Schrödinger–Dirichlet $L^2$-to-$H^1_0$ solution operator** (`dirichletForcingL`,
   `injective_dirichletForcing`, `ellipticL2SolutionOp`,
   `isWeakSolutionDirichlet_ellipticL2SolutionOp`, `injective_ellipticL2SolutionOp`,
   `exists_isCoercive_schrodinger_of_isBounded`).
2. **Scaled localized mollifiers and translation $L^2$-norm invariance** (`scaledMollifier`,
   `integral_scaledMollifier`, `interiorMarginSet`, `scaledMollifierLp`, `localizedSourceProfile`,
   `norm_localizedSourceProfile_eq`).
3. **Observable estimate, aggregation operator, fixed-center representation, and optimality**
   (`ellipticObservable`, `norm_ellipticObservable_le`, `aggregationOp`, `ellipticTargetOp`,
   `ellipticRepSystem`, `norm_ellipticRepSystem_S₁_apply_le`, `ellipticTargetCovOp`,
   `ellipticAuxCovOp`, `elliptic_envelope_extremal_principle`,
   `elliptic_minimizer_normalEq_and_uniqueness`,
   `elliptic_minimizer_unique_iff_auxCovOp_ker_eq_bot`,
   `elliptic_coord_minNorm_minimizer_of_mem_range`,
   `elliptic_coord_minNorm_minimizer_eq_moorePenrose`,
   `elliptic_minimizer_normalEq_and_uniqueness_window`).
4. **Counterexample for $\omega$-dependent centers**
   (`exists_counterexample_elliptic_random_centers`), illustrating why fixed deterministic centers
   (or a fixed bounded linear operator as in Example 3.4 of `SIMA__11_.tex`) are required. See
   `README.md#formalization-notes`.

## Source correspondence
* `SIMA__11_.tex` (`arXiv:2602.03330v2`): Section 3, Example 3.4 (and v1 localized-mollifier
  formulation).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_03330
open Filter MeasureTheory Set Topology TopologicalSpace
open TauCeti (HilbertSchmidtOp)
open scoped ENNReal InnerProduct InnerProductSpace lp

/-! ### Part 1: Schrödinger–Dirichlet $L^2$-to-$H^1_0$ solution operator and coercivity -/
section SchrodingerDirichlet
section Operator
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
/-- Shortcut seminormed group instance on $H^{-1}(\mathsf{D})$ to aid operator-norm synthesis. -/
local instance instSeminormedStrongDualW1p0 {ι : Type*} [Fintype ι]
    {μD : Measure (EuclideanSpace ℝ ι)} [μD.IsAddHaarMeasure] {D : Opens (EuclideanSpace ℝ ι)} :
    SeminormedAddCommGroup (StrongDual ℝ (TauCeti.W1p0 μD D 2)) := inferInstance
/-- Shortcut normed space instance on $H^{-1}(\mathsf{D})$ to aid operator-norm synthesis. -/
local instance instNormedSpaceStrongDualW1p0 {ι : Type*} [Fintype ι]
    {μD : Measure (EuclideanSpace ℝ ι)} [μD.IsAddHaarMeasure] {D : Opens (EuclideanSpace ℝ ι)} :
    NormedSpace ℝ (StrongDual ℝ (TauCeti.W1p0 μD D 2)) := inferInstance
section Forcing
variable {ι : Type*} [Fintype ι] (μD : Measure (EuclideanSpace ℝ ι)) [μD.IsAddHaarMeasure]
  (D : Opens (EuclideanSpace ℝ ι))
/-- Continuous linear Dirichlet forcing operator $L^2(\mathsf{D}) \to_L H^{-1}(\mathsf{D})$. -/
def dirichletForcingL :
    Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι))) →L[ℝ] StrongDual ℝ (TauCeti.W1p0 μD D 2) :=
  LinearMap.mkContinuous
    { toFun := TauCeti.PDE.dirichletForcing (mu := μD) (Omega := D)
      map_add' := fun _ _ ↦ by ext v; simp [TauCeti.PDE.dirichletForcing_apply, inner_add_left]
      map_smul' := fun _ _ ↦ by ext v; simp [TauCeti.PDE.dirichletForcing_apply, inner_smul_left] }
    1 fun f ↦ by
      change ‖TauCeti.PDE.dirichletForcing (mu := μD) (Omega := D) f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using TauCeti.PDE.norm_dirichletForcing_le f
@[simp] theorem dirichletForcingL_apply (f : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι)))) :
    dirichletForcingL μD D f = TauCeti.PDE.dirichletForcing (mu := μD) (Omega := D) f := by rfl
theorem norm_dirichletForcingL_le : ‖dirichletForcingL μD D‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Injectivity of `TauCeti.PDE.dirichletForcing` via density of $H^1_0(\mathsf{D})$ in $L^2$. -/
theorem injective_dirichletForcing :
    Function.Injective (TauCeti.PDE.dirichletForcing (mu := μD) (Omega := D)) := by
  intro f₁ f₂ hfg
  have heq : ((innerSL ℝ (f₁ - f₂) : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι))) → ℝ) ∘
        TauCeti.W1p0.valueL (mu := μD) (Omega := D) (p := 2)) =
      (fun _ : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι))) ↦ (0 : ℝ)) ∘
        TauCeti.W1p0.valueL (mu := μD) (Omega := D) (p := 2) := by
    ext v; have hv := DFunLike.congr_fun hfg v
    simp only [Function.comp_apply, innerSL_apply_apply, TauCeti.W1p0.valueL_apply,
      inner_sub_left, ← TauCeti.PDE.dirichletForcing_apply, hv, sub_self]
  have h0 := (TauCeti.W1p0.denseRange_valueL_two (mu := μD) (Omega := D)).equalizer
    (innerSL ℝ (f₁ - f₂)).continuous continuous_const heq
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (congrFun h0 (f₁ - f₂)))
end Forcing
section SolutionOp
variable {ι : Type*} [Fintype ι] {μD : Measure (EuclideanSpace ℝ ι)} [μD.IsAddHaarMeasure]
  {D : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
    (μD.restrict (D : Set (EuclideanSpace ℝ ι))))
  (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) hcoeff))
/-- Bounded $L^2$-to-$H^1_0$ solution operator $G : L^2(\mathsf{D}) \to_L H^1_0(\mathsf{D})$. -/
def ellipticL2SolutionOp :
    Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι))) →L[ℝ] TauCeti.W1p0 μD D 2 :=
  ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    (M₁ := Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι))))
    (M₂ := StrongDual ℝ (TauCeti.W1p0 μD D 2)) (M₃ := TauCeti.W1p0 μD D 2)
    (dirichletGreenOp hcoeff hcoercive) (dirichletForcingL μD D)
@[simp] theorem ellipticL2SolutionOp_apply
    (f : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι)))) : ellipticL2SolutionOp
      hcoeff hcoercive f = dirichletGreenOp hcoeff hcoercive
        (TauCeti.PDE.dirichletForcing (mu := μD) (Omega := D) f) := by rfl
/-- Variational weak-solution identity for `ellipticL2SolutionOp`. -/
theorem isWeakSolutionDirichlet_ellipticL2SolutionOp
    (f : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι)))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (mu := μD) (Omega := D) a b c f
      (ellipticL2SolutionOp hcoeff hcoercive f) := by
  refine (TauCeti.PDE.isWeakSolutionDirichlet_iff (mu := μD) (Omega := D) f _).mpr fun v ↦ ?_
  exact (congrArg (fun u : TauCeti.W1p0 μD D 2 ↦
    TauCeti.PDE.energyFormH1 (mu := μD) (Omega := D) a b c (u : TauCeti.W1p μD D 2)
      (v : TauCeti.W1p μD D 2)) (ellipticL2SolutionOp_apply hcoeff hcoercive f)).trans
    ((energyFormH1_dirichletGreenOp_eq hcoeff hcoercive
      (TauCeti.PDE.dirichletForcing (mu := μD) (Omega := D) f) v).trans
      (TauCeti.PDE.dirichletForcing_apply_eq_setIntegral (mu := μD) (Omega := D) f v))
theorem eq_ellipticL2SolutionOp_of_isWeakSolutionDirichlet
    {f : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ ι)))} {u : TauCeti.W1p0 μD D 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (mu := μD) (Omega := D) a b c f u) :
    u = ellipticL2SolutionOp hcoeff hcoercive f :=
  (TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoercive hu).trans
    (TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoercive
      (isWeakSolutionDirichlet_ellipticL2SolutionOp hcoeff hcoercive f)).symm
/-- Injectivity of the $L^2$-to-$H^1_0$ Dirichlet solution operator $G$. -/
theorem injective_ellipticL2SolutionOp :
    Function.Injective (ellipticL2SolutionOp hcoeff hcoercive) := by
  intro f₁ f₂ hG; apply injective_dirichletForcing μD D; ext v
  have h₁ := (isWeakSolutionDirichlet_ellipticL2SolutionOp hcoeff hcoercive
    f₁).energyFormH1_eq_dirichletForcing v
  have h₂ := (isWeakSolutionDirichlet_ellipticL2SolutionOp hcoeff hcoercive
    f₂).energyFormH1_eq_dirichletForcing v
  exact h₁.symm.trans ((congrArg (fun u : TauCeti.W1p0 μD D 2 ↦
    TauCeti.PDE.energyFormH1 (mu := μD) (Omega := D) a b c (u : TauCeti.W1p μD D 2)
      (v : TauCeti.W1p μD D 2)) hG).trans h₂)
theorem norm_ellipticL2SolutionOp_le :
    ‖ellipticL2SolutionOp hcoeff hcoercive‖ ≤ ‖dirichletGreenOp hcoeff hcoercive‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (ContinuousLinearMap.opNorm_nonneg (dirichletGreenOp hcoeff hcoercive)) fun f ↦
      ((dirichletGreenOp hcoeff hcoercive).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (TauCeti.PDE.norm_dirichletForcing_le f)
          (ContinuousLinearMap.opNorm_nonneg (dirichletGreenOp hcoeff hcoercive)))
theorem norm_ellipticL2SolutionOp_le_inv_of_lower {C : ℝ} (hC : 0 < C)
    (hlower : ∀ w : TauCeti.W1p0 μD D 2, C * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 (mu := μD)
      (Omega := D) a b c (w : TauCeti.W1p μD D 2) (w : TauCeti.W1p μD D 2)) :
    ‖ellipticL2SolutionOp hcoeff hcoercive‖ ≤ C⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hC.le) fun f ↦
    (TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet hC hlower
      (isWeakSolutionDirichlet_ellipticL2SolutionOp hcoeff hcoercive f)).trans_eq
      (div_eq_inv_mul ‖f‖ C)
end SolutionOp
end Operator
section Coercivity
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p
private lemma exists_nonneg_bounded_ae_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : Set α} (hs : MeasurableSet s) {q : α → ℝ} (hq : MemLp q ⊤ (ν.restrict s))
    (hq_nn : ∀ x ∈ s, 0 ≤ q x) :
    ∃ (M : ℝ) (q' : α → ℝ), AEStronglyMeasurable q' (ν.restrict s) ∧ (∀ x ∈ s, 0 ≤ q' x) ∧
      (∀ x ∈ s, ‖q' x‖ ≤ M) ∧ q' =ᵐ[ν.restrict s] q := by
  have htop := eLpNormEssSup_le_eLpNorm_top.trans_lt hq.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup q (ν.restrict s)).toReal
  refine ⟨M, fun x ↦ min (max (q x) 0) M,
    (hq.aestronglyMeasurable.sup aestronglyMeasurable_const).inf aestronglyMeasurable_const,
    fun _ _ ↦ le_min (le_max_right _ _) ENNReal.toReal_nonneg, fun x _ ↦ ?_, ?_⟩
  · rw [Real.norm_of_nonneg (le_min (le_max_right _ _) ENNReal.toReal_nonneg)]
    exact min_le_right _ _
  · filter_upwards [ae_restrict_mem hs,
      ae_le_eLpNormEssSup (f := q) (μ := ν.restrict s)] with x hx h
    have hqx : q x ≤ M := (le_abs_self (q x)).trans
      (by simpa only [Real.norm_eq_abs, toReal_eNorm] using ENNReal.toReal_mono htop.ne h)
    rw [max_eq_left (hq_nn x hx), min_eq_left hqx]
private lemma isCoercive_energyFormH1L0_of_ae_eq {ι : Type*} [Fintype ι]
    (μD : Measure (EuclideanSpace ℝ ι)) [μD.IsAddHaarMeasure] (D : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {c₁ c₂ : EuclideanSpace ℝ ι → ℝ} (hc : c₁ =ᵐ[μD.restrict (D : Set (EuclideanSpace ℝ ι))] c₂)
    (h₁ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c₁ x)) ⊤
      (μD.restrict (D : Set (EuclideanSpace ℝ ι))))
    (hc₁ : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) h₁)) :
    ∃ h₂ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c₂ x)) ⊤
        (μD.restrict (D : Set (EuclideanSpace ℝ ι))),
      IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) h₂) := by
  have h₂ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c₂ x)) ⊤
      (μD.restrict (D : Set (EuclideanSpace ℝ ι))) :=
    h₁.ae_eq (hc.mono fun x hx ↦ by
      change TauCeti.PDE.energyIntegrand (a x) (b x) (c₁ x) =
        TauCeti.PDE.energyIntegrand (a x) (b x) (c₂ x); rw [hx])
  rcases hc₁ with ⟨C, hC, hlow⟩; refine ⟨h₂, C, hC, fun w ↦ (hlow w).trans_eq ?_⟩
  rw [TauCeti.PDE.energyFormH1L0_apply, TauCeti.PDE.energyFormH1L0_apply,
    TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def]
  exact integral_congr_ae (hc.mono fun x hx ↦ by dsimp only; rw [hx])
private lemma exists_isCoercive_of_bounded_nonneg {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin (n + 1))))) {M : ℝ}
    {q' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hq' : AEStronglyMeasurable q' (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hq'_nn : ∀ x ∈ (D : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ q' x)
    (hq'_bd : ∀ x ∈ (D : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖q' x‖ ≤ M) :
    ∃ hcoeff' : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (q' x)) ⊤
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := volume) (Omega := D) hcoeff') := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (D : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hcoeff' := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := D)
    (b := 0) (c := q') (beta := 0) (gamma := M) h1.upper_nonneg aestronglyMeasurable_const
    aestronglyMeasurable_const hq' (fun _ hx η ξ ↦ h1.upper_bound hx η ξ) (fun _ _ ↦ by simp) hq'_bd
  obtain ⟨R, -, hball⟩ := hD.subset_ball_lt 0 0
  exact ⟨hcoeff', TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball
    (Omega := D) h1 aestronglyMeasurable_const aestronglyMeasurable_const hq'
    (beta := 0) (fun _ _ ↦ by simp) (gamma := M) hq'_bd hq'_nn hball (by simp) hcoeff'⟩
/-- Coercivity existence for the Schrödinger–Dirichlet operator $-\Delta + q$ on any bounded open
domain $\mathsf{D} \subset \mathbb{R}^{n+1}$ with $q \in L^\infty(\mathsf{D})$ nonnegative. -/
theorem exists_isCoercive_schrodinger_of_isBounded {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hq_nonneg : ∀ x ∈ (D : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ q x) :
    ∃ hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (q x)) ⊤
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := volume) (Omega := D) hcoeff) := by
  obtain ⟨M, q', hq', hq'_nn, hq'_bd, hq'_ae⟩ :=
    exists_nonneg_bounded_ae_eq D.isOpen.measurableSet hq hq_nonneg
  obtain ⟨hcoeff', hcoerc'⟩ := exists_isCoercive_of_bounded_nonneg hD hq' hq'_nn hq'_bd
  exact isCoercive_energyFormH1L0_of_ae_eq volume D (fun _ ↦ 1) 0 hq'_ae hcoeff' hcoerc'
end Coercivity
end SchrodingerDirichlet

/-! ### Part 2: Scaled localized mollifiers and translation $L^2$-norm identity -/
section ScaledMollifier
variable {m : ℕ} (μD : Measure (EuclideanSpace ℝ (Fin m))) [μD.IsAddHaarMeasure]
  (D : Opens (EuclideanSpace ℝ (Fin m))) {ρ : EuclideanSpace ℝ (Fin m) → ℝ} {δ : ℝ}
/-- Scaled mollifier $\rho_\delta(x) = \delta^{-m} \rho(\delta^{-1} x)$ on $\mathbb{R}^m$. -/
def scaledMollifier (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ℝ := δ ^ (-(m : ℤ)) * ρ (δ⁻¹ • x)
@[simp] theorem scaledMollifier_apply (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : scaledMollifier ρ δ x = δ ^ (-(m : ℤ)) * ρ (δ⁻¹ • x) := by rfl
theorem continuous_scaledMollifier (hρ : Continuous ρ) (δ : ℝ) : Continuous (scaledMollifier ρ δ) :=
  continuous_const.mul (hρ.comp (continuous_id.const_smul δ⁻¹))
/-- Support localization: $\mathrm{tsupport}\,\rho_\delta \subseteq \overline{B}(0, \delta)$. -/
theorem tsupport_scaledMollifier_subset (hδ : 0 < δ) (hball : tsupport ρ ⊆ Metric.closedBall 0 1) :
    tsupport (scaledMollifier ρ δ) ⊆ Metric.closedBall 0 δ := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, scaledMollifier_apply] at hx
  have hn : ‖δ⁻¹ • x‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hball (subset_tsupport ρ (Function.mem_support.mpr (right_ne_zero_of_mul hx)))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] at hn
  rw [Metric.mem_closedBall, dist_zero_right]; simpa only [mul_one] using (inv_mul_le_iff₀ hδ).mp hn
theorem hasCompactSupport_scaledMollifier (hδ : 0 < δ) (hsupp : HasCompactSupport ρ) :
    HasCompactSupport (scaledMollifier ρ δ) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hsub : Function.support (scaledMollifier ρ δ) ⊆ Metric.closedBall 0 (δ * max R 0) := by
    intro x hx; rw [Function.mem_support, scaledMollifier_apply] at hx
    have hρx := hR (subset_tsupport ρ (Function.mem_support.mpr (right_ne_zero_of_mul hx)))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] at hρx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((inv_mul_le_iff₀ hδ).mp hρx).trans (mul_le_mul_of_nonneg_left (le_max_left R 0) hδ.le)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (δ * max R 0)).of_isClosed_subset
    isClosed_closure (closure_minimal hsub Metric.isClosed_closedBall)
/-- Mass conservation under rescaling: $\int \rho_\delta\,d\mu_D = \int \rho\,d\mu_D$. -/
theorem integral_scaledMollifier (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hδ : 0 < δ) :
    (∫ x, scaledMollifier ρ δ x ∂μD) = ∫ x, ρ x ∂μD := by
  simp_rw [scaledMollifier_apply, integral_const_mul]
  rw [μD.integral_comp_smul_of_nonneg ρ δ⁻¹ (hR := inv_nonneg.mpr hδ.le), finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  have hc : δ ^ (-(m : ℤ)) * ((δ⁻¹ ^ m)⁻¹ : ℝ) = 1 := by
    rw [inv_pow, inv_inv, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hδ.ne')]
  rw [hc, one_mul]
theorem integral_scaledMollifier_eq_one (hδ : 0 < δ) (hInt : ∫ x, ρ x ∂μD = 1) :
    (∫ x, scaledMollifier ρ δ x ∂μD) = 1 := (integral_scaledMollifier μD ρ hδ).trans hInt
/-- Interior margin set $\mathsf{D}_\delta = \{x \mid \overline{B}(x, \delta) \subseteq D\}$. -/
def interiorMarginSet (D : Opens (EuclideanSpace ℝ (Fin m))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := {x | Metric.closedBall x δ ⊆ (D : Set _)}
@[simp, grind =] theorem mem_interiorMarginSet_iff {D : Opens (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ interiorMarginSet D δ ↔ Metric.closedBall x δ ⊆ (D : Set _) := by rfl
theorem mem_domain_of_mem_interiorMarginSet {D : Opens (EuclideanSpace ℝ (Fin m))} (hδ : 0 ≤ δ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ interiorMarginSet D δ) : x ∈ D :=
  hx (Metric.mem_closedBall_self hδ)
private lemma memLp_scaledMollifier (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
    (p : ℝ≥0∞) : MemLp (scaledMollifier ρ δ) p μD :=
  (continuous_scaledMollifier hρ δ).memLp_of_hasCompactSupport
    (hasCompactSupport_scaledMollifier hδ hsupp)
private lemma memLp_scaledMollifier_sub_restrict (hδ : 0 < δ) (hρ : Continuous ρ)
    (hsupp : HasCompactSupport ρ) (ξ : EuclideanSpace ℝ (Fin m)) (p : ℝ≥0∞) :
    MemLp (fun x ↦ scaledMollifier ρ δ (x - ξ)) p (μD.restrict (D : Set _)) := by
  simpa only [Function.comp_def, sub_eq_add_neg] using ((memLp_scaledMollifier μD hδ hρ hsupp
    p).comp_measurePreserving (measurePreserving_add_right μD (-ξ))).restrict (D : Set _)
/-- Full-space $L^2(\mathbb{R}^m)$ element associated with $\rho_\delta$. -/
def scaledMollifierLp (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ) : Lp ℝ 2 μD :=
  (memLp_scaledMollifier μD hδ hρ hsupp 2).toLp (scaledMollifier ρ δ)
theorem scaledMollifierLp_ae (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ) :
    ∀ᵐ x ∂μD, scaledMollifierLp μD hδ hρ hsupp x = scaledMollifier ρ δ x :=
  (memLp_scaledMollifier μD hδ hρ hsupp 2).coeFn_toLp
/-- Translated localized source profile $g_\xi(x) = \rho_\delta(x - \xi)$ in $L^2(\mathsf{D})$. -/
def localizedSourceProfile (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
    (ξ : EuclideanSpace ℝ (Fin m)) : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ (Fin m)))) :=
  (memLp_scaledMollifier_sub_restrict μD D hδ hρ hsupp ξ 2).toLp fun x ↦ scaledMollifier ρ δ (x - ξ)
theorem localizedSourceProfile_ae (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
    (ξ : EuclideanSpace ℝ (Fin m)) : ∀ᵐ x ∂μD.restrict (D : Set (EuclideanSpace ℝ (Fin m))),
      localizedSourceProfile μD D hδ hρ hsupp ξ x = scaledMollifier ρ δ (x - ξ) :=
  (memLp_scaledMollifier_sub_restrict μD D hδ hρ hsupp ξ 2).coeFn_toLp
/-- Translation $L^2$-norm identity:
$\|g_\xi\|_{L^2(\mathsf{D})} = \|\rho_\delta\|_{L^2(\mathbb{R}^m)}$ on $\mathsf{D}_\delta$. -/
theorem norm_localizedSourceProfile_eq (hδ : 0 < δ) (hρ : Continuous ρ)
    (hsupp : HasCompactSupport ρ) (hball : tsupport ρ ⊆ Metric.closedBall 0 1)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ interiorMarginSet D δ) :
    ‖localizedSourceProfile μD D hδ hρ hsupp ξ‖ = ‖scaledMollifierLp μD hδ hρ hsupp‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  have hL : (∫ x, ⟪localizedSourceProfile μD D hδ hρ hsupp ξ x,
        localizedSourceProfile μD D hδ hρ hsupp ξ x⟫_ℝ ∂μD.restrict (D : Set _)) =
      ∫ x in (D : Set _), (scaledMollifier ρ δ (x - ξ)) ^ 2 ∂μD :=
    integral_congr_ae ((localizedSourceProfile_ae μD D hδ hρ hsupp ξ).mono fun x hx ↦ by
      dsimp only; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  have hR : (∫ x, ⟪scaledMollifierLp μD hδ hρ hsupp x, scaledMollifierLp μD hδ hρ hsupp x⟫_ℝ
        ∂μD) = ∫ x, (scaledMollifier ρ δ x) ^ 2 ∂μD :=
    integral_congr_ae ((scaledMollifierLp_ae μD hδ hρ hsupp).mono fun x hx ↦ by
      dsimp only; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  have hcompl : ∀ x, x ∉ (D : Set _) → (scaledMollifier ρ δ (x - ξ)) ^ 2 = 0 := fun x hxD ↦ by
    have h0 : scaledMollifier ρ δ (x - ξ) = 0 := by
      by_contra hne
      have ht := tsupport_scaledMollifier_subset hδ hball
        (subset_tsupport _ (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at ht
      exact hxD (hξ (Metric.mem_closedBall.mpr ht))
    rw [h0, sq, mul_zero]
  rw [hL, hR, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact integral_sub_right_eq_self (fun y ↦ (scaledMollifier ρ δ y) ^ 2) ξ
end ScaledMollifier

/-! ### Part 3: Observable bound, aggregation operator, and fixed-center representation system -/
section ObservableAndRepresentation
section MovingAndAggregation
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
variable {Ω Ho H V₂ : Type*} {m d : ℕ} (μD : Measure (EuclideanSpace ℝ (Fin m)))
  [μD.IsAddHaarMeasure] (D : Opens (EuclideanSpace ℝ (Fin m)))
  (G : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ (Fin m)))) →L[ℝ] TauCeti.W1p0 μD D 2)
  (ℓ : StrongDual ℝ (TauCeti.W1p0 μD D 2)) {ρ : EuclideanSpace ℝ (Fin m) → ℝ} {δ : ℝ}
  (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
/-- Spatial PDE state $z(\omega) = G\big(\sum_{j=1}^d w_j(\omega)\, g_j(\omega)\big)$. -/
def ellipticState (ξ : Ω → Fin d → EuclideanSpace ℝ (Fin m)) (w : Ω → Fin d → ℝ) (ω : Ω) :
    TauCeti.W1p0 μD D 2 :=
  G (∑ j : Fin d, w ω j • localizedSourceProfile μD D hδ hρ hsupp (ξ ω j))
theorem dual_ellipticState_eq (ξ : Ω → Fin d → EuclideanSpace ℝ (Fin m)) (w : Ω → Fin d → ℝ)
    (ω : Ω) : ℓ (ellipticState μD D G hδ hρ hsupp ξ w ω) =
      ∑ j : Fin d, ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ ω j))) * w ω j := by
  dsimp only [ellipticState]; rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
/-- Hilbert-space observable $F_A(\omega) = \sum_{j=1}^d \ell(G g_j(\omega)) \cdot u_j(\omega)$. -/
def ellipticObservable [NormedAddCommGroup Ho] [NormedSpace ℝ Ho]
    (ξ : Ω → Fin d → EuclideanSpace ℝ (Fin m)) (u : Ω → WithLp 2 (Fin d → Ho)) (ω : Ω) : Ho :=
  ∑ j : Fin d, ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ ω j))) • u ω j
@[simp] theorem ellipticObservable_apply [NormedAddCommGroup Ho] [NormedSpace ℝ Ho]
    (ξ : Ω → Fin d → EuclideanSpace ℝ (Fin m)) (u : Ω → WithLp 2 (Fin d → Ho)) (ω : Ω) :
    ellipticObservable μD D G ℓ hδ hρ hsupp ξ u ω =
      ∑ j : Fin d, ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ ω j))) • u ω j := by rfl
/-- Fiberwise observable norm estimate for localized elliptic sources. -/
theorem norm_ellipticObservable_le [NormedAddCommGroup Ho] [NormedSpace ℝ Ho]
    (hball : tsupport ρ ⊆ Metric.closedBall 0 1) {ξ : Ω → Fin d → EuclideanSpace ℝ (Fin m)}
    (u : Ω → WithLp 2 (Fin d → Ho)) {ω : Ω} (hξ : ∀ j : Fin d, ξ ω j ∈ interiorMarginSet D δ) :
    ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ u ω‖ ≤
      ‖ℓ‖ * ‖G‖ * ‖scaledMollifierLp μD hδ hρ hsupp‖ * ∑ j : Fin d, ‖u ω j‖ := by
  rw [ellipticObservable_apply, Finset.mul_sum]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (u ω j))
  calc ‖ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ ω j)))‖
      ≤ ‖ℓ‖ * ‖G (localizedSourceProfile μD D hδ hρ hsupp (ξ ω j))‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (‖G‖ * ‖localizedSourceProfile μD D hδ hρ hsupp (ξ ω j)‖) :=
        mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg ℓ)
    _ = ‖ℓ‖ * ‖G‖ * ‖scaledMollifierLp μD hδ hρ hsupp‖ := by
        rw [norm_localizedSourceProfile_eq μD D hδ hρ hsupp hball (hξ j), mul_assoc]
/-- Bounded linear aggregation operator $\Psi(U) = \sum_{j=1}^d \alpha_j \Phi_j(U_j)$. -/
def aggregationOp [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (α : Fin d → ℝ) (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) : WithLp 2 (Fin d → Ho) →L[ℝ] V₂ :=
  ∑ j : Fin d, α j • (Φ j).comp (coordProj Ho d j)
@[simp] theorem aggregationOp_apply [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (α : Fin d → ℝ) (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) (U : WithLp 2 (Fin d → Ho)) :
    aggregationOp α Φ U = ∑ j : Fin d, α j • Φ j (U j) := by
  change (∑ j : Fin d, α j • (Φ j).comp (coordProj Ho d j)) U = _
  rw [FunLike.coe_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Pi.smul_apply, FunLike.coe_smul, ContinuousLinearMap.comp_apply, coordProj_apply]
/-- Fixed-center target operator $\mathcal{S}_1 : \mathbb{H}_o^d \to_L \mathbb{H}_o$. -/
def ellipticTargetOp (Ho : Type*) [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m)) : WithLp 2 (Fin d → Ho) →L[ℝ] Ho :=
  ∑ j : Fin d, ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ j))) • coordProj Ho d j
@[simp] theorem ellipticTargetOp_apply (Ho : Type*) [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (U : WithLp 2 (Fin d → Ho)) :
    ellipticTargetOp μD D G ℓ hδ hρ hsupp Ho ξ U =
      ∑ j : Fin d, ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ j))) • U j := by
  change (∑ j : Fin d,
    ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (ξ j))) • coordProj Ho d j) U = _
  rw [FunLike.coe_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Pi.smul_apply, FunLike.coe_smul, coordProj_apply]

section RepSystem
variable [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
/-- Fixed-center elliptic `RepresentationSystem` $(\mathcal{S}_1, \mathcal{S}_2, J)$ for the
localized-mollifier elliptic model (cf. Example 3.4 of `SIMA__11_.tex`, `arXiv:2602.03330v2`). -/
def ellipticRepSystem (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (α : Fin d → ℝ)
    (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) (J : V₂ →L[ℝ] StrongDual ℝ H) :
    RepresentationSystem Ho H V₂ d :=
  ⟨ellipticTargetOp μD D G ℓ hδ hρ hsupp Ho ξ, aggregationOp α Φ, J⟩
@[simp] theorem ellipticRepSystem_S₁ (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (α : Fin d → ℝ)
    (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) (J : V₂ →L[ℝ] StrongDual ℝ H) :
    (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J).S₁ =
      ellipticTargetOp μD D G ℓ hδ hρ hsupp Ho ξ := by rfl
@[simp] theorem ellipticRepSystem_S₂ (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (α : Fin d → ℝ)
    (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) (J : V₂ →L[ℝ] StrongDual ℝ H) :
    (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J).S₂ = aggregationOp α Φ := by rfl
@[simp] theorem ellipticRepSystem_J (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (α : Fin d → ℝ)
    (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) (J : V₂ →L[ℝ] StrongDual ℝ H) :
    (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J).J = J := by rfl
/-- Target-operator norm bound on `ellipticRepSystem`. -/
theorem norm_ellipticRepSystem_S₁_apply_le (hball : tsupport ρ ⊆ Metric.closedBall 0 1)
    {ξ : Fin d → EuclideanSpace ℝ (Fin m)} (hξ : ∀ j : Fin d, ξ j ∈ interiorMarginSet D δ)
    (α : Fin d → ℝ) (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂) (J : V₂ →L[ℝ] StrongDual ℝ H)
    (U : WithLp 2 (Fin d → Ho)) :
    ‖(ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J).S₁ U‖ ≤
      ‖ℓ‖ * ‖G‖ * ‖scaledMollifierLp μD hδ hρ hsupp‖ * ∑ j : Fin d, ‖U j‖ := by
  rw [ellipticRepSystem_S₁, ellipticTargetOp_apply,
    ← ellipticObservable_apply μD D G ℓ hδ hρ hsupp (fun _ : PUnit.{1} ↦ ξ)
      (fun _ : PUnit.{1} ↦ U) PUnit.unit]
  exact norm_ellipticObservable_le μD D G ℓ hδ hρ hsupp hball (fun _ : PUnit.{1} ↦ U) hξ
end RepSystem
end MovingAndAggregation
section ExtremalAndMinimizer
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
open scoped InnerProductSpace.StrongDual
open InnerProductSpace.StrongDual (hilbertBasis)
private lemma ker_evalAuxOp_eq_bot_iff_ker_covOp_auxOut {Ω Ho H V₂ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
    [Nontrivial Ho] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}
    (sys : RepresentationSystem Ho H V₂ d) (A xi0 : SourceSpace Ω Ho μ d) :
    (evalAuxOp μ sys A xi0).ker = ⊥ ↔ (MeasureTheory.covOp μ (auxOut μ sys A xi0)).ker = ⊥ := by
  let X := auxOut μ sys A xi0
  refine ⟨fun hker ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_,
    fun hker ↦ (Submodule.eq_bot_iff _).mpr fun T hT ↦ ?_⟩
  · change MeasureTheory.covOp μ X x = 0 at hx
    obtain ⟨y, hy⟩ := exists_ne (0 : Ho); let T := HilbertSchmidtOp.rankOne (𝕜 := ℝ) x y
    have hq : ‖evalAuxOp μ sys A xi0 T‖ ^ 2 = ‖y‖ ^ 2 * ⟪x, MeasureTheory.covOp μ X x⟫_ℝ := by
      rw [← quadForm_self_eq_norm_sq, quadForm_eq_integral, MeasureTheory.inner_covOp_self,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [T, HilbertSchmidtOp.toContinuousLinearMap_rankOne,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hx, inner_zero_right, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hq
    have hn : ‖T‖ = 0 := by rw [(Submodule.eq_bot_iff _).mp hker T hq, norm_zero]
    rw [HilbertSchmidtOp.norm_rankOne, mul_eq_zero] at hn
    exact norm_eq_zero.mp (hn.resolve_right (norm_ne_zero_iff.mpr hy))
  · change evalAuxOp μ sys A xi0 T = 0 at hT
    have hae : ∀ᵐ ω ∂μ, T.toContinuousLinearMap (X ω) = 0 := by
      filter_upwards [evalAuxOp_ae μ sys A xi0 T, hT ▸ Lp.coeFn_zero Ho 2 μ] with _ h1 h2
      exact h1.symm.trans h2
    have hAdj : T.toContinuousLinearMap.adjoint = 0 := by
      refine ContinuousLinearMap.ext fun y ↦ (Submodule.eq_bot_iff _).mp hker _ ?_
      change MeasureTheory.covOp μ X (T.toContinuousLinearMap.adjoint y) = 0
      refine ext_inner_left ℝ fun w ↦ ?_
      rw [inner_zero_right, MeasureTheory.covOp_def, MeasureTheory.inner_secondMomentOp]
      refine (integral_congr_ae (hae.mono fun ω hω ↦ ?_)).trans (integral_zero Ω ℝ)
      change ⟪w, X ω⟫_ℝ * ⟪X ω, T.toContinuousLinearMap.adjoint y⟫_ℝ = 0
      rw [ContinuousLinearMap.adjoint_inner_right, hω, inner_zero_left, mul_zero]
    have hclm : T.toContinuousLinearMap = 0 := by
      rw [← ContinuousLinearMap.adjoint_adjoint T.toContinuousLinearMap, hAdj, map_zero]
    exact TauCeti.OperatorGauge.Carrier.ext hclm
variable {Ω Ho H V₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {m d : ℕ}
  (μD : Measure (EuclideanSpace ℝ (Fin m))) [μD.IsAddHaarMeasure]
  (D : Opens (EuclideanSpace ℝ (Fin m)))
  (G : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ (Fin m)))) →L[ℝ] TauCeti.W1p0 μD D 2)
  (ℓ : StrongDual ℝ (TauCeti.W1p0 μD D 2)) {ρ : EuclideanSpace ℝ (Fin m) → ℝ} {δ : ℝ}
  (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
  (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (α : Fin d → ℝ) (Φ : ∀ _ : Fin d, Ho →L[ℝ] V₂)
  (J : V₂ →L[ℝ] StrongDual ℝ H)
/-- Induced target covariance operator $K_A^{YY} = \int_\Omega Y^A \otimes Y^A \, d\mu$. -/
def ellipticTargetCovOp (A : SourceSpace Ω Ho μ d) : Ho →L[ℝ] Ho :=
  MeasureTheory.covOp μ (targetOut μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0)
/-- Induced auxiliary covariance operator $K_A^{XX} = \int_\Omega X^A \otimes X^A \, d\mu$. -/
def ellipticAuxCovOp (A : SourceSpace Ω Ho μ d) : StrongDual ℝ H →L[ℝ] StrongDual ℝ H :=
  MeasureTheory.covOp μ (auxOut μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0)
theorem ellipticTargetCovOp_eq_comp (A : SourceSpace Ω Ho μ d) :
    ellipticTargetCovOp μ μD D G ℓ hδ hρ hsupp ξ α Φ J A =
      (ellipticTargetOp μD D G ℓ hδ hρ hsupp Ho ξ).comp
        ((MeasureTheory.covOp μ A).comp (ellipticTargetOp μD D G ℓ hδ hρ hsupp Ho ξ).adjoint) := by
  dsimp only [ellipticTargetCovOp]
  rw [targetOut_def, add_zero, MeasureTheory.covOp_compLp, ellipticRepSystem_S₁]
theorem ellipticAuxCovOp_eq_comp (A : SourceSpace Ω Ho μ d) :
    ellipticAuxCovOp μ μD D G ℓ hδ hρ hsupp ξ α Φ J A =
      (J.comp (aggregationOp α Φ)).comp
        ((MeasureTheory.covOp μ A).comp (J.comp (aggregationOp α Φ)).adjoint) := by
  dsimp only [ellipticAuxCovOp]
  rw [auxOut_def, add_zero, MeasureTheory.covOp_compLp, RepresentationSystem.auxOp_def,
    ellipticRepSystem_J, ellipticRepSystem_S₂]
/-- **Envelope Extremal Principle for the elliptic Dirichlet model** (cf. Example 3.4 of
`SIMA__11_.tex`, `arXiv:2602.03330v2`). -/
theorem elliptic_envelope_extremal_principle [SeparableSpace Ho]
    {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d}
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    let sys := ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J
    sSup ((fun A' ↦ costFunctional μ sys A' 0 T) '' stabilitySet μ A 𝒜) =
      costFunctional μ sys A 0 T :=
  envelope_extremal_principle μ _ T hA (isAdmissibleBaseline_zero μ (closure 𝒜))
theorem elliptic_envelope_extremal_principle_of_mem [SeparableSpace Ho]
    {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d} (hA : A ∈ 𝒜)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    let sys := ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J
    sSup ((fun A' ↦ costFunctional μ sys A' 0 T) '' stabilitySet μ A 𝒜) =
      costFunctional μ sys A 0 T :=
  envelope_extremal_principle_of_mem μ _ T hA (isAdmissibleBaseline_zero μ (closure 𝒜))
/-- Normal-equation optimality and $\ker(\Gamma) = \{0\}$ uniqueness characterization
(cf. Theorem 3.1 and Example 3.4 of `SIMA__11_.tex`), without requiring `[Nontrivial Ho]` or
closed range. -/
theorem elliptic_minimizer_normalEq_and_uniqueness [SeparableSpace Ho]
    {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d}
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    let sys := ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J
    (IsCostMinimizer μ sys A 0 T₀ ↔ normalOpDual μ sys A 0 T₀ = crossDual μ sys A 0) ∧
      (IsEnvelopeCostMinimizer μ sys 𝒜 A (fun _ ↦ 0) T₀ ↔
        normalOpDual μ sys A 0 T₀ = crossDual μ sys A 0) ∧
      (normalOpDual μ sys A 0 T₀ = crossDual μ sys A 0 →
        (((∀ T, IsCostMinimizer μ sys A 0 T → T = T₀) ↔ (evalAuxOp μ sys A 0).ker = ⊥) ∧
          ((ellipticAuxCovOp μ μD D G ℓ hδ hρ hsupp ξ α Φ J A).ker = ⊥ →
            ∀ T, IsCostMinimizer μ sys A 0 T → T = T₀))) := by
  intro sys; refine ⟨isCostMinimizer_iff_normalEq μ sys A 0 T₀,
    isEnvelopeCostMinimizer_iff_normalEq μ sys hA (isAdmissibleBaseline_zero μ (closure 𝒜)) T₀,
    fun hnorm ↦ ?_⟩
  have huniq := unique_isCostMinimizer_iff μ sys A 0 hnorm
  refine ⟨huniq, fun hker ↦ huniq.mpr ((Submodule.eq_bot_iff _).mpr fun T hT ↦ ?_)⟩
  change evalAuxOp μ sys A 0 T = 0 at hT
  have hae : ∀ᵐ ω ∂μ, T.toContinuousLinearMap (auxOut μ sys A 0 ω) = 0 := by
    filter_upwards [evalAuxOp_ae μ sys A 0 T, hT ▸ Lp.coeFn_zero Ho 2 μ] with _ h1 h2
    exact h1.symm.trans h2
  have hAdj : T.toContinuousLinearMap.adjoint = 0 := by
    refine ContinuousLinearMap.ext fun y ↦ (Submodule.eq_bot_iff _).mp hker _ ?_
    change ellipticAuxCovOp μ μD D G ℓ hδ hρ hsupp ξ α Φ J A (T.toContinuousLinearMap.adjoint y) = 0
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [inner_zero_right, ellipticAuxCovOp, MeasureTheory.covOp_def,
      MeasureTheory.inner_secondMomentOp]
    refine (integral_congr_ae (hae.mono fun ω hω ↦ ?_)).trans (integral_zero Ω ℝ)
    change ⟪w, auxOut μ sys A 0 ω⟫_ℝ * ⟪auxOut μ sys A 0 ω, T.toContinuousLinearMap.adjoint y⟫_ℝ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, hω, inner_zero_left, mul_zero]
  have hclm : T.toContinuousLinearMap = 0 := by
    rw [← ContinuousLinearMap.adjoint_adjoint T.toContinuousLinearMap, hAdj, map_zero]
  exact TauCeti.OperatorGauge.Carrier.ext hclm
/-- Uniqueness equivalence with $\ker(K_A^{XX}) = \{0\}$ under `[Nontrivial Ho]`
(cf. Theorem 3.1 of `SIMA__11_.tex`). -/
theorem elliptic_minimizer_unique_iff_auxCovOp_ker_eq_bot [Nontrivial Ho]
    (A : SourceSpace Ω Ho μ d) {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho}
    (hnorm : normalOpDual μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0 T₀ =
      crossDual μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0) :
    (∀ T, IsCostMinimizer μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0 T → T = T₀) ↔
      (ellipticAuxCovOp μ μD D G ℓ hδ hρ hsupp ξ α Φ J A).ker = ⊥ :=
  (unique_isCostMinimizer_iff μ _ A 0 hnorm).trans
    (ker_evalAuxOp_eq_bot_iff_ker_covOp_auxOut μ _ A 0)
/-- Range-solvable minimal-norm coordinate minimizer without requiring closed range
(cf. Corollary 3.2(iii) of `SIMA__11_.tex`). -/
theorem elliptic_coord_minNorm_minimizer_of_mem_range {ιo ιH : Type*}
    (A : SourceSpace Ω Ho μ d) (bHo : HilbertBasis ιo ℝ Ho) (bH : HilbertBasis ιH ℝ H)
    (hrange : crossDual μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0 ∈
      Set.range (normalOpDual μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0)) :
    let sys := ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J
    let Φop := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
    ∃! T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho,
      IsCostMinimizer μ sys A 0 T₀ ∧ (∀ T, IsCostMinimizer μ sys A 0 T → ‖T₀‖ ≤ ‖T‖) ∧
        coordCovOp μ sys A 0 bHo bH (Φop T₀) = coordRHS μ sys A 0 bHo bH ∧
        Φop T₀ ∈ (coordCovOp μ sys A 0 bHo bH).kerᗮ ∧
        (∀ v, coordCovOp μ sys A 0 bHo bH v = coordRHS μ sys A 0 bHo bH → ‖Φop T₀‖ ≤ ‖v‖) ∧
        Summable (fun p : ιo × ιH ↦ |Φop T₀ p| ^ 2) ∧
        ∀ x : StrongDual ℝ H, HasSum (fun p : ιo × ιH ↦ (Φop T₀ p * x (bH p.2)) • bHo p.1)
          (T₀.toContinuousLinearMap x) := by
  intro sys Φop
  obtain ⟨T₀, ⟨hmin, hminNorm⟩, huniq⟩ :=
    existsUnique_minNorm_minimizer_of_mem_range μ sys A 0 hrange
  obtain ⟨hsol, horth, hmin_coord, -, hsum, hhasSum⟩ :=
    coord_minNorm_minimizer_of_mem_range μ sys A 0 bHo bH hmin hminNorm
  exact ⟨T₀, ⟨hmin, hminNorm, hsol, horth, hmin_coord, hsum, hhasSum⟩,
    fun T ⟨hT, hTnorm, _⟩ ↦ huniq T ⟨hT, hTnorm⟩⟩
/-- Closed-range Moore–Penrose coordinate minimizer (cf. Corollary 3.2(iii) of `SIMA__11_.tex`). -/
theorem elliptic_coord_minNorm_minimizer_eq_moorePenrose {ιo ιH : Type*}
    (A : SourceSpace Ω Ho μ d) (bHo : HilbertBasis ιo ℝ Ho) (bH : HilbertBasis ιH ℝ H)
    (hrange : crossDual μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0 ∈
      Set.range (normalOpDual μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0))
    (hClosed : IsClosed ((coordCovOp μ (ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J) A 0
      bHo bH).range : Set ℓ²(ιo × ιH, ℝ))) :
    let sys := ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J
    ∃! T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho,
      IsCostMinimizer μ sys A 0 T₀ ∧ (∀ T, IsCostMinimizer μ sys A 0 T → ‖T₀‖ ≤ ‖T‖) ∧
        HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T₀ =
          (coordCovOp μ sys A 0 bHo bH).moorePenrose hClosed (coordRHS μ sys A 0 bHo bH) := by
  intro sys; obtain ⟨T₀, ⟨hmin, hminNorm⟩, huniq⟩ :=
    existsUnique_minNorm_minimizer_of_mem_range μ sys A 0 hrange
  exact ⟨T₀, ⟨hmin, hminNorm,
    coord_minNorm_minimizer_eq_moorePenrose μ sys A 0 bHo bH hClosed hmin hminNorm⟩,
    fun T ⟨hT, hTnorm, _⟩ ↦ huniq T ⟨hT, hTnorm⟩⟩
end ExtremalAndMinimizer

section WindowedMinimizer
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
open scoped InnerProductSpace.StrongDual

/-- Windowed specialization $\mathbb{H}_o = L^2([t_1, t_2]; \mathbb{R})$ with $t_1 < t_2$,
deriving `[Nontrivial Ho]` internally for full uniqueness equivalence
($\iff \ker K_A^{XX} = \{0\}$). -/
theorem elliptic_minimizer_normalEq_and_uniqueness_window {Ω H V₂ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {m d : ℕ}
    (μD : Measure (EuclideanSpace ℝ (Fin m))) [μD.IsAddHaarMeasure]
    (D : Opens (EuclideanSpace ℝ (Fin m)))
    (G : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ (Fin m)))) →L[ℝ] TauCeti.W1p0 μD D 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 μD D 2)) {ρ : EuclideanSpace ℝ (Fin m) → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
    (ξ : Fin d → EuclideanSpace ℝ (Fin m)) (α : Fin d → ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (Φ : ∀ _ : Fin d, WindowSpace t₁ t₂ →L[ℝ] V₂)
    (J : V₂ →L[ℝ] StrongDual ℝ H) {𝒜 : Set (SourceSpace Ω (WindowSpace t₁ t₂) μ d)}
    {A : SourceSpace Ω (WindowSpace t₁ t₂) μ d}
    (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) (WindowSpace t₁ t₂)) :
    let sys := ellipticRepSystem μD D G ℓ hδ hρ hsupp ξ α Φ J
    (IsCostMinimizer μ sys A 0 T₀ ↔ normalOpDual μ sys A 0 T₀ = crossDual μ sys A 0) ∧
      (IsEnvelopeCostMinimizer μ sys 𝒜 A (fun _ ↦ 0) T₀ ↔
        normalOpDual μ sys A 0 T₀ = crossDual μ sys A 0) ∧
      (normalOpDual μ sys A 0 T₀ = crossDual μ sys A 0 →
        (((∀ T, IsCostMinimizer μ sys A 0 T → T = T₀) ↔ (evalAuxOp μ sys A 0).ker = ⊥) ∧
          ((∀ T, IsCostMinimizer μ sys A 0 T → T = T₀) ↔
            (ellipticAuxCovOp μ μD D G ℓ hδ hρ hsupp ξ α Φ J A).ker = ⊥))) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hsep : SeparableSpace (WindowSpace t₁ t₂) := inferInstance
  have hnontriv : Nontrivial (WindowSpace t₁ t₂) := by
    let hm : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc t₁ t₂)) := memLp_const 1
    let e₀ : WindowSpace t₁ t₂ := hm.toLp (fun _ : ℝ ↦ (1 : ℝ))
    have he₀ : ‖e₀‖ ^ 2 = t₂ - t₁ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (∫ t, ⟪e₀ t, e₀ t⟫_ℝ ∂volume.restrict (Set.Icc t₁ t₂)) =
          ∫ _ in Set.Icc t₁ t₂, (1 : ℝ) :=
        integral_congr_ae (hm.coeFn_toLp.mono fun t ht' ↦ by
          change ⟪e₀ t, e₀ t⟫_ℝ = 1; rw [ht']; simp)
      rw [hae, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le ht.le]
    refine ⟨⟨e₀, 0, fun h0 ↦ ?_⟩⟩
    rw [h0, norm_zero] at he₀; linarith
  intro sys
  have hbase := elliptic_minimizer_normalEq_and_uniqueness μ μD D G ℓ hδ hρ hsupp ξ α Φ J hA T₀
  exact ⟨hbase.1, hbase.2.1, fun hnorm ↦
    ⟨(hbase.2.2 hnorm).1, elliptic_minimizer_unique_iff_auxCovOp_ker_eq_bot
      μ μD D G ℓ hδ hρ hsupp ξ α Φ J A hnorm⟩⟩
end WindowedMinimizer
end ObservableAndRepresentation

/-! ### Part 4: Counterexample for random ($\omega$-dependent) centers -/
section SourceErrataCounterexample
private lemma isCoercive_to_w1p0Normed {ι : Type*} [Fintype ι]
    (μD : Measure (EuclideanSpace ℝ ι)) [μD.IsAddHaarMeasure] (D : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : EuclideanSpace ℝ ι → ℝ) (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x)
      (c x)) ⊤ (μD.restrict (D : Set (EuclideanSpace ℝ ι))))
    (h : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) hcoeff)) :
    @IsCoercive (TauCeti.W1p0 μD D 2) TauCeti.W1p0.instNormedAddCommGroup.toSeminormedAddCommGroup
      TauCeti.W1p0.instInnerProductSpace.toNormedSpace
      (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) hcoeff) := h
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
private lemma errata_laplacian_coercive (D : Opens (EuclideanSpace ℝ (Fin 1)))
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∃ hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 1)))),
      IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := volume) (Omega := D) hcoeff) := by
  obtain ⟨hc, h0⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := 0) (Omega := D) hD
  exact ⟨hc, isCoercive_to_w1p0Normed volume D (fun _ ↦ 1) 0 0 hc h0⟩
private lemma exists_strongDual_zero_and_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {vp vm : V} (hvm : vm ≠ 0) (hind : ∀ c : ℝ, vp ≠ c • vm) :
    ∃ ℓ : StrongDual ℝ V, ℓ vm = 0 ∧ 0 < ℓ vp := by
  let c : ℝ := ⟪vm, vp⟫_ℝ / ‖vm‖ ^ 2; let w : V := vp - c • vm
  have horth : ⟪w, vm⟫_ℝ = 0 := by
    dsimp only [w, c]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hvm)),
      real_inner_comm vp vm, sub_self]
  have hpos : 0 < ⟪w, vp⟫_ℝ := by
    rw [show vp = w + c • vm from (sub_add_cancel vp (c • vm)).symm, inner_add_right,
      inner_smul_right, horth, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun hw0 ↦ hind c (sub_eq_zero.mp hw0))
  exact ⟨innerSL ℝ w, horth, hpos⟩
private abbrev boolHalf : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
private lemma isProbabilityMeasure_bool_half : IsProbabilityMeasure boolHalf := ⟨by
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite Set.univ Set.finite_univ,
    Set.Finite.toFinset_univ, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma memLp_bool_half {G : Type*} [NormedAddCommGroup G] (f : Bool → G) :
    MemLp f 2 boolHalf := by
  have := isProbabilityMeasure_bool_half; exact (memLp_top_of_bound (by fun_prop)
    (max ‖f false‖ ‖f true‖) (Eventually.of_forall fun b ↦ by cases b <;> simp)).mono_exponent
    le_top
private lemma ae_all_bool_half {p : Bool → Prop} (h : ∀ᵐ ω ∂boolHalf, p ω) (ω : Bool) : p ω := by
  by_contra hnot; have hc0 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  have h1 : boolHalf {ω} = (2 : ℝ≥0∞)⁻¹ := by
    rw [boolHalf, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  exact hc0 (le_antisymm (ae_iff.mp h ▸
    le_of_eq_of_le h1.symm (measure_mono (Set.singleton_subset_iff.mpr hnot))) zero_le)
private lemma integral_bool_half (g : Bool → ℝ) :
    (∫ b : Bool, g b ∂boolHalf) = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := by
  have := isProbabilityMeasure_bool_half
  rw [integral_fintype (μ := boolHalf) Integrable.of_finite, Fintype.sum_bool, add_comm]
  have hμ (b : Bool) : boolHalf.real {b} = 1 / 2 := by
    rw [measureReal_def, boolHalf, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      ENNReal.toReal_inv]; norm_num
  simp only [hμ, smul_eq_mul]
private lemma bool_random_center_risk_gap {Ho : Type*}
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
    (μD : Measure (EuclideanSpace ℝ (Fin 1))) [μD.IsAddHaarMeasure]
    (D : Opens (EuclideanSpace ℝ (Fin 1)))
    (G : Lp ℝ 2 (μD.restrict (D : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ] TauCeti.W1p0 μD D 2)
    {ρ : EuclideanSpace ℝ (Fin 1) → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ : Continuous ρ)
    (hsupp : HasCompactSupport ρ) (pp pm : EuclideanSpace ℝ (Fin 1))
    (ℓ : StrongDual ℝ (TauCeti.W1p0 μD D 2))
    (hℓ_neg : ℓ (G (localizedSourceProfile μD D hδ hρ hsupp pm)) = 0)
    (hℓ_pos : 0 < ℓ (G (localizedSourceProfile μD D hδ hρ hsupp pp)))
    {e₀ : Ho} (he₀ : ‖e₀‖ ^ 2 = 1) :
    let ξ : Bool → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun ω _ ↦ cond ω pp pm
    ∃ A A' : SourceSpace Bool Ho boolHalf 1,
      MeasureTheory.covOp boolHalf A' = MeasureTheory.covOp boolHalf A ∧
        A' ∈ stabilitySet boolHalf A {A, A'} ∧
        (∫ ω, ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A ω‖ ^ 2 ∂boolHalf) <
          ∫ ω, ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A' ω‖ ^ 2 ∂boolHalf := by
  intro ξ; let cp : ℝ := ℓ (G (localizedSourceProfile μD D hδ hρ hsupp pp))
  let u₀ : WithLp 2 (Fin 1 → Ho) := coordEmbed Ho 1 0 e₀
  let fA : Bool → WithLp 2 (Fin 1 → Ho) := fun ω ↦ cond ω 0 u₀
  let fA' : Bool → WithLp 2 (Fin 1 → Ho) := fun ω ↦ cond ω u₀ 0
  let A : SourceSpace Bool Ho boolHalf 1 := (memLp_bool_half fA).toLp fA
  let A' : SourceSpace Bool Ho boolHalf 1 := (memLp_bool_half fA').toLp fA'
  have hA : ∀ ω, A ω = fA ω := ae_all_bool_half (MemLp.coeFn_toLp _)
  have hA' : ∀ ω, A' ω = fA' ω := ae_all_bool_half (MemLp.coeFn_toLp _)
  have hcov : MeasureTheory.covOp boolHalf A' = MeasureTheory.covOp boolHalf A := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
    rw [MeasureTheory.covOp_def, MeasureTheory.covOp_def, MeasureTheory.inner_secondMomentOp,
      MeasureTheory.inner_secondMomentOp]; simp_rw [hA, hA']
    rw [integral_bool_half, integral_bool_half]; simp [fA, fA']
  have hobs (B : SourceSpace Bool Ho boolHalf 1) (ω : Bool) :
      ellipticObservable μD D G ℓ hδ hρ hsupp ξ B ω =
        ℓ (G (localizedSourceProfile μD D hδ hρ hsupp (cond ω pp pm))) • B ω 0 :=
    (ellipticObservable_apply μD D G ℓ hδ hρ hsupp ξ B ω).trans (Fin.sum_univ_one _)
  have hFA : ∀ ω, ellipticObservable μD D G ℓ hδ hρ hsupp ξ A ω = 0 := fun ω ↦ by
    rw [hobs, hA]; cases ω <;> simp [fA, hℓ_neg]
  have hFA'_f : ellipticObservable μD D G ℓ hδ hρ hsupp ξ A' false = 0 := by
    rw [hobs, hA']; simp [fA']
  have hFA'_t : ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A' true‖ ^ 2 = cp ^ 2 := by
    rw [hobs, hA']; dsimp only [fA', Bool.cond_true]
    rw [coordEmbed_apply_self Ho 1 0 e₀, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₀, mul_one]
  have hrA : (∫ ω, ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A ω‖ ^ 2 ∂boolHalf) = 0 := by
    rw [integral_bool_half, hFA false, hFA true, norm_zero]; ring
  have hrA' : (∫ ω, ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A' ω‖ ^ 2 ∂boolHalf) =
      (1 / 2 : ℝ) * cp ^ 2 := by
    rw [integral_bool_half, hFA'_f, hFA'_t, norm_zero]; ring
  exact ⟨A, A', hcov, (mem_stabilitySet_iff boolHalf).mpr ⟨Or.inr rfl, fun _ ↦ by rw [hcov]⟩,
    by linarith [hrA, hrA', mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos hℓ_pos)]⟩
private lemma errata_bump_profiles (D : Opens (EuclideanSpace ℝ (Fin 1)))
    (hD : (D : Set (EuclideanSpace ℝ (Fin 1))) = Metric.ball 0 4) :
    let hδ : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
    let pp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let pm : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ),
      let g := localizedSourceProfile volume D hδ hρ hsupp
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧ tsupport ρ ⊆ Metric.closedBall 0 1 ∧ (∫ x, ρ x) = 1 ∧
        (∀ ω (_ : Fin 1), cond ω pp pm ∈ interiorMarginSet D (1 / 2)) ∧
        g pp ≠ 0 ∧ g pm ≠ 0 ∧ (∀ c : ℝ, g pp ≠ c • g pm) ∧ LinearIndependent ℝ ![g pp, g pm] := by
  intro hδ pp pm
  let b0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := b0.normed volume
  have hρ : Continuous ρ := b0.continuous_normed
  have hsupp : HasCompactSupport ρ := b0.hasCompactSupport_normed
  have hball : tsupport ρ ⊆ Metric.closedBall 0 1 := b0.tsupport_normed_eq.le
  have hInt : (∫ x, ρ x) = 1 := b0.integral_normed
  have hξ : ∀ ω (_ : Fin 1), cond ω pp pm ∈ interiorMarginSet D (1 / 2) := fun ω _ y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy; rw [hD, Metric.mem_ball, dist_zero_right]
    have hc : ‖cond ω pp pm‖ = 1 := by cases ω <;> simp [pp, pm]
    linarith [norm_le_insert' y (cond ω pp pm)]
  let g := localizedSourceProfile volume D hδ hρ hsupp
  have hρδ_ne : scaledMollifierLp volume hδ hρ hsupp ≠ 0 := fun h0 ↦ by
    have hae0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        scaledMollifier ρ (1 / 2) x = 0 := by
      filter_upwards [scaledMollifierLp_ae volume hδ hρ hsupp,
        h0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))] with _ h1 h2
      exact h1.symm.trans h2
    linarith [(integral_congr_ae hae0).trans (integral_zero _ ℝ),
      integral_scaledMollifier_eq_one volume hδ hInt]
  have hg_ne (ω : Bool) : g (cond ω pp pm) ≠ 0 := fun h0 ↦ hρδ_ne (norm_eq_zero.mp <|
    (norm_localizedSourceProfile_eq volume D hδ hρ hsupp hball (hξ ω 0)).symm.trans
      ((congrArg norm h0).trans norm_zero))
  have horth : ⟪g pp, g pm⟫_ℝ = 0 := by
    rw [L2.inner_def]; refine (integral_congr_ae ?_).trans (integral_zero _ ℝ)
    filter_upwards [localizedSourceProfile_ae volume D hδ hρ hsupp pp,
      localizedSourceProfile_ae volume D hδ hρ hsupp pm] with x hxp hxm
    change ⟪g pp x, g pm x⟫_ℝ = 0; rw [hxp, hxm, RCLike.inner_apply, RCLike.conj_to_real]
    by_contra hmul
    have h₁ := tsupport_scaledMollifier_subset hδ hball
      (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hmul)))
    have h₂ := tsupport_scaledMollifier_subset hδ hball
      (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hmul)))
    rw [Metric.mem_closedBall, dist_zero_right] at h₁ h₂
    have hc₁ : |x 0 - 1| ≤ 1 / 2 := by
      simpa [pp, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - pp) 0).trans h₁
    have hc₂ : |x 0 - (-1)| ≤ 1 / 2 := by
      simpa [pm, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - pm) 0).trans h₂
    linarith [(abs_le.mp hc₁).1, (abs_le.mp hc₂).2]
  have hind : ∀ c : ℝ, g pp ≠ c • g pm := fun c hc ↦ hg_ne true (inner_self_eq_zero.mp <| by
    conv_rhs => rw [← mul_zero c, ← horth]
    rw [← inner_smul_right, ← hc]; rfl)
  exact ⟨ρ, hρ, hsupp, b0.contDiff_normed, hball, hInt, hξ, hg_ne true, hg_ne false, hind,
    linearIndependent_fin2.mpr ⟨hg_ne false, fun c hc ↦ hind c hc.symm⟩⟩
private lemma errata_unit_L2_Icc :
    SeparableSpace (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      ∃ e₀ : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)), ‖e₀‖ ^ 2 = 1 := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hm : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := memLp_const 1
  let e₀ : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := hm.toLp (fun _ : ℝ ↦ (1 : ℝ))
  refine ⟨inferInstance, e₀, ?_⟩; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (∫ t, ⟪e₀ t, e₀ t⟫_ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
    integral_congr_ae (hm.coeFn_toLp.mono fun t ht ↦ by change ⟪e₀ t, e₀ t⟫_ℝ = 1; rw [ht]; simp)
  rw [hae, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le zero_le_one]
  norm_num
private lemma exists_counterexample_of_haar (Ho : Type*)
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
    (μD : Measure (EuclideanSpace ℝ (Fin 1))) [μD.IsAddHaarMeasure]
    (D : Opens (EuclideanSpace ℝ (Fin 1))) (hUnit : SeparableSpace Ho ∧ ∃ e₀ : Ho, ‖e₀‖ ^ 2 = 1)
    (hLap : ∃ hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
          ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
          (μD.restrict (D : Set (EuclideanSpace ℝ (Fin 1)))),
        IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) hcoeff))
    (hBump :
      let hδ : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
      let pp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      let pm : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
      ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ),
        let g := localizedSourceProfile μD D hδ hρ hsupp
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧ tsupport ρ ⊆ Metric.closedBall 0 1 ∧ (∫ x, ρ x ∂μD) = 1 ∧
          (∀ ω (_ : Fin 1), cond ω pp pm ∈ interiorMarginSet D (1 / 2)) ∧
          g pp ≠ 0 ∧ g pm ≠ 0 ∧ (∀ c : ℝ, g pp ≠ c • g pm) ∧ LinearIndependent ℝ ![g pp, g pm]) :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    ∃ (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
          ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
          (μD.restrict (D : Set (EuclideanSpace ℝ (Fin 1)))))
      (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μD) (Omega := D) hcoeff))
      (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
      (ℓ : StrongDual ℝ (TauCeti.W1p0 μD D 2))
      (ξ : Bool → Fin 1 → EuclideanSpace ℝ (Fin 1)) (A A' : SourceSpace Bool Ho μ 1),
      let hδ : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
      let G := ellipticL2SolutionOp hcoeff hcoercive
      let g := localizedSourceProfile μD D hδ hρ hsupp
      IsProbabilityMeasure μ ∧ SeparableSpace Ho ∧
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧ tsupport ρ ⊆ Metric.closedBall 0 1 ∧ (∫ x, ρ x ∂μD) = 1 ∧
        (∀ ω j, ξ ω j ∈ interiorMarginSet D (1 / 2)) ∧
        g (ξ true 0) ≠ 0 ∧ LinearIndependent ℝ ![g (ξ true 0), g (ξ false 0)] ∧
        MeasureTheory.covOp μ A' = MeasureTheory.covOp μ A ∧ A' ∈ stabilitySet μ A {A, A'} ∧
        (∫ ω, ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A ω‖ ^ 2 ∂μ) <
          ∫ ω, ‖ellipticObservable μD D G ℓ hδ hρ hsupp ξ A' ω‖ ^ 2 ∂μ := by
  intro μ; obtain ⟨hsep, e₀, he₀⟩ := hUnit; obtain ⟨hcoeff, hcoercive⟩ := hLap
  obtain ⟨ρ, hρ, hsupp, hsmooth, hball, hInt, hξ, hgp_ne, hgm_ne, hind_g, hlin⟩ := hBump
  have hδ : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
  let pp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let pm : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  have hG := injective_ellipticL2SolutionOp hcoeff hcoercive
  obtain ⟨ℓ, hℓ_neg, hℓ_pos⟩ := exists_strongDual_zero_and_pos
    (vp := ellipticL2SolutionOp hcoeff hcoercive (localizedSourceProfile μD D hδ hρ hsupp pp))
    (vm := ellipticL2SolutionOp hcoeff hcoercive (localizedSourceProfile μD D hδ hρ hsupp pm))
    (fun h0 ↦ hgm_ne (hG (h0.trans (map_zero _).symm)))
    (fun r hr ↦ hind_g r (hG (hr.trans (map_smul _ r _).symm)))
  obtain ⟨A, A', hcov, hstab, hgap⟩ := bool_random_center_risk_gap μD D
    (ellipticL2SolutionOp hcoeff hcoercive) hδ hρ hsupp pp pm ℓ hℓ_neg hℓ_pos he₀
  refine ⟨hcoeff, hcoercive, ρ, hρ, hsupp, ℓ, fun ω _ ↦ cond ω pp pm, A, A', ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  exact ⟨isProbabilityMeasure_bool_half, hsep, hsmooth, hball, hInt, hξ, hgp_ne, hlin, hcov,
    hstab, hgap⟩
/-- Counterexample for $\omega$-dependent localized source centers (v1 Example 3.3, superseded by
the fixed-operator formulation in Example 3.4 of `arXiv:2602.03330v2`): on
$\mathsf{D} = B(0, 4) \subset \mathbb{R}^1$ with $-\Delta z = f$ ($q = 0$), normalized smooth bump
$\rho \in C_c^\infty(\mathbb{R}^1)$, $\delta = 1/2$, uniform $(\mathrm{Bool}, \mu)$, $d = 1$, and
$\mathbb{H}_o = L^2([0, 1]; \mathbb{R})$, centers $\xi_1(\mathrm{true}) = 1$,
$\xi_1(\mathrm{false}) = -1$ yield linearly independent $g_+, g_-$ and sources $A, A'$ with
$\Sigma_{A'} = \Sigma_A$ whose observable risk satisfies
$\int_\Omega \|F_{A'}(\omega)\|_{\mathbb{H}_o}^2\,d\mu >
\int_\Omega \|F_A(\omega)\|_{\mathbb{H}_o}^2\,d\mu$. -/
theorem exists_counterexample_elliptic_random_centers :
    let D : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let Ho : Type := Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    ∃ (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
          ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 1)))))
      (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := volume) (Omega := D) hcoeff))
      (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (hρ : Continuous ρ) (hsupp : HasCompactSupport ρ)
      (ℓ : StrongDual ℝ (TauCeti.W1p0 volume D 2))
      (ξ : Bool → Fin 1 → EuclideanSpace ℝ (Fin 1)) (A A' : SourceSpace Bool Ho μ 1),
      let hδ : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two
      let G := ellipticL2SolutionOp hcoeff hcoercive
      let g := localizedSourceProfile volume D hδ hρ hsupp
      IsProbabilityMeasure μ ∧ SeparableSpace Ho ∧
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧ tsupport ρ ⊆ Metric.closedBall 0 1 ∧ (∫ x, ρ x) = 1 ∧
        (∀ ω j, ξ ω j ∈ interiorMarginSet D (1 / 2)) ∧
        g (ξ true 0) ≠ 0 ∧ LinearIndependent ℝ ![g (ξ true 0), g (ξ false 0)] ∧
        MeasureTheory.covOp μ A' = MeasureTheory.covOp μ A ∧ A' ∈ stabilitySet μ A {A, A'} ∧
        (∫ ω, ‖ellipticObservable volume D G ℓ hδ hρ hsupp ξ A ω‖ ^ 2 ∂μ) <
          ∫ ω, ‖ellipticObservable volume D G ℓ hδ hρ hsupp ξ A' ω‖ ^ 2 ∂μ := by
  intro D
  exact exists_counterexample_of_haar (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) volume D
    errata_unit_L2_Icc (errata_laplacian_coercive D Metric.isBounded_ball)
    (errata_bump_profiles D rfl)
end SourceErrataCounterexample
end Papers.arxiv_2602_03330
end
