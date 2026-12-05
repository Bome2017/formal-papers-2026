module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2609_37584.ElasticSetting

import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Reduced Elastic Energy, Dissipation, Time-Derivative FTC, and Energy Change

Variational formulation of the quasistatic elasto-plastic problem: elastic energy `Ecal`,
dissipation potential `Dcal` and constrained dissipation `DcalI`, Lax--Milgram displacement
minimization `reducedMinimizer`, reduced elastic energy `Jcal`, stress `stress`, zero-load energy
`J0`, fundamental theorem of calculus for `Jcal`, Lemma 2.9 (`energyChange_eq`), and Remark 2.10
(`self_mem_stepMinimizers_iff_stress`).

## Main declarations

* `ElastoPlasticity.elasticEnergyValue`, `ElastoPlasticity.Ecal`,
  `ElastoPlasticity.Dcal`, `ElastoPlasticity.DcalI`.
* `ElastoPlasticity.reducedMinimizer`, `ElastoPlasticity.Jcal`, `ElastoPlasticity.stress`,
  `ElastoPlasticity.zeroForceMinimizer`, `ElastoPlasticity.J0`.
* `ElastoPlasticity.energyTimeDeriv`, `ElastoPlasticity.Jcal_sub_eq_integral`,
  `ElastoPlasticity.continuousOn_reducedMinimizer`, `ElastoPlasticity.continuousOn_Jcal`.
* `ElastoPlasticity.Fcal`, `ElastoPlasticity.energyChange_eq`,
  `ElastoPlasticity.stepMinimizers`, `ElastoPlasticity.self_mem_stepMinimizers_iff_stress`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`) Section 2
(`\eqref{eq:1}`--`\eqref{eq:2}`, lines 526--540, 556--562, and Lemma 2.9--Remark 2.10 on
lines 891--936).

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_37584.ElastoPlasticity

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval NNReal

/-! ### Energy, Dissipation, Reduced Problem, FTC, and Energy Change -/

section EnergyAndReduced

/-- Finite elastic potential `∫_Ω (1/2) ℂ(e(u) - p) : (e(u) - p) - f(t) · u dx`. -/
def elasticEnergyValue {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) : ℝ :=
  let e := symmStrainLp S.Ω u - toSymMatrixLp S.Ω p
  (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) e, e⟫_ℝ -
    ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL u⟫_ℝ

/-- Definitional unfolding of `elasticEnergyValue`. -/
theorem elasticEnergyValue_def {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) :
    elasticEnergyValue S t u p =
      (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
        (symmStrainLp S.Ω u - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω u - toSymMatrixLp S.Ω p⟫_ℝ -
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL u⟫_ℝ := by rfl

/-- Total elastic energy functional `Ecal : [0, T] × H¹(Ω; ℝ^n) × P → ℝ ∪ {∞}`. -/
def Ecal {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) : EReal := by
  classical
  exact if u - S.g t ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ then
    (elasticEnergyValue S t u p : EReal)
  else
    ⊤

/-- Evaluation of `Ecal` on admissible displacements `u - g(t) ∈ H¹_Γ(Ω; ℝ^n)`. -/
@[simp]
theorem Ecal_of_mem {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {u : TauCeti.PDE.SobolevH1Vec S.Ω} (p : PlasticitySpace S.Ω)
    (hu : u - S.g t ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ) :
    Ecal S t u p = (elasticEnergyValue S t u p : EReal) := by
  rw [Ecal]; split_ifs <;> [rfl; contradiction]

/-- Evaluation of `Ecal` off admissible displacements. -/
@[simp]
theorem Ecal_of_not_mem {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {u : TauCeti.PDE.SobolevH1Vec S.Ω} (p : PlasticitySpace S.Ω)
    (hu : u - S.g t ∉ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ) :
    Ecal S t u p = ⊤ := by
  rw [Ecal]; split_ifs <;> [contradiction; rfl]

/-- Integrability of `x ↦ |q(x)|_K` on `S.Ω` for any `q ∈ PlasticitySpace S.Ω`. -/
theorem integrable_supportGauge {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    Integrable (fun x ↦ supportGauge S.K (q x))
      (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    S.isFiniteMeasure
  obtain ⟨R, _, hlin, _⟩ := supportGauge_lipschitz S.K
  refine (((Lp.memLp q).integrable one_le_two).norm.const_mul R).mono'
    ((continuous_supportGauge S.K).comp_aestronglyMeasurable (Lp.aestronglyMeasurable q)) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (supportGauge_nonneg S.K (q x))]
    exact hlin (q x)

/-- Dissipation potential `Dcal(q) = ∫_Ω |q(x)|_K dx`. -/
def Dcal {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) : ℝ :=
  ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), supportGauge S.K (q x)

/-- Definitional unfolding of `Dcal`. -/
theorem Dcal_def {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    Dcal S q = ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), supportGauge S.K (q x) := by rfl

/-- Nonnegativity of `Dcal`. -/
theorem Dcal_nonneg {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    0 ≤ Dcal S q :=
  integral_nonneg fun x ↦ supportGauge_nonneg S.K (q x)

/-- `Dcal 0 = 0`. -/
@[simp]
theorem Dcal_zero {n : ℕ} (S : ElastoPlasticSystem n) : Dcal S 0 = 0 := by
  rw [Dcal_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (SymDevMatrix n) 2
    (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  rw [hx, Pi.zero_apply, supportGauge_zero]; rfl

/-- Evenness of `Dcal`. -/
@[simp]
theorem Dcal_neg {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    Dcal S (-q) = Dcal S q := by
  rw [Dcal_def, Dcal_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg q] with x hx
  rw [hx, Pi.neg_apply, supportGauge_neg]

/-- Subadditivity of `Dcal`. -/
theorem Dcal_add_le {n : ℕ} (S : ElastoPlasticSystem n) (q₁ q₂ : PlasticitySpace S.Ω) :
    Dcal S (q₁ + q₂) ≤ Dcal S q₁ + Dcal S q₂ := by
  rw [Dcal_def, Dcal_def, Dcal_def,
    ← integral_add (integrable_supportGauge S q₁) (integrable_supportGauge S q₂)]
  refine integral_mono_ae (integrable_supportGauge S (q₁ + q₂))
    ((integrable_supportGauge S q₁).add (integrable_supportGauge S q₂)) ?_
  filter_upwards [Lp.coeFn_add q₁ q₂] with x hx
  rw [hx, Pi.add_apply]
  exact supportGauge_add_le S.K (q₁ x) (q₂ x)

/-- Evaluation of `Dcal` for the unit-ball yield set: `Dcal S q = ∫_Ω ‖q(x)‖ dx`. -/
theorem Dcal_eq_integral_norm_of_unitBall {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : S.K = unitBallYieldSet n) (q : PlasticitySpace S.Ω) :
    Dcal S q = ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), ‖q x‖ := by
  rw [Dcal_def, hK]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    supportGauge_unitBallYieldSet n (q x))

/-- Strict positivity of `Dcal` on nonzero increments when `S.K = unitBallYieldSet n`. -/
theorem Dcal_pos_of_ne_zero_unitBall {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : S.K = unitBallYieldSet n) {q : PlasticitySpace S.Ω} (hq : q ≠ 0) :
    0 < Dcal S q := by
  have hfin : IsFiniteMeasure (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    S.isFiniteMeasure
  refine lt_of_le_of_ne (Dcal_nonneg S q) (fun h0 ↦ hq ?_)
  rw [Dcal_eq_integral_norm_of_unitBall S hK q, eq_comm] at h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ norm_nonneg (q x))
    ((Lp.memLp q).integrable one_le_two).norm).mp h0
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero (SymDevMatrix n) 2
    (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx h0x
  rw [h0x, Pi.zero_apply]
  exact norm_eq_zero.mp hx

/-- Constrained dissipation potential `Dcal_I(q) = Dcal(q)` if `q ∈ I`, else `∞`. -/
def DcalI {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) : EReal := by
  classical
  exact if q ∈ S.I then (Dcal S q : EReal) else ⊤

/-- `DcalI` on admissible increments. -/
@[simp]
theorem DcalI_of_mem {n : ℕ} (S : ElastoPlasticSystem n) {q : PlasticitySpace S.Ω}
    (hq : q ∈ S.I) : DcalI S q = (Dcal S q : EReal) := by
  rw [DcalI]; split_ifs <;> [rfl; contradiction]

/-- `DcalI` off admissible increments. -/
@[simp]
theorem DcalI_of_not_mem {n : ℕ} (S : ElastoPlasticSystem n) {q : PlasticitySpace S.Ω}
    (hq : q ∉ S.I) : DcalI S q = ⊤ := by
  rw [DcalI]; split_ifs <;> [contradiction; rfl]

/-- `DcalI 0 = 0`. -/
@[simp]
theorem DcalI_zero {n : ℕ} (S : ElastoPlasticSystem n) : DcalI S 0 = 0 := by
  rw [DcalI_of_mem S S.hI_zero, Dcal_zero, EReal.coe_zero]

/-- Nonnegativity of `DcalI`. -/
theorem DcalI_nonneg {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    0 ≤ DcalI S q := by
  by_cases hq : q ∈ S.I
  · rw [DcalI_of_mem S hq]; exact EReal.coe_nonneg.mpr (Dcal_nonneg S q)
  · rw [DcalI_of_not_mem S hq]; exact le_top

private lemma quad_add_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT : ∀ a b : H, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ) (a b : H) :
    (1 / 2 : ℝ) * ⟪T (a + b), a + b⟫_ℝ =
      (1 / 2 : ℝ) * ⟪T a, a⟫_ℝ + ⟪T a, b⟫_ℝ + (1 / 2 : ℝ) * ⟪T b, b⟫_ℝ := by
  have hsymm : ⟪T b, a⟫_ℝ = ⟪T a, b⟫_ℝ := by rw [hT, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm]
  ring

private lemma real_sq_eq_zero_of_mul_le {c x : ℝ} (hc : 0 < c) (h : c * x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (sq_nonneg x))

private lemma real_euler_deriv_alg (a₁ a₂ b₁ b₂ d : ℝ) (h : a₂ = b₂) :
    (a₁ + a₂) - (d + (b₁ + b₂)) = a₁ - d - b₁ := by linarith

private lemma real_el_uniq_alg (a b c d : ℝ) (h : a + b - c = d) : b = d - a + c := by
  linarith

private def lpInnerBilinL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun c y ↦ by rw [RingHom.id_apply, inner_smul_right, smul_eq_mul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ
        rw [inner_smul_left, conj_trivial] }
    1 fun x y ↦ by
      change ‖⟪x, y⟫_ℝ‖ ≤ 1 * ‖x‖ * ‖y‖
      rw [one_mul, Real.norm_eq_abs]
      exact abs_real_inner_le_norm x y

private lemma lp_sym_inner_add_right {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a b c : Lp (SymMatrix n) 2 μ) : ⟪a, b + c⟫_ℝ = ⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ :=
  inner_add_right a b c

private lemma lp_sym_inner_smul_right {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (a b : Lp (SymMatrix n) 2 μ) : ⟪a, r • b⟫_ℝ = r * ⟪a, b⟫_ℝ :=
  inner_smul_right a b r

private lemma lp_sym_inner_add_left {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a b c : Lp (SymMatrix n) 2 μ) : ⟪a + b, c⟫_ℝ = ⟪a, c⟫_ℝ + ⟪b, c⟫_ℝ :=
  inner_add_left a b c

private lemma lp_sym_inner_sub_left {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a b c : Lp (SymMatrix n) 2 μ) : ⟪a - b, c⟫_ℝ = ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ :=
  inner_sub_left a b c

private lemma lp_sym_inner_smul_left {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (a b : Lp (SymMatrix n) 2 μ) : ⟪r • a, b⟫_ℝ = r * ⟪a, b⟫_ℝ := by
  rw [inner_smul_left, conj_trivial]

private lemma vec_inner_add_right {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a b c : VectorL2 Ω) : ⟪a, b + c⟫_ℝ = ⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ :=
  inner_add_right a b c

private lemma vec_inner_smul_right {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (a b : VectorL2 Ω) : ⟪a, r • b⟫_ℝ = r * ⟪a, b⟫_ℝ :=
  inner_smul_right a b r

private lemma lp_sym_add_sub_add_comm {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a b c d : Lp (SymMatrix n) 2 μ) : (a + b) - (c + d) = (a - c) + (b - d) :=
  add_sub_add_comm a b c d

private lemma sobolevH1VecValueL_add {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    TauCeti.PDE.sobolevH1VecValueL (u + v) =
      TauCeti.PDE.sobolevH1VecValueL u + TauCeti.PDE.sobolevH1VecValueL v := by
  convert map_add TauCeti.PDE.sobolevH1VecValueL u v

private lemma sobolevH1VecValueL_smul {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    TauCeti.PDE.sobolevH1VecValueL (c • u) = c • TauCeti.PDE.sobolevH1VecValueL u := by
  convert map_smul TauCeti.PDE.sobolevH1VecValueL c u

private def clampedStrainBilin {n : ℕ} (S : ElastoPlasticSystem n) :
    TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ →L[ℝ]
      TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ →L[ℝ] ℝ :=
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  let E := symmStrainLp S.Ω
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪A (E (u : _)), E (v : _)⟫_ℝ
          map_add' := fun v₁ v₂ ↦ (congrArg (fun z ↦ ⟪A (E (u : _)), z⟫_ℝ)
            ((congrArg E (Submodule.coe_add v₁ v₂)).trans (symmStrainLp_add S.Ω _ _))).trans
            (lp_sym_inner_add_right μ _ _ _)
          map_smul' := fun c v ↦ (congrArg (fun z ↦ ⟪A (E (u : _)), z⟫_ℝ)
            ((congrArg E (Submodule.coe_smul c v)).trans (symmStrainLp_smul S.Ω c _))).trans
            (lp_sym_inner_smul_right μ c _ _) }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ (congrArg (fun z ↦ ⟪z, E (v : _)⟫_ℝ)
        ((congrArg (fun x ↦ A (E x)) (Submodule.coe_add u₁ u₂)).trans
          ((congrArg A (symmStrainLp_add S.Ω _ _)).trans (S.C.compLpL_add μ _ _)))).trans
        (lp_sym_inner_add_left μ _ _ _)
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ (congrArg (fun z ↦ ⟪z, E (v : _)⟫_ℝ)
        ((congrArg (fun x ↦ A (E x)) (Submodule.coe_smul c u)).trans
          ((congrArg A (symmStrainLp_smul S.Ω c _)).trans (S.C.compLpL_smul μ c _)))).trans
        (lp_sym_inner_smul_left μ c _ _) }
    (‖A‖ * ‖E‖ * ‖E‖) fun u v ↦ by
      have h1 := abs_real_inner_le_norm (A (E (u : _))) (E (v : _))
      have h2 := (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (E.le_opNorm (u : _)) (norm_nonneg _))
      have h3 := E.le_opNorm (v : _)
      calc |⟪A (E (u : _)), E (v : _)⟫_ℝ| ≤ ‖A (E (u : _))‖ * ‖E (v : _)‖ := h1
        _ ≤ (‖A‖ * (‖E‖ * ‖u‖)) * (‖E‖ * ‖v‖) :=
          mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = ‖A‖ * ‖E‖ * ‖E‖ * ‖u‖ * ‖v‖ := by ring

private lemma clampedStrainBilin_apply {n : ℕ} (S : ElastoPlasticSystem n)
    (u v : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :
    clampedStrainBilin S u v =
      ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
          (symmStrainLp S.Ω (u : TauCeti.PDE.SobolevH1Vec S.Ω)),
        symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ := rfl

private lemma isCoercive_clampedStrainBilin {n : ℕ} (S : ElastoPlasticSystem n) :
    IsCoercive (clampedStrainBilin S) := by
  obtain ⟨c₀, hc₀, hC⟩ :=
    S.C.coercive_compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
  obtain ⟨cK, hcK, hKorn⟩ := TauCeti.PDE.korn_first_clamped_inequality_proof S.hn S.hΩ S.hconn
    S.measurableSet_dirichlet S.dirichlet_subset_frontier S.hΓ_pos
  refine ⟨c₀ * cK, mul_pos hc₀ hcK, fun u ↦ ?_⟩
  rw [clampedStrainBilin_apply, mul_assoc, ← sq]
  have h1 : c₀ * cK * ‖u‖ ^ 2 ≤
      c₀ * ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec S.Ω)‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKorn u) hc₀.le
  rw [← norm_symmStrainLp S.Ω (u : TauCeti.PDE.SobolevH1Vec S.Ω)] at h1
  exact h1.trans (hC (symmStrainLp S.Ω (u : TauCeti.PDE.SobolevH1Vec S.Ω)))

private def dualInnerOp {X V H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : X → H) (hT_add : ∀ x₁ x₂, T (x₁ + x₂) = T x₁ + T x₂)
    (hT_smul : ∀ (c : ℝ) x, T (c • x) = c • T x) (CT : ℝ) (hCT : 0 ≤ CT)
    (hT_le : ∀ x, ‖T x‖ ≤ CT * ‖x‖)
    (K : V → H) (hK_add : ∀ v₁ v₂, K (v₁ + v₂) = K v₁ + K v₂)
    (hK_smul : ∀ (c : ℝ) v, K (c • v) = c • K v) (CK : ℝ) (hCK : 0 ≤ CK)
    (hK_le : ∀ v, ‖K v‖ ≤ CK * ‖v‖) : X →L[ℝ] StrongDual ℝ V :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ LinearMap.mkContinuous
        { toFun := fun v ↦ ⟪T x, K v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [hK_add v₁ v₂, inner_add_right]
          map_smul' := fun c v ↦ by
            rw [RingHom.id_apply, hK_smul c v, inner_smul_right, smul_eq_mul] }
        (CT * CK * ‖x‖) fun v ↦ by
          change |⟪T x, K v⟫_ℝ| ≤ _
          calc |⟪T x, K v⟫_ℝ| ≤ ‖T x‖ * ‖K v‖ := abs_real_inner_le_norm _ _
            _ ≤ (CT * ‖x‖) * (CK * ‖v‖) :=
              mul_le_mul (hT_le x) (hK_le v) (norm_nonneg _) (mul_nonneg hCT (norm_nonneg x))
            _ = CT * CK * ‖x‖ * ‖v‖ := by ring
      map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change ⟪T (x₁ + x₂), K v⟫_ℝ = ⟪T x₁, K v⟫_ℝ + ⟪T x₂, K v⟫_ℝ
        rw [hT_add x₁ x₂, inner_add_left]
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun v ↦ by
        change ⟪T (c • x), K v⟫_ℝ = c * ⟪T x, K v⟫_ℝ
        rw [hT_smul c x, inner_smul_left, conj_trivial] }
    (CT * CK) fun x ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hCT hCK) (norm_nonneg x)) fun v ↦ by
      change |⟪T x, K v⟫_ℝ| ≤ _
      calc |⟪T x, K v⟫_ℝ| ≤ ‖T x‖ * ‖K v‖ := abs_real_inner_le_norm _ _
        _ ≤ (CT * ‖x‖) * (CK * ‖v‖) :=
          mul_le_mul (hT_le x) (hK_le v) (norm_nonneg _) (mul_nonneg hCT (norm_nonneg x))
        _ = CT * CK * ‖x‖ * ‖v‖ := by ring

private def fDualOp {n : ℕ} (S : ElastoPlasticSystem n) :
    VectorL2 S.Ω →L[ℝ] StrongDual ℝ (TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :=
  dualInnerOp id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 zero_le_one (fun x ↦ by rw [one_mul]; rfl)
    (fun v ↦ TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω))
    (fun v₁ v₂ ↦ (congrArg TauCeti.PDE.sobolevH1VecValueL (Submodule.coe_add v₁ v₂)).trans
      (sobolevH1VecValueL_add S.Ω _ _))
    (fun c v ↦ (congrArg TauCeti.PDE.sobolevH1VecValueL (Submodule.coe_smul c v)).trans
      (sobolevH1VecValueL_smul S.Ω c _))
    1 zero_le_one fun v ↦ by
      have h := TauCeti.PDE.norm_sobolevH1VecValueL_le (v : TauCeti.PDE.SobolevH1Vec S.Ω)
      have hn : ‖(v : TauCeti.PDE.SobolevH1Vec S.Ω)‖ = ‖v‖ := rfl
      rw [one_mul, ← hn]; exact h

private def gDualOp {n : ℕ} (S : ElastoPlasticSystem n) :
    TauCeti.PDE.SobolevH1Vec S.Ω →L[ℝ]
      StrongDual ℝ (TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :=
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := (S.C.compLpL μ).comp (symmStrainLp S.Ω)
  dualInnerOp A (map_add A) (map_smul A) ‖A‖ (norm_nonneg A) A.le_opNorm
    (fun v ↦ symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω))
    (fun v₁ v₂ ↦ (congrArg (symmStrainLp S.Ω) (Submodule.coe_add v₁ v₂)).trans
      (symmStrainLp_add S.Ω _ _))
    (fun c v ↦ (congrArg (symmStrainLp S.Ω) (Submodule.coe_smul c v)).trans
      (symmStrainLp_smul S.Ω c _))
    ‖symmStrainLp S.Ω‖ (norm_nonneg _)
    (fun v ↦ (symmStrainLp S.Ω).le_opNorm (v : TauCeti.PDE.SobolevH1Vec S.Ω))

private def pDualOp {n : ℕ} (S : ElastoPlasticSystem n) :
    PlasticitySpace S.Ω →L[ℝ]
      StrongDual ℝ (TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :=
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := (S.C.compLpL μ).comp (toSymMatrixLp S.Ω)
  dualInnerOp A (map_add A) (map_smul A) ‖A‖ (norm_nonneg A) A.le_opNorm
    (fun v ↦ symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω))
    (fun v₁ v₂ ↦ (congrArg (symmStrainLp S.Ω) (Submodule.coe_add v₁ v₂)).trans
      (symmStrainLp_add S.Ω _ _))
    (fun c v ↦ (congrArg (symmStrainLp S.Ω) (Submodule.coe_smul c v)).trans
      (symmStrainLp_smul S.Ω c _))
    ‖symmStrainLp S.Ω‖ (norm_nonneg _)
    (fun v ↦ (symmStrainLp S.Ω).le_opNorm (v : TauCeti.PDE.SobolevH1Vec S.Ω))

private lemma real_rhs_add_alg (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ)
    (h1 : a1 = b1 + c1) (h2 : a2 = b2 + c2) (h3 : a3 = b3 + c3) :
    (a1 - a2 + a3) = (b1 - b2 + b3) + (c1 - c2 + c3) := by linarith

private lemma real_rhs_smul_alg (c a1 a2 a3 b1 b2 b3 : ℝ)
    (h1 : a1 = c * b1) (h2 : a2 = c * b2) (h3 : a3 = c * b3) :
    (a1 - a2 + a3) = c * (b1 - b2 + b3) := by linarith

private lemma rhsDual_add_aux {n : ℕ} (S : ElastoPlasticSystem n) (f : VectorL2 S.Ω)
    (Ag Ap : Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v₁ v₂ : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :
    (⟪f, TauCeti.PDE.sobolevH1VecValueL ((v₁ + v₂ : _) : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
      ⟪Ag, symmStrainLp S.Ω ((v₁ + v₂ : _) : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
      ⟪Ap, symmStrainLp S.Ω ((v₁ + v₂ : _) : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ) =
    (⟪f, TauCeti.PDE.sobolevH1VecValueL (v₁ : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
      ⟪Ag, symmStrainLp S.Ω (v₁ : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
      ⟪Ap, symmStrainLp S.Ω (v₁ : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ) +
    (⟪f, TauCeti.PDE.sobolevH1VecValueL (v₂ : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
      ⟪Ag, symmStrainLp S.Ω (v₂ : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
      ⟪Ap, symmStrainLp S.Ω (v₂ : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hv := (congrArg TauCeti.PDE.sobolevH1VecValueL (Submodule.coe_add v₁ v₂)).trans
    (sobolevH1VecValueL_add S.Ω _ _)
  have hs := (congrArg (symmStrainLp S.Ω) (Submodule.coe_add v₁ v₂)).trans
    (symmStrainLp_add S.Ω _ _)
  have h1 := (congrArg (fun z ↦ ⟪f, z⟫_ℝ) hv).trans (vec_inner_add_right S.Ω _ _ _)
  have h2 := (congrArg (fun z ↦ ⟪Ag, z⟫_ℝ) hs).trans (lp_sym_inner_add_right μ _ _ _)
  have h3 := (congrArg (fun z ↦ ⟪Ap, z⟫_ℝ) hs).trans (lp_sym_inner_add_right μ _ _ _)
  exact real_rhs_add_alg _ _ _ _ _ _ _ _ _ h1 h2 h3

private lemma rhsDual_smul_aux {n : ℕ} (S : ElastoPlasticSystem n) (f : VectorL2 S.Ω)
    (Ag Ap : Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (c : ℝ) (v : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :
    (⟪f, TauCeti.PDE.sobolevH1VecValueL ((c • v : _) : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
      ⟪Ag, symmStrainLp S.Ω ((c • v : _) : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
      ⟪Ap, symmStrainLp S.Ω ((c • v : _) : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ) =
    c * (⟪f, TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
      ⟪Ag, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
      ⟪Ap, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hv := (congrArg TauCeti.PDE.sobolevH1VecValueL (Submodule.coe_smul c v)).trans
    (sobolevH1VecValueL_smul S.Ω c _)
  have hs := (congrArg (symmStrainLp S.Ω) (Submodule.coe_smul c v)).trans
    (symmStrainLp_smul S.Ω c _)
  have h1 := (congrArg (fun z ↦ ⟪f, z⟫_ℝ) hv).trans (vec_inner_smul_right S.Ω c _ _)
  have h2 := (congrArg (fun z ↦ ⟪Ag, z⟫_ℝ) hs).trans (lp_sym_inner_smul_right μ c _ _)
  have h3 := (congrArg (fun z ↦ ⟪Ap, z⟫_ℝ) hs).trans (lp_sym_inner_smul_right μ c _ _)
  exact real_rhs_smul_alg c _ _ _ _ _ _ h1 h2 h3

private lemma rhsDual_bound_aux {n : ℕ} (S : ElastoPlasticSystem n) (f : VectorL2 S.Ω)
    (Ag Ap : Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :
    |⟪f, TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
        ⟪Ag, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
        ⟪Ap, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ| ≤
      (‖f‖ + (‖Ag‖ + ‖Ap‖) * ‖symmStrainLp S.Ω‖) * ‖v‖ := by
  have hnv : ‖(v : TauCeti.PDE.SobolevH1Vec S.Ω)‖ = ‖v‖ := rfl
  have hv_norm := (TauCeti.PDE.norm_sobolevH1VecValueL_le
    (v : TauCeti.PDE.SobolevH1Vec S.Ω)).trans_eq hnv
  have hs_norm := ((symmStrainLp S.Ω).le_opNorm
    (v : TauCeti.PDE.SobolevH1Vec S.Ω)).trans_eq (by rw [hnv])
  have h1 := (abs_real_inner_le_norm f _).trans
    (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg f))
  have h2 := (abs_real_inner_le_norm Ag _).trans
    (mul_le_mul_of_nonneg_left hs_norm (norm_nonneg Ag))
  have h3 := (abs_real_inner_le_norm Ap _).trans
    (mul_le_mul_of_nonneg_left hs_norm (norm_nonneg Ap))
  have habs := abs_sub ⟪f, TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ
    ⟪Ag, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ
  calc _ ≤ |⟪f, TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
              ⟪Ag, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ| +
            |⟪Ap, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ| := abs_add_le _ _
    _ ≤ (‖f‖ + (‖Ag‖ + ‖Ap‖) * ‖symmStrainLp S.Ω‖) * ‖v‖ := by linarith

private def rhsDual {n : ℕ} (S : ElastoPlasticSystem n) (f : VectorL2 S.Ω)
    (g : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) :
    StrongDual ℝ (TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :=
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let Ag := S.C.compLpL μ (symmStrainLp S.Ω g)
  let Ap := S.C.compLpL μ (toSymMatrixLp S.Ω p)
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟪f, TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
          ⟪Ag, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
          ⟪Ap, symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ
      map_add' := fun v₁ v₂ ↦ rhsDual_add_aux S f Ag Ap v₁ v₂
      map_smul' := fun c v ↦ rhsDual_smul_aux S f Ag Ap c v }
    (‖f‖ + (‖Ag‖ + ‖Ap‖) * ‖symmStrainLp S.Ω‖)
    fun v ↦ rhsDual_bound_aux S f Ag Ap v

private lemma rhsDual_apply {n : ℕ} (S : ElastoPlasticSystem n) (f : VectorL2 S.Ω)
    (g : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω)
    (v : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) :
    rhsDual S f g p v =
      ⟪f, TauCeti.PDE.sobolevH1VecValueL (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ -
        ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) (symmStrainLp S.Ω g),
          symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ +
        ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) (toSymMatrixLp S.Ω p),
          symmStrainLp S.Ω (v : TauCeti.PDE.SobolevH1Vec S.Ω)⟫_ℝ := rfl

private def reducedCorrector {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ :=
  (isCoercive_clampedStrainBilin S).solutionOfFunctional (rhsDual S (S.f t) (S.g t) p)

/-- Unique reduced displacement minimizer `u(t, p) ∈ H¹(Ω; ℝ^n)` of `Ecal(t, ·, p)` for
given time `t` and plasticity `p`. -/
def reducedMinimizer {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) : TauCeti.PDE.SobolevH1Vec S.Ω :=
  S.g t + (reducedCorrector S t p : TauCeti.PDE.SobolevH1Vec S.Ω)

/-- Admissibility of `reducedMinimizer S t p`: `u(t, p) - g(t) ∈ H¹_Γ(Ω; ℝ^n)`. -/
theorem reducedMinimizer_sub_mem {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) :
    reducedMinimizer S t p - S.g t ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ := by
  change (S.g t + (reducedCorrector S t p : TauCeti.PDE.SobolevH1Vec S.Ω)) - S.g t ∈ _
  rw [add_sub_cancel_left]
  exact (reducedCorrector S t p).property

private lemma real_energy_add_dirichlet_alg {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] (T : E₀ →L[ℝ] E₀) (hT : ∀ a b, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ)
    {e₀ e₁ ew : E₀} (he : e₁ = e₀ + ew) {lhs rhs0 rhs1 b0 bw : ℝ}
    (hlhs : lhs = (1 / 2 : ℝ) * ⟪T e₁, e₁⟫_ℝ - (b0 + bw))
    (hrhs0 : rhs0 = (1 / 2 : ℝ) * ⟪T e₀, e₀⟫_ℝ - b0)
    (hrhs1 : rhs1 = (1 / 2 : ℝ) * ⟪T ew, ew⟫_ℝ)
    (hel : ⟪T e₀, ew⟫_ℝ = bw) :
    lhs = rhs0 + rhs1 := by
  rw [hlhs, he, quad_add_eq T hT e₀ ew, hel, hrhs0, hrhs1]; ring

/-- Weak Euler--Lagrange equation for `reducedMinimizer S t p`. -/
theorem reducedMinimizer_eulerLagrange {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) {w : TauCeti.PDE.SobolevH1Vec S.Ω}
    (hw : w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ) :
    ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
        (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
      symmStrainLp S.Ω w⟫_ℝ = ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  let E := symmStrainLp S.Ω
  let wv : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ := ⟨w, hw⟩
  have hsol := (isCoercive_clampedStrainBilin S).apply_solutionOfFunctional_eq
    (rhsDual S (S.f t) (S.g t) p) wv
  have hL : clampedStrainBilin S (reducedCorrector S t p) wv =
      ⟪A (E (reducedCorrector S t p : _)), E w⟫_ℝ :=
    clampedStrainBilin_apply S (reducedCorrector S t p) wv
  have hR : rhsDual S (S.f t) (S.g t) p wv =
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ -
        ⟪A (E (S.g t)), E w⟫_ℝ + ⟪A (toSymMatrixLp S.Ω p), E w⟫_ℝ :=
    rhsDual_apply S (S.f t) (S.g t) p wv
  have hsol' : ⟪A (E (reducedCorrector S t p : _)), E w⟫_ℝ =
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ -
        ⟪A (E (S.g t)), E w⟫_ℝ + ⟪A (toSymMatrixLp S.Ω p), E w⟫_ℝ :=
    hL.symm.trans (hsol.trans hR)
  have hu : E (reducedMinimizer S t p) = E (S.g t) + E (reducedCorrector S t p : _) :=
    symmStrainLp_add S.Ω (S.g t) (reducedCorrector S t p : _)
  have hsub : E (reducedMinimizer S t p) - toSymMatrixLp S.Ω p =
      (E (S.g t) - toSymMatrixLp S.Ω p) + E (reducedCorrector S t p : _) :=
    (congrArg (· - toSymMatrixLp S.Ω p) hu).trans (add_sub_right_comm _ _ _)
  have hA : A (E (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) =
      (A (E (S.g t)) - A (toSymMatrixLp S.Ω p)) + A (E (reducedCorrector S t p : _)) :=
    (congrArg A hsub).trans ((S.C.compLpL_add μ _ _).trans
      (congrArg (· + A (E (reducedCorrector S t p : _))) (S.C.compLpL_sub μ _ _)))
  have hinner : ⟪A (E (reducedMinimizer S t p) - toSymMatrixLp S.Ω p), E w⟫_ℝ =
      (⟪A (E (S.g t)), E w⟫_ℝ - ⟪A (toSymMatrixLp S.Ω p), E w⟫_ℝ) +
        ⟪A (E (reducedCorrector S t p : _)), E w⟫_ℝ :=
    (congrArg (fun z ↦ ⟪z, E w⟫_ℝ) hA).trans ((lp_sym_inner_add_left μ _ _ _).trans
      (congrArg (· + ⟪A (E (reducedCorrector S t p : _)), E w⟫_ℝ)
        (lp_sym_inner_sub_left μ _ _ _)))
  linarith [hinner, hsol']

/-- Uniqueness from the weak Euler--Lagrange equation for `reducedMinimizer S t p`. -/
theorem eq_reducedMinimizer_of_eulerLagrange {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) {u : TauCeti.PDE.SobolevH1Vec S.Ω}
    (hdir : u - S.g t ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ)
    (hel : ∀ w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ,
      ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
          (symmStrainLp S.Ω u - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω w⟫_ℝ = ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ) :
    u = reducedMinimizer S t p := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  let E := symmStrainLp S.Ω
  let uv : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ := ⟨u - S.g t, hdir⟩
  have huniq : uv = reducedCorrector S t p := by
    refine (isCoercive_clampedStrainBilin S).eq_solutionOfFunctional fun wv ↦ ?_
    let w : TauCeti.PDE.SobolevH1Vec S.Ω := (wv : TauCeti.PDE.SobolevH1Vec S.Ω)
    have helw := hel w wv.property
    have huv : u = S.g t + (uv : TauCeti.PDE.SobolevH1Vec S.Ω) := by
      change u = S.g t + (u - S.g t); exact (add_sub_cancel _ _).symm
    have hE : E u = E (S.g t) + E (uv : TauCeti.PDE.SobolevH1Vec S.Ω) :=
      (congrArg E huv).trans (symmStrainLp_add S.Ω _ _)
    have hsub : E u - toSymMatrixLp S.Ω p =
        (E (S.g t) - toSymMatrixLp S.Ω p) + E (uv : TauCeti.PDE.SobolevH1Vec S.Ω) :=
      (congrArg (· - toSymMatrixLp S.Ω p) hE).trans (add_sub_right_comm _ _ _)
    have hA : A (E u - toSymMatrixLp S.Ω p) =
        (A (E (S.g t)) - A (toSymMatrixLp S.Ω p)) + A (E (uv : TauCeti.PDE.SobolevH1Vec S.Ω)) :=
      (congrArg A hsub).trans ((S.C.compLpL_add μ _ _).trans
        (congrArg (· + A (E (uv : TauCeti.PDE.SobolevH1Vec S.Ω))) (S.C.compLpL_sub μ _ _)))
    have hinner : ⟪A (E u - toSymMatrixLp S.Ω p), E w⟫_ℝ =
        (⟪A (E (S.g t)), E w⟫_ℝ - ⟪A (toSymMatrixLp S.Ω p), E w⟫_ℝ) +
          ⟪A (E (uv : TauCeti.PDE.SobolevH1Vec S.Ω)), E w⟫_ℝ :=
      (congrArg (fun z ↦ ⟪z, E w⟫_ℝ) hA).trans ((lp_sym_inner_add_left μ _ _ _).trans
        (congrArg (· + ⟪A (E (uv : TauCeti.PDE.SobolevH1Vec S.Ω)), E w⟫_ℝ)
          (lp_sym_inner_sub_left μ _ _ _)))
    have helw' : ⟪A (E (S.g t)), E w⟫_ℝ + ⟪A (E (uv : TauCeti.PDE.SobolevH1Vec S.Ω)), E w⟫_ℝ -
        ⟪A (toSymMatrixLp S.Ω p), E w⟫_ℝ = ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ := by
      linarith [hinner.symm.trans helw]
    rw [clampedStrainBilin_apply, rhsDual_apply]
    exact real_el_uniq_alg _ _ _ _ helw'
  have hcoe := congrArg (fun v : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ ↦
    S.g t + (v : TauCeti.PDE.SobolevH1Vec S.Ω)) huniq
  change S.g t + (u - S.g t) = reducedMinimizer S t p at hcoe
  rwa [add_sub_cancel] at hcoe

private lemma elasticEnergyValue_add_dirichlet {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) {w : TauCeti.PDE.SobolevH1Vec S.Ω}
    (hw : w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ) :
    elasticEnergyValue S t (reducedMinimizer S t p + w) p =
      elasticEnergyValue S t (reducedMinimizer S t p) p +
        (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
          (symmStrainLp S.Ω w), symmStrainLp S.Ω w⟫_ℝ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have he_add : symmStrainLp S.Ω (reducedMinimizer S t p + w) - toSymMatrixLp S.Ω p =
      (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) + symmStrainLp S.Ω w :=
    (congrArg (· - toSymMatrixLp S.Ω p)
      (symmStrainLp_add S.Ω (reducedMinimizer S t p) w)).trans (add_sub_right_comm _ _ _)
  have hel : ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
      symmStrainLp S.Ω w⟫_ℝ = ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ :=
    reducedMinimizer_eulerLagrange S t p hw
  have hlin : ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p + w)⟫_ℝ =
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ +
        ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ :=
    (congrArg (fun z ↦ ⟪S.f t, z⟫_ℝ)
      (sobolevH1VecValueL_add S.Ω (reducedMinimizer S t p) w)).trans
      (vec_inner_add_right S.Ω _ _ _)
  have hlhs : elasticEnergyValue S t (reducedMinimizer S t p + w) p =
      (1 / 2 : ℝ) * ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p + w) -
          toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t p + w) - toSymMatrixLp S.Ω p⟫_ℝ -
      (⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ +
        ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ) :=
    (elasticEnergyValue_def S t (reducedMinimizer S t p + w) p).trans
      (congrArg ((1 / 2 : ℝ) * ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p + w) -
          toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t p + w) - toSymMatrixLp S.Ω p⟫_ℝ - ·) hlin)
  exact real_energy_add_dirichlet_alg (S.C.compLpL μ) (S.C.inner_compLpL μ) he_add hlhs rfl rfl hel

/-- Global minimality of `reducedMinimizer S t p` for `Ecal S t · p`. -/
theorem Ecal_reducedMinimizer_le {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) :
    Ecal S t (reducedMinimizer S t p) p ≤ Ecal S t u p := by
  by_cases hu : u - S.g t ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ
  · rw [Ecal_of_mem S t p (reducedMinimizer_sub_mem S t p), Ecal_of_mem S t p hu,
      EReal.coe_le_coe_iff]
    let w := u - reducedMinimizer S t p
    have hw : w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ := by
      have hsub : w = (u - S.g t) - (reducedMinimizer S t p - S.g t) :=
        (sub_sub_sub_cancel_right u (reducedMinimizer S t p) (S.g t)).symm
      rw [hsub]
      exact Submodule.sub_mem _ hu (reducedMinimizer_sub_mem S t p)
    have hu_eq : u = reducedMinimizer S t p + w := (add_sub_cancel _ _).symm
    rw [hu_eq, elasticEnergyValue_add_dirichlet S t p hw]
    obtain ⟨c₀, hc₀, hC⟩ :=
      S.C.coercive_compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
    have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪S.C.compLpL
        (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) (symmStrainLp S.Ω w),
        symmStrainLp S.Ω w⟫_ℝ :=
      mul_nonneg (by norm_num) ((mul_nonneg hc₀.le (sq_nonneg _)).trans (hC (symmStrainLp S.Ω w)))
    exact le_add_of_nonneg_right hnn
  · rw [Ecal_of_not_mem S t p hu]; exact le_top

/-- Uniqueness of the global minimizer of `Ecal S t · p`. -/
theorem eq_reducedMinimizer_of_minimizes {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {u : TauCeti.PDE.SobolevH1Vec S.Ω} {p : PlasticitySpace S.Ω}
    (hmin : ∀ v : TauCeti.PDE.SobolevH1Vec S.Ω, Ecal S t u p ≤ Ecal S t v p) :
    u = reducedMinimizer S t p := by
  have hle : Ecal S t u p ≤ Ecal S t (reducedMinimizer S t p) p := hmin _
  rw [Ecal_of_mem S t p (reducedMinimizer_sub_mem S t p)] at hle
  have hu : u - S.g t ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ := by
    by_contra hnot
    rw [Ecal_of_not_mem S t p hnot] at hle
    exact not_le_of_gt (EReal.coe_lt_top _) hle
  rw [Ecal_of_mem S t p hu, EReal.coe_le_coe_iff] at hle
  let w : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ :=
    ⟨u - reducedMinimizer S t p, by
      have hsub : u - reducedMinimizer S t p = (u - S.g t) - (reducedMinimizer S t p - S.g t) :=
        (sub_sub_sub_cancel_right u (reducedMinimizer S t p) (S.g t)).symm
      rw [hsub]; exact Submodule.sub_mem _ hu (reducedMinimizer_sub_mem S t p)⟩
  have hu_eq : u = reducedMinimizer S t p + (w : TauCeti.PDE.SobolevH1Vec S.Ω) :=
    (add_sub_cancel _ _).symm
  rw [hu_eq, elasticEnergyValue_add_dirichlet S t p w.property] at hle
  obtain ⟨c, hc, hcoerc⟩ := isCoercive_clampedStrainBilin S
  have hmul : (1 / 2 : ℝ) * clampedStrainBilin S w w ≤ 0 := by
    rw [clampedStrainBilin_apply]
    exact sub_nonpos.mp (by
      rw [← add_le_add_iff_right (elasticEnergyValue S t (reducedMinimizer S t p) p)]
      simpa [add_comm] using hle)
  have h0 : clampedStrainBilin S w w ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul (by norm_num)
  have hw0 : c * ‖w‖ ^ 2 ≤ 0 := by
    have h1 := (hcoerc w).trans h0
    rw [mul_assoc, ← sq] at h1
    exact h1
  have hw_eq : (w : TauCeti.PDE.SobolevH1Vec S.Ω) = 0 :=
    congrArg Subtype.val (norm_eq_zero.mp (real_sq_eq_zero_of_mul_le hc hw0))
  rw [hu_eq, hw_eq, add_zero]

/-- Reduced elastic energy `Jcal(t, p) := Ecal(t, u(t, p), p)`. -/
def Jcal {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) : ℝ :=
  elasticEnergyValue S t (reducedMinimizer S t p) p

/-- Definitional unfolding of `Jcal`. -/
theorem Jcal_def {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    Jcal S t p = elasticEnergyValue S t (reducedMinimizer S t p) p := by rfl

/-- Coercion of `Jcal S t p` equals `Ecal S t (reducedMinimizer S t p) p`. -/
@[simp]
theorem Jcal_coe_eq_Ecal {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    (Jcal S t p : EReal) = Ecal S t (reducedMinimizer S t p) p :=
  (Ecal_of_mem S t p (reducedMinimizer_sub_mem S t p)).symm

/-- Nonnegativity of `Jcal S t p` when `S.f t = 0`. -/
theorem Jcal_nonneg_of_f_eq_zero {n : ℕ} (S : ElastoPlasticSystem n) {t : ℝ}
    (hf : S.f t = 0) (p : PlasticitySpace S.Ω) : 0 ≤ Jcal S t p := by
  have h0 : ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ = 0 := by
    rw [hf]; exact inner_zero_left (𝕜 := ℝ) _
  rw [Jcal_def, elasticEnergyValue_def, h0, sub_zero]
  obtain ⟨c₀, hc₀, hC⟩ :=
    S.C.coercive_compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
  exact mul_nonneg (by norm_num) ((mul_nonneg hc₀.le (sq_nonneg _)).trans
    (hC (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p)))

/-- Stress field `σ(t, p) := ℂ(e(u(t, p)) - p) ∈ L²(Ω; SymMatrix n)`. -/
def stress {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
    (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p)

/-- Definitional unfolding of `stress`. -/
theorem stress_def {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    stress S t p = S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
      (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) := by rfl

/-- Integral pairing between `stress S t p` and a plastic field `q`. -/
theorem stress_inner_eq_integral {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p q : PlasticitySpace S.Ω) :
    ⟪stress S t p, toSymMatrixLp S.Ω q⟫_ℝ =
      ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪stress S t p x, (q x : SymMatrix n)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toSymMatrixLp_apply_ae S.Ω q] with x hq
  rw [hq]

private def zeroForceCorrector {n : ℕ} (S : ElastoPlasticSystem n)
    (q : PlasticitySpace S.Ω) : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ :=
  (isCoercive_clampedStrainBilin S).solutionOfFunctional (pDualOp S q)

/-- Zero-loading minimizer `w(q) ∈ H¹_Γ(Ω; ℝ^n)` of `w ↦ (1/2) ∫_Ω ℂ(e(w) - q) : (e(w) - q)`. -/
def zeroForceMinimizer {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    TauCeti.PDE.SobolevH1Vec S.Ω :=
  (zeroForceCorrector S q : TauCeti.PDE.SobolevH1Vec S.Ω)

/-- Homogeneous boundary condition `w(q) ∈ H¹_Γ(Ω; ℝ^n)`. -/
theorem zeroForceMinimizer_mem {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    zeroForceMinimizer S q ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ :=
  (zeroForceCorrector S q).property

/-- Weak Euler--Lagrange equation for `zeroForceMinimizer S q`. -/
theorem zeroForceMinimizer_eulerLagrange {n : ℕ} (S : ElastoPlasticSystem n)
    (q : PlasticitySpace S.Ω) {w : TauCeti.PDE.SobolevH1Vec S.Ω}
    (hw : w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ) :
    ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
        (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q),
      symmStrainLp S.Ω w⟫_ℝ = 0 := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  let E := symmStrainLp S.Ω
  let wv : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ := ⟨w, hw⟩
  have hsol := (isCoercive_clampedStrainBilin S).apply_solutionOfFunctional_eq (pDualOp S q) wv
  have hL : clampedStrainBilin S (zeroForceCorrector S q) wv =
      ⟪A (E (zeroForceMinimizer S q)), E w⟫_ℝ :=
    clampedStrainBilin_apply S (zeroForceCorrector S q) wv
  have hp : pDualOp S q wv = ⟪A (toSymMatrixLp S.Ω q), E w⟫_ℝ := rfl
  have hsol' : ⟪A (E (zeroForceMinimizer S q)), E w⟫_ℝ = ⟪A (toSymMatrixLp S.Ω q), E w⟫_ℝ :=
    hL.symm.trans (hsol.trans hp)
  have hA : A (E (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q) =
      A (E (zeroForceMinimizer S q)) - A (toSymMatrixLp S.Ω q) :=
    S.C.compLpL_sub μ _ _
  exact ((congrArg (fun z ↦ ⟪z, E w⟫_ℝ) hA).trans
    (lp_sym_inner_sub_left μ _ _ _)).trans (sub_eq_zero.mpr hsol')

/-- Reduced elastic energy with zero body force and zero boundary displacement. -/
def J0 {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) : ℝ :=
  (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
      (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q),
    symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q⟫_ℝ

/-- Definitional unfolding of `J0`. -/
theorem J0_def {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) :
    J0 S q = (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
      (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q),
      symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q⟫_ℝ := by rfl

/-- Nonnegativity of `J0`. -/
theorem J0_nonneg {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω) : 0 ≤ J0 S q := by
  obtain ⟨c₀, hc₀, hC⟩ :=
    S.C.coercive_compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
  rw [J0_def]
  exact mul_nonneg (by norm_num) ((mul_nonneg hc₀.le (sq_nonneg _)).trans
    (hC (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q)))

private lemma real_j0_le_alg {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    (T : E₀ →L[ℝ] E₀) (hT : ∀ a b, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ) {e₀ e₁ ew : E₀}
    (he : e₁ = e₀ + ew) (hel : ⟪T e₀, ew⟫_ℝ = 0) (hnn : 0 ≤ (1 / 2 : ℝ) * ⟪T ew, ew⟫_ℝ) :
    (1 / 2 : ℝ) * ⟪T e₀, e₀⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪T e₁, e₁⟫_ℝ := by
  rw [he, quad_add_eq T hT e₀ ew, hel, add_zero]
  linarith

/-- Variational minimality of `J0 S q` over `H¹_Γ(Ω; ℝ^n)`. -/
theorem J0_le {n : ℕ} (S : ElastoPlasticSystem n) (q : PlasticitySpace S.Ω)
    {w : TauCeti.PDE.SobolevH1Vec S.Ω}
    (hw : w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ) :
    J0 S q ≤ (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
        (symmStrainLp S.Ω w - toSymMatrixLp S.Ω q),
      symmStrainLp S.Ω w - toSymMatrixLp S.Ω q⟫_ℝ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hd : w - zeroForceMinimizer S q ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ :=
    Submodule.sub_mem _ hw (zeroForceMinimizer_mem S q)
  have halg : symmStrainLp S.Ω w - toSymMatrixLp S.Ω q =
      (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q) +
        (symmStrainLp S.Ω w - symmStrainLp S.Ω (zeroForceMinimizer S q)) := by abel
  have hed : symmStrainLp S.Ω w - toSymMatrixLp S.Ω q =
      (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q) +
        symmStrainLp S.Ω (w - zeroForceMinimizer S q) :=
    halg.trans (congrArg _ (symmStrainLp_sub S.Ω w (zeroForceMinimizer S q)).symm)
  have hel : ⟪S.C.compLpL μ (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q),
      symmStrainLp S.Ω (w - zeroForceMinimizer S q)⟫_ℝ = 0 :=
    zeroForceMinimizer_eulerLagrange S q hd
  obtain ⟨c₀, hc₀, hC⟩ := S.C.coercive_compLpL μ
  have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪S.C.compLpL μ (symmStrainLp S.Ω (w - zeroForceMinimizer S q)),
      symmStrainLp S.Ω (w - zeroForceMinimizer S q)⟫_ℝ :=
    mul_nonneg (by norm_num) ((mul_nonneg hc₀.le (sq_nonneg _)).trans
      (hC (symmStrainLp S.Ω (w - zeroForceMinimizer S q))))
  exact real_j0_le_alg (S.C.compLpL μ) (S.C.inner_compLpL μ) hed hel hnn

/-- Superposition identity: `u(t, p + q) = u(t, p) + w(q)`. -/
theorem reducedMinimizer_add {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p q : PlasticitySpace S.Ω) :
    reducedMinimizer S t (p + q) = reducedMinimizer S t p + zeroForceMinimizer S q := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  let E := symmStrainLp S.Ω
  refine (eq_reducedMinimizer_of_eulerLagrange S t (p + q) ?_ ?_).symm
  · have hsub : (reducedMinimizer S t p + zeroForceMinimizer S q) - S.g t =
        (reducedMinimizer S t p - S.g t) + zeroForceMinimizer S q :=
      (sub_add_eq_add_sub (reducedMinimizer S t p) (S.g t) (zeroForceMinimizer S q)).symm
    rw [hsub]
    exact Submodule.add_mem _ (reducedMinimizer_sub_mem S t p) (zeroForceMinimizer_mem S q)
  · intro w hw
    have hsplit : E (reducedMinimizer S t p + zeroForceMinimizer S q) -
        toSymMatrixLp S.Ω (p + q) =
        (E (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) +
        (E (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q) :=
      (congrArg₂ (· - ·)
        (symmStrainLp_add S.Ω (reducedMinimizer S t p) (zeroForceMinimizer S q))
        (toSymMatrixLp_add S.Ω p q)).trans (lp_sym_add_sub_add_comm μ _ _ _ _)
    have hA : A (E (reducedMinimizer S t p + zeroForceMinimizer S q) - toSymMatrixLp S.Ω (p + q)) =
        A (E (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) +
        A (E (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q) :=
      (congrArg A hsplit).trans (S.C.compLpL_add μ _ _)
    have hinner : ⟪A (E (reducedMinimizer S t p + zeroForceMinimizer S q) -
          toSymMatrixLp S.Ω (p + q)), E w⟫_ℝ =
        ⟪A (E (reducedMinimizer S t p) - toSymMatrixLp S.Ω p), E w⟫_ℝ +
        ⟪A (E (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q), E w⟫_ℝ :=
      (congrArg (fun z ↦ ⟪z, E w⟫_ℝ) hA).trans (lp_sym_inner_add_left μ _ _ _)
    exact hinner.trans (by
      rw [reducedMinimizer_eulerLagrange S t p hw, zeroForceMinimizer_eulerLagrange S q hw,
        add_zero])

/-- Time derivative `∂_t Jcal(t, p) = ⟨σ(t, p), e(g'(t))⟩ - ⟨f'(t), u(t, p)⟩ - ⟨f(t), g'(t)⟩`. -/
def energyTimeDeriv {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) : ℝ :=
  ⟪stress S t p, symmStrainLp S.Ω (S.g' t)⟫_ℝ -
    ⟪S.f' t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ -
    ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (S.g' t)⟫_ℝ

/-- Definitional unfolding of `energyTimeDeriv`. -/
theorem energyTimeDeriv_def {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) :
    energyTimeDeriv S t p =
      ⟪stress S t p, symmStrainLp S.Ω (S.g' t)⟫_ℝ -
        ⟪S.f' t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ -
        ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (S.g' t)⟫_ℝ := by rfl

private lemma real_sub_add_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) : a₁ - a₂ + a₃ = b₁ - b₂ + b₃ := by
  subst h1; subst h2; subst h3; rfl

private lemma solutionOfFunctional_rhsDual_eq {n : ℕ} (S : ElastoPlasticSystem n)
    (f : VectorL2 S.Ω) (g : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) :
    (isCoercive_clampedStrainBilin S).solutionOfFunctional (rhsDual S f g p) =
      (isCoercive_clampedStrainBilin S).solutionOfFunctional (fDualOp S f) -
        (isCoercive_clampedStrainBilin S).solutionOfFunctional (gDualOp S g) +
        (isCoercive_clampedStrainBilin S).solutionOfFunctional (pDualOp S p) := by
  symm
  refine (isCoercive_clampedStrainBilin S).eq_solutionOfFunctional fun wv ↦ ?_
  let sf := (isCoercive_clampedStrainBilin S).solutionOfFunctional (fDualOp S f)
  let sg := (isCoercive_clampedStrainBilin S).solutionOfFunctional (gDualOp S g)
  let sp := (isCoercive_clampedStrainBilin S).solutionOfFunctional (pDualOp S p)
  have hadd : clampedStrainBilin S (sf - sg + sp) wv =
      clampedStrainBilin S (sf - sg) wv + clampedStrainBilin S sp wv :=
    ContinuousLinearMap.ext_iff.mp ((clampedStrainBilin S).map_add (sf - sg) sp) wv
  have hsub : clampedStrainBilin S (sf - sg) wv =
      clampedStrainBilin S sf wv - clampedStrainBilin S sg wv :=
    ContinuousLinearMap.ext_iff.mp ((clampedStrainBilin S).map_sub sf sg) wv
  have hf := (isCoercive_clampedStrainBilin S).apply_solutionOfFunctional_eq (fDualOp S f) wv
  have hg := (isCoercive_clampedStrainBilin S).apply_solutionOfFunctional_eq (gDualOp S g) wv
  have hp := (isCoercive_clampedStrainBilin S).apply_solutionOfFunctional_eq (pDualOp S p) wv
  have hL : clampedStrainBilin S (sf - sg + sp) wv =
      fDualOp S f wv - gDualOp S g wv + pDualOp S p wv :=
    hadd.trans ((congrArg (· + clampedStrainBilin S sp wv) hsub).trans (real_sub_add_eq hf hg hp))
  exact hL.trans (rhsDual_apply S f g p wv).symm

private lemma coe_solutionOfFunctional_rhsDual {n : ℕ} (S : ElastoPlasticSystem n)
    (f : VectorL2 S.Ω) (g : TauCeti.PDE.SobolevH1Vec S.Ω) (p : PlasticitySpace S.Ω) :
    (((isCoercive_clampedStrainBilin S).solutionOfFunctional (rhsDual S f g p) :
        TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) : TauCeti.PDE.SobolevH1Vec S.Ω) =
      (((isCoercive_clampedStrainBilin S).solutionOfFunctional (fDualOp S f) :
          TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) : TauCeti.PDE.SobolevH1Vec S.Ω) -
        (((isCoercive_clampedStrainBilin S).solutionOfFunctional (gDualOp S g) :
          TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) : TauCeti.PDE.SobolevH1Vec S.Ω) +
        (((isCoercive_clampedStrainBilin S).solutionOfFunctional (pDualOp S p) :
          TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ) : TauCeti.PDE.SobolevH1Vec S.Ω) :=
  congrArg (fun v : TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ ↦
      (v : TauCeti.PDE.SobolevH1Vec S.Ω)) (solutionOfFunctional_rhsDual_eq S f g p)

private def correctorTimeDeriv {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) :
    TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ :=
  (isCoercive_clampedStrainBilin S).solutionOfFunctional (rhsDual S (S.f' t) (S.g' t) 0)

private def reducedMinimizerDeriv {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) :
    TauCeti.PDE.SobolevH1Vec S.Ω :=
  S.g' t + (correctorTimeDeriv S t : TauCeti.PDE.SobolevH1Vec S.Ω)

private lemma abel_w11_step {E : Type*} [AddCommGroup E]
    {ut u0 gt g0 ft f0 kt k0 c0 ig if_ ik du : E}
    (hut : ut = gt + ft - kt + c0) (hu0 : u0 = g0 + f0 - k0 + c0)
    (hg : gt = g0 + ig) (hf : ft = f0 + if_) (hk : kt = k0 + ik)
    (hadd : ig + if_ - ik = du) : ut = u0 + du := by
  subst hut; subst hu0; subst hg; subst hf; subst hk; subst hadd; abel

private lemma hasW11DerivOn_reducedMinimizer {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) :
    HasW11DerivOn S.T (fun t ↦ reducedMinimizer S t p) (reducedMinimizerDeriv S) := by
  let V := TauCeti.PDE.MixedDirichletH1Vec S.hn S.hΩ S.Γ
  let sol : StrongDual ℝ V →L[ℝ] TauCeti.PDE.SobolevH1Vec S.Ω :=
    (TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ).subtypeL.comp
      (isCoercive_clampedStrainBilin S).solutionOfFunctional
  let Tf : VectorL2 S.Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec S.Ω := sol.comp (fDualOp S)
  let Tg : TauCeti.PDE.SobolevH1Vec S.Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec S.Ω := sol.comp (gDualOp S)
  let Tp : PlasticitySpace S.Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec S.Ω := sol.comp (pDualOp S)
  have hTf := S.hf.comp_linear Tf (map_add Tf) (map_smul Tf) ⟨‖Tf‖, norm_nonneg Tf, Tf.le_opNorm⟩
  have hTg := S.hg.comp_linear Tg (map_add Tg) (map_smul Tg) ⟨‖Tg‖, norm_nonneg Tg, Tg.le_opNorm⟩
  let c₀ : TauCeti.PDE.SobolevH1Vec S.Ω := Tp p
  have hu_eq : ∀ t, reducedMinimizer S t p = S.g t + Tf (S.f t) - Tg (S.g t) + c₀ := fun t ↦ by
    have hrc : ((reducedCorrector S t p : V) : TauCeti.PDE.SobolevH1Vec S.Ω) =
        Tf (S.f t) - Tg (S.g t) + c₀ :=
      coe_solutionOfFunctional_rhsDual S (S.f t) (S.g t) p
    change S.g t + ((reducedCorrector S t p : V) : TauCeti.PDE.SobolevH1Vec S.Ω) = _
    rw [hrc, ← add_assoc, add_sub_assoc]
  have hp0 : Tp (0 : PlasticitySpace S.Ω) = 0 := map_zero Tp
  have hdu_eq : ∀ t, reducedMinimizerDeriv S t = S.g' t + Tf (S.f' t) - Tg (S.g' t) := fun t ↦ by
    have hct₀ : ((correctorTimeDeriv S t : V) : TauCeti.PDE.SobolevH1Vec S.Ω) =
        Tf (S.f' t) - Tg (S.g' t) + Tp 0 :=
      coe_solutionOfFunctional_rhsDual S (S.f' t) (S.g' t) 0
    have hct : ((correctorTimeDeriv S t : V) : TauCeti.PDE.SobolevH1Vec S.Ω) =
        Tf (S.f' t) - Tg (S.g' t) := hct₀.trans ((congrArg (_ + ·) hp0).trans (add_zero _))
    change S.g' t + ((correctorTimeDeriv S t : V) : TauCeti.PDE.SobolevH1Vec S.Ω) = _
    rw [hct, add_sub_assoc]
  have hfn : (fun s ↦ S.g' s + Tf (S.f' s) - Tg (S.g' s)) = reducedMinimizerDeriv S :=
    funext fun s ↦ (hdu_eq s).symm
  refine HasW11DerivOn.mk ?_ fun t ht ↦ ?_
  · have h1 : IntervalIntegrable (fun t ↦ S.g' t + Tf (S.f' t) - Tg (S.g' t)) volume 0 S.T :=
      (S.hg.intervalIntegrable_base.add hTf.intervalIntegrable_base).sub hTg.intervalIntegrable_base
    exact hfn ▸ h1
  · have h0t := S.hg.intervalIntegrable (left_mem_Icc.mpr S.hT.le) ht
    have h1t := hTf.intervalIntegrable (left_mem_Icc.mpr S.hT.le) ht
    have h2t := hTg.intervalIntegrable (left_mem_Icc.mpr S.hT.le) ht
    have hadd : (∫ s in (0 : ℝ)..t, S.g' s) + (∫ s in (0 : ℝ)..t, Tf (S.f' s)) -
        (∫ s in (0 : ℝ)..t, Tg (S.g' s)) =
        ∫ s in (0 : ℝ)..t, reducedMinimizerDeriv S s := by
      rw [← intervalIntegral.integral_add h0t h1t,
        ← intervalIntegral.integral_sub (h0t.add h1t) h2t, hfn]
    exact abel_w11_step (hu_eq t) (hu_eq 0) (S.hg.eq_zero_add_integral ht)
      (hTf.eq_zero_add_integral ht) (hTg.eq_zero_add_integral ht) hadd

/-- Continuity of `t ↦ reducedMinimizer S t p` on `[0, S.T]`. -/
theorem continuousOn_reducedMinimizer {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) :
    ContinuousOn (fun t ↦ reducedMinimizer S t p) (Icc 0 S.T) :=
  (hasW11DerivOn_reducedMinimizer S p).continuousOn S.hT.le

/-- Continuity of `t ↦ Jcal S t p` on `[0, S.T]`. -/
theorem continuousOn_Jcal {n : ℕ} (S : ElastoPlasticSystem n) (p : PlasticitySpace S.Ω) :
    ContinuousOn (fun t ↦ Jcal S t p) (Icc 0 S.T) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hu := continuousOn_reducedMinimizer S p
  have he : ContinuousOn (fun t ↦ symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p)
      (Icc 0 S.T) :=
    ((symmStrainLp S.Ω).continuous.comp_continuousOn hu).sub continuousOn_const
  have h1 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) *
      ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p⟫_ℝ) (Icc 0 S.T) :=
    continuousOn_const.mul
      (((S.C.compLpL μ).continuous.comp_continuousOn he).inner he)
  have h2 : ContinuousOn (fun t ↦ ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL
      (reducedMinimizer S t p)⟫_ℝ) (Icc 0 S.T) :=
    (S.hf.continuousOn S.hT.le).inner
      (TauCeti.PDE.sobolevH1VecValueL.continuous.comp_continuousOn hu)
  exact h1.sub h2

private lemma real_jcal_sub_eq {j1 j2 a1 a2 b1 b2 i1 i2 : ℝ}
    (hj1 : j1 = (1 / 2 : ℝ) * a1 - b1) (hj2 : j2 = (1 / 2 : ℝ) * a2 - b2)
    (h1 : (1 / 2 : ℝ) * a2 - (1 / 2 : ℝ) * a1 = i1) (h2 : b2 - b1 = i2) :
    j2 - j1 = i1 - i2 := by linarith

private def vecInnerBilinL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    VectorL2 Ω →L[ℝ] VectorL2 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ vec_inner_add_right Ω x y₁ y₂
          map_smul' := fun c y ↦ vec_inner_smul_right Ω c x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ
        rw [inner_smul_left, conj_trivial] }
    1 fun x y ↦ by
      change ‖⟪x, y⟫_ℝ‖ ≤ 1 * ‖x‖ * ‖y‖
      rw [one_mul, Real.norm_eq_abs]
      exact abs_real_inner_le_norm x y

private lemma HasW11DerivOn.piLpProj {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {T : ℝ} {x x' : ℝ → PiLp 2 E} (hx : HasW11DerivOn T x x') (i : ι) :
    HasW11DerivOn T (fun s ↦ x s i) (fun s ↦ x' s i) :=
  hx.comp_linear (fun v ↦ v i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ⟨1, zero_le_one, fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v i⟩

private lemma vectorL2_inner_sub_eq_integral {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {x x' : ℝ → VectorL2 Ω} {y y' : ℝ → TauCeti.PDE.SobolevH1Vec Ω}
    (hx : HasW11DerivOn T x x') (hy : HasW11DerivOn T y y')
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ⟪x t₂, TauCeti.PDE.sobolevH1VecValueL (y t₂)⟫_ℝ -
        ⟪x t₁, TauCeti.PDE.sobolevH1VecValueL (y t₁)⟫_ℝ =
      ∫ s in t₁..t₂,
        (⟪x' s, TauCeti.PDE.sobolevH1VecValueL (y s)⟫_ℝ +
          ⟪x s, TauCeti.PDE.sobolevH1VecValueL (y' s)⟫_ℝ) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ
  have hcoord : ∀ (a : VectorL2 Ω) (b : TauCeti.PDE.SobolevH1Vec Ω),
      ⟪a, TauCeti.PDE.sobolevH1VecValueL b⟫_ℝ =
        ∑ i : Fin n, ⟪a i, TauCeti.W1p.valueL (b i)⟫_ℝ := by
    intro a b
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [TauCeti.PDE.sobolevH1VecValueL_apply, TauCeti.W1p.valueL_apply]
  have hterm : ∀ i : Fin n,
      ⟪x t₂ i, TauCeti.W1p.valueL (y t₂ i)⟫_ℝ - ⟪x t₁ i, TauCeti.W1p.valueL (y t₁ i)⟫_ℝ =
        ∫ s in t₁..t₂, (⟪x' s i, TauCeti.W1p.valueL (y s i)⟫_ℝ +
          ⟪x s i, TauCeti.W1p.valueL (y' s i)⟫_ℝ) := fun i ↦
    (hx.piLpProj i).bilinear_sub_eq_integral B
      ((hy.piLpProj i).comp_clm (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) ht₁ ht₂
  have hint_le : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → ∀ i : Fin n,
      IntervalIntegrable (fun s ↦ ⟪x' s i, TauCeti.W1p.valueL (y s i)⟫_ℝ +
        ⟪x s i, TauCeti.W1p.valueL (y' s i)⟫_ℝ) volume a b := by
    intro a b ha hb hab i
    have hT0 : 0 ≤ T := ha.1.trans ha.2
    have hxi := hx.piLpProj i
    have hyi := (hy.piLpProj i).comp_clm (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    have hxc := (hxi.continuousOn hT0).mono (Icc_subset_Icc ha.1 hb.2)
    have hvc := (hyi.continuousOn hT0).mono (Icc_subset_Icc ha.1 hb.2)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (((integrable_bilin_continuousOn_left B.flip hvc (hxi.intervalIntegrable ha hb).1).add
        (integrable_bilin_continuousOn_left B hxc (hyi.intervalIntegrable ha hb).1)).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun s ↦ ⟪x' s i, TauCeti.W1p.valueL (y s i)⟫_ℝ +
        ⟪x s i, TauCeti.W1p.valueL (y' s i)⟫_ℝ) volume t₁ t₂ := fun i _ ↦ by
    rcases le_total t₁ t₂ with hle | hge
    · exact hint_le ht₁ ht₂ hle i
    · exact (hint_le ht₂ ht₁ hge i).symm
  rw [hcoord, hcoord, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Finset.sum_add_distrib, ← hcoord, ← hcoord]

private lemma intervalIntegrable_stress_inner_deriv {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) :
    IntervalIntegrable (fun s ↦
      ⟪stress S s p, symmStrainLp S.Ω (reducedMinimizerDeriv S s)⟫_ℝ) volume t₁ t₂ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hu := hasW11DerivOn_reducedMinimizer S p
  have he_lin := hu.comp_linear (symmStrainLp S.Ω) (symmStrainLp_add S.Ω)
    (symmStrainLp_smul S.Ω) ⟨‖symmStrainLp S.Ω‖, norm_nonneg _, (symmStrainLp S.Ω).le_opNorm⟩
  have hst : ContinuousOn (fun s ↦ stress S s p) (Icc t₁ t₂) := by
    have hstress : (fun s ↦ stress S s p) = fun s ↦
        S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S s p) - toSymMatrixLp S.Ω p) :=
      funext fun s ↦ stress_def S s p
    rw [hstress]
    exact ((S.C.compLpL μ).continuous.comp_continuousOn
      (((symmStrainLp S.Ω).continuous.comp_continuousOn
        (continuousOn_reducedMinimizer S p)).sub continuousOn_const)).mono
      (Icc_subset_Icc ht₁.1 ht₂.2)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    (integrable_bilin_continuousOn_left lpInnerBilinL hst (he_lin.intervalIntegrable ht₁ ht₂).1)

private lemma intervalIntegrable_force_pair_deriv {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) :
    IntervalIntegrable (fun s ↦
      ⟪S.f' s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ +
        ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizerDeriv S s)⟫_ℝ) volume t₁ t₂ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  have hu := hasW11DerivOn_reducedMinimizer S p
  have hval := hu.comp_linear TauCeti.PDE.sobolevH1VecValueL
    (sobolevH1VecValueL_add S.Ω) (sobolevH1VecValueL_smul S.Ω)
    ⟨‖TauCeti.PDE.sobolevH1VecValueL (Ω := S.Ω)‖, norm_nonneg _,
      TauCeti.PDE.sobolevH1VecValueL.le_opNorm⟩
  have huc : ContinuousOn (fun s ↦ TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p))
      (Icc t₁ t₂) :=
    (TauCeti.PDE.sobolevH1VecValueL.continuous.comp_continuousOn
      (continuousOn_reducedMinimizer S p)).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hfc : ContinuousOn S.f (Icc t₁ t₂) :=
    (S.hf.continuousOn S.hT.le).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    ((integrable_bilin_continuousOn_left (vecInnerBilinL S.Ω).flip huc
      (S.hf.intervalIntegrable ht₁ ht₂).1).add
      (integrable_bilin_continuousOn_left (vecInnerBilinL S.Ω) hfc
        (hval.intervalIntegrable ht₁ ht₂).1))

private def strainElasticBilin {n : ℕ} (S : ElastoPlasticSystem n) :
    Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] ℝ :=
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟪S.C.compLpL μ a, b⟫_ℝ
          map_add' := fun b₁ b₂ ↦ lp_sym_inner_add_right μ _ b₁ b₂
          map_smul' := fun c b ↦ lp_sym_inner_smul_right μ c _ b }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦
        (congrArg (fun z ↦ ⟪z, b⟫_ℝ) (S.C.compLpL_add μ a₁ a₂)).trans
          (lp_sym_inner_add_left μ _ _ _)
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦
        (congrArg (fun z ↦ ⟪z, b⟫_ℝ) (S.C.compLpL_smul μ c a)).trans
          (lp_sym_inner_smul_left μ c _ _) }
    ‖S.C.compLpL μ‖ fun a b ↦
      (abs_real_inner_le_norm (S.C.compLpL μ a) b).trans
        (mul_le_mul_of_nonneg_right ((S.C.compLpL μ).le_opNorm a) (norm_nonneg b))

private lemma strainElasticBilin_apply {n : ℕ} (S : ElastoPlasticSystem n)
    (a b : Lp (SymMatrix n) 2 (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    strainElasticBilin S a b =
      ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) a, b⟫_ℝ := rfl

private lemma strainElasticBilin_symm_stress {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) (s : ℝ) :
    strainElasticBilin S (symmStrainLp S.Ω (reducedMinimizerDeriv S s))
        (symmStrainLp S.Ω (reducedMinimizer S s p) - toSymMatrixLp S.Ω p) +
      strainElasticBilin S (symmStrainLp S.Ω (reducedMinimizer S s p) - toSymMatrixLp S.Ω p)
        (symmStrainLp S.Ω (reducedMinimizerDeriv S s)) =
      2 * ⟪stress S s p, symmStrainLp S.Ω (reducedMinimizerDeriv S s)⟫_ℝ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let es := symmStrainLp S.Ω (reducedMinimizer S s p) - toSymMatrixLp S.Ω p
  let eds := symmStrainLp S.Ω (reducedMinimizerDeriv S s)
  have hL := strainElasticBilin_apply S eds es
  have hR := strainElasticBilin_apply S es eds
  have hcomm : ⟪S.C.compLpL μ eds, es⟫_ℝ = ⟪S.C.compLpL μ es, eds⟫_ℝ := by
    rw [S.C.inner_compLpL, real_inner_comm]
  have hst : ⟪S.C.compLpL μ es, eds⟫_ℝ = ⟪stress S s p, eds⟫_ℝ :=
    congrArg (fun z ↦ ⟪z, eds⟫_ℝ) (stress_def S s p).symm
  linarith [hL, hR, hcomm, hst]

private lemma strain_quad_sub_eq_integral {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) :
    (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
          (symmStrainLp S.Ω (reducedMinimizer S t₂ p) - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t₂ p) - toSymMatrixLp S.Ω p⟫_ℝ -
      (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
          (symmStrainLp S.Ω (reducedMinimizer S t₁ p) - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t₁ p) - toSymMatrixLp S.Ω p⟫_ℝ =
      ∫ s in t₁..t₂, ⟪stress S s p, symmStrainLp S.Ω (reducedMinimizerDeriv S s)⟫_ℝ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let e : ℝ → Lp (SymMatrix n) 2 μ := fun t ↦
    symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p
  let e' : ℝ → Lp (SymMatrix n) 2 μ := fun s ↦ symmStrainLp S.Ω (reducedMinimizerDeriv S s)
  have hu := hasW11DerivOn_reducedMinimizer S p
  have he_lin := hu.comp_linear (symmStrainLp S.Ω) (symmStrainLp_add S.Ω)
    (symmStrainLp_smul S.Ω) ⟨‖symmStrainLp S.Ω‖, norm_nonneg _, (symmStrainLp S.Ω).le_opNorm⟩
  have he : HasW11DerivOn S.T e e' :=
    HasW11DerivOn.mk he_lin.intervalIntegrable_base fun t ht ↦ by
      dsimp only [e]; rw [he_lin.eq_zero_add_integral ht, sub_add_eq_add_sub]
  have hB_C : strainElasticBilin S (e t₂) (e t₂) - strainElasticBilin S (e t₁) (e t₁) =
      ∫ s in t₁..t₂, 2 * ⟪stress S s p, e' s⟫_ℝ :=
    (he.bilinear_sub_eq_integral (strainElasticBilin S) he ht₁ ht₂).trans
      (intervalIntegral.integral_congr fun s _ ↦ strainElasticBilin_symm_stress S p s)
  rw [intervalIntegral.integral_const_mul] at hB_C
  have hL₂ := strainElasticBilin_apply S (e t₂) (e t₂)
  have hL₁ := strainElasticBilin_apply S (e t₁) (e t₁)
  linarith [congrArg ((1 / 2 : ℝ) * ·) hB_C, hL₂, hL₁]

private lemma Jcal_eq_half_sub {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) :
    Jcal S t p = (1 / 2 : ℝ) * ⟪S.C.compLpL (volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
        (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
      symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p⟫_ℝ -
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ :=
  (Jcal_def S t p).trans (elasticEnergyValue_def S t (reducedMinimizer S t p) p)

/-- Fundamental theorem of calculus for `Jcal S · p` on `[0, S.T]`. -/
theorem Jcal_sub_eq_integral {n : ℕ} (S : ElastoPlasticSystem n) (p : PlasticitySpace S.Ω)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) :
    Jcal S t₂ p - Jcal S t₁ p = ∫ s in t₁..t₂, energyTimeDeriv S s p := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let e' : ℝ → Lp (SymMatrix n) 2 μ := fun s ↦ symmStrainLp S.Ω (reducedMinimizerDeriv S s)
  have h1 := strain_quad_sub_eq_integral S p ht₁ ht₂
  have h2 := vectorL2_inner_sub_eq_integral S.hf (hasW11DerivOn_reducedMinimizer S p) ht₁ ht₂
  have hsub : Jcal S t₂ p - Jcal S t₁ p =
      (∫ s in t₁..t₂, ⟪stress S s p, e' s⟫_ℝ) -
        (∫ s in t₁..t₂, (⟪S.f' s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ +
          ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizerDeriv S s)⟫_ℝ)) :=
    real_jcal_sub_eq (Jcal_eq_half_sub S t₁ p) (Jcal_eq_half_sub S t₂ p) h1 h2
  have hint1 : IntervalIntegrable (fun s ↦ ⟪stress S s p, e' s⟫_ℝ) volume t₁ t₂ :=
    intervalIntegrable_stress_inner_deriv S p ht₁ ht₂
  have hint2 : IntervalIntegrable (fun s ↦
      ⟪S.f' s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ +
        ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizerDeriv S s)⟫_ℝ) volume t₁ t₂ :=
    intervalIntegrable_force_pair_deriv S p ht₁ ht₂
  rw [hsub, ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hel : ⟪stress S s p, symmStrainLp S.Ω (correctorTimeDeriv S s : _)⟫_ℝ =
      ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (correctorTimeDeriv S s : _)⟫_ℝ :=
    reducedMinimizer_eulerLagrange S s p (correctorTimeDeriv S s).property
  have hde : e' s = symmStrainLp S.Ω (S.g' s) +
      symmStrainLp S.Ω (correctorTimeDeriv S s : _) :=
    symmStrainLp_add S.Ω (S.g' s) (correctorTimeDeriv S s : _)
  have hdv : TauCeti.PDE.sobolevH1VecValueL (reducedMinimizerDeriv S s) =
      TauCeti.PDE.sobolevH1VecValueL (S.g' s) +
        TauCeti.PDE.sobolevH1VecValueL (correctorTimeDeriv S s : _) :=
    sobolevH1VecValueL_add S.Ω (S.g' s) (correctorTimeDeriv S s : _)
  have h1s : ⟪stress S s p, e' s⟫_ℝ =
      ⟪stress S s p, symmStrainLp S.Ω (S.g' s)⟫_ℝ +
        ⟪stress S s p, symmStrainLp S.Ω (correctorTimeDeriv S s : _)⟫_ℝ :=
    (congrArg (fun z ↦ ⟪stress S s p, z⟫_ℝ) hde).trans (lp_sym_inner_add_right μ _ _ _)
  have h2s : ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizerDeriv S s)⟫_ℝ =
      ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (S.g' s)⟫_ℝ +
        ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (correctorTimeDeriv S s : _)⟫_ℝ :=
    (congrArg (fun z ↦ ⟪S.f s, z⟫_ℝ) hdv).trans (vec_inner_add_right S.Ω _ _ _)
  rw [h1s, h2s, energyTimeDeriv_def]
  exact real_euler_deriv_alg _ _ _ _ _ hel

/-- Interval integrability of `s ↦ energyTimeDeriv S s p` on subintervals of `[0, S.T]`. -/
theorem intervalIntegrable_energyTimeDeriv {n : ℕ} (S : ElastoPlasticSystem n)
    (p : PlasticitySpace S.Ω) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) :
    IntervalIntegrable (fun s ↦ energyTimeDeriv S s p) volume t₁ t₂ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hst : ContinuousOn (fun s ↦ stress S s p) (Icc t₁ t₂) := by
    have hstress : (fun s ↦ stress S s p) = fun s ↦
        S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S s p) - toSymMatrixLp S.Ω p) :=
      funext fun s ↦ stress_def S s p
    rw [hstress]
    exact ((S.C.compLpL μ).continuous.comp_continuousOn
      (((symmStrainLp S.Ω).continuous.comp_continuousOn
        (continuousOn_reducedMinimizer S p)).sub continuousOn_const)).mono
      (Icc_subset_Icc ht₁.1 ht₂.2)
  have huc : ContinuousOn (fun s ↦ TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p))
      (Icc t₁ t₂) :=
    (TauCeti.PDE.sobolevH1VecValueL.continuous.comp_continuousOn
      (continuousOn_reducedMinimizer S p)).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hfc : ContinuousOn S.f (Icc t₁ t₂) :=
    (S.hf.continuousOn S.hT.le).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hg' := (S.hg.comp_linear (symmStrainLp S.Ω) (symmStrainLp_add S.Ω)
    (symmStrainLp_smul S.Ω) ⟨‖symmStrainLp S.Ω‖, norm_nonneg _,
      (symmStrainLp S.Ω).le_opNorm⟩).intervalIntegrable ht₁ ht₂
  have hg'v := (S.hg.comp_linear TauCeti.PDE.sobolevH1VecValueL
    (sobolevH1VecValueL_add S.Ω) (sobolevH1VecValueL_smul S.Ω)
    ⟨‖TauCeti.PDE.sobolevH1VecValueL (Ω := S.Ω)‖, norm_nonneg _,
      TauCeti.PDE.sobolevH1VecValueL.le_opNorm⟩).intervalIntegrable ht₁ ht₂
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    (((integrable_bilin_continuousOn_left lpInnerBilinL hst hg'.1).sub
      (integrable_bilin_continuousOn_left lpInnerBilinL.flip huc
        (S.hf.intervalIntegrable ht₁ ht₂).1)).sub
      (integrable_bilin_continuousOn_left lpInnerBilinL hfc hg'v.1))

/-- Incremental energy-dissipation functional
`Fcal(t, p, q) := Jcal(t, p + q) - Jcal(t, p) + Dcal_I(q)`. -/
def Fcal {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p q : PlasticitySpace S.Ω) : EReal :=
  ((Jcal S t (p + q) - Jcal S t p : ℝ) : EReal) + DcalI S q

/-- Definitional unfolding of `Fcal`. -/
theorem Fcal_def {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p q : PlasticitySpace S.Ω) :
    Fcal S t p q = ((Jcal S t (p + q) - Jcal S t p : ℝ) : EReal) + DcalI S q := by rfl

private lemma real_energy_change_clean {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] (T : E₀ →L[ℝ] E₀) (hT : ∀ a b, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ)
    {e₁ e₀ epq : E₀} (hadd : epq = e₁ + e₀)
    {j1 jpq j0 fq f1 f0 s0 sint : ℝ}
    (hj1 : j1 = (1 / 2 : ℝ) * ⟪T e₁, e₁⟫_ℝ - f1)
    (hjpq : jpq = (1 / 2 : ℝ) * ⟪T epq, epq⟫_ℝ - fq)
    (hj0 : j0 = (1 / 2 : ℝ) * ⟪T e₀, e₀⟫_ℝ)
    (hf : fq = f1 + f0)
    (hs : ⟪T e₁, e₀⟫_ℝ = s0 - sint)
    (hel : s0 = f0) :
    jpq - j1 = -(sint) + j0 := by
  rw [hjpq, hadd, quad_add_eq T hT e₁ e₀, hs, hel, hf, hj1, hj0]
  ring

/-- Energy-change decomposition:
`Fcal(t, p, q) = -(∫_Ω σ(t, p) : q dx) + J0(q) + DcalI(q)`. -/
theorem energyChange_eq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p q : PlasticitySpace S.Ω) :
    Fcal S t p q =
      (((-(∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪stress S t p x, (q x : SymMatrix n)⟫_ℝ) + J0 S q : ℝ) : EReal) +
        DcalI S q) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hE : symmStrainLp S.Ω (reducedMinimizer S t (p + q)) =
      symmStrainLp S.Ω (reducedMinimizer S t p) + symmStrainLp S.Ω (zeroForceMinimizer S q) :=
    (congrArg (symmStrainLp S.Ω) (reducedMinimizer_add S t p q)).trans
      (symmStrainLp_add S.Ω (reducedMinimizer S t p) (zeroForceMinimizer S q))
  have hadd_e : symmStrainLp S.Ω (reducedMinimizer S t (p + q)) - toSymMatrixLp S.Ω (p + q) =
      (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) +
        (symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q) :=
    (congrArg₂ (· - ·) hE (toSymMatrixLp_add S.Ω p q)).trans
      (lp_sym_add_sub_add_comm μ _ _ _ _)
  have hel : ⟪stress S t p, symmStrainLp S.Ω (zeroForceMinimizer S q)⟫_ℝ =
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (zeroForceMinimizer S q)⟫_ℝ :=
    reducedMinimizer_eulerLagrange S t p (zeroForceMinimizer_mem S q)
  have he₀ : ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (zeroForceMinimizer S q) - toSymMatrixLp S.Ω q⟫_ℝ =
      ⟪stress S t p, symmStrainLp S.Ω (zeroForceMinimizer S q)⟫_ℝ -
        ⟪stress S t p, toSymMatrixLp S.Ω q⟫_ℝ :=
    (congrArg (fun z ↦ ⟪z, symmStrainLp S.Ω (zeroForceMinimizer S q) -
        toSymMatrixLp S.Ω q⟫_ℝ) (stress_def S t p).symm).trans
      (inner_sub_right (stress S t p) _ _)
  have hval : TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t (p + q)) =
      TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p) +
        TauCeti.PDE.sobolevH1VecValueL (zeroForceMinimizer S q) :=
    (congrArg TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer_add S t p q)).trans
      (sobolevH1VecValueL_add S.Ω _ _)
  have hlin : ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t (p + q))⟫_ℝ =
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ +
        ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (zeroForceMinimizer S q)⟫_ℝ :=
    (congrArg (fun z ↦ ⟪S.f t, z⟫_ℝ) hval).trans (vec_inner_add_right S.Ω _ _ _)
  have hs_eq : ⟪stress S t p, symmStrainLp S.Ω (zeroForceMinimizer S q)⟫_ℝ -
      ⟪stress S t p, toSymMatrixLp S.Ω q⟫_ℝ =
      ⟪stress S t p, symmStrainLp S.Ω (zeroForceMinimizer S q)⟫_ℝ -
        ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪stress S t p x, (q x : SymMatrix n)⟫_ℝ :=
    congrArg (⟪stress S t p, symmStrainLp S.Ω (zeroForceMinimizer S q)⟫_ℝ - ·)
      (stress_inner_eq_integral S t p q)
  have hJ := real_energy_change_clean (S.C.compLpL μ) (S.C.inner_compLpL μ) hadd_e
    rfl rfl rfl hlin (he₀.trans hs_eq) hel
  have hF : Fcal S t p q = ((Jcal S t (p + q) - Jcal S t p : ℝ) : EReal) + DcalI S q := rfl
  exact hF ▸ congrArg (fun r : ℝ ↦ (r : EReal) + DcalI S q) hJ

/-- One-step constrained incremental minimizers `argmin_P (Jcal(t, ·) + Dcal_I(· - p))`. -/
def stepMinimizers {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) : Set (PlasticitySpace S.Ω) :=
  {p' | ∀ q : PlasticitySpace S.Ω,
    (Jcal S t p' : EReal) + DcalI S (p' - p) ≤ (Jcal S t q : EReal) + DcalI S (q - p)}

/-- Membership characterization in `stepMinimizers`. -/
@[simp, grind =]
theorem mem_stepMinimizers_iff {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p p' : PlasticitySpace S.Ω) :
    p' ∈ stepMinimizers S t p ↔ ∀ q : PlasticitySpace S.Ω,
      (Jcal S t p' : EReal) + DcalI S (p' - p) ≤ (Jcal S t q : EReal) + DcalI S (q - p) := by rfl

/-- Translation equivalence
`\argmin_P (Jcal(t, ·) + Dcal_I(· - p)) = {p} + \argmin_P Fcal(t, p, ·)`. -/
theorem mem_stepMinimizers_iff_Fcal {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p p' : PlasticitySpace S.Ω) :
    p' ∈ stepMinimizers S t p ↔ ∀ q : PlasticitySpace S.Ω, Fcal S t p (p' - p) ≤ Fcal S t p q := by
  have hshift : ∀ a : PlasticitySpace S.Ω,
      (Jcal S t p : EReal) + Fcal S t p a = (Jcal S t (p + a) : EReal) + DcalI S a := fun a ↦ by
    rw [Fcal_def, ← add_assoc, ← EReal.coe_add, add_sub_cancel]
  have h1 : (Jcal S t p : EReal) + Fcal S t p (p' - p) =
      (Jcal S t p' : EReal) + DcalI S (p' - p) := by
    rw [hshift (p' - p), add_sub_cancel]
  rw [mem_stepMinimizers_iff]
  constructor
  · intro h q
    refine (EReal.addLECancellable_coe (Jcal S t p)).add_le_add_iff_left.mp ?_
    rw [h1, hshift q]
    have hq := h (p + q)
    rwa [add_sub_cancel_left] at hq
  · intro h q
    have hq := (EReal.addLECancellable_coe (Jcal S t p)).add_le_add_iff_left.mpr (h (q - p))
    rwa [h1, hshift (q - p), add_sub_cancel] at hq

/-- Any one-step minimizer `p' ∈ stepMinimizers S t p` satisfies `p' - p ∈ S.I` and
`Jcal(t, p') + Dcal(p' - p) ≤ Jcal(t, p)`. -/
theorem stepMinimizers_energy_drop {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {p p' : PlasticitySpace S.Ω} (hp' : p' ∈ stepMinimizers S t p) :
    p' - p ∈ S.I ∧ Jcal S t p' + Dcal S (p' - p) ≤ Jcal S t p := by
  have hle := hp' p
  rw [sub_self, DcalI_zero, add_zero] at hle
  have hmem : p' - p ∈ S.I := by
    by_contra hnot
    rw [DcalI_of_not_mem S hnot, EReal.coe_add_top] at hle
    exact not_le_of_gt (EReal.coe_lt_top _) hle
  rw [DcalI_of_mem S hmem, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact ⟨hmem, hle⟩

private lemma real_stress_le_iff (a b c : ℝ) : 0 ≤ (-(a) + b) + c ↔ a ≤ c + b := by
  constructor <;> intro h <;> linarith

/-- Effective constrained stability domain characterization: `p` is incrementally stable at time
`t` iff `∫_Ω σ(t, p) : q dx ≤ Dcal(q) + J0(q)` for every `q ∈ I`. -/
theorem self_mem_stepMinimizers_iff_stress {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) :
    p ∈ stepMinimizers S t p ↔
      ∀ q ∈ S.I,
        ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪stress S t p x, (q x : SymMatrix n)⟫_ℝ ≤
          Dcal S q + J0 S q := by
  rw [mem_stepMinimizers_iff_Fcal]
  have h0 : Fcal S t p (p - p) = 0 := by
    rw [sub_self, Fcal_def, add_zero, sub_self, EReal.coe_zero, DcalI_zero, add_zero]
  simp_rw [h0]
  constructor
  · intro h q hq
    have hle := h q
    rw [energyChange_eq, DcalI_of_mem S hq, ← EReal.coe_add] at hle
    have hle' := EReal.coe_nonneg.mp hle
    exact (real_stress_le_iff _ _ _).mp hle'
  · intro h q
    by_cases hq : q ∈ S.I
    · rw [energyChange_eq, DcalI_of_mem S hq, ← EReal.coe_add]
      have hle' : 0 ≤ (-(∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪stress S t p x, (q x : SymMatrix n)⟫_ℝ) + J0 S q) + Dcal S q :=
        (real_stress_le_iff _ _ _).mpr (h q hq)
      exact EReal.coe_nonneg.mpr hle'
    · rw [Fcal_def, DcalI_of_not_mem S hq, EReal.coe_add_top]
      exact le_top

end EnergyAndReduced

end Papers.arxiv_2609_37584.ElastoPlasticity
