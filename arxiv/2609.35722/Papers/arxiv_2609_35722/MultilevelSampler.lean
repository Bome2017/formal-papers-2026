module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2609_35722.Bianchi
public import Papers.arxiv_2609_35722.CochainComplex
public import Papers.arxiv_2609_35722.Conditioning
public import Papers.arxiv_2609_35722.Refinement
public import Papers.arxiv_2609_35722.SingleLevel
public import Papers.arxiv_2609_35722.TreeReconstruction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# Multilevel Plaquette-Space Sampler, Reverse-KL, Estimators, and Thermodynamic Integration

This module formalizes the Multilevel Plaquette-Space Sampler (PSS) hierarchy, unit-Jacobian
pushforward density transfer, concrete $U(1)$ multilevel rollout exactness and closed-cochain
telescoping log-densities, reverse Kullback–Leibler variational objective and constant-Jacobian
shift invariance, self-normalized importance-sampling diagnostics and effective sample size (ESS)
bounds, Jensen downward bias of model-normalized KL estimators, compact $U(1)$ thermodynamic
integration on free-angle tori (with measurable principal-branch torus unwrapping), and concrete
multilevel chain witnesses ($4\mathrm{D}$ $U(1)$ $2^4 \to 4^4$ and $2\mathrm{D}$ $SU(2)$
$2^2 \to 16^2$) from `arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `map_withDensity_of_measurePreserving`, `log_pushforwardDensity_map`, `multilevelRollout`,
  `log_multilevelChainDensity_eq`, `chainExtent`, `u1MultilevelRollout`,
  `u1MultilevelRollout_exact`, `log_u1ClosedMultilevelChainDensity_eq`: unit-Jacobian density
  transfer, multilevel PSS rollout, concrete $U(1)$ lattice refinement rollout exactness, and
  closed-cochain telescoping log-density.
- `integral_log_add_action_eq_klDiv_sub_log_partition`, `rklObjective_scaled_le_iff`: reverse-KL
  objective and constant-Jacobian shift invariance.
- `essRatio`, `selfNormalizedEst`, `effectiveSampleSize_le_one_div_topWeightShare_sq`,
  `evidenceRecovery_eq_exp_sub_kl`, `integral_partitionEst_eq`, `integral_klSelfNormEst_le_klDiv`:
  importance-sampling diagnostics, top-weight ESS cap, $\hat{Z}$ unbiasedness, and Jensen bias.
- `u1AnglePartitionFunction`, `u1HaarPartitionFunction_pos`, `log_u1AnglePartitionFunction_eq`,
  `hasDerivAt_log_u1AnglePartitionFunction`, `unwrapAddCircle`, `completeTorusPlaquette2D`,
  `u1AnglePartitionFunction_nonvacuity_2d`, `u1_4d_multilevel_chain_nonvacuity`,
  `su2_2d_multilevel_chain_nonvacuity`: $U(1)$ thermodynamic integration, measurable torus-angle
  completion witness, and benchmark chains.

## Source correspondence

- `main/02_method.tex` (`sec:method`, `eq:refine_ml`, `eq:chain`, `eq:rkl`, `alg:sampler`)
- `main/03_experiments.tex` (`sec:exp`, `eq:diagnostics`), `appendix/03_single_level.tex`
- `appendix/05_solve_support.tex` (`tab:support`), `appendix/06_verification.tex` (`app:verify`),
  `appendix/07_architecture.tex` (`app:arch`, `eq:logq`, `tab:arch`)
- `appendix/09_reference_values.tex` (`app:reference`), `appendix/10_estimators.tex`
  (`app:estimation`, `eq:logz_convention`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators

private lemma integrable_sum_finset {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) h2,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Multilevel Pushforward Density Transfer and Telescoping Log-Density -/

/-- Pushforward real density $(R_\# q_F)(P) = q_F(R^{-1}(P))$ under a unit-Jacobian bijection. -/
def pushforwardDensity {F V : Type*} (R : F ≃ V) (q_F : F → ℝ) (P : V) : ℝ := q_F (R.symm P)

theorem pushforwardDensity_def {F V : Type*} (R : F ≃ V) (q_F : F → ℝ) :
    pushforwardDensity R q_F = fun P ↦ q_F (R.symm P) := by rfl

@[simp, grind =] theorem pushforwardDensity_apply {F V : Type*} (R : F ≃ V) (q_F : F → ℝ) (P : V) :
    pushforwardDensity R q_F P = q_F (R.symm P) := by rfl

@[grind =] theorem pushforwardDensity_map {F V : Type*} (R : F ≃ V) (q_F : F → ℝ) (f : F) :
    pushforwardDensity R q_F (R f) = q_F f := by simp [pushforwardDensity]

/-- Unit-Jacobian pushforward density transfer (`eq:refine_ml`, `eq:logq`). -/
theorem map_withDensity_of_measurePreserving {F V : Type*} [MeasurableSpace F] [MeasurableSpace V]
    {μ_F : Measure F} {μ_V : Measure V} (R : F ≃ᵐ V) (hR : MeasurePreserving R μ_F μ_V)
    (q_tilde : F → ENNReal) :
    Measure.map R (μ_F.withDensity q_tilde) = μ_V.withDensity (fun P ↦ q_tilde (R.symm P)) := by
  rw [R.map_withDensity, hR.map_eq]

/-- Real-density specialization of `map_withDensity_of_measurePreserving`. -/
theorem map_withDensity_ofReal_of_measurePreserving {F V : Type*} [MeasurableSpace F]
    [MeasurableSpace V] {μ_F : Measure F} {μ_V : Measure V} (R : F ≃ᵐ V)
    (hR : MeasurePreserving R μ_F μ_V) (q_F : F → ℝ) :
    Measure.map R (μ_F.withDensity fun f ↦ ENNReal.ofReal (q_F f)) =
      μ_V.withDensity fun P ↦ ENNReal.ofReal (pushforwardDensity R.toEquiv q_F P) :=
  map_withDensity_of_measurePreserving R hR fun f ↦ ENNReal.ofReal (q_F f)

/-- Zero-Jacobian log-density transfer at $P = R(f)$: $\log q_V(R(f)) = \log q_F(f)$. -/
theorem log_pushforwardDensity_map {F V : Type*} (R : F ≃ V) (q_F : F → ℝ) (f : F) :
    Real.log (pushforwardDensity R q_F (R f)) = Real.log (q_F f) := by rw [pushforwardDensity_map]

section MultilevelRollout

variable {n : ℕ} {Ω : Type*} {P_level : Fin (n + 1) → Type*} {F_0 : Type*} {F_step : Fin n → Type*}

/-- Forward coarse-to-fine trajectory `(P^(0), ..., P^(n))` of Multilevel PSS (`alg:sampler`). -/
def multilevelRollout (R_0 : Ω → F_0 → P_level 0)
    (R_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → P_level i.succ)
    (ω : Ω) (f_0 : F_0) (f_step : (i : Fin n) → F_step i) (k : Fin (n + 1)) : P_level k :=
  Fin.induction (R_0 ω f_0) (fun i p ↦ R_step i p ω (f_step i)) k

@[simp, grind =] theorem multilevelRollout_zero (R_0 : Ω → F_0 → P_level 0)
    (R_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → P_level i.succ)
    (ω : Ω) (f_0 : F_0) (f_step : (i : Fin n) → F_step i) :
    multilevelRollout R_0 R_step ω f_0 f_step 0 = R_0 ω f_0 := by exact Fin.induction_zero _ _

@[simp, grind =] theorem multilevelRollout_succ (R_0 : Ω → F_0 → P_level 0)
    (R_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → P_level i.succ)
    (ω : Ω) (f_0 : F_0) (f_step : (i : Fin n) → F_step i) (i : Fin n) :
    multilevelRollout R_0 R_step ω f_0 f_step i.succ =
      R_step i (multilevelRollout R_0 R_step ω f_0 f_step i.castSucc) ω (f_step i) := by
  exact Fin.induction_succ _ _ i

/-- Accumulated log-density $\ell$ along `multilevelRollout` (`alg:sampler`, `eq:logq`). -/
noncomputable def multilevelLogDensity (R_0 : Ω → F_0 → P_level 0)
    (R_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → P_level i.succ)
    (q_Ω : Ω → ℝ) (q_0 : Ω → F_0 → ℝ)
    (q_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → ℝ)
    (ω : Ω) (f_0 : F_0) (f_step : (i : Fin n) → F_step i) : ℝ :=
  let P := multilevelRollout R_0 R_step ω f_0 f_step
  Real.log (q_Ω ω) + Real.log (q_0 ω f_0) +
    ∑ i : Fin n, Real.log (q_step i (P i.castSucc) ω (f_step i))

theorem multilevelLogDensity_def (R_0 : Ω → F_0 → P_level 0)
    (R_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → P_level i.succ)
    (q_Ω : Ω → ℝ) (q_0 : Ω → F_0 → ℝ)
    (q_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → ℝ)
    (ω : Ω) (f_0 : F_0) (f_step : (i : Fin n) → F_step i) :
    multilevelLogDensity R_0 R_step q_Ω q_0 q_step ω f_0 f_step =
      Real.log (q_Ω ω) + Real.log (q_0 ω f_0) +
        ∑ i : Fin n, Real.log (q_step i (multilevelRollout R_0 R_step ω f_0 f_step i.castSucc) ω
          (f_step i)) := by rfl

/-- Exact multilevel log-density factorization (`eq:chain` and `eq:logq`). -/
theorem log_multilevelChainDensity_eq (R_0 : Ω → F_0 ≃ P_level 0)
    (R_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i ≃ P_level i.succ)
    (q_Ω : Ω → ℝ) (q_0 : Ω → F_0 → ℝ)
    (q_step : (i : Fin n) → P_level i.castSucc → Ω → F_step i → ℝ)
    (ω : Ω) (f_0 : F_0) (f_step : (i : Fin n) → F_step i)
    (hq_Ω : 0 < q_Ω ω) (hq_0 : 0 < q_0 ω f_0)
    (hq_step : ∀ i : Fin n, 0 < q_step i
      (multilevelRollout (fun ω' ↦ R_0 ω') (fun j p ω' ↦ R_step j p ω') ω f_0 f_step i.castSucc)
      ω (f_step i)) :
    let P := multilevelRollout (fun ω' ↦ R_0 ω') (fun j p ω' ↦ R_step j p ω') ω f_0 f_step
    Real.log (q_Ω ω * q_0 ω ((R_0 ω).symm (P 0)) *
        ∏ i : Fin n, q_step i (P i.castSucc) ω ((R_step i (P i.castSucc) ω).symm (P i.succ))) =
      multilevelLogDensity (fun ω' ↦ R_0 ω') (fun j p ω' ↦ R_step j p ω')
        q_Ω q_0 q_step ω f_0 f_step := by
  intro P
  have hP0 : (R_0 ω).symm (P 0) = f_0 := by simp [P]
  have hPi : ∀ i : Fin n, (R_step i (P i.castSucc) ω).symm (P i.succ) = f_step i := fun i ↦ by
    simp [P]
  have hprod_pos : 0 < ∏ i : Fin n, q_step i (P i.castSucc) ω (f_step i) :=
    Finset.prod_pos fun i _ ↦ hq_step i
  simp_rw [hP0, hPi]
  rw [Real.log_mul (mul_pos hq_Ω hq_0).ne' hprod_pos.ne', Real.log_mul hq_Ω.ne' hq_0.ne',
    Real.log_prod fun i _ ↦ (hq_step i).ne', multilevelLogDensity_def]

end MultilevelRollout

/-- Log importance weight $\log w = -S(P^{(n)}) - \ell$ returned by `alg:sampler`. -/
def multilevelLogWeight {P_final : Type*} (S : P_final → ℝ) (P : P_final) (ℓ : ℝ) : ℝ := -S P - ℓ

theorem multilevelLogWeight_def {P_final : Type*} (S : P_final → ℝ) (P : P_final) (ℓ : ℝ) :
    multilevelLogWeight S P ℓ = -S P - ℓ := by rfl

/-- Exponentiating `multilevelLogWeight` recovers $w = e^{-S(P)} / q$ whenever $q > 0$. -/
theorem exp_multilevelLogWeight {P_final : Type*} (S : P_final → ℝ) (P : P_final) {q_val : ℝ}
    (hq : 0 < q_val) :
    Real.exp (multilevelLogWeight S P (Real.log q_val)) = Real.exp (-S P) / q_val := by
  rw [multilevelLogWeight_def, Real.exp_sub, Real.exp_log hq]

/-- Validity predicate $\mathcal{V}$ characterizing link-realizable plaquette fields. -/
def IsValidPlaquetteField {d : ℕ} (L : Fin d → ℕ) (G : Type*) [Group G]
    (P : PlaquetteField d L G) : Prop := ∃ U : LinkField d L G, P = plaquetteFieldOfLinks U

@[simp, grind =] theorem isValidPlaquetteField_iff {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    {P : PlaquetteField d L G} :
    IsValidPlaquetteField L G P ↔ ∃ U : LinkField d L G, P = plaquetteFieldOfLinks U := Iff.rfl

/-- Link-derived plaquette fields are valid and satisfy all Bianchi and surface closures. -/
theorem isValidPlaquetteField_plaquetteFieldOfLinks {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) :
    IsValidPlaquetteField L G (plaquetteFieldOfLinks U) ∧
      (∀ x : TorusSite d L, ∀ c : CubeIdx d, bianchiCubeProduct U x c.1.1 c.1.2.1 c.1.2.2 = 1) ∧
      (∀ x₀ : TorusSite d L, ∀ μ ν : Fin d, planeSurfaceProduct U x₀ μ ν =
        holonomy U x₀ μ * holonomy U x₀ ν * (holonomy U x₀ μ)⁻¹ * (holonomy U x₀ ν)⁻¹) :=
  ⟨⟨U, rfl⟩, bianchiCubeProduct_cubeIdx_eq_one U, planeSurfaceProduct_eq_holonomy_commutator U⟩

/-! ### Concrete Multilevel Lattice Refinement Rollout and Closed-Cochain Log-Density -/

/-- Lattice extent schedule across an $n$-step anisotropic refinement chain starting at `L₀` and
doubling coordinate `μ i` at step `i : Fin n`. -/
@[expose] def chainExtent {d n : ℕ} (L₀ : Fin d → ℕ) (μ : Fin n → Fin d) :
    Fin (n + 1) → (Fin d → ℕ) :=
  Fin.induction L₀ fun i L_curr ↦ doubleExtent L_curr (μ i)

@[simp, grind =] theorem chainExtent_zero {d n : ℕ} (L₀ : Fin d → ℕ) (μ : Fin n → Fin d) :
    chainExtent L₀ μ 0 = L₀ := rfl

@[simp, grind =] theorem chainExtent_succ {d n : ℕ} (L₀ : Fin d → ℕ) (μ : Fin n → Fin d)
    (i : Fin n) : chainExtent L₀ μ i.succ = doubleExtent (chainExtent L₀ μ i.castSucc) (μ i) := rfl

/-- Positivity (`NeZero`) of every coordinate extent at every level of `chainExtent L₀ μ`. -/
instance instNeZeroChainExtent {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) (k : Fin (n + 1)) (α : Fin d) : NeZero (chainExtent L₀ μ k α) := by
  induction k using Fin.induction generalizing α with
  | zero => rw [chainExtent_zero]; infer_instance
  | succ i ih => exact @instNeZeroDoubleExtent d (chainExtent L₀ μ i.castSucc) ih (μ i) α

/-- Concrete $U(1)$ multilevel unwrapped plaquette rollout (`alg:sampler`, `eq:classes`) starting
from a coarse 2-cochain `Φ₀` and applying `u1RefinementCompletion` along `μ i` at each step. -/
def u1MultilevelRollout {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)] (μ : Fin n → Fin d)
    (Φ₀ : Cochain2 d L₀)
    (F_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) :
    (k : Fin (n + 1)) → Cochain2 d (chainExtent L₀ μ k) :=
  multilevelRollout (P_level := fun k ↦ Cochain2 d (chainExtent L₀ μ k)) (fun _ : Unit ↦ id)
    (fun i Φ_prev _ F_i ↦ u1RefinementCompletion (chainExtent L₀ μ i.castSucc) (μ i) Φ_prev F_i)
    () Φ₀ F_step

@[simp, grind =] theorem u1MultilevelRollout_zero {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) (Φ₀ : Cochain2 d L₀)
    (F_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) :
    u1MultilevelRollout L₀ μ Φ₀ F_step 0 = Φ₀ :=
  multilevelRollout_zero _ _ () Φ₀ F_step

@[simp, grind =] theorem u1MultilevelRollout_succ {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) (Φ₀ : Cochain2 d L₀)
    (F_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ)
    (i : Fin n) :
    u1MultilevelRollout L₀ μ Φ₀ F_step i.succ =
      u1RefinementCompletion (chainExtent L₀ μ i.castSucc) (μ i)
        (u1MultilevelRollout L₀ μ Φ₀ F_step i.castSucc) (F_step i) :=
  multilevelRollout_succ _ _ () Φ₀ F_step i

/-- Exact constraint satisfaction and coarse-blocking consistency across every level of
`u1MultilevelRollout`: if `u1SystemMap d L₀ Φ₀ = 0`, then at every level `k : Fin (n + 1)` the
unwrapped field lies in `LinearMap.range coboundary1`, its exponentiated `Circle` plaquette field
satisfies `IsValidPlaquetteField`, and `angleBlockMap` recovers the preceding coarse level. -/
theorem u1MultilevelRollout_exact {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) {Φ₀ : Cochain2 d L₀} (hΦ₀ : u1SystemMap d L₀ Φ₀ = 0)
    (F_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) :
    let P := u1MultilevelRollout L₀ μ Φ₀ F_step
    (∀ k : Fin (n + 1), coboundary2 (P k) = 0 ∧ planeFlux (P k) = 0 ∧
      u1SystemMap d (chainExtent L₀ μ k) (P k) = 0 ∧
      P k ∈ LinearMap.range (coboundary1 (d := d) (L := chainExtent L₀ μ k)) ∧
      IsValidPlaquetteField (chainExtent L₀ μ k) Circle (fun x f ↦ Circle.exp (P k x f))) ∧
    IsValidPlaquetteField (chainExtent L₀ μ (Fin.last n)) Circle
      (fun x f ↦ Circle.exp (P (Fin.last n) x f)) ∧
    (∀ i : Fin n,
      angleBlockMap d (chainExtent L₀ μ i.castSucc) (μ i) (P i.succ) = P i.castSucc) := by
  intro P
  have hsys : ∀ k : Fin (n + 1), u1SystemMap d (chainExtent L₀ μ k) (P k) = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => dsimp only [P]; rw [u1MultilevelRollout_zero]; exact hΦ₀
    | succ i ih =>
      rw [u1SystemMap_apply, Prod.mk_eq_zero] at ih
      let L_i := chainExtent L₀ μ i.castSucc
      let ψ : Cochain2 d (doubleExtent L_i (μ i)) :=
        u1RefinementCompletion L_i (μ i) (P i.castSucc) (F_step i)
      have hψ_B : coboundary2 ψ = 0 := coboundary2_u1RefinementCompletion L_i (μ i) ih.1 (F_step i)
      have hψ_lvl : u1LevelSystemMap L_i (μ i) ψ = (0, P i.castSucc) := by
        rw [u1LevelSystemMap_apply, angleBlockLinearMap_apply, hψ_B,
          angleBlockMap_u1RefinementCompletion]
      have hψ_F : planeFlux ψ = 0 := by
        rw [← (coboundary2_and_planeFlux_of_u1LevelSystemMap_eq L_i (μ i) hψ_lvl).2, ih.2]
      rw [u1SystemMap_apply, Prod.mk_eq_zero]
      dsimp only [P]; rw [u1MultilevelRollout_succ]; exact ⟨hψ_B, hψ_F⟩
  have hlevel : ∀ k : Fin (n + 1), coboundary2 (P k) = 0 ∧ planeFlux (P k) = 0 ∧
      u1SystemMap d (chainExtent L₀ μ k) (P k) = 0 ∧
      P k ∈ LinearMap.range (coboundary1 (d := d) (L := chainExtent L₀ μ k)) ∧
      IsValidPlaquetteField (chainExtent L₀ μ k) Circle (fun x f ↦ Circle.exp (P k x f)) := by
    intro k
    have hk := hsys k
    obtain ⟨hk1, hk2⟩ := Prod.mk_eq_zero.mp (u1SystemMap_apply (P k) ▸ hk)
    obtain ⟨θ, hθ⟩ : P k ∈ LinearMap.range (coboundary1 (d := d) (L := chainExtent L₀ μ k)) := by
      rw [← ker_u1SystemMap]; exact LinearMap.mem_ker.mpr hk
    refine ⟨hk1, hk2, hk, ⟨θ, hθ⟩, ⟨fun x α ↦ Circle.exp (θ x α), ?_⟩⟩
    ext x f; rw [← hθ, coboundary1_apply, circle_exp_plaquetteAngle, plaquetteFieldOfLinks_apply]
  refine ⟨hlevel, (hlevel (Fin.last n)).2.2.2.2, fun i ↦ ?_⟩
  dsimp only [P]; rw [u1MultilevelRollout_succ, angleBlockMap_u1RefinementCompletion]

/-- Fiber equivalence on Bianchi-closed fine 2-cochains over a fixed coarse closed cochain `Φ`,
derived directly from `u1RefinementClosedEquiv` (`Conditioning.lean`). -/
@[expose] def u1ClosedFiberEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (Φ : LinearMap.ker (coboundary2 (d := d) (L := L))) :
    (RefinementAngleIdx d L μ → ℝ) ≃
      { ψ : LinearMap.ker (coboundary2 (d := d) (L := doubleExtent L μ)) //
          (u1RefinementClosedEquiv d L μ ψ).1 = Φ } where
  toFun F := ⟨(u1RefinementClosedEquiv d L μ).symm (Φ, F), by rw [LinearEquiv.apply_symm_apply]⟩
  invFun ψ := (u1RefinementClosedEquiv d L μ ψ.1).2
  left_inv F := by simp
  right_inv := fun ⟨ψ, hψ⟩ ↦ by
    apply Subtype.ext
    have hpair : u1RefinementClosedEquiv d L μ ψ = (Φ, (u1RefinementClosedEquiv d L μ ψ).2) :=
      Prod.ext hψ rfl
    simp [← hpair]

/-- Closed-cochain trajectory in `LinearMap.ker coboundary2` across `chainExtent L₀ μ`
generated by `u1RefinementClosedEquiv`. -/
@[expose] def u1ClosedRollout {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) (Φ₀ : LinearMap.ker (coboundary2 (d := d) (L := L₀)))
    (f_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) :
    (k : Fin (n + 1)) → LinearMap.ker (coboundary2 (d := d) (L := chainExtent L₀ μ k)) :=
  Fin.induction Φ₀ fun i Φ_prev ↦
    (u1RefinementClosedEquiv d (chainExtent L₀ μ i.castSucc) (μ i)).symm (Φ_prev, f_step i)

/-- Coarse-blocking fiber membership predicate along `u1ClosedRollout` (`True` at level `0`, and
coarse-blocking equality to the previous rollout state at each refinement step `i.succ`). -/
@[expose] def IsInU1ClosedFiber {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) (Φ₀ : LinearMap.ker (coboundary2 (d := d) (L := L₀)))
    (f_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) :
    (k : Fin (n + 1)) → LinearMap.ker (coboundary2 (d := d) (L := chainExtent L₀ μ k)) → Prop :=
  Fin.induction (fun _ ↦ True) fun i _ ψ ↦
    (u1RefinementClosedEquiv d (chainExtent L₀ μ i.castSucc) (μ i) ψ).1 =
      u1ClosedRollout L₀ μ Φ₀ f_step i.castSucc

/-- Concrete closed-cochain instantiation of `log_multilevelChainDensity_eq` across an $n$-step
anisotropic $U(1)$ refinement chain via `u1RefinementClosedEquiv` (`eq:chain`, `eq:logq`). -/
theorem log_u1ClosedMultilevelChainDensity_eq {d n : ℕ} (L₀ : Fin d → ℕ) [∀ α, NeZero (L₀ α)]
    (μ : Fin n → Fin d) {Ω F₀ : Type*}
    (R₀ : Ω → F₀ ≃ LinearMap.ker (coboundary2 (d := d) (L := L₀)))
    (q_Ω : Ω → ℝ) (q₀ : Ω → F₀ → ℝ)
    (q_step : (i : Fin n) →
      LinearMap.ker (coboundary2 (d := d) (L := chainExtent L₀ μ i.castSucc)) → Ω →
      (RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) → ℝ)
    (ω : Ω) (f₀ : F₀)
    (f_step : (i : Fin n) → RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ)
    (hq_Ω : 0 < q_Ω ω) (hq₀ : 0 < q₀ ω f₀)
    (hq_step : ∀ i : Fin n,
      0 < q_step i (u1ClosedRollout L₀ μ (R₀ ω f₀) f_step i.castSucc) ω (f_step i)) :
    let P_lvl := fun k : Fin (n + 1) ↦
      { ψ : LinearMap.ker (coboundary2 (d := d) (L := chainExtent L₀ μ k)) //
          IsInU1ClosedFiber L₀ μ (R₀ ω f₀) f_step k ψ }
    let R₀_fib : Ω → F₀ ≃ P_lvl 0 := fun ω' ↦
      (R₀ ω').trans ⟨fun ψ ↦ ⟨ψ, trivial⟩, fun p ↦ p.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let R_step : (i : Fin n) → P_lvl i.castSucc → Ω →
        (RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) ≃ P_lvl i.succ :=
      fun i _ _ ↦ u1ClosedFiberEquiv (chainExtent L₀ μ i.castSucc) (μ i)
        (u1ClosedRollout L₀ μ (R₀ ω f₀) f_step i.castSucc)
    let q_fib : (i : Fin n) → P_lvl i.castSucc → Ω →
        (RefinementAngleIdx d (chainExtent L₀ μ i.castSucc) (μ i) → ℝ) → ℝ :=
      fun i p ω' F_i ↦ q_step i p.1 ω' F_i
    let P := multilevelRollout (P_level := P_lvl) (fun ω' ↦ R₀_fib ω')
      (fun j p ω' ↦ R_step j p ω') ω f₀ f_step
    (∀ k : Fin (n + 1), (P k).1 = u1ClosedRollout L₀ μ (R₀ ω f₀) f_step k) ∧
      Real.log (q_Ω ω * q₀ ω ((R₀_fib ω).symm (P 0)) *
        ∏ i : Fin n, q_fib i (P i.castSucc) ω ((R_step i (P i.castSucc) ω).symm (P i.succ))) =
        multilevelLogDensity (P_level := P_lvl) (fun ω' ↦ R₀_fib ω')
          (fun j p ω' ↦ R_step j p ω') q_Ω q₀ q_fib ω f₀ f_step := by
  intro P_lvl R₀_fib R_step q_fib P
  have hval : ∀ k : Fin (n + 1), (P k).1 = u1ClosedRollout L₀ μ (R₀ ω f₀) f_step k := fun k ↦ by
    induction k using Fin.induction <;> rfl
  refine ⟨hval, log_multilevelChainDensity_eq R₀_fib R_step q_Ω q₀ q_fib ω f₀ f_step hq_Ω hq₀ ?_⟩
  intro i; dsimp only [q_fib]; rw [hval i.castSucc]; exact hq_step i

/-! ### Reverse Kullback–Leibler Objective and Constant-Jacobian Shift Invariance -/

/-- Variational reverse Kullback–Leibler identity (`eq:rkl`):
$\int (\log q_{\mathrm{dens}}(x) + S(x)) \,\mathrm{d}q = \mathrm{KL}(q \| p) - \log Z$. -/
theorem integral_log_add_action_eq_klDiv_sub_log_partition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {S q_dens : X → ℝ} {Z : ℝ}
    (hS_meas : Measurable S) (hq_meas : Measurable q_dens) (hZ : 0 < Z)
    (hp_prob : IsProbabilityMeasure
      (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-S x) / Z)))
    (hq_prob : IsProbabilityMeasure
      (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)))
    (hq_pos : ∀ᵐ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)), 0 < q_dens x)
    (hlog_int : Integrable (fun x ↦ Real.log (q_dens x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)))
    (hS_int : Integrable S (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x))) :
    let p := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-S x) / Z)
    let q := μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)
    ∫ x, (Real.log (q_dens x) + S x) ∂q =
      (InformationTheory.klDiv q p).toReal - Real.log Z := by
  intro p q
  let fp : X → ENNReal := fun x ↦ ENNReal.ofReal (Real.exp (-S x) / Z)
  let fq : X → ENNReal := fun x ↦ ENNReal.ofReal (q_dens x)
  have hfp_meas : Measurable fp := (hS_meas.neg.exp.div_const Z).ennreal_ofReal
  have hfp_pos : ∀ x, 0 < Real.exp (-S x) / Z := fun x ↦ div_pos (Real.exp_pos _) hZ
  have hμp : μ ≪ p :=
    absolutelyContinuous_withDensity_ofReal (hS_meas.neg.exp.div_const Z).aemeasurable
      (Filter.Eventually.of_forall hfp_pos)
  have hqμ : q ≪ μ := withDensity_absolutelyContinuous μ fq
  have hrn_right := Measure.rnDeriv_withDensity_right q μ hfp_meas.aemeasurable
    (Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hfp_pos x)).ne')
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn_μ : q.rnDeriv p =ᵐ[μ] fun x ↦ (fp x)⁻¹ * fq x := by
    filter_upwards [hrn_right, Measure.rnDeriv_withDensity μ hq_meas.ennreal_ofReal] with x h1 h2
    rw [h1, h2]
  have hllr_q : llr q p =ᵐ[q] fun x ↦ (Real.log (q_dens x) + S x) + Real.log Z := by
    filter_upwards [hqμ.ae_le hrn_μ, hq_pos] with x hrn hx_pos
    simp only [llr_def]
    rw [hrn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hfp_pos x).le,
      ENNReal.toReal_ofReal hx_pos.le, inv_div,
      Real.log_mul (div_pos hZ (Real.exp_pos _)).ne' hx_pos.ne',
      Real.log_div hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hmass : q Set.univ = p Set.univ := by
    rw [@measure_univ _ _ q hq_prob, @measure_univ _ _ p hp_prob]
  have hkl : (InformationTheory.klDiv q p).toReal = ∫ x, llr q p x ∂q :=
    InformationTheory.toReal_klDiv_of_measure_eq (hqμ.trans hμp) hmass
  have hsum_int : Integrable (fun x ↦ Real.log (q_dens x) + S x) q := hlog_int.add hS_int
  rw [hkl, integral_congr_ae hllr_q, integral_add hsum_int (integrable_const (Real.log Z))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right]

/-- Constant-Jacobian shift of the reverse-KL objective (`prop:abelian` remark): dividing the model
density by $J > 0$ shifts $\int (\log(q_{\mathrm{dens}} / J) + S) \,\mathrm{d}q$ by $-\log J$. -/
theorem integral_log_div_const_add_action {X : Type*} [MeasurableSpace X] {q : Measure X}
    [IsProbabilityMeasure q] {S q_dens : X → ℝ} {J : ℝ} (hJ : 0 < J)
    (hq_pos : ∀ᵐ x ∂q, 0 < q_dens x)
    (hlog_int : Integrable (fun x ↦ Real.log (q_dens x)) q) (hS_int : Integrable S q) :
    ∫ x, (Real.log (q_dens x / J) + S x) ∂q =
      (∫ x, (Real.log (q_dens x) + S x) ∂q) - Real.log J := by
  have hae : (fun x ↦ Real.log (q_dens x / J) + S x) =ᵐ[q]
      fun x ↦ (Real.log (q_dens x) + S x) - Real.log J := by
    filter_upwards [hq_pos] with x hx; rw [Real.log_div hx.ne' hJ.ne']; ring
  have hsum_int : Integrable (fun x ↦ Real.log (q_dens x) + S x) q := hlog_int.add hS_int
  rw [integral_congr_ae hae, integral_sub hsum_int (integrable_const (Real.log J))]
  simp

/-- Minimizer invariance of the reverse-KL objective under a constant positive Jacobian $J > 0$. -/
theorem rklObjective_scaled_le_iff {X : Type*} [MeasurableSpace X]
    {q₁ q₂ : Measure X} [IsProbabilityMeasure q₁] [IsProbabilityMeasure q₂]
    {S q_dens₁ q_dens₂ : X → ℝ} {J : ℝ} (hJ : 0 < J)
    (hq₁_pos : ∀ᵐ x ∂q₁, 0 < q_dens₁ x) (hq₂_pos : ∀ᵐ x ∂q₂, 0 < q_dens₂ x)
    (hlog₁ : Integrable (fun x ↦ Real.log (q_dens₁ x)) q₁)
    (hlog₂ : Integrable (fun x ↦ Real.log (q_dens₂ x)) q₂)
    (hS₁ : Integrable S q₁) (hS₂ : Integrable S q₂) :
    (∫ x, (Real.log (q_dens₁ x / J) + S x) ∂q₁ ≤
      ∫ x, (Real.log (q_dens₂ x / J) + S x) ∂q₂) ↔
    (∫ x, (Real.log (q_dens₁ x) + S x) ∂q₁ ≤
      ∫ x, (Real.log (q_dens₂ x) + S x) ∂q₂) := by
  rw [integral_log_div_const_add_action hJ hq₁_pos hlog₁ hS₁,
    integral_log_div_const_add_action hJ hq₂_pos hlog₂ hS₂, sub_le_sub_iff_right]

/-! ### Importance-Sampling Estimators, ESS Bounds, and Log-Z Convention -/

/-- Normalized ESS per draw $\mathrm{ESS} = \mathrm{ESS}_{\mathrm{Kong}}(\hat{w}) / N$. -/
noncomputable def essRatio {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) / (N : ℝ)

theorem essRatio_def {N : ℕ} (w : Fin N → ℝ) : essRatio w =
    ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) / (N : ℝ) := by rfl

/-- Self-normalized importance-sampling estimator $\hat{\mathcal{O}} = \sum_i \hat{w}_i O_i$. -/
noncomputable def selfNormalizedEst {N : ℕ} (w O : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ProbabilityTheory.normalizeWeights w i * O i

theorem selfNormalizedEst_def {N : ℕ} (w O : Fin N → ℝ) :
    selfNormalizedEst w O = ∑ i : Fin N, ProbabilityTheory.normalizeWeights w i * O i := by rfl

/-- Ratio form $\hat{\mathcal{O}} = (\sum_i w_i O_i) / \sum_i w_i$ of `selfNormalizedEst`. -/
theorem selfNormalizedEst_eq_div {N : ℕ} (w O : Fin N → ℝ) :
    selfNormalizedEst w O = (∑ i : Fin N, w i * O i) / ∑ i : Fin N, w i := by
  simp only [selfNormalizedEst_def, ProbabilityTheory.normalizeWeights_apply, div_mul_eq_mul_div,
    Finset.sum_div]

/-- Relative accuracy $\mathrm{RA} = \hat{\mathcal{O}} / \mathcal{O}^{\mathrm{ref}} - 1$. -/
noncomputable def relativeAccuracy (O_hat O_ref : ℝ) : ℝ := O_hat / O_ref - 1

theorem relativeAccuracy_def (O_hat O_ref : ℝ) : relativeAccuracy O_hat O_ref = O_hat / O_ref - 1 :=
  by rfl

/-- Top-weight share $t = (\max_i w_i) / \sum_i w_i$ (`app:estimation`). -/
noncomputable def topWeightShare {N : ℕ} [NeZero N] (w : Fin N → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty w) / ∑ i : Fin N, w i

theorem topWeightShare_def {N : ℕ} [NeZero N] (w : Fin N → ℝ) :
    topWeightShare w = (Finset.univ.sup' Finset.univ_nonempty w) / ∑ i : Fin N, w i := by rfl

/-- Sample-mean partition-function estimator $\hat{Z} = \frac{1}{N} \sum_i w_i$. -/
noncomputable def partitionEst {N : ℕ} (w : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, w i

theorem partitionEst_def {N : ℕ} (w : Fin N → ℝ) : partitionEst w = (N : ℝ)⁻¹ * ∑ i : Fin N, w i :=
  by rfl

/-- True-normalization KL estimator $\mathrm{KL} = \log Z - \frac{1}{N} \sum_i \log w_i$. -/
noncomputable def klTrueEst {N : ℕ} (Z : ℝ) (w : Fin N → ℝ) : ℝ :=
  Real.log Z - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (w i)

theorem klTrueEst_def {N : ℕ} (Z : ℝ) (w : Fin N → ℝ) :
    klTrueEst Z w = Real.log Z - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (w i) := by rfl

/-- Self-normalized KL estimator $\widehat{\mathrm{KL}} = \log \hat{Z} - N^{-1} \sum_i \log w_i$. -/
noncomputable def klSelfNormEst {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  Real.log (partitionEst w) - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (w i)

theorem klSelfNormEst_def {N : ℕ} (w : Fin N → ℝ) :
    klSelfNormEst w = Real.log (partitionEst w) - (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (w i) := by rfl

/-- Evidence recovery ratio $R = \hat{Z} / Z$ (`app:estimation`). -/
noncomputable def evidenceRecovery {N : ℕ} (Z : ℝ) (w : Fin N → ℝ) : ℝ := partitionEst w / Z

theorem evidenceRecovery_def {N : ℕ} (Z : ℝ) (w : Fin N → ℝ) :
    evidenceRecovery Z w = partitionEst w / Z := by rfl

/-- Closed-form ratio identity $\mathrm{ESS} = (\sum_i w_i)^2 / (N \sum_i w_i^2)$. -/
theorem essRatio_eq_formula {N : ℕ} (w : Fin N → ℝ) :
    essRatio w = (∑ i : Fin N, w i) ^ 2 / ((N : ℝ) * ∑ i : Fin N, w i ^ 2) := by
  rw [essRatio_def, ProbabilityTheory.effectiveSampleSize_apply]
  simp only [ProbabilityTheory.normalizeWeights_apply, div_pow, ← Finset.sum_div, inv_div]
  rw [div_div, mul_comm (∑ i : Fin N, w i ^ 2) (N : ℝ)]

/-- Sharp bounds $1 / N \le \mathrm{ESS} \le 1$ for nonnegative weights with a positive entry. -/
theorem essRatio_bounds {N : ℕ} {w : Fin N → ℝ}
    (hw_nonneg : ∀ i : Fin N, 0 ≤ w i) (hw_pos : ∃ i : Fin N, 0 < w i) :
    1 / (N : ℝ) ≤ essRatio w ∧ essRatio w ≤ 1 := by
  rcases hw_pos with ⟨i₀, hi₀⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact Fin.elim0 i₀)
  have hlo := ProbabilityTheory.one_le_effectiveSampleSize_normalizeWeights hw_nonneg ⟨i₀, hi₀⟩
  have hhi := ProbabilityTheory.effectiveSampleSize_normalizeWeights_le_card hw_nonneg ⟨i₀, hi₀⟩
  rw [Fintype.card_fin] at hhi; rw [essRatio_def]
  exact ⟨div_le_div_of_nonneg_right hlo hN_pos.le, (div_le_one hN_pos).mpr hhi⟩

/-- Constant-Jacobian cancellation in `ProbabilityTheory.normalizeWeights`. -/
theorem normalizeWeights_const_mul {κ : Type*} [Fintype κ] {c : ℝ} (hc : c ≠ 0) (w : κ → ℝ) :
    ProbabilityTheory.normalizeWeights (fun i ↦ c * w i) =
      ProbabilityTheory.normalizeWeights w := by
  ext i; simp only [ProbabilityTheory.normalizeWeights_apply, ← Finset.mul_sum]
  exact mul_div_mul_left (w i) (∑ l : κ, w l) hc

/-- Scalar-multiplication form of `normalizeWeights_const_mul`. -/
theorem normalizeWeights_smul {κ : Type*} [Fintype κ] {c : ℝ} (hc : c ≠ 0) (w : κ → ℝ) :
    ProbabilityTheory.normalizeWeights (c • w) = ProbabilityTheory.normalizeWeights w :=
  normalizeWeights_const_mul hc w

/-- Constant-Jacobian cancellation in `selfNormalizedEst`. -/
theorem selfNormalizedEst_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (w O : Fin N → ℝ) :
    selfNormalizedEst (c • w) O = selfNormalizedEst w O := by
  rw [selfNormalizedEst_def, normalizeWeights_smul hc, ← selfNormalizedEst_def]

/-- Constant-Jacobian cancellation in `essRatio`. -/
theorem essRatio_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (w : Fin N → ℝ) :
    essRatio (c • w) = essRatio w := by
  rw [essRatio_def, normalizeWeights_smul hc, ← essRatio_def]

/-- Constant-Jacobian cancellation in `topWeightShare` for $c > 0$. -/
theorem topWeightShare_smul {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (w : Fin N → ℝ) :
    topWeightShare (c • w) = topWeightShare w := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (c • w) =
      c * Finset.univ.sup' Finset.univ_nonempty w := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty (c • w) fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' w hi) hc.le
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
      rw [heq]; exact Finset.le_sup' (c • w) hi₀
  rw [topWeightShare_def, topWeightShare_def, hsup]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact mul_div_mul_left _ _ hc.ne'

/-- Constant-Jacobian cancellation in `klSelfNormEst` for $c > 0$ and $w_i > 0$. -/
theorem klSelfNormEst_smul {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) {w : Fin N → ℝ}
    (hw : ∀ i : Fin N, 0 < w i) : klSelfNormEst (c • w) = klSelfNormEst w := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hp_pos : 0 < partitionEst w :=
    mul_pos (inv_pos.mpr hN_pos) (Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty)
  have hp_smul : partitionEst (c • w) = c * partitionEst w := by
    simp only [partitionEst_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  have hlog_sum : ∑ i : Fin N, Real.log ((c • w) i) =
      (N : ℝ) * Real.log c + ∑ i : Fin N, Real.log (w i) := by
    have hterm : ∀ i : Fin N, Real.log ((c • w) i) = Real.log c + Real.log (w i) := fun i ↦
      Real.log_mul hc.ne' (hw i).ne'
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [klSelfNormEst_def, klSelfNormEst_def, hp_smul, Real.log_mul hc.ne' hp_pos.ne', hlog_sum,
    mul_add, inv_mul_cancel_left₀ hN_pos.ne']; ring

/-- Constant positive weights achieve unit effective sample size ratio $\mathrm{ESS} = 1$. -/
theorem essRatio_const {N : ℕ} [NeZero N] {w₀ : ℝ} (hw₀ : 0 < w₀) :
    essRatio (fun _ : Fin N ↦ w₀) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw_ne : w₀ ≠ 0 := hw₀.ne'
  rw [essRatio_eq_formula]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hw_ne, hN_ne]

/-- Collapsed-support ESS pitfall (`main/03_experiments.tex`): constant weights yield
$\mathrm{ESS} = 1$ even while relative accuracy is $O_0 / O_{\mathrm{ref}} - 1$. -/
theorem essRatio_const_pitfall {N : ℕ} [NeZero N] {w₀ : ℝ} (hw₀ : 0 < w₀) (O₀ O_ref : ℝ) :
    essRatio (fun _ : Fin N ↦ w₀) = 1 ∧
      selfNormalizedEst (fun _ : Fin N ↦ w₀) (fun _ : Fin N ↦ O₀) = O₀ ∧
      relativeAccuracy (selfNormalizedEst (fun _ : Fin N ↦ w₀) (fun _ : Fin N ↦ O₀)) O_ref =
        O₀ / O_ref - 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hest : selfNormalizedEst (fun _ : Fin N ↦ w₀) (fun _ : Fin N ↦ O₀) = O₀ := by
    rw [selfNormalizedEst_eq_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_div_cancel_left₀ O₀ (mul_ne_zero hN_ne hw₀.ne')]
  exact ⟨essRatio_const hw₀, hest, by rw [relativeAccuracy_def, hest]⟩

/-- Sharp top-weight cap $\mathrm{ESS}_{\mathrm{Kong}}(\hat{w}) \le 1 / t^2$ (`app:estimation`). -/
theorem effectiveSampleSize_le_one_div_topWeightShare_sq {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hw_nonneg : ∀ i : Fin N, 0 ≤ w i) (hw_pos : ∃ i : Fin N, 0 < w i) :
    ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) ≤
      1 / (topWeightShare w) ^ 2 := by
  rcases hw_pos with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ i : Fin N, w i :=
    Finset.sum_pos' (fun i _ ↦ hw_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  obtain ⟨i_max, hi_max_mem, hi_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  have ht_pos : 0 < topWeightShare w :=
    div_pos (lt_of_lt_of_le hi₀ (Finset.le_sup' w (Finset.mem_univ i₀))) hsum_pos
  have hsq_le : (topWeightShare w) ^ 2 ≤
      ∑ i : Fin N, (ProbabilityTheory.normalizeWeights w i) ^ 2 := by
    rw [topWeightShare_def, hi_max_eq, ← ProbabilityTheory.normalizeWeights_apply]
    exact Finset.single_le_sum
      (fun i _ ↦ sq_nonneg (ProbabilityTheory.normalizeWeights w i)) hi_max_mem
  rw [ProbabilityTheory.effectiveSampleSize_apply, one_div]
  exact inv_anti₀ (sq_pos_of_pos ht_pos) hsq_le

/-- Scaled form $N \cdot \mathrm{ESS} \le 1 / t^2$ of the sharp top-weight cap. -/
theorem mul_essRatio_le_one_div_topWeightShare_sq {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hw_nonneg : ∀ i : Fin N, 0 ≤ w i) (hw_pos : ∃ i : Fin N, 0 < w i) :
    (N : ℝ) * essRatio w ≤ 1 / (topWeightShare w) ^ 2 := by
  rw [essRatio_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  exact effectiveSampleSize_le_one_div_topWeightShare_sq hw_nonneg hw_pos

/-- Evidence recovery identity $R = \exp(\widehat{\mathrm{KL}} - \mathrm{KL})$. -/
theorem evidenceRecovery_eq_exp_sub_kl {N : ℕ} [NeZero N] {Z : ℝ} (hZ : 0 < Z)
    {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 < w i) :
    evidenceRecovery Z w = Real.exp (klSelfNormEst w - klTrueEst Z w) := by
  have hp_pos : 0 < partitionEst w := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
    (Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty)
  have hdiff : klSelfNormEst w - klTrueEst Z w = Real.log (evidenceRecovery Z w) := by
    rw [klSelfNormEst_def, klTrueEst_def, evidenceRecovery_def, Real.log_div hp_pos.ne' hZ.ne']
    ring
  rw [hdiff, Real.exp_log (show 0 < evidenceRecovery Z w from div_pos hp_pos hZ)]

/-- Log-$Z$ convention gap identity $\widehat{\mathrm{KL}} = \mathrm{KL} - \log(1 / R)$. -/
theorem klSelfNormEst_eq_klTrueEst_sub_log_inv_evidenceRecovery {N : ℕ} [NeZero N] {Z : ℝ}
    (hZ : 0 < Z) {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 < w i) :
    klSelfNormEst w = klTrueEst Z w - Real.log (1 / evidenceRecovery Z w) := by
  have hp_pos : 0 < partitionEst w := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
    (Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty)
  rw [klSelfNormEst_def, klTrueEst_def, evidenceRecovery_def, one_div, Real.log_inv,
    Real.log_div hp_pos.ne' hZ.ne']
  ring

/-- Single-draw unbiasedness of the importance weight $e^{-S} / q_{\mathrm{dens}}$. -/
theorem integral_importanceWeight_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S q_dens : X → ℝ} (hq_meas : Measurable q_dens) (hq_pos : ∀ x, 0 < q_dens x) :
    let q := μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)
    ∫ x, (Real.exp (-S x) / q_dens x) ∂q = ∫ x, Real.exp (-S x) ∂μ := by
  intro q
  rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hq_pos x).le, smul_eq_mul, mul_div_cancel₀ _ (hq_pos x).ne']

/-- $N$-sample unbiasedness of `partitionEst` under $q^{\otimes N}$ (`app:estimation`). -/
theorem integral_partitionEst_eq {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S q_dens : X → ℝ} (hq_meas : Measurable q_dens) (hq_pos : ∀ x, 0 < q_dens x)
    (hS_int : Integrable (fun x ↦ Real.exp (-S x)) μ)
    (hq_prob : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x))) :
    let q := μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)
    let P_prod := Measure.pi fun _ : Fin N ↦ q
    ∫ xs : Fin N → X, partitionEst (fun i ↦ Real.exp (-S (xs i)) / q_dens (xs i)) ∂P_prod =
      ∫ x, Real.exp (-S x) ∂μ := by
  intro q P_prod
  have : IsProbabilityMeasure q := hq_prob
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let w_fn : X → ℝ := fun x ↦ Real.exp (-S x) / q_dens x
  have hw_int : Integrable w_fn q := by
    rw [integrable_withDensity_iff hq_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hS_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [w_fn]; rw [ENNReal.toReal_ofReal (hq_pos x).le, div_mul_cancel₀ _ (hq_pos x).ne']
  simp only [partitionEst_def]
  rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦
    integrable_comp_eval (μ := fun _ : Fin N ↦ q) hw_int]
  have hterm : ∀ i : Fin N,
      (∫ xs : Fin N → X, w_fn (xs i) ∂P_prod) = ∫ x, Real.exp (-S x) ∂μ := fun i ↦ by
    rw [integral_comp_eval (μ := fun _ : Fin N ↦ q) hw_int.aestronglyMeasurable]
    exact integral_importanceWeight_eq hq_meas hq_pos
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN_ne]

/-- Jensen downward bias $\mathbb{E}_P[\log \hat{Z}] \le \log Z$ (`app:estimation`). -/
theorem integral_log_le_log_of_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z_hat : Ω → ℝ} {Z : ℝ}
    (hpos : ∀ ω, 0 < Z_hat ω) (hZ_int : Integrable Z_hat P)
    (hlog_int : Integrable (fun ω ↦ Real.log (Z_hat ω)) P) (hmean : ∫ ω, Z_hat ω ∂P = Z) :
    ∫ ω, Real.log (Z_hat ω) ∂P ≤ Real.log Z := by
  have hZ_pos : 0 < Z := by
    have hsupp : Function.support Z_hat = Set.univ := Set.eq_univ_of_forall fun ω ↦ (hpos ω).ne'
    rw [← hmean, integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) hZ_int, hsupp,
      measure_univ]; exact zero_lt_one
  have hbound : ∀ ω, Real.log (Z_hat ω) ≤ Real.log Z + Z_hat ω / Z - 1 := fun ω ↦ by
    have hsub := Real.log_le_sub_one_of_pos (div_pos (hpos ω) hZ_pos)
    rw [Real.log_div (hpos ω).ne' hZ_pos.ne'] at hsub; linarith
  have h1_int : Integrable (fun ω ↦ Real.log Z + Z_hat ω / Z) P :=
    (integrable_const (Real.log Z)).add (hZ_int.div_const Z)
  calc ∫ ω, Real.log (Z_hat ω) ∂P
      ≤ ∫ ω, (Real.log Z + Z_hat ω / Z - 1) ∂P :=
        integral_mono hlog_int (h1_int.sub (integrable_const 1)) hbound
    _ = (Real.log Z + (∫ ω, Z_hat ω ∂P) / Z) - 1 := by
        rw [integral_sub h1_int (integrable_const 1),
          integral_add (integrable_const (Real.log Z)) (hZ_int.div_const Z), integral_div]; simp
    _ = Real.log Z := by rw [hmean, div_self hZ_pos.ne']; ring

/-- Unbiasedness of `klTrueEst` and Jensen bias of `klSelfNormEst` under $q^{\otimes N}$. -/
theorem integral_klSelfNormEst_le_klDiv {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {S q_dens : X → ℝ} {Z : ℝ}
    (hS_meas : Measurable S) (hq_meas : Measurable q_dens) (hq_pos : ∀ x, 0 < q_dens x)
    (hS_exp_int : Integrable (fun x ↦ Real.exp (-S x)) μ) (hZ_eq : ∫ x, Real.exp (-S x) ∂μ = Z)
    (hp_prob : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-S x) / Z)))
    (hq_prob : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)))
    (hlog_q_int : Integrable (fun x ↦ Real.log (q_dens x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)))
    (hS_q_int : Integrable S (μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)))
    (hlog_part_int : Integrable
      (fun xs : Fin N → X ↦
        Real.log (partitionEst (fun i ↦ Real.exp (-S (xs i)) / q_dens (xs i))))
      (Measure.pi fun _ : Fin N ↦ μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x))) :
    let p := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-S x) / Z)
    let q := μ.withDensity fun x ↦ ENNReal.ofReal (q_dens x)
    let P_prod := Measure.pi fun _ : Fin N ↦ q
    let W : (Fin N → X) → Fin N → ℝ := fun xs i ↦ Real.exp (-S (xs i)) / q_dens (xs i)
    (∫ xs, klTrueEst Z (W xs) ∂P_prod = (InformationTheory.klDiv q p).toReal) ∧
      (∫ xs, klSelfNormEst (W xs) ∂P_prod ≤ (InformationTheory.klDiv q p).toReal) := by
  intro p q P_prod W
  have : IsProbabilityMeasure q := hq_prob
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hw_pos : ∀ x, 0 < Real.exp (-S x) / q_dens x := fun x ↦ div_pos (Real.exp_pos _) (hq_pos x)
  have hZ_mean : ∫ xs, partitionEst (W xs) ∂P_prod = Z :=
    (integral_partitionEst_eq hq_meas hq_pos hS_exp_int hq_prob).trans hZ_eq
  have hpart_pos : ∀ xs : Fin N → X, 0 < partitionEst (W xs) := fun xs ↦
    mul_pos (inv_pos.mpr hN_pos) (Finset.sum_pos (fun i _ ↦ hw_pos (xs i)) Finset.univ_nonempty)
  have hw_q_int : Integrable (fun x ↦ Real.exp (-S x) / q_dens x) q := by
    rw [integrable_withDensity_iff hq_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hS_exp_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hq_pos x).le, div_mul_cancel₀ _ (hq_pos x).ne']
  have hpart_int : Integrable (fun xs ↦ partitionEst (W xs)) P_prod :=
    (integrable_sum_finset Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ q) hw_q_int).const_mul (N : ℝ)⁻¹
  have hZ_pos : 0 < Z := by
    have hsupp : Function.support (fun xs ↦ partitionEst (W xs)) = Set.univ :=
      Set.eq_univ_of_forall fun xs ↦ (hpart_pos xs).ne'
    rw [← hZ_mean, integral_pos_iff_support_of_nonneg (fun xs ↦ (hpart_pos xs).le) hpart_int,
      hsupp, measure_univ]; exact zero_lt_one
  have hlog_w_eq : ∀ x, Real.log (Real.exp (-S x) / q_dens x) =
      -(Real.log (q_dens x) + S x) := fun x ↦ by
    rw [Real.log_div (Real.exp_pos _).ne' (hq_pos x).ne', Real.log_exp]; ring
  have hlog_w_q_int : Integrable (fun x ↦ Real.log (Real.exp (-S x) / q_dens x)) q := by
    simp_rw [hlog_w_eq]; exact (hlog_q_int.add hS_q_int).neg
  have hsum_log_int : Integrable (fun xs : Fin N → X ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (W xs i)) P_prod :=
    (integrable_sum_finset Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ q) hlog_w_q_int).const_mul (N : ℝ)⁻¹
  have hmean_log : ∫ xs : Fin N → X, ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (W xs i)) ∂P_prod =
      -(∫ x, (Real.log (q_dens x) + S x) ∂q) := by
    rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ q) hlog_w_q_int]
    have hterm : ∀ i : Fin N,
        (∫ xs : Fin N → X, Real.log (W xs i) ∂P_prod) =
          -(∫ x, (Real.log (q_dens x) + S x) ∂q) := fun i ↦ by
      rw [integral_comp_eval (μ := fun _ : Fin N ↦ q) hlog_w_q_int.aestronglyMeasurable]
      simp_rw [hlog_w_eq]; exact integral_neg _
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hN_pos.ne']
  have hrkl := integral_log_add_action_eq_klDiv_sub_log_partition hS_meas hq_meas hZ_pos hp_prob
    hq_prob (Filter.Eventually.of_forall hq_pos) hlog_q_int hS_q_int
  have htrue : ∫ xs, klTrueEst Z (W xs) ∂P_prod = (InformationTheory.klDiv q p).toReal := by
    simp only [klTrueEst_def]
    rw [integral_sub (integrable_const (Real.log Z)) hsum_log_int, hmean_log]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith [hrkl]
  refine ⟨htrue, ?_⟩
  have hjensen := integral_log_le_log_of_integral_eq hpart_pos hpart_int hlog_part_int hZ_mean
  simp only [klSelfNormEst_def]
  rw [integral_sub hlog_part_int hsum_log_int, ← htrue]
  simp only [klTrueEst_def]
  rw [integral_sub (integrable_const (Real.log Z)) hsum_log_int, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]; linarith [hjensen]

/-! ### Thermodynamic Integration and Partition Function Normalization -/

/-- Product normalized Haar probability measure on the compact free-angle torus
`F → AddCircle (2 * Real.pi)`. -/
noncomputable def angleTorusHaarProb (F : Type*) [Fintype F] :
    Measure (F → AddCircle (2 * Real.pi)) :=
  Measure.pi fun _ : F ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩

theorem angleTorusHaarProb_def (F : Type*) [Fintype F] :
    angleTorusHaarProb F =
      Measure.pi fun _ : F ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by rfl

/-- Product normalized Haar measure `angleTorusHaarProb F` is a probability measure. -/
instance instIsProbabilityMeasureAngleTorusHaarProb (F : Type*) [Fintype F] :
    IsProbabilityMeasure (angleTorusHaarProb F) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [angleTorusHaarProb_def]; infer_instance

/-- Raw angle-measure partition function $Z_{\mathrm{angle}}(\beta) = (2\pi)^{|F|} \int
e^{-S_{\mathrm{shifted}}(\varphi(f))} \,\mathrm{d}\mu_{\mathrm{Haar}}(f)$ (`app:reference`). -/
noncomputable def u1AnglePartitionFunction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] (φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L) (β : ℝ) : ℝ :=
  (2 * Real.pi) ^ Fintype.card F *
    ∫ f, Real.exp (-u1ShiftedAction d L β (φ f)) ∂angleTorusHaarProb F

theorem u1AnglePartitionFunction_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] (φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L) (β : ℝ) :
    u1AnglePartitionFunction d L φ β =
      (2 * Real.pi) ^ Fintype.card F *
        ∫ f, Real.exp (-u1ShiftedAction d L β (φ f)) ∂angleTorusHaarProb F := by rfl

/-- Haar-normalized $U(1)$ Wilson-action partition function $Z_{\mathrm{Haar}}(\beta) =
\int e^{-S_{\mathrm{Wilson}}(\varphi(f))} \,\mathrm{d}\mu_{\mathrm{Haar}}(f)$ (`app:reference`). -/
noncomputable def u1HaarPartitionFunction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] (φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L) (β : ℝ) : ℝ :=
  ∫ f, Real.exp (-u1WilsonAction d L β (φ f)) ∂angleTorusHaarProb F

theorem u1HaarPartitionFunction_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] (φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L) (β : ℝ) :
    u1HaarPartitionFunction d L φ β =
      ∫ f, Real.exp (-u1WilsonAction d L β (φ f)) ∂angleTorusHaarProb F := by rfl

private lemma u1ShiftedAction_eq_sum_one_sub_cos (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (ψ : Cochain2 d L) :
    u1ShiftedAction d L β ψ =
      β * ∑ x : TorusSite d L, ∑ p : FaceIdx d, (1 - Real.cos (ψ x p)) := by
  rw [u1ShiftedAction_eq_add_const, u1WilsonAction_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_faceIdx,
    card_torusSite, nsmul_eq_mul, Nat.cast_mul]; ring

private lemma measurable_sum_finset {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommMonoid Y] [MeasurableAdd₂ Y] (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_u1WilsonAction {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {F : Type*} {φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L}
    (hφ : Measurable φ) (β : ℝ) :
    Measurable fun f ↦ u1WilsonAction d L β (φ f) := by
  simp_rw [u1WilsonAction_def]
  exact measurable_const.mul (measurable_sum_finset Finset.univ fun x _ ↦
    measurable_sum_finset Finset.univ fun p _ ↦
      Real.continuous_cos.measurable.comp
        ((measurable_pi_apply p).comp ((measurable_pi_apply x).comp hφ)))

private lemma abs_u1WilsonAction_le {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (ψ : Cochain2 d L) :
    |u1WilsonAction d L β ψ| ≤ |β| * (plaquetteCount d (latticeVolume d L) : ℝ) := by
  rw [u1WilsonAction_def, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc |∑ x : TorusSite d L, ∑ p : FaceIdx d, Real.cos (ψ x p)|
      ≤ ∑ x : TorusSite d L, |∑ p : FaceIdx d, Real.cos (ψ x p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : TorusSite d L, ∑ p : FaceIdx d, |Real.cos (ψ x p)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : TorusSite d L, ∑ _p : FaceIdx d, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
    _ = (plaquetteCount d (latticeVolume d L) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, card_faceIdx, card_torusSite,
          nsmul_eq_mul, plaquetteCount_def, Nat.cast_mul]; ring

/-- Strict positivity $0 < Z_{\mathrm{Haar}}(\beta)$ for every measurable free-angle completion
`φ` on `F → AddCircle (2 * Real.pi)`. -/
theorem u1HaarPartitionFunction_pos (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] {φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L}
    (hφ : Measurable φ) (β : ℝ) :
    0 < u1HaarPartitionFunction d L φ β := by
  let μH := angleTorusHaarProb F
  let M : ℝ := (plaquetteCount d (latticeVolume d L) : ℝ)
  have hmeas : Measurable fun f ↦ Real.exp (-u1WilsonAction d L β (φ f)) :=
    Real.continuous_exp.measurable.comp (measurable_u1WilsonAction hφ β).neg
  have hint : Integrable (fun f ↦ Real.exp (-u1WilsonAction d L β (φ f))) μH :=
    Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|β| * M))
      (Filter.Eventually.of_forall fun f ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          ((neg_le_abs _).trans (abs_u1WilsonAction_le β (φ f))))
  have hsupp : Function.support (fun f ↦ Real.exp (-u1WilsonAction d L β (φ f))) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
  rw [u1HaarPartitionFunction_def, integral_pos_iff_support_of_nonneg
    (fun _ ↦ (Real.exp_pos _).le) hint, hsupp, measure_univ]
  exact zero_lt_one

/-- Identification of `u1AnglePartitionFunction` with the direct Bochner integral over the raw
angle product measure $\prod_{a \in F} \mathrm{d}f_a$ on `F → AddCircle (2 * Real.pi)`. -/
theorem u1AnglePartitionFunction_eq_rawVolume_integral (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] (φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L) (β : ℝ) :
    ∫ f, Real.exp (-u1ShiftedAction d L β (φ f))
        ∂(Measure.pi fun _ : F ↦
          (@MeasureSpace.volume (AddCircle (2 * Real.pi))
            (@AddCircle.measureSpace (2 * Real.pi) ⟨Real.two_pi_pos⟩))) =
      u1AnglePartitionFunction d L φ β := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpi : (Measure.pi fun _ : F ↦ (volume : Measure (AddCircle (2 * Real.pi)))) =
      ((ENNReal.ofReal (2 * Real.pi)) ^ Fintype.card F) • angleTorusHaarProb F := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, angleTorusHaarProb_def, Measure.pi_pi, smul_eq_mul]
    simp_rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hpi, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, u1AnglePartitionFunction_def]

/-- Exact log-partition shift (`app:reference`) for any measurable free-angle completion `φ`:
$\log Z_{\mathrm{angle}}(\beta) = \log Z_{\mathrm{Haar}}(\beta) - M \beta + |F| \log(2\pi)$. -/
theorem log_u1AnglePartitionFunction_eq (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] {φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L}
    (hφ : Measurable φ) (β : ℝ) :
    Real.log (u1AnglePartitionFunction d L φ β) =
      Real.log (u1HaarPartitionFunction d L φ β) -
        (plaquetteCount d (latticeVolume d L) : ℝ) * β +
        (Fintype.card F : ℝ) * Real.log (2 * Real.pi) := by
  have hshift : ∀ f, Real.exp (-u1ShiftedAction d L β (φ f)) =
      Real.exp (-(plaquetteCount d (latticeVolume d L) : ℝ) * β) *
        Real.exp (-u1WilsonAction d L β (φ f)) := fun f ↦ by
    rw [u1ShiftedAction_eq_add_const, ← plaquetteCount_def, ← Real.exp_add]; congr 1; ring
  have hZ_eq : u1AnglePartitionFunction d L φ β =
      (2 * Real.pi) ^ Fintype.card F *
        (Real.exp (-(plaquetteCount d (latticeVolume d L) : ℝ) * β) *
          u1HaarPartitionFunction d L φ β) := by
    rw [u1AnglePartitionFunction_def, u1HaarPartitionFunction_def]
    simp_rw [hshift]; rw [integral_const_mul]
  have h2pi_pos : 0 < (2 * Real.pi) ^ Fintype.card F := pow_pos Real.two_pi_pos _
  have hZH_pos := u1HaarPartitionFunction_pos d L hφ β
  rw [hZ_eq, Real.log_mul h2pi_pos.ne' (mul_pos (Real.exp_pos _) hZH_pos).ne',
    Real.log_mul (Real.exp_pos _).ne' hZH_pos.ne', Real.log_pow, Real.log_exp]; ring

/-- Zero-coupling boundary value $\log Z_{\mathrm{angle}}(0) = |F| \log(2\pi)$ (`app:reference`). -/
theorem log_u1AnglePartitionFunction_zero (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] (φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L) :
    Real.log (u1AnglePartitionFunction d L φ 0) =
      (Fintype.card F : ℝ) * Real.log (2 * Real.pi) := by
  have h0 : ∀ f, u1ShiftedAction d L 0 (φ f) = 0 := fun f ↦ by
    rw [u1ShiftedAction_eq_sum_one_sub_cos, zero_mul]
  rw [u1AnglePartitionFunction_def]
  simp only [h0, neg_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.log_pow]

/-- Exact thermodynamic integration derivative (`app:reference`) for any measurable free-angle
completion `φ`: $\frac{\mathrm{d}}{\mathrm{d}\beta} \log Z_{\mathrm{angle}}(\beta) =
-\sum_{x, p} (1 - \langle \cos \varphi_p(x) \rangle_\beta)$. -/
theorem hasDerivAt_log_u1AnglePartitionFunction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {F : Type*} [Fintype F] {φ : (F → AddCircle (2 * Real.pi)) → Cochain2 d L}
    (hφ : Measurable φ) (β : ℝ) :
    HasDerivAt (fun b ↦ Real.log (u1AnglePartitionFunction d L φ b))
      (-(∑ x : TorusSite d L, ∑ p : FaceIdx d,
        (1 - (∫ f, Real.cos (φ f x p) * Real.exp (-u1ShiftedAction d L β (φ f))
            ∂angleTorusHaarProb F) /
          (∫ f, Real.exp (-u1ShiftedAction d L β (φ f)) ∂angleTorusHaarProb F)))) β := by
  let μH := angleTorusHaarProb F
  let A : (F → AddCircle (2 * Real.pi)) → ℝ :=
    fun f ↦ ∑ x : TorusSite d L, ∑ p : FaceIdx d, (1 - Real.cos (φ f x p))
  have hcos_meas : ∀ (x : TorusSite d L) (p : FaceIdx d),
      Measurable fun f ↦ Real.cos (φ f x p) := fun x p ↦
    Real.continuous_cos.measurable.comp
      ((measurable_pi_apply p).comp ((measurable_pi_apply x).comp hφ))
  have hA_meas : Measurable A :=
    measurable_sum_finset Finset.univ fun x _ ↦ measurable_sum_finset Finset.univ fun p _ ↦
      measurable_const.sub (hcos_meas x p)
  have hA_nonneg : ∀ f, 0 ≤ A f := fun f ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  let M_A : ℝ := 2 * (plaquetteCount d (latticeVolume d L) : ℝ)
  have hA_le : ∀ f, A f ≤ M_A := fun f ↦ by
    calc A f
        ≤ ∑ _x : TorusSite d L, ∑ _p : FaceIdx d, (2 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun p _ ↦ by
            linarith [Real.neg_one_le_cos (φ f x p)]
      _ = M_A := by
          simp only [Finset.sum_const, Finset.card_univ, card_faceIdx, card_torusSite,
            nsmul_eq_mul, M_A, plaquetteCount_def, Nat.cast_mul]; ring
  let g : ℝ → (F → AddCircle (2 * Real.pi)) → ℝ :=
    fun b f ↦ Real.exp (-u1ShiftedAction d L b (φ f))
  let g' : ℝ → (F → AddCircle (2 * Real.pi)) → ℝ := fun b f ↦ -A f * g b f
  have hg_eq : ∀ b f, g b f = Real.exp (-(b * A f)) := fun b f ↦ by
    simp [g, A, u1ShiftedAction_eq_sum_one_sub_cos]
  have hg_meas : ∀ b, Measurable (g b) := fun b ↦ by
    rw [show g b = fun f ↦ Real.exp (-(b * A f)) from funext (hg_eq b)]
    exact Real.continuous_exp.measurable.comp (measurable_const.mul hA_meas).neg
  have hg'_meas : ∀ b, Measurable (g' b) := fun b ↦ hA_meas.neg.mul (hg_meas b)
  have hg_bound : ∀ b f, g b f ≤ Real.exp (|b| * M_A) := fun b f ↦ by
    rw [hg_eq]; apply Real.exp_le_exp.mpr
    calc -(b * A f)
        ≤ |b * A f| := neg_le_abs _
      _ = |b| * A f := by rw [abs_mul, abs_of_nonneg (hA_nonneg f)]
      _ ≤ |b| * M_A := mul_le_mul_of_nonneg_left (hA_le f) (abs_nonneg b)
  have hg_int : Integrable (g β) μH :=
    Integrable.of_bound (hg_meas β).aestronglyMeasurable (Real.exp (|β| * M_A))
      (Filter.Eventually.of_forall fun f ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hg_bound β f)
  let Bnd : ℝ := M_A * Real.exp ((|β| + 1) * M_A)
  have hderiv_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball β 1) (μ := μH) (F := g) (F' := g') (bound := fun _ ↦ Bnd)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Filter.Eventually.of_forall fun b ↦ (hg_meas b).aestronglyMeasurable) hg_int
    (hg'_meas β).aestronglyMeasurable
    (Filter.Eventually.of_forall fun f b hb ↦ by
      have hb_abs : |b| ≤ |β| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hb; linarith [abs_sub_abs_le_abs_sub b β]
      have hexp_le : g b f ≤ Real.exp ((|β| + 1) * M_A) :=
        (hg_bound b f).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hb_abs (le_trans (hA_nonneg f) (hA_le f))))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hA_nonneg f),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hA_le f) hexp_le (Real.exp_pos _).le (le_trans (hA_nonneg f) (hA_le f)))
    (integrable_const Bnd)
    (Filter.Eventually.of_forall fun f b _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(t * A f)) (-(1 * A f)) b :=
        ((hasDerivAt_id b).mul_const (A f)).neg
      rw [one_mul] at hlin
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * A f)))
          (Real.exp (-(b * A f)) * (-A f)) b := hlin.exp
      rw [mul_comm, ← hg_eq b f] at hexp
      exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hg_eq t f))).2
  let I_β : ℝ := ∫ f, g β f ∂μH
  have hI_pos : 0 < I_β := by
    have hsupp : Function.support (g β) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hg_int, hsupp,
      measure_univ]; exact zero_lt_one
  have hc_pos : 0 < (2 * Real.pi) ^ Fintype.card F := pow_pos Real.two_pi_pos _
  have hZ_deriv : HasDerivAt (u1AnglePartitionFunction d L φ)
      ((2 * Real.pi) ^ Fintype.card F * ∫ f, g' β f ∂μH) β :=
    (hderiv_param.const_mul ((2 * Real.pi) ^ Fintype.card F)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun b ↦ (u1AnglePartitionFunction_def d L φ b).symm)
  have hlog_deriv := hZ_deriv.log (mul_pos hc_pos hI_pos).ne'
  have hterm_int : ∀ x : TorusSite d L, ∀ p : FaceIdx d,
      Integrable (fun f ↦ Real.cos (φ f x p) * g β f) μH := fun x p ↦
    Integrable.of_bound ((hcos_meas x p).mul (hg_meas β)).aestronglyMeasurable
      (Real.exp (|β| * M_A)) (Filter.Eventually.of_forall fun f ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |Real.cos (φ f x p)| * g β f
            ≤ 1 * Real.exp (|β| * M_A) :=
              mul_le_mul (Real.abs_cos_le_one _) (hg_bound β f) (Real.exp_pos _).le zero_le_one
          _ = Real.exp (|β| * M_A) := one_mul _)
  have hsub_int : ∀ x : TorusSite d L, ∀ p : FaceIdx d,
      Integrable (fun f ↦ g β f - Real.cos (φ f x p) * g β f) μH := fun x p ↦
    hg_int.sub (hterm_int x p)
  have hint_expand : ∫ f, g' β f ∂μH =
      -(∑ x : TorusSite d L, ∑ p : FaceIdx d,
        (I_β - ∫ f, Real.cos (φ f x p) * g β f ∂μH)) := by
    have hpt : (fun f ↦ g' β f) = fun f ↦
        -(∑ x : TorusSite d L, ∑ p : FaceIdx d, (g β f - Real.cos (φ f x p) * g β f)) := by
      ext f; simp only [g', A, neg_mul, Finset.sum_mul, sub_mul, one_mul]
    rw [hpt, integral_neg, integral_sum_finset Finset.univ fun x _ ↦
      integrable_sum_finset Finset.univ fun p _ ↦ hsub_int x p]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_sum_finset Finset.univ fun p _ ↦ hsub_int x p]
    exact Finset.sum_congr rfl fun p _ ↦ integral_sub hg_int (hterm_int x p)
  have hval_eq : ((2 * Real.pi) ^ Fintype.card F * ∫ f, g' β f ∂μH) /
      u1AnglePartitionFunction d L φ β =
      -(∑ x : TorusSite d L, ∑ p : FaceIdx d,
        (1 - (∫ f, Real.cos (φ f x p) * g β f ∂μH) / I_β)) := by
    rw [u1AnglePartitionFunction_def, mul_div_mul_left _ _ hc_pos.ne', hint_expand, neg_div,
      Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sub_div, div_self hI_pos.ne']
  rwa [hval_eq] at hlog_deriv

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Canonical $1 \times 1$ unitary matrix representation of `Circle` ($U(1)$). -/
def circleMatrixHom : Circle →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun z := Matrix.of fun _ _ ↦ (z : ℂ)
  map_one' := by ext i j; fin_cases i; fin_cases j; simp
  map_mul' z w := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Continuity of `circleMatrixHom`. -/
theorem continuous_circleMatrixHom : Continuous circleMatrixHom :=
  continuous_matrix fun _ _ ↦ continuous_subtype_val

/-- Exponentiating link angles into `Circle` identifies `wilsonAction` with `u1WilsonAction`. -/
theorem wilsonAction_circleMatrixHom_exp {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (θ : TorusSite d L → Fin d → ℝ) :
    wilsonAction d L circleMatrixHom β (fun x μ ↦ Circle.exp (θ x μ)) =
      u1WilsonAction d L β (plaquetteAngleField θ) := by
  rw [wilsonAction_def, u1WilsonAction_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← circle_exp_plaquetteAngle, plaquetteAngleField_apply]; simp [circleMatrixHom, Matrix.trace]

/-- Principal-branch unwrapping map `AddCircle (2 * Real.pi) → ℝ` taking values in $(-\pi, \pi]$
via `AddCircle.measurableEquivIoc`. -/
noncomputable def unwrapAddCircle (z : AddCircle (2 * Real.pi)) : ℝ :=
  (@AddCircle.measurableEquivIoc (2 * Real.pi) ⟨Real.two_pi_pos⟩ (-Real.pi) z).1

theorem unwrapAddCircle_def (z : AddCircle (2 * Real.pi)) :
    unwrapAddCircle z =
      (@AddCircle.measurableEquivIoc (2 * Real.pi) ⟨Real.two_pi_pos⟩ (-Real.pi) z).1 := by rfl

/-- Borel measurability of `unwrapAddCircle`. -/
theorem measurable_unwrapAddCircle : Measurable unwrapAddCircle := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable

/-- Projecting `unwrapAddCircle z` back to `AddCircle (2 * Real.pi)` recovers `z` identically. -/
@[simp, grind =] theorem coe_unwrapAddCircle (z : AddCircle (2 * Real.pi)) :
    (unwrapAddCircle z : AddCircle (2 * Real.pi)) = z := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := -Real.pi) (y := z)

/-- Measurable two-dimensional torus-angle completion lifting free angles in
`FreePlaquetteIdx2D L → AddCircle (2 * Real.pi)` to an unwrapped 2-cochain via `unwrapAddCircle`
and `completePlaquette2D L 0`. -/
noncomputable def completeTorusPlaquette2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (f : FreePlaquetteIdx2D L → AddCircle (2 * Real.pi)) : Cochain2 2 L :=
  completePlaquette2D L 0 fun p ↦ unwrapAddCircle (f p)

theorem completeTorusPlaquette2D_def (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (f : FreePlaquetteIdx2D L → AddCircle (2 * Real.pi)) :
    completeTorusPlaquette2D L f = completePlaquette2D L 0 fun p ↦ unwrapAddCircle (f p) := by rfl

private lemma eq_cornerSite2D_of_val_succ {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {x : TorusSite 2 L} (hx : ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1) :
    x = cornerSite2D L := by
  have h0 : 1 ≤ L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
  have h1 : 1 ≤ L 1 := Nat.pos_of_ne_zero (NeZero.ne (L 1))
  ext μ; fin_cases μ <;> apply ZMod.val_injective
  · simp only [Fin.zero_eta, cornerSite2D_def, shiftNat_def,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, Pi.zero_apply,
      zero_add, ZMod.val_natCast_of_lt (by omega : L 0 - 1 < L 0)]; omega
  · simp only [Fin.mk_one, cornerSite2D_def, shiftNat_def, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, zero_add,
      ZMod.val_natCast_of_lt (by omega : L 1 - 1 < L 1)]; omega

/-- Borel measurability of `completeTorusPlaquette2D L`. -/
theorem measurable_completeTorusPlaquette2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)] :
    Measurable (completeTorusPlaquette2D L) := by
  rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro p_face
  by_cases hx : ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1
  · have hcorner : (fun f ↦ completeTorusPlaquette2D L f x p_face) =
        fun f : FreePlaquetteIdx2D L → AddCircle (2 * Real.pi) ↦
          -(∑ p : FreePlaquetteIdx2D L, unwrapAddCircle (f p)) := by
      ext f
      rw [completeTorusPlaquette2D_def, eq_cornerSite2D_of_val_succ hx,
        completePlaquette2D_corner]; ring
    rw [hcorner]
    exact (measurable_sum_finset Finset.univ fun p _ ↦
      measurable_unwrapAddCircle.comp (measurable_pi_apply p)).neg
  · let q : FreePlaquetteIdx2D L := ⟨x, hx⟩
    have hfree : (fun f ↦ completeTorusPlaquette2D L f x p_face) =
        fun f : FreePlaquetteIdx2D L → AddCircle (2 * Real.pi) ↦ unwrapAddCircle (f q) := by
      ext f; rw [completeTorusPlaquette2D_def]; exact completePlaquette2D_free 0 _ q p_face
    rw [hfree]; exact measurable_unwrapAddCircle.comp (measurable_pi_apply q)

/-- Coarse $2^4$ lattice extent for the $4\mathrm{D}$ $U(1)$ chain. -/
@[expose] def extent4d0 : Fin 4 → ℕ := ![2, 2, 2, 2]
theorem extent4d0_def : extent4d0 = ![2, 2, 2, 2] := by rfl

/-- First anisotropic refinement extent $4 \times 2^3$ ($\mu = 0$). -/
@[expose] def extent4d1 : Fin 4 → ℕ := doubleExtent extent4d0 0
theorem extent4d1_def : extent4d1 = doubleExtent extent4d0 0 := by rfl

/-- Second anisotropic refinement extent $4^2 \times 2^2$ ($\mu = 1$). -/
@[expose] def extent4d2 : Fin 4 → ℕ := doubleExtent extent4d1 1
theorem extent4d2_def : extent4d2 = doubleExtent extent4d1 1 := by rfl

/-- Third anisotropic refinement extent $4^3 \times 2$ ($\mu = 2$). -/
@[expose] def extent4d3 : Fin 4 → ℕ := doubleExtent extent4d2 2
theorem extent4d3_def : extent4d3 = doubleExtent extent4d2 2 := by rfl

/-- Fine $4^4$ lattice extent after four anisotropic doublings ($\mu = 3$). -/
@[expose] def extent4d4 : Fin 4 → ℕ := doubleExtent extent4d3 3
theorem extent4d4_def : extent4d4 = doubleExtent extent4d3 3 := by rfl

/-- Positivity (`NeZero`) of every coordinate extent of `extent4d0`. -/
instance instNeZeroExtent4d0 (α : Fin 4) : NeZero (extent4d0 α) := by
  fin_cases α <;> exact ⟨by decide⟩

/-- Positivity (`NeZero`) of every coordinate extent of `extent4d1`. -/
instance instNeZeroExtent4d1 (α : Fin 4) : NeZero (extent4d1 α) := by
  rw [extent4d1_def]; infer_instance

/-- Positivity (`NeZero`) of every coordinate extent of `extent4d2`. -/
instance instNeZeroExtent4d2 (α : Fin 4) : NeZero (extent4d2 α) := by
  rw [extent4d2_def]; infer_instance

/-- Positivity (`NeZero`) of every coordinate extent of `extent4d3`. -/
instance instNeZeroExtent4d3 (α : Fin 4) : NeZero (extent4d3 α) := by
  rw [extent4d3_def]; infer_instance

/-- Positivity (`NeZero`) of every coordinate extent of `extent4d4`. -/
instance instNeZeroExtent4d4 (α : Fin 4) : NeZero (extent4d4 α) := by
  rw [extent4d4_def]; infer_instance

private lemma exists_spanning_tree_extent4d0 (G : Type*) [Group G] :
    ∃ T₀ : Finset (TorusSite 4 extent4d0 × Fin 4),
      T₀.card = latticeVolume 4 extent4d0 - 1 ∧ IsTreeGaugeFixable extent4d0 G T₀ := by
  let U0 : Fin 4 → ℕ := fun _ ↦ 1
  let S1 := refineFixedLinks U0 0 ∅
  let S2 := refineFixedLinks (doubleExtent U0 0) 1 S1
  let S3 := refineFixedLinks (doubleExtent (doubleExtent U0 0) 1) 2 S2
  let S4 := refineFixedLinks (doubleExtent (doubleExtent (doubleExtent U0 0) 1) 2) 3 S3
  have hfix : IsTreeGaugeFixable
      (doubleExtent (doubleExtent (doubleExtent (doubleExtent U0 0) 1) 2) 3) G S4 :=
    (isTreeGaugeFixable_refineFixedLinks _ 3 G S3).mp
      ((isTreeGaugeFixable_refineFixedLinks _ 2 G S2).mp
        ((isTreeGaugeFixable_refineFixedLinks _ 1 G S1).mp
          ((isTreeGaugeFixable_refineFixedLinks U0 0 G ∅).mp (isTreeGaugeFixable_unitTorus 4 G))))
  have hc : S4.card =
      latticeVolume 4 (doubleExtent (doubleExtent (doubleExtent (doubleExtent U0 0) 1) 2) 3) - 1 :=
    card_refineFixedLinks_of_spanning _ 3 (card_refineFixedLinks_of_spanning _ 2
      (card_refineFixedLinks_of_spanning _ 1
        (card_refineFixedLinks_of_spanning U0 0 (card_empty_unitTorus 4))))
  have hU4 : doubleExtent (doubleExtent (doubleExtent (doubleExtent U0 0) 1) 2) 3 = extent4d0 := by
    ext μ; fin_cases μ <;> simp [U0, extent4d0_def]
  exact hU4 ▸ ⟨S4, hc, hfix⟩

/-- Joint intended-domain witness for the $4\mathrm{D}$ $U(1)$ $2^4 \to 4^4$ four-step anisotropic
multilevel chain (`tab:arch`, `tab:support`, `app:verify`), verifying the terminal $4^4$ extent and
$1536 = 765 + 771$ DOF split, coarse ($45$) and per-step ($48, 96, 192, 384$) free counts summing
to $765$, comb-tree gauge fixing on $2^4$ and inductive `IsTreeGaugeFixable` preservation across
all five levels, unit Haar Jacobian preservation at every step on `Circle`, and strict positivity
of the $4^4$ partition function for all $\beta \in \mathbb{R}$. -/
theorem u1_4d_multilevel_chain_nonvacuity :
    extent4d4 = ![4, 4, 4, 4] ∧
      plaquetteCount 4 (latticeVolume 4 extent4d4) = 1536 ∧
      freePlaquetteCount 4 (latticeVolume 4 extent4d4) = 765 ∧
      determinedPlaquetteCount 4 (latticeVolume 4 extent4d4) = 771 ∧
      freePlaquetteCount 4 (latticeVolume 4 extent4d0) = 45 ∧
      3 * latticeVolume 4 extent4d0 = 48 ∧ 3 * latticeVolume 4 extent4d1 = 96 ∧
      3 * latticeVolume 4 extent4d2 = 192 ∧ 3 * latticeVolume 4 extent4d3 = 384 ∧
      45 + 48 + 96 + 192 + 384 = 765 ∧
      (∀ U : LinkField 4 extent4d0 Circle,
        ∃! g : TorusSite 4 extent4d0 → Circle,
          g 0 = 1 ∧ ∀ x μ, isCombTreeLink x μ → gaugeTransform g U x μ = 1) ∧
      (∃ T₀ : Finset (TorusSite 4 extent4d0 × Fin 4),
        let T₁ := refineFixedLinks extent4d0 0 T₀
        let T₂ := refineFixedLinks extent4d1 1 T₁
        let T₃ := refineFixedLinks extent4d2 2 T₂
        let T₄ := refineFixedLinks extent4d3 3 T₃
        T₀.card = 15 ∧ IsTreeGaugeFixable extent4d0 Circle T₀ ∧
          IsTreeGaugeFixable extent4d1 Circle T₁ ∧ IsTreeGaugeFixable extent4d2 Circle T₂ ∧
          IsTreeGaugeFixable extent4d3 Circle T₃ ∧ IsTreeGaugeFixable extent4d4 Circle T₄ ∧
          T₄.card = 255) ∧
      (MeasurePreserving
          (fun (p : LinkField 4 extent4d0 Circle × RefinementFreeVars 4 extent4d0 0 Circle)
            (q : NonFixedFineLink 4 extent4d0 0) ↦ refineLinks 0 p.1 p.2 q.1.1 q.1.2)
          ((linkHaarProb 4 extent4d0 Circle).prod (freeHaarProb 4 extent4d0 0 Circle))
          (nonFixedLinkHaarProb 4 extent4d0 0 Circle) ∧
        MeasurePreserving
          (fun (p : LinkField 4 extent4d1 Circle × RefinementFreeVars 4 extent4d1 1 Circle)
            (q : NonFixedFineLink 4 extent4d1 1) ↦ refineLinks 1 p.1 p.2 q.1.1 q.1.2)
          ((linkHaarProb 4 extent4d1 Circle).prod (freeHaarProb 4 extent4d1 1 Circle))
          (nonFixedLinkHaarProb 4 extent4d1 1 Circle) ∧
        MeasurePreserving
          (fun (p : LinkField 4 extent4d2 Circle × RefinementFreeVars 4 extent4d2 2 Circle)
            (q : NonFixedFineLink 4 extent4d2 2) ↦ refineLinks 2 p.1 p.2 q.1.1 q.1.2)
          ((linkHaarProb 4 extent4d2 Circle).prod (freeHaarProb 4 extent4d2 2 Circle))
          (nonFixedLinkHaarProb 4 extent4d2 2 Circle) ∧
        MeasurePreserving
          (fun (p : LinkField 4 extent4d3 Circle × RefinementFreeVars 4 extent4d3 3 Circle)
            (q : NonFixedFineLink 4 extent4d3 3) ↦ refineLinks 3 p.1 p.2 q.1.1 q.1.2)
          ((linkHaarProb 4 extent4d3 Circle).prod (freeHaarProb 4 extent4d3 3 Circle))
          (nonFixedLinkHaarProb 4 extent4d3 3 Circle)) ∧
      (∀ β : ℝ, 0 < partitionFunction 4 extent4d4 circleMatrixHom β) := by
  have hL4 : extent4d4 = ![4, 4, 4, 4] := by
    ext μ; fin_cases μ <;>
      simp [extent4d4_def, extent4d3_def, extent4d2_def, extent4d1_def, extent4d0_def]
  have hV0 : latticeVolume 4 extent4d0 = 16 := by
    rw [extent4d0_def, latticeVolume_def, Fin.prod_univ_four]; decide
  have hV1 : latticeVolume 4 extent4d1 = 32 := by
    rw [extent4d1_def, latticeVolume_doubleExtent, hV0]
  have hV2 : latticeVolume 4 extent4d2 = 64 := by
    rw [extent4d2_def, latticeVolume_doubleExtent, hV1]
  have hV3 : latticeVolume 4 extent4d3 = 128 := by
    rw [extent4d3_def, latticeVolume_doubleExtent, hV2]
  have hV4 : latticeVolume 4 extent4d4 = 256 := by
    rw [extent4d4_def, latticeVolume_doubleExtent, hV3]
  obtain ⟨T₀, hc0, hT0⟩ := exists_spanning_tree_extent4d0 Circle
  let T₁ := refineFixedLinks extent4d0 0 T₀; let T₂ := refineFixedLinks extent4d1 1 T₁
  let T₃ := refineFixedLinks extent4d2 2 T₂; let T₄ := refineFixedLinks extent4d3 3 T₃
  have hT1 := (isTreeGaugeFixable_refineFixedLinks extent4d0 0 Circle T₀).mp hT0
  have hT2 := (isTreeGaugeFixable_refineFixedLinks extent4d1 1 Circle T₁).mp hT1
  have hT3 := (isTreeGaugeFixable_refineFixedLinks extent4d2 2 Circle T₂).mp hT2
  have hT4 := (isTreeGaugeFixable_refineFixedLinks extent4d3 3 Circle T₃).mp hT3
  have hc4 : T₄.card = 255 := by
    have hc3 := card_refineFixedLinks_of_spanning extent4d2 2
      (card_refineFixedLinks_of_spanning extent4d1 1
        (card_refineFixedLinks_of_spanning extent4d0 0 hc0))
    rw [show T₄.card = latticeVolume 4 extent4d4 - 1 from
      card_refineFixedLinks_of_spanning extent4d3 3 hc3, hV4]
  refine ⟨hL4, by rw [hV4, plaquetteCount_def]; decide, by rw [hV4, freePlaquetteCount_def],
    by rw [hV4, determinedPlaquetteCount_def]; decide, by rw [hV0, freePlaquetteCount_def],
    by rw [hV0], by rw [hV1], by rw [hV2], by rw [hV3], by decide,
    fun U ↦ existsUnique_combTreeGauge U 1,
    ⟨T₀, by rw [hc0, hV0], hT0, hT1, hT2, hT3, hT4, hc4⟩,
    ⟨measurePreserving_refineNonFixedLinks 4 extent4d0 0 Circle,
     measurePreserving_refineNonFixedLinks 4 extent4d1 1 Circle,
     measurePreserving_refineNonFixedLinks 4 extent4d2 2 Circle,
     measurePreserving_refineNonFixedLinks 4 extent4d3 3 Circle⟩,
    fun β ↦ partitionFunction_pos 4 extent4d4 continuous_circleMatrixHom β⟩

/-- Coarse $2^2$ lattice extent for $2\mathrm{D}$ chains. -/
@[expose] def extent2d0 : Fin 2 → ℕ := ![2, 2]
theorem extent2d0_def : extent2d0 = ![2, 2] := by rfl

/-- Terminal $16^2$ lattice extent for the $2\mathrm{D}$ $SU(2)$ chain. -/
@[expose] def extent2d16 : Fin 2 → ℕ := ![16, 16]
theorem extent2d16_def : extent2d16 = ![16, 16] := by rfl

/-- Positivity (`NeZero`) of every coordinate extent of `extent2d0`. -/
instance instNeZeroExtent2d0 (α : Fin 2) : NeZero (extent2d0 α) := by
  fin_cases α <;> exact ⟨by decide⟩

/-- Positivity (`NeZero`) of every coordinate extent of `extent2d16`. -/
instance instNeZeroExtent2d16 (α : Fin 2) : NeZero (extent2d16 α) := by
  fin_cases α <;> exact ⟨by decide⟩

/-- Intended-domain non-vacuity witness for `log_u1AnglePartitionFunction_eq` and
`hasDerivAt_log_u1AnglePartitionFunction` on the $2 \times 2$ torus (`|F| = 3 ≥ 1`):
`completeTorusPlaquette2D extent2d0` is Borel measurable, recovers every free torus angle in
`AddCircle (2 * Real.pi)` modulo $2\pi$, satisfies `u1SystemMap = 0` everywhere, and satisfies
both the exact log-partition shift and thermodynamic-integration derivative identities for all
$\beta \in \mathbb{R}$. -/
theorem u1AnglePartitionFunction_nonvacuity_2d :
    Fintype.card (FreePlaquetteIdx2D extent2d0) = 3 ∧
      Measurable (completeTorusPlaquette2D extent2d0) ∧
      (∀ (f : FreePlaquetteIdx2D extent2d0 → AddCircle (2 * Real.pi))
          (p : FreePlaquetteIdx2D extent2d0),
        ((completeTorusPlaquette2D extent2d0 f p.1 ⟨(0, 1), by decide⟩ : ℝ) :
          AddCircle (2 * Real.pi)) = f p) ∧
      (∀ f : FreePlaquetteIdx2D extent2d0 → AddCircle (2 * Real.pi),
        u1SystemMap 2 extent2d0 (completeTorusPlaquette2D extent2d0 f) = 0) ∧
      (∀ β : ℝ,
        Real.log (u1AnglePartitionFunction 2 extent2d0 (completeTorusPlaquette2D extent2d0) β) =
          Real.log (u1HaarPartitionFunction 2 extent2d0 (completeTorusPlaquette2D extent2d0) β) -
            4 * β + 3 * Real.log (2 * Real.pi)) ∧
      (∀ β : ℝ,
        HasDerivAt
          (fun b ↦ Real.log
            (u1AnglePartitionFunction 2 extent2d0 (completeTorusPlaquette2D extent2d0) b))
          (-(∑ x : TorusSite 2 extent2d0, ∑ p : FaceIdx 2,
            (1 - (∫ f, Real.cos (completeTorusPlaquette2D extent2d0 f x p) *
                Real.exp (-u1ShiftedAction 2 extent2d0 β (completeTorusPlaquette2D extent2d0 f))
                ∂angleTorusHaarProb (FreePlaquetteIdx2D extent2d0)) /
              (∫ f, Real.exp (-u1ShiftedAction 2 extent2d0 β
                  (completeTorusPlaquette2D extent2d0 f))
                ∂angleTorusHaarProb (FreePlaquetteIdx2D extent2d0))))) β) := by
  have hV : latticeVolume 2 extent2d0 = 4 := by
    rw [extent2d0_def, latticeVolume_def, Fin.prod_univ_two]; decide
  have hcard : Fintype.card (FreePlaquetteIdx2D extent2d0) = 3 := by
    rw [card_freePlaquetteIdx2D, hV]
  have hM : plaquetteCount 2 (latticeVolume 2 extent2d0) = 4 := by
    rw [hV, plaquetteCount_def]; decide
  have hmeas := measurable_completeTorusPlaquette2D extent2d0
  refine ⟨hcard, hmeas, fun f p ↦ ?_, fun f ↦ ?_, fun β ↦ ?_, fun β ↦
    hasDerivAt_log_u1AnglePartitionFunction 2 extent2d0 hmeas β⟩
  · rw [completeTorusPlaquette2D_def, completePlaquette2D_free, coe_unwrapAddCircle]
  · have hsys := (sum_and_u1SystemMap_completePlaquette2D extent2d0 0
      (fun p ↦ unwrapAddCircle (f p))).2
    rw [completeTorusPlaquette2D_def, hsys]; ext <;> simp
  · have hlog := log_u1AnglePartitionFunction_eq 2 extent2d0 hmeas β
    rw [hM, hcard] at hlog; norm_num at hlog; exact hlog

/-- Joint intended-domain witness for the $2\mathrm{D}$ `TauCeti.SU2` $2^2 \to 16^2$ multilevel
chain (`tab:arch`, `app:verify`), verifying the doubling path from $2^2$ to $16^2$, comb-gauge
tree reconstruction (`combGaugeEquivPlaquetteHolonomy2D`), unit Haar Jacobian preservation for tree
reconstruction and $2 \times 2$ block refinement, and strict positivity of the $16^2$ partition
function for every $\beta \in \mathbb{R}$. -/
theorem su2_2d_multilevel_chain_nonvacuity :
    doubleExtent (doubleExtent (doubleExtent (doubleExtent
      (doubleExtent (doubleExtent extent2d0 0) 1) 0) 1) 0) 1 = extent2d16 ∧
      freePlaquetteCount 2 (latticeVolume 2 extent2d0) = 3 ∧
      freePlaquetteCount 2 (latticeVolume 2 extent2d16) = 255 ∧
      Nonempty (CombGaugeLinkField2D extent2d0 TauCeti.SU2) ∧
      Function.Bijective (combGaugeEquivPlaquetteHolonomy2D extent2d0 TauCeti.SU2) ∧
      Function.Bijective (combGaugeEquivPlaquetteHolonomy2D extent2d16 TauCeti.SU2) ∧
      MeasurePreserving (nonTreeLinksEquivPlaquetteHolonomy2D extent2d0 TauCeti.SU2).symm
        ((Measure.pi fun _ : FreePlaquetteIdx2D extent2d0 ↦ TauCeti.haarProb TauCeti.SU2).prod
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb TauCeti.SU2))
        (Measure.pi fun _ : NonTreeLinkIdx2D extent2d0 ↦ TauCeti.haarProb TauCeti.SU2) ∧
      MeasurePreserving (block2dParamEquiv TauCeti.SU2)
        ((TauCeti.haarProb TauCeti.SU2).prod
          ((TauCeti.haarProb TauCeti.SU2).prod (TauCeti.haarProb TauCeti.SU2)))
        ((TauCeti.haarProb TauCeti.SU2).prod
          ((TauCeti.haarProb TauCeti.SU2).prod (TauCeti.haarProb TauCeti.SU2))) ∧
      (∀ β : ℝ, 0 < partitionFunction 2 extent2d16 su2MatrixHom β) := by
  have : SecondCountableTopology TauCeti.SU2 :=
    TopologicalSpace.secondCountableTopology_induced
      TauCeti.SU2 (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have hchain : doubleExtent (doubleExtent (doubleExtent (doubleExtent
      (doubleExtent (doubleExtent extent2d0 0) 1) 0) 1) 0) 1 = extent2d16 := by
    ext μ; fin_cases μ <;> simp [extent2d0_def, extent2d16_def]
  have hV0 : latticeVolume 2 extent2d0 = 4 := by
    rw [extent2d0_def, latticeVolume_def, Fin.prod_univ_two]; decide
  have hV16 : latticeVolume 2 extent2d16 = 256 := by
    rw [extent2d16_def, latticeVolume_def, Fin.prod_univ_two]; decide
  refine ⟨hchain, ?_, ?_, ⟨⟨fun _ _ ↦ 1, fun _ _ _ ↦ rfl⟩⟩,
    (combGaugeEquivPlaquetteHolonomy2D extent2d0 TauCeti.SU2).bijective,
    (combGaugeEquivPlaquetteHolonomy2D extent2d16 TauCeti.SU2).bijective,
    measurePreserving_reconstructNonTreeLinks2D_su2 extent2d0,
    measurePreserving_block2dParamEquiv_su2,
    fun β ↦ partitionFunction_pos 2 extent2d16 continuous_su2MatrixHom β⟩
  · rw [hV0, freePlaquetteCount_def]
  · rw [hV16, freePlaquetteCount_def]

end Papers.arxiv_2609_35722
