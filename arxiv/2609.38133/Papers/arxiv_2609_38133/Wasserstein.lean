module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Lin, Magnus Egerstedt, Fabio
   Pasqualetti, "Multi-Agent Flow Matching with Decoupled Generative Guidance", arXiv:2609.38133
   (v1), https://arxiv.org/abs/2609.38133v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_38133.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Wasserstein Bound on Guidance-Induced Distributional Deviation

Formalization of the joint guidance correction, nominal and guided flow-matching trajectories,
pointwise Grönwall trajectory deviation estimate, and $2$-Wasserstein distributional deviation
bounds (both in latent space and after Lipschitz decoding).

## Main declarations

- `Papers.arxiv_2609_38133.jointNominalField`: joint nominal flow-matching vector field
  $f^\theta(\tau, \mathbf{z} \mid \chi)$.
- `Papers.arxiv_2609_38133.jointGuidanceCorrection`: joint guidance correction vector
  $\Gamma(\tau \mid \xi) = [(g_1 u_1)^\top, \dots, (g_N u_N)^\top]^\top$.
- `Papers.arxiv_2609_38133.IsNominalTrajectory`: unguided nominal flow-matching ODE trajectory
  $\dot{\mathbf{X}}^{\mathrm{nom}}(\tau) = f^\theta(\tau, \mathbf{X}^{\mathrm{nom}}(\tau)
  \mid \chi)$ on $[0, 1]$ inside $\mathcal{Z}^N$.
- `Papers.arxiv_2609_38133.norm_guided_sub_nominal_le`: pointwise Grönwall bound on
  $\|\mathbf{X}^{\mathrm{gui}}(\tau) - \mathbf{X}^{\mathrm{nom}}(\tau)\|$.
- `Papers.arxiv_2609_38133.wassersteinDist_guided_nominal_le`: $2$-Wasserstein deviation bound
  between the terminal nominal and guided distributions $\mu_1$ and $\nu_1$.
- `Papers.arxiv_2609_38133.decoder_wassersteinDist_le`: contraction of the $2$-Wasserstein
  distance under a decoder map $\mathcal{D}_N(\cdot \mid \chi)$ that is $L_D$-Lipschitz on
  $\mathcal{Z}^N$.
- `Papers.arxiv_2609_38133.wasserstein_guidance_deviation_bound`: full Wasserstein deviation and
  decoder pushforward theorem.

## Source correspondence

- `sections/adaptiveDeGG/Ddeviation.tex`: nominal and
  guided trajectories and joint guidance correction (`arXiv:2609.38133v1`).
- `theorem/wasserstein.tex`: Wasserstein bound on guidance-induced distributional
  deviation (`arXiv:2609.38133v1`).
- `results/prof_W.tex`:
  Grönwall, Minkowski, and coupling proof (`arXiv:2609.38133v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_38133

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal

public section

/-! ## 1. Nominal Field, Joint Guidance Correction, and Nominal Trajectories -/

/-- Joint nominal flow-matching vector field
$f^\theta(\tau, \mathbf{z} \mid \chi) = [(f_1^\theta)^\top, \dots, (f_N^\theta)^\top]^\top$
assembled from the per-agent nominal vector fields $f_i^\theta$. -/
def jointNominalField {N d : ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d) (χ : C) (τ : ℝ) (z : JointState N d) :
    JointState N d :=
  WithLp.toLp 2 fun i : Fin N ↦ fθ i τ z χ

theorem jointNominalField_def {N d : ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d) (χ : C) (τ : ℝ) (z : JointState N d) :
    jointNominalField fθ χ τ z = WithLp.toLp 2 fun i : Fin N ↦ fθ i τ z χ := by rfl

@[simp] theorem jointNominalField_apply {N d : ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d) (χ : C) (τ : ℝ) (z : JointState N d)
    (i : Fin N) :
    jointNominalField fθ χ τ z i = fθ i τ z χ := by rfl

/-- Joint guidance correction vector
$\Gamma(\tau \mid \xi) =
[(g_1(\tau, \mathbf{X}^{\mathrm{gui}}(\tau) \mid \chi) u_1(\tau))^\top, \dots,
 (g_N(\tau, \mathbf{X}^{\mathrm{gui}}(\tau) \mid \chi) u_N(\tau))^\top]^\top$. -/
noncomputable def jointGuidanceCorrection {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (χ : C) (Xgui : ℝ → JointState N d) (u : (i : Fin N) → ℝ → AgentState (m i)) (τ : ℝ) :
    JointState N d :=
  WithLp.toLp 2 fun i : Fin N ↦ controlAct (g i τ (Xgui τ) χ) (u i τ)

theorem jointGuidanceCorrection_def {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (χ : C) (Xgui : ℝ → JointState N d) (u : (i : Fin N) → ℝ → AgentState (m i)) (τ : ℝ) :
    jointGuidanceCorrection g χ Xgui u τ =
      WithLp.toLp 2 fun i : Fin N ↦ controlAct (g i τ (Xgui τ) χ) (u i τ) := by rfl

@[simp] theorem jointGuidanceCorrection_apply {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (χ : C) (Xgui : ℝ → JointState N d) (u : (i : Fin N) → ℝ → AgentState (m i)) (τ : ℝ)
    (i : Fin N) :
    jointGuidanceCorrection g χ Xgui u τ i = controlAct (g i τ (Xgui τ) χ) (u i τ) := by rfl

/-- Nominal flow-matching generative trajectory on $[0, 1]$ inside $\mathcal{Z}^N$:
$\dot{z}_i(\tau) = f_i^\theta(\tau, \mathbf{z}(\tau) \mid \chi)$ for all $i \in \{1, \dots, N\}$
and $\tau \in [0, 1]$. -/
def IsNominalTrajectory {N d : ℕ} {C : Type*} (Z : Set (AgentState d))
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d) (χ : C) (z : ℝ → JointState N d) :
    Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z) ∧
    ∀ (i : Fin N), ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ z s i) (fθ i τ (z τ) χ) (Icc 0 1) τ

theorem isNominalTrajectory_def {N d : ℕ} {C : Type*} (Z : Set (AgentState d))
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d) (χ : C) (z : ℝ → JointState N d) :
    IsNominalTrajectory Z fθ χ z =
      ((∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z) ∧
        ∀ (i : Fin N), ∀ τ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ z s i) (fθ i τ (z τ) χ) (Icc 0 1) τ) := by rfl

@[simp] theorem isNominalTrajectory_iff {N d : ℕ} {C : Type*} {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d} {χ : C} {z : ℝ → JointState N d} :
    IsNominalTrajectory Z fθ χ z ↔
      (∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z) ∧
        ∀ (i : Fin N), ∀ τ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ z s i) (fθ i τ (z τ) χ) (Icc 0 1) τ := by rfl

private noncomputable def coordSingleCLM {N d : ℕ} (i : Fin N) :
    AgentState d →L[ℝ] JointState N d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ PiLp.single 2 i v
      map_add' := fun a b ↦ by ext j k; by_cases h : j = i <;> simp [h]
      map_smul' := fun (c : ℝ) a ↦ by ext j k; by_cases h : j = i <;> simp [h] }

private lemma jointState_eq_sum_coordSingle {N d : ℕ} (v : JointState N d) :
    v = ∑ i : Fin N, coordSingleCLM i (v i) := by
  ext j k; simp [coordSingleCLM, Finset.sum_apply]

private lemma hasDerivWithinAt_jointState_coords {N d : ℕ}
    {z : ℝ → JointState N d} {z' : Fin N → AgentState d} {s : Set ℝ} {τ : ℝ}
    (h : ∀ i : Fin N, HasDerivWithinAt (fun t ↦ z t i) (z' i) s τ) :
    HasDerivWithinAt z (WithLp.toLp 2 z') s τ := by
  have hsum : HasDerivWithinAt (fun t ↦ ∑ i : Fin N, coordSingleCLM i (z t i))
      (∑ i : Fin N, coordSingleCLM i (z' i)) s τ := by
    convert HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
      (coordSingleCLM i).hasFDerivAt.comp_hasDerivWithinAt τ (h i)
    simp
  rwa [show (fun t ↦ ∑ i : Fin N, coordSingleCLM i (z t i)) = z from
      funext fun t ↦ (jointState_eq_sum_coordSingle (z t)).symm,
    (jointState_eq_sum_coordSingle (WithLp.toLp 2 z')).symm] at hsum

/-- A nominal trajectory remains in `jointDomain N Z` on `[0, 1]`. -/
theorem IsNominalTrajectory.mem_jointDomain {N d : ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {χ : C} {z : ℝ → JointState N d}
    (hz : IsNominalTrajectory Z fθ χ z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    z τ ∈ jointDomain N Z :=
  (isNominalTrajectory_iff.mp hz).1 τ hτ

/-- A nominal trajectory satisfies the joint ODE
$\dot{\mathbf{z}}(\tau) = f^\theta(\tau, \mathbf{z}(\tau) \mid \chi)$ on $[0, 1]$. -/
theorem IsNominalTrajectory.hasDerivWithinAt {N d : ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {χ : C} {z : ℝ → JointState N d}
    (hz : IsNominalTrajectory Z fθ χ z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt z (jointNominalField fθ χ τ (z τ)) (Icc 0 1) τ := by
  rw [jointNominalField_def]
  exact hasDerivWithinAt_jointState_coords fun i ↦ (isNominalTrajectory_iff.mp hz).2 i τ hτ

/-- A guided trajectory remains in `jointDomain N Z` on `[0, 1]`. -/
theorem isGuidedTrajectory_mem_jointDomain {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : (i : Fin N) → ℝ → AgentState (m i)} {z : ℝ → JointState N d}
    (hz : IsGuidedTrajectory Z fθ g χ u z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    z τ ∈ jointDomain N Z :=
  (isGuidedTrajectory_iff.mp hz).1 τ hτ

/-- A guided trajectory satisfies the joint ODE
$\dot{\mathbf{z}}(\tau) = f^\theta(\tau, \mathbf{z}(\tau) \mid \chi) + \Gamma(\tau)$ on
$[0, 1]$. -/
theorem isGuidedTrajectory_hasDerivWithinAt {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : (i : Fin N) → ℝ → AgentState (m i)} {z : ℝ → JointState N d}
    (hz : IsGuidedTrajectory Z fθ g χ u z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt z
      (jointNominalField fθ χ τ (z τ) + jointGuidanceCorrection g χ z u τ) (Icc 0 1) τ := by
  rw [show jointNominalField fθ χ τ (z τ) + jointGuidanceCorrection g χ z u τ =
      WithLp.toLp 2 fun i : Fin N ↦ fθ i τ (z τ) χ + controlAct (g i τ (z τ) χ) (u i τ) by
    ext i k; simp [jointNominalField_apply, jointGuidanceCorrection_apply]]
  exact hasDerivWithinAt_jointState_coords fun i ↦ (isGuidedTrajectory_iff.mp hz).2 i τ hτ

/-! ## 2. Pointwise Grönwall Trajectory Deviation Bound -/

private lemma uIcc_zero_subset {t b : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b) :
    uIcc 0 t ⊆ uIcc 0 b := by
  rw [uIcc_of_le ht0, uIcc_of_le (ht0.trans htb)]
  exact Icc_subset_Icc_right htb

/-- Pointwise Grönwall bound on the deviation between a guided trajectory and a nominal trajectory
starting from the same initial state on $[0, 1]$:
$\|\mathbf{X}^{\mathrm{gui}}(\tau) - \mathbf{X}^{\mathrm{nom}}(\tau)\| \le
\int_0^\tau \exp(\int_s^\tau L(r)\,\mathrm{d}r) \|\Gamma(s)\|\,\mathrm{d}s$. -/
theorem norm_guided_sub_nominal_le {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : (i : Fin N) → ℝ → AgentState (m i)}
    {Xnom Xgui : ℝ → JointState N d} {L : ℝ → ℝ}
    (h_init : Xgui 0 = Xnom 0)
    (hXnom : IsNominalTrajectory Z fθ χ Xnom)
    (hXgui : IsGuidedTrajectory Z fθ g χ u Xgui)
    (hL_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ L τ)
    (hL_int : IntervalIntegrable L volume 0 1)
    (hLip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z, ∀ z ∈ jointDomain N Z,
      ‖jointNominalField fθ χ τ y - jointNominalField fθ χ τ z‖ ≤ L τ * ‖y - z‖)
    (hΓ_int : IntervalIntegrable (fun s ↦ ‖jointGuidanceCorrection g χ Xgui u s‖) volume 0 1)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖Xgui τ - Xnom τ‖ ≤
      ∫ s in (0 : ℝ)..τ, Real.exp (∫ r in s..τ, L r) *
        ‖jointGuidanceCorrection g χ Xgui u s‖ := by
  let Γ : ℝ → JointState N d := jointGuidanceCorrection g χ Xgui u
  let Δ : ℝ → JointState N d := fun t ↦ Xgui t - Xnom t
  let Δ' : ℝ → JointState N d := fun t ↦
    (jointNominalField fθ χ t (Xgui t) - jointNominalField fθ χ t (Xnom t)) + Γ t
  have hΔ_deriv_within : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Δ (Δ' t) (Icc 0 1) t := by
    intro t ht
    have hsub := (isGuidedTrajectory_hasDerivWithinAt hXgui ht).sub (hXnom.hasDerivWithinAt ht)
    rwa [show (jointNominalField fθ χ t (Xgui t) + Γ t) -
        jointNominalField fθ χ t (Xnom t) = Δ' t by simp only [Δ']; abel] at hsub
  have hΔ_cont : ContinuousOn Δ (Icc 0 1) := HasDerivWithinAt.continuousOn hΔ_deriv_within
  have hΔ_deriv_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Δ (Δ' t) t := fun t ht ↦
    (hΔ_deriv_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hΔ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖Δ' t‖ ≤ L t * ‖Δ t‖ + ‖Γ t‖ := fun t ht ↦ by
    have hlip := hLip t ht (Xgui t) (isGuidedTrajectory_mem_jointDomain hXgui ht)
      (Xnom t) (hXnom.mem_jointDomain ht)
    exact (norm_add_le _ _).trans (by gcongr)
  have hM_int : IntervalIntegrable (fun s ↦ L s * ‖Δ s‖ + ‖Γ s‖) volume 0 1 :=
    (hL_int.mul_continuousOn ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      hΔ_cont.norm)).add hΓ_int
  have hΔ'_int : IntervalIntegrable Δ' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hmeas : AEStronglyMeasurable Δ' (volume.restrict (Ioc 0 1)) := by
      refine (aestronglyMeasurable_deriv Δ _).congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (volume_singleton : volume {(1 : ℝ)} = 0)] with
        t ht hIoc
      exact (hΔ_deriv_Ioo t ⟨hIoc.1, lt_of_le_of_ne hIoc.2 (by simpa using ht)⟩).deriv
    refine hM_int.1.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht ↦ hΔ'_bound t (Ioc_subset_Icc_self ht)
  have hΔ_le_M : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Δ t‖ ≤ ∫ s in (0 : ℝ)..t, (L s * ‖Δ s‖ + ‖Γ s‖) := fun t ht ↦ by
    have hsub := uIcc_zero_subset ht.1 ht.2
    have hFTC : ∫ s in (0 : ℝ)..t, Δ' s = Δ t := by
      rw [integral_eq_of_hasDerivAt_off_countable_of_le Δ Δ' ht.1 countable_empty
        (hΔ_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hΔ_deriv_Ioo s ⟨hs.1.1, hs.1.2.trans_le ht.2⟩) (hΔ'_int.mono_set hsub),
        show Δ 0 = 0 from sub_eq_zero.mpr h_init, sub_zero]
    rw [← hFTC]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (hΔ'_int.mono_set hsub).norm (hM_int.mono_set hsub)
        fun s hs ↦ hΔ'_bound s ⟨hs.1, hs.2.trans ht.2⟩)
  let A : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, L r
  let M : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (L s * ‖Δ s‖ + ‖Γ s‖)
  have hsubτ := uIcc_zero_subset hτ.1 hτ.2
  have hL_intτ : IntervalIntegrable L volume 0 τ := hL_int.mono_set hsubτ
  have hM_intτ : IntervalIntegrable (fun s ↦ L s * ‖Δ s‖ + ‖Γ s‖) volume 0 τ :=
    hM_int.mono_set hsubτ
  have hA_ac : AbsolutelyContinuousOnInterval A 0 τ :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hL_intτ left_mem_uIcc
  have hM_ac : AbsolutelyContinuousOnInterval M 0 τ :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hM_intτ left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-A t)) 0 τ :=
    hA_ac.comp_of_contDiffAt (φ := fun x : ℝ ↦ Real.exp (-x)) fun _ _ ↦
      (contDiff_neg.exp).contDiffAt
  have hE_deriv : ∀ᵐ s, s ∈ uIoc 0 τ →
      HasDerivAt (fun t ↦ Real.exp (-A t)) (-L s * Real.exp (-A s)) s := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hL_intτ] with s hs hs_mem
    simpa [A, mul_comm] using (hs (uIoc_subset_uIcc hs_mem) 0 left_mem_uIcc).neg.exp
  have hM_deriv : ∀ᵐ s, s ∈ uIoc 0 τ → HasDerivAt M (L s * ‖Δ s‖ + ‖Γ s‖) s := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hM_intτ] with s hs hs_mem
    exact hs (uIoc_subset_uIcc hs_mem) 0 left_mem_uIcc
  have hibp := hE_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hM_ac hE_deriv hM_deriv
  rw [show M 0 = 0 from intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
  have h1 := hM_intτ.continuousOn_mul hE_ac.continuousOn
  have h2 : IntervalIntegrable (fun s ↦ (-L s * Real.exp (-A s)) * M s) volume 0 τ :=
    ((hL_intτ.mul_continuousOn (hE_ac.continuousOn.mul hM_ac.continuousOn)).neg).congr_ae
      (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.neg_apply, Pi.mul_apply]; ring)
  have hEM_le : Real.exp (-A τ) * M τ ≤ ∫ s in (0 : ℝ)..τ, Real.exp (-A s) * ‖Γ s‖ := by
    rw [show Real.exp (-A τ) * M τ = ∫ s in (0 : ℝ)..τ,
        (Real.exp (-A s) * (L s * ‖Δ s‖ + ‖Γ s‖) + (-L s * Real.exp (-A s)) * M s) by
      rw [intervalIntegral.integral_add h1 h2, hibp]; ring]
    refine intervalIntegral.integral_mono_on hτ.1 (h1.add h2)
      ((hΓ_int.mono_set hsubτ).continuousOn_mul hE_ac.continuousOn) fun s hs ↦ ?_
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ.2⟩
    have hdiff : Real.exp (-A s) * L s * (‖Δ s‖ - M s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (hL_nonneg s hs1)) (sub_nonpos.mpr (hΔ_le_M s hs1))
    linarith
  have hMτ_le : M τ ≤ Real.exp (A τ) * ∫ s in (0 : ℝ)..τ, Real.exp (-A s) * ‖Γ s‖ :=
    calc M τ = Real.exp (A τ) * (Real.exp (-A τ) * M τ) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (A τ) * ∫ s in (0 : ℝ)..τ, Real.exp (-A s) * ‖Γ s‖ :=
        mul_le_mul_of_nonneg_left hEM_le (Real.exp_pos _).le
  refine (hΔ_le_M τ hτ).trans (hMτ_le.trans_eq ?_)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc (0 : ℝ) τ := by simpa [uIcc_of_le hτ.1] using hs
  rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, intervalIntegral.integral_interval_sub_left
    hL_intτ (hL_intτ.mono_set (uIcc_zero_subset hs_mem.1 hs_mem.2))]

/-! ## 3. Distributional Deviation Bound in $2$-Wasserstein Distance -/

private lemma ofReal_sqrt_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N d : ℕ} {f f' : α → JointState N d} (hf_eq : f =ᵐ[μ] f')
    (hf_int : Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) μ) :
    (∫⁻ ξ, ‖f' ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2 ∂μ)) := by
  have hf'_int : Integrable (fun ξ ↦ ‖f' ξ‖ ^ 2) μ :=
    hf_int.congr (hf_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_eq : ∫ ξ, ‖f' ξ‖ ^ 2 ∂μ = ∫ ξ, ‖f ξ‖ ^ 2 ∂μ :=
    integral_congr_ae (hf_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hofReal : ENNReal.ofReal (∫ ξ, ‖f' ξ‖ ^ 2 ∂μ) = ∫⁻ ξ, ‖f' ξ‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf'_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
  rw [← hofReal, hint_eq, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]

private lemma ae_intervalIntegrable_norm_of_stronglyMeasurable {N d : ℕ}
    {p₀ : Measure (JointState N d)} [IsProbabilityMeasure p₀]
    {Γ Γ' : ℝ → JointState N d → JointState N d}
    (hΓ'_sm : StronglyMeasurable (Function.uncurry Γ'))
    (hΓ_ae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod p₀), Γ p.1 p.2 = Γ' p.1 p.2)
    (hΓ_sq_int : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Integrable (fun ξ ↦ ‖Γ s ξ‖ ^ 2) p₀)
    (hΓ_int : IntegrableOn
      (fun s ↦ Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) (Ioc 0 1)) :
    ∀ᵐ ξ ∂p₀, IntervalIntegrable (fun s ↦ ‖Γ s ξ‖) volume 0 1 := by
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 1)
  have h_s_ae : ∀ᵐ s ∂μ₀, ∀ᵐ ξ ∂p₀, Γ s ξ = Γ' s ξ := Measure.ae_ae_of_ae_prod hΓ_ae
  have h_ξ_ae : ∀ᵐ ξ ∂p₀, ∀ᵐ s ∂μ₀, Γ s ξ = Γ' s ξ :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := p₀) (ν := μ₀)).quasiMeasurePreserving.ae hΓ_ae)
  have h_slice_le : ∀ᵐ s ∂μ₀,
      ∫⁻ ξ, ‖Γ' s ξ‖ₑ ∂p₀ ≤ ENNReal.ofReal (Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) := by
    filter_upwards [h_s_ae, hΓ_sq_int] with s hs_eq hs_int
    have hsm : StronglyMeasurable (fun ξ ↦ Γ' s ξ) :=
      hΓ'_sm.comp_measurable measurable_prodMk_left
    have h12 : eLpNorm (fun ξ ↦ Γ' s ξ) 1 p₀ ≤ eLpNorm (fun ξ ↦ Γ' s ξ) 2 p₀ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have h1 : eLpNorm (fun ξ ↦ Γ' s ξ) 1 p₀ = ∫⁻ ξ, ‖Γ' s ξ‖ₑ ∂p₀ :=
      eLpNorm_one_eq_lintegral_eNorm hsm.aestronglyMeasurable
    have h2 : eLpNorm (fun ξ ↦ Γ' s ξ) (2 : ℝ≥0∞) p₀ =
        (∫⁻ ξ, ‖Γ' s ξ‖ₑ ^ (2 : ℝ) ∂p₀) ^ (1 / 2 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by simp) hsm.aestronglyMeasurable
    rw [h1, h2] at h12
    exact h12.trans_eq (ofReal_sqrt_integral_norm_sq hs_eq hs_int)
  have hRHS_lt : ∫⁻ s, ENNReal.ofReal (Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) ∂μ₀ < ⊤ := by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
      hΓ_int.hasFiniteIntegral
  have h_double : ∫⁻ ξ, (∫⁻ s, ‖Γ' s ξ‖ₑ ∂μ₀) ∂p₀ < ⊤ := by
    have h_meas : Measurable (fun q : JointState N d × ℝ ↦ ‖Γ' q.2 q.1‖ₑ) :=
      (hΓ'_sm.measurable.comp measurable_swap).eNorm
    rw [lintegral_lintegral_swap (f := fun ξ s ↦ ‖Γ' s ξ‖ₑ) h_meas.aemeasurable]
    exact (lintegral_mono_ae h_slice_le).trans_lt hRHS_lt
  have h_ae_fin : ∀ᵐ ξ ∂p₀, ∫⁻ s, ‖Γ' s ξ‖ₑ ∂μ₀ < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_left (f := fun s ξ ↦ ‖Γ' s ξ‖ₑ)
      hΓ'_sm.measurable.eNorm) h_double.ne
  filter_upwards [h_ξ_ae, h_ae_fin] with ξ hξ_eq hξ_fin
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨((hΓ'_sm.comp_measurable
    (measurable_id.prodMk (measurable_const (a := ξ)))).norm).aestronglyMeasurable.congr
    (hξ_eq.mono fun s hs ↦ by simp [hs]), ?_⟩
  have hcongr : ∫⁻ s, ‖‖Γ s ξ‖‖ₑ ∂μ₀ = ∫⁻ s, ‖Γ' s ξ‖ₑ ∂μ₀ :=
    lintegral_congr_ae (hξ_eq.mono fun s hs ↦ by simp [hs])
  change ∫⁻ s, ‖‖Γ s ξ‖‖ₑ ∂μ₀ < ⊤
  rwa [hcongr]

/-- **$2$-Wasserstein extended-distance deviation bound** between the terminal nominal and guided
distributions $\mu_1$ and $\nu_1$. -/
theorem wassersteinEDist_guided_nominal_le {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : JointState N d → (i : Fin N) → ℝ → AgentState (m i)}
    {p₀ : Measure (JointState N d)} [IsProbabilityMeasure p₀]
    {Xnom Xgui : JointState N d → ℝ → JointState N d} {L : ℝ → ℝ}
    (hXnom_init : ∀ᵐ ξ ∂p₀, Xnom ξ 0 = ξ)
    (hXgui_init : ∀ᵐ ξ ∂p₀, Xgui ξ 0 = ξ)
    (hXnom_traj : ∀ᵐ ξ ∂p₀, IsNominalTrajectory Z fθ χ (Xnom ξ))
    (hXgui_traj : ∀ᵐ ξ ∂p₀, IsGuidedTrajectory Z fθ g χ (u ξ) (Xgui ξ))
    (hXnom_meas : AEMeasurable (fun ξ ↦ Xnom ξ 1) p₀)
    (hXgui_meas : AEMeasurable (fun ξ ↦ Xgui ξ 1) p₀)
    (hL_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ L τ)
    (hL_int : IntegrableOn L (Icc 0 1))
    (hLip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z, ∀ z ∈ jointDomain N Z,
      ‖jointNominalField fθ χ τ y - jointNominalField fθ χ τ z‖ ≤ L τ * ‖y - z‖)
    (hΓ_meas : AEStronglyMeasurable
      (fun p : ℝ × JointState N d ↦ jointGuidanceCorrection g χ (Xgui p.2) (u p.2) p.1)
      ((volume.restrict (Icc 0 1)).prod p₀))
    (hΓ_sq_int : ∀ᵐ s ∂(volume.restrict (Icc 0 1)),
      Integrable (fun ξ ↦ ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2) p₀)
    (hΓ_int : IntegrableOn
      (fun s ↦ Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀))
      (Icc 0 1)) :
    TauCeti.wassersteinEDist 2 (p₀.map fun ξ ↦ Xnom ξ 1) (p₀.map fun ξ ↦ Xgui ξ 1) ≤
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, Real.exp (∫ r in s..1, L r) *
        Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 1)
  let Γ : ℝ → JointState N d → JointState N d :=
    fun s ξ ↦ jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s
  have hμ₀_eq : μ₀ = volume.restrict (Icc 0 1) := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hL_ivl : IntervalIntegrable L volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hL_int
  have hΓ_meas' : AEStronglyMeasurable (Function.uncurry Γ) (μ₀.prod p₀) := by rwa [hμ₀_eq]
  let Γ' : ℝ → JointState N d → JointState N d := Function.curry (hΓ_meas'.mk _)
  have hΓ'_sm : StronglyMeasurable (Function.uncurry Γ') := hΓ_meas'.stronglyMeasurable_mk
  have hΓ_ae : ∀ᵐ p ∂(μ₀.prod p₀), Γ p.1 p.2 = Γ' p.1 p.2 := hΓ_meas'.ae_eq_mk
  have hΓ_sq_int' : ∀ᵐ s ∂μ₀, Integrable (fun ξ ↦ ‖Γ s ξ‖ ^ 2) p₀ := by rwa [hμ₀_eq]
  have hΓ_int_Ioc : IntegrableOn (fun s ↦ Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) (Ioc 0 1) := by
    change Integrable _ μ₀; rw [hμ₀_eq]; exact hΓ_int
  have hΓ_norm_ivl : ∀ᵐ ξ ∂p₀, IntervalIntegrable (fun s ↦ ‖Γ s ξ‖) volume 0 1 :=
    ae_intervalIntegrable_norm_of_stronglyMeasurable hΓ'_sm hΓ_ae hΓ_sq_int' hΓ_int_Ioc
  have h_s_ae : ∀ᵐ s ∂μ₀, ∀ᵐ ξ ∂p₀, Γ s ξ = Γ' s ξ := Measure.ae_ae_of_ae_prod hΓ_ae
  have h_ξ_ae : ∀ᵐ ξ ∂p₀, ∀ᵐ s ∂μ₀, Γ s ξ = Γ' s ξ :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := p₀) (ν := μ₀)).quasiMeasurePreserving.ae hΓ_ae)
  have hw : TauCeti.wassersteinEDist 2 (p₀.map fun ξ ↦ Xnom ξ 1) (p₀.map fun ξ ↦ Xgui ξ 1) ≤
      (∫⁻ ξ, edist (Xnom ξ 1) (Xgui ξ 1) ^ (2 : ℝ) ∂p₀) ^ (1 / 2 : ℝ) := by
    have hcomp_sm : AEStronglyMeasurable (fun ξ ↦ edist (Xnom ξ 1) (Xgui ξ 1)) p₀ :=
      continuous_edist.comp_aestronglyMeasurable₂
        hXnom_meas.aestronglyMeasurable hXgui_meas.aestronglyMeasurable
    have hpair_sm : AEStronglyMeasurable
        (fun q : JointState N d × JointState N d ↦ edist (Xnom q.1 1) (Xgui q.2 1))
        p₀.diagonalCoupling :=
      continuous_edist.comp_aestronglyMeasurable₂
        (hXnom_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
          p₀.isCoupling_diagonalCoupling.measurePreserving_fst.quasiMeasurePreserving)
        (hXgui_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
          p₀.isCoupling_diagonalCoupling.measurePreserving_snd.quasiMeasurePreserving)
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm p₀.isCoupling_diagonalCoupling
      hXnom_meas.aestronglyMeasurable hXgui_meas.aestronglyMeasurable).trans_eq ?_
    rw [← p₀.measurePreserving_diagonal.map_eq,
      eLpNorm_map_measure (p₀.measurePreserving_diagonal.map_eq ▸ hpair_sm)
        p₀.measurePreserving_diagonal.measurable.aemeasurable]
    simpa [Function.comp_def] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by simp) hcomp_sm
  let w : ℝ → ℝ := fun s ↦ Real.exp (∫ r in s..1, L r)
  have hw_cont : ContinuousOn w (uIcc 0 1) := by
    have hA_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, L r) (uIcc 0 1) :=
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
        hL_ivl left_mem_uIcc).continuousOn
    refine (ContinuousOn.rexp
      ((continuousOn_const (c := ∫ r in (0 : ℝ)..1, L r)).sub hA_cont)).congr fun s hs ↦ ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
    dsimp only [w, Pi.sub_apply]
    rw [intervalIntegral.integral_interval_sub_left hL_ivl
      (hL_ivl.mono_set (uIcc_zero_subset hs.1 hs.2))]
  let F : JointState N d → ℝ → ℝ≥0∞ := fun ξ s ↦ ENNReal.ofReal (w s) * ‖Γ' s ξ‖ₑ
  have hF_meas : AEMeasurable (Function.uncurry F) (p₀.prod μ₀) := by
    have hw_sm : AEStronglyMeasurable w μ₀ := by
      rw [hμ₀_eq, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hw_cont.aestronglyMeasurable measurableSet_uIcc
    exact (hw_sm.aemeasurable.ennreal_ofReal.comp_snd).mul
      ((hΓ'_sm.measurable.comp measurable_swap).eNorm).aemeasurable
  have h_ptwise_ae : ∀ᵐ ξ ∂p₀, edist (Xnom ξ 1) (Xgui ξ 1) ≤ ∫⁻ s, F ξ s ∂μ₀ := by
    filter_upwards [hXnom_init, hXgui_init, hXnom_traj, hXgui_traj, hΓ_norm_ivl, h_ξ_ae] with
      ξ h0n h0g htn htg hξ_int hξ_eq
    have h_gron := norm_guided_sub_nominal_le (h0g.trans h0n.symm) htn htg hL_nonneg hL_ivl hLip
      hξ_int (right_mem_Icc.mpr zero_le_one)
    have hofReal : ENNReal.ofReal (∫ s in (0 : ℝ)..1, w s * ‖Γ s ξ‖) = ∫⁻ s, F ξ s ∂μ₀ := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal (hξ_int.continuousOn_mul hw_cont).1
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      refine lintegral_congr_ae (hξ_eq.mono fun s hs ↦ ?_)
      dsimp only [F]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm, hs]
    calc
      edist (Xnom ξ 1) (Xgui ξ 1) = ENNReal.ofReal ‖Xgui ξ 1 - Xnom ξ 1‖ := by
        rw [edist_comm, eDist_eq_eNorm_sub, ofReal_norm]
      _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..1, w s * ‖Γ s ξ‖) := ENNReal.ofReal_le_ofReal h_gron
      _ = ∫⁻ s, F ξ s ∂μ₀ := hofReal
  have h_slice_eq : ∀ᵐ s ∂μ₀,
      (∫⁻ ξ, F ξ s ^ (2 : ℝ) ∂p₀) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (w s * Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) := by
    filter_upwards [h_s_ae, hΓ_sq_int'] with s hs_eq hs_int
    have h_meas_s : Measurable (fun ξ ↦ ‖Γ' s ξ‖ₑ ^ (2 : ℝ)) :=
      (hΓ'_sm.measurable.comp measurable_prodMk_left).eNorm.pow_const _
    simp_rw [show ∀ ξ, F ξ s ^ (2 : ℝ) = ENNReal.ofReal (w s) ^ (2 : ℝ) * ‖Γ' s ξ‖ₑ ^ (2 : ℝ) from
      fun ξ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [lintegral_const_mul _ h_meas_s,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ofReal_sqrt_integral_norm_sq hs_eq hs_int, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hRHS_int : IntegrableOn (fun s ↦ w s * Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) (Ioc 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr
      hΓ_int).continuousOn_mul hw_cont).1
  calc
    TauCeti.wassersteinEDist 2 (p₀.map fun ξ ↦ Xnom ξ 1) (p₀.map fun ξ ↦ Xgui ξ 1)
        ≤ (∫⁻ ξ, edist (Xnom ξ 1) (Xgui ξ 1) ^ (2 : ℝ) ∂p₀) ^ (1 / 2 : ℝ) := hw
    _ ≤ (∫⁻ ξ, (∫⁻ s, F ξ s ∂μ₀) ^ (2 : ℝ) ∂p₀) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (h_ptwise_ae.mono fun ξ hξ ↦
        ENNReal.rpow_le_rpow hξ (by norm_num))) (by norm_num)
    _ ≤ ∫⁻ s, (∫⁻ ξ, F ξ s ^ (2 : ℝ) ∂p₀) ^ (1 / 2 : ℝ) ∂μ₀ :=
      TauCeti.lintegral_Lp_lintegral_le hF_meas (by norm_num)
    _ = ∫⁻ s, ENNReal.ofReal (w s * Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) ∂μ₀ :=
      lintegral_congr_ae h_slice_eq
    _ = ENNReal.ofReal (∫ s in (0 : ℝ)..1, w s * Real.sqrt (∫ ξ, ‖Γ s ξ‖ ^ 2 ∂p₀)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hRHS_int
          (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]

/-- **$2$-Wasserstein deviation bound** between the terminal nominal distribution $\mu_1$ and
guided distribution $\nu_1$:
$W_2(\mu_1, \nu_1) \le
\int_0^1 \exp(\int_s^1 L(r)\,\mathrm{d}r)
\sqrt{\int_{\mathcal{Z}^N} \|\Gamma(s \mid \xi)\|^2\,\mathrm{d}p_0(\xi)}\,\mathrm{d}s$. -/
theorem wassersteinDist_guided_nominal_le {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : JointState N d → (i : Fin N) → ℝ → AgentState (m i)}
    {p₀ : Measure (JointState N d)} [IsProbabilityMeasure p₀]
    {Xnom Xgui : JointState N d → ℝ → JointState N d} {L : ℝ → ℝ}
    (hXnom_init : ∀ᵐ ξ ∂p₀, Xnom ξ 0 = ξ)
    (hXgui_init : ∀ᵐ ξ ∂p₀, Xgui ξ 0 = ξ)
    (hXnom_traj : ∀ᵐ ξ ∂p₀, IsNominalTrajectory Z fθ χ (Xnom ξ))
    (hXgui_traj : ∀ᵐ ξ ∂p₀, IsGuidedTrajectory Z fθ g χ (u ξ) (Xgui ξ))
    (hXnom_meas : AEMeasurable (fun ξ ↦ Xnom ξ 1) p₀)
    (hXgui_meas : AEMeasurable (fun ξ ↦ Xgui ξ 1) p₀)
    (hL_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ L τ)
    (hL_int : IntegrableOn L (Icc 0 1))
    (hLip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z, ∀ z ∈ jointDomain N Z,
      ‖jointNominalField fθ χ τ y - jointNominalField fθ χ τ z‖ ≤ L τ * ‖y - z‖)
    (hΓ_meas : AEStronglyMeasurable
      (fun p : ℝ × JointState N d ↦ jointGuidanceCorrection g χ (Xgui p.2) (u p.2) p.1)
      ((volume.restrict (Icc 0 1)).prod p₀))
    (hΓ_sq_int : ∀ᵐ s ∂(volume.restrict (Icc 0 1)),
      Integrable (fun ξ ↦ ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2) p₀)
    (hΓ_int : IntegrableOn
      (fun s ↦ Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀))
      (Icc 0 1)) :
    (TauCeti.wassersteinEDist 2 (p₀.map fun ξ ↦ Xnom ξ 1) (p₀.map fun ξ ↦ Xgui ξ 1)).toReal ≤
      ∫ s in (0 : ℝ)..1, Real.exp (∫ r in s..1, L r) *
        Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀) := by
  have hed := wassersteinEDist_guided_nominal_le hXnom_init hXgui_init hXnom_traj hXgui_traj
    hXnom_meas hXgui_meas hL_nonneg hL_int hLip hΓ_meas hΓ_sq_int hΓ_int
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (∫ r in s..1, L r) *
      Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hnonneg)

/-! ## 4. Decoder Pushforward Contraction and Full Wasserstein Theorem -/

/-- Extended Wasserstein contraction for a map $D : X \to Y$ that is $L_D$-Lipschitz on a
measurable set $S \subseteq X$ containing $\mu$ and $\nu$ almost everywhere. -/
theorem wassersteinEDist_map_le_mul_of_ae_mem
    {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X]
    [MeasurableSpace Y] [NormedAddCommGroup Y] [BorelSpace Y]
    {S : Set X} (hS : MeasurableSet S)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ y ∂ν, y ∈ S)
    {D : X → Y} {L_D : ℝ} (hL_D : 0 ≤ L_D)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖D x - D y‖ ≤ L_D * dist x y) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p (μ.map D) (ν.map D) ≤
      ENNReal.ofReal L_D * TauCeti.wassersteinEDist p μ ν := by
  have hD_lip : LipschitzOnWith L_D.toNNReal D S :=
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hL_D] using hLip x hx y hy
  have hD_meas : ∀ {η : Measure X}, (∀ᵐ x ∂η, x ∈ S) → AEStronglyMeasurable D η := by
    intro η hη; rw [← Measure.restrict_eq_self_of_ae_mem hη]
    exact hD_lip.continuousOn.aestronglyMeasurable hS
  have hD_meas_μ := hD_meas hμ
  have hD_meas_ν := hD_meas hν
  have hcoup_bound : ∀ {γ : Measure (X × X)}, TauCeti.IsCoupling γ μ ν →
      TauCeti.wassersteinEDist p (μ.map D) (ν.map D) ≤
        L_D.toNNReal * eLpNorm (fun q : X × X ↦ edist q.1 q.2) p γ := by
    intro γ hγ
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm hγ hD_meas_μ hD_meas_ν).trans ?_
    have hed_meas : AEStronglyMeasurable (fun q : X × X ↦ edist (D q.1) (D q.2)) γ :=
      continuous_edist.comp_aestronglyMeasurable₂
        (hD_meas_μ.comp_quasiMeasurePreserving hγ.measurePreserving_fst.quasiMeasurePreserving)
        (hD_meas_ν.comp_quasiMeasurePreserving hγ.measurePreserving_snd.quasiMeasurePreserving)
    have hae_le : ∀ᵐ q ∂γ, ‖edist (D q.1) (D q.2)‖ₑ ≤ L_D.toNNReal * ‖edist q.1 q.2‖ₑ := by
      filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae hμ,
        hγ.measurePreserving_snd.quasiMeasurePreserving.ae hν] with q h1 h2
      simpa only [eNorm_eq_self] using hD_lip h1 h2
    simpa only [ENNReal.smul_def, smul_eq_mul] using
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hed_meas hae_le p
  rw [← Real.coe_toNNReal L_D hL_D, ENNReal.ofReal_coe_nnreal]
  by_cases hK : L_D.toNNReal = 0
  · refine (hcoup_bound (TauCeti.isCoupling_prod μ ν)).trans_eq ?_
    simp [hK]
  · by_contra hbad
    have hlt : (L_D.toNNReal : ℝ≥0∞) * TauCeti.wassersteinEDist p μ ν <
        TauCeti.wassersteinEDist p (μ.map D) (ν.map D) := lt_of_not_ge hbad
    have hsrc : TauCeti.wassersteinEDist p μ ν <
        TauCeti.wassersteinEDist p (μ.map D) (ν.map D) / L_D.toNNReal := by
      refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hK))
        (Or.inl ENNReal.coe_ne_top)).2 ?_
      simpa only [mul_comm] using hlt
    obtain ⟨γ, hγ, hγlt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hsrc
    have hobj : (L_D.toNNReal : ℝ≥0∞) * eLpNorm (fun q : X × X ↦ edist q.1 q.2) p γ <
        TauCeti.wassersteinEDist p (μ.map D) (ν.map D) := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hγlt
    exact (not_le_of_gt hobj) (hcoup_bound hγ)

/-- **Decoder pushforward $2$-Wasserstein bound**: if $\mu_1$ and $\nu_1$ are probability measures
with finite second moments supported on $\mathcal{Z}^N$ and $\mathcal{D}_N(\cdot \mid \chi)$ is
$L_D$-Lipschitz on $\mathcal{Z}^N$, then
$W_2(\bar{\mu}_1, \bar{\nu}_1) \le L_D W_2(\mu_1, \nu_1)$. -/
theorem decoder_wassersteinDist_le {N d : ℕ} {C : Type*}
    {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    {Z : Set (AgentState d)} (hZ : MeasurableSet Z)
    {μ₁ ν₁ : Measure (JointState N d)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    (hμ₁_mem : ∀ᵐ z ∂μ₁, z ∈ jointDomain N Z)
    (hν₁_mem : ∀ᵐ z ∂ν₁, z ∈ jointDomain N Z)
    (hμ₁_fin : TauCeti.HasFiniteMoment 2 μ₁)
    (hν₁_fin : TauCeti.HasFiniteMoment 2 ν₁)
    (D : JointState N d → C → Y) (χ : C) {L_D : ℝ} (hL_D : 0 ≤ L_D)
    (hD_lip : ∀ y ∈ jointDomain N Z, ∀ z ∈ jointDomain N Z,
      ‖D y χ - D z χ‖ ≤ L_D * ‖y - z‖) :
    (TauCeti.wassersteinEDist 2 (μ₁.map fun z ↦ D z χ) (ν₁.map fun z ↦ D z χ)).toReal ≤
      L_D * (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal := by
  have hed := wassersteinEDist_map_le_mul_of_ae_mem (measurableSet_jointDomain hZ)
    hμ₁_mem hν₁_mem hL_D (fun y hy z hz ↦ by simpa only [dist_eq_norm] using hD_lip y hy z hz) 2
  have hne_top : TauCeti.wassersteinEDist 2 μ₁ ν₁ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ₁_fin).mp hν₁_fin
  have hrhs_ne_top : ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 μ₁ ν₁ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top
  calc
    (TauCeti.wassersteinEDist 2 (μ₁.map fun z ↦ D z χ) (ν₁.map fun z ↦ D z χ)).toReal
        ≤ (ENNReal.ofReal L_D * TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal :=
      ENNReal.toReal_mono hrhs_ne_top hed
    _ = L_D * (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL_D]

/-- **Wasserstein bound on guidance-induced distributional deviation**:
under finite second moments of $\mu_1$ and $\nu_1$, Lipschitz continuity of $f^\theta$ on
$\mathcal{Z}^N$, and integrable $L^2$ guidance correction norm on $[0, 1]$, both the latent
$2$-Wasserstein deviation bound and the Lipschitz decoder pushforward bound hold. -/
theorem wasserstein_guidance_deviation_bound {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    {Z : Set (AgentState d)} (hZ : MeasurableSet Z)
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : JointState N d → (i : Fin N) → ℝ → AgentState (m i)}
    {p₀ : Measure (JointState N d)} [IsProbabilityMeasure p₀]
    {Xnom Xgui : JointState N d → ℝ → JointState N d} {L : ℝ → ℝ}
    (hXnom_init : ∀ᵐ ξ ∂p₀, Xnom ξ 0 = ξ)
    (hXgui_init : ∀ᵐ ξ ∂p₀, Xgui ξ 0 = ξ)
    (hXnom_traj : ∀ᵐ ξ ∂p₀, IsNominalTrajectory Z fθ χ (Xnom ξ))
    (hXgui_traj : ∀ᵐ ξ ∂p₀, IsGuidedTrajectory Z fθ g χ (u ξ) (Xgui ξ))
    (hXnom_meas : AEMeasurable (fun ξ ↦ Xnom ξ 1) p₀)
    (hXgui_meas : AEMeasurable (fun ξ ↦ Xgui ξ 1) p₀)
    (hμ₁ : TauCeti.HasFiniteMoment 2 (p₀.map fun ξ ↦ Xnom ξ 1))
    (hν₁ : TauCeti.HasFiniteMoment 2 (p₀.map fun ξ ↦ Xgui ξ 1))
    (hL_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ L τ)
    (hL_int : IntegrableOn L (Icc 0 1))
    (hLip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z, ∀ z ∈ jointDomain N Z,
      ‖jointNominalField fθ χ τ y - jointNominalField fθ χ τ z‖ ≤ L τ * ‖y - z‖)
    (hΓ_meas : AEStronglyMeasurable
      (fun p : ℝ × JointState N d ↦ jointGuidanceCorrection g χ (Xgui p.2) (u p.2) p.1)
      ((volume.restrict (Icc 0 1)).prod p₀))
    (hΓ_sq_int : ∀ᵐ s ∂(volume.restrict (Icc 0 1)),
      Integrable (fun ξ ↦ ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2) p₀)
    (hΓ_int : IntegrableOn
      (fun s ↦ Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀))
      (Icc 0 1))
    (D : JointState N d → C → Y) {L_D : ℝ} (hL_D : 0 ≤ L_D)
    (hD_lip : ∀ y ∈ jointDomain N Z, ∀ z ∈ jointDomain N Z,
      ‖D y χ - D z χ‖ ≤ L_D * ‖y - z‖) :
    let μ₁ := p₀.map fun ξ ↦ Xnom ξ 1
    let ν₁ := p₀.map fun ξ ↦ Xgui ξ 1
    let μBar₁ := p₀.map fun ξ ↦ D (Xnom ξ 1) χ
    let νBar₁ := p₀.map fun ξ ↦ D (Xgui ξ 1) χ
    (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal ≤
      ∫ s in (0 : ℝ)..1, Real.exp (∫ r in s..1, L r) *
        Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g χ (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀) ∧
      (TauCeti.wassersteinEDist 2 μBar₁ νBar₁).toReal ≤
        L_D * (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal := by
  intro μ₁ ν₁ μBar₁ νBar₁
  have hw := wassersteinDist_guided_nominal_le hXnom_init hXgui_init hXnom_traj hXgui_traj
    hXnom_meas hXgui_meas hL_nonneg hL_int hLip hΓ_meas hΓ_sq_int hΓ_int
  have hS : MeasurableSet (jointDomain N Z) := measurableSet_jointDomain hZ
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hXnom_meas).mpr inferInstance
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hXgui_meas).mpr inferInstance
  have hμ₁_mem : ∀ᵐ z ∂μ₁, z ∈ jointDomain N Z := by
    rw [show μ₁ = p₀.map _ from rfl,
      MeasureTheory.ae_map_iff (p := fun z ↦ z ∈ jointDomain N Z) hXnom_meas hS]
    exact hXnom_traj.mono fun ξ hξ ↦ hξ.mem_jointDomain (right_mem_Icc.mpr zero_le_one)
  have hν₁_mem : ∀ᵐ z ∂ν₁, z ∈ jointDomain N Z := by
    rw [show ν₁ = p₀.map _ from rfl,
      MeasureTheory.ae_map_iff (p := fun z ↦ z ∈ jointDomain N Z) hXgui_meas hS]
    exact hXgui_traj.mono fun ξ hξ ↦
      isGuidedTrajectory_mem_jointDomain hξ (right_mem_Icc.mpr zero_le_one)
  have hD_lip_on : LipschitzOnWith L_D.toNNReal (fun z ↦ D z χ) (jointDomain N Z) :=
    LipschitzOnWith.of_dist_le' fun y hy z hz ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hL_D] using hD_lip y hy z hz
  have hD_meas : ∀ {η : Measure (JointState N d)},
      (∀ᵐ z ∂η, z ∈ jointDomain N Z) → AEMeasurable (fun z ↦ D z χ) η := by
    intro η hη; rw [← Measure.restrict_eq_self_of_ae_mem hη]
    exact hD_lip_on.continuousOn.aemeasurable hS
  have hμBar : μBar₁ = μ₁.map (fun z ↦ D z χ) :=
    (AEMeasurable.map_map_of_aemeasurable (hD_meas hμ₁_mem) hXnom_meas).symm
  have hνBar : νBar₁ = ν₁.map (fun z ↦ D z χ) :=
    (AEMeasurable.map_map_of_aemeasurable (hD_meas hν₁_mem) hXgui_meas).symm
  have hd := decoder_wassersteinDist_le hZ hμ₁_mem hν₁_mem hμ₁ hν₁ D χ hL_D hD_lip
  rw [← hμBar, ← hνBar] at hd
  exact ⟨hw, hd⟩

/-! ## 5. Non-Vacuity: Multi-Agent Linear System Witness -/

/-- Non-vacuity witness on a two-agent ($N = 2$, $d_z = 1$) system on a bounded open domain
$\mathcal{Z} = B(0, 10)$ with a non-Dirac two-point initial law $p_0$, linear nominal vector field
$f^\theta(\tau, \mathbf{z}) = \mathbf{z}$ ($L = 1$), unit control matrix, constant guidance
correction $\Gamma_0$, and decoder $\mathcal{D}_2(\mathbf{z}) = z_0 + z_1$ ($L_D = \sqrt{2}$). -/
theorem example_wasserstein_two_agent :
    let Z : Set (AgentState 1) := ball 0 10
    let c : AgentState 1 := EuclideanSpace.single 0 1
    let ξ₁ : JointState 2 1 := WithLp.toLp 2 fun _ : Fin 2 ↦ c
    let p₀ : Measure (JointState 2 1) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ξ₁)
    let fθ : Fin 2 → ℝ → JointState 2 1 → Unit → AgentState 1 := fun i _ z _ ↦ z i
    let g : (i : Fin 2) → ℝ → JointState 2 1 → Unit → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ _ _ _ ↦ 1
    let u : JointState 2 1 → (i : Fin 2) → ℝ → AgentState 1 := fun _ _ _ ↦ c
    let Xnom : JointState 2 1 → ℝ → JointState 2 1 := fun ξ τ ↦ Real.exp τ • ξ
    let Xgui : JointState 2 1 → ℝ → JointState 2 1 :=
      fun ξ τ ↦ Real.exp τ • ξ + (Real.exp τ - 1) • ξ₁
    let D : JointState 2 1 → Unit → AgentState 1 := fun z _ ↦ z 0 + z 1
    let μ₁ := p₀.map fun ξ ↦ Xnom ξ 1
    let ν₁ := p₀.map fun ξ ↦ Xgui ξ 1
    let μBar₁ := p₀.map fun ξ ↦ D (Xnom ξ 1) ()
    let νBar₁ := p₀.map fun ξ ↦ D (Xgui ξ 1) ()
    (∀ᵐ ξ ∂p₀, IsNominalTrajectory Z fθ () (Xnom ξ)) ∧
      (∀ᵐ ξ ∂p₀, IsGuidedTrajectory Z fθ g () (u ξ) (Xgui ξ)) ∧
      0 < (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal ∧
      (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal ≤ Real.sqrt 2 * (Real.exp 1 - 1) ∧
      (TauCeti.wassersteinEDist 2 μBar₁ νBar₁).toReal ≤
        Real.sqrt 2 * (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal := by
  intro Z c ξ₁ p₀ fθ g u Xnom Xgui D μ₁ ν₁ μBar₁ νBar₁
  have hp₀ : IsProbabilityMeasure p₀ := ⟨by simp [p₀, ENNReal.inv_two_add_inv_two]⟩
  have hξ₁_norm : ‖ξ₁‖ = Real.sqrt 2 := by
    have hsq : ‖ξ₁‖ ^ 2 = 2 := by rw [jointState_norm_sq]; simp [ξ₁, c]
    rw [← Real.sqrt_sq (norm_nonneg ξ₁), hsq]
  have hexp1_lt : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h_gui_bdd : ∀ ξ : JointState 2 1, ‖ξ‖ ≤ Real.sqrt 2 → ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Xnom ξ τ‖ < 10 ∧ ‖Xgui ξ τ‖ < 10 := by
    intro ξ hξ τ hτ
    have h1 : ‖Xnom ξ τ‖ ≤ Real.exp 1 * Real.sqrt 2 := by
      simp only [Xnom, norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]
      exact mul_le_mul (Real.exp_le_exp.mpr hτ.2) hξ (norm_nonneg _) (Real.exp_pos 1).le
    have h2 : ‖Xgui ξ τ‖ ≤ Real.exp 1 * Real.sqrt 2 + (Real.exp 1 - 1) * Real.sqrt 2 :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le,
          Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hτ.1)), hξ₁_norm]
        gcongr <;> exact hτ.2)
    exact ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 2]⟩
  have h_ae_init : ∀ᵐ ξ ∂p₀, ‖ξ‖ ≤ Real.sqrt 2 := by
    rw [ae_iff]
    simp only [p₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, not_le]
    rw [Set.indicator_of_notMem (by simp [Real.sqrt_nonneg]),
      Set.indicator_of_notMem (by simp [hξ₁_norm])]
    simp
  have hXnom_traj : ∀ᵐ ξ ∂p₀, IsNominalTrajectory Z fθ () (Xnom ξ) := by
    filter_upwards [h_ae_init] with ξ hξ
    refine isNominalTrajectory_iff.mpr ⟨fun τ hτ ↦ mem_jointDomain_iff.mpr fun i ↦ ?_,
      fun i τ _ ↦ by
        simpa [Xnom, fθ] using ((Real.hasDerivAt_exp τ).smul_const (ξ i)).hasDerivWithinAt⟩
    simp only [Z, mem_ball, dist_zero_right]
    exact (PiLp.norm_apply_le (Xnom ξ τ) i).trans_lt (h_gui_bdd ξ hξ τ hτ).1
  have hXgui_traj : ∀ᵐ ξ ∂p₀, IsGuidedTrajectory Z fθ g () (u ξ) (Xgui ξ) := by
    filter_upwards [h_ae_init] with ξ hξ
    refine isGuidedTrajectory_iff.mpr
      ⟨fun τ hτ ↦ mem_jointDomain_iff.mpr fun i ↦ ?_, fun i τ _ ↦ ?_⟩
    · simp only [Z, mem_ball, dist_zero_right]
      exact (PiLp.norm_apply_le (Xgui ξ τ) i).trans_lt (h_gui_bdd ξ hξ τ hτ).2
    · have hd1 := (Real.hasDerivAt_exp τ).smul_const (ξ i)
      have hd2 : HasDerivAt (fun s ↦ (Real.exp s - 1) • ξ₁ i) (Real.exp τ • ξ₁ i) τ := by
        simpa using ((Real.hasDerivAt_exp τ).sub_const 1).smul_const (ξ₁ i)
      have hsum : Real.exp τ • ξ i + Real.exp τ • ξ₁ i =
          fθ i τ (Xgui ξ τ) () + controlAct (g i τ (Xgui ξ τ) ()) (u ξ i τ) := by
        rw [controlAct_def]; ext k; simp [fθ, g, u, Xgui, ξ₁]; ring
      rw [← hsum]
      exact (hd1.add hd2).hasDerivWithinAt.congr (fun _ _ ↦ by ext k; rfl) (by ext k; rfl)
  have hXnom_cont : Continuous fun ξ ↦ Xnom ξ 1 := continuous_const_smul (Real.exp 1)
  have hXgui_cont : Continuous fun ξ ↦ Xgui ξ 1 :=
    (continuous_const_smul (Real.exp 1)).add continuous_const
  have hXnom_meas : AEMeasurable (fun ξ ↦ Xnom ξ 1) p₀ := hXnom_cont.measurable.aemeasurable
  have hXgui_meas : AEMeasurable (fun ξ ↦ Xgui ξ 1) p₀ := hXgui_cont.measurable.aemeasurable
  have h_fin : ∀ {f : JointState 2 1 → JointState 2 1}, AEMeasurable f p₀ →
      (∀ᵐ ξ ∂p₀, f ξ ∈ ball (0 : JointState 2 1) 10) →
      TauCeti.HasFiniteMoment 2 (p₀.map f) := fun hm hmem ↦
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0
      (isBounded_ball (x := (0 : JointState 2 1)) (r := 10))
      ((MeasureTheory.ae_map_iff (p := fun y ↦ y ∈ ball (0 : JointState 2 1) 10)
        hm measurableSet_ball).mpr hmem)
  have hμ₁_fin : TauCeti.HasFiniteMoment 2 μ₁ := h_fin hXnom_meas <| h_ae_init.mono fun ξ hξ ↦ by
    simpa [mem_ball, dist_zero_right] using (h_gui_bdd ξ hξ 1 (right_mem_Icc.mpr zero_le_one)).1
  have hν₁_fin : TauCeti.HasFiniteMoment 2 ν₁ := h_fin hXgui_meas <| h_ae_init.mono fun ξ hξ ↦ by
    simpa [mem_ball, dist_zero_right] using (h_gui_bdd ξ hξ 1 (right_mem_Icc.mpr zero_le_one)).2
  have hΓ_const : ∀ s ξ, jointGuidanceCorrection g () (Xgui ξ) (u ξ) s = ξ₁ := fun _ _ ↦ by
    ext i k; simp [jointGuidanceCorrection_apply, controlAct_def, g, u, ξ₁]
  have hD_lip : ∀ y ∈ jointDomain 2 Z, ∀ z ∈ jointDomain 2 Z,
      ‖D y () - D z ()‖ ≤ Real.sqrt 2 * ‖y - z‖ := by
    intro y _ z _
    rw [show D y () - D z () = (y 0 - z 0) + (y 1 - z 1) by simp only [D]; abel]
    have hsq : (‖y 0 - z 0‖ + ‖y 1 - z 1‖) ^ 2 ≤ 2 * ‖y - z‖ ^ 2 := by
      have hyz : ‖y - z‖ ^ 2 = ‖y 0 - z 0‖ ^ 2 + ‖y 1 - z 1‖ ^ 2 := by
        rw [jointState_norm_sq, Fin.sum_univ_two]; rfl
      rw [hyz]; nlinarith [sq_nonneg (‖y 0 - z 0‖ - ‖y 1 - z 1‖)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact (norm_add_le _ _).trans hsqrt
  have hmain := wasserstein_guidance_deviation_bound (L := fun _ ↦ 1) (L_D := Real.sqrt 2)
    measurableSet_ball (Filter.Eventually.of_forall fun ξ ↦ by simp [Xnom])
    (Filter.Eventually.of_forall fun ξ ↦ by simp [Xgui])
    hXnom_traj hXgui_traj hXnom_meas hXgui_meas hμ₁_fin hν₁_fin
    (fun _ _ ↦ zero_le_one) (integrableOn_const (hs := by simp))
    (fun τ _ y _ z _ ↦ by
      rw [show jointNominalField fθ () τ y - jointNominalField fθ () τ z = y - z by
        ext i k; simp [jointNominalField_apply, fθ], one_mul])
    (by simp_rw [hΓ_const]; exact aestronglyMeasurable_const)
    (by
      simp_rw [hΓ_const, hξ₁_norm]
      exact Filter.Eventually.of_forall fun _ ↦ integrable_const _)
    (by simp_rw [hΓ_const, hξ₁_norm]; exact integrableOn_const (hs := by simp))
    D (Real.sqrt_nonneg 2) hD_lip
  have hrhs_eq :
      (∫ s in (0 : ℝ)..1, Real.exp (∫ r in s..1, (1 : ℝ)) *
        Real.sqrt (∫ ξ, ‖jointGuidanceCorrection g () (Xgui ξ) (u ξ) s‖ ^ 2 ∂p₀)) =
      Real.sqrt 2 * (Real.exp 1 - 1) := by
    simp [hΓ_const, hξ₁_norm, Measure.real_def]; ring
  have hpos_dist : 0 < (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal := by
    have hne_top : TauCeti.wassersteinEDist 2 μ₁ ν₁ ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hμ₁_fin).mp hν₁_fin
    have hξ₁_ne : ξ₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ₁_norm]; positivity)
    refine ENNReal.toReal_pos (fun hz ↦ ?_) hne_top
    have h0 := congrArg (fun m ↦ m ({0} : Set (JointState 2 1)))
      ((TauCeti.wassersteinEDist_eq_zero_iff (by norm_num) (by norm_num) μ₁ ν₁).mp hz)
    have hμ0 : μ₁ ({0} : Set (JointState 2 1)) = 1 / 2 := by
      rw [Measure.map_apply hXnom_cont.measurable (measurableSet_singleton 0)]
      simp only [p₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply, Xnom]
      rw [Set.indicator_of_mem (by simp), Set.indicator_of_notMem (by
        simpa using smul_ne_zero (Real.exp_pos 1).ne' hξ₁_ne)]
      simp
    have hν0 : ν₁ ({0} : Set (JointState 2 1)) = 0 := by
      rw [Measure.map_apply hXgui_cont.measurable (measurableSet_singleton 0)]
      simp only [p₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply, Xgui]
      rw [Set.indicator_of_notMem (by
          simpa [mem_preimage, mem_singleton_iff] using smul_ne_zero
            (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne') hξ₁_ne),
        Set.indicator_of_notMem (by
          rw [mem_preimage, mem_singleton_iff,
            show Real.exp 1 • ξ₁ + (Real.exp 1 - 1) • ξ₁ = (2 * Real.exp 1 - 1) • ξ₁ by
              rw [← add_smul]; ring_nf]
          exact smul_ne_zero (by linarith [Real.one_le_exp zero_le_one]) hξ₁_ne)]
      simp
    rw [hμ0, hν0] at h0; norm_num at h0
  exact ⟨hXnom_traj, hXgui_traj, hpos_dist, hmain.1.trans_eq hrhs_eq, hmain.2⟩

end

end Papers.arxiv_2609_38133
