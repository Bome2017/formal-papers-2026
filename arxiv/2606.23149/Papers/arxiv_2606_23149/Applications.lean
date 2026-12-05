module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Massas, Michael Margaliot, "On the gain
   of entrainment in stable linear control systems with a nonlinear output", arXiv:2606.23149,
   https://arxiv.org/abs/2606.23149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2606_23149.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Papers.arxiv_2606_23149.QuadraticAndFrequency
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Applications: RLC Circuit Energy and Pharmacodynamic Transit Model (`arXiv:2606.23149`)

This module formalizes Section III of:
* Ram Massas and Michael Margaliot, *"On the gain of entrainment in stable linear control systems
  with a nonlinear output"*, `arXiv:2606.23149`.

## Main definitions and results

### Section III-A: Electromagnetic Energy in an RLC Circuit
* `rlcA`, `rlcB`, `rlcQ`: state-space matrices (Eq. (22)) and stored
  electromagnetic energy weight matrix $Q = \mathrm{diag}(1/(2C), L/2)$ for the series RLC circuit.
* `rlcResonanceFreq`, `rlcZ`, `rlcSinusoidalGOE`: resonance frequency $\omega_0 = 1/\sqrt{LC}$,
  frequency factor $z(\omega)$, and explicit sinusoidal GOE formula (Eq. (24)).
* `isHurwitzStable_rlcA`, `isSymm_rlcQ`, `posDef_rlcQ`, `strictConvexOn_rlcEnergy`,
  `rlc_gainOfEntrainment_nonneg`, `rlc_gainOfEntrainment_pos`: Hurwitz stability, strict convexity
  of the stored energy, and strict positivity of GOE for any nonconstant periodic orbit.
* `transferMatrix_rlc`, `freqGainMatrix_rlc`, `rlc_gainOfEntrainment_forms_eq`: explicit transfer
  function $G(s)$, frequency-domain gain $H(\omega)$, and equivalence of the two forms in Eq. (24).
* `rlcSinusoidalGOE_pos`, `rlcSinusoidalGOE_scale_amplitude`,
  `tendsto_rlcSinusoidalGOE_atTop_zero`, `rlcSinusoidalGOE_lt_resonance_of_gt`,
  `exists_freq_lt_resonance_gt_rlcSinusoidalGOE`, `rlc_maximizer_lt_resonanceFreq`: the three
  analytical properties of the RLC sinusoidal GOE, including $\omega^* < \omega_0$.
* `rlc_example_resonanceFreq`, `rlc_example_equilibrium`, `rlc_example_equilibrium_energy`:
  numerical example $R = 1$, $C = 2$, $L = 3$, $\bar v = 1$.

### Section III-B: Drug Response in Pharmacodynamics
* `tcmA`, `tcmB`, `emaxOutput`, `nonnegOrthant`: transit compartmental model (Eq. (25)) and
  $\mathrm{E}_{\max}$ pharmacodynamic output (Eq. (26)) on the nonnegative orthant.
* `tcm_ode_equations`, `isMetzler_tcmA`, `blockTriangular_tcmA`, `charpoly_tcmA`,
  `isHurwitzStable_tcmA`, `equilibrium_tcm`: compartment ODE equations, Metzler property, lower
  triangularity, characteristic polynomial $(X + k)^{n+1}$, Hurwitz stability, and equilibrium.
* `tcm_periodicOrbit_nonneg`, `tcm_avgEquilibrium_nonneg`: nonnegativity of entrained periodic
  orbits and averaged equilibria under nonnegative drug inputs.
* `strictConcaveOn_Ici_emaxScalar`, `concaveOn_nonnegOrthant_emaxOutput`,
  `tcm_emax_gainOfEntrainment_nonpos`, `tcm_emax_gainOfEntrainment_neg`: concavity of the
  $\mathrm{E}_{\max}$ output and nonpositivity (strict negativity for nonconstant last compartment)
  of the gain of entrainment.
* `tcm_example_equilibrium`, `tcm_example_equilibrium_output`: numerical example $n = 2$ (three
  compartments), $k = 2$, $\mathrm{E}_{\max} = \mathrm{EC}_{50} = 1$, $\bar v = 1$.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix Real Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2606_23149

private lemma exists_mem_Icc_periodic {α : Type*} {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T) (t : ℝ) :
    ∃ s ∈ Set.Icc 0 T, f s = f t := by
  refine ⟨t - ⌊t / T⌋ • T, ⟨?_, ?_⟩, ?_⟩
  · rw [zsmul_eq_mul, sub_nonneg]
    exact (le_div_iff₀ hT).1 (Int.floor_le (t / T))
  · rw [zsmul_eq_mul, sub_le_iff_le_add]
    have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))
    linarith
  · simpa [sub_eq_add_neg, ← neg_zsmul] using hper.zsmul (-⌊t / T⌋) t

/-! ### Section III-A: Electromagnetic Energy in an RLC Circuit -/

section RLCCircuit

/-- State matrix $A$ of the series RLC circuit with state $x = [q, i]^\top$
(Eq. (22)). -/
noncomputable def rlcA (R L C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1 / (L * C), -R / L]

theorem rlcA_def (R L C : ℝ) :
    rlcA R L C = !![0, 1; -1 / (L * C), -R / L] := by
  rfl

@[simp]
theorem rlcA_0_0 (R L C : ℝ) : rlcA R L C 0 0 = 0 := by rfl

@[simp]
theorem rlcA_0_1 (R L C : ℝ) : rlcA R L C 0 1 = 1 := by rfl

@[simp]
theorem rlcA_1_0 (R L C : ℝ) : rlcA R L C 1 0 = -1 / (L * C) := by rfl

@[simp]
theorem rlcA_1_1 (R L C : ℝ) : rlcA R L C 1 1 = -R / L := by rfl

/-- Input matrix $B$ of the series RLC circuit (Eq. (22)). -/
noncomputable def rlcB (L : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1 / L]

theorem rlcB_def (L : ℝ) :
    rlcB L = !![0; 1 / L] := by
  rfl

@[simp]
theorem rlcB_0_0 (L : ℝ) : rlcB L 0 0 = 0 := by rfl

@[simp]
theorem rlcB_1_0 (L : ℝ) : rlcB L 1 0 = 1 / L := by rfl

/-- Energy weight matrix $Q = \mathrm{diag}(1/(2C), L/2)$ for stored electromagnetic energy
$y = x^\top Q x = \frac{q^2}{2C} + \frac{L i^2}{2}$. -/
noncomputable def rlcQ (L C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (2 * C), 0; 0, L / 2]

theorem rlcQ_def (L C : ℝ) :
    rlcQ L C = !![1 / (2 * C), 0; 0, L / 2] := by
  rfl

@[simp]
theorem rlcQ_0_0 (L C : ℝ) : rlcQ L C 0 0 = 1 / (2 * C) := by rfl

@[simp]
theorem rlcQ_0_1 (L C : ℝ) : rlcQ L C 0 1 = 0 := by rfl

@[simp]
theorem rlcQ_1_0 (L C : ℝ) : rlcQ L C 1 0 = 0 := by rfl

@[simp]
theorem rlcQ_1_1 (L C : ℝ) : rlcQ L C 1 1 = L / 2 := by rfl

/-- Resonance frequency $\omega_0 := 1 / \sqrt{LC}$ of the series RLC circuit. -/
noncomputable def rlcResonanceFreq (L C : ℝ) : ℝ :=
  1 / Real.sqrt (L * C)

theorem rlcResonanceFreq_def (L C : ℝ) :
    rlcResonanceFreq L C = 1 / Real.sqrt (L * C) := by
  rfl

theorem rlcResonanceFreq_pos {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    0 < rlcResonanceFreq L C := by
  rw [rlcResonanceFreq_def]
  exact div_pos one_pos (Real.sqrt_pos.2 (mul_pos hL hC))

theorem rlcResonanceFreq_sq {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    rlcResonanceFreq L C ^ 2 = 1 / (L * C) := by
  rw [rlcResonanceFreq_def, div_pow, one_pow, Real.sq_sqrt (mul_pos hL hC).le]

/-- Frequency-dependent denominator factor
$z(\omega) := \frac{C^2}{(1 - CL\omega^2)^2 + (CR\omega)^2}$. -/
noncomputable def rlcZ (R L C ω : ℝ) : ℝ :=
  C ^ 2 / ((1 - C * L * ω ^ 2) ^ 2 + (C * R * ω) ^ 2)

theorem rlcZ_def (R L C ω : ℝ) :
    rlcZ R L C ω = C ^ 2 / ((1 - C * L * ω ^ 2) ^ 2 + (C * R * ω) ^ 2) := by
  rfl

/-- Explicit sinusoidal gain of entrainment for the series RLC circuit
(Eq. (24)):
$$\mathrm{GOE}(v) = \frac{c^2}{4}\frac{L + \frac{1}{C\omega^2}}{R^2 + \left(L\omega -
\frac{1}{C\omega}\right)^2}.$$ -/
noncomputable def rlcSinusoidalGOE (R L C c ω : ℝ) : ℝ :=
  (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) / (R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2)

theorem rlcSinusoidalGOE_def (R L C c ω : ℝ) :
    rlcSinusoidalGOE R L C c ω =
      (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) / (R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2) := by
  rfl

/-- The series RLC state matrix $A$ is Hurwitz stable whenever $R, L, C > 0$. -/
theorem isHurwitzStable_rlcA {R L C : ℝ} (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) :
    (rlcA R L C).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  constructor
  · rw [Matrix.trace_fin_two, rlcA_0_0, rlcA_1_1, zero_add]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hR) hL
  · rw [Matrix.det_fin_two, rlcA_0_0, rlcA_0_1, rlcA_1_0, rlcA_1_1]
    have hdet : (0 : ℝ) * (-R / L) - 1 * (-1 / (L * C)) = 1 / (L * C) := by ring
    rw [hdet]
    exact div_pos one_pos (mul_pos hL hC)

/-- The RLC stored-energy matrix $Q$ is symmetric. -/
theorem isSymm_rlcQ (L C : ℝ) : (rlcQ L C).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rlcQ_def]

/-- Explicit coordinate formula for the stored electromagnetic energy $x^\top Q x$. -/
theorem quadOutput_rlcQ (L C : ℝ) (x : Fin 2 → ℝ) :
    quadOutput (rlcQ L C) x = x 0 ^ 2 / (2 * C) + L * x 1 ^ 2 / 2 := by
  simp only [quadOutput_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    rlcQ_0_0, rlcQ_0_1, rlcQ_1_0, rlcQ_1_1]
  ring

/-- The stored electromagnetic energy $x^\top Q x$ is strictly positive for all nonzero states
when $L, C > 0$. -/
theorem quadOutput_rlcQ_pos {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < quadOutput (rlcQ L C) x := by
  rw [quadOutput_rlcQ]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h1 : 0 ≤ x 0 ^ 2 / (2 * C) := by positivity
  have h2 : 0 ≤ L * x 1 ^ 2 / 2 := by positivity
  rcases hne with h0 | h1'
  · have hpos : 0 < x 0 ^ 2 / (2 * C) := div_pos (sq_pos_of_ne_zero h0) (by positivity)
    linarith
  · have hpos : 0 < L * x 1 ^ 2 / 2 := by positivity
    linarith

/-- The RLC stored-energy matrix $Q$ is positive definite whenever $L, C > 0$. -/
theorem posDef_rlcQ {L C : ℝ} (hL : 0 < L) (hC : 0 < C) : (rlcQ L C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact isSymm_rlcQ L C, fun x hx ↦ ?_⟩
  simpa only [star_trivial, quadOutput_apply] using quadOutput_rlcQ_pos hL hC x hx

/-- The RLC stored electromagnetic energy $h(x) = x^\top Q x$ is strictly convex on
$\mathbb R^2$. -/
theorem strictConvexOn_rlcEnergy {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    StrictConvexOn ℝ Set.univ (quadOutput (rlcQ L C)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : a * quadOutput (rlcQ L C) x + b * quadOutput (rlcQ L C) y -
      quadOutput (rlcQ L C) (a • x + b • y) = a * b * quadOutput (rlcQ L C) (x - y) := by
    simp only [quadOutput_rlcQ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  have hpos : 0 < a * b * quadOutput (rlcQ L C) (x - y) :=
    mul_pos (mul_pos ha hb) (quadOutput_rlcQ_pos hL hC (x - y) (sub_ne_zero.2 hxy))
  simpa only [smul_eq_mul] using sub_pos.1 (hdiff.symm ▸ hpos)

/-- The RLC stored electromagnetic energy is strictly convex on the controllable subspace. -/
theorem strictConvexOn_rlcEnergy_reachableSubmodule {R L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    StrictConvexOn ℝ (Matrix.reachableSubmodule (rlcA R L C) (rlcB L) : Set (Fin 2 → ℝ))
      (quadOutput (rlcQ L C)) :=
  (strictConvexOn_rlcEnergy hL hC).subset (Set.subset_univ _)
    (Matrix.reachableSubmodule (rlcA R L C) (rlcB L)).convex

private lemma rlc_gainOfEntrainment_eq_timeAverage {R L C T : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hT : 0 < T)
    {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit (rlcA R L C) (rlcB L) T v γ)
    (hv : IntervalIntegrable v volume 0 T) :
    gainOfEntrainment (rlcA R L C) (rlcB L) (quadOutput (rlcQ L C)) T v γ =
      timeAverage T (fun t ↦
        quadOutput (rlcQ L C) (γ t - avgEquilibrium (rlcA R L C) (rlcB L) T v)) := by
  let e := avgEquilibrium (rlcA R L C) (rlcB L) T v
  have havg : timeAverage T γ = e :=
    lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium (isHurwitzStable_rlcA hR hL hC) hγ hv
  have hpt : ∀ t : ℝ,
      quadOutput (rlcQ L C) (γ t) =
        quadOutput (rlcQ L C) e +
          dotProduct (2 • (rlcQ L C).mulVec e) (γ t - e) +
          quadOutput (rlcQ L C) (γ t - e) := by
    intro t
    simp only [quadOutput_rlcQ, dotProduct, Matrix.mulVec, Pi.smul_apply, Pi.sub_apply,
      Fin.sum_univ_two, rlcQ_0_0, rlcQ_0_1, rlcQ_1_0, rlcQ_1_1]
    ring
  have hdiff_cont : Continuous (fun t ↦ γ t - e) := hγ.continuous.sub continuous_const
  have hlin_cont : Continuous (fun t ↦ dotProduct (2 • (rlcQ L C).mulVec e) (γ t - e)) := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact (continuous_const.mul ((continuous_apply 0).comp hdiff_cont)).add
      (continuous_const.mul ((continuous_apply 1).comp hdiff_cont))
  have hquad_cont : Continuous (fun t ↦ quadOutput (rlcQ L C) (γ t - e)) := by
    simp only [quadOutput_rlcQ]
    exact (((continuous_apply 0).comp hdiff_cont).pow 2 |>.div_const _).add
      ((continuous_const.mul (((continuous_apply 1).comp hdiff_cont).pow 2)).div_const _)
  have hlin_zero : timeAverage T (fun t ↦ dotProduct (2 • (rlcQ L C).mulVec e) (γ t - e)) = 0 := by
    rw [← dotProduct_timeAverage _ T (hdiff_cont.intervalIntegrable 0 T)]
    have hsub : timeAverage T (fun t ↦ γ t - e) = 0 := by
      change timeAverage T (γ - fun _ ↦ e) = 0
      rw [timeAverage_sub (hγ.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T),
        timeAverage_const hT.ne', havg, sub_self]
    rw [hsub, dotProduct_zero]
  rw [gainOfEntrainment_def]
  let f₀ : ℝ → ℝ := fun _ ↦ quadOutput (rlcQ L C) e
  let f₁ : ℝ → ℝ := fun t ↦ dotProduct (2 • (rlcQ L C).mulVec e) (γ t - e)
  let f₂ : ℝ → ℝ := fun t ↦ quadOutput (rlcQ L C) (γ t - e)
  have hf₀_int : IntervalIntegrable f₀ volume 0 T := continuous_const.intervalIntegrable 0 T
  have hf₁_int : IntervalIntegrable f₁ volume 0 T := hlin_cont.intervalIntegrable 0 T
  have hf₂_int : IntervalIntegrable f₂ volume 0 T := hquad_cont.intervalIntegrable 0 T
  have hadd_int : IntervalIntegrable (f₀ + f₁) volume 0 T := hf₀_int.add hf₁_int
  have hfun : (fun t ↦ quadOutput (rlcQ L C) (γ t)) = (f₀ + f₁) + f₂ := by
    funext t
    exact hpt t
  rw [hfun, timeAverage_add hadd_int hf₂_int, timeAverage_add hf₀_int hf₁_int]
  have hf₀_avg : timeAverage T f₀ = quadOutput (rlcQ L C) e := timeAverage_const hT.ne' _
  have hf₁_avg : timeAverage T f₁ = 0 := hlin_zero
  rw [hf₀_avg, hf₁_avg, add_zero, add_sub_cancel_left]

/-- In the series RLC circuit with $R, L, C > 0$, the stored-energy gain of entrainment is always
nonnegative for any $T$-periodic entrained orbit. -/
theorem rlc_gainOfEntrainment_nonneg {R L C T : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hT : 0 < T)
    {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit (rlcA R L C) (rlcB L) T v γ)
    (hv : IntervalIntegrable v volume 0 T) :
    0 ≤ gainOfEntrainment (rlcA R L C) (rlcB L) (quadOutput (rlcQ L C)) T v γ := by
  rw [rlc_gainOfEntrainment_eq_timeAverage hR hL hC hT hγ hv, timeAverage_real_eq]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t _ ↦ ?_)
  rw [quadOutput_rlcQ]
  positivity

/-- In the series RLC circuit with $R, L, C > 0$, any $T$-periodic control generating a nonconstant
periodic orbit $\gamma^v$ yields strictly positive gain of entrainment $\mathrm{GOE}(v) > 0$. -/
theorem rlc_gainOfEntrainment_pos {R L C T : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hT : 0 < T)
    {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit (rlcA R L C) (rlcB L) T v γ)
    (hv : IntervalIntegrable v volume 0 T)
    (hnc : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) :
    0 < gainOfEntrainment (rlcA R L C) (rlcB L) (quadOutput (rlcQ L C)) T v γ := by
  let e := avgEquilibrium (rlcA R L C) (rlcB L) T v
  rw [rlc_gainOfEntrainment_eq_timeAverage hR hL hC hT hγ hv, timeAverage_real_eq]
  refine mul_pos (by positivity) ?_
  let f : ℝ → ℝ := fun t ↦ quadOutput (rlcQ L C) (γ t - e)
  have hdiff_cont : Continuous (fun t ↦ γ t - e) := hγ.continuous.sub continuous_const
  have hf_cont : Continuous f := by
    simp only [f, quadOutput_rlcQ]
    exact (((continuous_apply 0).comp hdiff_cont).pow 2 |>.div_const _).add
      ((continuous_const.mul (((continuous_apply 1).comp hdiff_cont).pow 2)).div_const _)
  have hne : ∃ t : ℝ, γ t ≠ e := by
    obtain ⟨t₁, t₂, h12⟩ := hnc
    by_cases h1 : γ t₁ = e
    · exact ⟨t₂, fun h2 ↦ h12 (h1.trans h2.symm)⟩
    · exact ⟨t₁, h1⟩
  obtain ⟨t₁, ht₁⟩ := hne
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_mem_Icc_periodic hT hγ.periodic t₁
  have hf_pos : 0 < f t₀ := by
    refine quadOutput_rlcQ_pos hL hC (γ t₀ - e) (sub_ne_zero.2 ?_)
    rwa [ht₀_eq]
  exact intervalIntegral.integral_pos hT hf_cont.continuousOn
    (fun t _ ↦ by rw [quadOutput_rlcQ]; positivity) ⟨t₀, ht₀_mem, hf_pos⟩

/-- The RLC transfer-function denominator $CLs^2 + CRs + 1$ never vanishes on the imaginary axis
$s = \mathrm{i}\omega$ ($\omega \in \mathbb R$) when $R, C > 0$. -/
theorem rlc_charpoly_eval_I_mul_ne_zero {R L C : ℝ}
    (hR : 0 < R) (hC : 0 < C) (ω : ℝ) :
    (C : ℂ) * (L : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (C : ℂ) * (R : ℂ) * (Complex.I * (ω : ℂ)) + 1 ≠ 0 := by
  intro h
  have hre : ((C : ℂ) * (L : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (C : ℂ) * (R : ℂ) * (Complex.I * (ω : ℂ)) + 1).re = 0 := by
    rw [h, Complex.zero_re]
  have him : ((C : ℂ) * (L : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (C : ℂ) * (R : ℂ) * (Complex.I * (ω : ℂ)) + 1).im = 0 := by
    rw [h, Complex.zero_im]
  simp only [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.one_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im] at hre him
  have hω : ω = 0 := by
    have : C * R * ω = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (mul_pos hC hR).ne'
  subst hω
  linarith

/-- Explicit input-to-state transfer function of the series RLC circuit:
$$G(s) = \frac{C}{CLs^2 + CRs + 1}\begin{bmatrix} 1 \\ s \end{bmatrix}.$$ -/
theorem transferMatrix_rlc {R L C : ℝ} (hL : 0 < L) (hC : 0 < C) {s : ℂ}
    (hden : (C : ℂ) * (L : ℂ) * s ^ 2 + (C : ℂ) * (R : ℂ) * s + 1 ≠ 0) :
    transferMatrix (rlcA R L C) (rlcB L) s 0 0 =
        (C : ℂ) / ((C : ℂ) * (L : ℂ) * s ^ 2 + (C : ℂ) * (R : ℂ) * s + 1) ∧
      transferMatrix (rlcA R L C) (rlcB L) s 1 0 =
        (C : ℂ) * s / ((C : ℂ) * (L : ℂ) * s ^ 2 + (C : ℂ) * (R : ℂ) * s + 1) := by
  let D : ℂ := (C : ℂ) * (L : ℂ) * s ^ 2 + (C : ℂ) * (R : ℂ) * s + 1
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (rlcA R L C).map Complex.ofRealHom
  let G : Matrix (Fin 2) (Fin 1) ℂ := !![(C : ℂ) / D; (C : ℂ) * s / D]
  have hD : D ≠ 0 := hden
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  have hof : ∀ x : ℝ, Complex.ofRealHom x = (x : ℂ) := fun _ ↦ rfl
  have hM_det : M.det = D / ((L : ℂ) * (C : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp only [M, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      rlcA_0_0, rlcA_0_1, rlcA_1_0, rlcA_1_1, hof, smul_eq_mul, Fin.isValue, Fin.zero_ne_one,
      Fin.zero_ne_one.symm, ↓reduceIte, mul_one, mul_zero, zero_sub]
    push_cast
    field_simp [hL_ne, hC_ne]
    ring
  have hM_unit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, hM_det]
    exact div_ne_zero hden (mul_ne_zero hL_ne hC_ne)
  have hMG : M * G = (rlcB L).map Complex.ofRealHom := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (M * G) 0 0 = ((rlcB L).map Complex.ofRealHom) 0 0
      simp only [M, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, rlcA_0_0, rlcA_0_1, rlcB_0_0, hof,
        smul_eq_mul, Fin.isValue, Fin.zero_ne_one, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      field_simp [hD]
      ring
    · change (M * G) 1 0 = ((rlcB L).map Complex.ofRealHom) 1 0
      simp only [M, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, rlcA_1_0, rlcA_1_1, rlcB_1_0, hof,
        smul_eq_mul, Fin.isValue, Fin.zero_ne_one.symm, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      field_simp [hL_ne, hC_ne, hD]
      dsimp only [D]
      ring
  have hEq : transferMatrix (rlcA R L C) (rlcB L) s = G := by
    rw [transferMatrix_def]
    change M⁻¹ * (rlcB L).map Complex.ofRealHom = G
    rw [← hMG, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mul]
  rw [hEq]
  exact ⟨rfl, rfl⟩

/-- Explicit frequency-domain gain matrix of the series RLC circuit:
$$H(\omega) = \mathrm{Re}(G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega)) =
z(\omega)\left(\frac{1}{2C} + \omega^2\frac{L}{2}\right).$$ -/
theorem freqGainMatrix_rlc {R L C : ℝ} (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (ω : ℝ) :
    freqGainMatrix (rlcA R L C) (rlcB L) (rlcQ L C) ω 0 0 =
      rlcZ R L C ω * (1 / (2 * C) + ω ^ 2 * (L / 2)) := by
  have hden := rlc_charpoly_eval_I_mul_ne_zero (L := L) hR hC ω
  obtain ⟨hG0, hG1⟩ := transferMatrix_rlc hL hC hden
  let D : ℂ := (C : ℂ) * (L : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
    (C : ℂ) * (R : ℂ) * (Complex.I * (ω : ℂ)) + 1
  have hD_re : D.re = 1 - C * L * ω ^ 2 := by
    simp only [D, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.one_im]
    ring
  have hD_im : D.im = C * R * ω := by
    simp only [D, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.one_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im]
    ring
  have hD_normSq : Complex.normSq D = (1 - C * L * ω ^ 2) ^ 2 + (C * R * ω) ^ 2 := by
    rw [Complex.normSq_apply, hD_re, hD_im]
    ring
  have hstar_div : (star ((C : ℂ) / D) * ((C : ℂ) / D)).re = rlcZ R L C ω := by
    have h1 : star ((C : ℂ) / D) * ((C : ℂ) / D) =
        ((Complex.normSq ((C : ℂ) / D) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [h1, Complex.ofReal_re, map_div₀, Complex.normSq_ofReal, hD_normSq, rlcZ_def]
    ring
  have hstar_div_s :
      (star ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) *
        ((C : ℂ) * (Complex.I * (ω : ℂ)) / D)).re = ω ^ 2 * rlcZ R L C ω := by
    have h1 : star ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) *
        ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) =
        ((Complex.normSq ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [h1, Complex.ofReal_re, map_div₀, map_mul, map_mul, Complex.normSq_ofReal,
      Complex.normSq_I, Complex.normSq_ofReal, hD_normSq, rlcZ_def]
    ring
  rw [freqGainMatrix_def, complexMatrixRe_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Fin.sum_univ_two,
    rlcQ_0_0, rlcQ_0_1, rlcQ_1_0, rlcQ_1_1, map_zero, mul_zero, add_zero, zero_add]
  rw [hG0, hG1]
  have hre0 :
      (star ((C : ℂ) / D) * ((1 / (2 * C) : ℝ) : ℂ) * ((C : ℂ) / D)).re =
        (1 / (2 * C)) * rlcZ R L C ω := by
    have : star ((C : ℂ) / D) * ((1 / (2 * C) : ℝ) : ℂ) * ((C : ℂ) / D) =
        ((1 / (2 * C) : ℝ) : ℂ) * (star ((C : ℂ) / D) * ((C : ℂ) / D)) := by ring
    rw [this, Complex.re_ofReal_mul, hstar_div]
  have hre1 :
      (star ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) * ((L / 2 : ℝ) : ℂ) *
        ((C : ℂ) * (Complex.I * (ω : ℂ)) / D)).re =
        (L / 2) * (ω ^ 2 * rlcZ R L C ω) := by
    have : star ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) * ((L / 2 : ℝ) : ℂ) *
        ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) =
        ((L / 2 : ℝ) : ℂ) * (star ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) *
          ((C : ℂ) * (Complex.I * (ω : ℂ)) / D)) := by ring
    rw [this, Complex.re_ofReal_mul, hstar_div_s]
  rw [Complex.add_re]
  change (star ((C : ℂ) / D) * ((1 / (2 * C) : ℝ) : ℂ) * ((C : ℂ) / D)).re +
    (star ((C : ℂ) * (Complex.I * (ω : ℂ)) / D) * ((L / 2 : ℝ) : ℂ) *
      ((C : ℂ) * (Complex.I * (ω : ℂ)) / D)).re = _
  rw [hre0, hre1]
  ring

/-- **Eq. (24)**: equivalence of the frequency-domain gain representation, the
$z(\omega)$ formula, and the closed-form sinusoidal GOE expression for the series RLC circuit. -/
theorem rlc_gainOfEntrainment_forms_eq {R L C ω : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hω : 0 < ω) (c : ℝ) :
    (1 / 2) * c ^ 2 * freqGainMatrix (rlcA R L C) (rlcB L) (rlcQ L C) ω 0 0 =
        c ^ 2 * rlcZ R L C ω * (1 / (4 * C) + L * ω ^ 2 / 4) ∧
      c ^ 2 * rlcZ R L C ω * (1 / (4 * C) + L * ω ^ 2 / 4) =
        rlcSinusoidalGOE R L C c ω := by
  constructor
  · rw [freqGainMatrix_rlc hR hL hC ω]
    ring
  · rw [rlcZ_def, rlcSinusoidalGOE_def]
    have hden1 : (1 - C * L * ω ^ 2) ^ 2 + (C * R * ω) ^ 2 ≠ 0 := by
      have : 0 < (C * R * ω) ^ 2 := by positivity
      have : 0 ≤ (1 - C * L * ω ^ 2) ^ 2 := sq_nonneg _
      linarith
    have hden2 : R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2 ≠ 0 := by
      have : 0 < R ^ 2 := by positivity
      have : 0 ≤ (L * ω - 1 / (C * ω)) ^ 2 := sq_nonneg _
      linarith
    field_simp [hC.ne', hω.ne', hden1, hden2]
    ring

/-- **Eq. (24) via Proposition 9**: for the sinusoidal voltage control
$v(t) = \bar v + c \sin(\omega t + \phi)$ of period $T = 2\pi/\omega$, the gain of entrainment of
the series RLC circuit equals `rlcSinusoidalGOE R L C c ω`. -/
theorem rlc_sinusoidal_gainOfEntrainment_eq {R L C ω : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hω : 0 < ω) (vBar c φ : ℝ) :
    gainOfEntrainment (rlcA R L C) (rlcB L) (quadOutput (rlcQ L C)) (2 * Real.pi / ω)
      (harmonicControl ![vBar] {1} ω (fun _ ↦ ![c]) (fun _ ↦ φ))
      (harmonicOrbit (rlcA R L C) (rlcB L) ![vBar] {1} ω (fun _ ↦ ![c]) (fun _ ↦ φ)) =
      rlcSinusoidalGOE R L C c ω := by
  rw [prop_9_gainOfEntrainment_harmonicControl (isHurwitzStable_rlcA hR hL hC) (rlcB L)
    (isSymm_rlcQ L C) ![vBar] {1} (by simp) hω (fun _ ↦ ![c]) (fun _ ↦ φ)]
  simp only [Finset.sum_singleton, Nat.cast_one, one_mul, dotProduct, Matrix.mulVec,
    Fin.sum_univ_one, Matrix.cons_val_zero]
  have hforms := rlc_gainOfEntrainment_forms_eq hR hL hC hω c
  calc (1 / 2 : ℝ) * (c * (freqGainMatrix (rlcA R L C) (rlcB L) (rlcQ L C) ω 0 0 * c))
      = (1 / 2) * c ^ 2 * freqGainMatrix (rlcA R L C) (rlcB L) (rlcQ L C) ω 0 0 := by ring
    _ = rlcSinusoidalGOE R L C c ω := hforms.1.trans hforms.2

/-- First analytical property of the RLC sinusoidal GOE: $\mathrm{GOE}(v) > 0$ whenever $c \ne 0$
and $R, L, C, \omega > 0$. -/
theorem rlcSinusoidalGOE_pos {R L C c ω : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hω : 0 < ω) (hc : c ≠ 0) :
    0 < rlcSinusoidalGOE R L C c ω := by
  rw [rlcSinusoidalGOE_def]
  have hc2 : 0 < c ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hc) (by norm_num)
  have hnum : 0 < L + 1 / (C * ω ^ 2) := add_pos hL (div_pos one_pos (by positivity))
  have hden : 0 < R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)
  exact div_pos (mul_pos hc2 hnum) hden

/-- First analytical property of the RLC sinusoidal GOE: quadratic scaling in the sinusoidal
amplitude $c$. -/
theorem rlcSinusoidalGOE_scale_amplitude (R L C a c ω : ℝ) :
    rlcSinusoidalGOE R L C (a * c) ω = a ^ 2 * rlcSinusoidalGOE R L C c ω := by
  rw [rlcSinusoidalGOE_def, rlcSinusoidalGOE_def]
  ring

/-- Second analytical property of the RLC sinusoidal GOE: $\mathrm{GOE}(v) \to 0$ as
$\omega \to \infty$ (high-frequency filtering). -/
theorem tendsto_rlcSinusoidalGOE_atTop_zero {R L C : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (c : ℝ) :
    Tendsto (fun ω : ℝ ↦ rlcSinusoidalGOE R L C c ω) atTop (𝓝 0) := by
  let M : ℝ := (c ^ 2 / 4) * (L + 1 / C) / (L ^ 2 / 4)
  have hlim : Tendsto (fun ω : ℝ ↦ M / ω ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun ω : ℝ ↦ ω ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hinv : Tendsto (fun ω : ℝ ↦ (ω ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    simpa [div_eq_mul_inv] using hinv.const_mul M
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    rw [rlcSinusoidalGOE_def]
    positivity
  · let ω₁ : ℝ := max 1 (Real.sqrt (2 / (L * C)))
    filter_upwards [eventually_ge_atTop ω₁] with ω hω
    have hω1 : 1 ≤ ω := le_trans (le_max_left _ _) hω
    have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
    have hω_sq_ge : 2 / (L * C) ≤ ω ^ 2 := by
      have hsq := le_trans (le_max_right 1 (Real.sqrt (2 / (L * C)))) hω
      have hnonneg : 0 ≤ 2 / (L * C) := by positivity
      calc 2 / (L * C) = (Real.sqrt (2 / (L * C))) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ ≤ ω ^ 2 := by nlinarith [Real.sqrt_nonneg (2 / (L * C))]
    have hnum_le : L + 1 / (C * ω ^ 2) ≤ L + 1 / C := by
      have h1 : 1 / (C * ω ^ 2) ≤ 1 / C := by
        refine one_div_le_one_div_of_le hC ?_
        have hsq1 : 1 ≤ ω ^ 2 := by nlinarith
        nlinarith
      linarith
    have hdiff_ge : (L / 2) * ω ≤ L * ω - 1 / (C * ω) := by
      have hLC : 1 / (C * ω) ≤ (L / 2) * ω := by
        rw [div_le_iff₀ (mul_pos hC hω_pos)]
        have : 2 ≤ ω ^ 2 * (L * C) := (div_le_iff₀ (mul_pos hL hC)).1 hω_sq_ge
        nlinarith
      linarith
    have hden_ge : (L ^ 2 / 4) * ω ^ 2 ≤ R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2 := by
      have hsq : ((L / 2) * ω) ^ 2 ≤ (L * ω - 1 / (C * ω)) ^ 2 := by
        nlinarith [mul_pos (half_pos hL) hω_pos]
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      linarith [show ((L / 2) * ω) ^ 2 = (L ^ 2 / 4) * ω ^ 2 by ring]
    rw [rlcSinusoidalGOE_def]
    have hnum_mul : (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) ≤ (c ^ 2 / 4) * (L + 1 / C) :=
      mul_le_mul_of_nonneg_left hnum_le (by positivity)
    have hden_pos : 0 < (L ^ 2 / 4) * ω ^ 2 := by positivity
    calc (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) / (R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2)
        ≤ (c ^ 2 / 4) * (L + 1 / C) / ((L ^ 2 / 4) * ω ^ 2) :=
          div_le_div₀ (by positivity) hnum_mul hden_pos hden_ge
      _ = M / ω ^ 2 := by simp only [M, div_div]

/-- At the resonance frequency $\omega_0 = 1/\sqrt{LC}$, the RLC sinusoidal GOE evaluates to
$c^2 L / (2 R^2)$. -/
theorem rlcSinusoidalGOE_at_resonanceFreq {R L C : ℝ} (hL : 0 < L) (hC : 0 < C) (c : ℝ) :
    rlcSinusoidalGOE R L C c (rlcResonanceFreq L C) = c ^ 2 * L / (2 * R ^ 2) := by
  have hω0_pos : 0 < rlcResonanceFreq L C := rlcResonanceFreq_pos hL hC
  have hω0_sq : rlcResonanceFreq L C ^ 2 = 1 / (L * C) := rlcResonanceFreq_sq hL hC
  have hcancel : L * rlcResonanceFreq L C - 1 / (C * rlcResonanceFreq L C) = 0 := by
    have h1 : L * C * rlcResonanceFreq L C ^ 2 = 1 := by
      rw [hω0_sq]
      field_simp [hL.ne', hC.ne']
    field_simp [hC.ne', hω0_pos.ne']
    linarith
  have hinv_sq : 1 / (C * rlcResonanceFreq L C ^ 2) = L := by
    rw [hω0_sq]
    field_simp [hL.ne', hC.ne']
  rw [rlcSinusoidalGOE_def, hcancel, zero_pow two_ne_zero, add_zero, hinv_sq]
  ring

/-- For any frequency $\omega > \omega_0$ above resonance, the RLC sinusoidal GOE is strictly
smaller than its value at the resonance frequency $\omega_0$. -/
theorem rlcSinusoidalGOE_lt_resonance_of_gt {R L C c ω : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hc : c ≠ 0)
    (hω : rlcResonanceFreq L C < ω) :
    rlcSinusoidalGOE R L C c ω < rlcSinusoidalGOE R L C c (rlcResonanceFreq L C) := by
  have hω0_pos : 0 < rlcResonanceFreq L C := rlcResonanceFreq_pos hL hC
  have hω_pos : 0 < ω := lt_trans hω0_pos hω
  have hsq_lt : rlcResonanceFreq L C ^ 2 < ω ^ 2 := by nlinarith
  have hnum_lt : L + 1 / (C * ω ^ 2) < L + 1 / (C * rlcResonanceFreq L C ^ 2) := by
    have : 1 / (C * ω ^ 2) < 1 / (C * rlcResonanceFreq L C ^ 2) :=
      one_div_lt_one_div_of_lt (mul_pos hC (sq_pos_of_pos hω0_pos))
        (mul_lt_mul_of_pos_left hsq_lt hC)
    linarith
  have hnum_mul_lt :
      (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) <
        (c ^ 2 / 4) * (L + 1 / (C * rlcResonanceFreq L C ^ 2)) :=
    mul_lt_mul_of_pos_left hnum_lt (div_pos (sq_pos_of_ne_zero hc) (by norm_num))
  have hω0_sq : rlcResonanceFreq L C ^ 2 = 1 / (L * C) := rlcResonanceFreq_sq hL hC
  have hcancel : L * rlcResonanceFreq L C - 1 / (C * rlcResonanceFreq L C) = 0 := by
    have h1 : L * C * rlcResonanceFreq L C ^ 2 = 1 := by
      rw [hω0_sq]
      field_simp [hL.ne', hC.ne']
    field_simp [hC.ne', hω0_pos.ne']
    linarith
  have hden_le : R ^ 2 ≤ R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  rw [rlcSinusoidalGOE_def, rlcSinusoidalGOE_def, hcancel, zero_pow two_ne_zero, add_zero]
  calc (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) / (R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2)
      < (c ^ 2 / 4) * (L + 1 / (C * rlcResonanceFreq L C ^ 2)) /
          (R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2) :=
        div_lt_div_of_pos_right hnum_mul_lt
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
    _ ≤ (c ^ 2 / 4) * (L + 1 / (C * rlcResonanceFreq L C ^ 2)) / R ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR) hden_le

/-- There exists a positive frequency $\omega < \omega_0$ strictly below resonance at which the
RLC sinusoidal GOE strictly exceeds its value at resonance $\omega_0$. -/
theorem exists_freq_lt_resonance_gt_rlcSinusoidalGOE {R L C c : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hc : c ≠ 0) :
    ∃ ω : ℝ, 0 < ω ∧ ω < rlcResonanceFreq L C ∧
      rlcSinusoidalGOE R L C c (rlcResonanceFreq L C) < rlcSinusoidalGOE R L C c ω := by
  let δ : ℝ := min (1 / 2) (R ^ 2 * C / (4 * L))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_one : δ < 1 := by linarith
  have h1mδ_pos : 0 < 1 - δ := by linarith
  let ω : ℝ := rlcResonanceFreq L C * Real.sqrt (1 - δ)
  have hω0_pos : 0 < rlcResonanceFreq L C := rlcResonanceFreq_pos hL hC
  have hω_pos : 0 < ω := mul_pos hω0_pos (Real.sqrt_pos.2 h1mδ_pos)
  have hsqrt_lt : Real.sqrt (1 - δ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hω_lt : ω < rlcResonanceFreq L C := by
    calc ω = rlcResonanceFreq L C * Real.sqrt (1 - δ) := rfl
      _ < rlcResonanceFreq L C * 1 := mul_lt_mul_of_pos_left hsqrt_lt hω0_pos
      _ = rlcResonanceFreq L C := mul_one _
  refine ⟨ω, hω_pos, hω_lt, ?_⟩
  rw [rlcSinusoidalGOE_at_resonanceFreq hL hC c, rlcSinusoidalGOE_def]
  have hLCω2 : L * C * ω ^ 2 = 1 - δ := by
    dsimp only [ω]
    rw [mul_pow, rlcResonanceFreq_sq hL hC, Real.sq_sqrt h1mδ_pos.le]
    field_simp [hL.ne', hC.ne']
  have hden_pos : 0 < R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)
  rw [div_lt_div_iff₀ (by positivity : 0 < 2 * R ^ 2) hden_pos]
  have hδ_bound : 2 * L * δ < R ^ 2 * C := by
    have hδ_le : δ ≤ R ^ 2 * C / (4 * L) := min_le_right _ _
    have h4L : 0 < 4 * L := by positivity
    have hmul : 4 * L * δ ≤ R ^ 2 * C := by
      have := mul_le_mul_of_nonneg_left hδ_le h4L.le
      rwa [mul_div_cancel₀ _ h4L.ne'] at this
    have hpos : 0 < 2 * L * δ := by positivity
    linarith
  have hkey :
      (c ^ 2 / 4) * (L + 1 / (C * ω ^ 2)) * (2 * R ^ 2) -
        c ^ 2 * L * (R ^ 2 + (L * ω - 1 / (C * ω)) ^ 2) =
        c ^ 2 / (2 * C ^ 2 * ω ^ 2) * (1 - L * C * ω ^ 2) *
          (R ^ 2 * C - 2 * L * (1 - L * C * ω ^ 2)) := by
    field_simp [hC.ne', hω_pos.ne']
    ring
  have hpos_rhs :
      0 < c ^ 2 / (2 * C ^ 2 * ω ^ 2) * (1 - L * C * ω ^ 2) *
        (R ^ 2 * C - 2 * L * (1 - L * C * ω ^ 2)) := by
    have h1m : 1 - L * C * ω ^ 2 = δ := by linarith
    rw [h1m]
    have hc2 : 0 < c ^ 2 / (2 * C ^ 2 * ω ^ 2) :=
      div_pos (sq_pos_of_ne_zero hc) (by positivity)
    exact mul_pos (mul_pos hc2 hδ_pos) (sub_pos.2 hδ_bound)
  linarith

/-- Third analytical property of the RLC sinusoidal GOE: any frequency $\omega^*$ maximizing
$\mathrm{GOE}(v)$ over $(0, \infty)$ satisfies $\omega^* < \omega_0 := 1/\sqrt{LC}$. -/
theorem rlc_maximizer_lt_resonanceFreq {R L C c ωStar : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hc : c ≠ 0)
    (hmax : IsMaxOn (fun ω : ℝ ↦ rlcSinusoidalGOE R L C c ω) (Set.Ioi 0) ωStar) :
    ωStar < rlcResonanceFreq L C := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with hEq | hlt
  · obtain ⟨ω, hω_pos, _, hgt⟩ := exists_freq_lt_resonance_gt_rlcSinusoidalGOE hR hL hC hc
    have hle : rlcSinusoidalGOE R L C c ω ≤ rlcSinusoidalGOE R L C c ωStar := hmax hω_pos
    rw [← hEq] at hle
    linarith
  · have hlt_res := rlcSinusoidalGOE_lt_resonance_of_gt hR hL hC hc hlt
    have hle : rlcSinusoidalGOE R L C c (rlcResonanceFreq L C) ≤
        rlcSinusoidalGOE R L C c ωStar := hmax (rlcResonanceFreq_pos hL hC)
    linarith

/-- Non-vacuity and explicit location of the RLC maximizer: whenever $C R^2 < 3 L$ (for example,
in the paper's numerical circuit $R = 1, C = 2, L = 3$ where $C R^2 = 2 < 9 = 3 L$),
$\omega^* = \sqrt{(\sqrt{4 - C R^2 / L} - 1)/(LC)} \in (0, \omega_0)$ globally maximizes
`rlcSinusoidalGOE R L C c` on $(0, \infty)$. -/
theorem rlc_exists_maximizer_of_lt {R L C : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) (hα : C * R ^ 2 < 3 * L) (c : ℝ) :
    ∃ ωStar : ℝ, 0 < ωStar ∧ ωStar < rlcResonanceFreq L C ∧
      IsMaxOn (fun ω : ℝ ↦ rlcSinusoidalGOE R L C c ω) (Set.Ioi 0) ωStar := by
  let α : ℝ := C * R ^ 2 / L
  have hα_pos : 0 < α := by positivity
  have hα_lt3 : α < 3 := (div_lt_iff₀ hL).2 hα
  have h4mα : 1 < 4 - α := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt (4 - α) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hsqrt_lt2 : Real.sqrt (4 - α) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  let xStar : ℝ := Real.sqrt (4 - α) - 1
  have hxStar_pos : 0 < xStar := sub_pos.2 hsqrt_gt1
  have hxStar_lt1 : xStar < 1 := by dsimp only [xStar]; linarith
  have hxStar_sq : xStar ^ 2 + 2 * xStar + α = 3 := by
    dsimp only [xStar]
    have hsq : Real.sqrt (4 - α) ^ 2 = 4 - α := Real.sq_sqrt (by linarith)
    nlinarith
  let ωStar : ℝ := Real.sqrt (xStar / (L * C))
  have hωStar_pos : 0 < ωStar := Real.sqrt_pos.2 (div_pos hxStar_pos (mul_pos hL hC))
  have hωStar_sq : ωStar ^ 2 = xStar / (L * C) :=
    Real.sq_sqrt (div_nonneg hxStar_pos.le (mul_pos hL hC).le)
  have hωStar_lt : ωStar < rlcResonanceFreq L C := by
    have hsq_lt : ωStar ^ 2 < rlcResonanceFreq L C ^ 2 := by
      rw [hωStar_sq, rlcResonanceFreq_sq hL hC]
      exact div_lt_div_of_pos_right hxStar_lt1 (mul_pos hL hC)
    nlinarith [rlcResonanceFreq_pos hL hC]
  refine ⟨ωStar, hωStar_pos, hωStar_lt, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := hω
  have hrew : ∀ u : ℝ, 0 < u →
      rlcSinusoidalGOE R L C c u =
        (c ^ 2 * C / 4) * ((1 + L * C * u ^ 2) /
          ((1 - L * C * u ^ 2) ^ 2 + α * (L * C * u ^ 2))) := by
    intro u hu
    rw [rlcSinusoidalGOE_def]
    dsimp only [α]
    have hd1 : R ^ 2 + (L * u - 1 / (C * u)) ^ 2 ≠ 0 := by
      have : 0 < R ^ 2 := sq_pos_of_pos hR
      have : 0 ≤ (L * u - 1 / (C * u)) ^ 2 := sq_nonneg _
      linarith
    have hd2 : (1 - L * C * u ^ 2) ^ 2 + C * R ^ 2 / L * (L * C * u ^ 2) ≠ 0 := by
      have h1 : 0 < C * R ^ 2 / L * (L * C * u ^ 2) := by positivity
      have h2 : 0 ≤ (1 - L * C * u ^ 2) ^ 2 := sq_nonneg _
      linarith
    field_simp [hL.ne', hC.ne', hu.ne', hd1, hd2]
    ring
  change rlcSinusoidalGOE R L C c ω ≤ rlcSinusoidalGOE R L C c ωStar
  rw [hrew ω hω_pos, hrew ωStar hωStar_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hLCωStar : L * C * ωStar ^ 2 = xStar := by
    rw [hωStar_sq]
    field_simp [hL.ne', hC.ne']
  rw [hLCωStar]
  set x : ℝ := L * C * ω ^ 2
  have hx_pos : 0 < x := by positivity
  have hd_x : 0 < (1 - x) ^ 2 + α * x := by
    have : 0 < α * x := mul_pos hα_pos hx_pos
    have : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
    linarith
  have hd_s : 0 < (1 - xStar) ^ 2 + α * xStar := by
    have : 0 < α * xStar := mul_pos hα_pos hxStar_pos
    have : 0 ≤ (1 - xStar) ^ 2 := sq_nonneg _
    linarith
  rw [div_le_div_iff₀ hd_x hd_s]
  have hdiff :
      (1 + xStar) * ((1 - x) ^ 2 + α * x) - (1 + x) * ((1 - xStar) ^ 2 + α * xStar) =
        (x - xStar) ^ 2 * (1 + xStar) + (x - xStar) * (xStar ^ 2 + 2 * xStar + α - 3) := by
    ring
  have hzero : xStar ^ 2 + 2 * xStar + α - 3 = 0 := by linarith
  rw [hzero, mul_zero, add_zero] at hdiff
  have hnonneg : 0 ≤ (x - xStar) ^ 2 * (1 + xStar) := by positivity
  linarith

/-! #### RLC Numerical Example ($R = 1$, $C = 2$, $L = 3$, $\bar v = 1$) -/

/-- Resonance frequency in the numerical RLC example: $\omega_0 = 1/\sqrt{6}$ for $L = 3, C = 2$. -/
theorem rlc_example_resonanceFreq :
    rlcResonanceFreq 3 2 = 1 / Real.sqrt 6 := by
  rw [rlcResonanceFreq_def]
  norm_num

/-- Equilibrium state in the numerical RLC example: $e^{\bar v} = [2, 0]^\top$ for
$R = 1, L = 3, C = 2, \bar v = 1$. -/
theorem rlc_example_equilibrium :
    equilibrium (rlcA 1 3 2) (rlcB 3) ![1] = ![2, 0] := by
  have hA : IsUnit (rlcA 1 3 2).det :=
    (isHurwitzStable_rlcA (by norm_num) (by norm_num) (by norm_num)).isUnit_det
  have heq : (rlcA 1 3 2).mulVec (![2, 0] : Fin 2 → ℝ) = -((rlcB 3).mulVec ![1]) := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rlcA_def, rlcB_def]
    norm_num
  have hinv := congrArg (rlcA 1 3 2)⁻¹.mulVec heq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hinv
  rw [equilibrium_def, ← hinv]

/-- Equilibrium stored energy in the numerical RLC example: $h(e^{\bar v}) = 1$. -/
theorem rlc_example_equilibrium_energy :
    quadOutput (rlcQ 3 2) (equilibrium (rlcA 1 3 2) (rlcB 3) ![1]) = 1 := by
  rw [rlc_example_equilibrium, quadOutput_rlcQ]
  norm_num

end RLCCircuit

/-! ### Section III-B: Drug Response in Pharmacodynamics -/

section Pharmacodynamics

/-- State matrix $A$ of the $(n+1)$-compartment transit compartmental model (TCM) with rate
$k > 0$ (Eq. (25)). -/
def tcmA (n : ℕ) (k : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then -k else if i.1 = j.1 + 1 then k else 0

theorem tcmA_def (n : ℕ) (k : ℝ) :
    tcmA n k = Matrix.of fun i j ↦ if i = j then -k else if i.1 = j.1 + 1 then k else 0 := by
  rfl

@[simp]
theorem tcmA_apply (n : ℕ) (k : ℝ) (i j : Fin (n + 1)) :
    tcmA n k i j = if i = j then -k else if i.1 = j.1 + 1 then k else 0 := by
  rfl

/-- Input matrix $B = [1, 0, \dots, 0]^\top$ of the $(n+1)$-compartment TCM
(Eq. (25)). -/
def tcmB (n : ℕ) : Matrix (Fin (n + 1)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0

theorem tcmB_def (n : ℕ) :
    tcmB n = Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0 := by
  rfl

@[simp]
theorem tcmB_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin 1) :
    tcmB n i j = if i.1 = 0 then 1 else 0 := by
  rfl

/-- Pharmacodynamic $\mathrm{E}_{\max}$ output function acting on the last compartment
(Eq. (26)):
$$e(x) = \frac{\mathrm{E}_{\max} x_{n+1}}{\mathrm{EC}_{50} + x_{n+1}}.$$ -/
noncomputable def emaxOutput (n : ℕ) (Emax EC50 : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Emax * x (Fin.last n) / (EC50 + x (Fin.last n))

theorem emaxOutput_def (n : ℕ) (Emax EC50 : ℝ) (x : Fin (n + 1) → ℝ) :
    emaxOutput n Emax EC50 x = Emax * x (Fin.last n) / (EC50 + x (Fin.last n)) := by
  rfl

@[simp]
theorem emaxOutput_apply (n : ℕ) (Emax EC50 : ℝ) (x : Fin (n + 1) → ℝ) :
    emaxOutput n Emax EC50 x = Emax * x (Fin.last n) / (EC50 + x (Fin.last n)) := by
  rfl

/-- The nonnegative orthant $\mathbb R^\iota_{\ge 0} = \{x \mid \forall i,\, 0 \le x_i\}$. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (ι : Type*) :
    nonnegOrthant ι = {x | ∀ i, 0 ≤ x i} := by
  rfl

@[simp]
theorem mem_nonnegOrthant {ι : Type*} {x : ι → ℝ} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Coordinate equations of the transit compartmental model (Eq. (25)):
$\dot x_1 = u - k x_1$ and $\dot x_{i+1} = k x_i - k x_{i+1}$. -/
theorem tcm_ode_equations (n : ℕ) (k : ℝ) (x : Fin (n + 1) → ℝ) (u : Fin 1 → ℝ) :
    ((tcmA n k).mulVec x + (tcmB n).mulVec u) 0 = u 0 - k * x 0 ∧
      ∀ i : Fin n,
        ((tcmA n k).mulVec x + (tcmB n).mulVec u) i.succ =
          k * x i.castSucc - k * x i.succ := by
  constructor
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, tcmB_apply,
      Fin.val_zero, ↓reduceIte, one_mul]
    have hsum : ∑ j : Fin (n + 1), tcmA n k 0 j * x j = -k * x 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro j _ hj
        simp only [tcmA_apply, hj.symm, ↓reduceIte, Fin.val_zero, Nat.zero_ne_add_one, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    rw [hsum]
    ring
  · intro i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, tcmB_apply,
      Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
    have hne : i.castSucc ≠ i.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hsum : ∑ j : Fin (n + 1), tcmA n k i.succ j * x j =
        tcmA n k i.succ i.succ * x i.succ + tcmA n k i.succ i.castSucc * x i.castSucc := by
      have hsub : ({i.succ, i.castSucc} : Finset (Fin (n + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne.symm]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj1 : i.succ ≠ j := Ne.symm hj.1
        have hj2 : i.succ.1 ≠ j.1 + 1 := by
          intro h
          apply hj.2
          ext
          simpa using h.symm
        simp only [tcmA_apply, hj1, hj2, ↓reduceIte, zero_mul]
    rw [hsum]
    simp only [tcmA_apply, ↓reduceIte, hne.symm, Fin.val_succ, Fin.val_castSucc]
    ring

/-- The transit compartmental state matrix $A$ is Metzler (nonnegative off-diagonal entries) for
$k \ge 0$. -/
theorem isMetzler_tcmA (n : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ tcmA n k i j := by
  intro i j hij
  simp only [tcmA_apply, hij, ↓reduceIte]
  split_ifs
  · exact hk
  · exact le_rfl

/-- The transit compartmental state matrix $A$ is lower triangular. -/
theorem blockTriangular_tcmA (n : ℕ) (k : ℝ) :
    Matrix.BlockTriangular (tcmA n k) OrderDual.toDual := by
  intro i j hij
  have hlt : i < j := hij
  have hne : i ≠ j := hlt.ne
  have hval : i.1 ≠ j.1 + 1 := by omega
  simp [tcmA_apply, hne, hval]

/-- The characteristic polynomial of the $(n+1)$-compartment TCM state matrix is
$(X + k)^{n+1}$. -/
theorem charpoly_tcmA (n : ℕ) (k : ℝ) :
    (tcmA n k).charpoly = (Polynomial.X + Polynomial.C k) ^ (n + 1) := by
  have htri : Matrix.BlockTriangular (tcmA n k).charmatrix OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := hlt.ne
    have hval : i.1 ≠ j.1 + 1 := by omega
    simp [Matrix.charmatrix, tcmA_apply, hne, hval]
  rw [Matrix.charpoly, htri.det_eq_prod_diag OrderDual.toDual.injective]
  have hdiag : ∀ i : Fin (n + 1),
      (tcmA n k).charmatrix i i = Polynomial.X + Polynomial.C k := by
    intro i
    simp [Matrix.charmatrix, sub_eq_add_neg]
  simp_rw [hdiag]
  simp [Finset.prod_const, Finset.card_univ]

/-- The transit compartmental state matrix $A$ is Hurwitz stable whenever $k > 0$. -/
theorem isHurwitzStable_tcmA (n : ℕ) {k : ℝ} (hk : 0 < k) :
    (tcmA n k).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, charpoly_tcmA]
  intro z hz
  simp only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, pow_eq_zero_iff (Nat.succ_ne_zero n)] at hz
  have hz_eq : z = -(k : ℂ) := eq_neg_of_add_eq_zero_left hz
  rw [hz_eq, Complex.neg_re, Complex.ofReal_re]
  linarith

/-- Equilibrium state of the $(n+1)$-compartment TCM under a constant input $\bar v$:
every compartment equilibrates at $\bar v_0 / k$. -/
theorem equilibrium_tcm (n : ℕ) {k : ℝ} (hk : 0 < k) (vBar : Fin 1 → ℝ) :
    equilibrium (tcmA n k) (tcmB n) vBar = fun _ ↦ vBar 0 / k := by
  let e : Fin (n + 1) → ℝ := fun _ ↦ vBar 0 / k
  have hsum : (tcmA n k).mulVec e + (tcmB n).mulVec vBar = 0 := by
    obtain ⟨h0, hsucc⟩ := tcm_ode_equations n k e vBar
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [h0]
      simp only [e, Pi.zero_apply]
      field_simp [hk.ne']
      ring
    · intro j
      rw [hsucc j]
      simp [e]
  have hAe : (tcmA n k).mulVec e = -(tcmB n).mulVec vBar := eq_neg_of_add_eq_zero_left hsum
  have hunit : IsUnit (tcmA n k).det := (isHurwitzStable_tcmA n hk).isUnit_det
  have hinv := congrArg (tcmA n k)⁻¹.mulVec hAe
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hinv
  rw [equilibrium_def, ← hinv]

private lemma nonneg_of_periodic_hasDerivAt_linear {f g : ℝ → ℝ} {T k : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hper : Function.Periodic f T)
    (hderiv : ∀ t : ℝ, HasDerivAt f (g t - k * f t) t) (hg : ∀ t : ℝ, 0 ≤ g t) :
    ∀ t : ℝ, 0 ≤ f t := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt
  obtain ⟨t₀, _, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), Set.left_mem_Icc.2 hT.le⟩ hf_cont.continuousOn
  have hglobal : ∀ t : ℝ, f t₀ ≤ f t := by
    intro t
    obtain ⟨s, hs_mem, hfs⟩ := exists_mem_Icc_periodic hT hper t
    rw [← hfs]
    exact ht₀_min hs_mem
  have hloc : IsLocalMin f t₀ := Filter.Eventually.of_forall hglobal
  have hzero : g t₀ - k * f t₀ = 0 := hloc.hasDerivAt_eq_zero (hderiv t₀)
  have hf₀_nonneg : 0 ≤ f t₀ := by
    have : k * f t₀ = g t₀ := by linarith
    nlinarith [hg t₀]
  exact fun t ↦ le_trans hf₀_nonneg (hglobal t)

/-- Forward-invariance / positivity of entrained periodic orbits in the TCM: any $T$-periodic
orbit driven by a nonnegative drug input $u(t) \ge 0$ remains in the nonnegative orthant
$\mathbb R^{n+1}_{\ge 0}$ for all $t$. -/
theorem tcm_periodicOrbit_nonneg (n : ℕ) {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    {u : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin (n + 1) → ℝ)}
    (hγ : IsPeriodicOrbit (tcmA n k) (tcmB n) T u γ)
    (hu : ∀ t : ℝ, 0 ≤ u t 0) :
    ∀ t : ℝ, γ t ∈ nonnegOrthant (Fin (n + 1)) := by
  have hcoord : ∀ (m : ℕ) (hm : m < n + 1) (t : ℝ), 0 ≤ γ t ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hper0 : Function.Periodic (fun t ↦ γ t 0) T := fun t ↦ congrFun (hγ.periodic t) 0
      have hderiv0 : ∀ t : ℝ, HasDerivAt (fun s ↦ γ s 0) (u t 0 - k * γ t 0) t := by
        intro t
        have h :=
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp_hasDerivAt
            t (hγ.hasDerivAt t)
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
          (tcm_ode_equations n k (γ t) (u t)).1] using h
      exact nonneg_of_periodic_hasDerivAt_linear hk hT hper0 hderiv0 hu
    | succ m ih =>
      intro hm
      let i : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hi_succ : (⟨m + 1, hm⟩ : Fin (n + 1)) = i.succ := rfl
      have hperi : Function.Periodic (fun t ↦ γ t i.succ) T :=
        fun t ↦ congrFun (hγ.periodic t) i.succ
      have hderivi : ∀ t : ℝ,
          HasDerivAt (fun s ↦ γ s i.succ) (k * γ t i.castSucc - k * γ t i.succ) t := by
        intro t
        have h :=
          (ContinuousLinearMap.proj (R := ℝ) i.succ).hasFDerivAt.comp_hasDerivAt
            t (hγ.hasDerivAt t)
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
          (tcm_ode_equations n k (γ t) (u t)).2 i] using h
      have hg : ∀ t : ℝ, 0 ≤ k * γ t i.castSucc := fun t ↦
        mul_nonneg hk.le (ih (Nat.lt_of_succ_lt hm) t)
      rw [hi_succ]
      exact nonneg_of_periodic_hasDerivAt_linear hk hT hperi hderivi hg
  intro t i
  exact hcoord i.1 i.2 t

/-- The averaged equilibrium of the TCM under a nonnegative integrable control lies in the
nonnegative orthant $\mathbb R^{n+1}_{\ge 0}$. -/
theorem tcm_avgEquilibrium_nonneg (n : ℕ) {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    {u : ℝ → (Fin 1 → ℝ)} (hu_int : IntervalIntegrable u volume 0 T)
    (hu : ∀ t : ℝ, 0 ≤ u t 0) :
    avgEquilibrium (tcmA n k) (tcmB n) T u ∈ nonnegOrthant (Fin (n + 1)) := by
  rw [avgEquilibrium_def, equilibrium_tcm n hk]
  intro _
  rw [timeAverage_pi_apply T hu_int 0, timeAverage_real_eq]
  refine div_nonneg (mul_nonneg (by positivity) ?_) hk.le
  exact intervalIntegral.integral_nonneg hT.le fun t _ ↦ hu t

/-- The scalar $\mathrm{E}_{\max}$ response function $s \mapsto \frac{\mathrm{E}_{\max} s}
{\mathrm{EC}_{50} + s}$ is strictly concave on $[0, \infty)$ when
$\mathrm{E}_{\max}, \mathrm{EC}_{50} > 0$. -/
theorem strictConcaveOn_Ici_emaxScalar {Emax EC50 : ℝ} (hEmax : 0 < Emax) (hEC50 : 0 < EC50) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun s : ℝ ↦ Emax * s / (EC50 + s)) := by
  refine ⟨convex_Ici 0, fun s₁ hs₁ s₂ hs₂ hne a b ha hb hab ↦ ?_⟩
  have h1 : 0 < EC50 + s₁ := add_pos_of_pos_of_nonneg hEC50 hs₁
  have h2 : 0 < EC50 + s₂ := add_pos_of_pos_of_nonneg hEC50 hs₂
  have hcomb : 0 ≤ a * s₁ + b * s₂ := add_nonneg (mul_nonneg ha.le hs₁) (mul_nonneg hb.le hs₂)
  have h12 : 0 < EC50 + (a * s₁ + b * s₂) := add_pos_of_pos_of_nonneg hEC50 hcomb
  have hdiff :
      Emax * (a * s₁ + b * s₂) / (EC50 + (a * s₁ + b * s₂)) -
        (a * (Emax * s₁ / (EC50 + s₁)) + b * (Emax * s₂ / (EC50 + s₂))) =
        Emax * EC50 * a * b * (s₁ - s₂) ^ 2 /
          ((EC50 + (a * s₁ + b * s₂)) * (EC50 + s₁) * (EC50 + s₂)) := by
    have hb_eq : b = 1 - a := by linarith
    field_simp [h1.ne', h2.ne', h12.ne']
    rw [hb_eq]
    ring
  have hpos :
      0 < Emax * EC50 * a * b * (s₁ - s₂) ^ 2 /
        ((EC50 + (a * s₁ + b * s₂)) * (EC50 + s₁) * (EC50 + s₂)) :=
    div_pos
      (mul_pos (mul_pos (mul_pos (mul_pos hEmax hEC50) ha) hb)
        (sq_pos_of_ne_zero (sub_ne_zero.2 hne)))
      (mul_pos (mul_pos h12 h1) h2)
  simpa only [smul_eq_mul] using sub_pos.1 (hdiff.symm ▸ hpos)

/-- The pharmacodynamic $\mathrm{E}_{\max}$ output function is concave on the nonnegative orthant
$\mathbb R^{n+1}_{\ge 0}$ when $\mathrm{E}_{\max}, \mathrm{EC}_{50} > 0$. -/
theorem concaveOn_nonnegOrthant_emaxOutput (n : ℕ) {Emax EC50 : ℝ}
    (hEmax : 0 < Emax) (hEC50 : 0 < EC50) :
    ConcaveOn ℝ (nonnegOrthant (Fin (n + 1))) (emaxOutput n Emax EC50) := by
  have hconc := (strictConcaveOn_Ici_emaxScalar hEmax hEC50).concaveOn
  refine ⟨convex_nonnegOrthant (Fin (n + 1)), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa only [emaxOutput_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    hconc.2 (hx (Fin.last n)) (hy (Fin.last n)) ha hb hab

private lemma tcm_emax_gainOfEntrainment_eq_neg_timeAverage (n : ℕ) {k Emax EC50 T : ℝ}
    (hk : 0 < k) (hEC50 : 0 < EC50) (hT : 0 < T)
    {u : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin (n + 1) → ℝ)}
    (hγ : IsPeriodicOrbit (tcmA n k) (tcmB n) T u γ)
    (hu_int : IntervalIntegrable u volume 0 T) (hu_nonneg : ∀ t : ℝ, 0 ≤ u t 0) :
    let s₀ := avgEquilibrium (tcmA n k) (tcmB n) T u (Fin.last n)
    gainOfEntrainment (tcmA n k) (tcmB n) (emaxOutput n Emax EC50) T u γ =
      -timeAverage T (fun t ↦
        Emax * EC50 * (γ t (Fin.last n) - s₀) ^ 2 /
          ((EC50 + γ t (Fin.last n)) * (EC50 + s₀) ^ 2)) := by
  intro s₀
  have hγ_nonneg : ∀ t : ℝ, 0 ≤ γ t (Fin.last n) := fun t ↦
    tcm_periodicOrbit_nonneg n hk hT hγ hu_nonneg t (Fin.last n)
  have hs₀_nonneg : 0 ≤ s₀ :=
    tcm_avgEquilibrium_nonneg n hk hT hu_int hu_nonneg (Fin.last n)
  have hs₀_den : 0 < EC50 + s₀ := add_pos_of_pos_of_nonneg hEC50 hs₀_nonneg
  have havg : timeAverage T (fun t ↦ γ t (Fin.last n)) = s₀ := by
    rw [← timeAverage_pi_apply T (hγ.intervalIntegrable 0 T) (Fin.last n),
      lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium (isHurwitzStable_tcmA n hk) hγ hu_int]
  let c : ℝ := Emax * EC50 / (EC50 + s₀) ^ 2
  let f₀ : ℝ → ℝ := fun _ ↦ Emax * s₀ / (EC50 + s₀)
  let f₁ : ℝ → ℝ := fun t ↦ c * (γ t (Fin.last n) - s₀)
  let r : ℝ → ℝ := fun t ↦
    Emax * EC50 * (γ t (Fin.last n) - s₀) ^ 2 /
      ((EC50 + γ t (Fin.last n)) * (EC50 + s₀) ^ 2)
  have hpt : ∀ t : ℝ,
      emaxOutput n Emax EC50 (γ t) = f₀ t + f₁ t - r t := by
    intro t
    have ht_den : 0 < EC50 + γ t (Fin.last n) := add_pos_of_pos_of_nonneg hEC50 (hγ_nonneg t)
    simp only [emaxOutput_apply, f₀, f₁, c, r]
    field_simp [ht_den.ne', hs₀_den.ne']
    ring
  have hγn_cont : Continuous (fun t ↦ γ t (Fin.last n)) :=
    (continuous_apply (Fin.last n)).comp hγ.continuous
  have hf₀_int : IntervalIntegrable f₀ volume 0 T := continuous_const.intervalIntegrable 0 T
  have hf₁_int : IntervalIntegrable f₁ volume 0 T :=
    (continuous_const.mul (hγn_cont.sub continuous_const)).intervalIntegrable 0 T
  have hr_cont : Continuous r := by
    refine (continuous_const.mul ((hγn_cont.sub continuous_const).pow 2)).div
      ((continuous_const.add hγn_cont).mul continuous_const) fun t ↦ ?_
    exact mul_ne_zero (add_pos_of_pos_of_nonneg hEC50 (hγ_nonneg t)).ne'
      (sq_pos_of_pos hs₀_den).ne'
  have hlin_zero : timeAverage T f₁ = 0 := by
    change timeAverage T (fun t ↦ c • (γ t (Fin.last n) - s₀)) = 0
    rw [timeAverage_smul]
    have hsub : timeAverage T (fun t ↦ γ t (Fin.last n) - s₀) = 0 := by
      change timeAverage T ((fun t ↦ γ t (Fin.last n)) - fun _ ↦ s₀) = 0
      rw [timeAverage_sub (hγn_cont.intervalIntegrable 0 T)
            (continuous_const.intervalIntegrable 0 T),
        timeAverage_const hT.ne', havg, sub_self]
    rw [hsub, smul_zero]
  rw [gainOfEntrainment_def, emaxOutput_apply]
  have hfun : (fun t ↦ emaxOutput n Emax EC50 (γ t)) = (f₀ + f₁) - r := by
    funext t
    exact hpt t
  have hadd_int : IntervalIntegrable (f₀ + f₁) volume 0 T := hf₀_int.add hf₁_int
  rw [hfun, timeAverage_sub hadd_int (hr_cont.intervalIntegrable 0 T),
    timeAverage_add hf₀_int hf₁_int, hlin_zero, add_zero]
  have hf₀_avg : timeAverage T f₀ = Emax * s₀ / (EC50 + s₀) := timeAverage_const hT.ne' _
  rw [hf₀_avg]
  change Emax * s₀ / (EC50 + s₀) - timeAverage T r - Emax * s₀ / (EC50 + s₀) = -timeAverage T r
  ring

/-- In the pharmacodynamic transit compartmental model with $\mathrm{E}_{\max}$ output,
$\mathrm{GOE}(u) \le 0$ for every nonnegative periodic drug input $u$: periodic drug
administration cannot outperform constant administration with the same average dose. -/
theorem tcm_emax_gainOfEntrainment_nonpos (n : ℕ) {k Emax EC50 T : ℝ}
    (hk : 0 < k) (hEmax : 0 < Emax) (hEC50 : 0 < EC50) (hT : 0 < T)
    {u : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin (n + 1) → ℝ)}
    (hγ : IsPeriodicOrbit (tcmA n k) (tcmB n) T u γ)
    (hu_int : IntervalIntegrable u volume 0 T) (hu_nonneg : ∀ t : ℝ, 0 ≤ u t 0) :
    gainOfEntrainment (tcmA n k) (tcmB n) (emaxOutput n Emax EC50) T u γ ≤ 0 := by
  rw [tcm_emax_gainOfEntrainment_eq_neg_timeAverage n hk hEC50 hT hγ hu_int hu_nonneg,
    timeAverage_real_eq, neg_nonpos]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t _ ↦ ?_)
  have hγt : 0 ≤ γ t (Fin.last n) :=
    tcm_periodicOrbit_nonneg n hk hT hγ hu_nonneg t (Fin.last n)
  have hs₀ : 0 ≤ avgEquilibrium (tcmA n k) (tcmB n) T u (Fin.last n) :=
    tcm_avgEquilibrium_nonneg n hk hT hu_int hu_nonneg (Fin.last n)
  have h1 : 0 < EC50 + γ t (Fin.last n) := add_pos_of_pos_of_nonneg hEC50 hγt
  have h2 : 0 < EC50 + avgEquilibrium (tcmA n k) (tcmB n) T u (Fin.last n) :=
    add_pos_of_pos_of_nonneg hEC50 hs₀
  positivity

/-- Strict negativity of the pharmacodynamic GOE whenever the target (last) compartment
concentration $\gamma^u_{n+1}(t)$ is nonconstant. -/
theorem tcm_emax_gainOfEntrainment_neg (n : ℕ) {k Emax EC50 T : ℝ}
    (hk : 0 < k) (hEmax : 0 < Emax) (hEC50 : 0 < EC50) (hT : 0 < T)
    {u : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin (n + 1) → ℝ)}
    (hγ : IsPeriodicOrbit (tcmA n k) (tcmB n) T u γ)
    (hu_int : IntervalIntegrable u volume 0 T) (hu_nonneg : ∀ t : ℝ, 0 ≤ u t 0)
    (hnc : ∃ t₁ t₂ : ℝ, γ t₁ (Fin.last n) ≠ γ t₂ (Fin.last n)) :
    gainOfEntrainment (tcmA n k) (tcmB n) (emaxOutput n Emax EC50) T u γ < 0 := by
  let s₀ := avgEquilibrium (tcmA n k) (tcmB n) T u (Fin.last n)
  have hγ_nonneg : ∀ t : ℝ, 0 ≤ γ t (Fin.last n) := fun t ↦
    tcm_periodicOrbit_nonneg n hk hT hγ hu_nonneg t (Fin.last n)
  have hs₀_nonneg : 0 ≤ s₀ :=
    tcm_avgEquilibrium_nonneg n hk hT hu_int hu_nonneg (Fin.last n)
  have hs₀_den : 0 < EC50 + s₀ := add_pos_of_pos_of_nonneg hEC50 hs₀_nonneg
  rw [tcm_emax_gainOfEntrainment_eq_neg_timeAverage n hk hEC50 hT hγ hu_int hu_nonneg,
    timeAverage_real_eq, neg_lt_zero]
  refine mul_pos (by positivity) ?_
  let r : ℝ → ℝ := fun t ↦
    Emax * EC50 * (γ t (Fin.last n) - s₀) ^ 2 /
      ((EC50 + γ t (Fin.last n)) * (EC50 + s₀) ^ 2)
  have hγn_cont : Continuous (fun t ↦ γ t (Fin.last n)) :=
    (continuous_apply (Fin.last n)).comp hγ.continuous
  have hr_cont : Continuous r := by
    refine (continuous_const.mul ((hγn_cont.sub continuous_const).pow 2)).div
      ((continuous_const.add hγn_cont).mul continuous_const) fun t ↦ ?_
    exact mul_ne_zero (add_pos_of_pos_of_nonneg hEC50 (hγ_nonneg t)).ne'
      (sq_pos_of_pos hs₀_den).ne'
  have hne : ∃ t : ℝ, γ t (Fin.last n) ≠ s₀ := by
    obtain ⟨t₁, t₂, h12⟩ := hnc
    by_cases h1 : γ t₁ (Fin.last n) = s₀
    · exact ⟨t₂, fun h2 ↦ h12 (h1.trans h2.symm)⟩
    · exact ⟨t₁, h1⟩
  obtain ⟨t₁, ht₁⟩ := hne
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_mem_Icc_periodic hT hγ.periodic t₁
  have hr_pos : 0 < r t₀ := by
    have hneq : γ t₀ (Fin.last n) ≠ s₀ := by
      rw [ht₀_eq]
      exact ht₁
    refine div_pos
      (mul_pos (mul_pos hEmax hEC50) (sq_pos_of_ne_zero (sub_ne_zero.2 hneq)))
      (mul_pos (add_pos_of_pos_of_nonneg hEC50 (hγ_nonneg t₀)) (sq_pos_of_pos hs₀_den))
  exact intervalIntegral.integral_pos hT hr_cont.continuousOn
    (fun t _ ↦ by
      have ht_den : 0 < EC50 + γ t (Fin.last n) := add_pos_of_pos_of_nonneg hEC50 (hγ_nonneg t)
      positivity)
    ⟨t₀, ht₀_mem, hr_pos⟩

/-! #### Pharmacodynamic Numerical Example ($n = 2$, $k = 2$, $\mathrm{E}_{\max} = 1$) -/

/-- Equilibrium state in the 3-compartment pharmacodynamic numerical example:
$e^{\bar v} = [1/2, 1/2, 1/2]^\top$ for $n = 2$, $k = 2$, $\bar v = 1$. -/
theorem tcm_example_equilibrium :
    equilibrium (tcmA 2 2) (tcmB 2) ![1] = ![1 / 2, 1 / 2, 1 / 2] := by
  rw [equilibrium_tcm 2 (by norm_num)]
  ext i
  fin_cases i <;> norm_num

/-- Equilibrium $\mathrm{E}_{\max}$ output in the 3-compartment pharmacodynamic numerical example:
$h(e^{\bar v}) = 1/3$. -/
theorem tcm_example_equilibrium_output :
    emaxOutput 2 1 1 (equilibrium (tcmA 2 2) (tcmB 2) ![1]) = 1 / 3 := by
  rw [tcm_example_equilibrium, emaxOutput_apply]
  norm_num

end Pharmacodynamics

end Papers.arxiv_2606_23149

end
