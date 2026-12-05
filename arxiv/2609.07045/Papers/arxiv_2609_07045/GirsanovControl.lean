module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Kataoka, Kaoru Teranishi, Yasumasa
   Fujisaki, "Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence
   Minimization", arXiv:2609.07045, https://arxiv.org/abs/2609.07045. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.DriftShift
public import Papers.arxiv_2609_07045.ChannelMatrix
public import Papers.arxiv_2609_07045.DivergenceObjectives

/-!
# Continuous-Time Controlled Diffusions, Novikov Admissibility, and Successive Girsanov Measures

This module formalizes Section II.B and the two-step Girsanov change-of-measure construction in
Section III of Kataoka, Teranishi, and Fujisaki (`arXiv:2609.07045`).

## Main declarations

* `Papers.arxiv_2609_07045.IsControlledDiffusionSol`,
  `Papers.arxiv_2609_07045.IsUncontrolledDiffusionSol`,
  `Papers.arxiv_2609_07045.samplePath`,
  `Papers.arxiv_2609_07045.pathLaw`: continuous-time controlled and uncontrolled stochastic
  differential equations and canonical trajectory path measures on
  `C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))`.
* `Papers.arxiv_2609_07045.controlChannelDrift`,
  `Papers.arxiv_2609_07045.totalControlCost`,
  `Papers.arxiv_2609_07045.IsNovikovControl`,
  `Papers.arxiv_2609_07045.isNovikovControl_smul_iff`: noise-projected control drift
  $\gamma_t = h(t, X_t)^+ g(t, X_t) u_t$, cumulative quadratic running cost, Novikov control
  admissibility (Assumption 2), and scaling bijection $u \mapsto \alpha u$.
* `Papers.arxiv_2609_07045.controlledMeasure`,
  `Papers.arxiv_2609_07045.controlledBrownian`,
  `Papers.arxiv_2609_07045.isControlledDiffusionSol_controlledMeasure`: first Girsanov change of
  measure $dP = M_T\,dQ$ realizing the controlled SDE under $w_t^P$.
* `Papers.arxiv_2609_07045.tiltedControlledMeasure`,
  `Papers.arxiv_2609_07045.tiltedControlledBrownian`,
  `Papers.arxiv_2609_07045.indepStochasticExp_rpow_sub_one_eq_mul_tilted`,
  `Papers.arxiv_2609_07045.isControlledDiffusionSol_tiltedControlledMeasure`: second Girsanov
  change of measure $d\tilde{P} = \tilde{M}_T\,dP$ with $\tilde{\gamma}_t = (\alpha - 1)\gamma_t$,
  completion-of-the-square identity $M_T^{\alpha - 1} = \tilde{M}_T
  \exp(\frac{\alpha(\alpha - 1)}{2}\langle I(\gamma)\rangle_T)$, and SDE realization with scaled
  control $\tilde{u}_t = \alpha u_t$.

## Source correspondence

* `manuscript.tex`:
  - Section `\label{sec:problem_formulation}` (lines 142–192):
    - `\label{eq:dynamics}` -> `IsControlledDiffusionSol`, `pathLaw`
    - `\label{eq:dynamics_0}` -> `IsUncontrolledDiffusionSol`
    - `\label{ass:input}`, `\label{eq:input_condition}` -> `IsNovikovControl`
  - Section `\label{sec:main_result}` (lines 371–440):
    - `\label{eq:gamma_t}`, `\label{eq:def_M_t}` -> `controlChannelDrift`, `controlledMeasure`,
      `controlledBrownian`, `isControlledDiffusionSol_controlledMeasure`
    - `\label{eq:M_T_alpha_1}`, `\label{eq:dynamics_tilde_P}` ->
      `indepStochasticExp_rpow_sub_one_eq_mul_tilted`, `tiltedControlledMeasure`,
      `isControlledDiffusionSol_tiltedControlledMeasure`

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology TauCeti
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2609_07045

private lemma integrableOn_finset_sum {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {s : Set α} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have h1 : IntegrableOn (fun x ↦ f a x + ∑ i ∈ I, f i x) s μ :=
      (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (.of_forall fun x ↦ (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

private lemma integral_finset_sum {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ I, f i x) ∂μ = ∑ i ∈ I, ∫ x, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have h_ins : ∀ x, (∑ i ∈ insert a I, f i x) = f a x + ∑ i ∈ I, f i x :=
      fun x ↦ Finset.sum_insert (f := fun i ↦ f i x) ha
    have h_int : Integrable (fun x ↦ ∑ i ∈ I, f i x) μ := by
      simpa only [integrableOn_univ] using
        integrableOn_finset_sum (s := Set.univ) I fun i hi ↦
          (hf i (Finset.mem_insert_of_mem hi)).integrableOn
    rw [funext h_ins, integral_add (hf a (Finset.mem_insert_self a I)) h_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Section 1: Continuous-time controlled and uncontrolled diffusions and path laws -/

section DiffusionDynamics

variable {n m r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω}

/-- Continuous-time controlled nonlinear stochastic differential equation on `[0, T]`:
$dx_t = f(t, x_t)\,dt + g(t, x_t) u_t\,dt + h(t, x_t)\,dw_t$, $x_0 = x_0$,
expressed coordinatewise via Lebesgue drift integrals and multidimensional local Itô integrals
driven by the independent filtered Brownian motion `w`. -/
def IsControlledDiffusionSol (ℱ : Filtration ℝ≥0 mΩ) (w : Fin r → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ hw : IsFilteredIndepPreBrownian ℱ w P,
    (∀ j : Fin r, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
    (∀ i : Fin n, ∀ᵐ ω ∂P,
      IntegrableOn
        (fun s ↦ (f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (u s ω).ofLp) i)
        (Set.Ioc 0 T) nnvolume) ∧
    (∀ (i : Fin n) (j : Fin r),
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ h s (X s ω) i j)) ∧
    (∀ (i : Fin n), ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ᵐ ω ∂P,
      (X t ω).ofLp i = x₀.ofLp i +
        (∫ s in Set.Ioc 0 t,
          ((f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) +
        multiLocalItoIntegral hw (fun j s ω' ↦ h s (X s ω') i j) t ω)

/-- Defining formula for `IsControlledDiffusionSol`. -/
theorem isControlledDiffusionSol_def (ℱ : Filtration ℝ≥0 mΩ) (w : Fin r → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsControlledDiffusionSol ℱ w P T x₀ f g h u X =
      ∃ hw : IsFilteredIndepPreBrownian ℱ w P,
        (∀ j : Fin r, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
        (∀ i : Fin n, ∀ᵐ ω ∂P,
          IntegrableOn
            (fun s ↦ (f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (u s ω).ofLp) i)
            (Set.Ioc 0 T) nnvolume) ∧
        (∀ (i : Fin n) (j : Fin r),
          LocallyBrownianIntegrable ℱ P (fun s ω ↦ h s (X s ω) i j)) ∧
        (∀ (i : Fin n), ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ᵐ ω ∂P,
          (X t ω).ofLp i = x₀.ofLp i +
            (∫ s in Set.Ioc 0 t,
              ((f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) +
            multiLocalItoIntegral hw (fun j s ω' ↦ h s (X s ω') i j) t ω) :=
  (rfl)

/-- Uncontrolled continuous-time stochastic differential equation on `[0, T]`:
$dx_t = f(t, x_t)\,dt + h(t, x_t)\,dw_t$, $x_0 = x_0$. -/
def IsUncontrolledDiffusionSol (ℱ : Filtration ℝ≥0 mΩ) (w : Fin r → ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsControlledDiffusionSol ℱ w Q T x₀ f
    (0 : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin 1) ℝ) h 0 X

/-- Defining formula for `IsUncontrolledDiffusionSol`. -/
theorem isUncontrolledDiffusionSol_def (ℱ : Filtration ℝ≥0 mΩ) (w : Fin r → ℝ≥0 → Ω → ℝ)
    (Q : Measure Ω) (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsUncontrolledDiffusionSol ℱ w Q T x₀ f h X =
      IsControlledDiffusionSol ℱ w Q T x₀ f
        (0 : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin 1) ℝ) h 0 X :=
  (rfl)

/-- Coordinatewise characterization of `IsUncontrolledDiffusionSol`. -/
theorem isUncontrolledDiffusionSol_iff (ℱ : Filtration ℝ≥0 mΩ) (w : Fin r → ℝ≥0 → Ω → ℝ)
    (Q : Measure Ω) (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsUncontrolledDiffusionSol ℱ w Q T x₀ f h X ↔
      ∃ hw : IsFilteredIndepPreBrownian ℱ w Q,
        (∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ w j t ω)) ∧
        (∀ i : Fin n, ∀ᵐ ω ∂Q,
          IntegrableOn (fun s ↦ (f s (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
        (∀ (i : Fin n) (j : Fin r),
          LocallyBrownianIntegrable ℱ Q (fun s ω ↦ h s (X s ω) i j)) ∧
        (∀ (i : Fin n), ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ᵐ ω ∂Q,
          (X t ω).ofLp i = x₀.ofLp i +
            (∫ s in Set.Ioc 0 t, (f s (X s ω)).ofLp i ∂nnvolume) +
            multiLocalItoIntegral hw (fun j s ω' ↦ h s (X s ω') i j) t ω) := by
  simp [IsUncontrolledDiffusionSol, IsControlledDiffusionSol]

/-- Extract the canonical sample path `x_{0:T} ∈ C([0, T], ℝⁿ)` from a process `X`, falling back to
the constant path `x₀` on any null set where `t ↦ X t ω` is discontinuous on `[0, T]`. -/
def samplePath (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if hX : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) then
    ⟨fun t ↦ X t.1 ω, hX⟩
  else
    ContinuousMap.const _ x₀

/-- Defining formula for `samplePath`. -/
theorem samplePath_def (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    samplePath T x₀ X = fun ω ↦ by
      classical
      exact if hX : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) then
        ⟨fun t ↦ X t.1 ω, hX⟩
      else
        ContinuousMap.const _ x₀ :=
  (rfl)

/-- Evaluation of `samplePath` on continuous sample trajectories. -/
@[simp, grind =]
theorem samplePath_apply_of_continuous {T : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ω : Ω}
    (hX : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω))
    (t : Set.Icc (0 : ℝ≥0) T) :
    samplePath T x₀ X ω t = X t.1 ω := by
  classical
  simp [samplePath, hX]

/-- Borel measurability of `samplePath T x₀ X` on `C([0, T], ℝⁿ)` whenever `X t` is measurable
for every `t ∈ [0, T]` and `X` has continuous sample paths on `[0, T]`. -/
theorem measurable_samplePath (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω)) :
    Measurable (samplePath T x₀ X) := by
  rw [measurable_iff_comap_le,
    BorelSpace.measurable_eq (α := C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))),
    ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n)), MeasurableSpace.comap_comp]
  have hcomp : ((fun f : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n)) ↦ f t) ∘
      samplePath T x₀ X) = X t.1 := by
    funext ω
    exact samplePath_apply_of_continuous (hX_cont ω) t
  rw [hcomp]
  exact (hX_meas t.1 t.2).comap_le

/-- Path measure on `C([0, T], ℝⁿ)` induced by pushing `P` forward along `samplePath T x₀ X`. -/
def pathLaw (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    Measure C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n)) :=
  P.map (samplePath T x₀ X)

/-- Defining formula for `pathLaw`. -/
theorem pathLaw_def (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    pathLaw T x₀ X P = P.map (samplePath T x₀ X) :=
  (rfl)

/-- `pathLaw T x₀ X P` is a probability measure whenever `P` is a probability measure and
`samplePath T x₀ X` is `P`-a.e. measurable. -/
theorem isProbabilityMeasure_pathLaw [IsProbabilityMeasure P] (T : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hmeas : AEMeasurable (samplePath T x₀ X) P) :
    IsProbabilityMeasure (pathLaw T x₀ X P) :=
  ⟨by rw [pathLaw_def, Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

end DiffusionDynamics

/-! ### Section 2: Noise-projected control drift, Novikov admissibility, and scaling bijection -/

section NovikovControl

variable {n m r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}

/-- Dot-product expansion of `quadraticRunningCost`. -/
theorem quadraticRunningCost_eq_dotProduct
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticRunningCost ℓ R t x u =
      ℓ t x + (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (R t x *ᵥ u.ofLp)) := by
  rw [quadraticRunningCost_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  rfl

/-- Coordinatewise noise-channel drift process
$\gamma_t^{(j)}(\omega) = (h(t, X_t(\omega))^+ g(t, X_t(\omega)) u_t(\omega))_j$
for $j \in \{0, \dots, r-1\}$. -/
def controlChannelDrift
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (channelDrift g h s (X s ω) (u s ω)).ofLp j

/-- Defining formula for `controlChannelDrift`. -/
theorem controlChannelDrift_def
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    controlChannelDrift g h u X =
      fun j s ω ↦ (channelDrift g h s (X s ω) (u s ω)).ofLp j :=
  (rfl)

/-- Pointwise evaluation of `controlChannelDrift`. -/
@[simp, grind =]
theorem controlChannelDrift_apply
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (j : Fin r) (s : ℝ≥0) (ω : Ω) :
    controlChannelDrift g h u X j s ω =
      (channelDrift g h s (X s ω) (u s ω)).ofLp j :=
  (rfl)

/-- Scaling the control input `u` by `c : ℝ` scales `controlChannelDrift` by `c`. -/
@[simp]
theorem controlChannelDrift_smul
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (c : ℝ) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    controlChannelDrift g h (fun s ω ↦ c • u s ω) X =
      fun j s ω ↦ c * controlChannelDrift g h u X j s ω := by
  ext j s ω
  simp [controlChannelDrift_apply]

/-- Cumulative running cost over `[0, T]`:
$J_T(\omega) = \int_0^T (\ell(t, X_t(\omega)) +
\frac{1}{2} u_t(\omega)^\top R_t(X_t(\omega)) u_t(\omega)) \, dt$. -/
def totalControlCost (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc 0 T, quadraticRunningCost ℓ R s (X s ω) (u s ω) ∂nnvolume

/-- Defining formula for `totalControlCost`. -/
theorem totalControlCost_def (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    totalControlCost T ℓ R X u ω =
      ∫ s in Set.Ioc 0 T, quadraticRunningCost ℓ R s (X s ω) (u s ω) ∂nnvolume :=
  (rfl)

/-- Nonnegativity of `totalControlCost` when `0 ≤ ℓ` and `R` is positive semidefinite. -/
theorem totalControlCost_nonneg (T : ℝ≥0)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    {R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ t x, (R t x).PosSemidef)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    0 ≤ totalControlCost T ℓ R X u ω := by
  rw [totalControlCost_def]
  exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦
    quadraticRunningCost_nonneg (hℓ s (X s ω)) (hR s (X s ω)) _

/-- **Novikov control admissibility condition (Assumption 2)**: the noise-projected drift
$\gamma_t = h(t, X_t)^+ g(t, X_t) u_t$ is coordinatewise locally Brownian-integrable under `(ℱ, Q)`
and satisfies $\mathbb{E}^Q[\exp(\frac{k}{2}
\int_0^T u_t^\top g_t^\top (h_t h_t^\top)^+ g_t u_t \, dt)] < \infty$
for every $k \in (0, \infty)$. -/
def IsNovikovControl (ℱ : Filtration ℝ≥0 mΩ) (Q : Measure Ω) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j : Fin r, LocallyBrownianIntegrable ℱ Q (controlChannelDrift g h u X j)) ∧
  ∀ k : ℝ, 0 < k →
    Integrable (fun ω ↦ Real.exp ((k / 2) * ∫ s in Set.Ioc 0 T,
      ((u s ω).ofLp ⬝ᵥ
        (((g s (X s ω))ᵀ * (h s (X s ω) * (h s (X s ω))ᵀ).pinv * g s (X s ω)) *ᵥ
          (u s ω).ofLp)) ∂nnvolume)) Q

/-- Defining formula for `IsNovikovControl`. -/
theorem isNovikovControl_def (ℱ : Filtration ℝ≥0 mΩ) (Q : Measure Ω) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsNovikovControl ℱ Q T g h u X =
      ((∀ j : Fin r, LocallyBrownianIntegrable ℱ Q (controlChannelDrift g h u X j)) ∧
        ∀ k : ℝ, 0 < k →
          Integrable (fun ω ↦ Real.exp ((k / 2) * ∫ s in Set.Ioc 0 T,
            ((u s ω).ofLp ⬝ᵥ
              (((g s (X s ω))ᵀ * (h s (X s ω) * (h s (X s ω))ᵀ).pinv * g s (X s ω)) *ᵥ
                (u s ω).ofLp)) ∂nnvolume)) Q) :=
  (rfl)

/-- `Q`-almost sure identification of `multiItoQuadVar (controlChannelDrift g h u X) T ω` with
the quadratic energy integral $\int_0^T u_t^\top g_t^\top (h_t h_t^\top)^+ g_t u_t \, dt$. -/
theorem multiItoQuadVar_controlChannelDrift_ae_eq {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ j : Fin r, LocallyBrownianIntegrable ℱ Q (controlChannelDrift g h u X j)) :
    multiItoQuadVar (controlChannelDrift g h u X) T =ᵐ[Q] fun ω ↦
      ∫ s in Set.Ioc 0 T, ((u s ω).ofLp ⬝ᵥ
        (((g s (X s ω))ᵀ * (h s (X s ω) * (h s (X s ω))ᵀ).pinv * g s (X s ω)) *ᵥ
          (u s ω).ofLp)) ∂nnvolume := by
  have hae : ∀ᵐ ω ∂Q, ∀ j : Fin r,
      IntegrableOn (fun s ↦ controlChannelDrift g h u X j s ω ^ 2) (Set.Ioc 0 T) nnvolume := by
    rw [ae_all_iff]
    intro j
    filter_upwards [(hγ j).ae_integrableOn_sq] with ω hsq
    exact hsq T
  filter_upwards [hae] with ω hω
  rw [multiItoQuadVar_apply]
  simp_rw [itoQuadVar_apply]
  rw [← integral_finset_sum Finset.univ (fun j _ ↦ hω j)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp_rw [controlChannelDrift_apply]
  rw [sum_sq_channelDrift g h s (X s ω) (u s ω), norm_channelDrift_sq g h s (X s ω) (u s ω),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Under `IsNovikovControl`, the exponential quadratic-variation integrability condition of
Novikov's criterion holds at every scale `k > 0`, and in particular at `k = 1`. -/
theorem IsNovikovControl.integrable_exp_mul_multiItoQuadVar {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) {k : ℝ} (hk : 0 < k) :
    Integrable (fun ω ↦
      Real.exp ((k / 2) * multiItoQuadVar (controlChannelDrift g h u X) T ω)) Q := by
  refine (hu.2 k hk).congr ?_
  filter_upwards [multiItoQuadVar_controlChannelDrift_ae_eq hu.1] with ω hω
  rw [hω]

/-- Multidimensional Novikov condition (`k = 1`) deduced from `IsNovikovControl`. -/
theorem IsNovikovControl.novikov_integrable {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) :
    Integrable (fun ω ↦
      Real.exp ((1 / 2) * multiItoQuadVar (controlChannelDrift g h u X) T ω)) Q :=
  hu.integrable_exp_mul_multiItoQuadVar zero_lt_one

/-- `IsNovikovControl` is preserved under scaling `u` by any scalar `c : ℝ`. -/
theorem IsNovikovControl.smul {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) (c : ℝ) :
    IsNovikovControl ℱ Q T g h (fun s ω ↦ c • u s ω) X := by
  refine ⟨fun j ↦ ?_, fun k hk ↦ ?_⟩
  · have hsm : controlChannelDrift g h (fun s ω ↦ c • u s ω) X j =
        fun s ω ↦ c * controlChannelDrift g h u X j s ω := by
      rw [controlChannelDrift_smul]
    rw [hsm]
    exact (hu.1 j).const_mul c
  · by_cases hc : c = 0
    · subst hc
      have hconst_fn : (fun ω : Ω ↦ Real.exp ((k / 2) * ∫ s in Set.Ioc 0 T,
          (((0 : ℝ) • u s ω).ofLp ⬝ᵥ
            (((g s (X s ω))ᵀ * (h s (X s ω) * (h s (X s ω))ᵀ).pinv * g s (X s ω)) *ᵥ
              ((0 : ℝ) • u s ω).ofLp)) ∂nnvolume)) = fun _ ↦ 1 := by
        ext ω
        simp
      rw [hconst_fn]
      refine (hu.2 1 zero_lt_one).mono' (aestronglyMeasurable_const (b := (1 : ℝ)))
        (.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, abs_one, Real.one_le_exp_iff]
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ ?_)
      have hsq : 0 ≤ ‖channelDrift g h s (X s ω) (u s ω)‖ ^ 2 := sq_nonneg _
      rwa [norm_channelDrift_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm] at hsq
    · have hkc : 0 < k * c ^ 2 := mul_pos hk (sq_pos_of_ne_zero hc)
      refine (hu.2 (k * c ^ 2) hkc).congr (.of_forall fun ω ↦ ?_)
      have hquad : ∀ s : ℝ≥0,
          ((c • u s ω).ofLp ⬝ᵥ
            (((g s (X s ω))ᵀ * (h s (X s ω) * (h s (X s ω))ᵀ).pinv * g s (X s ω)) *ᵥ
              (c • u s ω).ofLp)) =
          c ^ 2 * ((u s ω).ofLp ⬝ᵥ
            (((g s (X s ω))ᵀ * (h s (X s ω) * (h s (X s ω))ᵀ).pinv * g s (X s ω)) *ᵥ
              (u s ω).ofLp)) := by
        intro s
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        ring
      simp_rw [hquad]
      rw [integral_const_mul]
      ring_nf

/-- For any nonzero scalar `c ≠ 0` (such as `α > 0`), scaling `u ↦ c • u` is a bijection on
Novikov-admissible controls. -/
theorem isNovikovControl_smul_iff {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : c ≠ 0) :
    IsNovikovControl ℱ Q T g h (fun s ω ↦ c • u s ω) X ↔
      IsNovikovControl ℱ Q T g h u X := by
  refine ⟨fun hcu ↦ ?_, fun hu ↦ hu.smul c⟩
  have hinv : (fun s ω ↦ c⁻¹ • (c • u s ω)) = u := by
    ext s ω
    simp [hc]
  rw [← hinv]
  exact hcu.smul c⁻¹

end NovikovControl

/-! ### Section 3: First Girsanov change of measure and controlled SDE realization -/

section FirstGirsanov

variable {n m r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {wQ : Fin r → ℝ≥0 → Ω → ℝ} {Q : Measure Ω}

/-- Controlled probability measure $P$ defined from the uncontrolled measure $Q$ via Girsanov's
Doléans–Dade exponential $dP = M_T \, dQ$. -/
def controlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Measure Ω :=
  girsanovMeasure Q (indepStochasticExp hwQ (controlChannelDrift g h u X)) T

/-- Controlled Brownian motion $w_t^P = w_t^Q - \int_0^{t \wedge T} \gamma_s \, ds$ under $P$. -/
def controlledBrownian (wQ : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (j : Fin r) (t : ℝ≥0) (ω : Ω) : ℝ :=
  girsanovDrift (wQ j) (controlChannelDrift g h u X j) T t ω

/-- Defining formula for `controlledMeasure`. -/
theorem controlledMeasure_def (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    controlledMeasure hwQ T g h u X =
      girsanovMeasure Q (indepStochasticExp hwQ (controlChannelDrift g h u X)) T :=
  (rfl)

/-- Defining formula for `controlledBrownian`. -/
theorem controlledBrownian_def (wQ : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    controlledBrownian wQ T g h u X =
      fun j ↦ girsanovDrift (wQ j) (controlChannelDrift g h u X j) T :=
  (rfl)

/-- `controlledMeasure` is always absolutely continuous with respect to `Q`. -/
theorem controlledMeasure_absolutelyContinuous (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    controlledMeasure hwQ T g h u X ≪ Q :=
  girsanovMeasure_absolutelyContinuous Q _ T

/-- Under `IsNovikovControl`, `Q` is also absolutely continuous with respect to
`controlledMeasure` (`Q ≪ P`). -/
theorem absolutelyContinuous_controlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) :
    Q ≪ controlledMeasure hwQ T g h u X := by
  have hmart := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu.1 hu.novikov_integrable
  have hae_m := (hmart.integrable T).aemeasurable
  have haem : AEMeasurable (indepStochasticExp hwQ (controlChannelDrift g h u X) T) Q := by
    simpa only [min_self] using hae_m
  exact absolutelyContinuous_girsanovMeasure haem
    (.of_forall fun ω ↦ indepStochasticExp_pos hwQ _ T ω)

/-- Under `IsNovikovControl`, `controlledMeasure` is a probability measure. -/
theorem isProbabilityMeasure_controlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) :
    IsProbabilityMeasure (controlledMeasure hwQ T g h u X) := by
  have hmart := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu.1 hu.novikov_integrable
  have hint : Integrable (indepStochasticExp hwQ (controlChannelDrift g h u X) T) Q := by
    simpa only [min_self] using hmart.integrable T
  exact isProbabilityMeasure_girsanovMeasure hint
    (.of_forall fun ω ↦ indepStochasticExp_nonneg hwQ _ T ω)
    (hwQ.integral_indepStochasticExp_eq_one_of_novikov hwQ_cont hu.1 hu.novikov_integrable)

/-- Under `IsNovikovControl`, `controlledBrownian` is an independent filtered Brownian motion
under `(ℱ, controlledMeasure)` with almost surely continuous sample paths. -/
theorem isFilteredIndepPreBrownian_controlledBrownian (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) :
    IsFilteredIndepPreBrownian ℱ (controlledBrownian wQ T g h u X)
        (controlledMeasure hwQ T g h u X) ∧
      (∀ j : Fin r, ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
        Continuous (fun t ↦ controlledBrownian wQ T g h u X j t ω)) := by
  refine ⟨(hwQ.isFilteredIndepPreBrownian_girsanovDrift_of_novikov hwQ_cont hu.1
    hu.novikov_integrable).2.2.2, fun j ↦ ?_⟩
  exact (controlledMeasure_absolutelyContinuous hwQ T g h u X).ae_le
    (ae_continuous_girsanovDrift (hwQ_cont j) (hu.1 j) T)

/-- Radon–Nikodym derivative `(P.rnDeriv Q ω).toReal = M_T(ω)` under `Q` (and hence under `P`). -/
theorem rnDeriv_controlledMeasure_toReal_ae (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) :
    (fun ω ↦ ((controlledMeasure hwQ T g h u X).rnDeriv Q ω).toReal) =ᵐ[Q]
      indepStochasticExp hwQ (controlChannelDrift g h u X) T := by
  have := hwQ.isProbabilityMeasure
  have hmart := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu.1 hu.novikov_integrable
  have hae_m := (hmart.integrable T).aemeasurable
  have haem : AEMeasurable (indepStochasticExp hwQ (controlChannelDrift g h u X) T) Q := by
    simpa only [min_self] using hae_m
  have hrn : (controlledMeasure hwQ T g h u X).rnDeriv Q =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal (indepStochasticExp hwQ (controlChannelDrift g h u X) T ω) := by
    rw [controlledMeasure_def, girsanovMeasure_def]
    exact Measure.rnDeriv_withDensity₀ Q haem.ennreal_ofReal
  filter_upwards [hrn] with ω hω
  rw [hω, ENNReal.toReal_ofReal (indepStochasticExp_nonneg hwQ _ T ω)]

private lemma ae_integrableOn_channelDrift_prod {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j : Fin r, LocallyBrownianIntegrable ℱ Q (controlChannelDrift g h u X j))
    (hh : ∀ (i : Fin n) (j : Fin r), LocallyBrownianIntegrable ℱ Q (fun s ω ↦ h s (X s ω) i j))
    (i : Fin n) :
    ∀ᵐ ω ∂Q, ∀ j : Fin r,
      IntegrableOn (fun s ↦ h s (X s ω) i j * controlChannelDrift g h u X j s ω)
        (Set.Ioc 0 T) nnvolume := by
  rw [ae_all_iff]
  intro j
  filter_upwards [(hh i j).ae_integrableOn_mul (hu j)] with ω hprod
  exact hprod T

/-- **Controlled SDE realization under Girsanov measure change**: if `X` solves the uncontrolled
SDE `dx_t = f(t, x_t) dt + h(t, x_t) dw_t^Q` under `Q`, and `IsMatchedFullRankChannel T g h` and
`IsNovikovControl ℱ Q T g h u X` hold, then `X` solves the controlled SDE
`dx_t = f(t, x_t) dt + g(t, x_t) u_t dt + h(t, x_t) dw_t^P` under `P = controlledMeasure`. -/
theorem isControlledDiffusionSol_controlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hmatch : IsMatchedFullRankChannel T g h)
    (hsol : IsUncontrolledDiffusionSol ℱ wQ Q T x₀ f h X)
    (hu : IsNovikovControl ℱ Q T g h u X) :
    IsControlledDiffusionSol ℱ (controlledBrownian wQ T g h u X)
      (controlledMeasure hwQ T g h u X) T x₀ f g h u X := by
  obtain ⟨hwQ', _, hf_int, hh_loc, hX_eq⟩ :=
    (isUncontrolledDiffusionSol_iff _ _ _ _ _ _ _ _).mp hsol
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  obtain ⟨hwP, hwP_cont⟩ := isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu
  have hgu_eq_pt : ∀ (i : Fin n) (ω : Ω) {s : ℝ≥0}, s ∈ Set.Ioc 0 T →
      (g s (X s ω) *ᵥ (u s ω).ofLp) i =
        ∑ j : Fin r, h s (X s ω) i j * controlChannelDrift g h u X j s ω := by
    intro i ω s hs
    have hproj := congrArg (· *ᵥ (u s ω).ofLp)
      (mul_pinv_mul_eq_of_isMatchedFullRankChannel hmatch ⟨bot_le, hs.2⟩ (X s ω))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hproj
    have hcoord := congrFun hproj i
    simpa only [Matrix.mulVec, dotProduct, controlChannelDrift_apply, channelDrift_apply,
      WithLp.ofLp_toLp] using hcoord.symm
  refine ⟨hwP, hwP_cont, ?_, fun i j ↦ (hh_loc i j).mono_ac hPQ, ?_⟩
  · intro i
    filter_upwards [hPQ.ae_le (hf_int i),
      hPQ.ae_le (ae_integrableOn_channelDrift_prod hu.1 hh_loc i)] with ω hfω hprod
    have hsum : IntegrableOn
        (fun s ↦ ∑ j : Fin r, h s (X s ω) i j * controlChannelDrift g h u X j s ω)
        (Set.Ioc 0 T) nnvolume :=
      integrableOn_finset_sum Finset.univ fun j _ ↦ hprod j
    have hguω : IntegrableOn (fun s ↦ (g s (X s ω) *ᵥ (u s ω).ofLp) i)
        (Set.Ioc 0 T) nnvolume :=
      hsum.congr_fun (fun s hs ↦ (hgu_eq_pt i ω hs).symm) measurableSet_Ioc
    exact hfω.add hguω
  · intro i t ht
    have hdrift := multiLocalItoIntegral_girsanovDrift_ae_eq hwQ hwQ_cont hu.1 hPQ hwP
      (fun j ↦ hh_loc i j) t
    filter_upwards [hPQ.ae_le (hX_eq i t ht), hPQ.ae_le (hf_int i),
      hPQ.ae_le (ae_integrableOn_channelDrift_prod hu.1 hh_loc i), hdrift] with
      ω hXω hfω hprod hdω
    have hft : IntegrableOn (fun s ↦ (f s (X s ω)).ofLp i) (Set.Ioc 0 t) nnvolume :=
      hfω.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hprod_t : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        IntegrableOn (fun s ↦ h s (X s ω) i j * controlChannelDrift g h u X j s ω)
          (Set.Ioc 0 t) nnvolume :=
      fun j _ ↦ (hprod j).mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hsum_t : IntegrableOn
        (fun s ↦ ∑ j : Fin r, h s (X s ω) i j * controlChannelDrift g h u X j s ω)
        (Set.Ioc 0 t) nnvolume :=
      integrableOn_finset_sum Finset.univ hprod_t
    have hgut : IntegrableOn (fun s ↦ (g s (X s ω) *ᵥ (u s ω).ofLp) i)
        (Set.Ioc 0 t) nnvolume :=
      hsum_t.congr_fun (fun s hs ↦ (hgu_eq_pt i ω ⟨hs.1, hs.2.trans ht.2⟩).symm)
        measurableSet_Ioc
    have hmin : min t T = t := min_eq_left ht.2
    have hgu_int_eq :
        (∫ s in Set.Ioc 0 t, (g s (X s ω) *ᵥ (u s ω).ofLp) i ∂nnvolume) =
          ∑ j : Fin r, ∫ s in Set.Ioc 0 (min t T),
            h s (X s ω) i j * controlChannelDrift g h u X j s ω ∂nnvolume := by
      rw [hmin, ← integral_finset_sum Finset.univ hprod_t]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        hgu_eq_pt i ω ⟨hs.1, hs.2.trans ht.2⟩
    have hdω_sub :
        multiLocalItoIntegral hwQ (fun j s ω' ↦ h s (X s ω') i j) t ω =
          (∑ j : Fin r, ∫ s in Set.Ioc 0 (min t T),
            h s (X s ω) i j * controlChannelDrift g h u X j s ω ∂nnvolume) +
          multiLocalItoIntegral hwP (fun j s ω' ↦ h s (X s ω') i j) t ω :=
      (eq_add_of_sub_eq hdω.symm).trans (add_comm _ _)
    calc (X t ω).ofLp i
        = x₀.ofLp i + (∫ s in Set.Ioc 0 t, (f s (X s ω)).ofLp i ∂nnvolume) +
            multiLocalItoIntegral hwQ (fun j s ω' ↦ h s (X s ω') i j) t ω := hXω
      _ = x₀.ofLp i +
            (∫ s in Set.Ioc 0 t,
              ((f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) +
            multiLocalItoIntegral hwP (fun j s ω' ↦ h s (X s ω') i j) t ω := by
          rw [integral_add hft hgut, hgu_int_eq, hdω_sub]
          ring

end FirstGirsanov

/-! ### Section 4: Second Girsanov transformation and completion of the square -/

section SecondGirsanov

variable {n m r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {wQ : Fin r → ℝ≥0 → Ω → ℝ} {Q : Measure Ω}

/-- Auxiliary tilted controlled probability measure $\tilde{P}$ defined by
$d\tilde{P} = \tilde{M}_T \, dP$, where $\tilde{\gamma}_t = (\alpha - 1)\gamma_t$. -/
def tiltedControlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω))
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {T : ℝ≥0}
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) : Measure Ω :=
  girsanovMeasure (controlledMeasure hwQ T g h u X)
    (indepStochasticExp (isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu).1
      (fun j s ω ↦ (α - 1) * controlChannelDrift g h u X j s ω)) T

/-- Tilted Brownian motion $w_t^{\tilde{P}} = w_t^P - \int_0^{t \wedge T} \tilde{\gamma}_s \, ds$
under $\tilde{P}$. -/
def tiltedControlledBrownian (wQ : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (j : Fin r) (t : ℝ≥0) (ω : Ω) : ℝ :=
  girsanovDrift (controlledBrownian wQ T g h u X j)
    (fun s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T t ω

/-- Defining formula for `tiltedControlledMeasure`. -/
theorem tiltedControlledMeasure_def (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω))
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {T : ℝ≥0}
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) :
    tiltedControlledMeasure hwQ hwQ_cont hu α =
      girsanovMeasure (controlledMeasure hwQ T g h u X)
        (indepStochasticExp (isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu).1
          (fun j s ω ↦ (α - 1) * controlChannelDrift g h u X j s ω)) T :=
  (rfl)

/-- Defining formula for `tiltedControlledBrownian`. -/
theorem tiltedControlledBrownian_def (wQ : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    tiltedControlledBrownian wQ T g h u X α =
      fun j ↦ girsanovDrift (controlledBrownian wQ T g h u X j)
        (fun s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T :=
  (rfl)

/-- Under `IsNovikovControl` under `Q`, the tilted drift $\tilde{\gamma}_t = (\alpha - 1)\gamma_t$
automatically satisfies the multidimensional Novikov condition under `P = controlledMeasure` for
every $\alpha \in \mathbb{R}$. -/
theorem novikov_tilted_under_controlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) :
    Integrable (fun ω ↦ Real.exp ((1 / 2) *
      multiItoQuadVar (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T ω))
      (controlledMeasure hwQ T g h u X) := by
  have := hwQ.isProbabilityMeasure
  let γ := controlChannelDrift g h u X
  let M := indepStochasticExp hwQ γ
  have hmart1 :=
    hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu.1 hu.novikov_integrable
  have hM_int : Integrable (M T) Q := by simpa only [min_self] using hmart1.integrable T
  have hu2 : IsNovikovControl ℱ Q T g h (fun s ω ↦ (2 : ℝ) • u s ω) X := hu.smul 2
  have hmart2 := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu2.1
    hu2.novikov_integrable
  have hM2_int : Integrable (indepStochasticExp hwQ (controlChannelDrift g h
      (fun s ω ↦ (2 : ℝ) • u s ω) X) T) Q := by
    simpa only [min_self] using hmart2.integrable T
  let c : ℝ := (1 / 2) * (α - 1) ^ 2
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hQV_meas : AEMeasurable (multiItoQuadVar γ T) Q := by
    refine ((hu.novikov_integrable.aemeasurable.log).const_mul 2).congr ?_
    filter_upwards with ω
    simp only [Real.log_exp]
    ring
  have hE_meas : AEMeasurable (fun ω ↦ Real.exp (c * multiItoQuadVar γ T ω)) Q :=
    Real.measurable_exp.comp_aemeasurable (hQV_meas.const_mul c)
  have hrpow := indepStochasticExp_rpow_indist hwQ hwQ_cont hu2.1 (1 / 2 : ℝ)
  have hdom_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * indepStochasticExp hwQ (controlChannelDrift g h
        (fun s ω' ↦ (2 : ℝ) • u s ω') X) T ω +
      (1 / 2 : ℝ) * Real.exp (((4 * c + 2) / 2) * multiItoQuadVar γ T ω)) Q :=
    (hM2_int.const_mul (1 / 2 : ℝ)).add
      ((hu.integrable_exp_mul_multiItoQuadVar (show 0 < 4 * c + 2 by linarith)).const_mul
        (1 / 2 : ℝ))
  have hprod_int : Integrable (fun ω ↦ M T ω * Real.exp (c * multiItoQuadVar γ T ω)) Q := by
    refine hdom_int.mono' (hM_int.aemeasurable.mul hE_meas).aestronglyMeasurable ?_
    filter_upwards [hrpow] with ω hω
    have hωT := hω T
    have hQV2 : multiItoQuadVar (controlChannelDrift g h (fun s ω' ↦ (2 : ℝ) • u s ω') X) T ω =
        4 * multiItoQuadVar γ T ω := by
      have hc2 : controlChannelDrift g h (fun s ω' ↦ (2 : ℝ) • u s ω') X =
          fun j s ω' ↦ 2 * γ j s ω' := controlChannelDrift_smul g h 2 u X
      rw [hc2, multiItoQuadVar_const_mul]
      norm_num
    have hhalf2 : (fun j s ω' ↦ (1 / 2 : ℝ) *
        controlChannelDrift g h (fun s ω' ↦ (2 : ℝ) • u s ω') X j s ω') = γ := by
      ext j s ω'
      simp [γ]
    rw [hhalf2, hQV2] at hωT
    have hM_fac : indepStochasticExp hwQ γ T ω =
        (indepStochasticExp hwQ (controlChannelDrift g h
          (fun s ω' ↦ (2 : ℝ) • u s ω') X) T ω) ^ (1 / 2 : ℝ) *
          Real.exp ((1 / 2 : ℝ) * multiItoQuadVar γ T ω) := by
      rw [hωT, mul_assoc, ← Real.exp_add]
      have hexp0 : (1 / 2 : ℝ) * (1 / 2 - 1) / 2 * (4 * multiItoQuadVar γ T ω) +
          (1 / 2 : ℝ) * multiItoQuadVar γ T ω = 0 := by ring
      rw [hexp0, Real.exp_zero, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (indepStochasticExp_nonneg hwQ _ T ω)
      (Real.exp_pos _).le)]
    change indepStochasticExp hwQ γ T ω * Real.exp (c * multiItoQuadVar γ T ω) ≤ _
    rw [hM_fac, mul_assoc, ← Real.exp_add]
    set a := (indepStochasticExp hwQ (controlChannelDrift g h
      (fun s ω' ↦ (2 : ℝ) • u s ω') X) T ω) ^ (1 / 2 : ℝ)
    set b := Real.exp ((1 / 2 : ℝ) * multiItoQuadVar γ T ω + c * multiItoQuadVar γ T ω)
    have ha_sq : a ^ 2 = indepStochasticExp hwQ (controlChannelDrift g h
        (fun s ω' ↦ (2 : ℝ) • u s ω') X) T ω := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (indepStochasticExp_nonneg hwQ _ T ω)]
      norm_num
    have hb_sq : b ^ 2 = Real.exp (((4 * c + 2) / 2) * multiItoQuadVar γ T ω) := by
      dsimp [b]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hab : a * b ≤ (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    linarith [ha_sq, hb_sq]
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  have hf_aem : AEMeasurable (fun ω ↦ Real.exp ((1 / 2) *
      multiItoQuadVar (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T ω)) Q := by
    rw [multiItoQuadVar_const_mul (α - 1) γ]
    exact Real.measurable_exp.comp_aemeasurable ((hQV_meas.const_mul _).const_mul _)
  refine ⟨(hf_aem.mono_ac hPQ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, controlledMeasure_def, girsanovMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hM_int.aemeasurable.ennreal_ofReal
      hf_aem.eNorm]
  have hae_mul : (fun ω ↦ ENNReal.ofReal (M T ω) *
      ‖Real.exp ((1 / 2) *
        multiItoQuadVar (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T ω)‖ₑ) =ᵐ[Q]
      fun ω ↦ ‖M T ω * Real.exp (c * multiItoQuadVar γ T ω)‖ₑ := by
    filter_upwards with ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (indepStochasticExp_nonneg hwQ _ T ω)
        (Real.exp_pos _).le), ← ENNReal.ofReal_mul (indepStochasticExp_nonneg hwQ _ T ω)]
    congr 1
    rw [multiItoQuadVar_const_mul]
    dsimp [c, γ]
    ring_nf
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hae_mul]
  exact hprod_int.2

/-- Under `IsNovikovControl`, `tiltedControlledMeasure` (`\tilde{P}`) is a probability measure. -/
theorem isProbabilityMeasure_tiltedControlledMeasure (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) :
    IsProbabilityMeasure (tiltedControlledMeasure hwQ hwQ_cont hu α) := by
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  obtain ⟨hwP, hwP_cont⟩ := isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu
  have hlocP : ∀ j : Fin r, LocallyBrownianIntegrable ℱ (controlledMeasure hwQ T g h u X)
      (fun s ω ↦ (α - 1) * controlChannelDrift g h u X j s ω) :=
    fun j ↦ ((hu.1 j).const_mul (α - 1)).mono_ac hPQ
  have hNovP := novikov_tilted_under_controlledMeasure hwQ hwQ_cont hu α
  have hmart := hwP.martingale_indepStochasticExp_min_of_novikov hwP_cont hlocP hNovP
  have hint : Integrable (indepStochasticExp hwP
      (fun j s ω ↦ (α - 1) * controlChannelDrift g h u X j s ω) T)
      (controlledMeasure hwQ T g h u X) := by
    simpa only [min_self] using hmart.integrable T
  exact isProbabilityMeasure_girsanovMeasure hint
    (.of_forall fun ω ↦ indepStochasticExp_nonneg hwP _ T ω)
    (hwP.integral_indepStochasticExp_eq_one_of_novikov hwP_cont hlocP hNovP)

/-- `tiltedControlledMeasure` is absolutely continuous with respect to `controlledMeasure` (`P`). -/
theorem tiltedControlledMeasure_absolutelyContinuous (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) :
    tiltedControlledMeasure hwQ hwQ_cont hu α ≪
      controlledMeasure hwQ T g h u X :=
  girsanovMeasure_absolutelyContinuous _ _ T

/-- **Completion-of-the-square stochastic exponential identity (`eq:M_T_alpha_1`)**:
`P`-almost surely,
$M_T^{\alpha - 1} = \tilde{M}_T
\exp\bigl(\frac{\alpha(\alpha - 1)}{2} \langle I(\gamma)\rangle_T\bigr)$. -/
theorem indepStochasticExp_rpow_sub_one_eq_mul_tilted (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) :
    (fun ω ↦ (indepStochasticExp hwQ (controlChannelDrift g h u X) T ω) ^ (α - 1)) =ᵐ[
      controlledMeasure hwQ T g h u X]
      fun ω ↦
        indepStochasticExp (isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu).1
          (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T ω *
        Real.exp (((α * (α - 1)) / 2) *
          multiItoQuadVar (controlChannelDrift g h u X) T ω) := by
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  obtain ⟨hwP, _⟩ := isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu
  let γ := controlChannelDrift g h u X
  let γtilde := fun j s ω ↦ (α - 1) * γ j s ω
  have hγtilde_locQ : ∀ j : Fin r, LocallyBrownianIntegrable ℱ Q (γtilde j) :=
    fun j ↦ (hu.1 j).const_mul (α - 1)
  have hdrift := multiLocalItoIntegral_girsanovDrift_ae_eq hwQ hwQ_cont hu.1 hPQ hwP
    hγtilde_locQ T
  have hcmul := hPQ.ae_le (hwQ.multiLocalItoIntegral_const_mul_indist hwQ_cont (α - 1) hu.1)
  have hqv_ae : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X), ∀ j : Fin r,
      IntegrableOn (fun s ↦ γ j s ω ^ 2) (Set.Ioc 0 T) nnvolume := by
    refine hPQ.ae_le ?_
    change ∀ᵐ ω ∂Q, ∀ j : Fin r, IntegrableOn (fun s ↦ γ j s ω ^ 2) (Set.Ioc 0 T) nnvolume
    rw [ae_all_iff]
    intro j
    filter_upwards [(hu.1 j).ae_integrableOn_sq] with ω hsq
    exact hsq T
  filter_upwards [hdrift, hcmul, hqv_ae] with ω hdω hcmω hqvω
  have hsum_qv :
      (∑ j : Fin r, ∫ s in Set.Ioc 0 (min T T), γtilde j s ω * γ j s ω ∂nnvolume) =
        (α - 1) * multiItoQuadVar γ T ω := by
    rw [min_self, multiItoQuadVar_apply]
    simp_rw [itoQuadVar_apply, Finset.mul_sum, ← integral_const_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp [γtilde]
    ring
  rw [indepStochasticExp_eq_exp_multiLocalItoIntegral,
    indepStochasticExp_eq_exp_multiLocalItoIntegral, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  have hcmT := hcmω T
  have hqv_tilde : multiItoQuadVar γtilde T ω = (α - 1) ^ 2 * multiItoQuadVar γ T ω := by
    change multiItoQuadVar (fun j s ω' ↦ (α - 1) * γ j s ω') T ω = _
    rw [multiItoQuadVar_const_mul]
  have hdω' : multiLocalItoIntegral hwP γtilde T ω =
      multiLocalItoIntegral hwQ γtilde T ω -
        ∑ j, ∫ s in Set.Ioc 0 (min T T), γtilde j s ω * γ j s ω ∂nnvolume := hdω
  change (multiLocalItoIntegral hwQ γ T ω - 1 / 2 * multiItoQuadVar γ T ω) * (α - 1) =
    multiLocalItoIntegral hwP γtilde T ω - 1 / 2 * multiItoQuadVar γtilde T ω +
      α * (α - 1) / 2 * multiItoQuadVar γ T ω
  rw [hdω', hcmT, hsum_qv, hqv_tilde]
  ring

/-- **Controlled SDE realization under the second Girsanov transformation (`eq:dynamics_tilde_P`)**:
under $\tilde{P} = \text{tiltedControlledMeasure}$, $X$ solves the controlled SDE with scaled
control input $\tilde{u}_t = \alpha u_t$:
$dx_t = f(t, x_t)\,dt + g(t, x_t)(\alpha u_t)\,dt + h(t, x_t)\,dw_t^{\tilde{P}}$. -/
theorem isControlledDiffusionSol_tiltedControlledMeasure
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hmatch : IsMatchedFullRankChannel T g h)
    (hsol : IsUncontrolledDiffusionSol ℱ wQ Q T x₀ f h X)
    (hu : IsNovikovControl ℱ Q T g h u X) (α : ℝ) :
    IsControlledDiffusionSol ℱ (tiltedControlledBrownian wQ T g h u X α)
      (tiltedControlledMeasure hwQ hwQ_cont hu α) T x₀ f g h
      (fun s ω ↦ α • u s ω) X := by
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  have hPtildeP : tiltedControlledMeasure hwQ hwQ_cont hu α ≪
      controlledMeasure hwQ T g h u X :=
    tiltedControlledMeasure_absolutelyContinuous hwQ hwQ_cont hu α
  obtain ⟨hwP, hwP_cont⟩ := isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu
  have hlocP : ∀ j : Fin r, LocallyBrownianIntegrable ℱ (controlledMeasure hwQ T g h u X)
      (fun s ω ↦ (α - 1) * controlChannelDrift g h u X j s ω) :=
    fun j ↦ ((hu.1 j).const_mul (α - 1)).mono_ac hPQ
  have hNovP := novikov_tilted_under_controlledMeasure hwQ hwQ_cont hu α
  have hwPtilde : IsFilteredIndepPreBrownian ℱ (tiltedControlledBrownian wQ T g h u X α)
      (tiltedControlledMeasure hwQ hwQ_cont hu α) :=
    (hwP.isFilteredIndepPreBrownian_girsanovDrift_of_novikov hwP_cont hlocP hNovP).2.2.2
  have hwPtilde_cont : ∀ j : Fin r,
      ∀ᵐ ω ∂(tiltedControlledMeasure hwQ hwQ_cont hu α),
        Continuous (fun t ↦ tiltedControlledBrownian wQ T g h u X α j t ω) :=
    fun j ↦ hPtildeP.ae_le (ae_continuous_girsanovDrift (hwP_cont j) (hlocP j) T)
  obtain ⟨_, _, _, hh_locP, hXP_eq⟩ :=
    (isControlledDiffusionSol_def _ _ _ _ _ _ _ _ _ _).mp
      (isControlledDiffusionSol_controlledMeasure hwQ hwQ_cont hmatch hsol hu)
  obtain ⟨_, _, hf_intQ, hh_locQ, _⟩ := (isUncontrolledDiffusionSol_iff _ _ _ _ _ _ _ _).mp hsol
  have hgu_eq_pt : ∀ (i : Fin n) (ω : Ω) {s : ℝ≥0}, s ∈ Set.Ioc 0 T →
      (g s (X s ω) *ᵥ (u s ω).ofLp) i =
        ∑ j : Fin r, h s (X s ω) i j * controlChannelDrift g h u X j s ω := by
    intro i ω s hs
    have hproj := congrArg (· *ᵥ (u s ω).ofLp)
      (mul_pinv_mul_eq_of_isMatchedFullRankChannel hmatch ⟨bot_le, hs.2⟩ (X s ω))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hproj
    have hcoord := congrFun hproj i
    simpa only [Matrix.mulVec, dotProduct, controlChannelDrift_apply, channelDrift_apply,
      WithLp.ofLp_toLp] using hcoord.symm
  refine ⟨hwPtilde, hwPtilde_cont, ?_, fun i j ↦ (hh_locP i j).mono_ac hPtildeP, ?_⟩
  · intro i
    filter_upwards [hPtildeP.ae_le (hPQ.ae_le (hf_intQ i)),
      hPtildeP.ae_le (hPQ.ae_le (ae_integrableOn_channelDrift_prod hu.1 hh_locQ i))] with
      ω hfω hprod
    have hsum : IntegrableOn
        (fun s ↦ ∑ j : Fin r, h s (X s ω) i j * controlChannelDrift g h u X j s ω)
        (Set.Ioc 0 T) nnvolume :=
      integrableOn_finset_sum Finset.univ fun j _ ↦ hprod j
    have hguω : IntegrableOn (fun s ↦ (g s (X s ω) *ᵥ (u s ω).ofLp) i)
        (Set.Ioc 0 T) nnvolume :=
      hsum.congr_fun (fun s hs ↦ (hgu_eq_pt i ω hs).symm) measurableSet_Ioc
    have hαguω : IntegrableOn (fun s ↦ (g s (X s ω) *ᵥ (α • u s ω).ofLp) i)
        (Set.Ioc 0 T) nnvolume :=
      (hguω.const_mul α).congr (.of_forall fun s ↦ by simp [Matrix.mulVec_smul])
    exact hfω.add hαguω
  · intro i t ht
    have hdrift := multiLocalItoIntegral_girsanovDrift_ae_eq hwP hwP_cont hlocP hPtildeP hwPtilde
      (fun j ↦ hh_locP i j) t
    filter_upwards [hPtildeP.ae_le (hXP_eq i t ht),
      hPtildeP.ae_le (hPQ.ae_le (hf_intQ i)),
      hPtildeP.ae_le (hPQ.ae_le (ae_integrableOn_channelDrift_prod hu.1 hh_locQ i)),
      hdrift] with ω hXPω hfω hprod hdω
    have hft : IntegrableOn (fun s ↦ (f s (X s ω)).ofLp i) (Set.Ioc 0 t) nnvolume :=
      hfω.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hprod_t : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        IntegrableOn (fun s ↦ h s (X s ω) i j * controlChannelDrift g h u X j s ω)
          (Set.Ioc 0 t) nnvolume :=
      fun j _ ↦ (hprod j).mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hsum_t : IntegrableOn
        (fun s ↦ ∑ j : Fin r, h s (X s ω) i j * controlChannelDrift g h u X j s ω)
        (Set.Ioc 0 t) nnvolume :=
      integrableOn_finset_sum Finset.univ hprod_t
    have hgut : IntegrableOn (fun s ↦ (g s (X s ω) *ᵥ (u s ω).ofLp) i) (Set.Ioc 0 t) nnvolume :=
      hsum_t.congr_fun (fun s hs ↦ (hgu_eq_pt i ω ⟨hs.1, hs.2.trans ht.2⟩).symm)
        measurableSet_Ioc
    have hαgut : IntegrableOn (fun s ↦ (g s (X s ω) *ᵥ (α • u s ω).ofLp) i)
        (Set.Ioc 0 t) nnvolume :=
      (hgut.const_mul α).congr (.of_forall fun s ↦ by simp [Matrix.mulVec_smul])
    have hmin : min t T = t := min_eq_left ht.2
    have hgu_int_eq :
        (∫ s in Set.Ioc 0 t, (g s (X s ω) *ᵥ (u s ω).ofLp) i ∂nnvolume) =
          ∑ j : Fin r, ∫ s in Set.Ioc 0 (min t T),
            h s (X s ω) i j * controlChannelDrift g h u X j s ω ∂nnvolume := by
      rw [hmin, ← integral_finset_sum Finset.univ hprod_t]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        hgu_eq_pt i ω ⟨hs.1, hs.2.trans ht.2⟩
    have hαgu_int_eq :
        (∫ s in Set.Ioc 0 t, (g s (X s ω) *ᵥ (α • u s ω).ofLp) i ∂nnvolume) =
          α * (∫ s in Set.Ioc 0 t, (g s (X s ω) *ᵥ (u s ω).ofLp) i ∂nnvolume) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp [Matrix.mulVec_smul]
    have htilde_sum :
        (∑ j : Fin r, ∫ s in Set.Ioc 0 (min t T),
          h s (X s ω) i j * ((α - 1) * controlChannelDrift g h u X j s ω) ∂nnvolume) =
        (α - 1) * (∫ s in Set.Ioc 0 t, (g s (X s ω) *ᵥ (u s ω).ofLp) i ∂nnvolume) := by
      rw [hgu_int_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      ring
    have hdω_sub :
        multiLocalItoIntegral hwP (fun j s ω' ↦ h s (X s ω') i j) t ω =
          (∑ j : Fin r, ∫ s in Set.Ioc 0 (min t T),
            h s (X s ω) i j * ((α - 1) * controlChannelDrift g h u X j s ω) ∂nnvolume) +
          multiLocalItoIntegral hwPtilde (fun j s ω' ↦ h s (X s ω') i j) t ω :=
      (eq_add_of_sub_eq hdω.symm).trans (add_comm _ _)
    calc (X t ω).ofLp i
        = x₀.ofLp i + (∫ s in Set.Ioc 0 t,
            ((f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) +
            multiLocalItoIntegral hwP (fun j s ω' ↦ h s (X s ω') i j) t ω := hXPω
      _ = x₀.ofLp i +
            (∫ s in Set.Ioc 0 t,
              ((f s (X s ω)).ofLp i + (g s (X s ω) *ᵥ (α • u s ω).ofLp) i) ∂nnvolume) +
            multiLocalItoIntegral hwPtilde (fun j s ω' ↦ h s (X s ω') i j) t ω := by
          rw [integral_add hft hgut, integral_add hft hαgut, hαgu_int_eq, hdω_sub, htilde_sum]
          ring

end SecondGirsanov

end Papers.arxiv_2609_07045
