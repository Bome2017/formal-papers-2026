module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn,
   "Negative-binomial ensemble filtering for discrete-time Hawkes network reconstruction",
   arXiv:2610.22742 (v1), https://arxiv.org/abs/2610.22742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.NegativeBinomial.Measurability
public import Papers.arxiv_2610_22742.Model

/-!
# Stochastic Process Realization and Product Observation Kernels

Formalizes the conditionally independent negative-binomial Markov observation kernels (both pooled
and node-specific dispersion), the filtered stochastic-process specification `IsNBHawkesProcess`,
its conditional expectation disintegration, the canonical Ionescu--Tulcea trajectory measure
`hawkesTrajectoryMeasure` from arbitrary nonnegative initial distributions, and strict stationarity
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.22742».nbNodeCountKernel`, `Papers.«arxiv-2610.22742».nbCountKernel`:
  product negative-binomial Markov observation kernels with node-specific and pooled dispersion.
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess`: filtered stochastic-process specification of the
  discrete-time negative-binomial Hawkes model on any probability space `(Ω, P)`.
* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.condExp_Y`: Bochner conditional expectation of
  `f (Y k ω)` given `ℱ k` against `nbCountKernel m r (M k ω)`.
* `Papers.«arxiv-2610.22742».hawkesTrajectoryMeasure`,
  `Papers.«arxiv-2610.22742».isNBHawkesProcess_hawkesTrajectoryMeasure`: canonical Ionescu--Tulcea
  realization starting from any probability distribution supported on `[0, ∞)^m`.
* `Papers.«arxiv-2610.22742».IsStrictlyStationary`: strict stationarity of discrete-time processes.

## Source correspondence

* `arXiv:2610.22742v1`, Sections `sec:model_spec` and `sec:stability` (`nbhawkes.tex:78-86`,
  `116-150`) and Appendix `app:stability_proof` (`nbhawkes.tex:641-741`).
-/

public section

namespace Papers.arxiv_2610_22742

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

/-! ### Product observation kernels (node-specific and common dispersion) -/

private theorem measurable_nbObsMeasure (r : ℝ) : Measurable (nbObsMeasure r) := by
  have hcond : MeasurableSet {M : ℝ | 0 < r ∧ 0 ≤ M} := by
    by_cases hr : 0 < r
    · have hset : {M : ℝ | 0 < r ∧ 0 ≤ M} = Set.Ici (0 : ℝ) := by ext M; simp [hr]
      rw [hset]
      exact measurableSet_Ici
    · have hset : {M : ℝ | 0 < r ∧ 0 ≤ M} = ∅ := by ext M; simp [hr]
      rw [hset]
      exact MeasurableSet.empty
  have hnb : Measurable fun M : ℝ ↦
      TauCeti.Probability.negativeBinomialMeasure r (r / (r + M)) :=
    TauCeti.Probability.measurable_negativeBinomialMeasure.comp
      (measurable_const.prodMk (measurable_const.div (measurable_const.add measurable_id)))
  have heq : nbObsMeasure r = fun M : ℝ ↦
      if 0 < r ∧ 0 ≤ M then
        TauCeti.Probability.negativeBinomialMeasure r (r / (r + M))
      else
        Measure.dirac 0 := by
    funext M; exact nbObsMeasure_def r M
  rw [heq]
  exact Measurable.ite hcond hnb measurable_const

/-- Product negative-binomial Markov kernel with node-specific dispersion vector `r : Fin m → ℝ`,
drawing conditionally independent counts `Y_i ~ \mathrm{NB}(r_i, r_i / (r_i + M_i))`. -/
noncomputable def nbNodeCountKernel (m : ℕ) (r : Fin m → ℝ) :
    Kernel (Fin m → ℝ) (Fin m → ℕ) where
  toFun M := Measure.pi fun i : Fin m ↦ nbObsMeasure (r i) (M i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hsum : (fun M : Fin m → ℝ ↦ (Measure.pi fun i : Fin m ↦ nbObsMeasure (r i) (M i)) s) =
        fun M : Fin m → ℝ ↦ ∑' y : Fin m → ℕ,
          s.indicator (fun z ↦ ∏ i : Fin m, nbObsMeasure (r i) (M i) {z i}) y := by
      funext M
      rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
      congr 1; funext y
      by_cases hys : y ∈ s
      · simp [Set.indicator_of_mem hys, Measure.pi_singleton]
      · simp [Set.indicator_of_notMem hys]
    rw [hsum]
    refine Measurable.tsum fun y ↦ ?_
    by_cases hys : y ∈ s
    · simp only [Set.indicator_of_mem hys]
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      exact (Measure.measurable_coe (measurableSet_singleton (y i))).comp
        ((measurable_nbObsMeasure (r i)).comp (measurable_pi_apply i))
    · simp only [Set.indicator_of_notMem hys]
      exact measurable_const

@[simp]
theorem nbNodeCountKernel_apply (m : ℕ) (r M : Fin m → ℝ) :
    nbNodeCountKernel m r M = Measure.pi fun i : Fin m ↦ nbObsMeasure (r i) (M i) := by
  rfl

instance instIsMarkovKernelNbNodeCountKernel (m : ℕ) (r : Fin m → ℝ) :
    IsMarkovKernel (nbNodeCountKernel m r) :=
  ⟨fun M ↦ by rw [nbNodeCountKernel_apply]; infer_instance⟩

/-- Product negative-binomial Markov kernel with common dispersion `r : ℝ`. -/
noncomputable def nbCountKernel (m : ℕ) (r : ℝ) : Kernel (Fin m → ℝ) (Fin m → ℕ) :=
  nbNodeCountKernel m fun _ ↦ r

theorem nbCountKernel_def (m : ℕ) (r : ℝ) :
    nbCountKernel m r = nbNodeCountKernel m fun _ ↦ r := by
  rfl

@[simp]
theorem nbCountKernel_apply (m : ℕ) (r : ℝ) (M : Fin m → ℝ) :
    nbCountKernel m r M = Measure.pi fun i : Fin m ↦ nbObsMeasure r (M i) := by
  rfl

instance instIsMarkovKernelNbCountKernel (m : ℕ) (r : ℝ) : IsMarkovKernel (nbCountKernel m r) := by
  rw [nbCountKernel_def]; infer_instance

/-- Coordinate projection of `nbNodeCountKernel m r M` onto node `i` is `nbObsMeasure (r i) (M i)`.
-/
theorem nbNodeCountKernel_map_eval {m : ℕ} (r M : Fin m → ℝ) (i : Fin m) :
    (nbNodeCountKernel m r M).map (Function.eval i) = nbObsMeasure (r i) (M i) := by
  rw [nbNodeCountKernel_apply, Measure.pi_map_eval]
  simp [measure_univ]

/-- Coordinate projection of `nbCountKernel m r M` onto node `i` is `nbObsMeasure r (M i)`. -/
theorem nbCountKernel_map_eval {m : ℕ} (r : ℝ) (M : Fin m → ℝ) (i : Fin m) :
    (nbCountKernel m r M).map (Function.eval i) = nbObsMeasure r (M i) :=
  nbNodeCountKernel_map_eval (fun _ ↦ r) M i

/-- Conditional first moment of node `i` under `nbNodeCountKernel`. -/
theorem integral_eval_nbNodeCountKernel {m : ℕ} {r : Fin m → ℝ} (hr : ∀ j, 0 < r j)
    {M : Fin m → ℝ} (hM : ∀ j, 0 ≤ M j) (i : Fin m) :
    (∫ y : Fin m → ℕ, (y i : ℝ) ∂nbNodeCountKernel m r M) = M i := by
  have hmap := nbNodeCountKernel_map_eval r M i
  have hint : (∫ n : ℕ, (n : ℝ) ∂(nbNodeCountKernel m r M).map (Function.eval i)) =
      ∫ y : Fin m → ℕ, (y i : ℝ) ∂nbNodeCountKernel m r M :=
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← hint, hmap, integral_nbObsMeasure (hr i) (hM i)]

/-- Conditional first moment of node `i` under `nbCountKernel`. -/
theorem integral_eval_nbCountKernel {m : ℕ} {r : ℝ} (hr : 0 < r) {M : Fin m → ℝ}
    (hM : ∀ j, 0 ≤ M j) (i : Fin m) :
    (∫ y : Fin m → ℕ, (y i : ℝ) ∂nbCountKernel m r M) = M i :=
  integral_eval_nbNodeCountKernel (fun _ ↦ hr) hM i

/-- Conditional second-moment product identity under `nbNodeCountKernel`: distinct nodes factorize
into `M i * M j`, while diagonal nodes give `M i * M i + (M i + M i ^ 2 / r i)`. -/
theorem integral_mul_nbNodeCountKernel {m : ℕ} {r : Fin m → ℝ} (hr : ∀ k, 0 < r k)
    {M : Fin m → ℝ} (hM : ∀ k, 0 ≤ M k) (i j : Fin m) :
    (∫ y : Fin m → ℕ, (y i : ℝ) * (y j : ℝ) ∂nbNodeCountKernel m r M) =
      M i * M j + if i = j then M i + M i ^ 2 / r i else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hmap := nbNodeCountKernel_map_eval r M i
    have hint : (∫ n : ℕ, (n : ℝ) ^ 2 ∂(nbNodeCountKernel m r M).map (Function.eval i)) =
        ∫ y : Fin m → ℕ, (y i : ℝ) ^ 2 ∂nbNodeCountKernel m r M :=
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    have hsq : (fun y : Fin m → ℕ ↦ (y i : ℝ) * (y i : ℝ)) = fun y ↦ (y i : ℝ) ^ 2 := by
      funext y; ring
    rw [hsq, ← hint, hmap, integral_sq_nbObsMeasure (hr i) (hM i)]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero, nbNodeCountKernel_apply]
    let g : Fin m → ℕ → ℝ := fun k n ↦ if k = i then (n : ℝ) else if k = j then (n : ℝ) else 1
    have hprod : ∀ y : Fin m → ℕ, (∏ k : Fin m, g k (y k)) = (y i : ℝ) * (y j : ℝ) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (y k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [g, hki, hkj]
      rw [hrest, mul_one]
      simp [g, Ne.symm hij]
    simp_rw [← hprod]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j, (∫ x : ℕ, g k x ∂nbObsMeasure (r k) (M k)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [g, hki, hkj, probReal_univ]
    rw [hrest, mul_one]
    simp [g, Ne.symm hij, integral_nbObsMeasure (hr i) (hM i),
      integral_nbObsMeasure (hr j) (hM j)]

/-- Conditional second-moment product identity under `nbCountKernel`. -/
theorem integral_mul_nbCountKernel {m : ℕ} {r : ℝ} (hr : 0 < r) {M : Fin m → ℝ}
    (hM : ∀ k, 0 ≤ M k) (i j : Fin m) :
    (∫ y : Fin m → ℕ, (y i : ℝ) * (y j : ℝ) ∂nbCountKernel m r M) =
      M i * M j + if i = j then M i + M i ^ 2 / r else 0 :=
  integral_mul_nbNodeCountKernel (fun _ ↦ hr) hM i j

/-! ### Filtered stochastic-process specification and conditional expectations -/

/-- Filtered stochastic-process specification of the discrete-time negative-binomial Hawkes
generative model on an arbitrary probability space `(Ω, P)`. -/
def IsNBHawkesProcess {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ) (P : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (M : ℕ → Ω → Fin m → ℝ) (Y : ℕ → Ω → Fin m → ℕ) : Prop :=
  (∀ k, ℱ k ≤ ‹MeasurableSpace Ω›) ∧
    Monotone ℱ ∧
    (∀ k, Measurable[ℱ k] (M k)) ∧
    (∀ k, Measurable[ℱ (k + 1)] (Y k)) ∧
    (∀ᵐ ω ∂P, ∀ i, 0 ≤ M 0 ω i) ∧
    (∀ k ω, M (k + 1) ω = hawkesCountMeanStep μ β A Δt (M k ω) (Y k ω)) ∧
    ∀ (k : ℕ) {s : Set Ω}, MeasurableSet[ℱ k] s → ∀ (B : Set (Fin m → ℕ)),
      P (s ∩ {ω | Y k ω ∈ B}) = ∫⁻ ω in s, nbCountKernel m r (M k ω) B ∂P

theorem IsNBHawkesProcess.filtration_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) : ℱ k ≤ ‹MeasurableSpace Ω› :=
  h.1 k

theorem IsNBHawkesProcess.monotone_filtration {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) : Monotone ℱ :=
  h.2.1

theorem IsNBHawkesProcess.measurable_M {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) : Measurable[ℱ k] (M k) :=
  h.2.2.1 k

theorem IsNBHawkesProcess.measurable_Y {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) : Measurable[ℱ (k + 1)] (Y k) :=
  h.2.2.2.1 k

theorem IsNBHawkesProcess.ae_nonneg_init {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) : ∀ᵐ ω ∂P, ∀ i, 0 ≤ M 0 ω i :=
  h.2.2.2.2.1

theorem IsNBHawkesProcess.step_eq {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) (ω : Ω) :
    M (k + 1) ω = hawkesCountMeanStep μ β A Δt (M k ω) (Y k ω) :=
  h.2.2.2.2.2.1 k ω

theorem IsNBHawkesProcess.set_apply_Y {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ k] s)
    (B : Set (Fin m → ℕ)) :
    P (s ∩ {ω | Y k ω ∈ B}) = ∫⁻ ω in s, nbCountKernel m r (M k ω) B ∂P :=
  h.2.2.2.2.2.2 k hs B

/-- Almost-everywhere nonnegativity of `M k` at all steps `k : ℕ`. -/
theorem IsNBHawkesProcess.ae_nonneg_M {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} (hΔt : 0 < Δt)
    (hdom : MemHawkesDomain μ β A Δt) {P : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω}
    {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ M k ω i := by
  induction k with
  | zero => exact h.ae_nonneg_init
  | succ k ih =>
    filter_upwards [ih] with ω hω i
    rw [h.step_eq k ω]
    exact (hawkesCountMeanStep_pos hΔt hdom hω (Y k ω) i).2.le

/-- Restricted pushforward identity `(P.restrict s).map (Y k) = nbCountKernel m r ∘ₘ ...`
on every `ℱ k`-measurable event `s`. -/
theorem IsNBHawkesProcess.map_restrict_Y_eq_comp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ k] s) :
    (P.restrict s).map (Y k) = nbCountKernel m r ∘ₘ ((P.restrict s).map (M k)) := by
  have hMk : Measurable (M k) := (h.measurable_M k).mono (h.filtration_le k) le_rfl
  have hYk : Measurable (Y k) := (h.measurable_Y k).mono (h.filtration_le (k + 1)) le_rfl
  ext B hB
  rw [Measure.map_apply hYk hB, Measure.restrict_apply (hYk hB), Set.inter_comm]
  change P (s ∩ {ω | Y k ω ∈ B}) = _
  rw [h.set_apply_Y k hs B, Measure.bind_apply hB (nbCountKernel m r).aemeasurable]
  exact (lintegral_map (f := fun a ↦ nbCountKernel m r a B)
    ((Measure.measurable_coe hB).comp (nbCountKernel m r).measurable) hMk).symm

/-- Marginal count law `P.map (Y k) = nbCountKernel m r ∘ₘ (P.map (M k))`. -/
theorem IsNBHawkesProcess.map_Y_eq_comp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) :
    P.map (Y k) = nbCountKernel m r ∘ₘ (P.map (M k)) := by
  simpa using h.map_restrict_Y_eq_comp k MeasurableSet.univ

/-- Set-lintegral disintegration for functions of `Y k` given `ℱ k`. -/
theorem IsNBHawkesProcess.setLIntegral_Y {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ k] s)
    (f : (Fin m → ℕ) → ℝ≥0∞) :
    (∫⁻ ω in s, f (Y k ω) ∂P) =
      ∫⁻ ω in s, (∫⁻ y, f y ∂nbCountKernel m r (M k ω)) ∂P := by
  have hMk : Measurable (M k) := (h.measurable_M k).mono (h.filtration_le k) le_rfl
  have hYk : Measurable (Y k) := (h.measurable_Y k).mono (h.filtration_le (k + 1)) le_rfl
  have hf : Measurable f := Measurable.of_discrete
  have hker_int : Measurable fun x : Fin m → ℝ ↦ ∫⁻ y, f y ∂nbCountKernel m r x :=
    Measurable.lintegral_kernel_prod_right (f := fun (_ : Fin m → ℝ) y ↦ f y)
      (hf.comp measurable_snd)
  rw [← lintegral_map hf hYk, h.map_restrict_Y_eq_comp k hs,
    Measure.lintegral_bind (nbCountKernel m r).aemeasurable hf.aemeasurable,
    lintegral_map hker_int hMk]

/-- Bochner conditional expectation of `f (Y k ω)` given `ℱ k` for any `IsNBHawkesProcess`. -/
theorem IsNBHawkesProcess.condExp_Y {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ}
    {Y : ℕ → Ω → Fin m → ℕ} (h : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    {f : (Fin m → ℕ) → ℝ} (hf : Integrable (fun ω ↦ f (Y k ω)) P) :
    P[fun ω ↦ f (Y k ω) | ℱ k] =ᵐ[P] fun ω ↦ ∫ y, f y ∂nbCountKernel m r (M k ω) := by
  have : SigmaFinite (P.trim (h.filtration_le k)) :=
    isFiniteMeasure_trim (h.filtration_le k) |>.toSigmaFinite
  have hMk_F : Measurable[ℱ k] (M k) := h.measurable_M k
  have hMk : Measurable (M k) := hMk_F.mono (h.filtration_le k) le_rfl
  have hYk : Measurable (Y k) := (h.measurable_Y k).mono (h.filtration_le (k + 1)) le_rfl
  have hf_sm : StronglyMeasurable f := StronglyMeasurable.of_discrete
  let g_ker : (Fin m → ℝ) → ℝ := fun x ↦ ∫ y, f y ∂nbCountKernel m r x
  have hg_ker_sm : StronglyMeasurable g_ker :=
    StronglyMeasurable.integral_kernel_prod_right
      (f := fun (_ : Fin m → ℝ) y ↦ f y) hf_sm.comp_snd
  have hg_smF : StronglyMeasurable[ℱ k] (fun ω ↦ g_ker (M k ω)) :=
    hg_ker_sm.comp_measurable hMk_F
  have hf_map : Integrable f (nbCountKernel m r ∘ₘ (P.map (M k))) := by
    rw [← h.map_Y_eq_comp k]
    exact (integrable_map_measure hf_sm.aestronglyMeasurable hYk.aemeasurable).mpr hf
  have hg_int_map : Integrable g_ker (P.map (M k)) :=
    MeasureTheory.Integrable.integral_comp (κ := Kernel.const Unit (P.map (M k)))
      (η := nbCountKernel m r) (a := ()) (by simpa using hf_map)
  have hg_int : Integrable (fun ω ↦ g_ker (M k ω)) P :=
    (integrable_map_measure hg_ker_sm.aestronglyMeasurable hMk.aemeasurable).mp hg_int_map
  refine (ae_eq_condExp_of_forall_setIntegral_eq (h.filtration_le k) hf
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_smF.aestronglyMeasurable).symm
  intro s hs _
  have hf_on : Integrable (fun ω ↦ f (Y k ω)) (P.restrict s) := hf.integrableOn
  have hf_s_map : Integrable f (nbCountKernel m r ∘ₘ ((P.restrict s).map (M k))) := by
    rw [← h.map_restrict_Y_eq_comp k hs]
    exact (integrable_map_measure hf_sm.aestronglyMeasurable hYk.aemeasurable).mpr hf_on
  calc
    (∫ ω in s, g_ker (M k ω) ∂P)
        = ∫ x, g_ker x ∂((P.restrict s).map (M k)) :=
      (integral_map hMk.aemeasurable hg_ker_sm.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(nbCountKernel m r ∘ₘ ((P.restrict s).map (M k))) :=
      (ProbabilityTheory.Kernel.integral_comp (κ := Kernel.const Unit ((P.restrict s).map (M k)))
        (η := nbCountKernel m r) (a := ()) (by simpa using hf_s_map)).symm
    _ = ∫ y, f y ∂((P.restrict s).map (Y k)) := by
      rw [h.map_restrict_Y_eq_comp k hs]
    _ = ∫ ω in s, f (Y k ω) ∂P :=
      integral_map hYk.aemeasurable hf_sm.aestronglyMeasurable

/-! ### Canonical Ionescu--Tulcea trajectory realization and strict stationarity -/

/-- Reconstructs `M_k` from a finite trajectory prefix on homogeneous step space
`(Fin m → ℝ) × (Fin m → ℕ)`, where coordinate `0` carries `(M₀, 0)` and coordinate `j + 1`
carries `(0, Y_j)`. -/
def hawkesPrefixMean {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    (k : ℕ) → (Π _ : Finset.Iic k, (Fin m → ℝ) × (Fin m → ℕ)) → Fin m → ℝ
  | 0, x => (x ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1
  | k + 1, x =>
      hawkesCountMeanStep μ β A Δt
        (hawkesPrefixMean μ β A Δt k
          (fun i ↦ x ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩))
        (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).2

private theorem measurable_hawkesPrefixMean {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    ∀ k : ℕ, Measurable (hawkesPrefixMean μ β A Δt k)
  | 0 => measurable_fst.comp (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
  | k + 1 => by
      have ih := measurable_hawkesPrefixMean μ β A Δt k
      have hres : Measurable
          (fun x : Π _ : Finset.Iic (k + 1), (Fin m → ℝ) × (Fin m → ℕ) ↦
            fun i : Finset.Iic k ↦
              x ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hm_prev := ih.comp hres
      have hy_curr : Measurable
          (fun x : Π _ : Finset.Iic (k + 1), (Fin m → ℝ) × (Fin m → ℕ) ↦
            (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).2) :=
        measurable_snd.comp
          (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [hawkesPrefixMean, hawkesCountMeanStep_apply]
      refine (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply i).comp hm_prev))).add ?_
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      exact measurable_const.mul
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          ((measurable_pi_apply j).comp hy_curr))

/-- Step-`k` Markov transition kernel drawing `(0, Y_k)` from `nbCountKernel m r` evaluated at the
reconstructed count mean `M_k`. -/
noncomputable def hawkesStepKernel {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt r : ℝ) (k : ℕ) :
    Kernel (Π _ : Finset.Iic k, (Fin m → ℝ) × (Fin m → ℕ)) ((Fin m → ℝ) × (Fin m → ℕ)) :=
  ((nbCountKernel m r).map (fun y : Fin m → ℕ ↦ ((0 : Fin m → ℝ), y))).comap
    (hawkesPrefixMean μ β A Δt k) (measurable_hawkesPrefixMean μ β A Δt k)

instance instIsMarkovKernelHawkesStepKernel {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ) (k : ℕ) :
    IsMarkovKernel (hawkesStepKernel μ β A Δt r k) := by
  refine ⟨fun x ↦ ?_⟩
  rw [hawkesStepKernel, Kernel.comap_apply, Kernel.map_apply _ (by fun_prop)]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Canonical Ionescu--Tulcea trajectory law starting from any initial count-mean distribution
`μ₀ : Measure (Fin m → ℝ)`. -/
noncomputable def hawkesTrajectoryMeasure {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ) (μ₀ : Measure (Fin m → ℝ)) :
    Measure (ℕ → (Fin m → ℝ) × (Fin m → ℕ)) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ (Fin m → ℝ) × (Fin m → ℕ))
    (μ₀.prod (Measure.dirac 0)) (hawkesStepKernel μ β A Δt r)

instance instIsProbabilityMeasureHawkesTrajectoryMeasure {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ) (μ₀ : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (hawkesTrajectoryMeasure μ β A Δt r μ₀) := by
  rw [hawkesTrajectoryMeasure]; infer_instance

/-- Canonical count process `Y_k(ω) = (ω (k + 1)).2` on the trajectory space. -/
def hawkesTrajY {m : ℕ} (k : ℕ) (ω : ℕ → (Fin m → ℝ) × (Fin m → ℕ)) : Fin m → ℕ :=
  (ω (k + 1)).2

/-- Canonical count-mean process `M_k(ω)` on the trajectory space. -/
def hawkesTrajM {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (k : ℕ) (ω : ℕ → (Fin m → ℝ) × (Fin m → ℕ)) : Fin m → ℝ :=
  hawkesCountMeanIter μ β A Δt (ω 0).1 (fun j ↦ hawkesTrajY j ω) k

@[simp]
theorem hawkesTrajM_zero {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (ω : ℕ → (Fin m → ℝ) × (Fin m → ℕ)) :
    hawkesTrajM μ β A Δt 0 ω = (ω 0).1 := by
  rw [hawkesTrajM, hawkesCountMeanIter_zero]

@[simp]
theorem hawkesTrajM_succ {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (k : ℕ) (ω : ℕ → (Fin m → ℝ) × (Fin m → ℕ)) :
    hawkesTrajM μ β A Δt (k + 1) ω =
      hawkesCountMeanStep μ β A Δt (hawkesTrajM μ β A Δt k ω) (hawkesTrajY k ω) := by
  rw [hawkesTrajM, hawkesCountMeanIter_succ]
  rfl

private theorem hawkesPrefixMean_frestrictLe {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (k : ℕ) (ω : ℕ → (Fin m → ℝ) × (Fin m → ℕ)) :
    hawkesPrefixMean μ β A Δt k (Preorder.frestrictLe k ω) =
      hawkesTrajM μ β A Δt k ω := by
  induction k with
  | zero =>
    rw [hawkesTrajM_zero]
    rfl
  | succ k ih =>
    simp only [hawkesPrefixMean, hawkesTrajM_succ]
    have hpre : (fun i : Finset.Iic k ↦
        Preorder.frestrictLe (k + 1) ω
          ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩) =
        Preorder.frestrictLe k ω := rfl
    rw [hpre, ih]
    rfl

/-- Initial marginal `(hawkesTrajectoryMeasure ... μ₀).map (hawkesTrajM ... 0) = μ₀`. -/
theorem map_hawkesTrajM_zero {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt r : ℝ) (μ₀ : Measure (Fin m → ℝ)) :
    (hawkesTrajectoryMeasure μ β A Δt r μ₀).map (hawkesTrajM μ β A Δt 0) = μ₀ := by
  let e₀ := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ (Fin m → ℝ) × (Fin m → ℕ))
  have heq : hawkesTrajM μ β A Δt 0 = Prod.fst ∘ e₀ ∘ Preorder.frestrictLe 0 := by
    funext ω; rw [hawkesTrajM_zero]; rfl
  rw [heq,
    ← Measure.map_map measurable_fst (e₀.measurable.comp (Preorder.measurable_frestrictLe 0)),
    ← Measure.map_map e₀.measurable (Preorder.measurable_frestrictLe 0),
    hawkesTrajectoryMeasure, Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map e₀.measurable e₀.symm.measurable,
    e₀.self_comp_symm, Measure.map_id]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ← Set.prod_univ, Measure.prod_prod, measure_univ,
    mul_one]

/-- Every initial probability measure `μ₀` supported on `[0, ∞)^m` induces a canonical
`IsNBHawkesProcess` via `hawkesTrajectoryMeasure`. -/
theorem isNBHawkesProcess_hawkesTrajectoryMeasure {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt r : ℝ) (μ₀ : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ x ∂μ₀, ∀ i, 0 ≤ x i) :
    IsNBHawkesProcess μ β A Δt r (hawkesTrajectoryMeasure μ β A Δt r μ₀)
      (Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → ℝ) × (Fin m → ℕ)))
      (hawkesTrajM μ β A Δt) hawkesTrajY := by
  refine ⟨fun k ↦ Filtration.piLE.le k, fun _ _ hle ↦ Filtration.piLE.mono hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hM_eq : hawkesTrajM μ β A Δt k =
        hawkesPrefixMean μ β A Δt k ∘ Preorder.frestrictLe k := by
      funext ω; exact (hawkesPrefixMean_frestrictLe μ β A Δt k ω).symm
    rw [hM_eq, Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_hawkesPrefixMean μ β A Δt k).comp (comap_measurable _)
  · intro k
    have hY_eq : (hawkesTrajY k : (ℕ → (Fin m → ℝ) × (Fin m → ℕ)) → Fin m → ℕ) =
        (fun x : Π _ : Finset.Iic (k + 1), (Fin m → ℝ) × (Fin m → ℕ) ↦
          (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).2) ∘ Preorder.frestrictLe (k + 1) := by
      funext ω; rfl
    rw [hY_eq, Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_snd.comp
      (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))).comp
      (comap_measurable _)
  · have hmap := map_hawkesTrajM_zero μ β A Δt r μ₀
    have hm0_eq : hawkesTrajM μ β A Δt 0 = fun ω ↦ (ω 0).1 := by
      funext ω; exact hawkesTrajM_zero μ β A Δt ω
    have hm0 : Measurable (hawkesTrajM μ β A Δt 0) := by
      rw [hm0_eq]; exact measurable_fst.comp (measurable_pi_apply 0)
    exact ae_of_ae_map hm0.aemeasurable (by rwa [hmap])
  · intro k ω
    exact hawkesTrajM_succ μ β A Δt k ω
  · intro k s hs B
    rw [Filtration.piLE_eq_comap_frestrictLe] at hs
    rcases hs with ⟨t, ht, rfl⟩
    have hprod := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ (Fin m → ℝ) × (Fin m → ℕ))
      (μ₀ := μ₀.prod (Measure.dirac 0)) (κ := hawkesStepKernel μ β A Δt r) (a := k)
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    have hUB : MeasurableSet ((Set.univ : Set (Fin m → ℝ)) ×ˢ B) := MeasurableSet.univ.prod hB
    have h1 : hawkesTrajectoryMeasure μ β A Δt r μ₀
          (Preorder.frestrictLe k ⁻¹' t ∩ {ω | hawkesTrajY k ω ∈ B}) =
        ((hawkesTrajectoryMeasure μ β A Δt r μ₀).map
          fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1)))
          (t ×ˢ ((Set.univ : Set (Fin m → ℝ)) ×ˢ B)) := by
      rw [Measure.map_apply
        ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))) (ht.prod hUB)]
      congr 1; ext ω; simp [hawkesTrajY]
    rw [h1, hawkesTrajectoryMeasure, ← hprod, Measure.compProd_apply_prod ht hUB]
    have hker_meas : Measurable fun x : Π _ : Finset.Iic k, (Fin m → ℝ) × (Fin m → ℕ) ↦
        hawkesStepKernel μ β A Δt r k x ((Set.univ : Set (Fin m → ℝ)) ×ˢ B) :=
      (Measure.measurable_coe hUB).comp (hawkesStepKernel μ β A Δt r k).measurable
    rw [setLIntegral_map ht hker_meas (Preorder.measurable_frestrictLe k)]
    refine lintegral_congr fun ω ↦ ?_
    rw [hawkesStepKernel, Kernel.comap_apply,
      Kernel.map_apply' _ (by fun_prop) _ hUB,
      hawkesPrefixMean_frestrictLe]
    congr 1; ext y; simp

/-- Strict stationarity of a discrete-time process `Z : ℕ → Ω → α` under `P`: all finite-horizon
joint distributions are invariant under time shifts. -/
def IsStrictlyStationary {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (Z : ℕ → Ω → α) : Prop :=
  ∀ (d : ℕ), P.map (fun ω (j : Fin d) ↦ Z (j.1 + 1) ω) = P.map (fun ω (j : Fin d) ↦ Z j.1 ω)

/-- Strict stationarity implies identical single-time marginals `P.map (Z k) = P.map (Z 0)`. -/
theorem IsStrictlyStationary.map_eq_zero {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Z : ℕ → Ω → α} (hstat : IsStrictlyStationary P Z)
    (hZ : ∀ k, Measurable (Z k)) (k : ℕ) :
    P.map (Z k) = P.map (Z 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd := hstat (k + 1)
    let proj : (Fin (k + 1) → α) → α := fun f ↦ f ⟨k, Nat.lt_succ_self k⟩
    have hproj : Measurable proj := measurable_pi_apply _
    have h1 : proj ∘ (fun ω (j : Fin (k + 1)) ↦ Z (j.1 + 1) ω) = Z (k + 1) := rfl
    have h2 : proj ∘ (fun ω (j : Fin (k + 1)) ↦ Z j.1 ω) = Z k := rfl
    have hm1 : Measurable fun ω (j : Fin (k + 1)) ↦ Z (j.1 + 1) ω :=
      measurable_pi_iff.mpr fun j ↦ hZ (j.1 + 1)
    have hm2 : Measurable fun ω (j : Fin (k + 1)) ↦ Z j.1 ω :=
      measurable_pi_iff.mpr fun j ↦ hZ j.1
    calc
      P.map (Z (k + 1)) = (P.map fun ω (j : Fin (k + 1)) ↦ Z (j.1 + 1) ω).map proj := by
        rw [Measure.map_map hproj hm1, h1]
      _ = (P.map fun ω (j : Fin (k + 1)) ↦ Z j.1 ω).map proj := by rw [hd]
      _ = P.map (Z k) := by rw [Measure.map_map hproj hm2, h2]
      _ = P.map (Z 0) := ih

end Papers.arxiv_2610_22742
