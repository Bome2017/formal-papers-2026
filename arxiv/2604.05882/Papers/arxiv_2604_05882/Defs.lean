module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Shuo Wang, "Lecture Note for Bounded
   Controls in Continuous-Time and Control of Several Variables", arXiv:2604.05882,
   https://arxiv.org/abs/2604.05882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Core Definitions and Bridges for Bounded Continuous-Time Optimal Control

Foundational definitions, canonical-carrier bridges, scalar clamping identities, and
box-constrained complementary sign conditions supporting the formalization of Louis Shuo Wang's
lecture note *Lecture Note for Bounded Controls in Continuous-Time and Control of Several
Variables* (`arXiv:2604.05882`, `ch8.tex`).

## Main declarations

- `Papers.arxiv_2604_05882.clampInterval`: scalar box clamping `min b (max a u)` and its
  bridge to `Set.projIcc`.
- `Papers.arxiv_2604_05882.IsAdmissibleProcess`: Carathéodory admissible control process on
  `[t₀, t₁]` for Bolza problems, together with its bridge from
  `Dynamics.IsPiecewiseAdmissibleProcess` and `ODE.absolutelyContinuousOnInterval` derivative
  equivalences.
- `Papers.arxiv_2604_05882.SignConditionsMax`, `Papers.arxiv_2604_05882.ComplementaryMax`,
  `Papers.arxiv_2604_05882.SignConditionsMin`, `Papers.arxiv_2604_05882.ComplementaryMin`:
  scalar box first-order sign logic and complementary conditions, equivalences on nondegenerate
  intervals `a < b`, normal-cone equivalence, and Fermat/derivative implications from `IsMaxOn`
  and `IsMinOn`.
- `Papers.arxiv_2604_05882.pontryaginHamiltonian_real`,
  `Papers.arxiv_2604_05882.pontryaginHamiltonian_euclidean`: coordinate evaluations of the
  canonical `Dynamics.pontryaginHamiltonian`.

## Source correspondence

- `ch8.tex:78-113` (`\label{eq:bolza}`, Definition of Hamiltonian):
  `IsAdmissibleProcess`, `Dynamics.bolzaCost`, `Dynamics.pontryaginHamiltonian`,
  `pontryaginHamiltonian_real`, `pontryaginHamiltonian_euclidean`.
- `ch8.tex:150-180`: `SignConditionsMax`, `ComplementaryMax`,
  `SignConditionsMin`, `ComplementaryMin`, and equivalence/optimality lemmas.
- `ch8.tex:205-212`: `clampInterval`, `clampInterval_eq_projIcc`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2604_05882

/-! ### Clamping onto a closed interval -/

section ClampInterval

/-- Scalar interval clamping `min b (max a u)` onto `[a, b]`. -/
@[expose] def clampInterval (a b u : ℝ) : ℝ :=
  min b (max a u)

/-- Definitional unfolding of `clampInterval`. -/
lemma clampInterval_def (a b : ℝ) :
    clampInterval a b = fun u ↦ min b (max a u) :=
  rfl

/-- Pointwise evaluation of `clampInterval`. -/
@[simp, grind =]
lemma clampInterval_apply (a b u : ℝ) :
    clampInterval a b u = min b (max a u) :=
  rfl

/-- When `a ≤ b`, `clampInterval a b u` coincides with the canonical `Mathlib` interval projection
`(Set.projIcc a b hab u : ℝ)`. -/
lemma clampInterval_eq_projIcc {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    clampInterval a b u = (Set.projIcc a b hab u : ℝ) := by
  rw [clampInterval_apply, Set.coe_projIcc]
  rcases le_total a u with hau | hua
  · rw [max_eq_right hau]
    rcases le_total u b with hub | hbu
    · rw [min_eq_right hub, max_eq_right hau]
    · rw [min_eq_left hbu, max_eq_right hab]
  · rw [max_eq_left hua, min_eq_right hab, min_eq_right (hua.trans hab), max_eq_left hua]

/-- For `a ≤ b`, `clampInterval a b u` always lies in `Icc a b`. -/
lemma clampInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    clampInterval a b u ∈ Icc a b := by
  rw [clampInterval_eq_projIcc hab]
  exact (Set.projIcc a b hab u).property

/-- Left clamping regime: if `u ≤ a ≤ b`, then `clampInterval a b u = a`. -/
lemma clampInterval_of_le_left {a b u : ℝ} (hab : a ≤ b) (hua : u ≤ a) :
    clampInterval a b u = a := by
  rw [clampInterval_eq_projIcc hab, Set.projIcc_of_le_left hab hua]

/-- Interior/feasible clamping regime: if `u ∈ Icc a b`, then `clampInterval a b u = u`. -/
lemma clampInterval_of_mem {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc a b) :
    clampInterval a b u = u := by
  rw [clampInterval_eq_projIcc hab, Set.projIcc_of_mem hab hu]

/-- Right clamping regime: if `a ≤ b ≤ u`, then `clampInterval a b u = b`. -/
lemma clampInterval_of_right_le {a b u : ℝ} (hab : a ≤ b) (hbu : b ≤ u) :
    clampInterval a b u = b := by
  rw [clampInterval_eq_projIcc hab, Set.projIcc_of_right_le hab hbu]

/-- Exact characterization of left saturation on a nondegenerate interval `a < b`. -/
lemma clampInterval_eq_left_iff {a b u : ℝ} (hab : a < b) :
    clampInterval a b u = a ↔ u ≤ a := by
  rw [clampInterval_eq_projIcc hab.le]
  have hsub : (Set.projIcc a b hab.le u : ℝ) = a ↔
      Set.projIcc a b hab.le u = ⟨a, left_mem_Icc.mpr hab.le⟩ :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [hsub, Set.projIcc_eq_left hab]

/-- Exact characterization of right saturation on a nondegenerate interval `a < b`. -/
lemma clampInterval_eq_right_iff {a b u : ℝ} (hab : a < b) :
    clampInterval a b u = b ↔ b ≤ u := by
  rw [clampInterval_eq_projIcc hab.le]
  have hsub : (Set.projIcc a b hab.le u : ℝ) = b ↔
      Set.projIcc a b hab.le u = ⟨b, right_mem_Icc.mpr hab.le⟩ :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [hsub, Set.projIcc_eq_right hab]

/-- Exact characterization of strict interior clamping on `a ≤ b`. -/
lemma clampInterval_mem_Ioo_iff {a b u : ℝ} (hab : a ≤ b) :
    clampInterval a b u ∈ Ioo a b ↔ u ∈ Ioo a b := by
  rw [clampInterval_eq_projIcc hab]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := Set.eq_of_coe_projIcc_eq rfl h
    rwa [heq]
  · rw [Set.projIcc_of_mem hab (Ioo_subset_Icc_self h)]
    exact h

/-- `clampInterval a b` is monotone in `u`. -/
lemma monotone_clampInterval {a b : ℝ} (hab : a ≤ b) : Monotone (clampInterval a b) := by
  intro u v huv
  simp only [clampInterval_eq_projIcc hab]
  exact Set.monotone_projIcc hab huv

/-- `clampInterval a b` is nonexpansive (`1`-Lipschitz) when `a ≤ b`. -/
lemma abs_clampInterval_sub_le {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    |clampInterval a b u - clampInterval a b v| ≤ |u - v| := by
  simp only [clampInterval_eq_projIcc hab]
  exact Set.abs_projIcc_sub_projIcc hab

end ClampInterval

/-! ### Hamiltonian coordinate evaluations -/

section HamiltonianCoordinates

/-- Evaluation of `Dynamics.pontryaginHamiltonian` for scalar state `x, p : ℝ`. -/
lemma pontryaginHamiltonian_real {U : Type*} (g : ℝ → ℝ → U → ℝ) (f : ℝ → ℝ → U → ℝ)
    (t x p : ℝ) (u : U) :
    Dynamics.pontryaginHamiltonian g f t x p u = f t x u + p * g t x u := by
  rw [Dynamics.pontryaginHamiltonian_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Evaluation of `Dynamics.pontryaginHamiltonian` in `EuclideanSpace ℝ (Fin n)` via dot product
`p ⬝ᵥ g t x u`, matching `f(t, x, u) + λᵀ g(t, x, u)`. -/
lemma pontryaginHamiltonian_euclidean {n : ℕ} {U : Type*}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → U → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (u : U) :
    Dynamics.pontryaginHamiltonian g f t x p u =
      f t x u + (WithLp.ofLp p) ⬝ᵥ (WithLp.ofLp (g t x u)) := by
  rw [Dynamics.pontryaginHamiltonian_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

end HamiltonianCoordinates

/-! ### Carathéodory admissible control processes -/

section AdmissibleProcess

/-- A pair `(x, u)` is an **admissible control process** on `[t₀, t₁]` for dynamics `g`, running
cost `f`, control constraint set `U`, and initial state `x₀` if `x t₀ = x₀`, `x` is continuous on
`[t₀, t₁]`, `u t ∈ U` on `[t₀, t₁]`, `u` is almost everywhere strongly measurable on `[t₀, t₁]`,
`t ↦ g t (x t) (u t)` and `t ↦ f t (x t) (u t)` are interval-integrable on `t₀..t₁`, and `x`
satisfies the Carathéodory integral equation `x t = x₀ + ∫ s in t₀..t, g s (x s) (u s)` on
`[t₀, t₁]`. -/
@[expose] def IsAdmissibleProcess {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V]
    (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ) (U : Set V)
    (t₀ t₁ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → V) : Prop :=
  x t₀ = x₀ ∧ ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, u t ∈ U) ∧
    AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁)) ∧
    IntervalIntegrable (fun t ↦ g t (x t) (u t)) volume t₀ t₁ ∧
    IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume t₀ t₁ ∧
    ∀ t ∈ Icc t₀ t₁, x t = x₀ + ∫ s in t₀..t, g s (x s) (u s)

/-- Definitional unfolding of `IsAdmissibleProcess`. -/
lemma isAdmissibleProcess_def {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V]
    (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ) (U : Set V)
    (t₀ t₁ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → V) :
    IsAdmissibleProcess g f U t₀ t₁ x₀ x u =
      (x t₀ = x₀ ∧ ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, u t ∈ U) ∧
        AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁)) ∧
        IntervalIntegrable (fun t ↦ g t (x t) (u t)) volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume t₀ t₁ ∧
        ∀ t ∈ Icc t₀ t₁, x t = x₀ + ∫ s in t₀..t, g s (x s) (u s)) :=
  rfl

/-- Equivalence characterization of `IsAdmissibleProcess`. -/
@[simp, grind =]
lemma isAdmissibleProcess_iff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → V} :
    IsAdmissibleProcess g f U t₀ t₁ x₀ x u ↔
      x t₀ = x₀ ∧ ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, u t ∈ U) ∧
        AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁)) ∧
        IntervalIntegrable (fun t ↦ g t (x t) (u t)) volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume t₀ t₁ ∧
        ∀ t ∈ Icc t₀ t₁, x t = x₀ + ∫ s in t₀..t, g s (x s) (u s) :=
  Iff.rfl

/-- An `IsAdmissibleProcess` on `[t₀, t₁]` (`t₀ ≤ t₁`) has an absolutely continuous state
trajectory with derivative `g t (x t) (u t)` almost everywhere on `[t₀, t₁]`. -/
lemma IsAdmissibleProcess.absolutelyContinuous_and_ae_hasDerivAt
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ : E} {x : ℝ → E} {u : ℝ → V}
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u) :
    AbsolutelyContinuousOnInterval x t₀ t₁ ∧
      ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x (g t (x t) (u t)) t := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx₀, -, -, -, hg_int, -, hsol⟩
  have hg_on : IntegrableOn (fun t ↦ g t (x t) (u t)) (Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hg_int
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht hg_on).mpr ?_
  intro t ht_mem
  rw [hx₀]
  exact hsol t ht_mem

/-- Every `Dynamics.IsPiecewiseAdmissibleProcess` on `[t₀, t₁]` (`t₀ ≤ t₁`) whose control is
almost everywhere strongly measurable is an `IsAdmissibleProcess`. -/
lemma IsAdmissibleProcess.of_piecewise
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace V]
    {g : ℝ → H → V → H} {f : ℝ → H → V → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ : H} {x : ℝ → H} {u : ℝ → V}
    (hpw : Dynamics.IsPiecewiseAdmissibleProcess g f U t₀ t₁ x₀ x u)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁))) :
    IsAdmissibleProcess g f U t₀ t₁ x₀ x u := by
  rcases Dynamics.isPiecewiseAdmissibleProcess_iff.mp hpw with
    ⟨hx₀, hx_cont, hu_mem, hg_int, hf_int, F, hderiv⟩
  refine ⟨hx₀, hx_cont, hu_mem, hu_meas, hg_int, hf_int, fun t ht_mem ↦ ?_⟩
  have hsub_Icc : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht_mem.2
  have hx_cont_sub : ContinuousOn x (uIcc t₀ t) := by
    rw [uIcc_of_le ht_mem.1]
    exact hx_cont.mono hsub_Icc
  have hderiv_sub : ∀ s ∈ Ioo (min t₀ t) (max t₀ t) \ (F : Set ℝ),
      HasDerivAt x (g s (x s) (u s)) s := by
    intro s hs
    rw [min_eq_left ht_mem.1, max_eq_right ht_mem.1] at hs
    exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht_mem.2⟩, hs.2⟩
  have hg_int_sub : IntervalIntegrable (fun s ↦ g s (x s) (u s)) volume t₀ t :=
    hg_int.mono_set (by rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact hsub_Icc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    hx_cont_sub hderiv_sub hg_int_sub
  rw [hftc, hx₀, add_sub_cancel]

/-- Modifying the control `u` on a null set within `[t₀, t₁]` (preserving `U`-valuedness on
`[t₀, t₁]`) preserves `IsAdmissibleProcess` and `Dynamics.bolzaCost`. -/
lemma IsAdmissibleProcess.congr_control_ae
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ : E} {x : ℝ → E} {u u' : ℝ → V}
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u)
    (hu' : ∀ t ∈ Icc t₀ t₁, u' t ∈ U)
    (hae : u =ᵐ[volume.restrict (Icc t₀ t₁)] u') :
    IsAdmissibleProcess g f U t₀ t₁ x₀ x u' ∧
      Dynamics.bolzaCost f φ t₀ t₁ x u' = Dynamics.bolzaCost f φ t₀ t₁ x u := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx₀, hx_cont, -, hu_meas, hg_int, hf_int, hsol⟩
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Icc t₀ t₁)) :=
    hu_meas.congr hae
  have hae_g : (fun t ↦ g t (x t) (u t)) =ᵐ[volume.restrict (Icc t₀ t₁)]
      fun t ↦ g t (x t) (u' t) :=
    hae.mono fun t htu ↦ by simp only [htu]
  have hae_f : (fun t ↦ f t (x t) (u t)) =ᵐ[volume.restrict (Icc t₀ t₁)]
      fun t ↦ f t (x t) (u' t) :=
    hae.mono fun t htu ↦ by simp only [htu]
  have hg'_int : IntervalIntegrable (fun t ↦ g t (x t) (u' t)) volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hg_int ⊢
    exact hg_int.congr_fun_ae hae_g
  have hf'_int : IntervalIntegrable (fun t ↦ f t (x t) (u' t)) volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hf_int ⊢
    exact hf_int.congr_fun_ae hae_f
  have hsol' : ∀ t ∈ Icc t₀ t₁, x t = x₀ + ∫ s in t₀..t, g s (x s) (u' s) := by
    intro t ht_mem
    rw [hsol t ht_mem]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_g] with s hs hs_mem
    rw [uIoc_of_le ht_mem.1] at hs_mem
    exact hs ⟨hs_mem.1.le, hs_mem.2.trans ht_mem.2⟩
  have hcost : Dynamics.bolzaCost f φ t₀ t₁ x u' = Dynamics.bolzaCost f φ t₀ t₁ x u := by
    simp only [Dynamics.bolzaCost_apply]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_f] with s hs hs_mem
    rw [uIoc_of_le ht] at hs_mem
    exact (hs ⟨hs_mem.1.le, hs_mem.2⟩).symm
  exact ⟨⟨hx₀, hx_cont, hu', hu'_meas, hg'_int, hf'_int, hsol'⟩, hcost⟩

end AdmissibleProcess

/-! ### Scalar box complementary sign conditions -/

section SignConditions

/-- Sign logic for maximization on `[a, b]` with scalar control derivative `d = H_u`:
`d < 0 → u = a`, `d = 0 → a ≤ u ≤ b`, and `0 < d → u = b`. -/
@[expose] def SignConditionsMax (a b u d : ℝ) : Prop :=
  (d < 0 → u = a) ∧ (d = 0 → a ≤ u ∧ u ≤ b) ∧ (0 < d → u = b)

/-- Definitional unfolding of `SignConditionsMax`. -/
lemma signConditionsMax_def (a b u d : ℝ) :
    SignConditionsMax a b u d =
      ((d < 0 → u = a) ∧ (d = 0 → a ≤ u ∧ u ≤ b) ∧ (0 < d → u = b)) :=
  rfl

/-- Equivalence characterization of `SignConditionsMax`. -/
@[simp, grind =]
lemma signConditionsMax_iff {a b u d : ℝ} :
    SignConditionsMax a b u d ↔
      (d < 0 → u = a) ∧ (d = 0 → a ≤ u ∧ u ≤ b) ∧ (0 < d → u = b) :=
  Iff.rfl

/-- Complementary slackness form for maximization on `[a, b]` with `d = H_u`:
`u = a → d ≤ 0`, `a < u < b → d = 0`, and `u = b → 0 ≤ d`. -/
@[expose] def ComplementaryMax (a b u d : ℝ) : Prop :=
  (u = a → d ≤ 0) ∧ (u ∈ Ioo a b → d = 0) ∧ (u = b → 0 ≤ d)

/-- Definitional unfolding of `ComplementaryMax`. -/
lemma complementaryMax_def (a b u d : ℝ) :
    ComplementaryMax a b u d =
      ((u = a → d ≤ 0) ∧ (u ∈ Ioo a b → d = 0) ∧ (u = b → 0 ≤ d)) :=
  rfl

/-- Equivalence characterization of `ComplementaryMax`. -/
@[simp, grind =]
lemma complementaryMax_iff {a b u d : ℝ} :
    ComplementaryMax a b u d ↔
      (u = a → d ≤ 0) ∧ (u ∈ Ioo a b → d = 0) ∧ (u = b → 0 ≤ d) :=
  Iff.rfl

/-- Sign logic for minimization on `[a, b]` with scalar control derivative `d = H_u`:
`0 < d → u = a`, `d = 0 → a ≤ u ≤ b`, and `d < 0 → u = b`. -/
@[expose] def SignConditionsMin (a b u d : ℝ) : Prop :=
  (0 < d → u = a) ∧ (d = 0 → a ≤ u ∧ u ≤ b) ∧ (d < 0 → u = b)

/-- Definitional unfolding of `SignConditionsMin`. -/
lemma signConditionsMin_def (a b u d : ℝ) :
    SignConditionsMin a b u d =
      ((0 < d → u = a) ∧ (d = 0 → a ≤ u ∧ u ≤ b) ∧ (d < 0 → u = b)) :=
  rfl

/-- Equivalence characterization of `SignConditionsMin`. -/
@[simp, grind =]
lemma signConditionsMin_iff {a b u d : ℝ} :
    SignConditionsMin a b u d ↔
      (0 < d → u = a) ∧ (d = 0 → a ≤ u ∧ u ≤ b) ∧ (d < 0 → u = b) :=
  Iff.rfl

/-- Complementary slackness form for minimization on `[a, b]` with `d = H_u`:
`u = a → 0 ≤ d`, `a < u < b → d = 0`, and `u = b → d ≤ 0`. -/
@[expose] def ComplementaryMin (a b u d : ℝ) : Prop :=
  (u = a → 0 ≤ d) ∧ (u ∈ Ioo a b → d = 0) ∧ (u = b → d ≤ 0)

/-- Definitional unfolding of `ComplementaryMin`. -/
lemma complementaryMin_def (a b u d : ℝ) :
    ComplementaryMin a b u d =
      ((u = a → 0 ≤ d) ∧ (u ∈ Ioo a b → d = 0) ∧ (u = b → d ≤ 0)) :=
  rfl

/-- Equivalence characterization of `ComplementaryMin`. -/
@[simp, grind =]
lemma complementaryMin_iff {a b u d : ℝ} :
    ComplementaryMin a b u d ↔
      (u = a → 0 ≤ d) ∧ (u ∈ Ioo a b → d = 0) ∧ (u = b → d ≤ 0) :=
  Iff.rfl

/-- Sign-reversal equivalence between maximization and minimization sign logic. -/
lemma signConditionsMin_iff_signConditionsMax_neg {a b u d : ℝ} :
    SignConditionsMin a b u d ↔ SignConditionsMax a b u (-d) := by
  simp only [signConditionsMin_iff, signConditionsMax_iff, neg_lt_zero, neg_eq_zero, neg_pos]

/-- Sign-reversal equivalence between minimization and maximization complementarity. -/
lemma complementaryMin_iff_complementaryMax_neg {a b u d : ℝ} :
    ComplementaryMin a b u d ↔ ComplementaryMax a b u (-d) := by
  simp only [complementaryMin_iff, complementaryMax_iff, neg_nonpos, neg_eq_zero, neg_nonneg]

/-- On a nondegenerate interval `a < b`, for any `u ∈ Icc a b`, the maximization sign logic
`SignConditionsMax` is equivalent to the complementary slackness system `ComplementaryMax`. -/
theorem signConditionsMax_iff_complementaryMax {a b u d : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) :
    SignConditionsMax a b u d ↔ ComplementaryMax a b u d := by
  refine ⟨fun ⟨hneg, _, hpos⟩ ↦ ⟨fun hua ↦ ?_, fun huIoo ↦ ?_, fun hub ↦ ?_⟩,
    fun ⟨ha, hIoo, hb⟩ ↦ ⟨fun hd ↦ ?_, fun _ ↦ hu, fun hd ↦ ?_⟩⟩
  · by_contra hgt
    push Not at hgt
    have := hpos hgt
    linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hneg hlt; linarith [huIoo.1]
    · have := hpos hgt; linarith [huIoo.2]
  · by_contra hlt
    push Not at hlt
    have := hneg hlt
    linarith
  · rcases eq_or_lt_of_le hu.1 with rfl | hau
    · rfl
    · rcases eq_or_lt_of_le hu.2 with rfl | hub
      · linarith [hb rfl]
      · linarith [hIoo ⟨hau, hub⟩]
  · rcases eq_or_lt_of_le hu.2 with rfl | hub
    · rfl
    · rcases eq_or_lt_of_le hu.1 with rfl | hau
      · linarith [ha rfl]
      · linarith [hIoo ⟨hau, hub⟩]

/-- On a nondegenerate interval `a < b`, for any `u ∈ Icc a b`, the minimization sign logic
`SignConditionsMin` is equivalent to `ComplementaryMin`. -/
theorem signConditionsMin_iff_complementaryMin {a b u d : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) :
    SignConditionsMin a b u d ↔ ComplementaryMin a b u d := by
  rw [signConditionsMin_iff_signConditionsMax_neg, complementaryMin_iff_complementaryMax_neg]
  exact signConditionsMax_iff_complementaryMax hab hu

/-- On a nondegenerate interval `a < b` with `u ∈ Icc a b`, `ComplementaryMax a b u d` is
equivalent to the normal-cone inclusion `d ∈ Optimization.normalCone (Icc a b) u`. -/
theorem complementaryMax_iff_mem_normalCone {a b u d : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) :
    ComplementaryMax a b u d ↔ d ∈ Optimization.normalCone (Icc a b) u := by
  rw [Optimization.mem_normalCone_iff, complementaryMax_iff]
  refine ⟨fun ⟨ha, hIoo, hb⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩, fun ⟨_, hvi⟩ ↦ ⟨fun hua ↦ ?_, fun huIoo ↦ ?_,
    fun hub ↦ ?_⟩⟩
  · rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rcases eq_or_lt_of_le hu.1 with rfl | hau
    · exact mul_nonpos_of_nonpos_of_nonneg (ha rfl) (sub_nonneg.mpr hv.1)
    · rcases eq_or_lt_of_le hu.2 with rfl | hub
      · exact mul_nonpos_of_nonneg_of_nonpos (hb rfl) (sub_nonpos.mpr hv.2)
      · rw [hIoo ⟨hau, hub⟩, zero_mul]
  · have h := hvi b (right_mem_Icc.mpr hab.le)
    rw [hua, RCLike.inner_apply, conj_trivial, mul_comm] at h
    exact nonpos_of_mul_nonpos_left h (sub_pos.mpr hab)
  · have h1 := hvi a (left_mem_Icc.mpr hab.le)
    have h2 := hvi b (right_mem_Icc.mpr hab.le)
    rw [RCLike.inner_apply, conj_trivial, mul_comm] at h1 h2
    have hge : 0 ≤ d := nonneg_of_mul_nonpos_left h1 (sub_neg.mpr huIoo.1)
    have hle : d ≤ 0 := nonpos_of_mul_nonpos_left h2 (sub_pos.mpr huIoo.2)
    exact le_antisymm hle hge
  · have h := hvi a (left_mem_Icc.mpr hab.le)
    rw [hub, RCLike.inner_apply, conj_trivial, mul_comm] at h
    exact nonneg_of_mul_nonpos_left h (sub_neg.mpr hab)

/-- Necessary first-order complementary conditions for a maximizer `u ∈ Icc a b` of a scalar
differentiable function `h` on `[a, b]` (`a < b`). -/
theorem complementaryMax_of_hasDerivAt_isMaxOn {h : ℝ → ℝ} {a b u d : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) (hmax : IsMaxOn h (Icc a b) u)
    (hd : HasDerivAt h d u) :
    ComplementaryMax a b u d := by
  rw [complementaryMax_iff_mem_normalCone hab hu, Optimization.mem_normalCone_iff]
  refine ⟨hu, fun v hv ↦ ?_⟩
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
  by_contra hpos
  push Not at hpos
  have hline : HasDerivAt (fun ε : ℝ ↦ h (u + ε * (v - u))) (d * (v - u)) 0 := by
    have hinner : HasDerivAt (fun ε : ℝ ↦ u + ε * (v - u)) (v - u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v - u)).const_add u
    exact HasDerivAt.comp (0 : ℝ) (by simpa using hd) hinner
  have htend := hline.tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add, zero_mul, add_zero] at htend
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (ε⁻¹ * (h (u + ε * (v - u)) - h u)) :=
    htend.eventually (lt_mem_nhds hpos)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one)
      fun ε hε hposε ↦ ⟨hposε, hε⟩)
  obtain ⟨ε, hε_slope, hε_mem⟩ := (hev.and hmem).exists
  have hconv : u + ε * (v - u) ∈ Icc a b := by
    rw [show u + ε * (v - u) = (1 - ε) * u + ε * v by ring]
    exact convex_Icc a b hu hv (sub_nonneg.mpr hε_mem.2.le) hε_mem.1.le (sub_add_cancel 1 ε)
  have hle : h (u + ε * (v - u)) - h u ≤ 0 := sub_nonpos.mpr (hmax hconv)
  have hnonpos : ε⁻¹ * (h (u + ε * (v - u)) - h u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε_mem.1.le) hle
  linarith

/-- Necessary first-order complementary conditions for a minimizer `u ∈ Icc a b` of a scalar
differentiable function `h` on `[a, b]` (`a < b`). -/
theorem complementaryMin_of_hasDerivAt_isMinOn {h : ℝ → ℝ} {a b u d : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) (hmin : IsMinOn h (Icc a b) u)
    (hd : HasDerivAt h d u) :
    ComplementaryMin a b u d := by
  rw [complementaryMin_iff_complementaryMax_neg]
  exact complementaryMax_of_hasDerivAt_isMaxOn hab hu hmin.neg hd.neg

end SignConditions

end Papers.arxiv_2604_05882
