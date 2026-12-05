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

public import Papers.arxiv_2604_05882.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Higher-Order ODE Reductions and Isoperimetric Constraints

Formalization of Sections 2.6 and 2.7 of Louis Shuo Wang's lecture note
*Lecture Note for Bounded Controls in Continuous-Time and Control of Several Variables*
(`arXiv:2604.05882`, `ch8.tex`).

## Main declarations

- **§2.6 Higher-order ODEs as first-order systems**: `liftHigherOrderState`,
  `higherOrderSystemRHS`, `HigherOrderODESolutionOn`, `FirstOrderLiftedSolutionOn`,
  `higherOrderODESolutionOn_iff_firstOrderLiftedSolutionOn`, `firstOrderLiftedSolutionOn_recover`,
  `higherOrderODESolutionOn_to_isAdmissibleProcess`, `secondOrderDyn`, `secondOrderRunCost`,
  `secondOrderHamiltonian_eval`, `secondOrder_lift_and_firstOrder_bvp`, and
  `secondOrder_unbounded_below`.
- **§2.7 Isoperimetric constraints**: `isoAuxState`, `isoAugDyn`,
  `iso_to_augmented_admissible`, `augmented_to_iso_admissible`, `iso_problem_iff_augmented_problem`,
  `isoExDyn`, `isoExRunCost`, `isoExOptControl`, `isoExOptX`, `isoExOptZ`, `isoExLam1`,
  `isoExLam2`, `isoExOpt_eqs_and_constraints`, `isoExOpt_isAdmissible`,
  `isoExOpt_cost_eq_fourteen`, `isoExOpt_cost_identity`, and
  `isoExOpt_isGlobalMin_and_unique`.

## Source correspondence

- `ch8.tex:864-930`: §2.6 Higher-order differential equations as systems and second-order example.
- `ch8.tex:931-1015`: §2.7 Isoperimetric constraints and worked example.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2604_05882

/-! ### Private calculus and product-integral helpers -/

section Helpers

private lemma hasDerivAt_integral_sub {g : ℝ → ℝ} {a b x₀ : ℝ} (hab : a ≤ b)
    {x : ℝ → ℝ} (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, g s)
    (hg : IntervalIntegrable g volume a b) :
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g t) t := by
  have h0 : x a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hsol a (left_mem_Icc.mpr hab)
  rw [← h0] at hsol
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg)).mpr hsol

private lemma integral_mul_deriv_add_deriv_mul_eq_sub {φ x u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ_ac : AbsolutelyContinuousOnInterval φ a b)
    (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt φ (v t) t)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (u t) t)
    (hprod_int : IntervalIntegrable (fun t ↦ φ t * u t + v t * x t) volume a b) :
    ∫ t in a..b, (φ t * u t + v t * x t) = φ b * x b - φ a * x a := by
  have hpac : AbsolutelyContinuousOnInterval (fun t ↦ φ t * x t) a b := hφ_ac.mul hx_ac
  have hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun t ↦ φ t * x t) (φ t * u t + v t * x t) t := by
    filter_upwards [hφ_deriv, hx_deriv] with t hφ hx
    simpa only [add_comm, mul_comm (v t) (x t)] using (hφ.fun_mul hx).congr_deriv (by ring)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hprod_int)).mp ⟨hpac, hp_deriv⟩
  have h1 := heq b (right_mem_Icc.mpr hab)
  linarith

private lemma sq_integral_eq_zero_iff_ae_eq {u ustar : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun t ↦ (u t - ustar t) ^ 2) volume a b) :
    ∫ t in a..b, (u t - ustar t) ^ 2 = 0 ↔ u =ᵐ[volume.restrict (Icc a b)] ustar := by
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun t ↦ sq_nonneg _) hint]
  have hIoc_Icc : volume.restrict (Ioc a b ∪ Ioc b a) = volume.restrict (Icc a b) := by
    have hunion : Ioc a b ∪ Ioc b a = Ioc a b := by
      ext t; simp only [mem_union, mem_Ioc]
      exact ⟨fun h ↦ h.elim id fun hba ↦ False.elim (by linarith), .inl⟩
    rw [hunion]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hIoc_Icc]
  refine ⟨fun h ↦ h.mono fun t ht ↦ ?_, fun h ↦ h.mono fun t ht ↦ ?_⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · simp only [Pi.zero_apply, ht, sub_self, sq, mul_zero]

private lemma vector2_toLp_hasDerivAt {x₁ x₂ : ℝ → ℝ} {d₁ d₂ t : ℝ}
    (h₁ : HasDerivAt x₁ d₁ t) (h₂ : HasDerivAt x₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![x₁ s, x₂ s]) (WithLp.toLp 2 ![d₁, d₂]) t := by
  have heq : (fun s ↦ WithLp.toLp 2 ![x₁ s, x₂ s]) =
      fun s ↦ x₁ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x₂ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.single]
  have hval : WithLp.toLp 2 ![d₁, d₂] =
      d₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        d₂ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq, hval]
  exact (h₁.smul_const _).add (h₂.smul_const _)

private lemma intervalIntegrable_prod_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ (g t).1) volume a b :=
  hg.norm.mono_fun'
    ((ContinuousLinearMap.fst ℝ E₁ E₂).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun t ↦ norm_fst_le (g t))

private lemma intervalIntegrable_prod_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ (g t).2) volume a b :=
  hg.norm.mono_fun'
    ((ContinuousLinearMap.snd ℝ E₁ E₂).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun t ↦ norm_snd_le (g t))

private lemma intervalIntegrable_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {g₁ : ℝ → E₁} {g₂ : ℝ → E₂} {a b : ℝ}
    (h₁ : IntervalIntegrable g₁ volume a b) (h₂ : IntervalIntegrable g₂ volume a b) :
    IntervalIntegrable (fun t ↦ (g₁ t, g₂ t)) volume a b :=
  (h₁.norm.add h₂.norm).mono_fun'
    (h₁.aestronglyMeasurable_restrict_uIoc.prodMk h₂.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun t ↦ by
      change ‖(g₁ t, g₂ t)‖ ≤ ‖g₁ t‖ + ‖g₂ t‖
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma integral_prod_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, g s).1 = ∫ s in a..b, (g s).1 :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.fst ℝ E₁ E₂) hg).symm

private lemma integral_prod_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, g s).2 = ∫ s in a..b, (g s).2 :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.snd ℝ E₁ E₂) hg).symm

end Helpers

/-! ### §2.6 Higher-order differential equations as systems (`ch8.tex:864-930`) -/

section HigherOrderSystems

/-- State lift `t ↦ (x(t), x'(t), …, x^(n)(t)) : Fin (n + 1) → ℝ` (`ch8.tex:885-887`). -/
@[expose] noncomputable def liftHigherOrderState (n : ℕ) (x : ℝ → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ iteratedDeriv k.val x t

/-- Companion first-order system right-hand side for `x^(n+1)(t) = g(t, x, …, x^(n), u)`
(`ch8.tex:889-895`). -/
@[expose] def higherOrderSystemRHS {V : Type*} (n : ℕ)
    (g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ) (t : ℝ) (X : Fin (n + 1) → ℝ) (u : V) :
    Fin (n + 1) → ℝ :=
  fun i ↦ if h : i.val < n then X ⟨i.val + 1, Nat.succ_lt_succ h⟩ else g t X u

@[simp] lemma higherOrderSystemRHS_castSucc {V : Type*} (n : ℕ)
    (g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ) (t : ℝ) (X : Fin (n + 1) → ℝ) (u : V) (i : Fin n) :
    higherOrderSystemRHS n g t X u i.castSucc = X i.succ := by
  simp only [higherOrderSystemRHS, Fin.val_castSucc, i.isLt, dite_true]
  exact congrArg X (Fin.ext rfl)

@[simp] lemma higherOrderSystemRHS_last {V : Type*} (n : ℕ)
    (g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ) (t : ℝ) (X : Fin (n + 1) → ℝ) (u : V) :
    higherOrderSystemRHS n g t X u (Fin.last n) = g t X u := by
  simp [higherOrderSystemRHS]

/-- `(n + 1)`-st order controlled ODE solution on `S` with initial jet `α` at `t₀`
(`ch8.tex:876-882`). -/
@[expose] def HigherOrderODESolutionOn {V : Type*} (n : ℕ) (S : Set ℝ) (t₀ : ℝ)
    (g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ) (α : Fin (n + 1) → ℝ) (x : ℝ → ℝ) (u : ℝ → V) : Prop :=
  (∀ t ∈ S, ∀ k : Fin (n + 1), DifferentiableAt ℝ (iteratedDeriv k.val x) t) ∧
    (∀ t ∈ S, iteratedDeriv (n + 1) x t = g t (liftHigherOrderState n x t) (u t)) ∧
    (∀ k : Fin (n + 1), iteratedDeriv k.val x t₀ = α k)

/-- First-order lifted system solution on `S` with initial value `α` at `t₀`
(`ch8.tex:889-895`). -/
@[expose] def FirstOrderLiftedSolutionOn {V : Type*} (n : ℕ) (S : Set ℝ) (t₀ : ℝ)
    (g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ) (α : Fin (n + 1) → ℝ)
    (X : ℝ → Fin (n + 1) → ℝ) (u : ℝ → V) : Prop :=
  (∀ t ∈ S, ∀ i : Fin n, HasDerivAt (fun s ↦ X s i.castSucc) (X t i.succ) t) ∧
    (∀ t ∈ S, HasDerivAt (fun s ↦ X s (Fin.last n)) (g t (X t) (u t)) t) ∧
    (∀ k : Fin (n + 1), X t₀ k = α k)

/-- Exact equivalence between the `(n + 1)`-st order ODE for `x` and the lifted first-order
system for `liftHigherOrderState n x` (`ch8.tex:876-896`). -/
theorem higherOrderODESolutionOn_iff_firstOrderLiftedSolutionOn {V : Type*} (n : ℕ) (S : Set ℝ)
    (t₀ : ℝ) (g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ) (α : Fin (n + 1) → ℝ)
    (x : ℝ → ℝ) (u : ℝ → V) :
    HigherOrderODESolutionOn n S t₀ g α x u ↔
      FirstOrderLiftedSolutionOn n S t₀ g α (liftHigherOrderState n x) u := by
  constructor
  · rintro ⟨hdiff, hode, hinit⟩
    refine ⟨fun t ht i ↦ ?_, fun t ht ↦ ?_, fun k ↦ hinit k⟩
    · have hd := (hdiff t ht i.castSucc).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    · have hd := (hdiff t ht (Fin.last n)).hasDerivAt
      change HasDerivAt (iteratedDeriv n x) (deriv (iteratedDeriv n x) t) t at hd
      rwa [← iteratedDeriv_succ, hode t ht] at hd
  · rintro ⟨hshift, hlast, hinit⟩
    refine ⟨fun t ht k ↦ ?_, fun t ht ↦ ?_, fun k ↦ hinit k⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · exact (hlast t ht).differentiableAt
      · exact (hshift t ht i).differentiableAt
    · rw [iteratedDeriv_succ]
      exact (hlast t ht).deriv

/-- Recovery on an open set `S`: any solution `X` of the lifted first-order system on an open set
`S` yields an `(n + 1)`-st order ODE solution `x(t) = X(t)(0)` whose jet coincides with `X`
everywhere on `S` (`ch8.tex:884-896`). -/
theorem firstOrderLiftedSolutionOn_recover {V : Type*} (n : ℕ) {S : Set ℝ} (hS : IsOpen S)
    {t₀ : ℝ} {g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ} {α : Fin (n + 1) → ℝ}
    {X : ℝ → Fin (n + 1) → ℝ} {u : ℝ → V}
    (ht₀ : t₀ ∈ S) (hX : FirstOrderLiftedSolutionOn n S t₀ g α X u) :
    (∀ k : Fin (n + 1), ∀ t ∈ S, iteratedDeriv k.val (fun s ↦ X s 0) t = X t k) ∧
      (∀ t ∈ S, liftHigherOrderState n (fun s ↦ X s 0) t = X t) ∧
      HigherOrderODESolutionOn n S t₀ g α (fun s ↦ X s 0) u := by
  rcases hX with ⟨hshift, hlast, hinit⟩
  have hjet : ∀ m : ℕ, ∀ hm : m < n + 1, ∀ t ∈ S,
      iteratedDeriv m (fun s ↦ X s 0) t = X t ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm t _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro hm t ht
      have hmn : m < n := Nat.lt_of_succ_lt_succ hm
      have hmev : iteratedDeriv m (fun s ↦ X s 0) =ᶠ[𝓝 t]
          fun s ↦ X s ⟨m, hmn.trans (Nat.lt_succ_self n)⟩ := by
        filter_upwards [hS.mem_nhds ht] with s hs
        exact ih (hmn.trans (Nat.lt_succ_self n)) s hs
      rw [iteratedDeriv_succ, hmev.deriv_eq]
      exact (hshift t ht ⟨m, hmn⟩).deriv
  have hjet_fin : ∀ k : Fin (n + 1), ∀ t ∈ S, iteratedDeriv k.val (fun s ↦ X s 0) t = X t k := by
    intro k t ht; simpa only [Fin.eta] using hjet k.val k.isLt t ht
  have hlift : ∀ t ∈ S, liftHigherOrderState n (fun s ↦ X s 0) t = X t := by
    intro t ht; ext k; exact hjet_fin k t ht
  refine ⟨hjet_fin, hlift, fun t ht k ↦ ?_, fun t ht ↦ ?_, fun k ↦ ?_⟩
  · have hev : iteratedDeriv k.val (fun s ↦ X s 0) =ᶠ[𝓝 t] fun s ↦ X s k := by
      filter_upwards [hS.mem_nhds ht] with s hs; exact hjet_fin k s hs
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · exact (hlast t ht).differentiableAt
    · exact (hshift t ht i).differentiableAt
  · have hev : iteratedDeriv n (fun s ↦ X s 0) =ᶠ[𝓝 t] fun s ↦ X s (Fin.last n) := by
      filter_upwards [hS.mem_nhds ht] with s hs; exact hjet_fin (Fin.last n) s hs
    rw [iteratedDeriv_succ, hev.deriv_eq, (hlast t ht).deriv, hlift t ht]
  · rw [hjet_fin k t₀ ht₀, hinit k]

/-- Lifting a higher-order ODE solution on a set containing `[t₀, t₁]` to a Euclidean
`IsAdmissibleProcess` on `EuclideanSpace ℝ (Fin (n + 1))` with preserved running cost. -/
theorem higherOrderODESolutionOn_to_isAdmissibleProcess {V : Type*} [TopologicalSpace V] (n : ℕ)
    {S : Set ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hsub : Icc t₀ t₁ ⊆ S)
    {g : ℝ → (Fin (n + 1) → ℝ) → V → ℝ} {f : ℝ → (Fin (n + 1) → ℝ) → V → ℝ}
    {U : Set V} {α : Fin (n + 1) → ℝ} {x : ℝ → ℝ} {u : ℝ → V}
    (hode : HigherOrderODESolutionOn n S t₀ g α x u)
    (hu_mem : ∀ t ∈ Icc t₀ t₁, u t ∈ U)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁)))
    (hg_int : IntervalIntegrable
      (fun t ↦ g t (liftHigherOrderState n x t) (u t)) volume t₀ t₁)
    (hf_int : IntervalIntegrable
      (fun t ↦ f t (liftHigherOrderState n x t) (u t)) volume t₀ t₁) :
    IsAdmissibleProcess
      (fun t (X : EuclideanSpace ℝ (Fin (n + 1))) v ↦
        WithLp.toLp 2 (higherOrderSystemRHS n g t (WithLp.ofLp X) v))
      (fun t (X : EuclideanSpace ℝ (Fin (n + 1))) v ↦ f t (WithLp.ofLp X) v)
      U t₀ t₁ (WithLp.toLp 2 α) (fun t ↦ WithLp.toLp 2 (liftHigherOrderState n x t)) u := by
  have hfirst := (higherOrderODESolutionOn_iff_firstOrderLiftedSolutionOn n S t₀ g α x u).mp hode
  rcases hfirst with ⟨hshift, hlast, hinit⟩
  let X : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ WithLp.toLp 2 (liftHigherOrderState n x t)
  let RHS : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t ↦ WithLp.toLp 2 (higherOrderSystemRHS n g t (liftHigherOrderState n x t) (u t))
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.toContinuousLinearMap
  have hderiv : ∀ t ∈ Icc t₀ t₁, HasDerivAt X (RHS t) t := by
    intro t ht_mem
    have hcomp : ∀ i : Fin (n + 1),
        HasDerivAt (fun s ↦ liftHigherOrderState n x s i)
          (higherOrderSystemRHS n g t (liftHigherOrderState n x t) (u t) i) t := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [higherOrderSystemRHS_last] using hlast t (hsub ht_mem)
      · simpa only [higherOrderSystemRHS_castSucc] using hshift t (hsub ht_mem) j
    have hpi : HasDerivAt (liftHigherOrderState n x)
        (higherOrderSystemRHS n g t (liftHigherOrderState n x t) (u t)) t :=
      hasDerivAt_pi.mpr hcomp
    exact L.hasFDerivAt.comp_hasDerivAt t hpi
  have hcont : ContinuousOn X (Icc t₀ t₁) := fun t ht_mem ↦
    (hderiv t ht_mem).continuousAt.continuousWithinAt
  have hRHS_int : IntervalIntegrable RHS volume t₀ t₁ := by
    have hpi_int : IntervalIntegrable
        (fun t ↦ higherOrderSystemRHS n g t (liftHigherOrderState n x t) (u t)) volume t₀ t₁ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht, IntegrableOn, integrable_pi_iff]
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have heq : (fun t ↦ higherOrderSystemRHS n g t (liftHigherOrderState n x t) (u t)
            (Fin.last n)) = fun t ↦ g t (liftHigherOrderState n x t) (u t) := by ext t; simp
        rw [heq]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hg_int
      · have heq : (fun t ↦ higherOrderSystemRHS n g t (liftHigherOrderState n x t) (u t)
            j.castSucc) = fun t ↦ liftHigherOrderState n x t j.succ := by ext t; simp
        rw [heq]
        have hcj : ContinuousOn (fun t ↦ liftHigherOrderState n x t j.succ) (Icc t₀ t₁) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous.comp_continuousOn hcont)
        exact hcj.integrableOn_Icc
    exact (hpi_int.norm.const_mul ‖L‖).mono_fun'
      (L.continuous.comp_aestronglyMeasurable hpi_int.aestronglyMeasurable_restrict_uIoc)
      (.of_forall fun t ↦ L.le_opNorm _)
  refine ⟨?_, hcont, hu_mem, hu_meas, ?_, ?_, fun t ht_mem ↦ ?_⟩
  · ext i; exact hinit i
  · simpa only [X, RHS, WithLp.ofLp_toLp] using hRHS_int
  · simpa only [X, WithLp.ofLp_toLp] using hf_int
  · have hsub_Icc : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht_mem.2
    have hRHS_sub : IntervalIntegrable RHS volume t₀ t :=
      hRHS_int.mono_set (by rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact hsub_Icc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      ((uIcc_of_le ht_mem.1).symm ▸ hcont.mono hsub_Icc)
      (fun s hs ↦ by
        rw [min_eq_left ht_mem.1, max_eq_right ht_mem.1] at hs
        exact hderiv s (hsub_Icc (Ioo_subset_Icc_self hs.1)))
      hRHS_sub
    have h0 : X t₀ = WithLp.toLp 2 α := by ext i; exact hinit i
    simp [X, RHS, hftc, h0]

/-! #### Second-order example (`ch8.tex:898-930`) -/

/-- Lifted first-order dynamics `x₁' = x₂`, `x₂' = u` of the second-order example
(`ch8.tex:914-915`). -/
@[expose] def secondOrderDyn (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, u]

/-- Running cost `(1/2)(u² - x₁²)` of the second-order example (`ch8.tex:902`). -/
@[expose] noncomputable def secondOrderRunCost (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u ^ 2 - (x 0) ^ 2)

/-- Coordinate evaluation of the Hamiltonian `H = (1/2) u² - (1/2) x₁² + λ₁ x₂ + λ₂ u`
(`ch8.tex:919`). -/
theorem secondOrderHamiltonian_eval (t : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    Dynamics.pontryaginHamiltonian secondOrderDyn secondOrderRunCost t x lam u =
      (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * (x 0) ^ 2 + lam 0 * x 1 + lam 1 * u := by
  rw [pontryaginHamiltonian_euclidean]
  simp only [secondOrderDyn, secondOrderRunCost, WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Any solution `(x₁, x₂, u, λ₁, λ₂)` of the lifted first-order Hamiltonian BVP on an open
set `S` containing `0` and `π` (`x₁' = x₂`, `x₂' = u`, `x₁(0) = x₂(0) = 1`, `u = -λ₂`,
`λ₁' = x₁`, `λ₂' = -λ₁`, `λ₁(π) = λ₂(π) = 0`) solves `FirstOrderLiftedSolutionOn` and
`HigherOrderODESolutionOn`, and satisfies the fourth-order BVP `x₁'''' = x₁` with
`x₁''(π) = x₁'''(π) = 0`. -/
theorem secondOrder_lift_and_firstOrder_bvp {S : Set ℝ} (hS : IsOpen S)
    (h0 : (0 : ℝ) ∈ S) (hpi : Real.pi ∈ S) {x₁ x₂ u lam1 lam2 : ℝ → ℝ}
    (hx1 : ∀ t ∈ S, HasDerivAt x₁ (x₂ t) t)
    (hx2 : ∀ t ∈ S, HasDerivAt x₂ (u t) t)
    (hx_init0 : x₁ 0 = 1) (hx_init1 : x₂ 0 = 1)
    (hu_stat : ∀ t ∈ S, u t = -lam2 t)
    (hlam1_ode : ∀ t ∈ S, HasDerivAt lam1 (x₁ t) t)
    (hlam2_ode : ∀ t ∈ S, HasDerivAt lam2 (-lam1 t) t)
    (hlam1_end : lam1 Real.pi = 0) (hlam2_end : lam2 Real.pi = 0) :
    FirstOrderLiftedSolutionOn 1 S 0 (fun _ _ v ↦ v) ![1, 1] (fun t ↦ ![x₁ t, x₂ t]) u ∧
      HigherOrderODESolutionOn 1 S 0 (fun _ _ v ↦ v) ![1, 1] x₁ u ∧
      (∀ t ∈ S, iteratedDeriv 4 x₁ t = x₁ t) ∧
      iteratedDeriv 2 x₁ Real.pi = 0 ∧ iteratedDeriv 3 x₁ Real.pi = 0 := by
  let X : ℝ → Fin 2 → ℝ := fun t ↦ ![x₁ t, x₂ t]
  have hfirst : FirstOrderLiftedSolutionOn 1 S 0 (fun _ _ v ↦ v) ![1, 1] X u := by
    refine ⟨fun t ht i ↦ ?_, fun t ht ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i; exact hx1 t ht
    · exact hx2 t ht
    · fin_cases k <;> [exact hx_init0; exact hx_init1]
  obtain ⟨hjet, -, hode⟩ := firstOrderLiftedSolutionOn_recover 1 hS h0 hfirst
  have hx2_eq : ∀ t ∈ S, iteratedDeriv 2 x₁ t = -lam2 t := by
    intro t ht
    have h1ev : iteratedDeriv 1 x₁ =ᶠ[𝓝 t] x₂ := by
      filter_upwards [hS.mem_nhds ht] with s hs
      simpa [X] using hjet 1 s hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h1ev.deriv_eq, (hx2 t ht).deriv,
      hu_stat t ht]
  have hx3_eq : ∀ t ∈ S, iteratedDeriv 3 x₁ t = lam1 t := by
    intro t ht
    have hev : iteratedDeriv 2 x₁ =ᶠ[𝓝 t] fun s ↦ -lam2 s := by
      filter_upwards [hS.mem_nhds ht] with s hs; exact hx2_eq s hs
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq,
      (hlam2_ode t ht).fun_neg.deriv, neg_neg]
  have hx4_eq : ∀ t ∈ S, iteratedDeriv 4 x₁ t = x₁ t := by
    intro t ht
    have hev : iteratedDeriv 3 x₁ =ᶠ[𝓝 t] lam1 := by
      filter_upwards [hS.mem_nhds ht] with s hs; exact hx3_eq s hs
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq,
      (hlam1_ode t ht).deriv]
  refine ⟨hfirst, hode, hx4_eq, ?_, ?_⟩
  · rw [hx2_eq Real.pi hpi, hlam2_end, neg_zero]
  · rw [hx3_eq Real.pi hpi, hlam1_end]

/-- Non-coercivity of the second-order objective on `[0, π]`: the quadratic admissible family
`x_c(t) = 1 + t + c t²` with `u_c(t) = 2 c` satisfies `x_c'' = u_c`, `x_c(0) = 1`, `x_c'(0) = 1`,
and drives `J(u_c) → -∞` as `c → ∞`, showing that the formal first-order conditions do not
guarantee existence of a global minimum (`ch8.tex:900-929`). -/
theorem secondOrder_unbounded_below (M : ℝ) :
    ∃ c : ℝ,
      let x_c : ℝ → ℝ := fun t ↦ 1 + t + c * t ^ 2
      let X_c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![x_c t, deriv x_c t]
      let u_c : ℝ → ℝ := fun _ ↦ 2 * c
      IsAdmissibleProcess secondOrderDyn secondOrderRunCost univ 0 Real.pi
        (WithLp.toLp 2 ![1, 1]) X_c u_c ∧
      Dynamics.bolzaCost secondOrderRunCost (fun _ ↦ 0) 0 Real.pi X_c u_c < M := by
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by linarith
  have hcoeff_neg : 4 * Real.pi - Real.pi ^ 5 / 5 < 0 := by
    have hp2 : 9 < Real.pi ^ 2 := by nlinarith
    have hp4 : 81 < Real.pi ^ 4 := by nlinarith
    have hp5 : 20 * Real.pi < Real.pi ^ 5 := by nlinarith
    linarith
  let A : ℝ := (1 / 2 : ℝ) * (4 * Real.pi - Real.pi ^ 5 / 5)
  have hA_neg : A < 0 := by simp only [A]; linarith
  let B : ℝ := -(Real.pi ^ 3 / 3 + Real.pi ^ 4 / 4)
  let C : ℝ := -(Real.pi / 2 + Real.pi ^ 2 / 2 + Real.pi ^ 3 / 6)
  let c0 : ℝ := max 1 (max ((-1 - B) / A) ((M - C - 1 - B) / A))
  have hc1 : 1 ≤ c0 := le_max_left _ _
  have hcA1 : A * c0 + B ≤ -1 := by
    have hle : (-1 - B) / A ≤ c0 := (le_max_left _ _).trans (le_max_right _ _)
    have hm := mul_le_mul_of_nonpos_left hle hA_neg.le
    have hsimp : A * ((-1 - B) / A) = -1 - B := by field_simp [hA_neg.ne]
    linarith
  have hcA2 : A * c0 + B ≤ M - C - 1 := by
    have hle : (M - C - 1 - B) / A ≤ c0 := (le_max_right _ _).trans (le_max_right _ _)
    have hm := mul_le_mul_of_nonpos_left hle hA_neg.le
    have hsimp : A * ((M - C - 1 - B) / A) = M - C - 1 - B := by field_simp [hA_neg.ne]
    linarith
  have hc_lt : A * c0 ^ 2 + B * c0 + C < M := by
    have hmul : c0 * (A * c0 + B) ≤ 1 * (A * c0 + B) :=
      mul_le_mul_of_nonpos_right hc1 (by linarith)
    linarith
  refine ⟨c0, ?_, ?_⟩
  · dsimp only
    let x_c : ℝ → ℝ := fun t ↦ 1 + t + c0 * t ^ 2
    let X_c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![x_c t, deriv x_c t]
    let u_c : ℝ → ℝ := fun _ ↦ 2 * c0
    have hdx : ∀ t : ℝ, HasDerivAt x_c (1 + 2 * c0 * t) t := by
      intro t
      have hd := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_add
        ((hasDerivAt_pow 2 t).const_mul c0)
      refine hd.congr_deriv ?_; ring
    have hderiv_eq : (fun t ↦ deriv x_c t) = fun t ↦ 1 + 2 * c0 * t := by
      ext t; exact (hdx t).deriv
    have hdx2 : ∀ t : ℝ, HasDerivAt (fun s ↦ deriv x_c s) (u_c t) t := by
      intro t
      rw [hderiv_eq]
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul (2 * c0))
      exact hd.congr_deriv (by simp [u_c])
    have hvec : ∀ t : ℝ, HasDerivAt X_c (secondOrderDyn t (X_c t) (u_c t)) t := by
      intro t
      have hd := vector2_toLp_hasDerivAt (hdx t) (hdx2 t)
      have heq : WithLp.toLp 2 ![1 + 2 * c0 * t, u_c t] = secondOrderDyn t (X_c t) (u_c t) := by
        ext i; fin_cases i <;> simp [secondOrderDyn, X_c, hderiv_eq]
      rwa [heq] at hd
    have hcont : ContinuousOn X_c (Icc 0 Real.pi) := fun t _ ↦
      (hvec t).continuousAt.continuousWithinAt
    have hrhs_cont : Continuous fun t ↦ secondOrderDyn t (X_c t) (u_c t) := by
      have heq : (fun t ↦ secondOrderDyn t (X_c t) (u_c t)) =
          fun t ↦ (1 + 2 * c0 * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (2 * c0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext t i; fin_cases i <;> simp [secondOrderDyn, X_c, hderiv_eq, u_c, EuclideanSpace.single]
      rw [heq]; fun_prop
    have hrun_cont : Continuous fun t ↦ secondOrderRunCost t (X_c t) (u_c t) := by
      have heq : (fun t ↦ secondOrderRunCost t (X_c t) (u_c t)) =
          fun t ↦ (1 / 2 : ℝ) * ((2 * c0) ^ 2 - (1 + t + c0 * t ^ 2) ^ 2) := by
        ext t; rfl
      rw [heq]; fun_prop
    refine ⟨?_, hcont, fun _ _ ↦ trivial, continuous_const.aestronglyMeasurable.restrict,
      hrhs_cont.intervalIntegrable 0 Real.pi, hrun_cont.intervalIntegrable 0 Real.pi, fun t _ ↦ ?_⟩
    · ext i; fin_cases i <;> simp [x_c, hderiv_eq]
    · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
        (fun s _ ↦ (hvec s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hvec s) (hrhs_cont.intervalIntegrable 0 t)
      have h0_eq : X_c 0 = WithLp.toLp 2 ![1, 1] := by
        ext i; fin_cases i <;> simp [X_c, x_c, hderiv_eq]
      rw [hint, h0_eq, add_sub_cancel]
  · dsimp only
    simp only [Dynamics.bolzaCost_apply, add_zero]
    let G : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (4 * c0 ^ 2 * t -
      (t + t ^ 2 + ((1 + 2 * c0) / 3) * t ^ 3 + (c0 / 2) * t ^ 4 + (c0 ^ 2 / 5) * t ^ 5))
    have hrun_eq : (fun t ↦ secondOrderRunCost t (WithLp.toLp 2 ![1 + t + c0 * t ^ 2,
        deriv (fun s ↦ 1 + s + c0 * s ^ 2) t]) (2 * c0)) =
        fun t ↦ (1 / 2 : ℝ) * ((2 * c0) ^ 2 - (1 + t + c0 * t ^ 2) ^ 2) := by
      ext t; rfl
    have hG_deriv : ∀ t : ℝ,
        HasDerivAt G ((1 / 2 : ℝ) * ((2 * c0) ^ 2 - (1 + t + c0 * t ^ 2) ^ 2)) t := by
      intro t
      have hd := ((hasDerivAt_id t).const_mul (4 * c0 ^ 2)).fun_sub
        (((((hasDerivAt_id t).fun_add (hasDerivAt_pow 2 t)).fun_add
          ((hasDerivAt_pow 3 t).const_mul ((1 + 2 * c0) / 3))).fun_add
          ((hasDerivAt_pow 4 t).const_mul (c0 / 2))).fun_add
          ((hasDerivAt_pow 5 t).const_mul (c0 ^ 2 / 5)))
      refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have hrun_cont : Continuous fun t : ℝ ↦
        (1 / 2 : ℝ) * ((2 * c0) ^ 2 - (1 + t + c0 * t ^ 2) ^ 2) := by fun_prop
    rw [hrun_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hG_deriv t) (hrun_cont.intervalIntegrable 0 Real.pi)]
    have hval : G Real.pi - G 0 = A * c0 ^ 2 + B * c0 + C := by simp only [G, A, B, C]; ring
    linarith

end HigherOrderSystems

/-! ### §2.7 Isoperimetric constraints (`ch8.tex:931-1015`) -/

section IsoperimetricConstraints

section GeneralConversion

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace V]

/-- Auxiliary state `z(t) = ∫_{t₀}^t h(s, x(s), u(s)) ds` converting an isoperimetric constraint
into a terminal state constraint (`ch8.tex:952-959`). -/
@[expose] noncomputable def isoAuxState (h : ℝ → E → V → ℝ) (t₀ : ℝ) (x : ℝ → E) (u : ℝ → V)
    (t : ℝ) : ℝ :=
  ∫ s in t₀..t, h s (x s) (u s)

/-- Augmented dynamics `(g(t, x, u), h(t, x, u))` on `E × ℝ` (`ch8.tex:958`). -/
@[expose] def isoAugDyn (g : ℝ → E → V → E) (h : ℝ → E → V → ℝ)
    (t : ℝ) (xz : E × ℝ) (u : V) : E × ℝ :=
  (g t xz.1 u, h t xz.1 u)

/-- Forward conversion: any `IsAdmissibleProcess` satisfying `∫_{t₀}^{t₁} h(t, x, u) dt = B` lifts
to an augmented `IsAdmissibleProcess` for `(x, z)` with `z(t₀) = 0`, `z(t₁) = B`, `z' = h` a.e.,
and identical `bolzaCost` (`ch8.tex:952-960`). -/
theorem iso_to_augmented_admissible {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    {h : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ B : ℝ} (ht : t₀ ≤ t₁) {x₀ : E} {x : ℝ → E} {u : ℝ → V}
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u)
    (hh_int : IntervalIntegrable (fun t ↦ h t (x t) (u t)) volume t₀ t₁)
    (hiso : ∫ t in t₀..t₁, h t (x t) (u t) = B) :
    let z := isoAuxState h t₀ x u
    IsAdmissibleProcess (isoAugDyn g h) (fun t xz v ↦ f t xz.1 v) U t₀ t₁ (x₀, 0)
        (fun t ↦ (x t, z t)) u ∧
      z t₀ = 0 ∧ z t₁ = B ∧
      AbsolutelyContinuousOnInterval z t₀ t₁ ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt z (h t (x t) (u t)) t) ∧
      Dynamics.bolzaCost (fun t xz v ↦ f t xz.1 v) (fun xz ↦ φ xz.1) t₀ t₁
          (fun t ↦ (x t, z t)) u =
        Dynamics.bolzaCost f φ t₀ t₁ x u := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, hu_mem, hu_meas, hg_int, hf_int, hsol⟩
  dsimp only
  let z := isoAuxState h t₀ x u
  have hz0 : z t₀ = 0 := by simp [z, isoAuxState]
  have hz1 : z t₁ = B := hiso
  have hz_sol : ∀ t ∈ Icc t₀ t₁, z t = 0 + ∫ s in t₀..t, h s (x s) (u s) := by
    intro t _; simp [z, isoAuxState]
  obtain ⟨hz_ac, hz_deriv⟩ := hasDerivAt_integral_sub ht hz_sol hh_int
  have hz_cont : ContinuousOn z (Icc t₀ t₁) := (uIcc_of_le ht) ▸ hz_ac.continuousOn
  have hadm_aug : IsAdmissibleProcess (isoAugDyn g h) (fun t xz v ↦ f t xz.1 v) U t₀ t₁ (x₀, 0)
      (fun t ↦ (x t, z t)) u := by
    refine ⟨Prod.ext hx0 hz0, hx_cont.prodMk hz_cont, hu_mem, hu_meas,
      intervalIntegrable_prodMk hg_int hh_int, hf_int, fun t ht_mem ↦ ?_⟩
    have hgt₁ := hg_int.mono_set (by
      rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
    have hgt₂ := hh_int.mono_set (by
      rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
    have htot := intervalIntegrable_prodMk hgt₁ hgt₂
    refine Prod.ext ?_ ?_
    · simpa [isoAugDyn, integral_prod_fst htot] using hsol t ht_mem
    · simpa [isoAugDyn, integral_prod_snd htot] using hz_sol t ht_mem
  exact ⟨hadm_aug, hz0, hz1, hz_ac, hz_deriv, rfl⟩

/-- Backward conversion: any augmented `IsAdmissibleProcess` `(xz, u)` with `xz(t₀) = (x₀, 0)` and
`xz(t₁).2 = B` yields an original `IsAdmissibleProcess` `(xz.1, u)` satisfying the isoperimetric
equality `∫_{t₀}^{t₁} h(t, xz.1(t), u(t)) dt = B` and identical `bolzaCost` (`ch8.tex:952-960`). -/
theorem augmented_to_iso_admissible {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    {h : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ B : ℝ} (ht : t₀ ≤ t₁) {x₀ : E} {xz : ℝ → E × ℝ} {u : ℝ → V}
    (hadm : IsAdmissibleProcess (isoAugDyn g h) (fun t z v ↦ f t z.1 v) U t₀ t₁ (x₀, 0) xz u)
    (hz_end : (xz t₁).2 = B) :
    IsAdmissibleProcess g f U t₀ t₁ x₀ (fun t ↦ (xz t).1) u ∧
      IntervalIntegrable (fun t ↦ h t (xz t).1 (u t)) volume t₀ t₁ ∧
      (∀ t ∈ Icc t₀ t₁, (xz t).2 = isoAuxState h t₀ (fun s ↦ (xz s).1) u t) ∧
      ∫ t in t₀..t₁, h t (xz t).1 (u t) = B ∧
      Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁ xz u =
        Dynamics.bolzaCost f φ t₀ t₁ (fun t ↦ (xz t).1) u := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, hu_mem, hu_meas, hg_int, hf_int, hsol⟩
  have hgx_int : IntervalIntegrable (fun t ↦ g t (xz t).1 (u t)) volume t₀ t₁ := by
    simpa [isoAugDyn] using intervalIntegrable_prod_fst hg_int
  have hh_int : IntervalIntegrable (fun t ↦ h t (xz t).1 (u t)) volume t₀ t₁ := by
    simpa [isoAugDyn] using intervalIntegrable_prod_snd hg_int
  have hx_sol : ∀ t ∈ Icc t₀ t₁, (xz t).1 = x₀ + ∫ s in t₀..t, g s (xz s).1 (u s) := by
    intro t ht_mem
    have hgt := hg_int.mono_set (by
      rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
    have h := congrArg Prod.fst (hsol t ht_mem)
    rw [Prod.fst_add, integral_prod_fst hgt] at h
    exact h
  have hz_sol : ∀ t ∈ Icc t₀ t₁, (xz t).2 = isoAuxState h t₀ (fun s ↦ (xz s).1) u t := by
    intro t ht_mem
    have hgt := hg_int.mono_set (by
      rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
    have h := congrArg Prod.snd (hsol t ht_mem)
    rw [Prod.snd_add, integral_prod_snd hgt] at h
    simpa [isoAuxState, isoAugDyn] using h
  have hiso : ∫ t in t₀..t₁, h t (xz t).1 (u t) = B := by
    have h := hz_sol t₁ (right_mem_Icc.mpr ht)
    simpa only [isoAuxState, hz_end] using h.symm
  exact ⟨⟨congrArg Prod.fst hx0, hx_cont.fst, hu_mem, hu_meas, hgx_int, hf_int, hx_sol⟩,
    hh_int, hz_sol, hiso, rfl⟩

/-- Exact optimization equivalence between an isoperimetric optimal control problem and its
auxiliary-state endpoint formulation (`ch8.tex:937-964`). -/
theorem iso_problem_iff_augmented_problem {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    {h : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ B : ℝ} (ht : t₀ ≤ t₁) {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → V} :
    let z_star := isoAuxState h t₀ x_star u_star
    (∀ x u, IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
        IntervalIntegrable (fun t ↦ h t (x t) (u t)) volume t₀ t₁ →
        ∫ t in t₀..t₁, h t (x t) (u t) = B →
      Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) ↔
    (∀ xz u, IsAdmissibleProcess (isoAugDyn g h) (fun t z v ↦ f t z.1 v) U t₀ t₁ (x₀, 0) xz u →
        (xz t₁).2 = B →
      Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁ xz u ≤
        Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁
          (fun t ↦ (x_star t, z_star t)) u_star) := by
  dsimp only
  have hcost_star : Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁
      (fun t ↦ (x_star t, isoAuxState h t₀ x_star u_star t)) u_star =
      Dynamics.bolzaCost f φ t₀ t₁ x_star u_star := rfl
  rw [hcost_star]
  constructor
  · intro hmax xz u hadm_aug hz_end
    obtain ⟨hadm_orig, hh_int, -, hiso, hcost⟩ :=
      augmented_to_iso_admissible (φ := φ) ht hadm_aug hz_end
    rw [hcost]
    exact hmax (fun t ↦ (xz t).1) u hadm_orig hh_int hiso
  · intro hmax x u hadm_orig hh_int hiso
    obtain ⟨hadm_aug, -, -, -, -, hcost⟩ :=
      iso_to_augmented_admissible (φ := φ) ht hadm_orig hh_int hiso
    simpa only [hcost, hcost_star] using
      hmax (fun t ↦ (x t, isoAuxState h t₀ x u t)) u hadm_aug hiso

end GeneralConversion

section WorkedIsoperimetricExample

/-- Augmented dynamics `x' = u`, `z' = x` of the worked isoperimetric example (`ch8.tex:974-980`).
-/
@[expose] def isoExDyn (_ : ℝ) (xz : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (u, xz.1)

/-- Running cost `(1/2) u²` of the worked isoperimetric example (`ch8.tex:970`). -/
@[expose] noncomputable def isoExRunCost (_ : ℝ) (_ : ℝ × ℝ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u ^ 2

/-- Candidate optimal control `u*(t) = 10 - 18t` (`ch8.tex:1012`). -/
@[expose] noncomputable def isoExOptControl (t : ℝ) : ℝ :=
  10 - 18 * t

/-- Candidate optimal state `x*(t) = 10t - 9t²` (`ch8.tex:1013`). -/
@[expose] noncomputable def isoExOptX (t : ℝ) : ℝ :=
  10 * t - 9 * t ^ 2

/-- Candidate optimal auxiliary state `z*(t) = 5t² - 3t³` (`ch8.tex:1004, 1008`). -/
@[expose] noncomputable def isoExOptZ (t : ℝ) : ℝ :=
  5 * t ^ 2 - 3 * t ^ 3

/-- First adjoint variable `λ₁(t) = -10 + 18t` (`ch8.tex:993, 1008`). -/
@[expose] noncomputable def isoExLam1 (t : ℝ) : ℝ :=
  -10 + 18 * t

/-- Second adjoint variable `λ₂ = -18` (`ch8.tex:991, 1008`). -/
@[expose] def isoExLam2 : ℝ :=
  -18

/-- Verification of state ODEs, boundary/isoperimetric conditions `x(0) = 0, x(1) = 1, z(0) = 0,
z(1) = 2`, adjoint equations, and Hamiltonian stationarity for the worked isoperimetric example
(`ch8.tex:970-1014`). -/
theorem isoExOpt_eqs_and_constraints (t u lam1 lam2 x z : ℝ) :
    HasDerivAt isoExOptX (isoExOptControl t) t ∧
      HasDerivAt isoExOptZ (isoExOptX t) t ∧
      isoExOptX 0 = 0 ∧ isoExOptX 1 = 1 ∧
      isoExOptZ 0 = 0 ∧ isoExOptZ 1 = 2 ∧
      (∫ s in (0 : ℝ)..1, isoExOptX s = 2) ∧
      ((1 / 2 : ℝ) * u ^ 2 + lam1 * u + lam2 * x =
        isoExRunCost t (x, z) u + lam1 * (isoExDyn t (x, z) u).1 +
          lam2 * (isoExDyn t (x, z) u).2) ∧
      HasDerivAt isoExLam1 (-isoExLam2) t ∧
      HasDerivAt (fun _ : ℝ ↦ isoExLam2) 0 t ∧
      isoExOptControl t + isoExLam1 t = 0 := by
  refine ⟨?_, ?_, by norm_num [isoExOptX], by norm_num [isoExOptX],
    by norm_num [isoExOptZ], by norm_num [isoExOptZ], ?_, ?_, ?_,
    hasDerivAt_const t isoExLam2, ?_⟩
  · have hd := ((hasDerivAt_id t).const_mul 10).fun_sub ((hasDerivAt_pow 2 t).const_mul 9)
    refine hd.congr_deriv ?_; simp only [isoExOptControl]; ring
  · have hd := ((hasDerivAt_pow 2 t).const_mul 5).fun_sub ((hasDerivAt_pow 3 t).const_mul 3)
    refine hd.congr_deriv ?_; simp only [isoExOptX]; ring
  · have hc : Continuous isoExOptX := by unfold isoExOptX; fun_prop
    have hd : ∀ s : ℝ, HasDerivAt isoExOptZ (isoExOptX s) s := by
      intro s
      have h := ((hasDerivAt_pow 2 s).const_mul 5).fun_sub ((hasDerivAt_pow 3 s).const_mul 3)
      refine h.congr_deriv ?_; simp only [isoExOptX]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd s) (hc.intervalIntegrable 0 1)]
    norm_num [isoExOptZ]
  · simp [isoExRunCost, isoExDyn]
  · have hd := (hasDerivAt_const t (-10 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 18)
    refine hd.congr_deriv ?_; norm_num [isoExLam2]
  · simp [isoExOptControl, isoExLam1]

/-- The candidate `(isoExOptX, isoExOptZ, isoExOptControl)` is an augmented `IsAdmissibleProcess` on
`[0, 1]` starting from `(0, 0)`. -/
theorem isoExOpt_isAdmissible :
    IsAdmissibleProcess isoExDyn isoExRunCost univ 0 1 (0, 0)
      (fun t ↦ (isoExOptX t, isoExOptZ t)) isoExOptControl := by
  have hx_cont : Continuous isoExOptX := by unfold isoExOptX; fun_prop
  have hz_cont : Continuous isoExOptZ := by unfold isoExOptZ; fun_prop
  have hu_cont : Continuous isoExOptControl := by unfold isoExOptControl; fun_prop
  have hdx : ∀ t : ℝ, HasDerivAt isoExOptX (isoExOptControl t) t :=
    fun t ↦ (isoExOpt_eqs_and_constraints t 0 0 0 0 0).1
  have hdz : ∀ t : ℝ, HasDerivAt isoExOptZ (isoExOptX t) t :=
    fun t ↦ (isoExOpt_eqs_and_constraints t 0 0 0 0 0).2.1
  have hrun_cont : Continuous fun t ↦ isoExRunCost t (isoExOptX t, isoExOptZ t)
      (isoExOptControl t) := by
    unfold isoExRunCost; fun_prop
  refine ⟨by norm_num [isoExOptX, isoExOptZ], (hx_cont.prodMk hz_cont).continuousOn,
    fun _ _ ↦ trivial, hu_cont.aestronglyMeasurable.restrict,
    intervalIntegrable_prodMk (hu_cont.intervalIntegrable 0 1) (hx_cont.intervalIntegrable 0 1),
    hrun_cont.intervalIntegrable 0 1, fun t _ ↦ ?_⟩
  have hix := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    hx_cont.continuousOn (fun s _ ↦ hdx s) (hu_cont.intervalIntegrable 0 t)
  have hiz := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    hz_cont.continuousOn (fun s _ ↦ hdz s) (hx_cont.intervalIntegrable 0 t)
  have htot := intervalIntegrable_prodMk (hu_cont.intervalIntegrable 0 t)
    (hx_cont.intervalIntegrable 0 t)
  refine Prod.ext ?_ ?_
  · have hfst := integral_prod_fst htot
    change isoExOptX t = 0 + (∫ s in (0 : ℝ)..t, isoExDyn s (isoExOptX s, isoExOptZ s)
      (isoExOptControl s)).1
    change (∫ s in (0 : ℝ)..t, isoExDyn s (isoExOptX s, isoExOptZ s)
      (isoExOptControl s)).1 = ∫ s in (0 : ℝ)..t, isoExOptControl s at hfst
    rw [hfst, hix]; norm_num [isoExOptX]
  · have hsnd := integral_prod_snd htot
    change isoExOptZ t = 0 + (∫ s in (0 : ℝ)..t, isoExDyn s (isoExOptX s, isoExOptZ s)
      (isoExOptControl s)).2
    change (∫ s in (0 : ℝ)..t, isoExDyn s (isoExOptX s, isoExOptZ s)
      (isoExOptControl s)).2 = ∫ s in (0 : ℝ)..t, isoExOptX s at hsnd
    rw [hsnd, hiz]; norm_num [isoExOptZ]

/-- Exact optimal cost `J(u*) = 14` for the worked isoperimetric example. -/
theorem isoExOpt_cost_eq_fourteen :
    Dynamics.bolzaCost isoExRunCost (fun _ ↦ 0) 0 1
      (fun t ↦ (isoExOptX t, isoExOptZ t)) isoExOptControl = 14 := by
  simp only [Dynamics.bolzaCost_apply, add_zero, isoExRunCost]
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (100 * s - 180 * s ^ 2 + 108 * s ^ 3))
      ((1 / 2 : ℝ) * (isoExOptControl t) ^ 2) t := by
    intro t
    have h := ((((hasDerivAt_id t).const_mul 100).fun_sub
      ((hasDerivAt_pow 2 t).const_mul 180)).fun_add
      ((hasDerivAt_pow 3 t).const_mul 108)).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_; simp only [isoExOptControl]; ring
  have hc : Continuous fun t ↦ (1 / 2 : ℝ) * (isoExOptControl t) ^ 2 := by
    unfold isoExOptControl; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hd t) (hc.intervalIntegrable 0 1)]
  norm_num

/-- Completion-of-squares and integration-by-parts identity for the worked isoperimetric example:
any admissible scalar `(x, u)` with `x' = u`, `x(0) = 0`, `x(1) = 1`, `∫₀¹ x = 2` satisfies
`(1/2) ∫₀¹ u² = 14 + (1/2) ∫₀¹ (u - u*)²`. -/
theorem isoExOpt_cost_identity {x u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess (fun _ _ v ↦ v) (fun _ _ v ↦ (1 / 2 : ℝ) * v ^ 2) univ 0 1 0 x u)
    (hx1 : x 1 = 1) (hiso : ∫ t in (0 : ℝ)..1, x t = 2) :
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (u t) ^ 2 =
      14 + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (u t - isoExOptControl t) ^ 2 := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, -, -, hu_int, hu2_half_int, hsol⟩
  have hu2_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 1 := by
    have hmul := hu2_half_int.const_mul (2 : ℝ)
    have heq : (fun t ↦ 2 * ((1 / 2 : ℝ) * (u t) ^ 2)) = fun t ↦ (u t) ^ 2 := by ext t; ring
    rwa [heq] at hmul
  have hx_i : IntervalIntegrable x volume 0 1 := hx_cont.intervalIntegrable_of_Icc zero_le_one
  obtain ⟨hx_ac, hx_deriv⟩ := hasDerivAt_integral_sub zero_le_one hsol hu_int
  have hφ_cont : ContinuousOn isoExOptControl (uIcc 0 1) := by unfold isoExOptControl; fun_prop
  have hφ_ac : AbsolutelyContinuousOnInterval isoExOptControl 0 1 :=
    (LipschitzWith.of_dist_le_mul (K := 18) fun a b ↦ by
      simp only [isoExOptControl, Real.dist_eq, NNReal.coe_ofNat]
      rw [show (10 - 18 * a) - (10 - 18 * b) = -18 * (a - b) by ring, abs_mul,
        show |(-18 : ℝ)| = 18 by norm_num]).lipschitzOnWith.absolutelyContinuousOnInterval
  have hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt isoExOptControl (-18) t :=
    .of_forall fun t ↦ by
      have hd := (hasDerivAt_const t (10 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 18)
      exact hd.congr_deriv (by ring)
  have hprod_int : IntervalIntegrable (fun t ↦ isoExOptControl t * u t + (-18) * x t) volume 0 1 :=
    (hu_int.continuousOn_mul hφ_cont).add (hx_i.const_mul (-18))
  have hibp := integral_mul_deriv_add_deriv_mul_eq_sub zero_le_one hφ_ac hx_ac
    hφ_deriv hx_deriv hprod_int
  have h0_val : isoExOptControl 1 * x 1 - isoExOptControl 0 * x 0 = -8 := by
    rw [hx1, hx0]; norm_num [isoExOptControl]
  rw [h0_val] at hibp
  have hi_u_ustar : IntervalIntegrable (fun t ↦ isoExOptControl t * u t) volume 0 1 :=
    hu_int.continuousOn_mul hφ_cont
  rw [intervalIntegral.integral_add hi_u_ustar (hx_i.const_mul (-18)),
    intervalIntegral.integral_const_mul, hiso] at hibp
  have hint_ustar_u : ∫ t in (0 : ℝ)..1, isoExOptControl t * u t = 28 := by linarith
  have hint_ustar2 : ∫ t in (0 : ℝ)..1, (isoExOptControl t) ^ 2 = 28 := by
    have hcost := isoExOpt_cost_eq_fourteen
    simp only [Dynamics.bolzaCost_apply, add_zero, isoExRunCost,
      intervalIntegral.integral_const_mul] at hcost
    linarith
  have hi_ustar2 : IntervalIntegrable (fun t ↦ (isoExOptControl t) ^ 2) volume 0 1 := by
    unfold isoExOptControl; exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hsq : ∫ t in (0 : ℝ)..1, (u t - isoExOptControl t) ^ 2 =
      (∫ t in (0 : ℝ)..1, (u t) ^ 2) - 28 := by
    have heq : (fun t ↦ (u t - isoExOptControl t) ^ 2) =
        fun t ↦ (u t) ^ 2 - 2 * (isoExOptControl t * u t) + (isoExOptControl t) ^ 2 := by
      ext t; ring
    rw [heq, intervalIntegral.integral_add (hu2_int.sub (hi_u_ustar.const_mul 2)) hi_ustar2,
      intervalIntegral.integral_sub hu2_int (hi_u_ustar.const_mul 2),
      intervalIntegral.integral_const_mul, hint_ustar_u, hint_ustar2]
    ring
  linarith

/-- Global optimality (`J(u) ≥ 14`) and `a.e.` uniqueness (`J(u) = 14 ↔ u =ᵐ u*`) for the worked
isoperimetric example (`ch8.tex:966-1015`). -/
theorem isoExOpt_isGlobalMin_and_unique {xz : ℝ → ℝ × ℝ} {u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess isoExDyn isoExRunCost univ 0 1 (0, 0) xz u)
    (hx1 : (xz 1).1 = 1) (hz1 : (xz 1).2 = 2) :
    14 ≤ Dynamics.bolzaCost isoExRunCost (fun _ ↦ 0) 0 1 xz u ∧
      (Dynamics.bolzaCost isoExRunCost (fun _ ↦ 0) 0 1 xz u = 14 ↔
        u =ᵐ[volume.restrict (Icc 0 1)] isoExOptControl) := by
  obtain ⟨hadm_x, -, -, hiso, hcost⟩ := augmented_to_iso_admissible (g := fun _ _ v ↦ v)
    (f := fun _ _ v ↦ (1 / 2 : ℝ) * v ^ 2) (h := fun _ x _ ↦ x) (φ := fun _ ↦ 0)
    zero_le_one hadm hz1
  have hJ_eq : Dynamics.bolzaCost isoExRunCost (fun _ ↦ 0) 0 1 xz u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (u t) ^ 2 := by
    simp only [Dynamics.bolzaCost_apply, add_zero, isoExRunCost,
      intervalIntegral.integral_const_mul]
  rw [hJ_eq, isoExOpt_cost_identity hadm_x hx1 hiso]
  rcases isAdmissibleProcess_iff.mp hadm_x with ⟨-, -, -, -, hu_int, hu2_half_int, -⟩
  have hu2_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 1 := by
    have hmul := hu2_half_int.const_mul (2 : ℝ)
    have heq : (fun t ↦ 2 * ((1 / 2 : ℝ) * (u t) ^ 2)) = fun t ↦ (u t) ^ 2 := by ext t; ring
    rwa [heq] at hmul
  have hφ_cont : ContinuousOn isoExOptControl (uIcc 0 1) := by unfold isoExOptControl; fun_prop
  have hi_u_ustar : IntervalIntegrable (fun t ↦ isoExOptControl t * u t) volume 0 1 :=
    hu_int.continuousOn_mul hφ_cont
  have hi_ustar2 : IntervalIntegrable (fun t ↦ (isoExOptControl t) ^ 2) volume 0 1 := by
    unfold isoExOptControl; exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hsq_int : IntervalIntegrable (fun t ↦ (u t - isoExOptControl t) ^ 2) volume 0 1 := by
    have heq : (fun t ↦ (u t - isoExOptControl t) ^ 2) =
        fun t ↦ (u t) ^ 2 - 2 * (isoExOptControl t * u t) + (isoExOptControl t) ^ 2 := by
      ext t; ring
    rw [heq]; exact (hu2_int.sub (hi_u_ustar.const_mul 2)).add hi_ustar2
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (u t - isoExOptControl t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  rw [show 14 + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (u t - isoExOptControl t) ^ 2 = 14 ↔
      ∫ t in (0 : ℝ)..1, (u t - isoExOptControl t) ^ 2 = 0 by constructor <;> intro h <;> linarith]
  exact sq_integral_eq_zero_iff_ae_eq zero_le_one hsq_int

end WorkedIsoperimetricExample

end IsoperimetricConstraints

end Papers.arxiv_2604_05882
