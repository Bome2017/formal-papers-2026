module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.CorrelationCluster

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mayer Cluster Kernels and Repaired Lemma 7.1

Formalization of the Mayer cluster kernels `(7.5)` and Lemma 7.1 (`\label{lemma7.1}`, `(7.4)`) in
Section 7 of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612v1`) under standard Lean axioms. Formal power series recursions and Lagrange
inversion `(7.12)`–`(7.23)` follow in `MayerPowerSeries.lean`, and analytic cluster bounds
`(7.15)`–`(7.26)` and uniqueness follow in `MayerClusterExpansion.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».mayerKp`, `Papers.«arxiv-2608.10612».mayerHl1`,
  `Papers.«arxiv-2608.10612».mayerHlp`, `Papers.«arxiv-2608.10612».mayerhlp`,
  `Papers.«arxiv-2608.10612».errata_7_5_hl1_discrepancy`: Mayer/Ursell kernels `(7.5)` and
  disproof of the omitted `ξ₀ = 0` term and coupling `K` in printed `(7.5)`.
* `Papers.«arxiv-2608.10612».lemma7_1_repaired`,
  `Papers.«arxiv-2608.10612».errata_7_4_spurious_sum`: repaired Lemma 7.1 (`(7.4)`) and
  counterexample disproofs of printed `(7.4)`'s swapped derivative subscripts and `ρ^p / (p! D^p)`
  summand factor.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 7, lines 2596–2639):
  - `(7.4)`–`(7.5)`, Lemma 7.1 (`\label{lemma7.1}`): `mayerKp` through `errata_7_4_spurious_sum`.

## Formalization notes

* Equation `(7.4)` (lines 2601–2614) swaps `∂_{ξ_i^α}` between the finite sum and the `p`-th
  remainder and prints `ρ^p / (p! D^p)` instead of `ρ^q / (q! D^q)` inside `∑_{q=1}^p`
  (`errata_7_4_spurious_sum`).
* Equation `(7.5)` (lines 2630–2633) omits the `i = 0` (`ξ₀ = 0`) term and coupling `K` in `h_{l1}`
  (`errata_7_5_hl1_discrepancy`). See `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3MC : SigmaFinite (volume : Measure Space3) := inferInstance

local instance instSigmaFiniteConfig3MC (p : ℕ) :
    SigmaFinite (volume : Measure (Fin p → Space3)) := inferInstance

private lemma sum_erase_eq_ite_fin {n : ℕ} (a : Fin n) (h : Fin n → ℝ) :
    ∑ b ∈ Finset.univ.erase a, h b = ∑ b : Fin n, if b = a then 0 else h b := by
  have ha := Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else h b)
    (Finset.mem_univ a)
  simp only [↓reduceIte, zero_add] at ha
  rw [← ha]; exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]

/-! ### 1. Mayer / Ursell Kernels `(7.5)` and Erratum `(7.5)` -/

/-- Internal pair-interaction Boltzmann weight `K_p(η)` from `(7.5)`. -/
def mayerKp (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {p : ℕ} (η : Fin p → Space3) : ℝ :=
  Real.exp (-A * K * ∑ i : Fin p, ∑ k ∈ Finset.univ.erase i, Φ ‖η i - η k‖)

theorem mayerKp_def (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {p : ℕ} (η : Fin p → Space3) :
    mayerKp K Φ A η =
      Real.exp (-A * K * ∑ i : Fin p, ∑ k ∈ Finset.univ.erase i, Φ ‖η i - η k‖) := by
  unfold mayerKp; rfl

@[simp]
theorem mayerKp_zero (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) (η : Fin 0 → Space3) :
    mayerKp K Φ A η = 1 := by
  simp [mayerKp_def]

@[simp]
theorem mayerKp_one (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) (η : Fin 1 → Space3) :
    mayerKp K Φ A η = 1 := by
  simp [mayerKp_def]

theorem mayerKp_comp_perm (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {p : ℕ} (e : Equiv.Perm (Fin p))
    (η : Fin p → Space3) : mayerKp K Φ A (η ∘ e) = mayerKp K Φ A η := by
  rw [mayerKp_def, mayerKp_def]; congr 2
  simp_rw [sum_erase_eq_ite_fin, Function.comp_apply]
  refine Finset.sum_equiv e (by simp) fun i _ ↦ ?_
  refine Finset.sum_equiv e (by simp) fun k _ ↦ ?_
  simp only [e.injective.eq_iff]

theorem mayerKp_snoc (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {p : ℕ} (η : Fin p → Space3) (x : Space3) :
    mayerKp K Φ A (Fin.snoc η x) =
      mayerKp K Φ A η * Real.exp (-2 * A * K * ∑ r : Fin p, Φ ‖x - η r‖) := by
  rw [mayerKp_def, mayerKp_def, ← Real.exp_add]; congr 1
  let η' : Fin (p + 1) → Space3 := Fin.snoc η x
  have hsum : (∑ i : Fin (p + 1), ∑ k ∈ Finset.univ.erase i, Φ ‖η' i - η' k‖) =
      (∑ i : Fin p, ∑ k ∈ Finset.univ.erase i, Φ ‖η i - η k‖) +
        2 * ∑ r : Fin p, Φ ‖x - η r‖ := by
    simp_rw [sum_erase_eq_ite_fin]
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc (n := p)]
    simp only [Fin.castSucc_inj, Fin.castSucc_ne_last,
      (fun x : Fin p ↦ (Fin.castSucc_ne_last x).symm), ↓reduceIte,
      η', Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib, add_zero]
    rw [show (∑ i : Fin p, Φ ‖η i - x‖) = ∑ i : Fin p, Φ ‖x - η i‖ from
      Finset.sum_congr rfl fun _ _ ↦ congrArg Φ (norm_sub_rev _ _)]
    ring
  change -A * K * (∑ i : Fin (p + 1), ∑ k ∈ Finset.univ.erase i, Φ ‖η' i - η' k‖) = _
  rw [hsum]; ring

/-- Single-particle Mayer link function `h_{l1}(ξ, η₁) = 1 - exp(-2 A K Ω_l(ξ, η₁))` matching
`(7.3)`. -/
def mayerHl1 (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m : ℕ} (ξ : Fin m → Space3) (η₁ : Space3) : ℝ :=
  1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η₁)

theorem mayerHl1_def (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m : ℕ} (ξ : Fin m → Space3) (η₁ : Space3) :
    mayerHl1 K Φ A ξ η₁ = 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η₁) := by
  unfold mayerHl1; rfl

/-- Product Mayer factor `H_{lp}(ξ, η) = ∏_{r=1}^p h_{l1}(ξ, η_r)` from `(7.5)`. -/
def mayerHlp (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (ξ : Fin m → Space3)
    (η : Fin p → Space3) : ℝ :=
  ∏ r : Fin p, mayerHl1 K Φ A ξ (η r)

theorem mayerHlp_def (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (ξ : Fin m → Space3)
    (η : Fin p → Space3) : mayerHlp K Φ A ξ η = ∏ r : Fin p, mayerHl1 K Φ A ξ (η r) := by
  unfold mayerHlp; rfl

@[simp]
theorem mayerHlp_zero (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m : ℕ} (ξ : Fin m → Space3)
    (η : Fin 0 → Space3) : mayerHlp K Φ A ξ η = 1 := by
  simp [mayerHlp_def]

@[simp]
theorem mayerHlp_one (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m : ℕ} (ξ : Fin m → Space3)
    (η : Fin 1 → Space3) : mayerHlp K Φ A ξ η = mayerHl1 K Φ A ξ (η 0) := by
  simp [mayerHlp_def]

theorem mayerHlp_comp_perm (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (e : Equiv.Perm (Fin p))
    (ξ : Fin m → Space3) (η : Fin p → Space3) :
    mayerHlp K Φ A ξ (η ∘ e) = mayerHlp K Φ A ξ η := by
  rw [mayerHlp_def, mayerHlp_def]
  exact Equiv.prod_comp e (fun r ↦ mayerHl1 K Φ A ξ (η r))

theorem mayerHlp_snoc (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (ξ : Fin m → Space3)
    (η : Fin p → Space3) (x : Space3) :
    mayerHlp K Φ A ξ (Fin.snoc η x) = mayerHlp K Φ A ξ η * mayerHl1 K Φ A ξ x := by
  rw [mayerHlp_def, mayerHlp_def, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Full Mayer/Ursell kernel `h_{lp}(ξ, η) = H_{lp}(ξ, η) K_p(η)` from `(7.5)`. -/
def mayerhlp (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (ξ : Fin m → Space3)
    (η : Fin p → Space3) : ℝ :=
  mayerHlp K Φ A ξ η * mayerKp K Φ A η

theorem mayerhlp_def (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (ξ : Fin m → Space3)
    (η : Fin p → Space3) : mayerhlp K Φ A ξ η = mayerHlp K Φ A ξ η * mayerKp K Φ A η := by
  unfold mayerhlp; rfl

@[simp]
theorem mayerhlp_zero (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m : ℕ} (ξ : Fin m → Space3)
    (η : Fin 0 → Space3) : mayerhlp K Φ A ξ η = 1 := by
  simp [mayerhlp_def]

@[simp]
theorem mayerhlp_one (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m : ℕ} (ξ : Fin m → Space3)
    (η : Fin 1 → Space3) : mayerhlp K Φ A ξ η = mayerHl1 K Φ A ξ (η 0) := by
  simp [mayerhlp_def]

theorem mayerhlp_comp_perm (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) {m p : ℕ} (e : Equiv.Perm (Fin p))
    (ξ : Fin m → Space3) (η : Fin p → Space3) :
    mayerhlp K Φ A ξ (η ∘ e) = mayerhlp K Φ A ξ η := by
  rw [mayerhlp_def, mayerHlp_comp_perm, mayerKp_comp_perm, ← mayerhlp_def]

/-- Counterexample showing the printed formula `1 - exp(-2 A ∑_{i=1}^m Φ(‖ξ_i - η₁‖))` in
`(7.5)` differs from `mayerHl1` matching `(7.3)` (omitting the `ξ₀ = 0` term and coupling `K`). -/
theorem errata_7_5_hl1_discrepancy :
    ∃ (m : ℕ) (K A : ℝ) (Φ : ℝ → ℝ) (ξ : Fin m → Space3) (η₁ : Space3),
      0 < K ∧ 0 < A ∧
      mayerHl1 K Φ A ξ η₁ ≠ 1 - Real.exp (-2 * A * ∑ i : Fin m, Φ ‖ξ i - η₁‖) := by
  refine ⟨0, 1, 1, (fun _ ↦ 1), Fin.elim0, 0, zero_lt_one, zero_lt_one, ?_⟩
  rw [mayerHl1_def, omegaPotential_def, Fin.sum_univ_one]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, sub_self,
    mul_one, ne_eq, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne

/-! ### 2. Repaired Lemma 7.1 (`\label{lemma7.1}`, `(7.4)`) and Erratum `(7.4)` -/

private lemma hasFDerivAt_finset_prod {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ a ∈ s, HasFDerivAt (f a) (f' a) x) :
    HasFDerivAt (fun y ↦ ∏ a ∈ s, f a y)
      (∑ a ∈ s, (∏ b ∈ s.erase a, f b x) • f' a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have hmul : HasFDerivAt (fun y ↦ ∏ b ∈ insert a s, f b y)
        (f a x • (∑ b ∈ s, (∏ c ∈ s.erase b, f c x) • f' b) +
          (∏ b ∈ s, f b x) • f' a) x :=
      ((hf a (Finset.mem_insert_self a s)).fun_mul
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ Finset.prod_insert ha)
    refine hmul.congr_fderiv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1; simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : a ≠ b := fun h ↦ by subst h; exact ha hb
    have hab : a ∉ s.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have her : (insert a s).erase b = insert a (s.erase b) := by
      ext c; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun hc ↦ Or.inr ⟨h1, hc⟩),
        fun h ↦ h.elim (fun hc ↦ ⟨by subst hc; exact hba, Or.inl hc⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
    rw [her, Finset.prod_insert hab, smul_smul]

private lemma contDiff_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ a ∈ s, ContDiff ℝ n (f a)) :
    ContDiff ℝ n (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ a ∈ s, ContDiff ℝ n (f a)) :
    ContDiff ℝ n (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private def extXiCLM {m : ℕ} : (Fin m → Space3) →L[ℝ] (Fin (m + 1) → Space3) :=
  ContinuousLinearMap.pi fun j ↦ Fin.cases 0 (fun i ↦ ContinuousLinearMap.proj (R := ℝ) i) j

private lemma extXiCLM_apply {m : ℕ} (ξ : Fin m → Space3) : extXiCLM ξ = extXi ξ := by
  ext j
  refine Fin.cases (by simp [extXiCLM, extXi_zero]) (fun i ↦ by simp [extXiCLM, extXi_succ]) j

private def appendLeftCLM {m q : ℕ} : (Fin m → Space3) →L[ℝ] (Fin (m + q) → Space3) :=
  ContinuousLinearMap.pi fun k ↦
    Fin.addCases (fun i ↦ ContinuousLinearMap.proj (R := ℝ) i) (fun _ ↦ 0) k

private def appendRightCLM {m q : ℕ} : (Fin q → Space3) →L[ℝ] (Fin (m + q) → Space3) :=
  ContinuousLinearMap.pi fun k ↦
    Fin.addCases (fun _ ↦ 0) (fun j ↦ ContinuousLinearMap.proj (R := ℝ) j) k

private lemma appendCLM_add {m q : ℕ} (ξ : Fin m → Space3) (η : Fin q → Space3) :
    appendLeftCLM ξ + appendRightCLM η = Fin.append ξ η := by
  ext k
  refine Fin.addCases (fun i ↦ by simp [appendLeftCLM, appendRightCLM, Fin.append_left])
    (fun j ↦ by simp [appendLeftCLM, appendRightCLM, Fin.append_right]) k

private lemma appendLeftCLM_single {m q : ℕ} (i : Fin m) (v : Space3) :
    appendLeftCLM (m := m) (q := q) (Pi.single i v) = Pi.single (Fin.castAdd q i) v := by
  funext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j ↦ ?_) k
  · simp only [appendLeftCLM, ContinuousLinearMap.pi_apply, Fin.addCases_left,
      ContinuousLinearMap.proj_apply]
    by_cases h : i' = i
    · subst h; simp
    · have hne : Fin.castAdd q i' ≠ Fin.castAdd q i :=
        fun h' ↦ h (Fin.ext (by simpa using congrArg Fin.val h'))
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  · simp only [appendLeftCLM, ContinuousLinearMap.pi_apply, Fin.addCases_right, zero_apply]
    have hne : Fin.natAdd m j ≠ Fin.castAdd q i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [Pi.single_eq_of_ne hne]

private def permConfig3Equiv {p : ℕ} (e : Equiv.Perm (Fin p)) :
    (Fin p → Space3) ≃ᵐ (Fin p → Space3) where
  toFun η := η ∘ e
  invFun η := η ∘ e.symm
  left_inv η := by ext i; simp
  right_inv η := by ext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)

@[simp] private lemma permConfig3Equiv_apply {p : ℕ} (e : Equiv.Perm (Fin p))
    (η : Fin p → Space3) : permConfig3Equiv e η = η ∘ e := rfl

private lemma volume_preserving_perm_config3 {p : ℕ} (e : Equiv.Perm (Fin p)) :
    MeasurePreserving (permConfig3Equiv e) volume volume := by
  refine ⟨(permConfig3Equiv e).measurable, ?_⟩
  rw [volume_pi]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (permConfig3Equiv e).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (permConfig3Equiv e) ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ s (e.symm i) := by
    ext η; simp only [Set.mem_preimage, Set.mem_univ_pi, permConfig3Equiv_apply]
    exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ by simpa using h (e i)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp e.symm (fun i ↦ (volume : Measure Space3) (s i))

private lemma piFinSuccAbove_last_symm (p : ℕ) (z : Space3 × (Fin p → Space3)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Space3) (Fin.last p)).symm z =
      Fin.snoc z.2 z.1 := by
  ext j; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  refine Fin.lastCases (by simp) (fun k ↦ by simp) j

private lemma prod_erase_last_eq_init {p : ℕ} (f : Space3 → ℝ) (η : Fin (p + 1) → Space3) :
    ∏ s ∈ Finset.univ.erase (Fin.last p), f (η s) = ∏ k : Fin p, f (Fin.init η k) := by
  symm
  refine Finset.prod_bij (fun k _ ↦ k.castSucc)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_ (fun _ _ ↦ rfl)
  intro s hs
  exact Fin.lastCases (fun h ↦ absurd rfl (Finset.mem_erase.mp h).1)
    (fun k _ ↦ ⟨k, Finset.mem_univ _, rfl⟩) s hs

private lemma contDiff_mayerHl1_joint {m : ℕ} {K A : ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 fun x : Space3 ↦ Φ ‖x‖) :
    ContDiff ℝ 1 (fun p : (Fin m → Space3) × Space3 ↦ mayerHl1 K Φ A p.1 p.2) := by
  have hfun : (fun p : (Fin m → Space3) × Space3 ↦ mayerHl1 K Φ A p.1 p.2) =
      fun p ↦ 1 - Real.exp (-2 * A * K * ∑ j : Fin (m + 1), Φ ‖p.2 - (extXiCLM p.1) j‖) := by
    ext p; rw [mayerHl1_def, omegaPotential_def, extXiCLM_apply]
  rw [hfun]
  refine contDiff_const.sub ((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul ?_))
  refine contDiff_finset_sum Finset.univ fun j _ ↦ hΦ.comp ?_
  exact (ContinuousLinearMap.snd ℝ (Fin m → Space3) Space3 -
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (extXiCLM.comp (ContinuousLinearMap.fst ℝ (Fin m → Space3) Space3)))).contDiff

private lemma contDiff_mayerHlp_joint {m q : ℕ} {K A : ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 fun x : Space3 ↦ Φ ‖x‖) :
    ContDiff ℝ 1 (fun p : (Fin m → Space3) × (Fin q → Space3) ↦ mayerHlp K Φ A p.1 p.2) := by
  simp_rw [mayerHlp_def]
  have hf : ∀ r : Fin q, ContDiff ℝ 1 (fun p : (Fin m → Space3) × (Fin q → Space3) ↦
      (p.1, p.2 r)) := fun r ↦
    ((ContinuousLinearMap.fst ℝ (Fin m → Space3) (Fin q → Space3)).prod
      ((ContinuousLinearMap.proj (R := ℝ) r).comp
        (ContinuousLinearMap.snd ℝ (Fin m → Space3) (Fin q → Space3)))).contDiff
  exact contDiff_finset_prod Finset.univ fun r _ ↦
    (contDiff_mayerHl1_joint (K := K) (A := A) hΦ).comp (hf r)

private lemma contDiff_mayerKp_joint {m q : ℕ} {K A : ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 fun x : Space3 ↦ Φ ‖x‖) :
    ContDiff ℝ 1 (fun p : (Fin m → Space3) × (Fin q → Space3) ↦ mayerKp K Φ A p.2) := by
  simp_rw [mayerKp_def]
  refine (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul ?_)
  let pr (j : Fin q) : (Fin q → Space3) →L[ℝ] Space3 := ContinuousLinearMap.proj (R := ℝ) j
  refine contDiff_finset_sum Finset.univ fun i _ ↦
    contDiff_finset_sum (Finset.univ.erase i) fun k _ ↦ hΦ.comp ?_
  exact ((pr i - pr k).comp (ContinuousLinearMap.snd ℝ (Fin m → Space3) (Fin q → Space3))).contDiff

private lemma contDiff_mayer_integrand {m q : ℕ} {K A : ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 fun x : Space3 ↦ Φ ‖x‖) {g : (Fin (m + q) → Space3) → ℝ}
    (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun p : (Fin m → Space3) × (Fin q → Space3) ↦
      mayerhlp K Φ A p.1 p.2 * g (Fin.append p.1 p.2)) := by
  let happCLM : (Fin m → Space3) × (Fin q → Space3) →L[ℝ] (Fin (m + q) → Space3) :=
    (appendLeftCLM (m := m) (q := q)).comp (ContinuousLinearMap.fst ℝ _ _) +
      (appendRightCLM (m := m) (q := q)).comp (ContinuousLinearMap.snd ℝ _ _)
  have happ : (fun p : (Fin m → Space3) × (Fin q → Space3) ↦ Fin.append p.1 p.2) = happCLM :=
    funext fun p ↦ (appendCLM_add p.1 p.2).symm
  have hhlp : ContDiff ℝ 1 (fun p : (Fin m → Space3) × (Fin q → Space3) ↦
      mayerhlp K Φ A p.1 p.2) :=
    (contDiff_mayerHlp_joint (K := K) (A := A) hΦ).mul (contDiff_mayerKp_joint hΦ)
  refine hhlp.mul (hg.comp ?_); rw [happ]; exact happCLM.contDiff

private lemma hasFDerivAt_prod_inl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × F → ℝ} (hG : ContDiff ℝ 1 G)
    (x : E) (y : F) :
    HasFDerivAt (fun x' ↦ G (x', y))
      ((fderiv ℝ G (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x := by
  have hinl : HasFDerivAt (fun x' : E ↦ (x', y)) (ContinuousLinearMap.inl ℝ E F) x :=
    ((ContinuousLinearMap.inl ℝ E F).hasFDerivAt.add_const (0, y)).congr_of_eventuallyEq
      (Eventually.of_forall fun x' ↦ Prod.ext (add_zero x').symm (zero_add y).symm)
  exact ((hG.differentiable one_ne_zero (x, y)).hasFDerivAt).comp x hinl

private lemma fderiv_prod_inl_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × F → ℝ} (hG : ContDiff ℝ 1 G)
    (x : E) (y : F) :
    fderiv ℝ (fun x' ↦ G (x', y)) x =
      (fderiv ℝ G (x, y)).comp (ContinuousLinearMap.inl ℝ E F) :=
  (hasFDerivAt_prod_inl hG x y).fderiv

private lemma continuous_fderiv_prod_inl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × F → ℝ} (hG : ContDiff ℝ 1 G) :
    Continuous (fun pr : E × F ↦ fderiv ℝ (fun x' ↦ G (x', pr.2)) pr.1) := by
  have heq : (fun pr : E × F ↦ fderiv ℝ (fun x' ↦ G (x', pr.2)) pr.1) =
      fun pr ↦ (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip
        (ContinuousLinearMap.inl ℝ E F) (fderiv ℝ G pr) :=
    funext fun pr ↦ fderiv_prod_inl_eq hG pr.1 pr.2
  rw [heq]
  exact (ContinuousLinearMap.continuous _).comp (hG.continuous_fderiv one_ne_zero)

private lemma hasFDerivAt_integral_prod_fst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F] (μ : Measure F)
    {G : E × F → ℝ} (hG : ContDiff ℝ 1 G) {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (hint : Integrable (fun y ↦ G (x, y)) μ) {B : F → ℝ} (hB : Integrable B μ)
    (hbnd : ∀ᵐ y ∂μ, ∀ x' ∈ s, ‖fderiv ℝ (fun x'' ↦ G (x'', y)) x'‖ ≤ B y) :
    HasFDerivAt (fun x' ↦ ∫ y, G (x', y) ∂μ) (∫ y, fderiv ℝ (fun x'' ↦ G (x'', y)) x ∂μ) x ∧
    Integrable (fun y ↦ fderiv ℝ (fun x'' ↦ G (x'', y)) x) μ := by
  have hFm : ∀ x', AEStronglyMeasurable (fun y ↦ G (x', y)) μ := fun x' ↦
    (hG.continuous.comp ((continuous_const (y := x')).prodMk continuous_id)).aestronglyMeasurable
  have hF'm : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun x'' ↦ G (x'', y)) x) μ :=
    ((continuous_fderiv_prod_inl hG).comp
      ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable
  exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Eventually.of_forall hFm) hint hF'm
    hbnd hB (Eventually.of_forall fun y x' _ ↦
      (hasFDerivAt_prod_inl hG x' y).congr_fderiv (fderiv_prod_inl_eq hG x' y).symm),
    hB.mono' hF'm (hbnd.mono fun y hy ↦ hy x (mem_of_mem_nhds hs))⟩

private lemma omegaPotential_append {m p : ℕ} (Φ : ℝ → ℝ) (ξ : Fin m → Space3)
    (η : Fin p → Space3) (x : Space3) :
    omegaPotential Φ (Fin.append ξ η) x = omegaPotential Φ ξ x + ∑ r : Fin p, Φ ‖x - η r‖ := by
  rw [omegaPotential_def, omegaPotential_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [extXi_zero, extXi_succ, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; ring

private lemma fderiv_one_sub_exp_omega_append {m p : ℕ} {K A : ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 fun x : Space3 ↦ Φ ‖x‖) (ξ : Fin m → Space3) (η : Fin p → Space3)
    (x : Space3) (i : Fin m) (α : Fin 3) :
    Real.exp (-2 * A * K * ∑ r : Fin p, Φ ‖x - η r‖) *
        fderiv ℝ (fun ξ' ↦ mayerHl1 K Φ A ξ' x) ξ
          (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      fderiv ℝ (fun ζ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ζ' x))
        (Fin.append ξ η) (Pi.single (Fin.castAdd p i) (EuclideanSpace.single α (1 : ℝ))) := by
  let c : ℝ := Real.exp (-2 * A * K * ∑ r : Fin p, Φ ‖x - η r‖)
  let v : Fin m → Space3 := Pi.single i (EuclideanSpace.single α (1 : ℝ))
  have hhl1_diff : DifferentiableAt ℝ (fun ξ' ↦ mayerHl1 K Φ A ξ' x) ξ :=
    (hasFDerivAt_prod_inl
      (contDiff_mayerHl1_joint (m := m) (K := K) (A := A) hΦ) ξ x).differentiableAt
  have homega_diff : DifferentiableAt ℝ
      (fun ζ' : Fin (m + p) → Space3 ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ζ' x))
      (Fin.append ξ η) := by
    have heq : (fun ζ' : Fin (m + p) → Space3 ↦
        1 - Real.exp (-2 * A * K * omegaPotential Φ ζ' x)) =
        fun ζ' ↦ mayerHl1 K Φ A ζ' x := funext fun ζ' ↦ (mayerHl1_def _ _ _ _ _).symm
    rw [heq]
    exact (hasFDerivAt_prod_inl (contDiff_mayerHl1_joint (m := m + p) (K := K) (A := A) hΦ)
      (Fin.append ξ η) x).differentiableAt
  have hlin : (fun ξ' : Fin m → Space3 ↦
      1 - Real.exp (-2 * A * K * omegaPotential Φ (Fin.append ξ' η) x)) =
      fun ξ' ↦ (1 - c) + c * mayerHl1 K Φ A ξ' x := by
    ext ξ'; rw [omegaPotential_append, mayerHl1_def, mul_add, Real.exp_add]; dsimp only [c]; ring
  have hLHS : fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ (Fin.append ξ' η) x))
      ξ v = c * fderiv ℝ (fun ξ' ↦ mayerHl1 K Φ A ξ' x) ξ v := by
    rw [hlin, ((hhl1_diff.hasFDerivAt.const_mul c).const_add (1 - c)).fderiv]; simp
  have happ : HasFDerivAt (fun ξ' : Fin m → Space3 ↦ Fin.append ξ' η) appendLeftCLM ξ :=
    (appendLeftCLM.hasFDerivAt.add_const (appendRightCLM η)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ' ↦ (appendCLM_add ξ' η).symm)
  have hRHS := (homega_diff.hasFDerivAt.comp ξ happ).fderiv
  change fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ (Fin.append ξ' η) x)) ξ =
    (fderiv ℝ (fun ζ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ζ' x))
      (Fin.append ξ η)).comp appendLeftCLM at hRHS
  change c * fderiv ℝ (fun ξ' ↦ mayerHl1 K Φ A ξ' x) ξ v = _
  rw [← hLHS, hRHS, ContinuousLinearMap.comp_apply, appendLeftCLM_single]

/-- **Repaired Lemma 7.1 (`\label{lemma7.1}`, `(7.4)`)**: inductive cluster expansion identity
expressing `∂_{ξ_i^α} g_l(ξ)` as the negative derivative of the `1 ≤ q ≤ p` Mayer integral sum
plus the `p`-th remainder integral with `∂_{ξ_i^α} g_{l+p}`, proved by induction on `p` from the
spatial correlation system `(7.3)`, product rule, tail permutation symmetry, and Fubini. -/
theorem lemma7_1_repaired {m : ℕ} {K ρ D A : ℝ} (hD : D ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 fun x : Space3 ↦ Φ ‖x‖)
    (g : (q : ℕ) → (Fin (m + q) → Space3) → ℝ)
    (hg_cont : ∀ q : ℕ, ContDiff ℝ 1 (g q))
    (hg_sys : ∀ (q : ℕ) (ζ : Fin (m + q) → Space3),
      SatisfiesCorrelationSystem K ρ D A Φ (g q) (g (q + 1)) ζ)
    (hg_symm : ∀ (q : ℕ) (ξ' : Fin m → Space3) (e : Equiv.Perm (Fin q)) (η : Fin q → Space3),
      g q (Fin.append ξ' (η ∘ e)) = g q (Fin.append ξ' η))
    (ξ : Fin m → Space3)
    (hint_prod : ∀ q : ℕ, 1 ≤ q →
      Integrable fun η : Fin q → Space3 ↦ mayerhlp K Φ A ξ η * g q (Fin.append ξ η))
    (hdom : ∀ q : ℕ, 1 ≤ q → ∃ s ∈ 𝓝 ξ, ∃ B : (Fin q → Space3) → ℝ,
      Integrable B ∧ ∀ᵐ η : Fin q → Space3, ∀ ξ' ∈ s,
        ‖fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g q (Fin.append ξ'' η)) ξ'‖ ≤ B η)
    (i : Fin m) (α : Fin 3)
    (hint_df : ∀ q : ℕ, 1 ≤ q →
      Integrable fun η : Fin q → Space3 ↦
        mayerhlp K Φ A ξ η * fderiv ℝ (fun ξ'' ↦ g q (Fin.append ξ'' η)) ξ
          (Pi.single i (EuclideanSpace.single α (1 : ℝ))))
    (hint_last : ∀ q : ℕ,
      Integrable fun η : Fin (q + 1) → Space3 ↦
        mayerHlp K Φ A ξ (Fin.init η) *
          fderiv ℝ (fun ξ'' ↦ mayerHl1 K Φ A ξ'' (η (Fin.last q))) ξ
            (Pi.single i (EuclideanSpace.single α (1 : ℝ))) *
          mayerKp K Φ A η * g (q + 1) (Fin.append ξ η))
    (p : ℕ) :
    fderiv ℝ (g 0) ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      - fderiv ℝ (fun ξ' ↦ ∑ q ∈ Finset.Icc 1 p,
          (ρ ^ q / ((q.factorial : ℝ) * D ^ q)) *
            ∫ η : Fin q → Space3, mayerhlp K Φ A ξ' η * g q (Fin.append ξ' η))
          ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) +
        (ρ ^ p / ((p.factorial : ℝ) * D ^ p)) *
          ∫ η : Fin p → Space3, mayerhlp K Φ A ξ η *
            fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ
              (Pi.single i (EuclideanSpace.single α (1 : ℝ))) := by
  let v : Fin m → Space3 := Pi.single i (EuclideanSpace.single α (1 : ℝ))
  let c (q : ℕ) : ℝ := ρ ^ q / ((q.factorial : ℝ) * D ^ q)
  let I (q : ℕ) (ξ' : Fin m → Space3) : ℝ :=
    ∫ η : Fin q → Space3, mayerhlp K Φ A ξ' η * g q (Fin.append ξ' η)
  have hI_deriv : ∀ q : ℕ, 1 ≤ q →
      HasFDerivAt (I q) (∫ η : Fin q → Space3,
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g q (Fin.append ξ'' η)) ξ) ξ ∧
      Integrable (fun η : Fin q → Space3 ↦
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g q (Fin.append ξ'' η)) ξ) := fun q hq ↦ by
    obtain ⟨s, hs, B, hB_int, hB_bound⟩ := hdom q hq
    let G : (Fin m → Space3) × (Fin q → Space3) → ℝ :=
      fun pr ↦ mayerhlp K Φ A pr.1 pr.2 * g q (Fin.append pr.1 pr.2)
    have hG : ContDiff ℝ 1 G := contDiff_mayer_integrand hΦ (hg_cont q)
    exact hasFDerivAt_integral_prod_fst volume hG hs (hint_prod q hq) hB_int hB_bound
  induction p with
  | zero =>
    have h0 : (fun ξ' : Fin m → Space3 ↦ ∑ q ∈ Finset.Icc 1 0, c q * I q ξ') =
        Function.const _ 0 := by ext ξ'; simp
    have hvol : (volume : Measure (Fin 0 → Space3)).real Set.univ = 1 := by
      rw [Measure.real_def, volume_pi, Measure.pi_univ, Fin.prod_univ_zero, ENNReal.toReal_one]
    have happ0 : ∀ η : Fin 0 → Space3, (fun ξ' ↦ g 0 (Fin.append ξ' η)) = g 0 := fun η ↦
      funext fun ξ' ↦ congrArg (g 0) (funext fun j ↦ by simpa using Fin.append_left ξ' η j)
    have hint0 : ∫ η : Fin 0 → Space3, mayerhlp K Φ A ξ η *
        fderiv ℝ (fun ξ' ↦ g 0 (Fin.append ξ' η)) ξ v = fderiv ℝ (g 0) ξ v := by
      rw [MeasureTheory.integral_unique, hvol, one_smul, mayerhlp_zero, one_mul, happ0 _]
    change fderiv ℝ (g 0) ξ v = -fderiv ℝ (fun ξ' ↦ ∑ q ∈ Finset.Icc 1 0, c q * I q ξ') ξ v +
      c 0 * ∫ η : Fin 0 → Space3, mayerhlp K Φ A ξ η *
        fderiv ℝ (fun ξ' ↦ g 0 (Fin.append ξ' η)) ξ v
    rw [h0, fderiv_const, Pi.zero_apply, zero_apply, neg_zero, zero_add, hint0]
    dsimp only [c]; simp
  | succ p ih =>
    have hI_sum_diff : ∀ N : ℕ, fderiv ℝ (fun ξ' ↦ ∑ q ∈ Finset.Icc 1 N, c q * I q ξ') ξ v =
        ∑ q ∈ Finset.Icc 1 N, c q * fderiv ℝ (I q) ξ v := fun N ↦ by
      have hfd := HasFDerivAt.fun_sum (u := Finset.Icc 1 N) fun q hq ↦
        (hI_deriv q (Finset.mem_Icc.mp hq).1).1.const_mul (c q)
      rw [hfd.fderiv, sum_apply]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [smul_apply, smul_eq_mul, (hI_deriv q (Finset.mem_Icc.mp hq).1).1.fderiv]
    have hI_succ_apply : fderiv ℝ (I (p + 1)) ξ v = ∫ η : Fin (p + 1) → Space3,
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g (p + 1) (Fin.append ξ'' η)) ξ v := by
      have hpr := hI_deriv (p + 1) (Nat.succ_pos p)
      rw [hpr.1.fderiv, ContinuousLinearMap.integral_apply hpr.2 v]
    have hprod_pt : ∀ η : Fin (p + 1) → Space3,
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g (p + 1) (Fin.append ξ'' η)) ξ v =
          fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η) +
            mayerhlp K Φ A ξ η * fderiv ℝ (fun ξ'' ↦ g (p + 1) (Fin.append ξ'' η)) ξ v := by
      intro η
      have hhlp_diff : DifferentiableAt ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ := by
        have hcd : ContDiff ℝ 1 (fun pr : (Fin m → Space3) × (Fin (p + 1) → Space3) ↦
            mayerhlp K Φ A pr.1 pr.2) :=
          (contDiff_mayerHlp_joint (K := K) (A := A) hΦ).mul (contDiff_mayerKp_joint hΦ)
        exact (hasFDerivAt_prod_inl hcd ξ η).differentiableAt
      have hg_diff : DifferentiableAt ℝ (fun ξ'' ↦ g (p + 1) (Fin.append ξ'' η)) ξ := by
        have happ : HasFDerivAt (fun ξ'' : Fin m → Space3 ↦ Fin.append ξ'' η) appendLeftCLM ξ :=
          (appendLeftCLM.hasFDerivAt.add_const (appendRightCLM η)).congr_of_eventuallyEq
            (Eventually.of_forall fun ξ'' ↦ (appendCLM_add ξ'' η).symm)
        exact (((hg_cont (p + 1)).differentiable one_ne_zero (Fin.append ξ η)).hasFDerivAt.comp
          ξ happ).differentiableAt
      rw [(hhlp_diff.hasFDerivAt.fun_mul hg_diff.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have htot_int : Integrable (fun η : Fin (p + 1) → Space3 ↦
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g (p + 1) (Fin.append ξ'' η)) ξ v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hI_deriv (p + 1) (Nat.succ_pos p)).2
    have h1_int : Integrable (fun η : Fin (p + 1) → Space3 ↦
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η)) :=
      (htot_int.sub (hint_df (p + 1) (Nat.succ_pos p))).congr (Eventually.of_forall fun η ↦ by
        simp only [Pi.sub_apply, hprod_pt η]; dsimp only [v]; ring)
    have hI_split : fderiv ℝ (I (p + 1)) ξ v =
        (∫ η : Fin (p + 1) → Space3,
          fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η)) +
        (∫ η : Fin (p + 1) → Space3,
          mayerhlp K Φ A ξ η * fderiv ℝ (fun ξ'' ↦ g (p + 1) (Fin.append ξ'' η)) ξ v) := by
      rw [hI_succ_apply, show (fun η : Fin (p + 1) → Space3 ↦
          fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η * g (p + 1) (Fin.append ξ'' η)) ξ v) =
          fun η ↦ fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η) +
            mayerhlp K Φ A ξ η * fderiv ℝ (fun ξ'' ↦ g (p + 1) (Fin.append ξ'' η)) ξ v from
          funext hprod_pt, integral_add h1_int (hint_df (p + 1) (Nat.succ_pos p))]
    let term (r : Fin (p + 1)) (η : Fin (p + 1) → Space3) : ℝ :=
      (∏ s ∈ Finset.univ.erase r, mayerHl1 K Φ A ξ (η s)) *
        fderiv ℝ (fun ξ'' ↦ mayerHl1 K Φ A ξ'' (η r)) ξ v *
        mayerKp K Φ A η * g (p + 1) (Fin.append ξ η)
    have hhlp_deriv_pt : ∀ η : Fin (p + 1) → Space3,
        fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η) =
          ∑ r : Fin (p + 1), term r η := fun η ↦ by
      have hhl1_diff : ∀ r : Fin (p + 1), HasFDerivAt (fun ξ'' ↦ mayerHl1 K Φ A ξ'' (η r))
          (fderiv ℝ (fun ξ'' ↦ mayerHl1 K Φ A ξ'' (η r)) ξ) ξ := fun r ↦
        (hasFDerivAt_prod_inl (contDiff_mayerHl1_joint hΦ) ξ (η r)).differentiableAt.hasFDerivAt
      have hHlp_prod : HasFDerivAt (fun ξ'' ↦ mayerHlp K Φ A ξ'' η)
          (∑ r : Fin (p + 1), (∏ s ∈ Finset.univ.erase r, mayerHl1 K Φ A ξ (η s)) •
            fderiv ℝ (fun ξ'' ↦ mayerHl1 K Φ A ξ'' (η r)) ξ) ξ := by
        simpa only [mayerHlp_def] using
          hasFDerivAt_finset_prod (Finset.univ : Finset (Fin (p + 1))) fun r _ ↦ hhl1_diff r
      have hhlp_mul := (hHlp_prod.mul_const (mayerKp K Φ A η)).congr_of_eventuallyEq
        (Eventually.of_forall fun ξ'' ↦ mayerhlp_def K Φ A ξ'' η)
      rw [hhlp_mul.fderiv, smul_apply, sum_apply]
      simp only [smul_apply, smul_eq_mul]; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [term]; ring
    have hterm_last_int : Integrable (term (Fin.last p)) :=
      (hint_last p).congr (Eventually.of_forall fun η ↦ by
        dsimp only [term]; rw [mayerHlp_def, prod_erase_last_eq_init])
    have hterm_perm : ∀ r : Fin (p + 1), ∀ η : Fin (p + 1) → Space3,
        term r η = term (Fin.last p) (permConfig3Equiv (Equiv.swap r (Fin.last p)) η) := by
      intro r η; let e := Equiv.swap r (Fin.last p)
      dsimp only [term]; simp only [permConfig3Equiv_apply, Function.comp_apply]
      rw [mayerKp_comp_perm, hg_symm (p + 1) ξ e η]
      have he_last : e (Fin.last p) = r := Equiv.swap_apply_right r (Fin.last p)
      have he_r : e r = Fin.last p := Equiv.swap_apply_left r (Fin.last p)
      rw [he_last]; congr 3
      refine Finset.prod_bij (fun s _ ↦ e s)
        (fun s hs ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hs).1 (e.injective (h.trans he_r.symm)),
            Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ e.injective h) ?_ (fun s _ ↦ by simp [e])
      intro s hs; refine ⟨e.symm s, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, by simp⟩
      have hs_eq : s = Fin.last p := by simpa [he_r] using congrArg e h
      exact (Finset.mem_erase.mp hs).1 hs_eq
    have hterm_int : ∀ r : Fin (p + 1), Integrable (term r) := fun r ↦ by
      have hmp := volume_preserving_perm_config3 (Equiv.swap r (Fin.last p))
      rw [show term r = term (Fin.last p) ∘ permConfig3Equiv (Equiv.swap r (Fin.last p)) from
        funext (hterm_perm r)]
      exact (hmp.integrable_comp_emb
        (permConfig3Equiv (Equiv.swap r (Fin.last p))).measurableEmbedding).mpr hterm_last_int
    have h1_eq_sum : (∫ η : Fin (p + 1) → Space3,
          fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η)) =
        ((p + 1 : ℕ) : ℝ) * ∫ η : Fin (p + 1) → Space3, term (Fin.last p) η := by
      simp_rw [hhlp_deriv_pt]; rw [integral_finsetSum _ fun r _ ↦ hterm_int r]
      have hterm_eq : ∀ r : Fin (p + 1), ∫ η, term r η = ∫ η, term (Fin.last p) η := fun r ↦ by
        rw [show term r = term (Fin.last p) ∘ permConfig3Equiv (Equiv.swap r (Fin.last p)) from
          funext (hterm_perm r)]
        exact (volume_preserving_perm_config3 _).integral_comp' (term (Fin.last p))
      simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let eSnoc := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Space3) (Fin.last p)).symm
    have hmp_snoc : MeasurePreserving eSnoc volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ Space3) (Fin.last p)).symm
    have h_fubini_int : Integrable (fun z : Space3 × (Fin p → Space3) ↦
        term (Fin.last p) (Fin.snoc z.2 z.1)) := by
      have heq : (fun z ↦ term (Fin.last p) (Fin.snoc z.2 z.1)) = term (Fin.last p) ∘ eSnoc := by
        ext z; dsimp only [Function.comp_apply, eSnoc]; rw [piFinSuccAbove_last_symm]
      rw [heq]; exact (hmp_snoc.integrable_comp_emb eSnoc.measurableEmbedding).mpr hterm_last_int
    have h_last_eq : (∫ η : Fin (p + 1) → Space3, term (Fin.last p) η) =
        ∫ η' : Fin p → Space3, mayerhlp K Φ A ξ η' * ∫ x : Space3,
          g (p + 1) (Fin.snoc (Fin.append ξ η') x) *
            fderiv ℝ (fun ζ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ζ' x))
              (Fin.append ξ η')
              (Pi.single (Fin.castAdd p i) (EuclideanSpace.single α (1 : ℝ))) := by
      rw [← hmp_snoc.integral_comp' (term (Fin.last p))]
      simp_rw [show ∀ z, term (Fin.last p) (eSnoc z) = term (Fin.last p) (Fin.snoc z.2 z.1) from
        fun z ↦ congrArg (term (Fin.last p)) (piFinSuccAbove_last_symm p z)]
      rw [Measure.volume_eq_prod, integral_prod_symm _ h_fubini_int]
      refine integral_congr_ae (Eventually.of_forall fun η' ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [term]
      rw [prod_erase_last_eq_init (fun z ↦ mayerHl1 K Φ A ξ z)]
      have hinit : Fin.init (Fin.snoc (α := fun _ ↦ Space3) η' x) = η' := by ext k; simp
      rw [hinit, Fin.snoc_last, mayerKp_snoc, Fin.append_snoc, ← mayerHlp_def,
        ← fderiv_one_sub_exp_omega_append hΦ ξ η' x i α, mayerhlp_def]; ring
    have h_sys_eq : ∀ η' : Fin p → Space3,
        (ρ / D) * ∫ x : Space3, g (p + 1) (Fin.snoc (Fin.append ξ η') x) *
            fderiv ℝ (fun ζ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ζ' x))
              (Fin.append ξ η') (Pi.single (Fin.castAdd p i) (EuclideanSpace.single α (1 : ℝ))) =
          - fderiv ℝ (fun ξ'' ↦ g p (Fin.append ξ'' η')) ξ v := fun η' ↦ by
      have hcorr := ((satisfiesCorrelationSystem_iff K ρ D A Φ (g p) (g (p + 1))
        (Fin.append ξ η')).mp (hg_sys p (Fin.append ξ η'))).1 (Fin.castAdd p i) α
      have happ : HasFDerivAt (fun ξ'' : Fin m → Space3 ↦ Fin.append ξ'' η') appendLeftCLM ξ :=
        (appendLeftCLM.hasFDerivAt.add_const (appendRightCLM η')).congr_of_eventuallyEq
          (Eventually.of_forall fun ξ'' ↦ (appendCLM_add ξ'' η').symm)
      have hcomp := (((hg_cont p).differentiable one_ne_zero (Fin.append ξ η')).hasFDerivAt.comp
        ξ happ).fderiv
      change fderiv ℝ (fun ξ'' ↦ g p (Fin.append ξ'' η')) ξ =
        (fderiv ℝ (g p) (Fin.append ξ η')).comp appendLeftCLM at hcomp
      rw [hcomp, ContinuousLinearMap.comp_apply, appendLeftCLM_single, hcorr]; ring
    have hc_rel : c (p + 1) * ((p + 1 : ℕ) : ℝ) = c p * (ρ / D) := by
      dsimp only [c]; rw [pow_succ, pow_succ, Nat.factorial_succ]; push_cast
      have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpf, hp1, hD]
    have h_step : c (p + 1) * ∫ η : Fin (p + 1) → Space3,
          fderiv ℝ (fun ξ'' ↦ mayerhlp K Φ A ξ'' η) ξ v * g (p + 1) (Fin.append ξ η) =
        - (c p * ∫ η' : Fin p → Space3,
          mayerhlp K Φ A ξ η' * fderiv ℝ (fun ξ'' ↦ g p (Fin.append ξ'' η')) ξ v) := by
      rw [h1_eq_sum, h_last_eq, ← mul_assoc, hc_rel, mul_assoc, ← integral_const_mul (ρ / D)]
      simp_rw [mul_left_comm (ρ / D) (mayerhlp K Φ A ξ _), h_sys_eq, mul_neg, integral_neg, mul_neg]
    have hsum_succ : fderiv ℝ (fun ξ' ↦ ∑ q ∈ Finset.Icc 1 (p + 1), c q * I q ξ') ξ v =
        fderiv ℝ (fun ξ' ↦ ∑ q ∈ Finset.Icc 1 p, c q * I q ξ') ξ v +
          c (p + 1) * fderiv ℝ (I (p + 1)) ξ v := by
      rw [hI_sum_diff (p + 1), hI_sum_diff p, Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]
    change fderiv ℝ (g 0) ξ v = -fderiv ℝ (fun ξ' ↦ ∑ q ∈ Finset.Icc 1 (p + 1), c q * I q ξ') ξ v +
      c (p + 1) * ∫ η : Fin (p + 1) → Space3,
        mayerhlp K Φ A ξ η * fderiv ℝ (fun ξ' ↦ g (p + 1) (Fin.append ξ' η)) ξ v
    rw [ih, hsum_succ, hI_split, mul_add]
    linarith

private lemma integral_fderiv_single_compact_eq_zero {F : Space3 → ℝ} (hF : ContDiff ℝ 1 F)
    {M : ℝ} (hM : 0 < M) (hsupp : ∀ η : Space3, M ≤ ‖η‖ → F η = 0) (α : Fin 3) :
    ∫ η : Space3, fderiv ℝ F η (EuclideanSpace.single α (1 : ℝ)) = 0 := by
  let eα : Space3 := EuclideanSpace.single α (1 : ℝ)
  have hf_zero : ∀ η : Space3, M < ‖η‖ → fderiv ℝ F η = 0 := fun η hη ↦
    ((Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,
      (isOpen_lt continuous_const continuous_norm).mem_nhds hη,
      fun _ hy ↦ hsupp _ hy.le⟩).hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) η)).fderiv
  have hf_cont : Continuous fun η : Space3 ↦ fderiv ℝ F η eα :=
    (ContinuousLinearMap.apply ℝ ℝ eα).continuous.comp (hF.continuous_fderiv one_ne_zero)
  have hf_comp : HasCompactSupport (fun η : Space3 ↦ fderiv ℝ F η eα) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) M)
      fun η hη ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hlt
        exact hη (by simp [hf_zero η (lt_of_not_ge hlt)])
  let e1 : (Fin 3 → ℝ) ≃ᵐ Space3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin 3)
  let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) α).symm
  have hmp2 : MeasurePreserving e2 volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) α).symm
  have hf_prod_int : Integrable fun p : ℝ × (Fin 2 → ℝ) ↦ fderiv ℝ F (e1 (e2 p)) eα :=
    ((hmp1.comp hmp2).integrable_comp_emb
      (e1.measurableEmbedding.comp e2.measurableEmbedding)).mpr
      (hf_cont.integrable_of_hasCompactSupport hf_comp)
  rw [← hmp1.integral_comp', ← hmp2.integral_comp']
  change ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ F (e1 (e2 p)) eα = 0
  rw [Measure.volume_eq_prod, integral_prod_symm _ hf_prod_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  let γ (t : ℝ) : Space3 := e1 (e2 (t, y))
  have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • eα := fun t ↦ by
    ext β
    dsimp only [γ, e1, e2, eα, MeasurableEquiv.toLp_apply, PiLp.toLp_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    by_cases h : β = α
    · subst h; simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      simp [Fin.insertNth_apply_succAbove]
  have hγ_norm : ∀ t : ℝ, |t| ≤ ‖γ t‖ := fun t ↦ by
    have hval : γ t α = t := by
      dsimp only [γ, e1, e2, MeasurableEquiv.toLp_apply, PiLp.toLp_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp [Fin.insertNth_apply_same]
    simpa [hval, Real.norm_eq_abs] using PiLp.norm_apply_le (γ t) α
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ t) eα) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ γ 0 + s • eα) eα t := by
      simpa using ((hasDerivAt_id t).smul_const eα).const_add (γ 0)
    exact ((hF.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t
      (h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq))
  have hcompl : ∀ t ∉ Set.Ioc (-(M + 1)) (M + 1), fderiv ℝ F (γ t) eα = 0 := fun t ht ↦ by
    have hlt : M < |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h <;> linarith [abs_nonneg t, le_abs_self t, neg_le_abs t]
    rw [hf_zero (γ t) (lt_of_lt_of_le hlt (hγ_norm t)), zero_apply]
  have hint_iv : IntervalIntegrable (fun t ↦ fderiv ℝ F (γ t) eα) volume (-(M + 1)) (M + 1) :=
    ((hf_cont.comp ((continuous_const (y := γ 0)).add (continuous_id.smul continuous_const))).congr
      fun t ↦ congrArg (fun z ↦ fderiv ℝ F z eα) (hγ_eq t).symm).intervalIntegrable _ _
  change ∫ t : ℝ, fderiv ℝ F (γ t) eα = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_iv,
    hsupp (γ (M + 1)) (le_trans (by linarith [le_abs_self (M + 1)]) (hγ_norm (M + 1))),
    hsupp (γ (-(M + 1))) (le_trans (by linarith [neg_le_abs (-(M + 1))]) (hγ_norm (-(M + 1)))),
    sub_self]

/-- Counterexample refuting printed `(7.4)` in `arXiv:2608.10612v1` (`main.tex:2601-2615`) under
all hypotheses of `lemma7_1_repaired` at `m = 1`: with `K = ρ = D = A = 1`, a smooth nonzero
compactly supported radial bump `Φ`, and `g₀(ξ) = -∫ h_{1,1}(ξ, η) dη`, `g₁ ≡ 1`, `g_{q+2} ≡ 0`,
both the printed swapped-derivative form (at `p = 1` and `p = 2`) and the pure spurious
`∑_{q=1}^p` sum (at `p = 2`, doubling the first term) fail. -/
theorem errata_7_4_spurious_sum :
    ∃ (K ρ D A : ℝ) (Φ : ℝ → ℝ) (g : (q : ℕ) → (Fin (1 + q) → Space3) → ℝ)
      (ξ₀ : Fin 1 → Space3) (α : Fin 3),
      0 < K ∧ 0 < ρ ∧ 0 < D ∧ 0 < A ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x : Space3 ↦ Φ ‖x‖) ∧ HasCompactSupport Φ ∧
      (∀ q : ℕ, ContDiff ℝ 1 (g q)) ∧
      (∀ (q : ℕ) (ζ : Fin (1 + q) → Space3),
        SatisfiesCorrelationSystem K ρ D A Φ (g q) (g (q + 1)) ζ) ∧
      (∀ (q : ℕ) (ξ' : Fin 1 → Space3) (e : Equiv.Perm (Fin q)) (η : Fin q → Space3),
        g q (Fin.append ξ' (η ∘ e)) = g q (Fin.append ξ' η)) ∧
      (let v : Fin 1 → Space3 := Pi.single 0 (EuclideanSpace.single α (1 : ℝ))
       (fderiv ℝ (g 0) ξ₀ v ≠
         -(∑ _q ∈ Finset.Icc 1 1, (ρ ^ 1 / (((1 : ℕ).factorial : ℝ) * D ^ 1)) *
            ∫ η : Fin 1 → Space3, mayerhlp K Φ A ξ₀ η *
              fderiv ℝ (fun ξ' ↦ g 1 (Fin.append ξ' η)) ξ₀ v) +
          (ρ ^ 1 / (((1 : ℕ).factorial : ℝ) * D ^ 1)) *
            ∫ η : Fin 1 → Space3, fderiv ℝ (fun ξ' ↦ mayerhlp K Φ A ξ' η) ξ₀ v *
              g 1 (Fin.append ξ₀ η)) ∧
       (fderiv ℝ (g 0) ξ₀ v ≠
         -(∑ _q ∈ Finset.Icc 1 2, (ρ ^ 2 / (((2 : ℕ).factorial : ℝ) * D ^ 2)) *
            ∫ η : Fin 2 → Space3, mayerhlp K Φ A ξ₀ η *
              fderiv ℝ (fun ξ' ↦ g 2 (Fin.append ξ' η)) ξ₀ v) +
          (ρ ^ 2 / (((2 : ℕ).factorial : ℝ) * D ^ 2)) *
            ∫ η : Fin 2 → Space3, fderiv ℝ (fun ξ' ↦ mayerhlp K Φ A ξ' η) ξ₀ v *
              g 2 (Fin.append ξ₀ η)) ∧
       (fderiv ℝ (g 0) ξ₀ v ≠
         -(∑ _q ∈ Finset.Icc 1 2, fderiv ℝ (fun ξ' ↦ ∑ r ∈ Finset.Icc 1 2,
            (ρ ^ r / ((r.factorial : ℝ) * D ^ r)) *
              ∫ η : Fin r → Space3, mayerhlp K Φ A ξ' η * g r (Fin.append ξ' η)) ξ₀ v) +
          (ρ ^ 2 / (((2 : ℕ).factorial : ℝ) * D ^ 2)) *
            ∫ η : Fin 2 → Space3, mayerhlp K Φ A ξ₀ η *
              fderiv ℝ (fun ξ' ↦ g 2 (Fin.append ξ' η)) ξ₀ v)) := by
  let Φ (r : ℝ) : ℝ := Real.smoothTransition (1 - r ^ 2)
  have hΦ_zero : Φ 0 = 1 := by simp [Φ]
  have hΦ_supp : ∀ r : ℝ, 1 ≤ |r| → Φ r = 0 := fun r hr ↦
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs r, abs_nonneg r])
  have hΦ_comp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 1) fun r hr ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; by_contra hlt
      exact hr (hΦ_supp r (le_of_not_ge hlt))
  have hnorm_sq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space3 ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : Space3 ↦ ‖x‖ ^ 2) =
        fun x ↦ ∑ α : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α x) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [PiLp.proj_apply]
    rw [heq]
    exact contDiff_finset_sum Finset.univ fun α _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).contDiff (n := (⊤ : ℕ∞))).pow 2
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space3 ↦ Φ ‖x‖) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const (c := (1 : ℝ))).sub hnorm_sq_cd)
  let g : (q : ℕ) → (Fin (1 + q) → Space3) → ℝ
    | 0 => fun ξ ↦ - ∫ η : Space3, mayerHl1 1 Φ 1 ξ η
    | 1 => fun _ ↦ 1
    | _ + 2 => fun _ ↦ 0
  have hhl1_supp : ∀ (ξ : Fin 1 → Space3) (η : Space3),
      max 1 (‖ξ 0‖ + 2) ≤ ‖η‖ → mayerHl1 1 Φ 1 ξ η = 0 := fun ξ η hη ↦ by
    have h1 : 1 ≤ |‖η‖| := by
      rw [abs_of_nonneg (norm_nonneg _)]; exact le_trans (le_max_left _ _) hη
    have h2 : 1 ≤ |‖η - ξ 0‖| := by
      rw [abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_norm_le η (ξ 0), le_max_right 1 (‖ξ 0‖ + 2)]
    rw [mayerHl1_def, omegaPotential_def, Fin.sum_univ_two, extXi_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, extXi_succ, sub_zero,
      hΦ_supp ‖η‖ h1, hΦ_supp ‖η - ξ 0‖ h2]
    norm_num
  have hhl1_ball_supp : ∀ (ξ : Fin 1 → Space3) {ξ' : Fin 1 → Space3} {η : Space3},
      ξ' ∈ ball ξ 1 → max 1 (‖ξ 0‖ + 2) + 1 ≤ ‖η‖ → mayerHl1 1 Φ 1 ξ' η = 0 := by
    intro ξ ξ' η hξ' hη; apply hhl1_supp
    have h0 : ‖ξ' 0 - ξ 0‖ ≤ ‖ξ' - ξ‖ := norm_le_pi_norm (ξ' - ξ) 0
    have h1 : ‖ξ' 0‖ - ‖ξ 0‖ ≤ ‖ξ' 0 - ξ 0‖ := norm_sub_norm_le _ _
    rw [mem_ball_iff_norm] at hξ'
    exact le_trans (max_le (le_trans (le_max_left _ _) (by linarith))
      (by linarith [le_max_right 1 (‖ξ 0‖ + 2)])) hη
  let G : (Fin 1 → Space3) × Space3 → ℝ := fun pr ↦ mayerHl1 1 Φ 1 pr.1 pr.2
  have hG : ContDiff ℝ 1 G := contDiff_mayerHl1_joint (hΦ_cd.of_le (by simp))
  have hF'_cont : Continuous fun pr : (Fin 1 → Space3) × Space3 ↦
      fderiv ℝ (fun ξ'' ↦ G (ξ'', pr.2)) pr.1 := continuous_fderiv_prod_inl hG
  have hhl1_int : ∀ ξ : Fin 1 → Space3, Integrable fun η : Space3 ↦ mayerHl1 1 Φ 1 ξ η := fun ξ ↦
    (hG.continuous.comp ((continuous_const (y := ξ)).prodMk
      continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Space3) (max 1 (‖ξ 0‖ + 2))) fun η hη ↦ by
          rw [mem_closedBall_zero_iff]; by_contra hlt; exact hη (hhl1_supp ξ η (le_of_not_ge hlt)))
  have hg0_deriv : ∀ ξ : Fin 1 → Space3,
      HasFDerivAt (fun ξ' ↦ ∫ η : Space3, mayerHl1 1 Φ 1 ξ' η)
        (∫ η : Space3, fderiv ℝ (fun ξ'' ↦ mayerHl1 1 Φ 1 ξ'' η) ξ) ξ ∧
      Integrable (fun η : Space3 ↦ fderiv ℝ (fun ξ'' ↦ mayerHl1 1 Φ 1 ξ'' η) ξ) ∧
      ContinuousAt (fun ξ' ↦ ∫ η : Space3, fderiv ℝ (fun ξ'' ↦ mayerHl1 1 Φ 1 ξ'' η) ξ') ξ := by
    intro ξ
    let R : ℝ := max 1 (‖ξ 0‖ + 2) + 1
    let Kset : Set Space3 := closedBall (0 : Space3) R
    obtain ⟨M, hM⟩ := ((isCompact_closedBall ξ 1).prod
      (isCompact_closedBall (0 : Space3) R)).exists_bound_of_continuousOn hF'_cont.continuousOn
    let B (η : Space3) : ℝ := Kset.indicator (fun _ ↦ max M 0) η
    have hB_int : Integrable B volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := (isCompact_closedBall (0 : Space3) R).measure_lt_top.ne))
    have hbound : ∀ (η : Space3) (ξ' : Fin 1 → Space3), ξ' ∈ ball ξ 1 →
        ‖fderiv ℝ (fun ξ'' ↦ G (ξ'', η)) ξ'‖ ≤ B η := fun η ξ' hξ' ↦ by
      by_cases hη : η ∈ Kset
      · simp only [B, Set.indicator_of_mem hη]
        exact le_trans (hM (ξ', η) ⟨ball_subset_closedBall hξ', hη⟩) (le_max_left M 0)
      · have hzero : fderiv ℝ (fun ξ'' ↦ G (ξ'', η)) ξ' = 0 :=
          ((Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, isOpen_ball.mem_nhds hξ',
            fun ξ'' hξ'' ↦ hhl1_ball_supp ξ hξ''
              (le_of_not_ge (by simpa [Kset, mem_closedBall_zero_iff] using hη))⟩
            ).hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) ξ')).fderiv
        rw [hzero, norm_zero]; simp only [B, Set.indicator_of_notMem hη, le_refl]
    obtain ⟨hd, hint⟩ := hasFDerivAt_integral_prod_fst volume hG
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (hhl1_int ξ) hB_int
      (Eventually.of_forall hbound)
    refine ⟨hd, hint, continuousAt_of_dominated (Eventually.of_forall fun ξ' ↦
      ((hF'_cont.comp ((continuous_const (y := ξ')).prodMk continuous_id)).aestronglyMeasurable))
      ?_ hB_int (Eventually.of_forall fun η ↦
        (hF'_cont.comp (continuous_id.prodMk (continuous_const (y := η)))).continuousAt)⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ξ' hξ'
    exact Eventually.of_forall fun η ↦ hbound η ξ' hξ'
  have hg_cd : ∀ q : ℕ, ContDiff ℝ 1 (g q) := fun q ↦ by
    rcases q with _ | _ | q
    · rw [contDiff_one_iff_fderiv]
      have hg0_eq : g 0 = - fun ξ ↦ ∫ η : Space3, mayerHl1 1 Φ 1 ξ η := rfl
      refine ⟨fun ξ ↦ (hg0_deriv ξ).1.neg.differentiableAt,
        continuous_iff_continuousAt.mpr fun ξ ↦ ?_⟩
      have heq : fderiv ℝ (g 0) =
          fun ξ' ↦ -(∫ η : Space3, fderiv ℝ (fun ξ'' ↦ mayerHl1 1 Φ 1 ξ'' η) ξ') :=
        funext fun ξ' ↦ by rw [hg0_eq, (hg0_deriv ξ').1.neg.fderiv]
      rw [heq]; exact (hg0_deriv ξ).2.2.neg
    · exact contDiff_const
    · exact contDiff_const
  have hg_sys : ∀ (q : ℕ) (ζ : Fin (1 + q) → Space3),
      SatisfiesCorrelationSystem 1 1 1 1 Φ (g q) (g (q + 1)) ζ := fun q ζ ↦ by
    rcases q with _ | _ | q
    · rw [satisfiesCorrelationSystem_iff]
      refine ⟨fun i α ↦ ?_, fun α ↦ ?_⟩
      · have hg0_eq : g 0 = - fun ξ ↦ ∫ η : Space3, mayerHl1 1 Φ 1 ξ η := rfl
        rw [hg0_eq, (hg0_deriv ζ).1.neg.fderiv, neg_apply,
          ContinuousLinearMap.integral_apply (hg0_deriv ζ).2.1
            (Pi.single i (EuclideanSpace.single α (1 : ℝ)))]
        simp only [div_one, one_mul, g]
        rw [neg_one_mul]; congr 1
      · simp only [g, one_mul]
        have hF : ContDiff ℝ 1 (fun η' : Space3 ↦
            1 - Real.exp (-2 * 1 * 1 * omegaPotential Φ ζ η')) := by
          rw [show (fun η' ↦ 1 - Real.exp (-2 * 1 * 1 * omegaPotential Φ ζ η')) =
            fun η' ↦ mayerHl1 1 Φ 1 ζ η' from funext fun η' ↦ (mayerHl1_def _ _ _ _ _).symm]
          exact (contDiff_mayerHl1_joint (hΦ_cd.of_le (m := 1) (by simp))).comp
            (contDiff_const.prodMk contDiff_id)
        exact integral_fderiv_single_compact_eq_zero hF (by positivity : 0 < max 1 (‖ζ 0‖ + 2))
          (fun η hη ↦ by simpa [mayerHl1_def] using hhl1_supp ζ η hη) α
    · rw [satisfiesCorrelationSystem_iff]; refine ⟨fun _ _ ↦ by simp [g], fun _ ↦ by simp [g]⟩
    · rw [satisfiesCorrelationSystem_iff]; refine ⟨fun _ _ ↦ by simp [g], fun _ ↦ by simp [g]⟩
  have hg_symm : ∀ (q : ℕ) (ξ' : Fin 1 → Space3) (e : Equiv.Perm (Fin q)) (η : Fin q → Space3),
      g q (Fin.append ξ' (η ∘ e)) = g q (Fin.append ξ' η) := fun q ξ' e η ↦ by
    rcases q with _ | _ | q
    · simp [Subsingleton.elim e (Equiv.refl (Fin 0))]
    · simp [g]
    · simp [g]
  let e0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  let x2 : Space3 := (4 : ℝ) • e0
  have hx2_norm : ‖x2‖ = 4 := by simp [x2, norm_smul, he0_norm]
  have hx2_split : ∀ η : Space3, mayerHl1 1 Φ 1 (fun _ : Fin 1 ↦ x2) η =
      (1 - Real.exp (-2 * Φ ‖η‖)) + (1 - Real.exp (-2 * Φ ‖η - x2‖)) := fun η ↦ by
    rw [mayerHl1_def, omegaPotential_def, Fin.sum_univ_two, extXi_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, extXi_succ, sub_zero]
    by_cases h1 : ‖η‖ < 1
    · have h2 : 1 ≤ |‖η - x2‖| := by
        rw [abs_of_nonneg (norm_nonneg _), norm_sub_rev]
        linarith [norm_sub_norm_le x2 η]
      rw [hΦ_supp ‖η - x2‖ h2]; simp only [mul_one, add_zero, mul_zero, Real.exp_zero]; ring
    · have h1' : 1 ≤ |‖η‖| := by rw [abs_of_nonneg (norm_nonneg _)]; exact le_of_not_gt h1
      rw [hΦ_supp ‖η‖ h1']; simp only [mul_one, zero_add, mul_zero, Real.exp_zero]; ring
  have h1_comp : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 →
      Integrable fun η : Space3 ↦ f (Φ ‖η‖) := fun f hf hf0 ↦
    (hf.comp hΦ_cd.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 1)
        fun η hη ↦ by
          rw [mem_closedBall_zero_iff]; by_contra hlt
          have hge : 1 ≤ |‖η‖| := by
            rw [abs_of_nonneg (norm_nonneg _)]; exact le_of_not_ge hlt
          exact hη (by simp [hΦ_supp ‖η‖ hge, hf0]))
  have h1_int : Integrable fun η : Space3 ↦ 1 - Real.exp (-2 * Φ ‖η‖) :=
    h1_comp (fun t ↦ 1 - Real.exp (-2 * t))
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (by simp)
  have hdiff_int : 0 < (∫ η : Space3, mayerHl1 1 Φ 1 (fun _ : Fin 1 ↦ x2) η) -
      (∫ η : Space3, mayerHl1 1 Φ 1 (fun _ : Fin 1 ↦ 0) η) := by
    have hx2_eq : ∫ η : Space3, mayerHl1 1 Φ 1 (fun _ : Fin 1 ↦ x2) η =
        2 * ∫ η : Space3, (1 - Real.exp (-2 * Φ ‖η‖)) := by
      simp_rw [hx2_split]
      rw [integral_add h1_int (h1_int.comp_sub_right x2),
        integral_sub_right_eq_self (fun η : Space3 ↦ 1 - Real.exp (-2 * Φ ‖η‖)) x2]; ring
    have h0_pt : ∀ η : Space3, mayerHl1 1 Φ 1 (fun _ : Fin 1 ↦ 0) η =
        1 - Real.exp (-4 * Φ ‖η‖) := fun η ↦ by
      rw [mayerHl1_def, omegaPotential_def, Fin.sum_univ_two, extXi_zero,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, extXi_succ, sub_zero]
      congr 2; ring
    have h0_eq : ∫ η : Space3, mayerHl1 1 Φ 1 (fun _ : Fin 1 ↦ 0) η =
        ∫ η : Space3, (1 - Real.exp (-4 * Φ ‖η‖)) :=
      integral_congr_ae (Eventually.of_forall h0_pt)
    rw [hx2_eq, h0_eq, ← integral_const_mul, ← integral_sub (h1_int.const_mul 2)
      ((hhl1_int (fun _ ↦ 0)).congr (Eventually.of_forall h0_pt))]
    rw [show (fun η : Space3 ↦ 2 * (1 - Real.exp (-2 * Φ ‖η‖)) - (1 - Real.exp (-4 * Φ ‖η‖))) =
        fun η ↦ (1 - Real.exp (-2 * Φ ‖η‖)) ^ 2 from funext fun η ↦ by
          rw [show (-4 * Φ ‖η‖) = (-2 * Φ ‖η‖) + (-2 * Φ ‖η‖) by ring, Real.exp_add]; ring]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul hΦ_cd.continuous))).pow 2)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 1)
        fun η hη ↦ by
          rw [mem_closedBall_zero_iff]; by_contra hlt
          have hge : 1 ≤ |‖η‖| := by
            rw [abs_of_nonneg (norm_nonneg _)]; exact le_of_not_ge hlt
          exact hη (by simp [hΦ_supp ‖η‖ hge]))
      (fun _ ↦ sq_nonneg _) ?_
    simp only [norm_zero, hΦ_zero, mul_one, ne_eq, sq_eq_zero_iff, sub_eq_zero,
      eq_comm (a := (1 : ℝ))]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne
  let φ (t : ℝ) : ℝ := g 0 (fun _ : Fin 1 ↦ t • e0)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ (g 0) (fun _ : Fin 1 ↦ t • e0)
      (Pi.single 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s • e0))
        (Pi.single 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • (fun _ : Fin 1 ↦ e0)) (fun _ : Fin 1 ↦ e0) t := by
        simpa using (hasDerivAt_id t).smul_const (fun _ : Fin 1 ↦ e0)
      rwa [show (fun s : ℝ ↦ s • (fun _ : Fin 1 ↦ e0)) = fun s ↦ (fun _ : Fin 1 ↦ s • e0) from rfl,
        show (fun _ : Fin 1 ↦ e0) =
            Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          from by ext j α'; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [e0]] at h1
    exact (((hg_cd 0).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
  obtain ⟨t₀, _, ht₀⟩ := exists_hasDerivAt_eq_slope φ _ (by norm_num : (0 : ℝ) < 4)
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) fun t _ ↦ hφ_deriv t
  let ξ₀ : Fin 1 → Space3 := fun _ ↦ t₀ • e0
  let v0 : Fin 1 → Space3 := Pi.single 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hLHS_ne : fderiv ℝ (g 0) ξ₀ v0 ≠ 0 := by
    have hφ40 : φ 4 ≠ φ 0 := by
      dsimp only [φ, g]
      rw [show (fun _ : Fin 1 ↦ (4 : ℝ) • e0) = fun _ ↦ x2 from rfl,
        show (fun _ : Fin 1 ↦ (0 : ℝ) • e0) = fun _ ↦ 0 from by ext; simp]
      linarith
    have hne := div_ne_zero (sub_ne_zero.mpr hφ40) (by norm_num : (4 : ℝ) - 0 ≠ 0)
    rwa [← ht₀] at hne
  refine ⟨1, 1, 1, 1, Φ, g, ξ₀, 0, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    hΦ_cd, hΦ_comp, hg_cd, hg_sys, hg_symm, ?_⟩
  change (fderiv ℝ (g 0) ξ₀ v0 ≠ _ ∧ fderiv ℝ (g 0) ξ₀ v0 ≠ _ ∧ fderiv ℝ (g 0) ξ₀ v0 ≠ _)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Space3) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have hI1_eq : ∀ ξ' : Fin 1 → Space3,
      ∫ η : Fin 1 → Space3, mayerhlp 1 Φ 1 ξ' η * g 1 (Fin.append ξ' η) = - g 0 ξ' := fun ξ' ↦ by
    rw [show (fun η : Fin 1 → Space3 ↦ mayerhlp 1 Φ 1 ξ' η * g 1 (Fin.append ξ' η)) =
        fun η ↦ mayerHl1 1 Φ 1 ξ' (MeasurableEquiv.funUnique (Fin 1) Space3 η) from
      funext fun η ↦ by simp [g, mayerhlp_one],
      hmp.integral_comp' (g := fun x : Space3 ↦ mayerHl1 1 Φ 1 ξ' x)]
    simp [g]
  have hI2_eq : ∀ ξ' : Fin 1 → Space3,
      ∫ η : Fin 2 → Space3, mayerhlp 1 Φ 1 ξ' η * g 2 (Fin.append ξ' η) = 0 := fun _ ↦ by simp [g]
  have hg1_fd : ∀ η : Fin 1 → Space3, fderiv ℝ (fun ξ' ↦ g 1 (Fin.append ξ' η)) ξ₀ v0 = 0 :=
    fun _ ↦ by simp [g]
  have hg2_fd : ∀ η : Fin 2 → Space3, fderiv ℝ (fun ξ' ↦ g 2 (Fin.append ξ' η)) ξ₀ v0 = 0 :=
    fun _ ↦ by simp [g]
  have hhlp1_fd : ∫ η : Fin 1 → Space3,
      fderiv ℝ (fun ξ' ↦ mayerhlp 1 Φ 1 ξ' η) ξ₀ v0 * g 1 (Fin.append ξ₀ η) =
      - fderiv ℝ (g 0) ξ₀ v0 := by
    have hf : (fun η : Fin 1 → Space3 ↦
        fderiv ℝ (fun ξ' ↦ mayerhlp 1 Φ 1 ξ' η) ξ₀ v0 * g 1 (Fin.append ξ₀ η)) =
        fun η ↦ fderiv ℝ (fun ξ' ↦ mayerHl1 1 Φ 1 ξ'
          (MeasurableEquiv.funUnique (Fin 1) Space3 η)) ξ₀ v0 := funext fun η ↦ by
      rw [show (fun ξ' : Fin 1 → Space3 ↦ mayerhlp 1 Φ 1 ξ' η) =
        fun ξ' ↦ mayerHl1 1 Φ 1 ξ' (η 0) from funext fun ξ' ↦ mayerhlp_one _ _ _ _ _]; simp [g]
    have hg0_neg : fderiv ℝ (fun ξ' : Fin 1 → Space3 ↦ ∫ η : Space3, mayerHl1 1 Φ 1 ξ' η) ξ₀ v0 =
        - fderiv ℝ (g 0) ξ₀ v0 := by
      have hfun : (fun ξ' : Fin (1 + 0) → Space3 ↦ ∫ η : Space3, mayerHl1 1 Φ 1 ξ' η) = -(g 0) :=
        funext fun _ ↦ by simp [g]
      change fderiv ℝ (fun ξ' : Fin (1 + 0) → Space3 ↦ ∫ η : Space3, mayerHl1 1 Φ 1 ξ' η) ξ₀ v0 = _
      rw [hfun, fderiv_neg, neg_apply]
    rw [hf, hmp.integral_comp' (g := fun x : Space3 ↦
        fderiv ℝ (fun ξ' ↦ mayerHl1 1 Φ 1 ξ' x) ξ₀ v0),
      ← ContinuousLinearMap.integral_apply (hg0_deriv ξ₀).2.1 v0, ← (hg0_deriv ξ₀).1.fderiv,
      hg0_neg]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∫ η : Fin 1 → Space3, mayerhlp 1 Φ 1 ξ₀ η *
        fderiv ℝ (fun ξ' ↦ g 1 (Fin.append ξ' η)) ξ₀ v0 = 0 := by
      simp_rw [hg1_fd, mul_zero, integral_zero]
    rw [h0, hhlp1_fd]
    simp only [mul_zero, Finset.sum_const_zero, neg_zero, zero_add, one_pow, Nat.factorial_one,
      Nat.cast_one, mul_one, div_one, one_mul]
    intro heq; exact hLHS_ne (by linarith)
  · have h0 : ∫ η : Fin 2 → Space3, mayerhlp 1 Φ 1 ξ₀ η *
        fderiv ℝ (fun ξ' ↦ g 2 (Fin.append ξ' η)) ξ₀ v0 = 0 := by
      simp_rw [hg2_fd, mul_zero, integral_zero]
    have h0' : ∫ η : Fin 2 → Space3,
        fderiv ℝ (fun ξ' ↦ mayerhlp 1 Φ 1 ξ' η) ξ₀ v0 * g 2 (Fin.append ξ₀ η) = 0 := by
      simp [g]
    rw [h0, h0']
    simp only [mul_zero, Finset.sum_const_zero, neg_zero, zero_add]
    exact hLHS_ne
  · have hsum2 : (fun ξ' : Fin (1 + 0) → Space3 ↦ ∑ r ∈ Finset.Icc 1 2,
        (1 ^ r / ((r.factorial : ℝ) * 1 ^ r)) *
          ∫ η : Fin r → Space3, mayerhlp 1 Φ 1 ξ' η * g r (Fin.append ξ' η)) = -(g 0) :=
      funext fun ξ' ↦ by
        rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
          hI1_eq ξ', hI2_eq ξ']
        simp only [Pi.neg_apply]; norm_num
    have h0 : ∫ η : Fin 2 → Space3, mayerhlp 1 Φ 1 ξ₀ η *
        fderiv ℝ (fun ξ' ↦ g 2 (Fin.append ξ' η)) ξ₀ v0 = 0 := by
      simp_rw [hg2_fd, mul_zero, integral_zero]
    have hfd_neg : fderiv ℝ (-(g 0)) ξ₀ (Pi.single 0 (EuclideanSpace.single 0 1)) =
        - fderiv ℝ (g 0) ξ₀ v0 := by
      rw [fderiv_neg]; rfl
    change fderiv ℝ (g 0) ξ₀ v0 ≠
      -(∑ _q ∈ Finset.Icc 1 2, fderiv ℝ (fun ξ' : Fin (1 + 0) → Space3 ↦ ∑ r ∈ Finset.Icc 1 2,
        (1 ^ r / ((r.factorial : ℝ) * 1 ^ r)) *
          ∫ η : Fin r → Space3, mayerhlp 1 Φ 1 ξ' η * g r (Fin.append ξ' η)) ξ₀
            (Pi.single 0 (EuclideanSpace.single 0 1))) +
        (1 ^ 2 / (((2 : ℕ).factorial : ℝ) * 1 ^ 2)) *
          ∫ η : Fin 2 → Space3, mayerhlp 1 Φ 1 ξ₀ η *
            fderiv ℝ (fun ξ' ↦ g 2 (Fin.append ξ' η)) ξ₀ v0
    have hsum_c : ∀ c : ℝ, ∑ _q ∈ Finset.Icc 1 2, -c = -(2 * c) := fun c ↦ by
      rw [Finset.sum_const, show (Finset.Icc 1 2).card = 2 from by decide, nsmul_eq_mul]; ring
    rw [hsum2, hfd_neg, h0, mul_zero]
    have h1 := hsum_c ((fderiv ℝ (g 0) ξ₀) v0)
    intro heq; exact hLHS_ne (by linarith)

end

end Papers.arxiv_2608_10612
