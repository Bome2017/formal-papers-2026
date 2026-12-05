module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torkel E Loman, Alexander P Browning, Ruth
   E Baker, "Structural functional identifiability and model discovery in differential equation
   models", arXiv:2606.30289, https://arxiv.org/abs/2606.30289. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2606_30289.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Structural Non-Identifiability for General Classes of Differential Equation Models

This module formalizes the general functional non-identifiability propositions, repeated-function
counter-proof, and showcase differential equation models of Loman, Browning, and Baker,
*Structural functional identifiability and model discovery in differential equation models*
(`arXiv:2606.30289`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30289.scalarUDEVectorField`, `sameObservedOutputs_scalarUDE`,
  `isGloballyNonIdentifiable_scalarUDE`, `isStructurallyNonIdentifiableOn_scalarUDE`: scalar
  hybrid ODE non-identifiability, instantiated on the self-activation loop and four scalar models.
* `Papers.arxiv_2606_30289.partialUDEVectorField`, `sameObservedOutputs_partialUDE`,
  `isGloballyNonIdentifiable_partialUDE`, `isStructurallyNonIdentifiableOn_partialUDE`: partially
  augmented systems, instantiated on the damped oscillator and three multivariate showcase models.
* `Papers.arxiv_2606_30289.repeatedUDEVectorField`, `repeatedUDEVectorField_compensated_zero`,
  `repeatedUDEVectorField_compensated_one_eq_iff`,
  `isGloballyIdentifiable_repeatedUDE_of_known_g₂`: repeated-function counter-proof.
* `Papers.arxiv_2606_30289.completeUDEVectorField`, `sameObservedOutputs_completeUDE`,
  `isGloballyNonIdentifiable_completeUDE`, `isStructurallyNonIdentifiableOn_completeUDE`: fully
  augmented systems, instantiated on the biomass-nutrient model and three showcase models.
* `Papers.arxiv_2606_30289.sameObservedOutputs_neuralODE_coordShift`,
  `forall_isGloballyIdentifiable_neuralODE_iff_surjective`: neural ODE identifiability criterion.

## Source correspondence

* `prop:1var_nonident`, `eq:1var_nonident_expr`, `fig:single_var_nonident`, `appendix:proof_1var`,
  `appendix:examples_1var` (`main.tex`, lines 130–155, 587–600,
  1016–1046).
* `prop:multivar_nonident`, `eq:multivar_nonident_expr`, `appendix:proof_multivar`,
  `appendix:repeated_function_counterexample`, `appendix:examples_multivar` (`main.tex`,
  lines 159–190, 602–645, 1050–1077).
* `prop:complete_UDE_nonident`, `eq:complete_UDE_nonident_expr`, `appendix:proof_complete_UDE`,
  `appendix:examples_complete` (`main.tex`, lines 193–218, 647–659, 1081–1106).
* `prop:nonident_neural_odes`, `appendix:proof_neural_odes` (`main.tex`, lines 221–235, 661–682).
-/

public section

namespace Papers.arxiv_2606_30289

open Set Filter Topology
open scoped ContDiff ENNReal

/-! ### Internal boundedness, reduction, and perturbation helpers -/

private lemma exists_norm_bound_of_isBounded {X : Type*} [SeminormedAddCommGroup X]
    {S : Set X} (hS : Bornology.IsBounded S) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ S, ‖x‖ ≤ M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hS
  refine ⟨max R 1, le_max_right R 1, fun x hx ↦ ?_⟩
  have hdist : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
  rw [dist_zero_right] at hdist; exact hdist.trans (le_max_left R 1)

private lemma exists_pos_perturbation_of_bound {X : Type*} {S : Set X} (φ : X → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hφ : ∀ x ∈ S, |φ x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, |δ * φ x| ≤ ε / 2 := by
  have hB1 : 0 < B + 1 := by linarith
  refine ⟨ε / (2 * (B + 1)), div_pos hε (by positivity), fun x hx ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg (le_of_lt (div_pos hε (by positivity)))]
  calc
    ε / (2 * (B + 1)) * |φ x| ≤ ε / (2 * (B + 1)) * (B + 1) := by gcongr; linarith [hφ x hx]
    _ = ε / 2 := by field_simp

private lemma isStructurallyNonIdentifiableOn_mono_set {P X Y Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {S T : Set U} {θ₁ : P} (hST : S ⊆ T)
    (h : IsStructurallyNonIdentifiableOn Θ F H icObs comp T θ₁) :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff] at h ⊢
  refine ⟨h.1, fun hloc ↦ h.2 ?_⟩; rw [isLocallyIdentifiableOn_iff] at hloc ⊢
  obtain ⟨_, ε, hε, huniq⟩ := hloc
  refine ⟨h.1, ε, hε, fun θ₂ hθ₂ hsame hlt ↦ huniq θ₂ hθ₂ hsame (lt_of_le_of_lt ?_ hlt)⟩
  rw [supEdistOn_def, iSup₂_le_iff]; exact fun u hu ↦ edist_le_supEdistOn (hST hu)

private lemma isStructurallyNonIdentifiableOn_of_family {P X Y Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {S : Set U} {θ₁ : P} (hθ₁ : θ₁ ∈ Θ)
    (hfam : ∀ ε : ℝ, 0 < ε → ∃ θ₂ ∈ Θ, (∀ x, F θ₁ x = F θ₂ x) ∧
      comp θ₁ ≠ comp θ₂ ∧ ∀ u ∈ S, |comp θ₁ u - comp θ₂ u| ≤ ε / 2) :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, huniq⟩ ↦ ?_⟩
  obtain ⟨θ₂, hθ₂, hvf, hne, hbd⟩ := hfam ε hε
  exact hne (huniq θ₂ hθ₂ (sameObservedOutputs_of_vectorField_eq H icObs hvf)
    (supEdistOn_lt_ofReal_of_le (δ := ε / 2) (by linarith) (by linarith) hbd))

private lemma coord_abs_le_of_norm_le {n : ℕ} {x : Fin n → ℝ} {M : ℝ}
    (hx : ‖x‖ ≤ M) (i : Fin n) : |x i| ≤ M := by
  rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans hx

private lemma contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ 1 (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma fin2_eq_one_of_ne_zero {j : Fin 2} (hj : j ≠ 0) : j = 1 := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact (hj rfl).elim
  · obtain rfl : k = 0 := Subsingleton.elim k 0; rfl

private def swapFin2CLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (if i = 0 then 1 else 0)

@[simp] private lemma swapFin2CLM_zero (x : Fin 2 → ℝ) : swapFin2CLM x 0 = x 1 := rfl
@[simp] private lemma swapFin2CLM_one (x : Fin 2 → ℝ) : swapFin2CLM x 1 = x 0 := rfl

private lemma swapFin2CLM_involutive (x : Fin 2 → ℝ) : swapFin2CLM (swapFin2CLM x) = x := by
  ext i; rcases eq_or_ne i 0 with rfl | hi; · rfl
  · obtain rfl := fin2_eq_one_of_ne_zero hi; rfl

private lemma sameObservedOutputs_of_involutive_clm {P P' X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : P → X → X} {F' : P' → X → X}
    {H : X → Y} {icObs : X → Z} (L : X →L[ℝ] X) (hL : ∀ x, L (L x) = x)
    {θ₁ θ₂ : P} {θ₁' θ₂' : P'} (h₁ : ∀ x, L (F θ₁ x) = F' θ₁' (L x))
    (h₂ : ∀ x, L (F' θ₂' x) = F θ₂ (L x))
    (hsame : SameObservedOutputs F' (H ∘ L) (icObs ∘ L) θ₁' θ₂') :
    SameObservedOutputs F H icObs θ₁ θ₂ := by
  have h₁' : ∀ x, L (F' θ₁' x) = F θ₁ (L x) := fun x ↦ by
    simpa [hL] using congrArg L (h₁ (L x)).symm
  have h₂' : ∀ x, L (F θ₂ x) = F' θ₂' (L x) := fun x ↦ by
    simpa [hL] using congrArg L (h₂ (L x)).symm
  rw [sameObservedOutputs_iff] at hsame ⊢
  refine ⟨fun J γ₁ hγ₁ ↦ ?_, fun J γ₂ hγ₂ ↦ ?_⟩
  · obtain ⟨γ₂', hγ₂', hic, hout⟩ := hsame.1 J (L ∘ γ₁) (hγ₁.map (fun _ ↦ L.hasFDerivAt) h₁)
    exact ⟨L ∘ γ₂', hγ₂'.map (fun _ ↦ L.hasFDerivAt) h₂,
      by simpa [Function.comp_apply, hL] using hic,
      fun t ht ↦ by simpa [Function.comp_apply, hL] using hout t ht⟩
  · obtain ⟨γ₁', hγ₁', hic, hout⟩ := hsame.2 J (L ∘ γ₂) (hγ₂.map (fun _ ↦ L.hasFDerivAt) h₂')
    exact ⟨L ∘ γ₁', hγ₁'.map (fun _ ↦ L.hasFDerivAt) h₁',
      by simpa [Function.comp_apply, hL] using hic,
      fun t ht ↦ by simpa [Function.comp_apply, hL] using hout t ht⟩

private lemma isStructurallyNonIdentifiableOn_of_involutive_reduction {P P' X Y Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Θ : Set P} {F : P → X → X} {H : X → Y}
    {icObs : X → Z} {comp : P → (U → ℝ)} {Θ' : Set P'} {F' : P' → X → X}
    {comp' : P' → (U → ℝ)} {S : Set U} {θ₁ : P} {θ₁' : P'} (hθ₁ : θ₁ ∈ Θ)
    (L : X →L[ℝ] X) (hL : ∀ x, L (L x) = x)
    (hprop : IsStructurallyNonIdentifiableOn Θ' F' (H ∘ L) (icObs ∘ L) comp' S θ₁')
    (σ : P' → P) (hσ_mem : ∀ θ' ∈ Θ', σ θ' ∈ Θ)
    (h₁ : ∀ x, L (F θ₁ x) = F' θ₁' (L x))
    (h₂ : ∀ θ' ∈ Θ', ∀ x, L (F' θ' x) = F (σ θ') (L x))
    (hdist : ∀ θ' ∈ Θ', ∀ u ∈ S, |comp θ₁ u - comp (σ θ') u| = |comp' θ₁' u - comp' θ' u|)
    (hinj : ∀ θ' ∈ Θ', comp θ₁ = comp (σ θ') → comp' θ₁' = comp' θ') :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff] at hprop ⊢
  refine ⟨hθ₁, fun ⟨_, ε, hε, huniq⟩ ↦ hprop.2 ⟨hprop.1, ε, hε, fun θ' hθ' hsame hlt ↦ ?_⟩⟩
  refine hinj θ' hθ' (huniq (σ θ') (hσ_mem θ' hθ')
    (sameObservedOutputs_of_involutive_clm L hL h₁ (h₂ θ' hθ') hsame) (lt_of_le_of_lt ?_ hlt))
  rw [supEdistOn_def, iSup₂_le_iff]; intro u hu
  have he : edist (comp θ₁ u) (comp (σ θ') u) = edist (comp' θ₁' u) (comp' θ' u) := by
    simp only [edist_dist, Real.dist_eq, hdist θ' hθ' u hu]
  exact he.trans_le (edist_le_supEdistOn hu)

private lemma abs_sub_sgn_mul {sgn a b : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    |a - sgn * b| = |sgn * a - b| := by
  rcases hsgn with rfl | rfl; · ring_nf
  · rw [show a - -1 * b = -(-1 * a - b) by ring, abs_neg]

private lemma sgn_mul_cancel {sgn a : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) : sgn * (sgn * a) = a := by
  rcases hsgn with rfl | rfl <;> ring

/-! ### Scalar Hybrid ODE Models -/

section ScalarUDE

variable {P Y Z : Type*}

/-- Vector field `x ↦ f(x) + g(p, x)` of a scalar hybrid ordinary differential equation. -/
def scalarUDEVectorField (g : P → ℝ → ℝ) (θ : (ℝ → ℝ) × P) (x : ℝ) : ℝ := θ.1 x + g θ.2 x
theorem scalarUDEVectorField_def (g : P → ℝ → ℝ) :
    scalarUDEVectorField g = fun θ x ↦ θ.1 x + g θ.2 x := by rfl
@[simp] theorem scalarUDEVectorField_apply (g : P → ℝ → ℝ) (θ : (ℝ → ℝ) × P) (x : ℝ) :
    scalarUDEVectorField g θ x = θ.1 x + g θ.2 x := by rfl

/-- Admissible `C¹` configuration space `{(f, p) | f ∈ C¹ ∧ g(p, ·) ∈ C¹}` for scalar UDEs. -/
def scalarUDEAdmissible (g : P → ℝ → ℝ) : Set ((ℝ → ℝ) × P) :=
  {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (g θ.2)}
theorem scalarUDEAdmissible_def (g : P → ℝ → ℝ) :
    scalarUDEAdmissible g = {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (g θ.2)} := by rfl
@[simp] theorem mem_scalarUDEAdmissible_iff {g : P → ℝ → ℝ} {θ : (ℝ → ℝ) × P} :
    θ ∈ scalarUDEAdmissible g ↔ ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (g θ.2) := by rfl

/-- Compensated function `f₂(x) = f₁(x) + g(p₁, x) - g(p₂, x)` for scalar hybrid ODEs. -/
def scalarUDECompensated (g : P → ℝ → ℝ) (f₁ : ℝ → ℝ) (p₁ p₂ : P) (x : ℝ) : ℝ :=
  f₁ x + g p₁ x - g p₂ x
theorem scalarUDECompensated_def (g : P → ℝ → ℝ) (f₁ : ℝ → ℝ) (p₁ p₂ : P) :
    scalarUDECompensated g f₁ p₁ p₂ = fun x ↦ f₁ x + g p₁ x - g p₂ x := by rfl
@[simp] theorem scalarUDECompensated_apply (g : P → ℝ → ℝ) (f₁ : ℝ → ℝ) (p₁ p₂ : P) (x : ℝ) :
    scalarUDECompensated g f₁ p₁ p₂ x = f₁ x + g p₁ x - g p₂ x := by rfl

theorem scalarUDECompensated_mem_admissible {g : P → ℝ → ℝ} {f₁ : ℝ → ℝ} {p₁ p₂ : P}
    (h₁ : (f₁, p₁) ∈ scalarUDEAdmissible g) (hp₂ : ContDiff ℝ 1 (g p₂)) :
    (scalarUDECompensated g f₁ p₁ p₂, p₂) ∈ scalarUDEAdmissible g := by
  rw [mem_scalarUDEAdmissible_iff] at h₁ ⊢; exact ⟨(h₁.1.add h₁.2).sub hp₂, hp₂⟩
theorem scalarUDEVectorField_compensated (g : P → ℝ → ℝ) (f₁ : ℝ → ℝ) (p₁ p₂ : P)
    (x : ℝ) : scalarUDEVectorField g (scalarUDECompensated g f₁ p₁ p₂, p₂) x =
      scalarUDEVectorField g (f₁, p₁) x := by simp

/-- Any parameter `p₂` paired with `scalarUDECompensated g f₁ p₁ p₂` gives identical outputs. -/
theorem sameObservedOutputs_scalarUDE (g : P → ℝ → ℝ) (H : ℝ → Y) (icObs : ℝ → Z)
    (f₁ : ℝ → ℝ) (p₁ p₂ : P) :
    SameObservedOutputs (scalarUDEVectorField g) H icObs
      (f₁, p₁) (scalarUDECompensated g f₁ p₁ p₂, p₂) :=
  sameObservedOutputs_of_vectorField_eq H icObs fun x ↦
    (scalarUDEVectorField_compensated g f₁ p₁ p₂ x).symm

/-- Global functional non-identifiability for scalar hybrid ODEs when `g p₂ ≠ g p₁`. -/
theorem isGloballyNonIdentifiable_scalarUDE {g : P → ℝ → ℝ} (H : ℝ → Y) (icObs : ℝ → Z)
    {f₁ : ℝ → ℝ} {p₁ : P} (h₁ : (f₁, p₁) ∈ scalarUDEAdmissible g)
    (hp₂ : ∃ p₂ : P, ContDiff ℝ 1 (g p₂) ∧ g p₂ ≠ g p₁) :
    IsGloballyNonIdentifiable (scalarUDEAdmissible g) (scalarUDEVectorField g) H icObs
      Prod.fst (f₁, p₁) := by
  obtain ⟨p₂, hgp₂, hne⟩ := hp₂; rw [isGloballyNonIdentifiable_iff]
  refine ⟨h₁, (scalarUDECompensated g f₁ p₁ p₂, p₂), scalarUDECompensated_mem_admissible h₁ hgp₂,
    sameObservedOutputs_scalarUDE g H icObs f₁ p₁ p₂, fun heq ↦ hne (funext fun x ↦ ?_)⟩
  have hx := congrFun heq x; simp only [scalarUDECompensated_apply] at hx; linarith

/-- Structural non-identifiability on `S` for scalar hybrid ODEs under arbitrary proximity. -/
theorem isStructurallyNonIdentifiableOn_scalarUDE {g : P → ℝ → ℝ} (H : ℝ → Y) (icObs : ℝ → Z)
    {S : Set ℝ} {f₁ : ℝ → ℝ} {p₁ : P} (h₁ : (f₁, p₁) ∈ scalarUDEAdmissible g)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ p₂ : P, ContDiff ℝ 1 (g p₂) ∧ g p₂ ≠ g p₁ ∧
      ∀ x ∈ S, |g p₁ x - g p₂ x| ≤ ε / 2) :
    IsStructurallyNonIdentifiableOn (scalarUDEAdmissible g) (scalarUDEVectorField g) H icObs
      Prod.fst S (f₁, p₁) := by
  refine isStructurallyNonIdentifiableOn_of_family h₁ fun ε hε ↦ ?_
  obtain ⟨p₂, hgp₂, hne, hbd⟩ := happrox ε hε
  refine ⟨(scalarUDECompensated g f₁ p₁ p₂, p₂), scalarUDECompensated_mem_admissible h₁ hgp₂,
    fun x ↦ (scalarUDEVectorField_compensated g f₁ p₁ p₂ x).symm,
    fun heq ↦ hne (funext fun x ↦ by
      have hx := congrFun heq x; simp only [scalarUDECompensated_apply] at hx; linarith),
    fun x hx ↦ ?_⟩
  rw [show f₁ x - scalarUDECompensated g f₁ p₁ p₂ x = -(g p₁ x - g p₂ x) by
    simp only [scalarUDECompensated_apply]; ring, abs_neg]
  exact hbd x hx

/-- Admissible `C¹` configurations `(f, p)` with `f ∈ C¹` for scalar showcase models. -/
def scalarShowcaseAdmissible (P : Type*) : Set ((ℝ → ℝ) × P) := {θ | ContDiff ℝ 1 θ.1}
theorem scalarShowcaseAdmissible_def (P : Type*) :
    scalarShowcaseAdmissible P = {θ | ContDiff ℝ 1 θ.1} := by rfl
@[simp] theorem mem_scalarShowcaseAdmissible_iff {θ : (ℝ → ℝ) × P} :
    θ ∈ scalarShowcaseAdmissible P ↔ ContDiff ℝ 1 θ.1 := by rfl

private lemma isStructurallyNonIdentifiableOn_scalarShowcase {g : P → ℝ → ℝ}
    (hg : ∀ p : P, ContDiff ℝ 1 (g p)) {F : (ℝ → ℝ) × P → ℝ → ℝ} {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hF : ∀ θ x, F θ x = sgn * θ.1 x + g θ.2 x)
    (H : ℝ → Y) (icObs : ℝ → Z) {S : Set ℝ} {θ₁ : (ℝ → ℝ) × P}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible P) (φ : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hφ_bd : ∀ x ∈ S, |φ x| ≤ B) (x₀ : ℝ) (hx₀ : φ x₀ ≠ 0) (pPert : ℝ → P)
    (hp_diff : ∀ δ > 0, ∀ x, g θ₁.2 x - g (pPert δ) x = δ * φ x) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible P) F H icObs Prod.fst S θ₁ := by
  have hθ₁' : (fun x ↦ sgn * θ₁.1 x, θ₁.2) ∈ scalarUDEAdmissible g :=
    ⟨contDiff_const.mul (mem_scalarShowcaseAdmissible_iff.mp hθ₁), hg θ₁.2⟩
  refine isStructurallyNonIdentifiableOn_of_involutive_reduction hθ₁
    (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ rfl)
    (isStructurallyNonIdentifiableOn_scalarUDE (H ∘ ContinuousLinearMap.id ℝ ℝ)
      (icObs ∘ ContinuousLinearMap.id ℝ ℝ) hθ₁' fun ε hε ↦ ?_)
    (fun θ' ↦ (fun x ↦ sgn * θ'.1 x, θ'.2)) (fun θ' hθ' ↦ contDiff_const.mul hθ'.1)
    (fun x ↦ hF θ₁ x) (fun θ' _ x ↦ by simp [hF, sgn_mul_cancel hsgn])
    (fun θ' _ _ _ ↦ abs_sub_sgn_mul hsgn)
    (fun θ' _ heq ↦ funext fun x ↦ by
      simpa [sgn_mul_cancel hsgn] using congrArg (sgn * ·) (congrFun heq x))
  obtain ⟨δ, hδ, hbd⟩ := exists_pos_perturbation_of_bound φ B hB hφ_bd hε
  refine ⟨pPert δ, hg _, fun h ↦ ?_, fun x hx ↦ by rw [hp_diff δ hδ x]; exact hbd x hx⟩
  have hval := hp_diff δ hδ x₀; rw [congrFun h x₀, sub_self] at hval
  exact mul_ne_zero (ne_of_gt hδ) hx₀ hval.symm

/-- Vector field `x ↦ f(x) - d * x` for a single-species self-activation loop. -/
def selfActivationLoopVectorField (θ : (ℝ → ℝ) × ℝ) (x : ℝ) : ℝ :=
  scalarUDEVectorField (fun d y ↦ -d * y) θ x
@[simp] theorem selfActivationLoopVectorField_apply (θ : (ℝ → ℝ) × ℝ) (x : ℝ) :
    selfActivationLoopVectorField θ x = θ.1 x - θ.2 * x := by
  simp [selfActivationLoopVectorField]; ring

/-- Compensating `f₁` by `(d₂ - d₁) * x` preserves observed outputs in `X' = f(X) - d X`. -/
theorem sameObservedOutputs_selfActivationLoop (H : ℝ → Y) (icObs : ℝ → Z)
    (f₁ : ℝ → ℝ) (d₁ d₂ : ℝ) : SameObservedOutputs selfActivationLoopVectorField H icObs
      (f₁, d₁) (fun x ↦ f₁ x + (d₂ - d₁) * x, d₂) := by
  rw [show selfActivationLoopVectorField = scalarUDEVectorField (fun d y ↦ -d * y) from rfl,
    show (fun x ↦ f₁ x + (d₂ - d₁) * x) = scalarUDECompensated (fun d y ↦ -d * y) f₁ d₁ d₂ by
      ext x; simp only [scalarUDECompensated_apply]; ring]
  exact sameObservedOutputs_scalarUDE (fun d y ↦ -d * y) H icObs f₁ d₁ d₂

/-- Structural non-identifiability of `f` on bounded `S` in `selfActivationLoopVectorField`. -/
theorem isStructurallyNonIdentifiableOn_selfActivationLoop (H : ℝ → Y) (icObs : ℝ → Z)
    {S : Set ℝ} (hS : Bornology.IsBounded S) {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible ℝ) selfActivationLoopVectorField
      H icObs Prod.fst S θ₁ := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_scalarShowcase (g := fun d y ↦ -d * y)
    (fun _ ↦ contDiff_const.mul contDiff_id) (Or.inl rfl)
    (fun θ x ↦ by simp [selfActivationLoopVectorField_apply]; ring) H icObs hθ₁ id M
    (by linarith) (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx) 1 one_ne_zero
    (fun δ ↦ θ₁.2 + δ) (fun _ _ _ ↦ by dsimp; ring)

/-- Global non-identifiability of `f` in `selfActivationLoopVectorField`. -/
theorem isGloballyNonIdentifiable_selfActivationLoop (H : ℝ → Y) (icObs : ℝ → Z)
    {θ₁ : (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible ℝ) selfActivationLoopVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_selfActivationLoop H icObs Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field `v ↦ g₀ - f(v)` for a falling object with unknown gravity `g₀` and drag `f`. -/
def fallingObjectVectorField (θ : (ℝ → ℝ) × ℝ) (v : ℝ) : ℝ := θ.2 - θ.1 v
@[simp] theorem fallingObjectVectorField_apply (θ : (ℝ → ℝ) × ℝ) (v : ℝ) :
    fallingObjectVectorField θ v = θ.2 - θ.1 v := by rfl

/-- Full-domain structural non-identifiability of drag `f` in `fallingObjectVectorField`. -/
theorem isStructurallyNonIdentifiable_fallingObject (H : ℝ → Y) (icObs : ℝ → Z)
    {θ₁ : (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsStructurallyNonIdentifiable (scalarShowcaseAdmissible ℝ) fallingObjectVectorField
      H icObs Prod.fst θ₁ := by
  rw [isStructurallyNonIdentifiable_def]
  exact isStructurallyNonIdentifiableOn_scalarShowcase (g := fun g₀ _ ↦ g₀)
    (fun _ ↦ contDiff_const) (Or.inr rfl)
    (fun θ v ↦ by simp [fallingObjectVectorField_apply]; ring) H icObs hθ₁ (fun _ ↦ -1) 1
    zero_le_one (fun _ _ ↦ by norm_num) 0 (by norm_num) (fun δ ↦ θ₁.2 + δ) (fun _ _ _ ↦ by ring)

/-- Structural non-identifiability of drag `f` on any `S` in `fallingObjectVectorField`. -/
theorem isStructurallyNonIdentifiableOn_fallingObject (H : ℝ → Y) (icObs : ℝ → Z) (S : Set ℝ)
    {θ₁ : (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible ℝ) fallingObjectVectorField
      H icObs Prod.fst S θ₁ := by
  have huniv := isStructurallyNonIdentifiable_fallingObject H icObs hθ₁
  rw [isStructurallyNonIdentifiable_def] at huniv
  exact isStructurallyNonIdentifiableOn_mono_set (subset_univ S) huniv

/-- Global non-identifiability of drag `f` in `fallingObjectVectorField`. -/
theorem isGloballyNonIdentifiable_fallingObject (H : ℝ → Y) (icObs : ℝ → Z)
    {θ₁ : (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible ℝ) fallingObjectVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_fallingObject H icObs univ hθ₁).isGloballyNonIdentifiable

/-- Vector field `N ↦ r * N - f(N)` for population growth with unknown density mortality `f`. -/
def populationMortalityVectorField (θ : (ℝ → ℝ) × ℝ) (N : ℝ) : ℝ := θ.2 * N - θ.1 N
@[simp] theorem populationMortalityVectorField_apply (θ : (ℝ → ℝ) × ℝ) (N : ℝ) :
    populationMortalityVectorField θ N = θ.2 * N - θ.1 N := by rfl

/-- Structural non-identifiability of `f` on any bounded `S` in `populationMortalityVectorField`. -/
theorem isStructurallyNonIdentifiableOn_populationMortality (H : ℝ → Y) (icObs : ℝ → Z)
    {S : Set ℝ} (hS : Bornology.IsBounded S) {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible ℝ) populationMortalityVectorField
      H icObs Prod.fst S θ₁ := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_scalarShowcase (g := fun r N ↦ r * N)
    (fun _ ↦ contDiff_const.mul contDiff_id) (Or.inr rfl)
    (fun θ N ↦ by simp [populationMortalityVectorField_apply]; ring) H icObs hθ₁ (fun N ↦ -N) M
    (by linarith) (fun N hN ↦ by simpa [Real.norm_eq_abs] using hM N hN) 1 (by norm_num)
    (fun δ ↦ θ₁.2 + δ) (fun _ _ _ ↦ by ring)

/-- Global non-identifiability of `f` in `populationMortalityVectorField`. -/
theorem isGloballyNonIdentifiable_populationMortality (H : ℝ → Y) (icObs : ℝ → Z)
    {θ₁ : (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible ℝ) populationMortalityVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_populationMortality H icObs Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field `V ↦ f(V) - k * V` for tumour growth under linear treatment clearance. -/
def tumourTreatmentVectorField (θ : (ℝ → ℝ) × ℝ) (V : ℝ) : ℝ := selfActivationLoopVectorField θ V
@[simp] theorem tumourTreatmentVectorField_apply (θ : (ℝ → ℝ) × ℝ) (V : ℝ) :
    tumourTreatmentVectorField θ V = θ.1 V - θ.2 * V := selfActivationLoopVectorField_apply θ V

/-- Structural non-identifiability of `f` on any bounded `S` in `tumourTreatmentVectorField`. -/
theorem isStructurallyNonIdentifiableOn_tumourTreatment (H : ℝ → Y) (icObs : ℝ → Z)
    {S : Set ℝ} (hS : Bornology.IsBounded S) {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible ℝ) tumourTreatmentVectorField
      H icObs Prod.fst S θ₁ :=
  isStructurallyNonIdentifiableOn_selfActivationLoop H icObs hS hθ₁

/-- Global non-identifiability of `f` in `tumourTreatmentVectorField`. -/
theorem isGloballyNonIdentifiable_tumourTreatment (H : ℝ → Y) (icObs : ℝ → Z)
    {θ₁ : (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible ℝ) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible ℝ) tumourTreatmentVectorField
      H icObs Prod.fst θ₁ :=
  isGloballyNonIdentifiable_selfActivationLoop H icObs hθ₁

/-- Vector field `T ↦ f(T) - h * (T - T_env)` for Newton cooling with unknown radiation `f`. -/
def newtonCoolingVectorField (θ : (ℝ → ℝ) × ℝ × ℝ) (T : ℝ) : ℝ :=
  scalarUDEVectorField (fun p y ↦ -p.1 * (y - p.2)) θ T
@[simp] theorem newtonCoolingVectorField_apply (θ : (ℝ → ℝ) × ℝ × ℝ) (T : ℝ) :
    newtonCoolingVectorField θ T = θ.1 T - θ.2.1 * (T - θ.2.2) := by
  simp [newtonCoolingVectorField]; ring

/-- Structural non-identifiability of `f` on any bounded `S` in `newtonCoolingVectorField`. -/
theorem isStructurallyNonIdentifiableOn_newtonCooling (H : ℝ → Y) (icObs : ℝ → Z)
    {S : Set ℝ} (hS : Bornology.IsBounded S) {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible (ℝ × ℝ)) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible (ℝ × ℝ)) newtonCoolingVectorField
      H icObs Prod.fst S θ₁ := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_scalarShowcase
    (g := fun (p : ℝ × ℝ) y ↦ -p.1 * (y - p.2))
    (fun _ ↦ contDiff_const.mul (contDiff_id.sub contDiff_const)) (Or.inl rfl)
    (fun θ T ↦ by simp [newtonCoolingVectorField_apply]; ring) H icObs hθ₁
    (fun T ↦ T - θ₁.2.2) (M + |θ₁.2.2|) (by positivity)
    (fun T hT ↦ by
      have hT_abs : |T| ≤ M := by simpa [Real.norm_eq_abs] using hM T hT
      linarith [abs_sub T θ₁.2.2])
    (θ₁.2.2 + 1) (by norm_num) (fun δ ↦ (θ₁.2.1 + δ, θ₁.2.2)) (fun _ _ _ ↦ by ring)

/-- Global non-identifiability of `f` in `newtonCoolingVectorField`. -/
theorem isGloballyNonIdentifiable_newtonCooling (H : ℝ → Y) (icObs : ℝ → Z)
    {θ₁ : (ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible (ℝ × ℝ)) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible (ℝ × ℝ)) newtonCoolingVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_newtonCooling H icObs Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

end ScalarUDE

/-! ### Partially Augmented Multivariate ODE Systems and Repeated-Function Counter-Proof -/

section PartialUDE

section PartialUDEDefs

variable {n : ℕ} {U V A B Y Z : Type*} {P_rest : Fin n → Type*}
  (uProj : (Fin (n + 1) → ℝ) → U) (vOfU : U → V) (r : A → V → ℝ)
  (s : B → (Fin (n + 1) → ℝ) → ℝ) (gRest : (i : Fin n) → P_rest i → (Fin (n + 1) → ℝ) → ℝ)

/-- Vector field of a partially augmented `(n + 1)`-variable ODE with `f` isolated in eq `0`. -/
def partialUDEVectorField (θ : (U → ℝ) × A × B × (∀ i : Fin n, P_rest i))
    (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (θ.1 (uProj x) + r θ.2.1 (vOfU (uProj x)) + s θ.2.2.1 x)
    (fun i ↦ gRest i (θ.2.2.2 i) x)
theorem partialUDEVectorField_def : partialUDEVectorField uProj vOfU r s gRest = fun θ x ↦
    Fin.cases (θ.1 (uProj x) + r θ.2.1 (vOfU (uProj x)) + s θ.2.2.1 x)
      (fun i ↦ gRest i (θ.2.2.2 i) x) := by rfl
@[simp] theorem partialUDEVectorField_zero (θ : (U → ℝ) × A × B × (∀ i : Fin n, P_rest i))
    (x : Fin (n + 1) → ℝ) : partialUDEVectorField uProj vOfU r s gRest θ x 0 =
      θ.1 (uProj x) + r θ.2.1 (vOfU (uProj x)) + s θ.2.2.1 x := by rfl
@[simp] theorem partialUDEVectorField_succ (θ : (U → ℝ) × A × B × (∀ i : Fin n, P_rest i))
    (x : Fin (n + 1) → ℝ) (i : Fin n) :
    partialUDEVectorField uProj vOfU r s gRest θ x i.succ = gRest i (θ.2.2.2 i) x := by rfl

/-- Compensated function `f₂(u) = f₁(u) + r(a₁, v(u)) - r(a₂, v(u))` for partial UDEs. -/
def partialUDECompensated (f₁ : U → ℝ) (a₁ a₂ : A) (u : U) : ℝ :=
  f₁ u + r a₁ (vOfU u) - r a₂ (vOfU u)
theorem partialUDECompensated_def (f₁ : U → ℝ) (a₁ a₂ : A) :
    partialUDECompensated vOfU r f₁ a₁ a₂ = fun u ↦ f₁ u + r a₁ (vOfU u) - r a₂ (vOfU u) := by rfl
@[simp] theorem partialUDECompensated_apply (f₁ : U → ℝ) (a₁ a₂ : A) (u : U) :
    partialUDECompensated vOfU r f₁ a₁ a₂ u = f₁ u + r a₁ (vOfU u) - r a₂ (vOfU u) := by rfl
@[simp] theorem partialUDEVectorField_compensated (f₁ : U → ℝ) (a₁ a₂ : A) (b : B)
    (pRest : ∀ i : Fin n, P_rest i) (x : Fin (n + 1) → ℝ) :
    partialUDEVectorField uProj vOfU r s gRest
      (partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, pRest) x =
      partialUDEVectorField uProj vOfU r s gRest (f₁, a₁, b, pRest) x := by
  ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j; simp

/-- Replacing `(f₁, a₁)` by `(partialUDECompensated vOfU r f₁ a₁ a₂, a₂)` preserves outputs. -/
theorem sameObservedOutputs_partialUDE (H : (Fin (n + 1) → ℝ) → Y)
    (icObs : (Fin (n + 1) → ℝ) → Z) (f₁ : U → ℝ) (a₁ a₂ : A) (b : B)
    (pRest : ∀ i : Fin n, P_rest i) :
    SameObservedOutputs (partialUDEVectorField uProj vOfU r s gRest) H icObs
      (f₁, a₁, b, pRest) (partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, pRest) :=
  sameObservedOutputs_of_vectorField_eq H icObs fun x ↦
    (partialUDEVectorField_compensated uProj vOfU r s gRest f₁ a₁ a₂ b pRest x).symm

end PartialUDEDefs

section PartialUDETheory

variable {n : ℕ} {U V A B Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {P_rest : Fin n → Type*}
  (vOfU : U → V) (r : A → V → ℝ) (s : B → (Fin (n + 1) → ℝ) → ℝ)
  (gRest : (i : Fin n) → P_rest i → (Fin (n + 1) → ℝ) → ℝ)

/-- Admissible `C¹` configuration space for a partially augmented multivariate system. -/
def partialUDEAdmissible : Set ((U → ℝ) × A × B × (∀ i : Fin n, P_rest i)) :=
  {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (fun u ↦ r θ.2.1 (vOfU u)) ∧
    ContDiff ℝ 1 (s θ.2.2.1) ∧ ∀ i : Fin n, ContDiff ℝ 1 (gRest i (θ.2.2.2 i))}
theorem partialUDEAdmissible_def : partialUDEAdmissible vOfU r s gRest =
    {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (fun u ↦ r θ.2.1 (vOfU u)) ∧
      ContDiff ℝ 1 (s θ.2.2.1) ∧ ∀ i : Fin n, ContDiff ℝ 1 (gRest i (θ.2.2.2 i))} := by rfl
@[simp] theorem mem_partialUDEAdmissible_iff
    {θ : (U → ℝ) × A × B × (∀ i : Fin n, P_rest i)} :
    θ ∈ partialUDEAdmissible vOfU r s gRest ↔
      ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (fun u ↦ r θ.2.1 (vOfU u)) ∧
      ContDiff ℝ 1 (s θ.2.2.1) ∧ ∀ i : Fin n, ContDiff ℝ 1 (gRest i (θ.2.2.2 i)) := by rfl
theorem partialUDECompensated_mem_admissible
    {f₁ : U → ℝ} {a₁ a₂ : A} {b : B} {pRest : ∀ i : Fin n, P_rest i}
    (h₁ : (f₁, a₁, b, pRest) ∈ partialUDEAdmissible vOfU r s gRest)
    (ha₂ : ContDiff ℝ 1 (fun u ↦ r a₂ (vOfU u))) :
    (partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, pRest) ∈
      partialUDEAdmissible vOfU r s gRest := by
  rw [mem_partialUDEAdmissible_iff] at h₁ ⊢
  exact ⟨(h₁.1.add h₁.2.1).sub ha₂, ha₂, h₁.2.2.1, h₁.2.2.2⟩

/-- Global functional non-identifiability for partially augmented multivariate systems. -/
theorem isGloballyNonIdentifiable_partialUDE (uProj : (Fin (n + 1) → ℝ) → U)
    (H : (Fin (n + 1) → ℝ) → Y) (icObs : (Fin (n + 1) → ℝ) → Z)
    {f₁ : U → ℝ} {a₁ : A} {b : B} {pRest : ∀ i : Fin n, P_rest i}
    (h₁ : (f₁, a₁, b, pRest) ∈ partialUDEAdmissible vOfU r s gRest)
    (ha₂ : ∃ a₂ : A, ContDiff ℝ 1 (fun u ↦ r a₂ (vOfU u)) ∧
      (fun u ↦ r a₂ (vOfU u)) ≠ (fun u ↦ r a₁ (vOfU u))) :
    IsGloballyNonIdentifiable (partialUDEAdmissible vOfU r s gRest)
      (partialUDEVectorField uProj vOfU r s gRest) H icObs Prod.fst (f₁, a₁, b, pRest) := by
  obtain ⟨a₂, hra₂, hne⟩ := ha₂; rw [isGloballyNonIdentifiable_iff]
  refine ⟨h₁, (partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, pRest),
    partialUDECompensated_mem_admissible vOfU r s gRest h₁ hra₂,
    sameObservedOutputs_partialUDE uProj vOfU r s gRest H icObs f₁ a₁ a₂ b pRest,
    fun heq ↦ hne (funext fun u ↦ by
      have hu := congrFun heq u; simp only [partialUDECompensated_apply] at hu; linarith)⟩

/-- Structural non-identifiability on `S : Set U` for partially augmented systems. -/
theorem isStructurallyNonIdentifiableOn_partialUDE (uProj : (Fin (n + 1) → ℝ) → U)
    (H : (Fin (n + 1) → ℝ) → Y) (icObs : (Fin (n + 1) → ℝ) → Z)
    {S : Set U} {f₁ : U → ℝ} {a₁ : A} {b : B} {pRest : ∀ i : Fin n, P_rest i}
    (h₁ : (f₁, a₁, b, pRest) ∈ partialUDEAdmissible vOfU r s gRest)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ a₂ : A, ContDiff ℝ 1 (fun u ↦ r a₂ (vOfU u)) ∧
      (fun u ↦ r a₂ (vOfU u)) ≠ (fun u ↦ r a₁ (vOfU u)) ∧
      ∀ u ∈ S, |r a₁ (vOfU u) - r a₂ (vOfU u)| ≤ ε / 2) :
    IsStructurallyNonIdentifiableOn (partialUDEAdmissible vOfU r s gRest)
      (partialUDEVectorField uProj vOfU r s gRest) H icObs Prod.fst S (f₁, a₁, b, pRest) := by
  refine isStructurallyNonIdentifiableOn_of_family h₁ fun ε hε ↦ ?_
  obtain ⟨a₂, hra₂, hne, hbd⟩ := happrox ε hε
  refine ⟨(partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, pRest),
    partialUDECompensated_mem_admissible vOfU r s gRest h₁ hra₂,
    fun x ↦ (partialUDEVectorField_compensated uProj vOfU r s gRest f₁ a₁ a₂ b pRest x).symm,
    fun heq ↦ hne (funext fun u ↦ by
      have hu := congrFun heq u; simp only [partialUDECompensated_apply] at hu; linarith),
    fun u hu ↦ ?_⟩
  rw [show f₁ u - partialUDECompensated vOfU r f₁ a₁ a₂ u = -(r a₁ (vOfU u) - r a₂ (vOfU u)) by
    simp only [partialUDECompensated_apply]; ring, abs_neg]
  exact hbd u hu

end PartialUDETheory

section PartialUDEExamples

variable {Y Z : Type*}

private lemma isStructurallyNonIdentifiableOn_partialShowcase {P U V A : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {Θ : Set P} {F : P → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {comp : P → (U → ℝ)} {S : Set U} {θ₁ : P} (hθ₁ : θ₁ ∈ Θ) (hf₁ : ContDiff ℝ 1 (comp θ₁))
    (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (hL : ∀ x, L (L x) = x) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (uProj : (Fin 2 → ℝ) → U) (vOfU : U → V) (r : A → V → ℝ)
    (hr_sm : ∀ a : A, ContDiff ℝ 1 (fun u ↦ r a (vOfU u))) (s₀ : (Fin 2 → ℝ) → ℝ)
    (hs_sm : ContDiff ℝ 1 s₀) (g₁ : (Fin 2 → ℝ) → ℝ) (hg₁_sm : ContDiff ℝ 1 g₁) (a₁ : A)
    (mkΘ : (U → ℝ) → A → P) (hmk_mem : ∀ f : U → ℝ, ContDiff ℝ 1 f → ∀ a : A, mkΘ f a ∈ Θ)
    (hmk_comp : ∀ f a, comp (mkΘ f a) = f) (hmk_init : mkΘ (comp θ₁) a₁ = θ₁)
    (hconj : ∀ f a x, L (partialUDEVectorField (P_rest := fun _ : Fin 1 ↦ Unit) uProj vOfU r
      (fun _ : Unit ↦ s₀) (fun _ _ ↦ g₁) (fun u ↦ sgn * f u, a, (), fun _ ↦ ()) x) =
      F (mkΘ f a) (L x))
    (H : (Fin 2 → ℝ) → Y) (icObs : (Fin 2 → ℝ) → Z) (φ : U → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hφ_bd : ∀ u ∈ S, |φ u| ≤ B) (u₀ : U) (hu₀ : φ u₀ ≠ 0) (aPert : ℝ → A)
    (ha_diff : ∀ δ > 0, ∀ u, r a₁ (vOfU u) - r (aPert δ) (vOfU u) = δ * φ u) :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ := by
  let Θ' := partialUDEAdmissible (P_rest := fun _ : Fin 1 ↦ Unit) vOfU r
    (fun _ : Unit ↦ s₀) (fun _ _ ↦ g₁)
  have hθ₁' : (fun u ↦ sgn * comp θ₁ u, a₁, (), fun _ ↦ ()) ∈ Θ' :=
    ⟨contDiff_const.mul hf₁, hr_sm a₁, hs_sm, fun _ ↦ hg₁_sm⟩
  refine isStructurallyNonIdentifiableOn_of_involutive_reduction hθ₁ L hL
    (isStructurallyNonIdentifiableOn_partialUDE vOfU r (fun _ : Unit ↦ s₀) (fun _ _ ↦ g₁) uProj
      (H ∘ L) (icObs ∘ L) hθ₁' fun ε hε ↦ ?_)
    (fun θ' ↦ mkΘ (fun u ↦ sgn * θ'.1 u) θ'.2.1)
    (fun θ' hθ' ↦ hmk_mem _ (contDiff_const.mul hθ'.1) θ'.2.1)
    (fun x ↦ by
      have hx := hconj (comp θ₁) a₁ (L x); rw [hmk_init, hL x] at hx
      simpa [hL] using congrArg L hx.symm)
    (fun θ' _ x ↦ by simpa [sgn_mul_cancel hsgn] using hconj (fun u ↦ sgn * θ'.1 u) θ'.2.1 x)
    (fun θ' _ _ _ ↦ by rw [hmk_comp]; exact abs_sub_sgn_mul hsgn)
    (fun θ' _ heq ↦ funext fun u ↦ by
      rw [hmk_comp] at heq; simpa [sgn_mul_cancel hsgn] using congrArg (sgn * ·) (congrFun heq u))
  obtain ⟨δ, hδ, hbd⟩ := exists_pos_perturbation_of_bound φ B hB hφ_bd hε
  refine ⟨aPert δ, hr_sm _, fun h ↦ ?_, fun u hu ↦ by rw [ha_diff δ hδ u]; exact hbd u hu⟩
  have hval := ha_diff δ hδ u₀; rw [congrFun h u₀, sub_self] at hval
  exact mul_ne_zero (ne_of_gt hδ) hu₀ hval.symm

/-- First-order vector field `(X₁, X₂) ↦ (X₂, f(X₁) + k * X₁ - c * X₂)` of a damped oscillator. -/
def dampedOscillatorVectorField (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 1 else θ.1 (x 0) + θ.2.1 * x 0 - θ.2.2 * x 1
@[simp] theorem dampedOscillatorVectorField_zero (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) :
    dampedOscillatorVectorField θ x 0 = x 1 := by rfl
@[simp] theorem dampedOscillatorVectorField_one (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) :
    dampedOscillatorVectorField θ x 1 = θ.1 (x 0) + θ.2.1 * x 0 - θ.2.2 * x 1 := by rfl

/-- Admissible `C¹` configurations `(f, k, c)` with `k > 0` and `c > 0` for the oscillator. -/
def dampedOscillatorAdmissible : Set ((ℝ → ℝ) × ℝ × ℝ) :=
  {θ | ContDiff ℝ 1 θ.1 ∧ 0 < θ.2.1 ∧ 0 < θ.2.2}
theorem dampedOscillatorAdmissible_def :
    dampedOscillatorAdmissible = {θ | ContDiff ℝ 1 θ.1 ∧ 0 < θ.2.1 ∧ 0 < θ.2.2} := by rfl
@[simp] theorem mem_dampedOscillatorAdmissible_iff {θ : (ℝ → ℝ) × ℝ × ℝ} :
    θ ∈ dampedOscillatorAdmissible ↔ ContDiff ℝ 1 θ.1 ∧ 0 < θ.2.1 ∧ 0 < θ.2.2 := by rfl

/-- Structural non-identifiability of `f` on any bounded `S` in `dampedOscillatorVectorField`. -/
theorem isStructurallyNonIdentifiableOn_dampedOscillator (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {S : Set ℝ} (hS : Bornology.IsBounded S)
    {θ₁ : (ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ dampedOscillatorAdmissible) :
    IsStructurallyNonIdentifiableOn dampedOscillatorAdmissible dampedOscillatorVectorField
      H icObs Prod.fst S θ₁ := by
  obtain ⟨hf₁, hk, hc⟩ := mem_dampedOscillatorAdmissible_iff.mp hθ₁
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_partialShowcase hθ₁ hf₁ swapFin2CLM swapFin2CLM_involutive
    (Or.inl rfl) (fun y ↦ y 1) id (fun (a : {k : ℝ // 0 < k}) u ↦ a.1 * u)
    (fun _ ↦ contDiff_const.mul contDiff_id) (fun y ↦ -θ₁.2.2 * y 0)
    (contDiff_const.mul (contDiff_coord 0)) (fun y ↦ y 0) (contDiff_coord 0) ⟨θ₁.2.1, hk⟩
    (fun f a ↦ (f, a.1, θ₁.2.2)) (fun _ hf a ↦ ⟨hf, a.2, hc⟩) (fun _ _ ↦ rfl) rfl
    (fun f a x ↦ by
      ext j; rcases eq_or_ne j 0 with rfl | hj; · rfl
      · obtain rfl := fin2_eq_one_of_ne_zero hj
        simp [partialUDEVectorField, dampedOscillatorVectorField]; ring)
    H icObs (fun u ↦ -u) M (by linarith)
    (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu) 1 (by norm_num)
    (fun δ ↦ ⟨θ₁.2.1 + |δ|, by linarith [abs_nonneg δ]⟩)
    (fun _ hδ _ ↦ by dsimp; rw [abs_of_pos hδ]; ring)

/-- Global non-identifiability of `f` in `dampedOscillatorVectorField`. -/
theorem isGloballyNonIdentifiable_dampedOscillator (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {θ₁ : (ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ dampedOscillatorAdmissible) :
    IsGloballyNonIdentifiable dampedOscillatorAdmissible dampedOscillatorVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_dampedOscillator H icObs Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field of a self-activating two-species gene-expression network with known `k₁, k₂`. -/
def geneNetworkVectorField (k₁ k₂ : ℝ) (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then θ.1 (x 0) - k₁ * x 0 + k₂ * x 1 - θ.2.1 * x 0
    else k₁ * x 0 - k₂ * x 1 - θ.2.2 * x 1
@[simp] theorem geneNetworkVectorField_zero (k₁ k₂ : ℝ) (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) :
    geneNetworkVectorField k₁ k₂ θ x 0 = θ.1 (x 0) - k₁ * x 0 + k₂ * x 1 - θ.2.1 * x 0 := by rfl
@[simp] theorem geneNetworkVectorField_one (k₁ k₂ : ℝ) (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) :
    geneNetworkVectorField k₁ k₂ θ x 1 = k₁ * x 0 - k₂ * x 1 - θ.2.2 * x 1 := by rfl

/-- Structural non-identifiability of `f` on any bounded `S` in `geneNetworkVectorField`. -/
theorem isStructurallyNonIdentifiableOn_geneNetwork (k₁ k₂ : ℝ) (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {S : Set ℝ} (hS : Bornology.IsBounded S)
    {θ₁ : (ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible (ℝ × ℝ)) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible (ℝ × ℝ))
      (geneNetworkVectorField k₁ k₂) H icObs Prod.fst S θ₁ := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_partialShowcase hθ₁
    (mem_scalarShowcaseAdmissible_iff.mp hθ₁) (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (fun _ ↦ rfl)
    (Or.inl rfl) (fun x ↦ x 0) id (fun a u ↦ -a * u) (fun _ ↦ contDiff_const.mul contDiff_id)
    (fun x ↦ -k₁ * x 0 + k₂ * x 1)
    ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1)))
    (fun x ↦ k₁ * x 0 - k₂ * x 1 - θ₁.2.2 * x 1)
    (((contDiff_const.mul (contDiff_coord 0)).sub (contDiff_const.mul (contDiff_coord 1))).sub
      (contDiff_const.mul (contDiff_coord 1)))
    θ₁.2.1 (fun f a ↦ (f, a, θ₁.2.2)) (fun _ hf _ ↦ hf) (fun _ _ ↦ rfl) rfl
    (fun _ _ _ ↦ by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [partialUDEVectorField, geneNetworkVectorField]; ring
      · obtain rfl := fin2_eq_one_of_ne_zero hj; rfl)
    H icObs id M (by linarith) (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu) 1
    one_ne_zero (fun δ ↦ θ₁.2.1 + δ) (fun _ _ _ ↦ by dsimp; ring)

/-- Global non-identifiability of `f` in `geneNetworkVectorField`. -/
theorem isGloballyNonIdentifiable_geneNetwork (k₁ k₂ : ℝ) (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible (ℝ × ℝ)) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible (ℝ × ℝ)) (geneNetworkVectorField k₁ k₂)
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_geneNetwork k₁ k₂ H icObs Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field `(S, I) ↦ (-β * S * I, β * S * I - f(I) - γ * I)` for epidemic recovery. -/
def epidemicRecoveryVectorField (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -θ.2.2 * x 0 * x 1 else θ.2.2 * x 0 * x 1 - θ.1 (x 1) - θ.2.1 * x 1
@[simp] theorem epidemicRecoveryVectorField_zero (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) :
    epidemicRecoveryVectorField θ x 0 = -θ.2.2 * x 0 * x 1 := by rfl
@[simp] theorem epidemicRecoveryVectorField_one (θ : (ℝ → ℝ) × ℝ × ℝ) (x : Fin 2 → ℝ) :
    epidemicRecoveryVectorField θ x 1 = θ.2.2 * x 0 * x 1 - θ.1 (x 1) - θ.2.1 * x 1 := by rfl

/-- Structural non-identifiability of `f` on any bounded `S` in `epidemicRecoveryVectorField`. -/
theorem isStructurallyNonIdentifiableOn_epidemicRecovery (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {S : Set ℝ} (hS : Bornology.IsBounded S)
    {θ₁ : (ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible (ℝ × ℝ)) :
    IsStructurallyNonIdentifiableOn (scalarShowcaseAdmissible (ℝ × ℝ))
      epidemicRecoveryVectorField H icObs Prod.fst S θ₁ := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_partialShowcase hθ₁
    (mem_scalarShowcaseAdmissible_iff.mp hθ₁) swapFin2CLM swapFin2CLM_involutive
    (Or.inr rfl) (fun y ↦ y 0) id (fun a u ↦ -a * u) (fun _ ↦ contDiff_const.mul contDiff_id)
    (fun y ↦ θ₁.2.2 * y 1 * y 0)
    ((contDiff_const.mul (contDiff_coord 1)).mul (contDiff_coord 0))
    (fun y ↦ -θ₁.2.2 * y 1 * y 0)
    ((contDiff_const.mul (contDiff_coord 1)).mul (contDiff_coord 0))
    θ₁.2.1 (fun f a ↦ (f, a, θ₁.2.2)) (fun _ hf _ ↦ hf) (fun _ _ ↦ rfl) rfl
    (fun _ _ x ↦ by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · rw [swapFin2CLM_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, partialUDEVectorField_succ]
        simp [epidemicRecoveryVectorField]
      · obtain rfl := fin2_eq_one_of_ne_zero hj
        simp [partialUDEVectorField, epidemicRecoveryVectorField]; ring)
    H icObs id M (by linarith) (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu) 1
    one_ne_zero (fun δ ↦ θ₁.2.1 + δ) (fun _ _ _ ↦ by dsimp; ring)

/-- Global non-identifiability of `f` in `epidemicRecoveryVectorField`. -/
theorem isGloballyNonIdentifiable_epidemicRecovery (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ scalarShowcaseAdmissible (ℝ × ℝ)) :
    IsGloballyNonIdentifiable (scalarShowcaseAdmissible (ℝ × ℝ)) epidemicRecoveryVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_epidemicRecovery H icObs Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field `(G, V) ↦ (f(G, V) + a - m * G, r * V * (1 - V / K))` for grazer-vegetation. -/
noncomputable def grazerVegetationVectorField
    (θ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then θ.1 x + θ.2.1.1 - θ.2.1.2 * x 0 else θ.2.2.1 * x 1 * (1 - x 1 / θ.2.2.2)
@[simp] theorem grazerVegetationVectorField_zero
    (θ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : Fin 2 → ℝ) :
    grazerVegetationVectorField θ x 0 = θ.1 x + θ.2.1.1 - θ.2.1.2 * x 0 := by rfl
@[simp] theorem grazerVegetationVectorField_one
    (θ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : Fin 2 → ℝ) :
    grazerVegetationVectorField θ x 1 = θ.2.2.1 * x 1 * (1 - x 1 / θ.2.2.2) := by rfl

/-- Admissible `C¹` configurations `(f, (a, m), (r, K))` with `K ≠ 0` for grazer-vegetation. -/
def grazerVegetationAdmissible : Set (((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  {θ | ContDiff ℝ 1 θ.1 ∧ θ.2.2.2 ≠ 0}
theorem grazerVegetationAdmissible_def :
    grazerVegetationAdmissible = {θ | ContDiff ℝ 1 θ.1 ∧ θ.2.2.2 ≠ 0} := by rfl
@[simp] theorem mem_grazerVegetationAdmissible_iff
    {θ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)} :
    θ ∈ grazerVegetationAdmissible ↔ ContDiff ℝ 1 θ.1 ∧ θ.2.2.2 ≠ 0 := by rfl

/-- Full-domain structural non-identifiability of `f` in `grazerVegetationVectorField`. -/
theorem isStructurallyNonIdentifiable_grazerVegetation (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {θ₁ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
    (hθ₁ : θ₁ ∈ grazerVegetationAdmissible) :
    IsStructurallyNonIdentifiable grazerVegetationAdmissible grazerVegetationVectorField
      H icObs Prod.fst θ₁ := by
  obtain ⟨hf₁, hK⟩ := mem_grazerVegetationAdmissible_iff.mp hθ₁
  rw [isStructurallyNonIdentifiable_def]
  exact isStructurallyNonIdentifiableOn_partialShowcase hθ₁ hf₁
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (fun _ ↦ rfl) (Or.inl rfl) id (fun x ↦ x 0)
    (fun (am : ℝ × ℝ) g ↦ am.1 - am.2 * g)
    (fun _ ↦ contDiff_const.sub (contDiff_const.mul (contDiff_coord 0))) (fun _ ↦ 0)
    contDiff_const (fun x ↦ θ₁.2.2.1 * x 1 * (1 - x 1 / θ₁.2.2.2))
    ((contDiff_const.mul (contDiff_coord 1)).mul
      (contDiff_const.sub ((contDiff_coord 1).div_const _)))
    θ₁.2.1 (fun f am ↦ (f, am, θ₁.2.2)) (fun _ hf _ ↦ ⟨hf, hK⟩) (fun _ _ ↦ rfl) rfl
    (fun _ _ _ ↦ by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [partialUDEVectorField, grazerVegetationVectorField]; ring
      · obtain rfl := fin2_eq_one_of_ne_zero hj; rfl)
    H icObs (fun _ ↦ -1) 1 zero_le_one (fun _ _ ↦ by norm_num) 0 (by norm_num)
    (fun δ ↦ (θ₁.2.1.1 + δ, θ₁.2.1.2)) (fun _ _ _ ↦ by ring)

/-- Structural non-identifiability of `f` on any `S` in `grazerVegetationVectorField`. -/
theorem isStructurallyNonIdentifiableOn_grazerVegetation (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (S : Set (Fin 2 → ℝ))
    {θ₁ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)} (hθ₁ : θ₁ ∈ grazerVegetationAdmissible) :
    IsStructurallyNonIdentifiableOn grazerVegetationAdmissible grazerVegetationVectorField
      H icObs Prod.fst S θ₁ := by
  have huniv := isStructurallyNonIdentifiable_grazerVegetation H icObs hθ₁
  rw [isStructurallyNonIdentifiable_def] at huniv
  exact isStructurallyNonIdentifiableOn_mono_set (subset_univ S) huniv

/-- Global non-identifiability of `f` in `grazerVegetationVectorField`. -/
theorem isGloballyNonIdentifiable_grazerVegetation (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) {θ₁ : ((Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
    (hθ₁ : θ₁ ∈ grazerVegetationAdmissible) :
    IsGloballyNonIdentifiable grazerVegetationAdmissible grazerVegetationVectorField
      H icObs Prod.fst θ₁ :=
  (isStructurallyNonIdentifiableOn_grazerVegetation H icObs univ hθ₁).isGloballyNonIdentifiable

end PartialUDEExamples

section RepeatedUDE

section RepeatedUDEDefs

variable {n : ℕ} {U V A B P₂ : Type*} {P_rest : Fin n → Type*}
  (uProj : (Fin (n + 2) → ℝ) → U) (vOfU : U → V) (r : A → V → ℝ)
  (s : B → (Fin (n + 2) → ℝ) → ℝ) (g₂ : P₂ → (Fin (n + 2) → ℝ) → ℝ)
  (gRest : (i : Fin n) → P_rest i → (Fin (n + 2) → ℝ) → ℝ)

/-- Vector field on `Fin (n + 2) → ℝ` with `f(uProj X)` repeated in equations `0` and `1`. -/
def repeatedUDEVectorField (θ : (U → ℝ) × A × B × P₂ × (∀ i : Fin n, P_rest i))
    (x : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases (θ.1 (uProj x) + r θ.2.1 (vOfU (uProj x)) + s θ.2.2.1 x)
    (Fin.cases (θ.1 (uProj x) + g₂ θ.2.2.2.1 x) (fun i ↦ gRest i (θ.2.2.2.2 i) x))
theorem repeatedUDEVectorField_def : repeatedUDEVectorField uProj vOfU r s g₂ gRest = fun θ x ↦
    Fin.cases (θ.1 (uProj x) + r θ.2.1 (vOfU (uProj x)) + s θ.2.2.1 x)
      (Fin.cases (θ.1 (uProj x) + g₂ θ.2.2.2.1 x) (fun i ↦ gRest i (θ.2.2.2.2 i) x)) := by rfl
@[simp] theorem repeatedUDEVectorField_zero
    (θ : (U → ℝ) × A × B × P₂ × (∀ i : Fin n, P_rest i)) (x : Fin (n + 2) → ℝ) :
    repeatedUDEVectorField uProj vOfU r s g₂ gRest θ x 0 =
      θ.1 (uProj x) + r θ.2.1 (vOfU (uProj x)) + s θ.2.2.1 x := by rfl
@[simp] theorem repeatedUDEVectorField_one
    (θ : (U → ℝ) × A × B × P₂ × (∀ i : Fin n, P_rest i)) (x : Fin (n + 2) → ℝ) :
    repeatedUDEVectorField uProj vOfU r s g₂ gRest θ x 1 =
      θ.1 (uProj x) + g₂ θ.2.2.2.1 x := by rfl
@[simp] theorem repeatedUDEVectorField_succ_succ
    (θ : (U → ℝ) × A × B × P₂ × (∀ i : Fin n, P_rest i)) (x : Fin (n + 2) → ℝ) (i : Fin n) :
    repeatedUDEVectorField uProj vOfU r s g₂ gRest θ x i.succ.succ =
      gRest i (θ.2.2.2.2 i) x := by rfl

/-- Single-equation compensation still leaves equation `0` unchanged everywhere. -/
theorem repeatedUDEVectorField_compensated_zero (f₁ : U → ℝ) (a₁ a₂ : A) (b : B) (p₂ : P₂)
    (pRest : ∀ i : Fin n, P_rest i) (x : Fin (n + 2) → ℝ) :
    repeatedUDEVectorField uProj vOfU r s g₂ gRest
      (partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, p₂, pRest) x 0 =
      repeatedUDEVectorField uProj vOfU r s g₂ gRest (f₁, a₁, b, p₂, pRest) x 0 := by simp

/-- Single-equation compensation with fixed `p₂` preserves equation `1` at `x` iff
`r a₁ (vOfU (uProj x)) = r a₂ (vOfU (uProj x))`. -/
theorem repeatedUDEVectorField_compensated_one_eq_iff (f₁ : U → ℝ) (a₁ a₂ : A) (b : B) (p₂ : P₂)
    (pRest : ∀ i : Fin n, P_rest i) (x : Fin (n + 2) → ℝ) :
    repeatedUDEVectorField uProj vOfU r s g₂ gRest
      (partialUDECompensated vOfU r f₁ a₁ a₂, a₂, b, p₂, pRest) x 1 =
      repeatedUDEVectorField uProj vOfU r s g₂ gRest (f₁, a₁, b, p₂, pRest) x 1 ↔
      r a₁ (vOfU (uProj x)) = r a₂ (vOfU (uProj x)) := by
  simp only [repeatedUDEVectorField_one, partialUDECompensated_apply]
  constructor <;> intro h <;> linarith

end RepeatedUDEDefs

section RepeatedUDEIdent

variable {n : ℕ} {U V A B P₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {P_rest : Fin n → Type*}

/-- Admissible `C¹` configurations for the repeated-function system. -/
def repeatedUDEAdmissible (vOfU : U → V) (r : A → V → ℝ) (s : B → (Fin (n + 2) → ℝ) → ℝ)
    (g₂ : P₂ → (Fin (n + 2) → ℝ) → ℝ) (gRest : (i : Fin n) → P_rest i → (Fin (n + 2) → ℝ) → ℝ) :
    Set ((U → ℝ) × A × B × P₂ × (∀ i : Fin n, P_rest i)) :=
  {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (fun u ↦ r θ.2.1 (vOfU u)) ∧
    ContDiff ℝ 1 (s θ.2.2.1) ∧ ContDiff ℝ 1 (g₂ θ.2.2.2.1) ∧
    ∀ i : Fin n, ContDiff ℝ 1 (gRest i (θ.2.2.2.2 i))}
theorem repeatedUDEAdmissible_def (vOfU : U → V) (r : A → V → ℝ) (s : B → (Fin (n + 2) → ℝ) → ℝ)
    (g₂ : P₂ → (Fin (n + 2) → ℝ) → ℝ) (gRest : (i : Fin n) → P_rest i → (Fin (n + 2) → ℝ) → ℝ) :
    repeatedUDEAdmissible vOfU r s g₂ gRest =
      {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (fun u ↦ r θ.2.1 (vOfU u)) ∧
        ContDiff ℝ 1 (s θ.2.2.1) ∧ ContDiff ℝ 1 (g₂ θ.2.2.2.1) ∧
        ∀ i : Fin n, ContDiff ℝ 1 (gRest i (θ.2.2.2.2 i))} := by rfl
@[simp] theorem mem_repeatedUDEAdmissible_iff {vOfU : U → V} {r : A → V → ℝ}
    {s : B → (Fin (n + 2) → ℝ) → ℝ} {g₂ : P₂ → (Fin (n + 2) → ℝ) → ℝ}
    {gRest : (i : Fin n) → P_rest i → (Fin (n + 2) → ℝ) → ℝ}
    {θ : (U → ℝ) × A × B × P₂ × (∀ i : Fin n, P_rest i)} :
    θ ∈ repeatedUDEAdmissible vOfU r s g₂ gRest ↔
      ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 (fun u ↦ r θ.2.1 (vOfU u)) ∧
      ContDiff ℝ 1 (s θ.2.2.1) ∧ ContDiff ℝ 1 (g₂ θ.2.2.2.1) ∧
      ∀ i : Fin n, ContDiff ℝ 1 (gRest i (θ.2.2.2.2 i)) := by rfl

/-- When `g₂` has no unknown parameters (`P₂ = Unit`) and `uProj` is `C¹` and surjective, equation
`1` restores global structural identifiability of `f` from full-state observations. -/
theorem isGloballyIdentifiable_repeatedUDE_of_known_g₂ {uProj : (Fin (n + 2) → ℝ) → U}
    (hu_smooth : ContDiff ℝ 1 uProj) (hu_surj : Function.Surjective uProj)
    (vOfU : U → V) (r : A → V → ℝ) (s : B → (Fin (n + 2) → ℝ) → ℝ)
    (g₂ : Unit → (Fin (n + 2) → ℝ) → ℝ) (gRest : (i : Fin n) → P_rest i → (Fin (n + 2) → ℝ) → ℝ)
    {θ₁ : (U → ℝ) × A × B × Unit × (∀ i : Fin n, P_rest i)}
    (hθ₁ : θ₁ ∈ repeatedUDEAdmissible vOfU r s g₂ gRest) :
    IsGloballyIdentifiable (repeatedUDEAdmissible vOfU r s g₂ gRest)
      (repeatedUDEVectorField uProj vOfU r s g₂ gRest) id id Prod.fst θ₁ := by
  rw [isGloballyIdentifiable_iff]; refine ⟨hθ₁, fun θ₂ _ hsame ↦ ?_⟩
  rw [mem_repeatedUDEAdmissible_iff] at hθ₁
  have hv₁ : ContDiff ℝ 1 (repeatedUDEVectorField uProj vOfU r s g₂ gRest θ₁) :=
    contDiff_pi' (Fin.cases (((hθ₁.1.comp hu_smooth).add (hθ₁.2.1.comp hu_smooth)).add hθ₁.2.2.1)
      (Fin.cases ((hθ₁.1.comp hu_smooth).add hθ₁.2.2.2.1) hθ₁.2.2.2.2))
  ext u; obtain ⟨x₀, rfl⟩ := hu_surj u
  obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, -, hout⟩ := hsame.exists_trajectory_from hv₁ x₀
  have hγ₂0 : γ₂ 0 = x₀ := (hout 0 hγ₁.zero_mem).trans hγ₁0
  have hd_eq : deriv (fun t ↦ γ₂ t 1) 0 = deriv (fun t ↦ γ₁ t 1) 0 :=
    (eq_jet2_of_eqOn_open_zero hγ₁.isOpen hγ₁.zero_mem fun t ht ↦ congrFun (hout t ht) 1).2.1
  have hd₁ : deriv (fun t ↦ γ₁ t 1) 0 = θ₁.1 (uProj x₀) + g₂ () x₀ := by
    rw [(hγ₁.hasDerivAt_coord 1 hγ₁.zero_mem).deriv, hγ₁0, repeatedUDEVectorField_one]
  have hd₂ : deriv (fun t ↦ γ₂ t 1) 0 = θ₂.1 (uProj x₀) + g₂ () x₀ := by
    rw [(hγ₂.hasDerivAt_coord 1 hγ₂.zero_mem).deriv, hγ₂0, repeatedUDEVectorField_one]
  linarith

end RepeatedUDEIdent
end RepeatedUDE
end PartialUDE

/-! ### Fully Augmented Multivariate ODE Systems -/

section CompleteUDE
section CompleteUDECore

variable {n : ℕ} {P Y Z : Type*} {P_eq : Fin n → Type*}
  (pProj : (i : Fin n) → P → P_eq i) (g : (i : Fin n) → P_eq i → (Fin n → ℝ) → ℝ)

/-- Vector field `x ↦ (i ↦ f_i(x) + g_i(pProj i p, x))` of a fully augmented `n`-variable ODE. -/
def completeUDEVectorField (θ : (Fin n → (Fin n → ℝ) → ℝ) × P) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ θ.1 i x + g i (pProj i θ.2) x
theorem completeUDEVectorField_def :
    completeUDEVectorField pProj g = fun θ x i ↦ θ.1 i x + g i (pProj i θ.2) x := by rfl
@[simp] theorem completeUDEVectorField_apply (θ : (Fin n → (Fin n → ℝ) → ℝ) × P) (x : Fin n → ℝ)
    (i : Fin n) : completeUDEVectorField pProj g θ x i = θ.1 i x + g i (pProj i θ.2) x := by rfl

/-- Admissible `C¹` configuration space for a fully augmented multivariate system. -/
def completeUDEAdmissible : Set ((Fin n → (Fin n → ℝ) → ℝ) × P) :=
  {θ | (∀ i : Fin n, ContDiff ℝ 1 (θ.1 i)) ∧ ∀ i : Fin n, ContDiff ℝ 1 (g i (pProj i θ.2))}
theorem completeUDEAdmissible_def : completeUDEAdmissible pProj g =
    {θ | (∀ i : Fin n, ContDiff ℝ 1 (θ.1 i)) ∧
      ∀ i : Fin n, ContDiff ℝ 1 (g i (pProj i θ.2))} := by rfl
@[simp] theorem mem_completeUDEAdmissible_iff {θ : (Fin n → (Fin n → ℝ) → ℝ) × P} :
    θ ∈ completeUDEAdmissible pProj g ↔
      (∀ i : Fin n, ContDiff ℝ 1 (θ.1 i)) ∧
        ∀ i : Fin n, ContDiff ℝ 1 (g i (pProj i θ.2)) := by rfl

/-- Compensated family `f_{i,2}(x) = f_{i,1}(x) + g_i(pProj i p₁, x) - g_i(pProj i p₂, x)`. -/
def completeUDECompensated (f₁ : Fin n → (Fin n → ℝ) → ℝ) (p₁ p₂ : P) (i : Fin n)
    (x : Fin n → ℝ) : ℝ := f₁ i x + g i (pProj i p₁) x - g i (pProj i p₂) x
theorem completeUDECompensated_def (f₁ : Fin n → (Fin n → ℝ) → ℝ) (p₁ p₂ : P) :
    completeUDECompensated pProj g f₁ p₁ p₂ =
      fun i x ↦ f₁ i x + g i (pProj i p₁) x - g i (pProj i p₂) x := by rfl
@[simp] theorem completeUDECompensated_apply (f₁ : Fin n → (Fin n → ℝ) → ℝ) (p₁ p₂ : P)
    (i : Fin n) (x : Fin n → ℝ) : completeUDECompensated pProj g f₁ p₁ p₂ i x =
      f₁ i x + g i (pProj i p₁) x - g i (pProj i p₂) x := by rfl
theorem completeUDECompensated_mem_admissible {f₁ : Fin n → (Fin n → ℝ) → ℝ} {p₁ p₂ : P}
    (h₁ : (f₁, p₁) ∈ completeUDEAdmissible pProj g)
    (hp₂ : ∀ i : Fin n, ContDiff ℝ 1 (g i (pProj i p₂))) :
    (completeUDECompensated pProj g f₁ p₁ p₂, p₂) ∈ completeUDEAdmissible pProj g := by
  rw [mem_completeUDEAdmissible_iff] at h₁ ⊢
  exact ⟨fun i ↦ ((h₁.1 i).add (h₁.2 i)).sub (hp₂ i), hp₂⟩
@[simp] theorem completeUDEVectorField_compensated (f₁ : Fin n → (Fin n → ℝ) → ℝ) (p₁ p₂ : P)
    (x : Fin n → ℝ) :
    completeUDEVectorField pProj g (completeUDECompensated pProj g f₁ p₁ p₂, p₂) x =
      completeUDEVectorField pProj g (f₁, p₁) x := by ext i; simp

/-- Consistent global parameter `p₂` paired with `completeUDECompensated` preserves outputs. -/
theorem sameObservedOutputs_completeUDE (H : (Fin n → ℝ) → Y) (icObs : (Fin n → ℝ) → Z)
    (f₁ : Fin n → (Fin n → ℝ) → ℝ) (p₁ p₂ : P) :
    SameObservedOutputs (completeUDEVectorField pProj g) H icObs
      (f₁, p₁) (completeUDECompensated pProj g f₁ p₁ p₂, p₂) :=
  sameObservedOutputs_of_vectorField_eq H icObs fun x ↦
    (completeUDEVectorField_compensated pProj g f₁ p₁ p₂ x).symm

/-- Global functional non-identifiability of component `i` in a fully augmented system. -/
theorem isGloballyNonIdentifiable_completeUDE (H : (Fin n → ℝ) → Y) (icObs : (Fin n → ℝ) → Z)
    (i : Fin n) {f₁ : Fin n → (Fin n → ℝ) → ℝ} {p₁ : P}
    (h₁ : (f₁, p₁) ∈ completeUDEAdmissible pProj g)
    (hp₂ : ∃ p₂ : P, (∀ j : Fin n, ContDiff ℝ 1 (g j (pProj j p₂))) ∧
      g i (pProj i p₂) ≠ g i (pProj i p₁)) :
    IsGloballyNonIdentifiable (completeUDEAdmissible pProj g) (completeUDEVectorField pProj g)
      H icObs (fun θ ↦ θ.1 i) (f₁, p₁) := by
  obtain ⟨p₂, hgp₂, hne⟩ := hp₂; rw [isGloballyNonIdentifiable_iff]
  refine ⟨h₁, (completeUDECompensated pProj g f₁ p₁ p₂, p₂),
    completeUDECompensated_mem_admissible pProj g h₁ hgp₂,
    sameObservedOutputs_completeUDE pProj g H icObs f₁ p₁ p₂,
    fun heq ↦ hne (funext fun x ↦ by
      have hx := congrFun heq x; simp only [completeUDECompensated_apply] at hx; linarith)⟩

/-- Structural non-identifiability of component `i` on `S` in a fully augmented system. -/
theorem isStructurallyNonIdentifiableOn_completeUDE (H : (Fin n → ℝ) → Y)
    (icObs : (Fin n → ℝ) → Z) (i : Fin n) {S : Set (Fin n → ℝ)}
    {f₁ : Fin n → (Fin n → ℝ) → ℝ} {p₁ : P} (h₁ : (f₁, p₁) ∈ completeUDEAdmissible pProj g)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ p₂ : P, (∀ j : Fin n, ContDiff ℝ 1 (g j (pProj j p₂))) ∧
      g i (pProj i p₂) ≠ g i (pProj i p₁) ∧
      ∀ x ∈ S, |g i (pProj i p₁) x - g i (pProj i p₂) x| ≤ ε / 2) :
    IsStructurallyNonIdentifiableOn (completeUDEAdmissible pProj g)
      (completeUDEVectorField pProj g) H icObs (fun θ ↦ θ.1 i) S (f₁, p₁) := by
  refine isStructurallyNonIdentifiableOn_of_family h₁ fun ε hε ↦ ?_
  obtain ⟨p₂, hgp₂, hne, hbd⟩ := happrox ε hε
  refine ⟨(completeUDECompensated pProj g f₁ p₁ p₂, p₂),
    completeUDECompensated_mem_admissible pProj g h₁ hgp₂,
    fun x ↦ (completeUDEVectorField_compensated pProj g f₁ p₁ p₂ x).symm,
    fun heq ↦ hne (funext fun x ↦ by
      have hx := congrFun heq x; simp only [completeUDECompensated_apply] at hx; linarith),
    fun x hx ↦ ?_⟩
  rw [show f₁ i x - completeUDECompensated pProj g f₁ p₁ p₂ i x =
    -(g i (pProj i p₁) x - g i (pProj i p₂) x) by simp only [completeUDECompensated_apply]; ring,
    abs_neg]
  exact hbd x hx

end CompleteUDECore

section CompleteUDEExamples

variable {Y Z : Type*}

/-- Admissible `C¹` configurations `(f, p)` with `∀ i, f i ∈ C¹` for two-state showcase models. -/
def completeShowcaseAdmissible (P : Type*) : Set ((Fin 2 → (Fin 2 → ℝ) → ℝ) × P) :=
  {θ | ∀ i : Fin 2, ContDiff ℝ 1 (θ.1 i)}
theorem completeShowcaseAdmissible_def (P : Type*) :
    completeShowcaseAdmissible P = {θ | ∀ i : Fin 2, ContDiff ℝ 1 (θ.1 i)} := by rfl
@[simp] theorem mem_completeShowcaseAdmissible_iff {P : Type*}
    {θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × P} :
    θ ∈ completeShowcaseAdmissible P ↔ ∀ i : Fin 2, ContDiff ℝ 1 (θ.1 i) := by rfl

private lemma isStructurallyNonIdentifiableOn_completeShowcase {P P' : Type*}
    {P_eq : Fin 2 → Type*} {Θ : Set ((Fin 2 → (Fin 2 → ℝ) → ℝ) × P)}
    {F : (Fin 2 → (Fin 2 → ℝ) → ℝ) × P → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × P} (hθ₁ : θ₁ ∈ Θ)
    (hf₁ : ∀ j : Fin 2, ContDiff ℝ 1 (θ₁.1 j))
    (pProj : (j : Fin 2) → P' → P_eq j) (g : (j : Fin 2) → P_eq j → (Fin 2 → ℝ) → ℝ)
    (hg_sm : ∀ (j : Fin 2) (q : P_eq j), ContDiff ℝ 1 (g j q))
    (sgn : Fin 2 → ℝ) (hsgn : ∀ j, sgn j = 1 ∨ sgn j = -1)
    (p₁' : P') (embedP : P' → P) (hemb₁ : embedP p₁' = θ₁.2)
    (hmem : ∀ f : Fin 2 → (Fin 2 → ℝ) → ℝ, (∀ j, ContDiff ℝ 1 (f j)) → ∀ p', (f, embedP p') ∈ Θ)
    (hF : ∀ f p' x j, F (f, embedP p') x j = sgn j * f j x + g j (pProj j p') x)
    (H : (Fin 2 → ℝ) → Y) (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {S : Set (Fin 2 → ℝ)}
    (φ : (Fin 2 → ℝ) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ_bd : ∀ x ∈ S, |φ x| ≤ B)
    (x₀ : Fin 2 → ℝ) (hx₀ : φ x₀ ≠ 0) (pPert : ℝ → P')
    (hp_diff : ∀ δ > 0, ∀ x, g i (pProj i p₁') x - g i (pProj i (pPert δ)) x = δ * φ x) :
    IsStructurallyNonIdentifiableOn Θ F H icObs (fun θ ↦ θ.1 i) S θ₁ := by
  have hθ₁' : (fun j x ↦ sgn j * θ₁.1 j x, p₁') ∈ completeUDEAdmissible pProj g :=
    ⟨fun j ↦ contDiff_const.mul (hf₁ j), fun j ↦ hg_sm j _⟩
  refine isStructurallyNonIdentifiableOn_of_involutive_reduction hθ₁
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (fun _ ↦ rfl)
    (isStructurallyNonIdentifiableOn_completeUDE pProj g
      (H ∘ ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (icObs ∘ ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
      i hθ₁' fun ε hε ↦ ?_)
    (fun θ' ↦ (fun j x ↦ sgn j * θ'.1 j x, embedP θ'.2))
    (fun θ' hθ' ↦ hmem _ (fun j ↦ contDiff_const.mul (hθ'.1 j)) θ'.2)
    (fun x ↦ funext fun j ↦ by simpa [hemb₁] using hF θ₁.1 p₁' x j)
    (fun θ' _ x ↦ funext fun j ↦ by
      simp [completeUDEVectorField_apply, hF, sgn_mul_cancel (hsgn j)])
    (fun θ' _ _ _ ↦ abs_sub_sgn_mul (hsgn i))
    (fun θ' _ heq ↦ funext fun x ↦ by
      simpa [sgn_mul_cancel (hsgn i)] using congrArg (sgn i * ·) (congrFun heq x))
  obtain ⟨δ, hδ, hbd⟩ := exists_pos_perturbation_of_bound φ B hB hφ_bd hε
  refine ⟨pPert δ, fun j ↦ hg_sm j _, fun h ↦ ?_,
    fun x hx ↦ by rw [hp_diff δ hδ x]; exact hbd x hx⟩
  have hval := hp_diff δ hδ x₀; rw [congrFun h x₀, sub_self] at hval
  exact mul_ne_zero (ne_of_gt hδ) hx₀ hval.symm

/-- Vector field `(X, S) ↦ (f_X(X, S) - d * X - c * X^2, -f_S(X, S) - λ * S)` of microbial
biomass growing on nutrient. -/
def biomassNutrientVectorField (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then θ.1 0 x - θ.2.1 * x 0 - θ.2.2.1 * (x 0) ^ 2 else -θ.1 1 x - θ.2.2.2 * x 1
@[simp] theorem biomassNutrientVectorField_zero
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ) (x : Fin 2 → ℝ) :
    biomassNutrientVectorField θ x 0 = θ.1 0 x - θ.2.1 * x 0 - θ.2.2.1 * (x 0) ^ 2 := by rfl
@[simp] theorem biomassNutrientVectorField_one
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ) (x : Fin 2 → ℝ) :
    biomassNutrientVectorField θ x 1 = -θ.1 1 x - θ.2.2.2 * x 1 := by rfl

/-- Structural non-identifiability of `f_i` on any bounded `S` in `biomassNutrientVectorField`. -/
theorem isStructurallyNonIdentifiableOn_biomassNutrient (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {S : Set (Fin 2 → ℝ)} (hS : Bornology.IsBounded S)
    {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ completeShowcaseAdmissible (ℝ × ℝ × ℝ)) :
    IsStructurallyNonIdentifiableOn (completeShowcaseAdmissible (ℝ × ℝ × ℝ))
      biomassNutrientVectorField H icObs (fun θ ↦ θ.1 i) S θ₁ := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_completeShowcase hθ₁
    (mem_completeShowcaseAdmissible_iff.mp hθ₁)
    (P_eq := fun _ ↦ ℝ × ℝ) (fun j p ↦ if j = 0 then (p.1, p.2.1) else (p.2.2, 0))
    (fun j q x ↦ if j = 0 then -q.1 * x 0 - q.2 * (x 0) ^ 2 else -q.1 * x 1)
    (fun j _ ↦ by
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      · exact (contDiff_const.mul (contDiff_coord 0)).sub
          (contDiff_const.mul ((contDiff_coord 0).pow 2))
      · exact contDiff_const.mul (contDiff_coord 1))
    (fun j ↦ if j = 0 then 1 else -1) (fun j ↦ by by_cases hj : j = 0 <;> simp [hj])
    θ₁.2 id rfl (fun _ hf _ ↦ hf)
    (fun _ _ x j ↦ by
      rcases eq_or_ne j 0 with rfl | hj
      · simp [biomassNutrientVectorField]; ring
      · obtain rfl := fin2_eq_one_of_ne_zero hj; simp [biomassNutrientVectorField]; ring)
    H icObs i (fun x ↦ x i) M (by linarith) (fun x hx ↦ coord_abs_le_of_norm_le (hM x hx) i)
    (fun _ ↦ 1) one_ne_zero
    (fun δ ↦ if i = 0 then (θ₁.2.1 + δ, θ₁.2.2.1, θ₁.2.2.2) else (θ₁.2.1, θ₁.2.2.1, θ₁.2.2.2 + δ))
    (fun _ _ _ ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · simp only [↓reduceIte]; ring
      · obtain rfl := fin2_eq_one_of_ne_zero hi; simp only [hi, ↓reduceIte]; ring)

/-- Global non-identifiability of `f_i` in `biomassNutrientVectorField`. -/
theorem isGloballyNonIdentifiable_biomassNutrient (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ completeShowcaseAdmissible (ℝ × ℝ × ℝ)) :
    IsGloballyNonIdentifiable (completeShowcaseAdmissible (ℝ × ℝ × ℝ)) biomassNutrientVectorField
      H icObs (fun θ ↦ θ.1 i) θ₁ :=
  (isStructurallyNonIdentifiableOn_biomassNutrient H icObs i Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field for two coupled thermal compartments sharing ambient temperature `T_env`. -/
def thermalCompartmentsVectorField (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  completeUDEVectorField (fun j p ↦ if j = 0 then (p.1, p.2.2) else (p.2.1, p.2.2))
    (fun j q y ↦ -q.1 * (y j - q.2)) θ x
@[simp] theorem thermalCompartmentsVectorField_zero
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ) (x : Fin 2 → ℝ) :
    thermalCompartmentsVectorField θ x 0 = θ.1 0 x - θ.2.1 * (x 0 - θ.2.2.2) := by
  simp [thermalCompartmentsVectorField]; ring
@[simp] theorem thermalCompartmentsVectorField_one
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ) (x : Fin 2 → ℝ) :
    thermalCompartmentsVectorField θ x 1 = θ.1 1 x - θ.2.2.1 * (x 1 - θ.2.2.2) := by
  simp [thermalCompartmentsVectorField]; ring

/-- Structural non-identifiability of `f_i` on bounded `S` in `thermalCompartmentsVectorField`. -/
theorem isStructurallyNonIdentifiableOn_thermalCompartments (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {S : Set (Fin 2 → ℝ)} (hS : Bornology.IsBounded S)
    {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ completeShowcaseAdmissible (ℝ × ℝ × ℝ)) :
    IsStructurallyNonIdentifiableOn (completeShowcaseAdmissible (ℝ × ℝ × ℝ))
      thermalCompartmentsVectorField H icObs (fun θ ↦ θ.1 i) S θ₁ := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_completeShowcase hθ₁
    (mem_completeShowcaseAdmissible_iff.mp hθ₁)
    (P_eq := fun _ ↦ ℝ × ℝ) (fun j p ↦ if j = 0 then (p.1, p.2.2) else (p.2.1, p.2.2))
    (fun j q y ↦ -q.1 * (y j - q.2))
    (fun j _ ↦ contDiff_const.mul ((contDiff_coord j).sub contDiff_const))
    (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) θ₁.2 id rfl (fun _ hf _ ↦ hf)
    (fun _ _ _ _ ↦ by simp [thermalCompartmentsVectorField]) H icObs i
    (fun x ↦ x i - θ₁.2.2.2) (M + |θ₁.2.2.2|) (by positivity)
    (fun x hx ↦ by linarith [coord_abs_le_of_norm_le (hM x hx) i, abs_sub (x i) θ₁.2.2.2])
    (fun _ ↦ θ₁.2.2.2 + 1) (by norm_num)
    (fun δ ↦ if i = 0 then (θ₁.2.1 + δ, θ₁.2.2.1, θ₁.2.2.2) else (θ₁.2.1, θ₁.2.2.1 + δ, θ₁.2.2.2))
    (fun _ _ _ ↦ by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> ring)

/-- Global non-identifiability of `f_i` in `thermalCompartmentsVectorField`. -/
theorem isGloballyNonIdentifiable_thermalCompartments (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × ℝ × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ completeShowcaseAdmissible (ℝ × ℝ × ℝ)) :
    IsGloballyNonIdentifiable (completeShowcaseAdmissible (ℝ × ℝ × ℝ))
      thermalCompartmentsVectorField H icObs (fun θ ↦ θ.1 i) θ₁ :=
  (isStructurallyNonIdentifiableOn_thermalCompartments H icObs i Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field for two competing firms with unknown market-effect laws. -/
noncomputable def competingFirmsVectorField
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then θ.1 0 x + θ.2.1.1 * x 0 * (1 - (x 0 + θ.2.1.2.2 * x 1) / θ.2.1.2.1)
    else θ.1 1 x + θ.2.2.1 * x 1 * (1 - (x 1 + θ.2.2.2.2 * x 0) / θ.2.2.2.1)
@[simp] theorem competingFirmsVectorField_zero
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (x : Fin 2 → ℝ) :
    competingFirmsVectorField θ x 0 =
      θ.1 0 x + θ.2.1.1 * x 0 * (1 - (x 0 + θ.2.1.2.2 * x 1) / θ.2.1.2.1) := by rfl
@[simp] theorem competingFirmsVectorField_one
    (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (x : Fin 2 → ℝ) :
    competingFirmsVectorField θ x 1 =
      θ.1 1 x + θ.2.2.1 * x 1 * (1 - (x 1 + θ.2.2.2.2 * x 0) / θ.2.2.2.1) := by rfl

/-- Admissible `C¹` configurations with `K₁ ≠ 0`, `K₂ ≠ 0`, `α₁₂ ≠ α₂₁` for competing firms. -/
def competingFirmsAdmissible :
    Set ((Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {θ | (∀ i : Fin 2, ContDiff ℝ 1 (θ.1 i)) ∧
    θ.2.1.2.1 ≠ 0 ∧ θ.2.2.2.1 ≠ 0 ∧ θ.2.1.2.2 ≠ θ.2.2.2.2}
theorem competingFirmsAdmissible_def : competingFirmsAdmissible =
    {θ | (∀ i : Fin 2, ContDiff ℝ 1 (θ.1 i)) ∧
      θ.2.1.2.1 ≠ 0 ∧ θ.2.2.2.1 ≠ 0 ∧ θ.2.1.2.2 ≠ θ.2.2.2.2} := by rfl
@[simp] theorem mem_competingFirmsAdmissible_iff
    {θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    θ ∈ competingFirmsAdmissible ↔ (∀ i : Fin 2, ContDiff ℝ 1 (θ.1 i)) ∧
      θ.2.1.2.1 ≠ 0 ∧ θ.2.2.2.1 ≠ 0 ∧ θ.2.1.2.2 ≠ θ.2.2.2.2 := by rfl

private lemma competing_factor_bound {M α K : ℝ} (hM : 0 ≤ M) {u v : ℝ}
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |u * (1 - (u + α * v) / K)| ≤ M * (1 + (M + |α| * M) / |K|) := by
  have hnum : |u + α * v| ≤ M + |α| * M := (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
  have hfac : |1 - (u + α * v) / K| ≤ 1 + (M + |α| * M) / |K| :=
    (abs_sub _ _).trans (by rw [abs_one, abs_div]; gcongr)
  rw [abs_mul]; gcongr
private lemma competing_factor_ne_zero {K : ℝ} (hK : K ≠ 0) :
    K / 2 * (1 - K / 2 / K) ≠ 0 := by
  rw [show K / 2 * (1 - K / 2 / K) = K / 4 by field_simp [hK]; ring]
  exact div_ne_zero hK (by norm_num)

/-- Structural non-identifiability of `f_i` on any bounded `S` in `competingFirmsVectorField`. -/
theorem isStructurallyNonIdentifiableOn_competingFirms (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {S : Set (Fin 2 → ℝ)} (hS : Bornology.IsBounded S)
    {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hθ₁ : θ₁ ∈ competingFirmsAdmissible) :
    IsStructurallyNonIdentifiableOn competingFirmsAdmissible competingFirmsVectorField
      H icObs (fun θ ↦ θ.1 i) S θ₁ := by
  obtain ⟨hf₁, hK₁, hK₂, hα⟩ := mem_competingFirmsAdmissible_iff.mp hθ₁
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  let P' := {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) // p.1.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.1.2.2 ≠ p.2.2.2}
  let φ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j x ↦
    if j = 0 then x 0 * (1 - (x 0 + θ₁.2.1.2.2 * x 1) / θ₁.2.1.2.1)
    else x 1 * (1 - (x 1 + θ₁.2.2.2.2 * x 0) / θ₁.2.2.2.1)
  let B : ℝ := if i = 0 then M * (1 + (M + |θ₁.2.1.2.2| * M) / |θ₁.2.1.2.1|)
    else M * (1 + (M + |θ₁.2.2.2.2| * M) / |θ₁.2.2.2.1|)
  exact isStructurallyNonIdentifiableOn_completeShowcase hθ₁ hf₁
    (P' := P') (P_eq := fun _ ↦ ℝ × ℝ × ℝ) (fun j p ↦ if j = 0 then p.1.1 else p.1.2)
    (fun j q x ↦ if j = 0 then q.1 * x 0 * (1 - (x 0 + q.2.2 * x 1) / q.2.1)
      else q.1 * x 1 * (1 - (x 1 + q.2.2 * x 0) / q.2.1))
    (fun j _ ↦ by
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      · exact (contDiff_const.mul (contDiff_coord 0)).mul (contDiff_const.sub
          (((contDiff_coord 0).add (contDiff_const.mul (contDiff_coord 1))).div_const _))
      · exact (contDiff_const.mul (contDiff_coord 1)).mul (contDiff_const.sub
          (((contDiff_coord 1).add (contDiff_const.mul (contDiff_coord 0))).div_const _)))
    (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) ⟨θ₁.2, hK₁, hK₂, hα⟩ Subtype.val rfl
    (fun _ hf p' ↦ ⟨hf, p'.2⟩)
    (fun _ _ _ j ↦ by
      rcases eq_or_ne j 0 with rfl | hj
      · simp [competingFirmsVectorField]
      · obtain rfl := fin2_eq_one_of_ne_zero hj; simp [competingFirmsVectorField])
    H icObs i (fun x ↦ -φ i x) B (by dsimp [B]; split_ifs <;> positivity)
    (fun x hx ↦ by
      rw [abs_neg]; by_cases hi : i = 0 <;> simp only [φ, B, hi, ↓reduceIte]
      · exact competing_factor_bound (by linarith) (coord_abs_le_of_norm_le (hM x hx) 0)
          (coord_abs_le_of_norm_le (hM x hx) 1)
      · exact competing_factor_bound (by linarith) (coord_abs_le_of_norm_le (hM x hx) 1)
          (coord_abs_le_of_norm_le (hM x hx) 0))
    (fun j ↦ if j = i then (if i = 0 then θ₁.2.1.2.1 / 2 else θ₁.2.2.2.1 / 2) else 0)
    (by
      rw [neg_ne_zero]; rcases eq_or_ne i 0 with rfl | hi
      · simpa [φ] using competing_factor_ne_zero hK₁
      · obtain rfl := fin2_eq_one_of_ne_zero hi; simpa [φ] using competing_factor_ne_zero hK₂)
    (fun δ ↦ if i = 0
      then ⟨((θ₁.2.1.1 + δ, θ₁.2.1.2.1, θ₁.2.1.2.2), θ₁.2.2), hK₁, hK₂, hα⟩
      else ⟨(θ₁.2.1, (θ₁.2.2.1 + δ, θ₁.2.2.2.1, θ₁.2.2.2.2)), hK₁, hK₂, hα⟩)
    (fun _ _ _ ↦ by by_cases hi : i = 0 <;> simp only [φ, hi, ↓reduceIte] <;> ring)

/-- Global non-identifiability of `f_i` in `competingFirmsVectorField`. -/
theorem isGloballyNonIdentifiable_competingFirms (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2)
    {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hθ₁ : θ₁ ∈ competingFirmsAdmissible) :
    IsGloballyNonIdentifiable competingFirmsAdmissible competingFirmsVectorField
      H icObs (fun θ ↦ θ.1 i) θ₁ :=
  (isStructurallyNonIdentifiableOn_competingFirms H icObs i Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

/-- Vector field `(M, V) ↦ (f(M, V) + P_in - ℓ * M, g(M, V) - m * V)` for soil-vegetation. -/
def soilVegetationVectorField (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  completeUDEVectorField (fun j p ↦ if j = 0 then p.1 else (0, p.2))
    (fun j q y ↦ if j = 0 then q.1 - q.2 * y 0 else -q.2 * y 1) θ x
@[simp] theorem soilVegetationVectorField_zero (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × ℝ)
    (x : Fin 2 → ℝ) : soilVegetationVectorField θ x 0 = θ.1 0 x + θ.2.1.1 - θ.2.1.2 * x 0 := by
  simp [soilVegetationVectorField]; ring
@[simp] theorem soilVegetationVectorField_one (θ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × ℝ)
    (x : Fin 2 → ℝ) : soilVegetationVectorField θ x 1 = θ.1 1 x - θ.2.2 * x 1 := by
  simp [soilVegetationVectorField]; ring

/-- Structural non-identifiability of `f_i` on any bounded `S` in `soilVegetationVectorField`. -/
theorem isStructurallyNonIdentifiableOn_soilVegetation (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {S : Set (Fin 2 → ℝ)} (hS : Bornology.IsBounded S)
    {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ completeShowcaseAdmissible ((ℝ × ℝ) × ℝ)) :
    IsStructurallyNonIdentifiableOn (completeShowcaseAdmissible ((ℝ × ℝ) × ℝ))
      soilVegetationVectorField H icObs (fun θ ↦ θ.1 i) S θ₁ := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_isBounded hS
  exact isStructurallyNonIdentifiableOn_completeShowcase hθ₁
    (mem_completeShowcaseAdmissible_iff.mp hθ₁)
    (P_eq := fun _ ↦ ℝ × ℝ) (fun j p ↦ if j = 0 then p.1 else (0, p.2))
    (fun j q y ↦ if j = 0 then q.1 - q.2 * y 0 else -q.2 * y 1)
    (fun j _ ↦ by
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      · exact contDiff_const.sub (contDiff_const.mul (contDiff_coord 0))
      · exact contDiff_const.mul (contDiff_coord 1))
    (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) θ₁.2 id rfl (fun _ hf _ ↦ hf)
    (fun _ _ _ _ ↦ by simp [soilVegetationVectorField]) H icObs i
    (fun x ↦ if i = 0 then -1 else x 1) M (by linarith)
    (fun x hx ↦ by
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
      · norm_num; exact hM1
      · exact coord_abs_le_of_norm_le (hM x hx) 1)
    (fun _ ↦ 1) (by by_cases hi : i = 0 <;> simp [hi])
    (fun δ ↦ if i = 0 then ((θ₁.2.1.1 + δ, θ₁.2.1.2), θ₁.2.2) else (θ₁.2.1, θ₁.2.2 + δ))
    (fun _ _ _ ↦ by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> ring)

/-- Global non-identifiability of `f_i` in `soilVegetationVectorField`. -/
theorem isGloballyNonIdentifiable_soilVegetation (H : (Fin 2 → ℝ) → Y)
    (icObs : (Fin 2 → ℝ) → Z) (i : Fin 2) {θ₁ : (Fin 2 → (Fin 2 → ℝ) → ℝ) × (ℝ × ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ completeShowcaseAdmissible ((ℝ × ℝ) × ℝ)) :
    IsGloballyNonIdentifiable (completeShowcaseAdmissible ((ℝ × ℝ) × ℝ)) soilVegetationVectorField
      H icObs (fun θ ↦ θ.1 i) θ₁ :=
  (isStructurallyNonIdentifiableOn_soilVegetation H icObs i Bornology.isBounded_empty hθ₁)
    |>.isGloballyNonIdentifiable

end CompleteUDEExamples

end CompleteUDE

/-! ### Neural Ordinary Differential Equations -/

section NeuralODE

variable {n : ℕ} {S : Type*}

/-- Admissible `C¹` vector-field class `{f : ℝⁿ → ℝⁿ | f ∈ C¹}` for neural ODEs `X' = f(X)`. -/
def neuralODEAdmissible (n : ℕ) : Set ((Fin n → ℝ) → (Fin n → ℝ)) := {f | ContDiff ℝ 1 f}

theorem neuralODEAdmissible_def (n : ℕ) :
    neuralODEAdmissible n = {f | ContDiff ℝ 1 f} := by rfl

@[simp] theorem mem_neuralODEAdmissible_iff {f : (Fin n → ℝ) → (Fin n → ℝ)} :
    f ∈ neuralODEAdmissible n ↔ ContDiff ℝ 1 f := by rfl

/-- State-coordinate observation map observing state coordinates indexed by `obs : S → Fin n`. -/
def neuralODEObs (obs : S → Fin n) (x : Fin n → ℝ) : S → ℝ := fun s ↦ x (obs s)

theorem neuralODEObs_def (obs : S → Fin n) : neuralODEObs obs = fun x s ↦ x (obs s) := by rfl

@[simp] theorem neuralODEObs_apply (obs : S → Fin n) (x : Fin n → ℝ) (s : S) :
    neuralODEObs obs x s = x (obs s) := by rfl

/-- Shifted neural ODE vector field `x ↦ f(Function.update x i₀ (x i₀ - k))`. -/
def neuralODECoordShift (f : (Fin n → ℝ) → (Fin n → ℝ)) (i₀ : Fin n) (k : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := f (Function.update x i₀ (x i₀ - k))

theorem neuralODECoordShift_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (i₀ : Fin n) (k : ℝ) :
    neuralODECoordShift f i₀ k = fun x ↦ f (Function.update x i₀ (x i₀ - k)) := by rfl

@[simp] theorem neuralODECoordShift_apply (f : (Fin n → ℝ) → (Fin n → ℝ)) (i₀ : Fin n) (k : ℝ)
    (x : Fin n → ℝ) :
    neuralODECoordShift f i₀ k x = f (Function.update x i₀ (x i₀ - k)) := by rfl

private lemma update_add_eq_add_single (x : Fin n → ℝ) (i₀ : Fin n) (k : ℝ) :
    Function.update x i₀ (x i₀ + k) = x + Pi.single i₀ k := by
  ext j; by_cases hj : j = i₀; · subst hj; simp
  · simp [hj]

private lemma update_sub_eq_add_single_neg (x : Fin n → ℝ) (i₀ : Fin n) (k : ℝ) :
    Function.update x i₀ (x i₀ - k) = x + Pi.single i₀ (-k) := by
  rw [sub_eq_add_neg, update_add_eq_add_single]

theorem neuralODECoordShift_mem_admissible {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : f ∈ neuralODEAdmissible n) (i₀ : Fin n) (k : ℝ) :
    neuralODECoordShift f i₀ k ∈ neuralODEAdmissible n := by
  rw [mem_neuralODEAdmissible_iff] at hf ⊢
  rw [show neuralODECoordShift f i₀ k = fun x ↦ f (x + Pi.single i₀ (-k)) by
    ext x j; rw [neuralODECoordShift_apply, update_sub_eq_add_single_neg]]
  exact hf.comp (contDiff_id.add contDiff_const)

/-- Translating an unobserved state coordinate `i₀ ∉ Set.range obs` by `k : ℝ` yields an
observationally equivalent neural ODE vector field `neuralODECoordShift f₁ i₀ k`. -/
theorem sameObservedOutputs_neuralODE_coordShift {obs : S → Fin n} {i₀ : Fin n}
    (hi₀ : i₀ ∉ Set.range obs) (f₁ : (Fin n → ℝ) → (Fin n → ℝ)) (k : ℝ) :
    SameObservedOutputs id (neuralODEObs obs) (neuralODEObs obs)
      f₁ (neuralODECoordShift f₁ i₀ k) := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x i₀ (x i₀ + k)
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x i₀ (x i₀ - k)
  have hΦ_fderiv : ∀ x, HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := by
    rw [show Φ = fun x ↦ x + Pi.single i₀ k from funext fun x ↦ update_add_eq_add_single x i₀ k]
    exact fun x ↦ by simpa using (hasFDerivAt_id (𝕜 := ℝ) x).add_const (Pi.single i₀ k)
  have hΨ_fderiv : ∀ x, HasFDerivAt Ψ (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := by
    rw [show Ψ = fun x ↦ x + Pi.single i₀ (-k) from
      funext fun x ↦ update_sub_eq_add_single_neg x i₀ k]
    exact fun x ↦ by simpa using (hasFDerivAt_id (𝕜 := ℝ) x).add_const (Pi.single i₀ (-k))
  have hobs_ne : ∀ s : S, obs s ≠ i₀ := fun s hs ↦ hi₀ ⟨s, hs⟩
  have hΦ_obs : ∀ x, neuralODEObs obs (Φ x) = neuralODEObs obs x := fun x ↦ by
    ext s; simp [Φ, hobs_ne s]
  have hΨ_obs : ∀ x, neuralODEObs obs (Ψ x) = neuralODEObs obs x := fun x ↦ by
    ext s; simp [Ψ, hobs_ne s]
  refine sameObservedOutputs_of_conjugacy hΦ_fderiv hΨ_fderiv
    (fun x ↦ ?_) (fun _ ↦ rfl) hΦ_obs hΨ_obs hΦ_obs hΨ_obs
  have hcancel : Function.update (Φ x) i₀ (Φ x i₀ - k) = x := by
    ext j; by_cases hj : j = i₀; · subst hj; simp [Φ]
    · simp [Φ, hj]
  simp [neuralODECoordShift_apply, hcancel]

private lemma sameObservedOutputs_neuralODE_decoupled_drift {obs : S → Fin n} {i₀ : Fin n}
    (hi₀ : i₀ ∉ Set.range obs) {f₁ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hindep : ∀ (x : Fin n → ℝ) (c : ℝ), f₁ (Function.update x i₀ c) = f₁ x) (δ : ℝ) :
    SameObservedOutputs id (neuralODEObs obs) (neuralODEObs obs)
      f₁ (fun x ↦ f₁ x + Pi.single i₀ δ) := by
  let v : Fin n → ℝ := Pi.single i₀ δ
  have hobs_ne : ∀ s : S, obs s ≠ i₀ := fun s hs ↦ hi₀ ⟨s, hs⟩
  have hf₁_add : ∀ (x : Fin n → ℝ) (t : ℝ), f₁ (x + t • v) = f₁ x := fun x t ↦ by
    have hupd : x + t • v = Function.update x i₀ (x i₀ + t * δ) := by
      ext j; by_cases hj : j = i₀; · subst hj; simp [v]
      · simp [v, hj]
    rw [hupd, hindep]
  have hd_drift : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • v) v t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const v
  rw [sameObservedOutputs_iff]
  refine ⟨fun J γ₁ hγ₁ ↦ ⟨fun t ↦ γ₁ t + t • v, ?_, by ext s; simp,
      fun t _ ↦ by ext s; simp [v, hobs_ne s]⟩,
    fun J γ₂ hγ₂ ↦ ⟨fun t ↦ γ₂ t - t • v, ?_, by ext s; simp,
      fun t _ ↦ by ext s; simp [v, hobs_ne s]⟩⟩
  · refine isAutonomousSolutionOn_of_hasDerivAt hγ₁.isOpen hγ₁.ordConnected hγ₁.zero_mem
      fun t ht ↦ ?_
    have hd : HasDerivAt (fun s ↦ γ₁ s + s • v) (f₁ (γ₁ t) + v) t :=
      (hγ₁.hasDerivAt ht).add (hd_drift t)
    simpa only [id_eq, hf₁_add (γ₁ t) t] using hd
  · refine isAutonomousSolutionOn_of_hasDerivAt hγ₂.isOpen hγ₂.ordConnected hγ₂.zero_mem
      fun t ht ↦ ?_
    have hd : HasDerivAt (fun s ↦ γ₂ s - s • v) ((f₁ (γ₂ t) + v) - v) t :=
      (hγ₂.hasDerivAt ht).sub (hd_drift t)
    have hsub : γ₂ t - t • v = γ₂ t + (-t) • v := by ext j; simp [sub_eq_add_neg]
    simpa only [id_eq, hsub, hf₁_add (γ₂ t) (-t), add_sub_cancel_right] using hd

/-- Every coordinate component `f_i` of an admissible neural ODE `X' = f(X)` is globally
structurally identifiable under coordinate observations `obs` iff `Function.Surjective obs`. -/
theorem forall_isGloballyIdentifiable_neuralODE_iff_surjective {obs : S → Fin n}
    {f₁ : (Fin n → ℝ) → (Fin n → ℝ)} (hf₁ : f₁ ∈ neuralODEAdmissible n) :
    (∀ i : Fin n, IsGloballyIdentifiable (neuralODEAdmissible n) id
      (neuralODEObs obs) (neuralODEObs obs) (fun f x ↦ f x i) f₁) ↔
      Function.Surjective obs := by
  constructor
  · intro hident; by_contra hnot_surj
    have hex_unobs : ∃ i₀ : Fin n, i₀ ∉ Set.range obs := by
      by_contra hall; exact hnot_surj fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hex_unobs
    by_cases hdep : ∃ (j : Fin n) (x : Fin n → ℝ) (c : ℝ),
        f₁ (Function.update x i₀ c) j ≠ f₁ x j
    · obtain ⟨j, x, c, hne⟩ := hdep; let k : ℝ := x i₀ - c
      have heq := (isGloballyIdentifiable_iff.mp (hident j)).2 (neuralODECoordShift f₁ i₀ k)
        (neuralODECoordShift_mem_admissible hf₁ i₀ k)
        (sameObservedOutputs_neuralODE_coordShift hi₀ f₁ k)
      have hval := congrFun heq x
      rw [neuralODECoordShift_apply, show x i₀ - k = c by dsimp [k]; ring] at hval
      exact hne hval.symm
    · push Not at hdep
      have hindep : ∀ (x : Fin n → ℝ) (c : ℝ), f₁ (Function.update x i₀ c) = f₁ x :=
        fun x c ↦ funext fun j ↦ hdep j x c
      let f₂ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ f₁ x + Pi.single i₀ 1
      have hf₂_adm : f₂ ∈ neuralODEAdmissible n :=
        mem_neuralODEAdmissible_iff.mpr ((mem_neuralODEAdmissible_iff.mp hf₁).add contDiff_const)
      have heq := (isGloballyIdentifiable_iff.mp (hident i₀)).2 f₂ hf₂_adm
        (sameObservedOutputs_neuralODE_decoupled_drift hi₀ hindep 1)
      have hval := congrFun heq 0; simp [f₂] at hval
  · intro hsurj i; rw [isGloballyIdentifiable_iff]; refine ⟨hf₁, fun f₂ _ hsame ↦ ?_⟩
    ext x₀
    obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, -, hout⟩ :=
      hsame.exists_trajectory_from (mem_neuralODEAdmissible_iff.mp hf₁) x₀
    have hγ_eq : ∀ t ∈ J, ∀ j : Fin n, γ₂ t j = γ₁ t j := fun t ht j ↦ by
      obtain ⟨s, rfl⟩ := hsurj j; exact congrFun (hout t ht) s
    have hγ₂0 : γ₂ 0 = x₀ := funext fun j ↦ (hγ_eq 0 hγ₁.zero_mem j).trans (congrFun hγ₁0 j)
    have hd_eq : deriv (fun t ↦ γ₂ t i) 0 = deriv (fun t ↦ γ₁ t i) 0 :=
      (eq_jet2_of_eqOn_open_zero hγ₁.isOpen hγ₁.zero_mem fun t ht ↦ hγ_eq t ht i).2.1
    have hd₁ : deriv (fun t ↦ γ₁ t i) 0 = f₁ x₀ i := by
      simpa [hγ₁0] using (hγ₁.hasDerivAt_coord i hγ₁.zero_mem).deriv
    have hd₂ : deriv (fun t ↦ γ₂ t i) 0 = f₂ x₀ i := by
      simpa [hγ₂0] using (hγ₂.hasDerivAt_coord i hγ₂.zero_mem).deriv
    exact (hd₁.symm.trans hd_eq.symm).trans hd₂

/-- Whole-vector-field formulation: `f₁` is globally identifiable iff `obs` is surjective. -/
theorem isGloballyIdentifiable_neuralODE_iff_surjective {obs : S → Fin n}
    {f₁ : (Fin n → ℝ) → (Fin n → ℝ)} (hf₁ : f₁ ∈ neuralODEAdmissible n) :
    IsGloballyIdentifiable (neuralODEAdmissible n) id
      (neuralODEObs obs) (neuralODEObs obs) id f₁ ↔ Function.Surjective obs := by
  rw [← forall_isGloballyIdentifiable_neuralODE_iff_surjective hf₁]
  constructor
  · intro h i; rw [isGloballyIdentifiable_iff] at h ⊢
    exact ⟨hf₁, fun f₂ hf₂ hsame ↦ congrArg (fun f x ↦ f x i) (h.2 f₂ hf₂ hsame)⟩
  · intro h; rw [isGloballyIdentifiable_iff]
    exact ⟨hf₁, fun f₂ hf₂ hsame ↦ funext fun x ↦ funext fun i ↦
      congrFun ((isGloballyIdentifiable_iff.mp (h i)).2 f₂ hf₂ hsame) x⟩

end NeuralODE

end Papers.arxiv_2606_30289
