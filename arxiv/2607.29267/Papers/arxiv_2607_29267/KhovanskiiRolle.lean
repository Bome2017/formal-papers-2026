/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lotz, Abhiram Natarajan,
   "Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and
   Applications", arXiv:2607.29267, https://arxiv.org/abs/2607.29267. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiCurves
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2607_29267.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Khovanskii–Rolle Theory

This module formalizes Section 3 (Khovanskii–Rolle Theory) of `arXiv:2607.29267`, establishing:

* `rolleDet`: the Rolle determinant `det([∇g₁, …, ∇gₙ, ∇g])` and its equivalence with regularity
  and non-degeneracy on the tangent line `ker dG(z)`.
* `khovanskii_rolle_lemma`: Lemma 3.1 (Khovanskii–Rolle Lemma) on any consecutive pair of
  non-degenerate roots of `g|_C` along an arc in a regular 1-manifold `C = G⁻¹(y)`.
* Periodic unit-speed parametrization and finiteness of connected components for compact regular
  1-manifolds `C = G⁻¹(y)`.
* `khovanskii_rolle_corollary`: Corollary 3.2, bounding the number of non-degenerate roots of
  `g|_C` by the number of `δ`-level points of any smooth function `ψ` agreeing with the Rolle
  determinant on `g⁻¹(0)`, for a regular value `δ > 0` of `ψ|_C`.

All proofs use standard Lean axioms only.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2607_29267

/-! ### Section 1: The Rolle Determinant -/

/-- The Khovanskii–Rolle determinant `det([∇g₁, …, ∇gₙ, ∇g])` at `z ∈ ℝⁿ⁺¹`. -/
noncomputable def rolleDet {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ))
    (g : (Fin (n + 1) → ℝ) → ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  (Matrix.of fun r c ↦
    Fin.lastCases (partialDeriv g r z) (fun i ↦ partialDeriv (fun w ↦ G w i) r z) c).det

theorem rolleDet_def {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ))
    (g : (Fin (n + 1) → ℝ) → ℝ) (z : Fin (n + 1) → ℝ) :
    rolleDet G g z =
      (Matrix.of fun r c ↦
        Fin.lastCases (partialDeriv g r z) (fun i ↦ partialDeriv (fun w ↦ G w i) r z) c).det := by
  rfl

private theorem rolleDet_matrix_transpose {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ))
    (g : (Fin (n + 1) → ℝ) → ℝ) (z : Fin (n + 1) → ℝ) :
    (Matrix.of fun r c ↦
      Fin.lastCases (partialDeriv g r z) (fun i ↦ partialDeriv (fun w ↦ G w i) r z) c)ᵀ =
      Real.snocRow (jacobianMatrix G z) (gradientVec g z) := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp [Real.snocRow_last]
  · simp [Real.snocRow_castSucc]

/-- The Rolle determinant equals `⟨∇g(z), cofactorVec (JG(z))⟩`. -/
theorem rolleDet_eq_dotProduct_cofactorVec {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ))
    (g : (Fin (n + 1) → ℝ) → ℝ) (z : Fin (n + 1) → ℝ) :
    rolleDet G g z = dotProduct (gradientVec g z) (Real.cofactorVec (jacobianMatrix G z)) := by
  rw [rolleDet_def, ← Matrix.det_transpose, rolleDet_matrix_transpose, Real.dotProduct_cofactorVec]

/-- For differentiable `G` and `g`, non-vanishing of the Rolle determinant is equivalent to
surjectivity of the differential of `(G, g)` at `z`. -/
theorem rolleDet_ne_zero_iff_regular_snoc {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {g : (Fin (n + 1) → ℝ) → ℝ} {z : Fin (n + 1) → ℝ}
    (hG : DifferentiableAt ℝ G z) (hg : DifferentiableAt ℝ g z) :
    rolleDet G g z ≠ 0 ↔
      Function.Surjective (fderiv ℝ (fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (G w) (g w)) z) := by
  have hdiff : ∀ i : Fin (n + 1),
      DifferentiableAt ℝ (fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (G w) (g w) i) z := fun i ↦
    Fin.lastCases (by simpa using hg) (fun k ↦ by simpa using (differentiableAt_pi.mp hG) k) i
  rw [surjective_fderiv_iff_det_ne_zero hdiff]
  have hmat : jacobianMatrix (fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (G w) (g w)) z =
      Real.snocRow (jacobianMatrix G z) (gradientVec g z) := by
    ext i j
    refine Fin.lastCases (by simp [Real.snocRow_last]) (fun k ↦ by simp [Real.snocRow_castSucc]) i
  rw [hmat, ← Real.dotProduct_cofactorVec, rolleDet_eq_dotProduct_cofactorVec]

private theorem differentiableAt_of_surjective_fderiv {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {z : Fin (n + 1) → ℝ}
    (hsurj : Function.Surjective (fderiv ℝ G z)) : DifferentiableAt ℝ G z := by
  by_cases hn : n = 0
  · subst hn
    have hconst : G = fun _ ↦ 0 := by ext w i; exact i.elim0
    rw [hconst]; exact differentiableAt_const 0
  · by_contra hndiff
    obtain ⟨v, hv⟩ := hsurj (Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ))
    rw [fderiv_zero_of_not_differentiableAt hndiff] at hv
    have h01 : (0 : ℝ) = 1 := by simpa using congrFun hv ⟨0, Nat.pos_of_ne_zero hn⟩
    norm_num at h01

/-- At a regular point of `G`, the Rolle determinant is non-zero if and only if `dg(z)` does not
vanish identically on `ker dG(z)`. -/
theorem rolleDet_ne_zero_iff_nondegenerate_on_ker {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {g : (Fin (n + 1) → ℝ) → ℝ} {z : Fin (n + 1) → ℝ}
    (hsurj : Function.Surjective (fderiv ℝ G z)) :
    rolleDet G g z ≠ 0 ↔ ∃ v, fderiv ℝ G z v = 0 ∧ fderiv ℝ g z v ≠ 0 := by
  have hfG : fderiv ℝ G z = (jacobianMatrix G z).mulVecLin.toContinuousLinearMap :=
    fderiv_eq_jacobianMatrix (differentiableAt_pi.mp (differentiableAt_of_surjective_fderiv hsurj))
  have hne : Real.cofactorVec (jacobianMatrix G z) ≠ 0 :=
    (Real.cofactorVec_ne_zero_iff_surjective (jacobianMatrix G z)).2 (by simpa [hfG] using hsurj)
  constructor
  · intro hdet
    refine ⟨Real.cofactorVec (jacobianMatrix G z), ?_, ?_⟩
    · rw [hfG]; exact Real.mulVec_cofactorVec (jacobianMatrix G z)
    · rw [fderiv_apply_eq_dotProduct_gradientVec, ← rolleDet_eq_dotProduct_cofactorVec]; exact hdet
  · rintro ⟨v, hGv, hgv⟩
    obtain ⟨c, rfl⟩ := (Real.ker_eq_span_cofactorVec hne v).1 (by simpa [hfG] using hGv)
    rw [map_smul, smul_eq_mul, fderiv_apply_eq_dotProduct_gradientVec,
      ← rolleDet_eq_dotProduct_cofactorVec] at hgv
    exact right_ne_zero_of_mul hgv

/-! ### Section 2: Arcs, Consecutive Roots, and Non-Degenerate Roots -/

/-- `C₀` is an embedded arc in `C` with endpoints `a` and `b`. -/
def IsArcIn {n : ℕ} (C : Set (Fin (n + 1) → ℝ)) (a b : Fin (n + 1) → ℝ)
    (C₀ : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∃ α : ℝ → Fin (n + 1) → ℝ,
    ContinuousOn α (Set.Icc 0 1) ∧ Set.InjOn α (Set.Icc 0 1) ∧
      α 0 = a ∧ α 1 = b ∧ α '' Set.Icc 0 1 = C₀ ∧ C₀ ⊆ C

@[simp]
theorem isArcIn_iff {n : ℕ} (C : Set (Fin (n + 1) → ℝ)) (a b : Fin (n + 1) → ℝ)
    (C₀ : Set (Fin (n + 1) → ℝ)) :
    IsArcIn C a b C₀ ↔
      ∃ α : ℝ → Fin (n + 1) → ℝ,
        ContinuousOn α (Set.Icc 0 1) ∧ Set.InjOn α (Set.Icc 0 1) ∧
          α 0 = a ∧ α 1 = b ∧ α '' Set.Icc 0 1 = C₀ ∧ C₀ ⊆ C := by
  rfl

/-- `a` and `b` are distinct consecutive roots of `g` on `G⁻¹(y)` joined by the arc `C₀`. -/
def AreConsecutiveRoots {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (g : (Fin (n + 1) → ℝ) → ℝ) (a b : Fin (n + 1) → ℝ)
    (C₀ : Set (Fin (n + 1) → ℝ)) : Prop :=
  a ≠ b ∧ a ∈ G ⁻¹' {y} ∧ b ∈ G ⁻¹' {y} ∧ g a = 0 ∧ g b = 0 ∧
    IsArcIn (G ⁻¹' {y}) a b C₀ ∧ ∀ x ∈ C₀, x ≠ a → x ≠ b → g x ≠ 0

@[simp]
theorem areConsecutiveRoots_iff {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (g : (Fin (n + 1) → ℝ) → ℝ) (a b : Fin (n + 1) → ℝ) (C₀ : Set (Fin (n + 1) → ℝ)) :
    AreConsecutiveRoots G y g a b C₀ ↔
      a ≠ b ∧ a ∈ G ⁻¹' {y} ∧ b ∈ G ⁻¹' {y} ∧ g a = 0 ∧ g b = 0 ∧
        IsArcIn (G ⁻¹' {y}) a b C₀ ∧ ∀ x ∈ C₀, x ≠ a → x ≠ b → g x ≠ 0 := by
  rfl

/-- All roots of `g` on `G⁻¹(y)` are non-degenerate, i.e., `d(g|_{G⁻¹(y)})(x) ≠ 0` at every root
`x ∈ G⁻¹(y) ∩ g⁻¹(0)`. -/
def AllRootsNondegenerateOn {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (g : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∀ x, G x = y → g x = 0 → ∃ v, fderiv ℝ G x v = 0 ∧ fderiv ℝ g x v ≠ 0

@[simp]
theorem allRootsNondegenerateOn_iff {n : ℕ} (G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (g : (Fin (n + 1) → ℝ) → ℝ) :
    AllRootsNondegenerateOn G y g ↔
      ∀ x, G x = y → g x = 0 → ∃ v, fderiv ℝ G x v = 0 ∧ fderiv ℝ g x v ≠ 0 := by
  rfl

/-! ### Section 3: Local Charts, ODE Uniqueness, and Arc Lifting on Regular 1-Manifolds -/

private theorem hasFDerivAt_jacobianMatrix {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (z : Fin (n + 1) → ℝ) :
    HasFDerivAt G ((jacobianMatrix G z).mulVecLin.toContinuousLinearMap) z :=
  hasFDerivAt_of_differentiableAt_pi (differentiableAt_pi.mp (hG.differentiable (by simp) z))

private theorem contDiff_jacobianMatrix_entry {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (i : Fin n) (j : Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ jacobianMatrix G z i j := by
  have hGi : ContDiff ℝ (⊤ : ℕ∞) fun w ↦ G w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hG
  have heq : (fun z ↦ jacobianMatrix G z i j) =
      fun z ↦ fderiv ℝ (fun w ↦ G w i) z (Pi.single j 1) := by
    ext z; simp [jacobianMatrix_apply, partialDeriv_def]
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
    (hGi.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private theorem cofactorVec_ne_zero_of_regular {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {y : Fin n → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z)) {z : Fin (n + 1) → ℝ}
    (hz : G z = y) :
    Real.cofactorVec (jacobianMatrix G z) ≠ 0 := by
  have hf := (hasFDerivAt_jacobianMatrix hG z).fderiv
  exact (Real.cofactorVec_ne_zero_iff_surjective (jacobianMatrix G z)).2
    (by simpa [hf] using hy z hz)

private theorem continuous_rolleDet {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {g : (Fin (n + 1) → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Continuous (rolleDet G g) := by
  have heq : rolleDet G g =
      fun z ↦ ∑ j : Fin (n + 1), gradientVec g z j * Real.cofactorVec (jacobianMatrix G z) j := by
    ext z; rw [rolleDet_eq_dotProduct_cofactorVec]; rfl
  rw [heq]
  have hgrad : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ gradientVec g z j := fun j ↦ by
    have hgj : (fun z ↦ gradientVec g z j) = fun z ↦ fderiv ℝ g z (Pi.single j 1) := by
      ext z; simp [partialDeriv_def]
    rw [hgj]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
      (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hcof : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ Real.cofactorVec (jacobianMatrix G z) :=
    Real.contDiff_cofactorVec (contDiff_jacobianMatrix_entry hG)
  exact (ContDiff.sum fun j _ ↦ (hgrad j).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).contDiff.comp
      hcof)).continuous

private theorem eq_of_integral_curves_eq_at {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {y : Fin n → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {α β : ℝ → Fin (n + 1) → ℝ}
    (hαM : ∀ t, G (α t) = y)
    (hαd : ∀ t, HasDerivAt α (Real.unitCofactorField (jacobianMatrix G) (α t)) t)
    (hβd : ∀ t, HasDerivAt β (Real.unitCofactorField (jacobianMatrix G) (β t)) t)
    {t₀ : ℝ} (h0 : α t₀ = β t₀) :
    ∀ t, α t = β t := by
  let J := jacobianMatrix G
  let S : Set ℝ := {t | α t = β t}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_iff_continuousAt.2 fun t ↦ (hαd t).continuousAt)
      (continuous_iff_continuousAt.2 fun t ↦ (hβd t).continuousAt)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have ha_eq : α a = β a := ha
    obtain ⟨K, U, hU_nhds, hLipU⟩ :=
      ((Real.contDiffAt_unitCofactorField (contDiff_jacobianMatrix_entry hG)
        (cofactorVec_ne_zero_of_regular hG hy (hαM a))).of_le (by simp)).exists_lipschitzOnWith
    have hα_ev : ∀ᶠ t in 𝓝 a, HasDerivAt α (Real.unitCofactorField J (α t)) t ∧ α t ∈ U := by
      filter_upwards [(hαd a).continuousAt.eventually hU_nhds] with t ht using ⟨hαd t, ht⟩
    have hβ_ev : ∀ᶠ t in 𝓝 a, HasDerivAt β (Real.unitCofactorField J (β t)) t ∧ β t ∈ U := by
      filter_upwards [(hβd a).continuousAt.eventually (ha_eq ▸ hU_nhds)] with t ht using ⟨hβd t, ht⟩
    exact ODE_solution_unique_of_eventually (v := fun _ ↦ Real.unitCofactorField J)
      (s := fun _ ↦ U) (K := K) (Filter.Eventually.of_forall fun _ ↦ hLipU) hα_ev hβ_ev ha_eq
  have huniv : S = Set.univ :=
    (isClopen_iff.1 ⟨hS_closed, hS_open⟩).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨t₀, h0⟩)
  intro t; have : t ∈ S := by rw [huniv]; trivial
  exact this

private theorem periodic_of_integral_curve_eq {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {y : Fin n → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t)
    {a b : ℝ} (hab : γ a = γ b) :
    ∀ t, γ (t + (b - a)) = γ t := by
  let β : ℝ → Fin (n + 1) → ℝ := fun t ↦ γ (t + (b - a))
  have hβd : ∀ t, HasDerivAt β (Real.unitCofactorField (jacobianMatrix G) (β t)) t := fun t ↦ by
    simpa [β, Function.comp_def] using
      (hγd (t + (b - a))).scomp t ((hasDerivAt_id t).add_const (b - a))
  exact eq_of_integral_curves_eq_at hG hy (fun t ↦ hγM (t + (b - a))) hβd hγd
    (t₀ := a) (by simp [hab])

/-- Local flow-box chart around `γ t₁`: produces an open neighborhood `V ∋ γ t₁` in `ℝⁿ⁺¹`,
a radius `δ > 0`, and a continuous local inverse `σ : ℝⁿ⁺¹ → ℝ` on `V` such that
`V ∩ G⁻¹(y) = γ '' (t₁ - δ, t₁ + δ)` and `γ (σ z) = z` for all `z ∈ V ∩ G⁻¹(y)`. -/
private theorem exists_local_chart_of_unit_curve {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {y : Fin n → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t)
    (hγc1 : ContDiff ℝ 1 γ) (t₁ : ℝ) :
    ∃ (V : Set (Fin (n + 1) → ℝ)) (δ : ℝ) (σ : (Fin (n + 1) → ℝ) → ℝ),
      IsOpen V ∧ γ t₁ ∈ V ∧ 0 < δ ∧ ContinuousOn σ V ∧
      V ∩ {z | G z = y} = γ '' Set.Ioo (t₁ - δ) (t₁ + δ) ∧
      (∀ z ∈ V ∩ {z | G z = y}, σ z ∈ Set.Ioo (t₁ - δ) (t₁ + δ) ∧ γ (σ z) = z) := by
  let J := jacobianMatrix G
  let z₁ := γ t₁
  have hne₁ : Real.cofactorVec (J z₁) ≠ 0 := cofactorVec_ne_zero_of_regular hG hy (hγM t₁)
  let w₁ : Fin (n + 1) → ℝ := Real.unitCofactorField J z₁
  let proj : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ dotProduct (z - z₁) w₁
  have hproj_smooth : ContDiff ℝ (⊤ : ℕ∞) proj := by
    have heq : proj = fun z ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j := by
      ext z; simp [proj, dotProduct]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) j).sub contDiff_const).mul contDiff_const
  let Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (G z - y) (proj z)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Real.snocRow (J z₁) w₁
  have hAdet : A.det ≠ 0 := by
    rw [← Real.dotProduct_cofactorVec (J z₁) w₁]
    simp only [w₁, Real.unitCofactorField_def, hne₁, ↓reduceIte, smul_dotProduct,
      ← Real.euclidNormSq_eq_dotProduct, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (Real.euclidNorm_pos hne₁).ne')
      (Real.euclidNormSq_pos hne₁).ne'
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    refine contDiff_pi.2 fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [Φ] using hproj_smooth
    · simpa [Φ] using ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp hG).sub contDiff_const
  have hΦ_deriv : HasFDerivAt Φ (A.mulVecLin.toContinuousLinearMap) z₁ := by
    have hpi : A.mulVecLin.toContinuousLinearMap =
        ContinuousLinearMap.pi fun i ↦ Fin.lastCases
          (∑ j : Fin (n + 1), w₁ j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j)
          (fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
            ((J z₁).mulVecLin.toContinuousLinearMap)) i := by
      ext v i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [A, Matrix.mulVec, dotProduct, Real.snocRow_last, mul_comm]
      · simp [A, Matrix.mulVec, dotProduct, Real.snocRow_castSucc]
    rw [hpi, hasFDerivAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have heq : (fun z ↦ Φ z (Fin.last n)) =
          fun z ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j := by ext z; simp [Φ, proj, dotProduct]
      rw [heq]
      simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).hasFDerivAt
          (x := z₁)).sub_const (z₁ j)).mul_const (w₁ j)
    · have heq : (fun z ↦ Φ z k.castSucc) = fun z ↦ G z k - y k := by ext z; simp [Φ]
      rw [heq]
      simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp
        z₁ (hasFDerivAt_jacobianMatrix hG z₁)).sub_const (y k)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hAdet
  let e : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    (LinearEquiv.ofLinearMap A.mulVecLin A⁻¹.mulVecLin
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit])
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit]))
      |>.toContinuousLinearEquiv
  have hΦ_strict : HasStrictFDerivAt Φ (e : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) z₁ := by
    have heq : (e : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) =
        A.mulVecLin.toContinuousLinearMap := by ext v i; rfl
    rw [heq]
    exact hΦ_smooth.contDiffAt.hasStrictFDerivAt hΦ_deriv (by simp)
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  let τ : ℝ → ℝ := fun t ↦ proj (γ t)
  have hτ_c1 : ContDiff ℝ 1 τ := (hproj_smooth.of_le (by simp)).comp hγc1
  have hτ'_t₁ : deriv τ t₁ = 1 := by
    have h1 := Real.hasDerivAt_dotProduct ((hγd t₁).sub_const z₁) (hasDerivAt_const t₁ w₁)
    have hww : dotProduct w₁ w₁ = 1 := by
      rw [← Real.euclidNormSq_eq_dotProduct]; exact Real.euclidNormSq_unitCofactorField hne₁
    exact (by simpa [τ, proj, z₁, w₁, J, hww] using h1 : HasDerivAt τ 1 t₁).deriv
  have hτ_pos_ev : ∀ᶠ t in 𝓝 t₁, 0 < deriv τ t :=
    (hτ_c1.continuous_deriv (by simp)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by rw [hτ'_t₁]; norm_num))
  have hγ_src_ev : ∀ᶠ t in 𝓝 t₁, γ t ∈ φ.source :=
    (hγd t₁).continuousAt.eventually
      (φ.open_source.mem_nhds hΦ_strict.mem_toOpenPartialHomeomorph_source)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 (hγ_src_ev.and hτ_pos_ev)
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_prop : ∀ t ∈ Set.Icc (t₁ - δ) (t₁ + δ), γ t ∈ φ.source ∧ 0 < deriv τ t := by
    intro t ht
    refine hr ?_
    rw [Real.dist_eq, abs_lt]
    dsimp only [δ] at ht
    constructor <;> linarith [ht.1, ht.2, hr_pos]
  have hτ_mono : StrictMonoOn τ (Set.Icc (t₁ - δ) (t₁ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hτ_c1.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact (hIcc_prop t (Ioo_subset_Icc_self ht)).2
  let a := τ (t₁ - δ)
  let b := τ (t₁ + δ)
  have hτ0 : τ t₁ = 0 := by simp [τ, proj, z₁]
  have ha_lt_0 : a < 0 := hτ0 ▸ hτ_mono ⟨le_rfl, by linarith [hδ_pos]⟩
    ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩ (by linarith [hδ_pos])
  have h0_lt_b : 0 < b := hτ0 ▸ hτ_mono ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
    ⟨by linarith [hδ_pos], le_rfl⟩ (by linarith [hδ_pos])
  let τSub : Set.Icc (t₁ - δ) (t₁ + δ) → Set.Icc a b := fun t ↦
    ⟨τ t.1, ⟨hτ_mono.monotoneOn ⟨le_rfl, by linarith [hδ_pos]⟩ t.2 t.2.1,
      hτ_mono.monotoneOn t.2 ⟨by linarith [hδ_pos], le_rfl⟩ t.2.2⟩⟩
  have hτSub_bij : Function.Bijective τSub := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hτ_mono.injOn x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by linarith [hδ_pos] : t₁ - δ ≤ t₁ + δ)
      hτ_c1.continuous.continuousOn hs
    exact ⟨⟨t, ht⟩, Subtype.ext hts⟩
  let eτ : Set.Icc (t₁ - δ) (t₁ + δ) ≃ₜ Set.Icc a b :=
    ((hτ_c1.continuous.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective τSub hτSub_bij)
  let V : Set (Fin (n + 1) → ℝ) := φ.source ∩ proj ⁻¹' Set.Ioo a b
  have hV_open : IsOpen V := φ.open_source.inter (isOpen_Ioo.preimage hproj_smooth.continuous)
  have hz₁_V : γ t₁ ∈ V := by
    refine ⟨hΦ_strict.mem_toOpenPartialHomeomorph_source, ?_⟩
    change proj z₁ ∈ Set.Ioo a b
    have h0 : proj z₁ = 0 := by simp [proj]
    rw [h0]; exact ⟨ha_lt_0, h0_lt_b⟩
  let σ : (Fin (n + 1) → ℝ) → ℝ := fun z ↦
    if h : proj z ∈ Set.Icc a b then (eτ.symm ⟨proj z, h⟩).1 else t₁
  have hσ_cont : ContinuousOn σ V := by
    have hsub : V ⊆ proj ⁻¹' Set.Icc a b := fun z hz ↦ Ioo_subset_Icc_self hz.2
    have hcont_sub : Continuous fun z : V ↦
        (eτ.symm ⟨proj z.1, hsub z.2⟩ : Set.Icc (t₁ - δ) (t₁ + δ)).1 :=
      continuous_subtype_val.comp (eτ.symm.continuous.comp
        ((hproj_smooth.continuous.comp continuous_subtype_val).subtype_mk _))
    rw [continuousOn_iff_continuous_domRestrict]
    convert hcont_sub using 1
    ext ⟨z, hz⟩
    have hzcc : proj z ∈ Set.Icc a b := hsub hz
    change (if h : proj z ∈ Set.Icc a b then (eτ.symm ⟨proj z, h⟩).1 else t₁) = _
    simp only [hzcc, ↓reduceDIte]
  have hσ_prop : ∀ z ∈ V ∩ {z | G z = y}, σ z ∈ Set.Ioo (t₁ - δ) (t₁ + δ) ∧ γ (σ z) = z := by
    intro z ⟨⟨hz_src, hz_oo⟩, hz_G⟩
    have hzG : G z = y := hz_G
    have hz_cc : proj z ∈ Set.Icc a b := Ioo_subset_Icc_self hz_oo
    have hσ_eq : σ z = (eτ.symm ⟨proj z, hz_cc⟩).1 := by
      dsimp only [σ]; simp only [hz_cc, ↓reduceDIte]
    let t := σ z
    have ht_cc : t ∈ Set.Icc (t₁ - δ) (t₁ + δ) := by
      dsimp only [t]; rw [hσ_eq]; exact (eτ.symm ⟨proj z, hz_cc⟩).2
    have hτt : τ t = proj z := by
      have happly : τSub (eτ.symm ⟨proj z, hz_cc⟩) = ⟨proj z, hz_cc⟩ :=
        eτ.apply_symm_apply ⟨proj z, hz_cc⟩
      have hval := congrArg Subtype.val happly
      simpa only [t, hσ_eq, τSub] using hval
    have ht_oo : t ∈ Set.Ioo (t₁ - δ) (t₁ + δ) := by
      refine ⟨lt_of_le_of_ne ht_cc.1 fun h ↦ ?_, lt_of_le_of_ne ht_cc.2 fun h ↦ ?_⟩
      · have : τ t = a := by rw [← h]
        linarith [hτt, hz_oo.1]
      · have : τ t = b := by rw [h]
        linarith [hτt, hz_oo.2]
    refine ⟨ht_oo, ?_⟩
    have hΦ_eq : Φ (γ t) = Φ z := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [Φ, Fin.snoc_last]; exact hτt
      · simp only [Φ, Fin.snoc_castSucc, hγM t, hzG]
    have hφ_eq : φ (γ t) = φ z := by
      simpa [φ, hΦ_strict.toOpenPartialHomeomorph_coe] using hΦ_eq
    exact φ.injOn (hIcc_prop t ht_cc).1 hz_src hφ_eq
  refine ⟨V, δ, σ, hV_open, hz₁_V, hδ_pos, hσ_cont, ?_, hσ_prop⟩
  ext z
  constructor
  · intro hz; exact ⟨σ z, (hσ_prop z hz).1, (hσ_prop z hz).2⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨(hIcc_prop t (Ioo_subset_Icc_self ht)).1, ?_⟩, hγM t⟩
    change τ t ∈ Set.Ioo a b
    exact ⟨hτ_mono ⟨le_rfl, by linarith [hδ_pos]⟩ (Ioo_subset_Icc_self ht) ht.1,
      hτ_mono (Ioo_subset_Icc_self ht) ⟨by linarith [hδ_pos], le_rfl⟩ ht.2⟩

/-- Path lifting of a continuous curve `α : [0, 1] → range γ` along a global unit-speed integral
curve `γ`. -/
private theorem exists_continuous_lift_of_unit_curve {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t)
    (hγc1 : ContDiff ℝ 1 γ)
    {α : ℝ → Fin (n + 1) → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 1))
    (hα_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, α s ∈ Set.range γ) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Set.Icc 0 1) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, γ (τ s) = α s := by
  let S : Set ℝ :=
    {u ∈ Set.Icc (0 : ℝ) 1 |
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Set.Icc 0 u) ∧ ∀ s ∈ Set.Icc (0 : ℝ) u, γ (τ s) = α s}
  have h0S : (0 : ℝ) ∈ S := by
    obtain ⟨t₀, ht₀⟩ := hα_mem 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ t₀, continuousOn_const, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1, ht₀]⟩
  have hSbdd : BddAbove S := ⟨1, fun u hu ↦ hu.1.2⟩
  let uStar : ℝ := sSup S
  have huStar_mem : uStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hSbdd h0S, csSup_le ⟨0, h0S⟩ fun u hu ↦ hu.1.2⟩
  obtain ⟨tStar, htStar⟩ := hα_mem uStar huStar_mem
  obtain ⟨V, δ, σ, hV_open, hγtStar_V, _, hσ_cont, _, hσ_prop⟩ :=
    exists_local_chart_of_unit_curve hG hy hγM hγd hγc1 tStar
  have hα_nhds : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] uStar, α s ∈ V :=
    (hα_cont uStar huStar_mem).eventually (hV_open.mem_nhds (htStar ▸ hγtStar_V))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hα_nhds
  obtain ⟨η, hη_pos, hη⟩ := hα_nhds
  obtain ⟨u₀, hu₀S, hu₀_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self uStar hη_pos)
  have hu₀_le : u₀ ≤ uStar := le_csSup hSbdd hu₀S
  obtain ⟨hu₀_cc, τ₀, hτ₀_cont, hτ₀_lift⟩ := hu₀S
  have hαu₀_V : α u₀ ∈ V :=
    hη (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hu₀_cc
  have hαu₀_G : G (α u₀) = y := by obtain ⟨t, ht⟩ := hα_mem u₀ hu₀_cc; exact ht ▸ hγM t
  have hσ_eq : γ (σ (α u₀)) = α u₀ := (hσ_prop (α u₀) ⟨hαu₀_V, hαu₀_G⟩).2
  let p : ℝ := τ₀ u₀ - σ (α u₀)
  have hper : ∀ t, γ (t + p) = γ t :=
    periodic_of_integral_curve_eq hG hy hγM hγd (hσ_eq.trans (hτ₀_lift u₀ ⟨hu₀_cc.1, le_rfl⟩).symm)
  let u₁ : ℝ := min 1 (uStar + η / 2)
  have hu₀_le_u₁ : u₀ ≤ u₁ := le_min hu₀_cc.2 (by linarith)
  have hu₁_cc : u₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hu₀_cc.1 hu₀_le_u₁, min_le_left _ _⟩
  have hsub_V : ∀ s ∈ Set.Icc u₀ u₁, α s ∈ V ∧ G (α s) = y := by
    intro s hs
    have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hu₀_cc.1 hs.1, le_trans hs.2 (min_le_left _ _)⟩
    have hs_dist : dist s uStar < η := by
      rw [Real.dist_eq, abs_lt]
      have : u₁ ≤ uStar + η / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2, hη_pos]
    exact ⟨hη hs_dist hs_cc, by obtain ⟨t, ht⟩ := hα_mem s hs_cc; exact ht ▸ hγM t⟩
  let τ : ℝ → ℝ := fun s ↦ if s ≤ u₀ then τ₀ s else σ (α s) + p
  have hτ_right_eq : ∀ s ∈ Set.Icc u₀ u₁, τ s = σ (α s) + p := fun s hs ↦ by
    by_cases hle : s ≤ u₀
    · rw [le_antisymm hle hs.1]; simp [τ, p]
    · simp [τ, hle]
  have hτ_cont : ContinuousOn τ (Set.Icc 0 u₁) := by
    rw [← Set.Icc_union_Icc_eq_Icc hu₀_cc.1 hu₀_le_u₁]
    refine (hτ₀_cont.congr fun s hs ↦ by simp [τ, hs.2]).union_of_isClosed ?_
      isClosed_Icc isClosed_Icc
    have hsub_Icc : Set.Icc u₀ u₁ ⊆ Set.Icc (0 : ℝ) 1 :=
      fun s hs ↦ ⟨le_trans hu₀_cc.1 hs.1, le_trans hs.2 (min_le_left _ _)⟩
    exact ((hσ_cont.comp (hα_cont.mono hsub_Icc)
      fun s hs ↦ (hsub_V s hs).1).add continuousOn_const).congr hτ_right_eq
  have hτ_lift : ∀ s ∈ Set.Icc (0 : ℝ) u₁, γ (τ s) = α s := fun s hs ↦ by
    by_cases hle : s ≤ u₀
    · simp only [τ, hle, ↓reduceIte]; exact hτ₀_lift s ⟨hs.1, hle⟩
    · rw [hτ_right_eq s ⟨le_of_not_ge hle, hs.2⟩, hper]
      exact (hσ_prop (α s) (hsub_V s ⟨le_of_not_ge hle, hs.2⟩)).2
  have hu₁_le : u₁ ≤ uStar := le_csSup hSbdd ⟨hu₁_cc, τ, hτ_cont, hτ_lift⟩
  have hu₁_eq_one : u₁ = 1 := by
    rcases le_total 1 (uStar + η / 2) with h | h
    · exact min_eq_left h
    · exfalso; have hmin : u₁ = uStar + η / 2 := min_eq_right h; linarith [hu₁_le, hη_pos]
  rw [hu₁_eq_one] at hτ_cont hτ_lift
  exact ⟨τ, hτ_cont, hτ_lift⟩

/-! ### Section 4: Lemma 3.1 (Khovanskii–Rolle Lemma) -/

private theorem hasDerivAt_comp_unit_curve {n : ℕ} {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {y : Fin n → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ g (γ s))
      ((Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t))))⁻¹ * rolleDet G g (γ t)) t := by
  have hcomp : HasDerivAt (g ∘ γ)
      (fderiv ℝ g (γ t) (Real.unitCofactorField (jacobianMatrix G) (γ t))) t :=
    (hg.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t)
  have hne : Real.cofactorVec (jacobianMatrix G (γ t)) ≠ 0 :=
    cofactorVec_ne_zero_of_regular hG hy (hγM t)
  have hval : fderiv ℝ g (γ t) (Real.unitCofactorField (jacobianMatrix G) (γ t)) =
      (Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t))))⁻¹ * rolleDet G g (γ t) := by
    rw [Real.unitCofactorField_def, ite_eq_right_iff.2 (fun h ↦ absurd h hne), map_smul,
      smul_eq_mul, fderiv_apply_eq_dotProduct_gradientVec, ← rolleDet_eq_dotProduct_cofactorVec]
  simpa [Function.comp_def, hval] using hcomp

private theorem deriv_mul_neg_of_consecutive_zeros {h : ℝ → ℝ} {t₁ t₂ d₁ d₂ : ℝ}
    (ht : t₁ < t₂) (hcont : ContinuousOn h (Set.Icc t₁ t₂))
    (h1 : h t₁ = 0) (h2 : h t₂ = 0)
    (hno : ∀ t ∈ Set.Ioo t₁ t₂, h t ≠ 0)
    (hd1 : HasDerivAt h d₁ t₁) (hd2 : HasDerivAt h d₂ t₂)
    (hd1_ne : d₁ ≠ 0) (hd2_ne : d₂ ≠ 0) :
    d₁ * d₂ < 0 := by
  have hpos_case : ∀ {f : ℝ → ℝ} {e₁ e₂ : ℝ},
      ContinuousOn f (Set.Icc t₁ t₂) → f t₁ = 0 → f t₂ = 0 →
      (∀ t ∈ Set.Ioo t₁ t₂, f t ≠ 0) →
      HasDerivAt f e₁ t₁ → HasDerivAt f e₂ t₂ → 0 < e₁ → 0 < e₂ → False := by
    intro f e₁ e₂ hfcont hf1 hf2 hfno hfe1 hfe2 he1 he2
    have hev1 : ∀ᶠ s in 𝓝[≠] t₁, 0 < slope f t₁ s :=
      (hasDerivAt_iff_tendsto_slope.1 hfe1).eventually (isOpen_Ioi.mem_nhds he1)
    have hev2 : ∀ᶠ s in 𝓝[≠] t₂, 0 < slope f t₂ s :=
      (hasDerivAt_iff_tendsto_slope.1 hfe2).eventually (isOpen_Ioi.mem_nhds he2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1 hev2
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev1
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev2
    let ε₁ := min (δ₁ / 2) ((t₂ - t₁) / 4)
    let ε₂ := min (δ₂ / 2) ((t₂ - t₁) / 4)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hδ₁_pos) (by linarith)
    have hε₂_pos : 0 < ε₂ := lt_min (half_pos hδ₂_pos) (by linarith)
    let s₁ := t₁ + ε₁
    let s₂ := t₂ - ε₂
    have hs₁_lt_s₂ : s₁ < s₂ := by
      have : ε₁ ≤ (t₂ - t₁) / 4 := min_le_right _ _
      have : ε₂ ≤ (t₂ - t₁) / 4 := min_le_right _ _
      linarith
    have hfs₁_pos : 0 < f s₁ := by
      have hd : dist s₁ t₁ < δ₁ := by
        rw [Real.dist_eq, show s₁ - t₁ = ε₁ by ring, abs_of_pos hε₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
      have hsl := hδ₁ hd (ne_of_gt (by linarith [hε₁_pos] : t₁ < s₁))
      rw [slope_def_field, hf1, sub_zero, show s₁ - t₁ = ε₁ by ring] at hsl
      exact (div_pos_iff_of_pos_right hε₁_pos).1 hsl
    have hfs₂_neg : f s₂ < 0 := by
      have hd : dist s₂ t₂ < δ₂ := by
        rw [Real.dist_eq, show s₂ - t₂ = -ε₂ by ring, abs_neg, abs_of_pos hε₂_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₂_pos)
      have hsl := hδ₂ hd (ne_of_lt (by linarith [hε₂_pos] : s₂ < t₂))
      rw [slope_def_field, hf2, sub_zero, show s₂ - t₂ = -ε₂ by ring] at hsl
      have hmul := mul_neg_of_pos_of_neg hsl (neg_neg_of_pos hε₂_pos)
      rwa [div_mul_cancel₀ _ (neg_ne_zero.2 hε₂_pos.ne')] at hmul
    have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc t₁ t₂ := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨s, hs_cc, hfs⟩ := intermediate_value_Icc' hs₁_lt_s₂.le (hfcont.mono hsub)
      ⟨hfs₂_neg.le, hfs₁_pos.le⟩
    exact hfno s ⟨by linarith [hs_cc.1], by linarith [hs_cc.2]⟩ hfs
  rcases lt_or_gt_of_ne hd1_ne with hd1_neg | hd1_pos <;>
    rcases lt_or_gt_of_ne hd2_ne with hd2_neg | hd2_pos
  · exact absurd (hpos_case hcont.neg (by simp [h1]) (by simp [h2])
      (fun t ht ↦ neg_ne_zero.2 (hno t ht)) hd1.neg hd2.neg
      (neg_pos.2 hd1_neg) (neg_pos.2 hd2_neg)) False.elim
  · exact mul_neg_of_neg_of_pos hd1_neg hd2_pos
  · exact mul_neg_of_pos_of_neg hd1_pos hd2_neg
  · exact absurd (hpos_case hcont h1 h2 hno hd1 hd2 hd1_pos hd2_pos) False.elim

/-- **Khovanskii–Rolle Lemma.** For any two distinct consecutive non-degenerate roots `a, b` of
`g|_C` joined by an arc `C₀ ⊆ C = G⁻¹(y)`, the Rolle determinant is non-zero at `a` and `b`, takes
values of opposite signs at `a` and `b`, and vanishes at an interior point of `C₀`. -/
theorem khovanskii_rolle_lemma {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    {g : (Fin (n + 1) → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hnd : AllRootsNondegenerateOn G y g)
    {a b : Fin (n + 1) → ℝ} {C₀ : Set (Fin (n + 1) → ℝ)}
    (hcons : AreConsecutiveRoots G y g a b C₀) :
    rolleDet G g a ≠ 0 ∧ rolleDet G g b ≠ 0 ∧
      rolleDet G g a * rolleDet G g b < 0 ∧
      ∃ c ∈ C₀, c ≠ a ∧ c ≠ b ∧ rolleDet G g c = 0 := by
  obtain ⟨_, haM, hbM, hga, hgb, ⟨α, hα_cont, hα_inj, hα0, hα1, hα_img, hC₀_sub⟩, hno⟩ := hcons
  have haG : G a = y := haM
  have hbG : G b = y := hbM
  have hda_ne : rolleDet G g a ≠ 0 :=
    (rolleDet_ne_zero_iff_nondegenerate_on_ker (hy a haG)).2 (hnd a haG hga)
  have hdb_ne : rolleDet G g b ≠ 0 :=
    (rolleDet_ne_zero_iff_nondegenerate_on_ker (hy b hbG)).2 (hnd b hbG hgb)
  obtain ⟨γ, _, hγM, hγd, hγc1, hγrange⟩ := Real.exists_global_unit_curve hG
    (hasFDerivAt_jacobianMatrix hG) (contDiff_jacobianMatrix_entry hG)
    (fun z hz ↦ cofactorVec_ne_zero_of_regular hG hy hz) haG
  have hC₀_range : C₀ ⊆ Set.range γ := by
    rw [hγrange]
    exact (hα_img ▸ isPreconnected_Icc.image α hα_cont).subset_connectedComponentIn
      (hα_img ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, hα0⟩) hC₀_sub
  obtain ⟨τ, hτ_cont, hτ_lift⟩ := exists_continuous_lift_of_unit_curve hG hy hγM hγd hγc1 hα_cont
    fun s hs ↦ hC₀_range (hα_img ▸ ⟨s, hs, rfl⟩)
  have hτ_ne : τ 0 ≠ τ 1 := fun h ↦ by
    have h01 : (0 : ℝ) = 1 := hα_inj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (by rw [← hτ_lift 0 ⟨le_rfl, zero_le_one⟩, ← hτ_lift 1 ⟨zero_le_one, le_rfl⟩, h])
    norm_num at h01
  have hof_s : ∀ {s : ℝ} {t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → τ s = t → s ≠ 0 → s ≠ 1 →
      γ t ∈ C₀ ∧ γ t ≠ a ∧ γ t ≠ b ∧ g (γ t) ≠ 0 := by
    intro s t hs hτs hs0 hs1
    have hγt_eq : γ t = α s := by rw [← hτs, hτ_lift s hs]
    have hγt_C₀ : γ t ∈ C₀ := by rw [hγt_eq, ← hα_img]; exact ⟨s, hs, rfl⟩
    have hγt_a : γ t ≠ a := fun h ↦ hs0 (hα_inj hs ⟨le_rfl, zero_le_one⟩ (hγt_eq ▸ hα0 ▸ h))
    have hγt_b : γ t ≠ b := fun h ↦ hs1 (hα_inj hs ⟨zero_le_one, le_rfl⟩ (hγt_eq ▸ hα1 ▸ h))
    exact ⟨hγt_C₀, hγt_a, hγt_b, hno (γ t) hγt_C₀ hγt_a hγt_b⟩
  have hparam : ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      ((γ t₁ = a ∧ γ t₂ = b) ∨ (γ t₁ = b ∧ γ t₂ = a)) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, γ t ∈ C₀ ∧ γ t ≠ a ∧ γ t ≠ b ∧ g (γ t) ≠ 0) := by
    rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
    · refine ⟨τ 0, τ 1, hlt, Or.inl ⟨by rw [hτ_lift 0 ⟨le_rfl, zero_le_one⟩, hα0],
        by rw [hτ_lift 1 ⟨zero_le_one, le_rfl⟩, hα1]⟩, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, hτs⟩ := intermediate_value_Icc zero_le_one hτ_cont (Ioo_subset_Icc_self ht)
      exact hof_s hs hτs (fun h ↦ by rw [h] at hτs; linarith [ht.1])
        (fun h ↦ by rw [h] at hτs; linarith [ht.2])
    · refine ⟨τ 1, τ 0, hgt, Or.inr ⟨by rw [hτ_lift 1 ⟨zero_le_one, le_rfl⟩, hα1],
        by rw [hτ_lift 0 ⟨le_rfl, zero_le_one⟩, hα0]⟩, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, hτs⟩ := intermediate_value_Icc' zero_le_one hτ_cont (Ioo_subset_Icc_self ht)
      exact hof_s hs hτs (fun h ↦ by rw [h] at hτs; linarith [ht.2])
        (fun h ↦ by rw [h] at hτs; linarith [ht.1])
  obtain ⟨t₁, t₂, ht₁₂, hend, hint⟩ := hparam
  have ht1_g : g (γ t₁) = 0 := by rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, hga, hgb]
  have ht2_g : g (γ t₂) = 0 := by rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, hga, hgb]
  have hd1_ne : rolleDet G g (γ t₁) ≠ 0 := by
    rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, hda_ne, hdb_ne]
  have hd2_ne : rolleDet G g (γ t₂) ≠ 0 := by
    rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, hda_ne, hdb_ne]
  have hc1_pos : 0 < (Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t₁))))⁻¹ :=
    inv_pos.2 (Real.euclidNorm_pos (cofactorVec_ne_zero_of_regular hG hy (hγM t₁)))
  have hc2_pos : 0 < (Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t₂))))⁻¹ :=
    inv_pos.2 (Real.euclidNorm_pos (cofactorVec_ne_zero_of_regular hG hy (hγM t₂)))
  have hmul_deriv := deriv_mul_neg_of_consecutive_zeros ht₁₂
    (hg.continuous.comp hγc1.continuous).continuousOn ht1_g ht2_g
    (fun t ht ↦ (hint t ht).2.2.2) (hasDerivAt_comp_unit_curve hG hy hg hγM hγd t₁)
    (hasDerivAt_comp_unit_curve hG hy hg hγM hγd t₂)
    (mul_ne_zero hc1_pos.ne' hd1_ne) (mul_ne_zero hc2_pos.ne' hd2_ne)
  have hmul_t : rolleDet G g (γ t₁) * rolleDet G g (γ t₂) < 0 := by
    have hc_pos : 0 < (Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t₁))))⁻¹ *
        (Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t₂))))⁻¹ := mul_pos hc1_pos hc2_pos
    have hrearr : ((Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t₁))))⁻¹ *
        (Real.euclidNorm (Real.cofactorVec (jacobianMatrix G (γ t₂))))⁻¹) *
        (rolleDet G g (γ t₁) * rolleDet G g (γ t₂)) < 0 := by linarith
    exact (mul_neg_iff.1 hrearr).resolve_right (fun h ↦ not_lt_of_gt hc_pos h.1) |>.2
  have hmul_ab : rolleDet G g a * rolleDet G g b < 0 := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at hmul_t
    · rw [h1, h2, mul_comm] at hmul_t; exact hmul_t
  have hdet_cont : Continuous fun t ↦ rolleDet G g (γ t) :=
    (continuous_rolleDet hG hg).comp hγc1.continuous
  obtain ⟨tStar, htStar_cc, htStar_zero⟩ : ∃ t ∈ Set.Icc t₁ t₂, rolleDet G g (γ t) = 0 := by
    rcases mul_neg_iff.1 hmul_t with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact intermediate_value_Icc' ht₁₂.le hdet_cont.continuousOn ⟨hneg.le, hpos.le⟩
    · exact intermediate_value_Icc ht₁₂.le hdet_cont.continuousOn ⟨hneg.le, hpos.le⟩
  have htStar_oo : tStar ∈ Set.Ioo t₁ t₂ :=
    ⟨lt_of_le_of_ne htStar_cc.1 fun h ↦ hd1_ne (h ▸ htStar_zero),
      lt_of_le_of_ne htStar_cc.2 fun h ↦ hd2_ne (h ▸ htStar_zero)⟩
  obtain ⟨hc_C₀, hc_a, hc_b, _⟩ := hint tStar htStar_oo
  exact ⟨hda_ne, hdb_ne, hmul_ab, γ tStar, hc_C₀, hc_a, hc_b, htStar_zero⟩

/-! ### Section 5: Compact Regular 1-Manifolds -/

private theorem exists_minimal_period_of_not_injective {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t)
    (hnot_inj : ¬ Function.Injective γ) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧ Set.InjOn γ (Set.Ico 0 T) ∧
      γ '' Set.Ico 0 T = Set.range γ := by
  let S : Set ℝ := {p : ℝ | 0 < p ∧ γ p = γ 0}
  have hS_ne : S.Nonempty := by
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b - a, sub_pos.2 hlt, by simpa using periodic_of_integral_curve_eq hG hy hγM hγd hab 0⟩
    · exact ⟨a - b, sub_pos.2 hgt,
        by simpa using periodic_of_integral_curve_eq hG hy hγM hγd hab.symm 0⟩
  have hγ'0_ne : Real.unitCofactorField (jacobianMatrix G) (γ 0) ≠ 0 := fun h0 ↦ by
    have hsq := Real.euclidNormSq_unitCofactorField (cofactorVec_ne_zero_of_regular hG hy (hγM 0))
    rw [h0] at hsq; simp [Real.euclidNormSq_def] at hsq
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - γ 0)) (𝓝[≠] 0)
      (𝓝 (Real.unitCofactorField (jacobianMatrix G) (γ 0))) := by
    simpa [slope_def_module, sub_zero] using (hγd 0).tendsto_slope_zero
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (γ t - γ 0) ≠ 0 :=
    hslope.eventually (isOpen_ne.mem_nhds hγ'0_ne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hS_lb : ∀ p ∈ S, δ ≤ p := fun p ⟨hp_pos, hp_eq⟩ ↦ by
    by_contra hlt; push Not at hlt
    have hne0 := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hp_pos]; exact hlt) hp_pos.ne'
    simp [hp_eq] at hne0
  let T : ℝ := sInf S
  have hT_pos : 0 < T := lt_of_lt_of_le hδpos (le_csInf hS_ne hS_lb)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγd t).continuousAt
  have hγT : γ T = γ 0 := by
    have hclosed : IsClosed {p : ℝ | δ ≤ p ∧ γ p = γ 0} :=
      isClosed_Ici.inter (isClosed_eq hγ_cont continuous_const)
    have hsub : S ⊆ {p : ℝ | δ ≤ p ∧ γ p = γ 0} := fun p hp ↦ ⟨hS_lb p hp, hp.2⟩
    exact (closure_minimal hsub hclosed (csInf_mem_closure hS_ne ⟨0, fun p hp ↦ hp.1.le⟩)).2
  have hT_per : ∀ t, γ (t + T) = γ t := by
    simpa [sub_zero] using periodic_of_integral_curve_eq hG hy hγM hγd hγT.symm
  have hT_zmul : ∀ (k : ℤ) (t : ℝ), γ (t + k * T) = γ t := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
      intro t; push_cast
      rw [show t + ((m : ℝ) + 1) * T = (t + (m : ℝ) * T) + T by ring, hT_per]
      simpa using ih t
    | pred m ih =>
      intro t; push_cast
      rw [← hT_per (t + (-(m : ℝ) - 1) * T),
        show t + (-(m : ℝ) - 1) * T + T = t + (-(m : ℝ)) * T by ring]
      simpa using ih t
  refine ⟨T, hT_pos, hT_per, ?_, ?_⟩
  · intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : T ≤ b - a := csInf_le ⟨0, fun p hp ↦ hp.1.le⟩
        ⟨sub_pos.2 hlt, by simpa using periodic_of_integral_curve_eq hG hy hγM hγd hab 0⟩
      linarith [ha.1, hb.2]
    · have hle : T ≤ a - b := csInf_le ⟨0, fun p hp ↦ hp.1.le⟩
        ⟨sub_pos.2 hgt, by simpa using periodic_of_integral_curve_eq hG hy hγM hγd hab.symm 0⟩
      linarith [hb.1, ha.2]
  · apply Set.Subset.antisymm (Set.image_subset_range γ (Set.Ico 0 T))
    rintro z ⟨t, rfl⟩
    let k : ℤ := ⌊t / T⌋
    let s : ℝ := t - k * T
    refine ⟨s, ⟨by linarith [(le_div_iff₀ hT_pos).1 (Int.floor_le (t / T))],
      by linarith [(div_lt_iff₀ hT_pos).1 (Int.lt_floor_add_one (t / T))]⟩, ?_⟩
    rw [show t = s + k * T by dsimp only [s]; ring, hT_zmul]

private theorem exists_open_inter_eq_connectedComponentIn {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {z₀ : Fin (n + 1) → ℝ} (hz₀ : G z₀ = y) :
    ∃ U : Set (Fin (n + 1) → ℝ), IsOpen U ∧
      U ∩ {z | G z = y} = connectedComponentIn {z | G z = y} z₀ := by
  obtain ⟨γ, _, hγM, hγd, hγc1, hγrange⟩ := Real.exists_global_unit_curve hG
    (hasFDerivAt_jacobianMatrix hG) (contDiff_jacobianMatrix_entry hG)
    (fun z hz ↦ cofactorVec_ne_zero_of_regular hG hy hz) hz₀
  have hloc : ∀ t : ℝ, ∃ V : Set (Fin (n + 1) → ℝ),
      IsOpen V ∧ γ t ∈ V ∧ V ∩ {z | G z = y} ⊆ Set.range γ := fun t ↦ by
    obtain ⟨V, _, _, hV_open, hγt_V, _, _, hV_eq, _⟩ :=
      exists_local_chart_of_unit_curve hG hy hγM hγd hγc1 t
    exact ⟨V, hV_open, hγt_V, hV_eq.symm ▸ Set.image_subset_range γ _⟩
  choose V hV_open hγ_V hV_sub using hloc
  refine ⟨⋃ t : ℝ, V t, isOpen_iUnion hV_open, ?_⟩
  rw [← hγrange]
  ext z
  constructor
  · rintro ⟨hzU, hzM⟩; obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hzU; exact hV_sub t ⟨hzt, hzM⟩
  · rintro ⟨t, rfl⟩; exact ⟨Set.mem_iUnion.2 ⟨t, hγ_V t⟩, hγM t⟩

/-- Every connected component of a compact regular 1-manifold `G⁻¹(y)` is parameterized by a
periodic global unit-speed integral curve with minimal period `T > 0`. -/
theorem exists_periodic_unit_curve_of_isCompact {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    (hC : IsCompact {z | G z = y})
    {z₀ : Fin (n + 1) → ℝ} (hz₀ : G z₀ = y) :
    ∃ (γ : ℝ → Fin (n + 1) → ℝ) (T : ℝ),
      0 < T ∧ γ 0 = z₀ ∧ (∀ t, G (γ t) = y) ∧
      (∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t) ∧
      ContDiff ℝ 1 γ ∧ (∀ t, γ (t + T) = γ t) ∧ Set.InjOn γ (Set.Ico 0 T) ∧
      γ '' Set.Ico 0 T = connectedComponentIn {z | G z = y} z₀ := by
  let C : Set (Fin (n + 1) → ℝ) := {z | G z = y}
  obtain ⟨γ, hγ0, hγM, hγd, hγc1, hγrange⟩ := Real.exists_global_unit_curve hG
    (hasFDerivAt_jacobianMatrix hG) (contDiff_jacobianMatrix_entry hG)
    (fun z hz ↦ cofactorVec_ne_zero_of_regular hG hy hz) hz₀
  have hcomp_closed : IsClosed (Set.range γ) := by
    have hother : ∀ z ∈ C \ Set.range γ, ∃ U : Set (Fin (n + 1) → ℝ),
        IsOpen U ∧ z ∈ U ∧ U ∩ C ⊆ C \ Set.range γ := by
      intro z ⟨hzC, hz_not⟩
      obtain ⟨U, hU_open, hU_eq⟩ := exists_open_inter_eq_connectedComponentIn hG hy hzC
      refine ⟨U, hU_open, (hU_eq.symm ▸ mem_connectedComponentIn hzC).1, ?_⟩
      rw [hU_eq]
      intro w hw
      refine ⟨connectedComponentIn_subset C z hw, fun hw_rng ↦ hz_not ?_⟩
      rw [hγrange] at hw_rng ⊢
      rw [← (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw_rng).symm]
      exact mem_connectedComponentIn hzC
    choose U hU_open hU_mem hU_sub using hother
    let W := ⋃ z, ⋃ (hz : z ∈ C \ Set.range γ), U z hz
    have hW_open : IsOpen W := isOpen_iUnion fun z ↦ isOpen_iUnion fun hz ↦ hU_open z hz
    have hEq : Set.range γ = C \ W := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨hγM t, fun hW ↦ ?_⟩
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 hW
        exact (hU_sub w hw ⟨hzw, hγM t⟩).2 ⟨t, rfl⟩
      · rintro ⟨hzC, hzW⟩
        by_contra hz_not
        exact hzW (Set.mem_iUnion₂.2 ⟨z, ⟨hzC, hz_not⟩, hU_mem z ⟨hzC, hz_not⟩⟩)
    rw [hEq]
    exact (isClosed_eq hG.continuous continuous_const).sdiff hW_open
  have hrange_compact : IsCompact (Set.range γ) :=
    hC.of_isClosed_subset hcomp_closed (by rintro _ ⟨t, rfl⟩; exact hγM t)
  have hnot_inj : ¬ Function.Injective γ := fun hinj ↦ by
    obtain ⟨zStar, ⟨tStar, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
      hrange_compact.tendsto_subseq (x := fun k : ℕ ↦ γ (k : ℝ)) fun k ↦ ⟨(k : ℝ), rfl⟩
    obtain ⟨V, δ, _, hV_open, hγtStar_V, _, _, hV_eq, _⟩ :=
      exists_local_chart_of_unit_curve hG hy hγM hγd hγc1 tStar
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hφ_lim.eventually (hV_open.mem_nhds hγtStar_V))
    obtain ⟨M, hM⟩ := exists_nat_gt (tStar + δ)
    let k := max N M
    have hk_V : γ (φ k : ℝ) ∈ V ∩ C := ⟨hN k (le_max_left N M), hγM _⟩
    rw [hV_eq] at hk_V
    obtain ⟨s, hs_oo, hs_eq⟩ := hk_V
    have hEq_nat : s = (φ k : ℝ) := hinj hs_eq
    have hle_phi : (M : ℝ) ≤ (φ k : ℝ) := by
      exact_mod_cast le_trans (le_max_right N M) (hφ_mono.id_le k)
    linarith [hs_oo.2, hM, hEq_nat, hle_phi]
  obtain ⟨T, hT_pos, hT_per, hT_inj, hT_img⟩ :=
    exists_minimal_period_of_not_injective hG hy hγM hγd hnot_inj
  exact ⟨γ, T, hT_pos, hγ0, hγM, hγd, hγc1, hT_per, hT_inj, hT_img.trans hγrange⟩

/-- A compact regular 1-manifold `G⁻¹(y)` has finitely many connected components. -/
theorem finite_connectedComponents_of_isCompact {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    (hC : IsCompact {z | G z = y}) :
    ((fun z ↦ connectedComponentIn {w | G w = y} z) '' {w | G w = y}).Finite := by
  let C : Set (Fin (n + 1) → ℝ) := {w | G w = y}
  choose U hU_open hU_eq using fun z : C ↦ exists_open_inter_eq_connectedComponentIn hG hy z.2
  have hsub : C ⊆ ⋃ z : C, U z := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, (hU_eq ⟨x, hx⟩).symm ▸ mem_connectedComponentIn hx |>.1⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover U hU_open hsub
  refine (F.finite_toSet.image fun z : C ↦ connectedComponentIn C z.1).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.1 (hF hx)
  exact ⟨z, hzF, connectedComponentIn_eq (hU_eq z ▸ ⟨hxz, hx⟩)⟩

/-! ### Section 6: Corollary 3.2 -/

private theorem finite_zeros_on_Icc_of_hasDerivAt_ne_zero {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hnd : ∀ t ∈ Set.Icc a b, f t = 0 → ∃ d : ℝ, HasDerivAt f d t ∧ d ≠ 0) :
    {t ∈ Set.Icc a b | f t = 0}.Finite := by
  by_contra hinf
  have : Infinite {t ∈ Set.Icc a b | f t = 0} := Set.Infinite.to_subtype hinf
  let u := Infinite.natEmbedding {t ∈ Set.Icc a b | f t = 0}
  have hu_inj : Function.Injective u := u.injective
  obtain ⟨t₀, ht₀_cc, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k ↦ (u k).1) fun k ↦ (u k).2.1
  have hft₀ : f t₀ = 0 := by
    have hlim : Tendsto (fun k ↦ f (u (φ k)).1) atTop (𝓝 (f t₀)) :=
      (hcont t₀ ht₀_cc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hφ_lim (Filter.Eventually.of_forall fun k ↦ (u (φ k)).2.1))
    rw [show (fun k ↦ f (u (φ k)).1) = fun _ ↦ 0 from funext fun k ↦ (u (φ k)).2.2] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨d, hd, hd_ne⟩ := hnd t₀ ht₀_cc hft₀
  have hev_ne : ∀ᶠ t in 𝓝[≠] t₀, slope f t₀ t ≠ 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (isOpen_ne.mem_nhds hd_ne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_ne
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hφ_lim.eventually (Metric.ball_mem_nhds t₀ hδ_pos))
  have hne_both : (u (φ N)).1 ≠ t₀ ∨ (u (φ (N + 1))).1 ≠ t₀ := by
    by_contra h; push Not at h
    have : N = N + 1 := hφ_mono.injective (hu_inj (Subtype.ext (h.1.trans h.2.symm)))
    omega
  rcases hne_both with hne | hne
  · have := hδ (hN N le_rfl) hne
    simp [slope_def_field, (u (φ N)).2.2, hft₀] at this
  · have := hδ (hN (N + 1) (Nat.le_succ N)) hne
    simp [slope_def_field, (u (φ (N + 1))).2.2, hft₀] at this

private theorem no_single_simple_zero_on_period {f : ℝ → ℝ} {T r₀ d : ℝ}
    (hcont : Continuous f) (hfT : f T = f 0) (hf0_ne : f 0 ≠ 0)
    (hr₀_oo : r₀ ∈ Set.Ioo 0 T) (hr₀_zero : f r₀ = 0)
    (hno : ∀ t ∈ Set.Icc 0 T, t ≠ r₀ → f t ≠ 0)
    (hd : HasDerivAt f d r₀) (hd_ne : d ≠ 0) : False := by
  have hpos_case : ∀ {h : ℝ → ℝ} {e : ℝ}, Continuous h → h T = h 0 → 0 < h 0 →
      h r₀ = 0 → (∀ t ∈ Set.Icc 0 T, t ≠ r₀ → h t ≠ 0) → HasDerivAt h e r₀ → e ≠ 0 → False := by
    intro h e hh_cont hhT hh0 hhr₀ hhno hhd hhe
    have hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ h t := fun t ht ↦ by
      by_contra hneg; push Not at hneg
      rcases lt_trichotomy t r₀ with hlt | rfl | hgt
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht.1 hh_cont.continuousOn ⟨hneg.le, hh0.le⟩
        exact hhno u ⟨hu.1, le_trans hu.2 (le_trans hlt.le hr₀_oo.2.le)⟩ (by linarith [hu.2]) hu0
      · linarith [hhr₀]
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht.2 hh_cont.continuousOn
          ⟨hneg.le, by rw [hhT]; exact hh0.le⟩
        exact hhno u ⟨le_trans (le_trans hr₀_oo.1.le hgt.le) hu.1, hu.2⟩ (by linarith [hu.1]) hu0
    have hmin : IsLocalMin h r₀ := by
      filter_upwards [Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr₀_oo) Ioo_subset_Icc_self]
        with t ht
      rw [hhr₀]; exact hnonneg t ht
    exact hhe (hhd.deriv ▸ hmin.deriv_eq_zero)
  rcases lt_or_gt_of_ne hf0_ne with hneg | hpos
  · exact hpos_case hcont.neg (by simp [hfT]) (neg_pos.2 hneg) (by simp [hr₀_zero])
      (fun t ht hne ↦ neg_ne_zero.2 (hno t ht hne)) hd.neg (neg_ne_zero.2 hd_ne)
  · exact hpos_case hcont hfT hpos hr₀_zero hno hd hd_ne

private theorem injOn_Icc_of_periodic_unit_curve {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    {γ : ℝ → Fin (n + 1) → ℝ} {T a b : ℝ}
    (hT_pos : 0 < T) (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t)
    (hT_inj : Set.InjOn γ (Set.Ico 0 T)) (hspan : b - a < T) :
    Set.InjOn γ (Set.Icc a b) := by
  intro u hu v hv huv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : γ (v - u) = γ 0 := by
      simpa using periodic_of_integral_curve_eq hG hy hγM hγd huv 0
    exact (sub_pos.2 hlt).ne' (hT_inj ⟨(sub_pos.2 hlt).le, by linarith [hu.1, hv.2]⟩
      ⟨le_rfl, hT_pos⟩ h0)
  · have h0 : γ (u - v) = γ 0 := by
      simpa using periodic_of_integral_curve_eq hG hy hγM hγd huv.symm 0
    exact (sub_pos.2 hgt).ne' (hT_inj ⟨(sub_pos.2 hgt).le, by linarith [hv.1, hu.2]⟩
      ⟨le_rfl, hT_pos⟩ h0)

private theorem card_roots_le_on_component {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    {g ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hnd : AllRootsNondegenerateOn G y g)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hagree : ∀ z, g z = 0 → ψ z = rolleDet G g z)
    {Γ : Set (Fin (n + 1) → ℝ)} {γ : ℝ → Fin (n + 1) → ℝ} {T : ℝ}
    (hT_pos : 0 < T) (hγM : ∀ t, G (γ t) = y)
    (hγd : ∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t)
    (hγc1 : ContDiff ℝ 1 γ)
    (hT_per : ∀ t, γ (t + T) = γ t)
    (hT_inj : Set.InjOn γ (Set.Ico 0 T))
    (hT_img : γ '' Set.Ico 0 T = Γ)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : ∀ z ∈ Γ, g z = 0 → δ < |ψ z|)
    (hψ_fin : {z ∈ Γ | ψ z = δ}.Finite) :
    Nat.card {z ∈ Γ | g z = 0} ≤ Nat.card {z ∈ Γ | ψ z = δ} := by
  have hderiv_ne : ∀ {α : ℝ → Fin (n + 1) → ℝ},
      (∀ t, G (α t) = y) →
      (∀ t, HasDerivAt α (Real.unitCofactorField (jacobianMatrix G) (α t)) t) →
      ∀ t, g (α t) = 0 → ∃ d : ℝ, HasDerivAt (fun s ↦ g (α s)) d t ∧ d ≠ 0 := by
    intro α hαM hαd t hgt
    exact ⟨_, hasDerivAt_comp_unit_curve hG hy hg hαM hαd t, mul_ne_zero
      (inv_pos.2 (Real.euclidNorm_pos (cofactorVec_ne_zero_of_regular hG hy (hαM t)))).ne'
      ((rolleDet_ne_zero_iff_nondegenerate_on_ker (hy (α t) (hαM t))).2 (hnd (α t) (hαM t) hgt))⟩
  by_cases hZ_empty : {z ∈ Γ | g z = 0} = ∅
  · simp [hZ_empty]
  have hZ_fin_Ico : {t ∈ Set.Ico 0 T | g (γ t) = 0}.Finite :=
    (finite_zeros_on_Icc_of_hasDerivAt_ne_zero (hg.continuous.comp hγc1.continuous).continuousOn
      fun t _ hgt ↦ hderiv_ne hγM hγd t hgt).subset fun t ht ↦ ⟨Ico_subset_Icc_self ht.1, ht.2⟩
  obtain ⟨t₀, ht₀_Ico, ht₀_ne⟩ : ∃ t₀ ∈ Set.Ico 0 T, g (γ t₀) ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := ((Set.Ico_infinite hT_pos).sdiff hZ_fin_Ico).nonempty
    exact ⟨t₀, ht₀.1, fun h0 ↦ ht₀.2 ⟨ht₀.1, h0⟩⟩
  let γs : ℝ → Fin (n + 1) → ℝ := fun t ↦ γ (t + t₀)
  have hγsM : ∀ t, G (γs t) = y := fun t ↦ hγM (t + t₀)
  have hγsd : ∀ t, HasDerivAt γs (Real.unitCofactorField (jacobianMatrix G) (γs t)) t := fun t ↦ by
    simpa [γs, Function.comp_def] using (hγd (t + t₀)).scomp t ((hasDerivAt_id t).add_const t₀)
  have hγsc1 : ContDiff ℝ 1 γs := hγc1.comp (contDiff_id.add contDiff_const)
  have hγs_per : ∀ t, γs (t + T) = γs t := fun t ↦ by
    simp only [γs, show t + T + t₀ = (t + t₀) + T by ring, hT_per]
  have hγs_inj : Set.InjOn γs (Set.Ico 0 T) := fun a ha b hb hab ↦ by
    have h1 : γ (a + t₀) = γ (b + t₀) := hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : γ (b - a) = γ 0 := by
        simpa [show (b + t₀) - (a + t₀) = b - a by ring] using
          periodic_of_integral_curve_eq hG hy hγM hγd h1 0
      exact (sub_pos.2 hlt).ne' (hT_inj ⟨(sub_pos.2 hlt).le, by linarith [ha.1, hb.2]⟩
        ⟨le_rfl, hT_pos⟩ h0)
    · have h0 : γ (a - b) = γ 0 := by
        simpa [show (a + t₀) - (b + t₀) = a - b by ring] using
          periodic_of_integral_curve_eq hG hy hγM hγd h1.symm 0
      exact (sub_pos.2 hgt).ne' (hT_inj ⟨(sub_pos.2 hgt).le, by linarith [hb.1, ha.2]⟩
        ⟨le_rfl, hT_pos⟩ h0)
  have hγs_img : γs '' Set.Ico 0 T = Γ := by
    rw [← hT_img]; ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hlt : t + t₀ < T
      · exact ⟨t + t₀, ⟨by linarith [ht.1, ht₀_Ico.1], hlt⟩, rfl⟩
      · exact ⟨t + t₀ - T, ⟨by linarith, by linarith [ht.2, ht₀_Ico.2]⟩, by
          rw [← hT_per (t + t₀ - T), sub_add_cancel]⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases hle : t₀ ≤ u
      · exact ⟨u - t₀, ⟨by linarith, by linarith [hu.2, ht₀_Ico.1]⟩, by simp [γs]⟩
      · exact ⟨u + T - t₀, ⟨by linarith [hu.1, ht₀_Ico.2], by linarith⟩, by
          simp only [γs, sub_add_cancel, hT_per]⟩
  let R : Set ℝ := {t ∈ Set.Ico 0 T | g (γs t) = 0}
  have hR_fin : R.Finite :=
    (finite_zeros_on_Icc_of_hasDerivAt_ne_zero (hg.continuous.comp hγsc1.continuous).continuousOn
      fun t _ hgt ↦ hderiv_ne hγsM hγsd t hgt).subset fun t ht ↦ ⟨Ico_subset_Icc_self ht.1, ht.2⟩
  have hR_img : γs '' R = {z ∈ Γ | g z = 0} := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, hgt⟩, rfl⟩; exact ⟨hγs_img ▸ ⟨t, ht, rfl⟩, hgt⟩
    · rintro ⟨hzΓ, hgz⟩
      rw [← hγs_img] at hzΓ; obtain ⟨t, ht, rfl⟩ := hzΓ; exact ⟨t, ⟨ht, hgz⟩, rfl⟩
  have hR_oo : ∀ t ∈ R, t ∈ Set.Ioo 0 T := fun t ⟨⟨ht0, htT⟩, hgt⟩ ↦
    ⟨lt_of_le_of_ne ht0 fun h0 ↦ ht₀_ne (by simpa [γs, ← h0] using hgt), htT⟩
  let Rfin : Finset ℝ := hR_fin.toFinset
  let p : ℕ := Rfin.card
  have hp_card : Nat.card {z ∈ Γ | g z = 0} = p := by
    rw [← hR_img, Nat.card_image_of_injOn (f := γs) (s := R) (hγs_inj.mono fun t ht ↦ ht.1)]
    simpa [p, Rfin] using (Nat.card_coe_set_eq R).trans (Set.ncard_eq_toFinset_card R hR_fin)
  have hp_pos : 0 < p := by
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hZ_empty
    rw [← hR_img] at hz; obtain ⟨t, ht, _⟩ := hz
    exact Finset.card_pos.2 ⟨t, hR_fin.mem_toFinset.2 ht⟩
  let tEmb : Fin p ↪o ℝ := Rfin.orderEmbOfFin rfl
  have htEmb_mem : ∀ i : Fin p, tEmb i ∈ R := fun i ↦
    hR_fin.mem_toFinset.1 (Finset.orderEmbOfFin_mem Rfin rfl i)
  have htEmb_range : ∀ r ∈ R, ∃ i : Fin p, tEmb i = r := fun r hr ↦ by
    have hr_fin : r ∈ (Rfin : Set ℝ) := hR_fin.mem_toFinset.2 hr
    rw [← Finset.range_orderEmbOfFin Rfin rfl] at hr_fin
    obtain ⟨i, rfl⟩ := hr_fin; exact ⟨i, rfl⟩
  have hp_ge_two : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    let r₀ : ℝ := tEmb ⟨0, hp_pos⟩
    obtain ⟨d, hd, hd_ne⟩ := hderiv_ne hγsM hγsd r₀ (htEmb_mem ⟨0, hp_pos⟩).2
    refine no_single_simple_zero_on_period (hg.continuous.comp hγsc1.continuous)
      (by simp [show γs T = γs 0 by simpa using hγs_per 0]) (by simpa [γs] using ht₀_ne)
      (hR_oo r₀ (htEmb_mem ⟨0, hp_pos⟩)) (htEmb_mem ⟨0, hp_pos⟩).2 ?_ hd hd_ne
    intro t ht hne h0
    by_cases htT : t = T
    · change g (γs t) = 0 at h0
      rw [htT, show γs T = γs 0 by simpa using hγs_per 0] at h0
      exact ht₀_ne (by simpa [γs] using h0)
    · obtain ⟨i, hi⟩ := htEmb_range t ⟨⟨ht.1, lt_of_le_of_ne ht.2 htT⟩, h0⟩
      have hi0 : i = ⟨0, hp_pos⟩ := by ext; omega
      exact hne (by rw [← hi, hi0])
  let aEnd : Fin p → ℝ := fun i ↦ tEmb i
  let bEnd : Fin p → ℝ := fun i ↦
    if h : i.1 + 1 < p then tEmb ⟨i.1 + 1, h⟩ else tEmb ⟨0, hp_pos⟩ + T
  have hab_lt : ∀ i : Fin p, aEnd i < bEnd i ∧ bEnd i - aEnd i < T := fun i ↦ by
    dsimp only [aEnd, bEnd]
    split_ifs with h
    · exact ⟨tEmb.strictMono (Fin.lt_def.2 (Nat.lt_succ_self i.1)),
        by linarith [(hR_oo _ (htEmb_mem i)).1, (hR_oo _ (htEmb_mem ⟨i.1 + 1, h⟩)).2]⟩
    · have hi_gt : (0 : ℕ) < i.1 := by omega
      have hlt0 : tEmb ⟨0, hp_pos⟩ < tEmb i := tEmb.strictMono (Fin.lt_def.2 hi_gt)
      exact ⟨by linarith [(hR_oo _ (htEmb_mem i)).2, (hR_oo _ (htEmb_mem ⟨0, hp_pos⟩)).1],
        by linarith⟩
  have hcons_arc : ∀ i : Fin p,
      AreConsecutiveRoots G y g (γs (aEnd i)) (γs (bEnd i)) (γs '' Set.Icc (aEnd i) (bEnd i)) := by
    intro i
    obtain ⟨hlt, hspan⟩ := hab_lt i
    have hinj_arc := injOn_Icc_of_periodic_unit_curve hG hy hT_pos hγsM hγsd hγs_inj hspan
    have hgb : g (γs (bEnd i)) = 0 := by
      dsimp only [bEnd]; split_ifs with h
      · exact (htEmb_mem ⟨i.1 + 1, h⟩).2
      · rw [hγs_per]; exact (htEmb_mem ⟨0, hp_pos⟩).2
    refine ⟨fun h ↦ hlt.ne (hinj_arc ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ h),
      hγsM _, hγsM _, (htEmb_mem i).2, hgb, ?_, ?_⟩
    · let α : ℝ → Fin (n + 1) → ℝ := fun s ↦ γs (aEnd i + s * (bEnd i - aEnd i))
      refine ⟨α, (hγsc1.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const))).continuousOn, ?_, by simp [α], by simp [α], ?_,
        by rintro _ ⟨u, _, rfl⟩; exact hγsM u⟩
      · intro s₁ hs₁ s₂ hs₂ hEq
        have heq_t := hinj_arc ⟨by nlinarith [hs₁.1], by nlinarith [hs₁.2]⟩
          ⟨by nlinarith [hs₂.1], by nlinarith [hs₂.2]⟩ hEq
        exact mul_right_cancel₀ (sub_pos.2 hlt).ne' (by linarith)
      · ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨aEnd i + s * (bEnd i - aEnd i), ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          refine ⟨(u - aEnd i) / (bEnd i - aEnd i),
            ⟨div_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hlt.le),
              (div_le_one (sub_pos.2 hlt)).2 (by linarith [hu.2])⟩, ?_⟩
          simp only [α, div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]
    · rintro _ ⟨u, hu, rfl⟩ hnea hneb hgu
      have hu_oo : u ∈ Set.Ioo (aEnd i) (bEnd i) :=
        ⟨lt_of_le_of_ne hu.1 fun h ↦ hnea (by rw [h]),
          lt_of_le_of_ne hu.2 fun h ↦ hneb (by rw [h])⟩
      dsimp only [aEnd, bEnd] at hu_oo
      split_ifs at hu_oo with h
      · obtain ⟨j, rfl⟩ := htEmb_range u
          ⟨⟨le_trans (hR_oo _ (htEmb_mem i)).1.le hu_oo.1.le,
            lt_trans hu_oo.2 (hR_oo _ (htEmb_mem ⟨i.1 + 1, h⟩)).2⟩, hgu⟩
        have hj1 : i.1 < j.1 := Fin.lt_def.1 (tEmb.strictMono.lt_iff_lt.1 hu_oo.1)
        have hj2 : j.1 < i.1 + 1 := Fin.lt_def.1 (tEmb.strictMono.lt_iff_lt.1 hu_oo.2)
        omega
      · rcases lt_trichotomy u T with huT | huT | huT
        · obtain ⟨j, rfl⟩ := htEmb_range u
            ⟨⟨le_trans (hR_oo _ (htEmb_mem i)).1.le hu_oo.1.le, huT⟩, hgu⟩
          have hj1 : i.1 < j.1 := Fin.lt_def.1 (tEmb.strictMono.lt_iff_lt.1 hu_oo.1)
          omega
        · rw [huT, show γs T = γs 0 by simpa using hγs_per 0] at hgu
          exact ht₀_ne (by simpa [γs] using hgu)
        · obtain ⟨j, hj⟩ := htEmb_range (u - T)
            ⟨⟨by linarith, by linarith [hu_oo.2, (hR_oo _ (htEmb_mem ⟨0, hp_pos⟩)).2]⟩,
              by rw [show γs (u - T) = γs u by rw [← hγs_per (u - T), sub_add_cancel]]; exact hgu⟩
          have hj0 : j.1 < 0 := Fin.lt_def.1 (tEmb.strictMono.lt_iff_lt.1 (by linarith [hu_oo.2] :
            tEmb j < tEmb ⟨0, hp_pos⟩))
          omega
  have hex_u : ∀ i : Fin p, ∃ u ∈ Set.Ioo (aEnd i) (bEnd i), ψ (γs u) = δ := by
    intro i
    have hrolle := khovanskii_rolle_lemma hG hy hg hnd (hcons_arc i)
    have hga := (hcons_arc i).2.2.2.1
    have hgb := (hcons_arc i).2.2.2.2.1
    have hmul : ψ (γs (aEnd i)) * ψ (γs (bEnd i)) < 0 := by
      rw [hagree _ hga, hagree _ hgb]; exact hrolle.2.2.1
    have hδa : δ < |ψ (γs (aEnd i))| :=
      hδ_lt _ (hγs_img ▸ ⟨aEnd i, (htEmb_mem i).1, rfl⟩) hga
    have hδb : δ < |ψ (γs (bEnd i))| := by
      refine hδ_lt _ ?_ hgb
      rw [← hγs_img]; dsimp only [bEnd]; split_ifs with h
      · exact ⟨tEmb ⟨i.1 + 1, h⟩, (htEmb_mem ⟨i.1 + 1, h⟩).1, rfl⟩
      · exact ⟨tEmb ⟨0, hp_pos⟩, (htEmb_mem ⟨0, hp_pos⟩).1, (hγs_per _).symm⟩
    have hψ_cont : Continuous fun t ↦ ψ (γs t) := hψ.continuous.comp hγsc1.continuous
    obtain ⟨u, hu_cc, hu_eq⟩ : ∃ u ∈ Set.Icc (aEnd i) (bEnd i), ψ (γs u) = δ := by
      rcases mul_neg_iff.1 hmul with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
      · rw [abs_of_pos hpos] at hδa
        exact intermediate_value_Icc' (hab_lt i).1.le hψ_cont.continuousOn ⟨by linarith, hδa.le⟩
      · rw [abs_of_pos hpos] at hδb
        exact intermediate_value_Icc (hab_lt i).1.le hψ_cont.continuousOn ⟨by linarith, hδb.le⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu_cc.1 fun h ↦ ?_, lt_of_le_of_ne hu_cc.2 fun h ↦ ?_⟩, hu_eq⟩
    · rw [h, hu_eq, abs_of_pos hδ_pos] at hδa; exact lt_irrefl _ hδa
    · rw [← h, hu_eq, abs_of_pos hδ_pos] at hδb; exact lt_irrefl _ hδb
  choose u hu_oo hu_ψ using hex_u
  let v : Fin p → ℝ := fun i ↦ if u i < T then u i else u i - T
  have hv_prop : ∀ i : Fin p, v i ∈ Set.Ico 0 T ∧ γs (v i) = γs (u i) := fun i ↦ by
    dsimp only [v]; split_ifs with hlt
    · exact ⟨⟨le_trans (hR_oo _ (htEmb_mem i)).1.le (hu_oo i).1.le, hlt⟩, rfl⟩
    · have hb_le : bEnd i ≤ tEmb ⟨0, hp_pos⟩ + T := by
        dsimp only [bEnd]; split_ifs with h
        · linarith [(hR_oo _ (htEmb_mem ⟨i.1 + 1, h⟩)).2, (hR_oo _ (htEmb_mem ⟨0, hp_pos⟩)).1]
        · exact le_rfl
      exact ⟨⟨by linarith, by linarith [(hu_oo i).2, hb_le, (hR_oo _ (htEmb_mem ⟨0, hp_pos⟩)).2]⟩,
        by rw [← hγs_per (u i - T), sub_add_cancel]⟩
  have hv_inj : Function.Injective (fun i : Fin p ↦ γs (u i)) := by
    have hv_loc : ∀ k : Fin p,
        (∃ h : k.1 + 1 < p, tEmb k < v k ∧ v k < tEmb ⟨k.1 + 1, h⟩) ∨
        (k.1 + 1 = p ∧ (tEmb k < v k ∨ v k < tEmb ⟨0, hp_pos⟩)) := fun k ↦ by
      by_cases h : k.1 + 1 < p
      · left
        have hb : bEnd k = tEmb ⟨k.1 + 1, h⟩ := by dsimp only [bEnd]; simp only [h, ↓reduceDIte]
        have hu_ltT : u k < T :=
          lt_trans (hb ▸ (hu_oo k).2) (hR_oo _ (htEmb_mem ⟨k.1 + 1, h⟩)).2
        have hvk : v k = u k := by dsimp only [v]; simp only [hu_ltT, ↓reduceIte]
        exact ⟨h, hvk ▸ (hu_oo k).1, hvk ▸ hb ▸ (hu_oo k).2⟩
      · right; refine ⟨by omega, ?_⟩
        dsimp only [v]; split_ifs with hlt
        · exact Or.inl (hu_oo k).1
        · right
          have hb : bEnd k = tEmb ⟨0, hp_pos⟩ + T := by
            dsimp only [bEnd]; simp only [h, ↓reduceDIte]
          linarith [hb ▸ (hu_oo k).2]
    intro i j hEq
    have hv_eq : v i = v j :=
      hγs_inj (hv_prop i).1 (hv_prop j).1 ((hv_prop i).2.trans (hEq.trans (hv_prop j).2.symm))
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hEq.symm hv_eq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hi : i.1 + 1 < p := by have := Fin.lt_def.1 hlt; omega
    have hvi : tEmb i < v i ∧ v i < tEmb ⟨i.1 + 1, hi⟩ := by
      rcases hv_loc i with ⟨_, h1, h2⟩ | ⟨hlast, _⟩
      · exact ⟨h1, h2⟩
      · omega
    have hle_ij : tEmb ⟨i.1 + 1, hi⟩ ≤ tEmb j :=
      tEmb.monotone (Fin.le_def.2 (Fin.lt_def.1 hlt))
    rcases hv_loc j with ⟨_, hj1, _⟩ | ⟨_, hj_or⟩
    · linarith
    · have hle_bot : tEmb ⟨0, hp_pos⟩ ≤ tEmb i := tEmb.monotone (Fin.le_def.2 (Nat.zero_le _))
      rcases hj_or with hgt | hlt0 <;> linarith
  rw [hp_card]
  have : Finite {z ∈ Γ | ψ z = δ} := hψ_fin.to_subtype
  let fInj : Fin p → {z ∈ Γ | ψ z = δ} := fun i ↦
    ⟨γs (u i), ⟨hγs_img ▸ ⟨v i, (hv_prop i).1, (hv_prop i).2⟩, hu_ψ i⟩⟩
  simpa using Nat.card_le_card_of_injective fInj fun i j h ↦ hv_inj (congrArg Subtype.val h)

private theorem isNullSet_criticalValues_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    TauCeti.IsNullSet 𝓘(ℝ) (f '' {t | ¬ TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) f t}) := by
  have hmd : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (1 : ℕ∞ω) f := by
    rw [contMDiff_iff_contDiff]; exact hf.of_le (by simp)
  exact hmd.isNullSet_image_criticalPoints (by simp)

/-- On a compact regular 1-manifold `C = G⁻¹(y)`, if all roots of `g|_C` are non-degenerate and
`ψ` is smooth and agrees with the Rolle determinant on `g⁻¹(0)`, then there exists a regular value
`δ > 0` of `ψ|_C` such that both `{z ∈ C | g z = 0}` and `{z ∈ C | ψ z = δ}` are finite and
`|{z ∈ C | g z = 0}| ≤ |{z ∈ C | ψ z = δ}|`. -/
theorem khovanskii_rolle_corollary {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    {g ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hy : ∀ z, G z = y → Function.Surjective (fderiv ℝ G z))
    (hC : IsCompact {z | G z = y})
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hnd : AllRootsNondegenerateOn G y g)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hagree : ∀ z, g z = 0 → ψ z = rolleDet G g z) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ z, G z = y → ψ z = δ → ∃ v, fderiv ℝ G z v = 0 ∧ fderiv ℝ ψ z v ≠ 0) ∧
      {z | G z = y ∧ g z = 0}.Finite ∧
      {z | G z = y ∧ ψ z = δ}.Finite ∧
      Nat.card {z | G z = y ∧ g z = 0} ≤ Nat.card {z | G z = y ∧ ψ z = δ} := by
  classical
  let C : Set (Fin (n + 1) → ℝ) := {z | G z = y}
  let comps : Set (Set (Fin (n + 1) → ℝ)) := (fun z ↦ connectedComponentIn C z) '' C
  have hcomps_fin : comps.Finite := finite_connectedComponents_of_isCompact hG hy hC
  let Fcomp : Finset (Set (Fin (n + 1) → ℝ)) := hcomps_fin.toFinset
  have hFcomp_mem : ∀ Γ ∈ Fcomp, ∃ z₀ ∈ C, Γ = connectedComponentIn C z₀ := fun Γ hΓ ↦ by
    obtain ⟨z₀, hz₀, rfl⟩ := hcomps_fin.mem_toFinset.1 hΓ; exact ⟨z₀, hz₀, rfl⟩
  have hC_eq_biUnion : C = ⋃ Γ ∈ Fcomp, Γ := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion₂.2 ⟨connectedComponentIn C z,
        hcomps_fin.mem_toFinset.2 ⟨z, hz, rfl⟩, mem_connectedComponentIn hz⟩
    · intro hz
      obtain ⟨Γ, hΓ, hzΓ⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨z₀, _, rfl⟩ := hFcomp_mem Γ hΓ
      exact connectedComponentIn_subset C z₀ hzΓ
  have hmem_C : ∀ {Γ} (_ : Γ ∈ Fcomp) {z}, z ∈ Γ → G z = y := fun {Γ} hΓ {z} hzΓ ↦ by
    change z ∈ C; rw [hC_eq_biUnion]; exact Set.mem_iUnion₂.2 ⟨Γ, hΓ, hzΓ⟩
  have hFcomp_disj : (Fcomp : Set (Set (Fin (n + 1) → ℝ))).PairwiseDisjoint id := by
    intro Γ₁ hΓ₁ Γ₂ hΓ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨z₁, _, rfl⟩ := hFcomp_mem Γ₁ hΓ₁
    obtain ⟨z₂, _, rfl⟩ := hFcomp_mem Γ₂ hΓ₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hbiUnion_pred : ∀ P : (Fin (n + 1) → ℝ) → Prop,
      {z | G z = y ∧ P z} = ⋃ Γ : Fcomp, {z ∈ Γ.1 | P z} := fun P ↦ by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨hzG, hzP⟩
      have hzC : z ∈ C := hzG
      rw [hC_eq_biUnion] at hzC
      obtain ⟨Γ, hΓ, hzΓ⟩ := Set.mem_iUnion₂.1 hzC
      exact ⟨Γ, hΓ, hzΓ, hzP⟩
    · rintro ⟨Γ, hΓ, hzΓ, hzP⟩
      exact ⟨hmem_C hΓ hzΓ, hzP⟩
  have hparam : ∀ Γ : Fcomp, ∃ (γ : ℝ → Fin (n + 1) → ℝ) (T : ℝ),
      0 < T ∧ (∀ t, G (γ t) = y) ∧
      (∀ t, HasDerivAt γ (Real.unitCofactorField (jacobianMatrix G) (γ t)) t) ∧
      ContDiff ℝ 1 γ ∧ (∀ t, γ (t + T) = γ t) ∧ Set.InjOn γ (Set.Ico 0 T) ∧
      γ '' Set.Ico 0 T = Γ.1 := by
    intro ⟨Γ, hΓ⟩
    obtain ⟨z₀, hz₀, rfl⟩ := hFcomp_mem Γ hΓ
    obtain ⟨γ, T, hT_pos, _, hγM, hγd, hγc1, hT_per, hT_inj, hT_img⟩ :=
      exists_periodic_unit_curve_of_isCompact hG hy hC hz₀
    exact ⟨γ, T, hT_pos, hγM, hγd, hγc1, hT_per, hT_inj, hT_img⟩
  choose γ T hT_pos hγM hγd hγc1 hT_per hT_inj hT_img using hparam
  have hZ_fin : {z | G z = y ∧ g z = 0}.Finite := by
    rw [hbiUnion_pred]
    refine Set.finite_iUnion fun Γ ↦ ?_
    have hZ_Icc : {t ∈ Set.Icc 0 (T Γ) | g (γ Γ t) = 0}.Finite :=
      finite_zeros_on_Icc_of_hasDerivAt_ne_zero
        (hg.continuous.comp (hγc1 Γ).continuous).continuousOn fun t _ hgt ↦
        ⟨_, hasDerivAt_comp_unit_curve hG hy hg (hγM Γ) (hγd Γ) t, mul_ne_zero
          (inv_pos.2 (Real.euclidNorm_pos (cofactorVec_ne_zero_of_regular hG hy (hγM Γ t)))).ne'
          ((rolleDet_ne_zero_iff_nondegenerate_on_ker (hy _ (hγM Γ t))).2 (hnd _ (hγM Γ t) hgt))⟩
    refine (hZ_Icc.image (γ Γ)).subset ?_
    rintro z ⟨hzΓ, hgz⟩
    rw [← hT_img Γ] at hzΓ; obtain ⟨t, ht, rfl⟩ := hzΓ
    exact ⟨t, ⟨Ico_subset_Icc_self ht, hgz⟩, rfl⟩
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ z, G z = y → g z = 0 → ε ≤ |ψ z| := by
    by_cases hne : hZ_fin.toFinset.Nonempty
    · refine ⟨hZ_fin.toFinset.inf' hne fun z ↦ |ψ z|, ?_, fun z hzG hgz ↦
        Finset.inf'_le (fun w ↦ |ψ w|) (hZ_fin.mem_toFinset.2 ⟨hzG, hgz⟩)⟩
      rw [Finset.lt_inf'_iff]
      intro z hz
      obtain ⟨hzG, hgz⟩ := hZ_fin.mem_toFinset.1 hz
      rw [abs_pos, hagree z hgz]
      exact (rolleDet_ne_zero_iff_nondegenerate_on_ker (hy z hzG)).2 (hnd z hzG hgz)
    · exact ⟨1, zero_lt_one, fun z hzG hgz ↦
        absurd ⟨z, hZ_fin.mem_toFinset.2 ⟨hzG, hgz⟩⟩ hne⟩
  obtain ⟨ε, hε_pos, hε_le⟩ := hε_ex
  let critVals : Set ℝ :=
    ⋃ Γ : Fcomp, (ψ ∘ γ Γ) '' {t | ¬ TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (ψ ∘ γ Γ) t}
  have hcrit_null : TauCeti.IsNullSet 𝓘(ℝ) critVals := TauCeti.IsNullSet.iUnion fun Γ ↦
    isNullSet_criticalValues_of_contDiff_one ((hψ.of_le (by simp)).comp (hγc1 Γ))
  obtain ⟨δ, hδ_oo, hδ_not_crit⟩ :=
    hcrit_null.dense_compl.inter_open_nonempty (Set.Ioo 0 ε) isOpen_Ioo (Set.nonempty_Ioo.2 hε_pos)
  have hderiv_ψ_ne : ∀ (Γ : Fcomp) (t : ℝ), ψ (γ Γ t) = δ →
      fderiv ℝ ψ (γ Γ t) (Real.unitCofactorField (jacobianMatrix G) (γ Γ t)) ≠ 0 := by
    intro Γ t hψt
    have hreg : TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (ψ ∘ γ Γ) t := by
      by_contra hnot
      exact hδ_not_crit (Set.mem_iUnion.2 ⟨Γ, t, hnot, hψt⟩)
    obtain ⟨v, hv⟩ := (TauCeti.isRegularPoint_iff_surjective_fderiv.1 hreg) (1 : ℝ)
    have hcomp : HasDerivAt (ψ ∘ γ Γ)
        (fderiv ℝ ψ (γ Γ t) (Real.unitCofactorField (jacobianMatrix G) (γ Γ t))) t :=
      (hψ.differentiable (by simp) (γ Γ t)).hasFDerivAt.comp_hasDerivAt t (hγd Γ t)
    have hfd_v : fderiv ℝ (ψ ∘ γ Γ) t v =
        v * fderiv ℝ ψ (γ Γ t) (Real.unitCofactorField (jacobianMatrix G) (γ Γ t)) := by
      rw [hcomp.hasFDerivAt.fderiv]
      simp [smul_eq_mul]
    rw [hfd_v] at hv
    exact right_ne_zero_of_mul (hv.symm ▸ one_ne_zero)
  have hδ_reg : ∀ z, G z = y → ψ z = δ → ∃ v, fderiv ℝ G z v = 0 ∧ fderiv ℝ ψ z v ≠ 0 := by
    intro z hzG hψz
    have hzC : z ∈ C := hzG
    rw [hC_eq_biUnion] at hzC
    obtain ⟨Γ, hΓ, hzΓ⟩ := Set.mem_iUnion₂.1 hzC
    have hzΓ' : z ∈ (⟨Γ, hΓ⟩ : Fcomp).1 := hzΓ
    rw [← hT_img ⟨Γ, hΓ⟩] at hzΓ'
    obtain ⟨t, _, rfl⟩ := hzΓ'
    refine ⟨Real.unitCofactorField (jacobianMatrix G) (γ ⟨Γ, hΓ⟩ t), ?_,
      hderiv_ψ_ne ⟨Γ, hΓ⟩ t hψz⟩
    rw [(hasFDerivAt_jacobianMatrix hG _).fderiv]
    exact Real.mulVec_unitCofactorField (jacobianMatrix G) _
  have hψ_comp_fin : ∀ Γ : Fcomp, {z ∈ Γ.1 | ψ z = δ}.Finite := fun Γ ↦ by
    have hψ_Icc : {t ∈ Set.Icc 0 (T Γ) | (fun s ↦ ψ (γ Γ s) - δ) t = 0}.Finite :=
      finite_zeros_on_Icc_of_hasDerivAt_ne_zero
        ((hψ.continuous.comp (hγc1 Γ).continuous).sub continuous_const).continuousOn
        fun t _ ht ↦
          ⟨_, by
            simpa using ((hψ.differentiable (by simp) (γ Γ t)).hasFDerivAt.comp_hasDerivAt t
              (hγd Γ t)).sub_const δ, hderiv_ψ_ne Γ t (sub_eq_zero.1 ht)⟩
    refine (hψ_Icc.image (γ Γ)).subset ?_
    rintro z ⟨hzΓ, hψz⟩
    rw [← hT_img Γ] at hzΓ; obtain ⟨t, ht, rfl⟩ := hzΓ
    exact ⟨t, ⟨Ico_subset_Icc_self ht, sub_eq_zero.2 hψz⟩, rfl⟩
  have hψ_fin : {z | G z = y ∧ ψ z = δ}.Finite := by
    rw [hbiUnion_pred]; exact Set.finite_iUnion hψ_comp_fin
  have hsum_card : ∀ (P : (Fin (n + 1) → ℝ) → Prop) (hfin : {z | G z = y ∧ P z}.Finite),
      Nat.card {z | G z = y ∧ P z} = ∑ Γ ∈ Fcomp, Nat.card {z ∈ Γ | P z} := by
    intro P hfin
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hbiU : hfin.toFinset = Fcomp.biUnion fun Γ ↦ hfin.toFinset.filter (fun z ↦ z ∈ Γ) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hzG, hzP⟩
        have hzC : z ∈ C := hzG
        rw [hC_eq_biUnion] at hzC
        obtain ⟨Γ, hΓ, hzΓ⟩ := Set.mem_iUnion₂.1 hzC
        exact ⟨Γ, hΓ, ⟨hzG, hzP⟩, hzΓ⟩
      · rintro ⟨_, _, h, _⟩; exact h
    have hdisj : (Fcomp : Set (Set (Fin (n + 1) → ℝ))).PairwiseDisjoint
        fun Γ ↦ hfin.toFinset.filter (fun z ↦ z ∈ Γ) := fun Γ₁ hΓ₁ Γ₂ hΓ₂ hne ↦
      Finset.disjoint_left.2 fun z hz₁ hz₂ ↦ Set.disjoint_left.1 (hFcomp_disj hΓ₁ hΓ₂ hne)
        (Finset.mem_filter.1 hz₁).2 (Finset.mem_filter.1 hz₂).2
    rw [hbiU, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    have hfinΓ : {z ∈ Γ | P z}.Finite := hfin.subset fun z ⟨hzΓ, hzP⟩ ↦ ⟨hmem_C hΓ hzΓ, hzP⟩
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinΓ]
    congr 1; ext z
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hzP⟩, hzΓ⟩ ↦ ⟨hzΓ, hzP⟩, fun ⟨hzΓ, hzP⟩ ↦ ⟨⟨hmem_C hΓ hzΓ, hzP⟩, hzΓ⟩⟩
  refine ⟨δ, hδ_oo.1, hδ_reg, hZ_fin, hψ_fin, ?_⟩
  rw [hsum_card (fun z ↦ g z = 0) hZ_fin, hsum_card (fun z ↦ ψ z = δ) hψ_fin]
  refine Finset.sum_le_sum fun Γ hΓ ↦
    card_roots_le_on_component hG hy hg hnd hψ hagree (hT_pos ⟨Γ, hΓ⟩) (hγM ⟨Γ, hΓ⟩)
      (hγd ⟨Γ, hΓ⟩) (hγc1 ⟨Γ, hΓ⟩) (hT_per ⟨Γ, hΓ⟩) (hT_inj ⟨Γ, hΓ⟩) (hT_img ⟨Γ, hΓ⟩)
      hδ_oo.1 (fun z hzΓ hgz ↦ lt_of_lt_of_le hδ_oo.2 (hε_le z (hmem_C hΓ hzΓ) hgz))
      (hψ_comp_fin ⟨Γ, hΓ⟩)

end Papers.arxiv_2607_29267
