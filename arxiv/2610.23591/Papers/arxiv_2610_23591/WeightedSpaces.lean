module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.SobolevAlgebra
public import Papers.arxiv_2610_23591.HomogeneousInterpolation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentially Weighted Spaces $X_J^s(\lambda, t_0)$, Bilinear Estimates, and Forced Heat Bounds

Formalizes `xNorm` and `xMatNorm`, Lemma 2.5,
Lemma 2.6, Lemma 2.7, and mild
Duhamel bounds in `duhamelMatDiv` (`arXiv:2610.23591`, Sections 1.2 and 2.2), under standard Lean
axioms.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Cross-Sobolev Low-Frequency Projector and Shell Identities -/

/-- Cross-Sobolev low-frequency projector $P_{\le J} : \dot{H}^{s_1} \to \dot{H}^{s_2}$. -/
def projLeTo {d : ℕ} (s₁ s₂ : ℝ) (J : ℕ) : Hdot d s₁ →L[ℝ] Hdot d s₂ :=
  ∑ j ∈ Finset.range (J + 1), projShellTo s₁ s₂ j

theorem projLeTo_def {d : ℕ} (s₁ s₂ : ℝ) (J : ℕ) :
    projLeTo (d := d) s₁ s₂ J = ∑ j ∈ Finset.range (J + 1), projShellTo s₁ s₂ j := by
  rw [projLeTo]

@[simp] theorem fourierCoeff_projLeTo {d : ℕ} (s₁ s₂ : ℝ) (J : ℕ) (u : Hdot d s₁)
    (n : Fin d → ℤ) : Hdot.fourierCoeff (projLeTo s₁ s₂ J u) n =
      if freqSq n ≤ J then Hdot.fourierCoeff u n else 0 := by
  classical
  have hsum (S : Finset ℕ) : Hdot.fourierCoeff (∑ i ∈ S, projShellTo s₁ s₂ i u) n =
      ∑ i ∈ S, Hdot.fourierCoeff (projShellTo s₁ s₂ i u) n := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [projLeTo, sum_apply, hsum]; simp only [fourierCoeff_projShellTo, Finset.sum_ite_eq]
  by_cases h : freqSq n ≤ J <;> simp [h]

@[simp] theorem projLeTo_self {d : ℕ} (s : ℝ) (J : ℕ) (u : Hdot d s) :
    projLeTo s s J u = projLe J u := Hdot.ext_fourierCoeff fun _ ↦ by simp
@[simp] theorem projLeTo_embed {d : ℕ} {s₁ s₂ s₃ : ℝ} (h : s₁ ≤ s₂) (J : ℕ) (u : Hdot d s₂) :
    projLeTo s₁ s₃ J (Hdot.embed h u) = projLeTo s₂ s₃ J u := Hdot.ext_fourierCoeff fun _ ↦ by simp
@[simp] theorem embed_projLeTo {d : ℕ} {s₁ s₂ s₃ : ℝ} (h : s₂ ≤ s₃) (J : ℕ) (u : Hdot d s₁) :
    Hdot.embed h (projLeTo s₁ s₃ J u) = projLeTo s₁ s₂ J u := Hdot.ext_fourierCoeff fun _ ↦ by simp
theorem projLeTo_embed_self {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (J : ℕ) (u : Hdot d s₂) :
    projLeTo s₁ s₂ J (Hdot.embed h u) = projLe J u := by simp
@[simp] theorem projShell_projLeTo {d : ℕ} (s₁ s₂ : ℝ) (J j : ℕ) (u : Hdot d s₁) :
    projShell j (projLeTo s₁ s₂ J u) = if j ≤ J then projShellTo s₁ s₂ j u else 0 :=
  Hdot.ext_fourierCoeff fun _ ↦ by
    by_cases hj : j ≤ J <;> simp only [hj, ↓reduceIte, fourierCoeff_projShell,
      fourierCoeff_projLeTo, fourierCoeff_projShellTo, Hdot.fourierCoeff_zero_elem] <;>
      split_ifs <;> first | omega | rfl

theorem norm_projShellTo_add_one {d : ℕ} (s : ℝ) (j : ℕ) (u : Hdot d s) :
    ‖projShellTo s (s + 1) j u‖ = Real.sqrt (j : ℝ) * ‖projShell j u‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hz : projShellTo s (s + 1) 0 u = 0 := Hdot.ext_fourierCoeff fun n ↦ by
      simp only [fourierCoeff_projShellTo, freqSq_eq_zero_iff, Hdot.fourierCoeff_zero_elem]
      split_ifs with hn; exacts [by subst hn; simp, rfl]
    simp [hz]
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_projShellTo_sq s (s + 1) hj u, mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
    simp [add_sub_cancel_left]

theorem norm_projShell_add_one_eq {d : ℕ} {s : ℝ} (j : ℕ) (v : Hdot d (s + 1)) :
    ‖projShell j v‖ =
      Real.sqrt (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ s + 1) v)‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_projShell_shift_sq (by linarith : s ≤ s + 1) hj v, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg j)]
    simp [add_sub_cancel_left]

@[simp] theorem projShell_projLe_of_le {d : ℕ} {s : ℝ} {j J : ℕ} (_h : j ≤ J) (u : Hdot d s) :
    projShell j (projLe J u) = projShell j u := Hdot.ext_fourierCoeff fun _ ↦ by
  simp only [fourierCoeff_projShell, fourierCoeff_projLe]; split_ifs <;> first | omega | rfl
@[simp] theorem projGt_projShell_eq_zero {d : ℕ} {s : ℝ} {j J : ℕ} (_h : j ≤ J) (u : Hdot d s) :
    projGt J (projShell j u) = 0 := Hdot.ext_fourierCoeff fun _ ↦ by
  simp only [fourierCoeff_projGt, fourierCoeff_projShell, Hdot.fourierCoeff_zero_elem]
  split_ifs <;> first | omega | rfl
@[simp] theorem projShell_projGt_eq_zero {d : ℕ} {s : ℝ} {j J : ℕ} (_h : j ≤ J) (u : Hdot d s) :
    projShell j (projGt J u) = 0 := Hdot.ext_fourierCoeff fun _ ↦ by
  simp only [fourierCoeff_projShell, fourierCoeff_projGt, Hdot.fourierCoeff_zero_elem]
  split_ifs <;> first | omega | rfl
@[simp] theorem projShell_heatSemigroup {d : ℕ} {s : ℝ} (j : ℕ) (t : ℝ) (u : Hdot d s) :
    projShell j (heatSemigroup t u) = heatSemigroup t (projShell j u) :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp [fourierCoeff_heatSemigroup]
@[simp] theorem projGt_heatSemigroup {d : ℕ} {s : ℝ} (J : ℕ) (t : ℝ) (u : Hdot d s) :
    projGt J (heatSemigroup t u) = heatSemigroup t (projGt J u) :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp [fourierCoeff_heatSemigroup]
@[simp] theorem projGtMat_idem {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) :
    projGtMat J (projGtMat J F) = projGtMat J F :=
  HdotMat.ext_fourierCoeff fun _ ↦ by simp only [fourierCoeff_projGtMat]; split_ifs <;> rfl
@[simp] theorem projShellMat_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (j : ℕ) (F : HdotMat d s₂) :
    HdotMat.embed h (projShellMat j F) = projShellMat j (HdotMat.embed h F) := by ext n; simp
@[simp] theorem projGtMat_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (J : ℕ) (F : HdotMat d s₂) :
    HdotMat.embed h (projGtMat J F) = projGtMat J (HdotMat.embed h F) := by ext n; simp

theorem inner_projShellMat_eq_zero {d : ℕ} {s : ℝ} {j₁ j₂ : ℕ} (h : j₁ ≠ j₂)
    (F G : HdotMat d s) : ⟪projShellMat j₁ F, projShellMat j₂ G⟫_ℝ = 0 := by
  rw [HdotMat.inner_eq_tsum]; convert tsum_zero with n
  simp only [fourierCoeff_projShellMat]
  split_ifs with h1 h2; exacts [absurd (h1.symm.trans h2) h, by simp, by simp, by simp]

private theorem norm_sum_sq_of_pairwise_ortho {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ℕ) (v : ℕ → H)
    (horth : ∀ j₁ j₂, j₁ ≠ j₂ → ⟪v j₁, v j₂⟫_ℝ = 0) :
    ‖∑ j ∈ s, v j‖ ^ 2 = ∑ j ∈ s, ‖v j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, inner_sum,
      Finset.sum_eq_zero fun b hb ↦ horth a b fun hab ↦ ha (hab ▸ hb), mul_zero, add_zero, ih]

theorem norm_sq_eq_sum_projShell_sq_add_projGt_sq {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    ‖u‖ ^ 2 = (∑ j ∈ Finset.range (J + 1), ‖projShell j u‖ ^ 2) + ‖projGt J u‖ ^ 2 := by
  rw [norm_sq_eq_norm_projLe_sq_add_norm_projGt_sq J u, projLe_eq_sum_projShell J u,
    norm_sum_sq_of_pairwise_ortho _ _ fun _ _ h ↦ inner_projShell_eq_zero h u u]

theorem norm_mat_sq_eq_sum_projShellMat_sq_add_projGtMat_sq {d : ℕ} {s : ℝ} (J : ℕ)
    (F : HdotMat d s) :
    ‖F‖ ^ 2 = (∑ j ∈ Finset.range (J + 1), ‖projShellMat j F‖ ^ 2) + ‖projGtMat J F‖ ^ 2 := by
  rw [norm_sq_eq_norm_projLeMat_sq_add_norm_projGtMat_sq J F, projLeMat_eq_sum_projShellMat J F,
    norm_sum_sq_of_pairwise_ortho _ _ fun _ _ h ↦ inner_projShellMat_eq_zero h F F]

/-! ### 2. Exponentially Weighted Norms `xNorm` and `xMatNorm` -/

private def wNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (P : ℕ → H →L[ℝ] H)
    (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) (f : H) : ℝ :=
  Real.sqrt ((∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ)) * ‖P j f‖ ^ 2) +
    Real.exp (lam * t₀ * (J : ℝ)) * ‖Pgt f‖ ^ 2)

private theorem exp_half_sq (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem wNorm_sq_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) (f : H) :
    wNorm P Pgt lam t₀ J f ^ 2 = (∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖P j f‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖Pgt f‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))

private theorem sqrt_sum_sq_add_le (s : Finset ℕ) (a b : ℕ → ℝ) (a' b' : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    Real.sqrt ((∑ j ∈ s, (a j + b j) ^ 2) + (a' + b') ^ 2) ≤
      Real.sqrt ((∑ j ∈ s, a j ^ 2) + a' ^ 2) + Real.sqrt ((∑ j ∈ s, b j ^ 2) + b' ^ 2) := by
  set A := ∑ j ∈ s, a j ^ 2; set B := ∑ j ∈ s, b j ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : ∑ j ∈ s, a j * b j ≤ Real.sqrt A * Real.sqrt B :=
    (Real.sqrt_mul hA B).symm ▸ Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)
  have h2d : ((∑ j ∈ s, a j * b j) + a' * b') ^ 2 ≤ (A + a' ^ 2) * (B + b' ^ 2) := by
    have hnn : 0 ≤ ∑ j ∈ s, a j * b j := Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hb j)
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_left hcs _) 2).trans ?_
    nlinarith [sq_nonneg (Real.sqrt A * b' - a' * Real.sqrt B), Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hprod : ∑ j ∈ s, a j * b j + a' * b' ≤ Real.sqrt (A + a' ^ 2) * Real.sqrt (B + b' ^ 2) :=
    (Real.sqrt_mul (add_nonneg hA (sq_nonneg a')) (B + b' ^ 2)).symm ▸ Real.le_sqrt_of_sq_le h2d
  have hexp : (∑ j ∈ s, (a j + b j) ^ 2) + (a' + b') ^ 2 =
      (A + a' ^ 2) + (B + b' ^ 2) + 2 * ((∑ j ∈ s, a j * b j) + a' * b') := by
    simp_rw [add_sq, mul_assoc]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B]; ring
  rw [hexp, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith

private theorem wNorm_add_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) (f g : H) :
    wNorm P Pgt lam t₀ J (f + g) ≤ wNorm P Pgt lam t₀ J f + wNorm P Pgt lam t₀ J g := by
  let a (j : ℕ) := Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖P j f‖
  let b (j : ℕ) := Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖P j g‖
  let a' := Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖Pgt f‖
  let b' := Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖Pgt g‖
  have hsq (h : H) : wNorm P Pgt lam t₀ J h = Real.sqrt ((∑ j ∈ Finset.range (J + 1),
      (Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖P j h‖) ^ 2) +
      (Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖Pgt h‖) ^ 2) := by
    rw [wNorm]; simp_rw [mul_pow, exp_half_sq]
  have hl : wNorm P Pgt lam t₀ J (f + g) ≤
      Real.sqrt ((∑ j ∈ Finset.range (J + 1), (a j + b j) ^ 2) + (a' + b') ^ 2) := by
    rw [wNorm]; refine Real.sqrt_le_sqrt (add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_) <;>
      (rw [← exp_half_sq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (by rw [map_add]; exact norm_add_le _ _)
          (by positivity)).trans_eq (mul_add _ _ _)) 2)
  rw [hsq f, hsq g]; exact hl.trans (sqrt_sum_sq_add_le _ a b a' b' (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (by positivity) (by positivity))

private theorem wNorm_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) (r : ℝ) (f : H) :
    wNorm P Pgt lam t₀ J (r • f) = |r| * wNorm P Pgt lam t₀ J f := by
  rw [wNorm, wNorm]; simp_rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    mul_left_comm (Real.exp _), ← Finset.mul_sum, ← mul_add, Real.sqrt_mul (sq_nonneg |r|),
    Real.sqrt_sq (abs_nonneg r)]

private theorem wNorm_mono_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) {f g : H}
    (hP : ∀ j ∈ Finset.range (J + 1), ‖P j f‖ ≤ ‖P j g‖) (hgt : ‖Pgt f‖ ≤ ‖Pgt g‖) :
    wNorm P Pgt lam t₀ J f ≤ wNorm P Pgt lam t₀ J g := by
  rw [wNorm, wNorm]; exact Real.sqrt_le_sqrt (add_le_add
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hP j hj) 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgt 2) (by positivity)))

private theorem continuousOn_finsetSum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (S : Finset ι) (f : ι → α → β) {s : Set α}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    intro x hx
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t) x hx).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x hx)

private theorem wNorm_le_sum_shell {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) (f : H) :
    wNorm P Pgt lam t₀ J f ≤ (∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖P j f‖) +
        Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖Pgt f‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  let c (j : ℕ) := Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖P j f‖
  let c' := Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖Pgt f‖
  have h1 : (∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ)) * ‖P j f‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖Pgt f‖ ^ 2 =
      (∑ j ∈ Finset.range (J + 1), c j ^ 2) + c' ^ 2 := by simp only [c, c', mul_pow, exp_half_sq]
  rw [h1, add_sq]
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range (J + 1)) (f := c)
    (fun _ _ ↦ by positivity)
  have hc' : 0 ≤ (∑ j ∈ Finset.range (J + 1), c j) * c' :=
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ show 0 ≤ c j by positivity) (by positivity)
  linarith

private theorem wNorm_equiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) {lam t₀ : ℝ} (ht : 0 ≤ t₀) (J : ℕ) (f : H)
    (hnorm : ‖f‖ ^ 2 = (∑ j ∈ Finset.range (J + 1), ‖P j f‖ ^ 2) + ‖Pgt f‖ ^ 2) :
    Real.exp (min lam 0 * t₀ * (J : ℝ) / 2) * ‖f‖ ≤ wNorm P Pgt lam t₀ J f ∧
      wNorm P Pgt lam t₀ J f ≤ Real.exp (max lam 0 * t₀ * (J : ℝ) / 2) * ‖f‖ := by
  have hnn : 0 ≤ wNorm P Pgt lam t₀ J f := Real.sqrt_nonneg _
  have h1 : lam * t₀ ≤ max lam 0 * t₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  have h2 : min lam 0 * t₀ ≤ lam * t₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
  have h3 : min lam 0 * t₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) ht
  have h4 : 0 ≤ max lam 0 * t₀ := mul_nonneg (le_max_right _ _) ht
  refine ⟨(sq_le_sq₀ (by positivity) hnn).mp ?_, (sq_le_sq₀ hnn (by positivity)).mp ?_⟩
  · rw [mul_pow, exp_half_sq, hnorm, mul_add, Finset.mul_sum, wNorm_sq_eq]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        Nat.cast_nonneg (α := ℝ) j])) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) J])) (sq_nonneg _))
  · rw [mul_pow, exp_half_sq, wNorm_sq_eq, hnorm, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        Nat.cast_nonneg (α := ℝ) j])) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) J])) (sq_nonneg _))

private theorem continuous_wNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) :
    Continuous (wNorm P Pgt lam t₀ J) := by
  rw [show wNorm P Pgt lam t₀ J = fun f ↦ Real.sqrt ((∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖P j f‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖Pgt f‖ ^ 2) from rfl]
  exact Real.continuous_sqrt.comp ((continuousOn_univ.mp (continuousOn_finsetSum
    (Finset.range (J + 1)) (fun j f ↦ Real.exp (lam * t₀ * (j : ℝ)) * ‖P j f‖ ^ 2)
    fun j _ ↦ (continuous_const.mul ((P j).continuous.norm.pow 2)).continuousOn)).add
    (continuous_const.mul (Pgt.continuous.norm.pow 2)))

private theorem wNorm_shell_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) {lam t₀ : ℝ} {j J : ℕ} (h : j ≤ J) (f : H) :
    Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖P j f‖ ≤ wNorm P Pgt lam t₀ J f := by
  refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, exp_half_sq, Real.sq_sqrt (by positivity)]
  exact le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun k : ℕ ↦
    Real.exp (lam * t₀ * (k : ℝ)) * ‖P k f‖ ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) (by positivity)

private theorem wNorm_gt_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Pgt : H →L[ℝ] H) (lam t₀ : ℝ) (J : ℕ) (f : H) :
    Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖Pgt f‖ ≤ wNorm P Pgt lam t₀ J f := by
  refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, exp_half_sq, Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity) le_rfl

/-- Exponentially weighted norm $\norm{f}{X_J^s(\lambda, t_0)}$. -/
def xNorm (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) : ℝ :=
  Real.sqrt ((∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ)) * ‖projShell j f‖ ^ 2) +
    Real.exp (lam * t₀ * (J : ℝ)) * ‖projGt J f‖ ^ 2)

theorem xNorm_def (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J f = Real.sqrt ((∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖projShell j f‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖projGt J f‖ ^ 2) := by rw [xNorm]

theorem xNorm_nonneg (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    0 ≤ xNorm d s lam t₀ J f := Real.sqrt_nonneg _

theorem xNorm_sq_eq (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J f ^ 2 = (∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖projShell j f‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖projGt J f‖ ^ 2 := wNorm_sq_eq _ _ _ _ _ _

/-- Exponentially weighted matrix norm $\norm{F}{X_J^s(\lambda, t_0)}$. -/
def xMatNorm (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) : ℝ :=
  Real.sqrt ((∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ)) *
    ‖projShellMat j F‖ ^ 2) + Real.exp (lam * t₀ * (J : ℝ)) * ‖projGtMat J F‖ ^ 2)

theorem xMatNorm_def (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) :
    xMatNorm d s lam t₀ J F = Real.sqrt ((∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖projShellMat j F‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖projGtMat J F‖ ^ 2) := by rw [xMatNorm]

theorem xMatNorm_nonneg (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) :
    0 ≤ xMatNorm d s lam t₀ J F := Real.sqrt_nonneg _

theorem xMatNorm_sq_eq (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) :
    xMatNorm d s lam t₀ J F ^ 2 = (∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖projShellMat j F‖ ^ 2) +
      Real.exp (lam * t₀ * (J : ℝ)) * ‖projGtMat J F‖ ^ 2 := wNorm_sq_eq _ _ _ _ _ _

theorem xNorm_add_le (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f g : Hdot d s) :
    xNorm d s lam t₀ J (f + g) ≤ xNorm d s lam t₀ J f + xNorm d s lam t₀ J g :=
  wNorm_add_le _ _ _ _ _ _ _
theorem xMatNorm_add_le (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F G : HdotMat d s) :
    xMatNorm d s lam t₀ J (F + G) ≤ xMatNorm d s lam t₀ J F + xMatNorm d s lam t₀ J G :=
  wNorm_add_le _ _ _ _ _ _ _
@[simp] theorem xNorm_zero (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) : xNorm d s lam t₀ J 0 = 0 := by
  simp [xNorm]
@[simp] theorem xMatNorm_zero (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) : xMatNorm d s lam t₀ J 0 = 0 := by
  simp [xMatNorm]
theorem xNorm_smul (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (r : ℝ) (f : Hdot d s) :
    xNorm d s lam t₀ J (r • f) = |r| * xNorm d s lam t₀ J f := wNorm_smul _ _ _ _ _ _ _
theorem xMatNorm_smul (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (r : ℝ) (F : HdotMat d s) :
    xMatNorm d s lam t₀ J (r • F) = |r| * xMatNorm d s lam t₀ J F := wNorm_smul _ _ _ _ _ _ _
@[simp] theorem xNorm_neg (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J (-f) = xNorm d s lam t₀ J f := by simpa using xNorm_smul d s lam t₀ J (-1) f
@[simp] theorem xMatNorm_neg (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) :
    xMatNorm d s lam t₀ J (-F) = xMatNorm d s lam t₀ J F := by
  simpa using xMatNorm_smul d s lam t₀ J (-1) F

theorem xNorm_eq_zero_iff (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ xNorm_zero d s lam t₀ J⟩
  have hsq : xNorm d s lam t₀ J f ^ 2 = 0 := by simp [h]
  rw [xNorm_sq_eq] at hsq
  have hsum0 : ∑ j ∈ Finset.range (J + 1),
      Real.exp (lam * t₀ * (j : ℝ)) * ‖projShell j f‖ ^ 2 = 0 :=
    le_antisymm (hsq ▸ le_add_of_nonneg_right (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hterm : ∀ j ∈ Finset.range (J + 1), projShell j f = 0 := fun j hj ↦ norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      by positivity).mp hsum0 j hj)).resolve_left (Real.exp_pos _).ne'))
  have hgt : projGt J f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith)).resolve_left (Real.exp_pos _).ne'))
  rw [← projLe_add_projGt J f, projLe_eq_sum_projShell, hgt, Finset.sum_eq_zero hterm, zero_add]

theorem xNorm_lerayProj_le (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J (lerayProj f) ≤ xNorm d s lam t₀ J f :=
  wNorm_mono_norm _ _ _ _ _ (fun j _ ↦ by rw [projShell_lerayProj]; exact norm_lerayProj_le _)
    (by rw [projGt_lerayProj]; exact norm_lerayProj_le _)

theorem xNorm_heatSemigroup_le (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (t : ℝ) (f : Hdot d s) :
    xNorm d s lam t₀ J (heatSemigroup t f) ≤ xNorm d s lam t₀ J f :=
  wNorm_mono_norm _ _ _ _ _
    (fun j _ ↦ by rw [projShell_heatSemigroup]; exact norm_heatSemigroup_le t _)
    (by rw [projGt_heatSemigroup]; exact norm_heatSemigroup_le t _)

theorem xNorm_projLe_le (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J (projLe J f) ≤ xNorm d s lam t₀ J f :=
  wNorm_mono_norm _ _ _ _ _
    (fun j hj ↦ by rw [projShell_projLe_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])
    (by rw [projGt_projLe, norm_zero]; exact norm_nonneg _)

theorem xNorm_projGt_le (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J (projGt J f) ≤ xNorm d s lam t₀ J f :=
  wNorm_mono_norm _ _ _ _ _ (fun j hj ↦ by
    rw [projShell_projGt_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), norm_zero]
    exact norm_nonneg _) (by rw [projGt_idem])

theorem xNorm_mono_time {d : ℕ} {s lam t₁ t₂ : ℝ} (hlam : 0 ≤ lam) (ht : t₁ ≤ t₂) (J : ℕ)
    (f : Hdot d s) : xNorm d s lam t₁ J f ≤ xNorm d s lam t₂ J f := by
  rw [xNorm, xNorm]; refine Real.sqrt_le_sqrt (add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_) <;>
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hlam) (Nat.cast_nonneg _))) (sq_nonneg _)

theorem xNorm_mono_time_le {d : ℕ} {s lam t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₂ J f ≤
      Real.exp (max lam 0 * (t₂ - t₁) * (J : ℝ) / 2) * xNorm d s lam t₁ J f := by
  refine (sq_le_sq₀ (xNorm_nonneg _ _ _ _ _ _)
    (mul_nonneg (Real.exp_pos _).le (xNorm_nonneg _ _ _ _ _ _))).mp ?_
  have h1 := mul_le_mul_of_nonneg_right (le_max_left lam 0) (sub_nonneg.mpr ht)
  have h2 : 0 ≤ max lam 0 * (t₂ - t₁) := mul_nonneg (le_max_right _ _) (sub_nonneg.mpr ht)
  rw [mul_pow, exp_half_sq, xNorm_sq_eq, xNorm_sq_eq, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_ <;>
    (rw [← mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (sq_nonneg _))
  · nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      Nat.cast_nonneg (α := ℝ) j]
  · nlinarith [Nat.cast_nonneg (α := ℝ) J]

theorem xNorm_equiv_hdot {d : ℕ} {s lam t₀ : ℝ} (ht : 0 ≤ t₀) (J : ℕ) (f : Hdot d s) :
    Real.exp (min lam 0 * t₀ * (J : ℝ) / 2) * ‖f‖ ≤ xNorm d s lam t₀ J f ∧
      xNorm d s lam t₀ J f ≤ Real.exp (max lam 0 * t₀ * (J : ℝ) / 2) * ‖f‖ :=
  wNorm_equiv _ _ ht J f (norm_sq_eq_sum_projShell_sq_add_projGt_sq J f)

theorem norm_le_xNorm {d : ℕ} {s lam t₀ : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t₀) (J : ℕ)
    (f : Hdot d s) : ‖f‖ ≤ xNorm d s lam t₀ J f := by
  have h := (xNorm_equiv_hdot (lam := lam) ht J f).1
  rwa [min_eq_right hlam, zero_mul, zero_mul, zero_div, Real.exp_zero, one_mul] at h

theorem xNorm_le_exp_norm {d : ℕ} {s lam t₀ : ℝ} (ht : 0 ≤ t₀) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J f ≤ Real.exp (max lam 0 * t₀ * (J : ℝ) / 2) * ‖f‖ :=
  (xNorm_equiv_hdot ht J f).2

theorem norm_le_xMatNorm {d : ℕ} {s lam t₀ : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t₀) (J : ℕ)
    (F : HdotMat d s) : ‖F‖ ≤ xMatNorm d s lam t₀ J F := by
  have h := (wNorm_equiv projShellMat (projGtMat J) (lam := lam) ht J F
    (norm_mat_sq_eq_sum_projShellMat_sq_add_projGtMat_sq J F)).1
  rwa [min_eq_right hlam, zero_mul, zero_mul, zero_div, Real.exp_zero, one_mul] at h

theorem xMatNorm_le_exp_norm {d : ℕ} {s lam t₀ : ℝ} (ht : 0 ≤ t₀) (J : ℕ) (F : HdotMat d s) :
    xMatNorm d s lam t₀ J F ≤ Real.exp (max lam 0 * t₀ * (J : ℝ) / 2) * ‖F‖ :=
  (wNorm_equiv projShellMat (projGtMat J) ht J F
    (norm_mat_sq_eq_sum_projShellMat_sq_add_projGtMat_sq J F)).2

theorem continuous_xNorm (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) : Continuous (xNorm d s lam t₀ J) :=
  continuous_wNorm _ _ _ _ _
theorem continuous_xMatNorm (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) : Continuous (xMatNorm d s lam t₀ J) :=
  continuous_wNorm _ _ _ _ _

theorem exp_half_mul_norm_projShell_le_xNorm {d : ℕ} {s lam t₀ : ℝ} {j J : ℕ} (h : j ≤ J)
    (f : Hdot d s) :
    Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖projShell j f‖ ≤ xNorm d s lam t₀ J f :=
  wNorm_shell_le _ _ h f
theorem exp_half_mul_norm_projGt_le_xNorm (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖projGt J f‖ ≤ xNorm d s lam t₀ J f :=
  wNorm_gt_le projShell (projGt J) lam t₀ J f
theorem exp_half_mul_norm_projShellMat_le_xMatNorm {d : ℕ} {s lam t₀ : ℝ} {j J : ℕ} (h : j ≤ J)
    (F : HdotMat d s) :
    Real.exp (lam * t₀ * (j : ℝ) / 2) * ‖projShellMat j F‖ ≤ xMatNorm d s lam t₀ J F :=
  wNorm_shell_le _ _ h F
theorem exp_half_mul_norm_projGtMat_le_xMatNorm (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) :
    Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖projGtMat J F‖ ≤ xMatNorm d s lam t₀ J F :=
  wNorm_gt_le projShellMat (projGtMat J) lam t₀ J F

theorem xNorm_projGt (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J (projGt J f) = Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖projGt J f‖ := by
  rw [xNorm, Finset.sum_eq_zero fun j hj ↦ by
    rw [projShell_projGt_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) f]; simp,
    zero_add, projGt_idem, ← exp_half_sq, ← mul_pow, Real.sqrt_sq (by positivity)]
theorem xNorm_le_sum_projShell (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    xNorm d s lam t₀ J f ≤ (∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ) / 2) *
      ‖projShell j f‖) + Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖projGt J f‖ :=
  wNorm_le_sum_shell _ _ _ _ _ _
theorem xMatNorm_le_sum_projShellMat (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (F : HdotMat d s) :
    xMatNorm d s lam t₀ J F ≤ (∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ) / 2) *
      ‖projShellMat j F‖) + Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖projGtMat J F‖ :=
  wNorm_le_sum_shell _ _ _ _ _ _

/-! ### 3. Lemma 2.5: Two Bilinear Estimates in $X_J^s(\lambda, t_0)$ -/

private theorem mul_exp_neg_le_of_exp_mul_le {a b c : ℝ} (h : Real.exp a * b ≤ c) :
    b ≤ Real.exp (-a) * c :=
  (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq' (by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])

private theorem pow_le_const_mul_exp {p : ℕ} (hp : 1 ≤ p) {η t₁ t₀ y : ℝ}
    (hη : 0 < η) (ht₁ : 0 < t₁) (ht : t₁ ≤ t₀) (hy : 0 ≤ y) :
    y ^ p ≤ ((p : ℝ) / (η * t₁)) ^ p * Real.exp (η * t₀ * y) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set a : ℝ := η * t₁ / (p : ℝ); have ha : 0 < a := by positivity
  have h1 : (a * y) ^ p ≤ Real.exp (η * t₁ * y) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a * y)]) p).trans_eq
      ((Real.exp_nat_mul (a * y) p).symm.trans (congrArg Real.exp (by simp [a]; field_simp)))
  have hdiv := mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hη.le) hy)))
    (show 0 ≤ a⁻¹ ^ p by positivity)
  rwa [← mul_pow, inv_mul_cancel_left₀ ha.ne', inv_div] at hdiv

private theorem advectHdot_sum_left {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (S : Finset ℕ)
    (u : ℕ → Hdot d s) (v : Hdot d (s + 1)) :
    advectHdot hs (∑ k ∈ S, u k) v = ∑ k ∈ S, advectHdot hs (u k) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, advectHdot_add_left, ih]

private theorem advectHdot_sum_right {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (S : Finset ℕ)
    (u : Hdot d s) (v : ℕ → Hdot d (s + 1)) :
    advectHdot hs u (∑ ℓ ∈ S, v ℓ) = ∑ ℓ ∈ S, advectHdot hs u (v ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, advectHdot_add_right, ih]

private theorem projShell_projShellTo_self {d : ℕ} (s₁ s₂ : ℝ) (ℓ : ℕ) (g : Hdot d s₁) :
    projShell ℓ (projShellTo s₁ s₂ ℓ g) = projShellTo s₁ s₂ ℓ g := by
  ext n; simp only [fourierCoeff_projShell, fourierCoeff_projShellTo]; split_ifs <;> rfl

private theorem advect_proj_bound {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {C₀ lam t₀ t₂ : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hadv : ∀ (u : Hdot d s) (v : Hdot d (s + 1)), ‖advectHdot hs u v‖ ≤ C₀ * ‖u‖ * ‖v‖)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (ht₀0 : 0 ≤ t₀) (ht₀2 : t₀ ≤ t₂) {J j0 m : ℕ}
    (hj0 : j0 ≤ J) (hm : j0 ≤ m) (f g : Hdot d s) (P : Hdot d s →L[ℝ] Hdot d s)
    (hP_norm : ∀ w, ‖P w‖ ≤ ‖w‖) (hP_zero : ∀ k ℓ, (k, ℓ) ∉ lambdaSet m →
      P (advectHdot hs (projShell k f) (projShellTo s (s + 1) ℓ g)) = 0) :
    Real.exp (lam * t₀ * (j0 : ℝ) / 2) * ‖P (advectHdot hs f (projLeTo s (s + 1) J g))‖ ≤
      2 * C₀ * Real.exp (2 * t₂) * ((J : ℝ) + 1) ^ 2 * Real.sqrt J *
        Real.exp (lam * t₀ * (J : ℝ) / 4) *
        xNorm d s lam t₀ J f * xNorm d s lam t₀ J (projLe J g) := by
  classical
  set Xf := xNorm d s lam t₀ J f; set Xg := xNorm d s lam t₀ J (projLe J g)
  have hXf : 0 ≤ Xf := xNorm_nonneg _ _ _ _ _ _; have hXg : 0 ≤ Xg := xNorm_nonneg _ _ _ _ _ _
  let E (x : ℝ) : ℝ := Real.exp (lam * t₀ * x / 2)
  have hE_add (x y : ℝ) : E x * E y = E (x + y) := by simp only [E, ← Real.exp_add]; congr 1; ring
  have hgl (ℓ : ℕ) (hℓ : ℓ ≤ J) : ‖projShellTo s (s + 1) ℓ g‖ ≤ Real.sqrt J * E (-ℓ) * Xg := by
    rw [norm_projShellTo_add_one s ℓ g, ← projShell_projLe_of_le hℓ g]
    have hgℓ := mul_exp_neg_le_of_exp_mul_le
      (exp_half_mul_norm_projShell_le_xNorm (lam := lam) (t₀ := t₀) hℓ (projLe J g))
    rw [show -(lam * t₀ * (ℓ : ℝ) / 2) = lam * t₀ * (-(ℓ : ℝ)) / 2 by ring] at hgℓ
    exact (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hℓ)) hgℓ (norm_nonneg _)
      (by positivity)).trans_eq (by simp only [E, Xg]; ring)
  have hterm_le (k ℓ : ℕ) (hk : k ≤ J) (hℓ : ℓ ≤ J) :
      ‖advectHdot hs (projShell k f) (projShellTo s (s + 1) ℓ g)‖ ≤
        C₀ * Real.sqrt J * E (-((k : ℝ) + (ℓ : ℝ))) * Xf * Xg := by
    have hfk := mul_exp_neg_le_of_exp_mul_le
      (exp_half_mul_norm_projShell_le_xNorm (lam := lam) (t₀ := t₀) hk f)
    rw [show -(lam * t₀ * (k : ℝ) / 2) = lam * t₀ * (-(k : ℝ)) / 2 by ring] at hfk
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hfk hC₀) (hgl ℓ hℓ) (norm_nonneg _)
      (by positivity)
    refine (hadv _ _).trans (h1.trans_eq ?_)
    have hadd := hE_add (-(k : ℝ)) (-(ℓ : ℝ))
    rw [show -(k : ℝ) + -(ℓ : ℝ) = -((k : ℝ) + (ℓ : ℝ)) by ring] at hadd
    simp only [E, Xf] at hadd ⊢; linear_combination Xf * Xg * (C₀ * Real.sqrt J) * hadd
  have hgt_le (ℓ : ℕ) (hℓ : ℓ ≤ J) :
      ‖advectHdot hs (projGt J f) (projShellTo s (s + 1) ℓ g)‖ ≤
        C₀ * Real.sqrt J * E (-J) * Xf * Xg := by
    have hfg := mul_exp_neg_le_of_exp_mul_le (exp_half_mul_norm_projGt_le_xNorm d s lam t₀ J f)
    have hgl' : ‖projShellTo s (s + 1) ℓ g‖ ≤ Real.sqrt J * Xg := (hgl ℓ hℓ).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (by nlinarith [mul_nonneg hlam0 ht₀0, Nat.cast_nonneg (α := ℝ) ℓ]))) hXg)
    exact (hadv _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hfg hC₀) hgl'
      (norm_nonneg _) (by positivity)).trans_eq (by simp only [E, Xf]; ring))
  have hexp : P (advectHdot hs f (projLeTo s (s + 1) J g)) =
      (∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
        P (advectHdot hs (projShell k f) (projShellTo s (s + 1) ℓ g))) +
      ∑ ℓ ∈ Finset.range (J + 1),
        P (advectHdot hs (projGt J f) (projShellTo s (s + 1) ℓ g)) := by
    conv_lhs => rw [← projLe_add_projGt J f, projLe_eq_sum_projShell, projLeTo, sum_apply]
    rw [advectHdot_add_left, map_add, advectHdot_sum_left, map_sum, advectHdot_sum_right, map_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [advectHdot_sum_right, map_sum]
  have hnorm : ‖P (advectHdot hs f (projLeTo s (s + 1) J g))‖ ≤
      (∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1), if (k, ℓ) ∈ lambdaSet m then
        ‖advectHdot hs (projShell k f) (projShellTo s (s + 1) ℓ g)‖ else 0) +
      ∑ ℓ ∈ Finset.range (J + 1), ‖advectHdot hs (projGt J f) (projShellTo s (s + 1) ℓ g)‖ := by
    rw [hexp]; refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ hP_norm _)))
    split_ifs with hkl; exacts [hP_norm _, by rw [hP_zero k ℓ hkl, norm_zero]]
  let B : ℝ := 2 * C₀ * Real.exp (2 * t₂) * ((J : ℝ) + 1) ^ 2 * Real.sqrt J *
    E ((J : ℝ) / 2) * Xf * Xg
  have hMnn : 0 ≤ C₀ * Real.sqrt J * Real.exp (2 * t₂) * E ((J : ℝ) / 2) * Xf * Xg := by
    dsimp [E]; positivity
  have h1 : E j0 * (∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
      if (k, ℓ) ∈ lambdaSet m then
        ‖advectHdot hs (projShell k f) (projShellTo s (s + 1) ℓ g)‖ else 0) ≤ B / 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _ ∈ Finset.range (J + 1),
      C₀ * Real.sqrt J * (Real.exp (2 * t₂) * E ((J : ℝ) / 2)) * Xf * Xg)
      fun k hk ↦ ?_).trans ?_
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      split_ifs with hkl
      · have hexp_le : E j0 * E (-((k : ℝ) + (ℓ : ℝ))) ≤ Real.exp (2 * t₂) * E ((J : ℝ) / 2) := by
          rw [hE_add]; refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_add _ _)
          have hlamt : lam * t₀ ≤ 2 * t₂ := by nlinarith
          nlinarith [(lambdaSet_inequalities hkl).1, show (j0 : ℝ) ≤ m from
            Nat.cast_le.mpr hm, show (j0 : ℝ) ≤ J from Nat.cast_le.mpr hj0, mul_nonneg hlam0 ht₀0]
        refine (mul_le_mul_of_nonneg_left (hterm_le k ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp
          hk)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))) (Real.exp_pos _).le).trans ?_
        calc E j0 * (C₀ * Real.sqrt J * E (-((k : ℝ) + (ℓ : ℝ))) * Xf * Xg)
            = C₀ * Real.sqrt J * (E j0 * E (-((k : ℝ) + (ℓ : ℝ)))) * Xf * Xg := by ring
          _ ≤ C₀ * Real.sqrt J * (Real.exp (2 * t₂) * E ((J : ℝ) / 2)) * Xf * Xg := by gcongr
      · rw [mul_zero]; dsimp [E]; positivity
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, B]; push_cast; ring_nf; rfl
  have h2 : E j0 * ∑ ℓ ∈ Finset.range (J + 1),
      ‖advectHdot hs (projGt J f) (projShellTo s (s + 1) ℓ g)‖ ≤ B / 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ C₀ * Real.sqrt J *
      (Real.exp (2 * t₂) * E ((J : ℝ) / 2)) * Xf * Xg) fun ℓ hℓ ↦ ?_).trans ?_
    · have hexp_le : E j0 * E (-J) ≤ Real.exp (2 * t₂) * E ((J : ℝ) / 2) := by
        rw [hE_add]; refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_add _ _)
        have hlamt : lam * t₀ ≤ 2 * t₂ := by nlinarith
        nlinarith [show (j0 : ℝ) ≤ J from Nat.cast_le.mpr hj0,
          mul_nonneg hlam0 ht₀0]
      refine (mul_le_mul_of_nonneg_left (hgt_le ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
        (Real.exp_pos _).le).trans ?_
      calc E j0 * (C₀ * Real.sqrt J * E (-J) * Xf * Xg)
          = C₀ * Real.sqrt J * (E j0 * E (-J)) * Xf * Xg := by ring
        _ ≤ C₀ * Real.sqrt J * (Real.exp (2 * t₂) * E ((J : ℝ) / 2)) * Xf * Xg := by gcongr
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, B]; push_cast
      nlinarith [show (J : ℝ) + 1 ≤ ((J : ℝ) + 1) ^ 2 by nlinarith]
  exact ((mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans_eq (mul_add _ _ _)).trans
    ((add_le_add h1 h2).trans_eq (by dsimp only [B, E]; rw [add_halves]; congr 3; ring))

/-- Lemma 2.5 (`\label{lem:X prod est}`, `\eqref{eqn:X prod est low freq}`): low-frequency
advection estimate in $X_J^s(\lambda, t_0)$, uniform on compact $t_0 \in [t_1, t_2]$. -/
theorem xNorm_advectHdot_projLeTo_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {η t₁ t₂ : ℝ}
    (hη : 0 < η) (ht₁ : 0 < t₁) (_ht : t₁ ≤ t₂) :
    ∃ C > 0, ∀ (lam t₀ : ℝ), lam ∈ Set.Icc 0 2 → t₀ ∈ Set.Icc t₁ t₂ → ∀ (J : ℕ), 1 ≤ J →
      ∀ (f g : Hdot d s),
        xNorm d s lam t₀ J (advectHdot hs f (projLeTo s (s + 1) J g)) ≤
          C * Real.exp ((lam / 4 + η) * t₀ * (J : ℝ)) *
            xNorm d s lam t₀ J f * xNorm d s lam t₀ J (projLe J g) := by
  obtain ⟨C₀, hC₀, hadv⟩ := norm_advectHdot_le hs
  let Mpoly : ℝ := (4 / (η * t₁)) ^ 4
  refine ⟨24 * C₀ * Real.exp (2 * t₂) * Mpoly, by positivity, fun lam t₀ hlam ht₀ J hJ f g ↦ ?_⟩
  set Xf := xNorm d s lam t₀ J f; set Xg := xNorm d s lam t₀ J (projLe J g)
  have hXf : 0 ≤ Xf := xNorm_nonneg _ _ _ _ _ _; have hXg : 0 ≤ Xg := xNorm_nonneg _ _ _ _ _ _
  have ht₀0 : 0 ≤ t₀ := ht₁.le.trans ht₀.1
  have hshell (j : ℕ) (hj : j ≤ J) := advect_proj_bound hs hC₀.le hadv hlam.1 hlam.2 ht₀0 ht₀.2
    hj le_rfl f g (projShell j) (norm_projShell_le j) fun k ℓ hkl ↦ by
      rw [← projShell_projShellTo_self s (s + 1) ℓ g]
      exact projShell_advectHdot_projShell_eq_zero hs hkl _ _
  have hgt_bd := advect_proj_bound hs hC₀.le hadv hlam.1 hlam.2 ht₀0 ht₀.2 le_rfl (Nat.le_succ J)
    f g (projGt J) (norm_projGt_le J) fun k ℓ hkl ↦ by
      rw [← projShell_projShellTo_self s (s + 1) ℓ g]
      exact projGt_advectHdot_projShell_eq_zero hs hkl _ _
  have htot := (xNorm_le_sum_projShell d s lam t₀ J _).trans
    (add_le_add (Finset.sum_le_sum fun j hj ↦
      hshell j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hgt_bd)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at htot
  have h1J : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
  have hpoly : ((J : ℝ) + 2) * (((J : ℝ) + 1) ^ 2 * Real.sqrt J) ≤ 12 * (J : ℝ) ^ 4 :=
    (mul_le_mul (show (J : ℝ) + 2 ≤ 3 * J by linarith) (mul_le_mul (pow_le_pow_left₀
      (by positivity) (show (J : ℝ) + 1 ≤ 2 * J by linarith) 2) (Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg J, by nlinarith⟩) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hexpJ : (J : ℝ) ^ 4 ≤ Mpoly * Real.exp (η * t₀ * (J : ℝ)) :=
    pow_le_const_mul_exp (by decide : 1 ≤ 4) hη ht₁ ht₀.1 (Nat.cast_nonneg J)
  refine htot.trans ?_
  calc ((J : ℝ) + 1) * (2 * C₀ * Real.exp (2 * t₂) * ((J : ℝ) + 1) ^ 2 * Real.sqrt J *
        Real.exp (lam * t₀ * (J : ℝ) / 4) * Xf * Xg) +
        2 * C₀ * Real.exp (2 * t₂) * ((J : ℝ) + 1) ^ 2 * Real.sqrt J *
          Real.exp (lam * t₀ * (J : ℝ) / 4) * Xf * Xg
      = 2 * C₀ * Real.exp (2 * t₂) * (((J : ℝ) + 2) * (((J : ℝ) + 1) ^ 2 * Real.sqrt J)) *
          Real.exp (lam * t₀ * (J : ℝ) / 4) * Xf * Xg := by ring
    _ ≤ 2 * C₀ * Real.exp (2 * t₂) * (12 * (J : ℝ) ^ 4) *
          Real.exp (lam * t₀ * (J : ℝ) / 4) * Xf * Xg := by gcongr
    _ ≤ 2 * C₀ * Real.exp (2 * t₂) * (12 * (Mpoly * Real.exp (η * t₀ * (J : ℝ)))) *
          Real.exp (lam * t₀ * (J : ℝ) / 4) * Xf * Xg := by gcongr
    _ = 24 * C₀ * Real.exp (2 * t₂) * Mpoly * (Real.exp (η * t₀ * (J : ℝ)) *
          Real.exp (lam * t₀ * (J : ℝ) / 4)) * Xf * Xg := by ring
    _ = _ := by rw [← Real.exp_add, show η * t₀ * (J : ℝ) + lam * t₀ * (J : ℝ) / 4 =
          (lam / 4 + η) * t₀ * (J : ℝ) by ring]

/-- Lemma 2.5 (`\label{lem:X prod est}`, `\eqref{eqn:X prod est low freq}`) for `nseB`. -/
theorem xNorm_nseB_projLeTo_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {η t₁ t₂ : ℝ}
    (hη : 0 < η) (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    ∃ C > 0, ∀ (lam t₀ : ℝ), lam ∈ Set.Icc 0 2 → t₀ ∈ Set.Icc t₁ t₂ → ∀ (J : ℕ), 1 ≤ J →
      ∀ (f g : Hdot d s),
        xNorm d s lam t₀ J (nseB hs f (projLeTo s (s + 1) J g)) ≤
          C * Real.exp ((lam / 4 + η) * t₀ * (J : ℝ)) *
            xNorm d s lam t₀ J f * xNorm d s lam t₀ J (projLe J g) := by
  obtain ⟨C, hC, hbd⟩ := xNorm_advectHdot_projLeTo_le hs hη ht₁ ht
  exact ⟨C, hC, fun lam t₀ hlam ht₀ J hJ f g ↦ by
    rw [nseB_def, xNorm_neg]
    exact (xNorm_lerayProj_le d s lam t₀ J _).trans (hbd lam t₀ hlam ht₀ J hJ f g)⟩

/-- Lemma 2.5 (`\label{lem:X prod est}`, `\eqref{eqn:X prod est high freq}`): high-frequency
outer-product estimate in $X_J^s(\lambda, t_0)$, uniform in $\lambda \ge 0, t_0 \ge 0, J$. -/
theorem xMatNorm_outerHdot_projGt_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ (lam t₀ : ℝ), 0 ≤ lam → 0 ≤ t₀ → ∀ (J : ℕ) (f g : Hdot d s),
      xMatNorm d s lam t₀ J (outerHdot hs f (projGt J g)) ≤
        C * xNorm d s lam t₀ J f * xNorm d s lam t₀ J (projGt J g) := by
  obtain ⟨C, hC, hbd⟩ := norm_outerHdot_le hs
  refine ⟨C, hC, fun lam t₀ hlam ht₀ J f g ↦ ?_⟩
  have h1 : xMatNorm d s lam t₀ J (outerHdot hs f (projGt J g)) ≤
      Real.exp (lam * t₀ * (J : ℝ) / 2) * ‖outerHdot hs f (projGt J g)‖ := by
    simpa [max_eq_left hlam] using xMatNorm_le_exp_norm (lam := lam) ht₀ J _
  have h3 := norm_le_xNorm hlam ht₀ J f
  refine h1.trans ((mul_le_mul_of_nonneg_left (hbd f (projGt J g)) (by positivity)).trans ?_)
  calc Real.exp (lam * t₀ * (J : ℝ) / 2) * (C * ‖f‖ * ‖projGt J g‖)
      = C * ‖f‖ * xNorm d s lam t₀ J (projGt J g) := by rw [xNorm_projGt]; ring
    _ ≤ C * xNorm d s lam t₀ J f * xNorm d s lam t₀ J (projGt J g) := by
        gcongr; exact xNorm_nonneg _ _ _ _ _ _

/-! ### 4. Lemma 2.6 (`\label{lem:Z>E}`, `\eqref{eqn:B bd}`): Nonlinearity Estimate -/

/-- Lemma 2.6 (`\label{lem:Z>E}`, `\eqref{eqn:B bd}`): bound on $\norm{B(v)}{X_J^s(\lambda, t)}^2$
for $v \in \dot{H}^{s+2}(\mathbb{T}^d)$ with $\norm{v}{\dot{H}^{s+2}} \le K$. -/
theorem xNorm_nseB_sq_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {τ t₁ t₂ : ℝ} (hτ : 0 < τ)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    ∃ C > 0, ∀ (lam t K : ℝ), lam ∈ Set.Icc 0 2 → t ∈ Set.Icc t₁ t₂ → 0 ≤ K →
      ∀ (J : ℕ), 1 ≤ J → ∀ (v : Hdot d (s + 2)), ‖v‖ ≤ K →
        xNorm d s lam t J (nseB hs (Hdot.embed (by linarith : s ≤ s + 2) v)
              (Hdot.embed (by linarith : s + 1 ≤ s + 2) v)) ^ 2 ≤
          C * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) *
            (xNorm d s lam t J (Hdot.embed (by linarith : s ≤ s + 2) v) ^ 4 +
              K * xNorm d s lam t J (Hdot.embed (by linarith : s ≤ s + 2) v) ^ 3) := by
  obtain ⟨C₁, hC₁, hlow⟩ := xNorm_nseB_projLeTo_le hs (half_pos hτ) ht₁ ht
  obtain ⟨C₂, hC₂, hhigh⟩ := norm_nseB_le hs
  refine ⟨max (2 * C₁ ^ 2) (2 * C₂ ^ 2), by positivity, fun lam t K hlam ht₀ hK J hJ v hvK ↦ ?_⟩
  set vs : Hdot d s := Hdot.embed (by linarith : s ≤ s + 2) v
  set vs1 : Hdot d (s + 1) := Hdot.embed (by linarith : s + 1 ≤ s + 2) v
  set Xv := xNorm d s lam t J vs
  have hXv : 0 ≤ Xv := xNorm_nonneg _ _ _ _ _ _
  have hlam0 : 0 ≤ lam := hlam.1; have ht0 : 0 ≤ t := ht₁.le.trans ht₀.1
  have hsplit : nseB hs vs vs1 =
      nseB hs vs (projLeTo s (s + 1) J vs) + nseB hs vs (projGt J vs1) := by
    have hle_eq : projLeTo s (s + 1) J vs = projLe J vs1 := by ext n; simp [vs, vs1]
    rw [hle_eq, ← nseB_add_right, projLe_add_projGt]
  have hsq : xNorm d s lam t J (nseB hs vs vs1) ^ 2 ≤
      2 * xNorm d s lam t J (nseB hs vs (projLeTo s (s + 1) J vs)) ^ 2 +
        2 * xNorm d s lam t J (nseB hs vs (projGt J vs1)) ^ 2 := by
    rw [hsplit]; nlinarith [pow_le_pow_left₀ (xNorm_nonneg _ _ _ _ _ _) (xNorm_add_le d s lam t J
      (nseB hs vs (projLeTo s (s + 1) J vs)) (nseB hs vs (projGt J vs1))) 2,
      sq_nonneg (xNorm d s lam t J (nseB hs vs (projLeTo s (s + 1) J vs)) -
        xNorm d s lam t J (nseB hs vs (projGt J vs1)))]
  have hterm1 : 2 * xNorm d s lam t J (nseB hs vs (projLeTo s (s + 1) J vs)) ^ 2 ≤
      2 * C₁ ^ 2 * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * Xv ^ 4 := by
    have hbd1 : xNorm d s lam t J (nseB hs vs (projLeTo s (s + 1) J vs)) ≤
        C₁ * Real.exp ((lam / 4 + τ / 2) * t * (J : ℝ)) * Xv ^ 2 :=
      (hlow lam t hlam ht₀ J hJ vs vs).trans (by
        rw [sq, mul_assoc]; gcongr; exact xNorm_projLe_le d s lam t J vs)
    have hpow := pow_le_pow_left₀ (xNorm_nonneg _ _ _ _ _ _) hbd1 2
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * ((lam / 4 + τ / 2) * t * (J : ℝ)) =
      (lam / 2 + τ) * t * (J : ℝ) by push_cast; ring] at hpow
    nlinarith
  have hterm2 : 2 * xNorm d s lam t J (nseB hs vs (projGt J vs1)) ^ 2 ≤
      2 * C₂ ^ 2 * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * (K * Xv ^ 3) := by
    have hmid : ‖projGt J vs1‖ ^ 2 ≤ ‖projGt J vs‖ * ‖projGt J v‖ := by
      let u : Hdot d (s + 2 * 1) := Hdot.embed (show s + 2 * 1 ≤ s + 2 by linarith) (projGt J v)
      have he1 : Hdot.embed (show s + 1 ≤ s + 2 * 1 by linarith) u = projGt J vs1 := by
        ext n; simp [u, vs1]
      have he2 : Hdot.embed (show s ≤ s + 2 * 1 by linarith) u = projGt J vs := by
        ext n; simp [u, vs]
      have h0 := Hdot.norm_sq_midpoint_le (s := s) (s' := 1) zero_le_one u
      rw [he1, he2] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (Hdot.norm_embed_le _ _) (norm_nonneg _))
    have hx_le : xNorm d s lam t J (nseB hs vs (projGt J vs1)) ^ 2 ≤
        Real.exp (lam * t * (J : ℝ)) * ‖nseB hs vs (projGt J vs1)‖ ^ 2 := by
      have h := xNorm_le_exp_norm (lam := lam) ht0 J (nseB hs vs (projGt J vs1))
      rw [max_eq_left hlam0] at h
      simpa [mul_pow, exp_half_sq] using pow_le_pow_left₀ (xNorm_nonneg _ _ _ _ _ _) h 2
    have hn_sq : ‖nseB hs vs (projGt J vs1)‖ ^ 2 ≤ C₂ ^ 2 * Xv ^ 2 *
        (Real.exp (-(lam * t * (J : ℝ) / 2)) * Xv * K) := by
      have hnb := pow_le_pow_left₀ (norm_nonneg _) (hhigh vs (projGt J vs1)) 2
      rw [mul_pow, mul_pow] at hnb
      have hp2 := hmid.trans (mul_le_mul (mul_exp_neg_le_of_exp_mul_le
        (exp_half_mul_norm_projGt_le_xNorm d s lam t J vs)) ((norm_projGt_le J v).trans hvK)
        (norm_nonneg _) (by positivity))
      exact hnb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_xNorm hlam0 ht0 J vs) 2) (sq_nonneg C₂)) hp2 (sq_nonneg _) (by positivity))
    have hexp_le : Real.exp (lam * t * (J : ℝ) / 2) ≤ Real.exp ((lam / 2 + τ) * t * (J : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℝ) J)])
    calc 2 * xNorm d s lam t J (nseB hs vs (projGt J vs1)) ^ 2
        ≤ 2 * (Real.exp (lam * t * (J : ℝ)) * (C₂ ^ 2 * Xv ^ 2 *
            (Real.exp (-(lam * t * (J : ℝ) / 2)) * Xv * K))) :=
          mul_le_mul_of_nonneg_left (hx_le.trans (mul_le_mul_of_nonneg_left hn_sq
            (by positivity))) zero_le_two
      _ = 2 * C₂ ^ 2 * (Real.exp (lam * t * (J : ℝ)) * Real.exp (-(lam * t * (J : ℝ) / 2))) *
            (K * Xv ^ 3) := by ring
      _ ≤ 2 * C₂ ^ 2 * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * (K * Xv ^ 3) := by
          rw [← Real.exp_add, show lam * t * (J : ℝ) + -(lam * t * (J : ℝ) / 2) =
            lam * t * (J : ℝ) / 2 by ring]; gcongr
  set Cmax := max (2 * C₁ ^ 2) (2 * C₂ ^ 2)
  have h1 : 2 * C₁ ^ 2 * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * Xv ^ 4 ≤
      Cmax * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * Xv ^ 4 := by gcongr; exact le_max_left _ _
  have h2 : 2 * C₂ ^ 2 * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * (K * Xv ^ 3) ≤
      Cmax * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) * (K * Xv ^ 3) := by
    gcongr; exact le_max_right _ _
  exact hsq.trans ((add_le_add hterm1 hterm2).trans ((add_le_add h1 h2).trans_eq (by ring)))

/-- Lemma 2.6 (`\label{lem:Z>E}`, `\eqref{eqn:B bd}`), $\dot{H}^\sigma(\mathbb{T}^d)$ form. -/
theorem xNorm_nseB_sq_le_of_le {d : ℕ} {s σ : ℝ} (hs : (d : ℝ) / 2 < s) (hσ : s + 2 ≤ σ)
    {τ t₁ t₂ : ℝ} (hτ : 0 < τ) (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    ∃ C > 0, ∀ (lam t K : ℝ), lam ∈ Set.Icc 0 2 → t ∈ Set.Icc t₁ t₂ → 0 ≤ K →
      ∀ (J : ℕ), 1 ≤ J → ∀ (v : Hdot d σ), ‖Hdot.embed hσ v‖ ≤ K →
        xNorm d s lam t J (nseB hs (Hdot.embed (by linarith : s ≤ σ) v)
              (Hdot.embed (by linarith : s + 1 ≤ σ) v)) ^ 2 ≤
          C * Real.exp ((lam / 2 + τ) * t * (J : ℝ)) *
            (xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ) v) ^ 4 +
              K * xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ) v) ^ 3) := by
  obtain ⟨C, hC, hbd⟩ := xNorm_nseB_sq_le hs hτ ht₁ ht
  refine ⟨C, hC, fun lam t K hlam ht₀ hK J hJ v hvK ↦ ?_⟩
  have he1 : Hdot.embed (by linarith : s ≤ s + 2) (Hdot.embed hσ v) =
      Hdot.embed (by linarith : s ≤ σ) v := Hdot.ext_fourierCoeff fun _ ↦ by simp
  have he2 : Hdot.embed (by linarith : s + 1 ≤ s + 2) (Hdot.embed hσ v) =
      Hdot.embed (by linarith : s + 1 ≤ σ) v := Hdot.ext_fourierCoeff fun _ ↦ by simp
  simpa only [he1, he2] using hbd lam t K hlam ht₀ hK J hJ (Hdot.embed hσ v) hvK

/-! ### 5. Lemma 2.7: Forced Heat and Mild Duhamel Bounds -/

@[simp] theorem projShell_torusLaplacian {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d (s + 2)) :
    projShell j (torusLaplacian u) = torusLaplacian (projShell j u) := by ext n; simp
@[simp] theorem projGt_torusLaplacian {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d (s + 2)) :
    projGt J (torusLaplacian u) = torusLaplacian (projGt J u) := by ext n; simp
@[simp] theorem projShell_matDivHdot {d : ℕ} {s : ℝ} (j : ℕ) (F : HdotMat d (s + 1)) :
    projShell j (matDivHdot F) = matDivHdot (projShellMat j F) := by
  ext n i; simp only [fourierCoeff_projShell, fourierCoeff_matDivHdot_apply,
    fourierCoeff_projShellMat]; split_ifs <;> simp
@[simp] theorem projGt_matDivHdot {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d (s + 1)) :
    projGt J (matDivHdot F) = matDivHdot (projGtMat J F) := by
  ext n i; simp only [fourierCoeff_projGt, fourierCoeff_matDivHdot_apply,
    fourierCoeff_projGtMat]; split_ifs <;> simp
@[simp] theorem projShellMat_vecGradHdot {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d (s + 1)) :
    projShellMat j (vecGradHdot u) = vecGradHdot (projShell j u) := by
  ext n p; simp only [fourierCoeff_projShellMat, fourierCoeff_vecGradHdot_apply,
    fourierCoeff_projShell]; split_ifs <;> simp
@[simp] theorem projGtMat_vecGradHdot {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d (s + 1)) :
    projGtMat J (vecGradHdot u) = vecGradHdot (projGt J u) := by
  ext n p; simp only [fourierCoeff_projGtMat, fourierCoeff_vecGradHdot_apply,
    fourierCoeff_projGt]; split_ifs <;> simp

private theorem hasDerivWithinAt_xNorm_sq {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {S : Set ℝ}
    {γ : ℝ → Hdot d s} {γ' : Hdot d s} {t : ℝ} (hγ : HasDerivWithinAt γ γ' S t) :
    HasDerivWithinAt (fun τ ↦ xNorm d s lam t₀ J (γ τ) ^ 2)
      ((∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ)) *
          (2 * ⟪projShell j (γ t), projShell j γ'⟫_ℝ)) +
        Real.exp (lam * t₀ * (J : ℝ)) * (2 * ⟪projGt J (γ t), projGt J γ'⟫_ℝ)) S t := by
  have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.range (J + 1)) ↦
    (((projShell j).hasFDerivAt.comp_hasDerivWithinAt t hγ).norm_sq).const_mul
      (Real.exp (lam * t₀ * (j : ℝ)))
  have hgt := (((projGt J).hasFDerivAt.comp_hasDerivWithinAt t hγ).norm_sq).const_mul
    (Real.exp (lam * t₀ * (J : ℝ)))
  exact (hsum.add hgt).congr
    (fun τ _ ↦ by simp only [Pi.add_apply, Function.comp_apply, xNorm_sq_eq])
    (by simp only [Pi.add_apply, Function.comp_apply, xNorm_sq_eq])

private theorem forcedHeat_shell_ineq {d : ℕ} {s : ℝ} (u : Hdot d (s + 2))
    (F : HdotMat d (s + 1)) (P : Hdot d s →L[ℝ] Hdot d s) (P1 : Hdot d (s + 1) →L[ℝ] Hdot d (s + 1))
    (P2 : Hdot d (s + 2) →L[ℝ] Hdot d (s + 2)) (PM : HdotMat d (s + 1) →L[ℝ] HdotMat d (s + 1))
    (PM0 : HdotMat d s →L[ℝ] HdotMat d s)
    (he1 : ∀ w, Hdot.embed (by linarith : s ≤ s + 2) (P2 w) = P (Hdot.embed (by linarith) w))
    (he2 : ∀ w, Hdot.embed (by linarith : s + 1 ≤ s + 2) (P2 w) = P1 (Hdot.embed (by linarith) w))
    (hlap : P (torusLaplacian u) = torusLaplacian (P2 u))
    (hdiv : P (matDivHdot F) = matDivHdot (PM F))
    (hgrad : vecGradHdot (P1 (Hdot.embed (by linarith : s + 1 ≤ s + 2) u)) =
      PM0 (vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) u)))
    (hm : HdotMat.embed (by linarith : s ≤ s + 1) (PM F) =
      PM0 (HdotMat.embed (by linarith : s ≤ s + 1) F)) :
    2 * ⟪P (Hdot.embed (by linarith : s ≤ s + 2) u), P (torusLaplacian u + matDivHdot F)⟫_ℝ ≤
      -‖PM0 (vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) u))‖ ^ 2 +
        ‖PM0 (HdotMat.embed (by linarith : s ≤ s + 1) F)‖ ^ 2 := by
  let a := PM0 (vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) u))
  let b := PM0 (HdotMat.embed (by linarith : s ≤ s + 1) F)
  have htr : Hdot.embed (by linarith : s ≤ s + 2) (P2 u) =
      Hdot.embed (by linarith : s ≤ s + 1) (Hdot.embed (by linarith : s + 1 ≤ s + 2) (P2 u)) :=
    Hdot.ext_fourierCoeff fun _ ↦ by simp
  have h1 : ⟪P (Hdot.embed (by linarith : s ≤ s + 2) u), P (torusLaplacian u)⟫_ℝ = -‖a‖ ^ 2 := by
    rw [← he1 u, hlap, htr, inner_torusLaplacian_right, he2 u, hgrad, real_inner_self_eq_norm_sq]
  have h2 : ⟪P (Hdot.embed (by linarith : s ≤ s + 2) u), P (matDivHdot F)⟫_ℝ = -⟪a, b⟫_ℝ := by
    rw [← he1 u, hdiv, htr, inner_matDivHdot_right, he2 u, hgrad, hm]
  rw [map_add, inner_add_right, h1, h2]
  nlinarith [abs_real_inner_le_norm a b, two_mul_le_add_sq ‖a‖ ‖b‖, neg_abs_le ⟪a, b⟫_ℝ]

/-- Pointwise form of Lemma 2.7: for
$(\partial_t - \Delta) u = \nabla \cdot F$ on $[0, T]$, $\norm{u(t)}{X_J^s}^2 +
\int_0^t \norm{\nabla u(r)}{X_J^s}^2 \le \norm{u(0)}{X_J^s}^2 + \int_0^t \norm{F(r)}{X_J^s}^2$. -/
theorem forcedHeat_energy_bound_pointwise {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {T : ℝ}
    (u : ℝ → Hdot d (s + 2)) (F : ℝ → HdotMat d (s + 1))
    (hu_cont : ContinuousOn u (Set.Icc 0 T)) (hF_cont : ContinuousOn F (Set.Icc 0 T))
    (hsol : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ Hdot.embed (by linarith : s ≤ s + 2) (u r))
        (torusLaplacian (u τ) + matDivHdot (F τ)) (Set.Icc 0 T) τ) :
    ∀ t ∈ Set.Icc 0 T,
      xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ s + 2) (u t)) ^ 2 +
          ∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J
            (vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) (u r))) ^ 2 ≤
        xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ s + 2) (u 0)) ^ 2 +
          ∫ r in (0 : ℝ)..t,
            xMatNorm d s lam t₀ J (HdotMat.embed (by linarith : s ≤ s + 1) (F r)) ^ 2 := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | _
  · simp
  let us r := Hdot.embed (by linarith : s ≤ s + 2) (u r)
  let us1 r := Hdot.embed (by linarith : s + 1 ≤ s + 2) (u r)
  let Fs r := HdotMat.embed (by linarith : s ≤ s + 1) (F r)
  let D r := (∑ j ∈ Finset.range (J + 1), Real.exp (lam * t₀ * (j : ℝ)) *
      (2 * ⟪projShell j (us r), projShell j (torusLaplacian (u r) + matDivHdot (F r))⟫_ℝ)) +
    Real.exp (lam * t₀ * (J : ℝ)) *
      (2 * ⟪projGt J (us r), projGt J (torusLaplacian (u r) + matDivHdot (F r))⟫_ℝ)
  have hu_sub := hu_cont.mono (Set.Icc_subset_Icc_right ht.2)
  have hus_c := (Hdot.embed (by linarith : s ≤ s + 2)).continuous.comp_continuousOn hu_sub
  have hrhs_c := (torusLaplacian.continuous.comp_continuousOn hu_sub).add
    (matDivHdot.continuous.comp_continuousOn (hF_cont.mono (Set.Icc_subset_Icc_right ht.2)))
  have hD_cont : ContinuousOn D (Set.Icc 0 t) :=
    (continuousOn_finsetSum (Finset.range (J + 1)) (fun j r ↦ Real.exp (lam * t₀ * (j : ℝ)) *
      (2 * ⟪projShell j (us r), projShell j (torusLaplacian (u r) + matDivHdot (F r))⟫_ℝ))
      fun j _ ↦ continuousOn_const.mul (continuousOn_const.mul
        (((projShell j).continuous.comp_continuousOn hus_c).inner
          ((projShell j).continuous.comp_continuousOn hrhs_c)))).add
      (continuousOn_const.mul (continuousOn_const.mul (((projGt J).continuous.comp_continuousOn
        hus_c).inner ((projGt J).continuous.comp_continuousOn hrhs_c))))
  have hD_int : IntervalIntegrable D volume 0 t := hD_cont.intervalIntegrable_of_Icc ht.1
  have hftc : ∫ r in (0 : ℝ)..t, D r =
      xNorm d s lam t₀ J (us t) ^ 2 - xNorm d s lam t₀ J (us 0) ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (((continuous_xNorm d s lam t₀ J).comp (Hdot.embed (by linarith : s ≤ s + 2)).continuous).pow
        2 |>.comp_continuousOn hu_sub)
      (fun r hr ↦ (hasDerivWithinAt_xNorm_sq s lam t₀ J
        (hsol r ⟨hr.1.le, hr.2.le.trans ht.2⟩)).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2)))
      hD_int
  have hD_le r : D r ≤ -xMatNorm d s lam t₀ J (vecGradHdot (us1 r)) ^ 2 +
      xMatNorm d s lam t₀ J (Fs r) ^ 2 := by
    have hsj j := forcedHeat_shell_ineq (u r) (F r) (projShell j) (projShell j) (projShell j)
      (projShellMat j) (projShellMat j) (fun _ ↦ by simp) (fun _ ↦ by simp)
      (projShell_torusLaplacian j _) (projShell_matDivHdot j _) (by simp) (by simp)
    have hgtj := forcedHeat_shell_ineq (u r) (F r) (projGt J) (projGt J) (projGt J)
      (projGtMat J) (projGtMat J) (fun _ ↦ by simp) (fun _ ↦ by simp)
      (projGt_torusLaplacian J _) (projGt_matDivHdot J _) (by simp) (by simp)
    refine (add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsj j)
      (by positivity)) (mul_le_mul_of_nonneg_left hgtj (by positivity))).trans_eq ?_
    rw [xMatNorm_sq_eq, xMatNorm_sq_eq]
    simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hvg_int : IntervalIntegrable (fun r ↦ xMatNorm d s lam t₀ J (vecGradHdot (us1 r)) ^ 2)
      volume 0 t := ((((continuous_xMatNorm d s lam t₀ J).comp (vecGradHdot.continuous.comp
    (Hdot.embed (by linarith : s + 1 ≤ s + 2)).continuous)).pow 2).comp_continuousOn
    hu_sub).intervalIntegrable_of_Icc ht.1
  have hFs_int : IntervalIntegrable (fun r ↦ xMatNorm d s lam t₀ J (Fs r) ^ 2) volume 0 t :=
    ((((continuous_xMatNorm d s lam t₀ J).comp
      (HdotMat.embed (by linarith : s ≤ s + 1)).continuous).pow 2).comp_continuousOn
      (hF_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hint_le : ∫ r in (0 : ℝ)..t, D r ≤
      -(∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J (vecGradHdot (us1 r)) ^ 2) +
        ∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J (Fs r) ^ 2 := by
    calc ∫ r in (0 : ℝ)..t, D r ≤ ∫ r in (0 : ℝ)..t,
          (-xMatNorm d s lam t₀ J (vecGradHdot (us1 r)) ^ 2 + xMatNorm d s lam t₀ J (Fs r) ^ 2) :=
          intervalIntegral.integral_mono_on ht.1 hD_int (hvg_int.neg.add hFs_int) fun r _ ↦ hD_le r
      _ = _ := by
          rw [intervalIntegral.integral_add (show IntervalIntegrable
            (fun r ↦ -xMatNorm d s lam t₀ J (vecGradHdot (us1 r)) ^ 2) volume 0 t from
              hvg_int.neg) hFs_int, intervalIntegral.integral_neg]
  linarith

/-- Lemma 2.7 (`\label{lem:forced heat a priori bd}`, `\eqref{eqn:forced heat}`): full $[0, T]$
a priori energy bound for $(\partial_t - \Delta) u = \nabla \cdot F$. -/
theorem forcedHeat_energy_bound {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Hdot d (s + 2)) (F : ℝ → HdotMat d (s + 1))
    (hu_cont : ContinuousOn u (Set.Icc 0 T)) (hF_cont : ContinuousOn F (Set.Icc 0 T))
    (hsol : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ Hdot.embed (by linarith : s ≤ s + 2) (u r))
        (torusLaplacian (u τ) + matDivHdot (F τ)) (Set.Icc 0 T) τ) :
    ∀ t ∈ Set.Icc 0 T,
      xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ s + 2) (u t)) ^ 2 +
          ∫ r in (0 : ℝ)..T, xMatNorm d s lam t₀ J
            (vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) (u r))) ^ 2 ≤
        2 * (xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ s + 2) (u 0)) ^ 2 +
          ∫ r in (0 : ℝ)..T,
            xMatNorm d s lam t₀ J (HdotMat.embed (by linarith : s ≤ s + 1) (F r)) ^ 2) := by
  have hpt := forcedHeat_energy_bound_pointwise s lam t₀ J u F hu_cont hF_cont hsol
  have hF_int : IntervalIntegrable (fun r ↦ xMatNorm d s lam t₀ J
      (HdotMat.embed (by linarith : s ≤ s + 1) (F r)) ^ 2) volume 0 T :=
    ((((continuous_xMatNorm d s lam t₀ J).comp
      (HdotMat.embed (by linarith : s ≤ s + 1)).continuous).pow 2).comp_continuousOn
      hF_cont).intervalIntegrable_of_Icc hT
  intro t ht
  have hT_bd := hpt T ⟨hT, le_rfl⟩; have ht_bd := hpt t ht
  have hvg_nn : 0 ≤ ∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J
      (vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) (u r))) ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hF_mono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hF_int
  linarith [sq_nonneg (xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ s + 2) (u T)))]

/-- Parabolic-divergence Duhamel kernel $S(\tau)\nabla\cdot : \dot{H}^s \to \dot{H}^s$. -/
def heatSemigroupMatDivTo {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ) : HdotMat d s →L[ℝ] Hdot d s :=
  (Hdot.embed (by linarith : s ≤ (s - 1) + 1)).comp ((heatSemigroupTo (s - 1) ((s - 1) + 1) hτ).comp
    (matDivHdot.comp (HdotMat.embed (by linarith : (s - 1) + 1 ≤ s))))

theorem heatSemigroupMatDivTo_def {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    heatSemigroupMatDivTo (d := d) s hτ =
      (Hdot.embed (by linarith : s ≤ (s - 1) + 1)).comp
        ((heatSemigroupTo (s - 1) ((s - 1) + 1) hτ).comp
          (matDivHdot.comp (HdotMat.embed (by linarith : (s - 1) + 1 ≤ s)))) := by
  rw [heatSemigroupMatDivTo]

@[simp] theorem fourierCoeff_heatSemigroupMatDivTo_apply {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (F : HdotMat d s) (n : Fin d → ℤ) (i : Fin d) :
    Hdot.fourierCoeff (heatSemigroupMatDivTo s hτ F) n i =
      Real.exp (-τ * (freqSq n : ℝ)) *
        ∑ j : Fin d, I * (n j : ℂ) * HdotMat.fourierCoeff F n (j, i) := by
  simp [heatSemigroupMatDivTo, Complex.real_smul]

theorem norm_heatSemigroupMatDivTo_le {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ) (F : HdotMat d s) :
    ‖heatSemigroupMatDivTo s hτ F‖ ≤ (Real.sqrt (2 * τ))⁻¹ * ‖F‖ :=
  (Hdot.norm_embed_le _ _).trans ((norm_heatSemigroupTo_add_one_le (s - 1) hτ _).trans
    (mul_le_mul_of_nonneg_left ((norm_matDivHdot_le_self _).trans (HdotMat.norm_embed_le _ _))
      (by positivity)))

@[simp] theorem heatSemigroupMatDivTo_embed {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (G : HdotMat d (s + 1)) :
    heatSemigroupMatDivTo s hτ (HdotMat.embed (by linarith : s ≤ s + 1) G) =
      heatSemigroup τ (matDivHdot G) := by
  ext n i; simp [fourierCoeff_heatSemigroup_of_nonneg hτ.le, Complex.real_smul]

@[simp] theorem projShell_heatSemigroupMatDivTo {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ)
    (F : HdotMat d s) :
    projShell j (heatSemigroupMatDivTo s hτ F) = heatSemigroupMatDivTo s hτ (projShellMat j F) := by
  ext n i; simp only [fourierCoeff_projShell, fourierCoeff_heatSemigroupMatDivTo_apply,
    fourierCoeff_projShellMat]; split_ifs <;> simp

@[simp] theorem projGt_heatSemigroupMatDivTo {d : ℕ} (s : ℝ) {τ : ℝ} (hτ : 0 < τ) (J : ℕ)
    (F : HdotMat d s) :
    projGt J (heatSemigroupMatDivTo s hτ F) = heatSemigroupMatDivTo s hτ (projGtMat J F) := by
  ext n i; simp only [fourierCoeff_projGt, fourierCoeff_heatSemigroupMatDivTo_apply,
    fourierCoeff_projGtMat]; split_ifs <;> simp

private theorem continuousOn_heatMatDivTerm_Ioo {d : ℕ} (s t : ℝ) {F : ℝ → HdotMat d s}
    (hF : ContinuousOn F (Set.Ioo 0 t)) :
    ContinuousOn (fun r ↦ if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0)
      (Set.Ioo 0 t) := by
  intro r₀ hr₀
  set δ := (t - r₀) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hr₀.2)
  have hsem (r : ℝ) (hr_lt : r < t) (hδ_lt : δ < t - r) :
      (if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0) =
        heatSemigroup (t - r - δ) (heatSemigroupMatDivTo s hδ (F r)) := by
    rw [dite_eq_left hr_lt]; refine Hdot.ext_fourierCoeff fun n ↦ by
      ext i; simp only [fourierCoeff_heatSemigroupMatDivTo_apply,
        fourierCoeff_heatSemigroup_of_nonneg (show 0 ≤ t - r - δ by linarith),
        PiLp.smul_apply, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  have hcomp : ContinuousWithinAt
      (fun r ↦ heatSemigroup (t - r - δ) (heatSemigroupMatDivTo s hδ (F r))) (Set.Ioo 0 t) r₀ :=
    continuous_heatSemigroup_pair.continuousAt.comp_continuousWithinAt
      ((continuous_const.sub continuous_id |>.sub continuous_const).continuousWithinAt.prodMk
        ((heatSemigroupMatDivTo s hδ).continuous.continuousAt.comp_continuousWithinAt (hF r₀ hr₀)))
  refine hcomp.congr_of_eventuallyEq ?_ (hsem r₀ hr₀.2 (by dsimp [δ]; linarith [hr₀.2]))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds r₀ hδ),
    self_mem_nhdsWithin] with r hrb hr
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hrb
  exact hsem r hr.2 (by dsimp [δ] at hrb ⊢; linarith)

private theorem intervalIntegrable_heatMatDivTerm {d : ℕ} (s : ℝ) {F : ℝ → HdotMat d s} {t : ℝ}
    (ht : 0 ≤ t) (hF : ContinuousOn F (Set.Icc 0 t)) :
    IntervalIntegrable
      (fun r ↦ if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0)
      volume 0 t := by
  rcases eq_or_lt_of_le ht with rfl | _
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hmeas : AEStronglyMeasurable
      (fun r ↦ if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0)
      (volume.restrict (Set.Ioo 0 t)) :=
    (continuousOn_heatMatDivTerm_Ioo s t (hF.mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioo
  have hsub := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := (-1 / 2 : ℝ))
    (by norm_num)).comp_sub_left t).symm.const_mul (max M 0 / Real.sqrt 2)
  rw [sub_self, sub_zero, intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hsub
  have hint_Ioo : IntegrableOn
      (fun r ↦ if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0)
      (Set.Ioo 0 t) := by
    refine (hsub.mono_set Set.Ioo_subset_Ioc_self).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
    split_ifs with hrt
    · have h1 : (Real.sqrt (2 * (t - r)))⁻¹ = (Real.sqrt 2)⁻¹ * (t - r) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_mul zero_le_two, mul_inv, Real.sqrt_eq_rpow (t - r),
          ← Real.rpow_neg (by linarith [hr.2])]; congr 2; norm_num
      exact (norm_heatSemigroupMatDivTo_le s _ (F r)).trans
        ((mul_le_mul_of_nonneg_left ((hM r (Set.Ioo_subset_Icc_self hr)).trans (le_max_left _ _))
          (by positivity)).trans_eq (by rw [h1]; ring))
    · exact absurd hr.2 hrt
  exact hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Mild Duhamel integral $\int_0^t S(t - r) \nabla \cdot F(r)\,\mathrm{d}r \in \dot{H}^s$. -/
def duhamelMatDiv {d : ℕ} (s : ℝ) (F : ℝ → HdotMat d s) (t : ℝ) : Hdot d s :=
  ∫ r in (0 : ℝ)..t, if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0

theorem duhamelMatDiv_def {d : ℕ} (s : ℝ) (F : ℝ → HdotMat d s) (t : ℝ) :
    duhamelMatDiv s F t =
      ∫ r in (0 : ℝ)..t, if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F r) else 0 :=
  by rw [duhamelMatDiv]

theorem duhamelMatDiv_eq_integral_embed {d : ℕ} (s : ℝ) {G : ℝ → HdotMat d (s + 1)} {t : ℝ}
    (ht : 0 ≤ t) :
    duhamelMatDiv s (fun r ↦ HdotMat.embed (by linarith : s ≤ s + 1) (G r)) t =
      ∫ r in (0 : ℝ)..t, heatSemigroup (t - r) (matDivHdot (G r)) := by
  rw [duhamelMatDiv]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ t} = 0)] with r hr_ne hr_mem
  rw [Set.uIoc_of_le ht] at hr_mem
  split_ifs with hrt; exacts [heatSemigroupMatDivTo_embed s (sub_pos.mpr hrt) (G r),
    absurd (lt_of_le_of_ne hr_mem.2 hr_ne) hrt]

theorem lerayProj_duhamelMatDiv {d : ℕ} (s : ℝ) {F : ℝ → HdotMat d s} {t : ℝ} (ht : 0 ≤ t)
    (hF : ContinuousOn F (Set.Icc 0 t)) :
    lerayProj (duhamelMatDiv s F t) = ∫ r in (0 : ℝ)..t,
      if h : r < t then lerayProj (heatSemigroupMatDivTo s (sub_pos.mpr h) (F r)) else 0 := by
  rw [duhamelMatDiv, ← lerayProj.intervalIntegral_comp_comm
    (intervalIntegrable_heatMatDivTerm s ht hF)]
  exact intervalIntegral.integral_congr fun r _ ↦ by split_ifs <;> simp

private def matDivVec {d : ℕ} (M : CMat d) (n : Fin d → ℤ) : CVec d :=
  WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, I * (n j : ℂ) * M (j, i)

private theorem norm_matDivVec_sq_le {d : ℕ} (M : CMat d) (n : Fin d → ℤ) :
    ‖matDivVec M n‖ ^ 2 ≤ (freqSq n : ℝ) * ‖M‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]
  have hcol (i : Fin d) :
      ‖matDivVec M n i‖ ^ 2 ≤ (freqSq n : ℝ) * ∑ j : Fin d, ‖M (j, i)‖ ^ 2 := by
    have htri : ‖matDivVec M n i‖ ≤ ∑ j : Fin d, ‖(n j : ℂ)‖ * ‖M (j, i)‖ := by
      dsimp only [matDivVec, PiLp.toLp_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul])
    have hfn : ∑ j : Fin d, ‖(n j : ℂ)‖ ^ 2 = (freqSq n : ℝ) := by
      rw [cast_freqSq_real]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq
      Finset.univ (fun j ↦ ‖(n j : ℂ)‖) (fun j ↦ ‖M (j, i)‖)).trans_eq (by rw [hfn]))
  exact (Finset.sum_le_sum fun i _ ↦ hcol i).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])

private def matDivVecCLM {d : ℕ} (n : Fin d → ℤ) : CMat d →L[ℝ] CVec d :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ matDivVec M n
      map_add' := fun _ _ ↦ by ext i; simp [matDivVec, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r M ↦ by
        ext i; simp only [RingHom.id_apply, matDivVec, PiLp.toLp_apply, PiLp.smul_apply,
          Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    (Real.sqrt (freqSq n : ℝ)) fun M ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact norm_matDivVec_sq_le M n)

private def odeSol {d : ℕ} (a : ℝ) (b : ℝ → CVec d) (τ : ℝ) : CVec d :=
  Real.exp (-τ * a) • ∫ r in (0 : ℝ)..τ, Real.exp (r * a) • b r

private theorem hasDerivAt_odeSol {d : ℕ} (a : ℝ) {b : ℝ → CVec d} (hb : Continuous b) (τ : ℝ) :
    HasDerivAt (odeSol a b) (-a • odeSol a b τ + b τ) τ := by
  have hcont : Continuous fun r ↦ Real.exp (r * a) • b r :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul hb
  have hy := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 τ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 τ)) hcont.continuousAt
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * a)) (-a * Real.exp (-τ * a)) τ :=
    (((Real.hasDerivAt_exp (-τ * a)).comp τ
      ((hasDerivAt_id τ).neg.mul_const a)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [mul_comm])).congr_deriv (by ring)
  exact (hexp.smul hy).congr_deriv (by
    rw [← mul_smul, ← Real.exp_add, show -τ * a + τ * a = 0 by ring, Real.exp_zero, one_smul,
      add_comm]; simp only [odeSol, ← mul_smul])

private theorem ode_mode_norm_sq_le {d : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ → CVec d)
    (hb : Continuous b) (g : ℝ → ℝ) (hg : Continuous g) (hbg : ∀ r, ‖b r‖ ^ 2 ≤ a * g r)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-t * a) • ∫ r in (0 : ℝ)..t, Real.exp (r * a) • b r‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..t, g r := by
  change ‖odeSol a b t‖ ^ 2 ≤ ∫ r in (0 : ℝ)..t, g r
  have hderiv_le (τ : ℝ) : 2 * ⟪odeSol a b τ, -a • odeSol a b τ + b τ⟫_ℝ ≤ g τ := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hg_nn : 0 ≤ g τ := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hbg τ)) ha
    have hsqrt : ‖b τ‖ ≤ Real.sqrt a * Real.sqrt (g τ) := (sq_le_sq₀ (norm_nonneg _)
      (by positivity)).mp (by rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hg_nn]; exact hbg τ)
    have hyoung := two_mul_le_add_sq (Real.sqrt a * ‖odeSol a b τ‖) (Real.sqrt (g τ))
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hg_nn] at hyoung
    have h2 := le_trans (le_abs_self _) (abs_real_inner_le_norm (odeSol a b τ) (b τ))
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2 * ‖odeSol a b τ‖ by positivity)]
  have hc_cont : Continuous (odeSol a b) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_odeSol a hb τ).continuousAt
  have hsmul : Continuous fun τ ↦ -a • odeSol a b τ :=
    (continuous_const : Continuous (fun _ : ℝ ↦ -a)).smul hc_cont
  have hcont_d : Continuous fun τ ↦ 2 * ⟪odeSol a b τ, -a • odeSol a b τ + b τ⟫_ℝ :=
    continuous_const.mul (hc_cont.inner (hsmul.add hb))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ (hasDerivAt_odeSol a hb τ).norm_sq) (hcont_d.intervalIntegrable 0 t)
  have hint := intervalIntegral.integral_mono (μ := volume) ht
    (hcont_d.intervalIntegrable 0 t) (hg.intervalIntegrable 0 t) hderiv_le
  rw [hftc] at hint
  simpa [odeSol] using hint

private theorem intervalIntegrable_finsetSum {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (S : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun r ↦ ∑ i ∈ S, f i r) volume a b :=
  (show (fun r ↦ ∑ i ∈ S, f i r) = ∑ i ∈ S, f i from
    funext fun r ↦ (Finset.sum_apply r S f).symm) ▸ IntervalIntegrable.sum S hf

private theorem intervalIntegral_finsetSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    ∫ r in a..b, ∑ i ∈ S, f i r = ∑ i ∈ S, ∫ r in a..b, f i r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finsetSum s f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem norm_duhamelMatDiv_sq_le {d : ℕ} (s : ℝ) {F : ℝ → HdotMat d s} {t : ℝ}
    (ht : 0 ≤ t) (hF : ContinuousOn F (Set.Icc 0 t)) :
    ‖duhamelMatDiv s F t‖ ^ 2 ≤ ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [duhamelMatDiv]
  let F' : ℝ → HdotMat d s := fun r ↦ F (max 0 (min r t))
  have hF'_cont : Continuous F' := hF.comp_continuous (continuous_const.max
    (continuous_id.min continuous_const)) fun r ↦ ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hF'_eq : ∀ r ∈ Set.Icc 0 t, F' r = F r := fun r hr ↦ by
    simp [F', min_eq_left hr.2, max_eq_right hr.1]
  have hduh_eq : duhamelMatDiv s F t = duhamelMatDiv s F' t := by
    rw [duhamelMatDiv, duhamelMatDiv]; exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le ht] at hr; rw [hF'_eq r hr]
  have hint_eq : ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2 = ∫ r in (0 : ℝ)..t, ‖F' r‖ ^ 2 :=
    intervalIntegral.integral_congr fun r hr ↦ by rw [Set.uIcc_of_le ht] at hr; rw [hF'_eq r hr]
  rw [hduh_eq, hint_eq]
  have hmode (n : Fin d → ℤ) : ‖Hdot.fourierCoeff (duhamelMatDiv s F' t) n‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..t, ‖HdotMat.fourierCoeff (F' r) n‖ ^ 2 := by
    by_cases hn : n = 0
    · subst hn; simp
    let a : ℝ := (freqSq n : ℝ); have ha : 0 < a := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    let b (r : ℝ) : CVec d := matDivVecCLM n (HdotMat.fourierCoeff (F' r) n)
    have hb_cont : Continuous b :=
      (matDivVecCLM n).continuous.comp ((HdotMat.continuous_fourierCoeff n).comp hF'_cont)
    let evalN : Hdot d s →L[ℝ] CVec d :=
      { toFun := fun u ↦ Hdot.fourierCoeff u n, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp, cont := Hdot.continuous_fourierCoeff n }
    have hcoeff_eq : Hdot.fourierCoeff (duhamelMatDiv s F' t) n =
        Real.exp (-t * a) • ∫ r in (0 : ℝ)..t, Real.exp (r * a) • b r := by
      rw [duhamelMatDiv]
      change evalN (∫ r in (0 : ℝ)..t,
        if h : r < t then heatSemigroupMatDivTo s (sub_pos.mpr h) (F' r) else 0) = _
      rw [← evalN.intervalIntegral_comp_comm
        (intervalIntegrable_heatMatDivTerm s ht hF'_cont.continuousOn)]
      have hcongr : ∫ r in (0 : ℝ)..t, evalN (if h : r < t then
          heatSemigroupMatDivTo s (sub_pos.mpr h) (F' r) else 0) =
          ∫ r in (0 : ℝ)..t, Real.exp (-t * a) • (Real.exp (r * a) • b r) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ t} = 0)] with r hr_ne hr_mem
        rw [Set.uIoc_of_le ht] at hr_mem
        simp only [evalN, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          lt_of_le_of_ne hr_mem.2 hr_ne, ↓reduceDIte]
        ext i; simp only [fourierCoeff_heatSemigroupMatDivTo_apply, PiLp.smul_apply,
          Complex.real_smul, b, matDivVecCLM, matDivVec, a]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
      rw [hcongr, intervalIntegral.integral_smul]
    rw [hcoeff_eq]; exact ode_mode_norm_sq_le ha b hb_cont
      (fun r ↦ ‖HdotMat.fourierCoeff (F' r) n‖ ^ 2)
      (((HdotMat.continuous_fourierCoeff n).comp hF'_cont).norm.pow 2)
      (fun r ↦ norm_matDivVec_sq_le _ n) ht
  rw [Hdot.norm_sq_eq_tsum]; refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun S ↦ ?_
  have hint_fn (n : Fin d → ℤ) : IntervalIntegrable (fun r ↦ (freqSq n : ℝ) ^ s *
      ‖HdotMat.fourierCoeff (F' r) n‖ ^ 2) volume 0 t :=
    (continuous_const.mul ((((HdotMat.continuous_fourierCoeff n).comp hF'_cont).norm).pow
      2)).intervalIntegrable 0 t
  refine (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hmode n) (by positivity)).trans ?_
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_finsetSum S _ 0 t fun n _ ↦ hint_fn n]
  refine intervalIntegral.integral_mono ht (intervalIntegrable_finsetSum S _ 0 t fun n _ ↦
    hint_fn n) ((hF'_cont.norm.pow 2).intervalIntegrable 0 t) fun r ↦ ?_
  rw [HdotMat.norm_sq_eq_tsum (F' r)]
  exact (HdotMat.summable_fourierCoeff (F' r)).sum_le_tsum S fun _ _ ↦ by positivity

private theorem duhamelMatDiv_comm {d : ℕ} (s : ℝ) {F : ℝ → HdotMat d s} {t : ℝ} (ht : 0 ≤ t)
    (hF : ContinuousOn F (Set.Icc 0 t)) (P : Hdot d s →L[ℝ] Hdot d s)
    (PM : HdotMat d s →L[ℝ] HdotMat d s) (hPM : ∀ (τ : ℝ) (hτ : 0 < τ) (M : HdotMat d s),
      P (heatSemigroupMatDivTo s hτ M) = heatSemigroupMatDivTo s hτ (PM M)) :
    P (duhamelMatDiv s F t) = duhamelMatDiv s (fun r ↦ PM (F r)) t := by
  rw [duhamelMatDiv, ← P.intervalIntegral_comp_comm (intervalIntegrable_heatMatDivTerm s ht hF),
    duhamelMatDiv]
  exact intervalIntegral.integral_congr fun r _ ↦ by
    split_ifs with hr; exacts [hPM _ (sub_pos.mpr hr) (F r), map_zero P]

/-- Mild Duhamel forced-heat a priori bound in $X_J^s(\lambda, t_0)$
(`\label{lem:forced heat a priori bd}` / `prop:continuity` eq. `\eqref{eqn:II bd}`). -/
theorem xNorm_duhamelMatDiv_sq_le {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {F : ℝ → HdotMat d s} {t : ℝ}
    (ht : 0 ≤ t) (hF : ContinuousOn F (Set.Icc 0 t)) :
    xNorm d s lam t₀ J (duhamelMatDiv s F t) ^ 2 ≤
      ∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J (F r) ^ 2 := by
  have hshell (j : ℕ) : ‖projShell j (duhamelMatDiv s F t)‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..t, ‖projShellMat j (F r)‖ ^ 2 := by
    rw [duhamelMatDiv_comm s ht hF (projShell j) (projShellMat j)
      fun _ hτ M ↦ projShell_heatSemigroupMatDivTo s hτ j M]
    exact norm_duhamelMatDiv_sq_le s ht ((projShellMat j).continuous.comp_continuousOn hF)
  have hgt : ‖projGt J (duhamelMatDiv s F t)‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..t, ‖projGtMat J (F r)‖ ^ 2 := by
    rw [duhamelMatDiv_comm s ht hF (projGt J) (projGtMat J)
      fun _ hτ M ↦ projGt_heatSemigroupMatDivTo s hτ J M]
    exact norm_duhamelMatDiv_sq_le s ht ((projGtMat J).continuous.comp_continuousOn hF)
  have hs_int (j : ℕ) : IntervalIntegrable (fun r ↦ Real.exp (lam * t₀ * (j : ℝ)) *
      ‖projShellMat j (F r)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul (((projShellMat j).continuous.comp_continuousOn hF).norm.pow
      2)).intervalIntegrable_of_Icc ht
  have hg_int : IntervalIntegrable (fun r ↦ Real.exp (lam * t₀ * (J : ℝ)) *
      ‖projGtMat J (F r)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul (((projGtMat J).continuous.comp_continuousOn hF).norm.pow
      2)).intervalIntegrable_of_Icc ht
  rw [xNorm_sq_eq]; refine (add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (hshell j) (by positivity)) (mul_le_mul_of_nonneg_left hgt (by positivity))).trans_eq ?_
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_finsetSum _ _ 0 t fun j _ ↦ hs_int j, ← intervalIntegral.integral_add
    (intervalIntegrable_finsetSum (Finset.range (J + 1)) _ 0 t fun j _ ↦ hs_int j) hg_int]
  exact intervalIntegral.integral_congr fun r _ ↦ (xMatNorm_sq_eq d s lam t₀ J (F r)).symm

/-- Square-root form of `xNorm_duhamelMatDiv_sq_le`. -/
theorem xNorm_duhamelMatDiv_le {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {F : ℝ → HdotMat d s} {t : ℝ}
    (ht : 0 ≤ t) (hF : ContinuousOn F (Set.Icc 0 t)) :
    xNorm d s lam t₀ J (duhamelMatDiv s F t) ≤
      Real.sqrt (∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J (F r) ^ 2) :=
  Real.le_sqrt_of_sq_le (xNorm_duhamelMatDiv_sq_le s lam t₀ J ht hF)

/-- Leray-projected form of `xNorm_duhamelMatDiv_le` for $\Pi \int_0^t S(t-r)\nabla\cdot F$. -/
theorem xNorm_lerayProj_duhamelMatDiv_le {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {F : ℝ → HdotMat d s}
    {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Set.Icc 0 t)) :
    xNorm d s lam t₀ J (lerayProj (duhamelMatDiv s F t)) ≤
      Real.sqrt (∫ r in (0 : ℝ)..t, xMatNorm d s lam t₀ J (F r) ^ 2) :=
  (xNorm_lerayProj_le d s lam t₀ J _).trans (xNorm_duhamelMatDiv_le s lam t₀ J ht hF)

end Papers.arxiv_2610_23591
