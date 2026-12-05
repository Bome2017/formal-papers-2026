module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Belli, Rafael López, "Gauss
   curvature solitons on invariant surfaces in the homogeneous space Sol", arXiv:2605.17097,
   https://arxiv.org/abs/2605.17097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17097.InvariantCurvature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of `F₃`-Invariant `F₁`- and `F₂`-Solitons (Section 4)

This module formalizes Section 4 of Belli–López (`arXiv:2605.17097`):

* **Theorem 4.1** (`thm_f3_inv_f1_soliton_extrinsic`, `thm_f3_inv_f1_soliton_extrinsic_converse`,
  `thm_f3_inv_f1_soliton_intrinsic`): the vertical plane `y = 0` is the unique `F₃`-invariant
  extrinsic `F₁`-soliton, and there are no `F₃`-invariant intrinsic `F₁`-solitons.
* **Theorem 4.2** (`thm_f3_inv_f2_soliton_extrinsic`, `thm_f3_inv_f2_soliton_extrinsic_converse`,
  `thm_f3_inv_f2_soliton_intrinsic`): the vertical plane `x = 0` is the unique `F₃`-invariant
  extrinsic `F₂`-soliton, and there are no `F₃`-invariant intrinsic `F₂`-solitons.
* **Corollary 4.3** (`cor_no_f3_inv_intrinsic_f1_f2_solitons`): there are no `F₃`-invariant
  intrinsic `F₁`- or `F₂`-solitons of the Gauss curvature flow in `Sol`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open Bundle Real Set
open scoped Manifold

namespace Papers.arxiv_2605_17097

open TauCeti

/-! ### Auxiliary calculus and curvature helpers -/

private theorem eq_const_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  have hdiff : DifferentiableOn ℝ f I := fun s hs ↦
    (hf s hs).differentiableAt.differentiableWithinAt
  have hfderiv : ∀ s ∈ I, fderivWithin ℝ f I s = 0 := fun s hs ↦ by
    rw [fderivWithin_of_isOpen hI_open hs, (hf s hs).hasFDerivAt.fderiv]
    ext
    simp
  exact hI_conv.is_const_of_fderivWithin_eq_zero hdiff hfderiv hs₁ hs₂

private theorem sign_const_of_sq_eq_one {I : Set ℝ} {f : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hf_cont : ContinuousOn f I) (hf_sq : ∀ s ∈ I, f s ^ 2 = 1) :
    ∃ ε ∈ ({1, -1} : Set ℝ), ∀ s ∈ I, f s = ε := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨1, by simp, fun _ hs ↦ hs.elim⟩
  have hε : f s₀ = 1 ∨ f s₀ = -1 := sq_eq_one_iff.mp (hf_sq s₀ hs₀)
  refine ⟨f s₀, by simpa using hε, fun s hs ↦ ?_⟩
  by_contra hne
  have hs_cases : f s = 1 ∨ f s = -1 := sq_eq_one_iff.mp (hf_sq s hs)
  have h0_mem : (0 : ℝ) ∈ uIcc (f s₀) (f s) := by
    rcases hε with h1 | h1 <;> rcases hs_cases with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · rw [h1, h2, uIcc_of_ge (by norm_num)]; constructor <;> norm_num
    · rw [h1, h2, uIcc_of_le (by norm_num)]; constructor <;> norm_num
    · exact absurd (h2.trans h1.symm) hne
  have huIcc : uIcc s₀ s ⊆ I := hI_conv.ordConnected.uIcc_subset hs₀ hs
  obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_uIcc (hf_cont.mono huIcc) h0_mem
  have hcsq := hf_sq c (huIcc hc_mem)
  rw [hfc] at hcsq
  norm_num at hcsq

private theorem f3_curvatures_at_sin_eq_zero {I : Set ℝ} {x y θ : ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ) (hsin : ∀ s ∈ I, sin (θ s) = 0) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    extrinsicGaussCurvature (psiF3 x y) s t = -y s ^ 2 / (1 + y s ^ 2) ∧
      intrinsicGaussCurvature (psiF3 x y) s t = -1 / (1 + y s ^ 2) := by
  obtain ⟨hopen, _, _, hθ⟩ := (isF3ArcLengthOn_iff I x y θ).mp h
  have hsin_s : sin (θ s) = 0 := hsin s hs
  have hcos_sq : cos (θ s) ^ 2 = 1 := by
    have htrig := sin_sq_add_cos_sq (θ s)
    rw [hsin_s] at htrig
    linarith
  have hcos_ne : cos (θ s) ≠ 0 := by
    intro hc; rw [hc] at hcos_sq; norm_num at hcos_sq
  have hθ' : deriv θ s = 0 := by
    have h1 : HasDerivAt (fun σ ↦ sin (θ σ)) (cos (θ s) * deriv θ s) s :=
      HasDerivAt.sin (hθ s hs).hasDerivAt
    have heq : (fun σ ↦ sin (θ σ)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hs] with σ hσ
      exact hsin σ hσ
    have h2 : HasDerivAt (fun σ ↦ sin (θ σ)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
    have hmul : cos (θ s) * deriv θ s = 0 := h1.unique h2
    exact (mul_eq_zero.mp hmul).resolve_left hcos_ne
  obtain ⟨he, hf, hg, hKext, hKint⟩ := cor_f3_arclength_gaussCurvature h hs t
  set u := x s * sin (θ s) + y s * cos (θ s)
  have hu : u = y s * cos (θ s) := by simp [u, hsin_s]
  have husq : u ^ 2 = y s ^ 2 := by rw [hu, mul_pow, hcos_sq, mul_one]
  have hWpos : 0 < 1 + y s ^ 2 := by positivity
  have hWsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + y s ^ 2 := by
    rw [husq, Real.sq_sqrt hWpos.le]
  have hKext' : extrinsicGaussCurvature (psiF3 x y) s t = -y s ^ 2 / (1 + y s ^ 2) := by
    rw [hKext, he, hf, hg]
    simp only [hsin_s, hθ', mul_zero, zero_add, sub_zero, add_zero,
      show (0 : ℝ) ^ 2 = 0 by norm_num]
    have hnum : (y s * cos (θ s) + u * (y s ^ 2 - x s ^ 2)) / Real.sqrt (1 + u ^ 2) *
          (-(u * cos (θ s) ^ 2) / Real.sqrt (1 + u ^ 2)) -
        (u * (x s * cos (θ s)) / Real.sqrt (1 + u ^ 2)) ^ 2 = -y s ^ 2 := by
      rw [div_pow, div_mul_div_comm, ← sq, ← sub_div, hWsq, div_eq_iff hWpos.ne', hu]
      linear_combination -(y s ^ 2 * (1 + y s ^ 2) * hcos_sq) -
        y s ^ 2 * (y s ^ 2 - x s ^ 2) * cos (θ s) ^ 2 * hcos_sq -
        y s ^ 2 * x s ^ 2 * cos (θ s) ^ 2 * hcos_sq -
        y s ^ 2 * cos (θ s) ^ 2 * hcos_sq
    rw [hnum, husq]
  refine ⟨hKext', ?_⟩
  rw [hKint, hKext', husq]
  field_simp [hWpos.ne']
  ring

private theorem f3_curvatures_at_cos_eq_zero {I : Set ℝ} {x y θ : ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ) (hcos : ∀ s ∈ I, cos (θ s) = 0) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    extrinsicGaussCurvature (psiF3 x y) s t = -x s ^ 2 / (1 + x s ^ 2) ∧
      intrinsicGaussCurvature (psiF3 x y) s t = -1 / (1 + x s ^ 2) := by
  obtain ⟨hopen, _, _, hθ⟩ := (isF3ArcLengthOn_iff I x y θ).mp h
  have hcos_s : cos (θ s) = 0 := hcos s hs
  have hsin_sq : sin (θ s) ^ 2 = 1 := by
    have htrig := sin_sq_add_cos_sq (θ s)
    rw [hcos_s] at htrig
    linarith
  have hsin_ne : sin (θ s) ≠ 0 := by
    intro hs0; rw [hs0] at hsin_sq; norm_num at hsin_sq
  have hθ' : deriv θ s = 0 := by
    have h1 : HasDerivAt (fun σ ↦ cos (θ σ)) (-sin (θ s) * deriv θ s) s :=
      HasDerivAt.cos (hθ s hs).hasDerivAt
    have heq : (fun σ ↦ cos (θ σ)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hs] with σ hσ
      exact hcos σ hσ
    have h2 : HasDerivAt (fun σ ↦ cos (θ σ)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
    have hmul : -sin (θ s) * deriv θ s = 0 := h1.unique h2
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hsin_ne)
  obtain ⟨he, hf, hg, hKext, hKint⟩ := cor_f3_arclength_gaussCurvature h hs t
  set u := x s * sin (θ s) + y s * cos (θ s)
  have hu : u = x s * sin (θ s) := by simp [u, hcos_s]
  have husq : u ^ 2 = x s ^ 2 := by rw [hu, mul_pow, hsin_sq, mul_one]
  have hWpos : 0 < 1 + x s ^ 2 := by positivity
  have hWsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + x s ^ 2 := by
    rw [husq, Real.sq_sqrt hWpos.le]
  have hKext' : extrinsicGaussCurvature (psiF3 x y) s t = -x s ^ 2 / (1 + x s ^ 2) := by
    rw [hKext, he, hf, hg]
    simp only [hcos_s, hθ', mul_zero, add_zero, zero_add,
      show (0 : ℝ) ^ 2 = 0 by norm_num, zero_sub]
    have hnum : (-x s * sin (θ s) + u * (y s ^ 2 - x s ^ 2)) / Real.sqrt (1 + u ^ 2) *
          (-(u * -sin (θ s) ^ 2) / Real.sqrt (1 + u ^ 2)) -
        (u * (y s * sin (θ s)) / Real.sqrt (1 + u ^ 2)) ^ 2 = -x s ^ 2 := by
      rw [div_pow, div_mul_div_comm, ← sq, ← sub_div, hWsq, div_eq_iff hWpos.ne', hu]
      linear_combination -(x s ^ 2 * (1 + x s ^ 2) * hsin_sq) +
        x s ^ 2 * (y s ^ 2 - x s ^ 2) * sin (θ s) ^ 2 * hsin_sq -
        x s ^ 2 * y s ^ 2 * sin (θ s) ^ 2 * hsin_sq -
        x s ^ 2 * sin (θ s) ^ 2 * hsin_sq
    rw [hnum, husq]
  refine ⟨hKext', ?_⟩
  rw [hKint, hKext', husq]
  field_simp [hWpos.ne']
  ring

private theorem f3_f1_soliton_sin_eq_zero {I : Set ℝ} {x y θ : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ)
    (hK_indep : ∀ s ∈ I, K s 0 = K s 1)
    (hsol : ∀ p ∈ I ×ˢ (univ : Set ℝ),
      K p.1 p.2 = -inner ℝ (unitNormal (psiF3 x y) p.1 p.2) (F₁ (psiF3 x y p))) :
    ∀ s ∈ I, sin (θ s) = 0 ∧ K s 0 = 0 := by
  intro s hs
  have h0 := hsol (s, 0) ⟨hs, mem_univ _⟩
  have h1 := hsol (s, 1) ⟨hs, mem_univ _⟩
  rw [(lemma_inner_normal_f3_inv h hs 0).1, exp_zero, mul_one] at h0
  rw [(lemma_inner_normal_f3_inv h hs 1).1] at h1
  set u := x s * sin (θ s) + y s * cos (θ s)
  have hWpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have heq : -(sin (θ s) / Real.sqrt (1 + u ^ 2)) =
      -(sin (θ s) / Real.sqrt (1 + u ^ 2) * exp 1) := by
    rw [← h0, ← h1, hK_indep s hs]
  have hfac : sin (θ s) / Real.sqrt (1 + u ^ 2) * (exp 1 - 1) = 0 := by linarith
  have hexp : exp (1 : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < exp 1 := by simp
    linarith
  have hdiv : sin (θ s) / Real.sqrt (1 + u ^ 2) = 0 := (mul_eq_zero.mp hfac).resolve_right hexp
  have hsin : sin (θ s) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hWpos.ne'
  refine ⟨hsin, ?_⟩
  rw [h0, hsin, zero_div, neg_zero]

private theorem f3_f2_soliton_cos_eq_zero {I : Set ℝ} {x y θ : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ)
    (hK_indep : ∀ s ∈ I, K s 0 = K s 1)
    (hsol : ∀ p ∈ I ×ˢ (univ : Set ℝ),
      K p.1 p.2 = -inner ℝ (unitNormal (psiF3 x y) p.1 p.2) (F₂ (psiF3 x y p))) :
    ∀ s ∈ I, cos (θ s) = 0 ∧ K s 0 = 0 := by
  intro s hs
  have h0 := hsol (s, 0) ⟨hs, mem_univ _⟩
  have h1 := hsol (s, 1) ⟨hs, mem_univ _⟩
  rw [(lemma_inner_normal_f3_inv h hs 0).2.1, neg_zero, exp_zero, mul_one] at h0
  rw [(lemma_inner_normal_f3_inv h hs 1).2.1] at h1
  set u := x s * sin (θ s) + y s * cos (θ s)
  have hWpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have heq : cos (θ s) / Real.sqrt (1 + u ^ 2) =
      cos (θ s) / Real.sqrt (1 + u ^ 2) * exp (-1) := by
    linarith [hK_indep s hs]
  have hfac : cos (θ s) / Real.sqrt (1 + u ^ 2) * (1 - exp (-1)) = 0 := by linarith
  have hexp : 1 - exp (-1 : ℝ) ≠ 0 := by
    have : exp (-1 : ℝ) < 1 := by simp
    linarith
  have hdiv : cos (θ s) / Real.sqrt (1 + u ^ 2) = 0 := (mul_eq_zero.mp hfac).resolve_right hexp
  have hcos : cos (θ s) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hWpos.ne'
  refine ⟨hcos, ?_⟩
  rw [h0, hcos, zero_div, neg_zero, neg_zero]

/-! ### Theorem 4.1: `F₃`-invariant `F₁`-solitons -/

/-- **Theorem 4.1** (extrinsic classification): If an `F₃`-invariant surface parametrized by arc
length on a convex open interval `I` is an extrinsic `F₁`-soliton, then its generating curve lies
on the line `y = 0` with `x(s) = ±s + x₀` (so the surface is contained in the vertical plane
`y = 0`). -/
theorem thm_f3_inv_f1_soliton_extrinsic {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (h : IsF3ArcLengthOn I x y θ)
    (hsol : IsExtrinsicSoliton (psiF3 x y) F₁ (I ×ˢ univ)) :
    (∀ s ∈ I, y s = 0) ∧ ∃ ε ∈ ({1, -1} : Set ℝ), ∃ x₀, ∀ s ∈ I, x s = ε * s + x₀ := by
  have hK_indep : ∀ s ∈ I,
      extrinsicGaussCurvature (psiF3 x y) s 0 = extrinsicGaussCurvature (psiF3 x y) s 1 := by
    intro s hs
    obtain ⟨he0, hf0, hg0, hK0, _⟩ := cor_f3_arclength_gaussCurvature h hs 0
    obtain ⟨he1, hf1, hg1, hK1, _⟩ := cor_f3_arclength_gaussCurvature h hs 1
    rw [hK0, hK1, he0, he1, hf0, hf1, hg0, hg1]
  have hsinK := f3_f1_soliton_sin_eq_zero h hK_indep ((isExtrinsicSoliton_iff ..).mp hsol)
  have hsin : ∀ s ∈ I, sin (θ s) = 0 := fun s hs ↦ (hsinK s hs).1
  have hy0 : ∀ s ∈ I, y s = 0 := by
    intro s hs
    have hK0 : extrinsicGaussCurvature (psiF3 x y) s 0 = 0 := (hsinK s hs).2
    rw [(f3_curvatures_at_sin_eq_zero h hsin hs 0).1] at hK0
    have hden : 1 + y s ^ 2 ≠ 0 := by positivity
    have hysq : -y s ^ 2 = 0 := (div_eq_zero_iff.mp hK0).resolve_right hden
    nlinarith
  refine ⟨hy0, ?_⟩
  obtain ⟨hopen, hx, _, hθ⟩ := (isF3ArcLengthOn_iff I x y θ).mp h
  have hcos_cont : ContinuousOn (fun s ↦ cos (θ s)) I :=
    fun s hs ↦ (HasDerivAt.cos (hθ s hs).hasDerivAt).continuousAt.continuousWithinAt
  have hcos_sq : ∀ s ∈ I, cos (θ s) ^ 2 = 1 := fun s hs ↦ by
    have htrig := sin_sq_add_cos_sq (θ s)
    rw [hsin s hs] at htrig
    linarith
  obtain ⟨ε, hε, hcos_eq⟩ := sign_const_of_sq_eq_one hI_conv hcos_cont hcos_sq
  rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨ε, hε, 0, fun _ hs ↦ hs.elim⟩
  refine ⟨ε, hε, x s₀ - ε * s₀, fun s hs ↦ ?_⟩
  have hd : ∀ σ ∈ I, HasDerivAt (fun r ↦ x r - ε * r) 0 σ := by
    intro σ hσ
    have h1 := hx σ hσ
    rw [hcos_eq σ hσ] at h1
    have h2 : HasDerivAt (fun r ↦ ε * r) ε σ := by simpa using (hasDerivAt_id' σ).const_mul ε
    simpa [sub_self] using h1.fun_sub h2
  have hconst := eq_const_of_hasDerivAt_zero hopen hI_conv hd hs hs₀
  linarith

/-- **Theorem 4.1** (converse): Any `F₃`-invariant parametrization of the vertical plane `y = 0`
with `x(s) = ε s + x₀` (`ε ∈ {1, -1}`) is an extrinsic `F₁`-soliton on `ℝ²`. -/
theorem thm_f3_inv_f1_soliton_extrinsic_converse {ε : ℝ} (hε : ε ∈ ({1, -1} : Set ℝ)) (x₀ : ℝ) :
    IsExtrinsicSoliton (psiF3 (fun s ↦ ε * s + x₀) (fun _ ↦ 0)) F₁ univ := by
  have hθc : ∃ c : ℝ, cos c = ε ∧ sin c = 0 := by
    rcases (by simpa using hε : ε = 1 ∨ ε = -1) with rfl | rfl
    · exact ⟨0, cos_zero, sin_zero⟩
    · exact ⟨Real.pi, cos_pi, sin_pi⟩
  obtain ⟨c, hcos, hsin⟩ := hθc
  have harc : IsF3ArcLengthOn univ (fun s ↦ ε * s + x₀) (fun _ ↦ 0) (fun _ ↦ c) := by
    rw [isF3ArcLengthOn_iff]
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun _ _ ↦ differentiableAt_const c⟩
    · rw [hcos]
      simpa using ((hasDerivAt_id' s).const_mul ε).add_const x₀
    · rw [hsin]
      exact hasDerivAt_const s (0 : ℝ)
  rw [isExtrinsicSoliton_iff]
  intro p _
  rw [(f3_curvatures_at_sin_eq_zero harc (fun _ _ ↦ hsin) (mem_univ p.1) p.2).1,
    (lemma_inner_normal_f3_inv harc (mem_univ p.1) p.2).1, hsin]
  simp

/-- **Theorem 4.1** (intrinsic non-existence): There are no `F₃`-invariant intrinsic `F₁`-solitons
on any nonempty open interval `I`. -/
theorem thm_f3_inv_f1_soliton_intrinsic {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI_ne : I.Nonempty) (h : IsF3ArcLengthOn I x y θ) :
    ¬ IsIntrinsicSoliton (psiF3 x y) F₁ (I ×ˢ univ) := by
  intro hsol
  have hK_indep : ∀ s ∈ I,
      intrinsicGaussCurvature (psiF3 x y) s 0 = intrinsicGaussCurvature (psiF3 x y) s 1 := by
    intro s hs
    obtain ⟨he0, hf0, hg0, hKe0, hKi0⟩ := cor_f3_arclength_gaussCurvature h hs 0
    obtain ⟨he1, hf1, hg1, hKe1, hKi1⟩ := cor_f3_arclength_gaussCurvature h hs 1
    rw [hKi0, hKi1, hKe0, hKe1, he0, he1, hf0, hf1, hg0, hg1]
  have hsinK := f3_f1_soliton_sin_eq_zero h hK_indep ((isIntrinsicSoliton_iff ..).mp hsol)
  have hsin : ∀ s ∈ I, sin (θ s) = 0 := fun s hs ↦ (hsinK s hs).1
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hK0 : intrinsicGaussCurvature (psiF3 x y) s₀ 0 = 0 := (hsinK s₀ hs₀).2
  rw [(f3_curvatures_at_sin_eq_zero h hsin hs₀ 0).2] at hK0
  have hden : 1 + y s₀ ^ 2 ≠ 0 := by positivity
  have : (-1 : ℝ) = 0 := (div_eq_zero_iff.mp hK0).resolve_right hden
  norm_num at this

/-! ### Theorem 4.2: `F₃`-invariant `F₂`-solitons -/

/-- **Theorem 4.2** (extrinsic classification): If an `F₃`-invariant surface parametrized by arc
length on a convex open interval `I` is an extrinsic `F₂`-soliton, then its generating curve lies
on the line `x = 0` with `y(s) = ±s + y₀` (so the surface is contained in the vertical plane
`x = 0`). -/
theorem thm_f3_inv_f2_soliton_extrinsic {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (h : IsF3ArcLengthOn I x y θ)
    (hsol : IsExtrinsicSoliton (psiF3 x y) F₂ (I ×ˢ univ)) :
    (∀ s ∈ I, x s = 0) ∧ ∃ ε ∈ ({1, -1} : Set ℝ), ∃ y₀, ∀ s ∈ I, y s = ε * s + y₀ := by
  have hK_indep : ∀ s ∈ I,
      extrinsicGaussCurvature (psiF3 x y) s 0 = extrinsicGaussCurvature (psiF3 x y) s 1 := by
    intro s hs
    obtain ⟨he0, hf0, hg0, hK0, _⟩ := cor_f3_arclength_gaussCurvature h hs 0
    obtain ⟨he1, hf1, hg1, hK1, _⟩ := cor_f3_arclength_gaussCurvature h hs 1
    rw [hK0, hK1, he0, he1, hf0, hf1, hg0, hg1]
  have hcosK := f3_f2_soliton_cos_eq_zero h hK_indep ((isExtrinsicSoliton_iff ..).mp hsol)
  have hcos : ∀ s ∈ I, cos (θ s) = 0 := fun s hs ↦ (hcosK s hs).1
  have hx0 : ∀ s ∈ I, x s = 0 := by
    intro s hs
    have hK0 : extrinsicGaussCurvature (psiF3 x y) s 0 = 0 := (hcosK s hs).2
    rw [(f3_curvatures_at_cos_eq_zero h hcos hs 0).1] at hK0
    have hden : 1 + x s ^ 2 ≠ 0 := by positivity
    have hxsq : -x s ^ 2 = 0 := (div_eq_zero_iff.mp hK0).resolve_right hden
    nlinarith
  refine ⟨hx0, ?_⟩
  obtain ⟨hopen, _, hy, hθ⟩ := (isF3ArcLengthOn_iff I x y θ).mp h
  have hsin_cont : ContinuousOn (fun s ↦ sin (θ s)) I :=
    fun s hs ↦ (HasDerivAt.sin (hθ s hs).hasDerivAt).continuousAt.continuousWithinAt
  have hsin_sq : ∀ s ∈ I, sin (θ s) ^ 2 = 1 := fun s hs ↦ by
    have htrig := sin_sq_add_cos_sq (θ s)
    rw [hcos s hs] at htrig
    linarith
  obtain ⟨ε, hε, hsin_eq⟩ := sign_const_of_sq_eq_one hI_conv hsin_cont hsin_sq
  rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨ε, hε, 0, fun _ hs ↦ hs.elim⟩
  refine ⟨ε, hε, y s₀ - ε * s₀, fun s hs ↦ ?_⟩
  have hd : ∀ σ ∈ I, HasDerivAt (fun r ↦ y r - ε * r) 0 σ := by
    intro σ hσ
    have h1 := hy σ hσ
    rw [hsin_eq σ hσ] at h1
    have h2 : HasDerivAt (fun r ↦ ε * r) ε σ := by simpa using (hasDerivAt_id' σ).const_mul ε
    simpa [sub_self] using h1.fun_sub h2
  have hconst := eq_const_of_hasDerivAt_zero hopen hI_conv hd hs hs₀
  linarith

/-- **Theorem 4.2** (converse): Any `F₃`-invariant parametrization of the vertical plane `x = 0`
with `y(s) = ε s + y₀` (`ε ∈ {1, -1}`) is an extrinsic `F₂`-soliton on `ℝ²`. -/
theorem thm_f3_inv_f2_soliton_extrinsic_converse {ε : ℝ} (hε : ε ∈ ({1, -1} : Set ℝ)) (y₀ : ℝ) :
    IsExtrinsicSoliton (psiF3 (fun _ ↦ 0) (fun s ↦ ε * s + y₀)) F₂ univ := by
  have hθc : ∃ c : ℝ, cos c = 0 ∧ sin c = ε := by
    rcases (by simpa using hε : ε = 1 ∨ ε = -1) with rfl | rfl
    · exact ⟨Real.pi / 2, cos_pi_div_two, sin_pi_div_two⟩
    · exact ⟨-(Real.pi / 2), by simp [cos_neg, cos_pi_div_two], by simp [sin_neg, sin_pi_div_two]⟩
  obtain ⟨c, hcos, hsin⟩ := hθc
  have harc : IsF3ArcLengthOn univ (fun _ ↦ 0) (fun s ↦ ε * s + y₀) (fun _ ↦ c) := by
    rw [isF3ArcLengthOn_iff]
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun _ _ ↦ differentiableAt_const c⟩
    · rw [hcos]
      exact hasDerivAt_const s (0 : ℝ)
    · rw [hsin]
      simpa using ((hasDerivAt_id' s).const_mul ε).add_const y₀
  rw [isExtrinsicSoliton_iff]
  intro p _
  rw [(f3_curvatures_at_cos_eq_zero harc (fun _ _ ↦ hcos) (mem_univ p.1) p.2).1,
    (lemma_inner_normal_f3_inv harc (mem_univ p.1) p.2).2.1, hcos]
  simp

/-- **Theorem 4.2** (intrinsic non-existence): There are no `F₃`-invariant intrinsic `F₂`-solitons
on any nonempty open interval `I`. -/
theorem thm_f3_inv_f2_soliton_intrinsic {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI_ne : I.Nonempty) (h : IsF3ArcLengthOn I x y θ) :
    ¬ IsIntrinsicSoliton (psiF3 x y) F₂ (I ×ˢ univ) := by
  intro hsol
  have hK_indep : ∀ s ∈ I,
      intrinsicGaussCurvature (psiF3 x y) s 0 = intrinsicGaussCurvature (psiF3 x y) s 1 := by
    intro s hs
    obtain ⟨he0, hf0, hg0, hKe0, hKi0⟩ := cor_f3_arclength_gaussCurvature h hs 0
    obtain ⟨he1, hf1, hg1, hKe1, hKi1⟩ := cor_f3_arclength_gaussCurvature h hs 1
    rw [hKi0, hKi1, hKe0, hKe1, he0, he1, hf0, hf1, hg0, hg1]
  have hcosK := f3_f2_soliton_cos_eq_zero h hK_indep ((isIntrinsicSoliton_iff ..).mp hsol)
  have hcos : ∀ s ∈ I, cos (θ s) = 0 := fun s hs ↦ (hcosK s hs).1
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hK0 : intrinsicGaussCurvature (psiF3 x y) s₀ 0 = 0 := (hcosK s₀ hs₀).2
  rw [(f3_curvatures_at_cos_eq_zero h hcos hs₀ 0).2] at hK0
  have hden : 1 + x s₀ ^ 2 ≠ 0 := by positivity
  have : (-1 : ℝ) = 0 := (div_eq_zero_iff.mp hK0).resolve_right hden
  norm_num at this

/-! ### Corollary 4.3: Non-existence of `F₃`-invariant intrinsic `F₁`- and `F₂`-solitons -/

/-- **Corollary 4.3**: There are no `F₃`-invariant intrinsic `F₁`- or `F₂`-solitons of the Gauss
curvature flow in `Sol`. -/
theorem cor_no_f3_inv_intrinsic_f1_f2_solitons {I : Set ℝ} {x y θ : ℝ → ℝ}
    (hI_ne : I.Nonempty) (h : IsF3ArcLengthOn I x y θ) :
    ¬ IsIntrinsicSoliton (psiF3 x y) F₁ (I ×ˢ univ) ∧
      ¬ IsIntrinsicSoliton (psiF3 x y) F₂ (I ×ˢ univ) :=
  ⟨thm_f3_inv_f1_soliton_intrinsic hI_ne h, thm_f3_inv_f2_soliton_intrinsic hI_ne h⟩

end Papers.arxiv_2605_17097
