module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13033.Definitions
public import Papers.arxiv_2605_13033.SpecialSurfaces

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2605_13033.ClassificationStep1
import Papers.arxiv_2605_13033.ClassificationStep1Bridge
import Papers.arxiv_2605_13033.ClassificationStep2Hyp
import Papers.arxiv_2605_13033.ClassificationStep2Zero
import Papers.arxiv_2605_13033.ExampleTwo
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Separable Critical Points of the Dirichlet Energy: Main Classification Theorems

Repaired local and global classification theorems for separable critical points of the Dirichlet
energy, formalized under standard Lean axioms from Section 1 (Theorem 1.4 and Corollary 1.5)
of Rafael López, *"Separable surfaces that are critical points of the Dirichlet energy"*
(`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.theorem_1_4_repaired`: complete repaired local classification
  (Theorem 1.4) over nonempty open sub-rectangles `rect I₀ J₀ ⊆ Ω`, covering translation surfaces,
  rotational surfaces, oblique parabolic cylinders (`Λ ≠ 0`), vertically shifted trig-exp
  homothetical surfaces (`Λ = 0`), and all eight `Λ = 0` ODE first-integral families (`m < 0`,
  `m = 0`, and all six `m > 0` hyperbolic and exponential branches).
- `Papers.arxiv_2605_13033.bridge_exp_same_branch_to_shifted_homothetical`: bridge showing that
  the `m > 0` exponential-same branch (`Z = c₁ exp(-k h)`) yields a vertically shifted
  homothetical surface `φ p = z₀ + p(x) q(y)` classified by `prop1_homothetical_zero`.
- `Papers.arxiv_2605_13033.corollary_1_5_repaired`: repaired local `Λ ≠ 0` classification
  (Corollary 1.5) restricting solutions to translation, rotational, and oblique parabolic cylinder
  surfaces.
- `Papers.arxiv_2605_13033.corollary_1_5_repaired_of_convex`: global analytic continuation of
  `corollary_1_5_repaired` across any nonempty open convex planar domain `Ω` (with the rotational
  axis excluded from `Ω` whenever `c₁ ≠ 0`).

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 1 (Theorem `\ref{t1}`
  and its Corollary), lines 172–200.

## Formalization Notes
- `theorem_1_4_repaired` incorporates the omitted cases from Sections 3–4: oblique parabolic
  cylinders (`Λ ≠ 0`), vertically shifted trig-exp homothetical surfaces (`Λ = 0`), the `m = 0`
  opposite-sign quadratic branch (`\eqref{ss1}`-type polynomial), and the five additional `m > 0`
  hyperbolic/exponential branches (`cosh`-opposite, `sinh`-same, `sinh`-opposite, `exp`-opposite,
  and `exp`-same).
- `corollary_1_5_repaired` and `corollary_1_5_repaired_of_convex` include the oblique parabolic
  cylinder branch omitted from the literal Corollary 1.5 statement when `Λ ≠ 0`.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Private calculus, interval, PDE, and continuation helpers -/

section PrivateHelpers

private lemma hasDerivAt_of_cd1 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  exact ((hf.differentiableOn hn0).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private lemma exists_open_interval_nhds_of_ne {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) {x₀ a : ℝ} (hx₀ : x₀ ∈ s) (hne : f x₀ ≠ a) :
    ∃ s₀ : Set ℝ, IsOpen s₀ ∧ s₀.OrdConnected ∧ x₀ ∈ s₀ ∧ s₀ ⊆ s ∧ ∀ x ∈ s₀, f x ≠ a := by
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ s ∧ f x ≠ a :=
    Filter.inter_mem (hs.mem_nhds hx₀) ((hf.continuousAt (hs.mem_nhds hx₀)).eventually_ne hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨Set.Ioo (x₀ - δ) (x₀ + δ), isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
    fun x hx ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
      by linarith [hx.2]⟩)).1,
    fun x hx ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
      by linarith [hx.2]⟩)).2⟩

private lemma continuous_const_sign_on_interval {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ s) (hφne : ∀ x ∈ s, φ x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ s, 0 < σ * φ x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun _ h ↦ h.elim⟩
  have hpre : IsPreconnected s := hsc.convex.isPreconnected
  rcases lt_or_gt_of_ne (hφne x₀ hx₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    have hlt : φ x < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx₀ hx hφ ⟨hneg.le, hge⟩
      exact hφne c hc hc0
    linarith
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    have hgt : 0 < φ x := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx hx₀ hφ ⟨hle, hpos.le⟩
      exact hφne c hc hc0
    linarith

private lemma strictMono_or_strictAnti_of_deriv_ne_zero {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hf' : ∀ x ∈ s, deriv f x ≠ 0) :
    StrictMonoOn f s ∨ StrictAntiOn f s := by
  obtain ⟨σ, hσ, hσpos⟩ := continuous_const_sign_on_interval hs hsc
    (hf.deriv_of_isOpen hs (m := 1) (by simp)).continuousOn hf'
  rcases hσ with rfl | rfl
  · left; refine strictMonoOn_of_deriv_pos hsc.convex hf.continuousOn fun x hx ↦ ?_
    rw [hs.interior_eq] at hx; simpa using hσpos x hx
  · right; refine strictAntiOn_of_deriv_neg hsc.convex hf.continuousOn fun x hx ↦ ?_
    rw [hs.interior_eq] at hx; linarith [hσpos x hx]

private lemma ordConnected_inter_preimage {I U : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hUc : U.OrdConnected) :
    (I ∩ f ⁻¹' U).OrdConnected := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ x hx ↦ ?_⟩
  have hxI : x ∈ I := hIc.out hx₁.1 hx₂.1 hx
  refine ⟨hxI, ?_⟩
  rcases strictMono_or_strictAnti_of_deriv_ne_zero hI hIc hf hf' with hm | ha
  · exact hUc.out hx₁.2 hx₂.2 ⟨hm.monotoneOn hx₁.1 hxI hx.1, hm.monotoneOn hxI hx₂.1 hx.2⟩
  · exact hUc.out hx₂.2 hx₁.2 ⟨ha.antitoneOn hxI hx₂.1 hx.2, ha.antitoneOn hx₁.1 hxI hx.1⟩

private lemma pullback_interval_of_subset_image {I U : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hU : IsOpen U) (hUc : U.OrdConnected) (hUne : U.Nonempty) (hUI : U ⊆ f '' I) :
    let I₁ := I ∩ f ⁻¹' U
    IsOpen I₁ ∧ I₁.OrdConnected ∧ I₁.Nonempty ∧ I₁ ⊆ I ∧ f '' I₁ = U := by
  refine ⟨hf.continuousOn.isOpen_inter_preimage hI hU,
    ordConnected_inter_preimage hI hIc hf hf' hUc, ?_, inter_subset_left, ?_⟩
  · obtain ⟨u, hu⟩ := hUne
    obtain ⟨x, hx, rfl⟩ := hUI hu
    exact ⟨x, hx, hu⟩
  · ext u
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hu
      obtain ⟨x, hx, rfl⟩ := hUI hu
      exact ⟨x, ⟨hx, hu⟩, rfl⟩

private lemma norm_pt_sub_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖pt x₁ y₁ - pt x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma exists_deriv_h_ne_zero_of_open {Λ : ℝ} {I J K : Set ℝ} {f g h : ℝ → ℝ}
    (hsep : IsSeparableFunctions f g h I J K) (hreg : IsRegularSeparable f g h I J K)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0)
    (hPDE : SatisfiesDirichletPDE Λ Ω φ) :
    ∃ p₀ ∈ Ω, deriv h (φ p₀) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hΩne
  refine ⟨p₀, hp₀, fun hh0 ↦ ?_⟩
  rcases (isSeparableFunctions_iff f g h I J K).mp hsep with
    ⟨hI, _, _, hJ, _, _, hK, _, _, hf, hg, hh⟩
  have hφ2 : ContDiffOn ℝ 2 φ Ω := ((satisfiesDirichletPDE_iff Λ Ω φ).mp hPDE).1
  have hφ_at : DifferentiableAt ℝ φ p₀ :=
    (hφ2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hp₀)
  have hp₀_mem := hgraph p₀ hp₀
  have hpt_fst : HasDerivAt (fun t : ℝ ↦ pt t (p₀ 1)) (EuclideanSpace.single 0 1) (p₀ 0) := by
    rw [show (fun t : ℝ ↦ pt t (p₀ 1)) =
        fun t ↦ pt 0 (p₀ 1) + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      ext t i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id (p₀ 0)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (pt 0 (p₀ 1))
  have hpt_snd : HasDerivAt (fun s : ℝ ↦ pt (p₀ 0) s) (EuclideanSpace.single 1 1) (p₀ 1) := by
    rw [show (fun s : ℝ ↦ pt (p₀ 0) s) =
        fun s ↦ pt (p₀ 0) 0 + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
      ext s i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id (p₀ 1)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (pt (p₀ 0) 0)
  have hpt_p₀ : pt (p₀ 0) (p₀ 1) = p₀ := pt_eta p₀
  have hh_at : HasDerivAt h (deriv h (φ p₀)) (φ (pt (p₀ 0) (p₀ 1))) := by
    rw [hpt_p₀]
    exact hasDerivAt_of_cd1 hK (by simp) hh hp₀_mem.2.2.1
  have hφ_at' : HasFDerivAt φ (fderiv ℝ φ p₀) (pt (p₀ 0) (p₀ 1)) := by
    rw [hpt_p₀]
    exact hφ_at.hasFDerivAt
  have hφx : HasDerivAt (fun t ↦ φ (pt t (p₀ 1)))
      (fderiv ℝ φ p₀ (EuclideanSpace.single 0 1)) (p₀ 0) :=
    hφ_at'.comp_hasDerivAt (p₀ 0) hpt_fst
  have hφy : HasDerivAt (fun s ↦ φ (pt (p₀ 0) s))
      (fderiv ℝ φ p₀ (EuclideanSpace.single 1 1)) (p₀ 1) :=
    hφ_at'.comp_hasDerivAt (p₀ 1) hpt_snd
  have hhx : HasDerivAt (fun t ↦ h (φ (pt t (p₀ 1))))
      (deriv h (φ p₀) * fderiv ℝ φ p₀ (EuclideanSpace.single 0 1)) (p₀ 0) :=
    hh_at.comp (p₀ 0) hφx
  have hhy : HasDerivAt (fun s ↦ h (φ (pt (p₀ 0) s)))
      (deriv h (φ p₀) * fderiv ℝ φ p₀ (EuclideanSpace.single 1 1)) (p₀ 1) :=
    hh_at.comp (p₀ 1) hφy
  have hf_eq :
      (fun t ↦ f t + g (p₀ 1) + h (φ (pt t (p₀ 1)))) =ᶠ[𝓝 (p₀ 0)] fun _ ↦ (0 : ℝ) := by
    have hmem : (fun t ↦ pt t (p₀ 1)) ⁻¹' Ω ∈ 𝓝 (p₀ 0) :=
      hpt_fst.continuousAt.preimage_mem_nhds (by rw [hpt_p₀]; exact hΩ.mem_nhds hp₀)
    filter_upwards [hmem] with t ht
    simpa using (hgraph (pt t (p₀ 1)) ht).2.2.2
  have hg_eq :
      (fun s ↦ f (p₀ 0) + g s + h (φ (pt (p₀ 0) s))) =ᶠ[𝓝 (p₀ 1)] fun _ ↦ (0 : ℝ) := by
    have hmem : (fun s ↦ pt (p₀ 0) s) ⁻¹' Ω ∈ 𝓝 (p₀ 1) :=
      hpt_snd.continuousAt.preimage_mem_nhds (by rw [hpt_p₀]; exact hΩ.mem_nhds hp₀)
    filter_upwards [hmem] with s hs
    simpa using (hgraph (pt (p₀ 0) s) hs).2.2.2
  have hFx : (0 : ℝ) =
      deriv f (p₀ 0) + deriv h (φ p₀) * fderiv ℝ φ p₀ (EuclideanSpace.single 0 1) := by
    have hd :=
      (((hasDerivAt_of_cd1 hI (by simp) hf hp₀_mem.1).add_const (g (p₀ 1))).add hhx).deriv
    change deriv (fun t ↦ f t + g (p₀ 1) + h (φ (pt t (p₀ 1)))) (p₀ 0) = _ at hd
    rw [hf_eq.deriv_eq, deriv_const'] at hd
    exact hd
  have hGy : (0 : ℝ) =
      deriv g (p₀ 1) + deriv h (φ p₀) * fderiv ℝ φ p₀ (EuclideanSpace.single 1 1) := by
    have hd :=
      (((hasDerivAt_of_cd1 hJ (by simp) hg hp₀_mem.2.1).const_add (f (p₀ 0))).add hhy).deriv
    change deriv (fun s ↦ f (p₀ 0) + g s + h (φ (pt (p₀ 0) s))) (p₀ 1) = _ at hd
    rw [hg_eq.deriv_eq, deriv_const'] at hd
    exact hd
  have hf0 : deriv f (p₀ 0) = 0 := by rw [hh0, zero_mul, add_zero] at hFx; linarith
  have hg0 : deriv g (p₀ 1) = 0 := by rw [hh0, zero_mul, add_zero] at hGy; linarith
  have hreg_p₀ := ((isRegularSeparable_iff f g h I J K).mp hreg)
    (p₀ 0) hp₀_mem.1 (p₀ 1) hp₀_mem.2.1 (φ p₀) hp₀_mem.2.2.1 hp₀_mem.2.2.2
  rw [hf0, hg0, hh0] at hreg_p₀
  exact hreg_p₀ (by norm_num)

private lemma exists_rect_around_pt_preimage {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContinuousOn φ Ω) {K₁ : Set ℝ} (hK₁ : IsOpen K₁)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ Ω) (hφp₀ : φ p₀ ∈ K₁) :
    ∃ I₁ J₁ : Set ℝ,
      IsOpen I₁ ∧ I₁.OrdConnected ∧ p₀ 0 ∈ I₁ ∧
      IsOpen J₁ ∧ J₁.OrdConnected ∧ p₀ 1 ∈ J₁ ∧
      rect I₁ J₁ ⊆ Ω ∧ ∀ p ∈ rect I₁ J₁, φ p ∈ K₁ := by
  have hU : IsOpen (Ω ∩ φ ⁻¹' K₁) := hφ.isOpen_inter_preimage hΩ hK₁
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p₀ ⟨hp₀, hφp₀⟩
  let I₁ : Set ℝ := Set.Ioo (p₀ 0 - ε / 2) (p₀ 0 + ε / 2)
  let J₁ : Set ℝ := Set.Ioo (p₀ 1 - ε / 2) (p₀ 1 + ε / 2)
  have hsub : rect I₁ J₁ ⊆ Ω ∩ φ ⁻¹' K₁ := fun p hp ↦ hball (by
    have hp' := (mem_rect_iff I₁ J₁ p).mp hp
    rw [Metric.mem_ball, dist_eq_norm, ← pt_eta p, ← pt_eta p₀]
    have hx : |p 0 - p₀ 0| < ε / 2 := abs_lt.mpr ⟨by linarith [hp'.1.1], by linarith [hp'.1.2]⟩
    have hy : |p 1 - p₀ 1| < ε / 2 := abs_lt.mpr ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩
    have hsq : ‖pt (p 0) (p 1) - pt (p₀ 0) (p₀ 1)‖ ^ 2 < ε ^ 2 := by
      rw [norm_pt_sub_pt_sq]
      have hx2 : (p 0 - p₀ 0) ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_lt.mp hx]
      have hy2 : (p 1 - p₀ 1) ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_lt.mp hy]
      nlinarith
    have hlt : √(‖pt (p 0) (p 1) - pt (p₀ 0) (p₀ 1)‖ ^ 2) < √(ε ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hlt)
  exact ⟨I₁, J₁, isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
    isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
    fun _ hp ↦ (hsub hp).1, fun _ hp ↦ (hsub hp).2⟩

private lemma satisfiesDirichletPDE_mono {Λ : ℝ} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hUV : U ⊆ V) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ V φ) :
    SatisfiesDirichletPDE Λ U φ := by
  rw [satisfiesDirichletPDE_iff] at hPDE ⊢
  exact ⟨hPDE.1.mono hUV, fun p hp ↦ hPDE.2 p (hUV hp)⟩

private lemma harmonicOnNhd_sub_of_satisfiesDirichletPDE {Λ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : SatisfiesDirichletPDE Λ Ω φ) (hψ : SatisfiesDirichletPDE Λ Ω ψ) :
    InnerProductSpace.HarmonicOnNhd (φ - ψ) Ω := by
  rw [satisfiesDirichletPDE_iff] at hφ hψ
  rw [← laplacian_eq_zero_iff_harmonicOnNhd hΩ]
  refine ⟨hφ.1.sub hψ.1, fun p hp ↦ ?_⟩
  rw [(hφ.1.contDiffAt (hΩ.mem_nhds hp)).laplacian_sub (hψ.1.contDiffAt (hΩ.mem_nhds hp)),
    hφ.2 p hp, hψ.2 p hp, sub_self]

private lemma satisfiesDirichletPDE_oblique_cylinder (Λ a b α β : ℝ) :
    SatisfiesDirichletPDE Λ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 + α * (a * p 0 + b * p 1) + β) ∨
      a ^ 2 + b ^ 2 = 0 := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · exact Or.inr hab
  left
  let c : ℝ := Λ / (4 * (a ^ 2 + b ^ 2))
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ c * (a * p 0 + b * p 1) ^ 2 + α * (a * p 0 + b * p 1) + β
  have hlin : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ a * p 0 + b * p 1) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hψ_cd : ContDiffOn ℝ 2 ψ Set.univ :=
    (((contDiff_const.mul (hlin.pow 2)).add (contDiff_const.mul hlin)).add
      contDiff_const).of_le (by simp) |>.contDiffOn
  rw [satisfiesDirichletPDE_pt_iff isOpen_univ]
  refine ⟨hψ_cd, fun x y _ ↦ ?_⟩
  have hpdX : (fun t ↦ pdX ψ t y) = fun t ↦ c * (2 * a * (a * t + b * y)) + α * a := by
    funext t
    have hd : HasDerivAt (fun s ↦ c * (a * s + b * y) ^ 2 + α * (a * s + b * y) + β)
        (c * (2 * (a * t + b * y) * a) + α * a) t := by
      have hl : HasDerivAt (fun s ↦ a * s + b * y) a t :=
        (((hasDerivAt_id t).const_mul a).add_const (b * y)).congr_deriv (by ring)
      exact ((((hl.pow 2).const_mul c).add (hl.const_mul α)).add_const β).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    simpa [pdX_def, ψ, mul_comm, mul_left_comm, mul_assoc] using hd.deriv
  have hpdY : (fun s ↦ pdY ψ x s) = fun s ↦ c * (2 * b * (a * x + b * s)) + α * b := by
    funext s
    have hd : HasDerivAt (fun r ↦ c * (a * x + b * r) ^ 2 + α * (a * x + b * r) + β)
        (c * (2 * (a * x + b * s) * b) + α * b) s := by
      have hl : HasDerivAt (fun r ↦ a * x + b * r) b s :=
        (((hasDerivAt_id s).const_mul b).const_add (a * x)).congr_deriv (by ring)
      exact ((((hl.pow 2).const_mul c).add (hl.const_mul α)).add_const β).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    simpa [pdY_def, ψ, mul_comm, mul_left_comm, mul_assoc] using hd.deriv
  have hxx : pdXX ψ x y = 2 * c * a ^ 2 := by
    rw [pdXX_def, hpdX]
    have hd : HasDerivAt (fun t ↦ c * (2 * a * (a * t + b * y)) + α * a) (2 * c * a ^ 2) x :=
      (((((hasDerivAt_id x).const_mul a).add_const (b * y)).const_mul (2 * a)).const_mul
        c).add_const (α * a) |>.congr_deriv (by ring)
    exact hd.deriv
  have hyy : pdYY ψ x y = 2 * c * b ^ 2 := by
    rw [pdYY_def, hpdY]
    have hd : HasDerivAt (fun s ↦ c * (2 * b * (a * x + b * s)) + α * b) (2 * c * b ^ 2) y :=
      (((((hasDerivAt_id y).const_mul b).const_add (a * x)).const_mul (2 * b)).const_mul
        c).add_const (α * b) |>.congr_deriv (by ring)
    exact hd.deriv
  rw [hxx, hyy]
  dsimp [c]
  field_simp [hab]
  ring

end PrivateHelpers

/-! ### Part 1: Repaired Theorem 1.4 (`theorem_1_4_repaired`) -/

section MainTheorems

/-- **Repaired Theorem 1.4 (Local classification of separable critical points)**:
if `φ` is a local `C²` graph over a nonempty open planar domain `Ω` satisfying both the separable
equation `f(x) + g(y) + h(φ(x, y)) = 0` (regular, smooth) and the Dirichlet-energy critical-point
equation `Δ φ = Λ / 2`, then there exists a nonempty open sub-rectangle `rect I₀ J₀ ⊆ Ω` with
`φ '' rect I₀ J₀ ⊆ K₀ ⊆ K` on which either:
1. `φ` is a translation surface `\eqref{sol2}`,
2. `φ` is a shifted-axis rotational surface `\eqref{sol4}`,
3. `Λ ≠ 0` and `φ` is an oblique parabolic cylinder
   `(Λ / (4(a² + b²)))(ax + by)² + α(ax + by) + β`,
4. `Λ = 0` and `φ` is a vertically shifted trig-exp homothetical surface, or
5. `Λ = 0` and `(f, g, h)` solves one of the eight explicit first-integral ODE systems on
   `(I₀, J₀, K₀)`: the trigonometric system `\eqref{ss1}` (`m < 0`), the opposite-sign quadratic
   system (`m = 0`), or one of the six `m > 0` hyperbolic and exponential systems (including
   `\eqref{ss2}`). -/
theorem theorem_1_4_repaired
    {Λ : ℝ} {I J K : Set ℝ} {f g h : ℝ → ℝ}
    (hsep : IsSeparableFunctions f g h I J K)
    (hreg : IsRegularSeparable f g h I J K)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0)
    (hPDE : SatisfiesDirichletPDE Λ Ω φ) :
    ∃ I₀ J₀ K₀ : Set ℝ,
      IsOpen I₀ ∧ I₀.OrdConnected ∧ I₀.Nonempty ∧ I₀ ⊆ I ∧
      IsOpen J₀ ∧ J₀.OrdConnected ∧ J₀.Nonempty ∧ J₀ ⊆ J ∧
      IsOpen K₀ ∧ K₀.OrdConnected ∧ K₀.Nonempty ∧ K₀ ⊆ K ∧
      rect I₀ J₀ ⊆ Ω ∧ (∀ p ∈ rect I₀ J₀, φ p ∈ K₀) ∧
      ((∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₀ J₀,
          φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) +
            (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂))
      ∨ (∃ x₀ y₀ c₁ c₂ : ℝ, (∀ x ∈ I₀, x ≠ x₀) ∧ (∀ y ∈ J₀, y ≠ y₀) ∧
          ∀ p ∈ rect I₀ J₀,
            φ p = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
              (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂)
      ∨ (Λ ≠ 0 ∧ ∃ a b α β : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
          ∀ p ∈ rect I₀ J₀,
            φ p = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 +
              α * (a * p 0 + b * p 1) + β)
      ∨ (Λ = 0 ∧ ∃ z₀ μ b₁ b₂ : ℝ, μ ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
          ((∀ p ∈ rect I₀ J₀,
              φ p = z₀ + Real.exp (μ * p 0) *
                (b₁ * Real.cos (μ * p 1) + b₂ * Real.sin (μ * p 1))) ∨
           (∀ p ∈ rect I₀ J₀,
              φ p = z₀ + Real.exp (μ * p 1) *
                (b₁ * Real.cos (μ * p 0) + b₂ * Real.sin (μ * p 0)))))
      ∨ (Λ = 0 ∧
          ((∃ r k d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cos (k * f x - d₁) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cos (k * g y - d₂) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * (1 + Real.cos (k * h z + d₁ + d₂)))) ∨
           (∃ a₂ a₃ a₄ b₃ b₄ c₁ : ℝ, a₂ ≠ 0 ∧ 0 < c₁ ∧ a₃ ^ 2 - b₃ ^ 2 = 4 * a₂ * (a₄ + b₄) ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = a₂ * f x ^ 2 + a₃ * f x + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = -a₂ * g y ^ 2 + b₃ * g y + b₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * (-2 * a₂ * h z + a₃ - b₃) ^ 2)) ∨
           (∃ r k d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cosh (k * f x - d₁) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cosh (k * g y - d₂) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * (1 + Real.cosh (k * h z + d₁ + d₂)))) ∨
           (∃ r k d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cosh (k * f x - d₁) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = -r * Real.cosh (k * g y - d₂) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * (Real.cosh (k * h z + d₁ + d₂) - 1))) ∨
           (∃ r k d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.sinh (k * f x - d₁) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.sinh (k * g y - d₂) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * (Real.cosh (k * h z + d₁ + d₂) - 1))) ∨
           (∃ r k d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.sinh (k * f x - d₁) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = -r * Real.sinh (k * g y - d₂) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * (1 + Real.cosh (k * h z + d₁ + d₂)))) ∨
           (∃ k α β a₄ c₁ : ℝ, k ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = α * Real.exp (k * f x) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = β * Real.exp (-k * g y) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 =
                c₁ * (α * Real.exp (-k / 2 * h z) + β * Real.exp (k / 2 * h z)) ^ 2)) ∨
           (∃ k α β a₄ c₁ : ℝ, k ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < c₁ ∧
              (∀ x ∈ I₀, deriv f x ^ 2 = α * Real.exp (k * f x) + a₄) ∧
              (∀ y ∈ J₀, deriv g y ^ 2 = β * Real.exp (k * g y) - a₄) ∧
              (∀ z ∈ K₀, deriv h z ^ 2 = c₁ * Real.exp (-k * h z)))))) := by
  have hsep' := (isSeparableFunctions_iff f g h I J K).mp hsep
  rcases hsep' with ⟨hI, _, _, hJ, _, _, hK, _, _, hf, hg, hh⟩
  obtain ⟨p₀, hp₀, hh_p₀⟩ := exists_deriv_h_ne_zero_of_open hsep hreg hΩ hΩne hgraph hPDE
  have hh_cont : ContinuousOn (deriv h) K :=
    (hh.deriv_of_isOpen hK (m := 1) (by simp)).continuousOn
  obtain ⟨K₁, hK₁, hK₁c, hφp₀_K₁, hK₁K, hh'⟩ :=
    exists_open_interval_nhds_of_ne hK hh_cont (hgraph p₀ hp₀).2.2.1 hh_p₀
  have hφ_cont : ContinuousOn φ Ω := ((satisfiesDirichletPDE_iff Λ Ω φ).mp hPDE).1.continuousOn
  obtain ⟨I₁, J₁, hI₁, hI₁c, hp₀_I₁, hJ₁, hJ₁c, hp₀_J₁, hrect₁, hφ_K₁⟩ :=
    exists_rect_around_pt_preimage hΩ hφ_cont hK₁ hp₀ hφp₀_K₁
  have hI₁ne : I₁.Nonempty := ⟨p₀ 0, hp₀_I₁⟩
  have hJ₁ne : J₁.Nonempty := ⟨p₀ 1, hp₀_J₁⟩
  have hK₁ne : K₁.Nonempty := ⟨φ p₀, hφp₀_K₁⟩
  have hI₁I : I₁ ⊆ I := fun x hx ↦ by
    have hmem := (mem_rect_iff I₁ J₁ (pt x (p₀ 1))).mpr ⟨by simpa using hx, by simpa using hp₀_J₁⟩
    simpa using (hgraph (pt x (p₀ 1)) (hrect₁ hmem)).1
  have hJ₁J : J₁ ⊆ J := fun y hy ↦ by
    have hmem := (mem_rect_iff I₁ J₁ (pt (p₀ 0) y)).mpr ⟨by simpa using hp₀_I₁, by simpa using hy⟩
    simpa using (hgraph (pt (p₀ 0) y) (hrect₁ hmem)).2.1
  have himpl₁ : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) ∈ K₁ ∧ f x + g y + h (φ (pt x y)) = 0 :=
    fun x hx y hy ↦ by
      have hmem : pt x y ∈ rect I₁ J₁ :=
        (mem_rect_iff I₁ J₁ _).mpr ⟨by simpa using hx, by simpa using hy⟩
      refine ⟨hφ_K₁ _ hmem, ?_⟩
      simpa using (hgraph (pt x y) (hrect₁ hmem)).2.2.2
  have hPDE₁ : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ :=
    satisfiesDirichletPDE_mono hrect₁ hPDE
  by_cases hf0 : ∀ x ∈ I₁, deriv f x = 0
  · obtain ⟨m, a₁, a₂, b₁, b₂, hsol⟩ := bridge_cylindrical_of_deriv_f_eq_zero
      hK₁ hK₁c hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne (hf.mono hI₁I) (hh.mono hK₁K) hh' hPDE₁ himpl₁ hf0
    exact ⟨I₁, J₁, K₁, hI₁, hI₁c, hI₁ne, hI₁I, hJ₁, hJ₁c, hJ₁ne, hJ₁J,
      hK₁, hK₁c, hK₁ne, hK₁K, hrect₁, hφ_K₁, Or.inl ⟨m, a₁, a₂, b₁, b₂, hsol⟩⟩
  · by_cases hg0 : ∀ y ∈ J₁, deriv g y = 0
    · obtain ⟨m, a₁, a₂, b₁, b₂, hsol⟩ := bridge_cylindrical_of_deriv_g_eq_zero
        hK₁ hK₁c hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne (hg.mono hJ₁J) (hh.mono hK₁K) hh' hPDE₁ himpl₁ hg0
      exact ⟨I₁, J₁, K₁, hI₁, hI₁c, hI₁ne, hI₁I, hJ₁, hJ₁c, hJ₁ne, hJ₁J,
        hK₁, hK₁c, hK₁ne, hK₁K, hrect₁, hφ_K₁, Or.inl ⟨m, a₁, a₂, b₁, b₂, hsol⟩⟩
    · push Not at hf0 hg0
      obtain ⟨x₁, hx₁, hfx₁⟩ := hf0
      obtain ⟨y₁, hy₁, hgy₁⟩ := hg0
      have hf_cont : ContinuousOn (deriv f) I₁ :=
        ((hf.mono hI₁I).deriv_of_isOpen hI₁ (m := 1) (by simp)).continuousOn
      have hg_cont : ContinuousOn (deriv g) J₁ :=
        ((hg.mono hJ₁J).deriv_of_isOpen hJ₁ (m := 1) (by simp)).continuousOn
      obtain ⟨I₂, hI₂, hI₂c, hx₁_I₂, hI₂I₁, hf'⟩ :=
        exists_open_interval_nhds_of_ne hI₁ hf_cont hx₁ hfx₁
      obtain ⟨J₂, hJ₂, hJ₂c, hy₁_J₂, hJ₂J₁, hg'⟩ :=
        exists_open_interval_nhds_of_ne hJ₁ hg_cont hy₁ hgy₁
      have hI₂ne : I₂.Nonempty := ⟨x₁, hx₁_I₂⟩
      have hJ₂ne : J₂.Nonempty := ⟨y₁, hy₁_J₂⟩
      have hI₂I : I₂ ⊆ I := hI₂I₁.trans hI₁I
      have hJ₂J : J₂ ⊆ J := hJ₂J₁.trans hJ₁J
      have hrect₂ : rect I₂ J₂ ⊆ rect I₁ J₁ := fun _ hp ↦ by
        have hp' := (mem_rect_iff I₂ J₂ _).mp hp
        exact (mem_rect_iff I₁ J₁ _).mpr ⟨hI₂I₁ hp'.1, hJ₂J₁ hp'.2⟩
      have hrect₂Ω : rect I₂ J₂ ⊆ Ω := hrect₂.trans hrect₁
      have hφ_K₁' : ∀ p ∈ rect I₂ J₂, φ p ∈ K₁ := fun p hp ↦ hφ_K₁ p (hrect₂ hp)
      have himpl₂ : ∀ x ∈ I₂, ∀ y ∈ J₂, φ (pt x y) ∈ K₁ ∧ f x + g y + h (φ (pt x y)) = 0 :=
        fun x hx y hy ↦ himpl₁ x (hI₂I₁ hx) y (hJ₂J₁ hy)
      have hPDE₂ : SatisfiesDirichletPDE Λ (rect I₂ J₂) φ :=
        satisfiesDirichletPDE_mono hrect₂ hPDE₁
      obtain ⟨hU₂, _, _, fInv, _, hfInv_l, hfInv_r, _, hX_cd, hX_d⟩ :=
        exists_reparam_of_deriv_ne_zero hI₂ hI₂c hI₂ne (hf.mono hI₂I) hf'
      obtain ⟨hV₂, _, _, gInv, _, hgInv_l, hgInv_r, _, hY_cd, hY_d⟩ :=
        exists_reparam_of_deriv_ne_zero hJ₂ hJ₂c hJ₂ne (hg.mono hJ₂J) hg'
      obtain ⟨hW₂, _, _, hInv, hhInv_cd, hhInv_l, hhInv_r, hZ_pos, hZ_cd, hZ_d⟩ :=
        exists_reparam_of_deriv_ne_zero hK₁ hK₁c hK₁ne (hh.mono hK₁K) hh'
      let X : ℝ → ℝ := fun u ↦ (deriv f (fInv u)) ^ 2
      let Y : ℝ → ℝ := fun v ↦ (deriv g (gInv v)) ^ 2
      let Z : ℝ → ℝ := fun w ↦ (deriv h (hInv w)) ^ 2
      obtain ⟨σ, hσ, _, heq0⟩ := eq0_of_eq2 hK hI₂ hJ₂ hK₁ hK₁c hI₂I hJ₂J hK₁K
        hf hg hh hh' hPDE₂ himpl₂ ⟨hfInv_l, hfInv_r, hX_d⟩ ⟨hgInv_l, hgInv_r, hY_d⟩
        ⟨hhInv_l, hhInv_r, hZ_d⟩
      have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have himp_x₁y₁ := himpl₂ x₁ hx₁_I₂ y₁ hy₁_J₂
      obtain ⟨U₀, V₀, W₀, hu₂, hU₀_sub, hv₂, hV₀_sub, hw₂, hW₀_sub, hPlane⟩ :=
        exists_open_box_planeSectionZero hU₂ hV₂ hW₂
          (hX_cd.of_le (by simp)) (hY_cd.of_le (by simp)) (hZ_cd.of_le (by simp))
          hZ_pos heq0 (mem_image_of_mem f hx₁_I₂) (mem_image_of_mem g hy₁_J₂)
          (mem_image_of_mem h himp_x₁y₁.1) (by linarith [himp_x₁y₁.2])
      have hU₀ne : U₀.Nonempty := ⟨f x₁, hu₂⟩
      have hV₀ne : V₀.Nonempty := ⟨g y₁, hv₂⟩
      by_cases hvan : (∀ u ∈ U₀, deriv (deriv X) u = 0) ∨ (∀ v ∈ V₀, deriv (deriv Y) v = 0)
      · obtain ⟨I₃, J₃, hI₃, hI₃c, hI₃ne, hI₃sub, hJ₃, hJ₃c, hJ₃ne, hJ₃sub, hstep1⟩ :=
          classification_step1_of_deriv_deriv_zero hI₂ hI₂c hJ₂ hJ₂c hK₁
            (hf.mono hI₂I) (hg.mono hJ₂J) (hh.mono hK₁K) hf' hg' hh' hPDE₂ himpl₂
            hfInv_l hgInv_l ⟨hhInv_cd, hhInv_l, hhInv_r⟩
            hU₀_sub hV₀_sub hW₀_sub hU₀ne hV₀ne hσ hPlane hvan
        have hrect₃ : rect I₃ J₃ ⊆ rect I₂ J₂ := fun _ hp ↦ by
          have hp' := (mem_rect_iff I₃ J₃ _).mp hp
          exact (mem_rect_iff I₂ J₂ _).mpr ⟨hI₃sub hp'.1, hJ₃sub hp'.2⟩
        refine ⟨I₃, J₃, K₁, hI₃, hI₃c, hI₃ne, hI₃sub.trans hI₂I,
          hJ₃, hJ₃c, hJ₃ne, hJ₃sub.trans hJ₂J, hK₁, hK₁c, hK₁ne, hK₁K,
          hrect₃.trans hrect₂Ω, fun p hp ↦ hφ_K₁' p (hrect₃ hp), ?_⟩
        rcases hstep1 with htr | hrot | hcyl | hhom
        · exact Or.inl htr
        · exact Or.inr (Or.inl hrot)
        · exact Or.inr (Or.inr (Or.inl hcyl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hhom)))
      · push Not at hvan
        obtain ⟨⟨u₀, hu₀, hXu₀⟩, ⟨v₀, hv₀, hYv₀⟩⟩ := hvan
        rcases (planeSectionZero_iff U₀ V₀ W₀ X Y Z (σ * Λ)).mp hPlane with
          ⟨hU₀, hU₀c, hV₀, hV₀c, _, _, hX₀_cd, hY₀_cd, _, _, hsum₀, _⟩
        have hX''_cont : ContinuousOn (deriv (deriv X)) U₀ :=
          ((hX₀_cd.deriv_of_isOpen hU₀ (m := 3) (by norm_num)).deriv_of_isOpen hU₀ (m := 2)
            (by norm_num)).continuousOn
        have hY''_cont : ContinuousOn (deriv (deriv Y)) V₀ :=
          ((hY₀_cd.deriv_of_isOpen hV₀ (m := 3) (by norm_num)).deriv_of_isOpen hV₀ (m := 2)
            (by norm_num)).continuousOn
        obtain ⟨U₁, hU₁, hU₁c, hu₀_U₁, hU₁U₀, hX''₁⟩ :=
          exists_open_interval_nhds_of_ne hU₀ hX''_cont hu₀ hXu₀
        obtain ⟨V₁, hV₁, hV₁c, hv₀_V₁, hV₁V₀, hY''₁⟩ :=
          exists_open_interval_nhds_of_ne hV₀ hY''_cont hv₀ hYv₀
        have hU₁ne : U₁.Nonempty := ⟨u₀, hu₀_U₁⟩
        have hV₁ne : V₁.Nonempty := ⟨v₀, hv₀_V₁⟩
        let W₁ : Set ℝ := negSumSet U₁ V₁
        have hW₁ : IsOpen W₁ := isOpen_negSumSet hV₁
        have hW₁c : W₁.OrdConnected := ordConnected_negSumSet hU₁c hV₁c
        have hW₁sub : W₁ ⊆ W₀ := negSumSet_subset fun u hu v hv ↦ hsum₀ u (hU₁U₀ hu) v (hV₁V₀ hv)
        have hPlane₁ : PlaneSectionZero U₁ V₁ W₁ X Y Z (σ * Λ) :=
          hPlane.mono hU₁ hU₁c hV₁ hV₁c hW₁ hW₁c hU₁U₀ hV₁V₀ hW₁sub
            fun u hu v hv ↦ (mem_negSumSet_iff U₁ V₁ _).mpr ⟨u, hu, v, hv, rfl⟩
        obtain ⟨hI₃, hI₃c, hI₃ne, hI₃sub, _⟩ :=
          pullback_interval_of_subset_image hI₂ hI₂c (hf.mono hI₂I) hf' hU₁ hU₁c hU₁ne
            (hU₁U₀.trans hU₀_sub)
        obtain ⟨hJ₃, hJ₃c, hJ₃ne, hJ₃sub, _⟩ :=
          pullback_interval_of_subset_image hJ₂ hJ₂c (hg.mono hJ₂J) hg' hV₁ hV₁c hV₁ne
            (hV₁V₀.trans hV₀_sub)
        set I₃ := I₂ ∩ f ⁻¹' U₁
        set J₃ := J₂ ∩ g ⁻¹' V₁
        set K₃ := K₁ ∩ h ⁻¹' W₁
        have hK₃ : IsOpen K₃ := (hh.mono hK₁K).continuousOn.isOpen_inter_preimage hK₁ hW₁
        have hK₃c : K₃.OrdConnected :=
          ordConnected_inter_preimage hK₁ hK₁c (hh.mono hK₁K) hh' hW₁c
        have hrect₃ : rect I₃ J₃ ⊆ rect I₂ J₂ := fun _ hp ↦ by
          have hp' := (mem_rect_iff I₃ J₃ _).mp hp
          exact (mem_rect_iff I₂ J₂ _).mpr ⟨hI₃sub hp'.1, hJ₃sub hp'.2⟩
        have hφ_K₃ : ∀ p ∈ rect I₃ J₃, φ p ∈ K₃ := fun p hp ↦ by
          have hp' := (mem_rect_iff I₃ J₃ p).mp hp
          have hp2 := (mem_rect_iff I₂ J₂ p).mp (hrect₃ hp)
          have him := himpl₂ (p 0) hp2.1 (p 1) hp2.2
          rw [pt_eta] at him
          refine ⟨him.1, ?_⟩
          have hhz : h (φ p) = -f (p 0) - g (p 1) := by linarith [him.2]
          rw [mem_preimage, hhz]
          exact (mem_negSumSet_iff U₁ V₁ _).mpr ⟨f (p 0), hp'.1.2, g (p 1), hp'.2.2, rfl⟩
        have hK₃ne : K₃.Nonempty := by
          obtain ⟨x₃, hx₃⟩ := hI₃ne
          obtain ⟨y₃, hy₃⟩ := hJ₃ne
          exact ⟨φ (pt x₃ y₃), hφ_K₃ (pt x₃ y₃)
            ((mem_rect_iff I₃ J₃ _).mpr ⟨by simpa using hx₃, by simpa using hy₃⟩)⟩
        have hXf : ∀ x ∈ I₃, X (f x) = deriv f x ^ 2 := fun x hx ↦ by
          dsimp [X]; rw [hfInv_l x (hI₃sub hx)]
        have hYg : ∀ y ∈ J₃, Y (g y) = deriv g y ^ 2 := fun y hy ↦ by
          dsimp [Y]; rw [hgInv_l y (hJ₃sub hy)]
        have hZh : ∀ z ∈ K₃, Z (h z) = deriv h z ^ 2 := fun z hz ↦ by
          dsimp [Z]; rw [hhInv_l z hz.1]
        obtain ⟨m, hX4, hY4⟩ := eq_mm_of_planeSectionZero hPlane₁ hU₁ne hV₁ne hX''₁ hY''₁
        refine ⟨I₃, J₃, K₃, hI₃, hI₃c, hI₃ne, hI₃sub.trans hI₂I,
          hJ₃, hJ₃c, hJ₃ne, hJ₃sub.trans hJ₂J, hK₃, hK₃c, hK₃ne, inter_subset_left.trans hK₁K,
          hrect₃.trans hrect₂Ω, hφ_K₃, Or.inr <| Or.inr <| Or.inr <| Or.inr ?_⟩
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · let k : ℝ := √(-m)
          have hk : k ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hm_neg)).ne'
          have hksq : -(k ^ 2) = m := by
            dsimp [k]; rw [Real.sq_sqrt (neg_pos.mpr hm_neg).le]; ring
          obtain ⟨hΛ', r, d₁, d₂, a₄, c₁, hr, hc₁, hX_eq, hY_eq, hZ_eq⟩ :=
            classification_step2_m_lt_zero hPlane₁ hU₁ne hV₁ne hX''₁ hY''₁ hk
              (fun u hu ↦ by rw [hX4 u hu, hksq]) (fun v hv ↦ by rw [hY4 v hv, hksq])
          refine ⟨(mul_eq_zero.mp hΛ').resolve_left hσne,
            Or.inl ⟨r, k, d₁, d₂, a₄, c₁, hr, hk, hc₁, ?_, ?_, ?_⟩⟩
          · exact fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2]
          · exact fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2]
          · exact fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]
        · obtain ⟨hΛ', a₂, a₃, a₄, b₃, b₄, c₁, ha₂, hc₁, hrel, hX_eq, hY_eq, hZ_eq⟩ :=
            classification_step2_m_eq_zero hPlane₁ hU₁ne hV₁ne hX''₁ hY''₁
              (fun u hu ↦ by rw [hX4 u hu, zero_mul]) (fun v hv ↦ by rw [hY4 v hv, zero_mul])
          refine ⟨(mul_eq_zero.mp hΛ').resolve_left hσne,
            Or.inr <| Or.inl ⟨a₂, a₃, a₄, b₃, b₄, c₁, ha₂, hc₁, hrel, ?_, ?_, ?_⟩⟩
          · exact fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2]
          · exact fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2]
          · exact fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]
        · let k : ℝ := √m
          have hk : k ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          have hksq : k ^ 2 = m := Real.sq_sqrt hm_pos.le
          obtain ⟨hΛ', hhyp⟩ := classification_step2_m_gt_zero hPlane₁ hU₁ne hV₁ne hX''₁ hY''₁ hk
            (fun u hu ↦ by rw [hX4 u hu, hksq]) (fun v hv ↦ by rw [hY4 v hv, hksq])
          refine ⟨(mul_eq_zero.mp hΛ').resolve_left hσne, Or.inr <| Or.inr ?_⟩
          rcases hhyp with ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX_eq, hY_eq, hZ_eq⟩ |
            ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX_eq, hY_eq, hZ_eq⟩ |
            ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX_eq, hY_eq, hZ_eq⟩ |
            ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX_eq, hY_eq, hZ_eq⟩ |
            ⟨k', α, β, a₄, c₁, hk', hα, hβ, hc₁, hX_eq, hY_eq, hZ_eq⟩ |
            ⟨k', α, β, a₄, c₁, hk', hα, hβ, hc₁, hX_eq, hY_eq, hZ_eq⟩
          · exact Or.inl ⟨r, k, d₁, d₂, a₄, c₁, hr, hk, hc₁,
              fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2],
              fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2],
              fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]⟩
          · exact Or.inr <| Or.inl ⟨r, k, d₁, d₂, a₄, c₁, hr, hk, hc₁,
              fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2],
              fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2],
              fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]⟩
          · exact Or.inr <| Or.inr <| Or.inl ⟨r, k, d₁, d₂, a₄, c₁, hr, hk, hc₁,
              fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2],
              fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2],
              fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨r, k, d₁, d₂, a₄, c₁, hr, hk, hc₁,
              fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2],
              fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2],
              fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨k', α, β, a₄, c₁, hk', hα, hβ,
              hc₁, fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2],
              fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2],
              fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨k', α, β, a₄, c₁, hk', hα, hβ,
              hc₁, fun x hx ↦ by rw [← hXf x hx, hX_eq (f x) hx.2],
              fun y hy ↦ by rw [← hYg y hy, hY_eq (g y) hy.2],
              fun z hz ↦ by rw [← hZh z hz, hZ_eq (h z) hz.2]⟩

/-- **Geometric bridge for the `m > 0` exponential-same branch**: when `φ` is harmonic on
`rect I₀ J₀` (`Λ = 0`) and `(f, g, h)` has nonvanishing derivatives and satisfies the
exponential-same branch `(deriv h z)^2 = c₁ exp(-k h z)` (`k ≠ 0, c₁ > 0`), `φ` is a vertically
shifted homothetical surface `z₀ + p(x) q(y)` whose factors `(p, q)` satisfy the
`prop1_homothetical_zero` classification (either both affine linear, or trig × hyperbolic). -/
theorem bridge_exp_same_branch_to_shifted_homothetical
    {I₀ J₀ K₀ : Set ℝ} {f g h : ℝ → ℝ}
    (hsep : IsSeparableFunctions f g h I₀ J₀ K₀)
    (hf' : ∀ x ∈ I₀, deriv f x ≠ 0) (hg' : ∀ y ∈ J₀, deriv g y ≠ 0)
    (hh' : ∀ z ∈ K₀, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hPDE : SatisfiesDirichletPDE 0 (rect I₀ J₀) φ)
    (hgraph : ∀ p ∈ rect I₀ J₀, φ p ∈ K₀ ∧ f (p 0) + g (p 1) + h (φ p) = 0)
    {k c₁ : ℝ} (hk : k ≠ 0) (hc₁ : 0 < c₁)
    (hZexp : ∀ z ∈ K₀, deriv h z ^ 2 = c₁ * Real.exp (-k * h z)) :
    ∃ z₀ : ℝ, ∃ p q : ℝ → ℝ,
      ContDiffOn ℝ ∞ p I₀ ∧ ContDiffOn ℝ ∞ q J₀ ∧
      (∀ x ∈ I₀, p x ≠ 0) ∧ (∀ y ∈ J₀, q y ≠ 0) ∧
      (∀ r ∈ rect I₀ J₀, φ r = z₀ + p (r 0) * q (r 1)) ∧
      (((∃ a₁ a₂ : ℝ, ∀ x ∈ I₀, p x = a₁ * x + a₂) ∧
        (∃ b₁ b₂ : ℝ, ∀ y ∈ J₀, q y = b₁ * y + b₂)) ∨
       (∃ μ ≠ (0 : ℝ), ∃ a₁ a₂ b₁ b₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
         (((∀ x ∈ I₀, p x = a₁ * Real.cos (μ * x) + a₂ * Real.sin (μ * x)) ∧
           (∀ y ∈ J₀, q y = b₁ * Real.cosh (μ * y) + b₂ * Real.sinh (μ * y))) ∨
          ((∀ x ∈ I₀, p x = b₁ * Real.cosh (μ * x) + b₂ * Real.sinh (μ * x)) ∧
           (∀ y ∈ J₀, q y = a₁ * Real.cos (μ * y) + a₂ * Real.sin (μ * y)))))) := by
  rcases (isSeparableFunctions_iff f g h I₀ J₀ K₀).mp hsep with
    ⟨hI₀, hI₀c, hI₀ne, hJ₀, hJ₀c, hJ₀ne, hK₀, hK₀c, hK₀ne, hf, hg, hh⟩
  obtain ⟨_, _, _, hInv, hhInv_cd, hhInv_l, hhInv_r, _, _, _⟩ :=
    exists_reparam_of_deriv_ne_zero hK₀ hK₀c hK₀ne hh hh'
  have himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0 :=
    fun x hx y hy ↦ by
      have hp := hgraph (pt x y)
        ((mem_rect_iff I₀ J₀ _).mpr ⟨by simpa using hx, by simpa using hy⟩)
      simpa using hp
  have hWsub : negSumSet (f '' I₀) (g '' J₀) ⊆ h '' K₀ := by
    intro w hw
    rw [mem_negSumSet_iff] at hw
    rcases hw with ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
    have hxy := himpl x hx y hy
    exact ⟨φ (pt x y), hxy.1, by linarith [hxy.2]⟩
  have hZexp' : ∀ w ∈ negSumSet (f '' I₀) (g '' J₀),
      (deriv h (hInv w)) ^ 2 = c₁ * Real.exp (-k * w) := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hWsub hw
    rw [hhInv_l z hz, hZexp z hz]
  obtain ⟨z₀, p, q, hp_cd, hq_cd, hp_ne, hq_ne, hPDE_prod, hφ_eq⟩ :=
    bridge_shifted_homothetical_of_exp_Z hI₀ hI₀c hI₀ne hJ₀ hJ₀c hJ₀ne hK₀ hf hg hh hf' hg'
      hPDE himpl ⟨hhInv_cd, hhInv_l, hhInv_r⟩ hWsub hk hc₁ hZexp'
  obtain ⟨x₀, hx₀⟩ := hI₀ne
  obtain ⟨y₀, hy₀⟩ := hJ₀ne
  have hclass := (prop1_homothetical_zero hI₀ hI₀c hJ₀ hJ₀c (hp_cd.of_le (by simp))
    (hq_cd.of_le (by simp)) ⟨x₀, hx₀, hp_ne x₀ hx₀⟩ ⟨y₀, hy₀, hq_ne y₀ hy₀⟩).mp hPDE_prod
  exact ⟨z₀, p, q, hp_cd, hq_cd, hp_ne, hq_ne, hφ_eq, hclass⟩

/-- **Repaired Corollary 1.5 (Local `Λ ≠ 0` classification)**:
when `Λ ≠ 0`, any regular separable graph `z = φ(x, y)` satisfying `Δ φ = Λ / 2` on a nonempty
open domain `Ω` agrees on a nonempty open sub-rectangle `rect I₀ J₀ ⊆ Ω` with either a translation
surface `\eqref{sol2}`, a rotational surface `\eqref{sol4}`, or an oblique parabolic cylinder. -/
theorem corollary_1_5_repaired
    {Λ : ℝ} (hΛ : Λ ≠ 0) {I J K : Set ℝ} {f g h : ℝ → ℝ}
    (hsep : IsSeparableFunctions f g h I J K)
    (hreg : IsRegularSeparable f g h I J K)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0)
    (hPDE : SatisfiesDirichletPDE Λ Ω φ) :
    ∃ I₀ J₀ : Set ℝ,
      IsOpen I₀ ∧ I₀.OrdConnected ∧ I₀.Nonempty ∧ I₀ ⊆ I ∧
      IsOpen J₀ ∧ J₀.OrdConnected ∧ J₀.Nonempty ∧ J₀ ⊆ J ∧
      rect I₀ J₀ ⊆ Ω ∧
      ((∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₀ J₀,
          φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) +
            (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∨
       (∃ x₀ y₀ c₁ c₂ : ℝ, (∀ x ∈ I₀, x ≠ x₀) ∧ (∀ y ∈ J₀, y ≠ y₀) ∧
          ∀ p ∈ rect I₀ J₀,
            φ p = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
              (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂) ∨
       (∃ a b α β : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
          ∀ p ∈ rect I₀ J₀,
            φ p = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 +
              α * (a * p 0 + b * p 1) + β)) := by
  obtain ⟨I₀, J₀, _, hI₀, hI₀c, hI₀ne, hI₀I, hJ₀, hJ₀c, hJ₀ne, hJ₀J, _, _, _, _, hrect, _,
      hcases⟩ :=
    theorem_1_4_repaired hsep hreg hΩ hΩne hgraph hPDE
  refine ⟨I₀, J₀, hI₀, hI₀c, hI₀ne, hI₀I, hJ₀, hJ₀c, hJ₀ne, hJ₀J, hrect, ?_⟩
  rcases hcases with htr | hrot | ⟨_, hcyl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · exact Or.inl htr
  · exact Or.inr (Or.inl hrot)
  · exact Or.inr (Or.inr hcyl)
  · exact absurd h0 hΛ
  · exact absurd h0 hΛ

/-- **Repaired Corollary 1.5 (Global classification on open convex domains)**:
when `Λ ≠ 0` and `Ω` is any nonempty open convex subset of `ℝ²`, any regular separable graph
`φ : Ω → ℝ` satisfying `Δ φ = Λ / 2` coincides globally on ALL of `Ω` with a translation surface
`\eqref{sol2}`, a rotational surface `\eqref{sol4}` (whose axis `(x₀, y₀)` lies outside `Ω`
whenever `c₁ ≠ 0`), or an oblique parabolic cylinder. -/
theorem corollary_1_5_repaired_of_convex
    {Λ : ℝ} (hΛ : Λ ≠ 0) {I J K : Set ℝ} {f g h : ℝ → ℝ}
    (hsep : IsSeparableFunctions f g h I J K)
    (hreg : IsRegularSeparable f g h I J K)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0)
    (hPDE : SatisfiesDirichletPDE Λ Ω φ) :
    (∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ Ω,
        φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) +
          (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∨
    (∃ x₀ y₀ c₁ c₂ : ℝ, (c₁ ≠ 0 → pt x₀ y₀ ∉ Ω) ∧
        ∀ p ∈ Ω,
          φ p = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
            (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂) ∨
    (∃ a b α β : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
        ∀ p ∈ Ω,
          φ p = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 +
            α * (a * p 0 + b * p 1) + β) := by
  obtain ⟨I₀, J₀, hI₀, _, ⟨x₁, hx₁⟩, _, hJ₀, _, ⟨y₁, hy₁⟩, _, hrect, hcases⟩ :=
    corollary_1_5_repaired hΛ hsep hreg hΩ hΩne hgraph hPDE
  let p₁ : EuclideanSpace ℝ (Fin 2) := pt x₁ y₁
  have hp₁_rect : p₁ ∈ rect I₀ J₀ :=
    (mem_rect_iff I₀ J₀ p₁).mpr ⟨by simp [p₁, hx₁], by simp [p₁, hy₁]⟩
  have hp₁_Ω : p₁ ∈ Ω := hrect hp₁_rect
  rcases hcases with ⟨m, a₁, a₂, b₁, b₂, htr⟩ |
      ⟨x₀, y₀, c₁, c₂, hx₀_ne, _, hrot⟩ |
      ⟨a, b, α, β, ha, hb, hcyl⟩
  · let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)
    have hψ_PDE : SatisfiesDirichletPDE Λ Ω ψ :=
      satisfiesDirichletPDE_mono (subset_univ Ω) (rem1_entire_sol2 Λ m a₁ a₂ b₁ b₂).2
    have hu_an : AnalyticOnNhd ℝ (φ - ψ) Ω :=
      (harmonicOnNhd_sub_of_satisfiesDirichletPDE hΩ hPDE hψ_PDE).analyticOnNhd
    have hev : (φ - ψ) =ᶠ[𝓝 p₁] 0 := by
      filter_upwards [(isOpen_rect hI₀ hJ₀).mem_nhds hp₁_rect] with p hp
      simp [ψ, htr p hp]
    have hglob := hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΩconv.isPreconnected hp₁_Ω hev
    refine Or.inl ⟨m, a₁, a₂, b₁, b₂, fun p hp ↦ ?_⟩
    have h0 := hglob hp
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
    exact h0
  · let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
        (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {pt x₀ y₀}
    let Ω' : Set (EuclideanSpace ℝ (Fin 2)) := Ω \ S
    have hS_disc : IsDiscrete S :=
      isDiscrete_iff_forall_mem_exists_isOpen.mpr fun q hq ↦ by
        dsimp only [S] at hq
        rw [mem_singleton_iff] at hq
        refine ⟨Set.univ, isOpen_univ, ?_⟩
        ext r
        simp [S, hq]
    have hΩ' : IsOpen Ω' := hΩ.sdiff isClosed_singleton
    have hΩ'pre : IsPreconnected Ω' :=
      isPreconnected_open_convex_diff hΩ hΩconv isClosed_singleton hS_disc
    have hdom : rotDomain x₀ y₀ (Set.Ioi 0) = Sᶜ := by
      ext p
      simp only [mem_rotDomain_iff, mem_Ioi, mem_compl_iff, S, mem_singleton_iff]
      refine ⟨fun hpos hp ↦ by rw [hp, pt_zero, pt_one] at hpos; norm_num at hpos, fun hne ↦ ?_⟩
      by_contra hle
      have hp0 : p 0 = x₀ := by nlinarith [sq_nonneg (p 0 - x₀), sq_nonneg (p 1 - y₀)]
      have hp1 : p 1 = y₀ := by nlinarith [sq_nonneg (p 0 - x₀), sq_nonneg (p 1 - y₀)]
      exact hne (by ext i; fin_cases i <;> simp [hp0, hp1])
    have hψ_compl : SatisfiesDirichletPDE Λ Sᶜ ψ := by
      rw [← hdom]
      exact satisfiesDirichletPDE_rotational_of_eq isOpen_Ioi subset_rfl fun _ _ ↦ rfl
    have hφ_Ω' : SatisfiesDirichletPDE Λ Ω' φ :=
      satisfiesDirichletPDE_mono sdiff_subset hPDE
    have hψ_Ω' : SatisfiesDirichletPDE Λ Ω' ψ :=
      satisfiesDirichletPDE_mono (show Ω' ⊆ Sᶜ from fun _ hp ↦ hp.2) hψ_compl
    have hu_an : AnalyticOnNhd ℝ (φ - ψ) Ω' :=
      (harmonicOnNhd_sub_of_satisfiesDirichletPDE hΩ' hφ_Ω' hψ_Ω').analyticOnNhd
    have hp₁_ne : p₁ ∉ S := fun hmem ↦ by
      dsimp only [S] at hmem
      rw [mem_singleton_iff] at hmem
      have hx_eq : x₁ = x₀ := by
        simpa [p₁] using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hmem
      exact hx₀_ne x₁ hx₁ hx_eq
    have hev : (φ - ψ) =ᶠ[𝓝 p₁] 0 := by
      filter_upwards [(isOpen_rect hI₀ hJ₀).mem_nhds hp₁_rect] with p hp
      simp [ψ, hrot p hp]
    have hglob_diff := hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΩ'pre ⟨hp₁_Ω, hp₁_ne⟩ hev
    have hEq_ne : ∀ p ∈ Ω, p ≠ pt x₀ y₀ → φ p = ψ p := fun p hp hne ↦ by
      have h0 := hglob_diff ⟨hp, hne⟩
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
      exact h0
    refine Or.inr (Or.inl ⟨x₀, y₀, c₁, c₂, ?_⟩)
    by_cases hmem : pt x₀ y₀ ∈ Ω
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ (pt x₀ y₀) hmem
      let R : Set ℝ := Set.Iio (δ ^ 2)
      have hR_open : IsOpen R := isOpen_Iio
      have hR0 : (0 : ℝ) ∈ R := mem_Iio.mpr (sq_pos_of_pos hδ)
      have hrot_sub : rotDomain x₀ y₀ R ⊆ Ω := fun p hp ↦ hball (by
        rw [mem_rotDomain_iff, mem_Iio] at hp
        rw [Metric.mem_ball, dist_eq_norm, ← pt_eta p]
        have hsq : ‖pt (p 0) (p 1) - pt x₀ y₀‖ ^ 2 < δ ^ 2 := by
          rw [norm_pt_sub_pt_sq]; exact hp
        have hlt : √(‖pt (p 0) (p 1) - pt x₀ y₀‖ ^ 2) < √(δ ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hδ.le] at hlt)
      let ρ : ℝ → ℝ := fun r ↦
        if r ≤ 0 then φ (pt x₀ y₀) else c₁ * Real.log r + (Λ / 8) * r + c₂
      have hρ_eq : Set.EqOn (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) φ (rotDomain x₀ y₀ R) :=
        fun p hp ↦ by
          dsimp only [ρ]
          by_cases h0 : p = pt x₀ y₀
          · subst h0; simp
          · have hr : 0 < (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 := by
              by_contra hle
              have hp0 : p 0 = x₀ := by nlinarith [sq_nonneg (p 0 - x₀), sq_nonneg (p 1 - y₀)]
              have hp1 : p 1 = y₀ := by nlinarith [sq_nonneg (p 0 - x₀), sq_nonneg (p 1 - y₀)]
              exact h0 (by ext i; fin_cases i <;> simp [hp0, hp1])
            split_ifs with hle
            · exact absurd hr (not_lt.mpr hle)
            · exact (hEq_ne p (hrot_sub hp) h0).symm
      have hφ_cd : ContDiffOn ℝ 2 φ (rotDomain x₀ y₀ R) :=
        ((satisfiesDirichletPDE_iff Λ Ω φ).mp hPDE).1.mono hrot_sub
      have hc₁ : c₁ = 0 := prop1_rotational_origin_smooth hR_open hR0 (hφ_cd.congr hρ_eq)
        fun r _ hr ↦ by
          dsimp [ρ]
          split_ifs with hle
          · exact absurd hr (not_lt.mpr hle)
          · rfl
      have hφ_pt : φ (pt x₀ y₀) = c₂ := by
        have hcont_line : ContinuousAt (fun t : ℝ ↦ φ (pt (x₀ + t) y₀)) 0 := by
          have hline : Continuous (fun t : ℝ ↦ pt (x₀ + t) y₀) := by
            rw [show (fun t : ℝ ↦ pt (x₀ + t) y₀) =
                fun t ↦ pt x₀ y₀ + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
              ext t i; fin_cases i <;> simp]
            exact continuous_const.add (continuous_id.smul continuous_const)
          have hφ_at : ContinuousAt φ (pt (x₀ + 0) y₀) := by
            rw [add_zero]
            exact ((satisfiesDirichletPDE_iff Λ Ω φ).mp hPDE).1.continuousOn.continuousAt
              (hΩ.mem_nhds hmem)
          exact ContinuousAt.comp (f := fun t : ℝ ↦ pt (x₀ + t) y₀) (x := (0 : ℝ))
            hφ_at hline.continuousAt
        have ht1 : Tendsto (fun t : ℝ ↦ φ (pt (x₀ + t) y₀)) (𝓝[≠] 0) (𝓝 (φ (pt x₀ y₀))) := by
          simpa using hcont_line.tendsto.mono_left nhdsWithin_le_nhds
        have ht_poly : Tendsto (fun t : ℝ ↦ (Λ / 8) * t ^ 2 + c₂) (𝓝[≠] 0) (𝓝 c₂) := by
          have hp : Continuous (fun t : ℝ ↦ (Λ / 8) * t ^ 2 + c₂) :=
            (continuous_const.mul (continuous_id.pow 2)).add continuous_const
          simpa using (hp.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
        have hev_line : (fun t : ℝ ↦ φ (pt (x₀ + t) y₀)) =ᶠ[𝓝[≠] 0]
            fun t : ℝ ↦ (Λ / 8) * t ^ 2 + c₂ := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
            self_mem_nhdsWithin] with t ht htnz
          have hball_pt : pt (x₀ + t) y₀ ∈ Metric.ball (pt x₀ y₀) δ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub :
                pt (x₀ + t) y₀ - pt x₀ y₀ = t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
              ext i; fin_cases i <;> simp
            have hnorm1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 :=
              (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
                rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
            rw [hsub, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
            simpa [Real.dist_eq] using ht
          have hne_pt : pt (x₀ + t) y₀ ≠ pt x₀ y₀ := fun heq ↦ by
            have ht0 : t ≠ 0 := by simpa using htnz
            have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
            simp only [pt_zero] at h0
            exact ht0 (by linarith)
          rw [hEq_ne _ (hball hball_pt) hne_pt]
          simp [ψ, hc₁]
        exact tendsto_nhds_unique ht1 (ht_poly.congr' hev_line.symm)
      refine ⟨fun hne ↦ absurd hc₁ hne, fun p hp ↦ ?_⟩
      by_cases h0 : p = pt x₀ y₀
      · subst h0
        dsimp only [ψ]
        simp [hc₁, hφ_pt]
      · exact hEq_ne p hp h0
    · exact ⟨fun _ ↦ hmem, fun p hp ↦ hEq_ne p hp (fun h0 ↦ hmem (h0 ▸ hp))⟩
  · have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hψ_univ := (satisfiesDirichletPDE_oblique_cylinder Λ a b α β).resolve_right hab
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 + α * (a * p 0 + b * p 1) + β
    have hψ_PDE : SatisfiesDirichletPDE Λ Ω ψ :=
      satisfiesDirichletPDE_mono (subset_univ Ω) hψ_univ
    have hu_an : AnalyticOnNhd ℝ (φ - ψ) Ω :=
      (harmonicOnNhd_sub_of_satisfiesDirichletPDE hΩ hPDE hψ_PDE).analyticOnNhd
    have hev : (φ - ψ) =ᶠ[𝓝 p₁] 0 := by
      filter_upwards [(isOpen_rect hI₀ hJ₀).mem_nhds hp₁_rect] with p hp
      simp [ψ, hcyl p hp]
    have hglob := hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΩconv.isPreconnected hp₁_Ω hev
    refine Or.inr (Or.inr ⟨a, b, α, β, ha, hb, fun p hp ↦ ?_⟩)
    have h0 := hglob hp
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
    exact h0

end MainTheorems

end Papers.arxiv_2605_13033
