module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2606_01358.InhomogeneousDispersiveLWP

/-!
# Local Well-Posedness of the Kinetic FPUT Equation in Weighted $L^\infty$ Spaces

Formalizes the local well-posedness theory for the spatially homogeneous and inhomogeneous kinetic
FPUT equations from Sections 8.1 and 8.2 of Pierre Germain, Joonhyun La, and Angeliki Menegaki,
*A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean
axioms: the homogeneous Cauchy problem in $\mathcal{C}([0, T], \omega^\alpha L^\infty(\mathbb{T}))$
(`IsHomogeneousFputSolutionOn`), Theorem 5 (`homogeneous_fput_local_well_posedness`) for
$\alpha > -5/4$ with lifespan $T \asymp \|\omega^{-\alpha} \Omega\|_{L^\infty}^{-2}$ and Grönwall
uniqueness, unconditional $\varepsilon^{-2}$-lifespan inhomogeneous local well-posedness
(`inhomogeneous_fput_local_well_posedness`), and unconditional $\varepsilon^{-4}$-lifespan
dispersive inhomogeneous local well-posedness (Theorem 9, `xiang_inhomogeneous_lwp_survey` and
`exists_xiang_inhomogeneous_lwp_witness`, proved unconditionally under standard Lean axioms via
`exists_inhomogeneousFputSolutionOn_quartic_lifespan`).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev Torus := AddCircle (2 * Real.pi)

/-! ### 1. Banach-Space Collision Operator and Homogeneous Kinetic FPUT Solutions -/

section HomogeneousCauchyProblem

/-- Almost-everywhere congruence of `PhononBoltzmann.fputCollisionOp`. -/
theorem fputCollisionOp_congr_ae {f₁ f₂ : AddCircle (2 * Real.pi) → ℝ}
    (hf : f₁ =ᵐ[brillouinMeasure] f₂) :
    fputCollisionOp f₁ =ᵐ[brillouinMeasure] fputCollisionOp f₂ := by
  rw [← fputCollisionTrilinear_diag, ← fputCollisionTrilinear_diag]
  exact fputCollisionTrilinear_congr_ae hf hf hf

/-- Equality of `weightedLpLift` on $\omega^\alpha L^\infty(\mathbb{T})$ iff a.e. equality. -/
theorem weightedLpLift_eq_iff_ae_eq {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) :
    weightedLpLift α f = weightedLpLift α g ↔ f =ᵐ[brillouinMeasure] g :=
  ⟨fun h ↦ (fromWeightedLp_weightedLpLift hf).symm.trans (h ▸ fromWeightedLp_weightedLpLift hg),
    weightedLpLift_congr_ae hf⟩

/-- `weightedLinftyNorm α f = 0` for $f \in \omega^\alpha L^\infty(\mathbb{T})$ iff $f = 0$ a.e. -/
theorem weightedLinftyNorm_eq_zero_iff {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) :
    weightedLinftyNorm α f = 0 ↔ f =ᵐ[brillouinMeasure] 0 := by
  rw [← norm_weightedLpLift hf, norm_eq_zero, ← weightedLpLift_zero α,
    weightedLpLift_eq_iff_ae_eq hf (memWeightedLinfty_zero α)]

/-- Positivity of `weightedLinftyNorm α f` iff $f$ is not a.e. zero. -/
theorem weightedLinftyNorm_pos_iff {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) :
    0 < weightedLinftyNorm α f ↔ ¬(f =ᵐ[brillouinMeasure] 0) := by
  rw [← weightedLinftyNorm_eq_zero_iff hf]
  exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ lt_of_le_of_ne (weightedLinftyNorm_nonneg α f) (Ne.symm h)⟩

/-- Kinetic FPUT collision operator transported to `Lp ℝ ⊤ brillouinMeasure`. -/
def fputCollisionOpLp (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) : Lp ℝ ⊤ brillouinMeasure :=
  weightedLpLift α (fputCollisionOp (fromWeightedLp α u))

theorem fputCollisionOpLp_def (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) :
    fputCollisionOpLp α u = weightedLpLift α (fputCollisionOp (fromWeightedLp α u)) := by rfl

@[simp, grind =] theorem fputCollisionOpLp_zero (α : ℝ) : fputCollisionOpLp α 0 = 0 := by
  have hz : fromWeightedLp α 0 =ᵐ[brillouinMeasure] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ ⊤ brillouinMeasure] with ξ hξ
    rw [fromWeightedLp_def, hξ, Pi.zero_apply, mul_zero]
  have hc : fputCollisionOp (fromWeightedLp α 0) =ᵐ[brillouinMeasure] 0 :=
    (fputCollisionOp_congr_ae hz).trans (by simp [fputCollisionOp_zero])
  rw [fputCollisionOpLp_def,
    weightedLpLift_congr_ae ((memWeightedLinfty_zero α).congr_ae hc.symm) hc, weightedLpLift_zero]

/-- Compatibility of `fputCollisionOpLp` with `weightedLpLift` for $\alpha > -5/4$. -/
theorem fputCollisionOpLp_weightedLpLift {α : ℝ} (hα : -(5 / 4 : ℝ) < α)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : MemWeightedLinfty α f) :
    fputCollisionOpLp α (weightedLpLift α f) = weightedLpLift α (fputCollisionOp f) := by
  obtain ⟨_, _, hB⟩ := fputCollisionOp_bounded_weightedLinfty hα
  have hae := fputCollisionOp_congr_ae (fromWeightedLp_weightedLpLift hf)
  exact weightedLpLift_congr_ae ((hB f hf).1.congr_ae hae.symm) hae

private lemma fromWeightedLp_sub_ae (α : ℝ) (u v : Lp ℝ ⊤ brillouinMeasure) :
    fromWeightedLp α u - fromWeightedLp α v =ᵐ[brillouinMeasure] fromWeightedLp α (u - v) := by
  filter_upwards [Lp.coeFn_sub u v] with ξ hξ
  simp only [Pi.sub_apply, fromWeightedLp_def, hξ, mul_sub]

/-- Cubic norm and local Lipschitz estimates for `fputCollisionOpLp α` when $\alpha > -5/4$. -/
theorem exists_fputCollisionOpLp_bounds {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ (∀ u : Lp ℝ ⊤ brillouinMeasure, ‖fputCollisionOpLp α u‖ ≤ C * ‖u‖ ^ 3) ∧
      ∀ u v : Lp ℝ ⊤ brillouinMeasure, ‖fputCollisionOpLp α u - fputCollisionOpLp α v‖ ≤
        C * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  obtain ⟨C₁, hC₁_pos, hB⟩ := fputCollisionOp_bounded_weightedLinfty hα
  obtain ⟨C₂, _, hL⟩ := fputCollisionOp_lipschitz_weightedLinfty hα
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun u ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨hmem, hle⟩ := hB (fromWeightedLp α u) (memWeightedLinfty_fromWeightedLp α u)
    rw [fputCollisionOpLp_def, norm_weightedLpLift hmem]
    rw [weightedLinftyNorm_fromWeightedLp] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · have hu := memWeightedLinfty_fromWeightedLp α u; have hv := memWeightedLinfty_fromWeightedLp α v
    have hcu := (hB (fromWeightedLp α u) hu).1; have hcv := (hB (fromWeightedLp α v) hv).1
    have hle := hL (fromWeightedLp α u) (fromWeightedLp α v) hu hv
    rw [fputCollisionOpLp_def, fputCollisionOpLp_def, ← weightedLpLift_sub hcu hcv,
      norm_weightedLpLift (hcu.sub hcv)]
    rw [weightedLinftyNorm_fromWeightedLp, weightedLinftyNorm_fromWeightedLp,
      weightedLinftyNorm_congr_ae (fromWeightedLp_sub_ae α u v),
      weightedLinftyNorm_fromWeightedLp] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)) (norm_nonneg _))

private lemma lipschitzOnWith_fputCollisionOpLp_closedBall {α C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hL : ∀ u v : Lp ℝ ⊤ brillouinMeasure, ‖fputCollisionOpLp α u - fputCollisionOpLp α v‖ ≤
      C * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖) :
    LipschitzOnWith ⟨3 * C * B ^ 2, by positivity⟩ (fputCollisionOpLp α)
      (Metric.closedBall 0 B) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv; rw [dist_eq_norm, dist_eq_norm]
  change ‖fputCollisionOpLp α u - fputCollisionOpLp α v‖ ≤ (3 * C * B ^ 2) * ‖u - v‖
  have hquad : ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 ≤ 3 * B ^ 2 := by
    linarith [sq_le_sq' (by linarith [norm_nonneg u]) hu,
      sq_le_sq' (by linarith [norm_nonneg v]) hv,
      show ‖u‖ * ‖v‖ ≤ B ^ 2 by simpa [sq] using mul_le_mul hu hv (norm_nonneg v) hB]
  exact (hL u v).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hquad hC).trans_eq (by ring)) (norm_nonneg _))

/-- Global continuity of `fputCollisionOpLp α` on `Lp ℝ ⊤ brillouinMeasure` for $\alpha > -5/4$. -/
theorem continuous_fputCollisionOpLp {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    Continuous (fputCollisionOpLp α) := by
  obtain ⟨C, hC_pos, _, hL⟩ := exists_fputCollisionOpLp_bounds hα
  rw [continuous_iff_continuousAt]; intro u₀
  exact (lipschitzOnWith_fputCollisionOpLp_closedBall hC_pos.le (by positivity : 0 ≤ ‖u₀‖ + 1)
    hL).continuousOn.continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- Solution predicate on $[0, T]$ in $\mathcal{C}([0, T], \omega^\alpha L^\infty(\mathbb{T}))$ for
the homogeneous kinetic FPUT Cauchy problem $\partial_t f = \mathcal{C}(f)$, $f(0) = \Omega$. -/
def IsHomogeneousFputSolutionOn (α : ℝ) (Ω : AddCircle (2 * Real.pi) → ℝ)
    (f : ℝ → AddCircle (2 * Real.pi) → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemWeightedLinfty α (f t)) ∧
    ContinuousOn (fun t ↦ weightedLpLift α (f t)) (Icc 0 T) ∧ (f 0 =ᵐ[brillouinMeasure] Ω) ∧
    (∀ t ∈ Icc 0 T, weightedLpLift α (f t) = weightedLpLift α Ω +
      ∫ s in (0 : ℝ)..t, weightedLpLift α (fputCollisionOp (f s))) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ weightedLpLift α (f s))
      (weightedLpLift α (fputCollisionOp (f t))) (Icc 0 T) t

theorem isHomogeneousFputSolutionOn_def (α : ℝ) (Ω : AddCircle (2 * Real.pi) → ℝ)
    (f : ℝ → AddCircle (2 * Real.pi) → ℝ) (T : ℝ) :
    IsHomogeneousFputSolutionOn α Ω f T = ((∀ t ∈ Icc 0 T, MemWeightedLinfty α (f t)) ∧
      ContinuousOn (fun t ↦ weightedLpLift α (f t)) (Icc 0 T) ∧ (f 0 =ᵐ[brillouinMeasure] Ω) ∧
      (∀ t ∈ Icc 0 T, weightedLpLift α (f t) = weightedLpLift α Ω +
        ∫ s in (0 : ℝ)..t, weightedLpLift α (fputCollisionOp (f s))) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ weightedLpLift α (f s))
        (weightedLpLift α (fputCollisionOp (f t))) (Icc 0 T) t) := by rfl

@[simp, grind =] theorem isHomogeneousFputSolutionOn_iff (α : ℝ) (Ω : AddCircle (2 * Real.pi) → ℝ)
    (f : ℝ → AddCircle (2 * Real.pi) → ℝ) (T : ℝ) :
    IsHomogeneousFputSolutionOn α Ω f T ↔ (∀ t ∈ Icc 0 T, MemWeightedLinfty α (f t)) ∧
      ContinuousOn (fun t ↦ weightedLpLift α (f t)) (Icc 0 T) ∧ (f 0 =ᵐ[brillouinMeasure] Ω) ∧
      (∀ t ∈ Icc 0 T, weightedLpLift α (f t) = weightedLpLift α Ω +
        ∫ s in (0 : ℝ)..t, weightedLpLift α (fputCollisionOp (f s))) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ weightedLpLift α (f s))
        (weightedLpLift α (fputCollisionOp (f t))) (Icc 0 T) t := Iff.rfl

/-- Equivalence between `IsHomogeneousFputSolutionOn` and Duhamel mild solutions
($\alpha > -5/4$). -/
theorem isHomogeneousFputSolutionOn_iff_mild {α : ℝ} (hα : -(5 / 4 : ℝ) < α)
    {Ω : AddCircle (2 * Real.pi) → ℝ} {f : ℝ → AddCircle (2 * Real.pi) → ℝ} {T : ℝ} :
    IsHomogeneousFputSolutionOn α Ω f T ↔ (∀ t ∈ Icc 0 T, MemWeightedLinfty α (f t)) ∧
      ContinuousOn (fun t ↦ weightedLpLift α (f t)) (Icc 0 T) ∧ (f 0 =ᵐ[brillouinMeasure] Ω) ∧
      ∀ t ∈ Icc 0 T, weightedLpLift α (f t) = weightedLpLift α Ω +
        ∫ s in (0 : ℝ)..t, weightedLpLift α (fputCollisionOp (f s)) := by
  refine ⟨fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨hmem, hcont, hf0, hmild⟩ ↦
    ⟨hmem, hcont, hf0, hmild, fun t ht ↦ ?_⟩⟩
  let u : ℝ → Lp ℝ ⊤ brillouinMeasure := fun s ↦ weightedLpLift α (f s)
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have heq : ∀ τ ∈ Icc 0 T,
      u τ = ODE.picard (fun _ ↦ fputCollisionOpLp α) 0 (weightedLpLift α Ω) u τ := fun τ hτ ↦ by
    dsimp only [u]; rw [ODE.picard_apply, hmild τ hτ]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦
      (fputCollisionOpLp_weightedLpLift hα (hmem s (uIcc_subset_Icc ht0 hτ hs))).symm
  have hpic := ODE.hasDerivWithinAt_picard_Icc (f := fun _ ↦ fputCollisionOpLp α) (u := Set.univ)
    ht0 ((continuous_fputCollisionOpLp hα).comp continuous_snd).continuousOn hcont
    (fun _ _ ↦ trivial) (weightedLpLift α Ω) ht
  rw [fputCollisionOpLp_weightedLpLift hα (hmem t ht)] at hpic; exact hpic.congr heq (heq t ht)

/-- Equivalence between `IsHomogeneousFputSolutionOn` and strong Bochner ODE solutions. -/
theorem isHomogeneousFputSolutionOn_iff_hasDerivWithinAt {α : ℝ} (hα : -(5 / 4 : ℝ) < α)
    {Ω : AddCircle (2 * Real.pi) → ℝ} {f : ℝ → AddCircle (2 * Real.pi) → ℝ} {T : ℝ} :
    IsHomogeneousFputSolutionOn α Ω f T ↔ (∀ t ∈ Icc 0 T, MemWeightedLinfty α (f t)) ∧
      (f 0 =ᵐ[brillouinMeasure] Ω) ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s ↦ weightedLpLift α (f s))
          (weightedLpLift α (fputCollisionOp (f t))) (Icc 0 T) t := by
  refine ⟨fun ⟨h1, _, h3, _, h5⟩ ↦ ⟨h1, h3, h5⟩, fun ⟨hmem, hf0, hderiv⟩ ↦ ?_⟩
  refine ⟨hmem, fun t ht ↦ (hderiv t ht).continuousWithinAt, hf0, fun t ht ↦ ?_, hderiv⟩
  let u : ℝ → Lp ℝ ⊤ brillouinMeasure := fun s ↦ weightedLpLift α (f s)
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩; have hsub := uIcc_subset_Icc ht0 ht
  have hpic := ODE.picard_eq_of_hasDerivAt (f := fun _ ↦ fputCollisionOpLp α) (u := Set.univ)
    (t₀ := 0) (t := t) (α := u) ((continuous_fputCollisionOpLp hα).comp continuous_snd).continuousOn
    (fun s hs ↦ by
      have hd := (hderiv s (hsub hs)).mono hsub
      rwa [← fputCollisionOpLp_weightedLpLift hα (hmem s (hsub hs))] at hd) (fun _ _ ↦ trivial)
  rw [ODE.picard_apply] at hpic; dsimp only [u] at hpic
  rw [weightedLpLift_congr_ae (hmem 0 ht0) hf0] at hpic; rw [← hpic]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦
    fputCollisionOpLp_weightedLpLift hα (hmem s (hsub hs))

/-- Restriction of a homogeneous kinetic FPUT solution from $[0, T_2]$ to $[0, T_1]$. -/
theorem IsHomogeneousFputSolutionOn.mono {α : ℝ} {Ω : AddCircle (2 * Real.pi) → ℝ}
    {f : ℝ → AddCircle (2 * Real.pi) → ℝ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hf : IsHomogeneousFputSolutionOn α Ω f T₂) : IsHomogeneousFputSolutionOn α Ω f T₁ := by
  rcases hf with ⟨hmem, hcont, hf0, hmild, hderiv⟩
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  exact ⟨fun t ht ↦ hmem t (hsub ht), hcont.mono hsub, hf0, fun t ht ↦ hmild t (hsub ht),
    fun t ht ↦ (hderiv t (hsub ht)).mono hsub⟩

/-- Global vacuum well-posedness: $f \equiv 0$ solves the homogeneous kinetic FPUT equation. -/
theorem isHomogeneousFputSolutionOn_zero (α T : ℝ) : IsHomogeneousFputSolutionOn α 0 0 T := by
  refine ⟨fun _ _ ↦ memWeightedLinfty_zero α, ?_, EventuallyEq.rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · change ContinuousOn (fun _ : ℝ ↦ weightedLpLift α 0) (Icc 0 T)
    simp only [weightedLpLift_zero]; exact continuousOn_const
  · change weightedLpLift α 0 = weightedLpLift α 0 +
      ∫ s in (0 : ℝ)..t, weightedLpLift α (fputCollisionOp 0); simp [fputCollisionOp_zero]
  · change HasDerivWithinAt (fun _ : ℝ ↦ weightedLpLift α 0)
      (weightedLpLift α (fputCollisionOp 0)) (Icc 0 T) t
    simp only [weightedLpLift_zero, fputCollisionOp_zero]
    exact hasDerivWithinAt_const t (Icc 0 T) 0

/-- Positive Rayleigh–Jeans profiles belong to $\omega^\alpha L^\infty(\mathbb{T})$ for
$\alpha \le 0$. -/
theorem memWeightedLinfty_rayleighJeans {α β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hα : α ≤ 0) :
    MemWeightedLinfty α (rayleighJeans fputDispersion β γ) := by
  have hm_pos : 0 < min γ (β + γ) := lt_min (by simpa [fputDispersion_zero] using hpos 0)
    (by simpa [fputDispersion_pi] using hpos (Real.pi : Torus))
  have hcont : Continuous (rayleighJeans fputDispersion β γ) := by
    rw [funext (rayleighJeans_def fputDispersion β γ)]
    exact ((continuous_const.mul continuous_fputDispersion).add continuous_const).inv₀ fun ξ ↦
      (hpos ξ).ne'
  refine (weightedLinftyNorm_le_of_ae_bound hcont.measurable.aestronglyMeasurable
    (inv_nonneg.2 hm_pos.le) (Eventually.of_forall fun ξ ↦ ?_)).1.mono hα
  rw [rayleighJeans_def, Real.rpow_zero, mul_one, abs_of_pos (inv_pos.2 (hpos ξ))]
  refine inv_anti₀ hm_pos ?_
  have hw0 := fputDispersion_nonneg ξ; have hw1 := fputDispersion_le_one ξ
  calc min γ (β + γ)
      = (1 - fputDispersion ξ) * min γ (β + γ) + fputDispersion ξ * min γ (β + γ) := by ring
    _ ≤ (1 - fputDispersion ξ) * γ + fputDispersion ξ * (β + γ) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hw0)
    _ = β * fputDispersion ξ + γ := by ring

/-- Global stationarity of positive Rayleigh–Jeans equilibria for $\alpha \le 0$. -/
theorem isHomogeneousFputSolutionOn_rayleighJeans {α β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hα : α ≤ 0) (T : ℝ) :
    IsHomogeneousFputSolutionOn α (rayleighJeans fputDispersion β γ)
      (fun _ ↦ rayleighJeans fputDispersion β γ) T := by
  refine ⟨fun _ _ ↦ memWeightedLinfty_rayleighJeans hpos hα, continuousOn_const, EventuallyEq.rfl,
    fun _ _ ↦ by simp [fputCollisionOp_rayleighJeans_eq_zero hpos], fun t _ ↦ ?_⟩
  simp only [fputCollisionOp_rayleighJeans_eq_zero hpos, weightedLpLift_zero]
  exact hasDerivWithinAt_const t (Icc 0 T) (weightedLpLift α (rayleighJeans fputDispersion β γ))

/-- Local Lipschitz continuous dependence on initial data in
$\omega^\alpha L^\infty(\mathbb{T})$. -/
theorem homogeneous_fput_lipschitz_stability {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B T : ℝ) (Ω₁ Ω₂ : AddCircle (2 * Real.pi) → ℝ)
      (f₁ f₂ : ℝ → AddCircle (2 * Real.pi) → ℝ), 0 ≤ B → 0 ≤ T →
      IsHomogeneousFputSolutionOn α Ω₁ f₁ T → IsHomogeneousFputSolutionOn α Ω₂ f₂ T →
      (∀ t ∈ Icc 0 T, weightedLinftyNorm α (f₁ t) ≤ B) →
      (∀ t ∈ Icc 0 T, weightedLinftyNorm α (f₂ t) ≤ B) → ∀ t ∈ Icc 0 T,
        weightedLinftyNorm α (f₁ t - f₂ t) ≤
          weightedLinftyNorm α (f₁ 0 - f₂ 0) * Real.exp (3 * C * B ^ 2 * t) := by
  obtain ⟨C, hC_pos, _, hL⟩ := exists_fputCollisionOpLp_bounds hα
  refine ⟨C, hC_pos, fun B T Ω₁ Ω₂ f₁ f₂ hB hT ⟨hm₁, hc₁, _, _, hd₁⟩ ⟨hm₂, hc₂, _, _, hd₂⟩
    hb₁ hb₂ t ht ↦ ?_⟩
  have hlip := lipschitzOnWith_fputCollisionOpLp_closedBall hC_pos.le hB hL
  have hright : ∀ f : ℝ → Torus → ℝ, (∀ s ∈ Icc 0 T, MemWeightedLinfty α (f s)) →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ weightedLpLift α (f τ))
        (weightedLpLift α (fputCollisionOp (f s))) (Icc 0 T) s) →
      ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ weightedLpLift α (f τ))
        (fputCollisionOpLp α (weightedLpLift α (f s))) (Ici s) s := fun f hm hd s hs ↦ by
    have hnhds : Icc 0 T ∈ 𝓝[Ici s] s := Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs.2)))
      fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hs.1.trans hτ1, le_of_lt hτ2⟩
    rw [fputCollisionOpLp_weightedLpLift hα (hm s ⟨hs.1, hs.2.le⟩)]
    exact (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin hnhds
  have hball : ∀ f : ℝ → Torus → ℝ, (∀ s ∈ Icc 0 T, MemWeightedLinfty α (f s)) →
      (∀ s ∈ Icc 0 T, weightedLinftyNorm α (f s) ≤ B) →
      ∀ s ∈ Ico 0 T, weightedLpLift α (f s) ∈ Metric.closedBall 0 B := fun f hm hb s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_weightedLpLift (hm s ⟨hs.1, hs.2.le⟩)]
    exact hb s ⟨hs.1, hs.2.le⟩
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ fputCollisionOpLp α)
    (s := fun _ ↦ Metric.closedBall 0 B) (K := ⟨3 * C * B ^ 2, by positivity⟩) (a := 0) (b := T)
    (δ := dist (weightedLpLift α (f₁ 0)) (weightedLpLift α (f₂ 0))) (fun _ _ ↦ hlip) hc₁
    (hright f₁ hm₁ hd₁) (hball f₁ hm₁ hb₁) hc₂ (hright f₂ hm₂ hd₂) (hball f₂ hm₂ hb₂) le_rfl t ht
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  rwa [dist_eq_norm, dist_eq_norm, ← weightedLpLift_sub (hm₁ t ht) (hm₂ t ht),
    norm_weightedLpLift ((hm₁ t ht).sub (hm₂ t ht)), ← weightedLpLift_sub (hm₁ 0 ht0) (hm₂ 0 ht0),
    norm_weightedLpLift ((hm₁ 0 ht0).sub (hm₂ 0 ht0)), sub_zero] at hgron

/-- Unconditional uniqueness of homogeneous kinetic FPUT solutions in
$\mathcal{C}([0, T], \omega^\alpha L^\infty(\mathbb{T}))$ for $\alpha > -5/4$. -/
theorem IsHomogeneousFputSolutionOn.unique {α : ℝ} (hα : -(5 / 4 : ℝ) < α)
    {Ω₁ Ω₂ : AddCircle (2 * Real.pi) → ℝ} (hΩ : Ω₁ =ᵐ[brillouinMeasure] Ω₂)
    {f₁ f₂ : ℝ → AddCircle (2 * Real.pi) → ℝ} {T : ℝ}
    (hs₁ : IsHomogeneousFputSolutionOn α Ω₁ f₁ T) (hs₂ : IsHomogeneousFputSolutionOn α Ω₂ f₂ T) :
    ∀ t ∈ Icc 0 T, f₁ t =ᵐ[brillouinMeasure] f₂ t := by
  intro t ht; have hT : 0 ≤ T := ht.1.trans ht.2; have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hs₁.2.1)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hs₂.2.1)
  set B : ℝ := max 0 (max B₁ B₂); obtain ⟨_, _, hstab⟩ := homogeneous_fput_lipschitz_stability hα
  have hle := hstab B T Ω₁ Ω₂ f₁ f₂ (le_max_left _ _) hT hs₁ hs₂
    (fun s hs ↦ by
      rw [← norm_weightedLpLift (hs₁.1 s hs)]
      exact (hB₁ (mem_image_of_mem _ hs)).trans ((le_max_left B₁ B₂).trans (le_max_right _ _)))
    (fun s hs ↦ by
      rw [← norm_weightedLpLift (hs₂.1 s hs)]
      exact (hB₂ (mem_image_of_mem _ hs)).trans
        ((le_max_right B₁ B₂).trans (le_max_right _ _))) t ht
  have hf0_ae : f₁ 0 - f₂ 0 =ᵐ[brillouinMeasure] 0 := by
    filter_upwards [hs₁.2.2.1, hΩ, hs₂.2.2.1] with ξ h1 h12 h2; simp [h1, h12, h2]
  rw [(weightedLinftyNorm_eq_zero_iff ((hs₁.1 0 ht0).sub (hs₂.1 0 ht0))).2 hf0_ae, zero_mul] at hle
  filter_upwards [(weightedLinftyNorm_eq_zero_iff ((hs₁.1 t ht).sub (hs₂.1 t ht))).1
    (le_antisymm hle (weightedLinftyNorm_nonneg α _))] with ξ hξ; exact sub_eq_zero.1 hξ

/-- Local existence on $[0, T]$ for $\Omega \in \omega^\alpha L^\infty(\mathbb{T})$,
$\|\omega^{-\alpha} \Omega\|_{L^\infty} \le R$, and $T \in [0, c_\alpha R^{-2}]$. -/
theorem exists_homogeneousFputSolutionOn_of_norm_le {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : AddCircle (2 * Real.pi) → ℝ) (R T : ℝ),
      MemWeightedLinfty α Ω → 0 < R → weightedLinftyNorm α Ω ≤ R → 0 ≤ T → T ≤ c * R ^ (-2 : ℝ) →
      ∃ f : ℝ → AddCircle (2 * Real.pi) → ℝ, f 0 = Ω ∧ IsHomogeneousFputSolutionOn α Ω f T ∧
        ∀ t ∈ Icc 0 T, weightedLinftyNorm α (f t) ≤ 2 * R := by
  obtain ⟨C, hC_pos, hB, hL⟩ := exists_fputCollisionOpLp_bounds hα
  refine ⟨(8 * C)⁻¹, by positivity, fun Ω R T hΩ hR hΩR hT0 hT ↦ ?_⟩
  set t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT0⟩
  set a : ℝ≥0 := ⟨2 * R, by positivity⟩; set r : ℝ≥0 := ⟨R, hR.le⟩
  set L : ℝ≥0 := ⟨8 * C * R ^ 3, by positivity⟩; set K : ℝ≥0 := ⟨12 * C * R ^ 2, by positivity⟩
  set x : Lp ℝ ⊤ brillouinMeasure := weightedLpLift α Ω
  have hx : x ∈ Metric.closedBall 0 r := by
    rwa [Metric.mem_closedBall, dist_zero_right, norm_weightedLpLift hΩ]
  have hlip : LipschitzOnWith K (fputCollisionOpLp α) (Metric.closedBall 0 a) := by
    rw [show K = ⟨3 * C * (2 * R) ^ 2, by positivity⟩ by ext; dsimp [K]; ring]
    exact lipschitzOnWith_fputCollisionOpLp_closedBall hC_pos.le (by positivity) hL
  have hnorm_le : ∀ u ∈ Metric.closedBall (0 : Lp ℝ ⊤ brillouinMeasure) a,
      ‖fputCollisionOpLp α u‖ ≤ L := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, show (a : ℝ) = 2 * R from rfl] at hu
    change ‖fputCollisionOpLp α u‖ ≤ 8 * C * R ^ 3
    exact (hB u).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu 3)
      hC_pos.le).trans_eq (by ring))
  have hm : (L : ℝ) * max (T - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ (a : ℝ) - (r : ℝ) := by
    have hR_pow : R ^ 3 * R ^ (-2 : ℝ) = R := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; norm_num
    rw [show max (T - (t₀ : ℝ)) ((t₀ : ℝ) - 0) = T by simp [t₀, max_eq_left hT0]]
    change (8 * C * R ^ 3) * T ≤ 2 * R - R
    calc (8 * C * R ^ 3) * T ≤ (8 * C * R ^ 3) * ((8 * C)⁻¹ * R ^ (-2 : ℝ)) := by gcongr
      _ = (8 * C * (8 * C)⁻¹) * (R ^ 3 * R ^ (-2 : ℝ)) := by ring
      _ = 2 * R - R := by rw [mul_inv_cancel₀ (by positivity), one_mul, hR_pow]; ring
  have hpl : IsPicardLindelof (fun _ ↦ fputCollisionOpLp α) t₀ 0 a r L K :=
    IsPicardLindelof.of_time_independent hnorm_le hlip hm
  obtain ⟨γ, hγ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx
  let u : ℝ → Lp ℝ ⊤ brillouinMeasure := γ.compProj
  let f : ℝ → Torus → ℝ := fun t ↦ if t = 0 then Ω else fromWeightedLp α (u t)
  have hu0 : u 0 = x := by
    change γ.compProj 0 = x; rw [ODE.FunSpace.compProj_of_mem ⟨le_rfl, hT0⟩]
    change γ t₀ = x; rw [← hγ, ODE.FunSpace.next_apply₀]
  have hlift_f : ∀ t, weightedLpLift α (f t) = u t := fun t ↦ by
    by_cases ht : t = 0 <;> simp [f, ht, hu0, x]
  have hmem_f : ∀ t, MemWeightedLinfty α (f t) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simpa [f] using hΩ
    · simpa [f, ht] using memWeightedLinfty_fromWeightedLp α (u t)
  refine ⟨f, by simp [f], (isHomogeneousFputSolutionOn_iff_mild hα).2
    ⟨fun t _ ↦ hmem_f t, by simpa only [hlift_f] using γ.continuous_compProj.continuousOn,
      by simp [f], fun t ht ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [hlift_f]
    have hfixed : γ ⟨t, ht⟩ = ODE.picard (fun _ ↦ fputCollisionOpLp α) 0 x u t := by
      simpa [u, t₀] using (ODE.FunSpace.isFixedPt_next_iff hpl hx).1 hγ ⟨t, ht⟩
    change γ.compProj t = _; rw [ODE.FunSpace.compProj_of_mem ht, hfixed, ODE.picard_apply]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← hlift_f s, fputCollisionOpLp_weightedLpLift hα (hmem_f s)]
  · rw [← norm_weightedLpLift (hmem_f t), hlift_f]
    have hball : u t ∈ Metric.closedBall (0 : Lp ℝ ⊤ brillouinMeasure) a :=
      γ.compProj_mem_closedBall hm
    rwa [Metric.mem_closedBall, dist_zero_right] at hball

/-- **Homogeneous kinetic FPUT local well-posedness** in
$\mathcal{C}([0, T], \omega^\alpha L^\infty)$ for $\alpha > -5/4$ with lifespan
$T = c_\alpha \|\omega^{-\alpha} \Omega\|_{L^\infty}^{-2}$ and unconditional uniqueness on $[0, T]$.
-/
theorem homogeneous_fput_local_well_posedness {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ Ω : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty α Ω → 0 < weightedLinftyNorm α Ω →
      let T := c * weightedLinftyNorm α Ω ^ (-2 : ℝ)
      0 < T ∧ (∃ f : ℝ → AddCircle (2 * Real.pi) → ℝ, IsHomogeneousFputSolutionOn α Ω f T ∧
        ∀ t ∈ Icc 0 T, weightedLinftyNorm α (f t) ≤ 2 * weightedLinftyNorm α Ω) ∧
        ∀ f₁ f₂ : ℝ → AddCircle (2 * Real.pi) → ℝ,
          IsHomogeneousFputSolutionOn α Ω f₁ T → IsHomogeneousFputSolutionOn α Ω f₂ T →
          ∀ t ∈ Icc 0 T, f₁ t =ᵐ[brillouinMeasure] f₂ t := by
  obtain ⟨c, hc_pos, hex⟩ := exists_homogeneousFputSolutionOn_of_norm_le hα
  refine ⟨c, hc_pos, fun Ω hΩ hΩ_pos ↦ ?_⟩
  set R := weightedLinftyNorm α Ω; set T := c * R ^ (-2 : ℝ)
  have hT_pos : 0 < T := mul_pos hc_pos (Real.rpow_pos_of_pos hΩ_pos (-2 : ℝ))
  obtain ⟨f, _, hf_sol, hf_bd⟩ := hex Ω R T hΩ hΩ_pos le_rfl hT_pos.le le_rfl
  exact ⟨hT_pos, ⟨f, hf_sol, hf_bd⟩, fun f₁ f₂ hs₁ hs₂ ↦ hs₁.unique hα EventuallyEq.rfl hs₂⟩

/-- Concatenation of two homogeneous kinetic FPUT solutions on $[0, T_1]$ and $[0, T_2]$. -/
theorem IsHomogeneousFputSolutionOn.trans {α : ℝ} (hα : -(5 / 4 : ℝ) < α)
    {Ω : AddCircle (2 * Real.pi) → ℝ} {f₁ f₂ : ℝ → AddCircle (2 * Real.pi) → ℝ}
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hs₁ : IsHomogeneousFputSolutionOn α Ω f₁ T₁)
    (hs₂ : IsHomogeneousFputSolutionOn α (f₁ T₁) f₂ T₂) :
    IsHomogeneousFputSolutionOn α Ω (fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)) (T₁ + T₂) := by
  let g : ℝ → Torus → ℝ := fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)
  let u₁ : ℝ → Lp ℝ ⊤ brillouinMeasure := fun t ↦ weightedLpLift α (f₁ t)
  let u₂ : ℝ → Lp ℝ ⊤ brillouinMeasure := fun t ↦ weightedLpLift α (f₂ t)
  have hseam : u₂ 0 = u₁ T₁ := weightedLpLift_congr_ae (hs₂.1 0 ⟨le_rfl, hT₂⟩) hs₂.2.2.1
  have hmem_g : ∀ t ∈ Icc 0 (T₁ + T₂), MemWeightedLinfty α (g t) := fun t ht ↦ by
    by_cases hle : t ≤ T₁
    · simpa only [g, ite_eq_left_iff.mpr fun h ↦ absurd hle h] using hs₁.1 t ⟨ht.1, hle⟩
    · push Not at hle; simpa only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hle.not_ge] using
        hs₂.1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  have hu_left : ∀ t ∈ Icc 0 T₁, weightedLpLift α (g t) = u₁ t := fun t ht ↦ by simp [g, u₁, ht.2]
  have hu_right : ∀ t ∈ Icc T₁ (T₁ + T₂), weightedLpLift α (g t) = u₂ (t - T₁) := fun t ht ↦ by
    by_cases hle : t ≤ T₁
    · obtain rfl : t = T₁ := le_antisymm hle ht.1; simp [g, u₁, hseam]
    · simp [g, u₂, hle]
  have hcont_g : ContinuousOn (fun t ↦ weightedLpLift α (g t)) (Icc 0 (T₁ + T₂)) := by
    rw [← Icc_union_Icc_eq_Icc hT₁ (by linarith : T₁ ≤ T₁ + T₂),
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨hs₁.2.1.congr hu_left, (hs₂.2.1.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr hu_right⟩
  rw [isHomogeneousFputSolutionOn_iff_mild hα]
  refine ⟨hmem_g, hcont_g,
    by simpa only [g, ite_eq_left_iff.mpr fun h ↦ absurd hT₁ h] using hs₁.2.2.1, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T₁
  · rw [hu_left t ⟨ht.1, hle⟩]; dsimp only [u₁]; rw [hs₁.2.2.2.1 t ⟨ht.1, hle⟩]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      simp [(uIcc_subset_Icc ⟨le_rfl, hT₁⟩ ⟨ht.1, hle⟩ hs).2]
  · push Not at hle
    have hcont_C : ContinuousOn (fun s ↦ weightedLpLift α (fputCollisionOp (g s)))
        (Icc 0 (T₁ + T₂)) :=
      ((continuous_fputCollisionOpLp hα).comp_continuousOn hcont_g).congr fun s hs ↦
        (fputCollisionOpLp_weightedLpLift hα (hmem_g s hs)).symm
    have hI1 : ∫ s in (0 : ℝ)..T₁, weightedLpLift α (fputCollisionOp (g s)) =
        ∫ s in (0 : ℝ)..T₁, weightedLpLift α (fputCollisionOp (f₁ s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le hT₁] at hs; simp [g, hs.2]
    have hI2 : ∫ s in T₁..t, weightedLpLift α (fputCollisionOp (g s)) =
        ∫ τ in (0 : ℝ)..(t - T₁), weightedLpLift α (fputCollisionOp (f₂ τ)) := by
      have hcongr : ∫ s in T₁..t, weightedLpLift α (fputCollisionOp (g s)) =
          ∫ s in T₁..t, weightedLpLift α (fputCollisionOp (f₂ (s - T₁))) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hle.le] at hs
          rw [← fputCollisionOpLp_weightedLpLift hα (hmem_g s ⟨hT₁.trans hs.1, hs.2.trans ht.2⟩),
            hu_right s ⟨hs.1, hs.2.trans ht.2⟩, fputCollisionOpLp_weightedLpLift hα
              (hs₂.1 (s - T₁) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)]
      rw [hcongr, intervalIntegral.integral_comp_sub_right
        (fun τ ↦ weightedLpLift α (fputCollisionOp (f₂ τ))) T₁, sub_self]
    rw [hu_right t ⟨hle.le, ht.2⟩]; dsimp only [u₂]
    rw [hs₂.2.2.2.1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩, hs₁.2.2.2.1 T₁ ⟨hT₁, le_rfl⟩,
      ← hI1, ← hI2, add_assoc, intervalIntegral.integral_add_adjacent_intervals
        ((hcont_C.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hT₁)
        ((hcont_C.mono (Icc_subset_Icc hT₁ ht.2)).intervalIntegrable_of_Icc hle.le)]

/-- Local bootstrap continuation step from $[0, T]$ to $[0, T + c_\alpha R^{-2}]$. -/
theorem extend_homogeneousFputSolutionOn {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : AddCircle (2 * Real.pi) → ℝ)
      (f : ℝ → AddCircle (2 * Real.pi) → ℝ) (T R : ℝ), 0 ≤ T → 0 < R →
      IsHomogeneousFputSolutionOn α Ω f T → weightedLinftyNorm α (f T) ≤ R →
      let δ := c * R ^ (-2 : ℝ)
      0 < δ ∧ ∃ f_ext : ℝ → AddCircle (2 * Real.pi) → ℝ,
        IsHomogeneousFputSolutionOn α Ω f_ext (T + δ) ∧ (∀ t ∈ Icc 0 T, f_ext t = f t) ∧
        ∀ t ∈ Icc T (T + δ), weightedLinftyNorm α (f_ext t) ≤ 2 * R := by
  obtain ⟨c, hc_pos, hex⟩ := exists_homogeneousFputSolutionOn_of_norm_le hα
  refine ⟨c, hc_pos, fun Ω f T R hT hR hf hTR ↦ ?_⟩
  set δ := c * R ^ (-2 : ℝ)
  have hδ_pos : 0 < δ := mul_pos hc_pos (Real.rpow_pos_of_pos hR (-2 : ℝ))
  obtain ⟨f₂, _, hs₂, hb₂⟩ := hex (f T) R δ (hf.1 T ⟨hT, le_rfl⟩) hR hTR hδ_pos.le le_rfl
  refine ⟨hδ_pos, fun t ↦ if t ≤ T then f t else f₂ (t - T), hf.trans hα hT hδ_pos.le hs₂,
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T
  · obtain rfl : t = T := le_antisymm hle ht.1; simp only [le_refl, ↓reduceIte]; linarith
  · simp only [hle, ↓reduceIte]; exact hb₂ (t - T) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end HomogeneousCauchyProblem

/-! ### 2. Unconditional $\varepsilon^{-2}$ Local Well-Posedness for Inhomogeneous Kinetic FPUT -/

section InhomogeneousQuadraticLWP

private lemma fputCollisionOp_apply_zero (g : Torus → ℝ) : fputCollisionOp g 0 = 0 := by
  rw [fputCollisionOp_def]; simp [show ∀ ξ₂, fputCollisionIntegrand g 0 ξ₂ = 0 from fun ξ₂ ↦ by
    rw [fputCollisionIntegrand_def]; simp [fputDispersion_zero]]

private lemma measurable_trilinearIntegrand_uncurry {P : Type*} [MeasurableSpace P]
    {a b c : P → Torus → ℝ} {ξ₀ : P → Torus}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c)) (hξ₀ : Measurable ξ₀) :
    Measurable (fun r : P × Torus ↦
      fputCollisionTrilinearIntegrand (a r.1) (b r.1) (c r.1) (ξ₀ r.1) r.2) := by
  have h0 : Measurable (fun r : P × Torus ↦ ξ₀ r.1) := hξ₀.comp measurable_fst
  have h2 : Measurable (Prod.snd : P × Torus → Torus) := measurable_snd
  have hx₀ := measurable_toIcoTwoPi.comp h0; have hx₂ := measurable_toIcoTwoPi.comp h2
  have htan : Measurable Real.tan := by rw [funext Real.tan_eq_sin_div_cos]; fun_prop
  have hm_r : Measurable (Function.uncurry fputResonantReal) := by
    rw [show Function.uncurry fputResonantReal = fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2 + 2 * Real.arcsin
        (Real.tan (|q.2 - q.1| / 4) * Real.cos ((q.1 + q.2) / 4)) from
      funext fun ⟨_, _⟩ ↦ fputResonantReal_def _ _]
    exact (by fun_prop : Measurable fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2).add (measurable_const.mul
      (Real.continuous_arcsin.measurable.comp ((htan.comp (by fun_prop)).mul (by fun_prop))))
  have h₁ : Measurable (fun r : P × Torus ↦ fputResonantMap (ξ₀ r.1) r.2) := by
    rw [show (fun r : P × Torus ↦ fputResonantMap (ξ₀ r.1) r.2) = (fun s : ℝ ↦ (s : Torus)) ∘
        Function.uncurry fputResonantReal ∘
        fun r : P × Torus ↦ (toIcoTwoPi (ξ₀ r.1), toIcoTwoPi r.2)
      from funext fun r ↦ fputResonantMap_def (ξ₀ r.1) r.2]
    exact QuotientAddGroup.continuous_mk.measurable.comp (hm_r.comp (hx₀.prodMk hx₂))
  have h₃ : Measurable (fun r : P × Torus ↦ fputFourthFreq (ξ₀ r.1) r.2) := by
    rw [show (fun r : P × Torus ↦ fputFourthFreq (ξ₀ r.1) r.2) = fun r ↦
        ξ₀ r.1 + fputResonantMap (ξ₀ r.1) r.2 - r.2 from funext fun r ↦ fputFourthFreq_def _ _]
    exact (h0.add h₁).sub h2
  have hd : Measurable (fun r : P × Torus ↦ fputDenominatorPlus (ξ₀ r.1) r.2) := by
    rw [show (fun r : P × Torus ↦ fputDenominatorPlus (ξ₀ r.1) r.2) = fun r ↦
        (Real.cos (toIcoTwoPi (ξ₀ r.1) / 2) + Real.cos (toIcoTwoPi r.2 / 2)) ^ 2 +
          4 * Real.sin (toIcoTwoPi (ξ₀ r.1) / 2) * Real.sin (toIcoTwoPi r.2 / 2) from
      funext fun r ↦ fputDenominatorPlus_def _ _]; fun_prop
  have hden : Measurable (fun r : P × Torus ↦ Real.sqrt (fputDenominatorPlus (ξ₀ r.1) r.2)) :=
    Real.continuous_sqrt.measurable.comp hd
  have ha0 := ha.comp (measurable_fst.prodMk h0); have ha1 := ha.comp (measurable_fst.prodMk h₁)
  have hb1 := hb.comp (measurable_fst.prodMk h₁); have hb2 := hb.comp (measurable_fst.prodMk h2)
  have hc2 := hc.comp (measurable_fst.prodMk h2); have hc3 := hc.comp (measurable_fst.prodMk h₃)
  have hw0 := measurable_fputDispersion.comp h0; have hw1 := measurable_fputDispersion.comp h₁
  have hw2 := measurable_fputDispersion.comp h2; have hw3 := measurable_fputDispersion.comp h₃
  change Measurable fun r : P × Torus ↦ fputCollisionTrilinearIntegrand _ _ _ _ _
  rw [funext fun r : P × Torus ↦
    fputCollisionTrilinearIntegrand_def (a r.1) (b r.1) (c r.1) (ξ₀ r.1) r.2]
  exact ((((hw0.mul hw1).mul hw2).mul hw3).div hden).mul
    ((((ha1.mul hb2).mul hc3).add ((ha0.mul hb2).mul hc3)).sub ((ha0.mul hb1).mul hc2) |>.sub
      ((ha0.mul hb1).mul hc3))

private lemma pointwise_trilinear_integrand_le_two {α A B C : ℝ}
    (hα_lo : -(1 / 2 : ℝ) ≤ α) (hα_hi : α ≤ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {f g h : Torus → ℝ} (hf : ∀ ξ ≠ 0, |f ξ| ≤ A * fputDispersion ξ ^ α)
    (hg : ∀ ξ ≠ 0, |g ξ| ≤ B * fputDispersion ξ ^ α)
    (hh : ∀ ξ ≠ 0, |h ξ| ≤ C * fputDispersion ξ ^ α) (ξ₀ ξ₂ : Torus) :
    |fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂| ≤ 2 * A * B * C * fputDispersion ξ₀ ^ α := by
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
  let ω₂ := fputDispersion ξ₂; let ω₃ := fputDispersion ξ₃
  by_cases hprod : ξ₀ = 0 ∨ ξ₁ = 0 ∨ ξ₂ = 0 ∨ ξ₃ = 0
  · have hker0 : ω₀ * ω₁ * ω₂ * ω₃ = 0 := by
      rcases hprod with h | h | h | h <;> simp [ω₀, ω₁, ω₂, ω₃, h, fputDispersion_zero]
    rw [fputCollisionTrilinearIntegrand_def]; dsimp only
    change |(ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * _| ≤ _
    rw [hker0, zero_div, zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (fputDispersion_nonneg ξ₀) α)
  · push Not at hprod; rcases hprod with ⟨h0, h1, h2, h3⟩
    have hw₀ := (fputDispersion_pos_iff ξ₀).2 h0; have hw₁ := (fputDispersion_pos_iff ξ₁).2 h1
    have hw₂ := (fputDispersion_pos_iff ξ₂).2 h2; have hw₃ := (fputDispersion_pos_iff ξ₃).2 h3
    have hmul3 : ∀ {a b c x y z : ℝ}, |a| ≤ A * x → |b| ≤ B * y → |c| ≤ C * z →
        |a * b * c| ≤ (A * B * C) * (x * y * z) := fun ha hb hc ↦ by
      rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul ha hb (abs_nonneg _)
        ((abs_nonneg _).trans ha)) hc (abs_nonneg _)
          (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))).trans_eq (by ring)
    have hbr : |f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃ - f ξ₀ * g ξ₁ * h ξ₂ -
        f ξ₀ * g ξ₁ * h ξ₃| ≤ (A * B * C) * (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α +
          ω₀ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α) := by
      linarith [abs_sub (f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃ - f ξ₀ * g ξ₁ * h ξ₂)
          (f ξ₀ * g ξ₁ * h ξ₃),
        abs_sub (f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃) (f ξ₀ * g ξ₁ * h ξ₂),
        abs_add_le (f ξ₁ * g ξ₂ * h ξ₃) (f ξ₀ * g ξ₂ * h ξ₃),
        hmul3 (hf ξ₁ h1) (hg ξ₂ h2) (hh ξ₃ h3), hmul3 (hf ξ₀ h0) (hg ξ₂ h2) (hh ξ₃ h3),
        hmul3 (hf ξ₀ h0) (hg ξ₁ h1) (hh ξ₂ h2), hmul3 (hf ξ₀ h0) (hg ξ₁ h1) (hh ξ₃ h3)]
    have hker_le : ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≤
        (1 / 2 : ℝ) * (ω₀ ^ (1 / 2 : ℝ) * ω₁ * ω₂ ^ (1 / 2 : ℝ) * ω₃) := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (fputDenominatorPlus_pos ξ₀ ξ₂))]
      have hsq : ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) = Real.sqrt (ω₀ * ω₂) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hw₀.le]
      have hsq2 := Real.mul_self_sqrt (mul_nonneg hw₀.le hw₂.le)
      calc ω₀ * ω₁ * ω₂ * ω₃ = (1 / 2 : ℝ) * (Real.sqrt (ω₀ * ω₂) * ω₁ * ω₃) *
              (2 * Real.sqrt (ω₀ * ω₂)) := by linear_combination -(ω₁ * ω₃) * hsq2
        _ ≤ (1 / 2 : ℝ) * (Real.sqrt (ω₀ * ω₂) * ω₁ * ω₃) *
              Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) :=
            mul_le_mul_of_nonneg_left (two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂)
              (by positivity)
        _ = (1 / 2 : ℝ) * (ω₀ ^ (1 / 2 : ℝ) * ω₁ * ω₂ ^ (1 / 2 : ℝ) * ω₃) *
              Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by rw [← hsq]; ring
    have hsum : ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
        ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α ≤
        4 * (ω₀ ^ α * ω₁ ^ α * ω₂ ^ α * ω₃ ^ α) := by
      linarith [le_mul_of_one_le_left (by positivity : 0 ≤ ω₁ ^ α * ω₂ ^ α * ω₃ ^ α)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₀ (fputDispersion_le_one ξ₀) hα_hi),
        le_mul_of_one_le_left (by positivity : 0 ≤ ω₀ ^ α * ω₂ ^ α * ω₃ ^ α)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₁ (fputDispersion_le_one ξ₁) hα_hi),
        le_mul_of_one_le_left (by positivity : 0 ≤ ω₀ ^ α * ω₁ ^ α * ω₃ ^ α)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₂ (fputDispersion_le_one ξ₂) hα_hi),
        le_mul_of_one_le_left (by positivity : 0 ≤ ω₀ ^ α * ω₁ ^ α * ω₂ ^ α)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₃ (fputDispersion_le_one ξ₃) hα_hi)]
    have hp : ω₀ ^ (1 / 2 : ℝ) * (ω₁ * ω₁ ^ α) * (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ α) *
        (ω₃ * ω₃ ^ α) ≤ 1 := by
      rw [← Real.rpow_one_add' hw₁.le (by linarith), ← Real.rpow_add hw₂,
        ← Real.rpow_one_add' hw₃.le (by linarith)]
      exact (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (by positivity)
        ((mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hw₁.le (fputDispersion_le_one ξ₁) (by linarith))).trans
          (Real.rpow_le_one hw₀.le (fputDispersion_le_one ξ₀) (by positivity)))).trans
          (Real.rpow_le_one hw₂.le (fputDispersion_le_one ξ₂) (by linarith)))).trans
          (Real.rpow_le_one hw₃.le (fputDispersion_le_one ξ₃) (by linarith))
    have h4 : (ω₀ ^ (1 / 2 : ℝ) * ω₁ * ω₂ ^ (1 / 2 : ℝ) * ω₃) *
        (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
          ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α) ≤ 4 * ω₀ ^ α :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
        ((by ring : (ω₀ ^ (1 / 2 : ℝ) * ω₁ * ω₂ ^ (1 / 2 : ℝ) * ω₃) *
            (4 * (ω₀ ^ α * ω₁ ^ α * ω₂ ^ α * ω₃ ^ α)) =
          4 * ω₀ ^ α * (ω₀ ^ (1 / 2 : ℝ) * (ω₁ * ω₁ ^ α) * (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ α) *
            (ω₃ * ω₃ ^ α))).le.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq
          (mul_one _)))
    rw [fputCollisionTrilinearIntegrand_def]; dsimp only
    change |(ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * _| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hker_le hbr (abs_nonneg _) (by positivity)).trans
      (by linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 / 2 : ℝ) * (A * B * C))])

private lemma abs_fputCollisionTrilinear_le {α A B C : ℝ}
    (hα_lo : -(1 / 2 : ℝ) ≤ α) (hα_hi : α ≤ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {f g h : Torus → ℝ} (hf : ∀ ξ ≠ 0, |f ξ| ≤ A * fputDispersion ξ ^ α)
    (hg : ∀ ξ ≠ 0, |g ξ| ≤ B * fputDispersion ξ ^ α)
    (hh : ∀ ξ ≠ 0, |h ξ| ≤ C * fputDispersion ξ ^ α) (ξ₀ : Torus) :
    |fputCollisionTrilinear f g h ξ₀| ≤ 4 * Real.pi * (A * B * C) * fputDispersion ξ₀ ^ α := by
  rw [fputCollisionTrilinear_def, ← Real.norm_eq_abs]
  have hpt := pointwise_trilinear_integrand_le_two hα_lo hα_hi hA hB hC hf hg hh ξ₀
  refine (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun ξ₂ ↦ by simpa only [Real.norm_eq_abs] using hpt ξ₂)).trans_eq ?_
  rw [Measure.real, brillouinMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring

private lemma pointwise_fputCollisionOp_norm_le {α Mf : ℝ}
    (hα_lo : -(1 / 2 : ℝ) ≤ α) (hα_hi : α ≤ 0) (hMf : 0 ≤ Mf) {f : Torus → ℝ}
    (hf : ∀ ξ ≠ 0, |f ξ| ≤ Mf * fputDispersion ξ ^ α) (ξ₀ : Torus) :
    |fputCollisionOp f ξ₀| ≤ 4 * Real.pi * Mf ^ 3 * fputDispersion ξ₀ ^ α := by
  rw [← fputCollisionTrilinear_diag]
  exact (abs_fputCollisionTrilinear_le hα_lo hα_hi hMf hMf hMf hf hf hf ξ₀).trans_eq (by ring)

private lemma pointwise_fputCollisionOp_sub_le {α Mf Mg D : ℝ}
    (hα_lo : -(1 / 2 : ℝ) ≤ α) (hα_hi : α ≤ 0) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hD : 0 ≤ D)
    {f g : Torus → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ ξ ≠ 0, |f ξ| ≤ Mf * fputDispersion ξ ^ α)
    (hg : ∀ ξ ≠ 0, |g ξ| ≤ Mg * fputDispersion ξ ^ α)
    (hfg : ∀ ξ ≠ 0, |f ξ - g ξ| ≤ D * fputDispersion ξ ^ α) (ξ₀ : Torus) :
    |fputCollisionOp f ξ₀ - fputCollisionOp g ξ₀| ≤
      4 * Real.pi * (Mf ^ 2 + Mf * Mg + Mg ^ 2) * D * fputDispersion ξ₀ ^ α := by
  have hint_tri : ∀ {a b c : Torus → ℝ} {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      Measurable a → Measurable b → Measurable c → (∀ ξ ≠ 0, |a ξ| ≤ A * fputDispersion ξ ^ α) →
      (∀ ξ ≠ 0, |b ξ| ≤ B * fputDispersion ξ ^ α) → (∀ ξ ≠ 0, |c ξ| ≤ C * fputDispersion ξ ^ α) →
      Integrable (fputCollisionTrilinearIntegrand a b c ξ₀) brillouinMeasure :=
    fun hA hB hC ha hb hc hba hbb hbc ↦ Integrable.of_bound
      ((measurable_trilinearIntegrand_uncurry (P := Unit) (a := fun _ ↦ _) (b := fun _ ↦ _)
        (c := fun _ ↦ _) (ξ₀ := fun _ ↦ ξ₀) (ha.comp measurable_snd) (hb.comp measurable_snd)
        (hc.comp measurable_snd) measurable_const).comp
        ((measurable_const : Measurable fun _ : Torus ↦ ()).prodMk measurable_id)
      ).aestronglyMeasurable (2 * _ * _ * _ * fputDispersion ξ₀ ^ α) (Eventually.of_forall fun ξ₂ ↦
        by simpa only [Real.norm_eq_abs] using
          pointwise_trilinear_integrand_le_two hα_lo hα_hi hA hB hC hba hbb hbc ξ₀ ξ₂)
  have hi_1 := hint_tri hD hMf hMf (hfm.sub hgm) hfm hfm hfg hf hf
  have hi_2 := hint_tri hMg hD hMf hgm (hfm.sub hgm) hfm hg hfg hf
  have htele : fputCollisionOp f ξ₀ - fputCollisionOp g ξ₀ =
      fputCollisionTrilinear (f - g) f f ξ₀ + fputCollisionTrilinear g (f - g) f ξ₀ +
        fputCollisionTrilinear g g (f - g) ξ₀ := by
    simp only [← fputCollisionTrilinear_diag, fputCollisionTrilinear_def]
    rw [← integral_sub (hint_tri hMf hMf hMf hfm hfm hfm hf hf hf)
        (hint_tri hMg hMg hMg hgm hgm hgm hg hg hg), ← integral_add hi_1 hi_2,
      ← integral_add (f := fun ξ₂ ↦ fputCollisionTrilinearIntegrand (f - g) f f ξ₀ ξ₂ +
        fputCollisionTrilinearIntegrand g (f - g) f ξ₀ ξ₂) (hi_1.add hi_2)
        (hint_tri hMg hMg hD hgm hgm (hfm.sub hgm) hg hg hfg)]
    exact integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ by
      simp only [Pi.sub_apply, fputCollisionTrilinearIntegrand_def]; ring)
  rw [htele]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (abs_fputCollisionTrilinear_le hα_lo hα_hi hD hMf hMf hfg hf hf ξ₀)
      (abs_fputCollisionTrilinear_le hα_lo hα_hi hMg hD hMf hg hfg hf ξ₀))
      (abs_fputCollisionTrilinear_le hα_lo hα_hi hMg hMg hD hg hg hfg ξ₀)).trans_eq (by ring))

private lemma measurable_slice {g : ℝ → ℝ → Torus → ℝ}
    (hg : Measurable (fun q : ℝ × ℝ × Torus ↦ g q.1 q.2.1 q.2.2)) (t x : ℝ) : Measurable (g t x) :=
  hg.comp ((measurable_const : Measurable fun _ : Torus ↦ t).prodMk
    ((measurable_const : Measurable fun _ : Torus ↦ x).prodMk measurable_id))

private def inhomDecode (α T : ℝ) (hT : 0 ≤ T) (F : ℝ → Torus → ℝ)
    (u : Icc (0 : ℝ) T × ℝ × Torus → ℝ) (t x : ℝ) (ξ : Torus) : ℝ :=
  if ξ = 0 then freePhononTransport t F x 0
  else fputDispersion ξ ^ α * u (Set.projIcc 0 T hT t, x, ξ)

private lemma measurable_inhomDecode (α : ℝ) {T : ℝ} (hT : 0 ≤ T) {F : ℝ → Torus → ℝ}
    (hF : Measurable (Function.uncurry F)) {u : Icc (0 : ℝ) T × ℝ × Torus → ℝ} (hu : Measurable u) :
    Measurable (fun q : ℝ × ℝ × Torus ↦ inhomDecode α T hT F u q.1 q.2.1 q.2.2) := by
  have hξ : Measurable (fun q : ℝ × ℝ × Torus ↦ q.2.2) := measurable_snd.comp measurable_snd
  have hx : Measurable (fun q : ℝ × ℝ × Torus ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hm_tr : Measurable (fun q : ℝ × ℝ × Torus ↦ freePhononTransport q.1 F q.2.1 0) := by
    rw [funext fun q : ℝ × ℝ × Torus ↦ freePhononTransport_def q.1 F q.2.1 0]
    exact hF.comp ((hx.sub (measurable_fst.mul measurable_const)).prodMk measurable_const)
  exact Measurable.ite ((measurableSet_singleton 0).preimage hξ) hm_tr
    (((measurable_fputDispersion.comp hξ).pow_const α).mul
      (hu.comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd)))

private lemma measurable_inhomCollision_uncurry {g : ℝ → ℝ → Torus → ℝ}
    (hg : Measurable (fun q : ℝ × ℝ × Torus ↦ g q.1 q.2.1 q.2.2)) :
    Measurable (fun p : (ℝ × ℝ × Torus) × ℝ ↦
      fputCollisionOp (g p.2 (p.1.2.1 - (p.1.1 - p.2) * fputGroupVelocity p.1.2.2)) p.1.2.2) := by
  let P := (ℝ × ℝ × Torus) × ℝ
  let w : P → Torus → ℝ := fun p ↦ g p.2 (p.1.2.1 - (p.1.1 - p.2) * fputGroupVelocity p.1.2.2)
  have hξ₀ : Measurable (fun p : P ↦ p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun p : P ↦ p.1.2.1 - (p.1.1 - p.2) * fputGroupVelocity p.1.2.2) :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (((measurable_fst.comp measurable_fst).sub measurable_snd).mul
        (measurable_fputGroupVelocity.comp hξ₀))
  have hw : Measurable (Function.uncurry w) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).prodMk measurable_snd))
  rw [show (fun p : P ↦ fputCollisionOp (w p) p.1.2.2) = fun p : P ↦
      ∫ ξ₂, fputCollisionTrilinearIntegrand (w p) (w p) (w p) p.1.2.2 ξ₂ ∂brillouinMeasure from
    funext fun p ↦ by rw [← fputCollisionTrilinear_diag, fputCollisionTrilinear_def]]
  exact (measurable_trilinearIntegrand_uncurry hw hw hw hξ₀
    ).stronglyMeasurable.integral_prod_right'.measurable

private lemma intervalIntegrable_inhomCollision {α M : ℝ}
    (hα_lo : -(1 / 2 : ℝ) ≤ α) (hα_hi : α ≤ 0) (hM : 0 ≤ M) {g : ℝ → ℝ → Torus → ℝ}
    (hg : Measurable (fun q : ℝ × ℝ × Torus ↦ g q.1 q.2.1 q.2.2)) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (ξ : Torus) (hbd : ∀ τ ∈ Icc 0 t, ∀ y ζ, ζ ≠ 0 → |g τ y ζ| ≤ M * fputDispersion ζ ^ α) :
    IntervalIntegrable (fun τ ↦ fputCollisionOp (g τ (x - (t - τ) * fputGroupVelocity ξ)) ξ)
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine Integrable.of_bound (((measurable_inhomCollision_uncurry hg).comp
    ((measurable_const : Measurable fun _ : ℝ ↦ (t, x, ξ)).prodMk measurable_id)
    ).aestronglyMeasurable) (4 * Real.pi * M ^ 3 * fputDispersion ξ ^ α) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; rw [Real.norm_eq_abs]
  exact pointwise_fputCollisionOp_norm_le hα_lo hα_hi hM (fun ζ hζ ↦ hbd τ hτ _ ζ hζ) ξ

/-- **Unconditional $\varepsilon^{-2}$-lifespan local well-posedness for the spatially
inhomogeneous kinetic FPUT equation** in frequency-weighted $L^\infty(\mathbb{R} \times \mathbb{T})$
for $\alpha \in [-1/2, 0]$. -/
theorem inhomogeneous_fput_local_well_posedness {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) ≤ α) (hα_hi : α ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (ε : ℝ),
      Measurable (Function.uncurry F) → 0 < ε →
      (∀ x ξ, ξ ≠ 0 → |F x ξ| ≤ ε * fputDispersion ξ ^ α) →
      let T := c * ε ^ (-2 : ℝ)
      0 < T ∧
        (∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
          Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ f q.1 q.2.1 q.2.2) ∧
          IsInhomogeneousFputSolutionOn F f T ∧
          ∀ t ∈ Icc 0 T, ∀ x ξ, ξ ≠ 0 → |f t x ξ| ≤ 2 * ε * fputDispersion ξ ^ α) ∧
        ∀ f₁ f₂ : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
          Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ f₁ q.1 q.2.1 q.2.2) →
          Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ f₂ q.1 q.2.1 q.2.2) →
          IsInhomogeneousFputSolutionOn F f₁ T → IsInhomogeneousFputSolutionOn F f₂ T →
          (∀ t ∈ Icc 0 T, ∀ x ξ, ξ ≠ 0 → |f₁ t x ξ| ≤ 2 * ε * fputDispersion ξ ^ α) →
          (∀ t ∈ Icc 0 T, ∀ x ξ, ξ ≠ 0 → |f₂ t x ξ| ≤ 2 * ε * fputDispersion ξ ^ α) →
          ∀ t ∈ Icc 0 T, ∀ x ξ, f₁ t x ξ = f₂ t x ξ := by
  set c : ℝ := (96 * Real.pi)⁻¹; have hc_pos : 0 < c := by positivity
  have hpi : Real.pi * c = 1 / 96 := by
    dsimp [c]; rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]; norm_num
  refine ⟨c, hc_pos, fun F ε hF_meas hε hF_bd ↦ ?_⟩
  set T : ℝ := c * ε ^ (-2 : ℝ)
  have hT_pos : 0 < T := mul_pos hc_pos (Real.rpow_pos_of_pos hε (-2 : ℝ)); have hT_nn := hT_pos.le
  let Q := Icc (0 : ℝ) T × ℝ × Torus; let E_Q := lp (fun _ : Q ↦ ℝ) ⊤
  let s : Set E_Q :=
    Metric.closedBall 0 (2 * ε) ∩ {u : E_Q | Measurable (fun q : Q ↦ (u : Q → ℝ) q)}
  have hs_comp : IsComplete s :=
    (Metric.isClosed_closedBall.inter (IsSeqClosed.isClosed fun uₙ u huₙ hlim ↦
      measurable_of_tendsto_metrizable huₙ (tendsto_pi_nhds.2 fun q ↦ by
        rw [Metric.tendsto_atTop] at hlim ⊢; intro δ hδ; obtain ⟨N, hN⟩ := hlim δ hδ
        exact ⟨N, fun n hn ↦ lt_of_le_of_lt (by
          rw [dist_eq_norm, dist_eq_norm]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero (uₙ n - u) q) (hN n hn)⟩))).isComplete
  let dec (u : E_Q) := inhomDecode α T hT_nn F (u : Q → ℝ)
  let charPt (q : Q) (τ : ℝ) : ℝ := q.2.1 - (q.1.1 - τ) * fputGroupVelocity q.2.2
  let rawStep : E_Q → Q → ℝ := fun u q ↦ if q.2.2 = 0 then 0 else fputDispersion q.2.2 ^ (-α) *
    (freePhononTransport q.1.1 F q.2.1 q.2.2 +
      ∫ τ in (0 : ℝ)..q.1.1, fputCollisionOp (dec u τ (charPt q τ)) q.2.2)
  have hdec_sub_bd : ∀ (u v : E_Q) (t x : ℝ) {ξ : Torus}, ξ ≠ 0 →
      |dec u t x ξ - dec v t x ξ| ≤ ‖u - v‖ * fputDispersion ξ ^ α := fun u v t x {ξ} hξ ↦ by
    have hw_pos : 0 < fputDispersion ξ := (fputDispersion_pos_iff ξ).2 hξ
    simp only [dec, inhomDecode, hξ, ↓reduceIte, ← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hw_pos α)]
    have hq := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) (Set.projIcc 0 T hT_nn t, x, ξ)
    rw [Real.norm_eq_abs] at hq
    exact (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hw_pos.le α)).trans_eq (mul_comm _ _)
  have hdec_bd : ∀ (u : E_Q) (t x : ℝ) {ξ : Torus}, ξ ≠ 0 →
      |dec u t x ξ| ≤ ‖u‖ * fputDispersion ξ ^ α :=
    fun u t x _ hξ ↦ by simpa [dec, inhomDecode, hξ] using hdec_sub_bd u 0 t x hξ
  have hraw_bd : ∀ (u : E_Q) (q : Q), |rawStep u q| ≤ ε + 4 * Real.pi * ‖u‖ ^ 3 * T := fun u q ↦ by
    by_cases hξ : q.2.2 = 0
    · simp only [rawStep, hξ, ↓reduceIte, abs_zero]; positivity
    · have hw_pos : 0 < fputDispersion q.2.2 := (fputDispersion_pos_iff q.2.2).2 hξ
      have hrw : fputDispersion q.2.2 ^ (-α) * fputDispersion q.2.2 ^ α = 1 := by
        rw [← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero]
      have htr_le :
          fputDispersion q.2.2 ^ (-α) * |freePhononTransport q.1.1 F q.2.1 q.2.2| ≤ ε := by
        rw [freePhononTransport_def]
        exact (mul_le_mul_of_nonneg_left (hF_bd _ _ hξ)
          (Real.rpow_nonneg hw_pos.le _)).trans_eq (by linear_combination ε * hrw)
      let colInt := ∫ τ in (0 : ℝ)..q.1.1, fputCollisionOp (dec u τ (charPt q τ)) q.2.2
      have hint_le : |colInt| ≤ (4 * Real.pi * ‖u‖ ^ 3 * fputDispersion q.2.2 ^ α) * q.1.1 := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_nonneg q.1.2.1])
        rw [Real.norm_eq_abs]; exact pointwise_fputCollisionOp_norm_le hα_lo hα_hi (norm_nonneg u)
          (fun ξ hξ' ↦ hdec_bd u τ _ hξ') q.2.2
      have hcol_le : fputDispersion q.2.2 ^ (-α) * |colInt| ≤ 4 * Real.pi * ‖u‖ ^ 3 * T :=
        ((mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hw_pos.le _)).trans_eq
          (by linear_combination (4 * Real.pi * ‖u‖ ^ 3 * q.1.1) * hrw)).trans
          (mul_le_mul_of_nonneg_left q.1.2.2 (by positivity))
      simp only [rawStep, hξ, ↓reduceIte, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw_pos (-α))]
      linarith [mul_le_mul_of_nonneg_left
        (abs_add_le (freePhononTransport q.1.1 F q.2.1 q.2.2) colInt)
        (Real.rpow_nonneg hw_pos.le (-α))]
  let step : E_Q → E_Q := fun u ↦ ⟨rawStep u, memℓp_infty ⟨ε + 4 * Real.pi * ‖u‖ ^ 3 * T, by
    rintro _ ⟨q, rfl⟩; simpa only [Real.norm_eq_abs] using hraw_bd u q⟩⟩
  have hq_fst : Measurable (Prod.fst : Q → Icc (0 : ℝ) T) := measurable_fst
  have hq_snd : Measurable (Prod.snd : Q → ℝ × Torus) := measurable_snd
  have hq_x := (measurable_fst : Measurable (Prod.fst : ℝ × Torus → ℝ)).comp hq_snd
  have hq_ξ := (measurable_snd : Measurable (Prod.snd : ℝ × Torus → _)).comp hq_snd
  have hraw_meas : ∀ u : E_Q, Measurable (fun q : Q ↦ (u : Q → ℝ) q) → Measurable (rawStep u) := by
    intro u hu_m
    have hcol_m := measurable_inhomCollision_uncurry (measurable_inhomDecode α hT_nn hF_meas hu_m)
    have hsub_q : Measurable (fun p : Q × ℝ ↦ ((p.1.1.1, p.1.2.1, p.1.2.2), p.2)) :=
      ((measurable_subtype_coe.comp (hq_fst.comp measurable_fst)).prodMk
        (hq_snd.comp measurable_fst)).prodMk measurable_snd
    have hm_set : MeasurableSet {p : Q × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_subtype_coe.comp (hq_fst.comp measurable_fst)))
    have hind_m : Measurable (fun p : Q × ℝ ↦ if 0 < p.2 ∧ p.2 ≤ p.1.1.1 then
        fputCollisionOp (dec u p.2 (charPt p.1 p.2)) p.1.2.2 else 0) :=
      Measurable.ite hm_set (hcol_m.comp hsub_q) measurable_const
    have hint_m : Measurable (fun q : Q ↦
        ∫ τ in (0 : ℝ)..q.1.1, fputCollisionOp (dec u τ (charPt q τ)) q.2.2) := by
      rw [show (fun q : Q ↦ ∫ τ in (0 : ℝ)..q.1.1, fputCollisionOp (dec u τ (charPt q τ)) q.2.2) =
          fun q : Q ↦ ∫ τ, (if 0 < τ ∧ τ ≤ q.1.1 then
            fputCollisionOp (dec u τ (charPt q τ)) q.2.2 else 0) ∂volume from funext fun q ↦ by
        rw [intervalIntegral.integral_of_le q.1.2.1, ← integral_indicator measurableSet_Ioc]
        congr 1; ext τ; simp only [Set.indicator_apply, Set.mem_Ioc]]
      exact hind_m.stronglyMeasurable.integral_prod_right'.measurable
    have htr_m : Measurable (fun q : Q ↦ freePhononTransport q.1.1 F q.2.1 q.2.2) := by
      rw [funext fun q : Q ↦ freePhononTransport_def q.1.1 F q.2.1 q.2.2]
      exact hF_meas.comp ((hq_x.sub ((measurable_subtype_coe.comp hq_fst).mul
        (measurable_fputGroupVelocity.comp hq_ξ))).prodMk hq_ξ)
    exact Measurable.ite ((measurableSet_singleton 0).preimage hq_ξ) measurable_const
      (((measurable_fputDispersion.comp hq_ξ).pow_const (-α)).mul (htr_m.add hint_m))
  have hε_pow : ε ^ 3 * ε ^ (-2 : ℝ) = ε := by
    rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε]; norm_num
  have hε_pow2 : ε ^ 2 * ε ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; norm_num
  have hmaps : MapsTo step s s := by
    rintro u ⟨hu_ball, hu_m⟩; rw [Metric.mem_closedBall, dist_zero_right] at hu_ball
    refine ⟨?_, hraw_meas u hu_m⟩; rw [Metric.mem_closedBall, dist_zero_right]
    refine lp.norm_le_of_forall_le (by positivity) fun q ↦ ?_
    change ‖rawStep u q‖ ≤ 2 * ε; rw [Real.norm_eq_abs]
    have h3 : ‖u‖ ^ 3 ≤ (2 * ε) ^ 3 := pow_le_pow_left₀ (norm_nonneg u) hu_ball 3
    exact (hraw_bd u q).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (by positivity)) hT_nn)).trans (by
      dsimp only [T]
      have heq : ε + 4 * Real.pi * (2 * ε) ^ 3 * (c * ε ^ (-2 : ℝ)) = (4 / 3 : ℝ) * ε := by
        linear_combination 32 * (ε ^ 3 * ε ^ (-2 : ℝ)) * hpi + (1 / 3 : ℝ) * hε_pow
      linarith))
  have hcontr : ContractingWith ⟨1 / 2, by positivity⟩ (hmaps.restrict step s s) := by
    refine ⟨NNReal.coe_lt_coe.1 (by norm_num : ((⟨1 / 2, _⟩ : ℝ≥0) : ℝ) < (1 : ℝ)),
      LipschitzWith.of_dist_le_mul fun ⟨u, hu_b, hu_m⟩ ⟨v, hv_b, hv_m⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu_b hv_b
    change dist (step u) (step v) ≤ (1 / 2 : ℝ) * dist u v; rw [dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (by positivity) fun q ↦ ?_
    change ‖rawStep u q - rawStep v q‖ ≤ (1 / 2 : ℝ) * ‖u - v‖; rw [Real.norm_eq_abs]
    by_cases hξ : q.2.2 = 0
    · simp only [rawStep, hξ, ↓reduceIte, sub_self, abs_zero]; positivity
    · have hw_pos : 0 < fputDispersion q.2.2 := (fputDispersion_pos_iff q.2.2).2 hξ
      have hdec_u := measurable_inhomDecode α hT_nn hF_meas hu_m
      have hdec_v := measurable_inhomDecode α hT_nn hF_meas hv_m
      have hint_u := intervalIntegrable_inhomCollision hα_lo hα_hi (norm_nonneg u) hdec_u q.1.2.1
        q.2.1 q.2.2 fun τ _ y ζ hζ ↦ hdec_bd u τ y hζ
      have hint_v := intervalIntegrable_inhomCollision hα_lo hα_hi (norm_nonneg v) hdec_v q.1.2.1
        q.2.1 q.2.2 fun τ _ y ζ hζ ↦ hdec_bd v τ y hζ
      simp only [rawStep, hξ, ↓reduceIte]
      rw [← mul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_u hint_v,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw_pos (-α))]
      let diffInt := ∫ τ in (0 : ℝ)..q.1.1,
        (fputCollisionOp (dec u τ (charPt q τ)) q.2.2 -
          fputCollisionOp (dec v τ (charPt q τ)) q.2.2)
      have hsub_int : |diffInt| ≤ (4 * Real.pi * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ *
          fputDispersion q.2.2 ^ α) * q.1.1 := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_nonneg q.1.2.1])
        rw [Real.norm_eq_abs]
        exact pointwise_fputCollisionOp_sub_le hα_lo hα_hi (norm_nonneg u) (norm_nonneg v)
          (norm_nonneg (u - v)) (measurable_slice hdec_u τ (charPt q τ))
          (measurable_slice hdec_v τ (charPt q τ)) (fun ξ hξ' ↦ hdec_bd u τ _ hξ')
          (fun ξ hξ' ↦ hdec_bd v τ _ hξ') (fun ξ hξ' ↦ hdec_sub_bd u v τ _ hξ') q.2.2
      have hquad : ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 ≤ 12 * ε ^ 2 := by
        linarith [sq_le_sq' (by linarith [norm_nonneg u]) hu_b,
          sq_le_sq' (by linarith [norm_nonneg v]) hv_b,
          show ‖u‖ * ‖v‖ ≤ (2 * ε) ^ 2 by
            simpa [sq] using mul_le_mul hu_b hv_b (norm_nonneg v) (by positivity)]
      have hrw : fputDispersion q.2.2 ^ (-α) * fputDispersion q.2.2 ^ α = 1 := by
        rw [← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero]
      calc fputDispersion q.2.2 ^ (-α) * |diffInt|
          ≤ 4 * Real.pi * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * q.1.1 * ‖u - v‖ :=
            (mul_le_mul_of_nonneg_left hsub_int (Real.rpow_nonneg hw_pos.le _)).trans_eq (by
              linear_combination (4 * Real.pi * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * q.1.1 *
                ‖u - v‖) * hrw)
        _ ≤ 4 * Real.pi * (12 * ε ^ 2) * T * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left hquad (by positivity)) q.1.2.2 q.1.2.1 (by positivity))
              (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖u - v‖ := by
            dsimp only [T]
            linear_combination 48 * (ε ^ 2 * ε ^ (-2 : ℝ)) * ‖u - v‖ * hpi +
              (1 / 2 : ℝ) * ‖u - v‖ * hε_pow2
  have h0_mem : (0 : E_Q) ∈ s := ⟨by simp [hε.le], measurable_const⟩
  have h0_edist : edist (0 : E_Q) (step 0) ≠ ⊤ := edist_ne_top _ _
  let u_fp : E_Q := ContractingWith.efixedPoint' step hs_comp hmaps hcontr 0 h0_mem h0_edist
  have hu_mem : u_fp ∈ s := ContractingWith.efixedPoint_mem' hs_comp hmaps hcontr h0_mem h0_edist
  have hu_fix : step u_fp = u_fp :=
    ContractingWith.efixedPoint_isFixedPt' hs_comp hmaps hcontr h0_mem h0_edist
  let f : ℝ → ℝ → Torus → ℝ := dec u_fp
  have hf_meas := measurable_inhomDecode α hT_nn hF_meas hu_mem.2
  have hf_duh : ∀ t ∈ Icc 0 T, ∀ x ξ, f t x ξ = freePhononTransport t F x ξ +
      ∫ τ in (0 : ℝ)..t, fputCollisionOp (f τ (x - (t - τ) * fputGroupVelocity ξ)) ξ := by
    intro t ht x ξ; by_cases hξ : ξ = 0
    · subst hξ; simp [f, dec, inhomDecode, fputCollisionOp_apply_zero]
    · have hw_pos : 0 < fputDispersion ξ := (fputDispersion_pos_iff ξ).2 hξ
      have hval : (u_fp : Q → ℝ) (⟨t, ht⟩, x, ξ) = rawStep u_fp (⟨t, ht⟩, x, ξ) :=
        congr_fun (congr_arg Subtype.val hu_fix.symm) (⟨t, ht⟩, x, ξ)
      simp only [f, dec, inhomDecode, hξ, ↓reduceIte, Set.projIcc_of_mem hT_nn ht, hval, rawStep,
        charPt]
      rw [← mul_assoc, ← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hf_sol : IsInhomogeneousFputSolutionOn F f T :=
    (isInhomogeneousFputSolutionOn_def F f T).2 ⟨hf_meas.aestronglyMeasurable,
      fun t _ ↦ (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
      by ext x ξ; rw [hf_duh 0 ⟨le_rfl, hT_nn⟩ x ξ, freePhononTransport_zero_left,
        intervalIntegral.integral_same, add_zero], hf_duh⟩
  have hf_bd : ∀ t ∈ Icc 0 T, ∀ x ξ, ξ ≠ 0 → |f t x ξ| ≤ 2 * ε * fputDispersion ξ ^ α :=
    fun t _ x ξ hξ ↦ (hdec_bd u_fp t x hξ).trans (mul_le_mul_of_nonneg_right
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_mem.1)
      (Real.rpow_nonneg (fputDispersion_nonneg ξ) α))
  have heq_fp : ∀ g : ℝ → ℝ → Torus → ℝ,
      Measurable (fun q : ℝ × ℝ × Torus ↦ g q.1 q.2.1 q.2.2) → IsInhomogeneousFputSolutionOn F g T →
      (∀ t ∈ Icc 0 T, ∀ x ξ, ξ ≠ 0 → |g t x ξ| ≤ 2 * ε * fputDispersion ξ ^ α) →
      ∀ t ∈ Icc 0 T, ∀ x ξ, g t x ξ = f t x ξ := by
    intro g hgm hgs hgb; rw [isInhomogeneousFputSolutionOn_def] at hgs
    let rawEnc : Q → ℝ := fun q ↦
      if q.2.2 = 0 then 0 else fputDispersion q.2.2 ^ (-α) * g q.1.1 q.2.1 q.2.2
    have henc_bd : ∀ q : Q, |rawEnc q| ≤ 2 * ε := fun q ↦ by
      by_cases hξ : q.2.2 = 0
      · simp only [rawEnc, hξ, ↓reduceIte, abs_zero]; positivity
      · have hw_pos : 0 < fputDispersion q.2.2 := (fputDispersion_pos_iff q.2.2).2 hξ
        simp only [rawEnc, hξ, ↓reduceIte, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw_pos (-α))]
        exact (mul_le_mul_of_nonneg_left (hgb q.1.1 q.1.2 q.2.1 q.2.2 hξ)
          (Real.rpow_nonneg hw_pos.le _)).trans_eq
          (by rw [mul_left_comm, ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero, mul_one])
    let enc : E_Q := ⟨rawEnc, memℓp_infty ⟨2 * ε, by
      rintro _ ⟨q, rfl⟩; simpa only [Real.norm_eq_abs] using henc_bd q⟩⟩
    have henc_s : enc ∈ s := ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact lp.norm_le_of_forall_le (by positivity) fun q ↦ by
        simpa only [Real.norm_eq_abs] using henc_bd q,
      Measurable.ite ((measurableSet_singleton 0).preimage hq_ξ) measurable_const
        (((measurable_fputDispersion.comp hq_ξ).pow_const (-α)).mul
          (hgm.comp ((measurable_subtype_coe.comp hq_fst).prodMk hq_snd)))⟩
    have hdec_enc : ∀ τ ∈ Icc 0 T, ∀ y ζ, dec enc τ y ζ = g τ y ζ := fun τ hτ y ζ ↦ by
      by_cases hζ : ζ = 0
      · subst hζ; rw [hgs.2.2.2 τ hτ y 0]; simp [dec, inhomDecode, fputCollisionOp_apply_zero]
      · have hw_pos : 0 < fputDispersion ζ := (fputDispersion_pos_iff ζ).2 hζ
        simp only [dec, inhomDecode, enc, rawEnc, hζ, ↓reduceIte, Set.projIcc_of_mem hT_nn hτ]
        rw [← mul_assoc, ← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hfix_enc : step enc = enc := by
      ext q; by_cases hξ : q.2.2 = 0
      · simp [step, rawStep, enc, rawEnc, hξ]
      · change rawStep enc q = rawEnc q
        simp only [rawStep, charPt, rawEnc, hξ, ↓reduceIte]
        rw [hgs.2.2.2 q.1.1 q.1.2 q.2.1 q.2.2]; congr 2
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le q.1.2.1] at hτ
        congr 2; ext ζ; exact hdec_enc τ ⟨hτ.1, hτ.2.trans q.1.2.2⟩ _ ζ
    have hd := hcontr.2.dist_le_mul ⟨enc, henc_s⟩ ⟨u_fp, hu_mem⟩
    change dist (step enc) (step u_fp) ≤ (1 / 2 : ℝ) * dist enc u_fp at hd
    rw [hfix_enc, hu_fix] at hd
    have heq_u : enc = u_fp := dist_eq_zero.1 (le_antisymm
      (by linarith [dist_nonneg (x := enc) (y := u_fp)]) dist_nonneg)
    intro t ht x ξ; rw [← hdec_enc t ht x ξ, heq_u]
  exact ⟨hT_pos, ⟨f, hf_meas, hf_sol, hf_bd⟩, fun f₁ f₂ hm₁ hm₂ hs₁ hs₂ hb₁ hb₂ t ht x ξ ↦
    (heq_fp f₁ hm₁ hs₁ hb₁ t ht x ξ).trans (heq_fp f₂ hm₂ hs₂ hb₂ t ht x ξ).symm⟩

end InhomogeneousQuadraticLWP

/-! ### 3. Dispersive $\varepsilon^{-4}$-Lifespan Theorem 9 (Xiang) and Non-Vacuity -/

section XiangSurveyTheorem

/-- **Theorem 9 (dispersive $\varepsilon^{-4}$-lifespan well-posedness for the inhomogeneous
kinetic FPUT equation)** (`arXiv:2606.01358v1`, Section 8.1, lines 2534–2550), proved
unconditionally under standard Lean axioms via
`exists_inhomogeneousFputSolutionOn_quartic_lifespan`, with uniqueness for every mild solution
uniformly bounded in $\omega^{-1/2} L^\infty(\mathbb{R} \times \mathbb{T})$ (covering in
particular every solution with $\sup_{t \in [0, T]} \mathcal{N}(g, t) < \infty$). -/
theorem xiang_inhomogeneous_lwp_survey :
    ∃ ε₀ c₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∀ F : ℝ → AddCircle (2 * Real.pi) → ℝ,
        AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure) →
        0 < inhomogeneousInitialENorm F → inhomogeneousInitialENorm F < ENNReal.ofReal ε₀ →
        let ε := (inhomogeneousInitialENorm F).toReal
        let T := c₀ * ε ^ (-4 : ℝ)
        0 < ε ∧ ε < ε₀ ∧ 0 < T ∧
          ∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ, IsInhomogeneousFputSolutionOn F f T ∧
            (∀ g, IsInhomogeneousFputSolutionOn F g T →
              (∃ M : ℝ, ∀ t ∈ Icc 0 T,
                eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
                  fputDispersion p.2 ^ (1 / 2 : ℝ) * g t p.1 p.2)
                  ⊤ (volume.prod brillouinMeasure) ≤ ENNReal.ofReal M) →
              ∀ t ∈ Icc 0 T,
                Function.uncurry (g t) =ᵐ[volume.prod brillouinMeasure] Function.uncurry (f t)) ∧
            (∀ t ∈ Icc 0 T, inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (C₀ * ε)) ∧
            ∀ t ∈ Icc 0 T, eLpNorm (fun x ↦
                eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * f t x ξ) 1 brillouinMeasure)
              2 volume ≤ ENNReal.ofReal (C₀ * ε * (1 + t) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨ε₀, c₀, C₀, hε₀, hc₀, hC₀, hsolve⟩ := exists_inhomogeneousFputSolutionOn_quartic_lifespan
  refine ⟨ε₀, c₀, C₀, hε₀, hc₀, hC₀, fun F hF_meas hF_pos hF_lt ↦ ?_⟩
  have hF_ne_top : inhomogeneousInitialENorm F ≠ ⊤ := (hF_lt.trans_le le_rfl).ne_top
  set ε : ℝ := (inhomogeneousInitialENorm F).toReal
  have hε_pos : 0 < ε := ENNReal.toReal_pos hF_pos.ne' hF_ne_top
  have hε_lt : ε < ε₀ :=
    ((ENNReal.toReal_lt_toReal hF_ne_top ENNReal.ofReal_ne_top).2 hF_lt).trans_eq
      (ENNReal.toReal_ofReal hε₀.le)
  obtain ⟨hT_pos, f, hf_sol, hf_uniq, hf_bd⟩ :=
    hsolve F ε hF_meas hε_pos hε_lt (ENNReal.ofReal_toReal hF_ne_top).ge
  refine ⟨hε_pos, hε_lt, hT_pos, f, hf_sol, hf_uniq, hf_bd, fun t ht ↦ ?_⟩
  have ht_bound := hf_bd t ht; rw [inhomogeneousSolutionENorm_def] at ht_bound
  have h3_le := le_add_self.trans ht_bound
  have h1t_pos : 0 < 1 + t := by linarith [ht.1]
  have hprod_one : (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add h1t_pos, neg_add_cancel, Real.rpow_zero]
  have hmul : ENNReal.ofReal ((1 + t) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
      eLpNorm (fun x ↦
        eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * f t x ξ) 1 brillouinMeasure) 2 volume) ≤
      ENNReal.ofReal ((1 + t) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (C₀ * ε) := by gcongr
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1t_pos.le _), hprod_one,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1t_pos.le _),
    mul_comm ((1 + t) ^ (-(1 / 2 : ℝ)))] at hmul

/-- Non-vacuity of the small-data regime for Theorem 9 (`arXiv:2606.01358v1`, Section 8.1) on
arbitrarily long lifespans $T \ge T_0$, proved unconditionally under standard Lean axioms. -/
theorem exists_xiang_inhomogeneous_lwp_witness
    {ε₁ T₀ : ℝ} (hε₁ : 0 < ε₁) (hT₀ : 0 < T₀) :
    ∃ (T : ℝ) (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ),
      T₀ ≤ T ∧ (∀ x ξ, 0 ≤ F x ξ) ∧ 0 < inhomogeneousInitialENorm F ∧
        inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε₁ ∧ IsInhomogeneousFputSolutionOn F f T ∧
        ∀ t ∈ Icc 0 T, inhomogeneousSolutionENorm f t < ⊤ := by
  obtain ⟨ε₀, c₀, _, hε₀, hc₀, _, hsurvey⟩ := xiang_inhomogeneous_lwp_survey
  set ε_t : ℝ := min (min (ε₀ / 2) ε₁) ((T₀ / c₀) ^ (-(1 / 4 : ℝ)))
  have hε_t_pos : 0 < ε_t :=
    lt_min (lt_min (half_pos hε₀) hε₁) (Real.rpow_pos_of_pos (div_pos hT₀ hc₀) _)
  obtain ⟨F, hF_meas, hF_nn, hF_pos, hF_le⟩ := exists_pos_inhomogeneousInitialENorm_le hε_t_pos
  have hF_lt_ε₀ : inhomogeneousInitialENorm F < ENNReal.ofReal ε₀ :=
    hF_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε₀).2
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀)))
  obtain ⟨hε_pos, _, _, f, hf_sol, _, hf_bd, _⟩ := hsurvey F hF_meas hF_pos hF_lt_ε₀
  set ε := (inhomogeneousInitialENorm F).toReal; set T := c₀ * ε ^ (-4 : ℝ)
  have hε_le_rpow : ε ≤ (T₀ / c₀) ^ (-(1 / 4 : ℝ)) :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hF_le).trans_eq
      (ENNReal.toReal_ofReal hε_t_pos.le)).trans (min_le_right _ _)
  have hT_ge : T₀ ≤ T := by
    have hpow := Real.rpow_le_rpow_of_nonpos hε_pos hε_le_rpow (by norm_num : (-4 : ℝ) ≤ 0)
    have h1 : ((T₀ / c₀) ^ (-(1 / 4 : ℝ))) ^ (-4 : ℝ) = T₀ / c₀ := by
      rw [← Real.rpow_mul (div_pos hT₀ hc₀).le]; norm_num
    calc T₀ = c₀ * ((T₀ / c₀) ^ (-(1 / 4 : ℝ))) ^ (-4 : ℝ) := by
            rw [h1, mul_div_cancel₀ T₀ hc₀.ne']
      _ ≤ T := mul_le_mul_of_nonneg_left hpow hc₀.le
  exact ⟨T, F, f, hT_ge, hF_nn, hF_pos,
    hF_le.trans (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _))), hf_sol,
    fun t ht ↦ (hf_bd t ht).trans_lt ENNReal.ofReal_lt_top⟩

end XiangSurveyTheorem

end Papers.arxiv_2606_01358
