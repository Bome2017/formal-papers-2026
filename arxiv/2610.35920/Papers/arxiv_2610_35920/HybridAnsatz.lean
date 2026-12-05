module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Yang Eng, "Geometric priors for
   single-patch neural Calabi--Yau metrics on the quintic: a conservative fixed-$ψ$ Ablation
   study", arXiv:2610.35920, https://arxiv.org/abs/2610.35920, DOI:
   https://doi.org/10.1088/2632-2153/ae7494. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: D Yang Eng
- Title: "Geometric priors for single-patch neural Calabi-Yau metrics on the quintic:
  a conservative fixed-ψ Ablation study"
- Source: arXiv:2610.35920 (v1), https://arxiv.org/abs/2610.35920
  (2026 Mach. Learn.: Sci. Technol. 7 035049, DOI: 10.1088/2632-2153/ae7494)
- Copyright (c) 2026 D Yang Eng. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: the source work is provided "as is" without warranties of
  any kind, as set out in Section 5 of CC BY 4.0.
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from
  the mathematical formulations in the source paper.
- Non-endorsement notice: nothing in this adaptation implies endorsement by the
  original author or licensor.
-/

public import Papers.arxiv_2610_35920.MetricBaselines
public import Papers.arxiv_2610_35920.SectionAnsatz

import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Section-Hybrid Potential Ansatz, Projective Gauge Dichotomy, and Identity-Section Benchmark

Formalization under standard Lean axioms of the Section-Hybrid Kähler potential ansatz, its
Fubini–Study/SIREN specialization, Kähler Hessian additivity and open positivity, the projective
chart-transition dichotomy between rank-one projective features and raw homogeneous coordinates,
end-to-end smooth quintic cloud diagnostics, and the exact untrained degree-three identity-matrix
($k = 3$, $H = I$) Monge–Ampère benchmark on the Fermat quintic $X_0$ from D Yang Eng, *Geometric
priors for single-patch neural Calabi–Yau metrics on the quintic: a conservative fixed-$\psi$
Ablation study* (`arXiv:2610.35920v1`):

1. **Section-Hybrid ansatz, Fubini–Study bridge, Hessian additivity, and positivity**: defines
   `hybridPotential`, `ablationHybridPotential` ($\varepsilon = 0.1$), `affineHybridPotential`, and
   `ablationAffineHybridPotential`, identifies `sectionPotential` at $k = 1, H = I$ with
   $\log \|z\|^2$ and `sirenPotential` with `hybridPotential 1 1`, and proves Kähler Hessian
   additivity, Hermitian/Kähler symmetries, open-neighborhood positivity for
   $|\varepsilon| < \delta$, and positivity failure at `fermatPointA` for smooth SIREN outputs at
   $\varepsilon = 0.1$.
2. **Projective-feature chart covariance vs raw-coordinate gauge failure**: proves that
   `g ∘ projectiveRankOne` preserves $K_{\mathrm{hyb}}(\lambda z) = K_{\mathrm{hyb}}(z) +
   2 k \log |\lambda|$ and holomorphic chart-transition covariance of `complexHessian`, whereas
   `rawZeroReSq` violates chart covariance at `fermatPointA` for every $\varepsilon \neq 0$.
3. **Smooth quintic cloud diagnostics and exact $k = 3, H = I$ Fermat benchmark**: proves joint
   positivity, chart-elimination independence, dominant-gradient agreement, weighted AM–GM bounds,
   and zero-loss equivalences for smooth $\psi^5 \neq 1$ and invertible $A$, computes exact
   $k = 3, H = I$ densities `675 / 64` and `441 / 32` at `fermatPointA` and `fermatPointB`, and
   deduces `0 < sigmaPercent`, `0 < ablationPotentialLoss`, and `kappa < weightedMean` on
   `fermatTwoPointSample` for arbitrary positive weights.

## Main declarations

All declarations reside in `Papers.arxiv_2610_35920`:

- `hybridPotential`, `ablationHybridPotential`, `affineHybridPotential`,
  `ablationAffineHybridPotential`, `sectionQuadForm_degree_one_id_eq_homogNormSq`,
  `sectionPotential_degree_one_id_eq_log_homogNormSq`,
  `sirenPotential_eq_hybridPotential_degree_one_id`,
  `affineSirenPotential_eq_affineHybridPotential_degree_one_id`,
  `complexHessian_affineHybridPotential`, `complexHessian_ablationAffineHybridPotential`,
  `complexHessian_affineHybridPotential_isHermitian`,
  `complexHessian_affineHybridPotential_wirtDel_comm`, `exists_pos_affineHybridPotential_posDef`,
  `exists_ablationAffineHybridPotential_not_posDef_fermatPointA`
- `hybridPotential_comp_projectiveRankOne_smul`,
  `hybridPotential_comp_projectiveRankOne_smul_of_posDef`,
  `complexHessian_affineHybridPotential_projectiveRankOne_chartTransition`, `rawZeroReSq`,
  `contDiff_rawZeroReSq`, `affineLift_zero_fermatPointA_one`,
  `dworkQuinticEval_zero_affineLift_fermatPointA`,
  `complexHessian_affineHybridPotential_rawZeroReSq_chartTransition_ne`,
  `complexHessian_ablationAffineHybridPotential_rawZeroReSq_chartTransition_ne`
- `sectionPure_cloud_diagnostics`, `potentialEta_degree_three_id_fermatPointA`,
  `potentialEta_degree_three_id_fermatPointB`, `fermatTwoPointSample`,
  `fermat_degree_three_id_dispersion_pos`

## Source correspondence

- `\label{sec:methodology}` and `\label{sec:metric-density}` (`methodology_section.tex`, Sections
  3.3–3.5): `hybridPotential`, `ablationHybridPotential`, `affineHybridPotential`,
  `ablationAffineHybridPotential`, `sectionPotential_degree_one_id_eq_log_homogNormSq`,
  `sirenPotential_eq_hybridPotential_degree_one_id`, `complexHessian_affineHybridPotential`,
  `exists_pos_affineHybridPotential_posDef`,
  `exists_ablationAffineHybridPotential_not_posDef_fermatPointA`,
  `hybridPotential_comp_projectiveRankOne_smul_of_posDef`,
  `complexHessian_affineHybridPotential_projectiveRankOne_chartTransition`,
  `complexHessian_affineHybridPotential_rawZeroReSq_chartTransition_ne`,
  `sectionPure_cloud_diagnostics`.
- `\label{sec:results}`, `\label{tab:hybrid-pathology}`,
  `\label{sec:results-supplementary-controls}`, `\label{tab:supplementary-controls}`, and
  `\label{tab:anchors-learned-families}` (`results_section.tex`, Sections 4.4–4.5):
  `potentialEta_degree_three_id_fermatPointA`, `potentialEta_degree_three_id_fermatPointB`,
  `fermatTwoPointSample`, `fermat_degree_three_id_dispersion_pos`.
- `\label{sec:discussion}` (`discussion_section.tex`, Sections 5.1–5.2):
  `sectionPure_cloud_diagnostics`,
  `complexHessian_affineHybridPotential_projectiveRankOne_chartTransition`,
  `complexHessian_affineHybridPotential_rawZeroReSq_chartTransition_ne`,
  `fermat_degree_three_id_dispersion_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2610_35920

open Finset Matrix Topology
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Elementwise

section Helpers

private lemma homogExponents_eq_map_finAntidiagonal (k : ℕ) :
    homogExponents k =
      (Finset.finAntidiagonal 5 k).map Finsupp.equivFunOnFinite.symm.toEmbedding := by
  ext α
  simp only [mem_homogExponents_iff, Finset.mem_map, Finset.mem_finAntidiagonal,
    Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨Finsupp.equivFunOnFinite α, h, Finsupp.equivFunOnFinite.symm_apply_apply α⟩,
    by rintro ⟨e, he, rfl⟩; exact he⟩

private lemma sum_homogExponents_eq_finAntidiagonal {M : Type*} [AddCommMonoid M] (k : ℕ)
    (F : (Fin 5 → ℕ) → M) :
    (∑ α ∈ homogExponents k, F (fun i ↦ α i)) = ∑ e ∈ Finset.finAntidiagonal 5 k, F e := by
  rw [homogExponents_eq_map_finAntidiagonal, Finset.sum_map]; rfl

private lemma dotProduct_intCast_homogExponents {k : ℕ} {u v : homogExponents k → ℂ}
    {uZ vZ : (Fin 5 → ℕ) → ℤ} (hu : ∀ α, u α = (uZ (fun i ↦ α.1 i) : ℂ))
    (hv : ∀ α, v α = (vZ (fun i ↦ α.1 i) : ℂ)) :
    star u ⬝ᵥ v = ((∑ e ∈ Finset.finAntidiagonal 5 k, uZ e * vZ e : ℤ) : ℂ) := by
  rw [dotProduct]
  have hterm (α : homogExponents k) :
      star u α * v α = ((uZ (fun i ↦ α.1 i) * vZ (fun i ↦ α.1 i) : ℤ) : ℂ) := by
    rw [Pi.star_apply, hu, hv, star_intCast, Int.cast_mul]
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α,
    Finset.sum_coe_sort (homogExponents k)
      (fun α ↦ ((uZ (fun i ↦ α i) * vZ (fun i ↦ α i) : ℤ) : ℂ)),
    sum_homogExponents_eq_finAntidiagonal k (fun e ↦ ((uZ e * vZ e : ℤ) : ℂ)), ← Int.cast_sum]

private def intMonom (w : Fin 4 → ℤ) (e : Fin 5 → ℕ) : ℤ := ∏ j : Fin 4, w j ^ e j.succ

private def intSectionDeriv (w : Fin 4 → ℤ) (a : Fin 4) (e : Fin 5 → ℕ) : ℤ :=
  if e a.succ = 0 then 0
  else (e a.succ : ℤ) * w a ^ (e a.succ - 1) * ∏ j ∈ Finset.univ.erase a, w j ^ e j.succ

private def intSectionQuad (k : ℕ) (w : Fin 4 → ℤ) : ℤ :=
  ∑ e ∈ Finset.finAntidiagonal 5 k, intMonom w e ^ 2

private def intHessNum (k : ℕ) (w : Fin 4 → ℤ) (a b : Fin 4) : ℤ :=
  intSectionQuad k w *
      (∑ e ∈ Finset.finAntidiagonal 5 k, intSectionDeriv w b e * intSectionDeriv w a e) -
    (∑ e ∈ Finset.finAntidiagonal 5 k, intMonom w e * intSectionDeriv w a e) *
      (∑ e ∈ Finset.finAntidiagonal 5 k, intSectionDeriv w b e * intMonom w e)

private lemma complexHessian_affineSectionPotential_one_intCast (k : ℕ) (w : Fin 4 → ℤ)
    (a b : Fin 4) :
    complexHessian
        (affineSectionPotential 0 (1 : Matrix (homogExponents k) (homogExponents k) ℂ))
        (fun j ↦ (w j : ℂ)) a b =
      (intHessNum k w a b : ℂ) / (intSectionQuad k w : ℂ) ^ 2 := by
  let wC : Fin 4 → ℂ := fun j ↦ (w j : ℂ)
  have hsucc (j : Fin 4) : (0 : Fin 5).succAbove j = j.succ := rfl
  have hmon (α : Fin 5 →₀ ℕ) :
      monomialSection α (affineLift 0 wC) = (intMonom w (fun i ↦ α i) : ℂ) := by
    rw [monomialSection_affineLift]; simp [wC, intMonom, hsucc]
  have hsec (α : homogExponents k) :
      sectionVec k (affineLift 0 wC) α = (intMonom w (fun i ↦ α.1 i) : ℂ) := by
    rw [sectionVec_apply, hmon]
  have hder (c : Fin 4) (α : homogExponents k) :
      affineSectionDeriv 0 k wC c α = (intSectionDeriv w c (fun i ↦ α.1 i) : ℂ) := by
    rw [affineSectionDeriv_eq]; simp only [hsucc, intSectionDeriv]; split_ifs <;> simp [wC]
  have hquad :
      sectionQuadForm (1 : Matrix (homogExponents k) (homogExponents k) ℂ) (affineLift 0 wC) =
        (intSectionQuad k w : ℝ) := by
    rw [sectionQuadForm_one_eq_sum_norm_pow]
    have hterm (α : Fin 5 →₀ ℕ) :
        ‖monomialSection α (affineLift 0 wC)‖ ^ 2 = ((intMonom w (fun i ↦ α i) ^ 2 : ℤ) : ℝ) := by
      rw [hmon, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs, Int.cast_pow]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α,
      sum_homogExponents_eq_finAntidiagonal k (fun e ↦ ((intMonom w e ^ 2 : ℤ) : ℝ)),
      ← Int.cast_sum]
    rfl
  rw [complexHessian_affineSectionPotential_apply 0 Matrix.PosDef.one wC a b,
    Matrix.one_mulVec, Matrix.one_mulVec, hquad, Complex.ofReal_intCast,
    dotProduct_intCast_homogExponents (hder b) (hder a),
    dotProduct_intCast_homogExponents hsec (hder a),
    dotProduct_intCast_homogExponents (hder b) hsec]
  simp only [intHessNum, Int.cast_sub, Int.cast_mul]

private lemma complexHessian_degree_three_id_fermatPointA_succ (a b : Fin 3) :
    complexHessian
        (affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ))
        fermatPointA a.succ b.succ =
      if a = b then (3 / 4 : ℂ) else 0 := by
  let wA : Fin 4 → ℤ := ![-1, 0, 0, 0]
  have hwA : fermatPointA = fun j ↦ (wA j : ℂ) := by
    ext j; fin_cases j <;> simp [fermatPointA_def, wA]
  have hq : intSectionQuad 3 wA = 4 := by decide
  have hnum : intHessNum 3 wA a.succ b.succ = if a = b then 12 else 0 := by
    fin_cases a <;> fin_cases b <;> decide
  rw [hwA, complexHessian_affineSectionPotential_one_intCast, hq, hnum]; split_ifs <;> norm_num

private lemma hasFDerivAt_comp_re_coord_local {n : ℕ} {g : ℝ → ℝ} {g' : ℝ} {u : Fin n → ℂ}
    (k : Fin n) (hg : HasDerivAt g g' (u k).re) :
    HasFDerivAt (fun v : Fin n → ℂ ↦ g (v k).re)
      (g' • (Complex.reCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k))) u := by
  let L : (Fin n → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)
  refine (hg.hasFDerivAt.comp u L.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma complexHessian_comp_re_coord_apply {n : ℕ} {g g₁ : ℝ → ℝ} {g'' : ℝ}
    (k : Fin n) (w : Fin n → ℂ) (hg₁ : ∀ t : ℝ, HasDerivAt g (g₁ t) t)
    (hg₂ : HasDerivAt g₁ g'' (w k).re) (i j : Fin n) :
    complexHessian (fun u : Fin n → ℂ ↦ g (u k).re) w i j =
      if i = k ∧ j = k then ((g'' / 4 : ℝ) : ℂ) else 0 := by
  let φ : (Fin n → ℂ) → ℝ := fun u ↦ g (u k).re
  have hdelBar : (fun u : Fin n → ℂ ↦ TauCeti.wirtDelBar (fun y ↦ (φ y : ℂ)) u j) =
      fun u ↦ if j = k then (2⁻¹ : ℂ) * (g₁ (u k).re : ℂ) else 0 := by
    ext u
    have hfd := hasFDerivAt_comp_re_coord_local k (hg₁ (u k).re)
    have hd : DifferentiableAt ℝ φ u := hfd.differentiableAt
    rw [TauCeti.wirtDelBar_def, TauCeti.fderiv_ofReal_apply hd, TauCeti.fderiv_ofReal_apply hd,
      hfd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, TauCeti.stdReVec_apply,
      TauCeti.stdImVec_apply]
    by_cases hkj : k = j
    · subst j; simp [smul_eq_mul]
    · rw [ite_eq_right (Ne.symm hkj)]; simp [hkj]
  rw [complexHessian_apply]
  change TauCeti.wirtDel (fun u : Fin n → ℂ ↦ TauCeti.wirtDelBar (fun y ↦ (φ y : ℂ)) u j) w i = _
  rw [hdelBar]
  by_cases hjk : j = k
  · subst j
    simp only [↓reduceIte, and_true]
    have hfd := hasFDerivAt_comp_re_coord_local k hg₂
    have hd : DifferentiableAt ℝ (fun u : Fin n → ℂ ↦ g₁ (u k).re) w := hfd.differentiableAt
    have hdC : DifferentiableAt ℝ (fun u : Fin n → ℂ ↦ (g₁ (u k).re : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w hd
    rw [show (fun u : Fin n → ℂ ↦ (2⁻¹ : ℂ) * (g₁ (u k).re : ℂ)) =
        fun u ↦ (2⁻¹ : ℂ) • (g₁ (u k).re : ℂ) from rfl,
      TauCeti.wirtDel_const_smul (2⁻¹ : ℂ) hdC i,
      TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hd, TauCeti.fderiv_ofReal_apply hd,
      hfd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, TauCeti.stdReVec_apply,
      TauCeti.stdImVec_apply]
    by_cases hki : k = i
    · subst i; simp [smul_eq_mul]; ring
    · rw [ite_eq_right (Ne.symm hki)]; simp [hki]
  · simp [hjk]

private lemma tangentJacobian_zero_apply (g : Fin 4 → ℂ) (i : Fin 4) (b : Fin 3) :
    tangentJacobian g 0 i b =
      if i = 0 then -g b.succ / g 0 else if i = b.succ then 1 else 0 := by
  refine Fin.succAboveCases 0 ?_ (fun c ↦ ?_) i
  · simp [tangentJacobian_apply]
  · rw [tangentJacobian_apply, Fin.insertNth_apply_succAbove]; simp [Pi.single_apply, eq_comm]

end Helpers

/-! ### 1. Section-Hybrid Ansatz, Fubini–Study Bridge, Hessian Additivity, and Positivity -/

section SectionHybridAnsatz

/-- Ambient Section-Hybrid Kähler potential `K_hyb(z) = sectionPotential H z + ε * f z`. -/
noncomputable def hybridPotential (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (z : Fin 5 → ℂ) : ℝ := sectionPotential H z + ε * f z

/-- Definitional unfolding of `hybridPotential`. -/
theorem hybridPotential_def (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (z : Fin 5 → ℂ) : hybridPotential ε H f z = sectionPotential H z + ε * f z := rfl

@[simp, grind =] theorem hybridPotential_zero_left {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ) (z : Fin 5 → ℂ) :
    hybridPotential 0 H f z = sectionPotential H z := by simp [hybridPotential_def]

@[simp, grind =] theorem hybridPotential_zero_right (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (z : Fin 5 → ℂ) :
    hybridPotential ε H 0 z = sectionPotential H z := by simp [hybridPotential_def]

/-- The archived Section-Hybrid potential `K_sec(z) + (1 / 10) * f(z)` (`ε = 0.1`). -/
noncomputable def ablationHybridPotential {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (z : Fin 5 → ℂ) : ℝ := hybridPotential (1 / 10) H f z

/-- Definitional unfolding of `ablationHybridPotential`. -/
theorem ablationHybridPotential_def {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (z : Fin 5 → ℂ) : ablationHybridPotential H f z = hybridPotential (1 / 10) H f z := rfl

@[simp, grind =] theorem ablationHybridPotential_zero {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (z : Fin 5 → ℂ) :
    ablationHybridPotential H 0 z = sectionPotential H z := by simp [ablationHybridPotential_def]

/-- Local representation `w ↦ hybridPotential ε H f (affineLift i₀ w)` in affine chart `i₀`. -/
noncomputable def affineHybridPotential (i₀ : Fin 5) (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (w : Fin 4 → ℂ) : ℝ := hybridPotential ε H f (affineLift i₀ w)

/-- Definitional unfolding of `affineHybridPotential`. -/
theorem affineHybridPotential_def (i₀ : Fin 5) (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (w : Fin 4 → ℂ) : affineHybridPotential i₀ ε H f w = hybridPotential ε H f (affineLift i₀ w) :=
  rfl

@[simp, grind =] theorem affineHybridPotential_zero_left (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (w : Fin 4 → ℂ) : affineHybridPotential i₀ 0 H f w = affineSectionPotential i₀ H w := by
  rw [affineHybridPotential_def, hybridPotential_zero_left, ← affineSectionPotential_def]

@[simp, grind =] theorem affineHybridPotential_zero_right (i₀ : Fin 5) (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (w : Fin 4 → ℂ) :
    affineHybridPotential i₀ ε H 0 w = affineSectionPotential i₀ H w := by
  rw [affineHybridPotential_def, hybridPotential_zero_right, ← affineSectionPotential_def]

/-- Local affine-chart representation of the archived Section-Hybrid potential (`ε = 1 / 10`). -/
noncomputable def ablationAffineHybridPotential (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ)
    (w : Fin 4 → ℂ) : ℝ := affineHybridPotential i₀ (1 / 10) H f w

/-- Definitional unfolding of `ablationAffineHybridPotential`. -/
theorem ablationAffineHybridPotential_def (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ) (w : Fin 4 → ℂ) :
    ablationAffineHybridPotential i₀ H f w = affineHybridPotential i₀ (1 / 10) H f w := rfl

@[simp, grind =] theorem ablationAffineHybridPotential_zero (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (w : Fin 4 → ℂ) :
    ablationAffineHybridPotential i₀ H 0 w = affineSectionPotential i₀ H w := by
  rw [ablationAffineHybridPotential_def, affineHybridPotential_zero_right]

private lemma homogExponents_one_eq_image_single :
    homogExponents 1 = (Finset.univ : Finset (Fin 5)).image (fun i ↦ Finsupp.single i 1) := by
  ext α; rw [mem_homogExponents_iff, Finset.mem_image]
  refine ⟨fun hsum ↦ ?_, by rintro ⟨i, -, rfl⟩; simp⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, α i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin 5, α j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
    omega
  have hsplit : α i + ∑ j ∈ Finset.univ.erase i, α j = 1 := by
    rwa [Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
  have hai : α i = 1 := by omega
  have hrest : ∀ j ∈ Finset.univ.erase i, α j = 0 := Finset.sum_eq_zero_iff.mp (by omega)
  refine ⟨i, Finset.mem_univ i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst j; simp [hai]
  · rw [hrest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), Finsupp.single_eq_of_ne hji]

/-- At degree `k = 1` with `H = 1`, `sectionQuadForm 1 z` coincides with `homogNormSq z`. -/
theorem sectionQuadForm_degree_one_id_eq_homogNormSq (z : Fin 5 → ℂ) :
    sectionQuadForm (1 : Matrix (homogExponents 1) (homogExponents 1) ℂ) z = homogNormSq z := by
  rw [sectionQuadForm_one_eq_sum_norm_pow, homogExponents_one_eq_image_single,
    Finset.sum_image (fun i _ j _ hij ↦ Finsupp.single_left_injective one_ne_zero hij),
    homogNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [monomialSection_single, pow_one]

/-- **Fubini–Study specialization of `sectionPotential`**: at `k = 1, H = 1`,
`sectionPotential 1 z = log ‖z‖²`. -/
theorem sectionPotential_degree_one_id_eq_log_homogNormSq (z : Fin 5 → ℂ) :
    sectionPotential (1 : Matrix (homogExponents 1) (homogExponents 1) ℂ) z =
      Real.log (homogNormSq z) := by
  rw [sectionPotential_def, sectionQuadForm_degree_one_id_eq_homogNormSq]

/-- **SIREN / `cymetric` Fubini–Study bridge**: `sirenPotential f` is the `k = 1, H = 1, ε = 1`
instance of `hybridPotential`. -/
theorem sirenPotential_eq_hybridPotential_degree_one_id (f : (Fin 5 → ℂ) → ℝ) (z : Fin 5 → ℂ) :
    sirenPotential f z =
      hybridPotential 1 (1 : Matrix (homogExponents 1) (homogExponents 1) ℂ) f z := by
  rw [sirenPotential_def, hybridPotential_def, sectionPotential_degree_one_id_eq_log_homogNormSq,
    one_mul]

/-- Affine-chart specialization of `sirenPotential_eq_hybridPotential_degree_one_id`. -/
theorem affineSirenPotential_eq_affineHybridPotential_degree_one_id (i₀ : Fin 5)
    (f : (Fin 5 → ℂ) → ℝ) (w : Fin 4 → ℂ) :
    affineSirenPotential i₀ f w =
      affineHybridPotential i₀ 1 (1 : Matrix (homogExponents 1) (homogExponents 1) ℂ) f w := by
  rw [affineSirenPotential_def, affineHybridPotential_def,
    sirenPotential_eq_hybridPotential_degree_one_id]

private lemma affineHybridPotential_eq_add (i₀ : Fin 5) (ε : ℝ) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (f : (Fin 5 → ℂ) → ℝ) :
    affineHybridPotential i₀ ε H f =
      fun u ↦ affineSectionPotential i₀ H u + ε * f (affineLift i₀ u) :=
  funext fun u ↦ by rw [affineHybridPotential_def, hybridPotential_def, affineSectionPotential_def]

/-- **Kähler Hessian additivity of `affineHybridPotential`**: for `H.PosDef` and a `C²` local neural
correction `u ↦ f (affineLift i₀ u)` at `w`,
`g^{hyb}_{i j̄}(w) = g^{sec}_{i j̄}(w) + ε ∂_i ∂_{j̄} f(affineLift i₀ w)`. -/
theorem complexHessian_affineHybridPotential {i₀ : Fin 5} (ε : ℝ) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 2 (fun u ↦ f (affineLift i₀ u)) w) :
    complexHessian (affineHybridPotential i₀ ε H f) w =
      complexHessian (affineSectionPotential i₀ H) w +
        (ε : ℂ) • complexHessian (fun u ↦ f (affineLift i₀ u)) w := by
  have hsec : ContDiffAt ℝ 2 (affineSectionPotential i₀ H) w :=
    (contDiffAt_affineSectionPotential hH w).of_le (by simp)
  rw [affineHybridPotential_eq_add, complexHessian_add hsec (contDiffAt_const.mul hf),
    complexHessian_const_smul ε hf]

/-- Kähler Hessian additivity for `ablationAffineHybridPotential` (`ε = 1 / 10`). -/
theorem complexHessian_ablationAffineHybridPotential {i₀ : Fin 5} {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 2 (fun u ↦ f (affineLift i₀ u)) w) :
    complexHessian (ablationAffineHybridPotential i₀ H f) w =
      complexHessian (affineSectionPotential i₀ H) w +
        ((1 / 10 : ℝ) : ℂ) • complexHessian (fun u ↦ f (affineLift i₀ u)) w := by
  rw [funext (ablationAffineHybridPotential_def i₀ H f)]
  exact complexHessian_affineHybridPotential (1 / 10) hH hf

/-- For `H.PosDef` and a `C²` local correction `u ↦ f (affineLift i₀ u)` at `w`,
`complexHessian (affineHybridPotential i₀ ε H f) w` is Hermitian. -/
theorem complexHessian_affineHybridPotential_isHermitian {i₀ : Fin 5} (ε : ℝ) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 2 (fun u ↦ f (affineLift i₀ u)) w) :
    (complexHessian (affineHybridPotential i₀ ε H f) w).IsHermitian := by
  have hK : ContDiffAt ℝ 2 (affineHybridPotential i₀ ε H f) w := by
    rw [affineHybridPotential_eq_add]
    exact ((contDiffAt_affineSectionPotential hH w).of_le (by simp)).add (contDiffAt_const.mul hf)
  exact complexHessian_isHermitian hK

/-- **Kähler closure symmetry** of `affineHybridPotential` under `C³` local regularity. -/
theorem complexHessian_affineHybridPotential_wirtDel_comm {i₀ : Fin 5} (ε : ℝ) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 3 (fun u ↦ f (affineLift i₀ u)) w) (i j l : Fin 4) :
    TauCeti.wirtDel (fun u ↦ complexHessian (affineHybridPotential i₀ ε H f) u i j) w l =
      TauCeti.wirtDel (fun u ↦ complexHessian (affineHybridPotential i₀ ε H f) u l j) w i := by
  have hK : ContDiffAt ℝ 3 (affineHybridPotential i₀ ε H f) w := by
    rw [affineHybridPotential_eq_add]
    exact ((contDiffAt_affineSectionPotential hH w).of_le (by simp)).add (contDiffAt_const.mul hf)
  exact complexHessian_wirtDel_comm hK i j l

/-- **Openness of Kähler positivity for `affineHybridPotential`**: for `1 ≤ k`, `H.PosDef`, and a
`C²` local correction `u ↦ f (affineLift i₀ u)`, all `|ε| < δ` preserve positive definiteness. -/
theorem exists_pos_affineHybridPotential_posDef (i₀ : Fin 5) {k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {f : (Fin 5 → ℂ) → ℝ} {w : Fin 4 → ℂ}
    (hf : ContDiffAt ℝ 2 (fun u ↦ f (affineLift i₀ u)) w) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → (complexHessian (affineHybridPotential i₀ ε H f) w).PosDef := by
  let φ : (Fin 4 → ℂ) → ℝ := fun u ↦ f (affineLift i₀ u)
  obtain ⟨η, hη, hopen⟩ :=
    TauCeti.exists_posDef_of_norm_sub_lt (complexHessian_affineSectionPotential_posDef i₀ hk hH w)
  refine ⟨η / (‖complexHessian φ w‖ + 1), div_pos hη (by positivity), fun ε hε ↦ ?_⟩
  refine hopen _ (complexHessian_affineHybridPotential_isHermitian ε hH hf) ?_
  rw [complexHessian_affineHybridPotential ε hH hf, add_sub_cancel_left, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  have hlt : |ε| * (‖complexHessian φ w‖ + 1) < η := (lt_div_iff₀ (by positivity)).mp hε
  nlinarith [abs_nonneg ε, norm_nonneg (complexHessian φ w)]

/-- **Failure of Kähler positivity for `ablationAffineHybridPotential` (`ε = 0.1, k = 3, H = 1`)
under unconstrained smooth SIREN outputs**: for every `ω₀ > 0`, there exists a `C^∞` sinusoidal
function `f` built from `sirenActivation ω₀` whose hybrid Hessian at `fermatPointA` is not `PosDef`.
-/
theorem exists_ablationAffineHybridPotential_not_posDef_fermatPointA {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∃ f : (Fin 5 → ℂ) → ℝ,
      (∃ (a b : ℝ) (j : Fin 5), f = fun z ↦ a * sirenActivation ω₀ ((z j).re + b)) ∧
      ContDiff ℝ ∞ f ∧
      ¬ (complexHessian (ablationAffineHybridPotential 0
          (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ) f) fermatPointA).PosDef := by
  let a : ℝ := 40 / ω₀ ^ 2
  let b : ℝ := Real.pi / (2 * ω₀)
  let f : (Fin 5 → ℂ) → ℝ := fun z ↦ a * sirenActivation ω₀ ((z 2).re + b)
  refine ⟨f, ⟨a, b, 2, rfl⟩, contDiff_const.mul ((contDiff_sirenActivation ω₀).comp <|
    (Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℂ) 2)).add contDiff_const), ?_⟩
  intro hPos
  let g : ℝ → ℝ := fun t ↦ a * Real.cos (ω₀ * t)
  let g₁ : ℝ → ℝ := fun t ↦ -(a * ω₀) * Real.sin (ω₀ * t)
  let φ : (Fin 4 → ℂ) → ℝ := fun u ↦ f (affineLift 0 u)
  have hφ_eq : φ = fun u ↦ g (u 1).re := by
    ext u
    have hlift : affineLift 0 u 2 = u 1 := affineLift_succAbove 0 u 1
    have hphase : ω₀ * ((u 1).re + b) = ω₀ * (u 1).re + Real.pi / 2 := by
      dsimp only [b]; field_simp [hω₀.ne']
    simp only [φ, f, g, hlift, sirenActivation_def, hphase, Real.sin_add_pi_div_two]
  have hg1 (t : ℝ) : HasDerivAt g (g₁ t) t :=
    (((hasDerivAt_id' t).const_mul ω₀).cos.const_mul a).congr_deriv (by ring)
  have hg2 : HasDerivAt g₁ (-(a * ω₀ ^ 2) * Real.cos (ω₀ * (fermatPointA 1).re))
      (fermatPointA 1).re :=
    (((hasDerivAt_id' (fermatPointA 1).re).const_mul ω₀).sin.const_mul
      (-(a * ω₀))).congr_deriv (by ring)
  have hφ_hess : complexHessian φ fermatPointA 1 1 = -10 := by
    have hfA1 : fermatPointA 1 = 0 := by rw [fermatPointA_def]; simp
    have ha_mul : a * ω₀ ^ 2 = 40 := by dsimp only [a]; field_simp [hω₀.ne']
    rw [hφ_eq, complexHessian_comp_re_coord_apply 1 fermatPointA hg1 hg2 1 1, hfA1, ha_mul]
    simp only [and_self, ↓reduceIte, Complex.zero_re, mul_zero, Real.cos_zero, mul_one]; norm_num
  have hφ_c2 : ContDiffAt ℝ 2 φ fermatPointA := by
    rw [hφ_eq]
    exact (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).comp
      (Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℂ) 1))).of_le
      (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hsec_hess : complexHessian
      (affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ))
      fermatPointA 1 1 = (3 / 4 : ℂ) := by
    simpa using complexHessian_degree_three_id_fermatPointA_succ 0 0
  have hpos_diag := (Complex.pos_iff.mp (hPos.diag_pos (i := 1))).1
  rw [complexHessian_ablationAffineHybridPotential Matrix.PosDef.one hφ_c2, Matrix.add_apply,
    Matrix.smul_apply, hsec_hess, hφ_hess] at hpos_diag
  norm_num at hpos_diag

end SectionHybridAnsatz

/-! ### 2. Projective-Feature Hybrid Covariance vs Raw-Coordinate Gauge Failure -/

section ProjectiveGaugeDichotomy

/-- **Projective rescaling law for projective-feature Section-Hybrid potentials**: when the neural
correction factors as `g ∘ projectiveRankOne`, `hybridPotential` transforms with `(2 * k) * log ‖c‖`
whenever `c ≠ 0` and `0 < sectionQuadForm H z`. -/
theorem hybridPotential_comp_projectiveRankOne_smul (ε : ℝ) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (g : Matrix (Fin 5) (Fin 5) ℂ → ℝ)
    {c : ℂ} (hc : c ≠ 0) {z : Fin 5 → ℂ} (hq : 0 < sectionQuadForm H z) :
    hybridPotential ε H (g ∘ projectiveRankOne) (c • z) =
      hybridPotential ε H (g ∘ projectiveRankOne) z + (2 * k : ℝ) * Real.log ‖c‖ := by
  rw [hybridPotential_def, hybridPotential_def, Function.comp_apply, Function.comp_apply,
    projectiveRankOne_smul hc z, sectionPotential_smul hc hq.ne']
  ring

/-- Projective rescaling law for `hybridPotential ε H (g ∘ projectiveRankOne)` when `H.PosDef`,
`c ≠ 0`, and `z ≠ 0`. -/
theorem hybridPotential_comp_projectiveRankOne_smul_of_posDef (ε : ℝ) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    (g : Matrix (Fin 5) (Fin 5) ℂ → ℝ) {c : ℂ} (hc : c ≠ 0) {z : Fin 5 → ℂ} (hz : z ≠ 0) :
    hybridPotential ε H (g ∘ projectiveRankOne) (c • z) =
      hybridPotential ε H (g ∘ projectiveRankOne) z + (2 * k : ℝ) * Real.log ‖c‖ :=
  hybridPotential_comp_projectiveRankOne_smul ε g hc (sectionQuadForm_pos hH hz)

private lemma contDiff_affineLift_complex (i₀ : Fin 5) : ContDiff ℂ ∞ (affineLift i₀) := by
  rw [contDiff_pi]; intro l; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) l
  · rw [show (fun u : Fin 4 → ℂ ↦ affineLift i₀ u i₀) = fun _ ↦ 1 from
      funext fun u ↦ affineLift_same i₀ u]
    exact contDiff_const
  · rw [show (fun u : Fin 4 → ℂ ↦ affineLift i₀ u (i₀.succAbove j)) = fun u ↦ u j from
      funext fun u ↦ affineLift_succAbove i₀ u j]
    exact contDiff_apply ℂ (fun _ : Fin 4 ↦ ℂ) j

private lemma contDiffAt_comp_projectiveRankOne_affineLift (i₀ : Fin 5)
    {g : Matrix (Fin 5) (Fin 5) ℂ → ℝ} (hg : ContDiff ℝ 2 g) (v : Fin 4 → ℂ) :
    ContDiffAt ℝ 2 (fun u ↦ (g ∘ projectiveRankOne) (affineLift i₀ u)) v := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by decide
  exact (hg.contDiffAt.comp (affineLift i₀ v)
    ((contDiffAt_projectiveRankOne (affineLift_ne_zero i₀ v)).of_le h2)).comp v
    (((contDiff_affineLift_complex i₀).restrict_scalars ℝ).of_le h2).contDiffAt

/-- **Projective chart-transition covariance of projective-feature Section-Hybrid Hessians**: on
`affineLift i₀ w i₁ ≠ 0`, for `H.PosDef` and `ContDiff ℝ 2 g`, `complexHessian` transforms by exact
holomorphic pullback `Jᵀ * complexHessian (affineHybridPotential i₁ ε H (g ∘ projectiveRankOne))
(Φ w) * J.map star`. -/
theorem complexHessian_affineHybridPotential_projectiveRankOne_chartTransition
    (i₀ i₁ : Fin 5) (ε : ℝ) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {g : Matrix (Fin 5) (Fin 5) ℂ → ℝ} (hg : ContDiff ℝ 2 g)
    {w : Fin 4 → ℂ} (hw : affineLift i₀ w i₁ ≠ 0) :
    let Φ : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u ↦ affineChartCoords i₁ (affineLift i₀ u)
    let J : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun a b ↦ fderiv ℂ Φ w (TauCeti.stdReVec b) a
    complexHessian (affineHybridPotential i₀ ε H (g ∘ projectiveRankOne)) w =
      Jᵀ * complexHessian (affineHybridPotential i₁ ε H (g ∘ projectiveRankOne)) (Φ w) *
        J.map star := by
  intro Φ J
  have hh_ne : ∀ᶠ u in nhds w, affineLift i₀ u i₁ ≠ 0 :=
    ((continuous_apply i₁).comp (contDiff_affineLift_complex i₀).continuous).continuousAt
      |>.eventually_ne hw
  have hev : (fun u ↦ (g ∘ projectiveRankOne) (affineLift i₀ u)) =ᶠ[nhds w]
      ((fun v ↦ (g ∘ projectiveRankOne) (affineLift i₁ v)) ∘ Φ) := by
    filter_upwards [hh_ne] with u hu
    simp only [Function.comp_apply, Φ]
    conv_lhs => rw [← smul_affineLift_affineChartCoords i₁ hu]
    rw [projectiveRankOne_smul hu]
  have hf₀ := contDiffAt_comp_projectiveRankOne_affineLift i₀ hg w
  have hf₁ := contDiffAt_comp_projectiveRankOne_affineLift i₁ hg (Φ w)
  have hΦ_c2 := (contDiffAt_affineChartCoords_affineLift i₀ i₁ hw).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hsec := complexHessian_affineSectionPotential_chartTransition i₀ i₁ hH hw
  dsimp only at hsec
  rw [complexHessian_affineHybridPotential ε hH hf₀, complexHessian_affineHybridPotential ε hH hf₁,
    complexHessian_congr_of_eventuallyEq hev, complexHessian_comp_holo hf₁ hΦ_c2, hsec,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Smooth quadratic readout `(Re z₀)² = (rawHomogFeatures z 0).1 ^ 2` of raw coordinates. -/
def rawZeroReSq (z : Fin 5 → ℂ) : ℝ := (rawHomogFeatures z 0).1 ^ 2

/-- Definitional unfolding of `rawZeroReSq`. -/
theorem rawZeroReSq_def (z : Fin 5 → ℂ) : rawZeroReSq z = (rawHomogFeatures z 0).1 ^ 2 := rfl

/-- `rawZeroReSq` is `ℝ`-smooth (`C^∞`) on `ℂ⁵`. -/
theorem contDiff_rawZeroReSq : ContDiff ℝ ∞ rawZeroReSq := by
  rw [show rawZeroReSq = fun z : Fin 5 → ℂ ↦ (Complex.reCLM (z 0)) ^ 2 from
    funext fun z ↦ by simp [rawZeroReSq_def]]
  exact (Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℂ) 0)).pow 2

/-- `affineLift 0 fermatPointA` has `1`-st coordinate `-1` and lies in the `U₀ ∩ U₁` overlap. -/
theorem affineLift_zero_fermatPointA_one : affineLift 0 fermatPointA 1 = -1 := by
  rw [show (1 : Fin 5) = (0 : Fin 5).succAbove 0 from rfl, affineLift_succAbove, fermatPointA_def]
  simp

/-- The homogeneous lift `affineLift 0 fermatPointA` lies on the Fermat quintic `Q_0(z) = 0`. -/
theorem dworkQuinticEval_zero_affineLift_fermatPointA :
    dworkQuinticEval 0 (affineLift 0 fermatPointA) = 0 := by
  have hz0 : affineLift 0 fermatPointA 0 ≠ 0 := by rw [affineLift_same]; exact one_ne_zero
  rw [dworkQuinticEval_eq_zero_iff_affine 0 0 hz0, affineChartCoords_affineLift]
  exact aeval_fermatPointA_dworkAffinePoly_zero

private lemma complexHessian_re_zero_sq_apply (v : Fin 4 → ℂ) (i j : Fin 4) :
    complexHessian (fun u : Fin 4 → ℂ ↦ (u 0).re ^ 2) v i j =
      if i = 0 ∧ j = 0 then (1 / 2 : ℂ) else 0 := by
  have hg1 (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
  have hg2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 (v 0).re :=
    ((hasDerivAt_id' (v 0).re).const_mul 2).congr_deriv (by ring)
  rw [complexHessian_comp_re_coord_apply 0 v hg1 hg2 i j]; split_ifs <;> norm_num

/-- **Projective gauge failure of raw-coordinate Section-Hybrid potentials on the Fermat quintic**:
for every `ε ≠ 0`, degree `k`, and `H.PosDef`, `affineHybridPotential · ε H rawZeroReSq` violates
chart-transition covariance between charts `0` and `1` at `fermatPointA`. -/
theorem complexHessian_affineHybridPotential_rawZeroReSq_chartTransition_ne {ε : ℝ} (hε : ε ≠ 0)
    {k : ℕ} {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef) :
    let Φ : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u ↦ affineChartCoords 1 (affineLift 0 u)
    let J : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun a b ↦ fderiv ℂ Φ fermatPointA (TauCeti.stdReVec b) a
    complexHessian (affineHybridPotential 0 ε H rawZeroReSq) fermatPointA ≠
      Jᵀ * complexHessian (affineHybridPotential 1 ε H rawZeroReSq) (Φ fermatPointA) *
        J.map star := by
  intro Φ J heq
  have hw : affineLift 0 fermatPointA 1 ≠ 0 := by rw [affineLift_zero_fermatPointA_one]; norm_num
  have hf₀_eq : (fun u : Fin 4 → ℂ ↦ rawZeroReSq (affineLift 0 u)) = fun _ ↦ 1 := by
    ext u; simp [rawZeroReSq_def]
  have hf₁_eq : (fun v : Fin 4 → ℂ ↦ rawZeroReSq (affineLift 1 v)) = fun v ↦ (v 0).re ^ 2 := by
    ext v
    rw [rawZeroReSq_def, rawHomogFeatures_apply,
      show (0 : Fin 5) = (1 : Fin 5).succAbove 0 from rfl, affineLift_succAbove]
  have hf₀_c2 : ContDiffAt ℝ 2 (fun u ↦ rawZeroReSq (affineLift 0 u)) fermatPointA :=
    hf₀_eq ▸ contDiffAt_const
  have hf₁_c2 : ContDiffAt ℝ 2 (fun v ↦ rawZeroReSq (affineLift 1 v)) (Φ fermatPointA) := by
    rw [hf₁_eq]
    exact (((Complex.reCLM.contDiff.comp
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℂ) 0)).pow 2).of_le
      (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hsec := complexHessian_affineSectionPotential_chartTransition 0 1 hH hw
  dsimp only at hsec
  rw [complexHessian_affineHybridPotential ε hH hf₀_c2,
    complexHessian_affineHybridPotential ε hH hf₁_c2, hf₀_eq, complexHessian_const, smul_zero,
    add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hsec] at heq
  have hzero : (ε : ℂ) • (Jᵀ * complexHessian (fun v : Fin 4 → ℂ ↦ (v 0).re ^ 2) (Φ fermatPointA) *
      J.map star) = 0 := by
    have hsub := congrArg (fun M ↦ M - complexHessian (affineSectionPotential 0 H) fermatPointA) heq
    rw [sub_self, add_sub_cancel_left, hf₁_eq] at hsub; exact hsub.symm
  have hmat0 := (smul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hε)
  have hJ00 : J 0 0 = -1 := by
    let proj0 : (Fin 4 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 0
    have hΦ0 : (fun u : Fin 4 → ℂ ↦ (u 0)⁻¹) = proj0 ∘ Φ := by
      ext u; change (u 0)⁻¹ = affineChartCoords 1 (affineLift 0 u) 0
      rw [affineChartCoords_apply, show (1 : Fin 5).succAbove 0 = 0 from rfl, affineLift_same,
        show (1 : Fin 5) = (0 : Fin 5).succAbove 0 from rfl, affineLift_succAbove, one_div]
    have hΦ_diff : DifferentiableAt ℂ Φ fermatPointA :=
      ((contDiffAt_affineChartCoords_affineLift 0 1 hw).of_le
        (by decide : (1 : ℕ∞ω) ≤ ∞)).differentiableAt one_ne_zero
    have hfA0 : fermatPointA 0 = -1 := by rw [fermatPointA_def]; simp
    have hfA0_ne : fermatPointA 0 ≠ 0 := by rw [hfA0]; norm_num
    have hfeq : proj0.comp (fderiv ℂ Φ fermatPointA) = (-(fermatPointA 0 ^ 2)⁻¹) • proj0 := by
      refine (proj0.hasFDerivAt.comp fermatPointA hΦ_diff.hasFDerivAt).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq hΦ0) |>.unique ?_
      refine ((hasDerivAt_inv hfA0_ne).hasFDerivAt.comp fermatPointA proj0.hasFDerivAt).congr_fderiv
        ?_
      ext v; simp [proj0, mul_comm]
    have happ := congrArg (fun L : (Fin 4 → ℂ) →L[ℂ] ℂ ↦ L (TauCeti.stdReVec 0)) hfeq
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, proj0,
      ContinuousLinearMap.proj_apply, TauCeti.stdReVec_apply, ↓reduceIte, smul_eq_mul, hfA0] at happ
    dsimp only [J]; rw [Matrix.of_apply, happ]; norm_num
  have hentry := congrFun (congrFun hmat0 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.zero_apply,
    complexHessian_re_zero_sq_apply] at hentry
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0] at hentry
  · simp only [and_self, ↓reduceIte, hJ00, star_neg, star_one] at hentry; norm_num at hentry
  · intro a _ ha; simp [ha]
  · intro h0; exact absurd (Finset.mem_univ 0) h0
  · intro b _ hb; simp [hb]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Chart-transition gauge failure of `ablationAffineHybridPotential` (`ε = 1 / 10`) with
`rawZeroReSq` at `fermatPointA`. -/
theorem complexHessian_ablationAffineHybridPotential_rawZeroReSq_chartTransition_ne {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef) :
    let Φ : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u ↦ affineChartCoords 1 (affineLift 0 u)
    let J : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun a b ↦ fderiv ℂ Φ fermatPointA (TauCeti.stdReVec b) a
    complexHessian (ablationAffineHybridPotential 0 H rawZeroReSq) fermatPointA ≠
      Jᵀ * complexHessian (ablationAffineHybridPotential 1 H rawZeroReSq) (Φ fermatPointA) *
        J.map star := by
  intro Φ J
  rw [funext (ablationAffineHybridPotential_def 0 H rawZeroReSq),
    funext (ablationAffineHybridPotential_def 1 H rawZeroReSq)]
  exact complexHessian_affineHybridPotential_rawZeroReSq_chartTransition_ne (by norm_num) hH

end ProjectiveGaugeDichotomy

/-! ### 3. Smooth Quintic Cloud Diagnostics and Exact Degree-3 Identity-`H` Benchmark on `X_0` -/

section QuinticCloudAndBenchmark

/-- **End-to-end smooth quintic cloud theorem for `affineSectionPotential`**: for any smooth Dwork
parameter `ψ ^ 5 ≠ 1`, chart `i₀`, degree `1 ≤ k`, invertible Gram factor `IsUnit A`, and nonempty
weighted sample `s` on `dworkAffinePoly ψ = 0` with nonzero eliminated gradient components and
positive weights `wt`, `η` is strictly positive, chart-elimination invariant (matching a dominant
gradient choice at every sample point), satisfies `0 < kappa ≤ weightedMean`, and achieves zero
dispersion or zero potential loss precisely at `η = κ` (resp. `η = 1`). -/
theorem sectionPure_cloud_diagnostics {ι : Type*} {ψ : ℂ} (hψ : ψ ^ 5 ≠ 1) (i₀ : Fin 5)
    {k : ℕ} (hk : 1 ≤ k) {A : Matrix (homogExponents k) (homogExponents k) ℂ} (hA : IsUnit A)
    {s : Finset ι} (hs : s.Nonempty) {w : ι → Fin 4 → ℂ}
    (hw : ∀ p ∈ s, MvPolynomial.aeval (w p) (dworkAffinePoly ψ) = 0)
    {δ : ι → Fin 4} (hδ : ∀ p ∈ s, dworkAffineGrad ψ (w p) (δ p) ≠ 0)
    {wt : ι → ℝ} (hwt : ∀ p ∈ s, 0 < wt p) :
    let η : ι → ℝ :=
      fun p ↦ potentialEta (affineSectionPotential i₀ (gramHermitian A)) ψ (w p) (δ p)
    (∀ p ∈ s, 0 < η p) ∧
      (∀ p ∈ s, ∀ δ' : Fin 4, dworkAffineGrad ψ (w p) δ' ≠ 0 →
        potentialEta (affineSectionPotential i₀ (gramHermitian A)) ψ (w p) δ' = η p) ∧
      (∀ p ∈ s, ∃ δ_max : Fin 4, dworkAffineGrad ψ (w p) δ_max ≠ 0 ∧
        (∀ j : Fin 4, ‖dworkAffineGrad ψ (w p) j‖ ≤ ‖dworkAffineGrad ψ (w p) δ_max‖) ∧
        potentialEta (affineSectionPotential i₀ (gramHermitian A)) ψ (w p) δ_max = η p) ∧
      (0 < weightedMean s wt η ∧ 0 < kappa s wt η ∧ kappa s wt η ≤ weightedMean s wt η) ∧
      (0 ≤ ablationPotentialLoss s wt η ∧ 0 ≤ sigmaPercent s wt η) ∧
      ((sigmaPercent s wt η = 0 ↔ weightedLogVar s wt η = 0) ∧
        (kappa s wt η = weightedMean s wt η ↔ sigmaPercent s wt η = 0) ∧
        (ablationPotentialLoss s wt η = 0 ↔ ∀ p ∈ s, η p = 1)) := by
  intro η
  have hH : (gramHermitian A).PosDef := gramHermitian_posDef_of_isUnit hA
  have hη : ∀ p ∈ s, 0 < η p := fun p hp ↦
    potentialEta_affineSectionPotential_pos i₀ hk hH (hδ p hp)
  have heq : ∀ p ∈ s, ∀ δ' : Fin 4, dworkAffineGrad ψ (w p) δ' ≠ 0 →
      potentialEta (affineSectionPotential i₀ (gramHermitian A)) ψ (w p) δ' = η p :=
    fun p hp _ hδ' ↦ potentialEta_eq_of_ne_zero _ hδ' (hδ p hp)
  refine ⟨hη, heq, fun p hp ↦ ?_,
    ⟨weightedMean_pos hs hwt hη, kappa_pos s wt η, kappa_le_weightedMean hs hwt hη⟩,
    ⟨ablationPotentialLoss_nonneg (fun p hp ↦ (hwt p hp).le) η, sigmaPercent_nonneg s wt η⟩,
    ⟨(sigmaPercent_eq_zero_iff s wt η).trans
      (sigmaRMS_eq_zero_iff_weightedLogVar_eq_zero hs hwt hη),
     (kappa_eq_weightedMean_iff hs hwt hη).trans (sigmaPercent_eq_zero_iff s wt η).symm,
     ablationPotentialLoss_eq_zero_iff hs hwt hη⟩⟩
  obtain ⟨δ_max, hne, hmax⟩ := exists_dominant_dworkAffineGrad hψ (hw p hp)
  exact ⟨δ_max, hne, hmax, heq p hp δ_max hne⟩

/-- **Exact untrained degree-three identity-`H` density at `fermatPointA`**: on the Fermat quintic
`ψ = 0` in chart `0`, `potentialEta (affineSectionPotential 0 1) 0 fermatPointA 0 = 675 / 64`. -/
theorem potentialEta_degree_three_id_fermatPointA :
    potentialEta
      (affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ))
      0 fermatPointA 0 = 675 / 64 := by
  let K := affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ)
  have hJ (i : Fin 4) (b : Fin 3) :
      tangentJacobian (dworkAffineGrad 0 fermatPointA) 0 i b = if i = b.succ then 1 else 0 := by
    rw [tangentJacobian_zero_apply]
    fin_cases i <;> fin_cases b <;> norm_num [dworkAffineGrad_zero_apply, fermatPointA_def]
  have hind : inducedMetric (complexHessian K fermatPointA) (dworkAffineGrad 0 fermatPointA) 0 =
      (3 / 4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext a b; rw [inducedMetric_def, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hJ, apply_ite star,
      star_one, star_zero]
    rw [Finset.sum_eq_single b.succ]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_single a.succ]
      · simp only [↓reduceIte, one_mul, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          K, complexHessian_degree_three_id_fermatPointA_succ]
        split_ifs <;> ring
      · intro i _ hia; simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a.succ) ha
    · intro j _ hjb; simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b.succ) hb
  rw [potentialEta_def, mongeAmpereEta_def]
  change (inducedMetric (complexHessian K fermatPointA) (dworkAffineGrad 0 fermatPointA) 0).det.re *
      ‖dworkAffineGrad 0 fermatPointA 0‖ ^ 2 = 675 / 64
  rw [hind, dworkAffineGrad_zero_fermatPointA_zero, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one]
  norm_num

/-- **Exact untrained degree-three identity-`H` density at `fermatPointB`**: on the Fermat quintic
`ψ = 0` in chart `0`, `potentialEta (affineSectionPotential 0 1) 0 fermatPointB 0 = 441 / 32`. -/
theorem potentialEta_degree_three_id_fermatPointB :
    potentialEta
      (affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ))
      0 fermatPointB 0 = 441 / 32 := by
  let K := affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ)
  let wB : Fin 4 → ℤ := ![-1, 1, -1, 0]
  have hwB : fermatPointB = fun j ↦ (wB j : ℂ) := by
    ext j; fin_cases j <;> simp [fermatPointB_def, wB]
  have hq : intSectionQuad 3 wB = 20 := by decide
  have hnum (i j : Fin 4) : intHessNum 3 wB i j =
      if i = 3 ∧ j = 3 then 200 else if i = 3 ∨ j = 3 then 0
      else if i = j then 315 else -105 * wB i * wB j := by fin_cases i <;> fin_cases j <;> decide
  have hHB (i j : Fin 4) : complexHessian K fermatPointB i j =
      ((if i = 3 ∧ j = 3 then (200 : ℤ) else if i = 3 ∨ j = 3 then 0
        else if i = j then 315 else -105 * wB i * wB j : ℤ) : ℂ) / 400 := by
    dsimp only [K]; rw [hwB, complexHessian_affineSectionPotential_one_intCast, hq, hnum]; norm_num
  have hJ (i : Fin 4) (b : Fin 3) :
      tangentJacobian (dworkAffineGrad 0 fermatPointB) 0 i b =
        if i = 0 then (if b = 2 then 0 else -1) else if i = b.succ then 1 else 0 := by
    rw [tangentJacobian_zero_apply]
    fin_cases i <;> fin_cases b <;> norm_num [dworkAffineGrad_zero_apply, fermatPointB_def]
  set G := inducedMetric (complexHessian K fermatPointB) (dworkAffineGrad 0 fermatPointB) 0
  have hG_entry (r c : Fin 3) : G r c =
      ∑ j : Fin 4, (∑ i : Fin 4, tangentJacobian (dworkAffineGrad 0 fermatPointB) 0 i r *
        complexHessian K fermatPointB i j) *
        star (tangentJacobian (dworkAffineGrad 0 fermatPointB) 0 j c) := by
    dsimp only [G]; rw [inducedMetric_def, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have hG : G 0 0 = 21 / 20 ∧ G 0 1 = 21 / 20 ∧ G 0 2 = 0 ∧
      G 1 0 = 21 / 20 ∧ G 1 1 = 21 / 10 ∧ G 1 2 = 0 ∧
      G 2 0 = 0 ∧ G 2 1 = 0 ∧ G 2 2 = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hG_entry]; simp only [Fin.sum_univ_four, hJ, hHB, wB]; norm_num)
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hG
  rw [potentialEta_def, mongeAmpereEta_def]
  change G.det.re * ‖dworkAffineGrad 0 fermatPointB 0‖ ^ 2 = 441 / 32
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22,
    dworkAffineGrad_zero_fermatPointB_zero]
  norm_num

/-- Explicit two-point Fermat quintic sample `![fermatPointA, fermatPointB]` on `X_0`. -/
def fermatTwoPointSample : Fin 2 → Fin 4 → ℂ := ![fermatPointA, fermatPointB]

/-- Definitional unfolding of `fermatTwoPointSample`. -/
theorem fermatTwoPointSample_def : fermatTwoPointSample = ![fermatPointA, fermatPointB] := rfl

@[simp, grind =] theorem fermatTwoPointSample_zero : fermatTwoPointSample 0 = fermatPointA := rfl

@[simp, grind =] theorem fermatTwoPointSample_one : fermatTwoPointSample 1 = fermatPointB := rfl

/-- **Nonzero Monge–Ampère dispersion of the untrained degree-three identity-`H` section metric on
`X_0`**: on `fermatTwoPointSample`, both points lie smoothly on `dworkAffinePoly 0 = 0`, and for
every positive weight vector `wt : Fin 2 → ℝ`, the `k = 3, H = 1` section potential has strictly
positive dispersion `0 < sigmaPercent`, strictly positive loss `0 < ablationPotentialLoss`, and
strict weighted AM–GM gap `kappa < weightedMean`. -/
theorem fermat_degree_three_id_dispersion_pos {wt : Fin 2 → ℝ} (hwt : ∀ i : Fin 2, 0 < wt i) :
    let η : Fin 2 → ℝ := fun i ↦
      potentialEta
        (affineSectionPotential 0 (1 : Matrix (homogExponents 3) (homogExponents 3) ℂ))
        0 (fermatTwoPointSample i) 0
    (∀ i : Fin 2, MvPolynomial.aeval (fermatTwoPointSample i) (dworkAffinePoly 0) = 0 ∧
        dworkAffineGrad 0 (fermatTwoPointSample i) 0 ≠ 0) ∧
      0 < sigmaPercent Finset.univ wt η ∧
      0 < ablationPotentialLoss Finset.univ wt η ∧
      kappa Finset.univ wt η < weightedMean Finset.univ wt η := by
  intro η
  have hpts : ∀ i : Fin 2, MvPolynomial.aeval (fermatTwoPointSample i) (dworkAffinePoly 0) = 0 ∧
      dworkAffineGrad 0 (fermatTwoPointSample i) 0 ≠ 0 := by
    intro i; fin_cases i
    · change MvPolynomial.aeval (fermatTwoPointSample 0) (dworkAffinePoly 0) = 0 ∧
        dworkAffineGrad 0 (fermatTwoPointSample 0) 0 ≠ 0
      rw [fermatTwoPointSample_zero, dworkAffineGrad_zero_fermatPointA_zero]
      exact ⟨aeval_fermatPointA_dworkAffinePoly_zero, by norm_num⟩
    · change MvPolynomial.aeval (fermatTwoPointSample 1) (dworkAffinePoly 0) = 0 ∧
        dworkAffineGrad 0 (fermatTwoPointSample 1) 0 ≠ 0
      rw [fermatTwoPointSample_one, dworkAffineGrad_zero_fermatPointB_zero]
      exact ⟨aeval_fermatPointB_dworkAffinePoly_zero, by norm_num⟩
  have hη0 : η 0 = 675 / 64 := potentialEta_degree_three_id_fermatPointA
  have hη1 : η 1 = 441 / 32 := potentialEta_degree_three_id_fermatPointB
  have hs : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hwt' : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < wt i := fun i _ ↦ hwt i
  have hwt_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ wt i := fun i _ ↦ (hwt i).le
  have hη_pos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < η i := by
    intro i _; fin_cases i
    · change 0 < η 0; rw [hη0]; norm_num
    · change 0 < η 1; rw [hη1]; norm_num
  have hsigma_ne : sigmaPercent Finset.univ wt η ≠ 0 := fun h0 ↦ by
    have hrms0 : sigmaRMS Finset.univ wt η = 0 := (sigmaPercent_eq_zero_iff _ _ _).mp h0
    have heq := (sigmaRMS_eq_zero_iff_const hs hwt' hη_pos).mp hrms0 0 (Finset.mem_univ 0)
      1 (Finset.mem_univ 1)
    rw [hη0, hη1] at heq; norm_num at heq
  have hloss_ne : ablationPotentialLoss Finset.univ wt η ≠ 0 := fun h0 ↦ by
    have hone := (ablationPotentialLoss_eq_zero_iff hs hwt' hη_pos).mp h0 0 (Finset.mem_univ 0)
    rw [hη0] at hone; norm_num at hone
  exact ⟨hpts, lt_of_le_of_ne (sigmaPercent_nonneg Finset.univ wt η) hsigma_ne.symm,
    lt_of_le_of_ne (ablationPotentialLoss_nonneg hwt_nn η) hloss_ne.symm,
    lt_of_le_of_ne (kappa_le_weightedMean hs hwt' hη_pos) fun heq ↦ hsigma_ne <|
      (sigmaPercent_eq_zero_iff _ _ _).mpr ((kappa_eq_weightedMean_iff hs hwt' hη_pos).mp heq)⟩

end QuinticCloudAndBenchmark

end Papers.arxiv_2610_35920
