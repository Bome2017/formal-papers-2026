module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.TwoScaleJets
public import Papers.arxiv_2605_14702.LinearAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Perturbative Force-Balance and Follower-Force Asymptotic Jets

This module formalizes the $\mathcal{O}(\varepsilon)$, $\mathcal{O}(\varepsilon^2)$, and
$\mathcal{O}(\varepsilon^3)$ asymptotic jet expansions of the dimensionless two-scale Cosserat rod
force-balance, torque-balance, and follower-force boundary residuals under near-critical loading
$\tilde{\mathcal{F}}(\varepsilon) = \tilde{\mathcal{F}}_c + \varepsilon^2 \chi$ (denoted
$\Delta$ in `v2`) from `arXiv:2605.14702v2` (`manuscript.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14702.jet1_twoScaleBalance1`,
  `Papers.arxiv_2605_14702.jet1_twoScaleBalance2`,
  `Papers.arxiv_2605_14702.jet1_twoScaleBalance3`,
  `Papers.arxiv_2605_14702.jet1_twoScaleFollowerResidual1`,
  `Papers.arxiv_2605_14702.jet1_twoScaleFollowerResidual2`,
  `Papers.arxiv_2605_14702.jet1_twoScaleFollowerResidual3`:
  general leading-order $\mathcal{O}(\varepsilon)$ balance and follower-force jets.
- `Papers.arxiv_2605_14702.jet2_twoScaleBalance1_transverse`,
  `Papers.arxiv_2605_14702.jet2_twoScaleBalance2_transverse`,
  `Papers.arxiv_2605_14702.jet2_twoScaleBalance3_transverse`,
  `Papers.arxiv_2605_14702.jet2_twoScaleFollowerResidual1_transverse`,
  `Papers.arxiv_2605_14702.jet2_twoScaleFollowerResidual2_transverse`,
  `Papers.arxiv_2605_14702.jet2_twoScaleFollowerResidual3_transverse`:
  quadratic $\mathcal{O}(\varepsilon^2)$ balance and follower-force jets on the transverse branch
  $x^{(1)} = 0$ in shear-stretch anisotropic generality.
- `Papers.arxiv_2605_14702.cubicQuadStrainH1`, `Papers.arxiv_2605_14702.cubicStrainH2`,
  `Papers.arxiv_2605_14702.deriv_cubicStrainH2_u`,
  `Papers.arxiv_2605_14702.jet3_twoScaleBalance1_cubic`,
  `Papers.arxiv_2605_14702.jet3_twoScaleBalance2_cubic`,
  `Papers.arxiv_2605_14702.jet3_twoScaleBalance2_cubic_expanded`,
  `Papers.arxiv_2605_14702.jet3_twoScaleBalance3_cubic`,
  `Papers.arxiv_2605_14702.jet3_twoScaleFollowerResidual1_cubic`,
  `Papers.arxiv_2605_14702.jet3_twoScaleFollowerResidual2_cubic`,
  `Papers.arxiv_2605_14702.jet3_twoScaleFollowerResidual3_cubic`,
  `Papers.arxiv_2605_14702.cubicStrainH2_tip_eq`,
  `Papers.arxiv_2605_14702.deriv_cubicShiftedTheta_tip`:
  cubic $\mathcal{O}(\varepsilon^3)$ balance and follower-force jets on $x^{(1)} = y^{(2)} =
  \theta^{(2)} = 0$ and simplification of the cubic tip boundary conditions.

## Source correspondence

- Section IV (`sec:weaklynonlinearreduction`) of `manuscript.tex` (`v2`): multiple-scale hierarchy
  under near-critical detuning $\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c + \varepsilon^2
  \Delta$ (formalized with parameter `χ`).
- Appendix A (`sec:multiplescaleanalysis`): perturbative strain and velocity expansions through
  $\mathcal{O}(\varepsilon^3)$.
- Appendix B.1 (`sec:weaklynonlinear`, `eq:dynamicslinear`, `eq:followerlinear`):
  $\mathcal{O}(\varepsilon)$ balance laws and follower-force boundary conditions.
- Appendix B.2 (`eq:dynamicsquadratic`, `eq:followerquadratic`, `eq:quadratictheory`,
  `eq:quadratictheoryBC`): $\mathcal{O}(\varepsilon^2)$ balance and boundary jets in
  shear-stretch anisotropic generality.
- Appendix B.3 (`eq:dynamicscubic`, `eq:followercubic_stress`, `eq:followercubic_geom`):
  $\mathcal{O}(\varepsilon^3)$ balance and follower-force boundary jets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Private Order-3 Asymptotic Jet Calculus Engine -/

private def HasJets3 (f : ℝ → ℝ) (j0 j1 j2 j3 : ℝ) : Prop :=
  ∃ f1 f2 : ℝ → ℝ, (∀ ε, HasDerivAt f (f1 ε) ε) ∧ (∀ ε, HasDerivAt f1 (f2 ε) ε) ∧
    HasDerivAt f2 (6 * j3) 0 ∧ f 0 = j0 ∧ f1 0 = j1 ∧ f2 0 = 2 * j2

private theorem HasJets3.jets {f : ℝ → ℝ} {j0 j1 j2 j3 : ℝ} (h : HasJets3 f j0 j1 j2 j3) :
    f 0 = j0 ∧ jet1 f = j1 ∧ jet2 f = j2 ∧ jet3 f = j3 := by
  rcases h with ⟨f1, f2, hd1, hd2, hd3, h0, h1, h2⟩
  have hdf1 : deriv f = f1 := funext fun ε ↦ (hd1 ε).deriv
  have hdf2 : deriv f1 = f2 := funext fun ε ↦ (hd2 ε).deriv
  refine ⟨h0, by rw [jet1_def, hdf1, h1],
    by rw [jet2_def, iteratedDeriv_succ, iteratedDeriv_one, hdf1, hdf2, h2]; ring, ?_⟩
  rw [jet3_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdf1, hdf2, hd3.deriv]
  ring

private theorem HasJets3.of_eq {f g : ℝ → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hf : HasJets3 f a0 a1 a2 a3) (hfg : ∀ ε, g ε = f ε)
    (h0 : b0 = a0) (h1 : b1 = a1) (h2 : b2 = a2) (h3 : b3 = a3) :
    HasJets3 g b0 b1 b2 b3 := by rwa [funext hfg, h0, h1, h2, h3]

private theorem hasJets3_const (c : ℝ) : HasJets3 (fun _ ↦ c) c 0 0 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun ε ↦ hasDerivAt_const ε c, fun ε ↦ hasDerivAt_const ε 0,
    by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ), rfl, rfl, by ring⟩

private theorem hasJets3_id : HasJets3 (fun ε ↦ ε) 0 1 0 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, hasDerivAt_id, fun ε ↦ hasDerivAt_const ε 1,
    by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ), rfl, rfl, by ring⟩

private theorem HasJets3.add {f g : ℝ → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hf : HasJets3 f a0 a1 a2 a3) (hg : HasJets3 g b0 b1 b2 b3) :
    HasJets3 (fun ε ↦ f ε + g ε) (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  rcases hf with ⟨f1, f2, hfd1, hfd2, hfd3, hf0, hf1, hf2⟩
  rcases hg with ⟨g1, g2, hgd1, hgd2, hgd3, hg0, hg1, hg2⟩
  refine ⟨fun ε ↦ f1 ε + g1 ε, fun ε ↦ f2 ε + g2 ε, fun ε ↦ (hfd1 ε).fun_add (hgd1 ε),
    fun ε ↦ (hfd2 ε).fun_add (hgd2 ε), by convert hfd3.fun_add hgd3 using 1; ring,
    by dsimp only; rw [hf0, hg0], by dsimp only; rw [hf1, hg1],
    by dsimp only; rw [hf2, hg2]; ring⟩

private theorem HasJets3.const_mul {f : ℝ → ℝ} {a0 a1 a2 a3 : ℝ} (c : ℝ)
    (hf : HasJets3 f a0 a1 a2 a3) :
    HasJets3 (fun ε ↦ c * f ε) (c * a0) (c * a1) (c * a2) (c * a3) := by
  rcases hf with ⟨f1, f2, hfd1, hfd2, hfd3, hf0, hf1, hf2⟩
  refine ⟨fun ε ↦ c * f1 ε, fun ε ↦ c * f2 ε, fun ε ↦ (hfd1 ε).const_mul c,
    fun ε ↦ (hfd2 ε).const_mul c, by convert hfd3.const_mul c using 1; ring,
    by dsimp only; rw [hf0], by dsimp only; rw [hf1], by dsimp only; rw [hf2]; ring⟩

private theorem HasJets3.neg {f : ℝ → ℝ} {a0 a1 a2 a3 : ℝ} (hf : HasJets3 f a0 a1 a2 a3) :
    HasJets3 (fun ε ↦ -f ε) (-a0) (-a1) (-a2) (-a3) :=
  (hf.const_mul (-1)).of_eq (fun _ ↦ by ring) (by ring) (by ring) (by ring) (by ring)

private theorem HasJets3.sub {f g : ℝ → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hf : HasJets3 f a0 a1 a2 a3) (hg : HasJets3 g b0 b1 b2 b3) :
    HasJets3 (fun ε ↦ f ε - g ε) (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) :=
  (hf.add hg.neg).of_eq (fun _ ↦ by ring) (by ring) (by ring) (by ring) (by ring)

private theorem HasJets3.mul {f g : ℝ → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hf : HasJets3 f a0 a1 a2 a3) (hg : HasJets3 g b0 b1 b2 b3) :
    HasJets3 (fun ε ↦ f ε * g ε) (a0 * b0) (a1 * b0 + a0 * b1)
      (a2 * b0 + a1 * b1 + a0 * b2) (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) := by
  rcases hf with ⟨f1, f2, hfd1, hfd2, hfd3, hf0, hf1, hf2⟩
  rcases hg with ⟨g1, g2, hgd1, hgd2, hgd3, hg0, hg1, hg2⟩
  refine ⟨fun ε ↦ f1 ε * g ε + f ε * g1 ε, fun ε ↦ f2 ε * g ε + 2 * (f1 ε * g1 ε) + f ε * g2 ε,
    fun ε ↦ (hfd1 ε).fun_mul (hgd1 ε), ?_, ?_, by dsimp only; rw [hf0, hg0],
    by dsimp only; rw [hf0, hg0, hf1, hg1], by dsimp only; rw [hf0, hg0, hf1, hg1, hf2, hg2]; ring⟩
  · intro ε; convert ((hfd2 ε).fun_mul (hgd1 ε)).fun_add ((hfd1 ε).fun_mul (hgd2 ε)) using 1; ring
  · convert ((hfd3.fun_mul (hgd1 0)).fun_add
      (((hfd2 0).fun_mul (hgd2 0)).const_mul 2)).fun_add ((hfd1 0).fun_mul hgd3) using 1
    rw [hf0, hg0, hf1, hg1, hf2, hg2]; ring

private theorem HasJets3.cos {p : ℝ → ℝ} {a1 a2 a3 : ℝ} (hp : HasJets3 p 0 a1 a2 a3) :
    HasJets3 (fun ε ↦ Real.cos (p ε)) 1 0 (-(1 / 2) * a1 ^ 2) (-a1 * a2) := by
  rcases hp with ⟨p1, p2, hpd1, hpd2, hpd3, hp0, hp1, hp2⟩
  refine ⟨fun ε ↦ -Real.sin (p ε) * p1 ε,
    fun ε ↦ -Real.cos (p ε) * p1 ε ^ 2 - Real.sin (p ε) * p2 ε,
    fun ε ↦ (hpd1 ε).cos, ?_, ?_, by dsimp only; rw [hp0, Real.cos_zero],
    by dsimp only; rw [hp0, hp1, Real.sin_zero]; ring,
    by dsimp only; rw [hp0, hp1, hp2, Real.cos_zero, Real.sin_zero]; ring⟩
  · intro ε; convert ((hpd1 ε).sin.fun_neg).fun_mul (hpd2 ε) using 1; ring
  · have hsub := (((hpd1 0).cos.fun_neg).fun_mul ((hpd2 0).fun_mul (hpd2 0))).fun_sub
      ((hpd1 0).sin.fun_mul hpd3)
    have hfun : (fun ε ↦ -Real.cos (p ε) * (p1 ε * p1 ε) - Real.sin (p ε) * p2 ε) =
        fun ε ↦ -Real.cos (p ε) * p1 ε ^ 2 - Real.sin (p ε) * p2 ε := funext fun ε ↦ by ring
    rw [hfun] at hsub; convert hsub using 1
    rw [hp0, hp1, hp2, Real.cos_zero, Real.sin_zero]; ring

private theorem HasJets3.sin {p : ℝ → ℝ} {a1 a2 a3 : ℝ} (hp : HasJets3 p 0 a1 a2 a3) :
    HasJets3 (fun ε ↦ Real.sin (p ε)) 0 a1 a2 (a3 - (1 / 6) * a1 ^ 3) := by
  rcases hp with ⟨p1, p2, hpd1, hpd2, hpd3, hp0, hp1, hp2⟩
  refine ⟨fun ε ↦ Real.cos (p ε) * p1 ε,
    fun ε ↦ -Real.sin (p ε) * p1 ε ^ 2 + Real.cos (p ε) * p2 ε,
    fun ε ↦ (hpd1 ε).sin, ?_, ?_, by dsimp only; rw [hp0, Real.sin_zero],
    by dsimp only; rw [hp0, hp1, Real.cos_zero]; ring,
    by dsimp only; rw [hp0, hp1, hp2, Real.cos_zero, Real.sin_zero]; ring⟩
  · intro ε; convert ((hpd1 ε).cos).fun_mul (hpd2 ε) using 1; ring
  · have hsum := (((hpd1 0).sin.fun_neg).fun_mul ((hpd2 0).fun_mul (hpd2 0))).fun_add
      ((hpd1 0).cos.fun_mul hpd3)
    have hfun : (fun ε ↦ -Real.sin (p ε) * (p1 ε * p1 ε) + Real.cos (p ε) * p2 ε) =
        fun ε ↦ -Real.sin (p ε) * p1 ε ^ 2 + Real.cos (p ε) * p2 ε := funext fun ε ↦ by ring
    rw [hfun] at hsum; convert hsum using 1
    rw [hp0, hp1, hp2, Real.cos_zero, Real.sin_zero]; ring

private theorem hasJets3_cubic (c0 c1 c2 c3 : ℝ) :
    HasJets3 (fun ε ↦ c0 + ε * c1 + ε ^ 2 * c2 + ε ^ 3 * c3) c0 c1 c2 c3 := by
  have hid := hasJets3_id; have h2 := hid.mul hid; have h3 := h2.mul hid
  exact ((((hasJets3_const c0).add (hid.mul (hasJets3_const c1))).add
    (h2.mul (hasJets3_const c2))).add (h3.mul (hasJets3_const c3))).of_eq
    (fun _ ↦ by ring) (by ring) (by ring) (by ring) (by ring)

private theorem hasJets3_quintic35 (c1 c2 c3 d1 d2 d3 : ℝ) :
    HasJets3 (fun ε ↦ (ε * c1 + ε ^ 2 * c2 + ε ^ 3 * c3) +
        ε ^ 2 * (ε * d1 + ε ^ 2 * d2 + ε ^ 3 * d3)) 0 c1 c2 (c3 + d1) :=
  ((hasJets3_cubic 0 c1 c2 c3).add ((hasJets3_id.mul hasJets3_id).mul
    (hasJets3_cubic 0 d1 d2 d3))).of_eq (fun _ ↦ by ring) (by ring) (by ring) (by ring) (by ring)

private theorem contDiff_one_deriv_of_two_real {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := hf
  simpa [iteratedDeriv_one] using (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp h).2

private theorem deriv_pertX_u_eq (nu : ℝ) (x1 x2 x3 : TwoScaleField) (ε u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (x1 · τ T) u) (hx2 : DifferentiableAt ℝ (x2 · τ T) u)
    (hx3 : DifferentiableAt ℝ (x3 · τ T) u) :
    deriv (fun s ↦ pertX nu x1 x2 x3 ε s τ T) u =
      nu + ε * deriv (x1 · τ T) u + ε ^ 2 * deriv (x2 · τ T) u + ε ^ 3 * deriv (x3 · τ T) u := by
  have h := ((((hasDerivAt_id u).const_mul nu).fun_add (hx1.hasDerivAt.const_mul ε)).fun_add
    (hx2.hasDerivAt.const_mul (ε ^ 2))).fun_add (hx3.hasDerivAt.const_mul (ε ^ 3))
  simpa [pertX_def, mul_one] using h.deriv

private theorem deriv_pertY_u_eq (y1 y2 y3 : TwoScaleField) (ε u τ T : ℝ)
    (hy1 : DifferentiableAt ℝ (y1 · τ T) u) (hy2 : DifferentiableAt ℝ (y2 · τ T) u)
    (hy3 : DifferentiableAt ℝ (y3 · τ T) u) :
    deriv (fun s ↦ pertY y1 y2 y3 ε s τ T) u =
      0 + ε * deriv (y1 · τ T) u + ε ^ 2 * deriv (y2 · τ T) u + ε ^ 3 * deriv (y3 · τ T) u := by
  have h := (((hy1.hasDerivAt.const_mul ε).fun_add
    (hy2.hasDerivAt.const_mul (ε ^ 2))).fun_add (hy3.hasDerivAt.const_mul (ε ^ 3)))
  have hd : deriv (fun s ↦ pertY y1 y2 y3 ε s τ T) u =
      ε * deriv (y1 · τ T) u + ε ^ 2 * deriv (y2 · τ T) u + ε ^ 3 * deriv (y3 · τ T) u := by
    simpa [pertY_def] using h.deriv
  rw [hd]; ring

private theorem deriv_pertTheta_u_eq (θ1 θ2 θ3 : TwoScaleField) (ε u τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) u) (hθ2 : DifferentiableAt ℝ (θ2 · τ T) u)
    (hθ3 : DifferentiableAt ℝ (θ3 · τ T) u) :
    deriv (fun s ↦ pertTheta θ1 θ2 θ3 ε s τ T) u =
      0 + ε * deriv (θ1 · τ T) u + ε ^ 2 * deriv (θ2 · τ T) u + ε ^ 3 * deriv (θ3 · τ T) u := by
  have h := (((hθ1.hasDerivAt.const_mul ε).fun_add
    (hθ2.hasDerivAt.const_mul (ε ^ 2))).fun_add (hθ3.hasDerivAt.const_mul (ε ^ 3)))
  have hd : deriv (fun s ↦ pertTheta θ1 θ2 θ3 ε s τ T) u =
      ε * deriv (θ1 · τ T) u + ε ^ 2 * deriv (θ2 · τ T) u + ε ^ 3 * deriv (θ3 · τ T) u := by
    simpa [pertTheta_def] using h.deriv
  rw [hd]; ring

private theorem hasJets3_twoScaleH1_pert (nu : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (x1 · τ T) u) (hx2 : DifferentiableAt ℝ (x2 · τ T) u)
    (hx3 : DifferentiableAt ℝ (x3 · τ T) u) (hy1 : DifferentiableAt ℝ (y1 · τ T) u)
    (hy2 : DifferentiableAt ℝ (y2 · τ T) u) (hy3 : DifferentiableAt ℝ (y3 · τ T) u) :
    HasJets3 (fun ε ↦ twoScaleH1 (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
        (pertTheta θ1 θ2 θ3 ε) u τ T)
      nu (deriv (fun s ↦ x1 s τ T) u)
      (deriv (fun s ↦ x2 s τ T) u +
        θ1 u τ T * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) + (1 / 2) * nu * θ1 u τ T ^ 2)
      (deriv (fun s ↦ x3 s τ T) u - nu * θ1 u τ T * θ2 u τ T -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ x1 s τ T) u +
        θ1 u τ T * deriv (fun s ↦ y2 s τ T) u + θ2 u τ T * deriv (fun s ↦ y1 s τ T) u) := by
  have hθ := hasJets3_cubic 0 (θ1 u τ T) (θ2 u τ T) (θ3 u τ T)
  have hdx := hasJets3_cubic nu (deriv (x1 · τ T) u) (deriv (x2 · τ T) u) (deriv (x3 · τ T) u)
  have hdy := hasJets3_cubic 0 (deriv (y1 · τ T) u) (deriv (y2 · τ T) u) (deriv (y3 · τ T) u)
  refine ((hθ.cos.mul hdx).add (hθ.sin.mul hdy)).of_eq (fun ε ↦ ?_)
    (by ring) (by ring) (by ring) (by ring)
  rw [twoScaleH1_def, deriv_pertX_u_eq nu x1 x2 x3 ε u τ T hx1 hx2 hx3,
    deriv_pertY_u_eq y1 y2 y3 ε u τ T hy1 hy2 hy3, pertTheta_def]; simp only [zero_add]

private theorem hasJets3_twoScaleH2_pert (nu : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (x1 · τ T) u) (hx2 : DifferentiableAt ℝ (x2 · τ T) u)
    (hx3 : DifferentiableAt ℝ (x3 · τ T) u) (hy1 : DifferentiableAt ℝ (y1 · τ T) u)
    (hy2 : DifferentiableAt ℝ (y2 · τ T) u) (hy3 : DifferentiableAt ℝ (y3 · τ T) u) :
    HasJets3 (fun ε ↦ twoScaleH2 (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
        (pertTheta θ1 θ2 θ3 ε) u τ T)
      0 (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T)
      (deriv (fun s ↦ y2 s τ T) u - nu * θ2 u τ T - θ1 u τ T * deriv (fun s ↦ x1 s τ T) u)
      (deriv (fun s ↦ y3 s τ T) u - nu * (θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3) -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 s τ T) u -
        θ1 u τ T * deriv (fun s ↦ x2 s τ T) u - θ2 u τ T * deriv (fun s ↦ x1 s τ T) u) := by
  have hθ := hasJets3_cubic 0 (θ1 u τ T) (θ2 u τ T) (θ3 u τ T)
  have hdx := hasJets3_cubic nu (deriv (x1 · τ T) u) (deriv (x2 · τ T) u) (deriv (x3 · τ T) u)
  have hdy := hasJets3_cubic 0 (deriv (y1 · τ T) u) (deriv (y2 · τ T) u) (deriv (y3 · τ T) u)
  refine ((hθ.sin.neg.mul hdx).add (hθ.cos.mul hdy)).of_eq (fun ε ↦ ?_)
    (by ring) (by ring) (by ring) (by ring)
  rw [twoScaleH2_def, deriv_pertX_u_eq nu x1 x2 x3 ε u τ T hx1 hx2 hx3,
    deriv_pertY_u_eq y1 y2 y3 ε u τ T hy1 hy2 hy3, pertTheta_def]; simp only [zero_add]

private theorem hasJets3_twoScalePi_pert (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) u) (hθ2 : DifferentiableAt ℝ (θ2 · τ T) u)
    (hθ3 : DifferentiableAt ℝ (θ3 · τ T) u) :
    HasJets3 (fun ε ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) u τ T)
      0 (deriv (fun s ↦ θ1 s τ T) u)
      (deriv (fun s ↦ θ2 s τ T) u) (deriv (fun s ↦ θ3 s τ T) u) :=
  (hasJets3_cubic 0 (deriv (θ1 · τ T) u) (deriv (θ2 · τ T) u) (deriv (θ3 · τ T) u)).of_eq
    (fun ε ↦ by rw [twoScalePi_def, deriv_pertTheta_u_eq θ1 θ2 θ3 ε u τ T hθ1 hθ2 hθ3])
    rfl rfl rfl rfl

private theorem hasDerivAt_cubic_lin (c0 ε : ℝ) {f1 f2 f3 : ℝ → ℝ} {u : ℝ}
    (hf1 : DifferentiableAt ℝ f1 u) (hf2 : DifferentiableAt ℝ f2 u)
    (hf3 : DifferentiableAt ℝ f3 u) :
    HasDerivAt (fun s ↦ c0 + ε * f1 s + ε ^ 2 * f2 s + ε ^ 3 * f3 s)
      (0 + ε * deriv f1 u + ε ^ 2 * deriv f2 u + ε ^ 3 * deriv f3 u) u :=
  ((((hasDerivAt_const u c0).fun_add (hf1.hasDerivAt.const_mul ε)).fun_add
    (hf2.hasDerivAt.const_mul (ε ^ 2))).fun_add (hf3.hasDerivAt.const_mul (ε ^ 3)))

private theorem hasDerivAt_cubic_deriv_u (c0 ε : ℝ) {f1 f2 f3 : TwoScaleField} {u τ T : ℝ}
    (hf1 : ContDiff ℝ 2 (f1 · τ T)) (hf2 : ContDiff ℝ 2 (f2 · τ T))
    (hf3 : ContDiff ℝ 2 (f3 · τ T)) :
    HasDerivAt (fun s ↦ c0 + ε * deriv (f1 · τ T) s +
        ε ^ 2 * deriv (f2 · τ T) s + ε ^ 3 * deriv (f3 · τ T) s)
      (0 + ε * iteratedDeriv 2 (f1 · τ T) u +
        ε ^ 2 * iteratedDeriv 2 (f2 · τ T) u + ε ^ 3 * iteratedDeriv 2 (f3 · τ T) u) u := by
  convert hasDerivAt_cubic_lin c0 ε
    ((contDiff_one_deriv_of_two_real hf1).differentiable one_ne_zero u)
    ((contDiff_one_deriv_of_two_real hf2).differentiable one_ne_zero u)
    ((contDiff_one_deriv_of_two_real hf3).differentiable one_ne_zero u) using 1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

private theorem hasJets3_deriv_u_twoScalePi_pert (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1 : ContDiff ℝ 2 (θ1 · τ T)) (hθ2 : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3 : ContDiff ℝ 2 (θ3 · τ T)) :
    HasJets3 (fun ε ↦ deriv (fun s ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) s τ T) u)
      0 (iteratedDeriv 2 (fun s ↦ θ1 s τ T) u) (iteratedDeriv 2 (fun s ↦ θ2 s τ T) u)
      (iteratedDeriv 2 (fun s ↦ θ3 s τ T) u) := by
  refine (hasJets3_cubic 0 (iteratedDeriv 2 (θ1 · τ T) u) (iteratedDeriv 2 (θ2 · τ T) u)
    (iteratedDeriv 2 (θ3 · τ T) u)).of_eq (fun ε ↦ ?_) rfl rfl rfl rfl
  have hinner : (fun s ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) s τ T) =
      fun s ↦ 0 + ε * deriv (θ1 · τ T) s + ε ^ 2 * deriv (θ2 · τ T) s +
        ε ^ 3 * deriv (θ3 · τ T) s := funext fun s ↦ by
    rw [twoScalePi_def, deriv_pertTheta_u_eq θ1 θ2 θ3 ε s τ T
      (hθ1.differentiable (by decide) s) (hθ2.differentiable (by decide) s)
      (hθ3.differentiable (by decide) s)]
  rw [hinner, (hasDerivAt_cubic_deriv_u 0 ε hθ1 hθ2 hθ3).deriv]

private theorem hasJets3_deriv_u_twoScaleH1_pert (nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : ContDiff ℝ 2 (x1 · τ T)) (hx2 : ContDiff ℝ 2 (x2 · τ T))
    (hx3 : ContDiff ℝ 2 (x3 · τ T)) (hy1 : ContDiff ℝ 2 (y1 · τ T))
    (hy2 : ContDiff ℝ 2 (y2 · τ T)) (hy3 : ContDiff ℝ 2 (y3 · τ T))
    (hθ1 : ContDiff ℝ 2 (θ1 · τ T)) (hθ2 : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3 : ContDiff ℝ 2 (θ3 · τ T)) :
    let dx1 := deriv (fun s ↦ x1 s τ T) u; let dy1 := deriv (fun s ↦ y1 s τ T) u
    let dy2 := deriv (fun s ↦ y2 s τ T) u; let dθ1 := deriv (fun s ↦ θ1 s τ T) u
    let dθ2 := deriv (fun s ↦ θ2 s τ T) u; let d2x1 := iteratedDeriv 2 (fun s ↦ x1 s τ T) u
    let d2x2 := iteratedDeriv 2 (fun s ↦ x2 s τ T) u
    let d2x3 := iteratedDeriv 2 (fun s ↦ x3 s τ T) u
    let d2y1 := iteratedDeriv 2 (fun s ↦ y1 s τ T) u
    let d2y2 := iteratedDeriv 2 (fun s ↦ y2 s τ T) u
    HasJets3 (fun ε ↦ deriv (fun s ↦ twoScaleH1 (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
        (pertTheta θ1 θ2 θ3 ε) s τ T) u)
      0 d2x1 (d2x2 + dθ1 * dy1 + θ1 u τ T * d2y1 - nu * θ1 u τ T * dθ1)
      (d2x3 + dθ1 * dy2 + dθ2 * dy1 + θ1 u τ T * d2y2 + θ2 u τ T * d2y1 -
        nu * (θ1 u τ T * dθ2 + θ2 u τ T * dθ1) -
        (1 / 2) * θ1 u τ T ^ 2 * d2x1 - θ1 u τ T * dθ1 * dx1) := by
  dsimp only
  have hθ := hasJets3_cubic 0 (θ1 u τ T) (θ2 u τ T) (θ3 u τ T)
  have hdθ := hasJets3_cubic 0 (deriv (θ1 · τ T) u) (deriv (θ2 · τ T) u) (deriv (θ3 · τ T) u)
  have hdx := hasJets3_cubic nu (deriv (x1 · τ T) u) (deriv (x2 · τ T) u) (deriv (x3 · τ T) u)
  have hd2x := hasJets3_cubic 0 (iteratedDeriv 2 (x1 · τ T) u)
    (iteratedDeriv 2 (x2 · τ T) u) (iteratedDeriv 2 (x3 · τ T) u)
  have hdy := hasJets3_cubic 0 (deriv (y1 · τ T) u) (deriv (y2 · τ T) u) (deriv (y3 · τ T) u)
  have hd2y := hasJets3_cubic 0 (iteratedDeriv 2 (y1 · τ T) u)
    (iteratedDeriv 2 (y2 · τ T) u) (iteratedDeriv 2 (y3 · τ T) u)
  refine ((((hθ.sin.neg.mul hdθ).mul hdx).add (hθ.cos.mul hd2x)).add
    (((hθ.cos.mul hdθ).mul hdy).add (hθ.sin.mul hd2y))).of_eq (fun ε ↦ ?_)
    (by ring) (by ring) (by ring) (by ring)
  have hinner : (fun s ↦ twoScaleH1 (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
      (pertTheta θ1 θ2 θ3 ε) s τ T) =
      fun s ↦ Real.cos (0 + ε * θ1 s τ T + ε ^ 2 * θ2 s τ T + ε ^ 3 * θ3 s τ T) *
          (nu + ε * deriv (x1 · τ T) s + ε ^ 2 * deriv (x2 · τ T) s +
            ε ^ 3 * deriv (x3 · τ T) s) +
        Real.sin (0 + ε * θ1 s τ T + ε ^ 2 * θ2 s τ T + ε ^ 3 * θ3 s τ T) *
          (0 + ε * deriv (y1 · τ T) s + ε ^ 2 * deriv (y2 · τ T) s +
            ε ^ 3 * deriv (y3 · τ T) s) := funext fun s ↦ by
    rw [twoScaleH1_def, deriv_pertX_u_eq nu x1 x2 x3 ε s τ T
      (hx1.differentiable (by decide) s) (hx2.differentiable (by decide) s)
      (hx3.differentiable (by decide) s),
      deriv_pertY_u_eq y1 y2 y3 ε s τ T
      (hy1.differentiable (by decide) s) (hy2.differentiable (by decide) s)
      (hy3.differentiable (by decide) s), pertTheta_def]; simp only [zero_add]
  have hdP := hasDerivAt_cubic_lin 0 ε (hθ1.differentiable (by decide) u)
    (hθ2.differentiable (by decide) u) (hθ3.differentiable (by decide) u)
  have hdX := hasDerivAt_cubic_deriv_u nu ε hx1 hx2 hx3 (u := u)
  have hdY := hasDerivAt_cubic_deriv_u 0 ε hy1 hy2 hy3 (u := u)
  rw [hinner, ((hdP.cos.fun_mul hdX).fun_add (hdP.sin.fun_mul hdY)).deriv]

private theorem hasJets3_deriv_u_twoScaleH2_pert (nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : ContDiff ℝ 2 (x1 · τ T)) (hx2 : ContDiff ℝ 2 (x2 · τ T))
    (hx3 : ContDiff ℝ 2 (x3 · τ T)) (hy1 : ContDiff ℝ 2 (y1 · τ T))
    (hy2 : ContDiff ℝ 2 (y2 · τ T)) (hy3 : ContDiff ℝ 2 (y3 · τ T))
    (hθ1 : ContDiff ℝ 2 (θ1 · τ T)) (hθ2 : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3 : ContDiff ℝ 2 (θ3 · τ T)) :
    let dx1 := deriv (fun s ↦ x1 s τ T) u; let dx2 := deriv (fun s ↦ x2 s τ T) u
    let dy1 := deriv (fun s ↦ y1 s τ T) u; let dθ1 := deriv (fun s ↦ θ1 s τ T) u
    let dθ2 := deriv (fun s ↦ θ2 s τ T) u; let dθ3 := deriv (fun s ↦ θ3 s τ T) u
    let d2x1 := iteratedDeriv 2 (fun s ↦ x1 s τ T) u
    let d2x2 := iteratedDeriv 2 (fun s ↦ x2 s τ T) u
    let d2y1 := iteratedDeriv 2 (fun s ↦ y1 s τ T) u
    let d2y2 := iteratedDeriv 2 (fun s ↦ y2 s τ T) u
    let d2y3 := iteratedDeriv 2 (fun s ↦ y3 s τ T) u
    HasJets3 (fun ε ↦ deriv (fun s ↦ twoScaleH2 (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
        (pertTheta θ1 θ2 θ3 ε) s τ T) u)
      0 (d2y1 - nu * dθ1) (d2y2 - nu * dθ2 - dθ1 * dx1 - θ1 u τ T * d2x1)
      (d2y3 - nu * dθ3 + (1 / 2) * nu * θ1 u τ T ^ 2 * dθ1 -
        dθ1 * dx2 - dθ2 * dx1 - θ1 u τ T * d2x2 - θ2 u τ T * d2x1 -
        (1 / 2) * θ1 u τ T ^ 2 * d2y1 - θ1 u τ T * dθ1 * dy1) := by
  dsimp only
  have hθ := hasJets3_cubic 0 (θ1 u τ T) (θ2 u τ T) (θ3 u τ T)
  have hdθ := hasJets3_cubic 0 (deriv (θ1 · τ T) u) (deriv (θ2 · τ T) u) (deriv (θ3 · τ T) u)
  have hdx := hasJets3_cubic nu (deriv (x1 · τ T) u) (deriv (x2 · τ T) u) (deriv (x3 · τ T) u)
  have hd2x := hasJets3_cubic 0 (iteratedDeriv 2 (x1 · τ T) u)
    (iteratedDeriv 2 (x2 · τ T) u) (iteratedDeriv 2 (x3 · τ T) u)
  have hdy := hasJets3_cubic 0 (deriv (y1 · τ T) u) (deriv (y2 · τ T) u) (deriv (y3 · τ T) u)
  have hd2y := hasJets3_cubic 0 (iteratedDeriv 2 (y1 · τ T) u)
    (iteratedDeriv 2 (y2 · τ T) u) (iteratedDeriv 2 (y3 · τ T) u)
  refine ((((hθ.cos.neg.mul hdθ).mul hdx).add (hθ.sin.neg.mul hd2x)).add
    (((hθ.sin.neg.mul hdθ).mul hdy).add (hθ.cos.mul hd2y))).of_eq (fun ε ↦ ?_)
    (by ring) (by ring) (by ring) (by ring)
  have hinner : (fun s ↦ twoScaleH2 (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
      (pertTheta θ1 θ2 θ3 ε) s τ T) =
      fun s ↦ -Real.sin (0 + ε * θ1 s τ T + ε ^ 2 * θ2 s τ T + ε ^ 3 * θ3 s τ T) *
          (nu + ε * deriv (x1 · τ T) s + ε ^ 2 * deriv (x2 · τ T) s +
            ε ^ 3 * deriv (x3 · τ T) s) +
        Real.cos (0 + ε * θ1 s τ T + ε ^ 2 * θ2 s τ T + ε ^ 3 * θ3 s τ T) *
          (0 + ε * deriv (y1 · τ T) s + ε ^ 2 * deriv (y2 · τ T) s +
            ε ^ 3 * deriv (y3 · τ T) s) := funext fun s ↦ by
    rw [twoScaleH2_def, deriv_pertX_u_eq nu x1 x2 x3 ε s τ T
      (hx1.differentiable (by decide) s) (hx2.differentiable (by decide) s)
      (hx3.differentiable (by decide) s),
      deriv_pertY_u_eq y1 y2 y3 ε s τ T
      (hy1.differentiable (by decide) s) (hy2.differentiable (by decide) s)
      (hy3.differentiable (by decide) s), pertTheta_def]; simp only [zero_add]
  have hdP := hasDerivAt_cubic_lin 0 ε (hθ1.differentiable (by decide) u)
    (hθ2.differentiable (by decide) u) (hθ3.differentiable (by decide) u)
  have hdX := hasDerivAt_cubic_deriv_u nu ε hx1 hx2 hx3 (u := u)
  have hdY := hasDerivAt_cubic_deriv_u 0 ε hy1 hy2 hy3 (u := u)
  rw [hinner, (((hdP.sin.fun_neg).fun_mul hdX).fun_add (hdP.cos.fun_mul hdY)).deriv]; ring

private theorem twoScaleDt_pertX_eq (nu : ℝ) (x1 x2 x3 : TwoScaleField) (ε u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (x1 u · T) τ) (hx2τ : DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) (hx1T : DifferentiableAt ℝ (x1 u τ ·) T)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T) :
    twoScaleDt ε (pertX nu x1 x2 x3 ε) u τ T =
      (ε * deriv (x1 u · T) τ + ε ^ 2 * deriv (x2 u · T) τ + ε ^ 3 * deriv (x3 u · T) τ) +
      ε ^ 2 * (ε * deriv (x1 u τ ·) T + ε ^ 2 * deriv (x2 u τ ·) T +
        ε ^ 3 * deriv (x3 u τ ·) T) := by
  rw [twoScaleDt_def]
  have hdτ := (hasDerivAt_cubic_lin (nu * u) ε hx1τ hx2τ hx3τ).deriv
  have hdT := (hasDerivAt_cubic_lin (nu * u) ε hx1T hx2T hx3T).deriv
  simp only [pertX_apply, hdτ, hdT, zero_add]

private theorem twoScaleDt_pertY_eq (y1 y2 y3 : TwoScaleField) (ε u τ T : ℝ)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    twoScaleDt ε (pertY y1 y2 y3 ε) u τ T =
      (ε * deriv (y1 u · T) τ + ε ^ 2 * deriv (y2 u · T) τ + ε ^ 3 * deriv (y3 u · T) τ) +
      ε ^ 2 * (ε * deriv (y1 u τ ·) T + ε ^ 2 * deriv (y2 u τ ·) T +
        ε ^ 3 * deriv (y3 u τ ·) T) := by
  rw [twoScaleDt_def]
  have hdτ := (((hy1τ.hasDerivAt.const_mul ε).fun_add
    (hy2τ.hasDerivAt.const_mul (ε ^ 2))).fun_add (hy3τ.hasDerivAt.const_mul (ε ^ 3))).deriv
  have hdT := (((hy1T.hasDerivAt.const_mul ε).fun_add
    (hy2T.hasDerivAt.const_mul (ε ^ 2))).fun_add (hy3T.hasDerivAt.const_mul (ε ^ 3))).deriv
  simp only [pertY_apply, hdτ, hdT]

private theorem hasJets3_twoScaleV1_pert (nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (x1 u · T) τ) (hx2τ : DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) (hx1T : DifferentiableAt ℝ (x1 u τ ·) T)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    HasJets3 (fun ε ↦ twoScaleV1 ε (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
        (pertTheta θ1 θ2 θ3 ε) u τ T)
      0 (deriv (fun s ↦ x1 u s T) τ)
      (deriv (fun s ↦ x2 u s T) τ + θ1 u τ T * deriv (fun s ↦ y1 u s T) τ)
      (deriv (fun s ↦ x3 u s T) τ + deriv (fun S ↦ x1 u τ S) T -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ x1 u s T) τ +
        θ1 u τ T * deriv (fun s ↦ y2 u s T) τ + θ2 u τ T * deriv (fun s ↦ y1 u s T) τ) := by
  have hθ := hasJets3_cubic 0 (θ1 u τ T) (θ2 u τ T) (θ3 u τ T)
  have hdtX := hasJets3_quintic35 (deriv (x1 u · T) τ) (deriv (x2 u · T) τ) (deriv (x3 u · T) τ)
    (deriv (x1 u τ ·) T) (deriv (x2 u τ ·) T) (deriv (x3 u τ ·) T)
  have hdtY := hasJets3_quintic35 (deriv (y1 u · T) τ) (deriv (y2 u · T) τ) (deriv (y3 u · T) τ)
    (deriv (y1 u τ ·) T) (deriv (y2 u τ ·) T) (deriv (y3 u τ ·) T)
  refine ((hθ.cos.mul hdtX).add (hθ.sin.mul hdtY)).of_eq (fun ε ↦ ?_)
    (by ring) (by ring) (by ring) (by ring)
  rw [twoScaleV1_def, twoScaleDt_pertX_eq nu x1 x2 x3 ε u τ T hx1τ hx2τ hx3τ hx1T hx2T hx3T,
    twoScaleDt_pertY_eq y1 y2 y3 ε u τ T hy1τ hy2τ hy3τ hy1T hy2T hy3T, pertTheta_def]
  simp only [zero_add]

private theorem hasJets3_twoScaleV2_pert (nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (x1 u · T) τ) (hx2τ : DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) (hx1T : DifferentiableAt ℝ (x1 u τ ·) T)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    HasJets3 (fun ε ↦ twoScaleV2 ε (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε)
        (pertTheta θ1 θ2 θ3 ε) u τ T)
      0 (deriv (fun s ↦ y1 u s T) τ)
      (deriv (fun s ↦ y2 u s T) τ - θ1 u τ T * deriv (fun s ↦ x1 u s T) τ)
      (deriv (fun s ↦ y3 u s T) τ + deriv (fun S ↦ y1 u τ S) T -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 u s T) τ -
        θ1 u τ T * deriv (fun s ↦ x2 u s T) τ - θ2 u τ T * deriv (fun s ↦ x1 u s T) τ) := by
  have hθ := hasJets3_cubic 0 (θ1 u τ T) (θ2 u τ T) (θ3 u τ T)
  have hdtX := hasJets3_quintic35 (deriv (x1 u · T) τ) (deriv (x2 u · T) τ) (deriv (x3 u · T) τ)
    (deriv (x1 u τ ·) T) (deriv (x2 u τ ·) T) (deriv (x3 u τ ·) T)
  have hdtY := hasJets3_quintic35 (deriv (y1 u · T) τ) (deriv (y2 u · T) τ) (deriv (y3 u · T) τ)
    (deriv (y1 u τ ·) T) (deriv (y2 u τ ·) T) (deriv (y3 u τ ·) T)
  refine ((hθ.sin.neg.mul hdtX).add (hθ.cos.mul hdtY)).of_eq (fun ε ↦ ?_)
    (by ring) (by ring) (by ring) (by ring)
  rw [twoScaleV2_def, twoScaleDt_pertX_eq nu x1 x2 x3 ε u τ T hx1τ hx2τ hx3τ hx1T hx2T hx3T,
    twoScaleDt_pertY_eq y1 y2 y3 ε u τ T hy1τ hy2τ hy3τ hy1T hy2T hy3T, pertTheta_def]
  simp only [zero_add]

private theorem hasJets3_twoScaleOmega_pert (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ) (hθ2τ : DifferentiableAt ℝ (θ2 u · T) τ)
    (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) (hθ1T : DifferentiableAt ℝ (θ1 u τ ·) T)
    (hθ2T : DifferentiableAt ℝ (θ2 u τ ·) T) (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T) :
    HasJets3 (fun ε ↦ twoScaleOmega ε (pertTheta θ1 θ2 θ3 ε) u τ T)
      0 (deriv (fun s ↦ θ1 u s T) τ) (deriv (fun s ↦ θ2 u s T) τ)
      (deriv (fun s ↦ θ3 u s T) τ + deriv (fun S ↦ θ1 u τ S) T) :=
  (hasJets3_quintic35 (deriv (θ1 u · T) τ) (deriv (θ2 u · T) τ) (deriv (θ3 u · T) τ)
    (deriv (θ1 u τ ·) T) (deriv (θ2 u τ ·) T) (deriv (θ3 u τ ·) T)).of_eq
    (fun ε ↦ by
      have hpt : pertTheta θ1 θ2 θ3 ε = pertY θ1 θ2 θ3 ε :=
        funext fun u ↦ funext fun τ ↦ funext fun T ↦ by simp only [pertTheta_apply, pertY_apply]
      rw [twoScaleOmega_def, hpt]
      exact twoScaleDt_pertY_eq θ1 θ2 θ3 ε u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T)
    rfl rfl rfl rfl

private theorem twoScaleBalance1_pert_eq (kt1 kt2 gt1 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance1 kt1 kt2 gt1 ε x y θ u τ T =
      gt1 * twoScaleV1 ε x y θ u τ T -
        (kt1 * deriv (fun s ↦ twoScaleH1 x y θ s τ T) u -
          twoScalePi θ u τ T * (kt2 * twoScaleH2 x y θ u τ T)) := by
  rw [twoScaleBalance1_def, stressF2_def]
  have hlin : (fun s ↦ stressF1 kt1 (twoScaleH1 x y θ s τ T)) =
      fun s ↦ kt1 * twoScaleH1 x y θ s τ T - kt1 := funext fun s ↦ by rw [stressF1_def]; ring
  rw [hlin, deriv_sub_const, deriv_const_mul_field]

private theorem twoScaleBalance2_pert_eq (kt1 kt2 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance2 kt1 kt2 ε x y θ u τ T =
      twoScaleV2 ε x y θ u τ T -
        (kt2 * deriv (fun s ↦ twoScaleH2 x y θ s τ T) u +
          twoScalePi θ u τ T * (kt1 * (twoScaleH1 x y θ u τ T - 1))) := by
  rw [twoScaleBalance2_def, stressF1_def]
  have hlin : (fun s ↦ stressF2 kt2 (twoScaleH2 x y θ s τ T)) =
      fun s ↦ kt2 * twoScaleH2 x y θ s τ T := funext fun s ↦ stressF2_def kt2 _
  rw [hlin, deriv_const_mul_field]

private theorem twoScaleBalance3_pert_eq (kt1 kt2 gt3 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance3 kt1 kt2 gt3 ε x y θ u τ T =
      gt3 * twoScaleOmega ε θ u τ T -
        (deriv (fun s ↦ twoScalePi θ s τ T) u +
          twoScaleH1 x y θ u τ T * (kt2 * twoScaleH2 x y θ u τ T) -
          twoScaleH2 x y θ u τ T * (kt1 * (twoScaleH1 x y θ u τ T - 1))) := by
  rw [twoScaleBalance3_def, stressF1_def, stressF2_def]
  have hlin : (fun s ↦ momentM 1 (twoScalePi θ s τ T)) = fun s ↦ twoScalePi θ s τ T :=
    funext fun s ↦ by rw [momentM_def, one_mul]
  rw [hlin]

/-! ### Section 1: `O(ε)` Balance and Follower-Force Jets -/

/-- Leading-order $\mathcal{O}(\varepsilon)$ longitudinal force-balance jet $\mathcal{J}_1$ of
`twoScaleBalance1`: $\tilde{\gamma}_1 \partial_\tau x^{(1)} - \tilde{k}_1 \partial_u^2
x^{(1)}$. -/
theorem jet1_twoScaleBalance1 (kt1 kt2 gt1 nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1u : ContDiff ℝ 2 (x1 · τ T)) (hx2u : ContDiff ℝ 2 (x2 · τ T))
    (hx3u : ContDiff ℝ 2 (x3 · τ T)) (hy1u : ContDiff ℝ 2 (y1 · τ T))
    (hy2u : ContDiff ℝ 2 (y2 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ2u : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx1τ : DifferentiableAt ℝ (x1 u · T) τ) (hx2τ : DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) (hx1T : DifferentiableAt ℝ (x1 u τ ·) T)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet1 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt1 * deriv (fun s ↦ x1 u s T) τ - kt1 * iteratedDeriv 2 (fun s ↦ x1 s τ T) u := by
  have hV := hasJets3_twoScaleV1_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T
  have hdH1 := hasJets3_deriv_u_twoScaleH1_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1u hx2u hx3u hy1u hy2u hy3u hθ1u hθ2u hθ3u
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 u τ T
    (hθ1u.differentiable (by decide) u) (hθ2u.differentiable (by decide) u)
    (hθ3u.differentiable (by decide) u)
  have hH2 := hasJets3_twoScaleH2_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (hx1u.differentiable (by decide) u) (hx2u.differentiable (by decide) u)
    (hx3u.differentiable (by decide) u) (hy1u.differentiable (by decide) u)
    (hy2u.differentiable (by decide) u) (hy3u.differentiable (by decide) u)
  have htot := ((hV.const_mul gt1).sub ((hdH1.const_mul kt1).sub
    (hPi.mul (hH2.const_mul kt2)))).of_eq
    (fun ε ↦ twoScaleBalance1_pert_eq kt1 kt2 gt1 ε _ _ _ u τ T) rfl rfl rfl rfl
  rw [htot.jets.2.1]; ring

/-- Leading-order $\mathcal{O}(\varepsilon)$ transverse force-balance jet $\mathcal{J}_1$ of
`twoScaleBalance2` under base equilibrium $\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$:
$\partial_\tau y^{(1)} - (\tilde{k}_2 \partial_u^2 y^{(1)} - \mu \partial_u \theta^{(1)})$. -/
theorem jet1_twoScaleBalance2 {kt1 kt2 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1u : ContDiff ℝ 2 (x1 · τ T)) (hx2u : ContDiff ℝ 2 (x2 · τ T))
    (hx3u : ContDiff ℝ 2 (x3 · τ T)) (hy1u : ContDiff ℝ 2 (y1 · τ T))
    (hy2u : ContDiff ℝ 2 (y2 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ2u : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx1τ : DifferentiableAt ℝ (x1 u · T) τ) (hx2τ : DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) (hx1T : DifferentiableAt ℝ (x1 u τ ·) T)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet1 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y1 u s T) τ -
        (kt2 * iteratedDeriv 2 (fun s ↦ y1 s τ T) u -
          anisoMu kt2 nu Fc * deriv (fun s ↦ θ1 s τ T) u) := by
  have hV := hasJets3_twoScaleV2_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T
  have hdH2 := hasJets3_deriv_u_twoScaleH2_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1u hx2u hx3u hy1u hy2u hy3u hθ1u hθ2u hθ3u
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 u τ T
    (hθ1u.differentiable (by decide) u) (hθ2u.differentiable (by decide) u)
    (hθ3u.differentiable (by decide) u)
  have hH1 := hasJets3_twoScaleH1_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (hx1u.differentiable (by decide) u) (hx2u.differentiable (by decide) u)
    (hx3u.differentiable (by decide) u) (hy1u.differentiable (by decide) u)
    (hy2u.differentiable (by decide) u) (hy3u.differentiable (by decide) u)
  have hF1 := (hH1.sub (hasJets3_const 1)).const_mul kt1
  have htot := (hV.sub ((hdH2.const_mul kt2).add (hPi.mul hF1))).of_eq
    (fun ε ↦ twoScaleBalance2_pert_eq kt1 kt2 ε _ _ _ u τ T) rfl rfl rfl rfl
  rw [htot.jets.2.1, anisoMu_def]
  linear_combination -deriv (fun s ↦ θ1 s τ T) u * hFc

/-- Leading-order $\mathcal{O}(\varepsilon)$ torque-balance jet $\mathcal{J}_1$ of
`twoScaleBalance3` under base equilibrium $\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$:
$\tilde{\gamma}_3 \partial_\tau \theta^{(1)} - (\partial_u^2 \theta^{(1)} + \mu (\partial_u y^{(1)}
- \nu \theta^{(1)}))$. -/
theorem jet1_twoScaleBalance3 {kt1 kt2 gt3 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1u : DifferentiableAt ℝ (x1 · τ T) u) (hx2u : DifferentiableAt ℝ (x2 · τ T) u)
    (hx3u : DifferentiableAt ℝ (x3 · τ T) u) (hy1u : DifferentiableAt ℝ (y1 · τ T) u)
    (hy2u : DifferentiableAt ℝ (y2 · τ T) u) (hy3u : DifferentiableAt ℝ (y3 · τ T) u)
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ2u : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ) (hθ2τ : DifferentiableAt ℝ (θ2 u · T) τ)
    (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) (hθ1T : DifferentiableAt ℝ (θ1 u τ ·) T)
    (hθ2T : DifferentiableAt ℝ (θ2 u τ ·) T) (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T) :
    jet1 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt3 * deriv (fun s ↦ θ1 u s T) τ -
        (iteratedDeriv 2 (fun s ↦ θ1 s τ T) u +
          anisoMu kt2 nu Fc * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T)) := by
  have hOm := hasJets3_twoScaleOmega_pert θ1 θ2 θ3 u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T
  have hdPi := hasJets3_deriv_u_twoScalePi_pert θ1 θ2 θ3 u τ T hθ1u hθ2u hθ3u
  have hH1 := hasJets3_twoScaleH1_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1u hx2u hx3u hy1u hy2u hy3u
  have hH2 := hasJets3_twoScaleH2_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1u hx2u hx3u hy1u hy2u hy3u
  have hF1 := (hH1.sub (hasJets3_const 1)).const_mul kt1
  have hF2 := hH2.const_mul kt2
  have htot := ((hOm.const_mul gt3).sub ((hdPi.add (hH1.mul hF2)).sub (hH2.mul hF1))).of_eq
    (fun ε ↦ twoScaleBalance3_pert_eq kt1 kt2 gt3 ε _ _ _ u τ T) rfl rfl rfl rfl
  rw [htot.jets.2.1, anisoMu_def]
  linear_combination (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) * hFc

/-- Leading-order $\mathcal{O}(\varepsilon)$ longitudinal follower-force boundary jet
$\mathcal{J}_1$ at $u = 1$ under $\tilde{\mathcal{F}}(\varepsilon) = \tilde{\mathcal{F}}_c +
\varepsilon^2 \chi$: $\tilde{k}_1 \partial_u x^{(1)}(1, \tau, T)$. -/
theorem jet1_twoScaleFollowerResidual1 (kt1 Fc χ nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (x1 · τ T) 1) (hx2 : DifferentiableAt ℝ (x2 · τ T) 1)
    (hx3 : DifferentiableAt ℝ (x3 · τ T) 1) (hy1 : DifferentiableAt ℝ (y1 · τ T) 1)
    (hy2 : DifferentiableAt ℝ (y2 · τ T) 1) (hy3 : DifferentiableAt ℝ (y3 · τ T) 1) :
    jet1 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt1 * deriv (fun s ↦ x1 s τ T) 1 := by
  have hH1 := hasJets3_twoScaleH1_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 1 τ T hx1 hx2 hx3 hy1 hy2 hy3
  have hFt : HasJets3 (fun ε ↦ Fc + ε ^ 2 * χ) Fc 0 χ 0 :=
    (hasJets3_cubic Fc 0 χ 0).of_eq (fun _ ↦ by ring) rfl rfl rfl rfl
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
      (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    (((hH1.sub (hasJets3_const 1)).const_mul kt1).add hFt).of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual1_def, stressF1_def]) rfl rfl rfl rfl
  rw [htot.jets.2.1]; ring

/-- Leading-order $\mathcal{O}(\varepsilon)$ shear follower-force boundary jet $\mathcal{J}_1$ at
$u = 1$: $\tilde{k}_2 (\partial_u y^{(1)}(1, \tau, T) - \nu \theta^{(1)}(1, \tau, T))$. -/
theorem jet1_twoScaleFollowerResidual2 (kt2 nu : ℝ)
    (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (x1 · τ T) 1) (hx2 : DifferentiableAt ℝ (x2 · τ T) 1)
    (hx3 : DifferentiableAt ℝ (x3 · τ T) 1) (hy1 : DifferentiableAt ℝ (y1 · τ T) 1)
    (hy2 : DifferentiableAt ℝ (y2 · τ T) 1) (hy3 : DifferentiableAt ℝ (y3 · τ T) 1) :
    jet1 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt2 * (deriv (fun s ↦ y1 s τ T) 1 - nu * θ1 1 τ T) := by
  have hH2 := hasJets3_twoScaleH2_pert nu x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 1 τ T hx1 hx2 hx3 hy1 hy2 hy3
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual2 kt2
      (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    (hH2.const_mul kt2).of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual2_def, stressF2_def]) rfl rfl rfl rfl
  exact htot.jets.2.1

/-- Leading-order $\mathcal{O}(\varepsilon)$ moment boundary jet $\mathcal{J}_1$ at $u = 1$:
$\partial_u \theta^{(1)}(1, \tau, T)$. -/
theorem jet1_twoScaleFollowerResidual3 (θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) 1) (hθ2 : DifferentiableAt ℝ (θ2 · τ T) 1)
    (hθ3 : DifferentiableAt ℝ (θ3 · τ T) 1) :
    jet1 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) =
      deriv (fun s ↦ θ1 s τ T) 1 := by
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 1 τ T hθ1 hθ2 hθ3
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    hPi.of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual3_def, momentM_def, one_mul]) rfl rfl rfl rfl
  exact htot.jets.2.1

/-! ### Section 2: `O(ε²)` Balance and Follower-Force Jets on the Transverse Branch `x₁ = 0` -/

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ longitudinal force-balance jet $\mathcal{J}_2$ of
`twoScaleBalance1` on the transverse branch $x^{(1)} = 0$ in shear-stretch anisotropic generality:
$\tilde{\gamma}_1 (\partial_\tau x^{(2)} + \theta^{(1)} \partial_\tau y^{(1)}) -
(\tilde{k}_1 \partial_u^2 x^{(2)} + (\tilde{k}_1 - \tilde{k}_2) \partial_u \theta^{(1)}
(\partial_u y^{(1)} - \nu \theta^{(1)}) + \tilde{k}_1 \theta^{(1)} \partial_u^2 y^{(1)})$. -/
theorem jet2_twoScaleBalance1_transverse (kt1 kt2 gt1 nu : ℝ)
    {x1 : TwoScaleField} (hx1 : x1 = 0)
    (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy2u : ContDiff ℝ 2 (y2 · τ T))
    (hy3u : ContDiff ℝ 2 (y3 · τ T)) (hθ1u : ContDiff ℝ 2 (θ1 · τ T))
    (hθ2u : ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet2 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt1 * (deriv (fun s ↦ x2 u s T) τ + θ1 u τ T * deriv (fun s ↦ y1 u s T) τ) -
        (kt1 * iteratedDeriv 2 (fun s ↦ x2 s τ T) u +
          (kt1 - kt2) * deriv (fun s ↦ θ1 s τ T) u *
            (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
          kt1 * θ1 u τ T * iteratedDeriv 2 (fun s ↦ y1 s τ T) u) := by
  subst hx1
  have hV := hasJets3_twoScaleV1_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) hx2τ hx3τ (differentiableAt_const 0) hx2T hx3T
    hy1τ hy2τ hy3τ hy1T hy2T hy3T
  have hdH1 := hasJets3_deriv_u_twoScaleH1_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    contDiff_const hx2u hx3u hy1u hy2u hy3u hθ1u hθ2u hθ3u
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 u τ T
    (hθ1u.differentiable (by decide) u) (hθ2u.differentiable (by decide) u)
    (hθ3u.differentiable (by decide) u)
  have hH2 := hasJets3_twoScaleH2_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) (hx2u.differentiable (by decide) u)
    (hx3u.differentiable (by decide) u) (hy1u.differentiable (by decide) u)
    (hy2u.differentiable (by decide) u) (hy3u.differentiable (by decide) u)
  have htot : HasJets3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
      (pertX nu 0 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) _ _ _ _ :=
    ((hV.const_mul gt1).sub ((hdH1.const_mul kt1).sub
      (hPi.mul (hH2.const_mul kt2)))).of_eq
      (fun ε ↦ twoScaleBalance1_pert_eq kt1 kt2 gt1 ε _ _ _ u τ T) rfl rfl rfl rfl
  rw [htot.jets.2.2.1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ transverse force-balance jet $\mathcal{J}_2$ of
`twoScaleBalance2` under base equilibrium $\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$ and
$x^{(1)} = 0$: $\partial_\tau y^{(2)} - (\tilde{k}_2 \partial_u^2 y^{(2)} - \mu \partial_u
\theta^{(2)})$. -/
theorem jet2_twoScaleBalance2_transverse {kt1 kt2 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {x1 : TwoScaleField} (hx1 : x1 = 0)
    (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy2u : ContDiff ℝ 2 (y2 · τ T))
    (hy3u : ContDiff ℝ 2 (y3 · τ T)) (hθ1u : ContDiff ℝ 2 (θ1 · τ T))
    (hθ2u : ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet2 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y2 u s T) τ -
        (kt2 * iteratedDeriv 2 (fun s ↦ y2 s τ T) u -
          anisoMu kt2 nu Fc * deriv (fun s ↦ θ2 s τ T) u) := by
  subst hx1
  have hV := hasJets3_twoScaleV2_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) hx2τ hx3τ (differentiableAt_const 0) hx2T hx3T
    hy1τ hy2τ hy3τ hy1T hy2T hy3T
  have hdH2 := hasJets3_deriv_u_twoScaleH2_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    contDiff_const hx2u hx3u hy1u hy2u hy3u hθ1u hθ2u hθ3u
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 u τ T
    (hθ1u.differentiable (by decide) u) (hθ2u.differentiable (by decide) u)
    (hθ3u.differentiable (by decide) u)
  have hH1 := hasJets3_twoScaleH1_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) (hx2u.differentiable (by decide) u)
    (hx3u.differentiable (by decide) u) (hy1u.differentiable (by decide) u)
    (hy2u.differentiable (by decide) u) (hy3u.differentiable (by decide) u)
  have hF1 := (hH1.sub (hasJets3_const 1)).const_mul kt1
  have htot : HasJets3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
      (pertX nu 0 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) _ _ _ _ :=
    (hV.sub ((hdH2.const_mul kt2).add (hPi.mul hF1))).of_eq
      (fun ε ↦ twoScaleBalance2_pert_eq kt1 kt2 ε _ _ _ u τ T) rfl rfl rfl rfl
  have hd2_0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) u = 0 := by simp
  rw [htot.jets.2.2.1, anisoMu_def]
  simp only [Pi.zero_apply, deriv_const, hd2_0]
  linear_combination -deriv (fun s ↦ θ2 s τ T) u * hFc

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ torque-balance jet $\mathcal{J}_2$ of `twoScaleBalance3`
under base equilibrium $\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$ and $x^{(1)} = 0$:
$\tilde{\gamma}_3 \partial_\tau \theta^{(2)} - (\partial_u^2 \theta^{(2)} + \mu (\partial_u y^{(2)}
- \nu \theta^{(2)}))$. -/
theorem jet2_twoScaleBalance3_transverse {kt1 kt2 gt3 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {x1 : TwoScaleField} (hx1 : x1 = 0)
    (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : DifferentiableAt ℝ (x2 · τ T) u) (hx3u : DifferentiableAt ℝ (x3 · τ T) u)
    (hy1u : DifferentiableAt ℝ (y1 · τ T) u) (hy2u : DifferentiableAt ℝ (y2 · τ T) u)
    (hy3u : DifferentiableAt ℝ (y3 · τ T) u)
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ2u : ContDiff ℝ 2 (θ2 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ) (hθ2τ : DifferentiableAt ℝ (θ2 u · T) τ)
    (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) (hθ1T : DifferentiableAt ℝ (θ1 u τ ·) T)
    (hθ2T : DifferentiableAt ℝ (θ2 u τ ·) T) (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T) :
    jet2 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt3 * deriv (fun s ↦ θ2 u s T) τ -
        (iteratedDeriv 2 (fun s ↦ θ2 s τ T) u +
          anisoMu kt2 nu Fc * (deriv (fun s ↦ y2 s τ T) u - nu * θ2 u τ T)) := by
  subst hx1
  have hOm := hasJets3_twoScaleOmega_pert θ1 θ2 θ3 u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T
  have hdPi := hasJets3_deriv_u_twoScalePi_pert θ1 θ2 θ3 u τ T hθ1u hθ2u hθ3u
  have hH1 := hasJets3_twoScaleH1_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) hx2u hx3u hy1u hy2u hy3u
  have hH2 := hasJets3_twoScaleH2_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) hx2u hx3u hy1u hy2u hy3u
  have hF1 := (hH1.sub (hasJets3_const 1)).const_mul kt1
  have hF2 := hH2.const_mul kt2
  have htot : HasJets3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
      (pertX nu 0 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) _ _ _ _ :=
    ((hOm.const_mul gt3).sub ((hdPi.add (hH1.mul hF2)).sub (hH2.mul hF1))).of_eq
      (fun ε ↦ twoScaleBalance3_pert_eq kt1 kt2 gt3 ε _ _ _ u τ T) rfl rfl rfl rfl
  rw [htot.jets.2.2.1, anisoMu_def]
  simp only [Pi.zero_apply, deriv_const]
  linear_combination (deriv (fun s ↦ y2 s τ T) u - nu * θ2 u τ T) * hFc

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ longitudinal follower-force boundary jet $\mathcal{J}_2$
at $u = 1$ under $\tilde{\mathcal{F}}(\varepsilon) = \tilde{\mathcal{F}}_c + \varepsilon^2 \chi$
and $x^{(1)} = 0$: $\tilde{k}_1 (\partial_u x^{(2)}(1) + \theta^{(1)}(1)(\partial_u y^{(1)}(1) -
\nu \theta^{(1)}(1)) + \frac{1}{2} \nu \theta^{(1)}(1)^2) + \chi$. -/
theorem jet2_twoScaleFollowerResidual1_transverse (kt1 Fc χ nu : ℝ)
    {x1 : TwoScaleField} (hx1 : x1 = 0)
    (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hx2 : DifferentiableAt ℝ (x2 · τ T) 1) (hx3 : DifferentiableAt ℝ (x3 · τ T) 1)
    (hy1 : DifferentiableAt ℝ (y1 · τ T) 1) (hy2 : DifferentiableAt ℝ (y2 · τ T) 1)
    (hy3 : DifferentiableAt ℝ (y3 · τ T) 1) :
    jet2 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt1 * (deriv (fun s ↦ x2 s τ T) 1 +
          θ1 1 τ T * (deriv (fun s ↦ y1 s τ T) 1 - nu * θ1 1 τ T) +
          (1 / 2) * nu * θ1 1 τ T ^ 2) + χ := by
  subst hx1
  have hH1 := hasJets3_twoScaleH1_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 1 τ T
    (differentiableAt_const 0) hx2 hx3 hy1 hy2 hy3
  have hFt : HasJets3 (fun ε ↦ Fc + ε ^ 2 * χ) Fc 0 χ 0 :=
    (hasJets3_cubic Fc 0 χ 0).of_eq (fun _ ↦ by ring) rfl rfl rfl rfl
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
      (pertX nu 0 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    (((hH1.sub (hasJets3_const 1)).const_mul kt1).add hFt).of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual1_def, stressF1_def]) rfl rfl rfl rfl
  rw [htot.jets.2.2.1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ shear follower-force boundary jet $\mathcal{J}_2$ at
$u = 1$ on $x^{(1)} = 0$: $\tilde{k}_2 (\partial_u y^{(2)}(1, \tau, T) -
\nu \theta^{(2)}(1, \tau, T))$. -/
theorem jet2_twoScaleFollowerResidual2_transverse (kt2 nu : ℝ)
    {x1 : TwoScaleField} (hx1 : x1 = 0)
    (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hx2 : DifferentiableAt ℝ (x2 · τ T) 1) (hx3 : DifferentiableAt ℝ (x3 · τ T) 1)
    (hy1 : DifferentiableAt ℝ (y1 · τ T) 1) (hy2 : DifferentiableAt ℝ (y2 · τ T) 1)
    (hy3 : DifferentiableAt ℝ (y3 · τ T) 1) :
    jet2 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt2 * (deriv (fun s ↦ y2 s τ T) 1 - nu * θ2 1 τ T) := by
  subst hx1
  have hH2 := hasJets3_twoScaleH2_pert nu 0 x2 x3 y1 y2 y3 θ1 θ2 θ3 1 τ T
    (differentiableAt_const 0) hx2 hx3 hy1 hy2 hy3
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual2 kt2
      (pertX nu 0 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    (hH2.const_mul kt2).of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual2_def, stressF2_def]) rfl rfl rfl rfl
  rw [htot.jets.2.2.1]
  simp only [Pi.zero_apply, deriv_const]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ moment boundary jet $\mathcal{J}_2$ at $u = 1$:
$\partial_u \theta^{(2)}(1, \tau, T)$. -/
theorem jet2_twoScaleFollowerResidual3_transverse (θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) 1) (hθ2 : DifferentiableAt ℝ (θ2 · τ T) 1)
    (hθ3 : DifferentiableAt ℝ (θ3 · τ T) 1) :
    jet2 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) =
      deriv (fun s ↦ θ2 s τ T) 1 := by
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 1 τ T hθ1 hθ2 hθ3
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    hPi.of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual3_def, momentM_def, one_mul]) rfl rfl rfl rfl
  exact htot.jets.2.2.1

/-! ### Section 3: `O(ε³)` Balance and Follower-Force Jets on `x₁ = y₂ = θ₂ = 0` -/

/-- Quadratic longitudinal strain $h_1^{(2)}(u, \tau, T) = \partial_u x^{(2)} +
\theta^{(1)}(\partial_u y^{(1)} - \nu \theta^{(1)}) + \frac{1}{2} \nu (\theta^{(1)})^2$ entering
the $\mathcal{O}(\varepsilon^2)$ constitutive stress $F_1^{(2)} = \tilde{k}_1 h_1^{(2)}$ and the
$\mathcal{O}(\varepsilon^3)$ balance laws. -/
noncomputable def cubicQuadStrainH1 (nu : ℝ) (x2 y1 θ1 : TwoScaleField) (u τ T : ℝ) : ℝ :=
  deriv (fun s ↦ x2 s τ T) u +
    θ1 u τ T * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
    (1 / 2) * nu * θ1 u τ T ^ 2

/-- Unapplied unfolding of `cubicQuadStrainH1`. -/
theorem cubicQuadStrainH1_def (nu : ℝ) (x2 y1 θ1 : TwoScaleField) :
    cubicQuadStrainH1 nu x2 y1 θ1 = fun u τ T ↦
      deriv (fun s ↦ x2 s τ T) u +
        θ1 u τ T * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
        (1 / 2) * nu * θ1 u τ T ^ 2 := by
  unfold cubicQuadStrainH1; rfl

@[simp, grind =]
theorem cubicQuadStrainH1_apply (nu : ℝ) (x2 y1 θ1 : TwoScaleField) (u τ T : ℝ) :
    cubicQuadStrainH1 nu x2 y1 θ1 u τ T =
      deriv (fun s ↦ x2 s τ T) u +
        θ1 u τ T * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
        (1 / 2) * nu * θ1 u τ T ^ 2 := by
  unfold cubicQuadStrainH1; rfl

/-- Cubic shear strain $h_2^{(3)}(u, \tau, T) = \partial_u y^{(3)} -
\nu(\theta^{(3)} - \frac{1}{6}(\theta^{(1)})^3) - \frac{1}{2}(\theta^{(1)})^2 \partial_u y^{(1)} -
\theta^{(1)} \partial_u x^{(2)}$ on the transverse branch $x^{(1)} = 0$. -/
noncomputable def cubicStrainH2 (nu : ℝ) (x2 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ) : ℝ :=
  deriv (fun s ↦ y3 s τ T) u - nu * (θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3) -
    (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 s τ T) u -
    θ1 u τ T * deriv (fun s ↦ x2 s τ T) u

/-- Unapplied unfolding of `cubicStrainH2`. -/
theorem cubicStrainH2_def (nu : ℝ) (x2 y1 y3 θ1 θ3 : TwoScaleField) :
    cubicStrainH2 nu x2 y1 y3 θ1 θ3 = fun u τ T ↦
      deriv (fun s ↦ y3 s τ T) u - nu * (θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3) -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 s τ T) u -
        θ1 u τ T * deriv (fun s ↦ x2 s τ T) u := by
  unfold cubicStrainH2; rfl

@[simp, grind =]
theorem cubicStrainH2_apply (nu : ℝ) (x2 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ) :
    cubicStrainH2 nu x2 y1 y3 θ1 θ3 u τ T =
      deriv (fun s ↦ y3 s τ T) u - nu * (θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3) -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 s τ T) u -
        θ1 u τ T * deriv (fun s ↦ x2 s τ T) u := by
  unfold cubicStrainH2; rfl

/-- Spatial derivative $\partial_u h_2^{(3)}$ of `cubicStrainH2`. -/
theorem deriv_cubicStrainH2_u (nu : ℝ) (x2 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hy1u : ContDiff ℝ 2 (y1 · τ T))
    (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : DifferentiableAt ℝ (θ1 · τ T) u) (hθ3u : DifferentiableAt ℝ (θ3 · τ T) u) :
    deriv (fun s ↦ cubicStrainH2 nu x2 y1 y3 θ1 θ3 s τ T) u =
      iteratedDeriv 2 (fun s ↦ y3 s τ T) u -
        nu * deriv (fun s ↦ θ3 s τ T) u +
        (1 / 2) * nu * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 s τ T) u -
        deriv (fun s ↦ θ1 s τ T) u * deriv (fun s ↦ x2 s τ T) u -
        θ1 u τ T * iteratedDeriv 2 (fun s ↦ x2 s τ T) u -
        (1 / 2) * θ1 u τ T ^ 2 * iteratedDeriv 2 (fun s ↦ y1 s τ T) u -
        θ1 u τ T * deriv (fun s ↦ θ1 s τ T) u * deriv (fun s ↦ y1 s τ T) u := by
  have hd_dy3 : HasDerivAt (fun s ↦ deriv (fun r ↦ y3 r τ T) s)
      (iteratedDeriv 2 (fun r ↦ y3 r τ T) u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((contDiff_one_deriv_of_two_real hy3u).differentiable one_ne_zero u).hasDerivAt
  have hd_dy1 : HasDerivAt (fun s ↦ deriv (fun r ↦ y1 r τ T) s)
      (iteratedDeriv 2 (fun r ↦ y1 r τ T) u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((contDiff_one_deriv_of_two_real hy1u).differentiable one_ne_zero u).hasDerivAt
  have hd_dx2 : HasDerivAt (fun s ↦ deriv (fun r ↦ x2 r τ T) s)
      (iteratedDeriv 2 (fun r ↦ x2 r τ T) u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((contDiff_one_deriv_of_two_real hx2u).differentiable one_ne_zero u).hasDerivAt
  have hdθ1 := hθ1u.hasDerivAt
  have hdθ3 := hθ3u.hasDerivAt
  have hd_θ1_2 : HasDerivAt (fun s ↦ θ1 s τ T ^ 2)
      (2 * θ1 u τ T * deriv (fun s ↦ θ1 s τ T) u) u := by
    convert hdθ1.fun_mul hdθ1 using 1
    · exact funext fun s ↦ sq _
    · ring
  have hd_θ1_3 : HasDerivAt (fun s ↦ θ1 s τ T ^ 3)
      (3 * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 s τ T) u) u := by
    convert hd_θ1_2.fun_mul hdθ1 using 1
    · exact funext fun s ↦ by ring
    · ring
  have htot := (((hd_dy3.fun_sub
    ((hdθ3.fun_sub (hd_θ1_3.const_mul (1 / 6))).const_mul nu)).fun_sub
    ((hd_θ1_2.const_mul (1 / 2)).fun_mul hd_dy1)).fun_sub (hdθ1.fun_mul hd_dx2))
  have hfun : (fun s ↦ cubicStrainH2 nu x2 y1 y3 θ1 θ3 s τ T) =
      fun s ↦ deriv (fun r ↦ y3 r τ T) s - nu * (θ3 s τ T - (1 / 6) * θ1 s τ T ^ 3) -
        (1 / 2) * θ1 s τ T ^ 2 * deriv (fun r ↦ y1 r τ T) s -
        θ1 s τ T * deriv (fun r ↦ x2 r τ T) s :=
    funext fun s ↦ cubicStrainH2_apply nu x2 y1 y3 θ1 θ3 s τ T
  rw [hfun, htot.deriv]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ longitudinal force-balance jet $\mathcal{J}_3$ of
`twoScaleBalance1` on $x^{(1)} = y^{(2)} = \theta^{(2)} = 0$:
$\tilde{\gamma}_1 \partial_\tau x^{(3)} - \tilde{k}_1 \partial_u^2 x^{(3)}$. -/
theorem jet3_twoScaleBalance1_cubic (kt1 kt2 gt1 nu : ℝ)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hy1T : DifferentiableAt ℝ (y1 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt1 * deriv (fun s ↦ x3 u s T) τ - kt1 * iteratedDeriv 2 (fun s ↦ x3 s τ T) u := by
  subst hx1; subst hy2; subst hθ2
  have hV := hasJets3_twoScaleV1_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    (differentiableAt_const 0) hx2τ hx3τ (differentiableAt_const 0) hx2T hx3T
    hy1τ (differentiableAt_const 0) hy3τ hy1T (differentiableAt_const 0) hy3T
  have hdH1 := hasJets3_deriv_u_twoScaleH1_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    contDiff_const hx2u hx3u hy1u contDiff_const hy3u hθ1u contDiff_const hθ3u
  have hPi := hasJets3_twoScalePi_pert θ1 0 θ3 u τ T
    (hθ1u.differentiable (by decide) u) (differentiableAt_const 0)
    (hθ3u.differentiable (by decide) u)
  have hH2 := hasJets3_twoScaleH2_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    (differentiableAt_const 0) (hx2u.differentiable (by decide) u)
    (hx3u.differentiable (by decide) u) (hy1u.differentiable (by decide) u)
    (differentiableAt_const 0) (hy3u.differentiable (by decide) u)
  have htot : HasJets3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
      (pertX nu 0 x2 x3 ε) (pertY y1 0 y3 ε) (pertTheta θ1 0 θ3 ε) u τ T) _ _ _ _ :=
    ((hV.const_mul gt1).sub ((hdH1.const_mul kt1).sub
      (hPi.mul (hH2.const_mul kt2)))).of_eq
      (fun ε ↦ twoScaleBalance1_pert_eq kt1 kt2 gt1 ε _ _ _ u τ T) rfl rfl rfl rfl
  have hd2_0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) u = 0 := by simp
  rw [htot.jets.2.2.2]
  simp only [Pi.zero_apply, deriv_const, hd2_0]; ring

/-- Expanded second-derivative form of the cubic $\mathcal{O}(\varepsilon^3)$ transverse
force-balance jet $\mathcal{J}_3$ of `twoScaleBalance2` under
$\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$ and $x^{(1)} = y^{(2)} = \theta^{(2)} = 0$. -/
theorem jet3_twoScaleBalance2_cubic_expanded {kt1 kt2 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hy1T : DifferentiableAt ℝ (y1 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      (deriv (fun s ↦ y3 u s T) τ + deriv (fun S ↦ y1 u τ S) T -
          (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 u s T) τ -
          θ1 u τ T * deriv (fun s ↦ x2 u s T) τ) -
        (kt2 * (iteratedDeriv 2 (fun s ↦ y3 s τ T) u -
            nu * deriv (fun s ↦ θ3 s τ T) u +
            (1 / 2) * nu * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 s τ T) u -
            deriv (fun s ↦ θ1 s τ T) u * deriv (fun s ↦ x2 s τ T) u -
            θ1 u τ T * iteratedDeriv 2 (fun s ↦ x2 s τ T) u -
            (1 / 2) * θ1 u τ T ^ 2 * iteratedDeriv 2 (fun s ↦ y1 s τ T) u -
            θ1 u τ T * deriv (fun s ↦ θ1 s τ T) u * deriv (fun s ↦ y1 s τ T) u) -
          Fc * deriv (fun s ↦ θ3 s τ T) u +
          deriv (fun s ↦ θ1 s τ T) u * (kt1 * cubicQuadStrainH1 nu x2 y1 θ1 u τ T)) := by
  subst hx1; subst hy2; subst hθ2
  have hV := hasJets3_twoScaleV2_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    (differentiableAt_const 0) hx2τ hx3τ (differentiableAt_const 0) hx2T hx3T
    hy1τ (differentiableAt_const 0) hy3τ hy1T (differentiableAt_const 0) hy3T
  have hdH2 := hasJets3_deriv_u_twoScaleH2_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    contDiff_const hx2u hx3u hy1u contDiff_const hy3u hθ1u contDiff_const hθ3u
  have hPi := hasJets3_twoScalePi_pert θ1 0 θ3 u τ T
    (hθ1u.differentiable (by decide) u) (differentiableAt_const 0)
    (hθ3u.differentiable (by decide) u)
  have hH1 := hasJets3_twoScaleH1_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    (differentiableAt_const 0) (hx2u.differentiable (by decide) u)
    (hx3u.differentiable (by decide) u) (hy1u.differentiable (by decide) u)
    (differentiableAt_const 0) (hy3u.differentiable (by decide) u)
  have hF1 := (hH1.sub (hasJets3_const 1)).const_mul kt1
  have htot : HasJets3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
      (pertX nu 0 x2 x3 ε) (pertY y1 0 y3 ε) (pertTheta θ1 0 θ3 ε) u τ T) _ _ _ _ :=
    (hV.sub ((hdH2.const_mul kt2).add (hPi.mul hF1))).of_eq
      (fun ε ↦ twoScaleBalance2_pert_eq kt1 kt2 ε _ _ _ u τ T) rfl rfl rfl rfl
  have hd2_0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) u = 0 := by simp
  rw [htot.jets.2.2.2, cubicQuadStrainH1_apply]
  simp only [Pi.zero_apply, deriv_const, hd2_0]
  linear_combination -deriv (fun s ↦ θ3 s τ T) u * hFc

/-- Cubic $\mathcal{O}(\varepsilon^3)$ transverse force-balance jet $\mathcal{J}_3$ of
`twoScaleBalance2` under $\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$ and
$x^{(1)} = y^{(2)} = \theta^{(2)} = 0$, matching $v_2^{(3)} - (\partial_u F_2^{(3)} -
\tilde{\mathcal{F}}_c \Pi^{(3)} + \Pi^{(1)} F_1^{(2)})$. -/
theorem jet3_twoScaleBalance2_cubic {kt1 kt2 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hy1T : DifferentiableAt ℝ (y1 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      (deriv (fun s ↦ y3 u s T) τ + deriv (fun S ↦ y1 u τ S) T -
          (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 u s T) τ -
          θ1 u τ T * deriv (fun s ↦ x2 u s T) τ) -
        (kt2 * deriv (fun s ↦ cubicStrainH2 nu x2 y1 y3 θ1 θ3 s τ T) u -
          Fc * deriv (fun s ↦ θ3 s τ T) u +
          deriv (fun s ↦ θ1 s τ T) u * (kt1 * cubicQuadStrainH1 nu x2 y1 θ1 u τ T)) := by
  rw [jet3_twoScaleBalance2_cubic_expanded hFc hx1 hy2 hθ2 x2 x3 y1 y3 θ1 θ3 u τ T
    hx2u hx3u hy1u hy3u hθ1u hθ3u hx2τ hx3τ hx2T hx3T hy1τ hy3τ hy1T hy3T,
    deriv_cubicStrainH2_u nu x2 y1 y3 θ1 θ3 u τ T hx2u hy1u hy3u
      (hθ1u.differentiable (by decide) u) (hθ3u.differentiable (by decide) u)]

/-- Cubic $\mathcal{O}(\varepsilon^3)$ torque-balance jet $\mathcal{J}_3$ of `twoScaleBalance3`
under $\tilde{k}_1 (\nu - 1) = -\tilde{\mathcal{F}}_c$ and $x^{(1)} = y^{(2)} = \theta^{(2)} = 0$,
matching $\tilde{\gamma}_3 \Omega^{(3)} - (\partial_u M^{(3)} + \mu h_2^{(3)} -
h_2^{(1)} F_1^{(2)} + h_1^{(2)} F_2^{(1)})$. -/
theorem jet3_twoScaleBalance3_cubic {kt1 kt2 gt3 nu Fc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : DifferentiableAt ℝ (x2 · τ T) u) (hx3u : DifferentiableAt ℝ (x3 · τ T) u)
    (hy1u : DifferentiableAt ℝ (y1 · τ T) u) (hy3u : DifferentiableAt ℝ (y3 · τ T) u)
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ) (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ1T : DifferentiableAt ℝ (θ1 u τ ·) T) (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T) :
    jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt3 * (deriv (fun s ↦ θ3 u s T) τ + deriv (fun S ↦ θ1 u τ S) T) -
        (iteratedDeriv 2 (fun s ↦ θ3 s τ T) u +
          anisoMu kt2 nu Fc * cubicStrainH2 nu x2 y1 y3 θ1 θ3 u τ T -
          (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) *
            (kt1 * cubicQuadStrainH1 nu x2 y1 θ1 u τ T) +
          cubicQuadStrainH1 nu x2 y1 θ1 u τ T *
            (kt2 * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T))) := by
  subst hx1; subst hy2; subst hθ2
  have hOm := hasJets3_twoScaleOmega_pert θ1 0 θ3 u τ T
    hθ1τ (differentiableAt_const 0) hθ3τ hθ1T (differentiableAt_const 0) hθ3T
  have hdPi := hasJets3_deriv_u_twoScalePi_pert θ1 0 θ3 u τ T hθ1u contDiff_const hθ3u
  have hH1 := hasJets3_twoScaleH1_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    (differentiableAt_const 0) hx2u hx3u hy1u (differentiableAt_const 0) hy3u
  have hH2 := hasJets3_twoScaleH2_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 u τ T
    (differentiableAt_const 0) hx2u hx3u hy1u (differentiableAt_const 0) hy3u
  have hF1 := (hH1.sub (hasJets3_const 1)).const_mul kt1
  have hF2 := hH2.const_mul kt2
  have htot : HasJets3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
      (pertX nu 0 x2 x3 ε) (pertY y1 0 y3 ε) (pertTheta θ1 0 θ3 ε) u τ T) _ _ _ _ :=
    ((hOm.const_mul gt3).sub ((hdPi.add (hH1.mul hF2)).sub (hH2.mul hF1))).of_eq
      (fun ε ↦ twoScaleBalance3_pert_eq kt1 kt2 gt3 ε _ _ _ u τ T) rfl rfl rfl rfl
  rw [htot.jets.2.2.2, anisoMu_def, cubicStrainH2_apply, cubicQuadStrainH1_apply]
  simp only [Pi.zero_apply, deriv_const]
  linear_combination
    (deriv (fun s ↦ y3 s τ T) u - nu * (θ3 u τ T - 1 / 6 * θ1 u τ T ^ 3) -
      1 / 2 * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 s τ T) u -
      θ1 u τ T * deriv (fun s ↦ x2 s τ T) u) * hFc

/-- Cubic $\mathcal{O}(\varepsilon^3)$ longitudinal follower-force boundary jet $\mathcal{J}_3$ at
$u = 1$ under $\tilde{\mathcal{F}}(\varepsilon) = \tilde{\mathcal{F}}_c + \varepsilon^2 \chi$ and
$x^{(1)} = y^{(2)} = \theta^{(2)} = 0$: $\tilde{k}_1 \partial_u x^{(3)}(1, \tau, T)$. -/
theorem jet3_twoScaleFollowerResidual1_cubic (kt1 Fc χ nu : ℝ)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (τ T : ℝ)
    (hx2 : DifferentiableAt ℝ (x2 · τ T) 1) (hx3 : DifferentiableAt ℝ (x3 · τ T) 1)
    (hy1 : DifferentiableAt ℝ (y1 · τ T) 1) (hy3 : DifferentiableAt ℝ (y3 · τ T) 1) :
    jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt1 * deriv (fun s ↦ x3 s τ T) 1 := by
  subst hx1; subst hy2; subst hθ2
  have hH1 := hasJets3_twoScaleH1_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 1 τ T
    (differentiableAt_const 0) hx2 hx3 hy1 (differentiableAt_const 0) hy3
  have hFt : HasJets3 (fun ε ↦ Fc + ε ^ 2 * χ) Fc 0 χ 0 :=
    (hasJets3_cubic Fc 0 χ 0).of_eq (fun _ ↦ by ring) rfl rfl rfl rfl
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
      (pertX nu 0 x2 x3 ε) (pertY y1 0 y3 ε) (pertTheta θ1 0 θ3 ε) τ T) _ _ _ _ :=
    (((hH1.sub (hasJets3_const 1)).const_mul kt1).add hFt).of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual1_def, stressF1_def]) rfl rfl rfl rfl
  rw [htot.jets.2.2.2]
  simp only [Pi.zero_apply, deriv_const]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ shear follower-force boundary jet $\mathcal{J}_3$ at
$u = 1$ on $x^{(1)} = y^{(2)} = \theta^{(2)} = 0$:
$\tilde{k}_2 h_2^{(3)}(1, \tau, T)$. -/
theorem jet3_twoScaleFollowerResidual2_cubic (kt2 nu : ℝ)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (τ T : ℝ)
    (hx2 : DifferentiableAt ℝ (x2 · τ T) 1) (hx3 : DifferentiableAt ℝ (x3 · τ T) 1)
    (hy1 : DifferentiableAt ℝ (y1 · τ T) 1) (hy3 : DifferentiableAt ℝ (y3 · τ T) 1) :
    jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt2 * cubicStrainH2 nu x2 y1 y3 θ1 θ3 1 τ T := by
  subst hx1; subst hy2; subst hθ2
  have hH2 := hasJets3_twoScaleH2_pert nu 0 x2 x3 y1 0 y3 θ1 0 θ3 1 τ T
    (differentiableAt_const 0) hx2 hx3 hy1 (differentiableAt_const 0) hy3
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual2 kt2
      (pertX nu 0 x2 x3 ε) (pertY y1 0 y3 ε) (pertTheta θ1 0 θ3 ε) τ T) _ _ _ _ :=
    (hH2.const_mul kt2).of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual2_def, stressF2_def]) rfl rfl rfl rfl
  rw [htot.jets.2.2.2, cubicStrainH2_apply]
  simp only [Pi.zero_apply, deriv_const]; ring

/-- Under the leading-order shear boundary condition $\partial_u y^{(1)}(1) = \nu \theta^{(1)}(1)$
and quadratic longitudinal boundary condition
$\partial_u x^{(2)}(1) = -\frac{1}{2}\nu \theta^{(1)}(1)^2 - \chi / \tilde{k}_1$, the cubic shear
strain at $u = 1$ simplifies to
$\partial_u y^{(3)}(1) - \nu(\theta^{(3)}(1) - \frac{1}{6}\theta^{(1)}(1)^3) +
(\chi / \tilde{k}_1) \theta^{(1)}(1)$. -/
theorem cubicStrainH2_tip_eq {kt1 nu χ : ℝ} {x2 y1 y3 θ1 θ3 : TwoScaleField} {τ T : ℝ}
    (hy1_tip : deriv (fun s ↦ y1 s τ T) 1 = nu * θ1 1 τ T)
    (hx2_tip : deriv (fun s ↦ x2 s τ T) 1 = -(1 / 2) * nu * θ1 1 τ T ^ 2 - χ / kt1) :
    cubicStrainH2 nu x2 y1 y3 θ1 θ3 1 τ T =
      deriv (fun s ↦ y3 s τ T) 1 - nu * (θ3 1 τ T - (1 / 6) * θ1 1 τ T ^ 3) +
        (χ / kt1) * θ1 1 τ T := by
  rw [cubicStrainH2_apply, hy1_tip, hx2_tip]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ moment boundary jet $\mathcal{J}_3$ at $u = 1$:
$\partial_u \theta^{(3)}(1, \tau, T)$. -/
theorem jet3_twoScaleFollowerResidual3_cubic (θ1 θ2 θ3 : TwoScaleField) (τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) 1) (hθ2 : DifferentiableAt ℝ (θ2 · τ T) 1)
    (hθ3 : DifferentiableAt ℝ (θ3 · τ T) 1) :
    jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) =
      deriv (fun s ↦ θ3 s τ T) 1 := by
  have hPi := hasJets3_twoScalePi_pert θ1 θ2 θ3 1 τ T hθ1 hθ2 hθ3
  have htot : HasJets3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) _ _ _ _ :=
    hPi.of_eq
      (fun ε ↦ by rw [twoScaleFollowerResidual3_def, momentM_def, one_mul]) rfl rfl rfl rfl
  exact htot.jets.2.2.2

/-- Under the leading-order free-end moment condition $\partial_u \theta^{(1)}(1, \tau, T) = 0$,
the transformed cubic angular variable $\theta^{(3)} - \frac{1}{6}(\theta^{(1)})^3$ has the same
tip spatial derivative as $\theta^{(3)}$ at $u = 1$. -/
theorem deriv_cubicShiftedTheta_tip {θ1 θ3 : TwoScaleField} {τ T : ℝ}
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) 1) (hθ3 : DifferentiableAt ℝ (θ3 · τ T) 1)
    (hθ1_tip : deriv (fun s ↦ θ1 s τ T) 1 = 0) :
    deriv (fun s ↦ θ3 s τ T - (1 / 6) * θ1 s τ T ^ 3) 1 =
      deriv (fun s ↦ θ3 s τ T) 1 := by
  have hd1 := hθ1.hasDerivAt
  have hd_pow2 : HasDerivAt (fun s ↦ θ1 s τ T ^ 2)
      (2 * θ1 1 τ T * deriv (fun s ↦ θ1 s τ T) 1) 1 := by
    convert hd1.fun_mul hd1 using 1
    · exact funext fun s ↦ sq _
    · ring
  have hd_pow3 : HasDerivAt (fun s ↦ θ1 s τ T ^ 3)
      (3 * θ1 1 τ T ^ 2 * deriv (fun s ↦ θ1 s τ T) 1) 1 := by
    convert hd_pow2.fun_mul hd1 using 1
    · exact funext fun s ↦ by ring
    · ring
  rw [(hθ3.hasDerivAt.fun_sub (hd_pow3.const_mul (1 / 6))).deriv, hθ1_tip]; ring

end Papers.arxiv_2605_14702
