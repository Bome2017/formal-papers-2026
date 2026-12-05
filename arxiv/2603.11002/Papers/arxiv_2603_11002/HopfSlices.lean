module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import Papers.arxiv_2603_11002.OperatingDiagrams

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Parameter Hopf Bifurcation Slices and Transversality

Implicit-function Hopf curve and transversality for 1D cubics
(`exists_hopf_eigenvalue_branch_of_cubic`, `hopf_realPart_deriv_unique`), shifted Descartes
uniqueness, and certified bifurcation diagrams in `S_in` for `D ∈ {0.195, 0.2, 0.22, 0.224, 0.23}`
plus `D = 0.2` corollaries (`S_in ∈ {2, 3, 4}`). Proved under standard Lean axioms.

## Main declarations

- **1D cubic Hopf eigenvalue curve & transversality**:
  `exists_hopf_eigenvalue_branch_of_cubic`, `hopf_realPart_deriv_unique`.
- **Certified one-parameter bifurcation slices**:
  `HopfSliceDiagram`, `paperSlice_d0195`, `paperSlice_d0200`, `paperSlice_d0220`,
  `paperSlice_d0224`, `paperSlice_d0230`.
- **Benchmark slice witnesses (`D = 0.2`)**:
  `no_posEq_paperMortality_two`, `two_unstable_posEq_paperMortality_three`,
  `bistable_posEq_paperMortality_four`.

## Source correspondence

- Preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 547–632, 1106–1692).
- `\label{SectionHopfBif}`, `\label{FigVP}` (lines 547–632):
  `exists_hopf_eigenvalue_branch_of_cubic`, `hopf_realPart_deriv_unique`,
  `no_posEq_paperMortality_two`, `two_unstable_posEq_paperMortality_three`,
  `bistable_posEq_paperMortality_four`.
- `\label{Tab-DB0195}`, `\label{Fig-DBD0195}` (lines 1108–1299): `paperSlice_d0195`.
- `\label{Tab-DB02}`, `\label{Fig-DB-D02}` (lines 1307–1479): `paperSlice_d0200`.
- `\label{Tab-DB22-23}`, `\label{Fig-DB3Cases}` (lines 1486–1703):
  `paperSlice_d0220`, `paperSlice_d0224`, `paperSlice_d0230`.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Function Matrix Metric ODE Polynomial Real Set Topology

/-! ### 1. 1D Vieta Implicit-Function Hopf Eigenvalue Curve and Transversality -/

private lemma hasFDerivAt_prodMk_right (a b : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (a, x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) b :=
  ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

private lemma isInvertible_smul_id {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible :=
  ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 c hc), by ext; simp⟩

private lemma poly_factor_expand (r μ νsq : ℝ) :
    (X - C r) * ((X - C μ) ^ 2 + C νsq) = X ^ 3 + C (-(r + 2 * μ)) * X ^ 2 +
      C (2 * r * μ + μ ^ 2 + νsq) * X + C (-r * (μ ^ 2 + νsq)) := by
  simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]; ring

private lemma vieta_cubic_factor_eq {c₁ c₂ c₃ u : ℝ}
    (hF : (c₁ - u) * (c₂ - c₁ * u + u ^ 2) - c₃ = 0) :
    X ^ 3 + C c₁ * X ^ 2 + C c₂ * X + C c₃ =
      (X - C (u - c₁)) * ((X - C (-u / 2)) ^ 2 + C (c₂ - c₁ * u + 3 / 4 * u ^ 2)) := by
  rw [poly_factor_expand, show -((u - c₁) + 2 * (-u / 2)) = c₁ by ring,
    show 2 * (u - c₁) * (-u / 2) + (-u / 2) ^ 2 + (c₂ - c₁ * u + 3 / 4 * u ^ 2) = c₂ by ring,
    show -(u - c₁) * ((-u / 2) ^ 2 + (c₂ - c₁ * u + 3 / 4 * u ^ 2)) = c₃ by linarith]

private lemma cubic_factor_coeff_rel {c₁ c₂ c₃ r μ νsq : ℝ}
    (hfac : X ^ 3 + C c₁ * X ^ 2 + C c₂ * X + C c₃ = (X - C r) * ((X - C μ) ^ 2 + C νsq)) :
    (c₁ * c₂ - c₃) - (-2 * μ) * ((c₁ + 2 * μ) ^ 2 + c₂) = 0 := by
  rw [poly_factor_expand] at hfac
  have hc (k : ℕ) := congrArg (fun P : ℝ[X] ↦ P.coeff k) hfac
  have h2 := hc 2; have h1 := hc 1; have h0 := hc 0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  rw [h0, show νsq = c₂ - 2 * r * μ - μ ^ 2 by linarith, show r = -(c₁ + 2 * μ) by linarith]; ring

/-- **Local Hopf eigenvalue curve and transversality for real cubics**: given `C¹` functions
`c₁, c₂, c₃ : ℝ → ℝ` at `p₀` with `0 < c₁ p₀`, `0 < c₂ p₀`, `c₁ p₀ * c₂ p₀ - c₃ p₀ = 0`, and
`HasDerivAt (fun p ↦ c₁ p * c₂ p - c₃ p) c₄' p₀`, there exist `C¹` branches `r, μ, ν` near `p₀`
factoring the cubic with `r p < 0 < ν p`, `μ p₀ = 0`, `ν p₀ = √(c₂ p₀)`,
`HasDerivAt μ (-c₄' / (2 * (c₁ p₀ ^ 2 + c₂ p₀))) p₀`, and matching sign equivalences. -/
theorem exists_hopf_eigenvalue_branch_of_cubic {c₁ c₂ c₃ : ℝ → ℝ} {p₀ c₄' : ℝ}
    (hc₁ : ContDiffAt ℝ 1 c₁ p₀) (hc₂ : ContDiffAt ℝ 1 c₂ p₀) (hc₃ : ContDiffAt ℝ 1 c₃ p₀)
    (hc₁_pos : 0 < c₁ p₀) (hc₂_pos : 0 < c₂ p₀) (hc₄₀ : c₁ p₀ * c₂ p₀ - c₃ p₀ = 0)
    (hc₄_deriv : HasDerivAt (fun p ↦ c₁ p * c₂ p - c₃ p) c₄' p₀) :
    ∃ (r μ ν : ℝ → ℝ) (ε : ℝ),
      0 < ε ∧ ContDiffAt ℝ 1 r p₀ ∧ ContDiffAt ℝ 1 μ p₀ ∧ ContDiffAt ℝ 1 ν p₀ ∧
      r p₀ = -c₁ p₀ ∧ μ p₀ = 0 ∧ ν p₀ = Real.sqrt (c₂ p₀) ∧
      HasDerivAt μ (-c₄' / (2 * (c₁ p₀ ^ 2 + c₂ p₀))) p₀ ∧
      ∀ p ∈ Ioo (p₀ - ε) (p₀ + ε),
        r p < 0 ∧ 0 < ν p ∧
        X ^ 3 + C (c₁ p) * X ^ 2 + C (c₂ p) * X + C (c₃ p) =
          (X - C (r p)) * ((X - C (μ p)) ^ 2 + C (ν p ^ 2)) ∧
        (0 < μ p ↔ c₁ p * c₂ p - c₃ p < 0) ∧
        (μ p < 0 ↔ 0 < c₁ p * c₂ p - c₃ p) ∧ (μ p = 0 ↔ c₁ p * c₂ p - c₃ p = 0) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ (c₁ q.1 - q.2) * (c₂ q.1 - c₁ q.1 * q.2 + q.2 ^ 2) - c₃ q.1
  have hF_id (p u : ℝ) : F (p, u) = (c₁ p * c₂ p - c₃ p) - u * ((c₁ p - u) ^ 2 + c₂ p) := by
    dsimp [F]; ring
  have hF₀ : F (p₀, 0) = 0 := by rw [hF_id, hc₄₀]; ring
  have hF_cd : ContDiffAt ℝ 1 F (p₀, 0) :=
    (((hc₁.comp (p₀, 0) contDiffAt_fst).sub contDiffAt_snd).mul (((hc₂.comp (p₀, 0)
      contDiffAt_fst).sub ((hc₁.comp (p₀, 0) contDiffAt_fst).mul contDiffAt_snd)).add
      (contDiffAt_snd.pow 2))).sub (hc₃.comp (p₀, 0) contDiffAt_fst)
  let K : ℝ := c₁ p₀ ^ 2 + c₂ p₀
  have hK_pos : 0 < K := add_pos (sq_pos_of_pos hc₁_pos) hc₂_pos
  have hinv : (fderiv ℝ F (p₀, 0) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    have h2d : HasDerivAt (fun u : ℝ ↦ F (p₀, u)) (-K) 0 := by
      have hsub := (((hasDerivAt_const (0 : ℝ) (c₁ p₀)).sub (hasDerivAt_id' 0)).mul
        (((hasDerivAt_const (0 : ℝ) (c₂ p₀)).sub ((hasDerivAt_const (0 : ℝ) (c₁ p₀)).mul
          (hasDerivAt_id' 0))).add (hasDerivAt_pow 2 0))).sub (hasDerivAt_const (0 : ℝ) (c₃ p₀))
      exact (show HasDerivAt (fun u : ℝ ↦ F (p₀, u)) _ 0 from hsub).congr_deriv
        (by dsimp [K]; ring)
    have hF_inr : fderiv ℝ F (p₀, 0) ∘L .inr ℝ ℝ ℝ = (-K) • ContinuousLinearMap.id ℝ ℝ :=
      ((hF_cd.differentiableAt one_ne_zero).hasFDerivAt.comp 0
        (hasFDerivAt_prodMk_right p₀ 0)).unique
        (h2d.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [mul_comm]))
    rw [hF_inr]; exact isInvertible_smul_id (neg_ne_zero.mpr hK_pos.ne')
  let u := hF_cd.implicitFunction one_ne_zero hinv
  have hu₀ : u p₀ = 0 := hF_cd.implicitFunction_apply_self one_ne_zero hinv
  have hu_cd : ContDiffAt ℝ 1 u p₀ := hF_cd.contDiffAt_implicitFunction one_ne_zero hinv
  have hu_ev : ∀ᶠ p in 𝓝 p₀, F (p, u p) = 0 := by
    simpa [hF₀] using hF_cd.eventually_apply_implicitFunction one_ne_zero hinv
  let r : ℝ → ℝ := fun p ↦ u p - c₁ p
  let μ : ℝ → ℝ := fun p ↦ -u p / 2
  let w : ℝ → ℝ := fun p ↦ c₂ p - c₁ p * u p + 3 / 4 * u p ^ 2
  let ν : ℝ → ℝ := fun p ↦ Real.sqrt (w p)
  have hw_cd : ContDiffAt ℝ 1 w p₀ :=
    (hc₂.sub (hc₁.mul hu_cd)).add (contDiffAt_const.mul (hu_cd.pow 2))
  have hw₀ : w p₀ = c₂ p₀ := by dsimp [w]; rw [hu₀]; ring
  have hr₀ : r p₀ = -c₁ p₀ := by dsimp [r]; rw [hu₀, zero_sub]
  have hμ₀ : μ p₀ = 0 := by dsimp [μ]; rw [hu₀, neg_zero, zero_div]
  have hμ_deriv : HasDerivAt μ (-c₄' / (2 * K)) p₀ := by
    have hu_d := (hu_cd.differentiableAt one_ne_zero).hasDerivAt
    have hg_d := (((hc₁.differentiableAt one_ne_zero).sub
      (hu_cd.differentiableAt one_ne_zero)).pow 2).add (hc₂.differentiableAt one_ne_zero)
    have h0 := (hc₄_deriv.sub (hu_d.mul hg_d.hasDerivAt)).unique
      ((hasDerivAt_const p₀ (0 : ℝ)).congr_of_eventuallyEq (hu_ev.mono fun p hp ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
        rw [← hF_id p (u p), hp]))
    simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, hu₀, sub_zero, zero_mul, add_zero] at h0
    have hdu : deriv u p₀ = c₄' / K := eq_div_of_mul_eq hK_pos.ne' (by dsimp [K]; linarith)
    exact (((hdu ▸ hu_d).neg).div_const 2).congr_deriv (by field_simp [hK_pos.ne'])
  have hev : ∀ᶠ p in 𝓝 p₀, F (p, u p) = 0 ∧ r p < 0 ∧ 0 < c₂ p ∧ 0 < w p :=
    hu_ev.and (((hu_cd.sub hc₁).continuousAt.eventually
      (Iio_mem_nhds (by linarith [hr₀, hc₁_pos]))).and
      ((hc₂.continuousAt.eventually (Ioi_mem_nhds hc₂_pos)).and
        (hw_cd.continuousAt.eventually (Ioi_mem_nhds (hw₀ ▸ hc₂_pos)))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, μ, ν, ε, hε, hu_cd.sub hc₁, (hu_cd.neg).div_const 2,
    hw_cd.sqrt (hw₀ ▸ hc₂_pos.ne'), hr₀, hμ₀, by dsimp [ν]; rw [hw₀], hμ_deriv, fun p hp ↦ ?_⟩
  obtain ⟨hFp, hrp, _, hwp⟩ := hball (y := p) (by rw [Real.dist_eq, abs_lt]; constructor <;>
    linarith [hp.1, hp.2])
  have hrel : c₁ p * c₂ p - c₃ p = (-2 * μ p) * ((c₁ p - u p) ^ 2 + c₂ p) := by
    have hF' := hF_id p (u p); rw [hFp] at hF'; dsimp [μ]; linear_combination -hF'
  have hpos_den : 0 < (c₁ p - u p) ^ 2 + c₂ p := by positivity
  refine ⟨hrp, Real.sqrt_pos.mpr hwp, ?_, ?_, ?_, ?_⟩
  · change _ = (X - C (u p - c₁ p)) * ((X - C (-u p / 2)) ^ 2 + C (Real.sqrt (w p) ^ 2))
    rw [Real.sq_sqrt hwp.le]; exact vieta_cubic_factor_eq hFp
  · rw [hrel]; exact ⟨fun h ↦ mul_neg_of_neg_of_pos (by linarith) hpos_den,
      fun h ↦ by rcases mul_neg_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  · rw [hrel]; exact ⟨fun h ↦ mul_pos (by linarith) hpos_den,
      fun h ↦ by rcases mul_pos_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  · rw [hrel, mul_eq_zero]; exact ⟨fun h ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ (hpos_den.ne' h2).elim)⟩

/-- **Uniqueness of the Hopf crossing derivative**: any `μ` differentiable at `p₀` with `μ p₀ = 0`
in a smooth cubic factorization `(X - C (r p)) * ((X - C (μ p)) ^ 2 + C (ν p ^ 2))` near `p₀`
necessarily satisfies `HasDerivAt μ (-c₄' / (2 * (c₁ p₀ ^ 2 + c₂ p₀))) p₀`. -/
theorem hopf_realPart_deriv_unique {c₁ c₂ c₃ r μ ν : ℝ → ℝ} {p₀ c₄' : ℝ}
    (hc₁ : ContDiffAt ℝ 1 c₁ p₀) (hc₂ : ContDiffAt ℝ 1 c₂ p₀)
    (hc₁_pos : 0 < c₁ p₀) (hc₂_pos : 0 < c₂ p₀)
    (hc₄_deriv : HasDerivAt (fun p ↦ c₁ p * c₂ p - c₃ p) c₄' p₀)
    (hμ_diff : DifferentiableAt ℝ μ p₀) (hμ₀ : μ p₀ = 0)
    (hfac : ∀ᶠ p in 𝓝 p₀,
      X ^ 3 + C (c₁ p) * X ^ 2 + C (c₂ p) * X + C (c₃ p) =
        (X - C (r p)) * ((X - C (μ p)) ^ 2 + C (ν p ^ 2))) :
    HasDerivAt μ (-c₄' / (2 * (c₁ p₀ ^ 2 + c₂ p₀))) p₀ := by
  let K : ℝ := c₁ p₀ ^ 2 + c₂ p₀
  have hK_pos : 0 < K := add_pos (sq_pos_of_pos hc₁_pos) hc₂_pos
  have hg_diff : DifferentiableAt ℝ (fun p ↦ (c₁ p + 2 * μ p) ^ 2 + c₂ p) p₀ :=
    (((hc₁.differentiableAt one_ne_zero).add (hμ_diff.const_mul 2)).pow 2).add
      (hc₂.differentiableAt one_ne_zero)
  have hd_diff := hc₄_deriv.sub ((hμ_diff.hasDerivAt.const_mul (-2)).mul hg_diff.hasDerivAt)
  have h0 := hd_diff.unique ((hasDerivAt_const p₀ (0 : ℝ)).congr_of_eventuallyEq
    (hfac.mono fun _ hp ↦ cubic_factor_coeff_rel hp))
  rw [hμ₀, mul_zero, add_zero, mul_zero, zero_mul, add_zero] at h0
  have hdμ : deriv μ p₀ = -c₄' / (2 * K) :=
    eq_div_of_mul_eq (mul_ne_zero two_ne_zero hK_pos.ne') (by dsimp [K]; linarith)
  exact hdμ ▸ hμ_diff.hasDerivAt

/-! ### 2. Generic Degree-9 Shifted Descartes Uniqueness and Sign Lemma -/

private def descartesDegNine (a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t : ℝ) : ℝ :=
  a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6 -
    b₇ * t ^ 7 - b₈ * t ^ 8 - b₉ * t ^ 9

private def descartesDegNineDeriv (a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t : ℝ) : ℝ :=
  a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 + 5 * a₅ * t ^ 4 + 6 * a₆ * t ^ 5 -
    7 * b₇ * t ^ 6 - 8 * b₈ * t ^ 7 - 9 * b₉ * t ^ 8

private lemma hasDerivAt_descartesDegNine (a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t : ℝ) :
    HasDerivAt (descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉)
      (descartesDegNineDeriv a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t) t := by
  have hp (k : ℕ) (c : ℝ) : HasDerivAt (fun x : ℝ ↦ c * x ^ k) (c * (k * t ^ (k - 1))) t :=
    (hasDerivAt_pow k t).const_mul c
  exact ((((((((((hasDerivAt_const t a₀).add ((hasDerivAt_id' t).const_mul a₁)).add (hp 2 a₂)).add
    (hp 3 a₃)).add (hp 4 a₄)).add (hp 5 a₅)).add (hp 6 a₆)).sub (hp 7 b₇)).sub (hp 8 b₈)).sub
    (hp 9 b₉)).congr_deriv (by dsimp [descartesDegNineDeriv]; ring)

private lemma descartesDegNine_quot_hasDerivAt (a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    let P := descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉
    let P' := descartesDegNineDeriv a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉
    HasDerivAt (fun r ↦ P r / r ^ 6) ((t * P' t - 6 * P t) / t ^ 7) t := by
  have hd6 : HasDerivAt (fun r : ℝ ↦ r ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
  exact ((hasDerivAt_descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t).div hd6
    (pow_ne_zero 6 ht)).congr_deriv (by field_simp)

private lemma descartesDegNine_existsUnique_root
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tLo tHi : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅) (hb₇ : 0 ≤ b₇) (hb₈ : 0 ≤ b₈) (hb₉ : 0 < b₉)
    (htLo : 0 < tLo) (htLoHi : tLo < tHi)
    (hPLo : 0 < descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tLo)
    (hPHi : descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tHi < 0) :
    ∃ tH ∈ Ioo tLo tHi,
      descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tH = 0 ∧
      descartesDegNineDeriv a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tH < 0 ∧
      (∀ t ∈ Ioo 0 tH, 0 < descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t) ∧
      (∀ t ∈ Ioi tH, descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t < 0) ∧
      (∀ t > 0, descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t = 0 → t = tH) := by
  let P := descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉
  let P' := descartesDegNineDeriv a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉
  let Q : ℝ → ℝ := fun t ↦ P t / t ^ 6
  have hQ_neg : ∀ t ∈ Ioi (0 : ℝ), t * P' t - 6 * P t < 0 := fun t (ht : 0 < t) ↦ by
    rw [show t * P' t - 6 * P t = -(6 * a₀ + 5 * a₁ * t + 4 * a₂ * t ^ 2 + 3 * a₃ * t ^ 3 +
      2 * a₄ * t ^ 4 + a₅ * t ^ 5 + b₇ * t ^ 7 + 2 * b₈ * t ^ 8 + 3 * b₉ * t ^ 9) by
      dsimp [P, P', descartesDegNine, descartesDegNineDeriv]; ring]
    exact neg_neg_of_pos (by positivity)
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t).continuousAt
  have hQ_anti : StrictAntiOn Q (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun t ht ↦ (hP_cont.continuousAt.div
      (continuousAt_id.pow 6) (pow_ne_zero 6 ht.ne')).continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(descartesDegNine_quot_hasDerivAt a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ ht.ne').deriv]
    exact div_neg_of_neg_of_pos (hQ_neg t ht) (pow_pos ht 7)
  obtain ⟨tH, htH_mem, htH_zero⟩ := intermediate_value_Icc' htLoHi.le hP_cont.continuousOn
    ⟨hPHi.le, hPLo.le⟩
  have htH_Ioo : tH ∈ Ioo tLo tHi := ⟨htH_mem.1.lt_of_ne' fun h ↦ hPLo.ne' (h ▸ htH_zero),
    htH_mem.2.lt_of_ne fun h ↦ hPHi.ne (h ▸ htH_zero)⟩
  have htH_pos : 0 < tH := htLo.trans htH_Ioo.1
  have hQtH : Q tH = 0 := by dsimp [Q]; rw [htH_zero, zero_div]
  have hP'_neg : P' tH < 0 := by
    have hlt := hQ_neg tH htH_pos; rw [htH_zero, mul_zero, sub_zero] at hlt
    exact (mul_neg_iff.mp hlt).elim (·.2) fun h ↦ (htH_pos.not_gt h.1).elim
  have h_pos_lt : ∀ t ∈ Ioo 0 tH, 0 < P t := fun t ht ↦ by
    rw [← div_mul_cancel₀ (P t) (pow_ne_zero 6 ht.1.ne')]
    exact mul_pos (hQtH ▸ hQ_anti ht.1 htH_pos ht.2) (pow_pos ht.1 6)
  have h_neg_gt : ∀ t ∈ Ioi tH, P t < 0 := fun t ht ↦ by
    have ht_pos := htH_pos.trans ht
    rw [← div_mul_cancel₀ (P t) (pow_ne_zero 6 ht_pos.ne')]
    exact mul_neg_of_neg_of_pos (hQtH ▸ hQ_anti htH_pos ht_pos ht) (pow_pos ht_pos 6)
  refine ⟨tH, htH_Ioo, htH_zero, hP'_neg, h_pos_lt, h_neg_gt, fun t ht hPt ↦ ?_⟩
  rcases lt_trichotomy t tH with h | rfl | h
  exacts [((h_pos_lt t ⟨ht, h⟩).ne' hPt).elim, rfl, ((h_neg_gt t h).ne hPt).elim]

/-! ### 3. Generic Branch Routh Expressions and One-Parameter Slice Master Theorem -/

private lemma paperMortalityParams_eq (sIn d : ℝ) :
    paperMortalityParams sIn d = ⟨sIn, d, d + 4 / 5, d + 3 / 2⟩ := by ext <;> simp

private noncomputable def branchC1 (d d₁ d₂ s : ℝ) : ℝ :=
  d + (d₁ / (5 * s * (1 / 5 + s))) * monodBranchX1 d₂ s +
    (d₂ / (10 * s * (1 / 10 + s))) * monodBranchX2 d₁ s

private noncomputable def branchC2 (d₁ d₂ s : ℝ) : ℝ :=
  let E := d₁ / (5 * s * (1 / 5 + s))
  let F := d₂ / (10 * s * (1 / 10 + s))
  let Gx₂ := d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * s)
  let Hx₁ := d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * s)
  d₁ * E * monodBranchX1 d₂ s + d₂ * F * monodBranchX2 d₁ s +
    F * monodBranchX1 d₂ s * Gx₂ + E * monodBranchX2 d₁ s * Hx₁ - Gx₂ * Hx₁

private noncomputable def branchC3 (d d₁ d₂ s : ℝ) : ℝ :=
  let E := d₁ / (5 * s * (1 / 5 + s))
  let F := d₂ / (10 * s * (1 / 10 + s))
  let G := 5 * ((4 - d₁) * s - d₁ * (1 / 5)) ^ 2 / (6 * s * (1 / 5 + s))
  let H := 5 * ((4 - d₂) * s - d₂ * (1 / 10)) ^ 2 / (4 * s * (1 / 10 + s))
  (d₁ * F * G + d₂ * E * H - d * G * H) * monodBranchX1 d₂ s * monodBranchX2 d₁ s

private noncomputable def branchC4 (d d₁ d₂ s : ℝ) : ℝ :=
  branchC1 d d₁ d₂ s * branchC2 d₁ d₂ s - branchC3 d d₁ d₂ s

private noncomputable def branchC4Num (d d₁ d₂ s A₁ A₂ B₁ B₂ : ℝ) : ℝ :=
  let c₁N := 100 * d * s * B₁ * B₂ * A₁ * A₂ + 4 * d₁ * d₂ * B₂ ^ 2 * A₁ +
    3 * d₁ * d₂ * B₁ ^ 2 * A₂
  let c₂N := 16 * d₁ ^ 2 * d₂ * B₂ ^ 2 * A₁ * s + 12 * d₁ * d₂ ^ 2 * B₁ ^ 2 * A₂ * s +
    2 * d₁ * d₂ ^ 2 * B₁ * B₂ * A₁ ^ 2 + 6 * d₁ ^ 2 * d₂ * B₁ * B₂ * A₂ ^ 2 -
    25 * d₁ * d₂ * B₁ * B₂ * A₁ ^ 2 * A₂ ^ 2
  let c₃N := 2 * d₁ ^ 2 * d₂ ^ 2 * A₁ ^ 2 + 6 * d₁ ^ 2 * d₂ ^ 2 * A₂ ^ 2 -
    25 * d * d₁ * d₂ * A₁ ^ 2 * A₂ ^ 2
  c₁N * c₂N - 100 * s * B₁ ^ 2 * B₂ ^ 2 * A₁ * A₂ * c₃N

private lemma branchC4_eq_descartes {d d₁ d₂ s A₁ A₂ B₁ B₂ M P Den : ℝ}
    (hpos : 0 < s * B₁ * B₂ * A₁ * A₂ * M)
    (hA₁_eq : (4 - d₁) * s - d₁ * (1 / 5) = A₁) (hA₂_eq : (4 - d₂) * s - d₂ * (1 / 10) = A₂)
    (hB₁_eq : 1 / 5 + s = B₁) (hB₂_eq : 1 / 10 + s = B₂)
    (hden_rel : M * (40000 * s ^ 3 * B₁ ^ 2 * B₂ ^ 2 * A₁ ^ 2 * A₂ ^ 2) = Den)
    (hnum_rel : M * branchC4Num d d₁ d₂ s A₁ A₂ B₁ B₂ = P) :
    branchC4 d d₁ d₂ s = P / Den := by
  obtain ⟨hs, hB₁, hB₂, hA₁, hA₂, hM⟩ : s ≠ 0 ∧ B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ M ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [h] at hpos
  dsimp only [branchC4, branchC1, branchC2, branchC3]
  rw [monodBranchX1_apply, monodBranchX2_apply, hA₁_eq, hA₂_eq, hB₁_eq, hB₂_eq,
    show d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * s) = d₁ * A₁ / (4 * s) by
      rw [← hA₁_eq]; field_simp; ring,
    show d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * s) = d₂ * A₂ / (4 * s) by
      rw [← hA₂_eq]; field_simp; ring,
    ← hnum_rel, ← hden_rel]
  dsimp only [branchC4Num]; field_simp; ring

private lemma routhCoeffs_monodBranch_eq (sIn d : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    let u := chemostatVec s (monodBranchX1 d₂ s) (monodBranchX2 d₁ s)
    routhCoeffOne ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = branchC1 d d₁ d₂ s ∧
    routhCoeffTwo ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = branchC2 d₁ d₂ s ∧
    routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = branchC3 d d₁ d₂ s ∧
    routhCoeffFour ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = branchC4 d d₁ d₂ s := by
  let u := chemostatVec s (monodBranchX1 d₂ s) (monodBranchX2 d₁ s)
  obtain ⟨hs_pos, _, _, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  obtain ⟨hE, hG, hF, hH⟩ := monodBranch_partials hd₁ hd₁_lt hd₂ hd₂_lt hs
  have hc₁ : routhCoeffOne ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = branchC1 d d₁ d₂ s :=
    by rw [routhCoeffOne_def, branchC1, chemostatVec_apply_zero, chemostatVec_apply_one,
      chemostatVec_apply_two, hE, hF]
  have hc₂ : routhCoeffTwo ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = branchC2 d₁ d₂ s :=
    by rw [routhCoeffTwo_def]; dsimp only [branchC2]; rw [chemostatVec_apply_zero,
      chemostatVec_apply_one, chemostatVec_apply_two, hE, hG, hF, hH, monodBranchX1_apply,
      monodBranchX2_apply]; field_simp (disch := linarith); ring
  have hc₃ : routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u =
      branchC3 d d₁ d₂ s := by
    rw [routhCoeffThree_def]; dsimp only [branchC3]
    rw [chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two, hE, hG, hF, hH]
  exact ⟨hc₁, hc₂, hc₃, by rw [routhCoeffFour_def, hc₁, hc₂, hc₃, branchC4]⟩

private lemma contDiffAt_branchCoeffs {d d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4)
    (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    ContDiffAt ℝ 1 (branchC1 d d₁ d₂) s ∧ ContDiffAt ℝ 1 (branchC2 d₁ d₂) s ∧
    ContDiffAt ℝ 1 (branchC3 d d₁ d₂) s ∧ ContDiffAt ℝ 1 (monodBranchSin d d₁ d₂) s := by
  obtain ⟨hs_pos, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  have hx₁ : ContDiffAt ℝ 1 (monodBranchX1 d₂) s := by
    rw [monodBranchX1_def]; fun_prop (disch := exact hA₂.ne')
  have hx₂ : ContDiffAt ℝ 1 (monodBranchX2 d₁) s := by
    rw [monodBranchX2_def]; fun_prop (disch := exact hA₁.ne')
  unfold branchC1 branchC2 branchC3
  refine ⟨by fun_prop (disch := positivity), by fun_prop (disch := positivity),
    by fun_prop (disch := positivity), ?_⟩
  rw [monodBranchSin_def]; fun_prop

private lemma monodMortality_pos_enclosure {s d sLo sHi x₁Lo x₁Hi x₂Lo x₂Hi σLo σHi : ℝ}
    (hd : 0 < d) (hd_lt : d < 5 / 2)
    (hs_min : monodBranchMinSubstrate (d + 4 / 5) (d + 3 / 2) < sLo) (hs_mem : s ∈ Ioo sLo sHi)
    (hx₁_lo : x₁Lo < monodBranchX1 (d + 3 / 2) sHi)
    (hx₁_hi : monodBranchX1 (d + 3 / 2) sLo < x₁Hi)
    (hx₂_lo : x₂Lo < monodBranchX2 (d + 4 / 5) sHi)
    (hx₂_hi : monodBranchX2 (d + 4 / 5) sLo < x₂Hi)
    (hσ_lo : σLo < sLo + ((d + 4 / 5) / d) * monodBranchX1 (d + 3 / 2) sHi +
      ((d + 3 / 2) / d) * monodBranchX2 (d + 4 / 5) sHi)
    (hσ_hi : sHi + ((d + 4 / 5) / d) * monodBranchX1 (d + 3 / 2) sLo +
      ((d + 3 / 2) / d) * monodBranchX2 (d + 4 / 5) sLo < σHi) :
    monodBranchX1 (d + 3 / 2) s ∈ Ioo x₁Lo x₁Hi ∧
    monodBranchX2 (d + 4 / 5) s ∈ Ioo x₂Lo x₂Hi ∧
    monodBranchSin d (d + 4 / 5) (d + 3 / 2) s ∈ Ioo σLo σHi := by
  let d₁ := d + 4 / 5; let d₂ := d + 3 / 2
  have hd₁ : 0 < d₁ := add_pos hd (by norm_num); have hd₁_lt : d₁ < 4 := by dsimp [d₁]; linarith
  have hd₂ : 0 < d₂ := add_pos hd (by norm_num); have hd₂_lt : d₂ < 4 := by dsimp [d₂]; linarith
  have hsLo₁ : d₁ * (1 / 5) / (4 - d₁) < sLo :=
    (le_max_left _ _).trans_lt (monodBranchMinSubstrate_apply d₁ d₂ ▸ hs_min)
  have hsLo₂ : d₂ * (1 / 10) / (4 - d₂) < sLo :=
    (le_max_right _ _).trans_lt (monodBranchMinSubstrate_apply d₁ d₂ ▸ hs_min)
  have hx₁_a := monodBranchX1_antitone hd₂ hd₂_lt (hsLo₂.trans hs_mem.1) hs_mem.2.le
  have hx₁_b := monodBranchX1_antitone hd₂ hd₂_lt hsLo₂ hs_mem.1.le
  have hx₂_a := monodBranchX2_antitone hd₁ hd₁_lt (hsLo₁.trans hs_mem.1) hs_mem.2.le
  have hx₂_b := monodBranchX2_antitone hd₁ hd₁_lt hsLo₁ hs_mem.1.le
  rw [monodBranchSin_apply]
  exact ⟨⟨hx₁_lo.trans_le hx₁_a, hx₁_b.trans_lt hx₁_hi⟩,
    ⟨hx₂_lo.trans_le hx₂_a, hx₂_b.trans_lt hx₂_hi⟩,
    ⟨hσ_lo.trans_le (add_le_add (add_le_add hs_mem.1.le (mul_le_mul_of_nonneg_left hx₁_a
      (by positivity))) (mul_le_mul_of_nonneg_left hx₂_a (by positivity))),
     (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hs_mem.2 (mul_le_mul_of_nonneg_left hx₁_b
       (by positivity))) (mul_le_mul_of_nonneg_left hx₂_b (by positivity))).trans hσ_hi⟩⟩

/-- **One-parameter Hopf bifurcation slice diagram** for `paperMortalityParams sIn d`,
`paperGrowthOne`, and `paperGrowthTwo`: washout local exponential stability for all `sIn > 0`,
certified limit-point threshold and equilibrium, unique critical Hopf threshold and equilibrium
with negative real eigenvalue, purely imaginary pair, and smooth crossing `deriv μ σH < 0`, and
global steady-state and stability partition across `(0, σLP)`, `(σLP, σH)`, and `(σH, +∞)`. -/
structure HopfSliceDiagram (d : ℝ)
    (σLPBox sLPBox x₁LPBox x₂LPBox σHBox sHBox x₁HBox x₂HBox : Set ℝ) : Prop where
  /-- Washout is locally exponentially stable on `ODE.nonnegOrthant (Fin 3)` for every `sIn > 0`. -/
  washoutStable : ∀ sIn > 0, IsExpStableOn
    (chemostatField (paperMortalityParams sIn d) paperGrowthOne paperGrowthTwo)
    (nonnegOrthant (Fin 3)) (washoutEquilibrium (paperMortalityParams sIn d))
  /-- Critical saddle-node input substrate `σLP` lies in `σLPBox`. -/
  foldSinMem : monodFoldSin d (d + 4 / 5) (d + 3 / 2) ∈ σLPBox
  /-- Critical saddle-node equilibrium substrate `sLP` lies in `sLPBox`. -/
  foldSubstrateMem : monodFoldSubstrate d (d + 4 / 5) (d + 3 / 2) ∈ sLPBox
  /-- Unique fold equilibrium `uLP` at `σLP`: enclosures, `c₃ = 0`, `det = 0`, `c₄ < 0`. -/
  foldEquilibrium :
    let P := paperMortalityParams (monodFoldSin d (d + 4 / 5) (d + 3 / 2)) d
    let sLP := monodFoldSubstrate d (d + 4 / 5) (d + 3 / 2)
    ∃ uLP, {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {uLP} ∧
      uLP 0 = sLP ∧ uLP 1 ∈ x₁LPBox ∧ uLP 2 ∈ x₂LPBox ∧
      routhCoeffThree P paperGrowthOne paperGrowthTwo uLP = 0 ∧
      (chemostatJacobian P paperGrowthOne paperGrowthTwo uLP).det = 0 ∧
      deriv (isoclineFnOne P paperGrowthOne) (uLP 2) *
        deriv (isoclineFnTwo P paperGrowthTwo) (uLP 1) = 1 ∧
      routhCoeffFour P paperGrowthOne paperGrowthTwo uLP < 0
  /-- No positive coexistence equilibrium exists for `0 < sIn < σLP`. -/
  noPosEqBelowFold : ∀ sIn, 0 < sIn → sIn < monodFoldSin d (d + 4 / 5) (d + 3 / 2) →
    ¬ ∃ u, IsPositiveEquilibrium (paperMortalityParams sIn d) paperGrowthOne paperGrowthTwo u
  /-- Unique Hopf point `(σH, uH)`, spectrum, crossing `deriv μ σH < 0`, and global partition. -/
  hopfBifurcation :
    let P : ℝ → ChemostatParams := fun sIn ↦ paperMortalityParams sIn d
    let σLP := monodFoldSin d (d + 4 / 5) (d + 3 / 2)
    let sLP := monodFoldSubstrate d (d + 4 / 5) (d + 3 / 2)
    ∃ σH uH, σLP < σH ∧ IsPositiveEquilibrium (P σH) paperGrowthOne paperGrowthTwo uH ∧
      0 < routhCoeffThree (P σH) paperGrowthOne paperGrowthTwo uH ∧
      routhCoeffFour (P σH) paperGrowthOne paperGrowthTwo uH = 0 ∧
      (∀ σ' u', σLP < σ' → IsPositiveEquilibrium (P σ') paperGrowthOne paperGrowthTwo u' →
        0 < routhCoeffThree (P σ') paperGrowthOne paperGrowthTwo u' →
        routhCoeffFour (P σ') paperGrowthOne paperGrowthTwo u' = 0 → σ' = σH ∧ u' = uH) ∧
      σH ∈ σHBox ∧ uH 0 ∈ sHBox ∧ uH 1 ∈ x₁HBox ∧ uH 2 ∈ x₂HBox ∧
      0 < routhCoeffTwo (P σH) paperGrowthOne paperGrowthTwo uH ∧
      ((chemostatJacobian (P σH) paperGrowthOne paperGrowthTwo uH).charpoly.IsRoot
          (-routhCoeffOne (P σH) paperGrowthOne paperGrowthTwo uH) ∧
        -routhCoeffOne (P σH) paperGrowthOne paperGrowthTwo uH < 0) ∧
      (aeval (⟨0, Real.sqrt (routhCoeffTwo (P σH) paperGrowthOne paperGrowthTwo uH)⟩ : ℂ)
        (chemostatJacobian (P σH) paperGrowthOne paperGrowthTwo uH).charpoly = 0 ∧
       aeval (⟨0, -Real.sqrt (routhCoeffTwo (P σH) paperGrowthOne paperGrowthTwo uH)⟩ : ℂ)
        (chemostatJacobian (P σH) paperGrowthOne paperGrowthTwo uH).charpoly = 0) ∧
      (∃ (u₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (r μ ν : ℝ → ℝ) (ε : ℝ),
        0 < ε ∧ ContDiffAt ℝ 1 r σH ∧ ContDiffAt ℝ 1 μ σH ∧ ContDiffAt ℝ 1 ν σH ∧
        u₁ σH = uH ∧ μ σH = 0 ∧
        ν σH = Real.sqrt (routhCoeffTwo (P σH) paperGrowthOne paperGrowthTwo uH) ∧
        deriv μ σH < 0 ∧ ∀ sIn ∈ Ioo (σH - ε) (σH + ε),
          IsPositiveEquilibrium (P sIn) paperGrowthOne paperGrowthTwo (u₁ sIn) ∧
          u₁ sIn 0 < sLP ∧ r sIn < 0 ∧ 0 < ν sIn ∧
          (chemostatJacobian (P sIn) paperGrowthOne paperGrowthTwo (u₁ sIn)).charpoly =
            (X - C (r sIn)) * ((X - C (μ sIn)) ^ 2 + C (ν sIn ^ 2)) ∧
          (sIn < σH → 0 < μ sIn) ∧ (σH < sIn → μ sIn < 0)) ∧
      (∀ sIn, σLP < sIn → sIn < σH → ∃ u₁ u₂, u₁ 0 < sLP ∧ sLP < u₂ 0 ∧
        {u | IsPositiveEquilibrium (P sIn) paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
        0 < routhCoeffThree (P sIn) paperGrowthOne paperGrowthTwo u₁ ∧
        routhCoeffFour (P sIn) paperGrowthOne paperGrowthTwo u₁ < 0 ∧
        ¬ IsExpStableOn (chemostatField (P sIn) paperGrowthOne paperGrowthTwo)
          (nonnegOrthant (Fin 3)) u₁ ∧
        routhCoeffThree (P sIn) paperGrowthOne paperGrowthTwo u₂ < 0 ∧
        ¬ IsExpStableOn (chemostatField (P sIn) paperGrowthOne paperGrowthTwo)
          (nonnegOrthant (Fin 3)) u₂) ∧
      (∀ sIn, σH < sIn → ∃ u₁ u₂, u₁ 0 < sLP ∧ sLP < u₂ 0 ∧
        {u | IsPositiveEquilibrium (P sIn) paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
        0 < routhCoeffThree (P sIn) paperGrowthOne paperGrowthTwo u₁ ∧
        0 < routhCoeffFour (P sIn) paperGrowthOne paperGrowthTwo u₁ ∧
        IsExpStableOn (chemostatField (P sIn) paperGrowthOne paperGrowthTwo)
          (nonnegOrthant (Fin 3)) u₁ ∧
        routhCoeffThree (P sIn) paperGrowthOne paperGrowthTwo u₂ < 0 ∧
        ¬ IsExpStableOn (chemostatField (P sIn) paperGrowthOne paperGrowthTwo)
          (nonnegOrthant (Fin 3)) u₂)

private theorem slice_master {d smin sLPLo sLPHi sLPOutLo sLPOutHi σLPLo σLPHi
    x₁LPLo x₁LPHi x₂LPLo x₂LPHi sHLo sHHi sHOutLo sHOutHi σHLo σHHi
    x₁HLo x₁HHi x₂HLo x₂HHi a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ : ℝ} {Den : ℝ → ℝ}
    (hnum : (0 < d ∧ d < 5 / 2 ∧ monodBranchMinSubstrate (d + 4 / 5) (d + 3 / 2) = smin) ∧
      (smin < sLPLo ∧ sLPLo < sLPHi ∧ monodBranchSinDeriv d (d + 4 / 5) (d + 3 / 2) sLPLo < 0 ∧
        0 < monodBranchSinDeriv d (d + 4 / 5) (d + 3 / 2) sLPHi ∧
        sLPOutLo ≤ sLPLo ∧ sLPHi ≤ sLPOutHi ∧
        x₁LPLo < monodBranchX1 (d + 3 / 2) sLPHi ∧ monodBranchX1 (d + 3 / 2) sLPLo < x₁LPHi ∧
        x₂LPLo < monodBranchX2 (d + 4 / 5) sLPHi ∧ monodBranchX2 (d + 4 / 5) sLPLo < x₂LPHi ∧
        σLPLo < sLPLo + ((d + 4 / 5) / d) * monodBranchX1 (d + 3 / 2) sLPHi +
          ((d + 3 / 2) / d) * monodBranchX2 (d + 4 / 5) sLPHi ∧
        sLPHi + ((d + 4 / 5) / d) * monodBranchX1 (d + 3 / 2) sLPLo +
          ((d + 3 / 2) / d) * monodBranchX2 (d + 4 / 5) sLPLo < σLPHi) ∧
      (0 < a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧ 0 ≤ a₅ ∧ 0 ≤ a₆ ∧
        0 ≤ b₇ ∧ 0 ≤ b₈ ∧ 0 < b₉) ∧
      (smin < sHLo ∧ sHLo < sHHi ∧ sHHi < sLPLo ∧
        0 < descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ (sHLo - smin) ∧
        descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ (sHHi - smin) < 0 ∧
        sHOutLo ≤ sHLo ∧ sHHi ≤ sHOutHi ∧
        x₁HLo < monodBranchX1 (d + 3 / 2) sHHi ∧ monodBranchX1 (d + 3 / 2) sHLo < x₁HHi ∧
        x₂HLo < monodBranchX2 (d + 4 / 5) sHHi ∧ monodBranchX2 (d + 4 / 5) sHLo < x₂HHi ∧
        σHLo < sHLo + ((d + 4 / 5) / d) * monodBranchX1 (d + 3 / 2) sHHi +
          ((d + 3 / 2) / d) * monodBranchX2 (d + 4 / 5) sHHi ∧
        sHHi + ((d + 4 / 5) / d) * monodBranchX1 (d + 3 / 2) sHLo +
          ((d + 3 / 2) / d) * monodBranchX2 (d + 4 / 5) sHLo < σHHi))
    (hDen_pos : ∀ t > 0, 0 < Den t) (hDen_diff : ∀ t > 0, DifferentiableAt ℝ Den t)
    (hc₄_eq : ∀ t > 0, branchC4 d (d + 4 / 5) (d + 3 / 2) (smin + t) =
      descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t / Den t) :
    HopfSliceDiagram d (Ioo σLPLo σLPHi) (Ioo sLPOutLo sLPOutHi) (Ioo x₁LPLo x₁LPHi)
      (Ioo x₂LPLo x₂LPHi) (Ioo σHLo σHHi) (Ioo sHOutLo sHOutHi) (Ioo x₁HLo x₁HHi)
      (Ioo x₂HLo x₂HHi) := by
  rcases hnum with ⟨⟨hd_pos, hd_lt, hsmin_eq⟩, ⟨hsmin_lt_sLP, hsLP_lt, hsLP_lo, hsLP_hi,
    hsLP_out_lo, hsLP_out_hi, hx₁LP_lo, hx₁LP_hi, hx₂LP_lo, hx₂LP_hi, hσLP_lo, hσLP_hi⟩,
    ⟨ha₀, ha₁, ha₂, ha₃, ha₄, ha₅, _, hb₇, hb₈, hb₉⟩, ⟨hsmin_lt_sH, hsH_lt, hsH_lt_sLP, hPLo,
    hPHi, hsH_out_lo, hsH_out_hi, hx₁H_lo, hx₁H_hi, hx₂H_lo, hx₂H_hi, hσH_lo, hσH_hi⟩⟩
  let d₁ := d + 4 / 5; let d₂ := d + 3 / 2
  have hd₁ : 0 < d₁ := add_pos hd_pos (by norm_num); have hd₁_lt : d₁ < 4 := by dsimp [d₁]; linarith
  have hd₂ : 0 < d₂ := add_pos hd_pos (by norm_num); have hd₂_lt : d₂ < 4 := by dsimp [d₂]; linarith
  let σLP := monodFoldSin d d₁ d₂; let sLP := monodFoldSubstrate d d₁ d₂
  have hsLP_Ioo : sLP ∈ Ioo sLPLo sLPHi := (monodFoldSubstrate_mem_Ioo_iff hd_pos hd₁ hd₁_lt hd₂
    hd₂_lt (hsmin_eq ▸ hsmin_lt_sLP) hsLP_lt).mpr ⟨hsLP_lo, hsLP_hi⟩
  obtain ⟨hx₁LP_Ioo, hx₂LP_Ioo, hσLP_Ioo⟩ := monodMortality_pos_enclosure hd_pos hd_lt
    (hsmin_eq ▸ hsmin_lt_sLP) hsLP_Ioo hx₁LP_lo hx₁LP_hi hx₂LP_lo hx₂LP_hi hσLP_lo hσLP_hi
  rw [← monodFoldSin_apply] at hσLP_Ioo
  have hσLP_pos : 0 < σLP := monodFoldSin_pos hd_pos hd₁ hd₁_lt hd₂ hd₂_lt
  obtain ⟨hsetLP, hc₃LP, hdetLP, htanLP⟩ :=
    (paperMortality_operatingDiagram hσLP_pos hd_pos).2.2.1 ⟨hd_lt, rfl⟩
  let uLP := chemostatVec sLP (monodBranchX1 d₂ sLP) (monodBranchX2 d₁ sLP)
  obtain ⟨tH, htH_Ioo, htH_zero, hP'_neg, hP_pos, hP_neg, htH_uniq⟩ :=
    descartesDegNine_existsUnique_root ha₀ ha₁ ha₂ ha₃ ha₄ ha₅ hb₇ hb₈ hb₉
      (sub_pos.mpr hsmin_lt_sH) (sub_lt_sub_right hsH_lt smin) hPLo hPHi
  let sH := smin + tH
  have hsH_Ioo : sH ∈ Ioo sHLo sHHi := ⟨by linarith [htH_Ioo.1], by linarith [htH_Ioo.2]⟩
  have hsH_min : monodBranchMinSubstrate d₁ d₂ < sH := hsmin_eq ▸ hsmin_lt_sH.trans hsH_Ioo.1
  have hsH_lt_sLP : sH < sLP := hsH_Ioo.2.trans (hsH_lt_sLP.trans hsLP_Ioo.1)
  have htH_pos : 0 < tH := (sub_pos.mpr hsmin_lt_sH).trans htH_Ioo.1
  have htLP_gt : tH < sLP - smin := lt_sub_iff_add_lt'.mpr hsH_lt_sLP
  have hc₄LP :
      routhCoeffFour (paperMortalityParams σLP d) paperGrowthOne paperGrowthTwo uLP < 0 := by
    rw [paperMortalityParams_eq, (routhCoeffs_monodBranch_eq σLP d hd₁ hd₁_lt hd₂ hd₂_lt
      (monodFoldSubstrate_spec hd_pos hd₁ hd₁_lt hd₂ hd₂_lt).1).2.2.2, show branchC4 d d₁ d₂ sLP =
      branchC4 d d₁ d₂ (smin + (sLP - smin)) by ring_nf, hc₄_eq _ (htH_pos.trans htLP_gt)]
    exact div_neg_of_neg_of_pos (hP_neg _ htLP_gt) (hDen_pos _ (htH_pos.trans htLP_gt))
  let σH := monodBranchSin d d₁ d₂ sH
  let uH := chemostatVec sH (monodBranchX1 d₂ sH) (monodBranchX2 d₁ sH)
  have hσLP_lt_σH : σLP < σH :=
    monodFoldSin_lt_of_ne hd_pos hd₁ hd₁_lt hd₂ hd₂_lt hsH_min hsH_lt_sLP.ne
  have huH_pos : IsPositiveEquilibrium (paperMortalityParams σH d)
      paperGrowthOne paperGrowthTwo uH := paperMortalityParams_eq σH d ▸
    isPositiveEquilibrium_monodBranch hd_pos hd₁ hd₁_lt hd₂ hd₂_lt hsH_min
  have hsdH_neg : monodBranchSinDeriv d d₁ d₂ sH < 0 :=
    (monodBranchSinDeriv_sign_iff hd_pos hd₁ hd₁_lt hd₂ hd₂_lt hsH_min).1.mpr hsH_lt_sLP
  have hc₃H_pos : 0 < routhCoeffThree (paperMortalityParams σH d)
      paperGrowthOne paperGrowthTwo uH := paperMortalityParams_eq σH d ▸
    (routhCoeffThree_monodBranch_sign σH hd_pos hd₁ hd₁_lt hd₂ hd₂_lt hsH_min).1.mpr hsdH_neg
  have hc₄H_zero : routhCoeffFour (paperMortalityParams σH d)
      paperGrowthOne paperGrowthTwo uH = 0 := by
    rw [paperMortalityParams_eq, (routhCoeffs_monodBranch_eq σH d hd₁ hd₁_lt hd₂ hd₂_lt
      hsH_min).2.2.2, show branchC4 d d₁ d₂ sH = branchC4 d d₁ d₂ (smin + tH) from rfl,
      hc₄_eq tH htH_pos, htH_zero, zero_div]
  have huniq : ∀ σ' u', σLP < σ' →
      IsPositiveEquilibrium (paperMortalityParams σ' d) paperGrowthOne paperGrowthTwo u' →
      0 < routhCoeffThree (paperMortalityParams σ' d) paperGrowthOne paperGrowthTwo u' →
      routhCoeffFour (paperMortalityParams σ' d) paperGrowthOne paperGrowthTwo u' = 0 →
      σ' = σH ∧ u' = uH := by
    intro σ' u' _ hu' _ hc₄'; rw [paperMortalityParams_eq] at hu' hc₄'
    obtain ⟨_, _, hs'_min, hu'_eq, hσ'_eq⟩ :=
      eq_monodBranch_of_isPositiveEquilibrium hd_pos hd₁ hd₂ hu'
    rw [hu'_eq, (routhCoeffs_monodBranch_eq σ' d hd₁ hd₁_lt hd₂ hd₂_lt hs'_min).2.2.2] at hc₄'
    have ht'_pos : 0 < u' 0 - smin := by linarith [hsmin_eq ▸ hs'_min]
    rw [show u' 0 = smin + (u' 0 - smin) by ring, hc₄_eq _ ht'_pos, div_eq_zero_iff] at hc₄'
    have hs'_eq : u' 0 = sH := by
      linarith [htH_uniq _ ht'_pos (hc₄'.resolve_right (hDen_pos _ ht'_pos).ne')]
    exact ⟨hσ'_eq.trans (hs'_eq ▸ rfl), hu'_eq.trans (hs'_eq ▸ rfl)⟩
  obtain ⟨hx₁H_Ioo, hx₂H_Ioo, hσH_Ioo⟩ := monodMortality_pos_enclosure hd_pos hd_lt
    (hsmin_eq ▸ hsmin_lt_sH) hsH_Ioo hx₁H_lo hx₁H_hi hx₂H_lo hx₂H_hi hσH_lo hσH_hi
  have hPσH : (paperMortalityParams σH d).HasPosRates := by
    rw [paperMortalityParams_eq, ChemostatParams.hasPosRates_iff]
    exact ⟨hσLP_pos.trans hσLP_lt_σH, hd_pos, hd₁, hd₂⟩
  obtain ⟨hc₂H_pos, _, hreal_root, ⟨_, him_pos, him_neg⟩, _, _⟩ :=
    hopf_spectrum_of_routhCoeffThree_pos_of_routhCoeffFour_eq_zero hPσH
      isObligateMutualismGrowth_paperGrowthOne isObligateMutualismGrowth_paperGrowthTwo
      huH_pos hc₃H_pos hc₄H_zero
  have hanti := monodBranchSin_strictAntiOn_Ioc hd_pos hd₁ hd₁_lt hd₂ hd₂_lt
  have hs_gt_of_lt {s sIn : ℝ} (hs : s ∈ Ioc (monodBranchMinSubstrate d₁ d₂) sLP)
      (hsin : monodBranchSin d d₁ d₂ s = sIn) (hlt : sIn < σH) : sH < s := by
    rcases lt_trichotomy s sH with h | rfl | h
    · exact (hlt.not_gt (hsin ▸ hanti hs ⟨hsH_min, hsH_lt_sLP.le⟩ h)).elim
    · exact (hlt.ne (by dsimp [σH]; exact hsin.symm)).elim
    · exact h
  have hs_lt_of_gt {s sIn : ℝ} (hs : s ∈ Ioc (monodBranchMinSubstrate d₁ d₂) sLP)
      (hsin : monodBranchSin d d₁ d₂ s = sIn) (hgt : σH < sIn) : s < sH := by
    rcases lt_trichotomy s sH with h | rfl | h
    · exact h
    · exact (hgt.ne (by dsimp [σH]; exact hsin)).elim
    · exact (hgt.not_gt (hsin ▸ hanti ⟨hsH_min, hsH_lt_sLP.le⟩ hs h)).elim
  have hbranch : ∃ (u₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (r μ ν : ℝ → ℝ) (ε : ℝ),
      0 < ε ∧ ContDiffAt ℝ 1 r σH ∧ ContDiffAt ℝ 1 μ σH ∧ ContDiffAt ℝ 1 ν σH ∧
      u₁ σH = uH ∧ μ σH = 0 ∧
      ν σH = Real.sqrt (routhCoeffTwo (paperMortalityParams σH d)
        paperGrowthOne paperGrowthTwo uH) ∧ deriv μ σH < 0 ∧
      ∀ sIn ∈ Ioo (σH - ε) (σH + ε),
        IsPositiveEquilibrium (paperMortalityParams sIn d) paperGrowthOne paperGrowthTwo (u₁ sIn) ∧
        u₁ sIn 0 < sLP ∧ r sIn < 0 ∧ 0 < ν sIn ∧
        (chemostatJacobian (paperMortalityParams sIn d) paperGrowthOne paperGrowthTwo
          (u₁ sIn)).charpoly = (X - C (r sIn)) * ((X - C (μ sIn)) ^ 2 + C (ν sIn ^ 2)) ∧
        (sIn < σH → 0 < μ sIn) ∧ (σH < sIn → μ sIn < 0) := by
    obtain ⟨hc₁_cd, hc₂_cd, hc₃_cd, hsin_cd⟩ :=
      contDiffAt_branchCoeffs (d := d) hd₁ hd₁_lt hd₂ hd₂_lt hsH_min
    let G : ℝ × ℝ → ℝ := fun q ↦ monodBranchSin d d₁ d₂ q.2 - q.1
    have hG₀ : G (σH, sH) = 0 := by dsimp [G, σH]; ring
    have hG_cd : ContDiffAt ℝ 1 G (σH, sH) :=
      (hsin_cd.comp (σH, sH) contDiffAt_snd).sub contDiffAt_fst
    obtain ⟨_, hA₁H, hA₂H, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hsH_min
    have hinv_G : (fderiv ℝ G (σH, sH) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
      have hG_inr : fderiv ℝ G (σH, sH) ∘L .inr ℝ ℝ ℝ = monodBranchSinDeriv d d₁ d₂ sH • .id ℝ ℝ :=
        ((hG_cd.differentiableAt one_ne_zero).hasFDerivAt.comp sH
          (hasFDerivAt_prodMk_right σH sH)).unique
          (((hasDerivAt_monodBranchSin d hA₁H.ne' hA₂H.ne').sub_const σH).hasFDerivAt.congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp [mul_comm]))
      rw [hG_inr]; exact isInvertible_smul_id hsdH_neg.ne
    let s₁ := hG_cd.implicitFunction one_ne_zero hinv_G
    have hs₁₀ : s₁ σH = sH := hG_cd.implicitFunction_apply_self one_ne_zero hinv_G
    have hs₁_cd : ContDiffAt ℝ 1 s₁ σH := hG_cd.contDiffAt_implicitFunction one_ne_zero hinv_G
    have hs₁_ev : ∀ᶠ sIn in 𝓝 σH, monodBranchSin d d₁ d₂ (s₁ sIn) = sIn :=
      (hG_cd.eventually_apply_implicitFunction one_ne_zero hinv_G).mono fun _ h ↦
        sub_eq_zero.mp (hG₀ ▸ h)
    have hs₁_diff : DifferentiableAt ℝ s₁ σH := hs₁_cd.differentiableAt one_ne_zero
    have hs₁_deriv : deriv s₁ σH < 0 := by
      have heq := ((hs₁₀.symm ▸ hasDerivAt_monodBranchSin (d := d) hA₁H.ne' hA₂H.ne').comp σH
        hs₁_diff.hasDerivAt).unique ((hasDerivAt_id' σH).congr_of_eventuallyEq hs₁_ev)
      rw [hs₁₀] at heq
      exact (mul_pos_iff.mp (heq ▸ one_pos)).elim (fun h ↦ (hsdH_neg.not_gt h.1).elim) (·.2)
    let c₁F : ℝ → ℝ := fun sIn ↦ branchC1 d d₁ d₂ (s₁ sIn)
    let c₂F : ℝ → ℝ := fun sIn ↦ branchC2 d₁ d₂ (s₁ sIn)
    let c₃F : ℝ → ℝ := fun sIn ↦ branchC3 d d₁ d₂ (s₁ sIn)
    have hc₁F_cd : ContDiffAt ℝ 1 c₁F σH := (hs₁₀.symm ▸ hc₁_cd).comp σH hs₁_cd
    have hc₂F_cd : ContDiffAt ℝ 1 c₂F σH := (hs₁₀.symm ▸ hc₂_cd).comp σH hs₁_cd
    have hc₃F_cd : ContDiffAt ℝ 1 c₃F σH := (hs₁₀.symm ▸ hc₃_cd).comp σH hs₁_cd
    obtain ⟨hc₁_eqH, hc₂_eqH, _, hc₄_eqH⟩ :=
      routhCoeffs_monodBranch_eq σH d hd₁ hd₁_lt hd₂ hd₂_lt hsH_min
    rw [← paperMortalityParams_eq σH d] at hc₁_eqH hc₂_eqH hc₄_eqH
    have hc₁F_pos : 0 < c₁F σH := by
      dsimp [c₁F]; rw [hs₁₀, ← hc₁_eqH]; exact routhCoeffOne_pos_of_isPositiveEquilibrium hPσH
        isObligateMutualismGrowth_paperGrowthOne isObligateMutualismGrowth_paperGrowthTwo huH_pos
    have hc₂F_pos : 0 < c₂F σH := by dsimp [c₂F]; rw [hs₁₀, ← hc₂_eqH]; exact hc₂H_pos
    have hc₄F_zero : c₁F σH * c₂F σH - c₃F σH = 0 := by
      dsimp [c₁F, c₂F, c₃F]; rw [hs₁₀]; change branchC4 d d₁ d₂ sH = 0; rw [← hc₄_eqH, hc₄H_zero]
    let c₄' := (descartesDegNineDeriv a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tH / Den tH) * deriv s₁ σH
    have hc₄'_pos : 0 < c₄' :=
      mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hP'_neg (hDen_pos tH htH_pos)) hs₁_deriv
    have hs₁_Ioo_ev : ∀ᶠ sIn in 𝓝 σH, 0 < sIn ∧ s₁ sIn ∈ Ioo (monodBranchMinSubstrate d₁ d₂) sLP ∧
        monodBranchSin d d₁ d₂ (s₁ sIn) = sIn :=
      (continuousAt_id.eventually (Ioi_mem_nhds (hσLP_pos.trans hσLP_lt_σH))).and
        ((hs₁_cd.continuousAt.eventually (Ioo_mem_nhds (hs₁₀.symm ▸ hsH_min)
          (hs₁₀.symm ▸ hsH_lt_sLP))).and hs₁_ev)
    have hc₄F_deriv : HasDerivAt (fun sIn ↦ c₁F sIn * c₂F sIn - c₃F sIn) c₄' σH := by
      have hdiv := (hasDerivAt_descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tH).div
        (hDen_diff tH htH_pos).hasDerivAt (hDen_pos tH htH_pos).ne'
      have hrat : HasDerivAt (fun t ↦ descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ t / Den t)
          (descartesDegNineDeriv a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ tH / Den tH) (s₁ σH - smin) := by
        rw [show s₁ σH - smin = tH by dsimp [sH] at hs₁₀; linarith]
        refine hdiv.congr_deriv ?_
        rw [htH_zero, zero_mul, sub_zero]; field_simp [(hDen_pos tH htH_pos).ne']
      refine (hrat.comp σH (hs₁_diff.hasDerivAt.sub_const smin)).congr_of_eventuallyEq
        (hs₁_Ioo_ev.mono fun sIn hsIn ↦ ?_)
      have heq := hc₄_eq (s₁ sIn - smin) (by linarith [hsmin_eq ▸ hsIn.2.1.1])
      rwa [show smin + (s₁ sIn - smin) = s₁ sIn by ring] at heq
    obtain ⟨r, μ, ν, ε₁, hε₁, hr_cd, hμ_cd, hν_cd, _, hμ₀, hν₀, hμ_deriv, hloc⟩ :=
      exists_hopf_eigenvalue_branch_of_cubic hc₁F_cd hc₂F_cd hc₃F_cd hc₁F_pos hc₂F_pos
        hc₄F_zero hc₄F_deriv
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hs₁_Ioo_ev
    refine ⟨fun sIn ↦ chemostatVec (s₁ sIn) (monodBranchX1 d₂ (s₁ sIn))
        (monodBranchX2 d₁ (s₁ sIn)), r, μ, ν, min ε₁ ε₂, lt_min hε₁ hε₂, hr_cd, hμ_cd, hν_cd,
      by simp [uH, hs₁₀], hμ₀, by rw [hν₀]; dsimp [c₂F]; rw [hs₁₀, hc₂_eqH],
      by rw [hμ_deriv.deriv]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hc₄'_pos) (by positivity),
      fun sIn hsIn ↦ ?_⟩
    obtain ⟨hrp, hνp, hfac, hμ_pos_iff, hμ_neg_iff, _⟩ := hloc sIn
      ⟨by linarith [hsIn.1, min_le_left ε₁ ε₂], by linarith [hsIn.2, min_le_left ε₁ ε₂]⟩
    obtain ⟨_, hs₁_mem, hs₁_sin⟩ := hball₂ (y := sIn) (by rw [Real.dist_eq, abs_lt]; exact
      ⟨by linarith [hsIn.1, min_le_right ε₁ ε₂], by linarith [hsIn.2, min_le_right ε₁ ε₂]⟩)
    have hu₁_pos : IsPositiveEquilibrium (paperMortalityParams sIn d)
        paperGrowthOne paperGrowthTwo _ := paperMortalityParams_eq sIn d ▸ hs₁_sin ▸
      isPositiveEquilibrium_monodBranch hd_pos hd₁ hd₁_lt hd₂ hd₂_lt hs₁_mem.1
    obtain ⟨hc₁_eq, hc₂_eq, hc₃_eq, _⟩ :=
      routhCoeffs_monodBranch_eq sIn d hd₁ hd₁_lt hd₂ hd₂_lt hs₁_mem.1
    rw [← paperMortalityParams_eq sIn d] at hc₁_eq hc₂_eq hc₃_eq
    have ht_pos : 0 < s₁ sIn - smin := by linarith [hsmin_eq ▸ hs₁_mem.1]
    have hc₄_rel : c₁F sIn * c₂F sIn - c₃F sIn = descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉
        (s₁ sIn - smin) / Den (s₁ sIn - smin) := by
      have heq := hc₄_eq (s₁ sIn - smin) ht_pos; rwa [show smin + (s₁ sIn - smin) = s₁ sIn by ring]
        at heq
    refine ⟨hu₁_pos, hs₁_mem.2, hrp, hνp, ?_, fun hlt ↦ hμ_pos_iff.mpr ?_,
      fun hgt ↦ hμ_neg_iff.mpr ?_⟩
    · rw [charpoly_chemostatJacobian_of_isPositiveEquilibrium hu₁_pos, hc₁_eq, hc₂_eq, hc₃_eq]
      exact hfac
    · rw [hc₄_rel]; exact div_neg_of_neg_of_pos (hP_neg (s₁ sIn - smin)
        (lt_sub_iff_add_lt'.mpr (hs_gt_of_lt ⟨hs₁_mem.1, hs₁_mem.2.le⟩ hs₁_sin hlt)))
        (hDen_pos _ ht_pos)
    · rw [hc₄_rel]; exact div_pos (hP_pos (s₁ sIn - smin) ⟨ht_pos,
        sub_lt_iff_lt_add'.mpr (hs_lt_of_gt ⟨hs₁_mem.1, hs₁_mem.2.le⟩ hs₁_sin hgt)⟩)
        (hDen_pos _ ht_pos)
  have hc₄_branch : ∀ sIn (u₁ u₂ : EuclideanSpace ℝ (Fin 3)), σLP < sIn →
      {u | IsPositiveEquilibrium (paperMortalityParams sIn d) paperGrowthOne paperGrowthTwo u} =
        {u₁, u₂} → u₁ 0 < sLP →
      ∃ hs₁_min : monodBranchMinSubstrate d₁ d₂ < u₁ 0, monodBranchSin d d₁ d₂ (u₁ 0) = sIn ∧
        routhCoeffFour (paperMortalityParams sIn d) paperGrowthOne paperGrowthTwo u₁ =
          descartesDegNine a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₇ b₈ b₉ (u₁ 0 - smin) / Den (u₁ 0 - smin) ∧
        0 < u₁ 0 - smin := by
    intro sIn u₁ u₂ _ hset _
    have hu₁_pos : IsPositiveEquilibrium (paperMortalityParams sIn d)
        paperGrowthOne paperGrowthTwo u₁ := by
      have hmem : u₁ ∈ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := mem_insert u₁ _
      rwa [← hset, mem_ofPred_eq] at hmem
    rw [paperMortalityParams_eq] at hu₁_pos
    obtain ⟨_, _, hs₁_min, hu₁_eq, hs₁_sin⟩ :=
      eq_monodBranch_of_isPositiveEquilibrium hd_pos hd₁ hd₂ hu₁_pos
    have hpos : 0 < u₁ 0 - smin := by linarith [hsmin_eq ▸ hs₁_min]
    have heq := hc₄_eq (u₁ 0 - smin) hpos
    rw [show smin + (u₁ 0 - smin) = u₁ 0 by ring] at heq
    refine ⟨hs₁_min, hs₁_sin.symm, ?_, hpos⟩
    rw [paperMortalityParams_eq, hu₁_eq,
      (routhCoeffs_monodBranch_eq sIn d hd₁ hd₁_lt hd₂ hd₂_lt hs₁_min).2.2.2]
    exact heq
  refine ⟨fun sIn hsIn ↦ (paperMortality_operatingDiagram hsIn hd_pos).1, hσLP_Ioo,
    ⟨hsLP_out_lo.trans_lt hsLP_Ioo.1, hsLP_Ioo.2.trans_le hsLP_out_hi⟩,
    ⟨uLP, hsetLP, rfl, hx₁LP_Ioo, hx₂LP_Ioo, hc₃LP, hdetLP, htanLP, hc₄LP⟩,
    fun sIn hsIn hlt ↦ (paperMortality_operatingDiagram hsIn hd_pos).2.1 (Or.inr hlt),
    ⟨σH, uH, hσLP_lt_σH, huH_pos, hc₃H_pos, hc₄H_zero, huniq, hσH_Ioo,
      ⟨hsH_out_lo.trans_lt hsH_Ioo.1, hsH_Ioo.2.trans_le hsH_out_hi⟩, hx₁H_Ioo, hx₂H_Ioo,
      hc₂H_pos, hreal_root, ⟨him_pos, him_neg⟩, hbranch,
      fun sIn hsIn_lo _ ↦ ?_, fun sIn hsIn_gt ↦ ?_⟩⟩
  · obtain ⟨u₁, u₂, hset, _, hu₁_lt, hu₂_gt, hc₃_1, hc₃_2, hnot2, hc₄_neg_imp, _, _⟩ :=
      (paperMortality_operatingDiagram (hσLP_pos.trans hsIn_lo) hd_pos).2.2.2 ⟨hd_lt, hsIn_lo⟩
    obtain ⟨hs₁_min, hs₁_sin, hc₄_eq_u₁, ht₁_pos⟩ := hc₄_branch sIn u₁ u₂ hsIn_lo hset hu₁_lt
    have hc₄_1 := div_neg_of_neg_of_pos (hP_neg (u₁ 0 - smin) (lt_sub_iff_add_lt'.mpr
      (hs_gt_of_lt ⟨hs₁_min, hu₁_lt.le⟩ hs₁_sin ‹_›))) (hDen_pos _ ht₁_pos)
    rw [← hc₄_eq_u₁] at hc₄_1
    exact ⟨u₁, u₂, hu₁_lt, hu₂_gt, hset, hc₃_1, hc₄_1, hc₄_neg_imp hc₄_1, hc₃_2, hnot2⟩
  · have hsIn_lo := hσLP_lt_σH.trans hsIn_gt
    obtain ⟨u₁, u₂, hset, _, hu₁_lt, hu₂_gt, hc₃_1, hc₃_2, hnot2, _, _, hc₄_pos_imp⟩ :=
      (paperMortality_operatingDiagram (hσLP_pos.trans hsIn_lo) hd_pos).2.2.2 ⟨hd_lt, hsIn_lo⟩
    obtain ⟨hs₁_min, hs₁_sin, hc₄_eq_u₁, ht₁_pos⟩ := hc₄_branch sIn u₁ u₂ hsIn_lo hset hu₁_lt
    have hc₄_1 := div_pos (hP_pos (u₁ 0 - smin) ⟨ht₁_pos, sub_lt_iff_lt_add'.mpr
      (hs_lt_of_gt ⟨hs₁_min, hu₁_lt.le⟩ hs₁_sin hsIn_gt)⟩) (hDen_pos _ ht₁_pos)
    rw [← hc₄_eq_u₁] at hc₄_1
    exact ⟨u₁, u₂, hu₁_lt, hu₂_gt, hset, hc₃_1, hc₄_1, hc₄_pos_imp hc₄_1, hc₃_2, hnot2⟩

/-! ### 4. Certified One-Parameter Bifurcation Slices -/

/-- **One-parameter bifurcation slice for `D = 0.195`** (`d = 39 / 200`): washout LES everywhere,
fold threshold `σLP ∈ (2.882, 2.884)` (`c₃ = 0`, `c₄ < 0`), unique Hopf threshold
`σH ∈ (3.289, 3.290)` (`deriv μ σH < 0`), and global regime partition. -/
theorem paperSlice_d0195 : HopfSliceDiagram (39 / 200)
      (Ioo (2882 / 1000) (2884 / 1000)) (Ioo (668 / 1000) (670 / 1000))
      (Ioo (189 / 1000) (191 / 1000)) (Ioo (143 / 1000) (144 / 1000))
      (Ioo (3289 / 1000) (3290 / 1000)) (Ioo (338 / 1000) (339 / 1000))
      (Ioo (243 / 1000) (244 / 1000)) (Ioo (196 / 1000) (197 / 1000)) := by
  let Den : ℝ → ℝ := fun t ↦ 5120000000000 * t ^ 2 * (461 * t + 80) ^ 2 *
    (4610 * t + 339) ^ 3 * (4610 * t + 1261) ^ 2 * (2770610 * t + 20261) ^ 2
  refine slice_master (smin := 339 / 4610) (sLPLo := 66897 / 100000) (sLPHi := 66899 / 100000)
    (sHLo := 33821 / 100000) (sHHi := 33822 / 100000)
    (a₀ := 58163721589242623792989213746462720000)
    (a₁ := 47674348301313993827187869533730822396160)
    (a₂ := 10477918246707047920058366243082692883827472)
    (a₃ := 358153484267979569190660198946046004171348720)
    (a₄ := 4325275627674214477840470749078044252402697037)
    (a₅ := 21187251957139573621509946075394189259402673410)
    (a₆ := 10437960854321015513017650652165616266057259400)
    (b₇ := 294711181611422631385181067147987634975503894000)
    (b₈ := 1061022222473843248514316182519915323453685910000)
    (b₉ := 1152796715689190881225896165791899760576240700000) (Den := Den)
    (by simp only [monodBranchMinSubstrate_apply, monodBranchSinDeriv_apply, monodBranchX1_apply,
      monodBranchX2_apply, descartesDegNine]; norm_num)
    (fun _ _ ↦ by dsimp [Den]; positivity) (fun _ _ ↦ by dsimp [Den]; fun_prop)
    (fun _ _ ↦ branchC4_eq_descartes (s := 339 / 4610 + _) (A₁ := (2770610 * _ + 20261) / 922000)
      (A₂ := 461 * _ / 200) (B₁ := (4610 * _ + 1261) / 4610) (B₂ := (461 * _ + 80) / 461)
      (M := 9062258162078529169408000000000000000000000) (by positivity) (by ring) (by ring)
      (by ring) (by ring) (by dsimp [Den]; ring) (by dsimp [branchC4Num, descartesDegNine]; ring))

/-- **One-parameter bifurcation slice for `D = 0.2`** (`d = 1 / 5`): washout LES everywhere,
fold threshold `σLP ∈ (2.8504, 2.8505)` (`c₃ = 0`, `c₄ < 0`), unique Hopf threshold
`σH ∈ (3.2381, 3.2382)` (`deriv μ σH < 0`), and global regime partition. -/
theorem paperSlice_d0200 : HopfSliceDiagram (1 / 5)
      (Ioo (28504 / 10000) (28505 / 10000)) (Ioo (665 / 1000) (666 / 1000))
      (Ioo (191 / 1000) (192 / 1000)) (Ioo (144 / 1000) (145 / 1000))
      (Ioo (32381 / 10000) (32382 / 10000)) (Ioo (340 / 1000) (341 / 1000))
      (Ioo (244 / 1000) (245 / 1000)) (Ioo (197 / 1000) (198 / 1000)) := by
  let Den : ℝ → ℝ := fun t ↦ 10000000 * t ^ 2 * (23 * t + 4) ^ 2 * (138 * t + 1) ^ 2 *
    (230 * t + 17) ^ 3 * (230 * t + 63) ^ 2
  refine slice_master (smin := 17 / 230) (sLPLo := 66531 / 100000) (sLPHi := 66532 / 100000)
    (sHLo := 34087 / 100000) (sHHi := 34088 / 100000) (a₀ := 221045696000000)
    (a₁ := 182452077733498000) (a₂ := 40350051680248289856)
    (a₃ := 1376764244596883357580) (a₄ := 16608275012787441509525)
    (a₅ := 81485450537868978072250) (a₆ := 43525778064206297825000)
    (b₇ := 1105713343586314568750000) (b₈ := 3993130718662630353750000)
    (b₉ := 4334546513249557627500000) (Den := Den)
    (by simp only [monodBranchMinSubstrate_apply, monodBranchSinDeriv_apply, monodBranchX1_apply,
      monodBranchX2_apply, descartesDegNine]; norm_num)
    (fun _ _ ↦ by dsimp [Den]; positivity) (fun _ _ ↦ by dsimp [Den]; fun_prop)
    (fun _ _ ↦ branchC4_eq_descartes (s := 17 / 230 + _) (A₁ := (138 * _ + 1) / 46)
      (A₂ := 23 * _ / 10) (B₁ := (230 * _ + 63) / 230) (B₂ := (23 * _ + 4) / 23)
      (M := 34048254470000000000) (by positivity) (by ring) (by ring) (by ring) (by ring)
      (by dsimp [Den]; ring) (by dsimp [branchC4Num, descartesDegNine]; ring))

/-- **One-parameter bifurcation slice for `D = 0.22`** (`d = 11 / 50`): washout LES everywhere,
fold threshold `σLP ∈ (2.736, 2.737)` (`c₃ = 0`, `c₄ < 0`), unique Hopf threshold
`σH ∈ (3.0589, 3.0591)` (`deriv μ σH < 0`), and global regime partition. -/
theorem paperSlice_d0220 : HopfSliceDiagram (11 / 50)
      (Ioo (2736 / 1000) (2737 / 1000)) (Ioo (652 / 1000) (653 / 1000))
      (Ioo (196 / 1000) (197 / 1000)) (Ioo (149 / 1000) (150 / 1000))
      (Ioo (30589 / 10000) (30591 / 10000)) (Ioo (351 / 1000) (352 / 1000))
      (Ioo (246 / 1000) (247 / 1000)) (Ioo (199 / 1000) (201 / 1000)) := by
  let Den : ℝ → ℝ := fun t ↦ 625000000 * t ^ 2 * (57 * t + 10) ^ 2 * (570 * t + 43) ^ 3 *
    (570 * t + 157) ^ 2 * (84930 * t + 593) ^ 2
  refine slice_master (smin := 43 / 570) (sLPLo := 65260 / 100000) (sLPHi := 65261 / 100000)
    (sHLo := 35175 / 100000) (sHHi := 35176 / 100000) (a₀ := 3237797399436640485720000)
    (a₁ := 2749904831375369433697149060) (a₂ := 623889051168856147026538438242)
    (a₃ := 21133333270134177234749572271670) (a₄ := 253775320316151614806616845685397)
    (a₅ := 1252386327471403582939857710302710) (a₆ := 865382271156519234504308483171400)
    (b₇ := 15380847176797845477203012338014000) (b₈ := 56287802896543081938140366662710000)
    (b₉ := 60880796704048310695256479391700000) (Den := Den)
    (by simp only [monodBranchMinSubstrate_apply, monodBranchSinDeriv_apply, monodBranchX1_apply,
      monodBranchX2_apply, descartesDegNine]; norm_num)
    (fun _ _ ↦ by dsimp [Den]; positivity) (fun _ _ ↦ by dsimp [Den]; fun_prop)
    (fun _ _ ↦ branchC4_eq_descartes (s := 43 / 570 + _) (A₁ := (84930 * _ + 593) / 28500)
      (A₂ := 57 * _ / 25) (B₁ := (570 * _ + 157) / 570) (B₂ := (57 * _ + 10) / 57)
      (M := 477269895799072265625000000000) (by positivity) (by ring) (by ring) (by ring)
      (by ring) (by dsimp [Den]; ring) (by dsimp [branchC4Num, descartesDegNine]; ring))

/-- **One-parameter bifurcation slice for `D = 0.224`** (`d = 28 / 125`): washout LES everywhere,
fold threshold `σLP ∈ (2.716, 2.717)` (`c₃ = 0`, `c₄ < 0`), unique Hopf threshold
`σH ∈ (3.0273, 3.0274)` (`deriv μ σH < 0`), and global regime partition. -/
theorem paperSlice_d0224 : HopfSliceDiagram (28 / 125)
      (Ioo (2716 / 1000) (2717 / 1000)) (Ioo (650 / 1000) (651 / 1000))
      (Ioo (197 / 1000) (198 / 1000)) (Ioo (150 / 1000) (151 / 1000))
      (Ioo (30273 / 10000) (30274 / 10000)) (Ioo (353 / 1000) (354 / 1000))
      (Ioo (247 / 1000) (248 / 1000)) (Ioo (200 / 1000) (201 / 1000)) := by
  let Den : ℝ → ℝ := fun t ↦ 30517578125 * t ^ 2 * (569 * t + 100) ^ 2 * (5690 * t + 431) ^ 3 *
    (5690 * t + 1569) ^ 2 * (529170 * t + 3667) ^ 2
  refine slice_master (smin := 431 / 5690) (sLPLo := 65039 / 100000) (sLPHi := 65040 / 100000)
    (sHLo := 35398 / 100000) (sHHi := 35399 / 100000) (a₀ := 61519064290096452732089958400000000)
    (a₁ := 52554465108591312314106467525427968000)
    (a₂ := 11985931278985509952552411893445587517920)
    (a₃ := 405409314301872495929634057413707948681200)
    (a₄ := 4863692666457980970121156923605806467869824)
    (a₅ := 24027938664875014822601578446640268429539520)
    (a₆ := 17316584533706878511689896759561865113356800)
    (b₇ := 289222016888366075798527727439088581004768000)
    (b₈ := 1061445512749670177215554721922374806155520000)
    (b₉ := 1147246505777473081775489406278732658134400000) (Den := Den)
    (by simp only [monodBranchMinSubstrate_apply, monodBranchSinDeriv_apply, monodBranchX1_apply,
      monodBranchX2_apply, descartesDegNine]; norm_num)
    (fun _ _ ↦ by dsimp [Den]; positivity) (fun _ _ ↦ by dsimp [Den]; fun_prop)
    (fun _ _ ↦ branchC4_eq_descartes (s := 431 / 5690 + _) (A₁ := 2 * (529170 * _ + 3667) / 355625)
      (A₂ := 569 * _ / 250) (B₁ := (5690 * _ + 1569) / 5690) (B₂ := (569 * _ + 100) / 569)
      (M := 17983987616730189033783972263336181640625 / 2) (by positivity) (by ring) (by ring)
      (by ring) (by ring) (by dsimp [Den]; ring) (by dsimp [branchC4Num, descartesDegNine]; ring))

/-- **One-parameter bifurcation slice for `D = 0.23`** (`d = 23 / 100`): washout LES everywhere,
fold threshold `σLP ∈ (2.687, 2.688)` (`c₃ = 0`, `c₄ < 0`), unique Hopf threshold
`σH ∈ (2.982, 2.983)` (`deriv μ σH < 0`), and global regime partition. -/
theorem paperSlice_d0230 : HopfSliceDiagram (23 / 100)
      (Ioo (2687 / 1000) (2688 / 1000)) (Ioo (647 / 1000) (648 / 1000))
      (Ioo (199 / 1000) (200 / 1000)) (Ioo (152 / 1000) (153 / 1000))
      (Ioo (2982 / 1000) (2983 / 1000)) (Ioo (357 / 1000) (358 / 1000))
      (Ioo (247 / 1000) (248 / 1000)) (Ioo (201 / 1000) (202 / 1000)) := by
  let Den : ℝ → ℝ := fun t ↦ 160000000000 * t ^ 2 * (227 * t + 40) ^ 2 * (2270 * t + 173) ^ 3 *
    (2270 * t + 627) ^ 2 * (674190 * t + 4619) ^ 2
  refine slice_master (smin := 173 / 2270) (sLPLo := 64726 / 100000) (sLPHi := 64727 / 100000)
    (sHLo := 35735 / 100000) (sHHi := 35736 / 100000) (a₀ := 860600994196915296400384593920000)
    (a₁ := 741707099672129971812887979196509760) (a₂ := 170505099660492733268526476443970290488)
    (a₃ := 5754351775313065995275058026055060009480)
    (a₄ := 68936271976421768579185450383489086843597)
    (a₅ := 341085507052054319447412742719025024235410)
    (a₆ := 260673744726054165629916900083804364859400)
    (b₇ := 3983292829785702187641447033087934521494000)
    (b₈ := 14682842706719206305726837815819220053910000)
    (b₉ := 15853041854443512621983027664388822124700000) (Den := Den)
    (by simp only [monodBranchMinSubstrate_apply, monodBranchSinDeriv_apply, monodBranchX1_apply,
      monodBranchX2_apply, descartesDegNine]; norm_num)
    (fun _ _ ↦ by dsimp [Den]; positivity) (fun _ _ ↦ by dsimp [Den]; fun_prop)
    (fun _ _ ↦ branchC4_eq_descartes (s := 173 / 2270 + _) (A₁ := (674190 * _ + 4619) / 227000)
      (A₂ := 227 * _ / 100) (B₁ := (2270 * _ + 627) / 2270) (B₂ := (227 * _ + 40) / 227)
      (M := 124234149643671212000000000000000000000) (by positivity) (by ring) (by ring) (by ring)
      (by ring) (by dsimp [Den]; ring) (by dsimp [branchC4Num, descartesDegNine]; ring))

/-! ### 5. Benchmark Parameter-Slice Corollaries at `D = 0.2` -/

/-- **Washout witness (`S_in = 2`, `D = 0.2`)**: `washoutEquilibrium` is LES on
`ODE.nonnegOrthant (Fin 3)` and no positive coexistence equilibrium exists. -/
theorem no_posEq_paperMortality_two :
    let P := paperMortalityParams 2 (1 / 5)
    IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
      (nonnegOrthant (Fin 3)) (washoutEquilibrium P) ∧
    ¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u :=
  ⟨paperSlice_d0200.washoutStable 2 (by norm_num),
    paperSlice_d0200.noPosEqBelowFold 2 (by norm_num) (by linarith [paperSlice_d0200.foldSinMem.1])⟩

/-- **Unstable coexistence witness (`S_in = 3`, `D = 0.2`)**: washout is LES while exact two
positive equilibria `{u₁, u₂}` exist and are both unstable (`c₄(u₁) < 0`, `c₃(u₂) < 0`). -/
theorem two_unstable_posEq_paperMortality_three :
    let P := paperMortalityParams 3 (1 / 5)
    IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
      (nonnegOrthant (Fin 3)) (washoutEquilibrium P) ∧
    ∃ u₁ u₂, {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
      0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
      routhCoeffFour P paperGrowthOne paperGrowthTwo u₁ < 0 ∧
      ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo) (nonnegOrthant (Fin 3)) u₁ ∧
      routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
      ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) u₂ := by
  obtain ⟨_, _, _, _, _, _, _, hσH, _, _, _, _, _, _, _, hpart1, _⟩ :=
    paperSlice_d0200.hopfBifurcation
  obtain ⟨u₁, u₂, _, _, hu⟩ := hpart1 3 (by linarith [paperSlice_d0200.foldSinMem.2])
    (by linarith [hσH.1])
  exact ⟨paperSlice_d0200.washoutStable 3 (by norm_num), u₁, u₂, hu⟩

/-- **Bistable coexistence witness (`S_in = 4`, `D = 0.2`)**: washout coexists with `{u₁, u₂}`,
where `u₁` is LES (`0 < c₃(u₁)`, `0 < c₄(u₁)`) on `nonnegOrthant (Fin 3)` and `u₂` is unstable. -/
theorem bistable_posEq_paperMortality_four :
    let P := paperMortalityParams 4 (1 / 5)
    IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
      (nonnegOrthant (Fin 3)) (washoutEquilibrium P) ∧
    ∃ u₁ u₂, {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
      0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
      0 < routhCoeffFour P paperGrowthOne paperGrowthTwo u₁ ∧
      IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo) (nonnegOrthant (Fin 3)) u₁ ∧
      routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
      ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) u₂ := by
  obtain ⟨_, _, _, _, _, _, _, hσH, _, _, _, _, _, _, _, _, hpart2⟩ :=
    paperSlice_d0200.hopfBifurcation
  obtain ⟨u₁, u₂, _, _, hu⟩ := hpart2 4 (by linarith [hσH.2])
  exact ⟨paperSlice_d0200.washoutStable 4 (by norm_num), u₁, u₂, hu⟩

end Papers.arxiv_2603_11002
