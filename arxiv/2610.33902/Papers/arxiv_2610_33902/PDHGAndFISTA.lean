module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Hough, Stephen A. Vavasis,
   "Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors",
   arXiv:2610.33902, https://arxiv.org/abs/2610.33902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33902.Defs
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Sequences

/-!
# PDHG Infimal Displacement Vector, FISTA Convergence, and Separation Certificates

Formalization of Sections  and  of Hough & Vavasis
(`arXiv:2610.33902`):

1. **PDHG operator, metric norm, and dual IDV `v_D`**:
   `Papers.arxiv_2610_33902.pdhgOp`, `Papers.arxiv_2610_33902.pdhgMetricNormSq`,
   `Papers.arxiv_2610_33902.espImageCone`, and `Papers.arxiv_2610_33902.espIdvDual`,
   proving `v_D = proj_{b - A(C)}(0) = proj_{(A(C))^\circ}(b)` and that `(0, v_D)` uniquely
   minimizes the PDHG metric norm over `closure (range (fun p ↦ p - T p))`.
2. **FISTA residual convergence**:
   `Papers.arxiv_2610_33902.coneIndicator`, `Papers.arxiv_2610_33902.espFistaX`,
   `Papers.arxiv_2610_33902.espFistaResidual`,
   `Papers.arxiv_2610_33902.espIdvDual_eq_sub_of_isMinOn`,
   `Papers.arxiv_2610_33902.fista_residual_norm_sq_le`, and
   `Papers.arxiv_2610_33902.tendsto_espFistaResidual`.
3. **IDV separation, approximate residual bound, and separation verification (`esp.tex:619-628`)**:
   `Papers.arxiv_2610_33902.espIdvDual_separates`,
   `Papers.arxiv_2610_33902.residual_approx_sep_bound`, and
   `Papers.arxiv_2610_33902.isStrictSeparator_candidateMargin_iff`.

## Source correspondence

From `esp.tex` (`arXiv:2610.33902`):
- Section 2: `pdhgOp`, `pdhgMetricNormSq`, `pdhg_idv_characterization`.
- :
  `espImageCone`, `espIdvDual`, `espIdvDual_eq_sub_of_isMinOn`,
  `norm_residual_sub_espIdvDual_sq_le`, `fista_residual_norm_sq_le`,
  `tendsto_espFistaResidual`.
- :
  `espIdvDual_ne_zero_of_strictlySeparable`, `espIdvDual_separates`.
- :
  `residual_approx_sep_bound`.
- `esp.tex:619-628` (Verifying separation): `isStrictSeparator_candidateMargin_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_33902

/-- Projection onto a closed convex cone is at least as close to `z` as any point in the cone. -/
theorem norm_sub_properCone_proj_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) (z : E) {y : E} (hy : y ∈ K) :
    ‖z - K.proj z‖ ≤ ‖z - y‖ := by
  have hinner : inner ℝ (z - K.proj z) (y - K.proj z) ≤ 0 := K.inner_sub_proj_le_zero hy
  have hdecomp : z - y = (z - K.proj z) - (y - K.proj z) := by abel
  have hsq : ‖z - K.proj z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
    conv_rhs => rw [hdecomp, norm_sub_sq_real]
    nlinarith [sq_nonneg ‖y - K.proj z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### PDHG operator, induced metric, and dual infimal displacement vector -/

section PDHGAndIDV

/-- The PDHG operator `T(x, y)` applied to the dual SOCP  with
`τ = 1` and step parameter `σ > 0`. -/
def pdhgOp {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (p : DualVar d j l × PrimalVar d) : DualVar d j l × PrimalVar d :=
  let K := prodSOCCone d j l
  let op := espOp A c B d₀
  let xNext := K.proj (p.1 - σ • op.adjoint p.2)
  (xNext, p.2 - espRhs d + op ((2 : ℝ) • xNext - p.1))

/-- The PDHG metric squared norm `‖(u, w)‖_M^2 = σ⁻¹ ‖u‖^2 + ‖w‖^2 - 2 ⟪A u, w⟫` for `τ = 1`. -/
def pdhgMetricNormSq {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (p : DualVar d j l × PrimalVar d) : ℝ :=
  σ⁻¹ * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2 * inner ℝ (espOp A c B d₀ p.1) p.2

/-- Symmetric bilinear form `⟪(u₁, w₁), (u₂, w₂)⟫_M` inducing `pdhgMetricNormSq`. -/
def pdhgMetricInner {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (p q : DualVar d j l × PrimalVar d) : ℝ :=
  σ⁻¹ * inner ℝ p.1 q.1 + inner ℝ p.2 q.2 -
    inner ℝ (espOp A c B d₀ p.1) q.2 - inner ℝ (espOp A c B d₀ q.1) p.2

@[simp, grind =]
theorem pdhgMetricNormSq_zero_left {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (w : PrimalVar d) :
    pdhgMetricNormSq A c B d₀ σ (0, w) = ‖w‖ ^ 2 := by
  simp [pdhgMetricNormSq]

/-- Under `0 < σ` and `σ * ‖A‖ ^ 2 < 1`, the PDHG metric quadratic form is positive definite. -/
theorem pdhgMetricNormSq_nonneg {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (hσA : σ * ‖espOp A c B d₀‖ ^ 2 < 1)
    (p : DualVar d j l × PrimalVar d) :
    0 ≤ pdhgMetricNormSq A c B d₀ σ p := by
  let op := espOp A c B d₀
  have hcs : inner ℝ (op p.1) p.2 ≤ ‖op‖ * ‖p.1‖ * ‖p.2‖ := by
    calc inner ℝ (op p.1) p.2
        ≤ ‖op p.1‖ * ‖p.2‖ := real_inner_le_norm _ _
      _ ≤ (‖op‖ * ‖p.1‖) * ‖p.2‖ := by gcongr; exact op.le_opNorm p.1
  have hid : σ⁻¹ * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2 * (‖op‖ * ‖p.1‖ * ‖p.2‖) =
      σ⁻¹ * (‖p.1‖ - σ * ‖op‖ * ‖p.2‖) ^ 2 + (1 - σ * ‖op‖ ^ 2) * ‖p.2‖ ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ σ⁻¹ * (‖p.1‖ - σ * ‖op‖ * ‖p.2‖) ^ 2 := by positivity
  have h2 : 0 ≤ (1 - σ * ‖op‖ ^ 2) * ‖p.2‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hσA.le) (sq_nonneg _)
  unfold pdhgMetricNormSq
  dsimp only [op] at hcs hid h1 h2
  linarith

/-- Positive definiteness: `pdhgMetricNormSq A c B d₀ σ p = 0 ↔ p = 0` when `0 < σ` and
`σ * ‖A‖ ^ 2 < 1`. -/
theorem pdhgMetricNormSq_eq_zero_iff {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (hσA : σ * ‖espOp A c B d₀‖ ^ 2 < 1)
    (p : DualVar d j l × PrimalVar d) :
    pdhgMetricNormSq A c B d₀ σ p = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, pdhgMetricNormSq]⟩
  let op := espOp A c B d₀
  have hcs : inner ℝ (op p.1) p.2 ≤ ‖op‖ * ‖p.1‖ * ‖p.2‖ := by
    calc inner ℝ (op p.1) p.2
        ≤ ‖op p.1‖ * ‖p.2‖ := real_inner_le_norm _ _
      _ ≤ (‖op‖ * ‖p.1‖) * ‖p.2‖ := by gcongr; exact op.le_opNorm p.1
  have hid : σ⁻¹ * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2 * (‖op‖ * ‖p.1‖ * ‖p.2‖) =
      σ⁻¹ * (‖p.1‖ - σ * ‖op‖ * ‖p.2‖) ^ 2 + (1 - σ * ‖op‖ ^ 2) * ‖p.2‖ ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ σ⁻¹ * (‖p.1‖ - σ * ‖op‖ * ‖p.2‖) ^ 2 := by positivity
  have h2 : 0 ≤ (1 - σ * ‖op‖ ^ 2) * ‖p.2‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hσA.le) (sq_nonneg _)
  have hsum0 : σ⁻¹ * (‖p.1‖ - σ * ‖op‖ * ‖p.2‖) ^ 2 + (1 - σ * ‖op‖ ^ 2) * ‖p.2‖ ^ 2 = 0 := by
    unfold pdhgMetricNormSq at h0
    dsimp only [op] at hcs hid h1 h2
    linarith
  have hp2_sq : (1 - σ * ‖op‖ ^ 2) * ‖p.2‖ ^ 2 = 0 := by linarith
  have hp2 : p.2 = 0 := by
    have hpos : 0 < 1 - σ * ‖op‖ ^ 2 := sub_pos.mpr hσA
    have hnorm2 : ‖p.2‖ ^ 2 = 0 := (mul_eq_zero.mp hp2_sq).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm2)
  have hp1 : p.1 = 0 := by
    have hnorm1 : ‖p.1‖ ^ 2 = 0 := by
      unfold pdhgMetricNormSq at h0
      simp only [hp2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, inner_zero_right, mul_zero, sub_zero, mul_eq_zero, inv_eq_zero, hσ.ne',
        false_or] at h0
      exact h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm1)
  exact Prod.ext hp1 hp2

private lemma pdhgMetricInner_cauchy_schwarz {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (hσA : σ * ‖espOp A c B d₀‖ ^ 2 < 1)
    (p q : DualVar d j l × PrimalVar d) :
    pdhgMetricInner A c B d₀ σ p q ^ 2 ≤
      pdhgMetricNormSq A c B d₀ σ p * pdhgMetricNormSq A c B d₀ σ q := by
  by_cases hp : p = 0
  · simp [hp, pdhgMetricInner, pdhgMetricNormSq]
  · have hpos : 0 < pdhgMetricNormSq A c B d₀ σ p :=
      lt_of_le_of_ne (pdhgMetricNormSq_nonneg A c B d₀ hσ hσA p)
        (Ne.symm ((pdhgMetricNormSq_eq_zero_iff A c B d₀ hσ hσA p).not.mpr hp))
    let a := pdhgMetricNormSq A c B d₀ σ p
    let b := pdhgMetricInner A c B d₀ σ p q
    let c₀ := pdhgMetricNormSq A c B d₀ σ q
    let t : ℝ := -b / a
    have hquad : 0 ≤ pdhgMetricNormSq A c B d₀ σ (t • p + q) :=
      pdhgMetricNormSq_nonneg A c B d₀ hσ hσA (t • p + q)
    have hexp : pdhgMetricNormSq A c B d₀ σ (t • p + q) = a * t ^ 2 + 2 * b * t + c₀ := by
      change σ⁻¹ * ‖t • p.1 + q.1‖ ^ 2 + ‖t • p.2 + q.2‖ ^ 2 -
          2 * inner ℝ (espOp A c B d₀ (t • p.1 + q.1)) (t • p.2 + q.2) =
        a * t ^ 2 + 2 * b * t + c₀
      rw [norm_add_sq_real (t • p.1) q.1, norm_add_sq_real (t • p.2) q.2,
        norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_left,
        map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [Real.norm_eq_abs, conj_trivial, mul_pow, sq_abs]
      dsimp only [a, b, c₀, pdhgMetricNormSq, pdhgMetricInner]
      ring
    rw [hexp] at hquad
    have hval : a * t ^ 2 + 2 * b * t + c₀ = (a * c₀ - b ^ 2) / a := by
      dsimp only [t]
      field_simp [hpos.ne']
      rw [div_add' _ _ _ hpos.ne']
      ring
    rw [hval, le_div_iff₀ hpos, zero_mul] at hquad
    linarith

/-- Closed convex image cone `A(C) ⊆ PrimalVar d` of `prodSOCCone d j l` under `espOp A c B d₀`. -/
def espImageCone {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    ProperCone ℝ (PrimalVar d) where
  carrier := espOp A c B d₀ '' (prodSOCCone d j l : Set (DualVar d j l))
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (prodSOCCone d j l).add_mem hx hy, map_add _ x y⟩
  zero_mem' := ⟨0, (prodSOCCone d j l).zero_mem, map_zero _⟩
  smul_mem' r _ := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨r.1 • x, (prodSOCCone d j l).smul_mem hx r.2, map_smul _ r.1 x⟩
  isClosed' := by
    refine isSeqClosed_iff_isClosed.mp fun y z hy hlim ↦ ?_
    choose x hx hxy using hy
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto y hlim).subset_closedBall (0 : PrimalVar d)
    have hy_norm : ∀ n : ℕ, ‖y n‖ ≤ R := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self n)
    have hR0 : 0 ≤ R := (norm_nonneg (y 0)).trans (hy_norm 0)
    have hx_bound : ∀ n : ℕ, x n ∈ Metric.closedBall (0 : DualVar d j l) (Real.sqrt 2 * R) := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x n‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
        calc ‖x n‖ ^ 2
            ≤ 2 * ‖espOp A c B d₀ (x n)‖ ^ 2 := norm_sq_le_two_mul_norm_espOp_sq A c B d₀ (hx n)
          _ = 2 * ‖y n‖ ^ 2 := by rw [hxy n]
          _ ≤ 2 * R ^ 2 := by
              gcongr
              exact hy_norm n
          _ = (Real.sqrt 2 * R) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
      calc ‖x n‖
          = Real.sqrt (‖x n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((Real.sqrt 2 * R) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * R := Real.sqrt_sq (by positivity)
    obtain ⟨x₀, -, φ, hφ_mono, hxφ⟩ :=
      (isCompact_closedBall (0 : DualVar d j l) (Real.sqrt 2 * R)).tendsto_subseq hx_bound
    refine ⟨x₀, (prodSOCCone d j l).isClosed.mem_of_tendsto hxφ
      (Eventually.of_forall fun n ↦ hx (φ n)), ?_⟩
    have hcont : Tendsto (fun n ↦ espOp A c B d₀ (x (φ n))) atTop (nhds (espOp A c B d₀ x₀)) :=
      (espOp A c B d₀).continuous.continuousAt.tendsto.comp hxφ
    have hsub_lim : Tendsto (fun n ↦ espOp A c B d₀ (x (φ n))) atTop (nhds z) := by
      have h1 : (fun n ↦ espOp A c B d₀ (x (φ n))) = y ∘ φ := funext fun n ↦ hxy (φ n)
      rw [h1]
      exact hlim.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hcont hsub_lim

/-- Dual component `v_D = proj_{(A(C))^\circ}(b) = proj_{b - A(C)}(0)` of the PDHG infimal
displacement vector. -/
def espIdvDual {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) : PrimalVar d :=
  (espImageCone A c B d₀).polar.proj (espRhs d)

/-- Defining formula for `espIdvDual`. -/
theorem espIdvDual_def {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    espIdvDual A c B d₀ = (espImageCone A c B d₀).polar.proj (espRhs d) := by
  rw [espIdvDual]

/-- `espIdvDual` belongs to the polar cone `(A(C))^\circ`. -/
theorem espIdvDual_mem_polar {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    espIdvDual A c B d₀ ∈ (espImageCone A c B d₀).polar :=
  ProperCone.proj_mem _ _

/-- `espIdvDual A c B d₀ = espRhs d - (espImageCone A c B d₀).proj (espRhs d)`. -/
theorem espIdvDual_eq_sub_proj {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    espIdvDual A c B d₀ = espRhs d - (espImageCone A c B d₀).proj (espRhs d) := by
  have h := ProperCone.add_polar_proj_eq_self (espImageCone A c B d₀) (espRhs d)
  exact eq_sub_of_add_eq' h

/-- First-order projection inequality : for every `x ∈ prodSOCCone d j l`,
`inner ℝ (espIdvDual A c B d₀) (espIdvDual A c B d₀ - (espRhs d - espOp A c B d₀ x)) ≤ 0`. -/
theorem inner_espIdvDual_sub_le_zero {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) :
    inner ℝ (espIdvDual A c B d₀)
      (espIdvDual A c B d₀ - (espRhs d - espOp A c B d₀ x)) ≤ 0 := by
  let K := espImageCone A c B d₀
  let p := K.proj (espRhs d)
  have hsub : espIdvDual A c B d₀ - (espRhs d - espOp A c B d₀ x) =
      espOp A c B d₀ x - p := by
    rw [espIdvDual_eq_sub_proj]
    abel
  have horth : inner ℝ p (espIdvDual A c B d₀) = 0 :=
    ProperCone.inner_proj_polar_proj K (espRhs d)
  have hx_img : espOp A c B d₀ x ∈ espImageCone A c B d₀ := Set.mem_image_of_mem _ hx
  have hpol : inner ℝ (espOp A c B d₀ x) (espIdvDual A c B d₀) ≤ 0 :=
    ProperCone.mem_polar_iff.mp (espIdvDual_mem_polar A c B d₀) _ hx_img
  rw [hsub, inner_sub_right, real_inner_comm p (espIdvDual A c B d₀),
    real_inner_comm ((espOp A c B d₀) x) (espIdvDual A c B d₀), horth]
  linarith

/-- Norm-squared identity `‖espIdvDual A c B d₀‖ ^ 2 = (espIdvDual A c B d₀).fst +
(espIdvDual A c B d₀).snd.fst`. -/
theorem norm_espIdvDual_sq_eq {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    ‖espIdvDual A c B d₀‖ ^ 2 =
      (espIdvDual A c B d₀).fst + (espIdvDual A c B d₀).snd.fst := by
  have horth : inner ℝ ((espImageCone A c B d₀).proj (espRhs d)) (espIdvDual A c B d₀) = 0 :=
    ProperCone.inner_proj_polar_proj _ _
  have hsum : (espImageCone A c B d₀).proj (espRhs d) + espIdvDual A c B d₀ = espRhs d :=
    ProperCone.add_polar_proj_eq_self _ _
  have hnorm_inner : ‖espIdvDual A c B d₀‖ ^ 2 = inner ℝ (espRhs d) (espIdvDual A c B d₀) := by
    rw [← real_inner_self_eq_norm_sq, ← hsum, inner_add_left, horth, zero_add]
  rw [hnorm_inner, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp [espRhs_fst, espRhs_snd_fst, espRhs_snd_snd]

/-- Existence of a dual conic minimizer `xStar ∈ prodSOCCone d j l` realizing
`espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xStar`. -/
theorem exists_minimizer_espIdvDual {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    ∃ xStar ∈ prodSOCCone d j l,
      espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xStar ∧
        ∀ x ∈ prodSOCCone d j l,
          Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) xStar ≤
            Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) x := by
  obtain ⟨xStar, hxStar, hproj⟩ := ProperCone.proj_mem (espImageCone A c B d₀) (espRhs d)
  refine ⟨xStar, hxStar, ?_, fun x hx ↦ ?_⟩
  · rw [espIdvDual_eq_sub_proj, ← hproj]
  · simp only [Optimization.leastSquaresObj_apply]
    have hx_img : espOp A c B d₀ x ∈ espImageCone A c B d₀ := Set.mem_image_of_mem _ hx
    have hmin : ‖espRhs d - (espImageCone A c B d₀).proj (espRhs d)‖ ≤
        ‖espRhs d - espOp A c B d₀ x‖ :=
      norm_sub_properCone_proj_le (espImageCone A c B d₀) (espRhs d) hx_img
    rw [← hproj, norm_sub_rev (espRhs d), norm_sub_rev (espRhs d)] at hmin
    have hsq : ‖espOp A c B d₀ xStar - espRhs d‖ ^ 2 ≤ ‖espOp A c B d₀ x - espRhs d‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmin 2
    linarith

/-- First part of Theorem 1: for EVERY minimizer `xBar ∈ prodSOCCone`
of , `espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xBar`. -/
theorem espIdvDual_eq_sub_of_isMinOn {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {xBar : DualVar d j l} (hxBar : xBar ∈ prodSOCCone d j l)
    (hmin : ∀ x ∈ prodSOCCone d j l,
      Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) xBar ≤
        Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) x) :
    espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xBar := by
  have heq : espOp A c B d₀ xBar = (espImageCone A c B d₀).proj (espRhs d) := by
    rw [ProperCone.eq_proj_iff_inner_le_zero]
    refine ⟨⟨xBar, hxBar, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    let op := espOp A c B d₀
    let b := espRhs d
    let diff := op x - op xBar
    have hvar : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ 2 * inner ℝ (op xBar - b) diff + t * ‖diff‖ ^ 2 := by
      intro t ht0 ht1
      have hcomb : (1 - t) • xBar + t • x ∈ prodSOCCone d j l :=
        (prodSOCCone d j l).convex hxBar hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hls := hmin ((1 - t) • xBar + t • x) hcomb
      simp only [Optimization.leastSquaresObj_apply] at hls
      have hlin : op ((1 - t) • xBar + t • x) - b = (op xBar - b) + t • diff := by
        rw [map_add, map_smul, map_smul]
        dsimp only [diff]
        module
      rw [hlin, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
        mul_pow] at hls
      have hmul : 0 ≤ t * (2 * inner ℝ (op xBar - b) diff + t * ‖diff‖ ^ 2) := by
        linarith
      exact (mul_nonneg_iff_of_pos_left ht0).mp hmul
    have hnonneg : 0 ≤ inner ℝ (op xBar - b) diff := by
      by_contra! hlt
      let δ := -inner ℝ (op xBar - b) diff
      have hδ : 0 < δ := neg_pos.mpr hlt
      let t := min (1 : ℝ) (δ / (‖diff‖ ^ 2 + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
      have ht1 : t ≤ 1 := min_le_left _ _
      have hv := hvar t ht0 ht1
      have ht2 : t * (‖diff‖ ^ 2 + 1) ≤ δ :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hsq_nn : 0 ≤ t * 1 := mul_nonneg ht0.le zero_le_one
      dsimp only [δ] at ht2
      linarith
    have hneg_eq : inner ℝ (b - op xBar) diff = -inner ℝ (op xBar - b) diff := by
      rw [← neg_sub (op xBar) b, inner_neg_left]
    dsimp only [b, op, diff] at hneg_eq hnonneg
    linarith
  rw [espIdvDual_eq_sub_proj, heq]

/-- Full PDHG infimal displacement vector characterization (`esp.tex:165-176`, `esp.tex:306-319`):
`(0, espIdvDual A c B d₀)` lies in `Set.range (fun p ↦ p - pdhgOp A c B d₀ σ p)` and uniquely
minimizes `pdhgMetricNormSq A c B d₀ σ` over its closure. -/
theorem pdhg_idv_characterization {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) (hσA : σ * ‖espOp A c B d₀‖ ^ 2 < 1) :
    (0, espIdvDual A c B d₀) ∈ Set.range (fun p ↦ p - pdhgOp A c B d₀ σ p) ∧
      ∀ p ∈ closure (Set.range (fun p ↦ p - pdhgOp A c B d₀ σ p)),
        pdhgMetricNormSq A c B d₀ σ (0, espIdvDual A c B d₀) ≤ pdhgMetricNormSq A c B d₀ σ p := by
  obtain ⟨xStar, hxStar, hvd, -⟩ := exists_minimizer_espIdvDual A c B d₀
  refine ⟨⟨(xStar, 0), ?_⟩, ?_⟩
  · ext
    · simp [pdhgOp, ProperCone.proj_of_mem hxStar]
    · simp only [Prod.snd_sub, pdhgOp, map_zero, smul_zero, sub_zero,
        ProperCone.proj_of_mem hxStar, two_smul, add_sub_cancel_right, zero_sub, hvd]
      abel
  · have hmem_range : ∀ q ∈ Set.range (fun p ↦ p - pdhgOp A c B d₀ σ p),
        pdhgMetricNormSq A c B d₀ σ (0, espIdvDual A c B d₀) ≤ pdhgMetricNormSq A c B d₀ σ q := by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      dsimp only
      let K := prodSOCCone d j l
      let op := espOp A c B d₀
      let xNext := K.proj (x - σ • op.adjoint y)
      have hdisp : (x, y) - pdhgOp A c B d₀ σ (x, y) =
          (x - xNext, espRhs d - op ((2 : ℝ) • xNext - x)) := by
        ext
        · rfl
        · change y - (y - espRhs d + op ((2 : ℝ) • xNext - x)) = espRhs d - op ((2 : ℝ) • xNext - x)
          abel
      rw [hdisp]
      have hinner : pdhgMetricInner A c B d₀ σ
          (x - xNext, espRhs d - op ((2 : ℝ) • xNext - x)) (0, espIdvDual A c B d₀) =
          inner ℝ (espRhs d - op xNext) (espIdvDual A c B d₀) := by
        simp only [pdhgMetricInner, inner_zero_right, mul_zero, zero_add, map_zero, inner_zero_left,
          sub_zero]
        have hlin : (espRhs d - op ((2 : ℝ) • xNext - x)) - op (x - xNext) =
            espRhs d - op xNext := by
          rw [map_sub, map_sub, map_smul, two_smul ℝ (op xNext)]
          abel
        change inner ℝ (espRhs d - op ((2 : ℝ) • xNext - x)) (espIdvDual A c B d₀) -
            inner ℝ (op (x - xNext)) (espIdvDual A c B d₀) =
          inner ℝ (espRhs d - op xNext) (espIdvDual A c B d₀)
        rw [← inner_sub_left, hlin]
      have hvi : ‖espIdvDual A c B d₀‖ ^ 2 ≤
          inner ℝ (espRhs d - op xNext) (espIdvDual A c B d₀) := by
        have h1 := inner_espIdvDual_sub_le_zero A c B d₀
          (ProperCone.proj_mem K (x - σ • op.adjoint y))
        change inner ℝ (espIdvDual A c B d₀) (espIdvDual A c B d₀ - (espRhs d - op xNext)) ≤ 0 at h1
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h1
        linarith
      have hcs := pdhgMetricInner_cauchy_schwarz A c B d₀ hσ hσA
        (x - xNext, espRhs d - op ((2 : ℝ) • xNext - x)) (0, espIdvDual A c B d₀)
      rw [hinner, pdhgMetricNormSq_zero_left] at hcs
      have hsq_le : (‖espIdvDual A c B d₀‖ ^ 2) ^ 2 ≤
          pdhgMetricNormSq A c B d₀ σ (x - xNext, espRhs d - op ((2 : ℝ) • xNext - x)) *
            ‖espIdvDual A c B d₀‖ ^ 2 := by
        calc (‖espIdvDual A c B d₀‖ ^ 2) ^ 2
            ≤ (inner ℝ (espRhs d - op xNext) (espIdvDual A c B d₀)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hvi 2
          _ ≤ _ := hcs
      by_cases hvd0 : espIdvDual A c B d₀ = 0
      · simp [hvd0, pdhgMetricNormSq_nonneg A c B d₀ hσ hσA]
      · have hpos : 0 < ‖espIdvDual A c B d₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvd0)
        rw [pdhgMetricNormSq_zero_left]
        rw [sq] at hsq_le
        exact le_of_mul_le_mul_right hsq_le hpos
    have hcont : Continuous (pdhgMetricNormSq A c B d₀ σ) := by
      unfold pdhgMetricNormSq
      fun_prop
    intro p hp
    exact (isClosed_le continuous_const hcont).closure_subset_iff.mpr hmem_range hp

end PDHGAndIDV

/-! ### FISTA formulation and residual convergence -/

section FISTAConvergence

/-- Extended-real indicator function `ι_C : DualVar d j l → EReal` of `prodSOCCone d j l`. -/
def coneIndicator (d j l : ℕ) (x : DualVar d j l) : EReal := by
  classical exact if x ∈ prodSOCCone d j l then 0 else ⊤

theorem coneIndicator_of_mem {d j l : ℕ} {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) :
    coneIndicator d j l x = 0 := by
  classical
  simp [coneIndicator, hx]

theorem coneIndicator_ne_top_iff {d j l : ℕ} {x : DualVar d j l} :
    coneIndicator d j l x ≠ ⊤ ↔ x ∈ prodSOCCone d j l := by
  classical
  simp [coneIndicator]

theorem isProper_coneIndicator (d j l : ℕ) : TauCeti.IsProper (coneIndicator d j l) := by
  classical
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩
  · by_cases hx : x ∈ prodSOCCone d j l <;> simp [coneIndicator, hx]
  · simp [coneIndicator_of_mem (prodSOCCone d j l).zero_mem]

theorem lowerSemicontinuous_coneIndicator (d j l : ℕ) :
    LowerSemicontinuous (coneIndicator d j l) := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  by_cases ha : a < 0
  · have hemp : coneIndicator d j l ⁻¹' Set.Iic a = ∅ := by
      ext x
      by_cases hx : x ∈ prodSOCCone d j l
      · simp [coneIndicator, hx, ha.not_ge]
      · simp [coneIndicator, hx, ha.ne_top]
    rw [hemp]
    exact isClosed_empty
  · push Not at ha
    by_cases htop : a = ⊤
    · subst htop
      simp
    · have hsub : coneIndicator d j l ⁻¹' Set.Iic a =
          (prodSOCCone d j l : Set (DualVar d j l)) := by
        ext x
        by_cases hx : x ∈ prodSOCCone d j l
        · simp [coneIndicator, hx, ha]
        · simp [coneIndicator, hx, htop]
      rw [hsub]
      exact (prodSOCCone d j l).isClosed

theorem convex_epigraph_coneIndicator (d j l : ℕ) :
    Convex ℝ {p : DualVar d j l × ℝ | coneIndicator d j l p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp_mem : p.1 ∈ prodSOCCone d j l := by
    by_contra hnot
    classical
    simp [coneIndicator, hnot] at hp
  have hq_mem : q.1 ∈ prodSOCCone d j l := by
    by_contra hnot
    classical
    simp [coneIndicator, hnot] at hq
  have hp2 : 0 ≤ p.2 := by simpa [coneIndicator_of_mem hp_mem] using hp
  have hq2 : 0 ≤ q.2 := by simpa [coneIndicator_of_mem hq_mem] using hq
  have hcomb : (a • p + b • q).1 ∈ prodSOCCone d j l :=
    (prodSOCCone d j l).convex hp_mem hq_mem ha hb hab
  rw [coneIndicator_of_mem hcomb, EReal.coe_nonneg]
  change 0 ≤ a * p.2 + b * q.2
  nlinarith

/-- Proximal operator of `coneIndicator d j l` coincides with Euclidean projection onto
`prodSOCCone d j l` (`\cite[Example 6.37]{Beck2017}`). -/
theorem proximalMap_coneIndicator_eq (d j l : ℕ) {γ : ℝ≥0} (hγ : 0 < γ) (x : DualVar d j l) :
    TauCeti.proximalMap (coneIndicator d j l) γ x = (prodSOCCone d j l).proj x := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hmem : (prodSOCCone d j l).proj x ∈
      TauCeti.moreauYosidaResolvent (coneIndicator d j l) γ x := by
    classical
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
    intro z _
    rw [Set.mem_ofPred_eq]
    dsimp only
    by_cases hz : z ∈ prodSOCCone d j l
    · rw [coneIndicator_of_mem ((prodSOCCone d j l).proj_mem x),
        coneIndicator_of_mem hz, zero_add, zero_add,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, EReal.coe_le_coe_iff,
        dist_eq_norm, dist_eq_norm]
      have hnorm : ‖x - (prodSOCCone d j l).proj x‖ ≤ ‖x - z‖ :=
        norm_sub_properCone_proj_le (prodSOCCone d j l) x hz
      have hsq : ‖x - (prodSOCCone d j l).proj x‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      exact div_le_div_of_nonneg_right hsq (by positivity)
    · rw [coneIndicator_of_mem ((prodSOCCone d j l).proj_mem x)]
      have htop : coneIndicator d j l z = ⊤ := by
        classical
        simp [coneIndicator, hz]
      simp [htop]
  exact TauCeti.subsingleton_moreauYosidaResolvent (isProper_coneIndicator d j l)
    (convex_epigraph_coneIndicator d j l) hγ _
    (TauCeti.proximalMap_mem_of_nonempty ⟨_, hmem⟩) hmem

/-- FISTA primal iterate sequence `x_k` applied to  starting at `x₀`,
with Lipschitz step size `γ = 1 / ‖A‖ ^ 2`. -/
@[expose] def espFistaX {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (x₀ : DualVar d j l) (k : ℕ) : DualVar d j l :=
  let op := espOp A c B d₀
  let grad : DualVar d j l → DualVar d j l := fun x ↦ op.adjoint (op x - espRhs d)
  let γ : ℝ≥0 := ⟨1 / ‖op‖ ^ 2, by positivity⟩
  TauCeti.fistaX grad (coneIndicator d j l) γ TauCeti.nesterovWeight x₀ k

/-- FISTA residual sequence `v_k = b - A x_k`. -/
@[expose] def espFistaResidual {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (x₀ : DualVar d j l) (k : ℕ) : PrimalVar d :=
  espRhs d - espOp A c B d₀ (espFistaX A c B d₀ x₀ k)

theorem espFistaX_zero {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (x₀ : DualVar d j l) :
    espFistaX A c B d₀ x₀ 0 = x₀ := rfl

/-- Every FISTA iterate `espFistaX ... k` belongs to `prodSOCCone d j l` whenever `0 < j + l` and
`x₀ ∈ prodSOCCone d j l`. -/
theorem espFistaX_mem {d j l : ℕ} (hjl : 0 < j + l)
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {x₀ : DualVar d j l} (hx₀ : x₀ ∈ prodSOCCone d j l) (k : ℕ) :
    espFistaX A c B d₀ x₀ k ∈ prodSOCCone d j l := by
  cases k with
  | zero => exact hx₀
  | succ m =>
    have hop_pos : 0 < ‖espOp A c B d₀‖ := zero_lt_one.trans_le (one_le_norm_espOp hjl)
    let op := espOp A c B d₀
    let grad : DualVar d j l → DualVar d j l := fun x ↦ op.adjoint (op x - espRhs d)
    let γ : ℝ≥0 := ⟨1 / ‖op‖ ^ 2, by positivity⟩
    have hγ : 0 < γ := by
      change (0 : ℝ) < 1 / ‖op‖ ^ 2
      positivity
    change TauCeti.proximalMap (coneIndicator d j l) γ _ ∈ prodSOCCone d j l
    rw [proximalMap_coneIndicator_eq d j l hγ]
    exact (prodSOCCone d j l).proj_mem _

/-- Key residual-to-objective inequality (`esp.tex:333-337`): for every `x ∈ prodSOCCone d j l` and
any minimizer `xBar` realizing `espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xBar`,
`‖(espRhs d - espOp A c B d₀ x) - espIdvDual A c B d₀‖ ^ 2 ≤ 2 * (f x - f xBar)`. -/
theorem norm_residual_sub_espIdvDual_sq_le {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {x xBar : DualVar d j l} (hx : x ∈ prodSOCCone d j l)
    (hxBar : espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xBar) :
    ‖(espRhs d - espOp A c B d₀ x) - espIdvDual A c B d₀‖ ^ 2 ≤
      2 * (Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) x -
        Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) xBar) := by
  let op := espOp A c B d₀
  let b := espRhs d
  let v := b - op x
  let vD := espIdvDual A c B d₀
  have hv_diff : v - vD = -(op x - op xBar) := by
    simp only [v, vD, hxBar, b, op]
    abel
  have hident : ‖op x - b‖ ^ 2 - ‖op xBar - b‖ ^ 2 =
      ‖v - vD‖ ^ 2 - 2 * inner ℝ vD (vD - v) := by
    have h1 : op x - b = (op x - op xBar) + (op xBar - b) := by abel
    have h2 : op xBar - b = -vD := by simp [vD, hxBar, b, op]
    rw [h1, norm_add_sq_real, h2, norm_neg, inner_neg_right, hv_diff, norm_neg]
    have h3 : vD - v = op x - op xBar := by rw [← neg_sub v vD, hv_diff, neg_neg]
    rw [h3, real_inner_comm (op x - op xBar) vD]
    ring
  have hproj : inner ℝ vD (vD - v) ≤ 0 := inner_espIdvDual_sub_le_zero A c B d₀ hx
  simp only [Optimization.leastSquaresObj_apply]
  change ‖v - vD‖ ^ 2 ≤ 2 * ((1 / 2 : ℝ) * ‖op x - b‖ ^ 2 - (1 / 2 : ℝ) * ‖op xBar - b‖ ^ 2)
  linarith

/-- Quantitative `O(1 / k^2)` residual convergence rate for FISTA (`esp.tex:338`, `esp.tex:599`). -/
theorem fista_residual_norm_sq_le {d j l : ℕ} (hjl : 0 < j + l)
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {x₀ xBar : DualVar d j l} (hx₀ : x₀ ∈ prodSOCCone d j l) (hxBar : xBar ∈ prodSOCCone d j l)
    (hmin : ∀ x ∈ prodSOCCone d j l,
      Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) xBar ≤
        Optimization.leastSquaresObj (espOp A c B d₀) (espRhs d) x)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖espFistaResidual A c B d₀ x₀ k - espIdvDual A c B d₀‖ ^ 2 ≤
      4 * ‖espOp A c B d₀‖ ^ 2 * ‖x₀ - xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  let op := espOp A c B d₀
  let f := Optimization.leastSquaresObj op (espRhs d)
  let grad : DualVar d j l → DualVar d j l := fun x ↦ op.adjoint (op x - espRhs d)
  let L : ℝ := ‖op‖ ^ 2
  let γ : ℝ≥0 := ⟨1 / L, by positivity⟩
  have hop_pos : 0 < ‖op‖ := zero_lt_one.trans_le (one_le_norm_espOp hjl)
  have hL_pos : 0 < L := sq_pos_of_pos hop_pos
  have hγ : 0 < γ := by
    change (0 : ℝ) < 1 / L
    positivity
  have hγL : (γ : ℝ) * L ≤ 1 := by
    change (1 / L) * L ≤ 1
    rw [one_div_mul_cancel hL_pos.ne']
  have hlip : TauCeti.HasLipschitzGrad L f grad :=
    Optimization.hasLipschitzGrad_leastSquaresObj op (espRhs d)
  have hconv : ConvexOn ℝ univ f := Optimization.convexOn_leastSquaresObj op (espRhs d)
  have hsmooth : ∀ w y : DualVar d j l,
      f w ≤ f y + inner ℝ (grad y) (w - y) + L / 2 * ‖w - y‖ ^ 2 :=
    fun w y ↦ hlip.apply_le_add_inner_add_div_norm_sq y w
  have hf_conv : ∀ y z : DualVar d j l, f y + inner ℝ (grad y) (z - y) ≤ f z :=
    fun y z ↦ hconv.add_inner_le_of_hasFDerivAt (hlip.hasFDerivAt y) z
  have htraj : TauCeti.IsAcceleratedProxGradSeq grad (coneIndicator d j l) γ
      (espFistaX A c B d₀ x₀)
      (TauCeti.fistaY grad (coneIndicator d j l) γ TauCeti.nesterovWeight x₀)
      TauCeti.nesterovWeight :=
    TauCeti.isAcceleratedProxGradSeq_fista grad (coneIndicator d j l) γ
      TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (isProper_coneIndicator d j l) (lowerSemicontinuous_coneIndicator d j l)
    (convex_epigraph_coneIndicator d j l) hγ hsmooth hf_conv hγL htraj
    (coneIndicator_ne_top_iff.mpr hxBar) hk
  have hxk_mem : espFistaX A c B d₀ x₀ k ∈ prodSOCCone d j l := espFistaX_mem hjl A c B d₀ hx₀ k
  simp only [TauCeti.compositeObj_def, coneIndicator_of_mem hxk_mem, coneIndicator_of_mem hxBar,
    EReal.toReal_zero, add_zero, espFistaX_zero] at hrate
  have hres := norm_residual_sub_espIdvDual_sq_le A c B d₀ hxk_mem
    (espIdvDual_eq_sub_of_isMinOn A c B d₀ hxBar hmin)
  have hgamma_eq : 2 * ‖x₀ - xBar‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) =
      2 * L * ‖x₀ - xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    change 2 * ‖x₀ - xBar‖ ^ 2 / ((1 / L) * ((k : ℝ) + 1) ^ 2) = _
    field_simp [hL_pos.ne']
  rw [hgamma_eq] at hrate
  have hmul : 2 * (f (espFistaX A c B d₀ x₀ k) - f xBar) ≤
      4 * L * ‖x₀ - xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hrate (by norm_num : (0 : ℝ) ≤ 2)
    have hid : 2 * (2 * L * ‖x₀ - xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2) =
        4 * L * ‖x₀ - xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by ring
    linarith
  exact hres.trans hmul

/-- Second part of Theorem 1: the FISTA residuals `espFistaResidual`
converge to `espIdvDual A c B d₀` as `k → ∞`. -/
theorem tendsto_espFistaResidual {d j l : ℕ} (hjl : 0 < j + l)
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {x₀ : DualVar d j l} (hx₀ : x₀ ∈ prodSOCCone d j l) :
    Tendsto (espFistaResidual A c B d₀ x₀) atTop (nhds (espIdvDual A c B d₀)) := by
  obtain ⟨xBar, hxBar, -, hmin⟩ := exists_minimizer_espIdvDual A c B d₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tendsto : Tendsto
      (fun k : ℕ ↦ ‖espFistaResidual A c B d₀ x₀ k - espIdvDual A c B d₀‖ ^ 2)
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun k : ℕ ↦
        4 * ‖espOp A c B d₀‖ ^ 2 * ‖x₀ - xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2) ?_ ?_
    · rw [eventually_atTop]
      refine ⟨1, fun k hk ↦ ?_⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact fista_residual_norm_sq_le hjl A c B d₀ hx₀ hxBar hmin hk
    · have hden : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.div_atTop hden
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

end FISTAConvergence

/-! ### Separation by the IDV, approximate residual bound, and verification equivalence -/

section SeparationCertificates

private lemma dualVar_inner_eq {d j l : ℕ} (x y : DualVar d j l) :
    inner ℝ x y =
      (∑ i : Fin j, ((x.fst i).fst * (y.fst i).fst + inner ℝ (x.fst i).snd (y.fst i).snd)) +
        (∑ i : Fin l, ((x.snd i).fst * (y.snd i).fst + inner ℝ (x.snd i).snd (y.snd i).snd)) := by
  rw [WithLp.prod_inner_apply]
  congr 1
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.prod_inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.prod_inner_apply]
    simp [RCLike.inner_apply, mul_comm]

/-- Under strict separability, `espIdvDual A c B d₀ ≠ 0`
(equivalently `0 < ‖espIdvDual A c B d₀‖`). -/
theorem espIdvDual_ne_zero_of_strictlySeparable {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (hsep : StrictlySeparable A c B d₀) :
    espIdvDual A c B d₀ ≠ 0 := by
  intro h0
  obtain ⟨xStar, hxStar, hvd, -⟩ := exists_minimizer_espIdvDual A c B d₀
  rw [h0] at hvd
  have hAx : espOp A c B d₀ xStar = espRhs d := (sub_eq_zero.mp hvd.symm).symm
  rw [strictlySeparable_iff] at hsep
  obtain ⟨w, s, t, hst, hC, hD⟩ := hsep
  let v : PrimalVar d := WithLp.toLp 2 (s, WithLp.toLp 2 (t, w))
  have hC' : ∀ i : Fin j, WithLp.toLp 2 (s + inner ℝ (c i) w, (A i).adjoint w) ∈
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).polar :=
    fun i ↦ (forall_inner_le_neg_iff_mem_polar_soc (hA i) (c i) w s).mp (hC i)
  have hD' : ∀ i : Fin l, WithLp.toLp 2 (t - inner ℝ (d₀ i) w, (B i).adjoint w) ∈
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).polar :=
    fun i ↦ (le_forall_inner_iff_mem_polar_soc (hB i) (d₀ i) w t).mp (hD i)
  rw [mem_prodSOCCone_iff] at hxStar
  have hpair : inner ℝ ((espOp A c B d₀).adjoint v) xStar ≤ 0 := by
    rw [espOp_adjoint_apply, dualVar_inner_eq]
    refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) (Finset.sum_nonpos fun i _ ↦ ?_)
    · have hi : xStar.fst i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) :=
        ProperCone.mem_secondOrderCone_iff.mpr (hxStar.1 i)
      have hmem := ProperCone.mem_polar_iff.mp (hC' i) (xStar.fst i) hi
      rw [WithLp.prod_inner_apply] at hmem
      simpa [v, RCLike.inner_apply, mul_comm, real_inner_comm] using hmem
    · have hi : xStar.snd i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) :=
        ProperCone.mem_secondOrderCone_iff.mpr (hxStar.2 i)
      have hmem := ProperCone.mem_polar_iff.mp (hD' i) (xStar.snd i) hi
      rw [WithLp.prod_inner_apply] at hmem
      simpa [v, RCLike.inner_apply, mul_comm, real_inner_comm] using hmem
  rw [ContinuousLinearMap.adjoint_inner_left, hAx, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply] at hpair
  simp only [v, WithLp.ofLp_fst, WithLp.ofLp_snd, espRhs_fst, espRhs_snd_fst, espRhs_snd_snd,
    RCLike.inner_apply, conj_trivial, inner_zero_right] at hpair
  linarith

/-- Lemma 1: if the two ellipsoid collections are strictly separable,
then `v_D = (s^*, t^*, w^*) = espIdvDual A c B d₀` satisfies `s^* + t^* = ‖v_D‖ ^ 2 > 0`,
`inner ℝ w^* z ≤ -s^*` on every `C i`, `t^* ≤ inner ℝ w^* z` on every `D i`, and every hyperplane
`{z | inner ℝ w^* z = h}` with `h ∈ Set.Ioo (-s^*) t^*` strictly separates the two collections. -/
theorem espIdvDual_separates {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (hsep : StrictlySeparable A c B d₀) :
    let vD := espIdvDual A c B d₀
    0 < ‖vD‖ ^ 2 ∧
      vD.fst + vD.snd.fst = ‖vD‖ ^ 2 ∧
      (∀ i, ∀ z ∈ ellipsoid (A i) (c i), inner ℝ vD.snd.snd z ≤ -vD.fst) ∧
      (∀ i, ∀ z ∈ ellipsoid (B i) (d₀ i), vD.snd.fst ≤ inner ℝ vD.snd.snd z) ∧
      ∀ h ∈ Set.Ioo (-vD.fst) vD.snd.fst, IsStrictSeparator A c B d₀ vD.snd.snd h := by
  dsimp only
  set vD := espIdvDual A c B d₀
  have hpos : 0 < ‖vD‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (espIdvDual_ne_zero_of_strictlySeparable hA hB hsep))
  have hsum : vD.fst + vD.snd.fst = ‖vD‖ ^ 2 := (norm_espIdvDual_sq_eq A c B d₀).symm
  have hC : ∀ i, ∀ z ∈ ellipsoid (A i) (c i), inner ℝ vD.snd.snd z ≤ -vD.fst := by
    intro i
    rw [forall_inner_le_neg_iff_mem_polar_soc (hA i), ProperCone.mem_polar_iff]
    intro u hu
    let x : DualVar d j l := WithLp.toLp 2 (WithLp.toLp 2 (Pi.single i u), 0)
    have hx : x ∈ prodSOCCone d j l := by
      rw [mem_prodSOCCone_iff]
      refine ⟨fun k ↦ ?_, fun _ ↦ by simp [x]⟩
      by_cases hk : k = i
      · subst hk; simpa [x] using hu
      · simp [x, hk]
    have hx_img : espOp A c B d₀ x ∈ espImageCone A c B d₀ := Set.mem_image_of_mem _ hx
    have hpol := ProperCone.mem_polar_iff.mp (espIdvDual_mem_polar A c B d₀) _ hx_img
    rw [← ContinuousLinearMap.adjoint_inner_right, espOp_adjoint_apply, dualVar_inner_eq] at hpol
    rw [WithLp.prod_inner_apply]
    simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_zero, Pi.zero_apply,
      WithLp.zero_fst, WithLp.zero_snd, zero_mul, inner_zero_left, add_zero,
      Finset.sum_const_zero] at hpol
    rw [Finset.sum_eq_single i] at hpol
    · simpa [Pi.single_eq_same, RCLike.inner_apply, mul_comm, real_inner_comm] using hpol
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hD : ∀ i, ∀ z ∈ ellipsoid (B i) (d₀ i), vD.snd.fst ≤ inner ℝ vD.snd.snd z := by
    intro i
    rw [le_forall_inner_iff_mem_polar_soc (hB i), ProperCone.mem_polar_iff]
    intro u hu
    let x : DualVar d j l := WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single i u))
    have hx : x ∈ prodSOCCone d j l := by
      rw [mem_prodSOCCone_iff]
      refine ⟨fun _ ↦ by simp [x], fun k ↦ ?_⟩
      by_cases hk : k = i
      · subst hk; simpa [x] using hu
      · simp [x, hk]
    have hx_img : espOp A c B d₀ x ∈ espImageCone A c B d₀ := Set.mem_image_of_mem _ hx
    have hpol := ProperCone.mem_polar_iff.mp (espIdvDual_mem_polar A c B d₀) _ hx_img
    rw [← ContinuousLinearMap.adjoint_inner_right, espOp_adjoint_apply, dualVar_inner_eq] at hpol
    rw [WithLp.prod_inner_apply]
    simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_zero, Pi.zero_apply,
      WithLp.zero_fst, WithLp.zero_snd, zero_mul, inner_zero_left, add_zero,
      Finset.sum_const_zero, zero_add] at hpol
    rw [Finset.sum_eq_single i] at hpol
    · simpa [Pi.single_eq_same, RCLike.inner_apply, mul_comm, real_inner_comm] using hpol
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨hpos, hsum, hC, hD, fun h hh ↦ ?_⟩
  rw [isStrictSeparator_iff]
  exact ⟨fun i z hz ↦ (hC i z hz).trans_lt hh.1, fun i z hz ↦ hh.2.trans_le (hD i z hz)⟩

/-- Theorem 2: under normalization  and strict
separability, any residual `v = (s, t, w)` satisfying `‖v - espIdvDual A c B d₀‖ < ‖vD‖ ^ 2 / √18`
defines a strict separating hyperplane `{z | inner ℝ w z = (-s + t) / 2}`. -/
theorem residual_approx_sep_bound {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀)
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (hsep : StrictlySeparable A c B d₀)
    {v : PrimalVar d}
    (hv : ‖v - espIdvDual A c B d₀‖ < ‖espIdvDual A c B d₀‖ ^ 2 / Real.sqrt 18) :
    IsStrictSeparator A c B d₀ v.snd.snd (candidateMargin v) := by
  set vD := espIdvDual A c B d₀
  obtain ⟨-, hsum, hC, hD, -⟩ := espIdvDual_separates hA hB hsep
  have h18_pos : 0 < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  have hcs18 : |vD.fst - v.fst| + |vD.snd.fst - v.snd.fst| + 4 * ‖v.snd.snd - vD.snd.snd‖ ≤
      Real.sqrt 18 * ‖v - vD‖ := by
    let a := |v.fst - vD.fst|
    let b := |v.snd.fst - vD.snd.fst|
    let e := ‖v.snd.snd - vD.snd.snd‖
    have hnorm_sq : ‖v - vD‖ ^ 2 = a ^ 2 + b ^ 2 + e ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs, a, b, e]
      ring
    have hlin_sq : (a + b + 4 * e) ^ 2 ≤ 18 * (a ^ 2 + b ^ 2 + e ^ 2) := by
      have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (4 * a - e) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (4 * b - e) ^ 2 := sq_nonneg _
      linarith
    have hsq_le : (a + b + 4 * e) ^ 2 ≤ (Real.sqrt 18 * ‖v - vD‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq]
      exact hlin_sq
    have hnn : 0 ≤ a + b + 4 * e := by
      dsimp only [a, b, e]
      positivity
    have hle := (sq_le_sq₀ hnn (by positivity)).mp hsq_le
    simpa only [a, b, e, abs_sub_comm v.fst, abs_sub_comm v.snd.fst] using hle
  have hstrict_cond : |vD.fst - v.fst| + |vD.snd.fst - v.snd.fst| + 4 * ‖v.snd.snd - vD.snd.snd‖ <
      vD.fst + vD.snd.fst := by
    rw [hsum]
    have hmul : Real.sqrt 18 * ‖v - vD‖ < ‖vD‖ ^ 2 :=
      mul_comm (Real.sqrt 18) ‖v - vD‖ ▸ (lt_div_iff₀ h18_pos).mp hv
    exact hcs18.trans_lt hmul
  rw [isStrictSeparator_iff]
  refine ⟨fun i z hz ↦ ?_, fun i z hz ↦ ?_⟩
  · have hz_norm : ‖z‖ ≤ 2 := norm_le_two_of_mem_ellipsoid_left hnorm hA i hz
    have hcs : inner ℝ (v.snd.snd - vD.snd.snd) z ≤ ‖v.snd.snd - vD.snd.snd‖ * ‖z‖ :=
      real_inner_le_norm _ _
    have hmul_z : ‖v.snd.snd - vD.snd.snd‖ * ‖z‖ ≤ 2 * ‖v.snd.snd - vD.snd.snd‖ := by
      nlinarith [norm_nonneg (v.snd.snd - vD.snd.snd)]
    have hdecomp : inner ℝ v.snd.snd z =
        inner ℝ (v.snd.snd - vD.snd.snd) z + inner ℝ vD.snd.snd z := by
      rw [inner_sub_left]
      ring
    have habs1 : -(vD.fst - v.fst) ≤ |vD.fst - v.fst| := neg_le_abs _
    have habs2 : vD.snd.fst - v.snd.fst ≤ |vD.snd.fst - v.snd.fst| := le_abs_self _
    have hCz : inner ℝ vD.snd.snd z ≤ -vD.fst := hC i z hz
    simp only [candidateMargin_apply]
    linarith
  · have hz_norm : ‖z‖ ≤ 2 := norm_le_two_of_mem_ellipsoid_right hnorm hB i hz
    have hcs : inner ℝ (vD.snd.snd - v.snd.snd) z ≤ ‖v.snd.snd - vD.snd.snd‖ * ‖z‖ := by
      rw [norm_sub_rev v.snd.snd vD.snd.snd]
      exact real_inner_le_norm _ _
    have hmul_z : ‖v.snd.snd - vD.snd.snd‖ * ‖z‖ ≤ 2 * ‖v.snd.snd - vD.snd.snd‖ := by
      nlinarith [norm_nonneg (v.snd.snd - vD.snd.snd)]
    have hdecomp : inner ℝ v.snd.snd z =
        inner ℝ vD.snd.snd z - inner ℝ (vD.snd.snd - v.snd.snd) z := by
      rw [inner_sub_left]
      ring
    have habs1 : vD.fst - v.fst ≤ |vD.fst - v.fst| := le_abs_self _
    have habs2 : -(vD.snd.fst - v.snd.fst) ≤ |vD.snd.fst - v.snd.fst| := neg_le_abs _
    have hDz : vD.snd.fst ≤ inner ℝ vD.snd.snd z := hD i z hz
    simp only [candidateMargin_apply]
    linarith

/-- Efficient separation verification criterion (`esp.tex:619-628`): for any residual
`v = (s, t, w)` with candidate threshold `m = (-s + t) / 2`, `{z | inner ℝ w z = m}` strictly
separates the two ellipsoid collections if and only if
`inner ℝ (c i) w + ‖(A i).adjoint w‖ < m` for all `i : Fin j` and
`m < inner ℝ (d₀ i) w - ‖(B i).adjoint w‖` for all `i : Fin l`. -/
theorem isStrictSeparator_candidateMargin_iff {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (v : PrimalVar d) :
    IsStrictSeparator A c B d₀ v.snd.snd (candidateMargin v) ↔
      (∀ i, inner ℝ (c i) v.snd.snd + ‖(A i).adjoint v.snd.snd‖ < candidateMargin v) ∧
        (∀ i, candidateMargin v < inner ℝ (d₀ i) v.snd.snd -
          ‖(B i).adjoint v.snd.snd‖) := by
  rw [isStrictSeparator_iff]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v.snd.snd z) :=
    continuous_const.inner continuous_id
  refine ⟨fun ⟨hC, hD⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hC, hD⟩ ↦ ⟨fun i z hz ↦ ?_, fun i z hz ↦ ?_⟩⟩
  · have hcomp : IsCompact (ellipsoid (A i) (c i)) := isCompact_ellipsoid (hA i) (c i)
    obtain ⟨z₀, hz₀, hmax⟩ := hcomp.exists_isMaxOn (ellipsoid_nonempty (A i) (c i))
      hcont.continuousOn
    have hle : ∀ z ∈ ellipsoid (A i) (c i), inner ℝ v.snd.snd z ≤ inner ℝ v.snd.snd z₀ :=
      fun z hz ↦ hmax hz
    rw [forall_inner_le_ellipsoid_iff (hA i)] at hle
    exact hle.trans_lt (hC i z₀ hz₀)
  · have hcomp : IsCompact (ellipsoid (B i) (d₀ i)) := isCompact_ellipsoid (hB i) (d₀ i)
    obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn (ellipsoid_nonempty (B i) (d₀ i))
      hcont.continuousOn
    have hge : ∀ z ∈ ellipsoid (B i) (d₀ i), inner ℝ v.snd.snd z₀ ≤ inner ℝ v.snd.snd z :=
      fun z hz ↦ hmin hz
    rw [le_forall_inner_ellipsoid_iff (hB i)] at hge
    exact (hD i z₀ hz₀).trans_le hge
  · have hle := (forall_inner_le_ellipsoid_iff (hA i) (c i) v.snd.snd
      (inner ℝ (c i) v.snd.snd + ‖(A i).adjoint v.snd.snd‖)).mpr le_rfl z hz
    exact hle.trans_lt (hC i)
  · have hge := (le_forall_inner_ellipsoid_iff (hB i) (d₀ i) v.snd.snd
      (inner ℝ (d₀ i) v.snd.snd - ‖(B i).adjoint v.snd.snd‖)).mpr le_rfl z hz
    exact (hD i).trans_le hge

end SeparationCertificates

end Papers.arxiv_2610_33902
