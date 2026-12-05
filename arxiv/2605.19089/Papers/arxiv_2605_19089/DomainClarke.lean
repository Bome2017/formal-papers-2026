module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Bounded-Norm Extended-Real Convex Subgradients on Closed Convex Domains

Develops `domainClarkeGradSubdiff B f x` for convex, locally Lipschitz functions `f : E → ℝ` on a
closed convex set `B ⊆ E` in a finite-dimensional real inner product space `E`, matching the
extended-real convex subgradients `\partial \widehat{\mathcal{V}}_k^p(\vx_k)` in Section 3
(`sub2sec:backward_cut_pass`, `document.tex:444-450`) and Proposition 1 (`prop:Lipschitz`, proof via
Nguyen & Khanh 2021, Corollary 3.1) of `arXiv:2605.19089v2` (`2026-10-30`), under standard Lean
axioms:

1. **Definition & convexity**: `domainClarkeGradSubdiff` as the convex hull of limiting supporting
   subgradients along `intrinsicInterior ℝ B` lying in `(affineSpan ℝ B).direction`, forming a
   bounded-norm subset of the extended-real convex subdifferential `\partial (f + \iota_B)(x)` of
   the indicator-sum extension equal to `f` on `B` and `+\infty` outside `B`.
2. **Supporting hyperplane inequality**: every `g ∈ domainClarkeGradSubdiff B f x` satisfies
   `f x + ⟪g, z - x⟫_ℝ ≤ f z` for all `z ∈ B`
   (`supporting_hyperplane_of_mem_domainClarkeGradSubdiff`), so `g ∈ \partial (f + \iota_B)(x)`.
3. **Local Lipschitz norm bound**: every `g ∈ domainClarkeGradSubdiff B f x` satisfies `‖g‖ ≤ C`
   where `C` is any local Lipschitz constant of `f` on `B ∩ ball x ε`
   (`norm_le_of_mem_domainClarkeGradSubdiff`).
4. **Nonemptiness (Nguyen–Khanh Corollary 3.1)**: in finite dimensions, any convex function
   locally Lipschitz on a closed convex set `B` at `x ∈ B` has nonempty
   `domainClarkeGradSubdiff B f x` (`nonempty_domainClarkeGradSubdiff`), guaranteeing a convex
   subgradient in `\partial (f + \iota_B)(x)` with `‖g‖ ≤ C`.
5. **Full-space & 1D comparison**: coincides with `VariationalAnalysis.clarkeGradSubdiff f x`
   when `B = Set.univ`, while on `B = Set.Icc (0 : ℝ) 1` for `f = id` at `x = 0` it yields `{1}`
   (`‖g‖ ≤ 1`), strictly tighter than the full extended-real subdifferential `Set.Iic 1`.

## Main declarations

- `Papers.arxiv_2605_19089.domainClarkeGradSubdiff`
- `Papers.arxiv_2605_19089.norm_le_of_mem_domainClarkeGradSubdiff`
- `Papers.arxiv_2605_19089.supporting_hyperplane_of_mem_domainClarkeGradSubdiff`
- `Papers.arxiv_2605_19089.nonempty_domainClarkeGradSubdiff`
- `Papers.arxiv_2605_19089.domainClarkeGradSubdiff_univ_eq_clarkeGradSubdiff`
- `Papers.arxiv_2605_19089.domainClarkeGradSubdiff_Icc_id_zero`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 3 (`sub2sec:backward_cut_pass`, `document.tex:444-450`), Eq. (`eq:support_plane`) and
  extended-real convex subgradients `\partial \widehat{\mathcal{V}}_k^p(\vx_k)`
- Proposition `\label{prop:Lipschitz}` and Appendix B proof (`document.tex:1110-1125`, citing
  Nguyen & Khanh 2021, Corollary 3.1, `nguyen2021lipschitz`)

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2605_19089

section DomainClarke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Limiting extended-real convex subgradients of `f + \iota_B` at `x` approached along
sequences in `intrinsicInterior ℝ B` with slopes in `(affineSpan ℝ B).direction`. -/
def relintSubgradLimits (B : Set E) (f : E → ℝ) (x : E) : Set E :=
  { g : E | g ∈ (affineSpan ℝ B).direction ∧
    ∃ (y gSeq : ℕ → E),
      (∀ n, y n ∈ intrinsicInterior ℝ B) ∧
      (∀ n, gSeq n ∈ (affineSpan ℝ B).direction) ∧
      (∀ n z, z ∈ B → f (y n) + ⟪gSeq n, z - y n⟫_ℝ ≤ f z) ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto gSeq atTop (𝓝 g) }

theorem relintSubgradLimits_def (B : Set E) (f : E → ℝ) (x : E) :
    relintSubgradLimits B f x =
      { g : E | g ∈ (affineSpan ℝ B).direction ∧
        ∃ (y gSeq : ℕ → E),
          (∀ n, y n ∈ intrinsicInterior ℝ B) ∧
          (∀ n, gSeq n ∈ (affineSpan ℝ B).direction) ∧
          (∀ n z, z ∈ B → f (y n) + ⟪gSeq n, z - y n⟫_ℝ ≤ f z) ∧
          Tendsto y atTop (𝓝 x) ∧ Tendsto gSeq atTop (𝓝 g) } := by
  rfl

/-- Bounded-norm subgradient selection `domainClarkeGradSubdiff B f x` inside the extended-real
convex subdifferential `\partial (f + \iota_B)(x)` (where `f + \iota_B` equals `f` on `B` and
`+\infty` outside `B`). Formed as the convex hull of limiting supporting subgradients in
`(affineSpan ℝ B).direction` approached along `intrinsicInterior ℝ B`, every element satisfies both
the supporting hyperplane inequality on `B` and the local Lipschitz norm bound `‖g‖ ≤ C`. -/
def domainClarkeGradSubdiff (B : Set E) (f : E → ℝ) (x : E) : Set E :=
  convexHull ℝ (relintSubgradLimits B f x)

theorem domainClarkeGradSubdiff_def (B : Set E) (f : E → ℝ) (x : E) :
    domainClarkeGradSubdiff B f x = convexHull ℝ (relintSubgradLimits B f x) := by
  rfl

theorem convex_domainClarkeGradSubdiff (B : Set E) (f : E → ℝ) (x : E) :
    Convex ℝ (domainClarkeGradSubdiff B f x) := by
  rw [domainClarkeGradSubdiff_def]
  exact convex_convexHull ℝ _

/-- `relintSubgradLimits B f x` depends only on the values of `f` on `B`. -/
theorem relintSubgradLimits_congr {B : Set E} {f₁ f₂ : E → ℝ} (heq : Set.EqOn f₁ f₂ B) (x : E) :
    relintSubgradLimits B f₁ x = relintSubgradLimits B f₂ x := by
  ext g
  simp only [relintSubgradLimits_def, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun y ↦ exists_congr fun gSeq ↦
    and_congr_right fun hy ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall_congr' fun n ↦ forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
  rw [heq (intrinsicInterior_subset (hy n)), heq hz]

/-- `domainClarkeGradSubdiff B f x` depends only on the values of `f` on `B`. -/
theorem domainClarkeGradSubdiff_congr {B : Set E} {f₁ f₂ : E → ℝ} (heq : Set.EqOn f₁ f₂ B)
    (x : E) :
    domainClarkeGradSubdiff B f₁ x = domainClarkeGradSubdiff B f₂ x := by
  rw [domainClarkeGradSubdiff_def, domainClarkeGradSubdiff_def, relintSubgradLimits_congr heq]

/-- Every `g ∈ domainClarkeGradSubdiff B f x` lies in `(affineSpan ℝ B).direction`. -/
theorem mem_direction_of_mem_domainClarkeGradSubdiff {B : Set E} {f : E → ℝ} {x g : E}
    (hg : g ∈ domainClarkeGradSubdiff B f x) : g ∈ (affineSpan ℝ B).direction := by
  rw [domainClarkeGradSubdiff_def] at hg
  have hsub : relintSubgradLimits B f x ⊆ ((affineSpan ℝ B).direction : Set E) := fun _ h ↦ h.1
  exact convexHull_min hsub (affineSpan ℝ B).direction.convex hg

/-- Every `g ∈ domainClarkeGradSubdiff B f x` defines a supporting hyperplane of `f` on `B`
(`f x + ⟪g, z - x⟫_ℝ ≤ f z` for `z ∈ B`), i.e., `g` is a convex subgradient of the extended-real
indicator-sum extension `f + \iota_B` equal to `+\infty` outside `B`. -/
theorem supporting_hyperplane_of_mem_domainClarkeGradSubdiff {B : Set E} {f : E → ℝ} {x g : E}
    (hf : ContinuousOn f B) (hx : x ∈ B) (hg : g ∈ domainClarkeGradSubdiff B f x) :
    ∀ z ∈ B, f x + ⟪g, z - x⟫_ℝ ≤ f z := by
  intro z hz
  let H : Set E := { w : E | f x + ⟪w, z - x⟫_ℝ ≤ f z }
  have hHconv : Convex ℝ H := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change f x + ⟪a • w₁ + b • w₂, z - x⟫_ℝ ≤ f z
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : f x + ⟪w₁, z - x⟫_ℝ ≤ f z := hw₁
    have h2 : f x + ⟪w₂, z - x⟫_ℝ ≤ f z := hw₂
    have hfx : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
    have hfz : f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hsub : relintSubgradLimits B f x ⊆ H := by
    rintro w ⟨_, y, gSeq, hy, _, hsup, hy_lim, hg_lim⟩
    have hyB : ∀ n, y n ∈ B := fun n ↦ intrinsicInterior_subset (hy n)
    have hfy : Tendsto (fun n ↦ f (y n)) atTop (𝓝 (f x)) :=
      (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hy_lim, Eventually.of_forall hyB⟩)
    have hinn : Tendsto (fun n ↦ ⟪gSeq n, z - y n⟫_ℝ) atTop (𝓝 ⟪w, z - x⟫_ℝ) :=
      hg_lim.inner (tendsto_const_nhds.sub hy_lim)
    exact le_of_tendsto (hfy.add hinn) (Eventually.of_forall fun n ↦ hsup n z hz)
  rw [domainClarkeGradSubdiff_def] at hg
  exact convexHull_min hsub hHconv hg

/-- Every `g ∈ domainClarkeGradSubdiff B f x` satisfies the Lipschitz norm bound `‖g‖ ≤ C` for
any local Lipschitz constant `C` of `f` on `B` at `x` (including boundary points of `B`). -/
theorem norm_le_of_mem_domainClarkeGradSubdiff {B : Set E} {f : E → ℝ} {x g : E} {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hlip : ∀ y₁ ∈ B ∩ Metric.ball x ε, ∀ y₂ ∈ B ∩ Metric.ball x ε,
      |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖)
    (hg : g ∈ domainClarkeGradSubdiff B f x) : ‖g‖ ≤ C := by
  have hsub : relintSubgradLimits B f x ⊆ Metric.closedBall (0 : E) C := by
    rintro w ⟨_, y, gSeq, hy, hgdir, hsup, hy_lim, hg_lim⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbd_ev : ∀ᶠ n in atTop, ‖gSeq n‖ ≤ C := by
      filter_upwards [hy_lim.eventually (Metric.ball_mem_nhds x (half_pos hε))] with n hyn
      by_cases hgn0 : gSeq n = 0
      · simpa [hgn0] using hC
      · have hnorm_pos : 0 < ‖gSeq n‖ := norm_pos_iff.2 hgn0
        have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ), y n + t • gSeq n ∈ B :=
          TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior (hy n) (hgdir n)
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev_t
        let t : ℝ := min (r / 2) (ε / (4 * ‖gSeq n‖))
        have ht_pos : 0 < t := lt_min (half_pos hr) (div_pos hε (by positivity))
        have ht_r : dist t 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        let z : E := y n + t • gSeq n
        have hzB : z ∈ B := hball ht_r
        have hynB : y n ∈ B := intrinsicInterior_subset (hy n)
        have hz_ball : z ∈ Metric.ball x ε := by
          rw [Metric.mem_ball]
          have hdz : dist z (y n) = t * ‖gSeq n‖ := by
            rw [dist_eq_norm, show z - y n = t • gSeq n by simp [z], norm_smul,
              Real.norm_of_nonneg ht_pos.le]
          have ht_eps : t * ‖gSeq n‖ ≤ ε / 4 := by
            calc t * ‖gSeq n‖ ≤ (ε / (4 * ‖gSeq n‖)) * ‖gSeq n‖ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
              _ = ε / 4 := by field_simp
          calc dist z x ≤ dist z (y n) + dist (y n) x := dist_triangle z (y n) x
            _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt (hdz ▸ ht_eps) hyn
            _ < ε := by linarith
        have hyn_ball : y n ∈ Metric.ball x (ε / 2) := hyn
        have hyn_ball' : y n ∈ Metric.ball x ε :=
          Metric.ball_subset_ball (half_le_self hε.le) hyn_ball
        have hineq1 : f (y n) + ⟪gSeq n, z - y n⟫_ℝ ≤ f z := hsup n z hzB
        have hineq2 : |f z - f (y n)| ≤ C * ‖z - y n‖ :=
          hlip z ⟨hzB, hz_ball⟩ (y n) ⟨hynB, hyn_ball'⟩
        have hinner : ⟪gSeq n, z - y n⟫_ℝ = t * ‖gSeq n‖ ^ 2 := by
          rw [show z - y n = t • gSeq n by simp [z], real_inner_smul_right,
            real_inner_self_eq_norm_sq]
        have hnormz : ‖z - y n‖ = t * ‖gSeq n‖ := by
          rw [show z - y n = t • gSeq n by simp [z], norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hle_mul : t * ‖gSeq n‖ ^ 2 ≤ C * (t * ‖gSeq n‖) := by
          rw [← hinner, ← hnormz]
          linarith [(abs_le.1 hineq2).2]
        have htn_pos : 0 < t * ‖gSeq n‖ := mul_pos ht_pos hnorm_pos
        nlinarith
    exact le_of_tendsto hg_lim.norm hbd_ev
  rw [domainClarkeGradSubdiff_def] at hg
  have hmem := convexHull_min hsub (convex_closedBall (0 : E) C) hg
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Helper: given `y ∈ intrinsicInterior ℝ B` and convex `f` bounded Lipschitz near `y`, construct
a subgradient `g ∈ (affineSpan ℝ B).direction` supporting `f` on `B` with `‖g‖ ≤ C`. -/
private lemma exists_subgrad_at_intrinsicInterior [FiniteDimensional ℝ E] {B : Set E}
    {f : E → ℝ} {y : E} {C ε : ℝ}
    (hBconv : Convex ℝ B) (hfconv : ConvexOn ℝ B f) (hy : y ∈ intrinsicInterior ℝ B)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hlip : ∀ y₁ ∈ B ∩ Metric.ball y ε, ∀ y₂ ∈ B ∩ Metric.ball y ε,
      |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖) :
    ∃ g ∈ (affineSpan ℝ B).direction, ‖g‖ ≤ C ∧ ∀ z ∈ B, f y + ⟪g, z - y⟫_ℝ ≤ f z := by
  let V := (affineSpan ℝ B).direction
  have hyB : y ∈ B := intrinsicInterior_subset hy
  have hy_ball : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hnhds : { v : V | y + (v : E) ∈ B } ∈ 𝓝 (0 : V) :=
    TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hy
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 hnhds
  let ρ : ℝ := min r ε
  have hρ_pos : 0 < ρ := lt_min hr hε
  let slopeSet (v : V) : Set ℝ :=
    { q : ℝ | ∃ t : ℝ, 0 < t ∧ y + t • (v : E) ∈ B ∧ q = (f (y + t • (v : E)) - f y) / t }
  have hstep_mem : ∀ (v : V) {t : ℝ}, 0 < t → t * ‖(v : E)‖ < ρ → y + t • (v : E) ∈ B := by
    intro v t ht htv
    have hmemV : t • v ∈ Metric.ball (0 : V) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      change t * ‖(v : E)‖ < r
      exact htv.trans_le (min_le_left _ _)
    exact hr_ball hmemV
  have hstep_ball : ∀ (v : V) {t : ℝ}, 0 < t → t * ‖(v : E)‖ < ρ →
      y + t • (v : E) ∈ Metric.ball y ε := by
    intro v t ht htv
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact htv.trans_le (min_le_right _ _)
  have hslope_mono : ∀ (v : V) {s t : ℝ}, 0 < s → s ≤ t → y + t • (v : E) ∈ B →
      (f (y + s • (v : E)) - f y) / s ≤ (f (y + t • (v : E)) - f y) / t := by
    intro v s t hs hst hyt
    have ht : 0 < t := lt_of_lt_of_le hs hst
    have hcomb : y + s • (v : E) = (1 - s / t) • y + (s / t) • (y + t • (v : E)) := by
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne']; abel
    have hcv := hfconv.2 hyB hyt (sub_nonneg.2 ((div_le_one ht).2 hst)) (div_pos hs ht).le
      (sub_add_cancel 1 (s / t))
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    rw [div_le_div_iff₀ hs ht]
    have h1 : f (y + s • (v : E)) ≤ (1 - s / t) * f y + (s / t) * f (y + t • (v : E)) := hcv
    have hmul := mul_le_mul_of_nonneg_left h1 ht.le
    have hsimp : t * ((1 - s / t) * f y + (s / t) * f (y + t • (v : E))) =
        (t - s) * f y + s * f (y + t • (v : E)) := by field_simp
    linarith
  have hslope_neg_le : ∀ (v : V) {s t : ℝ}, 0 < s → 0 < t → y + s • (v : E) ∈ B →
      y - t • (v : E) ∈ B →
      (f y - f (y - t • (v : E))) / t ≤ (f (y + s • (v : E)) - f y) / s := by
    intro v s t hs ht hys hyn
    have hst_pos : 0 < s + t := add_pos hs ht
    have hsum : s / (s + t) + t / (s + t) = 1 := by
      rw [← add_div, div_self hst_pos.ne']
    have hvec : -(s / (s + t) * t) + t / (s + t) * s = 0 := by field_simp; ring
    have hcomb : y = (s / (s + t)) • (y - t • (v : E)) + (t / (s + t)) • (y + s • (v : E)) := by
      calc y = (1 : ℝ) • y + (0 : ℝ) • (v : E) := by simp
        _ = (s / (s + t) + t / (s + t)) • y + (-(s / (s + t) * t) + t / (s + t) * s) • (v : E) := by
              rw [hsum, hvec]
        _ = (s / (s + t)) • (y - t • (v : E)) + (t / (s + t)) • (y + s • (v : E)) := by module
    have hcv := hfconv.2 hyn hys (div_pos hs hst_pos).le (div_pos ht hst_pos).le hsum
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    rw [div_le_div_iff₀ ht hs]
    have hmul := mul_le_mul_of_nonneg_left hcv hst_pos.le
    have hsimp : (s + t) * (s / (s + t) * f (y - t • (v : E)) +
        t / (s + t) * f (y + s • (v : E))) =
        s * f (y - t • (v : E)) + t * f (y + s • (v : E)) := by field_simp
    linarith
  have hslope_ne : ∀ v : V, (slopeSet v).Nonempty := fun v ↦ by
    let t₀ : ℝ := ρ / (2 * (‖(v : E)‖ + 1))
    have ht₀ : 0 < t₀ := div_pos hρ_pos (by positivity)
    have hbd : t₀ * ‖(v : E)‖ < ρ := by
      dsimp [t₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖(v : E)‖ + 1))]
      nlinarith [norm_nonneg (v : E)]
    exact ⟨_, t₀, ht₀, hstep_mem v ht₀ hbd, rfl⟩
  have hslope_bdd : ∀ v : V, BddBelow (slopeSet v) := fun v ↦ by
    let t₀ : ℝ := ρ / (2 * (‖(v : E)‖ + 1))
    have ht₀ : 0 < t₀ := div_pos hρ_pos (by positivity)
    have hbd : t₀ * ‖(v : E)‖ < ρ := by
      dsimp [t₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖(v : E)‖ + 1))]
      nlinarith [norm_nonneg (v : E)]
    have hynB : y - t₀ • (v : E) ∈ B := by
      simpa [sub_eq_add_neg, smul_neg] using hstep_mem (-v) ht₀ (by simpa using hbd)
    refine ⟨(f y - f (y - t₀ • (v : E))) / t₀, ?_⟩
    rintro _ ⟨s, hs, hys, rfl⟩
    exact hslope_neg_le v hs ht₀ hys hynB
  let p : V → ℝ := fun v ↦ sInf (slopeSet v)
  have hp_le : ∀ (v : V) {t : ℝ}, 0 < t → y + t • (v : E) ∈ B →
      p v ≤ (f (y + t • (v : E)) - f y) / t :=
    fun v t ht hyt ↦ csInf_le (hslope_bdd v) ⟨t, ht, hyt, rfl⟩
  have hp_upper : ∀ v : V, p v ≤ C * ‖v‖ := fun v ↦ by
    let t₀ : ℝ := ρ / (2 * (‖(v : E)‖ + 1))
    have ht₀ : 0 < t₀ := div_pos hρ_pos (by positivity)
    have hbd : t₀ * ‖(v : E)‖ < ρ := by
      dsimp [t₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖(v : E)‖ + 1))]
      nlinarith [norm_nonneg (v : E)]
    have hytB := hstep_mem v ht₀ hbd
    have hytBall := hstep_ball v ht₀ hbd
    have hlip0 := hlip (y + t₀ • (v : E)) ⟨hytB, hytBall⟩ y ⟨hyB, hy_ball⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le] at hlip0
    refine (hp_le v ht₀ hytB).trans ?_
    rw [div_le_iff₀ ht₀]
    calc f (y + t₀ • (v : E)) - f y ≤ C * (t₀ * ‖(v : E)‖) := (abs_le.1 hlip0).2
      _ = C * ‖v‖ * t₀ := by change C * (t₀ * ‖(v : E)‖) = C * ‖(v : E)‖ * t₀; ring
  have hp_hom : ∀ (c : ℝ), 0 < c → ∀ v : V, p (c • v) = c * p v := fun c hc v ↦ by
    have hset : slopeSet (c • v) = (c * ·) '' slopeSet v := by
      ext q
      simp only [slopeSet, mem_image, mem_ofPred_eq, SetLike.val_smul]
      constructor
      · rintro ⟨t, ht, hmem, rfl⟩
        refine ⟨(f (y + (t * c) • (v : E)) - f y) / (t * c),
          ⟨t * c, mul_pos ht hc, by simpa [mul_smul] using hmem, rfl⟩, ?_⟩
        rw [mul_smul]; field_simp
      · rintro ⟨_, ⟨s, hs, hmem, rfl⟩, rfl⟩
        refine ⟨s / c, div_pos hs hc, ?_, ?_⟩
        · rw [← mul_smul, div_mul_cancel₀ _ hc.ne']; exact hmem
        · rw [← mul_smul, div_mul_cancel₀ _ hc.ne']; field_simp
    dsimp [p]
    rw [hset]
    exact (Real.sInf_smul_of_nonneg hc.le (slopeSet v)).trans (by simp [smul_eq_mul])
  have hp_add_mem : ∀ u v : V, ∀ a ∈ slopeSet u, ∀ b ∈ slopeSet v, p (u + v) ≤ a + b := by
    intro u v a ha b hb
    rcases ha with ⟨t₁, ht₁, hmem₁, rfl⟩
    rcases hb with ⟨t₂, ht₂, hmem₂, rfl⟩
    let t : ℝ := min (t₁ / 2) (t₂ / 2)
    have ht_pos : 0 < t := lt_min (half_pos ht₁) (half_pos ht₂)
    have h2t_le₁ : 2 * t ≤ t₁ := by dsimp [t]; linarith [min_le_left (t₁ / 2) (t₂ / 2)]
    have h2t_le₂ : 2 * t ≤ t₂ := by dsimp [t]; linarith [min_le_right (t₁ / 2) (t₂ / 2)]
    have h2t_pos : 0 < 2 * t := by positivity
    have hmem₁' : y + (2 * t) • (u : E) ∈ B := by
      have hcomb : y + (2 * t) • (u : E) =
          (1 - 2 * t / t₁) • y + (2 * t / t₁) • (y + t₁ • (u : E)) := by
        rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht₁.ne']; abel
      rw [hcomb]
      exact hBconv hyB hmem₁ (sub_nonneg.2 ((div_le_one ht₁).2 h2t_le₁)) (div_pos h2t_pos ht₁).le
        (sub_add_cancel 1 (2 * t / t₁))
    have hmem₂' : y + (2 * t) • (v : E) ∈ B := by
      have hcomb : y + (2 * t) • (v : E) =
          (1 - 2 * t / t₂) • y + (2 * t / t₂) • (y + t₂ • (v : E)) := by
        rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht₂.ne']; abel
      rw [hcomb]
      exact hBconv hyB hmem₂ (sub_nonneg.2 ((div_le_one ht₂).2 h2t_le₂)) (div_pos h2t_pos ht₂).le
        (sub_add_cancel 1 (2 * t / t₂))
    have hsum_mem : y + t • ((u + v : V) : E) ∈ B := by
      have hcomb : y + t • ((u + v : V) : E) =
          (1 / 2 : ℝ) • (y + (2 * t) • (u : E)) + (1 / 2 : ℝ) • (y + (2 * t) • (v : E)) := by
        simp only [Submodule.coe_add]; module
      rw [hcomb]
      exact hBconv hmem₁' hmem₂' (by norm_num) (by norm_num) (by norm_num)
    have hcv := hfconv.2 hmem₁' hmem₂' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb_eq : (1 / 2 : ℝ) • (y + (2 * t) • (u : E)) +
        (1 / 2 : ℝ) • (y + (2 * t) • (v : E)) = y + t • ((u + v : V) : E) := by
      simp only [Submodule.coe_add]; module
    rw [hcomb_eq, smul_eq_mul, smul_eq_mul] at hcv
    have hm₁ := hslope_mono u h2t_pos h2t_le₁ hmem₁
    have hm₂ := hslope_mono v h2t_pos h2t_le₂ hmem₂
    have hmid : (f (y + t • ((u + v : V) : E)) - f y) / t ≤
        (f (y + (2 * t) • (u : E)) - f y) / (2 * t) +
          (f (y + (2 * t) • (v : E)) - f y) / (2 * t) := by
      have h2t_ne : (2 * t) ≠ 0 := h2t_pos.ne'
      rw [← add_div, div_le_div_iff₀ ht_pos h2t_pos]
      nlinarith [hcv, ht_pos]
    exact (hp_le (u + v) ht_pos hsum_mem).trans (hmid.trans (add_le_add hm₁ hm₂))
  have hp_add : ∀ u v : V, p (u + v) ≤ p u + p v := fun u v ↦ by
    have hsub_le : p (u + v) - p u ≤ p v := by
      refine le_csInf (hslope_ne v) fun b hb ↦ ?_
      have hle_u : p (u + v) - b ≤ p u :=
        le_csInf (hslope_ne u) fun a ha ↦ sub_le_iff_le_add.2 (hp_add_mem u v a ha b hb)
      linarith
    linarith
  let f₀ : V →ₗ.[ℝ] ℝ := ⊥
  have hf₀ : ∀ x : f₀.domain, f₀ x ≤ p x := fun ⟨x, hx⟩ ↦ by
    have hx0 : x = 0 := (Submodule.mem_bot ℝ).1 hx
    subst hx0
    have hzero : p 0 = 0 := by
      have h2 := hp_hom 2 (by norm_num) 0
      rw [smul_zero] at h2; linarith
    change (0 : ℝ) ≤ p 0
    exact hzero.symm.le
  obtain ⟨φ, _, hφ_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add hf₀
  let φCLM : V →L[ℝ] ℝ := φ.mkContinuous C fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hpos : φ v ≤ C * ‖v‖ := (hφ_le v).trans (hp_upper v)
    have hneg : φ (-v) ≤ C * ‖-v‖ := (hφ_le (-v)).trans (hp_upper (-v))
    rw [map_neg, norm_neg] at hneg
    exact ⟨by linarith, hpos⟩
  have hφCLM_norm : ‖φCLM‖ ≤ C :=
    LinearMap.mkContinuous_norm_le φ hC _
  let gV : V := (InnerProductSpace.toDual ℝ V).symm φCLM
  have hgV_norm : ‖(gV : E)‖ ≤ C := by
    change ‖gV‖ ≤ C
    simpa [gV] using hφCLM_norm
  refine ⟨(gV : E), gV.2, hgV_norm, fun z hzB ↦ ?_⟩
  have hz_dir : z - y ∈ V := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hzB)
    (subset_affineSpan ℝ B hyB)
  let v : V := ⟨z - y, hz_dir⟩
  have hinn : ⟪(gV : E), z - y⟫_ℝ = φ v := by
    change ⟪gV, v⟫_ℝ = φCLM v
    simp [gV]
  have h1 : y + (1 : ℝ) • (v : E) ∈ B := by simpa [v] using hzB
  have hle := (hφ_le v).trans (hp_le v zero_lt_one h1)
  simp only [one_smul, v, add_sub_cancel, div_one] at hle
  linarith

private lemma closure_intrinsicInterior_eq_of_isClosed [FiniteDimensional ℝ E] {C : Set E}
    (hC : Convex ℝ C) (hCcl : IsClosed C) : closure (intrinsicInterior ℝ C) = C := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  have hsub : closure (intrinsicInterior ℝ C) = closure C := by
    refine Subset.antisymm (closure_mono intrinsicInterior_subset) fun y hy ↦ ?_
    obtain ⟨x, hxint⟩ := hCne.intrinsicInterior hC
    have hy_icl : y ∈ intrinsicClosure ℝ C := by rwa [intrinsicClosure_eq_closure]
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • y) (𝓝[<] (1 : ℝ)) (𝓝 y) := by
      simpa [sub_self, zero_smul, one_smul, zero_add] using
        (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin]
      with t ht
    exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hxint hy_icl
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  rw [hsub, hCcl.closure_eq]

/-- In finite dimensions, `domainClarkeGradSubdiff B f x` is nonempty whenever `B` is closed and
convex, `f` is convex on `B`, `x ∈ B`, and `f` is locally `C`-Lipschitz on `B` at `x`. Combined
with `supporting_hyperplane_of_mem_domainClarkeGradSubdiff` and
`norm_le_of_mem_domainClarkeGradSubdiff`, this produces a convex subgradient `g` of the
extended-real indicator-sum extension `f + \iota_B` at `x` with `‖g‖ ≤ C` (formalizing the
selection from Nguyen & Khanh 2021, Corollary 3.1, used in Proposition 1 `prop:Lipschitz`). -/
theorem nonempty_domainClarkeGradSubdiff [FiniteDimensional ℝ E] {B : Set E} {f : E → ℝ} {x : E}
    (hBcl : IsClosed B) (hBconv : Convex ℝ B) (hfconv : ConvexOn ℝ B f)
    (hx : x ∈ B) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hlip : ∀ y₁ ∈ B ∩ Metric.ball x ε, ∀ y₂ ∈ B ∩ Metric.ball x ε,
      |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖) :
    (domainClarkeGradSubdiff B f x).Nonempty := by
  have hxcl : x ∈ closure (intrinsicInterior ℝ B) := by
    rwa [closure_intrinsicInterior_eq_of_isClosed hBconv hBcl]
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.1 hxcl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hy_lim.eventually (Metric.ball_mem_nhds x (half_pos hε)))
  let y₀ : ℕ → E := fun n ↦ y (n + N₀)
  have hy₀_mem : ∀ n, y₀ n ∈ intrinsicInterior ℝ B := fun n ↦ hy_mem (n + N₀)
  have hy₀_ball : ∀ n, y₀ n ∈ Metric.ball x (ε / 2) := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hy₀_lim : Tendsto y₀ atTop (𝓝 x) := hy_lim.comp (tendsto_add_atTop_nat N₀)
  choose gSeq hgdir hg_norm hg_sup using fun n : ℕ ↦
    exists_subgrad_at_intrinsicInterior hBconv hfconv (hy₀_mem n) hC (half_pos hε)
      (fun y₁ hy₁ y₂ hy₂ ↦ by
        have hsub : Metric.ball (y₀ n) (ε / 2) ⊆ Metric.ball x ε := fun z hz ↦ by
          rw [Metric.mem_ball] at hz ⊢
          have hn := Metric.mem_ball.1 (hy₀_ball n)
          calc dist z x ≤ dist z (y₀ n) + dist (y₀ n) x := dist_triangle z (y₀ n) x
            _ < ε / 2 + ε / 2 := add_lt_add hz hn
            _ = ε := add_halves ε
        exact hlip y₁ ⟨hy₁.1, hsub hy₁.2⟩ y₂ ⟨hy₂.1, hsub hy₂.2⟩)
  have hcomp : IsCompact (Metric.closedBall (0 : E) C) := isCompact_closedBall 0 C
  have hball_mem : ∀ n : ℕ, gSeq n ∈ Metric.closedBall (0 : E) C := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hg_norm n
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hball_mem
  let y' : ℕ → E := fun m ↦ y₀ (φ m)
  let g' : ℕ → E := fun m ↦ gSeq (φ m)
  have hy'_mem : ∀ m, y' m ∈ intrinsicInterior ℝ B := fun m ↦ hy₀_mem (φ m)
  have hg'_dir : ∀ m, g' m ∈ (affineSpan ℝ B).direction := fun m ↦ hgdir (φ m)
  have hg'_sup : ∀ m z, z ∈ B → f (y' m) + ⟪g' m, z - y' m⟫_ℝ ≤ f z := fun m z hz ↦
    hg_sup (φ m) z hz
  have hy'_lim : Tendsto y' atTop (𝓝 x) := hy₀_lim.comp hφ_mono.tendsto_atTop
  have hg'_lim : Tendsto g' atTop (𝓝 g) := hφ_lim
  have hVcl : IsClosed ((affineSpan ℝ B).direction : Set E) :=
    (affineSpan ℝ B).direction.isClosed_of_finiteDimensional
  have hg_dir : g ∈ (affineSpan ℝ B).direction :=
    hVcl.mem_of_tendsto hg'_lim (Eventually.of_forall hg'_dir)
  rw [domainClarkeGradSubdiff_def]
  exact ⟨g, subset_convexHull ℝ _ ⟨hg_dir, y', g', hy'_mem, hg'_dir, hg'_sup, hy'_lim, hg'_lim⟩⟩

/-- When `B = Set.univ` and `f : E → ℝ` is convex and continuous on `E`,
`domainClarkeGradSubdiff Set.univ f x` equals `VariationalAnalysis.clarkeGradSubdiff f x`. -/
theorem domainClarkeGradSubdiff_univ_eq_clarkeGradSubdiff
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) (x : E) :
    domainClarkeGradSubdiff Set.univ f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont.continuousAt]
  refine Subset.antisymm (fun g hg z ↦
      supporting_hyperplane_of_mem_domainClarkeGradSubdiff hcont.continuousOn (mem_univ x) hg z
        (mem_univ z))
    fun g hg ↦ ?_
  have huniv : affineSpan ℝ (Set.univ : Set E) = ⊤ := AffineSubspace.span_univ ℝ E E
  have hdir : (affineSpan ℝ (Set.univ : Set E)).direction = ⊤ := by simp [huniv]
  have hint : intrinsicInterior ℝ (Set.univ : Set E) = Set.univ := by simp
  rw [domainClarkeGradSubdiff_def]
  exact subset_convexHull ℝ _ ⟨by simp, fun _ ↦ x, fun _ ↦ g,
    fun _ ↦ by simp [hint], fun _ ↦ by simp, fun _ z _ ↦ hg z,
    tendsto_const_nhds, tendsto_const_nhds⟩

/-- On `B = Set.Icc (0 : ℝ) 1` with `f = id` at `x = 0`,
`domainClarkeGradSubdiff (Set.Icc 0 1) id 0 = {1}` (respecting the Lipschitz bound `‖g‖ ≤ 1`),
whereas the full extended-real convex subdifferential
`\partial (id + \iota_B)(0) = {g | ∀ y ∈ B, 0 + g * (y - 0) ≤ y}` is the unbounded set
`Set.Iic (1 : ℝ)`, illustrating why bounded-norm subgradient selection (`‖g‖ ≤ C`) is needed. -/
theorem domainClarkeGradSubdiff_Icc_id_zero :
    domainClarkeGradSubdiff (Set.Icc (0 : ℝ) 1) id 0 = {1} ∧
      { g : ℝ | ∀ y ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) + g * (y - 0) ≤ y } = Set.Iic 1 := by
  constructor
  · have hIcc : affineSpan ℝ (Set.Icc (0 : ℝ) 1) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have h0 : (0 : ℝ) ∈ affineSpan ℝ (Set.Icc (0 : ℝ) 1) :=
        subset_affineSpan ℝ _ (left_mem_Icc.2 zero_le_one)
      have h1 : (1 : ℝ) ∈ affineSpan ℝ (Set.Icc (0 : ℝ) 1) :=
        subset_affineSpan ℝ _ (right_mem_Icc.2 zero_le_one)
      simpa [vsub_eq_sub, vadd_eq_add] using
        AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (Set.Icc (0 : ℝ) 1)) v h1 h0 h0
    have hsub : relintSubgradLimits (Set.Icc (0 : ℝ) 1) id 0 = {1} := by
      ext w
      rw [relintSubgradLimits_def]
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨_, y, gSeq, hy, _, hsup, _, hg_lim⟩
        have hy_int : ∀ n, y n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
          rcases mem_intrinsicInterior.1 (hy n) with ⟨yn, hyn_int, hyn_eq⟩
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior yn hyn_int
          have hmem : ∀ δ : ℝ, |δ| < r → yn.1 + δ ∈ Set.Icc (0 : ℝ) 1 := fun δ hδ ↦ by
            have hin : yn.1 + δ ∈ affineSpan ℝ (Set.Icc (0 : ℝ) 1) := by
              simp [hIcc]
            have hpt : (⟨yn.1 + δ, hin⟩ : affineSpan ℝ (Set.Icc (0 : ℝ) 1)) ∈
                Metric.ball yn r := by
              rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
              simpa [add_sub_cancel_left] using hδ
            exact interior_subset (s := Subtype.val ⁻¹' Set.Icc (0 : ℝ) 1) (hball hpt)
          have hr2 : |(r / 2 : ℝ)| < r := by
            rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
          have hrn2 : |(-(r / 2) : ℝ)| < r := by
            rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr
          have hpos := hmem (r / 2) hr2
          have hneg := hmem (-(r / 2)) hrn2
          rw [← hyn_eq]
          exact ⟨by linarith [hneg.1], by linarith [hpos.2]⟩
        have hg_eq : ∀ n, gSeq n = 1 := fun n ↦ by
          obtain ⟨hy0, hy1⟩ := hy_int n
          have h1 := hsup n 1 (right_mem_Icc.2 zero_le_one)
          have h0 := hsup n 0 (left_mem_Icc.2 zero_le_one)
          simp only [id_eq, RCLike.inner_apply, conj_trivial] at h1 h0
          nlinarith
        exact tendsto_nhds_unique hg_lim
          ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (hg_eq n).symm)
      · rintro rfl
        have hdir : (affineSpan ℝ (Set.Icc (0 : ℝ) 1)).direction = ⊤ := by simp [hIcc]
        refine ⟨by simp [hdir], fun n ↦ (1 : ℝ) / ((n : ℝ) + 2), fun _ ↦ 1, fun n ↦ ?_, ?_, ?_, ?_,
          tendsto_const_nhds⟩
        · refine interior_subset_intrinsicInterior ?_
          rw [interior_Icc]
          exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
        · intro _; simp [hdir]
        · intro n z _
          simp only [id_eq, RCLike.inner_apply, conj_trivial]
          linarith
        · exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
            congr 1; ring
    rw [domainClarkeGradSubdiff_def, hsub, convexHull_singleton]
  · ext g
    simp only [mem_ofPred_eq, mem_Iic, zero_add, sub_zero]
    refine ⟨fun h ↦ by simpa using h 1 (right_mem_Icc.2 zero_le_one), fun hg y hy ↦ ?_⟩
    exact mul_le_of_le_one_left hy.1 hg

end DomainClarke

end Papers.arxiv_2605_19089
