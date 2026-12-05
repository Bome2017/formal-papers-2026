module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Complex.MeromorphicNormal.Marty
public import Papers.arxiv_2606_24209.PartialAndTotalDeriv
public import Papers.arxiv_2606_24209.RescalingLemmas

import PaperLib.Analysis.Complex.MeromorphicNormal.ChordalMetric
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2606_24209.NevanlinnaReduction
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Normal Functions on the Disk and $\varphi$-Normality Criteria on the Unit Ball

Formalization of Definition 1.1 (classical normal meromorphic functions on the unit disk),
Theorem 1.3 (three-value $\varphi$-normality criterion), and Theorem 1.4 (two-value
$\varphi$-normality criterion) of Pratiksha, *"On normality and $\varphi$-normality of holomorphic
functions in several complex variables"*, `arXiv:2606.24209v1`, under standard Lean axioms.

## Main declarations

* `IsNormalOnDisk`, `isNormalOnDisk_def`, `isNormalOnDisk_iff`, `isNormalOnDisk_coe_iff`,
  `isNormalOnDisk_const`, `isNormalOnDisk_of_bounded`, `isNormalOnDisk_recip`
* `phiNormal_of_three_values`, `phiNormal_of_two_values`
* `counterexample_unmonotone_phi_normal`, `exists_intended_domain_phiNormal_two_values`,
  `exists_intended_domain_phiNormal_three_values`

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Definition 1.1: `IsNormalOnDisk`.
* Theorem 1.3: `phiNormal_of_three_values`.
* Theorem 1.4: `phiNormal_of_two_values`.

## Formalization notes

* Definition 1.2 omits monotonicity (`MonotoneOn φ (Set.Ico 0 1)`), which is
  required for Lemma 2.1 and Theorems 1.3 and 1.4. See
  `counterexample_unmonotone_phi_normal` and `Papers/arxiv_2606_24209/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_24209

open Filter Metric Set
open scoped Topology

/-! ### 1. Classical Normal Functions on the Unit Disk (Definition 1.1) -/

section NormalOnDisk

open scoped Manifold

/-- A meromorphic function `f : ℂ → OnePoint ℂ` is **normal** on the open unit disk
`Metric.ball 0 1` if `(1 - ‖ζ‖ ^ 2) * Complex.meromorphicSphericalDeriv f ζ` is bounded above on
`Metric.ball 0 1` (Definition 1.1). -/
@[expose] def IsNormalOnDisk (f : ℂ → OnePoint ℂ) : Prop :=
  ∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
    (1 - ‖ζ‖ ^ 2) * Complex.meromorphicSphericalDeriv f ζ ≤ M

/-- Definitional expansion of `IsNormalOnDisk`. -/
theorem isNormalOnDisk_def (f : ℂ → OnePoint ℂ) :
    IsNormalOnDisk f =
      (∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖ζ‖ ^ 2) * Complex.meromorphicSphericalDeriv f ζ ≤ M) := rfl

/-- Characterization of `IsNormalOnDisk`. -/
@[simp, grind =]
theorem isNormalOnDisk_iff (f : ℂ → OnePoint ℂ) :
    IsNormalOnDisk f ↔
      ∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖ζ‖ ^ 2) * Complex.meromorphicSphericalDeriv f ζ ≤ M := Iff.rfl

/-- Compatibility of `IsNormalOnDisk` with finite-valued functions `g : ℂ → ℂ` via
`Complex.sphericalDeriv`. -/
theorem isNormalOnDisk_coe_iff (g : ℂ → ℂ) :
    IsNormalOnDisk (fun w ↦ (g w : OnePoint ℂ)) ↔
      ∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖ζ‖ ^ 2) * Complex.sphericalDeriv g ζ ≤ M := by
  simp only [isNormalOnDisk_iff, Complex.meromorphicSphericalDeriv_coe_comp,
    Complex.sphericalDeriv_complex_eq]

/-- Every constant map `ℂ → OnePoint ℂ` is normal on the open unit disk. -/
theorem isNormalOnDisk_const (c : OnePoint ℂ) : IsNormalOnDisk (fun _ ↦ c) :=
  ⟨0, fun _ _ ↦ by simp [Complex.meromorphicSphericalDeriv_const]⟩

/-- Every bounded holomorphic function on the open unit disk is normal on the open unit disk. -/
theorem isNormalOnDisk_of_bounded {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖f ζ‖ ≤ M) :
    IsNormalOnDisk (fun w ↦ (f w : OnePoint ℂ)) := by
  rw [isNormalOnDisk_coe_iff]
  let M' : ℝ := max M 0
  refine ⟨4 * M', fun ζ hζ ↦ ?_⟩
  have hr : 0 < 1 - ‖ζ‖ := sub_pos.mpr (mem_ball_zero_iff.mp hζ)
  have hsub : Metric.ball ζ (1 - ‖ζ‖) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw; rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - ζ) + ζ‖ := by congr 1; abel
      _ ≤ ‖w - ζ‖ + ‖ζ‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hf.mono hsub) hr fun w hw ↦
    (hbd w (hsub hw)).trans (le_max_left M 0)
  have hsph : Complex.sphericalDeriv f ζ ≤ 2 * M' / (1 - ‖ζ‖) := by
    rw [Complex.sphericalDeriv_def]
    exact (div_le_self (norm_nonneg _) (by linarith [sq_nonneg ‖f ζ‖])).trans hcauchy
  have h2 : 1 - ‖ζ‖ ^ 2 ≤ 2 * (1 - ‖ζ‖) := by nlinarith [norm_nonneg ζ]
  calc (1 - ‖ζ‖ ^ 2) * Complex.sphericalDeriv f ζ
      ≤ (2 * (1 - ‖ζ‖)) * (2 * M' / (1 - ‖ζ‖)) :=
        mul_le_mul h2 hsph (Complex.sphericalDeriv_nonneg f ζ) (by positivity)
    _ = 4 * M' := by field_simp [hr.ne']; ring

/-- Pole-admitting meromorphic witness for `IsNormalOnDisk`: `z ↦ 1 / z` (`OnePoint.invChart.symm`)
is meromorphic on `Metric.ball 0 1`, has a pole at `0`, and satisfies `IsNormalOnDisk`. -/
theorem isNormalOnDisk_recip :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) (Metric.ball 0 1) ∧
      OnePoint.invChart.symm (0 : ℂ) = (OnePoint.infty : OnePoint ℂ) ∧
      IsNormalOnDisk (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
  refine ⟨(OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp)).mdifferentiableOn,
    OnePoint.invChart_symm_zero, ⟨1, fun ζ hζ ↦ ?_⟩⟩
  have hrecip : (OnePoint.invChart.symm : ℂ → OnePoint ℂ) =
      fun w : ℂ ↦ Complex.recipSphere (w : OnePoint ℂ) :=
    funext fun w ↦ (Complex.recipSphere_coe w).symm
  rw [hrecip, Complex.meromorphicSphericalDeriv_recipSphere_comp,
    Complex.meromorphicSphericalDeriv_coe_comp, deriv_id'', norm_one]
  have hlt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hnonneg : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hsph : 1 / (1 + ‖ζ‖ ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [sq_nonneg ‖ζ‖]) (by positivity)
  nlinarith [sq_nonneg ‖ζ‖]

end NormalOnDisk

/-! ### 2. Rescaling Extraction and Claims 1--3 -/

section RescalingClaims

private noncomputable def rescaledPt {n : ℕ} (φ : ℝ → ℝ)
    (a w : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (m : ℕ)
    (u : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  a m + (1 / (φ ‖a m‖ : ℂ)) • (w m + (ρ m : ℂ) • u)

private lemma rescaledPt_eq_affine {n : ℕ} (φ : ℝ → ℝ)
    (a w : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (m : ℕ)
    (u : EuclideanSpace ℂ (Fin n)) :
    rescaledPt φ a w ρ m u =
      (a m + (1 / (φ ‖a m‖ : ℂ)) • w m) + ((ρ m : ℂ) / (φ ‖a m‖ : ℂ)) • u := by
  dsimp only [rescaledPt]; rw [smul_add, ← add_assoc, smul_smul, one_div_mul_eq_div]

private def IsRescalingSeq {n : ℕ} (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (a w : ℕ → EuclideanSpace ℂ (Fin n)) (w₀ : EuclideanSpace ℂ (Fin n))
    (ρ : ℕ → ℝ) (H : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  (∀ m, a m ∈ Metric.ball 0 1) ∧ Tendsto (fun m ↦ ‖a m‖) atTop (𝓝 1) ∧
    Tendsto w atTop (𝓝 w₀) ∧ (∀ m, 0 < ρ m) ∧ Tendsto ρ atTop (𝓝 0) ∧
    (∀ R > 0, ∀ᶠ m in atTop, ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      rescaledPt φ a w ρ m u ∈ Metric.ball 0 1) ∧
    Differentiable ℂ H ∧ ¬ (∃ c : ℂ, ∀ u, H u = c) ∧
    TendstoLocallyUniformlyOn (fun m u ↦ f (rescaledPt φ a w ρ m u)) H atTop Set.univ

private lemma tendstoUniformlyOn_comp_tendsto {E : Type*}
    {F : ℕ → E → ℂ} {g : E → ℂ} {K : Set E} (hunif : TendstoUniformlyOn F g atTop K)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : TendstoUniformlyOn (fun m ↦ F (σ m)) g atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    hσ.eventually (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)

private lemma tendstoLocallyUniformlyOn_comp_tendsto {E : Type*} [NormedAddCommGroup E]
    [LocallyCompactSpace E] {F : ℕ → E → ℂ} {g : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hconv : TendstoLocallyUniformlyOn F g atTop U) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) : TendstoLocallyUniformlyOn (fun m ↦ F (σ m)) g atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hconv ⊢
  exact fun K hKU hK ↦ tendstoUniformlyOn_comp_tendsto (hconv K hKU hK) hσ

private lemma exists_rescaling_limit {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasing (n := n) φ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hnot : ¬ IsPhiNormal φ f) :
    ∃ (a w : ℕ → EuclideanSpace ℂ (Fin n)) (w₀ : EuclideanSpace ℂ (Fin n))
      (ρ : ℕ → ℝ) (H : EuclideanSpace ℂ (Fin n) → ℂ), IsRescalingSeq φ f a w w₀ ρ H := by
  rw [phiNormal_iff_rescaled_normal hφ hf] at hnot; push Not at hnot
  obtain ⟨a₀, ha₀, ha₀_lim, hnot_norm⟩ := hnot
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ.1.eventually_mem_ball ha₀ ha₀_lim 1)
  let F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun t u ↦ f (a₀ (t + T₀) + (1 / (φ ‖a₀ (t + T₀)‖ : ℂ)) • u)
  have hF_diff : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1) := fun t u hu ↦ by
    have hz := hT₀ (t + T₀) (Nat.le_add_left T₀ t) u hu
    have haff : DifferentiableAt ℂ (fun v : EuclideanSpace ℂ (Fin n) ↦
        a₀ (t + T₀) + (1 / (φ ‖a₀ (t + T₀)‖ : ℂ)) • v) u :=
      (differentiableAt_id.const_smul (1 / (φ ‖a₀ (t + T₀)‖ : ℂ))).const_add _
    exact (((hf _ hz).differentiableAt (isOpen_ball.mem_nhds hz)).comp u
      haff).differentiableWithinAt
  have hF_not : ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1) :=
    (isNormalFamilyOn_iff_shift (fun t u ↦ f (a₀ t + (1 / (φ ‖a₀ t‖ : ℂ)) • u))
      (Metric.ball 0 1) T₀).not.mp hnot_norm
  obtain ⟨r, ψ, w₁, ρ₁, H, ⟨_, hr1⟩, hψ, hw₁, hρ₁_pos, hρ₁_lim, hH_diff, hH_nc, hconv₁⟩ :=
    zalcman_pang_ball (p := 0) (by norm_num) (by norm_num) hF_diff hF_not
  obtain ⟨w₀, _, σ, hσ, hw_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) r).tendsto_subseq
      (fun m ↦ mem_closedBall_zero_iff.mpr (hw₁ m).2.le)
  have hidx_lim : Tendsto (fun m ↦ ψ (σ m) + T₀) atTop atTop :=
    (tendsto_add_atTop_nat T₀).comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop)
  have hρ_lim : Tendsto (fun m ↦ ρ₁ (σ m)) atTop (𝓝 0) := hρ₁_lim.comp hσ.tendsto_atTop
  have hconv₂ : TendstoLocallyUniformlyOn
      (fun m u ↦ f (rescaledPt φ (fun k ↦ a₀ (ψ k + T₀)) w₁ ρ₁ m u)) H atTop Set.univ := by
    simpa only [F, rescaledPt, Complex.ofReal_zero, Complex.cpow_zero, div_one] using hconv₁
  refine ⟨fun m ↦ a₀ (ψ (σ m) + T₀), fun m ↦ w₁ (σ m), w₀, fun m ↦ ρ₁ (σ m), H,
    fun m ↦ ha₀ _, ha₀_lim.comp hidx_lim, hw_lim, fun m ↦ hρ₁_pos (σ m), hρ_lim, ?_,
    hH_diff, hH_nc, tendstoLocallyUniformlyOn_comp_tendsto isOpen_univ hconv₂ hσ.tendsto_atTop⟩
  intro R hR
  filter_upwards [hρ_lim.eventually (gt_mem_nhds (div_pos (sub_pos.mpr hr1) hR))] with m hm u hu
  have hρ_pos : 0 < ρ₁ (σ m) := hρ₁_pos (σ m)
  refine hT₀ (ψ (σ m) + T₀) (Nat.le_add_left T₀ _) _ (mem_ball_zero_iff.mpr ?_)
  calc ‖w₁ (σ m) + (ρ₁ (σ m) : ℂ) • u‖
      ≤ ‖w₁ (σ m)‖ + ρ₁ (σ m) * ‖u‖ := by
        simpa [norm_smul, abs_of_pos hρ_pos] using norm_add_le (w₁ (σ m)) ((ρ₁ (σ m) : ℂ) • u)
    _ < r + ρ₁ (σ m) * R := add_lt_add (hw₁ (σ m)).2
        (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hρ_pos)
    _ < r + ((1 - r) / R) * R := by linarith [mul_lt_mul_of_pos_right hm hR]
    _ = 1 := by rw [div_mul_cancel₀ _ hR.ne']; ring

private lemma tendsto_comp_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    {G : ℕ → E → ℂ} {g : E → ℂ} {K : Set E} {z : ℕ → E} {z₀ : E}
    (hunif : TendstoUniformlyOn G g atTop K) (hcont : ContinuousAt g z₀)
    (hz : Tendsto z atTop (𝓝 z₀)) (hzK : ∀ᶠ j in atTop, z j ∈ K) :
    Tendsto (fun j ↦ G j (z j)) atTop (𝓝 (g z₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp (hcont.tendsto.comp hz) (ε / 2) (half_pos hε), hzK] with j hj1 hj2 hjK
  dsimp only [Function.comp_apply] at hj2
  have hd1 : dist (G j (z j)) (g (z j)) < ε / 2 := by rw [dist_comm]; exact hj1 (z j) hjK
  exact (dist_triangle (G j (z j)) (g (z j)) (g z₀)).trans_lt (by linarith)

private lemma norm_multiPartialDeriv_le_of_weighted {k : ℕ} {φu d v C : ℝ}
    (hφu : 0 < φu) (hv : 0 ≤ v) (hbd : (1 / φu ^ k) * (d / (1 + v ^ (k + 1))) ≤ C) :
    d ≤ max C 0 * (1 + v ^ (k + 1)) * φu ^ k := by
  have h1 : d / (1 + v ^ (k + 1)) ≤ max C 0 * φu ^ k := by
    have h' := hbd.trans (le_max_left C 0)
    rwa [one_div, inv_mul_eq_div, div_le_iff₀ (pow_pos hφu k)] at h'
  linarith [(div_le_iff₀ (show (0 : ℝ) < 1 + v ^ (k + 1) by positivity)).mp h1]

private lemma norm_div_real_pow_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (m : ℕ) (w : ℂ) :
    ‖((r : ℂ) / (s : ℂ)) ^ m * w‖ = (r / s) ^ m * ‖w‖ := by
  rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs]

section FixedRescaling

variable {n k : ℕ} {φ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
  {a w : ℕ → EuclideanSpace ℂ (Fin n)} {w₀ : EuclideanSpace ℂ (Fin n)}
  {ρ : ℕ → ℝ} {H : EuclideanSpace ℂ (Fin n) → ℂ}

private lemma exists_hurwitz_subseq_and_multiPartialDeriv
    (hφ : IsSmoothlyIncreasing (n := n) φ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hs : IsRescalingSeq φ f a w w₀ ρ H) {z₀ : EuclideanSpace ℂ (Fin n)} {b : ℂ}
    (hHz₀ : H z₀ = b) :
    ∃ (τ : ℕ → ℕ) (z : ℕ → EuclideanSpace ℂ (Fin n)),
      StrictMono τ ∧ Tendsto z atTop (𝓝 z₀) ∧
      (∀ j, f (rescaledPt φ a w ρ (τ j) (z j)) = b) ∧
      (∀ j, rescaledPt φ a w ρ (τ j) (z j) ∈ Metric.ball 0 1) ∧
      Tendsto (fun j ↦ φ ‖rescaledPt φ a w ρ (τ j) (z j)‖ / φ ‖a (τ j)‖) atTop (𝓝 1) ∧
      ∀ I : Fin n → ℕ, Tendsto
        (fun j ↦ ((ρ (τ j) : ℂ) / (φ ‖a (τ j)‖ : ℂ)) ^ multiIndexOrder I *
          multiPartialDeriv I f (rescaledPt φ a w ρ (τ j) (z j)))
        atTop (𝓝 (multiPartialDeriv I H z₀)) := by
  obtain ⟨ha, ha_lim, hw_lim, _, hρ_lim, hmem, hH_diff, hH_nc, hconv⟩ := hs
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : EuclideanSpace ℂ (Fin n), H x₁ ≠ b := by
    by_contra hall; push Not at hall; exact hH_nc ⟨b, hall⟩
  let R : ℝ := max ‖z₀‖ ‖x₁‖ + 2
  have hcbR : Metric.closedBall z₀ 1 ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R := fun u hu ↦ by
    rw [mem_closedBall, dist_eq_norm] at hu; rw [mem_ball_zero_iff]
    calc ‖u‖ = ‖(u - z₀) + z₀‖ := by congr 1; abel
      _ ≤ ‖u - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < R := by dsimp [R]; linarith [le_max_left ‖z₀‖ ‖x₁‖]
  let H_seq : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m u ↦ f (rescaledPt φ a w ρ m u)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hmem R (by dsimp [R]; positivity))
  have hH_seq_diff : ∀ m, DifferentiableOn ℂ (H_seq (m + M₀)) (Metric.ball 0 R) := fun m u hu ↦ by
    let c : ℂ := (ρ (m + M₀) : ℂ) / (φ ‖a (m + M₀)‖ : ℂ)
    let p₀ : EuclideanSpace ℂ (Fin n) := a (m + M₀) + (1 / (φ ‖a (m + M₀)‖ : ℂ)) • w (m + M₀)
    rw [show H_seq (m + M₀) = fun v ↦ f (p₀ + c • v) from
      funext fun v ↦ congrArg f (rescaledPt_eq_affine φ a w ρ (m + M₀) v)]
    have hz' : p₀ + c • u ∈ Metric.ball 0 1 :=
      rescaledPt_eq_affine φ a w ρ (m + M₀) u ▸ hM₀ (m + M₀) (Nat.le_add_left M₀ m) u hu
    have haff : DifferentiableAt ℂ (fun v : EuclideanSpace ℂ (Fin n) ↦ p₀ + c • v) u :=
      (differentiableAt_id.const_smul c).const_add p₀
    exact (((hf _ hz').differentiableAt (isOpen_ball.mem_nhds hz')).comp u
      haff).differentiableWithinAt
  have hconv_shift :=
    (tendstoLocallyUniformlyOn_comp_tendsto isOpen_univ hconv (tendsto_add_atTop_nat M₀)).mono
      (subset_univ (Metric.ball 0 R))
  choose N hN using fun j : ℕ ↦ eventually_atTop.mp (hurwitz_eventually_exists_eq_domain
    isOpen_ball (convex_ball 0 R).isPreconnected hH_seq_diff hconv_shift
    (mem_ball_zero_iff.mpr (by dsimp [R]; linarith [le_max_left ‖z₀‖ ‖x₁‖])) hHz₀
    (fun hall ↦ hx₁ (hall x₁
      (mem_ball_zero_iff.mpr (by dsimp [R]; linarith [le_max_right ‖z₀‖ ‖x₁‖]))))
    (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))
  let τ₀ : ℕ → ℕ := Nat.rec (N 0) fun j prev ↦ max (prev + 1) (N (j + 1))
  have hτ₀_mono : StrictMono τ₀ :=
    strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  choose z hz_mem hz_eq using fun j : ℕ ↦ hN j (τ₀ j) (by cases j <;> simp [τ₀])
  let τ : ℕ → ℕ := fun j ↦ τ₀ j + M₀
  have hτ_mono : StrictMono τ := fun _ _ hab ↦ Nat.add_lt_add_right (hτ₀_mono hab) M₀
  have hz_lim : Tendsto z atTop (𝓝 z₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨J, fun j hj ↦ lt_trans (lt_of_lt_of_le (mem_ball.mp (hz_mem j).2)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1))) hJ⟩
  have htilde_mem : ∀ j, rescaledPt φ a w ρ (τ j) (z j) ∈ Metric.ball 0 1 :=
    fun j ↦ hM₀ (τ j) (Nat.le_add_left M₀ _) (z j) (hz_mem j).1
  have hratio : Tendsto (fun j ↦ φ ‖rescaledPt φ a w ρ (τ j) (z j)‖ / φ ‖a (τ j)‖)
      atTop (𝓝 1) := by
    have hwz : Tendsto (fun j ↦ w (τ j) + (ρ (τ j) : ℂ) • z j) atTop (𝓝 w₀) := by
      simpa using (hw_lim.comp hτ_mono.tendsto_atTop).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hρ_lim.comp hτ_mono.tendsto_atTop)).smul hz_lim)
    exact hφ.1.tendsto_ratio_along (fun j ↦ ha (τ j)) (ha_lim.comp hτ_mono.tendsto_atTop) hwz
  refine ⟨τ, z, hτ_mono, hz_lim, hz_eq, htilde_mem, hratio, fun I ↦ ?_⟩
  have hunif_cb : TendstoUniformlyOn (fun j ↦ multiPartialDeriv I (H_seq (τ j)))
      (multiPartialDeriv I H) atTop (Metric.closedBall z₀ 1) :=
    tendstoUniformlyOn_comp_tendsto ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      (tendstoLocallyUniformlyOn_multiPartialDeriv I isOpen_ball hH_seq_diff hconv_shift)
      (Metric.closedBall z₀ 1) hcbR (isCompact_closedBall z₀ 1)) hτ₀_mono.tendsto_atTop
  refine (tendsto_comp_of_tendstoUniformlyOn hunif_cb
    ((differentiable_multiPartialDeriv I hH_diff).continuous.continuousAt) hz_lim
    (hz_lim.eventually (closedBall_mem_nhds z₀ zero_lt_one))).congr fun j ↦ ?_
  have hpt := rescaledPt_eq_affine φ a w ρ (τ j) (z j)
  rw [show H_seq (τ j) = fun u ↦ f ((a (τ j) + (1 / (φ ‖a (τ j)‖ : ℂ)) • w (τ j)) +
        ((ρ (τ j) : ℂ) / (φ ‖a (τ j)‖ : ℂ)) • u) from
      funext fun u ↦ congrArg f (rescaledPt_eq_affine φ a w ρ (τ j) u),
    multiPartialDeriv_comp_affine I isOpen_ball hf _ (hpt ▸ htilde_mem j), ← hpt]

private lemma claim1_zero_multiPartialDeriv
    (hφ : IsSmoothlyIncreasing (n := n) φ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hs : IsRescalingSeq φ f a w w₀ ρ H)
    (hzero : ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z = 0 →
      ∀ I : Fin n → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < k →
        ‖multiPartialDeriv I f z‖ ≤ C)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hHz₀ : H z₀ = 0)
    {I : Fin n → ℕ} (hI1 : 1 ≤ multiIndexOrder I) (hIk : multiIndexOrder I < k) :
    multiPartialDeriv I H z₀ = 0 := by
  obtain ⟨C, hC⟩ := hzero
  obtain ⟨τ, z, hτ, _, hz_eq, htilde_mem, _, hlim⟩ :=
    exists_hurwitz_subseq_and_multiPartialDeriv hφ hf hs hHz₀
  obtain ⟨ha, _, _, hρ_pos, hρ_lim, _, _, _, _⟩ := hs
  obtain ⟨hφ0, hφ_lb⟩ := hφ.pos_lower_bound
  refine norm_eq_zero.mp (tendsto_nhds_unique (hlim I).norm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [zero_div, zero_pow (by omega : multiIndexOrder I ≠ 0)] using
        (((hρ_lim.comp hτ.tendsto_atTop).div_const (φ 0)).pow
          (multiIndexOrder I)).mul_const (max C 0))
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_))
  have hρj : 0 < ρ (τ j) := hρ_pos (τ j)
  have hφa_ge := hφ_lb ‖a (τ j)‖ ⟨norm_nonneg _, mem_ball_zero_iff.mp (ha (τ j))⟩
  have hφa_pos : 0 < φ ‖a (τ j)‖ := lt_of_lt_of_le hφ0 hφa_ge
  rw [norm_div_real_pow_mul hρj hφa_pos]
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hρj.le hφ0 hφa_ge) _)
    ((hC _ (htilde_mem j) (hz_eq j) I hI1 hIk).trans (le_max_left C 0))
    (norm_nonneg _) (by positivity)

private lemma claim2_value_multiPartialDeriv (hk : 1 ≤ k)
    (hφ : IsSmoothlyIncreasing (n := n) φ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hs : IsRescalingSeq φ f a w w₀ ρ H) {E : Finset ℂ}
    (hJ : ∀ J : Fin n → ℕ, multiIndexOrder J = k →
      ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
        (1 / φ ‖z‖ ^ k) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ (k + 1))) ≤ C)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hHz₀ : H z₀ ∈ E)
    {J : Fin n → ℕ} (hJ_ord : multiIndexOrder J = k) :
    multiPartialDeriv J H z₀ = 0 := by
  obtain ⟨C, hC⟩ := hJ J hJ_ord
  obtain ⟨τ, z, hτ, _, hz_eq, htilde_mem, hratio, hlim⟩ :=
    exists_hurwitz_subseq_and_multiPartialDeriv hφ hf hs rfl
  obtain ⟨ha, _, _, hρ_pos, hρ_lim, _, _, _, _⟩ := hs
  let M : ℝ := max C 0 * (1 + ‖H z₀‖ ^ (k + 1))
  refine norm_eq_zero.mp (tendsto_nhds_unique (hlim J).norm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [zero_pow (by omega : k ≠ 0)] using
        (((hρ_lim.comp hτ.tendsto_atTop).pow k).mul (hratio.pow k)).mul_const M)
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_))
  let u := rescaledPt φ a w ρ (τ j) (z j)
  have hfu : f u = H z₀ := hz_eq j
  have hρj : 0 < ρ (τ j) := hρ_pos (τ j)
  have hφa_pos : 0 < φ ‖a (τ j)‖ := hφ.1.1 _ ⟨norm_nonneg _, mem_ball_zero_iff.mp (ha (τ j))⟩
  have hφu_pos : 0 < φ ‖u‖ := hφ.1.1 _ ⟨norm_nonneg _, mem_ball_zero_iff.mp (htilde_mem j)⟩
  have hbd := hC u (htilde_mem j) (hfu ▸ hHz₀); rw [hfu] at hbd
  rw [hJ_ord, norm_div_real_pow_mul hρj hφa_pos]
  calc (ρ (τ j) / φ ‖a (τ j)‖) ^ k * ‖multiPartialDeriv J f u‖
      ≤ (ρ (τ j) / φ ‖a (τ j)‖) ^ k * (M * φ ‖u‖ ^ k) :=
        mul_le_mul_of_nonneg_left
          (norm_multiPartialDeriv_le_of_weighted hφu_pos (norm_nonneg _) hbd) (by positivity)
    _ = ρ (τ j) ^ k * (φ ‖u‖ / φ ‖a (τ j)‖) ^ k * M := by rw [div_pow, div_pow]; ring

private lemma claim3_higher_multiPartialDeriv (hk : 1 ≤ k)
    (hφ : IsSmoothlyIncreasing (n := n) φ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hs : IsRescalingSeq φ f a w w₀ ρ H) {E : Finset ℂ}
    (hJ : ∀ J : Fin n → ℕ, multiIndexOrder J = k →
      ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
        (1 / φ ‖z‖ ^ k) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ (k + 1))) ≤ C)
    (hL : ∀ L : Fin n → ℕ, multiIndexOrder L = k + 1 →
      ∃ J : Fin n → ℕ, multiIndexOrder J = k ∧
        ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
          ‖multiPartialDeriv L f z‖ /
            (1 + ‖multiPartialDeriv J f z‖ ^ (((k : ℝ) + 1) / k)) ≤ C)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hHz₀ : H z₀ ∈ E)
    {L : Fin n → ℕ} (hL_ord : multiIndexOrder L = k + 1) :
    multiPartialDeriv L H z₀ = 0 := by
  obtain ⟨J, hJ_ord, C₄, hC₄⟩ := hL L hL_ord
  obtain ⟨C₃, hC₃⟩ := hJ J hJ_ord
  obtain ⟨τ, z, hτ, _, hz_eq, htilde_mem, hratio, hlim⟩ :=
    exists_hurwitz_subseq_and_multiPartialDeriv hφ hf hs rfl
  obtain ⟨ha, _, _, hρ_pos, hρ_lim, _, _, _, _⟩ := hs
  obtain ⟨hφ0, hφ_lb⟩ := hφ.pos_lower_bound
  let p : ℝ := ((k : ℝ) + 1) / (k : ℝ)
  let C₄' : ℝ := max C₄ 0
  let M : ℝ := max C₃ 0 * (1 + ‖H z₀‖ ^ (k + 1))
  refine norm_eq_zero.mp (tendsto_nhds_unique (hlim L).norm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      have h1 := (((hρ_lim.comp hτ.tendsto_atTop).div_const (φ 0)).pow (k + 1)).const_mul C₄'
      have h2 := ((((hρ_lim.comp hτ.tendsto_atTop).pow (k + 1)).const_mul (C₄' * M ^ p)).mul
        (hratio.pow (k + 1)))
      simpa [zero_div, zero_pow (Nat.succ_ne_zero k)] using h1.add h2)
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_))
  let u := rescaledPt φ a w ρ (τ j) (z j)
  have hfu : f u = H z₀ := hz_eq j
  have hρj : 0 < ρ (τ j) := hρ_pos (τ j)
  have hφa_ge := hφ_lb ‖a (τ j)‖ ⟨norm_nonneg _, mem_ball_zero_iff.mp (ha (τ j))⟩
  have hφa_pos : 0 < φ ‖a (τ j)‖ := lt_of_lt_of_le hφ0 hφa_ge
  have hφu_pos : 0 < φ ‖u‖ := hφ.1.1 _ ⟨norm_nonneg _, mem_ball_zero_iff.mp (htilde_mem j)⟩
  have hbd := hC₃ u (htilde_mem j) (hfu ▸ hHz₀); rw [hfu] at hbd
  have hDJ_rpow : ‖multiPartialDeriv J f u‖ ^ p ≤ M ^ p * φ ‖u‖ ^ (k + 1) := by
    calc ‖multiPartialDeriv J f u‖ ^ p
        ≤ (M * φ ‖u‖ ^ k) ^ p := Real.rpow_le_rpow (norm_nonneg _)
            (norm_multiPartialDeriv_le_of_weighted hφu_pos (norm_nonneg _) hbd)
            (by dsimp [p]; positivity)
      _ = M ^ p * (φ ‖u‖ ^ k) ^ p :=
          Real.mul_rpow (by dsimp [M]; positivity) (pow_nonneg hφu_pos.le k)
      _ = M ^ p * φ ‖u‖ ^ (k + 1) := by
          congr 1; rw [← Real.rpow_natCast (φ ‖u‖) k, ← Real.rpow_mul hφu_pos.le,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
            show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hDL_le : ‖multiPartialDeriv L f u‖ ≤ C₄' * (1 + M ^ p * φ ‖u‖ ^ (k + 1)) := by
    have hden : 0 < 1 + ‖multiPartialDeriv J f u‖ ^ p :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg _) p)
    exact ((div_le_iff₀ hden).mp ((hC₄ u (htilde_mem j) (hfu ▸ hHz₀)).trans
      (le_max_left C₄ 0))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDJ_rpow) (le_max_right C₄ 0))
  rw [hL_ord, norm_div_real_pow_mul hρj hφa_pos]
  calc (ρ (τ j) / φ ‖a (τ j)‖) ^ (k + 1) * ‖multiPartialDeriv L f u‖
      ≤ (ρ (τ j) / φ ‖a (τ j)‖) ^ (k + 1) * (C₄' * (1 + M ^ p * φ ‖u‖ ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hDL_le (by positivity)
    _ = C₄' * (ρ (τ j) / φ ‖a (τ j)‖) ^ (k + 1) +
          C₄' * M ^ p * ρ (τ j) ^ (k + 1) * (φ ‖u‖ / φ ‖a (τ j)‖) ^ (k + 1) := by
        rw [div_pow (φ ‖u‖), mul_add, mul_one, mul_add]
        conv_lhs => rhs; rw [div_pow (ρ (τ j))]
        ring
    _ ≤ C₄' * (ρ (τ j) / φ 0) ^ (k + 1) +
          C₄' * M ^ p * ρ (τ j) ^ (k + 1) * (φ ‖u‖ / φ ‖a (τ j)‖) ^ (k + 1) := add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hρj.le hφ0 hφa_ge) _)
          (le_max_right C₄ 0)) le_rfl

end FixedRescaling

end RescalingClaims

/-! ### 3. Main $\varphi$-Normality Criteria (Theorems 1.3 and 1.4) -/

section MainTheorems

private lemma exists_nonconst_ray {n : ℕ} {H : EuclideanSpace ℂ (Fin n) → ℂ}
    (hH_diff : Differentiable ℂ H) (hH_nc : ¬ ∃ c : ℂ, ∀ u, H u = c) :
    ∃ v : EuclideanSpace ℂ (Fin n),
      Differentiable ℂ (fun μ : ℂ ↦ H (μ • v)) ∧ ¬ (∃ c : ℂ, ∀ μ : ℂ, H (μ • v) = c) := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ (Fin n), H v ≠ H 0 := by
    by_contra hall; push Not at hall; exact hH_nc ⟨H 0, hall⟩
  exact ⟨v, hH_diff.comp (differentiable_id.smul_const v), fun ⟨c, hc⟩ ↦
    hv (by simpa using (hc 1).trans (hc 0).symm)⟩

/-- Three-value `φ`-normality criterion (Zhu--Zhou--Yang): if `k ≥ 1`, `φ` is smoothly increasing
on `[0, 1)`, `f` is holomorphic on `Metric.ball 0 1 ⊆ ℂⁿ` with bounded order-`1, ..., k - 1`
partial derivatives on `f⁻¹(0)`, and `(1 / φ ‖z‖ ^ k) * ‖D^J f z‖ / (1 + ‖f z‖ ^ (k + 1))` is
bounded on `f⁻¹(E)` for a three-element set `E ⊂ ℂ` and all `|J| = k`, then `f` is `φ`-normal. -/
theorem phiNormal_of_three_values {n k : ℕ} (hk : 1 ≤ k) {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasing (n := n) φ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hzero : ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z = 0 →
      ∀ I : Fin n → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < k →
        ‖multiPartialDeriv I f z‖ ≤ C)
    {E : Finset ℂ} (hE : E.card = 3)
    (hJ : ∀ J : Fin n → ℕ, multiIndexOrder J = k →
      ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
        (1 / φ ‖z‖ ^ k) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ (k + 1))) ≤ C) :
    IsPhiNormal φ f := by
  by_contra hnot
  obtain ⟨_, _, _, _, H, hs⟩ := exists_rescaling_limit hφ hf hnot
  have hH_diff := hs.2.2.2.2.2.2.1
  obtain ⟨v, hg_diff, hg_nc⟩ := exists_nonconst_ray hH_diff hs.2.2.2.2.2.2.2.1
  obtain ⟨b₁, b₂, b₃, h12, h13, h23, hE_eq⟩ := Finset.card_eq_three.mp hE
  refine not_entire_three_values_deriv_zero hg_diff hg_nc hk h12 h13 h23 ?_ ?_
  · exact fun μ hμ m hm1 hmk ↦ iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero isOpen_univ
      hH_diff.differentiableOn (mem_univ _) m fun I hI ↦
        claim1_zero_multiPartialDeriv hφ hf hs hzero hμ (hI.symm ▸ hm1) (hI.symm ▸ hmk)
  · intro μ hμ
    have hmemE : H (μ • v) ∈ E := by rw [hE_eq]; rcases hμ with h | h | h <;> simp [h]
    exact iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero isOpen_univ
      hH_diff.differentiableOn (mem_univ _) k fun J hJ_ord ↦
        claim2_value_multiPartialDeriv hk hφ hf hs hJ hmemE hJ_ord

/-- Two-value `φ`-normality criterion: if `k ≥ 1`, `φ` is smoothly increasing on `[0, 1)`, `f` is
holomorphic on `Metric.ball 0 1 ⊆ ℂⁿ` with bounded order-`1, ..., k - 1` partial derivatives on
`f⁻¹(0)`, and on `f⁻¹(E)` for a two-element set `E ⊂ ℂ` both the weighted order-`k` partial
derivative bound and the relative order-`(k + 1)` bound hold, then `f` is `φ`-normal. -/
theorem phiNormal_of_two_values {n k : ℕ} (hk : 1 ≤ k) {φ : ℝ → ℝ}
    (hφ : IsSmoothlyIncreasing (n := n) φ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hzero : ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z = 0 →
      ∀ I : Fin n → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < k →
        ‖multiPartialDeriv I f z‖ ≤ C)
    {E : Finset ℂ} (hE : E.card = 2)
    (hJ : ∀ J : Fin n → ℕ, multiIndexOrder J = k →
      ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
        (1 / φ ‖z‖ ^ k) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ (k + 1))) ≤ C)
    (hL : ∀ L : Fin n → ℕ, multiIndexOrder L = k + 1 →
      ∃ J : Fin n → ℕ, multiIndexOrder J = k ∧
        ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
          ‖multiPartialDeriv L f z‖ /
            (1 + ‖multiPartialDeriv J f z‖ ^ (((k : ℝ) + 1) / k)) ≤ C) :
    IsPhiNormal φ f := by
  by_contra hnot
  obtain ⟨_, _, _, _, H, hs⟩ := exists_rescaling_limit hφ hf hnot
  have hH_diff := hs.2.2.2.2.2.2.1
  obtain ⟨v, hg_diff, hg_nc⟩ := exists_nonconst_ray hH_diff hs.2.2.2.2.2.2.2.1
  obtain ⟨b₁, b₂, h12, hE_eq⟩ := Finset.card_eq_two.mp hE
  refine not_entire_two_values_deriv_double_zero hg_diff hg_nc hk h12 ?_ ?_
  · exact fun μ hμ m hm1 hmk ↦ iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero isOpen_univ
      hH_diff.differentiableOn (mem_univ _) m fun I hI ↦
        claim1_zero_multiPartialDeriv hφ hf hs hzero hμ (hI.symm ▸ hm1) (hI.symm ▸ hmk)
  · intro μ hμ
    have hmemE : H (μ • v) ∈ E := by rw [hE_eq]; rcases hμ with h | h <;> simp [h]
    exact ⟨iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero isOpen_univ
        hH_diff.differentiableOn (mem_univ _) k fun J hJ_ord ↦
          claim2_value_multiPartialDeriv hk hφ hf hs hJ hmemE hJ_ord,
      iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero isOpen_univ
        hH_diff.differentiableOn (mem_univ _) (k + 1) fun L hL_ord ↦
          claim3_higher_multiPartialDeriv hk hφ hf hs hJ hL hmemE hL_ord⟩

end MainTheorems

/-! ### 4. Monotonicity Counterexample and Intended-Domain Non-Vacuity Witnesses -/

section CounterexampleAndWitness

private lemma isSmoothlyIncreasingLiteral_of_eq_inv_one_sub_sq {n : ℕ} {φ : ℝ → ℝ}
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r)
    (htail : ∀ r ∈ Set.Ico (1 / 2 : ℝ) 1, φ r = 1 / (1 - r) ^ 2) :
    IsSmoothlyIncreasingLiteral (n := n) φ := by
  refine ⟨hpos, ?_, ?_⟩
  · have hsub0 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_id (x := 𝓝 (1 : ℝ))).mono_left nhdsWithin_le_nhds)
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0
        (eventually_nhdsWithin_of_forall fun _ hr ↦ sub_pos.mpr hr)
    refine (tendsto_inv_nhdsGT_zero.comp hsub).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    dsimp only [Function.comp_apply]; rw [htail r ⟨hr.1.le, hr.2⟩]
    field_simp [(sub_pos.mpr hr.2).ne']
  · intro a ha ha_lim K hK
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
    let M : ℝ := max M₀ 0
    have hδ_lim : Tendsto (fun t ↦ 1 - ‖a t‖) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
    have h2_lim : Tendsto (fun t ↦ (1 - ‖a t‖) * M) atTop (𝓝 0) := by simpa using hδ_lim.mul_const M
    have h3_lim : Tendsto (fun t ↦ 6 * M * (1 - ‖a t‖)) atTop (𝓝 0) := by
      simpa using hδ_lim.const_mul (6 * M)
    filter_upwards [ha_lim.eventually (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      h2_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      h3_lim.eventually (Iio_mem_nhds hε)] with t ht1 ht2 ht3 w hw
    have hwM : ‖w‖ ≤ M := (mem_closedBall_zero_iff.mp (hM₀ hw)).trans (le_max_left M₀ 0)
    have hr1 : ‖a t‖ < 1 := mem_ball_zero_iff.mp (ha t)
    set δ : ℝ := 1 - ‖a t‖ with hδ
    have hδ_pos : 0 < δ := sub_pos.mpr hr1
    have hφa : φ ‖a t‖ = 1 / δ ^ 2 := htail ‖a t‖ ⟨by linarith, hr1⟩
    let z : EuclideanSpace ℂ (Fin n) := a t + (1 / (φ ‖a t‖ : ℂ)) • w
    have hdiff_le : |‖z‖ - ‖a t‖| ≤ δ ^ 2 * M := by
      have htri : |‖z‖ - ‖a t‖| ≤ ‖(1 / (φ ‖a t‖ : ℂ)) • w‖ := by
        simpa [z, add_sub_cancel_left] using abs_norm_sub_norm_le z (a t)
      rw [norm_smul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < φ ‖a t‖ by rw [hφa]; positivity), hφa, one_div, inv_inv] at htri
      exact htri.trans (mul_le_mul_of_nonneg_left hwM (sq_nonneg δ))
    have hdiff_abs := abs_le.mp hdiff_le
    have hsqM : δ ^ 2 * M ≤ δ / 8 := by nlinarith
    have hz_lt : ‖z‖ < 1 := by linarith
    have hφz : φ ‖z‖ = 1 / (1 - ‖z‖) ^ 2 := htail ‖z‖ ⟨by linarith, hz_lt⟩
    let u : ℝ := (1 - ‖z‖) / δ
    have hu_sub : |u - 1| ≤ δ * M := by
      rw [show u - 1 = (‖a t‖ - ‖z‖) / δ by dsimp [u, δ]; field_simp [hδ_pos.ne']; ring,
        abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos, abs_sub_comm]; nlinarith
    have hu_bounds := abs_le.mp hu_sub
    have hu_pos : 0 < u := by linarith
    rw [Real.dist_eq, show φ ‖z‖ / φ ‖a t‖ = (u⁻¹) ^ 2 by
        rw [hφz, hφa]; dsimp [u]; field_simp [hδ_pos.ne', (sub_pos.mpr hz_lt).ne'],
      show |1 - (u⁻¹) ^ 2| = |u - 1| * |u + 1| / u ^ 2 by
        rw [show 1 - (u⁻¹) ^ 2 = (u - 1) * (u + 1) / u ^ 2 by field_simp [hu_pos.ne']; ring,
          abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]]
    have hM_nn : 0 ≤ M := le_max_right M₀ 0
    have hnum : |u - 1| * |u + 1| ≤ δ * M * 3 :=
      mul_le_mul hu_sub (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _) (by positivity)
    have hden : 1 / 2 ≤ u ^ 2 := by nlinarith
    exact lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_pos hu_pos)).mpr (by nlinarith)) ht3

/-- Counterexample showing that monotonicity of `φ` on `[0, 1)` cannot be omitted from the
rescaling characterization or the two- and three-value `φ`-normality criteria: the weight
`φ(r) = 1` at `r = 0`, `r` on `(0, 1/2)`, and `1 / (1 - r)^2` on `[1/2, 1)` satisfies
`IsSmoothlyIncreasingLiteral (n := 1) φ`, and `f(z) = 4 z_0` satisfies rescaled normality for every
boundary sequence as well as all derivative bounds (with `k = 1` and nonempty preimages of `0` and
`E`), yet `f` is not `φ`-normal. -/
theorem counterexample_unmonotone_phi_normal :
    ∃ (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin 1) → ℂ) (E₂ E₃ : Finset ℂ),
      IsSmoothlyIncreasingLiteral (n := 1) φ ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ a : ℕ → EuclideanSpace ℂ (Fin 1),
        (∀ t, a t ∈ Metric.ball 0 1) → Tendsto (fun t ↦ ‖a t‖) atTop (𝓝 1) →
        Complex.IsNormalFamilyOn (fun t w ↦ f (a t + (1 / (φ ‖a t‖ : ℂ)) • w))
          (Metric.ball 0 1)) ∧
      E₂.card = 2 ∧ E₃.card = 3 ∧ E₂ ⊆ E₃ ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1, f z = 0) ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1, f z ∈ E₂) ∧
      (∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z = 0 →
        ∀ I : Fin 1 → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < 1 →
          ‖multiPartialDeriv I f z‖ ≤ C) ∧
      (∀ J : Fin 1 → ℕ, multiIndexOrder J = 1 →
        ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E₃ →
          (1 / φ ‖z‖ ^ 1) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ 2)) ≤ C) ∧
      (∀ L : Fin 1 → ℕ, multiIndexOrder L = 2 →
        ∃ J : Fin 1 → ℕ, multiIndexOrder J = 1 ∧
          ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E₂ →
            ‖multiPartialDeriv L f z‖ /
              (1 + ‖multiPartialDeriv J f z‖ ^ (((1 : ℝ) + 1) / 1)) ≤ C) ∧
      ¬ IsPhiNormal φ f := by
  let φ : ℝ → ℝ := fun r ↦ if r = 0 then 1 else if r < 1 / 2 then r else 1 / (1 - r) ^ 2
  let f : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ 4 * z 0
  let E₂ : Finset ℂ := {2, 3}; let E₃ : Finset ℂ := {2, 3, 7 / 2}
  have hφ_lit : IsSmoothlyIncreasingLiteral (n := 1) φ :=
    isSmoothlyIncreasingLiteral_of_eq_inv_one_sub_sq
      (fun r hr ↦ by
        dsimp [φ]; split_ifs with h0
        · exact zero_lt_one
        · exact lt_of_le_of_ne hr.1 (Ne.symm h0)
        · exact div_pos zero_lt_one (sq_pos_of_pos (sub_pos.mpr hr.2)))
      (fun r hr ↦ by dsimp [φ]; split_ifs <;> linarith [hr.1])
  have hf_fderiv : ∀ z, HasFDerivAt f ((4 : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)) z :=
    fun z ↦ (show f = ⇑((4 : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)) by
      funext u; simp [f]) ▸ ContinuousLinearMap.hasFDerivAt _
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun z _ ↦ (hf_fderiv z).differentiableAt.differentiableWithinAt
  have hpd0 : partialDerivE 0 f = fun _ ↦ (4 : ℂ) :=
    funext fun z ↦ by simp [partialDerivE_def, (hf_fderiv z).fderiv]
  refine ⟨φ, f, E₂, E₃, hφ_lit, hf_diff, ?_, Finset.card_pair (by norm_num),
    (by rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]),
    (by intro x hx; simp only [E₂, E₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto),
    ⟨0, mem_ball_self zero_lt_one, by simp [f]⟩,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℂ), (by rw [mem_ball_zero_iff]; simp; norm_num),
      (by simp [f, E₂]; norm_num)⟩,
    ⟨0, fun _ _ _ _ h1 h2 ↦ by omega⟩, ?_, ?_, ?_⟩
  · intro a ha ha_lim
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ_lit.eventually_mem_ball ha ha_lim 1)
    rw [isNormalFamilyOn_iff_shift _ _ T₀]
    have hF_diff : ∀ t, DifferentiableOn ℂ
        (fun w ↦ f (a (t + T₀) + (1 / (φ ‖a (t + T₀)‖ : ℂ)) • w)) (Metric.ball 0 1) :=
      fun t w _ ↦ ((hf_fderiv _).differentiableAt.comp w
        ((differentiableAt_id.const_smul (1 / (φ ‖a (t + T₀)‖ : ℂ))).const_add
          _)).differentiableWithinAt
    refine Complex.isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
      (convex_ball 0 1).isPreconnected hF_diff
      (sphericalDeriv_bounded_of_norm_bounded (M := 4) hF_diff fun t w hw ↦ ?_)
    have hnorm0 := (PiLp.norm_apply_le _ (0 : Fin 1)).trans
      (mem_ball_zero_iff.mp (hT₀ (t + T₀) (Nat.le_add_left T₀ t) w hw)).le
    dsimp only [f]; rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  · intro J hJ_ord
    have hJeq : J = Pi.single 0 1 := by ext i; fin_cases i; simpa [multiIndexOrder_def] using hJ_ord
    refine ⟨4, fun z hz hfz ↦ ?_⟩
    have hfz_ge : 2 ≤ ‖f z‖ := by
      simp only [E₃, Finset.mem_insert, Finset.mem_singleton] at hfz
      rcases hfz with h | h | h <;> rw [h] <;> norm_num
    have hz_ge : 1 / 2 ≤ ‖z‖ := by
      have h0 : ‖f z‖ ≤ 4 * ‖z‖ := by
        simpa [f, norm_mul] using
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z 0) (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have hφ_ge : 1 ≤ φ ‖z‖ := by
      rw [show φ ‖z‖ = 1 / (1 - ‖z‖) ^ 2 by dsimp only [φ]; split_ifs <;> linarith,
        one_le_div (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)))]
      nlinarith [mem_ball_zero_iff.mp hz]
    rw [show ‖multiPartialDeriv J f z‖ = 4 by rw [hJeq, multiPartialDeriv_single, hpd0]; norm_num,
      pow_one]
    exact (mul_le_mul (div_le_one_of_le₀ hφ_ge (by linarith))
      (div_le_self (by norm_num) (by nlinarith [sq_nonneg ‖f z‖])) (by positivity)
      zero_le_one).trans_eq (one_mul 4)
  · intro L hL_ord
    have hLeq : L = Pi.single 0 1 + Pi.single 0 1 := by
      ext i; fin_cases i; simp [show L 0 = 2 by simpa [multiIndexOrder_def] using hL_ord]
    refine ⟨Pi.single 0 1, by simp, 0, fun z hz _ ↦ ?_⟩
    rw [hLeq, multiPartialDeriv_add_single _ _ isOpen_ball hf_diff hz, multiPartialDeriv_single,
      hpd0, partialDerivE_const]; simp
  · rintro ⟨_, M, hM⟩
    obtain ⟨m, hm⟩ := exists_nat_gt M
    let r : ℝ := 1 / ((m : ℝ) + 3)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le : r ≤ 1 / 3 := by
      dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    let z : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (r : ℂ)
    have hz_norm : ‖z‖ = r := by simp [z, abs_of_pos hr_pos]
    have hfderiv_ge : 4 ≤ ‖fderiv ℂ f z‖ := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℂ f z) (EuclideanSpace.single 0 (1 : ℂ))
      rw [show ‖fderiv ℂ f z (EuclideanSpace.single 0 (1 : ℂ))‖ = 4 by
        rw [(hf_fderiv z).fderiv]; simp] at h1
      simpa using h1
    have hsph_ge : 1 ≤ Complex.sphericalDeriv f z := by
      rw [Complex.sphericalDeriv_def, one_le_div (by positivity),
        show ‖f z‖ = 4 * r by simp [f, z, abs_of_pos hr_pos]]; nlinarith
    have hquot : ((m : ℝ) + 3) ≤ Complex.sphericalDeriv f z / φ ‖z‖ := by
      rw [show φ ‖z‖ = r by rw [hz_norm]; dsimp only [φ]; split_ifs <;> linarith,
        le_div_iff₀ hr_pos]
      have hmul : ((m : ℝ) + 3) * r = 1 := by dsimp [r]; field_simp
      linarith
    linarith [hM z (mem_ball_zero_iff.mpr (by linarith))]

private lemma intendedWitness_isSmoothlyIncreasing :
    IsSmoothlyIncreasing (n := 2) (fun r : ℝ ↦ 1 / (1 - r) ^ 2) :=
  ⟨isSmoothlyIncreasingLiteral_of_eq_inv_one_sub_sq
    (fun _ hr ↦ div_pos zero_lt_one (sq_pos_of_pos (sub_pos.mpr hr.2))) (fun _ _ ↦ rfl),
    fun _ hr₁ _ hr₂ hle ↦ one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hr₂.2))
      (sq_le_sq' (by linarith [hr₁.2, hr₂.2]) (by linarith))⟩

private lemma hasFDerivAt_proj0 (z : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0)
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) z :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).hasFDerivAt

private lemma hasFDerivAt_intendedWitness (z : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2)
      ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) z := by
  simpa [smul_smul, mul_comm] using (hasFDerivAt_proj0 z).pow 2

private lemma intendedWitness_differentiableOn :
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z 0) ^ 2) (Metric.ball 0 1) :=
  fun z _ ↦ (hasFDerivAt_intendedWitness z).differentiableAt.differentiableWithinAt

private lemma partialDerivE_zero_intendedWitness :
    partialDerivE 0 (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z 0) ^ 2) = fun z ↦ 2 * z 0 :=
  funext fun z ↦ by simp [partialDerivE_def, (hasFDerivAt_intendedWitness z).fderiv]

private lemma partialDerivE_one_intendedWitness :
    partialDerivE 1 (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z 0) ^ 2) = fun _ ↦ 0 :=
  funext fun z ↦ by simp [partialDerivE_def, (hasFDerivAt_intendedWitness z).fderiv]

private lemma partialDerivE_zero_zero_intendedWitness :
    partialDerivE 0 (partialDerivE 0 (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z 0) ^ 2)) =
      fun _ ↦ 2 :=
  funext fun z ↦ by
    rw [partialDerivE_zero_intendedWitness]
    have hfd : fderiv ℂ (fun w : EuclideanSpace ℂ (Fin 2) ↦ 2 * w 0) z =
        (2 : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) :=
      ((hasFDerivAt_proj0 z).const_mul 2).fderiv
    simp [partialDerivE_def, hfd]

private lemma intendedWitness_zero_deriv_bound :
    ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z = 0 →
      ∀ I : Fin 2 → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < 2 →
        ‖multiPartialDeriv I (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z‖ ≤ C := by
  refine ⟨0, fun z _ hfz I hI1 hI2 ↦ ?_⟩
  have hz0 : z 0 = 0 := eq_zero_of_pow_eq_zero hfz
  have hsum : I 0 + I 1 = 1 := by
    simpa [multiIndexOrder_def, Fin.sum_univ_two] using (by omega : multiIndexOrder I = 1)
  rw [multiPartialDeriv_fin_two]
  rcases (by omega : (I 0 = 1 ∧ I 1 = 0) ∨ (I 0 = 0 ∧ I 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [h0, h1, partialDerivE_zero_intendedWitness, partialDerivE_one_intendedWitness, hz0]

private lemma intendedWitness_second_deriv_norm_le {J : Fin 2 → ℕ}
    (hJ_ord : multiIndexOrder J = 2) (z : EuclideanSpace ℂ (Fin 2)) :
    ‖multiPartialDeriv J (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z‖ ≤ 2 := by
  have hsum : J 0 + J 1 = 2 := by simpa [multiIndexOrder_def, Fin.sum_univ_two] using hJ_ord
  have hpd_const : ∀ (j : Fin 2) (c : ℂ),
      partialDerivE j (fun _ : EuclideanSpace ℂ (Fin 2) ↦ c) = fun _ ↦ 0 :=
    fun j c ↦ funext (partialDerivE_const j c)
  rw [multiPartialDeriv_fin_two]
  rcases (by omega : (J 0 = 2 ∧ J 1 = 0) ∨ (J 0 = 1 ∧ J 1 = 1) ∨ (J 0 = 0 ∧ J 1 = 2)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [h0, h1, partialDerivE_zero_zero_intendedWitness,
      partialDerivE_one_intendedWitness, hpd_const]

private lemma intendedWitness_weighted_second_deriv_bound (E : Finset ℂ) :
    ∀ J : Fin 2 → ℕ, multiIndexOrder J = 2 →
      ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z ∈ E →
        (1 / (1 / (1 - ‖z‖) ^ 2) ^ 2) *
          (‖multiPartialDeriv J (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z‖ /
            (1 + ‖(fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z‖ ^ 3)) ≤ C := by
  intro J hJ_ord
  refine ⟨2, fun z hz _ ↦ ?_⟩
  have hφ_ge : 1 ≤ 1 / (1 - ‖z‖) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)))]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  exact (mul_le_mul (div_le_one_of_le₀ (one_le_pow₀ hφ_ge) (by positivity))
    ((div_le_self (norm_nonneg _)
      (by linarith [pow_nonneg (norm_nonneg ((z 0) ^ 2)) 3])).trans
      (intendedWitness_second_deriv_norm_le hJ_ord z))
    (by positivity) zero_le_one).trans_eq (one_mul 2)

private lemma intendedWitness_higher_deriv_bound (E : Finset ℂ) :
    ∀ L : Fin 2 → ℕ, multiIndexOrder L = 3 →
      ∃ J : Fin 2 → ℕ, multiIndexOrder J = 2 ∧
        ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z ∈ E →
          ‖multiPartialDeriv L (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z‖ /
            (1 + ‖multiPartialDeriv J (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z‖ ^
              (((2 : ℝ) + 1) / 2)) ≤ C := by
  intro L hL_ord
  have hsum : L 0 + L 1 = 3 := by simpa [multiIndexOrder_def, Fin.sum_univ_two] using hL_ord
  have hpd_const : ∀ (j : Fin 2) (c : ℂ),
      partialDerivE j (fun _ : EuclideanSpace ℂ (Fin 2) ↦ c) = fun _ ↦ 0 :=
    fun j c ↦ funext (partialDerivE_const j c)
  refine ⟨Pi.single 0 2, by simp, 0, fun z _ _ ↦ ?_⟩
  have hDL : multiPartialDeriv L (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0) ^ 2) z = 0 := by
    rw [multiPartialDeriv_fin_two]
    rcases (by omega : (L 0 = 3 ∧ L 1 = 0) ∨ (L 0 = 2 ∧ L 1 = 1) ∨
        (L 0 = 1 ∧ L 1 = 2) ∨ (L 0 = 0 ∧ L 1 = 3)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1, partialDerivE_zero_zero_intendedWitness,
        partialDerivE_one_intendedWitness, hpd_const]
  simp [hDL]

private lemma witnessPoint_mem_ball :
    EuclideanSpace.single 0 (1 / 2 : ℂ) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_ball_zero_iff]; simp; norm_num

private lemma intendedWitness_mem_finset {E : Finset ℂ} (h14 : (1 / 4 : ℂ) ∈ E) :
    (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z 0) ^ 2)
      (EuclideanSpace.single 0 (1 / 2 : ℂ)) ∈ E := by
  convert h14 using 2
  norm_num

/-- Non-degenerate intended-domain witness in `ℂ²` showing that all hypotheses of
`phiNormal_of_two_values` (with `k = 2`, `φ(r) = 1 / (1 - r)^2`, `f(z) = (z 0)^2`, and
`E = {1/4, 9/16}`) hold jointly with nonempty `f⁻¹(0)` and `f⁻¹(E)`, yielding `IsPhiNormal φ f`. -/
theorem exists_intended_domain_phiNormal_two_values :
    ∃ (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin 2) → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing (n := 2) φ ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, f z = 0) ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, f z ∈ E) ∧
      E.card = 2 ∧
      (∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z = 0 →
        ∀ I : Fin 2 → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < 2 →
          ‖multiPartialDeriv I f z‖ ≤ C) ∧
      (∀ J : Fin 2 → ℕ, multiIndexOrder J = 2 →
        ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
          (1 / φ ‖z‖ ^ 2) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ 3)) ≤ C) ∧
      (∀ L : Fin 2 → ℕ, multiIndexOrder L = 3 →
        ∃ J : Fin 2 → ℕ, multiIndexOrder J = 2 ∧
          ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
            ‖multiPartialDeriv L f z‖ /
              (1 + ‖multiPartialDeriv J f z‖ ^ (((2 : ℝ) + 1) / 2)) ≤ C) ∧
      IsPhiNormal φ f := by
  let φ : ℝ → ℝ := fun r ↦ 1 / (1 - r) ^ 2
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ (z 0) ^ 2
  let E : Finset ℂ := {1 / 4, 9 / 16}
  have hE_card : E.card = 2 := Finset.card_pair (by norm_num)
  exact ⟨φ, f, E, intendedWitness_isSmoothlyIncreasing, intendedWitness_differentiableOn,
    ⟨0, mem_ball_self zero_lt_one, by simp [f]⟩,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℂ), witnessPoint_mem_ball,
      intendedWitness_mem_finset (by simp [E])⟩,
    hE_card, intendedWitness_zero_deriv_bound, intendedWitness_weighted_second_deriv_bound E,
    intendedWitness_higher_deriv_bound E,
    phiNormal_of_two_values (by norm_num : 1 ≤ 2) intendedWitness_isSmoothlyIncreasing
      intendedWitness_differentiableOn intendedWitness_zero_deriv_bound hE_card
      (intendedWitness_weighted_second_deriv_bound E) (intendedWitness_higher_deriv_bound E)⟩

/-- Non-degenerate intended-domain witness in `ℂ²` showing that all hypotheses of
`phiNormal_of_three_values` (with `k = 2`, `φ(r) = 1 / (1 - r)^2`, `f(z) = (z 0)^2`, and
`E = {1/4, 9/16, 1/2}`) hold jointly with nonempty `f⁻¹(0)` and `f⁻¹(E)`, yielding
`IsPhiNormal φ f`. -/
theorem exists_intended_domain_phiNormal_three_values :
    ∃ (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin 2) → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing (n := 2) φ ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, f z = 0) ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, f z ∈ E) ∧
      E.card = 3 ∧
      (∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z = 0 →
        ∀ I : Fin 2 → ℕ, 1 ≤ multiIndexOrder I → multiIndexOrder I < 2 →
          ‖multiPartialDeriv I f z‖ ≤ C) ∧
      (∀ J : Fin 2 → ℕ, multiIndexOrder J = 2 →
        ∃ C : ℝ, ∀ z ∈ Metric.ball 0 1, f z ∈ E →
          (1 / φ ‖z‖ ^ 2) * (‖multiPartialDeriv J f z‖ / (1 + ‖f z‖ ^ 3)) ≤ C) ∧
      IsPhiNormal φ f := by
  let φ : ℝ → ℝ := fun r ↦ 1 / (1 - r) ^ 2
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ (z 0) ^ 2
  let E : Finset ℂ := {1 / 4, 9 / 16, 1 / 2}
  have h12 : (1 / 4 : ℂ) ≠ 9 / 16 := by norm_num
  have h13 : (1 / 4 : ℂ) ≠ 1 / 2 := by norm_num
  have h23 : (9 / 16 : ℂ) ≠ 1 / 2 := by norm_num
  have hE_card : E.card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨1 / 4, 9 / 16, 1 / 2, h12, h13, h23, rfl⟩
  exact ⟨φ, f, E, intendedWitness_isSmoothlyIncreasing, intendedWitness_differentiableOn,
    ⟨0, mem_ball_self zero_lt_one, by simp [f]⟩,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℂ), witnessPoint_mem_ball,
      intendedWitness_mem_finset (by simp [E])⟩,
    hE_card, intendedWitness_zero_deriv_bound, intendedWitness_weighted_second_deriv_bound E,
    phiNormal_of_three_values (by norm_num : 1 ≤ 2) intendedWitness_isSmoothlyIncreasing
      intendedWitness_differentiableOn intendedWitness_zero_deriv_bound hE_card
      (intendedWitness_weighted_second_deriv_bound E)⟩

end CounterexampleAndWitness

end Papers.arxiv_2606_24209
