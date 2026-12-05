module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2608_22640.MonodKinetics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Vertical Steady-State Nutrient Profile and Parameter Monotonicity

One-dimensional vertical steady-state boundary-value theory for an expanding bacterial colony on an
agar substrate (`arXiv:2608.22640v1`). Covers pressure elimination, linear substrate transport,
existence, uniqueness, `C^∞` colony regularity, first-integral identities, strict spatial
monotonicity, endpoint bounds, and strict comparative statics with respect to agar thickness `a`
and colony height `h`.

## Main declarations

* **Steady-state BVP and model reduction**: `IsVerticalSteadySol`, `isVerticalSteadySol_def`,
  `IsVerticalSteadySol.{continuousOn, nonneg, contDiffOn_agar, deriv2_agar, contDiffOn_colony,
  deriv2_colony, deriv_derivWithin_colony, flux_jump, at_neg_agar, derivWithin_at_height, congr,
  agar_eq, derivWithin_agar, derivWithin_colony_zero, neg_derivWithin_eq_integral,
  integral_monodRate_eq, pressure_elim, sq_derivWithin_colony, contDiffOn_infty_colony,
  strictAntiOn_colony, strictAntiOn, strictMonoOn_derivWithin, bounds}`.
* **Existence, uniqueness, and canonical profile**: `isVerticalSteadySol_unique`,
  `existsUnique_isVerticalSteadySol`, `verticalSteadySol`, `verticalSteadySol_spec`,
  `verticalSteadySol_eq`, `continuous_verticalSteadySol`, `verticalSteadySol_at_neg_agar`,
  `verticalSteadySol_agar_eq`, `derivWithin_verticalSteadySol_agar`,
  `contDiffOn_verticalSteadySol_colony`, `hasDerivWithinAt_verticalSteadySol_colony`,
  `hasDerivAt_verticalSteadySol_colony`, `deriv_verticalSteadySol_colony`,
  `deriv2_verticalSteadySol_colony`, `derivWithin_verticalSteadySol_colony_zero`,
  `derivWithin_verticalSteadySol_at_height`, `neg_derivWithin_verticalSteadySol_eq_integral`,
  `integral_monodRate_verticalSteadySol`, `strictAntiOn_verticalSteadySol_colony`,
  `strictAntiOn_verticalSteadySol`, `strictMonoOn_derivWithin_verticalSteadySol`,
  `derivWithin_verticalSteadySol_neg`, `derivWithin_verticalSteadySol_nonpos`,
  `verticalSteadySol_bounds`, `verticalSteadySol_pos`, `verticalSteadySol_lt_c₀`,
  `verticalSteadySol_le_c₀`, `sq_derivWithin_verticalSteadySol`,
  `derivWithin_verticalSteadySol_eq_neg_sqrt`.
* **Comparative statics in agar thickness and colony height**: `verticalSteadySol_strictAnti_agar`,
  `derivWithin_verticalSteadySol_agar_strictMono_agar`,
  `derivWithin_verticalSteadySol_colony_strictMono_agar`, `verticalSteadySol_strictAnti_height`,
  `derivWithin_verticalSteadySol_agar_strictAnti_height`,
  `derivWithin_verticalSteadySol_colony_strictAnti_height`,
  `verticalSteadySol_at_height_strictAnti`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 3.1 (`\label{simplification-h}`, lines 1322–1369, 1565–1576): `IsVerticalSteadySol`,
    pressure elimination, and linear agar reduction.
  - Section 3.3 (`\label{p:1Dc}`,
    lines 1594–1660, 2071–2080, 2475–2479): existence, uniqueness, `verticalSteadySol`, smoothness,
    strict monotonicity, bounds, and first-integral identity.
  - Section 3.3 (`\label{p:ah}`, lines 1675–1959): strict monotonicity of `verticalSteadySol` and
    its derivatives in agar thickness `a` and colony height `h`.

## Source discrepancies

None.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2608_22640

/-! ### Calculus helpers on compact intervals -/

private lemma c2_hasDerivWithinAt {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) {z : ℝ} (hz : z ∈ Icc α β) :
    HasDerivWithinAt f (derivWithin f (Icc α β) z) (Icc α β) z :=
  (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hαβ)).mp
    (show ContDiffOn ℝ (1 + 1) f (Icc α β) from hf)).1 z hz).hasDerivWithinAt

private lemma c2_contDiffOn_derivWithin {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) : ContDiffOn ℝ 1 (derivWithin f (Icc α β)) (Icc α β) :=
  hf.derivWithin (uniqueDiffOn_Icc hαβ) (by norm_num)

private lemma c2_continuousOn_derivWithin {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) : ContinuousOn (derivWithin f (Icc α β)) (Icc α β) :=
  (c2_contDiffOn_derivWithin hαβ hf).continuousOn

private lemma c2_hasDerivAt_of_mem_Ioo {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) {z : ℝ} (hz : z ∈ Ioo α β) :
    HasDerivAt f (derivWithin f (Icc α β) z) z :=
  (c2_hasDerivWithinAt hαβ hf (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

private lemma c2_hasDerivAt_derivWithin_of_mem_Ioo {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) {z : ℝ} (hz : z ∈ Ioo α β) :
    HasDerivAt (derivWithin f (Icc α β)) (deriv (deriv f) z) z := by
  have hg_diff : DifferentiableOn ℝ (derivWithin f (Icc α β)) (Icc α β) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hαβ)).mp
      (c2_contDiffOn_derivWithin hαβ hf)).1
  have hd : HasDerivAt (derivWithin f (Icc α β)) (deriv (derivWithin f (Icc α β)) z) z :=
    ((hg_diff z (Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
  have hev : derivWithin f (Icc α β) =ᶠ[𝓝 z] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact (c2_hasDerivAt_of_mem_Ioo hαβ hf hw).deriv.symm
  rwa [Filter.EventuallyEq.deriv_eq hev] at hd

private lemma c2_integral_derivWithin_eq_sub {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) {z₁ z₂ : ℝ} (hz₁ : α ≤ z₁) (hz₁₂ : z₁ ≤ z₂)
    (hz₂ : z₂ ≤ β) :
    (∫ s in z₁..z₂, derivWithin f (Icc α β) s) = f z₂ - f z₁ := by
  have hsub : Icc z₁ z₂ ⊆ Icc α β := Icc_subset_Icc hz₁ hz₂
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₁₂ (hf.continuousOn.mono hsub)
    (fun _ hs ↦ c2_hasDerivAt_of_mem_Ioo hαβ hf ⟨hz₁.trans_lt hs.1, hs.2.trans_le hz₂⟩)
    ((c2_continuousOn_derivWithin hαβ hf).mono (by rw [uIcc_of_le hz₁₂]; exact hsub)
      |>.intervalIntegrable)

private lemma c2_integral_deriv2_eq_sub_derivWithin {α β : ℝ} (hαβ : α < β) {f ψ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc α β)) (hψ : ContinuousOn ψ (Icc α β))
    (hode : ∀ z ∈ Ioo α β, deriv (deriv f) z = ψ z)
    {z₁ z₂ : ℝ} (hz₁ : α ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ β) :
    (∫ s in z₁..z₂, ψ s) = derivWithin f (Icc α β) z₂ - derivWithin f (Icc α β) z₁ := by
  have hsub : Icc z₁ z₂ ⊆ Icc α β := Icc_subset_Icc hz₁ hz₂
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₁₂
    ((c2_continuousOn_derivWithin hαβ hf).mono hsub)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo α β := ⟨hz₁.trans_lt hs.1, hs.2.trans_le hz₂⟩
      rw [← hode s hs']
      exact c2_hasDerivAt_derivWithin_of_mem_Ioo hαβ hf hs')
    ((hψ.mono (by rw [uIcc_of_le hz₁₂]; exact hsub)).intervalIntegrable)

private lemma eq_zero_on_Icc_of_integral_le_zero {α β : ℝ} (hαβ : α < β) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_nn : ∀ z ∈ Icc α β, 0 ≤ φ z)
    (hint : (∫ z in α..β, φ z) ≤ 0) : ∀ z ∈ Icc α β, φ z = 0 := fun z hz ↦ by
  by_contra hne
  linarith [intervalIntegral.integral_pos hαβ hφ_cont
    (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs))
    ⟨z, hz, lt_of_le_of_ne (hφ_nn z hz) (Ne.symm hne)⟩]

private lemma hasDerivWithinAt_Iic_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β z : ℝ} {f : ℝ → E} {f' : E} (hz : z ∈ Ioc α β)
    (hd : HasDerivWithinAt f f' (Icc α β) z) : HasDerivWithinAt f f' (Iic z) z :=
  hd.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Ioi α, isOpen_Ioi, hz.1, fun _ hs ↦ ⟨(mem_Ioi.mp hs.1).le, (mem_Iic.mp hs.2).trans hz.2⟩⟩

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β z : ℝ} {f : ℝ → E} {f' : E} (hz : z ∈ Ico α β)
    (hd : HasDerivWithinAt f f' (Icc α β) z) : HasDerivWithinAt f f' (Ici z) z :=
  hd.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Iio β, isOpen_Iio, hz.2, fun _ hs ↦ ⟨hz.1.trans (mem_Ici.mp hs.2), (mem_Iio.mp hs.1).le⟩⟩

private lemma continuousOn_monodRate_comp {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hnn : ∀ z ∈ s, 0 ≤ f z) :
    ContinuousOn (fun z ↦ monodRate (f z)) s :=
  contDiffOn_monodRate.continuousOn.comp hf fun z hz ↦ mem_Ioi.mpr (by linarith [hnn z hz])

private lemma continuousOn_monodPotential_comp {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hnn : ∀ z ∈ s, 0 ≤ f z) :
    ContinuousOn (fun z ↦ monodPotential (f z)) s :=
  contDiffOn_monodPotential.continuousOn.comp hf fun z hz ↦ mem_Ioi.mpr (by linarith [hnn z hz])

private lemma colony_difference_eq_zero {c₁ c₂ : ℝ → ℝ} {α β h : ℝ}
    (hαβ : α < β) (hα0 : 0 ≤ α) (hβh : β ≤ h)
    (hc₁ : ContDiffOn ℝ 2 c₁ (Icc 0 h)) (hc₂ : ContDiffOn ℝ 2 c₂ (Icc 0 h))
    (hnn₁ : ∀ z ∈ Icc 0 h, 0 ≤ c₁ z) (hnn₂ : ∀ z ∈ Icc 0 h, 0 ≤ c₂ z)
    (hode₁ : ∀ z ∈ Ioo 0 h, deriv (deriv c₁) z = monodRate (c₁ z))
    (hode₂ : ∀ z ∈ Ioo 0 h, deriv (deriv c₂) z = monodRate (c₂ z))
    (hbd_left : 0 ≤ (c₁ α - c₂ α) *
      (derivWithin c₁ (Icc 0 h) α - derivWithin c₂ (Icc 0 h) α))
    (hbd_right : (c₁ β - c₂ β) *
      (derivWithin c₁ (Icc 0 h) β - derivWithin c₂ (Icc 0 h) β) ≤ 0) :
    EqOn c₁ c₂ (Icc α β) := by
  have hh : 0 < h := (hα0.trans_lt hαβ).trans_le hβh
  have hsub : Icc α β ⊆ Icc 0 h := Icc_subset_Icc hα0 hβh
  let u : ℝ → ℝ := fun z ↦ c₁ z - c₂ z
  let du : ℝ → ℝ := fun z ↦ derivWithin c₁ (Icc 0 h) z - derivWithin c₂ (Icc 0 h) z
  let φ : ℝ → ℝ := fun z ↦ (du z) ^ 2 + u z * (monodRate (c₁ z) - monodRate (c₂ z))
  have hdu_cont : ContinuousOn du (Icc 0 h) :=
    (c2_continuousOn_derivWithin hh hc₁).sub (c2_continuousOn_derivWithin hh hc₂)
  have hprod_cont : ContinuousOn (fun z ↦ u z * du z) (Icc α β) :=
    ((hc₁.continuousOn.sub hc₂.continuousOn).mul hdu_cont).mono hsub
  have hφ_cont : ContinuousOn φ (Icc α β) :=
    ((hdu_cont.pow 2).add ((hc₁.continuousOn.sub hc₂.continuousOn).mul
      ((continuousOn_monodRate_comp hc₁.continuousOn hnn₁).sub
        (continuousOn_monodRate_comp hc₂.continuousOn hnn₂)))).mono hsub
  have hprod_deriv : ∀ z ∈ Ioo α β, HasDerivAt (fun s ↦ u s * du s) (φ z) z := fun z hz ↦ by
    have hz' : z ∈ Ioo 0 h := ⟨hα0.trans_lt hz.1, hz.2.trans_le hβh⟩
    have hdu := (c2_hasDerivAt_of_mem_Ioo hh hc₁ hz').sub (c2_hasDerivAt_of_mem_Ioo hh hc₂ hz')
    have h1 := c2_hasDerivAt_derivWithin_of_mem_Ioo hh hc₁ hz'
    have h2 := c2_hasDerivAt_derivWithin_of_mem_Ioo hh hc₂ hz'
    rw [hode₁ z hz'] at h1; rw [hode₂ z hz'] at h2
    exact (hdu.mul (h1.sub h2)).congr_deriv (by dsimp [φ]; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ.le hprod_cont hprod_deriv
    (hφ_cont.mono (by rw [uIcc_of_le hαβ.le])).intervalIntegrable
  have hφ_eq : ∀ z ∈ Icc α β,
      φ z = (du z) ^ 2 + (u z) ^ 2 / ((1 + c₁ z) * (1 + c₂ z)) := fun z hz ↦ by
    dsimp [φ, u]
    rw [monodRate_sub_monodRate (by linarith [hnn₁ z (hsub hz)]) (by linarith [hnn₂ z (hsub hz)])]
    ring
  have hφ_nn : ∀ z ∈ Icc α β, 0 ≤ φ z := fun z hz ↦ by
    rw [hφ_eq z hz]
    have hden : 0 < (1 + c₁ z) * (1 + c₂ z) :=
      mul_pos (by linarith [hnn₁ z (hsub hz)]) (by linarith [hnn₂ z (hsub hz)])
    positivity
  have hφ_zero := eq_zero_on_Icc_of_integral_le_zero hαβ hφ_cont hφ_nn (by linarith)
  intro z hz
  have hz0 := hφ_zero z hz; rw [hφ_eq z hz] at hz0
  have hden : 0 < (1 + c₁ z) * (1 + c₂ z) :=
    mul_pos (by linarith [hnn₁ z (hsub hz)]) (by linarith [hnn₂ z (hsub hz)])
  have hsq0 : (u z) ^ 2 = 0 :=
    (div_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (du z)])
      (div_nonneg (sq_nonneg _) hden.le))).resolve_right hden.ne'
  linarith [sq_eq_zero_iff.mp hsq0]

private lemma colony_ivp_unique {c₁ c₂ : ℝ → ℝ} {α β h : ℝ}
    (hαβ : α < β) (hα0 : 0 ≤ α) (hβh : β ≤ h)
    (hc₁ : ContDiffOn ℝ 2 c₁ (Icc 0 h)) (hc₂ : ContDiffOn ℝ 2 c₂ (Icc 0 h))
    (hnn₁ : ∀ z ∈ Icc 0 h, 0 ≤ c₁ z) (hnn₂ : ∀ z ∈ Icc 0 h, 0 ≤ c₂ z)
    (hode₁ : ∀ z ∈ Ioo 0 h, deriv (deriv c₁) z = monodRate (c₁ z))
    (hode₂ : ∀ z ∈ Ioo 0 h, deriv (deriv c₂) z = monodRate (c₂ z))
    (hinit : (c₁ α = c₂ α ∧ derivWithin c₁ (Icc 0 h) α = derivWithin c₂ (Icc 0 h) α) ∨
      (c₁ β = c₂ β ∧ derivWithin c₁ (Icc 0 h) β = derivWithin c₂ (Icc 0 h) β)) :
    EqOn c₁ c₂ (Icc α β) := by
  have hh : 0 < h := (hα0.trans_lt hαβ).trans_le hβh
  have hsub : Icc α β ⊆ Icc 0 h := Icc_subset_Icc hα0 hβh
  let y₁ : ℝ → ℝ × ℝ := fun z ↦ (c₁ z, derivWithin c₁ (Icc 0 h) z)
  let y₂ : ℝ → ℝ × ℝ := fun z ↦ (c₂ z, derivWithin c₂ (Icc 0 h) z)
  let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦ (p.2, monodRateClamp p.1)
  have hv_lip : ∀ z : ℝ, LipschitzWith 1 (v z) := fun _ ↦
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, v]
      exact max_le (le_max_right _ _) ((abs_monodRateClamp_sub_le p.1 q.1).trans (le_max_left _ _))
  have hy_hasDerivWithin : ∀ (c : ℝ → ℝ) (hc : ContDiffOn ℝ 2 c (Icc 0 h))
      (hnn : ∀ z ∈ Icc 0 h, 0 ≤ c z) (hode : ∀ z ∈ Ioo 0 h, deriv (deriv c) z = monodRate (c z))
      (z : ℝ), z ∈ Icc α β →
      HasDerivWithinAt (fun s ↦ (c s, derivWithin c (Icc 0 h) s))
        (v z (c z, derivWithin c (Icc 0 h) z)) (Icc α β) z := fun c hc hnn hode z hz ↦ by
    have hz0 : z ∈ Icc 0 h := hsub hz
    have hdg_c1 := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hh)).mp
      (c2_contDiffOn_derivWithin hh hc)
    have hdg_diff := (hdg_c1.1 z hz0).hasDerivWithinAt
    have hψ_cont := continuousOn_monodRate_comp hc.continuousOn hnn
    have heq_Ioo : EqOn (derivWithin (derivWithin c (Icc 0 h)) (Icc 0 h))
        (fun s ↦ monodRate (c s)) (Ioo 0 h) := fun s hs ↦ by
      have hd := c2_hasDerivAt_derivWithin_of_mem_Ioo hh hc hs; rw [hode s hs] at hd
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hh s (Ioo_subset_Icc_self hs))
    have hne : (𝓝[Ioo 0 h] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hh.ne]; exact hz0)
    have hval_eq : derivWithin (derivWithin c (Icc 0 h)) (Icc 0 h) z = monodRate (c z) :=
      tendsto_nhds_unique ((hdg_c1.2 z hz0).mono_left (nhdsWithin_mono z Ioo_subset_Icc_self))
        (((hψ_cont z hz0).mono_left (nhdsWithin_mono z Ioo_subset_Icc_self)).congr'
          (eventually_nhdsWithin_of_forall fun _ hs ↦ (heq_Ioo hs).symm))
    rw [hval_eq, ← monodRateClamp_of_nonneg (hnn z hz0)] at hdg_diff
    exact ((c2_hasDerivWithinAt hh hc hz0).mono hsub).prodMk (hdg_diff.mono hsub)
  have hy₁_cont : ContinuousOn y₁ (Icc α β) :=
    (hc₁.continuousOn.prodMk (c2_continuousOn_derivWithin hh hc₁)).mono hsub
  have hy₂_cont : ContinuousOn y₂ (Icc α β) :=
    (hc₂.continuousOn.prodMk (c2_continuousOn_derivWithin hh hc₂)).mono hsub
  rcases hinit with ⟨hval, hder⟩ | ⟨hval, hder⟩
  · exact fun _ hz ↦ congrArg Prod.fst <|
      ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ ↦ univ) (K := 1)
        (fun z _ ↦ (hv_lip z).lipschitzOnWith) hy₁_cont
        (fun z hz ↦ hasDerivWithinAt_Ici_of_Icc hz
          (hy_hasDerivWithin c₁ hc₁ hnn₁ hode₁ z (Ico_subset_Icc_self hz)))
        (fun _ _ ↦ trivial) hy₂_cont
        (fun z hz ↦ hasDerivWithinAt_Ici_of_Icc hz
          (hy_hasDerivWithin c₂ hc₂ hnn₂ hode₂ z (Ico_subset_Icc_self hz)))
        (fun _ _ ↦ trivial) (Prod.ext hval hder) hz
  · exact fun _ hz ↦ congrArg Prod.fst <|
      ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ ↦ univ) (K := 1)
        (fun z _ ↦ (hv_lip z).lipschitzOnWith) hy₁_cont
        (fun z hz ↦ hasDerivWithinAt_Iic_of_Icc hz
          (hy_hasDerivWithin c₁ hc₁ hnn₁ hode₁ z (Ioc_subset_Icc_self hz)))
        (fun _ _ ↦ trivial) hy₂_cont
        (fun z hz ↦ hasDerivWithinAt_Iic_of_Icc hz
          (hy_hasDerivWithin c₂ hc₂ hnn₂ hode₂ z (Ioc_subset_Icc_self hz)))
        (fun _ _ ↦ trivial) (Prod.ext hval hder) hz

/-! ### Steady-state boundary-value problem and model reduction -/

/-- Predicate expressing that `c` is a classical nonnegative solution of the dimensionless
one-dimensional vertical steady-state nutrient boundary-value problem on `[-a, h]` with agar
thickness `a`, diffusivity ratio `d₀`, substrate boundary concentration `c₀`, and colony height
`h`. -/
def IsVerticalSteadySol (a d₀ c₀ h : ℝ) (c : ℝ → ℝ) : Prop :=
  ContinuousOn c (Icc (-a) h) ∧
    (∀ z ∈ Icc (-a) h, 0 ≤ c z) ∧
    ContDiffOn ℝ 2 c (Icc (-a) 0) ∧
    (∀ z ∈ Ioo (-a) 0, deriv (deriv c) z = 0) ∧
    ContDiffOn ℝ 2 c (Icc 0 h) ∧
    (∀ z ∈ Ioo 0 h, deriv (deriv c) z = monodRate (c z)) ∧
    derivWithin c (Icc 0 h) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 ∧
    c (-a) = c₀ ∧
    derivWithin c (Icc 0 h) h = 0

/-- Unfolds `IsVerticalSteadySol` into its regularity, differential equation, interface, and
boundary conditions. -/
theorem isVerticalSteadySol_def (a d₀ c₀ h : ℝ) (c : ℝ → ℝ) :
    IsVerticalSteadySol a d₀ c₀ h c ↔
      ContinuousOn c (Icc (-a) h) ∧
        (∀ z ∈ Icc (-a) h, 0 ≤ c z) ∧
        ContDiffOn ℝ 2 c (Icc (-a) 0) ∧
        (∀ z ∈ Ioo (-a) 0, deriv (deriv c) z = 0) ∧
        ContDiffOn ℝ 2 c (Icc 0 h) ∧
        (∀ z ∈ Ioo 0 h, deriv (deriv c) z = monodRate (c z)) ∧
        derivWithin c (Icc 0 h) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 ∧
        c (-a) = c₀ ∧
        derivWithin c (Icc 0 h) h = 0 := by rfl

section SteadySolProps

variable {a d₀ c₀ h : ℝ} {c : ℝ → ℝ}

/-- Global continuity on `[-a, h]` for a vertical steady-state solution. -/
theorem IsVerticalSteadySol.continuousOn (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    ContinuousOn c (Icc (-a) h) := hc.1

/-- Nonnegativity on `[-a, h]` for a vertical steady-state solution. -/
theorem IsVerticalSteadySol.nonneg (hc : IsVerticalSteadySol a d₀ c₀ h c) {z : ℝ}
    (hz : z ∈ Icc (-a) h) : 0 ≤ c z := hc.2.1 z hz

/-- `C^2` regularity on the agar layer `[-a, 0]`. -/
theorem IsVerticalSteadySol.contDiffOn_agar (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    ContDiffOn ℝ 2 c (Icc (-a) 0) := hc.2.2.1

/-- Harmonic equation `c'' = 0` on the open agar layer `(-a, 0)`. -/
theorem IsVerticalSteadySol.deriv2_agar (hc : IsVerticalSteadySol a d₀ c₀ h c) {z : ℝ}
    (hz : z ∈ Ioo (-a) 0) : deriv (deriv c) z = 0 := hc.2.2.2.1 z hz

/-- `C^2` regularity on the bacterial colony layer `[0, h]`. -/
theorem IsVerticalSteadySol.contDiffOn_colony (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    ContDiffOn ℝ 2 c (Icc 0 h) := hc.2.2.2.2.1

/-- Reaction-diffusion ODE `c'' = monodRate c` on the open colony layer `(0, h)`. -/
theorem IsVerticalSteadySol.deriv2_colony (hc : IsVerticalSteadySol a d₀ c₀ h c) {z : ℝ}
    (hz : z ∈ Ioo 0 h) : deriv (deriv c) z = monodRate (c z) := hc.2.2.2.2.2.1 z hz

/-- On `(0, h)`, the derivative of `derivWithin c (Icc 0 h)` equals `monodRate (c z)`. -/
theorem IsVerticalSteadySol.deriv_derivWithin_colony (hc : IsVerticalSteadySol a d₀ c₀ h c)
    {z : ℝ} (hz : z ∈ Ioo 0 h) : deriv (derivWithin c (Icc 0 h)) z = monodRate (c z) := by
  rw [(c2_hasDerivAt_derivWithin_of_mem_Ioo (hz.1.trans hz.2) hc.contDiffOn_colony hz).deriv]
  exact hc.deriv2_colony hz

/-- Interface flux transmission condition `c'(0^+) = d₀ * c'(0^-)` at `z = 0`. -/
theorem IsVerticalSteadySol.flux_jump (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    derivWithin c (Icc 0 h) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 := hc.2.2.2.2.2.2.1

/-- Bottom substrate Dirichlet condition `c (-a) = c₀`. -/
theorem IsVerticalSteadySol.at_neg_agar (hc : IsVerticalSteadySol a d₀ c₀ h c) : c (-a) = c₀ :=
  hc.2.2.2.2.2.2.2.1

/-- Top colony Neumann no-flux condition `c'(h) = 0`. -/
theorem IsVerticalSteadySol.derivWithin_at_height (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    derivWithin c (Icc 0 h) h = 0 := hc.2.2.2.2.2.2.2.2

/-- `IsVerticalSteadySol` depends only on the values of `c` on `[-a, h]`. -/
theorem IsVerticalSteadySol.congr (ha : 0 ≤ a) (hh : 0 ≤ h) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : IsVerticalSteadySol a d₀ c₀ h c₁) (heq : EqOn c₁ c₂ (Icc (-a) h)) :
    IsVerticalSteadySol a d₀ c₀ h c₂ := by
  have heq_agar : EqOn c₂ c₁ (Icc (-a) 0) := (heq.mono (Icc_subset_Icc_right hh)).symm
  have heq_col : EqOn c₂ c₁ (Icc 0 h) :=
    (heq.mono (Icc_subset_Icc_left (neg_nonpos.mpr ha))).symm
  have hd_eq : ∀ {α β : ℝ}, EqOn c₂ c₁ (Icc α β) →
      ∀ z ∈ Ioo α β, deriv (deriv c₂) z = deriv (deriv c₁) z := fun hsub z hz ↦
    Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact Filter.EventuallyEq.deriv_eq
        (eventuallyEq_of_mem (Icc_mem_nhds hw.1 hw.2) fun _ hs ↦ hsub hs)
  refine ⟨hc₁.continuousOn.congr heq.symm, fun z hz ↦ heq hz ▸ hc₁.nonneg hz,
    hc₁.contDiffOn_agar.congr heq_agar,
    fun z hz ↦ (hd_eq heq_agar z hz).trans (hc₁.deriv2_agar hz),
    hc₁.contDiffOn_colony.congr heq_col,
    fun z hz ↦ by rw [hd_eq heq_col z hz, hc₁.deriv2_colony hz, heq_col (Ioo_subset_Icc_self hz)],
    ?_, ?_, ?_⟩
  · rw [derivWithin_congr heq_col (heq_col ⟨le_rfl, hh⟩),
      derivWithin_congr heq_agar (heq_agar ⟨neg_nonpos.mpr ha, le_rfl⟩), hc₁.flux_jump]
  · rw [heq_agar ⟨le_rfl, neg_nonpos.mpr ha⟩, hc₁.at_neg_agar]
  · rw [derivWithin_congr heq_col (heq_col ⟨hh, le_rfl⟩), hc₁.derivWithin_at_height]

/-- Constant slope `derivWithin c (Icc (-a) 0) z = (c 0 - c₀) / a` across the agar layer
`[-a, 0]`. -/
theorem IsVerticalSteadySol.derivWithin_agar (ha : 0 < a) (hc : IsVerticalSteadySol a d₀ c₀ h c)
    {z : ℝ} (hz : z ∈ Icc (-a) 0) : derivWithin c (Icc (-a) 0) z = (c 0 - c₀) / a := by
  have hneg : -a < 0 := neg_lt_zero.mpr ha
  have hconst : ∀ s ∈ Icc (-a) 0, derivWithin c (Icc (-a) 0) s = derivWithin c (Icc (-a) 0) 0 := by
    intro s hs
    have hint := c2_integral_deriv2_eq_sub_derivWithin hneg hc.contDiffOn_agar continuousOn_const
      (fun _ hw ↦ hc.deriv2_agar hw) hs.1 hs.2 le_rfl
    simp only [intervalIntegral.integral_zero] at hint; linarith
  have hint_tot := c2_integral_derivWithin_eq_sub hneg hc.contDiffOn_agar le_rfl hneg.le le_rfl
  have hcongr : (∫ s in (-a)..(0 : ℝ), derivWithin c (Icc (-a) 0) s) =
      ∫ _ in (-a)..(0 : ℝ), derivWithin c (Icc (-a) 0) 0 :=
    intervalIntegral.integral_congr fun s hs ↦ hconst s (by rwa [uIcc_of_le hneg.le] at hs)
  rw [hcongr, intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul,
    hc.at_neg_agar] at hint_tot
  rw [hconst z hz]; exact eq_div_of_mul_eq ha.ne' (by linarith)

/-- Explicit affine nutrient profile `c z = ((c 0 - c₀) / a) * z + c 0` across the agar layer
`[-a, 0]`. -/
theorem IsVerticalSteadySol.agar_eq (ha : 0 < a) (hc : IsVerticalSteadySol a d₀ c₀ h c)
    {z : ℝ} (hz : z ∈ Icc (-a) 0) : c z = ((c 0 - c₀) / a) * z + c 0 := by
  have hint := c2_integral_derivWithin_eq_sub (neg_lt_zero.mpr ha) hc.contDiffOn_agar
    hz.1 hz.2 le_rfl
  have hcongr : (∫ s in z..(0 : ℝ), derivWithin c (Icc (-a) 0) s) =
      ∫ _ in z..(0 : ℝ), (c 0 - c₀) / a :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hz.2] at hs; exact hc.derivWithin_agar ha ⟨hz.1.trans hs.1, hs.2⟩
  rw [hcongr, intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hint; linarith

/-- Effective Robin boundary condition `c'(0^+) = (d₀ / a) * (c 0 - c₀)` at the agar-colony
interface `z = 0`. -/
theorem IsVerticalSteadySol.derivWithin_colony_zero (ha : 0 < a)
    (hc : IsVerticalSteadySol a d₀ c₀ h c) : derivWithin c (Icc 0 h) 0 = (d₀ / a) * (c 0 - c₀) := by
  rw [hc.flux_jump, hc.derivWithin_agar ha ⟨by linarith, le_rfl⟩]; ring

/-- Integral representation `-c'(z) = ∫_z^h monodRate (c s) ds` on `[0, h]`. -/
theorem IsVerticalSteadySol.neg_derivWithin_eq_integral (ha : 0 ≤ a) (hh : 0 < h)
    (hc : IsVerticalSteadySol a d₀ c₀ h c) {z : ℝ} (hz : z ∈ Icc 0 h) :
    -derivWithin c (Icc 0 h) z = ∫ s in z..h, monodRate (c s) := by
  have hψ := continuousOn_monodRate_comp hc.contDiffOn_colony.continuousOn fun s hs ↦
    hc.nonneg ⟨(neg_nonpos.mpr ha).trans hs.1, hs.2⟩
  have hint := c2_integral_deriv2_eq_sub_derivWithin hh hc.contDiffOn_colony hψ
    (fun _ hs ↦ hc.deriv2_colony hs) hz.1 hz.2 le_rfl
  rw [hc.derivWithin_at_height, zero_sub] at hint; exact hint.symm

/-- Total colony uptake integral `∫_0^h monodRate (c z) dz = -c'(0^+) = (d₀ / a) * (c₀ - c 0)`. -/
theorem IsVerticalSteadySol.integral_monodRate_eq (ha : 0 < a) (hh : 0 < h)
    (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    (∫ z in (0 : ℝ)..h, monodRate (c z)) = -derivWithin c (Icc 0 h) 0 ∧
      (∫ z in (0 : ℝ)..h, monodRate (c z)) = (d₀ / a) * (c₀ - c 0) := by
  have h0 := (hc.neg_derivWithin_eq_integral ha.le hh ⟨le_rfl, hh.le⟩).symm
  exact ⟨h0, h0.trans (by rw [hc.derivWithin_colony_zero ha]; ring)⟩

/-- Pressure elimination identity relating the top pressure gradient `-p'(h)` to total Monod uptake
and to the interface nutrient flux `-c'(0^+) = (d₀ / a) * (c₀ - c 0)`. -/
theorem IsVerticalSteadySol.pressure_elim (ha : 0 < a) (hh : 0 < h)
    (hc : IsVerticalSteadySol a d₀ c₀ h c) {p : ℝ → ℝ} (hp : ContDiffOn ℝ 2 p (Icc 0 h))
    (hp_ode : ∀ z ∈ Ioo 0 h, deriv (deriv p) z = -monodRate (c z))
    (hp_zero : derivWithin p (Icc 0 h) 0 = 0) :
    -derivWithin p (Icc 0 h) h = (∫ z in (0 : ℝ)..h, monodRate (c z)) ∧
      -derivWithin p (Icc 0 h) h = -derivWithin c (Icc 0 h) 0 ∧
      -derivWithin p (Icc 0 h) h = (d₀ / a) * (c₀ - c 0) := by
  have hψ : ContinuousOn (fun s : ℝ ↦ -monodRate (c s)) (Icc 0 h) :=
    (continuousOn_monodRate_comp hc.contDiffOn_colony.continuousOn fun s hs ↦
      hc.nonneg ⟨by linarith [hs.1], hs.2⟩).neg
  have hint := c2_integral_deriv2_eq_sub_derivWithin hh hp hψ hp_ode le_rfl hh.le le_rfl
  rw [intervalIntegral.integral_neg, hp_zero, sub_zero] at hint
  have hp_eq : -derivWithin p (Icc 0 h) h = ∫ z in (0 : ℝ)..h, monodRate (c z) := by linarith
  have hc_int := hc.integral_monodRate_eq ha hh
  exact ⟨hp_eq, hp_eq.trans hc_int.1, hp_eq.trans hc_int.2⟩

/-- First-integral energy identity `(c'(z)) ^ 2 = 2 * (monodPotential (c z) - monodPotential (c h))`
on `[0, h]`. -/
theorem IsVerticalSteadySol.sq_derivWithin_colony (ha : 0 ≤ a) (hh : 0 < h)
    (hc : IsVerticalSteadySol a d₀ c₀ h c) {z : ℝ} (hz : z ∈ Icc 0 h) :
    (derivWithin c (Icc 0 h) z) ^ 2 = 2 * (monodPotential (c z) - monodPotential (c h)) := by
  let g := derivWithin c (Icc 0 h)
  let E : ℝ → ℝ := fun s ↦ (g s) ^ 2 - 2 * monodPotential (c s)
  have hc_nn : ∀ s ∈ Icc 0 h, 0 ≤ c s := fun s hs ↦
    hc.nonneg ⟨(neg_nonpos.mpr ha).trans hs.1, hs.2⟩
  have hE_cont : ContinuousOn E (Icc z h) :=
    (((c2_continuousOn_derivWithin hh hc.contDiffOn_colony).pow 2).sub
      (continuousOn_const.mul
        (continuousOn_monodPotential_comp hc.contDiffOn_colony.continuousOn hc_nn))).mono
      (Icc_subset_Icc_left hz.1)
  have hE_deriv : ∀ s ∈ Ioo z h, HasDerivAt E 0 s := fun s hs ↦ by
    have hs' : s ∈ Ioo 0 h := ⟨hz.1.trans_lt hs.1, hs.2⟩
    have hdc := c2_hasDerivAt_of_mem_Ioo hh hc.contDiffOn_colony hs'
    have hdg : HasDerivAt g (monodRate (c s)) s := by
      rw [← hc.deriv2_colony hs']
      exact c2_hasDerivAt_derivWithin_of_mem_Ioo hh hc.contDiffOn_colony hs'
    have hdP := (hasDerivAt_monodPotential (by linarith [hc_nn s (Ioo_subset_Icc_self hs')])).comp
      s hdc
    exact ((hdg.pow 2).sub (hdP.const_mul 2)).congr_deriv (by
      change (2 : ℕ) * g s ^ (2 - 1) * monodRate (c s) - 2 * (monodRate (c s) * g s) = 0
      push_cast; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.2 hE_cont hE_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hEh : E h = -2 * monodPotential (c h) := by simp [E, g, hc.derivWithin_at_height]
  change (g z) ^ 2 = 2 * (monodPotential (c z) - monodPotential (c h))
  linarith [show E z = (g z) ^ 2 - 2 * monodPotential (c z) from rfl]

/-- Any two vertical steady-state solutions agree everywhere on `[-a, h]`. -/
theorem isVerticalSteadySol_unique (ha : 0 < a) (hd₀ : 0 < d₀) (hh : 0 < h) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : IsVerticalSteadySol a d₀ c₀ h c₁) (hc₂ : IsVerticalSteadySol a d₀ c₀ h c₂) :
    EqOn c₁ c₂ (Icc (-a) h) := by
  have hu_col : EqOn c₁ c₂ (Icc 0 h) :=
    colony_difference_eq_zero hh le_rfl le_rfl hc₁.contDiffOn_colony hc₂.contDiffOn_colony
      (fun z hz ↦ hc₁.nonneg ⟨by linarith [hz.1], hz.2⟩)
      (fun z hz ↦ hc₂.nonneg ⟨by linarith [hz.1], hz.2⟩)
      (fun _ hz ↦ hc₁.deriv2_colony hz) (fun _ hz ↦ hc₂.deriv2_colony hz)
      (by
        rw [hc₁.derivWithin_colony_zero ha, hc₂.derivWithin_colony_zero ha]
        rw [show (c₁ 0 - c₂ 0) * ((d₀ / a) * (c₁ 0 - c₀) - (d₀ / a) * (c₂ 0 - c₀)) =
          (d₀ / a) * (c₁ 0 - c₂ 0) ^ 2 by ring]
        exact mul_nonneg (div_pos hd₀ ha).le (sq_nonneg _))
      (by rw [hc₁.derivWithin_at_height, hc₂.derivWithin_at_height, sub_self, mul_zero])
  intro z hz
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [hc₁.agar_eq ha ⟨hz.1, hz0⟩, hc₂.agar_eq ha ⟨hz.1, hz0⟩, hu_col ⟨le_rfl, hh.le⟩]
  · exact hu_col ⟨hz0.le, hz.2⟩

end SteadySolProps

/-! ### Shooting existence construction and canonical solution -/

private def clampSym (M v : ℝ) : ℝ := max (-M) (min M v)

private lemma abs_clampSym_le {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : |clampSym M v| ≤ M :=
  abs_le.mpr ⟨le_max_left (-M) (min M v), max_le (by linarith) (min_le_left M v)⟩

private lemma clampSym_eq_of_abs_le {M v : ℝ} (hv : |v| ≤ M) : clampSym M v = v := by
  rw [abs_le] at hv; rw [clampSym, min_eq_right hv.2, max_eq_right hv.1]

private lemma abs_clampSym_sub_le (M u v : ℝ) : |clampSym M u - clampSym M v| ≤ |u - v| := by
  have hmin : |min M u - min M v| ≤ |u - v| := by
    rcases le_total M u with hu | hu <;> rcases le_total M v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv, sub_self, abs_zero, abs_nonneg] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  refine (?_ : |max (-M) (min M u) - max (-M) (min M v)| ≤ |min M u - min M v|).trans hmin
  set x := min M u; set y := min M v
  rcases le_total (-M) x with hx | hx <;> rcases le_total (-M) y with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy, sub_self, abs_zero, abs_nonneg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private def shootVec (M : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (clampSym M p.2, monodRateClamp p.1)

private lemma norm_shootVec_le {M : ℝ} (hM : 1 ≤ M) (p : ℝ × ℝ) : ‖shootVec M p‖ ≤ M := by
  rw [shootVec, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le (abs_clampSym_le (by linarith) p.2) ?_
  rw [abs_of_nonneg (monodRateClamp_nonneg p.1)]
  exact (monodRateClamp_lt_one p.1).le.trans hM

private lemma lipschitzWith_shootVec (M : ℝ) : LipschitzWith 1 (shootVec M) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, shootVec]
    exact max_le ((abs_clampSym_sub_le M p.2 q.2).trans (le_max_right _ _))
      ((abs_monodRateClamp_sub_le p.1 q.1).trans (le_max_left _ _))

private lemma shootVec_zero {M : ℝ} (hM : 0 ≤ M) : shootVec M 0 = 0 := by
  change (clampSym M 0, monodRateClamp 0) = (0, 0)
  rw [clampSym_eq_of_abs_le (by rwa [abs_zero]), monodRateClamp_of_nonpos le_rfl]

private lemma exists_colony_bvp {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ ∞ w (Icc 0 h) ∧
      (∀ z ∈ Icc 0 h, 0 < w z) ∧
      (∀ z ∈ Ioo 0 h, deriv (deriv w) z = monodRate (w z)) ∧
      derivWithin w (Icc 0 h) 0 = (d₀ / a) * (w 0 - c₀) ∧
      derivWithin w (Icc 0 h) h = 0 ∧
      w h < c₀ := by
  let M : ℝ := h + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 ≤ M := by linarith
  let r : ℝ≥0 := ⟨c₀, hc₀.le⟩
  let L : ℝ≥0 := ⟨M, hM_pos⟩
  let t₀ : Icc (0 : ℝ) h := ⟨h, ⟨hh.le, le_rfl⟩⟩
  have hpl : IsPicardLindelof (fun _ ↦ shootVec M) t₀ (0 : ℝ × ℝ) (r + L * ⟨h, hh.le⟩) r L 1 := by
    refine IsPicardLindelof.of_time_independent
      (fun x _ ↦ norm_shootVec_le hM1 x) (lipschitzWith_shootVec M).lipschitzOnWith ?_
    rw [show max (h - (t₀ : ℝ)) ((t₀ : ℝ) - 0) = h by simp [t₀, max_eq_right hh.le]]
    change M * h ≤ (c₀ + M * h) - c₀; linarith
  obtain ⟨flow, hflow, _, hlip⟩ :=
    hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hmem_ball : ∀ b ∈ Icc (0 : ℝ) c₀, (b, (0 : ℝ)) ∈ closedBall (0 : ℝ × ℝ) r := fun b hb ↦ by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero, abs_of_nonneg hb.1]
    exact max_le hb.2 hc₀.le
  have htraj_props : ∀ b ∈ Icc (0 : ℝ) c₀,
      let α := flow (b, 0)
      α h = (b, 0) ∧
      (∀ z ∈ Icc 0 h, HasDerivWithinAt (Prod.fst ∘ α) (α z).2 (Icc 0 h) z) ∧
      (∀ z ∈ Icc 0 h, HasDerivWithinAt (Prod.snd ∘ α) (monodRateClamp (α z).1) (Icc 0 h) z) ∧
      (∀ z ∈ Icc 0 h, b ≤ (α z).1 ∧ (α z).2 ≤ 0 ∧ |(α z).2| ≤ M) := by
    intro b hb; dsimp only
    obtain ⟨hinit, hderiv⟩ := hflow (b, 0) (hmem_ball b hb)
    have hinit' : flow (b, 0) h = (b, 0) := hinit
    have hd1_raw : ∀ z ∈ Icc 0 h,
        HasDerivWithinAt (Prod.fst ∘ flow (b, 0)) (clampSym M (flow (b, 0) z).2) (Icc 0 h) z :=
      fun z hz ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z (hderiv z hz)
    have hd2 : ∀ z ∈ Icc 0 h,
        HasDerivWithinAt (Prod.snd ∘ flow (b, 0)) (monodRateClamp (flow (b, 0) z).1) (Icc 0 h) z :=
      fun z hz ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z (hderiv z hz)
    have hv_mono : MonotoneOn (Prod.snd ∘ flow (b, 0)) (Icc 0 h) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 h) (HasDerivWithinAt.continuousOn hd2)
        (by rw [interior_Icc]; exact fun z hz ↦ ((hd2 z (Ioo_subset_Icc_self hz)).hasDerivAt
          (Icc_mem_nhds hz.1 hz.2)).differentiableAt.differentiableWithinAt)
        (by rw [interior_Icc]; intro z hz
            rw [((hd2 z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv]
            exact monodRateClamp_nonneg _)
    have hv_le0 : ∀ z ∈ Icc 0 h, (flow (b, 0) z).2 ≤ 0 := fun z hz ↦ by
      simpa [Function.comp_apply, hinit'] using hv_mono hz ⟨hh.le, le_rfl⟩ hz.2
    have hv_ge : ∀ z ∈ Icc 0 h, -h ≤ (flow (b, 0) z).2 := fun z hz ↦ by
      have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Prod.snd ∘ flow (b, 0)) (C := 1) hd2
        (fun _ _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (monodRateClamp_nonneg _)]
          exact (monodRateClamp_lt_one _).le)
        (convex_Icc 0 h) ⟨hh.le, le_rfl⟩ hz
      simp only [Function.comp_apply, hinit', sub_zero, Real.norm_eq_abs, one_mul,
        abs_of_nonpos (hv_le0 z hz), abs_of_nonpos (sub_nonpos.mpr hz.2)] at hnorm
      linarith [hz.1]
    have hv_abs : ∀ z ∈ Icc 0 h, |(flow (b, 0) z).2| ≤ M := fun z hz ↦
      abs_le.mpr ⟨by dsimp [M]; linarith [hv_ge z hz], by dsimp [M]; linarith [hv_le0 z hz, hh]⟩
    have hd1 : ∀ z ∈ Icc 0 h,
        HasDerivWithinAt (Prod.fst ∘ flow (b, 0)) (flow (b, 0) z).2 (Icc 0 h) z := fun z hz ↦ by
      have hz_raw := hd1_raw z hz; rwa [clampSym_eq_of_abs_le (hv_abs z hz)] at hz_raw
    have hw_anti : AntitoneOn (Prod.fst ∘ flow (b, 0)) (Icc 0 h) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 h) (HasDerivWithinAt.continuousOn hd1)
        (by rw [interior_Icc]; exact fun z hz ↦ ((hd1 z (Ioo_subset_Icc_self hz)).hasDerivAt
          (Icc_mem_nhds hz.1 hz.2)).differentiableAt.differentiableWithinAt)
        (by rw [interior_Icc]; intro z hz
            rw [((hd1 z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv]
            exact hv_le0 z (Ioo_subset_Icc_self hz))
    exact ⟨hinit', hd1, hd2, fun z hz ↦ ⟨by
      simpa [Function.comp_apply, hinit'] using hw_anti hz ⟨hh.le, le_rfl⟩ hz.2,
      hv_le0 z hz, hv_abs z hz⟩⟩
  let Φ : ℝ → ℝ := fun b ↦ (flow (b, 0) 0).1 - (a / d₀) * (flow (b, 0) 0).2
  have hΦ_cont : ContinuousOn Φ (Icc 0 c₀) := by
    have hcomp : ContinuousOn (fun b ↦ flow (b, 0) 0) (Icc 0 c₀) :=
      (hlip 0 ⟨le_rfl, hh.le⟩).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) hmem_ball
    exact (continuous_fst.comp_continuousOn hcomp).sub
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hcomp))
  have hΦ_zero : Φ 0 = 0 := by
    obtain ⟨hinit0, hd0⟩ := hflow (0, 0) (hmem_ball 0 ⟨le_rfl, hc₀.le⟩)
    have hzero_sol : EqOn (flow (0, 0)) (fun _ ↦ (0 : ℝ × ℝ)) (Icc 0 h) :=
      ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ shootVec M) (s := fun _ ↦ univ) (K := 1)
        (fun _ _ ↦ (lipschitzWith_shootVec M).lipschitzOnWith) (HasDerivWithinAt.continuousOn hd0)
        (fun z hz ↦ hasDerivWithinAt_Iic_of_Icc hz (hd0 z ⟨hz.1.le, hz.2⟩)) (fun _ _ ↦ trivial)
        continuousOn_const
        (fun z _ ↦ by rw [shootVec_zero hM_pos]; exact hasDerivWithinAt_const z (Iic z) 0)
        (fun _ _ ↦ trivial) hinit0
    simp [Φ, hzero_sol ⟨le_rfl, hh.le⟩]
  have hΦ_c₀ : c₀ < Φ c₀ := by
    obtain ⟨hinit_c, _, hd2_c, hbds_c⟩ := htraj_props c₀ ⟨hc₀.le, le_rfl⟩
    have hv_strict : StrictMonoOn (Prod.snd ∘ flow (c₀, 0)) (Icc 0 h) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 h) (HasDerivWithinAt.continuousOn hd2_c)
        fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [((hd2_c z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv]
          have hw_pos : 0 < (flow (c₀, 0) z).1 := hc₀.trans_le (hbds_c z (Ioo_subset_Icc_self hz)).1
          rw [monodRateClamp_of_nonneg hw_pos.le]; exact monodRate_pos hw_pos
    have hv0_neg : (flow (c₀, 0) 0).2 < 0 := by
      simpa [Function.comp_apply, hinit_c] using hv_strict ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh
    have hmul_neg : (a / d₀) * (flow (c₀, 0) 0).2 < 0 :=
      mul_neg_of_pos_of_neg (div_pos ha hd₀) hv0_neg
    dsimp [Φ]; linarith [(hbds_c 0 ⟨le_rfl, hh.le⟩).1]
  obtain ⟨b, hb_mem, hΦ_eq⟩ :=
    intermediate_value_Icc hc₀.le hΦ_cont ⟨by linarith [hΦ_zero], hΦ_c₀.le⟩
  have hb_pos : 0 < b := lt_of_le_of_ne hb_mem.1 fun hb0 ↦ by rw [← hb0, hΦ_zero] at hΦ_eq; linarith
  have hb_lt : b < c₀ := lt_of_le_of_ne hb_mem.2 fun hbc ↦ by rw [hbc] at hΦ_eq; linarith
  obtain ⟨hinit_b, hd1_b, hd2_b, hbds_b⟩ := htraj_props b hb_mem
  obtain ⟨_, hderiv_b⟩ := hflow (b, 0) (hmem_ball b hb_mem)
  let α := flow (b, 0)
  let w : ℝ → ℝ := Prod.fst ∘ α
  have hw_pos : ∀ z ∈ Icc 0 h, 0 < w z := fun z hz ↦ hb_pos.trans_le (hbds_b z hz).1
  let f_smooth : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦ (p.2, monodRate p.1)
  have hf_smooth :
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry f_smooth) ((Icc 0 h) ×ˢ (Ioi (-1) ×ˢ (univ : Set ℝ))) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.prodMk
      (contDiffOn_monodRate.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun _ hq ↦ hq.2.1)
  have hα_ode : ∀ z ∈ Icc 0 h, HasDerivWithinAt α (f_smooth z (α z)) (Icc 0 h) z := fun z hz ↦ by
    have hz_raw := hderiv_b z hz
    have heq_vec : shootVec M (flow (b, 0) z) = f_smooth z (α z) := by
      dsimp [shootVec, f_smooth, α]
      rw [clampSym_eq_of_abs_le (hbds_b z hz).2.2,
        monodRateClamp_of_nonneg (show 0 < (flow (b, 0) z).1 from hw_pos z hz).le]
    rwa [heq_vec] at hz_raw
  have hw_smooth : ContDiffOn ℝ ∞ w (Icc 0 h) :=
    contDiff_fst.comp_contDiffOn (ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hf_smooth hα_ode
      fun z hz ↦ ⟨mem_Ioi.mpr (by linarith [show 0 < (α z).1 from hw_pos z hz]), trivial⟩)
  have hw_derivWithin : ∀ z ∈ Icc 0 h, derivWithin w (Icc 0 h) z = (α z).2 := fun z hz ↦
    (hd1_b z hz).derivWithin (uniqueDiffOn_Icc hh z hz)
  have hw_ode : ∀ z ∈ Ioo 0 h, deriv (deriv w) z = monodRate (w z) := fun z hz ↦ by
    have hev : deriv w =ᶠ[𝓝 z] Prod.snd ∘ α := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      exact ((hd1_b s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
    have hd_snd := (hd2_b z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
    rw [monodRateClamp_of_nonneg
      (show 0 < (flow (b, 0) z).1 from hw_pos z (Ioo_subset_Icc_self hz)).le] at hd_snd
    rw [Filter.EventuallyEq.deriv_eq hev, hd_snd.deriv]; rfl
  have hw_bc0 : derivWithin w (Icc 0 h) 0 = (d₀ / a) * (w 0 - c₀) := by
    rw [hw_derivWithin 0 ⟨le_rfl, hh.le⟩]
    have h1 : (α 0).1 - (a / d₀) * (α 0).2 = c₀ := hΦ_eq
    change (α 0).2 = (d₀ / a) * ((α 0).1 - c₀)
    field_simp [ha.ne', hd₀.ne'] at h1 ⊢; linarith
  have hw_bch : derivWithin w (Icc 0 h) h = 0 := by
    rw [hw_derivWithin h ⟨hh.le, le_rfl⟩]; change (flow (b, 0) h).2 = 0; rw [hinit_b]
  exact ⟨w, hw_smooth, hw_pos, hw_ode, hw_bc0, hw_bch, by simpa [w, α, hinit_b] using hb_lt⟩

private lemma exists_isVerticalSteadySol_full {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    ∃ c : ℝ → ℝ, Continuous c ∧ IsVerticalSteadySol a d₀ c₀ h c ∧
      ContDiffOn ℝ ∞ c (Icc 0 h) ∧
      (∀ z ≤ 0, c z = ((c 0 - c₀) / a) * z + c 0) ∧
      (∀ z ≥ h, c z = c h) ∧
      0 < c h ∧ c h < c₀ := by
  obtain ⟨w, hw_smooth, hw_pos, hw_ode, hw_bc0, hw_bch, hwh_lt⟩ :=
    exists_colony_bvp ha hd₀ hc₀ hh
  let c : ℝ → ℝ := fun z ↦
    if z ≤ 0 then ((w 0 - c₀) / a) * z + w 0
    else if z ≤ h then w z
    else w h
  have hc0 : c 0 = w 0 := by simp [c]
  have hch : c h = w h := by simp [c, not_le.mpr hh]
  have hc_agar : ∀ z ≤ 0, c z = ((c 0 - c₀) / a) * z + c 0 := fun z hz ↦ by simp [c, hz, hc0]
  have hc_col : EqOn c w (Icc 0 h) := fun z hz ↦ by
    rcases hz.1.eq_or_lt with rfl | hz_pos
    · exact hc0
    · simp [c, not_le.mpr hz_pos, hz.2]
  have hc_top : ∀ z ≥ h, c z = c h := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hz_gt
    · rfl
    · simp [c, not_le.mpr (hh.trans hz_gt), not_le.mpr hz_gt, hch]
  have hcont_nonneg : ContinuousOn c (Ici 0) := by
    rw [← Icc_union_Ici_eq_Ici hh.le]
    exact (hw_smooth.continuousOn.congr hc_col).union_of_isClosed
      (continuousOn_const.congr fun z hz ↦ hc_top z hz) isClosed_Icc isClosed_Ici
  have hc_cont : Continuous c := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact (((continuousOn_const.mul continuousOn_id).add continuousOn_const).congr
      fun z hz ↦ hc_agar z hz).union_of_isClosed hcont_nonneg isClosed_Iic isClosed_Ici
  have hc_smooth_col : ContDiffOn ℝ ∞ c (Icc 0 h) := hw_smooth.congr hc_col
  have hc_c2_agar : ContDiffOn ℝ 2 c (Icc (-a) 0) :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).congr fun z hz ↦ hc_agar z hz.2
  have hc_deriv_agar : ∀ z ∈ Icc (-a) 0, derivWithin c (Icc (-a) 0) z = (c 0 - c₀) / a := fun z hz ↦
    by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((c 0 - c₀) / a) * s + c 0) ((c 0 - c₀) / a) z := by
      simpa using ((hasDerivAt_id' z).const_mul ((c 0 - c₀) / a)).add_const (c 0)
    have hdw : HasDerivWithinAt c ((c 0 - c₀) / a) (Icc (-a) 0) z :=
      hlin.hasDerivWithinAt.congr (fun s (hs : s ∈ Icc (-a) 0) ↦ hc_agar s hs.2) (hc_agar z hz.2)
    exact hdw.derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr ha) z hz)
  have hc_ode_agar : ∀ z ∈ Ioo (-a) 0, deriv (deriv c) z = 0 := fun z hz ↦ by
    have hev : deriv c =ᶠ[𝓝 z] fun _ ↦ (c 0 - c₀) / a := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      have hlin : HasDerivAt (fun t : ℝ ↦ ((c 0 - c₀) / a) * t + c 0) ((c 0 - c₀) / a) s := by
        simpa using ((hasDerivAt_id' s).const_mul ((c 0 - c₀) / a)).add_const (c 0)
      exact (hlin.congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs.2) fun t ht ↦ hc_agar t ht.le)).deriv
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
  have hc_ode_col : ∀ z ∈ Ioo 0 h, deriv (deriv c) z = monodRate (c z) := fun z hz ↦ by
    have hev1 : deriv c =ᶠ[𝓝 z] deriv w := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      exact Filter.EventuallyEq.deriv_eq
        (eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) fun _ ht ↦ hc_col ht)
    rw [Filter.EventuallyEq.deriv_eq hev1, hw_ode z hz, hc_col (Ioo_subset_Icc_self hz)]
  have hc_neg_a : c (-a) = c₀ := by
    rw [hc_agar (-a) (by linarith)]; field_simp [ha.ne']; ring
  have hc_nn : ∀ z ∈ Icc (-a) h, 0 ≤ c z := fun z hz ↦ by
    rcases le_or_gt z 0 with hz0 | hz0
    · rw [hc_agar z hz0]
      have hw0_pos : 0 < c 0 := by rw [hc0]; exact hw_pos 0 ⟨le_rfl, hh.le⟩
      have hconv : ((c 0 - c₀) / a) * z + c 0 = ((-z) / a) * c₀ + ((a + z) / a) * c 0 := by
        field_simp [ha.ne']; ring
      rw [hconv]
      have h1 : 0 ≤ (-z) / a := div_nonneg (by linarith) ha.le
      have h2 : 0 ≤ (a + z) / a := div_nonneg (by linarith [hz.1]) ha.le
      nlinarith
    · rw [hc_col ⟨hz0.le, hz.2⟩]; exact (hw_pos z ⟨hz0.le, hz.2⟩).le
  have hc_flux : derivWithin c (Icc 0 h) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 := by
    rw [derivWithin_congr hc_col hc0, hw_bc0, hc_deriv_agar 0 ⟨by linarith, le_rfl⟩, hc0]; ring
  have hc_top_bc : derivWithin c (Icc 0 h) h = 0 := by rw [derivWithin_congr hc_col hch, hw_bch]
  exact ⟨c, hc_cont,
    ⟨hc_cont.continuousOn, hc_nn, hc_c2_agar, hc_ode_agar, hc_smooth_col.of_le (by simp),
      hc_ode_col, hc_flux, hc_neg_a, hc_top_bc⟩,
    hc_smooth_col, hc_agar, hc_top, by rw [hch]; exact hw_pos h ⟨hh.le, le_rfl⟩,
    by rw [hch]; exact hwh_lt⟩

/-- Existence and uniqueness (on `[-a, h]`) of the vertical steady-state nutrient profile for
positive `a`, `d₀`, `c₀`, and `h`. -/
theorem existsUnique_isVerticalSteadySol {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    ∃ c : ℝ → ℝ, IsVerticalSteadySol a d₀ c₀ h c ∧
      ∀ c' : ℝ → ℝ, IsVerticalSteadySol a d₀ c₀ h c' → EqOn c' c (Icc (-a) h) := by
  obtain ⟨c, _, hc, _⟩ := exists_isVerticalSteadySol_full ha hd₀ hc₀ hh
  exact ⟨c, hc, fun _ hc' ↦ isVerticalSteadySol_unique ha hd₀ hh hc' hc⟩

/-- Canonical steady-state vertical nutrient profile `c_{a, h}(z)` for agar thickness `a`,
diffusivity ratio `d₀`, substrate boundary concentration `c₀`, and colony height `h`, extended
linearly for `z ≤ 0` and constantly for `z ≥ h` when all parameters are positive. -/
def verticalSteadySol (a d₀ c₀ h : ℝ) : ℝ → ℝ :=
  if hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h then
    (exists_isVerticalSteadySol_full hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2).choose
  else fun _ ↦ 0

section CanonicalSol

variable {a d₀ c₀ h : ℝ}

private lemma verticalSteadySol_choose_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) :
    Continuous (verticalSteadySol a d₀ c₀ h) ∧
      IsVerticalSteadySol a d₀ c₀ h (verticalSteadySol a d₀ c₀ h) ∧
      ContDiffOn ℝ ∞ (verticalSteadySol a d₀ c₀ h) (Icc 0 h) ∧
      (∀ z ≤ 0, verticalSteadySol a d₀ c₀ h z =
        ((verticalSteadySol a d₀ c₀ h 0 - c₀) / a) * z + verticalSteadySol a d₀ c₀ h 0) ∧
      (∀ z ≥ h, verticalSteadySol a d₀ c₀ h z = verticalSteadySol a d₀ c₀ h h) ∧
      0 < verticalSteadySol a d₀ c₀ h h ∧ verticalSteadySol a d₀ c₀ h h < c₀ := by
  have hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h := ⟨ha, hd₀, hc₀, hh⟩
  rw [verticalSteadySol, dite_eq_left hpos]
  exact (exists_isVerticalSteadySol_full ha hd₀ hc₀ hh).choose_spec

/-- The canonical profile `verticalSteadySol a d₀ c₀ h` satisfies `IsVerticalSteadySol`. -/
theorem verticalSteadySol_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    IsVerticalSteadySol a d₀ c₀ h (verticalSteadySol a d₀ c₀ h) :=
  (verticalSteadySol_choose_spec ha hd₀ hc₀ hh).2.1

/-- Any solution of `IsVerticalSteadySol a d₀ c₀ h` agrees on `[-a, h]` with
`verticalSteadySol a d₀ c₀ h`. -/
theorem verticalSteadySol_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {c : ℝ → ℝ} (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    EqOn c (verticalSteadySol a d₀ c₀ h) (Icc (-a) h) :=
  isVerticalSteadySol_unique ha hd₀ hh hc (verticalSteadySol_spec ha hd₀ hc₀ hh)

/-- Global continuity of the canonical extension `verticalSteadySol a d₀ c₀ h`. -/
theorem continuous_verticalSteadySol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    Continuous (verticalSteadySol a d₀ c₀ h) :=
  (verticalSteadySol_choose_spec ha hd₀ hc₀ hh).1

/-- Bottom substrate Dirichlet value `verticalSteadySol a d₀ c₀ h (-a) = c₀`. -/
theorem verticalSteadySol_at_neg_agar (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    verticalSteadySol a d₀ c₀ h (-a) = c₀ :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).at_neg_agar

/-- Linear nutrient profile across the agar layer (and for all `z ≤ 0`). -/
theorem verticalSteadySol_agar_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ≤ 0) :
    verticalSteadySol a d₀ c₀ h z =
      ((verticalSteadySol a d₀ c₀ h 0 - c₀) / a) * z + verticalSteadySol a d₀ c₀ h 0 :=
  (verticalSteadySol_choose_spec ha hd₀ hc₀ hh).2.2.2.1 z hz

/-- Constant slope of `verticalSteadySol a d₀ c₀ h` across the agar layer `[-a, 0]`. -/
theorem derivWithin_verticalSteadySol_agar (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Icc (-a) 0) :
    derivWithin (verticalSteadySol a d₀ c₀ h) (Icc (-a) 0) z =
      (verticalSteadySol a d₀ c₀ h 0 - c₀) / a :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).derivWithin_agar ha hz

/-- `C^∞` smoothness of `verticalSteadySol a d₀ c₀ h` on the closed colony interval `[0, h]`. -/
theorem contDiffOn_verticalSteadySol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ContDiffOn ℝ ∞ (verticalSteadySol a d₀ c₀ h) (Icc 0 h) :=
  (verticalSteadySol_choose_spec ha hd₀ hc₀ hh).2.2.1

/-- `HasDerivWithinAt` on `[0, h]` for `verticalSteadySol a d₀ c₀ h`. -/
theorem hasDerivWithinAt_verticalSteadySol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z : ℝ} (hz : z ∈ Icc 0 h) :
    HasDerivWithinAt (verticalSteadySol a d₀ c₀ h)
      (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z) (Icc 0 h) z :=
  c2_hasDerivWithinAt hh (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony hz

/-- Interior differentiability `HasDerivAt` on `(0, h)` for `verticalSteadySol a d₀ c₀ h`. -/
theorem hasDerivAt_verticalSteadySol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z : ℝ} (hz : z ∈ Ioo 0 h) :
    HasDerivAt (verticalSteadySol a d₀ c₀ h)
      (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z) z :=
  c2_hasDerivAt_of_mem_Ioo hh (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony hz

/-- Agreement of `deriv` and `derivWithin (Icc 0 h)` on the open colony interval `(0, h)`. -/
theorem deriv_verticalSteadySol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Ioo 0 h) :
    deriv (verticalSteadySol a d₀ c₀ h) z =
      derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z :=
  (hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh hz).deriv

/-- Reaction-diffusion ODE `c'' = monodRate c` on `(0, h)` for `verticalSteadySol`. -/
theorem deriv2_verticalSteadySol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Ioo 0 h) :
    deriv (deriv (verticalSteadySol a d₀ c₀ h)) z =
      monodRate (verticalSteadySol a d₀ c₀ h z) :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).deriv2_colony hz

/-- Robin flux boundary condition at `z = 0^+` for `verticalSteadySol`. -/
theorem derivWithin_verticalSteadySol_colony_zero (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) :
    derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 =
      (d₀ / a) * (verticalSteadySol a d₀ c₀ h 0 - c₀) :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).derivWithin_colony_zero ha

/-- No-flux Neumann boundary condition at `z = h` for `verticalSteadySol`. -/
theorem derivWithin_verticalSteadySol_at_height (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) h = 0 :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).derivWithin_at_height

/-- Integral representation `-c'(z) = ∫_z^h monodRate (c s) ds` for `verticalSteadySol`. -/
theorem neg_derivWithin_verticalSteadySol_eq_integral (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z : ℝ} (hz : z ∈ Icc 0 h) :
    -derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z =
      ∫ s in z..h, monodRate (verticalSteadySol a d₀ c₀ h s) :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).neg_derivWithin_eq_integral ha.le hh hz

/-- Total colony uptake integral for `verticalSteadySol`. -/
theorem integral_monodRate_verticalSteadySol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) :
    (∫ z in (0 : ℝ)..h, monodRate (verticalSteadySol a d₀ c₀ h z)) =
        -derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 ∧
      (∫ z in (0 : ℝ)..h, monodRate (verticalSteadySol a d₀ c₀ h z)) =
        (d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).integral_monodRate_eq ha hh

/-- First-integral energy identity for `verticalSteadySol` on `[0, h]`. -/
theorem sq_derivWithin_verticalSteadySol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Icc 0 h) :
    (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z) ^ 2 =
      2 * (monodPotential (verticalSteadySol a d₀ c₀ h z) -
        monodPotential (verticalSteadySol a d₀ c₀ h h)) :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).sq_derivWithin_colony ha.le hh hz

/-- `derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h)` is strictly increasing on `[0, h]`. -/
theorem strictMonoOn_derivWithin_verticalSteadySol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) :
    StrictMonoOn (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h)) (Icc 0 h) := by
  have hspec := verticalSteadySol_choose_spec ha hd₀ hc₀ hh
  have hc := hspec.2.1
  have hch_pos : 0 < verticalSteadySol a d₀ c₀ h h := hspec.2.2.2.2.2.1
  have hderiv_nonpos : ∀ z ∈ Icc 0 h,
      derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z ≤ 0 := fun z hz ↦ by
    have hint := hc.neg_derivWithin_eq_integral ha.le hh hz
    have hnn : 0 ≤ ∫ s in z..h, monodRate (verticalSteadySol a d₀ c₀ h s) :=
      intervalIntegral.integral_nonneg hz.2 fun s hs ↦
        monodRate_nonneg (hc.nonneg ⟨by linarith [hz.1, hs.1], hs.2⟩)
    linarith
  have hc_anti : AntitoneOn (verticalSteadySol a d₀ c₀ h) (Icc 0 h) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hc.contDiffOn_colony.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun z hz ↦ (hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh hz)
        |>.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro z hz
      rw [deriv_verticalSteadySol_colony ha hd₀ hc₀ hh hz]
      exact hderiv_nonpos z (Ioo_subset_Icc_self hz)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 h)
    (c2_continuousOn_derivWithin hh hc.contDiffOn_colony) fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [hc.deriv_derivWithin_colony hz]
  exact monodRate_pos (hch_pos.trans_le (hc_anti (Ioo_subset_Icc_self hz) ⟨hh.le, le_rfl⟩ hz.2.le))

/-- Strict negativity `c'(z) < 0` for `z ∈ [0, h)`. -/
theorem derivWithin_verticalSteadySol_neg (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Ico 0 h) :
    derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z < 0 := by
  have hlt := strictMonoOn_derivWithin_verticalSteadySol ha hd₀ hc₀ hh
    (Ico_subset_Icc_self hz) ⟨hh.le, le_rfl⟩ hz.2
  rwa [derivWithin_verticalSteadySol_at_height ha hd₀ hc₀ hh] at hlt

/-- Nonpositivity `c'(z) ≤ 0` for `z ∈ [0, h]`. -/
theorem derivWithin_verticalSteadySol_nonpos (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z : ℝ} (hz : z ∈ Icc 0 h) :
    derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z ≤ 0 := by
  rcases hz.2.eq_or_lt with rfl | hlt
  · rw [derivWithin_verticalSteadySol_at_height ha hd₀ hc₀ hh]
  · exact (derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh ⟨hz.1, hlt⟩).le

/-- Strict decrease of `verticalSteadySol a d₀ c₀ h` across the colony layer `[0, h]`. -/
theorem strictAntiOn_verticalSteadySol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : StrictAntiOn (verticalSteadySol a d₀ c₀ h) (Icc 0 h) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 h)
    (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [deriv_verticalSteadySol_colony ha hd₀ hc₀ hh hz]
  exact derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh (Ioo_subset_Ico_self hz)

/-- Endpoint inequalities `0 < c(h) < c(0) < c₀` for `verticalSteadySol a d₀ c₀ h`. -/
theorem verticalSteadySol_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    0 < verticalSteadySol a d₀ c₀ h h ∧
      verticalSteadySol a d₀ c₀ h h < verticalSteadySol a d₀ c₀ h 0 ∧
      verticalSteadySol a d₀ c₀ h 0 < c₀ := by
  have hch_pos := (verticalSteadySol_choose_spec ha hd₀ hc₀ hh).2.2.2.2.2.1
  have hch_lt_c0 :=
    strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh
  have hderiv0_neg := derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh ⟨le_rfl, hh⟩
  rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh] at hderiv0_neg
  have hc0_lt : verticalSteadySol a d₀ c₀ h 0 < c₀ := by
    linarith [(mul_neg_iff.mp hderiv0_neg).resolve_right fun h ↦ by linarith [div_pos hd₀ ha]]
  exact ⟨hch_pos, hch_lt_c0, hc0_lt⟩

/-- Strict decrease of `verticalSteadySol a d₀ c₀ h` across the full domain `[-a, h]`. -/
theorem strictAntiOn_verticalSteadySol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    StrictAntiOn (verticalSteadySol a d₀ c₀ h) (Icc (-a) h) := by
  have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh
  have hslope_neg : (verticalSteadySol a d₀ c₀ h 0 - c₀) / a < 0 :=
    div_neg_of_neg_of_pos (by linarith [hb.2.2]) ha
  have hagar_anti : StrictAntiOn (verticalSteadySol a d₀ c₀ h) (Icc (-a) 0) := fun x hx y hy hxy ↦
    by
    rw [verticalSteadySol_agar_eq ha hd₀ hc₀ hh hx.2, verticalSteadySol_agar_eq ha hd₀ hc₀ hh hy.2]
    nlinarith
  intro x hx y hy hxy
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hagar_anti ⟨hx.1, hxy.le.trans hy0⟩ ⟨hy.1, hy0⟩ hxy
  · rcases le_or_gt x 0 with hx0 | hx0
    · exact (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩ ⟨hy0.le, hy.2⟩ hy0)
        |>.trans_le (hagar_anti.antitoneOn ⟨hx.1, hx0⟩ ⟨by linarith, le_rfl⟩ hx0)
    · exact strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨hx0.le, hx.2⟩ ⟨hy0.le, hy.2⟩ hxy

/-- Strict positivity `0 < verticalSteadySol a d₀ c₀ h z` for every `z ∈ [-a, h]`. -/
theorem verticalSteadySol_pos (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Icc (-a) h) : 0 < verticalSteadySol a d₀ c₀ h z :=
  (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.trans_le
    ((strictAntiOn_verticalSteadySol ha hd₀ hc₀ hh).antitoneOn hz ⟨by linarith, le_rfl⟩ hz.2)

/-- Strict upper bound `verticalSteadySol a d₀ c₀ h z < c₀` for every `z ∈ (-a, h]`. -/
theorem verticalSteadySol_lt_c₀ (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Ioc (-a) h) : verticalSteadySol a d₀ c₀ h z < c₀ := by
  have hlt := strictAntiOn_verticalSteadySol ha hd₀ hc₀ hh
    ⟨le_rfl, by linarith⟩ (Ioc_subset_Icc_self hz) hz.1
  rwa [verticalSteadySol_at_neg_agar ha hd₀ hc₀ hh] at hlt

/-- Non-strict upper bound `verticalSteadySol a d₀ c₀ h z ≤ c₀` for every `z ∈ [-a, h]`. -/
theorem verticalSteadySol_le_c₀ (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Icc (-a) h) : verticalSteadySol a d₀ c₀ h z ≤ c₀ := by
  rcases hz.1.eq_or_lt with rfl | hlt
  · rw [verticalSteadySol_at_neg_agar ha hd₀ hc₀ hh]
  · exact (verticalSteadySol_lt_c₀ ha hd₀ hc₀ hh ⟨hlt, hz.2⟩).le

/-- Signed first-integral velocity identity
`c'(z) = -Real.sqrt (2 * (monodPotential (c z) - monodPotential (c h)))` on `[0, h]`. -/
theorem derivWithin_verticalSteadySol_eq_neg_sqrt (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z : ℝ} (hz : z ∈ Icc 0 h) :
    derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z =
      -Real.sqrt (2 * (monodPotential (verticalSteadySol a d₀ c₀ h z) -
        monodPotential (verticalSteadySol a d₀ c₀ h h))) := by
  rw [← sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh hz, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (derivWithin_verticalSteadySol_nonpos ha hd₀ hc₀ hh hz), neg_neg]

/-- Any solution of `IsVerticalSteadySol` is `C^∞` on `[0, h]`. -/
theorem IsVerticalSteadySol.contDiffOn_infty_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {c : ℝ → ℝ} (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    ContDiffOn ℝ ∞ c (Icc 0 h) :=
  (contDiffOn_verticalSteadySol_colony ha hd₀ hc₀ hh).congr
    ((verticalSteadySol_eq ha hd₀ hc₀ hh hc).mono (Icc_subset_Icc_left (by linarith)))

/-- Any solution of `IsVerticalSteadySol` is strictly decreasing on `[0, h]`. -/
theorem IsVerticalSteadySol.strictAntiOn_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {c : ℝ → ℝ} (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    StrictAntiOn c (Icc 0 h) := fun x hx y hy hxy ↦ by
  have heq := verticalSteadySol_eq ha hd₀ hc₀ hh hc
  rw [heq ⟨by linarith [hx.1], hx.2⟩, heq ⟨by linarith [hy.1], hy.2⟩]
  exact strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh hx hy hxy

/-- Any solution of `IsVerticalSteadySol` is strictly decreasing on `[-a, h]`. -/
theorem IsVerticalSteadySol.strictAntiOn (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {c : ℝ → ℝ} (hc : IsVerticalSteadySol a d₀ c₀ h c) : StrictAntiOn c (Icc (-a) h) :=
  fun x hx y hy hxy ↦ by
  have heq := verticalSteadySol_eq ha hd₀ hc₀ hh hc
  rw [heq hx, heq hy]; exact strictAntiOn_verticalSteadySol ha hd₀ hc₀ hh hx hy hxy

/-- Any solution of `IsVerticalSteadySol` has strictly increasing derivative on `[0, h]`. -/
theorem IsVerticalSteadySol.strictMonoOn_derivWithin (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {c : ℝ → ℝ} (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    StrictMonoOn (derivWithin c (Icc 0 h)) (Icc 0 h) := fun x hx y hy hxy ↦ by
  have heq : EqOn c (verticalSteadySol a d₀ c₀ h) (Icc 0 h) :=
    (verticalSteadySol_eq ha hd₀ hc₀ hh hc).mono (Icc_subset_Icc_left (by linarith))
  rw [derivWithin_congr heq (heq hx), derivWithin_congr heq (heq hy)]
  exact strictMonoOn_derivWithin_verticalSteadySol ha hd₀ hc₀ hh hx hy hxy

/-- Any solution of `IsVerticalSteadySol` satisfies `0 < c h < c 0 < c₀`. -/
theorem IsVerticalSteadySol.bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {c : ℝ → ℝ} (hc : IsVerticalSteadySol a d₀ c₀ h c) : 0 < c h ∧ c h < c 0 ∧ c 0 < c₀ := by
  have heq := verticalSteadySol_eq ha hd₀ hc₀ hh hc
  rw [heq ⟨by linarith, le_rfl⟩, heq ⟨by linarith, hh.le⟩]
  exact verticalSteadySol_bounds ha hd₀ hc₀ hh

end CanonicalSol

/-! ### Comparative statics in agar thickness `a` and colony height `h` -/

private lemma colony_difference_strict_pos {c₁ c₂ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hc₁ : ContDiffOn ℝ 2 c₁ (Icc 0 h)) (hc₂ : ContDiffOn ℝ 2 c₂ (Icc 0 h))
    (hnn₁ : ∀ z ∈ Icc 0 h, 0 ≤ c₁ z) (hnn₂ : ∀ z ∈ Icc 0 h, 0 ≤ c₂ z)
    (hode₁ : ∀ z ∈ Ioo 0 h, deriv (deriv c₁) z = monodRate (c₁ z))
    (hode₂ : ∀ z ∈ Ioo 0 h, deriv (deriv c₂) z = monodRate (c₂ z))
    (hbc_h : derivWithin c₁ (Icc 0 h) h = 0 ∧ derivWithin c₂ (Icc 0 h) h = 0)
    (h0 : c₂ 0 < c₁ 0) : ∀ z ∈ Icc 0 h, c₂ z < c₁ z := by
  let u : ℝ → ℝ := fun z ↦ c₁ z - c₂ z
  let du : ℝ → ℝ := fun z ↦ derivWithin c₁ (Icc 0 h) z - derivWithin c₂ (Icc 0 h) z
  have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 h) := hc₁.sub hc₂
  by_contra hnot; push Not at hnot
  obtain ⟨z_bad, hz_bad_mem, hz_bad_le⟩ := hnot
  let S : Set ℝ := Icc 0 h ∩ u ⁻¹' Iic 0
  have hS_ne : S.Nonempty := ⟨z_bad, hz_bad_mem, show u z_bad ≤ 0 by dsimp [u]; linarith⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hz ↦ hz.1.1⟩
  let z₀ : ℝ := sInf S
  have hS_closed : IsClosed S :=
    hu_c2.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hz₀_mem : z₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hz₀_pos : 0 < z₀ := lt_of_le_of_ne hz₀_mem.1.1 fun h0eq ↦ by
    have hle : u 0 ≤ 0 := h0eq ▸ hz₀_mem.2; dsimp [u] at hle; linarith
  have hu_pos_before : ∀ z ∈ Ico 0 z₀, 0 < u z := fun z hz ↦ by
    by_contra hle; push Not at hle
    linarith [hz.2, csInf_le hS_bdd ⟨⟨hz.1, hz.2.le.trans hz₀_mem.1.2⟩, hle⟩]
  have hne : (𝓝[Ico 0 z₀] z₀).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ico hz₀_pos.ne]; exact ⟨hz₀_pos.le, le_rfl⟩
  have hu_z₀ : u z₀ = 0 := by
    refine le_antisymm hz₀_mem.2 ?_
    have hcont : ContinuousOn u (Icc 0 z₀) :=
      hu_c2.continuousOn.mono (Icc_subset_Icc_right hz₀_mem.1.2)
    have hlim : Tendsto u (𝓝[Ico 0 z₀] z₀) (𝓝 (u z₀)) :=
      (hcont z₀ ⟨hz₀_pos.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono z₀ Ico_subset_Icc_self)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ (hu_pos_before s hs).le)
  have hdu_z₀_le : du z₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hdu_eq : HasDerivWithinAt u (du z₀) (Icc 0 z₀) z₀ :=
      ((c2_hasDerivWithinAt hh hc₁ hz₀_mem.1).sub
        (c2_hasDerivWithinAt hh hc₂ hz₀_mem.1)).mono (Icc_subset_Icc_right hz₀_mem.1.2)
    have hslope : Tendsto (fun s ↦ (s - z₀)⁻¹ * (u s - u z₀)) (𝓝[Ico 0 z₀] z₀) (𝓝 (du z₀)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hdu_eq
      have hsub_ne : Ico 0 z₀ ⊆ Icc 0 z₀ \ {z₀} := fun _ hs ↦ ⟨⟨hs.1, hs.2.le⟩, hs.2.ne⟩
      refine (h1.mono_left (nhdsWithin_mono z₀ hsub_ne)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [slope_def_field, inv_mul_eq_div]
    obtain ⟨s, hs_pos, hs_mem⟩ :=
      ((hslope.eventually (Ioi_mem_nhds hpos)).and self_mem_nhdsWithin).exists
    have hnum_pos : 0 < u s - u z₀ := by rw [hu_z₀, sub_zero]; exact hu_pos_before s hs_mem
    linarith [mul_neg_of_neg_of_pos (inv_neg''.mpr (sub_neg.mpr hs_mem.2)) hnum_pos]
  rcases hdu_z₀_le.eq_or_lt with hdu_zero | hdu_neg
  · have heq := colony_ivp_unique hz₀_pos le_rfl hz₀_mem.1.2 hc₁ hc₂ hnn₁ hnn₂ hode₁ hode₂
      (Or.inr ⟨by dsimp [u] at hu_z₀; linarith, by dsimp [du] at hdu_zero; linarith⟩)
    linarith [heq ⟨le_rfl, hz₀_pos.le⟩]
  · have hz₀_lt_h : z₀ < h := lt_of_le_of_ne hz₀_mem.1.2 fun heq ↦ by
      have : du h = 0 := by simp [du, hbc_h.1, hbc_h.2]
      rw [heq] at hdu_neg; linarith
    have heq := colony_difference_eq_zero hz₀_lt_h hz₀_pos.le le_rfl
      hc₁ hc₂ hnn₁ hnn₂ hode₁ hode₂
      (by rw [show c₁ z₀ - c₂ z₀ = 0 from hu_z₀, zero_mul])
      (by rw [hbc_h.1, hbc_h.2, sub_self, mul_zero])
    have hdu_zero : du z₀ = 0 := by
      have hzero : EqOn u (fun _ ↦ 0) (Icc z₀ h) := fun s hs ↦ by dsimp [u]; linarith [heq hs]
      have h1 : derivWithin u (Icc z₀ h) z₀ = 0 := by
        rw [derivWithin_congr hzero (hzero ⟨le_rfl, hz₀_lt_h.le⟩)]
        exact (hasDerivWithinAt_const z₀ (Icc z₀ h) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Icc hz₀_lt_h z₀ ⟨le_rfl, hz₀_lt_h.le⟩)
      have h2 : HasDerivWithinAt u (du z₀) (Icc z₀ h) z₀ :=
        ((c2_hasDerivWithinAt hh hc₁ hz₀_mem.1).sub
          (c2_hasDerivWithinAt hh hc₂ hz₀_mem.1)).mono (Icc_subset_Icc_left hz₀_pos.le)
      rw [← h2.derivWithin (uniqueDiffOn_Icc hz₀_lt_h z₀ ⟨le_rfl, hz₀_lt_h.le⟩), h1]
    linarith

/-- Monotonicity in agar thickness `a`: increasing `a` strictly decreases the nutrient profile on
`[-a₁, h]`. -/
theorem verticalSteadySol_strictAnti_agar {a₁ a₂ d₀ c₀ h : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) {z : ℝ} (hz : z ∈ Icc (-a₁) h) :
    verticalSteadySol a₂ d₀ c₀ h z < verticalSteadySol a₁ d₀ c₀ h z := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  set c₁ := verticalSteadySol a₁ d₀ c₀ h
  set c₂ := verticalSteadySol a₂ d₀ c₀ h
  have hc₁_spec : IsVerticalSteadySol a₁ d₀ c₀ h c₁ := verticalSteadySol_spec ha₁ hd₀ hc₀ hh
  have hc₂_spec : IsVerticalSteadySol a₂ d₀ c₀ h c₂ := verticalSteadySol_spec ha₂ hd₀ hc₀ hh
  have hc₂_neg_a₁ : c₂ (-a₁) < c₀ :=
    verticalSteadySol_lt_c₀ ha₂ hd₀ hc₀ hh ⟨by linarith, by linarith⟩
  have hzero_lt : c₂ 0 < c₁ 0 := by
    by_contra hge; push Not at hge
    rcases hge.eq_or_lt with h0eq | h0lt
    · have hcol_eq : EqOn c₁ c₂ (Icc 0 h) :=
        colony_difference_eq_zero hh le_rfl le_rfl hc₁_spec.contDiffOn_colony
          hc₂_spec.contDiffOn_colony
          (fun s hs ↦ hc₁_spec.nonneg ⟨by linarith [hs.1], hs.2⟩)
          (fun s hs ↦ hc₂_spec.nonneg ⟨by linarith [hs.1], hs.2⟩)
          (fun _ hs ↦ hc₁_spec.deriv2_colony hs) (fun _ hs ↦ hc₂_spec.deriv2_colony hs)
          (by rw [show c₁ 0 - c₂ 0 = 0 by linarith, zero_mul])
          (by rw [hc₁_spec.derivWithin_at_height, hc₂_spec.derivWithin_at_height,
            sub_self, mul_zero])
      have hd0_eq : derivWithin c₁ (Icc 0 h) 0 = derivWithin c₂ (Icc 0 h) 0 :=
        derivWithin_congr hcol_eq (hcol_eq ⟨le_rfl, hh.le⟩)
      rw [hc₁_spec.derivWithin_colony_zero ha₁, hc₂_spec.derivWithin_colony_zero ha₂,
        h0eq] at hd0_eq
      have hdiff_neg : c₂ 0 - c₀ < 0 := by linarith [(verticalSteadySol_bounds ha₂ hd₀ hc₀ hh).2.2]
      have hda_eq : d₀ / a₁ = d₀ / a₂ := mul_right_cancel₀ hdiff_neg.ne hd0_eq
      field_simp [ha₁.ne', ha₂.ne'] at hda_eq; linarith
    · have hc₁_neg : c₁ (-a₁) = c₀ := hc₁_spec.at_neg_agar
      let d_lin : ℝ → ℝ := fun s ↦ c₁ s - c₂ s
      have hd_cont : ContinuousOn d_lin (Icc (-a₁) 0) :=
        hc₁_spec.contDiffOn_agar.continuousOn.sub
          (hc₂_spec.contDiffOn_agar.continuousOn.mono (Icc_subset_Icc_left (by linarith)))
      obtain ⟨z_star, hz_star_mem, hz_star_eq⟩ :=
        intermediate_value_Icc' (by linarith : -a₁ ≤ 0) hd_cont
          (show (0 : ℝ) ∈ Icc (d_lin 0) (d_lin (-a₁)) from
            ⟨by dsimp [d_lin]; linarith, by dsimp [d_lin]; linarith⟩)
      have hz_star_lt : z_star < 0 := lt_of_le_of_ne hz_star_mem.2 fun heq ↦ by
        rw [heq] at hz_star_eq; dsimp [d_lin] at hz_star_eq; linarith
      let a_hat : ℝ := -z_star
      have ha_hat_pos : 0 < a_hat := by dsimp [a_hat]; linarith
      let c_hat : ℝ := c₁ (-a_hat)
      have hc_hat_eq : c₂ (-a_hat) = c_hat := by
        dsimp [d_lin] at hz_star_eq; dsimp [c_hat, a_hat]; rw [neg_neg]; linarith
      have hsub1 : Icc (-a_hat) h ⊆ Icc (-a₁) h := Icc_subset_Icc_left (by linarith [hz_star_mem.1])
      have hsub1_ag : Icc (-a_hat) 0 ⊆ Icc (-a₁) 0 :=
        Icc_subset_Icc_left (by linarith [hz_star_mem.1])
      have hsub2 : Icc (-a_hat) h ⊆ Icc (-a₂) h := Icc_subset_Icc_left (by linarith [hz_star_mem.1])
      have hsub2_ag : Icc (-a_hat) 0 ⊆ Icc (-a₂) 0 :=
        Icc_subset_Icc_left (by linarith [hz_star_mem.1])
      have hdw1 : derivWithin c₁ (Icc (-a_hat) 0) 0 = derivWithin c₁ (Icc (-a₁) 0) 0 :=
        ((c2_hasDerivWithinAt (neg_lt_zero.mpr ha₁) hc₁_spec.contDiffOn_agar
          ⟨by linarith, le_rfl⟩).mono hsub1_ag).derivWithin
          (uniqueDiffOn_Icc (neg_lt_zero.mpr ha_hat_pos) 0 ⟨by linarith, le_rfl⟩)
      have hdw2 : derivWithin c₂ (Icc (-a_hat) 0) 0 = derivWithin c₂ (Icc (-a₂) 0) 0 :=
        ((c2_hasDerivWithinAt (neg_lt_zero.mpr ha₂) hc₂_spec.contDiffOn_agar
          ⟨by linarith, le_rfl⟩).mono hsub2_ag).derivWithin
          (uniqueDiffOn_Icc (neg_lt_zero.mpr ha_hat_pos) 0 ⟨by linarith, le_rfl⟩)
      have hsol1_hat : IsVerticalSteadySol a_hat d₀ c_hat h c₁ :=
        ⟨hc₁_spec.continuousOn.mono hsub1, fun _ hs ↦ hc₁_spec.nonneg (hsub1 hs),
          hc₁_spec.contDiffOn_agar.mono hsub1_ag,
          fun _ hs ↦ hc₁_spec.deriv2_agar ⟨by linarith [hs.1, hz_star_mem.1], hs.2⟩,
          hc₁_spec.contDiffOn_colony, fun _ hs ↦ hc₁_spec.deriv2_colony hs,
          by rw [hdw1, hc₁_spec.flux_jump], rfl, hc₁_spec.derivWithin_at_height⟩
      have hsol2_hat : IsVerticalSteadySol a_hat d₀ c_hat h c₂ :=
        ⟨hc₂_spec.continuousOn.mono hsub2, fun _ hs ↦ hc₂_spec.nonneg (hsub2 hs),
          hc₂_spec.contDiffOn_agar.mono hsub2_ag,
          fun _ hs ↦ hc₂_spec.deriv2_agar ⟨by linarith [hs.1, hz_star_mem.1], hs.2⟩,
          hc₂_spec.contDiffOn_colony, fun _ hs ↦ hc₂_spec.deriv2_colony hs,
          by rw [hdw2, hc₂_spec.flux_jump], hc_hat_eq, hc₂_spec.derivWithin_at_height⟩
      have heq_hat := isVerticalSteadySol_unique ha_hat_pos hd₀ hh hsol1_hat hsol2_hat
      linarith [heq_hat ⟨by linarith, hh.le⟩]
  rcases le_or_gt z 0 with hz0 | hz0
  · have hc₁_z : c₁ z = ((c₁ 0 - c₀) / a₁) * z + c₁ 0 :=
      verticalSteadySol_agar_eq ha₁ hd₀ hc₀ hh hz0
    have hc₂_z : c₂ z = ((c₂ 0 - c₀) / a₂) * z + c₂ 0 :=
      verticalSteadySol_agar_eq ha₂ hd₀ hc₀ hh hz0
    have hc₂_neg : c₂ (-a₁) = ((c₂ 0 - c₀) / a₂) * (-a₁) + c₂ 0 :=
      verticalSteadySol_agar_eq ha₂ hd₀ hc₀ hh (by linarith)
    have hconv1 : c₁ z = ((-z) / a₁) * c₁ (-a₁) + ((a₁ + z) / a₁) * c₁ 0 := by
      rw [hc₁_z, hc₁_spec.at_neg_agar]; field_simp [ha₁.ne']; ring
    have hconv2 : c₂ z = ((-z) / a₁) * c₂ (-a₁) + ((a₁ + z) / a₁) * c₂ 0 := by
      rw [hc₂_z, hc₂_neg]; field_simp [ha₁.ne', ha₂.ne']; ring
    have hθ1 : 0 ≤ (-z) / a₁ := div_nonneg (by linarith) ha₁.le
    have hθ2 : 0 ≤ (a₁ + z) / a₁ := div_nonneg (by linarith [hz.1]) ha₁.le
    rw [hconv1, hconv2]
    rcases hθ1.eq_or_lt with h1 | h1
    · have hz_eq0 : z = 0 := by
        have := (div_eq_zero_iff.mp h1.symm).resolve_right ha₁.ne'; linarith
      rw [hz_eq0, neg_zero, zero_div, add_zero, div_self ha₁.ne']; linarith
    · nlinarith [hc₁_spec.at_neg_agar]
  · exact colony_difference_strict_pos hh hc₁_spec.contDiffOn_colony hc₂_spec.contDiffOn_colony
      (fun s hs ↦ hc₁_spec.nonneg ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hc₂_spec.nonneg ⟨by linarith [hs.1], hs.2⟩)
      (fun _ hs ↦ hc₁_spec.deriv2_colony hs) (fun _ hs ↦ hc₂_spec.deriv2_colony hs)
      ⟨hc₁_spec.derivWithin_at_height, hc₂_spec.derivWithin_at_height⟩
      hzero_lt z ⟨hz0.le, hz.2⟩

/-- Monotonicity of the colony derivative in agar thickness `a`: for `0 < a₁ < a₂`,
`c'_{a₁, h}(z) < c'_{a₂, h}(z)` for all `z ∈ [0, h)`. -/
theorem derivWithin_verticalSteadySol_colony_strictMono_agar {a₁ a₂ d₀ c₀ h : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Ico 0 h) :
    derivWithin (verticalSteadySol a₁ d₀ c₀ h) (Icc 0 h) z <
      derivWithin (verticalSteadySol a₂ d₀ c₀ h) (Icc 0 h) z := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  have h1 := neg_derivWithin_verticalSteadySol_eq_integral ha₁ hd₀ hc₀ hh (Ico_subset_Icc_self hz)
  have h2 := neg_derivWithin_verticalSteadySol_eq_integral ha₂ hd₀ hc₀ hh (Ico_subset_Icc_self hz)
  have hsub : Icc z h ⊆ Icc 0 h := Icc_subset_Icc_left hz.1
  have hm1 := continuousOn_monodRate_comp
    ((verticalSteadySol_spec ha₁ hd₀ hc₀ hh).contDiffOn_colony.continuousOn.mono hsub) fun s hs ↦
      (verticalSteadySol_pos ha₁ hd₀ hc₀ hh ⟨by linarith [(hsub hs).1], (hsub hs).2⟩).le
  have hm2 := continuousOn_monodRate_comp
    ((verticalSteadySol_spec ha₂ hd₀ hc₀ hh).contDiffOn_colony.continuousOn.mono hsub) fun s hs ↦
      (verticalSteadySol_pos ha₂ hd₀ hc₀ hh ⟨by linarith [(hsub hs).1], (hsub hs).2⟩).le
  have hδ_pos : ∀ s ∈ Icc z h,
      0 < monodRate (verticalSteadySol a₁ d₀ c₀ h s) -
        monodRate (verticalSteadySol a₂ d₀ c₀ h s) := fun s hs ↦ by
    have hs1 : s ∈ Icc (-a₁) h := ⟨by linarith [hz.1, hs.1], hs.2⟩
    have hs2 : s ∈ Icc (-a₂) h := ⟨by linarith [hz.1, hs.1], hs.2⟩
    linarith [strictMonoOn_monodRate
      (mem_Ioi.mpr (by linarith [verticalSteadySol_pos ha₂ hd₀ hc₀ hh hs2]))
      (mem_Ioi.mpr (by linarith [verticalSteadySol_pos ha₁ hd₀ hc₀ hh hs1]))
      (verticalSteadySol_strictAnti_agar ha₁ ha hd₀ hc₀ hh hs1)]
  have hint_pos : 0 < ∫ s in z..h,
      (monodRate (verticalSteadySol a₁ d₀ c₀ h s) - monodRate (verticalSteadySol a₂ d₀ c₀ h s)) :=
    intervalIntegral.integral_pos hz.2 (hm1.sub hm2)
      (fun s hs ↦ (hδ_pos s (Ioc_subset_Icc_self hs)).le)
      ⟨z, ⟨le_rfl, hz.2.le⟩, hδ_pos z ⟨le_rfl, hz.2.le⟩⟩
  rw [intervalIntegral.integral_sub (hm1.mono (by rw [uIcc_of_le hz.2.le])).intervalIntegrable
    (hm2.mono (by rw [uIcc_of_le hz.2.le])).intervalIntegrable] at hint_pos
  linarith

/-- Monotonicity of the agar slope in agar thickness `a`: for `0 < a₁ < a₂`,
`c'_{a₁, h}(z) < c'_{a₂, h}(z)` for all `z ∈ [-a₁, 0]`. -/
theorem derivWithin_verticalSteadySol_agar_strictMono_agar {a₁ a₂ d₀ c₀ h : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {z : ℝ} (hz : z ∈ Icc (-a₁) 0) :
    derivWithin (verticalSteadySol a₁ d₀ c₀ h) (Icc (-a₁) 0) z <
      derivWithin (verticalSteadySol a₂ d₀ c₀ h) (Icc (-a₂) 0) z := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  have h0 := derivWithin_verticalSteadySol_colony_strictMono_agar ha₁ ha hd₀ hc₀ hh ⟨le_rfl, hh⟩
  rw [derivWithin_verticalSteadySol_colony_zero ha₁ hd₀ hc₀ hh,
    derivWithin_verticalSteadySol_colony_zero ha₂ hd₀ hc₀ hh] at h0
  rw [derivWithin_verticalSteadySol_agar ha₁ hd₀ hc₀ hh hz,
    derivWithin_verticalSteadySol_agar ha₂ hd₀ hc₀ hh ⟨by linarith [hz.1], hz.2⟩]
  exact lt_of_mul_lt_mul_left (by linarith [
    show d₀ / a₁ * (verticalSteadySol a₁ d₀ c₀ h 0 - c₀) =
      d₀ * ((verticalSteadySol a₁ d₀ c₀ h 0 - c₀) / a₁) by ring,
    show d₀ / a₂ * (verticalSteadySol a₂ d₀ c₀ h 0 - c₀) =
      d₀ * ((verticalSteadySol a₂ d₀ c₀ h 0 - c₀) / a₂) by ring]) hd₀.le

/-- Monotonicity in colony height `h`: increasing `h` strictly decreases the nutrient profile on
`(-a, h₁]`. -/
theorem verticalSteadySol_strictAnti_height {a d₀ c₀ h₁ h₂ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₁ : 0 < h₁) (hh : h₁ < h₂) {z : ℝ} (hz : z ∈ Ioc (-a) h₁) :
    verticalSteadySol a d₀ c₀ h₂ z < verticalSteadySol a d₀ c₀ h₁ z := by
  have hh₂ : 0 < h₂ := hh₁.trans hh
  set c₁ := verticalSteadySol a d₀ c₀ h₁
  set c₂ := verticalSteadySol a d₀ c₀ h₂
  have hc₁_spec : IsVerticalSteadySol a d₀ c₀ h₁ c₁ := verticalSteadySol_spec ha hd₀ hc₀ hh₁
  have hc₂_spec : IsVerticalSteadySol a d₀ c₀ h₂ c₂ := verticalSteadySol_spec ha hd₀ hc₀ hh₂
  have hsub12 : Icc (0 : ℝ) h₁ ⊆ Icc 0 h₂ := Icc_subset_Icc_right hh.le
  have hc₂_c2_h1 : ContDiffOn ℝ 2 c₂ (Icc 0 h₁) := hc₂_spec.contDiffOn_colony.mono hsub12
  have hdw₂_eq : ∀ s ∈ Icc 0 h₁, derivWithin c₂ (Icc 0 h₁) s = derivWithin c₂ (Icc 0 h₂) s :=
    fun s hs ↦ ((c2_hasDerivWithinAt hh₂ hc₂_spec.contDiffOn_colony (hsub12 hs)).mono hsub12)
      |>.derivWithin (uniqueDiffOn_Icc hh₁ s hs)
  have h0_ne : c₁ 0 ≠ c₂ 0 := fun h0eq ↦ by
    have hd0_eq : derivWithin c₁ (Icc 0 h₁) 0 = derivWithin c₂ (Icc 0 h₁) 0 := by
      rw [hdw₂_eq 0 ⟨le_rfl, hh₁.le⟩, hc₁_spec.derivWithin_colony_zero ha,
        hc₂_spec.derivWithin_colony_zero ha, h0eq]
    have heq := colony_ivp_unique hh₁ le_rfl le_rfl hc₁_spec.contDiffOn_colony hc₂_c2_h1
      (fun s hs ↦ hc₁_spec.nonneg ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hc₂_spec.nonneg ⟨by linarith [hs.1], (hsub12 hs).2⟩)
      (fun _ hs ↦ hc₁_spec.deriv2_colony hs)
      (fun _ hs ↦ hc₂_spec.deriv2_colony ⟨hs.1, hs.2.trans hh⟩) (Or.inl ⟨h0eq, hd0_eq⟩)
    have hdh1 : derivWithin c₂ (Icc 0 h₂) h₁ = 0 := by
      rw [← hdw₂_eq h₁ ⟨hh₁.le, le_rfl⟩, ← derivWithin_congr heq (heq ⟨hh₁.le, le_rfl⟩),
        hc₁_spec.derivWithin_at_height]
    linarith [derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh₂ ⟨hh₁.le, hh⟩]
  have hno_cross : ∀ s ∈ Icc 0 h₁, c₁ s ≠ c₂ s := fun s hs hseq ↦ by
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · exact h0_ne hseq
    · have heq := colony_difference_eq_zero hs_pos le_rfl hs.2 hc₁_spec.contDiffOn_colony hc₂_c2_h1
        (fun t ht ↦ hc₁_spec.nonneg ⟨by linarith [ht.1], ht.2⟩)
        (fun t ht ↦ hc₂_spec.nonneg ⟨by linarith [ht.1], (hsub12 ht).2⟩)
        (fun _ ht ↦ hc₁_spec.deriv2_colony ht)
        (fun _ ht ↦ hc₂_spec.deriv2_colony ⟨ht.1, ht.2.trans hh⟩)
        (by
          rw [hdw₂_eq 0 ⟨le_rfl, hh₁.le⟩, hc₁_spec.derivWithin_colony_zero ha,
            hc₂_spec.derivWithin_colony_zero ha,
            show (c₁ 0 - c₂ 0) * ((d₀ / a) * (c₁ 0 - c₀) - (d₀ / a) * (c₂ 0 - c₀)) =
              (d₀ / a) * (c₁ 0 - c₂ 0) ^ 2 by ring]
          exact mul_nonneg (div_pos hd₀ ha).le (sq_nonneg _))
        (by rw [show c₁ s - c₂ s = 0 by linarith, zero_mul])
      exact h0_ne (heq ⟨le_rfl, hs_pos.le⟩)
  have h0_lt : c₂ 0 < c₁ 0 := by
    rcases lt_or_gt_of_ne h0_ne with hbad | hgood
    · exfalso
      have hlt_all : ∀ s ∈ Icc 0 h₁, c₁ s < c₂ s := fun s hs ↦ by
        by_contra hge; push Not at hge
        have hgt : c₂ s < c₁ s := lt_of_le_of_ne hge (hno_cross s hs).symm
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc hs.1
          ((hc₁_spec.contDiffOn_colony.continuousOn.sub hc₂_c2_h1.continuousOn).mono
            (Icc_subset_Icc_right hs.2))
          (show (0 : ℝ) ∈ Icc ((c₁ - c₂) 0) ((c₁ - c₂) s) from
            ⟨by simp; linarith, by simp; linarith⟩)
        exact hno_cross z₀ ⟨hz₀_mem.1, hz₀_mem.2.trans hs.2⟩ (by simp at hz₀_eq; linarith)
      let u : ℝ → ℝ := fun s ↦ c₁ s - c₂ s
      let du : ℝ → ℝ := fun s ↦ derivWithin c₁ (Icc 0 h₁) s - derivWithin c₂ (Icc 0 h₁) s
      have hψ_cont : ContinuousOn (fun s ↦ monodRate (c₁ s) - monodRate (c₂ s)) (Icc 0 h₁) :=
        (continuousOn_monodRate_comp hc₁_spec.contDiffOn_colony.continuousOn
          fun s hs ↦ hc₁_spec.nonneg ⟨by linarith [hs.1], hs.2⟩).sub
        (continuousOn_monodRate_comp hc₂_c2_h1.continuousOn fun s hs ↦
          hc₂_spec.nonneg ⟨by linarith [hs.1], (hsub12 hs).2⟩)
      have hint := c2_integral_deriv2_eq_sub_derivWithin hh₁
        (hc₁_spec.contDiffOn_colony.sub hc₂_c2_h1) hψ_cont
        (fun s hs ↦ by
          have h1 := c2_hasDerivAt_derivWithin_of_mem_Ioo hh₁ hc₁_spec.contDiffOn_colony hs
          have h2 := c2_hasDerivAt_derivWithin_of_mem_Ioo hh₁ hc₂_c2_h1 hs
          have hev : deriv u =ᶠ[𝓝 s] du := by
            filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
            exact ((c2_hasDerivAt_of_mem_Ioo hh₁ hc₁_spec.contDiffOn_colony ht).sub
              (c2_hasDerivAt_of_mem_Ioo hh₁ hc₂_c2_h1 ht)).deriv
          rw [hc₁_spec.deriv2_colony hs] at h1
          rw [hc₂_spec.deriv2_colony ⟨hs.1, hs.2.trans hh⟩] at h2
          exact (Filter.EventuallyEq.deriv_eq hev).trans (h1.sub h2).deriv) le_rfl hh₁.le le_rfl
      have hdw_sub : ∀ s ∈ Icc 0 h₁, derivWithin u (Icc 0 h₁) s = du s := fun s hs ↦
        ((c2_hasDerivWithinAt hh₁ hc₁_spec.contDiffOn_colony hs).sub
          (c2_hasDerivWithinAt hh₁ hc₂_c2_h1 hs)).derivWithin (uniqueDiffOn_Icc hh₁ s hs)
      rw [hdw_sub h₁ ⟨hh₁.le, le_rfl⟩, hdw_sub 0 ⟨le_rfl, hh₁.le⟩] at hint
      have hint_nonpos : (∫ s in (0 : ℝ)..h₁, (monodRate (c₁ s) - monodRate (c₂ s))) ≤ 0 := by
        have hneg : 0 ≤ ∫ s in (0 : ℝ)..h₁, -(monodRate (c₁ s) - monodRate (c₂ s)) :=
          intervalIntegral.integral_nonneg hh₁.le fun s hs ↦ by
            linarith [strictMonoOn_monodRate
              (mem_Ioi.mpr (by linarith [hc₁_spec.nonneg ⟨by linarith [hs.1], hs.2⟩]))
              (mem_Ioi.mpr (by linarith [hc₂_spec.nonneg ⟨by linarith [hs.1], (hsub12 hs).2⟩]))
              (hlt_all s hs)]
        rw [intervalIntegral.integral_neg] at hneg; linarith
      have hdu0_neg : du 0 < 0 := by
        dsimp [du]
        rw [hdw₂_eq 0 ⟨le_rfl, hh₁.le⟩, hc₁_spec.derivWithin_colony_zero ha,
          hc₂_spec.derivWithin_colony_zero ha,
          show (d₀ / a) * (c₁ 0 - c₀) - (d₀ / a) * (c₂ 0 - c₀) = (d₀ / a) * (c₁ 0 - c₂ 0) by ring]
        exact mul_neg_of_pos_of_neg (div_pos hd₀ ha) (by linarith)
      have hduh_pos : 0 < du h₁ := by
        dsimp [du]; rw [hdw₂_eq h₁ ⟨hh₁.le, le_rfl⟩, hc₁_spec.derivWithin_at_height, zero_sub]
        linarith [derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh₂ ⟨hh₁.le, hh⟩]
      linarith
    · exact hgood
  rcases le_or_gt z 0 with hz0 | hz0
  · have hc₁_z : c₁ z = ((c₁ 0 - c₀) / a) * z + c₁ 0 := verticalSteadySol_agar_eq ha hd₀ hc₀ hh₁ hz0
    have hc₂_z : c₂ z = ((c₂ 0 - c₀) / a) * z + c₂ 0 := verticalSteadySol_agar_eq ha hd₀ hc₀ hh₂ hz0
    have hfactor : 0 < (a + z) / a := div_pos (by linarith [hz.1]) ha
    have hid1 : c₁ z = c₀ * (-z / a) + c₁ 0 * ((a + z) / a) := by
      rw [hc₁_z]; field_simp [ha.ne']; ring
    have hid2 : c₂ z = c₀ * (-z / a) + c₂ 0 * ((a + z) / a) := by
      rw [hc₂_z]; field_simp [ha.ne']; ring
    linarith [mul_lt_mul_of_pos_right h0_lt hfactor]
  · by_contra hge; push Not at hge
    have hgt : c₁ z < c₂ z := lt_of_le_of_ne hge (hno_cross z ⟨hz0.le, hz.2⟩)
    obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc' hz0.le
      ((hc₁_spec.contDiffOn_colony.continuousOn.sub hc₂_c2_h1.continuousOn).mono
        (Icc_subset_Icc_right hz.2))
      (show (0 : ℝ) ∈ Icc ((c₁ - c₂) z) ((c₁ - c₂) 0) from
        ⟨by simp; linarith, by simp; linarith⟩)
    exact hno_cross z₀ ⟨hz₀_mem.1, hz₀_mem.2.trans hz.2⟩ (by simp at hz₀_eq; linarith)

/-- Monotonicity of the agar slope in colony height `h`: for `0 < h₁ < h₂`,
`c'_{a, h₂}(z) < c'_{a, h₁}(z)` for all `z ∈ [-a, 0]`. -/
theorem derivWithin_verticalSteadySol_agar_strictAnti_height {a d₀ c₀ h₁ h₂ : ℝ} (ha : 0 < a)
    (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh₁ : 0 < h₁) (hh : h₁ < h₂) {z : ℝ} (hz : z ∈ Icc (-a) 0) :
    derivWithin (verticalSteadySol a d₀ c₀ h₂) (Icc (-a) 0) z <
      derivWithin (verticalSteadySol a d₀ c₀ h₁) (Icc (-a) 0) z := by
  rw [derivWithin_verticalSteadySol_agar ha hd₀ hc₀ (hh₁.trans hh) hz,
    derivWithin_verticalSteadySol_agar ha hd₀ hc₀ hh₁ hz]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh₁ hh ⟨by linarith, hh₁.le⟩)
      c₀) ha

/-- Monotonicity of the colony derivative in colony height `h`: for `0 < h₁ < h₂`,
`c'_{a, h₂}(z) < c'_{a, h₁}(z)` for all `z ∈ [0, h₁]`. -/
theorem derivWithin_verticalSteadySol_colony_strictAnti_height {a d₀ c₀ h₁ h₂ : ℝ} (ha : 0 < a)
    (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh₁ : 0 < h₁) (hh : h₁ < h₂) {z : ℝ} (hz : z ∈ Icc 0 h₁) :
    derivWithin (verticalSteadySol a d₀ c₀ h₂) (Icc 0 h₂) z <
      derivWithin (verticalSteadySol a d₀ c₀ h₁) (Icc 0 h₁) z := by
  have hh₂ : 0 < h₂ := hh₁.trans hh
  have hc₁_spec := verticalSteadySol_spec ha hd₀ hc₀ hh₁
  have hc₂_spec := verticalSteadySol_spec ha hd₀ hc₀ hh₂
  have h0_lt : derivWithin (verticalSteadySol a d₀ c₀ h₂) (Icc 0 h₂) 0 <
      derivWithin (verticalSteadySol a d₀ c₀ h₁) (Icc 0 h₁) 0 := by
    rw [hc₁_spec.derivWithin_colony_zero ha, hc₂_spec.derivWithin_colony_zero ha]
    have hlt := verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh₁ hh ⟨by linarith, hh₁.le⟩
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt c₀) (div_pos hd₀ ha)
  have hψ₁ := continuousOn_monodRate_comp hc₁_spec.contDiffOn_colony.continuousOn fun s hs ↦
    hc₁_spec.nonneg ⟨by linarith [hs.1], hs.2⟩
  have hψ₂ := continuousOn_monodRate_comp hc₂_spec.contDiffOn_colony.continuousOn fun s hs ↦
    hc₂_spec.nonneg ⟨by linarith [hs.1], hs.2⟩
  have hint1 := c2_integral_deriv2_eq_sub_derivWithin hh₁ hc₁_spec.contDiffOn_colony hψ₁
    (fun _ hs ↦ hc₁_spec.deriv2_colony hs) le_rfl hz.1 hz.2
  have hint2 := c2_integral_deriv2_eq_sub_derivWithin hh₂ hc₂_spec.contDiffOn_colony hψ₂
    (fun _ hs ↦ hc₂_spec.deriv2_colony hs) le_rfl hz.1 (hz.2.trans hh.le)
  have hint_le : (∫ s in (0 : ℝ)..z, monodRate (verticalSteadySol a d₀ c₀ h₂ s)) ≤
      ∫ s in (0 : ℝ)..z, monodRate (verticalSteadySol a d₀ c₀ h₁ s) := by
    refine intervalIntegral.integral_mono_on hz.1
      ((hψ₂.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right (hz.2.trans hh.le)))
        |>.intervalIntegrable)
      ((hψ₁.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2)).intervalIntegrable)
      fun s hs ↦ ?_
    have hs1 : s ≤ h₁ := hs.2.trans hz.2
    exact (strictMonoOn_monodRate
      (mem_Ioi.mpr (by linarith [hc₂_spec.nonneg ⟨by linarith [hs.1], hs1.trans hh.le⟩]))
      (mem_Ioi.mpr (by linarith [hc₁_spec.nonneg ⟨by linarith [hs.1], hs1⟩]))
      (verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh₁ hh ⟨by linarith [hs.1], hs1⟩)).le
  linarith

/-- Strict decrease of the top-surface concentration `h ↦ verticalSteadySol a d₀ c₀ h h` on
`(0, ∞)`. -/
theorem verticalSteadySol_at_height_strictAnti {a d₀ c₀ h₁ h₂ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₁ : 0 < h₁) (hh : h₁ < h₂) :
    verticalSteadySol a d₀ c₀ h₂ h₂ < verticalSteadySol a d₀ c₀ h₁ h₁ :=
  (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ (hh₁.trans hh) ⟨hh₁.le, hh.le⟩
    ⟨(hh₁.trans hh).le, le_rfl⟩ hh).trans
    (verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh₁ hh ⟨by linarith, le_rfl⟩)

end Papers.arxiv_2608_22640

end
