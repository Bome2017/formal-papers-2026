module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.Inverse

/-!
# Inverse Branches and Coordinate Differential Equations

Scalar branch profile $\psi(t) = t - 1 - \log t$, inverse branches $L(d)$ and $U(d)$, global
real-analytic square-root uniformization $\mathrm{signedBranch}(s)$, conjugate-branch inequality
$L(d) + U(d) > 2$, and coordinate stationary solutions $p^-(\lambda)$, $p^+(\lambda)$ with their
unified polynomial ODE system $\rho = p z$, $z' = z^2 (z - 1)$, $\rho' = \rho z^2$.

## Main declarations

* `Papers.arxiv_2610_15369.branchPsi`, `Papers.arxiv_2610_15369.lowerBranch`,
  `Papers.arxiv_2610_15369.upperBranch`:
  profile $\psi(t) = t - 1 - \log t$ and its inverse branches $L(d)$ and $U(d)$.
* `Papers.arxiv_2610_15369.signedBranch`,
  `Papers.arxiv_2610_15369.tendsto_lower_sub_upper_slope_nhdsLT_zero`:
  global real-analytic square-root uniformization with derivative $\sqrt{2}$ at $0$.
* `Papers.arxiv_2610_15369.two_lt_add_of_branchPsi_eq`,
  `Papers.arxiv_2610_15369.two_lt_lowerBranch_add_upperBranch`: conjugate-branch bound $\ell + u >
  2$.
* `Papers.arxiv_2610_15369.coordBarrier`, `Papers.arxiv_2610_15369.coordLower`,
  `Papers.arxiv_2610_15369.coordUpper`,
  `Papers.arxiv_2610_15369.coordZLower`, `Papers.arxiv_2610_15369.coordSlopeLower`,
  `Papers.arxiv_2610_15369.coordZUpper`, `Papers.arxiv_2610_15369.coordSlopeUpper`: coordinate
  stationary
  solutions, root classifications, real-analyticity, limits, and unified ODEs.

## Source correspondence

* `Four_Modes_arXiv_HTMLfix.tex`:
  - `\eqref{eq:stationary}`, `\eqref{eq:branches}`, `\eqref{eq:hessian}` (lines 256–290):
    `branchPsi`, `lowerBranch`, `upperBranch`, `coordBarrier`, `coordLower`, `coordUpper`.
  - `\eqref{eq:rho-z-system}`, `\eqref{eq:app-inverse-derivative}`,
    `\eqref{eq:app-branch-derivatives}` (lines 366–368, 1237–1288): `coordZLower`,
    `coordSlopeLower`, `coordZUpper`, `coordSlopeUpper`, `hasDerivAt_lowerBranch`,
    `hasDerivAt_upperBranch`, `analyticOnNhd_lowerBranch`, `analyticOnNhd_upperBranch`.
  - Appendix lines 1408–1435, 1481–1497: `signedBranch`, `analyticOnNhd_signedBranch`,
    `hasDerivAt_signedBranch_zero`, `tendsto_lower_sub_upper_slope_nhdsLT_zero`,
    `strictAntiOn_lowerBranch_div_one_sub`, `two_lt_add_of_branchPsi_eq`,
    `two_lt_lowerBranch_add_upperBranch`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2610_15369

private lemma tendsto_nhdsGT_zero_of_continuous {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hf : Continuous f) (h0 : f a = 0) (hs : ∀ x ∈ s, 0 < f x) : Tendsto f (𝓝[s] a) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ (hf.tendsto a).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_iff.mpr (.of_forall hs)⟩

private lemma exists_analytic_local_inv {f : ℝ → ℝ} {x₀ c : ℝ} {s : Set ℝ}
    (hf : AnalyticAt ℝ f x₀) (hder : HasDerivAt f c x₀) (hc : c ≠ 0) (hs : s ∈ 𝓝 x₀) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (f x₀) ∧ HasDerivAt g c⁻¹ (f x₀) ∧
      ∀ᶠ y in 𝓝 (f x₀), g y ∈ s ∧ f (g y) = y := by
  let L_equiv : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 c hc)
  have hfderiv : fderiv ℝ f x₀ = (L_equiv : ℝ →L[ℝ] ℝ) := by
    ext; simp [hder.hasFDerivAt.fderiv, L_equiv]
  obtain ⟨Θ, hΘcoe, hx₀src, hΘsub, _, hΘsymm_an⟩ := hf.exists_openPartialHomeomorph hfderiv hs
  have hfx₀ : Θ x₀ = f x₀ := congrFun hΘcoe x₀
  have hytgt : f x₀ ∈ Θ.target := hfx₀ ▸ Θ.map_source hx₀src
  have hsymm0 : Θ.symm (f x₀) = x₀ := hfx₀ ▸ Θ.left_inv hx₀src
  have hgan : AnalyticAt ℝ Θ.symm (f x₀) := hΘsymm_an (f x₀) hytgt
  have hd : HasDerivAt Θ.symm (deriv Θ.symm (f x₀)) (f x₀) := hgan.differentiableAt.hasDerivAt
  have heq : c * deriv Θ.symm (f x₀) = 1 :=
    ((hsymm0.symm ▸ hder).comp (f x₀) hd).unique ((hasDerivAt_id (f x₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Θ.open_target.mem_nhds hytgt) fun y hy ↦ by
        change f (Θ.symm y) = y; rw [← hΘcoe]; exact Θ.right_inv hy))
  refine ⟨Θ.symm, hgan, (mul_left_cancel₀ hc (heq.trans (mul_inv_cancel₀ hc).symm)) ▸ hd, ?_⟩
  filter_upwards [Θ.open_target.mem_nhds hytgt] with y hy
  exact ⟨hΘsub (Θ.map_target hy), by rw [← hΘcoe]; exact Θ.right_inv hy⟩

/-! ### 1. Scalar profile `branchPsi` -/

/-- The scalar branch profile $\psi(t) = t - 1 - \log t$ on $(0, \infty)$. -/
noncomputable def branchPsi (t : ℝ) : ℝ := t - 1 - Real.log t
theorem branchPsi_def (t : ℝ) : branchPsi t = t - 1 - Real.log t := rfl
@[simp, grind =] theorem branchPsi_one : branchPsi 1 = 0 := by simp [branchPsi]
/-- For every $t > 0$, $\psi(t) \ge 0$. -/
theorem branchPsi_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ branchPsi t :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht)
/-- For every $t > 0$ with $t \ne 1$, $\psi(t) > 0$. -/
theorem branchPsi_pos_of_ne_one {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : 0 < branchPsi t :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos ht hne)
theorem branchPsi_eq_zero_iff {t : ℝ} (ht : 0 < t) : branchPsi t = 0 ↔ t = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (branchPsi_pos_of_ne_one ht hne).ne' h, fun h ↦ h ▸ branchPsi_one⟩
/-- Derivative of $\psi(t) = t - 1 - \log t$ away from $0$: $\psi'(t) = (t - 1) / t$. -/
theorem hasDerivAt_branchPsi {t : ℝ} (ht : t ≠ 0) : HasDerivAt branchPsi ((t - 1) / t) t :=
  (by field_simp : 1 - t⁻¹ = (t - 1) / t) ▸
    (((hasDerivAt_id t).sub_const 1).fun_sub (Real.hasDerivAt_log ht))
/-- The profile $\psi$ is real-analytic at every $t > 0$. -/
theorem analyticAt_branchPsi {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ branchPsi t :=
  (analyticAt_id.sub analyticAt_const).sub (analyticAt_log ht)
/-- The profile $\psi$ is continuous on $(0, \infty)$. -/
theorem continuousOn_branchPsi : ContinuousOn branchPsi (Ioi 0) :=
  fun _ ht ↦ (analyticAt_branchPsi ht).continuousAt.continuousWithinAt
/-- The profile $\psi$ is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_branchPsi : StrictAntiOn branchPsi (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_branchPsi.mono Ioc_subset_Ioi_self) fun t ht ↦ ?_
  rw [interior_Ioc] at ht; rw [(hasDerivAt_branchPsi ht.1.ne').deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr ht.2) ht.1
/-- The profile $\psi$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_branchPsi : StrictMonoOn branchPsi (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_branchPsi.mono fun t (ht : 1 ≤ t) ↦ zero_lt_one.trans_le ht) fun t ht ↦ ?_
  rw [interior_Ici] at ht; have ht0 : 0 < t := zero_lt_one.trans ht
  rw [(hasDerivAt_branchPsi ht0.ne').deriv]; exact div_pos (sub_pos.mpr ht) ht0
/-- As $t \to 0^+$, $\psi(t) \to +\infty$. -/
theorem tendsto_branchPsi_nhdsGT_zero : Tendsto branchPsi (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 0) (𝓝 (0 - 1)) :=
    ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  exact (h1.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr
    fun t ↦ by simp [branchPsi, sub_eq_add_neg]
/-- As $t \to +\infty$, $\psi(t) \to +\infty$. -/
theorem tendsto_branchPsi_atTop : Tendsto branchPsi atTop atTop := by
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2 - 1) atTop atTop :=
    ((tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun t ↦ by dsimp; ring
  refine tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [branchPsi_def, show Real.log t = 2 * Real.log (√t) by rw [Real.log_sqrt ht.le]; ring]
  nlinarith [Real.sq_sqrt ht.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht),
    sq_nonneg (√t - 2)]
/-! ### 2. Inverse branches `lowerBranch` and `upperBranch` -/
private lemma exists_mem_Ioo_branchPsi_eq {d : ℝ} (hd : 0 < d) :
    ∃ t ∈ Ioo (0 : ℝ) 1, branchPsi t = d := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ d < branchPsi t :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one)
      (tendsto_branchPsi_nhdsGT_zero.eventually_gt_atTop d)
  obtain ⟨a, haIoo, had⟩ := hev.exists
  obtain ⟨t, htIcc, htd⟩ := intermediate_value_Icc' haIoo.2.le
    (continuousOn_branchPsi.mono fun x hx ↦ haIoo.1.trans_le hx.1) ⟨by simpa using hd.le, had.le⟩
  exact ⟨t, ⟨haIoo.1.trans_le htIcc.1, htIcc.2.lt_of_ne fun h1 ↦
    hd.ne' (htd.symm.trans (h1 ▸ branchPsi_one))⟩, htd⟩
private lemma exists_mem_Ioi_branchPsi_eq {d : ℝ} (hd : 0 < d) :
    ∃ t ∈ Ioi (1 : ℝ), branchPsi t = d := by
  obtain ⟨b, hb1, hbd⟩ := ((eventually_gt_atTop 1).and
    (tendsto_branchPsi_atTop.eventually_gt_atTop d)).exists
  obtain ⟨t, htIcc, htd⟩ := intermediate_value_Icc hb1.le
    (continuousOn_branchPsi.mono fun x hx ↦ zero_lt_one.trans_le hx.1)
    ⟨by simpa using hd.le, hbd.le⟩
  exact ⟨t, htIcc.1.lt_of_ne fun h1 ↦ hd.ne' (htd.symm.trans (h1.symm ▸ branchPsi_one)), htd⟩

/-- Lower inverse branch $L(d)$: $1$ for $d \le 0$ and the $(0, 1)$ root of $\psi = d$ ($d > 0$). -/
noncomputable def lowerBranch (d : ℝ) : ℝ := if 0 < d then invFunOn branchPsi (Ioo 0 1) d else 1
theorem lowerBranch_def (d : ℝ) :
    lowerBranch d = if 0 < d then invFunOn branchPsi (Ioo 0 1) d else 1 := rfl
/-- Upper inverse branch $U(d)$: $1$ for $d \le 0$ and the $(1, \infty)$ root of $\psi = d$. -/
noncomputable def upperBranch (d : ℝ) : ℝ := if 0 < d then invFunOn branchPsi (Ioi 1) d else 1
theorem upperBranch_def (d : ℝ) :
    upperBranch d = if 0 < d then invFunOn branchPsi (Ioi 1) d else 1 := rfl
theorem lowerBranch_of_nonpos {d : ℝ} (hd : d ≤ 0) : lowerBranch d = 1 := by
  simp [lowerBranch_def, not_lt.mpr hd]
theorem upperBranch_of_nonpos {d : ℝ} (hd : d ≤ 0) : upperBranch d = 1 := by
  simp [upperBranch_def, not_lt.mpr hd]
@[simp, grind =] theorem lowerBranch_zero : lowerBranch 0 = 1 := lowerBranch_of_nonpos le_rfl
@[simp, grind =] theorem upperBranch_zero : upperBranch 0 = 1 := upperBranch_of_nonpos le_rfl
private lemma lowerBranch_mem_Ioo {d : ℝ} (hd : 0 < d) : lowerBranch d ∈ Ioo (0 : ℝ) 1 := by
  simp only [lowerBranch_def, hd, ↓reduceIte]; exact invFunOn_mem (exists_mem_Ioo_branchPsi_eq hd)
/-- The lower inverse branch is strictly positive everywhere. -/
theorem lowerBranch_pos (d : ℝ) : 0 < lowerBranch d := by
  rcases lt_or_ge 0 d with hd | hd
  exacts [(lowerBranch_mem_Ioo hd).1, (lowerBranch_of_nonpos hd).symm ▸ zero_lt_one]
/-- For $d > 0$, $L(d) < 1$. -/
theorem lowerBranch_lt_one {d : ℝ} (hd : 0 < d) : lowerBranch d < 1 := (lowerBranch_mem_Ioo hd).2
/-- For every real $d$, $L(d) \le 1$. -/
theorem lowerBranch_le_one (d : ℝ) : lowerBranch d ≤ 1 := by
  rcases lt_or_ge 0 d with hd | hd
  exacts [(lowerBranch_lt_one hd).le, (lowerBranch_of_nonpos hd).le]
/-- For $d > 0$, $1 < U(d)$. -/
theorem one_lt_upperBranch {d : ℝ} (hd : 0 < d) : 1 < upperBranch d := by
  simp only [upperBranch_def, hd, ↓reduceIte]; exact invFunOn_mem (exists_mem_Ioi_branchPsi_eq hd)
/-- For every real $d$, $1 \le U(d)$. -/
theorem one_le_upperBranch (d : ℝ) : 1 ≤ upperBranch d := by
  rcases lt_or_ge 0 d with hd | hd
  exacts [(one_lt_upperBranch hd).le, (upperBranch_of_nonpos hd).ge]
/-- The upper inverse branch is strictly positive everywhere. -/
theorem upperBranch_pos (d : ℝ) : 0 < upperBranch d := zero_lt_one.trans_le (one_le_upperBranch d)
/-- Defining right-inverse equation $\psi(L(d)) = d$ for $d \ge 0$. -/
theorem branchPsi_lowerBranch {d : ℝ} (hd : 0 ≤ d) : branchPsi (lowerBranch d) = d := by
  rcases hd.eq_or_lt with rfl | hdpos; · simp
  simp only [lowerBranch_def, hdpos, ↓reduceIte]
  exact invFunOn_eq (exists_mem_Ioo_branchPsi_eq hdpos)
/-- Defining right-inverse equation $\psi(U(d)) = d$ for $d \ge 0$. -/
theorem branchPsi_upperBranch {d : ℝ} (hd : 0 ≤ d) : branchPsi (upperBranch d) = d := by
  rcases hd.eq_or_lt with rfl | hdpos; · simp
  simp only [upperBranch_def, hdpos, ↓reduceIte]
  exact invFunOn_eq (exists_mem_Ioi_branchPsi_eq hdpos)
/-- Left-inverse identity $L(\psi(t)) = t$ for $t \in (0, 1]$. -/
theorem lowerBranch_branchPsi {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : lowerBranch (branchPsi t) = t :=
  strictAntiOn_branchPsi.injOn ⟨lowerBranch_pos _, lowerBranch_le_one _⟩ ⟨ht0, ht1⟩
    (branchPsi_lowerBranch (branchPsi_nonneg ht0))
/-- Left-inverse identity $U(\psi(t)) = t$ for $t \in [1, \infty)$. -/
theorem upperBranch_branchPsi {t : ℝ} (ht1 : 1 ≤ t) : upperBranch (branchPsi t) = t :=
  strictMonoOn_branchPsi.injOn (one_le_upperBranch _) ht1
    (branchPsi_upperBranch (branchPsi_nonneg (zero_lt_one.trans_le ht1)))
theorem branchPsi_eq_iff {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    branchPsi t = d ↔ t = lowerBranch d ∨ t = upperBranch d := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_total t 1 with ht1 | ht1
    exacts [.inl (h ▸ (lowerBranch_branchPsi ht ht1).symm),
      .inr (h ▸ (upperBranch_branchPsi ht1).symm)]
  · rintro (rfl | rfl); exacts [branchPsi_lowerBranch hd, branchPsi_upperBranch hd]
/-- For $d < 0$, the equation $\psi(t) = d$ has no positive solution. -/
theorem branchPsi_ne_of_neg {t d : ℝ} (ht : 0 < t) (hd : d < 0) : branchPsi t ≠ d :=
  (hd.trans_le (branchPsi_nonneg ht)).ne'
/-- The lower inverse branch $L$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_lowerBranch : StrictAntiOn lowerBranch (Ici 0) := by
  intro x hx y hy hxy; by_contra hle; push Not at hle
  have hmono := strictAntiOn_branchPsi.antitoneOn ⟨lowerBranch_pos x, lowerBranch_le_one x⟩
    ⟨lowerBranch_pos y, lowerBranch_le_one y⟩ hle
  rw [branchPsi_lowerBranch hy, branchPsi_lowerBranch hx] at hmono; linarith
/-- The upper inverse branch $U$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_upperBranch : StrictMonoOn upperBranch (Ici 0) := by
  intro x hx y hy hxy; by_contra hle; push Not at hle
  have hmono := strictMonoOn_branchPsi.monotoneOn (one_le_upperBranch y) (one_le_upperBranch x) hle
  rw [branchPsi_upperBranch hy, branchPsi_upperBranch hx] at hmono; linarith
/-- The slope ratio $d \mapsto L(d) / (1 - L(d))$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_lowerBranch_div_one_sub :
    StrictAntiOn (fun d ↦ lowerBranch d / (1 - lowerBranch d)) (Ioi 0) := by
  intro x hx y hy hxy
  have hlt : lowerBranch y < lowerBranch x := strictAntiOn_lowerBranch hx.le hy.le hxy
  rw [div_lt_div_iff₀ (sub_pos.mpr (lowerBranch_lt_one hy)) (sub_pos.mpr (lowerBranch_lt_one hx))]
  nlinarith
private lemma analyticAt_of_branchPsi_inv {B : ℝ → ℝ} {s : Set ℝ} {d₀ : ℝ}
    (hs : IsOpen s) (hB0 : 0 < B d₀) (hBne : B d₀ ≠ 1) (hBs : B d₀ ∈ s)
    (hpsi : branchPsi (B d₀) = d₀) (hleft : ∀ t ∈ s, B (branchPsi t) = t) : AnalyticAt ℝ B d₀ := by
  let F : ℝ × ℝ → ℝ := fun p ↦ branchPsi p.2 - p.1
  have hFan : AnalyticAt ℝ F (d₀, B d₀) :=
    ((analyticAt_branchPsi hB0).comp (x := (d₀, B d₀)) analyticAt_snd).sub analyticAt_fst
  have hFder : deriv (fun z ↦ F (d₀, z)) (B d₀) ≠ 0 := by
    rw [((hasDerivAt_branchPsi hB0.ne').sub_const d₀).deriv]
    exact div_ne_zero (sub_ne_zero.mpr hBne) hB0.ne'
  obtain ⟨g, hgan, hg0, hgev, _⟩ :=
    hFan.exists_analyticAt_eventually_eq_zero_iff (sub_eq_zero.mpr hpsi) hFder
  dsimp only at hg0 hgev; refine hgan.congr ?_
  filter_upwards [hgev, hgan.continuousAt.eventually (hg0.symm ▸ hs.mem_nhds hBs)] with d hgd hgs
  exact (hleft (g d) hgs).symm.trans (by rw [sub_eq_zero.mp hgd])
/-- The lower inverse branch $L$ is real-analytic on $(0, \infty)$. -/
theorem analyticOnNhd_lowerBranch : AnalyticOnNhd ℝ lowerBranch (Ioi 0) :=
  fun d₀ hd₀ ↦ analyticAt_of_branchPsi_inv isOpen_Ioo (lowerBranch_pos d₀)
    (lowerBranch_lt_one hd₀).ne (lowerBranch_mem_Ioo hd₀) (branchPsi_lowerBranch hd₀.le)
    fun _ ht ↦ lowerBranch_branchPsi ht.1 ht.2.le
/-- The upper inverse branch $U$ is real-analytic on $(0, \infty)$. -/
theorem analyticOnNhd_upperBranch : AnalyticOnNhd ℝ upperBranch (Ioi 0) :=
  fun d₀ hd₀ ↦ analyticAt_of_branchPsi_inv isOpen_Ioi (upperBranch_pos d₀)
    (one_lt_upperBranch hd₀).ne' (one_lt_upperBranch hd₀) (branchPsi_upperBranch hd₀.le)
    fun _ ht ↦ upperBranch_branchPsi ht.le

private lemma hasDerivAt_of_branchPsi_inv {B : ℝ → ℝ} {d : ℝ} (han : AnalyticAt ℝ B d)
    (hB0 : B d ≠ 0) (hB1 : B d - 1 ≠ 0) (hpsi : ∀ᶠ x in 𝓝 d, branchPsi (B x) = x) :
    HasDerivAt B (B d / (B d - 1)) d := by
  have hd_diff : HasDerivAt B (deriv B d) d := han.differentiableAt.hasDerivAt
  have heq : ((B d - 1) / B d) * deriv B d = 1 := ((hasDerivAt_branchPsi hB0).comp d hd_diff).unique
    ((hasDerivAt_id d).congr_of_eventuallyEq hpsi)
  exact (by field_simp [hB0, hB1] at heq ⊢; linarith : deriv B d = B d / (B d - 1)) ▸ hd_diff
/-- Derivative of the lower inverse branch on $(0, \infty)$: $L'(d) = L(d) / (L(d) - 1)$. -/
theorem hasDerivAt_lowerBranch {d : ℝ} (hd : 0 < d) :
    HasDerivAt lowerBranch (lowerBranch d / (lowerBranch d - 1)) d :=
  hasDerivAt_of_branchPsi_inv (analyticOnNhd_lowerBranch d hd) (lowerBranch_pos d).ne'
    (sub_ne_zero.mpr (lowerBranch_lt_one hd).ne)
    (Filter.eventually_of_mem (Ioi_mem_nhds hd) fun _ hx ↦ branchPsi_lowerBranch hx.le)
/-- Derivative of the upper inverse branch on $(0, \infty)$: $U'(d) = U(d) / (U(d) - 1)$. -/
theorem hasDerivAt_upperBranch {d : ℝ} (hd : 0 < d) :
    HasDerivAt upperBranch (upperBranch d / (upperBranch d - 1)) d :=
  hasDerivAt_of_branchPsi_inv (analyticOnNhd_upperBranch d hd) (upperBranch_pos d).ne'
    (sub_ne_zero.mpr (one_lt_upperBranch hd).ne')
    (Filter.eventually_of_mem (Ioi_mem_nhds hd) fun _ hx ↦ branchPsi_upperBranch hx.le)
/-- As $d \to +\infty$, $L(d) \to 0$. -/
theorem tendsto_lowerBranch_atTop : Tendsto lowerBranch atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun d ↦ ha.trans (lowerBranch_pos d),
    fun b hb ↦ ?_⟩
  let t : ℝ := min (1 / 2) (b / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (half_pos hb)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hpsi : 0 < branchPsi t := branchPsi_pos_of_ne_one ht0 ht1.ne
  filter_upwards [eventually_ge_atTop (branchPsi t)] with d hd
  have hle : lowerBranch d ≤ t := by
    simpa [lowerBranch_branchPsi ht0 ht1.le] using
      strictAntiOn_lowerBranch.antitoneOn hpsi.le (hpsi.le.trans hd) hd
  linarith [min_le_right (1 / 2) (b / 2)]
/-- As $d \to +\infty$, $U(d) \to +\infty$. -/
theorem tendsto_upperBranch_atTop : Tendsto upperBranch atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; let t : ℝ := max 1 M
  have ht1 : 1 ≤ t := le_max_left 1 M
  have hpsi : 0 ≤ branchPsi t := branchPsi_nonneg (zero_lt_one.trans_le ht1)
  refine ⟨branchPsi t, fun d hd ↦ (le_max_right 1 M).trans ?_⟩
  calc t = upperBranch (branchPsi t) := (upperBranch_branchPsi ht1).symm
    _ ≤ upperBranch d := strictMonoOn_upperBranch.monotoneOn hpsi (hpsi.trans hd) hd

/-! ### 3. Global real-analytic square-root uniformization `signedBranch` -/

/-- Square-root uniformization of $\psi^{-1}$: $U(s^2)$ for $s \ge 0$ and $L(s^2)$ for $s < 0$. -/
noncomputable def signedBranch (s : ℝ) : ℝ :=
  if 0 ≤ s then upperBranch (s ^ 2) else lowerBranch (s ^ 2)
theorem signedBranch_def (s : ℝ) :
    signedBranch s = if 0 ≤ s then upperBranch (s ^ 2) else lowerBranch (s ^ 2) := rfl
theorem signedBranch_of_nonneg {s : ℝ} (hs : 0 ≤ s) : signedBranch s = upperBranch (s ^ 2) := by
  simp [signedBranch_def, hs]
theorem signedBranch_of_nonpos {s : ℝ} (hs : s ≤ 0) : signedBranch s = lowerBranch (s ^ 2) := by
  rcases hs.eq_or_lt with rfl | hlt <;> simp [signedBranch_def, *]
theorem signedBranch_neg_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    signedBranch (-s) = lowerBranch (s ^ 2) := by
  rw [signedBranch_of_nonpos (neg_nonpos.mpr hs), neg_sq]
@[simp, grind =] theorem signedBranch_zero : signedBranch 0 = 1 := by simp [signedBranch]
/-- The uniformized branch `signedBranch` is strictly positive everywhere. -/
theorem signedBranch_pos (s : ℝ) : 0 < signedBranch s := by
  by_cases hs : 0 ≤ s
  exacts [(signedBranch_of_nonneg hs).symm ▸ upperBranch_pos _,
    (signedBranch_of_nonpos (le_of_not_ge hs)).symm ▸ lowerBranch_pos _]
/-- Uniformization identity $\psi(\mathrm{signedBranch}(s)) = s^2$ for all real $s$. -/
theorem branchPsi_signedBranch (s : ℝ) : branchPsi (signedBranch s) = s ^ 2 := by
  by_cases hs : 0 ≤ s
  exacts [(signedBranch_of_nonneg hs).symm ▸ branchPsi_upperBranch (sq_nonneg s),
    (signedBranch_of_nonpos (le_of_not_ge hs)).symm ▸ branchPsi_lowerBranch (sq_nonneg s)]
private lemma analyticAt_sqrt_of_pos {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ Real.sqrt y := by
  refine (((analyticAt_log hy).fun_mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]
private lemma exists_signedBranch_germ_zero :
    AnalyticAt ℝ signedBranch 0 ∧ HasDerivAt signedBranch √2 0 := by
  let L : ℝ → ℝ := fun x ↦ Real.log (1 + x)
  let f : ℝ → ℝ := fun x ↦ branchPsi (1 + x)
  let g : ℝ → ℝ := (swap dslope 0)^[2] f
  have hgan : AnalyticAt ℝ g 0 := ((analyticAt_branchPsi zero_lt_one).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero 1)).iterate_dslope 2
  have hf0 : f 0 = 0 := by simp [f]
  have hfder0 : HasDerivAt f 0 0 := by
    convert (hasDerivAt_branchPsi (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1) using 1 <;> [rfl; norm_num]
  have hdf0 : dslope f 0 0 = 0 := by rw [dslope_same, hfder0.deriv]
  have hdL2 : (swap dslope 0)^[2] L 0 = -1 / 2 := by
    simpa [L] using hasFPowerSeriesAt_log_one_add.iterate_dslope_apply_eq_coeff 2
  have hdslope1 : dslope f 0 = fun x ↦ 1 - dslope L 0 x := by
    ext x; by_cases hx : x = 0
    · subst hx
      have hLder : HasDerivAt L 1 0 := by
        convert (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0
          ((hasDerivAt_id (0 : ℝ)).const_add 1) using 1 <;> [rfl; norm_num]
      rw [hdf0, dslope_same, hLder.deriv, sub_self]
    · rw [dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_field, slope_def_field]
      simp only [f, L, branchPsi_def, add_zero, Real.log_one, sub_zero]; field_simp [hx]; ring
  have hg0 : g 0 = 1 / 2 := by
    change dslope (dslope f 0) 0 0 = 1 / 2
    rw [hdslope1, dslope_same, deriv_const_sub, ← dslope_same]
    change -(swap dslope 0)^[2] L 0 = 1 / 2; linarith [hdL2]
  have hg0_pos : 0 < g 0 := by linarith
  have hfg (x : ℝ) : f x = x ^ 2 * g x := by
    have h1 := sub_smul_dslope f 0 x; have h2 := sub_smul_dslope (dslope f 0) 0 x
    simp only [sub_zero, smul_eq_mul, hf0, hdf0] at h1 h2
    change f x = x ^ 2 * dslope (dslope f 0) 0 x; linear_combination -h1 - x * h2
  have hsqrt_an : AnalyticAt ℝ (fun x ↦ √(g x)) 0 := (analyticAt_sqrt_of_pos hg0_pos).comp hgan
  have hhder : HasDerivAt (fun x ↦ x * √(g x)) (√(1 / 2)) 0 :=
    (by rw [hg0]; ring : (1 : ℝ) * √(g 0) + 0 * deriv (fun x ↦ √(g x)) 0 = √(1 / 2)) ▸
      ((hasDerivAt_id (0 : ℝ)).fun_mul hsqrt_an.differentiableAt.hasDerivAt)
  have hs : {x : ℝ | -1 < x ∧ 0 < g x} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      (hgan.continuousAt.eventually (Ioi_mem_nhds hg0_pos))
  obtain ⟨φ, hφan, hφder, hφev⟩ := exists_analytic_local_inv (analyticAt_id.fun_mul hsqrt_an)
    hhder (Real.sqrt_pos.mpr (by norm_num)).ne' hs
  simp only [id_eq, zero_mul] at hφan hφder hφev
  have hev_eq : (fun y ↦ 1 + φ y) =ᶠ[𝓝 0] signedBranch := by
    filter_upwards [hφev] with y ⟨⟨hxgt, hxgpos⟩, hy_eq⟩
    have hsq : y ^ 2 = branchPsi (1 + φ y) := by
      nth_rw 1 [← hy_eq]; rw [mul_pow, Real.sq_sqrt hxgpos.le, ← hfg (φ y)]
    have hrt_pos : 0 < √(g (φ y)) := Real.sqrt_pos.mpr hxgpos
    rcases le_or_gt 0 (φ y) with hx0 | hx0
    · rw [signedBranch_of_nonneg (hy_eq ▸ mul_nonneg hx0 hrt_pos.le), hsq,
        upperBranch_branchPsi (by linarith)]
    · rw [signedBranch_of_nonpos (hy_eq ▸ mul_neg_of_neg_of_pos hx0 hrt_pos).le, hsq,
        lowerBranch_branchPsi (by linarith) (by linarith)]
  have hinv_rt : (√(1 / 2 : ℝ))⁻¹ = √2 := by rw [one_div, Real.sqrt_inv, inv_inv]
  exact ⟨((analyticAt_const (v := (1 : ℝ))).add hφan).congr hev_eq,
    (hinv_rt ▸ hφder.const_add 1).congr_of_eventuallyEq hev_eq.symm⟩
/-- Derivative of the uniformized branch at $s = 0$: $\mathrm{signedBranch}'(0) = \sqrt{2}$. -/
theorem hasDerivAt_signedBranch_zero : HasDerivAt signedBranch √2 0 :=
  exists_signedBranch_germ_zero.2
/-- The square-root uniformization `signedBranch` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_signedBranch : AnalyticOnNhd ℝ signedBranch univ := fun s _ ↦ by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ((analyticOnNhd_lowerBranch (s ^ 2) (sq_pos_of_neg hs)).comp_of_eq
      (analyticAt_id.fun_pow 2) rfl).congr ?_
    filter_upwards [Iio_mem_nhds hs] with y hy using (signedBranch_of_nonpos hy.le).symm
  · exact exists_signedBranch_germ_zero.1
  · refine ((analyticOnNhd_upperBranch (s ^ 2) (sq_pos_of_pos hs)).comp_of_eq
      (analyticAt_id.fun_pow 2) rfl).congr ?_
    filter_upwards [Ioi_mem_nhds hs] with y hy using (signedBranch_of_nonneg hy.le).symm
private lemma continuous_signedBranch : Continuous signedBranch :=
  analyticOnNhd_signedBranch.continuousOn.comp_continuous continuous_id fun _ ↦ trivial
/-- The lower inverse branch $L$ is continuous on $\mathbb{R}$. -/
theorem continuous_lowerBranch : Continuous lowerBranch := by
  refine (continuous_signedBranch.comp (continuous_neg.comp Real.continuous_sqrt)).congr fun d ↦ ?_
  rcases le_or_gt d 0 with hd | hd
  · simp [lowerBranch_of_nonpos hd, Real.sqrt_eq_zero_of_nonpos hd]
  · simp [signedBranch_neg_of_nonneg (Real.sqrt_nonneg d), Real.sq_sqrt hd.le]
/-- The upper inverse branch $U$ is continuous on $\mathbb{R}$. -/
theorem continuous_upperBranch : Continuous upperBranch := by
  refine (continuous_signedBranch.comp Real.continuous_sqrt).congr fun d ↦ ?_
  rcases le_or_gt d 0 with hd | hd
  · simp [upperBranch_of_nonpos hd, Real.sqrt_eq_zero_of_nonpos hd]
  · simp [signedBranch_of_nonneg (Real.sqrt_nonneg d), Real.sq_sqrt hd.le]
/-- The lower inverse branch $L$ is continuous on $[0, \infty)$. -/
theorem continuousOn_lowerBranch : ContinuousOn lowerBranch (Ici 0) :=
  continuous_lowerBranch.continuousOn
/-- The upper inverse branch $U$ is continuous on $[0, \infty)$. -/
theorem continuousOn_upperBranch : ContinuousOn upperBranch (Ici 0) :=
  continuous_upperBranch.continuousOn
/-- Barrier-$0$ slope-difference blowup as $\lambda \to 0^-$ for $\alpha_1 < \alpha_2$. -/
theorem tendsto_lower_sub_upper_slope_nhdsLT_zero {α₁ α₂ : ℝ} (hα : α₁ < α₂) :
    Tendsto (fun lam : ℝ ↦ α₂ * (lowerBranch (-lam) / (1 - lowerBranch (-lam))) -
      α₁ * (upperBranch (-lam) / (upperBranch (-lam) - 1))) (𝓝[<] 0) atTop := by
  let F : ℝ → ℝ := fun s ↦ α₂ * (signedBranch (-s) / (1 - signedBranch (-s))) -
    α₁ * (signedBranch s / (signedBranch s - 1))
  have hslope_pos : Tendsto (fun s : ℝ ↦ (signedBranch s - 1) / s) (𝓝[>] 0) (𝓝 √2) := by
    simpa [div_eq_inv_mul] using hasDerivAt_signedBranch_zero.tendsto_slope_zero_right
  have hneg_nhds : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (.of_forall fun _ ↦ neg_lt_zero.mpr)⟩
  have hslope_neg : Tendsto (fun s : ℝ ↦ (1 - signedBranch (-s)) / s) (𝓝[>] 0) (𝓝 √2) := by
    refine (hasDerivAt_signedBranch_zero.tendsto_slope_zero_left.comp hneg_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [Function.comp_apply, zero_add, signedBranch_zero, smul_eq_mul, inv_neg, neg_mul]
    field_simp [hs.ne']; linarith
  have hrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hs_pos : Tendsto signedBranch (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_signedBranch.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs_neg : Tendsto (fun s : ℝ ↦ signedBranch (-s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s ↦ signedBranch (-s)) := continuous_signedBranch.comp continuous_neg
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun s : ℝ ↦ s * F s) (𝓝[>] 0) (𝓝 ((α₂ - α₁) * (√2)⁻¹)) := by
    have hlim := ((hs_neg.const_mul α₂).mul (by simpa [inv_div] using hslope_neg.inv₀ hrt2_ne)).sub
      ((hs_pos.const_mul α₁).mul (by simpa [inv_div] using hslope_pos.inv₀ hrt2_ne))
    rw [show α₂ * 1 * (√2)⁻¹ - α₁ * 1 * (√2)⁻¹ = (α₂ - α₁) * (√2)⁻¹ by ring] at hlim
    exact hlim.congr fun s ↦ by dsimp only [F]; ring
  have hF_atTop : Tendsto F (𝓝[>] 0) atTop := by
    refine (hprod.pos_mul_atTop (mul_pos (sub_pos.mpr hα)
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))) tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
  refine (hF_atTop.comp (tendsto_nhdsGT_zero_of_continuous (a := 0) (s := Iio 0)
    (Real.continuous_sqrt.comp continuous_neg) (by simp)
    fun _ hlam ↦ Real.sqrt_pos.mpr (neg_pos.mpr hlam))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam < 0)
  simp only [Function.comp_apply, F, signedBranch_neg_of_nonneg (Real.sqrt_nonneg (-lam)),
    signedBranch_of_nonneg (Real.sqrt_nonneg (-lam)), Real.sq_sqrt (neg_nonneg.mpr hlam.le)]

/-! ### 4. Conjugate-branch inequality -/

/-- If $0 < \ell < 1 < u$ satisfy $\psi(\ell) = \psi(u)$, then $2 < \ell + u$. -/
theorem two_lt_add_of_branchPsi_eq {l u : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hu1 : 1 < u)
    (h : branchPsi l = branchPsi u) : 2 < l + u := by
  let g : ℝ → ℝ := fun x ↦ branchPsi x - branchPsi (2 - x)
  have hg_cont : ContinuousOn g (Ioc 0 1) := (continuousOn_branchPsi.mono Ioc_subset_Ioi_self).sub
    (continuousOn_branchPsi.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hx ↦ mem_Ioi.mpr (by linarith [hx.2]))
  have hg_anti : StrictAntiOn g (Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hg_cont fun x hx ↦ ?_
    rw [interior_Ioc] at hx; have hx2 : 0 < 2 - x := by linarith [hx.2]
    have hdg : HasDerivAt g ((x - 1) / x - (2 - x - 1) / (2 - x) * -1) x :=
      (hasDerivAt_branchPsi hx.1.ne').fun_sub
        ((hasDerivAt_branchPsi hx2.ne').comp x ((hasDerivAt_id x).const_sub 2))
    rw [hdg.deriv, show (x - 1) / x - (2 - x - 1) / (2 - x) * -1 =
      -(2 * (1 - x) ^ 2) / (x * (2 - x)) by field_simp [hx.1.ne', hx2.ne']; ring]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr hx.2)))) (mul_pos hx.1 hx2)
  have hg1 : g 1 = 0 := by dsimp only [g]; norm_num [branchPsi_one]
  have hgl_pos : 0 < g l := hg1 ▸ hg_anti ⟨hl0, hl1.le⟩ ⟨zero_lt_one, le_rfl⟩ hl1
  have hpsi_lt : branchPsi (2 - l) < branchPsi u := by rw [← h]; dsimp only [g] at hgl_pos; linarith
  by_contra hle; push Not at hle; have hmem : (1 : ℝ) ≤ 2 - l := by linarith
  exact hpsi_lt.not_ge (strictMonoOn_branchPsi.monotoneOn hu1.le hmem (by linarith))
/-- For every $d > 0$, $2 < L(d) + U(d)$. -/
theorem two_lt_lowerBranch_add_upperBranch {d : ℝ} (hd : 0 < d) :
    2 < lowerBranch d + upperBranch d :=
  two_lt_add_of_branchPsi_eq (lowerBranch_pos d) (lowerBranch_lt_one hd) (one_lt_upperBranch hd)
    ((branchPsi_lowerBranch hd.le).trans (branchPsi_upperBranch hd.le).symm)

/-! ### 5. Coordinate solutions and unified ODE system -/

/-- Coordinate barrier $\eta = \log(1 / (a w)) - 1 + a / 2$ of the stationary equation. -/
noncomputable def coordBarrier (a w : ℝ) : ℝ := Real.log (1 / (a * w)) - 1 + a / 2
theorem coordBarrier_def (a w : ℝ) : coordBarrier a w = Real.log (1 / (a * w)) - 1 + a / 2 := rfl
/-- Reduction of $\log(p / w) - a p + a / 2$ to `coordBarrier` and `branchPsi` for $a, w, p > 0$. -/
theorem log_div_sub_mul_add_half_eq_coordBarrier_sub_branchPsi {a w p : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hp : 0 < p) :
    Real.log (p / w) - a * p + a / 2 = coordBarrier a w - branchPsi (a * p) := by
  rw [coordBarrier_def, branchPsi_def, one_div, Real.log_inv, Real.log_mul ha.ne' hw.ne',
    Real.log_div hp.ne' hw.ne', Real.log_mul ha.ne' hp.ne']; ring

/-- Lower coordinate solution $p^-(\lambda)$ of $\log(p / w) - a p + a / 2 = \lambda$. -/
noncomputable def coordLower (a w lam : ℝ) : ℝ :=
  if 0 < a then a⁻¹ * lowerBranch (coordBarrier a w - lam)
  else invFunOn (fun p : ℝ ↦ Real.log (p / w) - a * p + a / 2) (Ioi 0) lam
theorem coordLower_def (a w lam : ℝ) :
    coordLower a w lam = if 0 < a then a⁻¹ * lowerBranch (coordBarrier a w - lam)
      else invFunOn (fun p : ℝ ↦ Real.log (p / w) - a * p + a / 2) (Ioi 0) lam := rfl
theorem coordLower_of_pos {a : ℝ} (ha : 0 < a) (w lam : ℝ) :
    coordLower a w lam = a⁻¹ * lowerBranch (coordBarrier a w - lam) := by simp [coordLower_def, ha]
/-- Upper coordinate solution $p^+(\lambda) = a^{-1} U(\eta - \lambda)$ for $a > 0$. -/
noncomputable def coordUpper (a w lam : ℝ) : ℝ := a⁻¹ * upperBranch (coordBarrier a w - lam)
theorem coordUpper_def (a w lam : ℝ) :
    coordUpper a w lam = a⁻¹ * upperBranch (coordBarrier a w - lam) := rfl
/-- Auxiliary factor $z^-(\lambda) = (1 - a p^-(\lambda))^{-1}$ along the lower branch. -/
noncomputable def coordZLower (a w lam : ℝ) : ℝ := (1 - a * coordLower a w lam)⁻¹
theorem coordZLower_def (a w lam : ℝ) : coordZLower a w lam = (1 - a * coordLower a w lam)⁻¹ := rfl
/-- Coordinate slope $\rho^-(\lambda) = p^-(\lambda) z^-(\lambda)$ along the lower branch. -/
noncomputable def coordSlopeLower (a w lam : ℝ) : ℝ := coordLower a w lam * coordZLower a w lam
theorem coordSlopeLower_def (a w lam : ℝ) :
    coordSlopeLower a w lam = coordLower a w lam * coordZLower a w lam := rfl
/-- Auxiliary factor $z^+(\lambda) = (1 - a p^+(\lambda))^{-1}$ along the upper branch. -/
noncomputable def coordZUpper (a w lam : ℝ) : ℝ := (1 - a * coordUpper a w lam)⁻¹
theorem coordZUpper_def (a w lam : ℝ) : coordZUpper a w lam = (1 - a * coordUpper a w lam)⁻¹ := rfl
/-- Coordinate slope $\rho^+(\lambda) = p^+(\lambda) z^+(\lambda)$ along the upper branch. -/
noncomputable def coordSlopeUpper (a w lam : ℝ) : ℝ := coordUpper a w lam * coordZUpper a w lam
theorem coordSlopeUpper_def (a w lam : ℝ) :
    coordSlopeUpper a w lam = coordUpper a w lam * coordZUpper a w lam := rfl
private lemma hasDerivAt_coordLhs {a w p : ℝ} (hw : 0 < w) (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x / w) - a * x + a / 2) (p⁻¹ - a) p := by
  have hdlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / w)) p⁻¹ p := by
    convert (Real.hasDerivAt_log (div_pos hp hw).ne').comp p ((hasDerivAt_id p).div_const w) using 1
    · rfl
    · field_simp [hp.ne', hw.ne']
  exact (hdlog.fun_sub (by simpa using (hasDerivAt_id p).const_mul a)).add_const (a / 2)
private lemma strictMonoOn_coordLhs {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) :
    StrictMonoOn (fun p : ℝ ↦ Real.log (p / w) - a * p + a / 2) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun p (hp : 0 < p) ↦ (hasDerivAt_coordLhs hw hp).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  rw [interior_Ioi] at hp; rw [(hasDerivAt_coordLhs hw hp).deriv]; linarith [inv_pos.mpr hp]
private lemma exists_coordLhs_eq_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) (lam : ℝ) :
    ∃ p ∈ Ioi (0 : ℝ), Real.log (p / w) - a * p + a / 2 = lam := by
  let f : ℝ → ℝ := fun p ↦ Real.log (p / w) - a * p + a / 2
  have hbot : Tendsto f (𝓝[>] 0) atBot := by
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_
      (Real.tendsto_log_nhdsGT_zero.atBot_add (tendsto_const_nhds (x := -Real.log w - a + a / 2)))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    simp only [f, Real.log_div hp.1.ne' hw.ne']; nlinarith [hp.2]
  have htop : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -Real.log w + a / 2)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    simp only [f, Real.log_div hp.ne' hw.ne']; nlinarith
  have hev₁ : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < p ∧ f p < lam :=
    Filter.inter_mem self_mem_nhdsWithin (hbot.eventually_lt_atBot lam)
  obtain ⟨p₁, hp₁0, hp₁lt⟩ := hev₁.exists
  obtain ⟨p₂, hp₂gt, hp₂lam⟩ := ((eventually_gt_atTop p₁).and (htop.eventually_gt_atTop lam)).exists
  obtain ⟨p, hpIcc, hp_eq⟩ := intermediate_value_Icc hp₂gt.le
    (fun x hx ↦ (hasDerivAt_coordLhs hw (hp₁0.trans_le hx.1)).continuousAt.continuousWithinAt)
    ⟨hp₁lt.le, hp₂lam.le⟩
  exact ⟨p, hp₁0.trans_le hpIcc.1, hp_eq⟩
/-- For $w > 0$, the lower coordinate solution is strictly positive for all $a$ and $\lambda$. -/
theorem coordLower_pos {a w : ℝ} (hw : 0 < w) (lam : ℝ) : 0 < coordLower a w lam := by
  rcases lt_or_ge 0 a with ha | ha
  · rw [coordLower_of_pos ha]; exact mul_pos (inv_pos.mpr ha) (lowerBranch_pos _)
  · simp only [coordLower_def, not_lt.mpr ha, ↓reduceIte]
    exact invFunOn_mem (exists_coordLhs_eq_of_nonpos ha hw lam)
/-- For $a > 0$, the upper coordinate solution is strictly positive for all $w$ and $\lambda$. -/
theorem coordUpper_pos {a : ℝ} (ha : 0 < a) (w lam : ℝ) : 0 < coordUpper a w lam :=
  mul_pos (inv_pos.mpr ha) (upperBranch_pos _)
@[simp, grind =] theorem coordLower_coordBarrier {a : ℝ} (ha : 0 < a) (w : ℝ) :
    coordLower a w (coordBarrier a w) = a⁻¹ := by simp [coordLower_of_pos ha]
@[simp, grind =] theorem coordUpper_coordBarrier (a w : ℝ) :
    coordUpper a w (coordBarrier a w) = a⁻¹ := by simp [coordUpper_def]
/-- For $a > 0$ and $\lambda < \eta$, $p^-(\lambda) < a^{-1}$. -/
theorem coordLower_lt_inv {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    coordLower a w lam < a⁻¹ := by
  rw [coordLower_of_pos ha]
  simpa using mul_lt_mul_of_pos_left (lowerBranch_lt_one (sub_pos.mpr hlam)) (inv_pos.mpr ha)
/-- For $a > 0$ and $\lambda < \eta$, $a^{-1} < p^+(\lambda)$. -/
theorem inv_lt_coordUpper {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    a⁻¹ < coordUpper a w lam := by
  rw [coordUpper_def]
  simpa using mul_lt_mul_of_pos_left (one_lt_upperBranch (sub_pos.mpr hlam)) (inv_pos.mpr ha)
/-- Below the barrier, the lower and upper coordinate branches are distinct. -/
theorem coordLower_ne_coordUpper_of_lt {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) : coordLower a w lam ≠ coordUpper a w lam :=
  ((coordLower_lt_inv ha hlam).trans (inv_lt_coordUpper ha hlam)).ne
/-- Defining stationary equation for `coordLower` when $a \le 0$ and $w > 0$. -/
theorem coordLower_spec_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) (lam : ℝ) :
    Real.log (coordLower a w lam / w) - a * coordLower a w lam + a / 2 = lam := by
  simp only [coordLower_def, not_lt.mpr ha, ↓reduceIte]
  exact invFunOn_eq (exists_coordLhs_eq_of_nonpos ha hw lam)
/-- Explicit exponential form of `coordLower` at $a = 0$ for $w > 0$. -/
theorem coordLower_zero {w : ℝ} (hw : 0 < w) (lam : ℝ) :
    coordLower 0 w lam = w * Real.exp lam := by
  have hspec := coordLower_spec_of_nonpos le_rfl hw lam
  simp only [zero_mul, sub_zero, zero_div, add_zero] at hspec
  have hexp := congrArg Real.exp hspec
  rw [Real.exp_log (div_pos (coordLower_pos (a := 0) hw lam) hw), div_eq_iff hw.ne'] at hexp
  linarith
/-- Defining stationary equation for `coordLower` when $a > 0$, $w > 0$, and $\lambda \le \eta$. -/
theorem coordLower_spec_of_pos {a w lam : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hlam : lam ≤ coordBarrier a w) :
    Real.log (coordLower a w lam / w) - a * coordLower a w lam + a / 2 = lam := by
  rw [log_div_sub_mul_add_half_eq_coordBarrier_sub_branchPsi ha hw (coordLower_pos hw lam),
    coordLower_of_pos ha, mul_inv_cancel_left₀ ha.ne', branchPsi_lowerBranch (sub_nonneg.mpr hlam)]
  ring
/-- Defining stationary equation for `coordUpper` when $a > 0$, $w > 0$, and $\lambda \le \eta$. -/
theorem coordUpper_spec {a w lam : ℝ} (ha : 0 < a) (hw : 0 < w) (hlam : lam ≤ coordBarrier a w) :
    Real.log (coordUpper a w lam / w) - a * coordUpper a w lam + a / 2 = lam := by
  rw [log_div_sub_mul_add_half_eq_coordBarrier_sub_branchPsi ha hw (coordUpper_pos ha w lam),
    coordUpper_def, mul_inv_cancel_left₀ ha.ne', branchPsi_upperBranch (sub_nonneg.mpr hlam)]
  ring
theorem coord_eq_iff_of_nonpos {a w lam p : ℝ} (ha : a ≤ 0) (hw : 0 < w) :
    0 < p ∧ Real.log (p / w) - a * p + a / 2 = lam ↔ p = coordLower a w lam :=
  ⟨fun ⟨hp, heq⟩ ↦ (strictMonoOn_coordLhs ha hw).injOn hp (coordLower_pos hw lam)
    (heq.trans (coordLower_spec_of_nonpos ha hw lam).symm),
    fun h ↦ h ▸ ⟨coordLower_pos hw lam, coordLower_spec_of_nonpos ha hw lam⟩⟩
theorem coord_eq_iff_of_pos_of_le {a w lam p : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hlam : lam ≤ coordBarrier a w) : 0 < p ∧ Real.log (p / w) - a * p + a / 2 = lam ↔
      p = coordLower a w lam ∨ p = coordUpper a w lam := by
  refine ⟨fun ⟨hp, heq⟩ ↦ ?_, ?_⟩
  · rw [log_div_sub_mul_add_half_eq_coordBarrier_sub_branchPsi ha hw hp] at heq
    have hpsi : branchPsi (a * p) = coordBarrier a w - lam := by linarith
    rcases (branchPsi_eq_iff (mul_pos ha hp) (sub_nonneg.mpr hlam)).mp hpsi with hl | hu
    exacts [.inl (by rw [coordLower_of_pos ha, ← hl, inv_mul_cancel_left₀ ha.ne']),
      .inr (by rw [coordUpper_def, ← hu, inv_mul_cancel_left₀ ha.ne'])]
  · rintro (rfl | rfl)
    exacts [⟨coordLower_pos hw lam, coordLower_spec_of_pos ha hw hlam⟩,
      ⟨coordUpper_pos ha w lam, coordUpper_spec ha hw hlam⟩]
theorem coord_eq_iff_of_pos_of_lt {a w lam p : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hlam : lam < coordBarrier a w) : 0 < p ∧ Real.log (p / w) - a * p + a / 2 = lam ↔
      p = coordLower a w lam ∨ p = coordUpper a w lam := coord_eq_iff_of_pos_of_le ha hw hlam.le
theorem coord_eq_iff_of_pos_of_eq {a w p : ℝ} (ha : 0 < a) (hw : 0 < w) :
    0 < p ∧ Real.log (p / w) - a * p + a / 2 = coordBarrier a w ↔ p = a⁻¹ := by
  rw [coord_eq_iff_of_pos_of_le ha hw le_rfl, coordLower_coordBarrier ha, coordUpper_coordBarrier,
    or_self]
/-- Above the barrier ($\lambda > \eta$), the coordinate equation has no positive solution. -/
theorem not_coord_eq_of_pos_of_gt {a w lam p : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hlam : coordBarrier a w < lam) (hp : 0 < p) : Real.log (p / w) - a * p + a / 2 ≠ lam := by
  rw [log_div_sub_mul_add_half_eq_coordBarrier_sub_branchPsi ha hw hp]
  linarith [branchPsi_nonneg (mul_pos ha hp)]

private lemma coordLower_germ_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) (lam₀ : ℝ) :
    AnalyticAt ℝ (coordLower a w) lam₀ ∧
      HasDerivAt (coordLower a w) (coordSlopeLower a w lam₀) lam₀ := by
  let p₀ : ℝ := coordLower a w lam₀
  have hp₀ : 0 < p₀ := coordLower_pos hw lam₀
  have hFan : AnalyticAt ℝ (fun p ↦ Real.log (p / w) - a * p + a / 2) p₀ :=
    (((analyticAt_log (div_pos hp₀ hw)).comp_of_eq
      (analyticAt_id.fun_mul (analyticAt_const (v := w⁻¹))) (div_eq_mul_inv p₀ w)).sub
      ((analyticAt_const (v := a)).fun_mul analyticAt_id)).add (analyticAt_const (v := a / 2))
  have hc_ne : p₀⁻¹ - a ≠ 0 := by linarith [inv_pos.mpr hp₀]
  obtain ⟨g, hgan, hgder, hgev⟩ :=
    exists_analytic_local_inv hFan (hasDerivAt_coordLhs hw hp₀) hc_ne (Ioi_mem_nhds hp₀)
  rw [coordLower_spec_of_nonpos ha hw lam₀] at hgan hgder hgev
  have heq : g =ᶠ[𝓝 lam₀] coordLower a w := hgev.mono fun _ h ↦ (coord_eq_iff_of_nonpos ha hw).mp h
  have hc2 : p₀⁻¹ - a = (1 - a * p₀) / p₀ := by rw [inv_eq_one_div]; field_simp [hp₀.ne']
  have hsl : (p₀⁻¹ - a)⁻¹ = coordSlopeLower a w lam₀ := by
    rw [hc2, inv_div, div_eq_mul_inv, ← coordZLower_def, ← coordSlopeLower_def]
  exact ⟨hgan.congr heq, (hsl ▸ hgder).congr_of_eventuallyEq heq.symm⟩
/-- For $a \le 0$ and $w > 0$, `coordLower a w` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_coordLower_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) :
    AnalyticOnNhd ℝ (coordLower a w) univ := fun lam₀ _ ↦ (coordLower_germ_of_nonpos ha hw lam₀).1
/-- For $a > 0$, `coordLower a w` is real-analytic on $(-\infty, \eta)$. -/
theorem analyticOnNhd_coordLower_of_pos {a : ℝ} (ha : 0 < a) (w : ℝ) :
    AnalyticOnNhd ℝ (coordLower a w) (Iio (coordBarrier a w)) := fun lam hlam ↦
  (((analyticAt_const (v := a⁻¹)).fun_mul
    ((analyticOnNhd_lowerBranch (coordBarrier a w - lam) (sub_pos.mpr hlam)).comp_of_eq
      ((analyticAt_const (v := coordBarrier a w)).sub analyticAt_id) rfl)).congr
    (.of_forall fun x ↦ (coordLower_of_pos ha w x).symm))
/-- `coordUpper a w` is real-analytic on $(-\infty, \eta)$. -/
theorem analyticOnNhd_coordUpper (a w : ℝ) :
    AnalyticOnNhd ℝ (coordUpper a w) (Iio (coordBarrier a w)) := fun lam hlam ↦
  (analyticAt_const (v := a⁻¹)).fun_mul
    ((analyticOnNhd_upperBranch (coordBarrier a w - lam) (sub_pos.mpr hlam)).comp_of_eq
      ((analyticAt_const (v := coordBarrier a w)).sub analyticAt_id) rfl)

/-- For $a > 0$ and $\lambda < \eta$, $1 < z^-(\lambda)$. -/
theorem one_lt_coordZLower_of_pos {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) : 1 < coordZLower a w lam := by
  rw [coordZLower_def, coordLower_of_pos ha, mul_inv_cancel_left₀ ha.ne']
  exact (one_lt_inv₀ (sub_pos.mpr (lowerBranch_lt_one (sub_pos.mpr hlam)))).mpr
    (sub_lt_self 1 (lowerBranch_pos _))
/-- For $a < 0$ and $w > 0$, $0 < z^-(\lambda) < 1$ for all $\lambda$. -/
theorem coordZLower_mem_Ioo_of_neg {a w : ℝ} (ha : a < 0) (hw : 0 < w) (lam : ℝ) :
    0 < coordZLower a w lam ∧ coordZLower a w lam < 1 := by
  have h1 : 1 < 1 - a * coordLower a w lam := by nlinarith [coordLower_pos (a := a) hw lam]
  rw [coordZLower_def]; exact ⟨inv_pos.mpr (zero_lt_one.trans h1), inv_lt_one_of_one_lt₀ h1⟩
@[simp, grind =] theorem coordZLower_zero (w lam : ℝ) : coordZLower 0 w lam = 1 := by
  simp [coordZLower_def]
/-- Positivity of $z^-(\lambda)$ for $w > 0$ when $\lambda < \eta$ whenever $a > 0$. -/
theorem coordZLower_pos {a w lam : ℝ} (hw : 0 < w) (hlam : 0 < a → lam < coordBarrier a w) :
    0 < coordZLower a w lam := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact (coordZLower_mem_Ioo_of_neg ha hw lam).1
  · simp
  · exact zero_lt_one.trans (one_lt_coordZLower_of_pos ha (hlam ha))
/-- Positivity of $\rho^-(\lambda)$ for $w > 0$ when $\lambda < \eta$ whenever $a > 0$. -/
theorem coordSlopeLower_pos {a w lam : ℝ} (hw : 0 < w) (hlam : 0 < a → lam < coordBarrier a w) :
    0 < coordSlopeLower a w lam := mul_pos (coordLower_pos hw lam) (coordZLower_pos hw hlam)
/-- For $a \ne 0$ and $w > 0$ (with $\lambda < \eta$ if $a > 0$), $\rho^- = (z^- - 1) / a$. -/
theorem coordSlopeLower_eq_sub_one_div {a w lam : ℝ} (ha : a ≠ 0) (hw : 0 < w)
    (hlam : 0 < a → lam < coordBarrier a w) :
    coordSlopeLower a w lam = (coordZLower a w lam - 1) / a := by
  have hz : 1 - a * coordLower a w lam ≠ 0 := mt inv_eq_zero.mpr (coordZLower_pos hw hlam).ne'
  rw [coordSlopeLower_def, coordZLower_def, eq_div_iff ha]; linear_combination -inv_mul_cancel₀ hz
theorem coordSlopeLower_of_pos {a : ℝ} (ha : 0 < a) (w lam : ℝ) :
    coordSlopeLower a w lam = a⁻¹ * (lowerBranch (coordBarrier a w - lam) /
      (1 - lowerBranch (coordBarrier a w - lam))) := by
  rw [coordSlopeLower_def, coordZLower_def, coordLower_of_pos ha, mul_inv_cancel_left₀ ha.ne']; ring
/-- For $a > 0$ and $\lambda < \eta$, $z^+(\lambda) < 0$. -/
theorem coordZUpper_neg {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    coordZUpper a w lam < 0 := by
  rw [coordZUpper_def, coordUpper_def, mul_inv_cancel_left₀ ha.ne']
  exact inv_lt_zero.mpr (sub_neg.mpr (one_lt_upperBranch (sub_pos.mpr hlam)))
/-- For $a > 0$ and $\lambda < \eta$, $\rho^+(\lambda) < 0$. -/
theorem coordSlopeUpper_neg {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    coordSlopeUpper a w lam < 0 :=
  mul_neg_of_pos_of_neg (coordUpper_pos ha w lam) (coordZUpper_neg ha hlam)
theorem coordSlopeUpper_eq {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    coordSlopeUpper a w lam = -(a⁻¹ * (upperBranch (coordBarrier a w - lam) /
      (upperBranch (coordBarrier a w - lam) - 1))) := by
  have hu : 1 < upperBranch (coordBarrier a w - lam) := one_lt_upperBranch (sub_pos.mpr hlam)
  rw [coordSlopeUpper_def, coordZUpper_def, coordUpper_def, mul_inv_cancel_left₀ ha.ne',
    inv_eq_one_div]; field_simp [sub_ne_zero.mpr hu.ne', sub_ne_zero.mpr hu.ne]; ring
/-- For $a > 0$ and $\lambda < \eta$, $\rho^+(\lambda) = (z^+(\lambda) - 1) / a$. -/
theorem coordSlopeUpper_eq_sub_one_div {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) : coordSlopeUpper a w lam = (coordZUpper a w lam - 1) / a := by
  have hz : 1 - a * coordUpper a w lam ≠ 0 := mt inv_eq_zero.mpr (coordZUpper_neg ha hlam).ne
  rw [coordSlopeUpper_def, coordZUpper_def, eq_div_iff ha.ne']
  linear_combination -inv_mul_cancel₀ hz

private lemma hasDerivAt_z_and_slope {p : ℝ → ℝ} {a lam : ℝ} (hz : (1 - a * p lam)⁻¹ ≠ 0)
    (hp_der : HasDerivAt p (p lam * (1 - a * p lam)⁻¹) lam) : HasDerivAt (fun x ↦ (1 - a * p x)⁻¹)
        (((1 - a * p lam)⁻¹) ^ 2 * ((1 - a * p lam)⁻¹ - 1)) lam ∧
      HasDerivAt (fun x ↦ p x * (1 - a * p x)⁻¹)
        (p lam * (1 - a * p lam)⁻¹ * ((1 - a * p lam)⁻¹) ^ 2) lam := by
  have hz_ne : 1 - a * p lam ≠ 0 := mt inv_eq_zero.mpr hz
  have hinner : HasDerivAt (fun x ↦ 1 - a * p x) (-(a * (p lam * (1 - a * p lam)⁻¹))) lam := by
    simpa using (hp_der.const_mul a).const_sub 1
  have hz_der : HasDerivAt (fun x ↦ (1 - a * p x)⁻¹)
      (((1 - a * p lam)⁻¹) ^ 2 * ((1 - a * p lam)⁻¹ - 1)) lam := by
    convert hinner.inv hz_ne using 1; rw [inv_eq_one_div]; field_simp [hz_ne]; ring
  exact ⟨hz_der, by convert hp_der.fun_mul hz_der using 1; ring⟩
/-- Derivative $(p^-)'(\lambda) = \rho^-(\lambda)$ for $a > 0$ and $\lambda < \eta$. -/
theorem hasDerivAt_coordLower_of_pos {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) :
    HasDerivAt (coordLower a w) (coordSlopeLower a w lam) lam := by
  have hd : 0 < coordBarrier a w - lam := sub_pos.mpr hlam
  have hl : lowerBranch (coordBarrier a w - lam) < 1 := lowerBranch_lt_one hd
  refine ((((hasDerivAt_lowerBranch hd).comp lam
    ((hasDerivAt_id lam).const_sub (coordBarrier a w))).const_mul a⁻¹).congr_of_eventuallyEq
      (.of_forall fun x ↦ coordLower_of_pos ha w x)).congr_deriv ?_
  rw [coordSlopeLower_of_pos ha]; field_simp [sub_ne_zero.mpr hl.ne, sub_ne_zero.mpr hl.ne']; ring
/-- Derivative $(z^-)' = (z^-)^2 (z^- - 1)$ for $a > 0$ and $\lambda < \eta$. -/
theorem hasDerivAt_coordZLower_of_pos {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) :
    HasDerivAt (coordZLower a w) (coordZLower a w lam ^ 2 * (coordZLower a w lam - 1)) lam :=
  (hasDerivAt_z_and_slope (zero_lt_one.trans (one_lt_coordZLower_of_pos ha hlam)).ne'
    (hasDerivAt_coordLower_of_pos ha hlam)).1
/-- Derivative $(\rho^-)' = \rho^- (z^-)^2$ for $a > 0$ and $\lambda < \eta$. -/
theorem hasDerivAt_coordSlopeLower_of_pos {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) :
    HasDerivAt (coordSlopeLower a w) (coordSlopeLower a w lam * coordZLower a w lam ^ 2) lam :=
  (hasDerivAt_z_and_slope (zero_lt_one.trans (one_lt_coordZLower_of_pos ha hlam)).ne'
    (hasDerivAt_coordLower_of_pos ha hlam)).2
/-- Derivative $(p^-)'(\lambda) = \rho^-(\lambda)$ on $\mathbb{R}$ for $a \le 0$ and $w > 0$. -/
theorem hasDerivAt_coordLower_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) (lam : ℝ) :
    HasDerivAt (coordLower a w) (coordSlopeLower a w lam) lam :=
  (coordLower_germ_of_nonpos ha hw lam).2
/-- Derivative $(z^-)' = (z^-)^2 (z^- - 1)$ on $\mathbb{R}$ for $a \le 0$ and $w > 0$. -/
theorem hasDerivAt_coordZLower_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) (lam : ℝ) :
    HasDerivAt (coordZLower a w) (coordZLower a w lam ^ 2 * (coordZLower a w lam - 1)) lam :=
  (hasDerivAt_z_and_slope (coordZLower_pos hw fun h ↦ (ha.not_gt h).elim).ne'
    (hasDerivAt_coordLower_of_nonpos ha hw lam)).1
/-- Derivative $(\rho^-)' = \rho^- (z^-)^2$ on $\mathbb{R}$ for $a \le 0$ and $w > 0$. -/
theorem hasDerivAt_coordSlopeLower_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) (lam : ℝ) :
    HasDerivAt (coordSlopeLower a w) (coordSlopeLower a w lam * coordZLower a w lam ^ 2) lam :=
  (hasDerivAt_z_and_slope (coordZLower_pos hw fun h ↦ (ha.not_gt h).elim).ne'
    (hasDerivAt_coordLower_of_nonpos ha hw lam)).2
/-- Unified derivative $(p^-)'(\lambda) = \rho^-(\lambda)$ across all $a \in \mathbb{R}$. -/
theorem hasDerivAt_coordLower {a w lam : ℝ} (hw : 0 < w) (hlam : 0 < a → lam < coordBarrier a w) :
    HasDerivAt (coordLower a w) (coordSlopeLower a w lam) lam := by
  rcases lt_or_ge 0 a with ha | ha
  exacts [hasDerivAt_coordLower_of_pos ha (hlam ha), hasDerivAt_coordLower_of_nonpos ha hw lam]
/-- Unified derivative $(z^-)'(\lambda) = z^-(\lambda)^2 (z^-(\lambda) - 1)$ for all $a$. -/
theorem hasDerivAt_coordZLower {a w lam : ℝ} (hw : 0 < w) (hlam : 0 < a → lam < coordBarrier a w) :
    HasDerivAt (coordZLower a w) (coordZLower a w lam ^ 2 * (coordZLower a w lam - 1)) lam := by
  rcases lt_or_ge 0 a with ha | ha
  exacts [hasDerivAt_coordZLower_of_pos ha (hlam ha), hasDerivAt_coordZLower_of_nonpos ha hw lam]
/-- Unified derivative $(\rho^-)'(\lambda) = \rho^-(\lambda) z^-(\lambda)^2$ for all $a$. -/
theorem hasDerivAt_coordSlopeLower {a w lam : ℝ} (hw : 0 < w)
    (hlam : 0 < a → lam < coordBarrier a w) :
    HasDerivAt (coordSlopeLower a w) (coordSlopeLower a w lam * coordZLower a w lam ^ 2) lam := by
  rcases lt_or_ge 0 a with ha | ha
  exacts [hasDerivAt_coordSlopeLower_of_pos ha (hlam ha),
    hasDerivAt_coordSlopeLower_of_nonpos ha hw lam]
/-- Derivative $(p^+)'(\lambda) = \rho^+(\lambda)$ for $a > 0$ and $\lambda < \eta$. -/
theorem hasDerivAt_coordUpper {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    HasDerivAt (coordUpper a w) (coordSlopeUpper a w lam) lam := by
  refine (((hasDerivAt_upperBranch (sub_pos.mpr hlam)).comp lam
    ((hasDerivAt_id lam).const_sub (coordBarrier a w))).const_mul a⁻¹).congr_deriv ?_
  rw [coordSlopeUpper_eq ha hlam]; ring
/-- Derivative $(z^+)' = (z^+)^2 (z^+ - 1)$ for $a > 0$ and $\lambda < \eta$. -/
theorem hasDerivAt_coordZUpper {a : ℝ} (ha : 0 < a) {w lam : ℝ} (hlam : lam < coordBarrier a w) :
    HasDerivAt (coordZUpper a w) (coordZUpper a w lam ^ 2 * (coordZUpper a w lam - 1)) lam :=
  (hasDerivAt_z_and_slope (coordZUpper_neg ha hlam).ne (hasDerivAt_coordUpper ha hlam)).1
/-- Derivative $(\rho^+)' = \rho^+ (z^+)^2$ for $a > 0$ and $\lambda < \eta$. -/
theorem hasDerivAt_coordSlopeUpper {a : ℝ} (ha : 0 < a) {w lam : ℝ}
    (hlam : lam < coordBarrier a w) :
    HasDerivAt (coordSlopeUpper a w) (coordSlopeUpper a w lam * coordZUpper a w lam ^ 2) lam :=
  (hasDerivAt_z_and_slope (coordZUpper_neg ha hlam).ne (hasDerivAt_coordUpper ha hlam)).2
/-! ### 6. Monotonicity and endpoint limits of coordinate branches -/
/-- For $a \le 0$ and $w > 0$, `coordLower a w` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_coordLower_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) :
    StrictMono (coordLower a w) := strictMono_of_deriv_pos fun lam ↦ by
  rw [(hasDerivAt_coordLower_of_nonpos ha hw lam).deriv]
  exact coordSlopeLower_pos hw fun hpos ↦ (ha.not_gt hpos).elim
/-- For $a > 0$, `coordLower a w` is strictly increasing on $(-\infty, \eta]$. -/
theorem strictMonoOn_coordLower_of_pos {a : ℝ} (ha : 0 < a) (w : ℝ) :
    StrictMonoOn (coordLower a w) (Iic (coordBarrier a w)) := fun x hx y hy hxy ↦ by
  rw [coordLower_of_pos ha, coordLower_of_pos ha]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_lowerBranch (sub_nonneg.mpr hy) (sub_nonneg.mpr hx) (by linarith))
    (inv_pos.mpr ha)
/-- For $a > 0$, `coordUpper a w` is strictly decreasing on $(-\infty, \eta]$. -/
theorem strictAntiOn_coordUpper {a : ℝ} (ha : 0 < a) (w : ℝ) :
    StrictAntiOn (coordUpper a w) (Iic (coordBarrier a w)) := fun x hx y hy hxy ↦ by
  rw [coordUpper_def, coordUpper_def]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_upperBranch (sub_nonneg.mpr hy) (sub_nonneg.mpr hx) (by linarith))
    (inv_pos.mpr ha)
private lemma tendsto_coordBarrier_sub_atBot (a w : ℝ) :
    Tendsto (fun lam : ℝ ↦ coordBarrier a w - lam) atBot atTop :=
  ((tendsto_const_nhds (x := coordBarrier a w)).add_atTop tendsto_neg_atBot_atTop).congr
    fun _ ↦ (sub_eq_add_neg _ _).symm
/-- For $w > 0$, $p^-(\lambda) \to 0$ as $\lambda \to -\infty$ across all $a \in \mathbb{R}$. -/
theorem tendsto_coordLower_atBot {a w : ℝ} (hw : 0 < w) : Tendsto (coordLower a w) atBot (𝓝 0) := by
  rcases lt_or_ge 0 a with ha | ha
  · have h := (tendsto_lowerBranch_atTop.comp (tendsto_coordBarrier_sub_atBot a w)).const_mul a⁻¹
    simpa [mul_zero] using h.congr fun lam ↦ (coordLower_of_pos ha w lam).symm
  · refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun lam ↦ hb.trans (coordLower_pos hw lam),
      fun b hb ↦ ?_⟩
    let L : ℝ := Real.log ((b / 2) / w) - a * (b / 2) + a / 2
    have hp_eq : coordLower a w L = b / 2 :=
      ((coord_eq_iff_of_nonpos ha hw).mp ⟨half_pos hb, rfl⟩).symm
    filter_upwards [eventually_le_atBot L] with lam hlam
    have hle : coordLower a w lam ≤ b / 2 := by
      rw [← hp_eq]; exact (strictMono_coordLower_of_nonpos ha hw).monotone hlam
    linarith
/-- For $a \le 0$ and $w > 0$, $p^-(\lambda) \to +\infty$ as $\lambda \to +\infty$. -/
theorem tendsto_coordLower_atTop_of_nonpos {a w : ℝ} (ha : a ≤ 0) (hw : 0 < w) :
    Tendsto (coordLower a w) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  have hp0 : 0 < max (1 : ℝ) M := zero_lt_one.trans_le (le_max_left 1 M)
  let L : ℝ := Real.log (max 1 M / w) - a * max 1 M + a / 2
  have hp_eq : coordLower a w L = max 1 M := ((coord_eq_iff_of_nonpos ha hw).mp ⟨hp0, rfl⟩).symm
  refine ⟨L, fun lam hlam ↦ (le_max_right 1 M).trans ?_⟩
  rw [← hp_eq]; exact (strictMono_coordLower_of_nonpos ha hw).monotone hlam
/-- For $w > 0$, $z^-(\lambda) \to 1$ as $\lambda \to -\infty$ across all $a \in \mathbb{R}$. -/
theorem tendsto_coordZLower_atBot {a w : ℝ} (hw : 0 < w) :
    Tendsto (coordZLower a w) atBot (𝓝 1) := by
  have h1 : Tendsto (fun lam : ℝ ↦ 1 - a * coordLower a w lam) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_coordLower_atBot (a := a) hw).const_mul a)
  rw [← inv_one]; exact (h1.inv₀ one_ne_zero).congr fun lam ↦ (coordZLower_def a w lam).symm
/-- For $w > 0$, $\rho^-(\lambda) \to 0$ as $\lambda \to -\infty$ across all $a \in \mathbb{R}$. -/
theorem tendsto_coordSlopeLower_atBot {a w : ℝ} (hw : 0 < w) :
    Tendsto (coordSlopeLower a w) atBot (𝓝 0) := by
  rw [← zero_mul (1 : ℝ)]
  exact ((tendsto_coordLower_atBot (a := a) hw).mul (tendsto_coordZLower_atBot hw)).congr
    fun lam ↦ (coordSlopeLower_def a w lam).symm
/-- For $a > 0$, $p^+(\lambda) \to +\infty$ as $\lambda \to -\infty$. -/
theorem tendsto_coordUpper_atBot {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordUpper a w) atBot atTop :=
  (tendsto_upperBranch_atTop.comp (tendsto_coordBarrier_sub_atBot a w)).const_mul_atTop
    (inv_pos.mpr ha)
/-- For $a > 0$, $z^+(\lambda) \to 0$ as $\lambda \to -\infty$. -/
theorem tendsto_coordZUpper_atBot {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordZUpper a w) atBot (𝓝 0) := by
  refine (tendsto_inv_atBot_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot
    (tendsto_neg_atTop_atBot.comp (tendsto_upperBranch_atTop.comp
      (tendsto_coordBarrier_sub_atBot a w))))).congr fun lam ↦ ?_
  simp [coordZUpper_def, coordUpper_def, mul_inv_cancel_left₀ ha.ne', sub_eq_add_neg]
/-- For $a > 0$, $\rho^+(\lambda) \to -a^{-1}$ as $\lambda \to -\infty$. -/
theorem tendsto_coordSlopeUpper_atBot {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordSlopeUpper a w) atBot (𝓝 (-a⁻¹)) := by
  have hu := (tendsto_upperBranch_atTop.comp (tendsto_coordBarrier_sub_atBot a w)).atTop_add
    (tendsto_const_nhds (x := (-1 : ℝ)))
  have hlim : Tendsto (fun lam : ℝ ↦ -(a⁻¹ * (1 + (upperBranch (coordBarrier a w - lam) + -1)⁻¹)))
      atBot (𝓝 (-a⁻¹)) := by
    simpa using
      (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hu)).const_mul a⁻¹).neg
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (coordBarrier a w)] with lam hlam
  have hu1 : upperBranch (coordBarrier a w - lam) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_upperBranch (sub_pos.mpr hlam)).ne'
  rw [coordSlopeUpper_eq ha hlam, ← sub_eq_add_neg]; field_simp [hu1]; ring
/-- As $\lambda \to \eta^-$, $p^-(\lambda) \to a^{-1}$ for $a > 0$. -/
theorem tendsto_coordLower_nhdsLT_coordBarrier {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordLower a w) (𝓝[<] (coordBarrier a w)) (𝓝 a⁻¹) := by
  have hc : Continuous (coordLower a w) := (continuous_const.mul (continuous_lowerBranch.comp
    (continuous_const.sub continuous_id))).congr fun lam ↦ (coordLower_of_pos ha w lam).symm
  simpa [coordLower_coordBarrier ha] using
    (hc.tendsto (coordBarrier a w)).mono_left nhdsWithin_le_nhds
/-- As $\lambda \to \eta^-$, $z^-(\lambda) \to +\infty$ for $a > 0$. -/
theorem tendsto_coordZLower_nhdsLT_coordBarrier {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordZLower a w) (𝓝[<] (coordBarrier a w)) atTop := by
  have hden := tendsto_nhdsGT_zero_of_continuous
    (f := fun lam ↦ 1 - lowerBranch (coordBarrier a w - lam))
    (a := coordBarrier a w) (s := Iio (coordBarrier a w))
    (continuous_const.sub (continuous_lowerBranch.comp (continuous_const.sub continuous_id)))
    (by simp) fun _ hlam ↦ sub_pos.mpr (lowerBranch_lt_one (sub_pos.mpr hlam))
  refine (tendsto_inv_nhdsGT_zero.comp hden).congr fun lam ↦ ?_
  simp [coordZLower_def, coordLower_of_pos ha, mul_inv_cancel_left₀ ha.ne']
/-- As $\lambda \to \eta^-$, $\rho^-(\lambda) \to +\infty$ for $a > 0$. -/
theorem tendsto_coordSlopeLower_nhdsLT_coordBarrier {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordSlopeLower a w) (𝓝[<] (coordBarrier a w)) atTop :=
  (tendsto_coordLower_nhdsLT_coordBarrier ha w).pos_mul_atTop (inv_pos.mpr ha)
    (tendsto_coordZLower_nhdsLT_coordBarrier ha w)
/-- As $\lambda \to \eta^-$, $p^+(\lambda) \to a^{-1}$. -/
theorem tendsto_coordUpper_nhdsLT_coordBarrier (a w : ℝ) :
    Tendsto (coordUpper a w) (𝓝[<] (coordBarrier a w)) (𝓝 a⁻¹) := by
  have hc : Continuous (coordUpper a w) :=
    continuous_const.mul (continuous_upperBranch.comp (continuous_const.sub continuous_id))
  simpa [coordUpper_coordBarrier] using (hc.tendsto (coordBarrier a w)).mono_left nhdsWithin_le_nhds
/-- As $\lambda \to \eta^-$, $z^+(\lambda) \to -\infty$ for $a > 0$. -/
theorem tendsto_coordZUpper_nhdsLT_coordBarrier {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordZUpper a w) (𝓝[<] (coordBarrier a w)) atBot := by
  have hden := tendsto_nhdsGT_zero_of_continuous
    (f := fun lam ↦ upperBranch (coordBarrier a w - lam) - 1)
    (a := coordBarrier a w) (s := Iio (coordBarrier a w))
    ((continuous_upperBranch.comp (continuous_const.sub continuous_id)).sub continuous_const)
    (by simp) fun _ hlam ↦ sub_pos.mpr (one_lt_upperBranch (sub_pos.mpr hlam))
  refine (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hden)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam < coordBarrier a w)
  have hu : 1 < upperBranch (coordBarrier a w - lam) := one_lt_upperBranch (sub_pos.mpr hlam)
  rw [coordZUpper_def, coordUpper_def, mul_inv_cancel_left₀ ha.ne', inv_eq_one_div,
    Function.comp_apply, Function.comp_apply, inv_eq_one_div]
  field_simp [sub_ne_zero.mpr hu.ne', sub_ne_zero.mpr hu.ne]; ring
/-- As $\lambda \to \eta^-$, $\rho^+(\lambda) \to -\infty$ for $a > 0$. -/
theorem tendsto_coordSlopeUpper_nhdsLT_coordBarrier {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Tendsto (coordSlopeUpper a w) (𝓝[<] (coordBarrier a w)) atBot :=
  (tendsto_coordUpper_nhdsLT_coordBarrier a w).pos_mul_atBot (inv_pos.mpr ha)
    (tendsto_coordZUpper_nhdsLT_coordBarrier ha w)

end Papers.arxiv_2610_15369
