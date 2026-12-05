module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.SparseSpaces
public import Papers.arxiv_2606_12202.PrimesAndAsymptoticDim
public import Papers.arxiv_2606_12202.Tryposity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 3 Concrete Examples, Basepoint Independence, and Remark 3.3

This module formalizes the remaining general properties and all concrete examples of Section 3
(`\label{tryp}`, lines 542–681) of William Geller and Michał Misiurewicz, *Sparse metric spaces
and sparse ends* (`arXiv:2606.12202v1`):

* Convex-ball leipodistance identity on subspaces of $\mathbb{R}$, monotonicity and basepoint-shift
  inequalities for `ballConvexityGap`, and basepoint independence of `lowerTryposityOrder`,
  `upperTryposityOrder`, and `HasTryposityOrderAt` (`sparse.tex:549–550`).
* **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): invariance of lower, upper, and exact
  tryposity orders at infinity under passing to an $A$-dense subspace.
* **Example 3.1** (`\label{trypq}`, `sparse.tex:555–585`): $\tau(X_q) = 1 - 1 / q$ for $q > 1$.
* **Example 3.2** (`\label{trypexp}`, `sparse.tex:587–599`): $\tau(X) = 1$ for
  $X = \{0\} \cup \{2^n : n \ge 1\}$.
* **Example 3.7** (`sparse.tex:667–670`): $X = X_3 \cup \{n^3 + n : n \ge 1\}$ has
  $\sigma(X) = 1 / 3$ and $\tau(X) = 2 / 3$.
* **Example 3.8** (`sparse.tex:676–680`):
  $X = \{0\} \cup \bigcup_{k=1}^\infty [2^{2k}, 2^{2k+1}]$ has $\tau(X) = 1$.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Convex-Ball Leipodistance Identity on Subspaces of $\mathbb{R}$ -/

/-- On any subspace $S \subseteq \mathbb{R}$, the hyperdistance between two points
$x, y \in \overline{B}_S(x_0, R)$ computed inside the closed ball coincides with their
hyperdistance in $S$. -/
theorem hyperdist_closedBall_eq_of_real_subspace {S : Set ℝ} (x₀ : S) (R : ℝ)
    (x y : Metric.closedBall x₀ R) :
    hyperdist x y = hyperdist (x : S) (y : S) := by
  refine le_antisymm ?_ (hyperdist_coe_le_hyperdist_subtype (Metric.closedBall x₀ R) x y)
  rw [hyperdist_def, hyperdist_def]
  have hinf : sInf (hyperdistRadiusSet x y) ≤ sInf (hyperdistRadiusSet (x : S) (y : S)) := by
    refine le_csInf (hyperdistRadiusSet_nonempty (x : S) (y : S)) fun r hr ↦ ?_
    rcases le_or_gt (dist x y) r with hle | hlt
    · exact (csInf_le (bddBelow_hyperdistRadiusSet x y) (dist_mem_hyperdistRadiusSet x y)).trans hle
    · rcases mem_hyperdistRadiusSet_iff.mp hr with ⟨z, hzx, hzy⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq] at hzx hzy
      have hxy : dist x y = |((x : S) : ℝ) - ((y : S) : ℝ)| := rfl
      rw [hxy] at hlt
      have hxR : |((x : S) : ℝ) - (x₀ : ℝ)| ≤ R := Metric.mem_closedBall.mp x.2
      have hyR : |((y : S) : ℝ) - (x₀ : ℝ)| ≤ R := Metric.mem_closedBall.mp y.2
      have hzR : |(z : ℝ) - (x₀ : ℝ)| ≤ R := by
        rw [abs_le] at hxR hyR hzx hzy ⊢
        rcases le_total ((x : S) : ℝ) ((y : S) : ℝ) with hle_xy | hle_yx
        · rw [abs_of_nonpos (sub_nonpos.mpr hle_xy)] at hlt; constructor <;> linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hle_yx)] at hlt; constructor <;> linarith
      exact csInf_le (bddBelow_hyperdistRadiusSet x y) (mem_hyperdistRadiusSet_iff.mpr
        ⟨⟨z, Metric.mem_closedBall.mpr hzR⟩,
          Metric.mem_closedBall.mpr hzx, Metric.mem_closedBall.mpr hzy⟩)
  linarith

/-- On any subspace $S \subseteq \mathbb{R}$, the leipodistance between two points
$x, y \in \overline{B}_S(x_0, R)$ computed inside the closed ball equals their leipodistance in
$S$. -/
theorem leipodist_closedBall_eq_of_real_subspace {S : Set ℝ} (x₀ : S) (R : ℝ)
    (x y : Metric.closedBall x₀ R) :
    leipodist x y = leipodist (x : S) (y : S) := by
  rw [leipodist_def, leipodist_def, hyperdist_closedBall_eq_of_real_subspace]; rfl

/-- Inclusion monotonicity of `ballConvexityGap` on subspaces of $\mathbb{R}$ whenever
$\overline{B}_S(x_1, R_1) \subseteq \overline{B}_S(x_2, R_2)$. -/
theorem ballConvexityGap_le_of_closedBall_subset_of_real_subspace {S : Set ℝ}
    {x₁ x₂ : S} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hsub : Metric.closedBall x₁ R₁ ⊆ Metric.closedBall x₂ R₂) :
    ballConvexityGap x₁ R₁ ≤ ballConvexityGap x₂ R₂ := by
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall x₁ R₁ := ⟨x₁, Metric.mem_closedBall_self hR₁⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨x, y, rfl⟩
  let x' : Metric.closedBall x₂ R₂ := ⟨x.1, hsub x.2⟩
  let y' : Metric.closedBall x₂ R₂ := ⟨y.1, hsub y.2⟩
  rw [leipodist_closedBall_eq_of_real_subspace x₁ R₁ x y,
    ← leipodist_closedBall_eq_of_real_subspace x₂ R₂ x' y']
  exact leipodist_le_ballConvexityGap x₂ R₂ x' y'

/-- For any subspace $S \subseteq \mathbb{R}$ and $0 \le R_1 \le R_2$,
$\gamma(\overline{B}_S(x_0, R_1)) \le \gamma(\overline{B}_S(x_0, R_2))$. -/
theorem ballConvexityGap_mono_of_real_subspace {S : Set ℝ} (x₀ : S) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    ballConvexityGap x₀ R₁ ≤ ballConvexityGap x₀ R₂ :=
  ballConvexityGap_le_of_closedBall_subset_of_real_subspace hR₁
    (Metric.closedBall_subset_closedBall hR)

/-- Basepoint shift inequality for `ballConvexityGap` on subspaces of $\mathbb{R}$:
$\gamma(\overline{B}_S(x_1, R)) \le \gamma(\overline{B}_S(x_2, R + d(x_1, x_2)))$ for $R \ge 0$. -/
theorem ballConvexityGap_le_add_dist_of_real_subspace {S : Set ℝ} (x₁ x₂ : S) {R : ℝ}
    (hR : 0 ≤ R) :
    ballConvexityGap x₁ R ≤ ballConvexityGap x₂ (R + dist x₁ x₂) := by
  refine ballConvexityGap_le_of_closedBall_subset_of_real_subspace hR fun z hz ↦ ?_
  rw [Metric.mem_closedBall] at hz ⊢; linarith [dist_triangle z x₁ x₂]

/-! ### Asymptotic Order Comparison, Basepoint Independence (`sparse.tex:549`), and Remark 3.3 -/

section AsymptoticComparison

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- When $\gamma(\overline{B}(x_0, R)) \to \infty$, the tryposity ratio is eventually
nonnegative. -/
theorem eventually_tryposityRatio_nonneg_of_tendsto {x₀ : X}
    (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop) :
    ∀ᶠ R in atTop, 0 ≤ tryposityRatio x₀ R := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), hx₀.eventually_ge_atTop (1 : ℝ)] with R hR hg
  rw [tryposityRatio_def]; exact div_nonneg (Real.log_nonneg hg) (Real.log_pos hR).le

private theorem log_le_log_of_nonneg_of_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    Real.log a ≤ Real.log b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.log_zero]; exact Real.log_nonneg hb
  · exact Real.log_le_log ha_pos hab

private theorem eventually_tryposityRatio_le_of_ballConvexityGap_le
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A B C D : ℝ} (hA : 0 < A) (_hC : 0 < C) (hD : 0 ≤ D)
    (hle : ∀ᶠ R in atTop, ballConvexityGap y₀ R ≤ C * ballConvexityGap x₀ (A * R + B) + D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, tryposityRatio y₀ R ≤ (1 + ε) * tryposityRatio x₀ (A * R + B) + ε := by
  have hAtend : Tendsto (fun R : ℝ ↦ A * R + B) atTop atTop :=
    (tendsto_id.const_mul_atTop hA).atTop_add tendsto_const_nhds
  let C' : ℝ := max C 1 + D
  have hC'1 : 1 ≤ C' := by dsimp [C']; linarith [le_max_right C 1]
  have hC'pos : 0 < C' := zero_lt_one.trans_le hC'1
  let M : ℝ := A + |B| + 1
  have hMpos : 0 < M := by dsimp [M]; linarith [abs_nonneg B]
  let K : ℝ := max (|Real.log C'| / ε + 1) (|Real.log M| / ε + 1)
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp K)), hle,
    hAtend.eventually (eventually_gt_atTop (1 : ℝ)),
    hAtend.eventually (hx₀.eventually_ge_atTop (1 : ℝ))] with R hR hfunc hAR1 hx1
  have hR1 : (1 : ℝ) < R := by linarith [le_of_max_le_left hR]
  have hRpos : 0 < R := zero_lt_one.trans hR1
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hKlog : K ≤ Real.log R := by
    rw [← Real.log_exp K]; exact Real.log_le_log (Real.exp_pos K) (le_of_max_le_right hR)
  have hC_eps : Real.log C' / Real.log R ≤ ε := by
    rw [div_le_iff₀ hlogR]
    have h1 : |Real.log C'| / ε + 1 ≤ Real.log R := (le_max_left _ _).trans hKlog
    have h2 := (div_le_iff₀ hε).mp (by linarith : |Real.log C'| / ε ≤ Real.log R)
    exact (le_abs_self (Real.log C')).trans (by linarith)
  have hM_eps : Real.log M / Real.log R ≤ ε := by
    rw [div_le_iff₀ hlogR]
    have h1 : |Real.log M| / ε + 1 ≤ Real.log R := (le_max_right _ _).trans hKlog
    have h2 := (div_le_iff₀ hε).mp (by linarith : |Real.log M| / ε ≤ Real.log R)
    exact (le_abs_self (Real.log M)).trans (by linarith)
  have hARpos : 0 < A * R + B := zero_lt_one.trans hAR1
  have hlogAR : 0 < Real.log (A * R + B) := Real.log_pos hAR1
  have hBR : B ≤ |B| * R := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) hR1.le)
  have hlogAR_le : Real.log (A * R + B) ≤ Real.log M + Real.log R :=
    (Real.log_le_log hARpos (by dsimp [M]; linarith)).trans_eq (Real.log_mul hMpos.ne' hRpos.ne')
  have hdivAR : Real.log (A * R + B) / Real.log R ≤ 1 + ε := by
    have h1 := div_le_div_of_nonneg_right hlogAR_le hlogR.le
    rw [add_div, div_self hlogR.ne'] at h1; linarith
  have hy_nonneg : 0 ≤ ballConvexityGap y₀ R := ballConvexityGap_nonneg y₀ hRpos.le
  have hxpos : 0 < ballConvexityGap x₀ (A * R + B) := zero_lt_one.trans_le hx1
  have hfunc' : ballConvexityGap y₀ R ≤ C' * ballConvexityGap x₀ (A * R + B) := by
    dsimp [C']; nlinarith [le_max_left C 1]
  have hlog_func : Real.log (ballConvexityGap y₀ R) ≤
      Real.log C' + Real.log (ballConvexityGap x₀ (A * R + B)) :=
    (log_le_log_of_nonneg_of_one_le hy_nonneg (one_le_mul_of_one_le_of_one_le hC'1 hx1)
      hfunc').trans_eq (Real.log_mul hC'pos.ne' hxpos.ne')
  have hratio_nonneg : 0 ≤ tryposityRatio x₀ (A * R + B) := by
    rw [tryposityRatio_def]; exact div_nonneg (Real.log_nonneg hx1) hlogAR.le
  have hrewrite : Real.log (ballConvexityGap x₀ (A * R + B)) / Real.log R =
      tryposityRatio x₀ (A * R + B) * (Real.log (A * R + B) / Real.log R) := by
    rw [tryposityRatio_def, div_mul_div_cancel₀ hlogAR.ne']
  rw [tryposityRatio_def]
  have hstep1 := div_le_div_of_nonneg_right hlog_func hlogR.le
  rw [add_div, hrewrite] at hstep1
  linarith [mul_le_mul_of_nonneg_left hdivAR hratio_nonneg]

/-- Upper tryposity order inequality under a linear-scale bound
$\gamma(\overline{B}(y_0, R)) \le C \gamma(\overline{B}(x_0, A R + B)) + D$. -/
theorem upperTryposityOrder_le_of_ballConvexityGap_le
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A B C D : ℝ} (hA : 0 < A) (hC : 0 < C) (hD : 0 ≤ D)
    (hle : ∀ᶠ R in atTop, ballConvexityGap y₀ R ≤ C * ballConvexityGap x₀ (A * R + B) + D) :
    upperTryposityOrder y₀ ≤ upperTryposityOrder x₀ := by
  rw [upperTryposityOrder_def, upperTryposityOrder_def, limsup_le_iff]; intro c hc
  induction c using EReal.rec with
  | bot => exact (not_lt_bot hc).elim
  | top => exact Eventually.of_forall fun R ↦ EReal.coe_lt_top (tryposityRatio y₀ R)
  | coe r =>
    have h0x : (0 : EReal) ≤ limsup (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop := by
      rw [← limsup_const (f := (atTop : Filter ℝ)) (b := (0 : EReal))]
      exact limsup_le_limsup ((eventually_tryposityRatio_nonneg_of_tendsto hx₀).mono fun R hR ↦ by
        exact_mod_cast hR)
    obtain ⟨r', hr'0, hlt_r', hr'_lt⟩ : ∃ r' : ℝ, 0 ≤ r' ∧
        limsup (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop < (r' : EReal) ∧ r' < r := by
      generalize hlim : limsup (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop = a at hc h0x
      induction a using EReal.rec with
      | bot => exact (not_le_of_gt EReal.bot_lt_zero h0x).elim
      | top => exact (not_top_lt hc).elim
      | coe s =>
        have hs0 : 0 ≤ s := by exact_mod_cast h0x
        have hsr : s < r := by exact_mod_cast hc
        exact ⟨(s + r) / 2, by linarith, by exact_mod_cast (by linarith : s < (s + r) / 2),
          by linarith⟩
    let ε : ℝ := (r - r') / (2 * (r' + 1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hr'_lt) (by linarith)
    have hAtend : Tendsto (fun R : ℝ ↦ A * R + B) atTop atTop :=
      (tendsto_id.const_mul_atTop hA).atTop_add tendsto_const_nhds
    have hlt_ev : ∀ᶠ S in atTop, tryposityRatio x₀ S < r' := by
      filter_upwards [eventually_lt_of_limsup_lt hlt_r'] with S hS; exact_mod_cast hS
    filter_upwards [eventually_tryposityRatio_le_of_ballConvexityGap_le hx₀ hA hC hD hle hε,
      hAtend.eventually hlt_ev] with R hR1 hR2
    have hpos : 0 < r' + 1 := by linarith
    have hbound : (1 + ε) * r' + ε < r := by
      dsimp [ε]
      have : (r - r') / (2 * (r' + 1)) * (r' + 1) = (r - r') / 2 := by field_simp [hpos.ne']
      linarith
    exact_mod_cast (hR1.trans_lt (by nlinarith)).trans hbound

/-- Lower tryposity order inequality under a linear-scale bound
$\gamma(\overline{B}(y_0, R)) \le C \gamma(\overline{B}(x_0, A R + B)) + D$. -/
theorem lowerTryposityOrder_le_of_ballConvexityGap_le
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A B C D : ℝ} (hA : 0 < A) (hC : 0 < C) (hD : 0 ≤ D)
    (hle : ∀ᶠ R in atTop, ballConvexityGap y₀ R ≤ C * ballConvexityGap x₀ (A * R + B) + D) :
    lowerTryposityOrder y₀ ≤ lowerTryposityOrder x₀ := by
  rw [lowerTryposityOrder_def, lowerTryposityOrder_def, le_liminf_iff]; intro c hc
  induction c using EReal.rec with
  | bot => exact Eventually.of_forall fun R ↦ EReal.bot_lt_coe (tryposityRatio x₀ R)
  | top => exact (not_top_lt hc).elim
  | coe r =>
    by_cases hr : r < 0
    · filter_upwards [eventually_tryposityRatio_nonneg_of_tendsto hx₀] with R hR
      exact_mod_cast (hr.trans_le hR)
    · push Not at hr
      obtain ⟨r', hrr', hr'_lt⟩ : ∃ r' : ℝ, r < r' ∧
          (r' : EReal) < liminf (fun R : ℝ ↦ (tryposityRatio y₀ R : EReal)) atTop := by
        generalize hlim : liminf (fun R : ℝ ↦ (tryposityRatio y₀ R : EReal)) atTop = a at hc
        induction a using EReal.rec with
        | bot => exact (not_lt_bot hc).elim
        | top => exact ⟨r + 1, lt_add_one r, EReal.coe_lt_top (r + 1)⟩
        | coe s =>
          have hrs : r < s := by exact_mod_cast hc
          exact ⟨(r + s) / 2, by linarith, by exact_mod_cast (by linarith : (r + s) / 2 < s)⟩
      let ε : ℝ := (r' - r) / (2 * (r + 1))
      have hε : 0 < ε := div_pos (sub_pos.mpr hrr') (by linarith)
      have hgt_ev : ∀ᶠ R in atTop, r' < tryposityRatio y₀ R := by
        filter_upwards [eventually_lt_of_lt_liminf hr'_lt] with R hR; exact_mod_cast hR
      have hcomb : ∀ᶠ R in atTop, r < tryposityRatio x₀ (A * R + B) := by
        filter_upwards [hgt_ev,
          eventually_tryposityRatio_le_of_ballConvexityGap_le hx₀ hA hC hD hle hε] with R hR1 hR2
        have hpos : 0 < r + 1 := by linarith
        have hbound : (1 + ε) * r + ε < r' := by
          dsimp [ε]
          have : (r' - r) / (2 * (r + 1)) * (r + 1) = (r' - r) / 2 := by field_simp [hpos.ne']
          linarith
        have : (1 + ε) * r + ε < (1 + ε) * tryposityRatio x₀ (A * R + B) + ε :=
          hbound.trans (hR1.trans_le hR2)
        nlinarith
      have hInv : Tendsto (fun S : ℝ ↦ (S - B) / A) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro R₀
        refine ⟨A * R₀ + B, fun S hS ↦ ?_⟩; rw [le_div_iff₀ hA]; linarith
      filter_upwards [hInv.eventually hcomb] with S hS
      have hAS : A * ((S - B) / A) + B = S := by rw [mul_div_cancel₀ _ hA.ne', sub_add_cancel]
      rw [hAS] at hS; exact_mod_cast hS

/-- If $(X, x_0)$ has tryposity order $\tau$, then $\underline{\tau}(X) = \tau$
(`sparse.tex:548–550`). -/
theorem HasTryposityOrderAt.lowerTryposityOrder_eq {x₀ : X} {τ : ℝ}
    (h : HasTryposityOrderAt x₀ τ) :
    lowerTryposityOrder x₀ = (τ : EReal) := by
  rw [hasTryposityOrderAt_iff, ← EReal.tendsto_coe] at h
  rw [lowerTryposityOrder_def]; exact h.liminf_eq

/-- If $(X, x_0)$ has tryposity order $\tau$, then $\overline{\tau}(X) = \tau$
(`sparse.tex:548–550`). -/
theorem HasTryposityOrderAt.upperTryposityOrder_eq {x₀ : X} {τ : ℝ}
    (h : HasTryposityOrderAt x₀ τ) :
    upperTryposityOrder x₀ = (τ : EReal) := by
  rw [hasTryposityOrderAt_iff, ← EReal.tendsto_coe] at h
  rw [upperTryposityOrder_def]; exact h.limsup_eq

/-- Characterization of `HasTryposityOrderAt x₀ τ` by $\underline{\tau}(X) = \tau$ and
$\overline{\tau}(X) = \tau$ (`sparse.tex:548–550`). -/
theorem hasTryposityOrderAt_iff_lower_and_upper {x₀ : X} {τ : ℝ} :
    HasTryposityOrderAt x₀ τ ↔
      lowerTryposityOrder x₀ = (τ : EReal) ∧ upperTryposityOrder x₀ = (τ : EReal) := by
  refine ⟨fun h ↦ ⟨h.lowerTryposityOrder_eq, h.upperTryposityOrder_eq⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [hasTryposityOrderAt_iff, ← EReal.tendsto_coe]
  rw [lowerTryposityOrder_def] at h1; rw [upperTryposityOrder_def] at h2
  exact tendsto_of_liminf_eq_limsup h1 h2

private theorem tendsto_ballConvexityGap_of_le
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A B C D : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hle : ∀ᶠ R in atTop, ballConvexityGap x₀ R ≤ C * ballConvexityGap y₀ (A * R + B) + D) :
    Tendsto (ballConvexityGap y₀) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  have hInv : Tendsto (fun S : ℝ ↦ (S - B) / A) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro R₀
    refine ⟨A * R₀ + B, fun S hS ↦ ?_⟩; rw [le_div_iff₀ hA]; linarith
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hInv.eventually (hle.and (hx₀.eventually_ge_atTop (C * M + D))))
  refine ⟨S₀, fun S hS ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hS₀ S hS
  have hAS : A * ((S - B) / A) + B = S := by rw [mul_div_cancel₀ _ hA.ne', sub_add_cancel]
  rw [hAS] at h1
  exact le_of_mul_le_mul_left (by linarith : C * M ≤ C * ballConvexityGap y₀ S) hC

/-- Equality of `lowerTryposityOrder` under mutual linear-scale bounds on `ballConvexityGap`. -/
theorem lowerTryposityOrder_eq_of_ballConvexityGap_equiv
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ}
    (hA₁ : 0 < A₁) (hC₁ : 0 < C₁) (hD₁ : 0 ≤ D₁)
    (hA₂ : 0 < A₂) (hC₂ : 0 < C₂) (hD₂ : 0 ≤ D₂)
    (hle₁ : ∀ᶠ R in atTop, ballConvexityGap y₀ R ≤ C₁ * ballConvexityGap x₀ (A₁ * R + B₁) + D₁)
    (hle₂ : ∀ᶠ R in atTop, ballConvexityGap x₀ R ≤ C₂ * ballConvexityGap y₀ (A₂ * R + B₂) + D₂) :
    lowerTryposityOrder y₀ = lowerTryposityOrder x₀ :=
  le_antisymm
    (lowerTryposityOrder_le_of_ballConvexityGap_le hx₀ hA₁ hC₁ hD₁ hle₁)
    (lowerTryposityOrder_le_of_ballConvexityGap_le
      (tendsto_ballConvexityGap_of_le hx₀ hA₂ hC₂ hle₂) hA₂ hC₂ hD₂ hle₂)

/-- Equality of `upperTryposityOrder` under mutual linear-scale bounds on `ballConvexityGap`. -/
theorem upperTryposityOrder_eq_of_ballConvexityGap_equiv
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ}
    (hA₁ : 0 < A₁) (hC₁ : 0 < C₁) (hD₁ : 0 ≤ D₁)
    (hA₂ : 0 < A₂) (hC₂ : 0 < C₂) (hD₂ : 0 ≤ D₂)
    (hle₁ : ∀ᶠ R in atTop, ballConvexityGap y₀ R ≤ C₁ * ballConvexityGap x₀ (A₁ * R + B₁) + D₁)
    (hle₂ : ∀ᶠ R in atTop, ballConvexityGap x₀ R ≤ C₂ * ballConvexityGap y₀ (A₂ * R + B₂) + D₂) :
    upperTryposityOrder y₀ = upperTryposityOrder x₀ :=
  le_antisymm
    (upperTryposityOrder_le_of_ballConvexityGap_le hx₀ hA₁ hC₁ hD₁ hle₁)
    (upperTryposityOrder_le_of_ballConvexityGap_le
      (tendsto_ballConvexityGap_of_le hx₀ hA₂ hC₂ hle₂) hA₂ hC₂ hD₂ hle₂)

/-- Equivalence of `HasTryposityOrderAt` under mutual linear-scale bounds on `ballConvexityGap`. -/
theorem hasTryposityOrderAt_iff_of_ballConvexityGap_equiv
    {x₀ : X} {y₀ : Y} (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop)
    {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ}
    (hA₁ : 0 < A₁) (hC₁ : 0 < C₁) (hD₁ : 0 ≤ D₁)
    (hA₂ : 0 < A₂) (hC₂ : 0 < C₂) (hD₂ : 0 ≤ D₂)
    (hle₁ : ∀ᶠ R in atTop, ballConvexityGap y₀ R ≤ C₁ * ballConvexityGap x₀ (A₁ * R + B₁) + D₁)
    (hle₂ : ∀ᶠ R in atTop, ballConvexityGap x₀ R ≤ C₂ * ballConvexityGap y₀ (A₂ * R + B₂) + D₂)
    (τ : ℝ) :
    HasTryposityOrderAt y₀ τ ↔ HasTryposityOrderAt x₀ τ := by
  rw [hasTryposityOrderAt_iff_lower_and_upper, hasTryposityOrderAt_iff_lower_and_upper,
    lowerTryposityOrder_eq_of_ballConvexityGap_equiv hx₀ hA₁ hC₁ hD₁ hA₂ hC₂ hD₂ hle₁ hle₂,
    upperTryposityOrder_eq_of_ballConvexityGap_equiv hx₀ hA₁ hC₁ hD₁ hA₂ hC₂ hD₂ hle₁ hle₂]

end AsymptoticComparison

/-- **Basepoint Independence of `lowerTryposityOrder`** on subspaces of $\mathbb{R}$
(`sparse.tex:549–550`). -/
theorem lowerTryposityOrder_eq_of_real_subspace {S : Set ℝ} (x₁ x₂ : S)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) :
    lowerTryposityOrder x₁ = lowerTryposityOrder x₂ := by
  symm
  refine lowerTryposityOrder_eq_of_ballConvexityGap_equiv h
    (A₁ := 1) (B₁ := dist x₂ x₁) (C₁ := 1) (D₁ := 0)
    (A₂ := 1) (B₂ := dist x₁ x₂) (C₂ := 1) (D₂ := 0)
    zero_lt_one zero_lt_one le_rfl zero_lt_one zero_lt_one le_rfl ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using ballConvexityGap_le_add_dist_of_real_subspace x₂ x₁ hR
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using ballConvexityGap_le_add_dist_of_real_subspace x₁ x₂ hR

/-- **Basepoint Independence of `upperTryposityOrder`** on subspaces of $\mathbb{R}$
(`sparse.tex:549–550`). -/
theorem upperTryposityOrder_eq_of_real_subspace {S : Set ℝ} (x₁ x₂ : S)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) :
    upperTryposityOrder x₁ = upperTryposityOrder x₂ := by
  symm
  refine upperTryposityOrder_eq_of_ballConvexityGap_equiv h
    (A₁ := 1) (B₁ := dist x₂ x₁) (C₁ := 1) (D₁ := 0)
    (A₂ := 1) (B₂ := dist x₁ x₂) (C₂ := 1) (D₂ := 0)
    zero_lt_one zero_lt_one le_rfl zero_lt_one zero_lt_one le_rfl ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using ballConvexityGap_le_add_dist_of_real_subspace x₂ x₁ hR
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using ballConvexityGap_le_add_dist_of_real_subspace x₁ x₂ hR

/-- **Basepoint Independence of `HasTryposityOrderAt`** on subspaces of $\mathbb{R}$
(`sparse.tex:549–550`). -/
theorem hasTryposityOrderAt_iff_of_real_subspace {S : Set ℝ} (x₁ x₂ : S)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) (τ : ℝ) :
    HasTryposityOrderAt x₁ τ ↔ HasTryposityOrderAt x₂ τ := by
  rw [hasTryposityOrderAt_iff_lower_and_upper, hasTryposityOrderAt_iff_lower_and_upper,
    lowerTryposityOrder_eq_of_real_subspace x₁ x₂ h,
    upperTryposityOrder_eq_of_real_subspace x₁ x₂ h]

/-- If $S' \subseteq S \subseteq X$ is $A$-dense in $S$, then for any $x, y \in S$ and
$x', y' \in S'$ with $d(x, x') \le A$ and $d(y, y') \le A$, the leipodistances satisfy
$ld_S(x, y) \le ld_{S'}(x', y') + 4 A$ and $ld_{S'}(x', y') \le ld_S(x', y') + 2 A$. -/
theorem leipodist_subspace_comparison_of_dense {X : Type*} [PseudoMetricSpace X]
    {S' S : Set X} (hsub : S' ⊆ S) {A : ℝ}
    (hA : ∀ x ∈ S, ∃ y ∈ S', dist x y ≤ A) :
    (∀ u v : S',
      leipodist u v ≤ leipodist (⟨u.1, hsub u.2⟩ : S) ⟨v.1, hsub v.2⟩ + 2 * A) ∧
    (∀ (x y : S) (x' y' : S'),
      dist (x : X) (x' : X) ≤ A → dist (y : X) (y' : X) ≤ A →
      leipodist x y ≤ leipodist x' y' + 4 * A) := by
  constructor
  · intro u v
    rw [leipodist_def, leipodist_def, hyperdist_def, hyperdist_def]
    have hinf : sInf (hyperdistRadiusSet u v) - A ≤
        sInf (hyperdistRadiusSet (⟨u.1, hsub u.2⟩ : S) ⟨v.1, hsub v.2⟩) := by
      refine le_csInf
        (hyperdistRadiusSet_nonempty (⟨u.1, hsub u.2⟩ : S) ⟨v.1, hsub v.2⟩) fun r hr ↦ ?_
      rcases mem_hyperdistRadiusSet_iff.mp hr with ⟨z, hzu, hzv⟩
      rw [Metric.mem_closedBall] at hzu hzv
      obtain ⟨s', hs', hzs'⟩ := hA z.1 z.2
      rw [dist_comm z.1 s'] at hzs'
      have h1 : dist s' u.1 ≤ r + A := by
        linarith [dist_triangle s' z.1 u.1, (show dist z.1 u.1 ≤ r from hzu)]
      have h2 : dist s' v.1 ≤ r + A := by
        linarith [dist_triangle s' z.1 v.1, (show dist z.1 v.1 ≤ r from hzv)]
      have hmem : r + A ∈ hyperdistRadiusSet u v := mem_hyperdistRadiusSet_iff.mpr
        ⟨⟨s', hs'⟩, Metric.mem_closedBall.mpr h1, Metric.mem_closedBall.mpr h2⟩
      linarith [csInf_le (bddBelow_hyperdistRadiusSet u v) hmem]
    change 2 * sInf (hyperdistRadiusSet u v) - dist u.1 v.1 ≤
      2 * sInf (hyperdistRadiusSet (⟨u.1, hsub u.2⟩ : S) ⟨v.1, hsub v.2⟩) - dist u.1 v.1 + 2 * A
    linarith
  · intro x y x' y' hx hy
    have hhd : hyperdist x y ≤ hyperdist x' y' + 2 * A := by
      rw [hyperdist_def, hyperdist_def]
      have hinf : sInf (hyperdistRadiusSet x y) - A ≤ sInf (hyperdistRadiusSet x' y') := by
        refine le_csInf (hyperdistRadiusSet_nonempty x' y') fun r hr ↦ ?_
        rcases mem_hyperdistRadiusSet_iff.mp hr with ⟨z', hz'x, hz'y⟩
        rw [Metric.mem_closedBall] at hz'x hz'y
        rw [dist_comm x.1 x'.1] at hx; rw [dist_comm y.1 y'.1] at hy
        have h1 : dist z'.1 x.1 ≤ r + A := by
          linarith [dist_triangle z'.1 x'.1 x.1, (show dist z'.1 x'.1 ≤ r from hz'x)]
        have h2 : dist z'.1 y.1 ≤ r + A := by
          linarith [dist_triangle z'.1 y'.1 y.1, (show dist z'.1 y'.1 ≤ r from hz'y)]
        have hmem : r + A ∈ hyperdistRadiusSet x y := mem_hyperdistRadiusSet_iff.mpr
          ⟨⟨z'.1, hsub z'.2⟩, Metric.mem_closedBall.mpr h1, Metric.mem_closedBall.mpr h2⟩
        linarith [csInf_le (bddBelow_hyperdistRadiusSet x y) hmem]
      linarith
    have hdist : dist x' y' ≤ dist x y + 2 * A := by
      have h1 := dist_triangle x'.1 x.1 y'.1
      have h2 := dist_triangle x.1 y.1 y'.1
      rw [dist_comm x'.1 x.1] at h1
      change dist x'.1 y'.1 ≤ dist x.1 y.1 + 2 * A; linarith
    rw [leipodist_def, leipodist_def]; linarith

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`) for an $A$-dense subset
$S' \subseteq S \subseteq \mathbb{R}$: $\underline{\tau}(S') = \underline{\tau}(S)$,
$\overline{\tau}(S') = \overline{\tau}(S)$, and $\tau(S') = \tau(S)$. -/
theorem remark_3_3_real_subspace_orders_eq {S' S : Set ℝ} (hsub : S' ⊆ S) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ x ∈ S, ∃ y ∈ S', dist x y ≤ A)
    (x'₀ : S') (x₀ : S) (h : Tendsto (ballConvexityGap x₀) atTop atTop) :
    lowerTryposityOrder x'₀ = lowerTryposityOrder x₀ ∧
      upperTryposityOrder x'₀ = upperTryposityOrder x₀ ∧
      ∀ τ : ℝ, HasTryposityOrderAt x'₀ τ ↔ HasTryposityOrderAt x₀ τ := by
  have hcomp := leipodist_subspace_comparison_of_dense hsub hA
  have hle₁ : ∀ᶠ R in atTop, ballConvexityGap x'₀ R ≤
      1 * ballConvexityGap x₀ (1 * R + dist (x'₀ : ℝ) (x₀ : ℝ)) + 2 * A := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [one_mul, one_mul, ballConvexityGap_def, convexityGap_def]
    let p : Metric.closedBall x'₀ R := ⟨x'₀, Metric.mem_closedBall_self hR⟩
    refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
    rcases ht with ⟨x, y, rfl⟩
    rw [leipodist_closedBall_eq_of_real_subspace x'₀ R x y]
    have hdense := hcomp.1 (x : S') (y : S')
    let xS : S := ⟨(x : S').1, hsub (x : S').2⟩
    let yS : S := ⟨(y : S').1, hsub (y : S').2⟩
    have hx_mem : xS ∈ Metric.closedBall x₀ (R + dist (x'₀ : ℝ) (x₀ : ℝ)) := by
      rw [Metric.mem_closedBall]
      have hxR : dist (x : S').1 (x'₀ : ℝ) ≤ R := Metric.mem_closedBall.mp x.2
      change dist (x : S').1 (x₀ : ℝ) ≤ R + dist (x'₀ : ℝ) (x₀ : ℝ)
      linarith [dist_triangle (x : S').1 (x'₀ : ℝ) (x₀ : ℝ)]
    have hy_mem : yS ∈ Metric.closedBall x₀ (R + dist (x'₀ : ℝ) (x₀ : ℝ)) := by
      rw [Metric.mem_closedBall]
      have hyR : dist (y : S').1 (x'₀ : ℝ) ≤ R := Metric.mem_closedBall.mp y.2
      change dist (y : S').1 (x₀ : ℝ) ≤ R + dist (x'₀ : ℝ) (x₀ : ℝ)
      linarith [dist_triangle (y : S').1 (x'₀ : ℝ) (x₀ : ℝ)]
    have hle_gap := leipodist_le_ballConvexityGap x₀ (R + dist (x'₀ : ℝ) (x₀ : ℝ))
      ⟨xS, hx_mem⟩ ⟨yS, hy_mem⟩
    rw [leipodist_closedBall_eq_of_real_subspace] at hle_gap; linarith
  have hle₂ : ∀ᶠ R in atTop, ballConvexityGap x₀ R ≤
      1 * ballConvexityGap x'₀ (1 * R + (dist (x₀ : ℝ) (x'₀ : ℝ) + A)) + 4 * A := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [one_mul, one_mul, ballConvexityGap_def, convexityGap_def]
    let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR⟩
    refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
    rcases ht with ⟨x, y, rfl⟩
    rw [leipodist_closedBall_eq_of_real_subspace x₀ R x y]
    obtain ⟨sx, hsx, hdx⟩ := hA (x : S).1 (x : S).2
    obtain ⟨sy, hsy, hdy⟩ := hA (y : S).1 (y : S).2
    let x' : S' := ⟨sx, hsx⟩
    let y' : S' := ⟨sy, hsy⟩
    have hx'_mem : x' ∈ Metric.closedBall x'₀ (R + (dist (x₀ : ℝ) (x'₀ : ℝ) + A)) := by
      rw [Metric.mem_closedBall]
      have hxR : dist (x : S).1 (x₀ : ℝ) ≤ R := Metric.mem_closedBall.mp x.2
      rw [dist_comm (x : S).1 sx] at hdx
      change dist sx (x'₀ : ℝ) ≤ R + (dist (x₀ : ℝ) (x'₀ : ℝ) + A)
      linarith [dist_triangle sx (x : S).1 (x'₀ : ℝ), dist_triangle (x : S).1 (x₀ : ℝ) (x'₀ : ℝ)]
    have hy'_mem : y' ∈ Metric.closedBall x'₀ (R + (dist (x₀ : ℝ) (x'₀ : ℝ) + A)) := by
      rw [Metric.mem_closedBall]
      have hyR : dist (y : S).1 (x₀ : ℝ) ≤ R := Metric.mem_closedBall.mp y.2
      rw [dist_comm (y : S).1 sy] at hdy
      change dist sy (x'₀ : ℝ) ≤ R + (dist (x₀ : ℝ) (x'₀ : ℝ) + A)
      linarith [dist_triangle sy (y : S).1 (x'₀ : ℝ), dist_triangle (y : S).1 (x₀ : ℝ) (x'₀ : ℝ)]
    have h4 := hcomp.2 (x : S) (y : S) x' y' hdx hdy
    have hgap := leipodist_le_ballConvexityGap x'₀ (R + (dist (x₀ : ℝ) (x'₀ : ℝ) + A))
      ⟨x', hx'_mem⟩ ⟨y', hy'_mem⟩
    rw [leipodist_closedBall_eq_of_real_subspace] at hgap; linarith
  refine ⟨lowerTryposityOrder_eq_of_ballConvexityGap_equiv h zero_lt_one zero_lt_one (by positivity)
      zero_lt_one zero_lt_one (by positivity) hle₁ hle₂,
    upperTryposityOrder_eq_of_ballConvexityGap_equiv h zero_lt_one zero_lt_one (by positivity)
      zero_lt_one zero_lt_one (by positivity) hle₁ hle₂,
    hasTryposityOrderAt_iff_of_ballConvexityGap_equiv h zero_lt_one zero_lt_one (by positivity)
      zero_lt_one zero_lt_one (by positivity) hle₁ hle₂⟩

/-! ### General Interval-Sandwich and Sequence-Space Convexity Gap Machinery -/

private theorem leipodist_le_two_mul_abs_sub_midpoint {B : Set ℝ} (x y z : B) :
    leipodist x y ≤ 2 * |(z : ℝ) - ((x : ℝ) + (y : ℝ)) / 2| := by
  have h1 := leipodist_le_of_point x y z
  have hdxz : dist x z ≤ dist x y / 2 + |(z : ℝ) - ((x : ℝ) + (y : ℝ)) / 2| := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have hEq : (x : ℝ) - (z : ℝ) =
        ((x : ℝ) - (y : ℝ)) / 2 - ((z : ℝ) - ((x : ℝ) + (y : ℝ)) / 2) := by ring
    rw [hEq]
    exact (abs_sub _ _).trans (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hdyz : dist y z ≤ dist x y / 2 + |(z : ℝ) - ((x : ℝ) + (y : ℝ)) / 2| := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have hEq : (y : ℝ) - (z : ℝ) =
        ((y : ℝ) - (x : ℝ)) / 2 - ((z : ℝ) - ((x : ℝ) + (y : ℝ)) / 2) := by ring
    rw [hEq]
    exact (abs_sub _ _).trans
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm (y : ℝ) (x : ℝ)])
  linarith [max_le hdxz hdyz]

/-- If $a \le b$ in a subspace $S \subseteq \mathbb{R}$ both lie in $\overline{B}_S(x_0, R)$ and
no point of $S$ lies strictly between $a$ and $b$, then
$b - a \le \gamma(\overline{B}_S(x_0, R))$. -/
theorem le_ballConvexityGap_of_empty_Ioo {S : Set ℝ} (x₀ : S) {R a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (haR : |a - (x₀ : ℝ)| ≤ R) (hbR : |b - (x₀ : ℝ)| ≤ R)
    (hempty : ∀ z ∈ S, ¬(a < z ∧ z < b)) :
    b - a ≤ ballConvexityGap x₀ R := by
  let x : S := ⟨a, ha⟩
  let y : S := ⟨b, hb⟩
  have hx : x ∈ Metric.closedBall x₀ R := Metric.mem_closedBall.mpr haR
  have hy : y ∈ Metric.closedBall x₀ R := Metric.mem_closedBall.mpr hbR
  have hxy : dist x y = b - a := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |a - b| = b - a
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  have hfor : ∀ z ∈ Metric.closedBall x₀ R, b - a ≤ max (dist x z) (dist y z) := by
    intro z _
    rcases le_or_gt z.1 a with hza | haz
    · refine le_trans ?_ (le_max_right _ _)
      rw [Subtype.dist_eq, Real.dist_eq]; change b - a ≤ |b - z.1|
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hbz : b ≤ z.1 := by by_contra! hzb; exact hempty z.1 z.2 ⟨haz, hzb⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [Subtype.dist_eq, Real.dist_eq]; change b - a ≤ |a - z.1|
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  linarith [le_ballConvexityGap_of_forall hx hy hfor]

/-- If $0 \in S \subseteq [0, \infty)$ and every $M \in (0, R)$ is bracketed by $a, b \in S$ with
$a \le M \le b$, $(a, b) \cap S = \emptyset$, and $b - a \le G$, then
$\gamma(\overline{B}_S(0, R)) \le G$. -/
theorem ballConvexityGap_le_of_empty_Ioo_cover {S : Set ℝ} (hS0 : (0 : ℝ) ∈ S)
    (hS_nonneg : ∀ x ∈ S, 0 ≤ x) {R G : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hcover : ∀ M : ℝ, 0 < M → M < R →
      ∃ a ∈ S, ∃ b ∈ S, a ≤ M ∧ M ≤ b ∧ (∀ z ∈ S, ¬(a < z ∧ z < b)) ∧ b - a ≤ G) :
    ballConvexityGap (⟨0, hS0⟩ : S) R ≤ G := by
  let x₀ : S := ⟨0, hS0⟩
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨x, y, rfl⟩
  have h_wlog : ∀ u v : Metric.closedBall x₀ R, (u : ℝ) ≤ (v : ℝ) → leipodist u v ≤ G := by
    intro u v huv
    rcases eq_or_lt_of_le huv with hEq | hlt
    · have huv_eq : u = v := Subtype.ext (Subtype.ext hEq)
      rw [huv_eq, leipodist_self]; exact hG
    · have hu0 : 0 ≤ (u : ℝ) := hS_nonneg u.1.1 u.1.2
      have hv0 : 0 ≤ (v : ℝ) := hS_nonneg v.1.1 v.1.2
      have hvR : (v : ℝ) ≤ R := by
        have h1 : |(v : ℝ) - 0| ≤ R := Metric.mem_closedBall.mp v.2
        rwa [sub_zero, abs_of_nonneg hv0] at h1
      let M : ℝ := ((u : ℝ) + (v : ℝ)) / 2
      have hM0 : 0 < M := by dsimp [M]; linarith
      have hMv : M < (v : ℝ) := by dsimp [M]; linarith
      obtain ⟨a, haS, b, hbS, haM, hMb, hempty, hbaG⟩ := hcover M hM0 (hMv.trans_le hvR)
      have ha0 : 0 ≤ a := hS_nonneg a haS
      have hbv : b ≤ (v : ℝ) := by
        by_contra! hvb; exact hempty v.1.1 v.1.2 ⟨haM.trans_lt hMv, hvb⟩
      rw [leipodist_closedBall_eq_of_real_subspace x₀ R u v]
      rcases le_total (M - a) (b - M) with hleft | hright
      · have h1 := leipodist_le_two_mul_abs_sub_midpoint (u : S) (v : S) ⟨a, haS⟩
        have h2 : 2 * |a - M| ≤ G := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr haM)]; linarith
        exact h1.trans h2
      · have h1 := leipodist_le_two_mul_abs_sub_midpoint (u : S) (v : S) ⟨b, hbS⟩
        have h2 : 2 * |b - M| ≤ G := by
          rw [abs_of_nonneg (sub_nonneg.mpr hMb)]; linarith
        exact h1.trans h2
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · exact h_wlog x y hxy
  · rw [leipodist_symm]; exact h_wlog y x hyx

private theorem exists_bracket_of_strictMono {a : ℕ → ℝ} (hmono : StrictMono a) :
    ∀ {j : ℕ} {M : ℝ}, a 0 ≤ M → M ≤ a j → j ≠ 0 → ∃ k < j, a k ≤ M ∧ M ≤ a (k + 1)
  | 0, _, _, _, hj => (hj rfl).elim
  | 1, _, h0, h1, _ => ⟨0, Nat.zero_lt_one, h0, h1⟩
  | m + 2, M, h0, hm2, _ => by
    rcases le_or_gt M (a (m + 1)) with hle | hgt
    · obtain ⟨k, hkm, hk1, hk2⟩ := exists_bracket_of_strictMono hmono h0 hle (Nat.succ_ne_zero m)
      exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
    · exact ⟨m + 1, Nat.lt_succ_self (m + 1), hgt.le, hm2⟩

private theorem exists_mem_Ico_of_strictMono {u : ℕ → ℝ} :
    ∀ {K j : ℕ} {R : ℝ}, u K ≤ R → R < u (K + j + 1) → ∃ n ≥ K, u n ≤ R ∧ R < u (n + 1)
  | K, 0, _, hK, hlt => ⟨K, le_rfl, hK, hlt⟩
  | K, m + 1, R, hK, hlt => by
    rcases lt_or_ge R (u (K + m + 1)) with h1 | h1
    · exact exists_mem_Ico_of_strictMono hK h1
    · exact ⟨K + m + 1, by omega, h1, by simpa [Nat.add_assoc] using hlt⟩

private theorem exists_mem_Ioc_of_strictMono {u : ℕ → ℝ} :
    ∀ {K j : ℕ} {R : ℝ}, u K < R → R ≤ u (K + j + 1) → ∃ n ≥ K, u n < R ∧ R ≤ u (n + 1)
  | K, 0, _, hK, hle => ⟨K, le_rfl, hK, hle⟩
  | K, m + 1, R, hK, hle => by
    rcases le_or_gt R (u (K + m + 1)) with h1 | h1
    · exact exists_mem_Ioc_of_strictMono hK h1
    · exact ⟨K + m + 1, by omega, h1, by simpa [Nat.add_assoc] using hle⟩

private theorem ballConvexityGap_bounds_of_strictMono_range
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (hmono : StrictMono a)
    {S : Set ℝ} (hS : S = range a) (hS0 : (0 : ℝ) ∈ S)
    {N : ℕ} {R : ℝ} (hRN : a N ≤ R) (hRN1 : R < a (N + 1)) :
    (∀ k < N, a (k + 1) - a k ≤ ballConvexityGap (⟨0, hS0⟩ : S) R) ∧
      (∀ G ≥ 0, (∀ k ≤ N, a (k + 1) - a k ≤ G) →
        ballConvexityGap (⟨0, hS0⟩ : S) R ≤ G) := by
  have ha_mem : ∀ k : ℕ, a k ∈ S := fun k ↦ hS ▸ mem_range_self k
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ ha0 ▸ hmono.monotone (Nat.zero_le k)
  have hS_nonneg : ∀ x ∈ S, 0 ≤ x := by
    intro x hx; rcases (hS ▸ hx : x ∈ range a) with ⟨k, rfl⟩; exact ha_nonneg k
  have hempty_pair : ∀ k : ℕ, ∀ z ∈ S, ¬(a k < z ∧ z < a (k + 1)) := by
    intro k z hz ⟨h1, h2⟩
    rcases (hS ▸ hz : z ∈ range a) with ⟨m, rfl⟩
    have hkm : k < m := hmono.lt_iff_lt.mp h1
    have hmk : m < k + 1 := hmono.lt_iff_lt.mp h2
    omega
  constructor
  · intro k hkN
    have hk1_le_R : a (k + 1) ≤ R := (hmono.monotone (Nat.succ_le_of_lt hkN)).trans hRN
    have hk_le_R : a k ≤ R := (hmono.monotone (Nat.le_succ k)).trans hk1_le_R
    refine le_ballConvexityGap_of_empty_Ioo (⟨0, hS0⟩ : S) (ha_mem k) (ha_mem (k + 1))
      (hmono.monotone (Nat.le_succ k)) ?_ ?_ (hempty_pair k)
    · change |a k - 0| ≤ R; rwa [sub_zero, abs_of_nonneg (ha_nonneg k)]
    · change |a (k + 1) - 0| ≤ R; rwa [sub_zero, abs_of_nonneg (ha_nonneg (k + 1))]
  · intro G hG hG_bound
    refine ballConvexityGap_le_of_empty_Ioo_cover hS0 hS_nonneg ((ha_nonneg N).trans hRN) hG
      fun M hM0 hMR ↦ ?_
    obtain ⟨k, hkN1, hk1, hk2⟩ := exists_bracket_of_strictMono hmono
      (j := N + 1) (ha0.symm ▸ hM0.le) (hMR.trans hRN1).le (Nat.succ_ne_zero N)
    exact ⟨a k, ha_mem k, a (k + 1), ha_mem (k + 1), hk1, hk2, hempty_pair k,
      hG_bound k (Nat.le_of_lt_succ hkN1)⟩

/-- General interval-sandwich theorem for `HasTryposityOrderAt`. -/
theorem hasTryposityOrderAt_of_interval_sandwich {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) {u g₁ g₂ : ℕ → ℝ} {τ : ℝ}
    (hu_tend : Tendsto u atTop atTop) (hg₁_tend : Tendsto g₁ atTop atTop)
    (hsand : ∀ᶠ n in atTop, ∀ R : ℝ, u n ≤ R → R < u (n + 1) →
      g₁ n ≤ ballConvexityGap x₀ R ∧ ballConvexityGap x₀ R ≤ g₂ n)
    (hlim₁ : Tendsto (fun n : ℕ ↦ Real.log (g₁ n) / Real.log (u (n + 1))) atTop (𝓝 τ))
    (hlim₂ : Tendsto (fun n : ℕ ↦ Real.log (g₂ n) / Real.log (u n)) atTop (𝓝 τ)) :
    Tendsto (ballConvexityGap x₀) atTop atTop ∧ HasTryposityOrderAt x₀ τ := by
  have hex_idx : ∀ {K : ℕ} {R : ℝ}, u K ≤ R → ∃ n ≥ K, u n ≤ R ∧ R < u (n + 1) := by
    intro K R hR
    obtain ⟨j, hj⟩ :=
      (((hu_tend.comp (tendsto_add_atTop_nat (K + 1))).eventually_gt_atTop R)).exists
    have hj' : R < u (K + j + 1) := by
      have hEq : j + (K + 1) = K + j + 1 := by omega
      rwa [Function.comp_apply, hEq] at hj
    exact exists_mem_Ico_of_strictMono hR hj'
  have hgap_tend : Tendsto (ballConvexityGap x₀) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hsand.and (hg₁_tend.eventually_ge_atTop M))
    refine ⟨u K, fun R hR ↦ ?_⟩
    obtain ⟨n, hKn, hn_le, hn_lt⟩ := hex_idx hR
    exact (hK n hKn).2.trans ((hK n hKn).1 R hn_le hn_lt).1
  refine ⟨hgap_tend, ?_⟩
  rw [hasTryposityOrderAt_iff, Metric.tendsto_atTop]; intro ε hε
  have hev := hsand.and ((hu_tend.eventually_gt_atTop 1).and
    ((hg₁_tend.eventually_ge_atTop 1).and
      ((hlim₁.eventually (Metric.ball_mem_nhds τ hε)).and
        (hlim₂.eventually (Metric.ball_mem_nhds τ hε)))))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨u K, fun R hR ↦ ?_⟩
  obtain ⟨n, hKn, hn_le, hn_lt⟩ := hex_idx hR
  obtain ⟨h_int, hu1, hg1, hball1, hball2⟩ := hK n hKn
  obtain ⟨hle_g1, hle_g2⟩ := h_int R hn_le hn_lt
  have hR1 : 1 < R := hu1.trans_le hn_le
  have hlow : Real.log (g₁ n) / Real.log (u (n + 1)) ≤ tryposityRatio x₀ R := by
    rw [tryposityRatio_def]
    exact div_le_div₀ (Real.log_nonneg (hg1.trans hle_g1))
      (Real.log_le_log (zero_lt_one.trans_le hg1) hle_g1)
      (Real.log_pos hR1) (Real.log_le_log (zero_lt_one.trans hR1) hn_lt.le)
  have hhigh : tryposityRatio x₀ R ≤ Real.log (g₂ n) / Real.log (u n) := by
    rw [tryposityRatio_def]
    exact div_le_div₀ (Real.log_nonneg ((hg1.trans hle_g1).trans hle_g2))
      (Real.log_le_log (zero_lt_one.trans_le (hg1.trans hle_g1)) hle_g2)
      (Real.log_pos hu1) (Real.log_le_log (zero_lt_one.trans hu1) hn_le)
  rw [Real.dist_eq, abs_lt] at hball1 hball2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- General interval-sandwich theorem for `IsSparseAtInfinity` and `HasSparsityOrder`. -/
theorem hasSparsityOrder_of_interval_sandwich {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) {u s₁ s₂ : ℕ → ℝ} {σ : ℝ}
    (hu_tend : Tendsto u atTop atTop) (hs₁_tend : Tendsto s₁ atTop atTop)
    (hsand : ∀ᶠ n in atTop, ∀ R : ℝ, u n < R → R ≤ u (n + 1) →
      (sparsityDistSet x₀ R).Nonempty ∧
        s₁ n ≤ sparsityFunc x₀ R ∧ sparsityFunc x₀ R ≤ s₂ n)
    (hlim₁ : Tendsto (fun n : ℕ ↦ Real.log (s₁ n) / Real.log (u (n + 1))) atTop (𝓝 σ))
    (hlim₂ : Tendsto (fun n : ℕ ↦ Real.log (s₂ n) / Real.log (u n)) atTop (𝓝 σ)) :
    IsSparseAtInfinity X ∧ HasSparsityOrder X σ := by
  have hex_idx : ∀ {K : ℕ} {R : ℝ}, u K < R → ∃ n ≥ K, u n < R ∧ R ≤ u (n + 1) := by
    intro K R hR
    obtain ⟨j, hj⟩ :=
      (((hu_tend.comp (tendsto_add_atTop_nat (K + 1))).eventually_gt_atTop R)).exists
    have hj' : R ≤ u (K + j + 1) := by
      have hEq : j + (K + 1) = K + j + 1 := by omega
      rw [Function.comp_apply, hEq] at hj; exact hj.le
    exact exists_mem_Ioc_of_strictMono hR hj'
  have hsp : IsSparseAtInfinityAt x₀ := by
    rw [isSparseAtInfinityAt_iff]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hsand
    refine ⟨fun R ↦ ?_, ?_⟩
    · rcases le_or_gt R (u K₀) with hle | hgt
      · obtain ⟨n, hKn, hn_lt, hn_le⟩ := hex_idx (lt_add_one (u K₀))
        exact ((hK₀ n hKn (u K₀ + 1) hn_lt hn_le).1).mono (sparsityDistSet_anti (by linarith))
      · obtain ⟨n, hKn, hn_lt, hn_le⟩ := hex_idx hgt
        exact (hK₀ n hKn R hn_lt hn_le).1
    · rw [tendsto_atTop_atTop]; intro M
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hsand.and (hs₁_tend.eventually_ge_atTop M))
      refine ⟨u K + 1, fun R hR ↦ ?_⟩
      obtain ⟨n, hKn, hn_lt, hn_le⟩ := hex_idx (by linarith : u K < R)
      exact (hK n hKn).2.trans ((hK n hKn).1 R hn_lt hn_le).2.1
  have hX : IsSparseAtInfinity X := isSparseAtInfinity_iff.mpr ⟨x₀, hsp⟩
  refine ⟨hX, (hasSparsityOrder_iff_exists σ).mpr ⟨hX, x₀, ?_⟩⟩
  rw [hasSparsityOrderAt_iff, Metric.tendsto_atTop]; intro ε hε
  have hev := hsand.and ((hu_tend.eventually_gt_atTop 1).and
    ((hs₁_tend.eventually_ge_atTop 1).and
      ((hlim₁.eventually (Metric.ball_mem_nhds σ hε)).and
        (hlim₂.eventually (Metric.ball_mem_nhds σ hε)))))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨u K + 1, fun R hR ↦ ?_⟩
  obtain ⟨n, hKn, hn_lt, hn_le⟩ := hex_idx (by linarith : u K < R)
  obtain ⟨h_int, hu1, hs1, hball1, hball2⟩ := hK n hKn
  obtain ⟨_, hle_s1, hle_s2⟩ := h_int R hn_lt hn_le
  have hR1 : 1 < R := hu1.trans hn_lt
  have hlow : Real.log (s₁ n) / Real.log (u (n + 1)) ≤ sparsityRatio x₀ R := by
    rw [sparsityRatio_def]
    exact div_le_div₀ (Real.log_nonneg (hs1.trans hle_s1))
      (Real.log_le_log (zero_lt_one.trans_le hs1) hle_s1)
      (Real.log_pos hR1) (Real.log_le_log (zero_lt_one.trans hR1) hn_le)
  have hhigh : sparsityRatio x₀ R ≤ Real.log (s₂ n) / Real.log (u n) := by
    rw [sparsityRatio_def]
    exact div_le_div₀ (Real.log_nonneg ((hs1.trans hle_s1).trans hle_s2))
      (Real.log_le_log (zero_lt_one.trans_le (hs1.trans hle_s1)) hle_s2)
      (Real.log_pos hu1) (Real.log_le_log (zero_lt_one.trans hu1) hn_lt.le)
  rw [Real.dist_eq, abs_lt] at hball1 hball2 ⊢
  exact ⟨by linarith, by linarith⟩

/-! ### Example 3.1 (`\label{trypq}`, `sparse.tex:555–585`) and Example 3.2 -/

private theorem rpow_add_one_sub_bounds {q a : ℝ} (hq : 1 < q) (ha : 1 ≤ a) :
    q * a ^ (q - 1) ≤ (a + 1) ^ q - a ^ q ∧ (a + 1) ^ q - a ^ q ≤ q * (a + 1) ^ (q - 1) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsub0 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q) (Icc a (a + 1)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le
  have hderiv : ∀ x ∈ Ioo a (a + 1), HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha0.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t : ℝ ↦ q * t ^ (q - 1)) (lt_add_one a) hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope; rw [← hslope]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0.le hc.1.le hsub0) hq0.le,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha0.trans hc.1).le hc.2.le hsub0) hq0.le⟩

private theorem tendsto_log_const_mul_nat_add_rpow_div {c a d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (k₁ k₂ : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (c * ((n : ℝ) + (k₁ : ℝ)) ^ a) / Real.log (((n : ℝ) + (k₂ : ℝ)) ^ d))
      atTop (𝓝 (a / d)) := by
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_shift : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + (k : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    intro k
    have h_up : Tendsto
        (fun n : ℕ ↦ 1 + Real.log ((k : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hlog_n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [one_le_div (Real.log_pos hn1)]
      exact Real.log_le_log (zero_lt_one.trans hn1) (by linarith)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hle : (n : ℝ) + (k : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) := by nlinarith [hn1.le]
      have hlog_le :
          Real.log ((n : ℝ) + (k : ℝ)) ≤ Real.log ((k : ℝ) + 1) + Real.log (n : ℝ) :=
        (Real.log_le_log (by linarith) hle).trans_eq (Real.log_mul (by linarith) hn0.ne')
      calc Real.log ((n : ℝ) + (k : ℝ)) / Real.log (n : ℝ)
          ≤ (Real.log ((k : ℝ) + 1) + Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ = 1 + Real.log ((k : ℝ) + 1) / Real.log (n : ℝ) := by
          rw [add_div, div_self hlog_pos.ne', add_comm]
  have h_num : Tendsto
      (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) +
        a * (Real.log ((n : ℝ) + (k₁ : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds.div_atTop hlog_n).add ((h_shift k₁).const_mul a)
  have h_den : Tendsto
      (fun n : ℕ ↦ d * (Real.log ((n : ℝ) + (k₂ : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 d) := by
    simpa using (h_shift k₂).const_mul d
  refine (h_num.div h_den hd.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  have hk10 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
  have hk20 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  have h1_pos : (0 : ℝ) < (n : ℝ) + (k₁ : ℝ) := by linarith
  have h2_pos : (0 : ℝ) < (n : ℝ) + (k₂ : ℝ) := by linarith
  have hnum_eq :
      Real.log c / Real.log (n : ℝ) +
        a * (Real.log ((n : ℝ) + (k₁ : ℝ)) / Real.log (n : ℝ)) =
      Real.log (c * ((n : ℝ) + (k₁ : ℝ)) ^ a) / Real.log (n : ℝ) := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos h1_pos a).ne',
      Real.log_rpow h1_pos, add_div, mul_div_assoc]
  have hden_eq :
      d * (Real.log ((n : ℝ) + (k₂ : ℝ)) / Real.log (n : ℝ)) =
      Real.log (((n : ℝ) + (k₂ : ℝ)) ^ d) / Real.log (n : ℝ) := by
    rw [Real.log_rpow h2_pos, mul_div_assoc]
  change (Real.log c / Real.log (n : ℝ) +
      a * (Real.log ((n : ℝ) + (k₁ : ℝ)) / Real.log (n : ℝ))) /
    (d * (Real.log ((n : ℝ) + (k₂ : ℝ)) / Real.log (n : ℝ))) = _
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hlogn]

/-- Log-ratio limit $\log(c \cdot 2^{a n + b_1}) / \log(2^{d n + b_2}) \to a / d$. -/
theorem tendsto_log_const_mul_pow_two_div {c : ℝ} (hc : 0 < c)
    (a b₁ d b₂ : ℕ) (hd : 0 < d) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (c * (2 : ℝ) ^ (a * n + b₁)) / Real.log ((2 : ℝ) ^ (d * n + b₂)))
      atTop (𝓝 ((a : ℝ) / (d : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_num : Tendsto
      (fun n : ℕ ↦ (Real.log c / Real.log 2 + (b₁ : ℝ)) / (n : ℝ) + (a : ℝ))
      atTop (𝓝 (a : ℝ)) := by
    simpa using
      ((tendsto_const_nhds (x := Real.log c / Real.log 2 + (b₁ : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := (a : ℝ)))
  have h_den : Tendsto
      (fun n : ℕ ↦ (b₂ : ℝ) / (n : ℝ) + (d : ℝ))
      atTop (𝓝 (d : ℝ)) := by
    simpa using
      ((tendsto_const_nhds (x := (b₂ : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := (d : ℝ)))
  refine (h_num.div h_den hd0.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (2 : ℝ) ^ (a * n + b₁) ≠ 0 := by positivity
  change ((Real.log c / Real.log 2 + (b₁ : ℝ)) / (n : ℝ) + (a : ℝ)) /
      ((b₂ : ℝ) / (n : ℝ) + (d : ℝ)) = _
  rw [Real.log_mul hc.ne' hpow_ne, Real.log_pow, Real.log_pow]
  push_cast
  have h2 : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp [h2, hn0]
  ring

/-- **Example 3.1** (`\label{trypq}`, `sparse.tex:555–585`): for every $q > 1$ and every basepoint
$x_0 \in X_q = \{0\} \cup \{n^q : n \ge 1\}$, the tryposity order at infinity of $X_q$ is
$\tau(X_q) = 1 - 1 / q$. -/
theorem example_3_1_hasTryposityOrderAt_powerSpace {q : ℝ} (hq : 1 < q) (x₀ : powerSpace q) :
    HasTryposityOrderAt x₀ (1 - 1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ q
  have ha0 : a 0 = 0 := by dsimp [a]; rw [Nat.cast_zero, Real.zero_rpow hq0.ne']
  have hmono : StrictMono a := fun i j hij ↦ by
    dsimp [a]; exact Real.rpow_lt_rpow (Nat.cast_nonneg i) (by exact_mod_cast hij) hq0
  have hS : powerSpace q = range a := by
    ext x; simp only [mem_powerSpace_iff, mem_range, a]
    constructor
    · rintro (rfl | ⟨n, _, rfl⟩)
      · exact ⟨0, ha0⟩
      · exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      rcases eq_or_ne n 0 with rfl | hn
      · exact Or.inl ha0
      · exact Or.inr ⟨n, Nat.one_le_iff_ne_zero.mpr hn, rfl⟩
  have hgap_mono : Monotone fun k : ℕ ↦ a (k + 1) - a k := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · dsimp [a]; push_cast; rw [Real.zero_rpow hq0.ne', Real.one_rpow]
      have h1 := (rpow_add_one_sub_bounds hq (le_rfl : (1 : ℝ) ≤ 1)).1
      rw [Real.one_rpow, mul_one] at h1; norm_num at h1 ⊢; linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      dsimp [a]; push_cast
      exact (rpow_add_one_sub_bounds hq hk1).2.trans (rpow_add_one_sub_bounds hq (by linarith)).1
  have h0_mem : (0 : ℝ) ∈ powerSpace q := mem_powerSpace_iff.mpr (Or.inl rfl)
  let z₀ : powerSpace q := ⟨0, h0_mem⟩
  have hmain : Tendsto (ballConvexityGap z₀) atTop atTop ∧
      HasTryposityOrderAt z₀ (1 - 1 / q) := by
    refine hasTryposityOrderAt_of_interval_sandwich z₀
      (u := fun n : ℕ ↦ ((n : ℝ) + 1) ^ q)
      (g₁ := fun n : ℕ ↦ q * (n : ℝ) ^ (q - 1))
      (g₂ := fun n : ℕ ↦ q * ((n : ℝ) + (2 : ℕ)) ^ (q - 1))
      (hu_tend := (tendsto_rpow_atTop hq0).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (hg₁_tend := Filter.Tendsto.const_mul_atTop hq0
        ((tendsto_rpow_atTop (sub_pos.mpr hq)).comp tendsto_natCast_atTop_atTop))
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn R hRn hRn1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have ha_n1 : a (n + 1) ≤ R := by dsimp [a]; push_cast; exact hRn
      have ha_n2 : R < a (n + 2) := by
        dsimp [a]; push_cast
        have hEq : (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rwa [hEq]
      have hb := ballConvexityGap_bounds_of_strictMono_range ha0 hmono hS h0_mem ha_n1 ha_n2
      have hlow_gap : a (n + 1) - a n ≤ ballConvexityGap z₀ R := hb.1 n (Nat.lt_succ_self n)
      have hhigh_gap : ballConvexityGap z₀ R ≤ a (n + 2) - a (n + 1) :=
        hb.2 (a (n + 2) - a (n + 1)) (sub_nonneg.mpr (hmono (Nat.lt_succ_self _)).le)
          fun _ hkn ↦ hgap_mono hkn
      have hrpow1 := rpow_add_one_sub_bounds hq hn1
      have hrpow2 := rpow_add_one_sub_bounds hq (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
      dsimp [a] at hlow_gap hhigh_gap
      push_cast at hlow_gap hhigh_gap ⊢
      have hEq1 : (n : ℝ) + 2 = (n : ℝ) + 1 + 1 := by ring
      rw [hEq1] at hhigh_gap ⊢
      exact ⟨hrpow1.1.trans hlow_gap, hhigh_gap.trans hrpow2.2⟩
    · have hEq : (q - 1) / q = 1 - 1 / q := by rw [sub_div, div_self hq0.ne']
      rw [← hEq]
      refine (tendsto_log_const_mul_nat_add_rpow_div hq0 hq0 0 2 (a := q - 1)).congr fun n ↦ ?_
      have h1 : (n : ℝ) + (0 : ℕ) = (n : ℝ) := by simp
      have h2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + (2 : ℕ) := by push_cast; ring
      rw [h1, h2]
    · have hEq : (q - 1) / q = 1 - 1 / q := by rw [sub_div, div_self hq0.ne']
      rw [← hEq]; simpa using tendsto_log_const_mul_nat_add_rpow_div hq0 hq0 2 1 (a := q - 1)
  exact (hasTryposityOrderAt_iff_of_real_subspace z₀ x₀ hmain.1 (1 - 1 / q)).mp hmain.2

/-- **Example 3.2** (`\label{trypexp}`, `sparse.tex:587–599`): for every basepoint
$x_0 \in \{0\} \cup \{2^n : n \ge 1\}$, the tryposity order at infinity is $\tau(X) = 1$. -/
theorem example_3_2_hasTryposityOrderAt_trypExpTwoSpace (x₀ : trypExpTwoSpace) :
    HasTryposityOrderAt x₀ 1 := by
  let a : ℕ → ℝ
    | 0 => 0
    | n + 1 => (2 : ℝ) ^ (n + 1)
  have ha0 : a 0 = 0 := rfl
  have hmono : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    cases k with
    | zero => dsimp [a]; norm_num
    | succ m => dsimp [a]; exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self (m + 1))
  have hS : trypExpTwoSpace = range a := by
    ext x; simp only [mem_trypExpTwoSpace_iff, mem_range]
    constructor
    · rintro (rfl | ⟨n, hn1, rfl⟩)
      · exact ⟨0, rfl⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact ⟨m + 1, rfl⟩
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr ⟨m + 1, by omega, rfl⟩
  have h0_mem : (0 : ℝ) ∈ trypExpTwoSpace := mem_trypExpTwoSpace_iff.mpr (Or.inl rfl)
  let z₀ : trypExpTwoSpace := ⟨0, h0_mem⟩
  have hmain : Tendsto (ballConvexityGap z₀) atTop atTop ∧ HasTryposityOrderAt z₀ 1 := by
    refine hasTryposityOrderAt_of_interval_sandwich z₀
      (u := fun n : ℕ ↦ (2 : ℝ) ^ (n + 1))
      (g₁ := fun n : ℕ ↦ (2 : ℝ) ^ n)
      (g₂ := fun n : ℕ ↦ (2 : ℝ) ^ (n + 1))
      (hu_tend := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
      (hg₁_tend := tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn R hRn hRn1
      have hb := ballConvexityGap_bounds_of_strictMono_range ha0 hmono hS h0_mem
        (N := n + 1) hRn hRn1
      have hlow : (2 : ℝ) ^ n ≤ ballConvexityGap z₀ R := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have h1 : (2 : ℝ) ^ (m + 2) - (2 : ℝ) ^ (m + 1) ≤ ballConvexityGap z₀ R :=
          hb.1 (m + 1) (Nat.lt_succ_self (m + 1))
        have h2 : (2 : ℝ) ^ (m + 2) - (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by ring
        rwa [h2] at h1
      have hhigh : ballConvexityGap z₀ R ≤ (2 : ℝ) ^ (n + 1) := by
        refine hb.2 ((2 : ℝ) ^ (n + 1)) (by positivity) fun k hk ↦ ?_
        cases k with
        | zero =>
          dsimp [a]
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        | succ m =>
          dsimp [a]
          have hsub : (2 : ℝ) ^ (m + 2) - (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by ring
          rw [hsub]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact ⟨hlow, hhigh⟩
    · have h1 := tendsto_log_const_mul_pow_two_div zero_lt_one 1 0 1 2 zero_lt_one
      have hEq : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hEq] at h1
      refine h1.congr fun n ↦ ?_
      have h2 : 1 * n + 0 = n := by omega
      have h3 : 1 * n + 2 = n + 1 + 1 := by omega
      rw [one_mul, h2, h3]
    · have h1 := tendsto_log_const_mul_pow_two_div zero_lt_one 1 1 1 1 zero_lt_one
      have hEq : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hEq] at h1
      refine h1.congr fun n ↦ ?_
      have h2 : 1 * n + 1 = n + 1 := by omega
      rw [one_mul, h2]
  exact (hasTryposityOrderAt_iff_of_real_subspace z₀ x₀ hmain.1 1).mp hmain.2

/-! ### Example 3.7 (`sparse.tex:667–670`): Perturbed Cubic Space $X = X_3 \cup \{n^3 + n\}$ -/

/-- The perturbed cubic space
$X = X_3 \cup \{n^3 + n : n = 1, 2, 3, \dots\} \subset \mathbb{R}$ from Example 3.7
(`sparse.tex:667–670`). -/
def cubicPerturbedSpace : Set ℝ :=
  powerSpace 3 ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) ^ 3 + (n : ℝ)}

theorem cubicPerturbedSpace_def :
    cubicPerturbedSpace =
      powerSpace 3 ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) ^ 3 + (n : ℝ)} := by
  rfl

@[simp]
theorem mem_cubicPerturbedSpace_iff {x : ℝ} :
    x ∈ cubicPerturbedSpace ↔
      x ∈ powerSpace 3 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) ^ 3 + (n : ℝ) := by
  rfl

private theorem mem_cubicPerturbedSpace_iff' {x : ℝ} :
    x ∈ cubicPerturbedSpace ↔
      x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ (x = (n : ℝ) ^ 3 ∨ x = (n : ℝ) ^ 3 + (n : ℝ)) := by
  rw [mem_cubicPerturbedSpace_iff, mem_powerSpace_iff]
  constructor
  · rintro ((rfl | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, hn, Or.inl (Real.rpow_natCast (n : ℝ) 3)⟩
    · exact Or.inr ⟨n, hn, Or.inr rfl⟩
  · rintro (rfl | ⟨n, hn, rfl | rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨n, hn, (Real.rpow_natCast (n : ℝ) 3).symm⟩)
    · exact Or.inr ⟨n, hn, rfl⟩

private theorem cubicPerturbedSpace_sparsityFunc_sandwich {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR_low : (n : ℝ) ^ 3 < R) (hR_high : R ≤ ((n : ℝ) + 1) ^ 3) :
    (sparsityDistSet
        (⟨0, mem_cubicPerturbedSpace_iff'.mpr (Or.inl rfl)⟩ : cubicPerturbedSpace) R).Nonempty ∧
      (n : ℝ) ≤ sparsityFunc
        (⟨0, mem_cubicPerturbedSpace_iff'.mpr (Or.inl rfl)⟩ : cubicPerturbedSpace) R ∧
      sparsityFunc
        (⟨0, mem_cubicPerturbedSpace_iff'.mpr (Or.inl rfl)⟩ : cubicPerturbedSpace) R ≤
        (n : ℝ) + 1 := by
  have h0_mem : (0 : ℝ) ∈ cubicPerturbedSpace := mem_cubicPerturbedSpace_iff'.mpr (Or.inl rfl)
  let z₀ : cubicPerturbedSpace := ⟨0, h0_mem⟩
  let p_val : ℝ := ((n + 1 : ℕ) : ℝ) ^ 3
  let q_val : ℝ := ((n + 1 : ℕ) : ℝ) ^ 3 + ((n + 1 : ℕ) : ℝ)
  let p : cubicPerturbedSpace :=
    ⟨p_val, mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨n + 1, by omega, Or.inl rfl⟩)⟩
  let q : cubicPerturbedSpace :=
    ⟨q_val, mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨n + 1, by omega, Or.inr rfl⟩)⟩
  have hp_ball : p ∉ Metric.ball z₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]; change R ≤ |p_val - 0|
    rw [sub_zero, abs_of_nonneg (by positivity)]; dsimp [p_val]; push_cast; exact hR_high
  have hq_ball : q ∉ Metric.ball z₀ R := by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]; change R ≤ |q_val - 0|
    rw [sub_zero, abs_of_nonneg (by positivity)]
    dsimp [q_val]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hpq_ne : p ≠ q := fun h ↦ by
    have h' : p_val = q_val := congrArg Subtype.val h
    dsimp [p_val, q_val] at h'
    linarith [(by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  have hpq_dist : dist p q = (n : ℝ) + 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |p_val - q_val| = (n : ℝ) + 1
    have hEq : p_val - q_val = -((n : ℝ) + 1) := by dsimp [p_val, q_val]; push_cast; ring
    rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
  have hmem_dist : (n : ℝ) + 1 ∈ sparsityDistSet z₀ R :=
    mem_sparsityDistSet_iff.mpr ⟨p, q, hp_ball, hq_ball, hpq_ne, hpq_dist.symm⟩
  have hne : (sparsityDistSet z₀ R).Nonempty := ⟨(n : ℝ) + 1, hmem_dist⟩
  have hup : sparsityFunc z₀ R ≤ (n : ℝ) + 1 := by
    rw [sparsityFunc_def]
    exact csInf_le (bddBelow_sparsityDistSet z₀ R) hmem_dist
  refine ⟨hne, ?_, hup⟩
  rw [sparsityFunc_def]
  refine le_csInf hne fun d hd ↦ ?_
  rcases mem_sparsityDistSet_iff.mp hd with ⟨x, y, hx, hy, hxy, rfl⟩
  have h_idx : ∀ w : cubicPerturbedSpace, w ∉ Metric.ball z₀ R →
      ∃ m ≥ n, (w : ℝ) = (m : ℝ) ^ 3 ∨ (w : ℝ) = (m : ℝ) ^ 3 + (m : ℝ) := by
    intro w hw
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq] at hw
    change R ≤ |(w : ℝ) - 0| at hw; rw [sub_zero] at hw
    rcases mem_cubicPerturbedSpace_iff'.mp w.2 with hw0 | ⟨m, _, hwm⟩
    · rw [hw0, abs_zero] at hw; linarith [(by positivity : (0 : ℝ) < (n : ℝ) ^ 3)]
    · refine ⟨m, ?_, hwm⟩
      by_contra! hmn
      have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmn
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hlt_n3 : (m : ℝ) ^ 3 + (m : ℝ) < (n : ℝ) ^ 3 :=
        (by nlinarith [sq_nonneg (m : ℝ)] : (m : ℝ) ^ 3 + (m : ℝ) < ((m : ℝ) + 1) ^ 3).trans_le
          (pow_le_pow_left₀ (by positivity) hm_le 3)
      rcases hwm with hwm1 | hwm2
      · rw [hwm1, abs_of_nonneg (by positivity)] at hw; linarith
      · rw [hwm2, abs_of_nonneg (by positivity)] at hw; linarith
  have h_pair : ∀ u v : ℝ,
      (∃ m ≥ n, u = (m : ℝ) ^ 3 ∨ u = (m : ℝ) ^ 3 + (m : ℝ)) →
      (∃ k ≥ n, v = (k : ℝ) ^ 3 ∨ v = (k : ℝ) ^ 3 + (k : ℝ)) →
      u < v → (n : ℝ) ≤ v - u := by
    rintro u v ⟨m, hmn, hum⟩ ⟨k, _, hvk⟩ huv
    have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast hn) hn_le_m
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmk
      have hu_le : u ≤ (m : ℝ) ^ 3 + (m : ℝ) := by rcases hum with rfl | rfl <;> linarith
      have hv_ge : ((m : ℝ) + 1) ^ 3 ≤ v := by
        have h1 : ((m : ℝ) + 1) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmk1 3
        rcases hvk with rfl | rfl <;> linarith [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
      nlinarith [sq_nonneg (m : ℝ)]
    · rcases hum with rfl | rfl <;> rcases hvk with rfl | rfl <;> linarith
    · have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkm
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hv_lt : v < (m : ℝ) ^ 3 := by
        have h1 : (k : ℝ) ^ 3 + (k : ℝ) < ((k : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
        have h2 : ((k : ℝ) + 1) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hkm1 3
        rcases hvk with rfl | rfl <;> linarith
      rcases hum with rfl | rfl <;> linarith
  have hxy_val : (x : ℝ) ≠ (y : ℝ) := fun h ↦ hxy (Subtype.ext h)
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases hxy_val.lt_or_gt with hlt | hgt
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h_pair (x : ℝ) (y : ℝ) (h_idx x hx) (h_idx y hy) hlt
  · rw [abs_of_nonneg (by linarith)]
    exact h_pair (y : ℝ) (x : ℝ) (h_idx y hy) (h_idx x hx) hgt

private theorem cubicPerturbedSpace_sparse_and_order :
    IsSparseAtInfinity cubicPerturbedSpace ∧
      HasSparsityOrder cubicPerturbedSpace (1 / 3) := by
  have h0_mem : (0 : ℝ) ∈ cubicPerturbedSpace := mem_cubicPerturbedSpace_iff'.mpr (Or.inl rfl)
  let z₀ : cubicPerturbedSpace := ⟨0, h0_mem⟩
  refine hasSparsityOrder_of_interval_sandwich z₀
    (u := fun n : ℕ ↦ (n : ℝ) ^ 3)
    (s₁ := fun n : ℕ ↦ (n : ℝ))
    (s₂ := fun n : ℕ ↦ (n : ℝ) + 1)
    (hu_tend := (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    (hs₁_tend := tendsto_natCast_atTop_atTop)
    ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn R hRn hRn1
    have hRn1' : R ≤ ((n : ℝ) + 1) ^ 3 := by simpa using hRn1
    exact cubicPerturbedSpace_sparsityFunc_sandwich hn hRn hRn1'
  · refine (tendsto_log_const_mul_nat_add_rpow_div (c := 1) (a := 1) (d := 3)
      zero_lt_one (by norm_num) 0 1).congr fun n ↦ ?_
    have h1 : 1 * ((n : ℝ) + (0 : ℕ)) ^ (1 : ℝ) = (n : ℝ) := by simp
    have h2 : ((n : ℝ) + (1 : ℕ)) ^ (3 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; rfl
    rw [h1, h2]
  · refine (tendsto_log_const_mul_nat_add_rpow_div (c := 1) (a := 1) (d := 3)
      zero_lt_one (by norm_num) 1 0).congr fun n ↦ ?_
    have h1 : 1 * ((n : ℝ) + (1 : ℕ)) ^ (1 : ℝ) = (n : ℝ) + 1 := by simp
    have h2 : ((n : ℝ) + (0 : ℕ)) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp
    rw [h1, h2]

/-- **Example 3.7** (`sparse.tex:667–670`): the perturbed cubic space
$X = X_3 \cup \{n^3 + n : n \ge 1\}$ is sparse at infinity. -/
theorem isSparseAtInfinity_cubicPerturbedSpace :
    IsSparseAtInfinity cubicPerturbedSpace :=
  cubicPerturbedSpace_sparse_and_order.1

/-- **Example 3.7** (`sparse.tex:667–670`): the perturbed cubic space
$X = X_3 \cup \{n^3 + n : n \ge 1\}$ has sparsity order at infinity $\sigma(X) = 1 / 3$. -/
theorem example_3_7_hasSparsityOrder_cubicPerturbedSpace :
    HasSparsityOrder cubicPerturbedSpace (1 / 3) :=
  cubicPerturbedSpace_sparse_and_order.2

/-- **Example 3.7** (`sparse.tex:667–670`): for every basepoint $x_0 \in X = X_3 \cup \{n^3 + n\}$,
the tryposity order at infinity is $\tau(X) = 2 / 3$. -/
theorem example_3_7_hasTryposityOrderAt_cubicPerturbedSpace (x₀ : cubicPerturbedSpace) :
    HasTryposityOrderAt x₀ (2 / 3) := by
  have h0_mem : (0 : ℝ) ∈ cubicPerturbedSpace := mem_cubicPerturbedSpace_iff'.mpr (Or.inl rfl)
  let z₀ : cubicPerturbedSpace := ⟨0, h0_mem⟩
  have hS_nonneg : ∀ x ∈ cubicPerturbedSpace, 0 ≤ x := by
    intro x hx
    rcases mem_cubicPerturbedSpace_iff'.mp hx with rfl | ⟨m, _, rfl | rfl⟩ <;> positivity
  have hempty_01 : ∀ z ∈ cubicPerturbedSpace, ¬((0 : ℝ) < z ∧ z < 1) := by
    intro z hz ⟨h1, h2⟩
    rcases mem_cubicPerturbedSpace_iff'.mp hz with rfl | ⟨m, hm1, rfl | rfl⟩
    · linarith
    · have hm' : (1 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
        pow_le_pow_left₀ zero_le_one (by exact_mod_cast hm1) 3
      linarith
    · have hm' : (1 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
        pow_le_pow_left₀ zero_le_one (by exact_mod_cast hm1) 3
      linarith [(by positivity : (0 : ℝ) ≤ (m : ℝ))]
  have hempty_short : ∀ m : ℕ, 1 ≤ m →
      ∀ z ∈ cubicPerturbedSpace, ¬((m : ℝ) ^ 3 < z ∧ z < (m : ℝ) ^ 3 + (m : ℝ)) := by
    intro m _ z hz ⟨h1, h2⟩
    rcases mem_cubicPerturbedSpace_iff'.mp hz with rfl | ⟨k, _, hzk⟩
    · linarith [(by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)]
    · rcases lt_trichotomy k m with hkm | rfl | hmk
      · have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkm
        have hlt : (k : ℝ) ^ 3 + (k : ℝ) < (m : ℝ) ^ 3 :=
          (by nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k] :
            (k : ℝ) ^ 3 + (k : ℝ) < ((k : ℝ) + 1) ^ 3).trans_le
            (pow_le_pow_left₀ (by positivity) hkm1 3)
        rcases hzk with rfl | rfl <;> linarith [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
      · rcases hzk with rfl | rfl <;> linarith
      · have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmk
        have hgt : (m : ℝ) ^ 3 + (m : ℝ) < (k : ℝ) ^ 3 :=
          (by nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m] :
            (m : ℝ) ^ 3 + (m : ℝ) < ((m : ℝ) + 1) ^ 3).trans_le
            (pow_le_pow_left₀ (by positivity) hmk1 3)
        rcases hzk with rfl | rfl <;> linarith [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
  have hempty_long : ∀ m : ℕ, 1 ≤ m →
      ∀ z ∈ cubicPerturbedSpace, ¬((m : ℝ) ^ 3 + (m : ℝ) < z ∧ z < ((m : ℝ) + 1) ^ 3) := by
    intro m _ z hz ⟨h1, h2⟩
    rcases mem_cubicPerturbedSpace_iff'.mp hz with rfl | ⟨k, _, hzk⟩
    · linarith [(by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3 + (m : ℝ))]
    · rcases le_or_gt k m with hkm | hmk
      · have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        have hle : (k : ℝ) ^ 3 + (k : ℝ) ≤ (m : ℝ) ^ 3 + (m : ℝ) :=
          add_le_add (pow_le_pow_left₀ (by positivity) hkm' 3) hkm'
        rcases hzk with rfl | rfl <;> linarith [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
      · have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmk
        have hge : ((m : ℝ) + 1) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmk1 3
        rcases hzk with rfl | rfl <;> linarith [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
  have hmain : Tendsto (ballConvexityGap z₀) atTop atTop ∧ HasTryposityOrderAt z₀ (2 / 3) := by
    refine hasTryposityOrderAt_of_interval_sandwich z₀
      (u := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3)
      (g₁ := fun n : ℕ ↦ 3 * (n : ℝ) ^ 2)
      (g₂ := fun n : ℕ ↦ 6 * ((n : ℝ) + 1) ^ 2)
      (hu_tend := (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (hg₁_tend := Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn R hRn hRn1
      have ha_mem : (n : ℝ) ^ 3 + (n : ℝ) ∈ cubicPerturbedSpace :=
        mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨n, hn, Or.inr rfl⟩)
      have hb_mem : ((n : ℝ) + 1) ^ 3 ∈ cubicPerturbedSpace := by
        refine mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨n + 1, by omega, Or.inl ?_⟩)
        push_cast; rfl
      have hab : (n : ℝ) ^ 3 + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      have haR : |((n : ℝ) ^ 3 + (n : ℝ)) - (z₀ : ℝ)| ≤ R := by
        change |((n : ℝ) ^ 3 + (n : ℝ)) - 0| ≤ R
        rw [sub_zero, abs_of_nonneg (by positivity)]; exact hab.trans hRn
      have hbR : |((n : ℝ) + 1) ^ 3 - (z₀ : ℝ)| ≤ R := by
        change |((n : ℝ) + 1) ^ 3 - 0| ≤ R
        rw [sub_zero, abs_of_nonneg (by positivity)]; exact hRn
      have hlow_gap := le_ballConvexityGap_of_empty_Ioo z₀ ha_mem hb_mem hab haR hbR
        (hempty_long n hn)
      have hlow : 3 * (n : ℝ) ^ 2 ≤ ballConvexityGap z₀ R := by
        nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3).trans hRn
      have hhigh : ballConvexityGap z₀ R ≤ 6 * ((n : ℝ) + 1) ^ 2 := by
        refine ballConvexityGap_le_of_empty_Ioo_cover h0_mem hS_nonneg hR0 (by positivity)
          fun M hM0 hMR ↦ ?_
        rcases le_or_gt M 1 with hM1 | hM1
        · refine ⟨0, h0_mem, 1,
            mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨1, le_rfl, Or.inl (by norm_num)⟩),
            hM0.le, hM1, hempty_01, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
        · let cseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 3
          have hc_mono : StrictMono cseq := fun i j hij ↦
            pow_lt_pow_left₀ (by exact_mod_cast Nat.add_lt_add_right hij 1)
              (by positivity) (by omega)
          obtain ⟨k, hkn1, hk1, hk2⟩ := exists_bracket_of_strictMono hc_mono
            (j := n + 1) (M := M) (by dsimp [cseq]; norm_num; exact hM1.le)
            (by dsimp [cseq]; exact (hMR.trans hRn1).le) (Nat.succ_ne_zero n)
          let m : ℕ := k + 1
          have hm1 : 1 ≤ m := by omega
          have hmn1 : (m : ℝ) ≤ (n : ℝ) + 1 := by
            dsimp [m]; exact_mod_cast Nat.succ_le_of_lt hkn1
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
          have hm_low : (m : ℝ) ^ 3 ≤ M := by
            have hEq : (m : ℝ) ^ 3 = cseq k := by dsimp [m, cseq]; push_cast; rfl
            rw [hEq]; exact hk1
          have hm_high : M ≤ ((m : ℝ) + 1) ^ 3 := by
            have hEq : ((m : ℝ) + 1) ^ 3 = cseq (k + 1) := by dsimp [m, cseq]
            rw [hEq]; exact hk2
          have hm3_mem : (m : ℝ) ^ 3 ∈ cubicPerturbedSpace :=
            mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨m, hm1, Or.inl rfl⟩)
          have hm3m_mem : (m : ℝ) ^ 3 + (m : ℝ) ∈ cubicPerturbedSpace :=
            mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨m, hm1, Or.inr rfl⟩)
          have hm13_mem : ((m : ℝ) + 1) ^ 3 ∈ cubicPerturbedSpace := by
            refine mem_cubicPerturbedSpace_iff'.mpr (Or.inr ⟨m + 1, by omega, Or.inl ?_⟩)
            push_cast; rfl
          rcases le_or_gt M ((m : ℝ) ^ 3 + (m : ℝ)) with hM_mid | hM_mid
          · exact ⟨(m : ℝ) ^ 3, hm3_mem, (m : ℝ) ^ 3 + (m : ℝ), hm3m_mem,
              hm_low, hM_mid, hempty_short m hm1, by nlinarith⟩
          · exact ⟨(m : ℝ) ^ 3 + (m : ℝ), hm3m_mem, ((m : ℝ) + 1) ^ 3, hm13_mem,
              hM_mid.le, hm_high, hempty_long m hm1, by nlinarith⟩
      exact ⟨hlow, hhigh⟩
    · refine (tendsto_log_const_mul_nat_add_rpow_div (c := 3) (a := 2) (d := 3)
        (by norm_num) (by norm_num) 0 2).congr fun n ↦ ?_
      have h1 : 3 * ((n : ℝ) + (0 : ℕ)) ^ (2 : ℝ) = 3 * (n : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp
      have h2 : ((n : ℝ) + (2 : ℕ)) ^ (3 : ℝ) = (((n + 1 : ℕ) : ℝ) + 1) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
      rw [h1, h2]
    · refine (tendsto_log_const_mul_nat_add_rpow_div (c := 6) (a := 2) (d := 3)
        (by norm_num) (by norm_num) 1 1).congr fun n ↦ ?_
      have h1 : 6 * ((n : ℝ) + (1 : ℕ)) ^ (2 : ℝ) = 6 * ((n : ℝ) + 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp
      have h2 : ((n : ℝ) + (1 : ℕ)) ^ (3 : ℝ) = ((n : ℝ) + 1) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp
      rw [h1, h2]
  exact (hasTryposityOrderAt_iff_of_real_subspace z₀ x₀ hmain.1 (2 / 3)).mp hmain.2

/-! ### Example 3.8 (`sparse.tex:676–680`): Union of Dyadic Intervals -/

/-- **Example 3.8** (`sparse.tex:676–680`): the space
$X = \{0\} \cup \bigcup_{k=1}^\infty [2^{2k}, 2^{2k+1}]$ has tryposity order at infinity
$\tau(X) = 1$ at every basepoint $x_0 \in X$. -/
theorem example_3_8_hasTryposityOrderAt_unionIntervalsSpace (x₀ : unionIntervalsSpace) :
    HasTryposityOrderAt x₀ 1 := by
  have h0_mem : (0 : ℝ) ∈ unionIntervalsSpace := by
    rw [unionIntervalsSpace_def]; exact Or.inl rfl
  let z₀ : unionIntervalsSpace := ⟨0, h0_mem⟩
  have hmain : Tendsto (ballConvexityGap z₀) atTop atTop ∧ HasTryposityOrderAt z₀ 1 := by
    refine hasTryposityOrderAt_of_interval_sandwich z₀
      (u := fun n : ℕ ↦ (2 : ℝ) ^ (2 * n + 2))
      (g₁ := fun n : ℕ ↦ (2 : ℝ) ^ (2 * n + 1))
      (g₂ := fun n : ℕ ↦ (2 : ℝ) ^ (2 * n + 5))
      (hu_tend := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (by rw [tendsto_atTop_atTop]; intro M; exact ⟨M, fun n hn ↦ by omega⟩))
      (hg₁_tend := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (by rw [tendsto_atTop_atTop]; intro M; exact ⟨M, fun n hn ↦ by omega⟩))
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn R hRn hRn1
      have ha_mem : (2 : ℝ) ^ (2 * n + 1) ∈ unionIntervalsSpace := by
        rw [unionIntervalsSpace_def]; right; rw [mem_iUnion]
        refine ⟨n - 1, ?_⟩
        have hEq : 2 * (n - 1 + 1) = 2 * n := by omega
        rw [hEq]; exact ⟨pow_le_pow_right₀ (by norm_num) (by omega), le_rfl⟩
      have hb_mem : (2 : ℝ) ^ (2 * n + 2) ∈ unionIntervalsSpace := by
        rw [unionIntervalsSpace_def]; right; rw [mem_iUnion]
        refine ⟨n, ?_⟩
        have hEq : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hEq]; exact ⟨le_rfl, pow_le_pow_right₀ (by norm_num) (by omega)⟩
      have hab : (2 : ℝ) ^ (2 * n + 1) ≤ (2 : ℝ) ^ (2 * n + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have haR : |(2 : ℝ) ^ (2 * n + 1) - (z₀ : ℝ)| ≤ R := by
        change |(2 : ℝ) ^ (2 * n + 1) - 0| ≤ R
        rw [sub_zero, abs_of_nonneg (by positivity)]; exact hab.trans hRn
      have hbR : |(2 : ℝ) ^ (2 * n + 2) - (z₀ : ℝ)| ≤ R := by
        change |(2 : ℝ) ^ (2 * n + 2) - 0| ≤ R
        rw [sub_zero, abs_of_nonneg (by positivity)]; exact hRn
      have hempty : ∀ z ∈ unionIntervalsSpace,
          ¬((2 : ℝ) ^ (2 * n + 1) < z ∧ z < (2 : ℝ) ^ (2 * n + 2)) := by
        intro z hz ⟨h1, h2⟩
        rw [unionIntervalsSpace_def] at hz
        rcases hz with rfl | h_union
        · linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1))]
        · rw [mem_iUnion] at h_union
          rcases h_union with ⟨k, hk1, hk2⟩
          rcases lt_or_ge k n with hkn | hnk
          · linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (by omega : 2 * (k + 1) + 1 ≤ 2 * n + 1)]
          · linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (by omega : 2 * n + 2 ≤ 2 * (k + 1))]
      have hlow := le_ballConvexityGap_of_empty_Ioo z₀ ha_mem hb_mem hab haR hbR hempty
      have hsub : (2 : ℝ) ^ (2 * n + 2) - (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (2 * n + 1) := by
        ring
      rw [hsub] at hlow
      have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 2)).trans hRn
      have hhigh : ballConvexityGap z₀ R ≤ (2 : ℝ) ^ (2 * n + 5) := by
        have h2R := ballConvexityGap_le_two_mul z₀ hR0
        have hRn1' : R ≤ (2 : ℝ) ^ (2 * n + 4) := by
          have hEq : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
          rw [← hEq]; exact hRn1.le
        have hpow5 : 2 * (2 : ℝ) ^ (2 * n + 4) = (2 : ℝ) ^ (2 * n + 5) := by ring
        linarith
      exact ⟨hlow, hhigh⟩
    · have h1 := tendsto_log_const_mul_pow_two_div zero_lt_one 2 1 2 4 (by omega)
      have hEq : ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hEq] at h1
      refine h1.congr fun n ↦ ?_
      have h2 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
      rw [one_mul, h2]
    · have h1 := tendsto_log_const_mul_pow_two_div zero_lt_one 2 5 2 2 (by omega)
      have hEq : ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hEq] at h1
      refine h1.congr fun n ↦ ?_; rw [one_mul]
  exact (hasTryposityOrderAt_iff_of_real_subspace z₀ x₀ hmain.1 1).mp hmain.2


end Papers.arxiv_2606_12202
