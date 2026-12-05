module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v1),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.WassersteinCalculus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wasserstein Convex-Concave Procedure (WCCCP) and Convergence Analysis

This module formalizes Section 2 Eq. (5), Section 3, Appendix A, and Appendix B of Clément Bonet,
Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the
Wasserstein Space with Applications to MMD Optimization* (`arXiv:2606.27767v1`).

## Main declarations

- **Wasserstein Gradient Descent variational equivalence** (Section 2, Eq. (5)):
  `Papers.arxiv_2606_27767.wgdObj`, `Papers.arxiv_2606_27767.isMinOn_wgdObj_iff`.
- **WCCCP scheme and majorization-minimization** (Section 3.1, Eqs. (6)–(8)):
  `Papers.arxiv_2606_27767.wcccpSubObj`, `Papers.arxiv_2606_27767.wcccp_upper_bound`,
  `Papers.arxiv_2606_27767.IsWCCCPStep`, `Papers.arxiv_2606_27767.IsWCCCPSeq`.
- **Equivalence with Bregman Proximal Descent and Mirror Descent** (Proposition 1, Eqs. (9)–(10)):
  `Papers.arxiv_2606_27767.bregProxObj`, `Papers.arxiv_2606_27767.mirrorDescentObj`,
  `Papers.arxiv_2606_27767.wcccpStep_iff_bregProx`,
  `Papers.arxiv_2606_27767.wcccpStep_iff_mirrorDescent`,
  `Papers.arxiv_2606_27767.prop_wdca_equivalent_md`.
- **First-order optimality, descent lemma, and stationarity** (Eq. (11), Proposition 2
  `\label{prop:descent_lemma}`, Proposition 3 `\label{prop:critical_point}`):
  `Papers.arxiv_2606_27767.wcccpStep_foc`, `Papers.arxiv_2606_27767.wcccpGap`,
  `Papers.arxiv_2606_27767.prop_descent_lemma`, `Papers.arxiv_2606_27767.wcccp_monotone`,
  `Papers.arxiv_2606_27767.prop_critical_point`.
- **Non-convex sublinear convergence rates** (Eq. (14), Proposition 4
  `\label{prop:cv_stop_criteria}`, Proposition 5 `\label{prop:cv_convexity}`):
  `Papers.arxiv_2606_27767.finMin`, `Papers.arxiv_2606_27767.telescoping_min_le`,
  `Papers.arxiv_2606_27767.prop_cv_stop_criteria`,
  `Papers.arxiv_2606_27767.prop_cv_convexity_on`,
  `Papers.arxiv_2606_27767.prop_cv_convexity`.
- **Inner optimization and Wasserstein Proximal Gradient equivalence** (Section 3.3 Eqs. (19)–(20)
  and Section 3.4 Proposition 6 `\label{prop:scheme_luu}`):
  `Papers.arxiv_2606_27767.wcccpSubObj_convexOn`,
  `Papers.arxiv_2606_27767.wcccpInnerGDStep`,
  `Papers.arxiv_2606_27767.wcccpInnerGDStep_descent`,
  `Papers.arxiv_2606_27767.empiricalP2`,
  `Papers.arxiv_2606_27767.wcccpInnerGDStep_empirical`,
  `Papers.arxiv_2606_27767.jkoObj`, `Papers.arxiv_2606_27767.luuSubObj`,
  `Papers.arxiv_2606_27767.prop_scheme_luu`.
- **Relative convexity and Wasserstein DC Polyak–Łojasiewicz rates** (Appendix A Proposition A.1,
  Proposition A.2 `\label{theorem:cv_dca_bpp_v3}`, Appendix B Definition B.1 `\label{def:PL_oiko}`,
  Proposition B.1 `\label{prop:wasserstein_DC_PL}`):
  `Papers.arxiv_2606_27767.prop_cv_mirror_descent_wcccp`,
  `Papers.arxiv_2606_27767.theorem_cv_dca_bpp_v3`,
  `Papers.arxiv_2606_27767.SatisfiesWassersteinDCPL`,
  `Papers.arxiv_2606_27767.prop_wasserstein_DC_PL`.

## Source correspondence & errata notes

- In Appendix A (`appendix.tex`, lines 38 and 56), the auxiliary optimal transport maps
  $T^{\mu_k, \nu}$ and $T_k^*$ omit the pushforward constraint $T_\# \mu_k = \nu$ (respectively
  $T_\# \mu_k = \mu^*$), and Proposition A.2 (`theorem:cv_dca_bpp_v3`, line 56) writes
  $D_{\mathcal{F}^+}^{\mu_k}(T, \mathrm{id})$ instead of $D_{\mathcal{F}^-}^{\mu_k}(T, \mathrm{id})$
  (used in the proof at line 905). Both theorems are formalized here with the intended
  Bregman optimal transport map conditions (`IsBregmanOptimalMap`), and Proposition A.1's rate
  factor is expressed via $(1 - \alpha)^k / \sum_{j=0}^{k-1} (1 - \alpha)^j$, avoiding the
  $0/0$ indeterminacy of $\alpha / ((1 - \alpha)^{-k} - 1)$ at $\alpha = 0$ while agreeing
  identically for $\alpha \in (0, 1)$. See `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

section WCCCP

/-! ### 0. Wasserstein Gradient Descent Variational Equivalence (Section 2, Eq. (5)) -/

/-- The $L^2(\mu)$-variational objective of Wasserstein Gradient Descent (Section 2, Eq. (5)):
$T \mapsto \frac{1}{2\tau}\|T - \mathrm{id}\|_{L^2(\mu)}^2 +
\langle \nabla_{W_2}\mathcal{F}(\mu), T - \mathrm{id}\rangle_{L^2(\mu)}$. -/
noncomputable def wgdObj {d : ℕ} (F : P2 d → ℝ) (τ : ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  (1 / (2 * τ)) * ‖T - idLp μ‖ ^ 2 + inner ℝ (wassersteinGrad F μ) (T - idLp μ)

/-- **Variational equivalence for Wasserstein Gradient Descent** (Section 2, Eq. (5)): for any
$\tau > 0$, $T \in L^2(\mu)$ minimizes `wgdObj F τ μ` over $L^2(\mu)$ if and only if
$T = \mathrm{id} - \tau \nabla_{W_2}\mathcal{F}(\mu)$ in $L^2(\mu)$, in which case
$T_\# \mu = (\mathrm{id} - \tau \nabla_{W_2}\mathcal{F}(\mu))_\# \mu$. -/
theorem isMinOn_wgdObj_iff {d : ℕ} (F : P2 d → ℝ) {τ : ℝ} (hτ : 0 < τ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    IsMinOn (wgdObj F τ μ) Set.univ T ↔ T = idLp μ - τ • wassersteinGrad F μ := by
  let Tstar : Lp (Euc d) 2 (μ : Measure (Euc d)) := idLp μ - τ • wassersteinGrad F μ
  have hcomp : ∀ S : Lp (Euc d) 2 (μ : Measure (Euc d)),
      wgdObj F τ μ S = (1 / (2 * τ)) * ‖S - Tstar‖ ^ 2 - (τ / 2) * ‖wassersteinGrad F μ‖ ^ 2 :=
    fun S ↦ by
      have hdiff : S - Tstar = (S - idLp μ) + τ • wassersteinGrad F μ := by
        simp only [Tstar]; abel
      have hsq : ‖S - Tstar‖ ^ 2 = ‖S - idLp μ‖ ^ 2 +
          2 * τ * inner ℝ (wassersteinGrad F μ) (S - idLp μ) +
          τ ^ 2 * ‖wassersteinGrad F μ‖ ^ 2 := by
        rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ.le,
          inner_smul_right, real_inner_comm (S - idLp μ) (wassersteinGrad F μ)]
        ring
      simp only [wgdObj, hsq]; field_simp; ring
  constructor
  · intro hmin
    have hle : wgdObj F τ μ T ≤ wgdObj F τ μ Tstar := hmin (Set.mem_univ Tstar)
    rw [hcomp T, hcomp Tstar, sub_self, norm_zero] at hle
    have hpos : 0 < 1 / (2 * τ) := by positivity
    have hnorm0 : ‖T - Tstar‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm_eq : ‖T - Tstar‖ = 0 := by
      nlinarith [norm_nonneg (T - Tstar), sq_nonneg ‖T - Tstar‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)
  · rintro rfl S _
    change wgdObj F τ μ Tstar ≤ wgdObj F τ μ S
    rw [hcomp Tstar, hcomp S, sub_self, norm_zero]
    have hpos : 0 ≤ (1 / (2 * τ)) * ‖S - Tstar‖ ^ 2 := by positivity
    linarith

/-! ### 1. WCCCP Majorization-Minimization Scheme (Section 3.1, Eqs. (6)–(8)) -/

/-- The WCCCP majorization subproblem objective on $L^2(\mu)$ (Section 3.1, Eq. (8)):
$\mathcal{J}(T) := \mathcal{F}^+(T_\# \mu) - \langle \nabla_{W_2}\mathcal{F}^-(\mu),
T - \mathrm{id}\rangle_{L^2(\mu)}$. -/
noncomputable def wcccpSubObj {d : ℕ} (Fp Fm : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  Fp (pushforwardP2 μ T) - inner ℝ (wassersteinGrad Fm μ) (T - idLp μ)

@[simp]
theorem wcccpSubObj_def {d : ℕ} (Fp Fm : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wcccpSubObj Fp Fm μ T =
      Fp (pushforwardP2 μ T) - inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) := by rfl

theorem wcccpSubObj_idLp {d : ℕ} (Fp Fm : P2 d → ℝ) (μ : P2 d) :
    wcccpSubObj Fp Fm μ (idLp μ) = Fp μ := by
  simp [wcccpSubObj, pushforwardP2_idLp]

/-- **Majorization upper bound** (Section 3.1, Eq. (7)): when $\mathcal{F} = \mathcal{F}^+ -
\mathcal{F}^-$ and $\mathcal{F}^-$ is W-differentiable at $\mu$ with
$D_{\mathcal{F}^-}^\mu(T, \mathrm{id}) \ge 0$, we have
$\mathcal{F}(T_\# \mu) \le \mathcal{F}^+(T_\# \mu) - \mathcal{F}^-(\mu) -
\langle \nabla_{W_2}\mathcal{F}^-(\mu), T - \mathrm{id}\rangle_{L^2(\mu)}$. -/
theorem wcccp_upper_bound {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ : P2 d}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hFm_diff : IsWDifferentiableAt Fm μ)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (hFm_conv : 0 ≤ wassersteinBregmanDiv Fm μ T (idLp μ)) :
    F (pushforwardP2 μ T) ≤ wcccpSubObj Fp Fm μ T - Fm μ := by
  have hbreg := wassersteinBregmanDiv_idLp Fm μ T
  have _ := hFm_diff
  rw [hF, wcccpSubObj]
  linarith

/-- One iteration of the Wasserstein Convex-Concave Procedure (WCCCP) from $\mu$ to
$\mu_{\mathrm{next}}$ via $T \in L^2(\mu)$ (Section 3.1, Eq. (8)):
$T \in \argmin_{S \in L^2(\mu)} \mathcal{J}(S)$ and $\mu_{\mathrm{next}} = T_\# \mu$. -/
def IsWCCCPStep {d : ℕ} (Fp Fm : P2 d → ℝ) (μ μNext : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  IsMinOn (wcccpSubObj Fp Fm μ) Set.univ T ∧ μNext = pushforwardP2 μ T

theorem isWCCCPStep_iff {d : ℕ} {Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    IsWCCCPStep Fp Fm μ μNext T ↔
      IsMinOn (wcccpSubObj Fp Fm μ) Set.univ T ∧ μNext = pushforwardP2 μ T := by rfl

/-- A sequence of WCCCP iterates $(\mu_k)_{k \ge 0}$ and maps $(T_{k+1})_{k \ge 1}$ (indexed here
as `TSeq k : L^2(μSeq k)` representing $T_{k+1}$) solving Eq. (8) at every step $k \ge 0$. -/
def IsWCCCPSeq {d : ℕ} (Fp Fm : P2 d → ℝ) (μSeq : ℕ → P2 d)
    (TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))) : Prop :=
  ∀ k : ℕ, IsWCCCPStep Fp Fm (μSeq k) (μSeq (k + 1)) (TSeq k)

theorem isWCCCPSeq_apply {d : ℕ} {Fp Fm : P2 d → ℝ} {μSeq : ℕ → P2 d}
    {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (h : IsWCCCPSeq Fp Fm μSeq TSeq) (k : ℕ) :
    IsWCCCPStep Fp Fm (μSeq k) (μSeq (k + 1)) (TSeq k) := by exact h k

theorem isWCCCPSeq_of_forall {d : ℕ} {Fp Fm : P2 d → ℝ} {μSeq : ℕ → P2 d}
    {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (h : ∀ k : ℕ, IsWCCCPStep Fp Fm (μSeq k) (μSeq (k + 1)) (TSeq k)) :
    IsWCCCPSeq Fp Fm μSeq TSeq := by exact h

/-! ### 2. Equivalence with Bregman Proximal Descent and Mirror Descent (Proposition 1) -/

/-- The Bregman Proximal Descent subproblem objective on $L^2(\mu)$ (Section 3.2, Eq. (9)):
$T \mapsto D_{\mathcal{F}^-}^\mu(T, \mathrm{id}) + \mathcal{F}(T_\# \mu)$. -/
noncomputable def bregProxObj {d : ℕ} (F Fm : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  wassersteinBregmanDiv Fm μ T (idLp μ) + F (pushforwardP2 μ T)

/-- The Wasserstein Mirror Descent subproblem objective on $L^2(\mu)$ (Section 3.2, Eq. (10)):
$T \mapsto D_{\mathcal{F}^+}^\mu(T, \mathrm{id}) +
\langle \nabla_{W_2}\mathcal{F}(\mu), T - \mathrm{id}\rangle_{L^2(\mu)}$. -/
noncomputable def mirrorDescentObj {d : ℕ} (F Fp : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  wassersteinBregmanDiv Fp μ T (idLp μ) + inner ℝ (wassersteinGrad F μ) (T - idLp μ)

theorem bregProxObj_eq_wcccpSubObj_sub {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ : P2 d}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    bregProxObj F Fm μ T = wcccpSubObj Fp Fm μ T - Fm μ := by
  rw [bregProxObj, wassersteinBregmanDiv_idLp, hF, wcccpSubObj]
  ring

theorem mirrorDescentObj_eq_wcccpSubObj_sub {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ : P2 d}
    (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hFp : IsWDifferentiableAt Fp μ) (hFm : IsWDifferentiableAt Fm μ)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    mirrorDescentObj F Fp μ T = wcccpSubObj Fp Fm μ T - Fp μ := by
  have hF_eq : F = fun ν ↦ Fp ν - Fm ν := funext hF
  have hgrad : wassersteinGrad F μ = wassersteinGrad Fp μ - wassersteinGrad Fm μ := by
    rw [hF_eq]; exact wassersteinGrad_sub hFp hFm
  rw [mirrorDescentObj, hgrad, wassersteinBregmanDiv_idLp, inner_sub_left, wcccpSubObj]
  ring

/-- **Proposition 1 (`\label{prop:wdca_equivalent_md}`, Part 1 — Bregman Proximal Descent)**:
for $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$, the WCCCP subproblem (Eq. (8)) is equivalent
to Bregman Proximal Descent on $\mathcal{F}$ with Bregman potential $\mathcal{F}^-$ (Eq. (9)). -/
theorem wcccpStep_iff_bregProx {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    IsWCCCPStep Fp Fm μ μNext T ↔
      IsMinOn (bregProxObj F Fm μ) Set.univ T ∧ μNext = pushforwardP2 μ T := by
  refine and_congr_left fun _ ↦ ?_
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    bregProxObj_eq_wcccpSubObj_sub hF]
  exact ⟨fun h S ↦ sub_le_sub_right (h S) _, fun h S ↦ sub_le_sub_iff_right _ |>.mp (h S)⟩

/-- **Proposition 1 (`\label{prop:wdca_equivalent_md}`, Part 2 — Mirror Descent)**: if
$\mathcal{F}^+$ and $\mathcal{F}^-$ are W-differentiable at $\mu$, the WCCCP subproblem (Eq. (8))
is equivalent to Wasserstein Mirror Descent on $\mathcal{F}$ with Bregman potential $\mathcal{F}^+$
(Eq. (10)). -/
theorem wcccpStep_iff_mirrorDescent {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hFp : IsWDifferentiableAt Fp μ) (hFm : IsWDifferentiableAt Fm μ)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    IsWCCCPStep Fp Fm μ μNext T ↔
      IsMinOn (mirrorDescentObj F Fp μ) Set.univ T ∧ μNext = pushforwardP2 μ T := by
  refine and_congr_left fun _ ↦ ?_
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    mirrorDescentObj_eq_wcccpSubObj_sub hF hFp hFm]
  exact ⟨fun h S ↦ sub_le_sub_right (h S) _, fun h S ↦ sub_le_sub_iff_right _ |>.mp (h S)⟩

/-- **Proposition 1**: full equivalence of WCCCP (Eq. (8))
with both Bregman Proximal Descent (Eq. (9)) and Wasserstein Mirror Descent (Eq. (10)). -/
theorem prop_wdca_equivalent_md {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hFp : IsWDifferentiableAt Fp μ) (hFm : IsWDifferentiableAt Fm μ)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    (IsWCCCPStep Fp Fm μ μNext T ↔
        IsMinOn (bregProxObj F Fm μ) Set.univ T ∧ μNext = pushforwardP2 μ T) ∧
      (IsWCCCPStep Fp Fm μ μNext T ↔
        IsMinOn (mirrorDescentObj F Fp μ) Set.univ T ∧ μNext = pushforwardP2 μ T) :=
  ⟨wcccpStep_iff_bregProx hF T, wcccpStep_iff_mirrorDescent hF hFp hFm T⟩

/-! ### 3. First-Order Condition, Descent Lemma, and Critical Points (Propositions 2–3) -/

/-- **First-order optimality condition for WCCCP** (Section 3.2, Eq. (11)): when
$T \mapsto \mathcal{F}^+(T_\# \mu)$ is Fréchet differentiable at a WCCCP minimizer $T$ with
gradient $\nabla_{W_2}\mathcal{F}^+(T_\# \mu) \circ T$, we have
$\nabla_{W_2}\mathcal{F}^+(T_\# \mu) \circ T = \nabla_{W_2}\mathcal{F}^-(\mu)$
in $L^2(\mu)$. -/
theorem wcccpStep_foc {d : ℕ} {Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hstep : IsWCCCPStep Fp Fm μ μNext T) (hFp : HasLiftedGradAt Fp μ T) :
    compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) = wassersteinGrad Fm μ := by
  have hmin : IsMinOn
      (fun S ↦ liftedFunctional Fp μ S - inner ℝ (wassersteinGrad Fm μ) (S - idLp μ))
      Set.univ T := by
    intro S _
    have hle : liftedFunctional Fp μ T - inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) ≤
        liftedFunctional Fp μ S - inner ℝ (wassersteinGrad Fm μ) (S - idLp μ) := by
      have hsub : wcccpSubObj Fp Fm μ T ≤ wcccpSubObj Fp Fm μ S := hstep.1 (Set.mem_univ S)
      simpa only [wcccpSubObj, ← liftedFunctional_apply] using hsub
    exact hle
  exact eq_of_isMinOn_lifted_sub_inner hmin hFp

/-- The non-smooth majorization gap $C_k$ at $\mu$ (Section 3.2, Proposition 2):
$C(\mu) := \mathcal{F}(\mu) - \inf_{T \in L^2(\mu)} \bigl(\mathcal{F}^+(T_\# \mu) -
\mathcal{F}^-(\mu) - \langle \nabla_{W_2}\mathcal{F}^-(\mu),
T - \mathrm{id}\rangle_{L^2(\mu)}\bigr)$. -/
noncomputable def wcccpGap {d : ℕ} (F Fp Fm : P2 d → ℝ) (μ : P2 d) : ℝ :=
  F μ - ⨅ S : Lp (Euc d) 2 (μ : Measure (Euc d)), (wcccpSubObj Fp Fm μ S - Fm μ)

private lemma inf_wcccpSubObj_sub_eq {d : ℕ} {Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} (hstep : IsWCCCPStep Fp Fm μ μNext T) :
    (⨅ S : Lp (Euc d) 2 (μ : Measure (Euc d)), (wcccpSubObj Fp Fm μ S - Fm μ)) =
      wcccpSubObj Fp Fm μ T - Fm μ := by
  have hbdd : BddBelow (Set.range fun S : Lp (Euc d) 2 (μ : Measure (Euc d)) ↦
      wcccpSubObj Fp Fm μ S - Fm μ) := by
    refine ⟨wcccpSubObj Fp Fm μ T - Fm μ, ?_⟩
    rintro _ ⟨S, rfl⟩
    exact sub_le_sub_right (hstep.1 (Set.mem_univ S)) _
  exact le_antisymm (ciInf_le hbdd T)
    (le_ciInf fun S ↦ sub_le_sub_right (hstep.1 (Set.mem_univ S)) _)

/-- Explicit evaluation of $C_k$ along a WCCCP step (Section 3.2, Eq. (13)):
$C_k = \mathcal{F}^+(\mu_k) - \mathcal{F}^+(\mu_{k+1}) -
\langle \nabla_{W_2}\mathcal{F}^-(\mu_k), \mathrm{id} - T_{k+1}\rangle_{L^2(\mu_k)}$. -/
theorem wcccpGap_eq_of_step {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hstep : IsWCCCPStep Fp Fm μ μNext T) :
    wcccpGap F Fp Fm μ = Fp μ - Fp μNext - inner ℝ (wassersteinGrad Fm μ) (idLp μ - T) := by
  rw [wcccpGap, inf_wcccpSubObj_sub_eq hstep, hF, wcccpSubObj, hstep.2]
  have hneg : idLp μ - T = -(T - idLp μ) := by abel
  rw [hneg, inner_neg_right]
  ring

/-- Nonnegativity of $C_k$ (Section 3.2, line 280): $C_k \ge 0$ at any WCCCP step. -/
theorem wcccpGap_nonneg {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hstep : IsWCCCPStep Fp Fm μ μNext T) :
    0 ≤ wcccpGap F Fp Fm μ := by
  rw [wcccpGap, inf_wcccpSubObj_sub_eq hstep, hF]
  have hle : wcccpSubObj Fp Fm μ T ≤ wcccpSubObj Fp Fm μ (idLp μ) := hstep.1 (Set.mem_univ _)
  rw [wcccpSubObj_idLp] at hle
  linarith

/-- Identification of $C_k$ with $D_{\mathcal{F}^+}^{\mu_k}(\mathrm{id}, T_{k+1})$ when
$\mathcal{F}^+$ is smooth (Section 3.2, Proposition 2). -/
theorem wcccpGap_eq_bregmanDiv {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hstep : IsWCCCPStep Fp Fm μ μNext T)
    (hFp : HasLiftedGradAt Fp μ T) :
    wcccpGap F Fp Fm μ = wassersteinBregmanDiv Fp μ (idLp μ) T := by
  rw [wcccpGap_eq_of_step hF hstep, wassersteinBregmanDiv_def, pushforwardP2_idLp,
    hstep.2, wcccpStep_foc hstep hFp]

/-- **Proposition 2 (`\label{prop:descent_lemma}` — Descent Lemma)**:
1. $\mathcal{F}(\mu_{k+1}) = \mathcal{F}(\mu_k) - D_{\mathcal{F}^-}^{\mu_k}(T_{k+1}, \mathrm{id})
   - C_k$ (Eq. (12));
2. $C_k = \mathcal{F}^+(\mu_k) - \mathcal{F}^+(\mu_{k+1}) -
   \langle \nabla_{W_2}\mathcal{F}^-(\mu_k), \mathrm{id} - T_{k+1}\rangle_{L^2(\mu_k)}$ (Eq. (13));
3. When $\mathcal{F}^+$ has a lifted gradient at $T_{k+1}$,
   $C_k = D_{\mathcal{F}^+}^{\mu_k}(\mathrm{id}, T_{k+1})$ and
   $\mathcal{F}(\mu_{k+1}) = \mathcal{F}(\mu_k) - D_{\mathcal{F}^-}^{\mu_k}(T_{k+1}, \mathrm{id}) -
   D_{\mathcal{F}^+}^{\mu_k}(\mathrm{id}, T_{k+1})$. -/
theorem prop_descent_lemma {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hstep : IsWCCCPStep Fp Fm μ μNext T) :
    (F μNext = F μ - wassersteinBregmanDiv Fm μ T (idLp μ) - wcccpGap F Fp Fm μ) ∧
      (wcccpGap F Fp Fm μ =
        Fp μ - Fp μNext - inner ℝ (wassersteinGrad Fm μ) (idLp μ - T)) ∧
      (HasLiftedGradAt Fp μ T →
        wcccpGap F Fp Fm μ = wassersteinBregmanDiv Fp μ (idLp μ) T ∧
          F μNext = F μ - wassersteinBregmanDiv Fm μ T (idLp μ) -
            wassersteinBregmanDiv Fp μ (idLp μ) T) := by
  have hgap := wcccpGap_eq_of_step hF hstep
  have hmain : F μNext = F μ - wassersteinBregmanDiv Fm μ T (idLp μ) - wcccpGap F Fp Fm μ := by
    rw [hgap, wassersteinBregmanDiv_idLp, hF μNext, hF μ, hstep.2]
    have hneg : idLp μ - T = -(T - idLp μ) := by abel
    rw [hneg, inner_neg_right]
    ring
  refine ⟨hmain, hgap, fun hFp ↦ ?_⟩
  have hgb := wcccpGap_eq_bregmanDiv hF hstep hFp
  exact ⟨hgb, by rw [hmain, hgb]⟩

/-- Monotonicity of $\mathcal{F}$ along WCCCP iterates (Section 3.2, line 280): if
$D_{\mathcal{F}^-}^\mu(T, \mathrm{id}) \ge 0$, then
$\mathcal{F}(\mu_{\mathrm{next}}) \le \mathcal{F}(\mu)$. -/
theorem wcccp_monotone {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hstep : IsWCCCPStep Fp Fm μ μNext T)
    (hFm_conv : 0 ≤ wassersteinBregmanDiv Fm μ T (idLp μ)) :
    F μNext ≤ F μ := by
  have hdesc := (prop_descent_lemma hF hstep).1
  have hgap := wcccpGap_nonneg hF hstep
  linarith

/-- **Proposition 3 (`\label{prop:critical_point}` — Critical Point Criterion)**: if $\mathcal{F}^+$
is W-differentiable (with lifted gradient at $\mathrm{id}$) and $C_k = 0$, then
$\nabla_{W_2}\mathcal{F}(\mu_k) = 0$. -/
theorem prop_critical_point {d : ℕ} {F Fp Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hstep : IsWCCCPStep Fp Fm μ μNext T)
    (hFp_id : HasLiftedGradAt Fp μ (idLp μ)) (hFm_diff : IsWDifferentiableAt Fm μ)
    (hgap : wcccpGap F Fp Fm μ = 0) :
    wassersteinGrad F μ = 0 := by
  rw [wcccpGap, inf_wcccpSubObj_sub_eq hstep, hF μ] at hgap
  have hT_eq : wcccpSubObj Fp Fm μ T = wcccpSubObj Fp Fm μ (idLp μ) := by
    rw [wcccpSubObj_idLp]; linarith
  have hid_min : IsMinOn
      (fun S ↦ liftedFunctional Fp μ S - inner ℝ (wassersteinGrad Fm μ) (S - idLp μ))
      Set.univ (idLp μ) := by
    intro S _
    have hle : liftedFunctional Fp μ (idLp μ) -
        inner ℝ (wassersteinGrad Fm μ) (idLp μ - idLp μ) ≤
        liftedFunctional Fp μ S - inner ℝ (wassersteinGrad Fm μ) (S - idLp μ) := by
      have hsub : wcccpSubObj Fp Fm μ (idLp μ) ≤ wcccpSubObj Fp Fm μ S := by
        rw [← hT_eq]; exact hstep.1 (Set.mem_univ S)
      simpa only [wcccpSubObj, ← liftedFunctional_apply] using hsub
    exact hle
  have hcomp_id : compLp (idLp μ) (wassersteinGrad Fp (pushforwardP2 μ (idLp μ))) =
      wassersteinGrad Fp μ := by
    ext1
    have hcongr : (wassersteinGrad Fp (pushforwardP2 μ (idLp μ)) : Euc d → Euc d) =
        (wassersteinGrad Fp μ : Euc d → Euc d) := by
      rw [pushforwardP2_idLp]
    filter_upwards [compLp_idLp μ (wassersteinGrad Fp (pushforwardP2 μ (idLp μ)))] with x hx
    rw [hx, hcongr]
  have hfoc : wassersteinGrad Fp μ = wassersteinGrad Fm μ :=
    hcomp_id.symm.trans (eq_of_isMinOn_lifted_sub_inner hid_min hFp_id)
  have hFp_diff : IsWDifferentiableAt Fp μ := by
    simpa only [pushforwardP2_idLp] using (hasLiftedGradAt_iff.mp hFp_id).1
  have hF_eq : F = fun ν ↦ Fp ν - Fm ν := funext hF
  rw [hF_eq, wassersteinGrad_sub hFp_diff hFm_diff, hfoc, sub_self]

/-! ### 4. Sublinear Convergence Rates in the Non-Convex Case (Propositions 4–5) -/

/-- Minimum of a real sequence $a : \mathbb{N} \to \mathbb{R}$ over $\{0, \dots, K - 1\}$ for
$K \ge 1$. -/
noncomputable def finMin {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) : ℝ :=
  (Finset.range K).inf' ⟨0, Finset.mem_range.2 hK⟩ a

theorem finMin_le {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) {k : ℕ} (hk : k < K) :
    finMin hK a ≤ a k :=
  Finset.inf'_le (f := a) (Finset.mem_range.2 hk)

theorem le_finMin {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) {c : ℝ} (hc : ∀ k < K, c ≤ a k) :
    c ≤ finMin hK a :=
  Finset.le_inf' ⟨0, Finset.mem_range.2 hK⟩ _ fun k hk ↦ hc k (Finset.mem_range.1 hk)

theorem finMin_mono {K : ℕ} (hK : 1 ≤ K) {a b : ℕ → ℝ} (hab : ∀ k < K, a k ≤ b k) :
    finMin hK a ≤ finMin hK b :=
  le_finMin hK b fun k hk ↦ (finMin_le hK a hk).trans (hab k hk)

theorem finMin_le_avg {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) :
    finMin hK a ≤ (∑ k ∈ Finset.range K, a k) / K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [le_div_iff₀ hK_pos]
  calc finMin hK a * K
      = ∑ _k ∈ Finset.range K, finMin hK a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.range K, a k :=
        Finset.sum_le_sum fun k hk ↦ finMin_le hK a (Finset.mem_range.1 hk)

/-- **Telescoping bound** (Section 3.2, Eq. (14)): for any sequence $(\mu'_k)_{k \ge 0}$ and
$K \ge 1$, $\min_{k \in \{0, \dots, K-1\}} (\mathcal{F}(\mu'_k) - \mathcal{F}(\mu'_{k+1})) \le
\frac{\mathcal{F}(\mu'_0) - \mathcal{F}(\mu'_K)}{K}$. -/
theorem telescoping_min_le {d : ℕ} (F : P2 d → ℝ) (μSeq : ℕ → P2 d) {K : ℕ} (hK : 1 ≤ K) :
    finMin hK (fun k ↦ F (μSeq k) - F (μSeq (k + 1))) ≤
      (F (μSeq 0) - F (μSeq K)) / K := by
  refine (finMin_le_avg hK _).trans_eq ?_
  rw [Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K]

/-- **Proposition 4 (`\label{prop:cv_stop_criteria}` — Sublinear Convergence of $C_k$)**:
if $\mathcal{F}$ is bounded from below and $\mathcal{F}^-$ is totally convex, then for all
$K \ge 1$,
$0 \le \min_{k \in \{0, \dots, K-1\}} C_k \le \frac{\mathcal{F}(\mu_0) - \inf \mathcal{F}}{K}$. -/
theorem prop_cv_stop_criteria {d : ℕ} {F Fp Fm : P2 d → ℝ} {μSeq : ℕ → P2 d}
    {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFm_conv : IsTotallyConvex 0 Fm) (hbdd : BddBelow (Set.range F))
    {K : ℕ} (hK : 1 ≤ K) :
    0 ≤ finMin hK (fun k ↦ wcccpGap F Fp Fm (μSeq k)) ∧
      finMin hK (fun k ↦ wcccpGap F Fp Fm (μSeq k)) ≤
        (F (μSeq 0) - ⨅ ν : P2 d, F ν) / K := by
  refine ⟨le_finMin hK _ fun k _ ↦ wcccpGap_nonneg hF (hseq k), ?_⟩
  have hle_diff : ∀ k < K,
      wcccpGap F Fp Fm (μSeq k) ≤ F (μSeq k) - F (μSeq (k + 1)) := fun k _ ↦ by
    have hdesc := (prop_descent_lemma hF (hseq k)).1
    have hbreg : 0 ≤ wassersteinBregmanDiv Fm (μSeq k) (TSeq k) (idLp (μSeq k)) := by
      simpa using (isTotallyConvex_iff.mp hFm_conv) (μSeq k) (TSeq k) (idLp (μSeq k))
    linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hinf : ⨅ ν : P2 d, F ν ≤ F (μSeq K) := ciInf_le hbdd (μSeq K)
  calc finMin hK (fun k ↦ wcccpGap F Fp Fm (μSeq k))
      ≤ finMin hK (fun k ↦ F (μSeq k) - F (μSeq (k + 1))) := finMin_mono hK hle_diff
    _ ≤ (F (μSeq 0) - F (μSeq K)) / K := telescoping_min_le F μSeq hK
    _ ≤ (F (μSeq 0) - ⨅ ν : P2 d, F ν) / K :=
        div_le_div_of_nonneg_right (by linarith) hK_pos.le

/-- **Proposition 5 (`\label{prop:cv_convexity}` — Sublinear Convergence of Step Size and
Gradient Norm, Subset Form)**: let $\alpha_+, \alpha_- \ge 0$ with $\alpha_+ + \alpha_- > 0$. Assume
the iterates $(\mu_k)_{k \ge 0}$ stay in $\mathcal{H} \subseteq \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{F}^+$ is smooth along iterates (`HasLiftedGradAt Fp (μSeq k) (TSeq k)`), and
$\mathcal{F}^+, \mathcal{F}^-$ are $\alpha_+, \alpha_-$ totally convex on $\mathcal{H}$. Then for
all $K \ge 1$:
1. $\min_{0 \le k \le K-1} W_2^2(\mu_k, \mu_{k+1}) \le
   \min_{0 \le k \le K-1} \|T_{k+1} - \mathrm{id}\|_{L^2(\mu_k)}^2 \le
   \frac{2}{\alpha_+ + \alpha_-} \frac{\mathcal{F}(\mu_0) - \mathcal{F}(\mu_K)}{K}$ (Eq. (16));
2. If moreover $\|\nabla_{W_2}\mathcal{F}^+(\mu_{k+1}) \circ T_{k+1} -
   \nabla_{W_2}\mathcal{F}^+(\mu_k)\|_{L^2(\mu_k)} \le L \|T_{k+1} - \mathrm{id}\|_{L^2(\mu_k)}$
   for all $k \ge 0$ (Eq. (17)), then
   $\min_{0 \le k \le K-1} \|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)}^2 \le
   \frac{2 L^2}{\alpha_+ + \alpha_-} \frac{\mathcal{F}(\mu_0) - \mathcal{F}(\mu_K)}{K}$
   (Eq. (18)). -/
theorem prop_cv_convexity_on {d : ℕ} {S : Set (P2 d)} {F Fp Fm : P2 d → ℝ} {αp αm : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hsum : 0 < αp + αm)
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hmem : ∀ k, μSeq k ∈ S)
    (hFp : ∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFp_conv : IsTotallyConvexOn S αp Fp) (hFm_conv : IsTotallyConvexOn S αm Fm)
    {K : ℕ} (hK : 1 ≤ K) :
    (finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
        finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
        (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) ∧
      (∀ (L : ℝ),
        (∀ k, ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖) →
        (∀ k, IsWDifferentiableAt Fp (μSeq k)) →
        (∀ k, IsWDifferentiableAt Fm (μSeq k)) →
        finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ≤
          (2 * L ^ 2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) := by
  have hstep_bound : ∀ k, ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
      (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) := fun k ↦ by
    have hdesc := (prop_descent_lemma hF (hseq k)).2.2 (hFp k)
    have hpush_eq : pushforwardP2 (μSeq k) (TSeq k) = μSeq (k + 1) := (hseq k).2.symm
    have hp := (isTotallyConvexOn_iff.mp hFp_conv) (μSeq k) (idLp (μSeq k)) (TSeq k) (hmem k)
      (by simpa only [pushforwardP2_idLp] using hmem k) (hpush_eq ▸ hmem (k + 1))
    have hm := (isTotallyConvexOn_iff.mp hFm_conv) (μSeq k) (TSeq k) (idLp (μSeq k)) (hmem k)
      (hpush_eq ▸ hmem (k + 1)) (by simpa only [pushforwardP2_idLp] using hmem k)
    have hsym : ‖idLp (μSeq k) - TSeq k‖ ^ 2 = ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by
      rw [norm_sub_rev]
    rw [hsym] at hp
    have hcomb : ((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
        F (μSeq k) - F (μSeq (k + 1)) := by
      linarith [hdesc.2]
    have hpos : 0 < (αp + αm) / 2 := half_pos hsum
    calc ‖TSeq k - idLp (μSeq k)‖ ^ 2
        = (2 / (αp + αm)) * (((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by
          field_simp
      _ ≤ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hmin_T : finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
      (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
    calc finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2)
        ≤ finMin hK (fun k ↦ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) :=
          finMin_mono hK fun k _ ↦ hstep_bound k
      _ ≤ (∑ k ∈ Finset.range K, (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) / K :=
          finMin_le_avg hK _
      _ = (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K, mul_div_assoc]
  have hdist_le : finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by
    refine finMin_mono hK fun k _ ↦ ?_
    rw [(hseq k).2, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (dist_pushforwardP2_idLp (μSeq k) (TSeq k)) 2
  refine ⟨⟨hdist_le, hmin_T⟩, fun L hLip hFp_diff hFm_diff ↦ ?_⟩
  have hF_eq : F = fun ν ↦ Fp ν - Fm ν := funext hF
  have hgrad_bound : ∀ k, ‖wassersteinGrad F (μSeq k)‖ ^ 2 ≤
      L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := fun k ↦ by
    have hgrad_eq : wassersteinGrad F (μSeq k) =
        wassersteinGrad Fp (μSeq k) - wassersteinGrad Fm (μSeq k) := by
      rw [hF_eq]; exact wassersteinGrad_sub (hFp_diff k) (hFm_diff k)
    have hfoc := wcccpStep_foc (hseq k) (hFp k)
    have hnorm : ‖wassersteinGrad F (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖ := by
      rw [hgrad_eq, ← hfoc, norm_sub_rev]
      exact hLip k
    calc ‖wassersteinGrad F (μSeq k)‖ ^ 2
        ≤ (L * ‖TSeq k - idLp (μSeq k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by ring
  calc finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2)
      ≤ finMin hK (fun k ↦ L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2) :=
        finMin_mono hK fun k _ ↦ hgrad_bound k
    _ ≤ (∑ k ∈ Finset.range K, L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2) / K :=
        finMin_le_avg hK _
    _ = L ^ 2 * ((∑ k ∈ Finset.range K, ‖TSeq k - idLp (μSeq k)‖ ^ 2) / K) := by
        rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ L ^ 2 * ((∑ k ∈ Finset.range K,
          (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) / K) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hstep_bound k)
            (Nat.cast_nonneg K)) (sq_nonneg L)
    _ = (2 * L ^ 2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K]
        ring

/-- **Proposition 5 (`\label{prop:cv_convexity}` — Sublinear Convergence of Step Size and
Gradient Norm)**: global version on $\mathcal{P}_2(\mathbb{R}^d)$ deduced from
`prop_cv_convexity_on` with $\mathcal{H} = \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem prop_cv_convexity {d : ℕ} {F Fp Fm : P2 d → ℝ} {αp αm : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hsum : 0 < αp + αm)
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFp : ∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFp_conv : IsTotallyConvex αp Fp) (hFm_conv : IsTotallyConvex αm Fm)
    {K : ℕ} (hK : 1 ≤ K) :
    (finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
        finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
        (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) ∧
      (∀ (L : ℝ),
        (∀ k, ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖) →
        (∀ k, IsWDifferentiableAt Fp (μSeq k)) →
        (∀ k, IsWDifferentiableAt Fm (μSeq k)) →
        finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ≤
          (2 * L ^ 2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) :=
  prop_cv_convexity_on hsum hF hseq (fun _ ↦ Set.mem_univ _) hFp
    (hFp_conv.to_on Set.univ) (hFm_conv.to_on Set.univ) hK

/-! ### 5. Computing WCCCP Subproblems (Section 3.3, Eqs. (19)–(20)) -/

/-- **Convexity of the WCCCP subproblem** (Section 3.3, line 346): if $\mathcal{F}^+$ is
$0$-totally convex along curves (`IsTotallyConvexCurve 0 Fp`), then $\mathcal{J}$ is convex on
$L^2(\mu)$. -/
theorem wcccpSubObj_convexOn {d : ℕ} {Fp Fm : P2 d → ℝ} (μ : P2 d)
    (hFp : IsTotallyConvexCurve 0 Fp) :
    ConvexOn ℝ Set.univ (wcccpSubObj Fp Fm μ) := by
  refine ⟨convex_univ, fun T _ S _ a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hcurve := (isTotallyConvexCurve_iff.mp hFp) μ T S b ⟨hb, by linarith⟩
  simp only [zero_mul, sub_zero] at hcurve
  have hlin : (1 - b) • T + b • S - idLp μ =
      (1 - b) • (T - idLp μ) + b • (S - idLp μ) := by
    calc (1 - b) • T + b • S - idLp μ
        = (1 - b) • T + b • S - ((1 - b) + b) • idLp μ := by rw [sub_add_cancel, one_smul]
      _ = (1 - b) • (T - idLp μ) + b • (S - idLp μ) := by module
  simp only [wcccpSubObj, smul_eq_mul]
  rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- One inner gradient-descent step on $L^2(\mu)$ for minimizing $\mathcal{J}$ (Section 3.3,
Eq. (19)):
$\tilde{T}^{\ell+1} = \tilde{T}^\ell - \tau \bigl(\nabla_{W_2}\mathcal{F}^+((\tilde{T}^\ell)_\# \mu)
\circ \tilde{T}^\ell - \nabla_{W_2}\mathcal{F}^-(\mu)\bigr)$. -/
noncomputable def wcccpInnerGDStep {d : ℕ} (Fp Fm : P2 d → ℝ) (μ : P2 d) (τ : ℝ)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : Lp (Euc d) 2 (μ : Measure (Euc d)) :=
  T - τ • (compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) - wassersteinGrad Fm μ)

theorem wcccpInnerGDStep_fixedPoint_iff {d : ℕ} {Fp Fm : P2 d → ℝ} {μ : P2 d} {τ : ℝ}
    (hτ : τ ≠ 0) (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wcccpInnerGDStep Fp Fm μ τ T = T ↔
      compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) = wassersteinGrad Fm μ := by
  rw [wcccpInnerGDStep, sub_eq_self, smul_eq_zero, or_iff_right hτ, sub_eq_zero]

/-- **Descent of the inner gradient-descent step** (Section 3.3, Eq. (19)): when $T \mapsto
\mathcal{F}^+(T_\# \mu)$ is Fréchet differentiable everywhere on $L^2(\mu)$ with $L$-Lipschitz
gradient $T \mapsto \nabla_{W_2}\mathcal{F}^+(T_\# \mu) \circ T$, for any step size
$\tau \in \mathbb{R}$, $\mathcal{J}(\tilde{T}^{\ell+1}) \le \mathcal{J}(\tilde{T}^\ell) -
\tau \bigl(1 - \frac{L\tau}{2}\bigr) \|g(\tilde{T}^\ell)\|_{L^2(\mu)}^2$, where
$g(T) = \nabla_{W_2}\mathcal{F}^+(T_\# \mu) \circ T - \nabla_{W_2}\mathcal{F}^-(\mu)$. -/
theorem wcccpInnerGDStep_descent {d : ℕ} {Fp Fm : P2 d → ℝ} {μ : P2 d} {L : ℝ}
    (hFp : ∀ S : Lp (Euc d) 2 (μ : Measure (Euc d)), HasLiftedGradAt Fp μ S)
    (hLip : ∀ S₁ S₂ : Lp (Euc d) 2 (μ : Measure (Euc d)),
      ‖compLp S₁ (wassersteinGrad Fp (pushforwardP2 μ S₁)) -
        compLp S₂ (wassersteinGrad Fp (pushforwardP2 μ S₂))‖ ≤ L * ‖S₁ - S₂‖)
    {τ : ℝ} (hτ : 0 ≤ τ) (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    let g := compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) - wassersteinGrad Fm μ
    wcccpSubObj Fp Fm μ (wcccpInnerGDStep Fp Fm μ τ T) ≤
      wcccpSubObj Fp Fm μ T - τ * (1 - L * τ / 2) * ‖g‖ ^ 2 := by
  intro g
  let h : Lp (Euc d) 2 (μ : Measure (Euc d)) := (-τ) • g
  have hstep_eq : wcccpInnerGDStep Fp Fm μ τ T = T + h := by
    simp only [wcccpInnerGDStep, h, g, neg_smul, sub_eq_add_neg]
  rw [hstep_eq]
  let gradJ : Lp (Euc d) 2 (μ : Measure (Euc d)) → Lp (Euc d) 2 (μ : Measure (Euc d)) :=
    fun S ↦ compLp S (wassersteinGrad Fp (pushforwardP2 μ S)) - wassersteinGrad Fm μ
  have hJ_fderiv : ∀ S : Lp (Euc d) 2 (μ : Measure (Euc d)),
      HasFDerivAt (wcccpSubObj Fp Fm μ) (innerSL ℝ (gradJ S)) S := fun S ↦ by
    have hlin : HasFDerivAt
        (fun U : Lp (Euc d) 2 (μ : Measure (Euc d)) ↦
          inner ℝ (wassersteinGrad Fm μ) (U - idLp μ))
        (innerSL ℝ (wassersteinGrad Fm μ)) S := by
      convert (innerSL ℝ (wassersteinGrad Fm μ)).hasFDerivAt.sub_const
        (inner ℝ (wassersteinGrad Fm μ) (idLp μ)) using 1
      ext U; simp [inner_sub_right]
    have hsub_fn : wcccpSubObj Fp Fm μ = fun U ↦
        liftedFunctional Fp μ U - inner ℝ (wassersteinGrad Fm μ) (U - idLp μ) :=
      funext fun U ↦ by simp only [wcccpSubObj, liftedFunctional_apply]
    rw [hsub_fn]
    convert (hasLiftedGradAt_iff.mp (hFp S)).2.sub hlin using 1
    ext U; simp [gradJ, innerSL_apply_apply]
  let φ : ℝ → ℝ := fun t ↦ wcccpSubObj Fp Fm μ (T + t • h)
  let φ' : ℝ → ℝ := fun t ↦ inner ℝ (gradJ (T + t • h)) h
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ T + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add T
    exact ((hJ_fderiv (T + t • h)).comp_hasDerivAt t hline).congr_deriv rfl
  have hφ'_cont : Continuous φ' := by
    have hgrad_cont : Continuous gradJ := by
      rw [continuous_iff_continuousAt]
      intro S
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      have hden : (0 : ℝ) < max L 0 + 1 := by positivity
      refine Filter.eventually_of_mem
        (Metric.ball_mem_nhds S (div_pos hε hden)) fun U hU ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hU
      rw [dist_eq_norm]
      have hsub : gradJ U - gradJ S =
          compLp U (wassersteinGrad Fp (pushforwardP2 μ U)) -
            compLp S (wassersteinGrad Fp (pushforwardP2 μ S)) := by
        simp [gradJ]
      rw [hsub]
      calc ‖compLp U (wassersteinGrad Fp (pushforwardP2 μ U)) -
              compLp S (wassersteinGrad Fp (pushforwardP2 μ S))‖
          ≤ L * ‖U - S‖ := hLip U S
        _ ≤ (max L 0 + 1) * ‖U - S‖ :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) (norm_nonneg _)
        _ < (max L 0 + 1) * (ε / (max L 0 + 1)) :=
            mul_lt_mul_of_pos_left hU (by positivity)
        _ = ε := by field_simp
    exact (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
    (hφ'_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ' t ≤ inner ℝ g h + (L * ‖h‖ ^ 2) * t := by
    intro t ht
    have hsplit : φ' t = inner ℝ g h + inner ℝ (gradJ (T + t • h) - gradJ T) h := by
      dsimp only [φ', g]; rw [← inner_add_left]; congr 1; dsimp only [gradJ]; abel
    rw [hsplit]
    have hle : inner ℝ (gradJ (T + t • h) - gradJ T) h ≤ (L * ‖h‖ ^ 2) * t := by
      have hsub : gradJ (T + t • h) - gradJ T =
          compLp (T + t • h) (wassersteinGrad Fp (pushforwardP2 μ (T + t • h))) -
            compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) := by
        simp [gradJ]
      calc inner ℝ (gradJ (T + t • h) - gradJ T) h
          ≤ ‖gradJ (T + t • h) - gradJ T‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖(T + t • h) - T‖) * ‖h‖ := by
            rw [hsub]; exact mul_le_mul_of_nonneg_right (hLip (T + t • h) T) (norm_nonneg _)
        _ = (L * ‖h‖ ^ 2) * t := by
            have hth : (T + t • h) - T = t • h := add_sub_cancel_left T (t • h)
            rw [hth, norm_smul, Real.norm_of_nonneg ht.1]; ring
    linarith
  have hint_le : ∫ t in (0 : ℝ)..1, φ' t ≤
      ∫ t in (0 : ℝ)..1, (inner ℝ g h + (L * ‖h‖ ^ 2) * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hφ'_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 1) hbound
  have hint_rhs : ∫ t in (0 : ℝ)..1, (inner ℝ g h + (L * ‖h‖ ^ 2) * t) =
      inner ℝ g h + L * ‖h‖ ^ 2 / 2 := by
    have hderiv_rhs : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ inner ℝ g h * s + (L * ‖h‖ ^ 2 / 2) * s ^ 2)
          (inner ℝ g h + (L * ‖h‖ ^ 2) * t) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ inner ℝ g h * s) (inner ℝ g h) t := by
        simpa using (hasDerivAt_id' t).const_mul (inner ℝ g h)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (L * ‖h‖ ^ 2 / 2) * s ^ 2)
          ((L * ‖h‖ ^ 2) * t) t := by
        convert ((hasDerivAt_id' t).pow 2).const_mul (L * ‖h‖ ^ 2 / 2) using 1
        ring
      exact hd1.add hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 1)]
    ring
  have hφ0 : φ 0 = wcccpSubObj Fp Fm μ T := by simp [φ]
  have hφ1 : φ 1 = wcccpSubObj Fp Fm μ (T + h) := by simp [φ]
  have hinner_gh : inner ℝ g h = -τ * ‖g‖ ^ 2 := by
    simp only [h, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_h : ‖h‖ ^ 2 = τ ^ 2 * ‖g‖ ^ 2 := by
    simp only [h, norm_smul, norm_neg, Real.norm_of_nonneg hτ, mul_pow]
  rw [← hφ1, ← hφ0]
  have hdiff : φ 1 - φ 0 ≤ inner ℝ g h + L * ‖h‖ ^ 2 / 2 := by
    linarith [hftc, hint_le, hint_rhs]
  rw [hinner_gh, hnorm_h] at hdiff
  linarith

private lemma ae_eq_apply_of_measure_singleton_ne_zero {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → β} (h : f =ᵐ[μ] g) {x : α} (hx : μ {x} ≠ 0) :
    f x = g x := by
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.2 hne) h)

private noncomputable def empiricalMeasureRaw {d n : ℕ} (x : Fin n → Euc d) : Measure (Euc d) :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac (x i)

private lemma empiricalMeasureRaw_isProbabilityMeasure {d n : ℕ} (hn : 0 < n) (x : Fin n → Euc d) :
    IsProbabilityMeasure (empiricalMeasureRaw x) := by
  refine ⟨?_⟩
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  simp only [empiricalMeasureRaw, smul_apply, smul_eq_mul, sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hn_ne hn_top

private lemma empiricalMeasureRaw_hasFiniteMoment {d n : ℕ} (hn : 0 < n) (x : Fin n → Euc d) :
    TauCeti.HasFiniteMoment 2 (empiricalMeasureRaw x) := by
  have hfin : IsFiniteMeasure (empiricalMeasureRaw x) :=
    ⟨(empiricalMeasureRaw_isProbabilityMeasure hn x).measure_univ ▸ ENNReal.one_lt_top⟩
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := Finset.univ.image x) 0 ?_
  rw [ae_iff]
  have hzero : (∑ i : Fin n, Measure.dirac (x i)) {a | a ∉ Finset.univ.image x} = 0 := by
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmeas : MeasurableSet ({a | a ∉ Finset.image x Finset.univ} : Set (Euc d)) :=
      (Finset.measurableSet _).compl
    rw [Measure.dirac_apply' _ hmeas]
    simp
  rw [empiricalMeasureRaw, smul_apply, smul_eq_mul, hzero, mul_zero]

/-- The empirical probability measure $\frac{1}{n}\sum_{i=1}^n \delta_{x_i}$ in
$\mathcal{P}_2(\mathbb{R}^d)$ for $n \ge 1$ particles $x_1, \dots, x_n \in \mathbb{R}^d$
(Section 3.3, line 356). -/
noncomputable def empiricalP2 {d n : ℕ} (hn : 0 < n) (x : Fin n → Euc d) : P2 d :=
  TauCeti.WassersteinSpace.mk ⟨empiricalMeasureRaw x, empiricalMeasureRaw_isProbabilityMeasure hn x⟩
    (empiricalMeasureRaw_hasFiniteMoment hn x)

@[simp]
theorem coe_empiricalP2 {d n : ℕ} (hn : 0 < n) (x : Fin n → Euc d) :
    ((empiricalP2 hn x : ProbabilityMeasure (Euc d)) : Measure (Euc d)) =
      ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac (x i) :=
  congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk
      ⟨empiricalMeasureRaw x, empiricalMeasureRaw_isProbabilityMeasure hn x⟩
      (empiricalMeasureRaw_hasFiniteMoment hn x))

theorem empiricalP2_singleton_ne_zero {d n : ℕ} (hn : 0 < n) (x : Fin n → Euc d) (i : Fin n) :
    (empiricalP2 hn x : Measure (Euc d)) {x i} ≠ 0 := by
  rw [coe_empiricalP2, smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)) ?_
  have h1 : (1 : ℝ≥0∞) ≤ (∑ j : Fin n, Measure.dirac (x j)) {x i} := by
    rw [sum_apply]
    calc (1 : ℝ≥0∞) = Measure.dirac (x i) {x i} := by simp
      _ ≤ ∑ j : Fin n, Measure.dirac (x j) {x i} :=
          Finset.single_le_sum (f := fun j ↦ Measure.dirac (x j) {x i})
            (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  exact (zero_lt_one.trans_le h1).ne'

theorem pushforwardP2_empiricalP2 {d n : ℕ} (hn : 0 < n) (x : Fin n → Euc d)
    (T : Lp (Euc d) 2 (empiricalP2 hn x : Measure (Euc d))) :
    pushforwardP2 (empiricalP2 hn x) T =
      empiricalP2 hn (fun i ↦ (T : Euc d → Euc d) (x i)) := by
  classical
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  have hcoe : (empiricalP2 hn x : Measure (Euc d)) = empiricalMeasureRaw x := coe_empiricalP2 hn x
  have hT : AEMeasurable (T : Euc d → Euc d) (empiricalP2 hn x : Measure (Euc d)) :=
    (Lp.aestronglyMeasurable T).aemeasurable
  let g : Euc d → Euc d := hT.mk (T : Euc d → Euc d)
  have hg_meas : Measurable g := hT.measurable_mk
  have hg_ae' : (T : Euc d → Euc d) =ᵐ[(empiricalP2 hn x : Measure (Euc d))] g := hT.ae_eq_mk
  have hg_eq : ∀ i : Fin n, g (x i) = (T : Euc d → Euc d) (x i) := fun i ↦
    (ae_eq_apply_of_measure_singleton_ne_zero hg_ae' (empiricalP2_singleton_ne_zero hn x i)).symm
  calc ((pushforwardP2 (empiricalP2 hn x) T : ProbabilityMeasure (Euc d)) : Measure (Euc d))
      = (empiricalP2 hn x : Measure (Euc d)).map T := coe_pushforwardP2 (empiricalP2 hn x) T
    _ = (empiricalP2 hn x : Measure (Euc d)).map g := Measure.map_congr hg_ae'
    _ = (empiricalMeasureRaw x).map g := by rw [hcoe]
    _ = ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac ((T : Euc d → Euc d) (x i)) := by
        refine Measure.ext fun s hs ↦ ?_
        rw [Measure.map_apply hg_meas hs]
        simp only [empiricalMeasureRaw, smul_apply, smul_eq_mul, sum_apply,
          Measure.dirac_apply' _ (hs.preimage hg_meas), Measure.dirac_apply' _ hs]
        refine congrArg ((n : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, Pi.one_apply,
          hg_eq]
    _ = ((empiricalP2 hn (fun i ↦ (T : Euc d → Euc d) (x i)) : ProbabilityMeasure (Euc d)) :
          Measure (Euc d)) := (coe_empiricalP2 hn _).symm

theorem wcccpInnerGDStep_ae_eq {d : ℕ} (Fp Fm : P2 d → ℝ) (μ : P2 d) (τ : ℝ)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    (wcccpInnerGDStep Fp Fm μ τ T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
      fun y ↦ (T : Euc d → Euc d) y -
        τ • ((wassersteinGrad Fp (pushforwardP2 μ T) : Euc d → Euc d) ((T : Euc d → Euc d) y) -
          (wassersteinGrad Fm μ : Euc d → Euc d) y) := by
  dsimp only [wcccpInnerGDStep]
  filter_upwards [Lp.coeFn_sub T
      (τ • (compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) - wassersteinGrad Fm μ)),
    Lp.coeFn_smul τ (compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) - wassersteinGrad Fm μ),
    Lp.coeFn_sub (compLp T (wassersteinGrad Fp (pushforwardP2 μ T))) (wassersteinGrad Fm μ),
    compLp_ae_eq T (wassersteinGrad Fp (pushforwardP2 μ T))] with y hsub1 hsmul hsub2 hcomp
  rw [hsub1, Pi.sub_apply, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply, hcomp, Function.comp_apply]

/-- **Particle representation of the inner gradient-descent step** (Section 3.3, Eq. (20)):
for an empirical measure $\mu_k = \frac{1}{n}\sum_{i=1}^n \delta_{x_i}$ and any $L^2(\mu_k)$
representative of $\tilde{T}_k^\ell$, setting $x_i^{k,\ell} = \tilde{T}_k^\ell(x_i)$ and
$\mu_k^\ell = (\tilde{T}_k^\ell)_\# \mu_k = \frac{1}{n}\sum_{i=1}^n \delta_{x_i^{k,\ell}}$, we have
$x_i^{k,\ell+1} = x_i^{k,\ell} - \tau \bigl(\nabla_{W_2}\mathcal{F}^+(\mu_k^\ell)(x_i^{k,\ell}) -
\nabla_{W_2}\mathcal{F}^-(\mu_k)(x_i)\bigr)$ for every $i \in \{1, \dots, n\}$. -/
theorem wcccpInnerGDStep_empirical {d n : ℕ} (hn : 0 < n) (Fp Fm : P2 d → ℝ)
    (x : Fin n → Euc d) (τ : ℝ)
    (T : Lp (Euc d) 2 (empiricalP2 hn x : Measure (Euc d))) (i : Fin n) :
    (wcccpInnerGDStep Fp Fm (empiricalP2 hn x) τ T : Euc d → Euc d) (x i) =
      (T : Euc d → Euc d) (x i) -
        τ • ((wassersteinGrad Fp
            (empiricalP2 hn (fun j ↦ (T : Euc d → Euc d) (x j))) : Euc d → Euc d)
            ((T : Euc d → Euc d) (x i)) -
          (wassersteinGrad Fm (empiricalP2 hn x) : Euc d → Euc d) (x i)) := by
  have h := ae_eq_apply_of_measure_singleton_ne_zero
    (wcccpInnerGDStep_ae_eq Fp Fm (empiricalP2 hn x) τ T)
    (empiricalP2_singleton_ne_zero hn x i)
  rwa [pushforwardP2_empiricalP2 hn x T] at h

/-! ### 6. Connection with Wasserstein Proximal Gradient Algorithm (Proposition 6) -/

/-- The JKO proximal subproblem objective on $\mathcal{P}_2(\mathbb{R}^d)$ in Eq. (21):
$\eta \mapsto \frac{1}{2\tau} W_2^2(\eta, \nu) + \mathcal{F}^+(\eta)$. -/
noncomputable def jkoObj {d : ℕ} (Fp : P2 d → ℝ) (τ : ℝ) (ν η : P2 d) : ℝ :=
  (1 / (2 * τ)) * dist η ν ^ 2 + Fp η

/-- The single-step WCCCP + quadratic regularization objective on $L^2(\mu)$ in Eq. (22):
$\tilde{T} \mapsto \mathcal{F}^+(\tilde{T}_\# \mu) -
\langle \nabla_{W_2}\mathcal{F}^-(\mu), \tilde{T} - \mathrm{id}\rangle_{L^2(\mu)} +
\frac{1}{2\tau} \|\tilde{T} - \mathrm{id}\|_{L^2(\mu)}^2$. -/
noncomputable def luuSubObj {d : ℕ} (Fp Fm : P2 d → ℝ) (τ : ℝ) (μ : P2 d)
    (Ttilde : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  Fp (pushforwardP2 μ Ttilde) - inner ℝ (wassersteinGrad Fm μ) (Ttilde - idLp μ) +
    (1 / (2 * τ)) * ‖Ttilde - idLp μ‖ ^ 2

private lemma exists_optimal_transportMap_Lp {d : ℕ} {ν : P2 d} (hν : ν ∈ P2Ac d) (η : P2 d) :
    ∃ T : Lp (Euc d) 2 (ν : Measure (Euc d)),
      pushforwardP2 ν T = η ∧ ‖T - idLp ν‖ ^ 2 = dist η ν ^ 2 := by
  have hfin : TauCeti.transportCost
      (fun z : Euc d × Euc d ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (ν : Measure (Euc d)) (η : Measure (Euc d)) ≠ ∞ :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν η
  obtain ⟨u, -, -, -, -, hkot, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (mem_P2Ac_iff.mp hν) hfin
  set Tfun : Euc d → Euc d := ∇ fun x ↦ (u x).toReal
  have hlaw : ProbabilityTheory.HasLaw Tfun (η : Measure (Euc d)) (ν : Measure (Euc d)) :=
    hkot.toHasLaw
  have hT_mem : MemLp Tfun 2 (ν : Measure (Euc d)) := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp ?_
    rw [hlaw.map_eq]
    exact η.hasFiniteMoment.memLp_id
  let TLp : Lp (Euc d) 2 (ν : Measure (Euc d)) := hT_mem.toLp Tfun
  have hpush : pushforwardP2 ν TLp = η := by
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_pushforwardP2, Measure.map_congr hT_mem.coeFn_toLp, hlaw.map_eq]
  have hopt_half :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hlaw
      (TauCeti.continuous_ofReal_norm_sub_sq_div_two (F := Euc d)).measurable.aemeasurable).1
      hkot
  have hopt := TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half
  have hd_sq : dist ν η ^ 2 =
      ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂TauCeti.graphPlan Tfun (ν : Measure (Euc d)) :=
    TauCeti.WassersteinSpace.dist_sq_eq_integral hopt
  have hnorm_sq : ‖TLp - idLp ν‖ ^ 2 = dist η ν ^ 2 := by
    have hTfun_meas : Measurable Tfun := TauCeti.measurable_gradient fun x ↦ (u x).toReal
    have hint_map : ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂
        Measure.map (fun x ↦ (x, Tfun x)) (ν : Measure (Euc d)) =
        ∫ x : Euc d, ‖x - Tfun x‖ ^ 2 ∂(ν : Measure (Euc d)) :=
      integral_map (measurable_id.prodMk hTfun_meas).aemeasurable
        (by fun_prop : Continuous fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable
    rw [dist_comm, hd_sq, TauCeti.graphPlan_def, hint_map, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub TLp (idLp ν), hT_mem.coeFn_toLp, idLp_ae_eq ν] with x hx hT_x hid
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hT_x, hid, id_eq, norm_sub_rev]
  exact ⟨TLp, hpush, hnorm_sq⟩

private lemma dist_pushforwardP2_sq_le_norm_sub_sq {d : ℕ} (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    dist (pushforwardP2 μ T) (pushforwardP2 μ S) ^ 2 ≤ ‖T - S‖ ^ 2 := by
  exact pow_le_pow_left₀ dist_nonneg (dist_pushforwardP2_le μ T S) 2

/-- **Proposition 6 (`\label{prop:scheme_luu}` — Equivalence with the Wasserstein Proximal
Gradient / Forward-Backward Scheme of Luu et al.)**: let $\tau > 0$ and
$\nu_{k+1} = (\mathrm{id} + \tau \nabla_{W_2}\mathcal{F}^-(\mu_k))_\# \mu_k$. Whenever
$\nu_{k+1} \in \mathcal{P}_{\mathrm{ac}}(\mathbb{R}^d)$, a measure
$\mu_{k+1} \in \mathcal{P}_2(\mathbb{R}^d)$ solves the JKO proximal step (Eq. (21)) if and only if
$\mu_{k+1} = (\tilde{T}_{k+1})_\# \mu_k$ for a minimizer $\tilde{T}_{k+1} \in L^2(\mu_k)$ of the
quadratically regularized WCCCP subproblem (Eq. (22)). -/
theorem prop_scheme_luu {d : ℕ} (Fp Fm : P2 d → ℝ) {τ : ℝ} (hτ : 0 < τ) (μ : P2 d)
    (hν_ac : pushforwardP2 μ (idLp μ + τ • wassersteinGrad Fm μ) ∈ P2Ac d)
    (μNext : P2 d) :
    IsMinOn (jkoObj Fp τ (pushforwardP2 μ (idLp μ + τ • wassersteinGrad Fm μ))) Set.univ μNext ↔
      ∃ Ttilde : Lp (Euc d) 2 (μ : Measure (Euc d)),
        IsMinOn (luuSubObj Fp Fm τ μ) Set.univ Ttilde ∧ μNext = pushforwardP2 μ Ttilde := by
  let S : Lp (Euc d) 2 (μ : Measure (Euc d)) := idLp μ + τ • wassersteinGrad Fm μ
  let ν : P2 d := pushforwardP2 μ S
  let c₀ : ℝ := (τ / 2) * ‖wassersteinGrad Fm μ‖ ^ 2
  have hluu_eq : ∀ U : Lp (Euc d) 2 (μ : Measure (Euc d)),
      luuSubObj Fp Fm τ μ U + c₀ = Fp (pushforwardP2 μ U) + (1 / (2 * τ)) * ‖U - S‖ ^ 2 :=
    fun U ↦ by
      have hUS : U - S = (U - idLp μ) - τ • wassersteinGrad Fm μ := by
        simp only [S]; abel
      have hsq : ‖U - S‖ ^ 2 = ‖U - idLp μ‖ ^ 2 -
          2 * τ * inner ℝ (wassersteinGrad Fm μ) (U - idLp μ) +
          τ ^ 2 * ‖wassersteinGrad Fm μ‖ ^ 2 := by
        rw [hUS, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ.le,
          inner_smul_right, real_inner_comm (U - idLp μ) (wassersteinGrad Fm μ)]
        ring
      simp only [luuSubObj, c₀, hsq]
      field_simp
      ring
  have hcomp_id : compLp S (idLp ν) = S := by
    ext1
    have hid : ∀ᵐ y ∂((μ : Measure (Euc d)).map S),
        (idLp ν : Euc d → Euc d) y = id y := by
      have hcoe : (ν : Measure (Euc d)) = (μ : Measure (Euc d)).map S := coe_pushforwardP2 μ S
      rw [← hcoe]; exact idLp_ae_eq ν
    filter_upwards [compLp_ae_eq S (idLp ν),
      ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hid] with x hx hid_x
    rw [hx, Function.comp_apply, hid_x, id_eq]
  have hcomp_push : ∀ T : Lp (Euc d) 2 (ν : Measure (Euc d)),
      pushforwardP2 μ (compLp S T) = pushforwardP2 ν T := fun T ↦ by
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    have hcoe_nu : (ν : Measure (Euc d)) = (μ : Measure (Euc d)).map S := coe_pushforwardP2 μ S
    let gS : Euc d → Euc d := (Lp.aestronglyMeasurable S).aemeasurable.mk S
    have hgS_meas : Measurable gS := (Lp.aestronglyMeasurable S).aemeasurable.measurable_mk
    have hgS_ae : (S : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] gS :=
      (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk
    let gT : Euc d → Euc d := (Lp.aestronglyMeasurable T).aemeasurable.mk T
    have hgT_meas : Measurable gT := (Lp.aestronglyMeasurable T).aemeasurable.measurable_mk
    have hgT_ae : (T : Euc d → Euc d) =ᵐ[(ν : Measure (Euc d))] gT :=
      (Lp.aestronglyMeasurable T).aemeasurable.ae_eq_mk
    have hcomp_ae : (compLp S T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] gT ∘ gS := by
      have hgT_ae_map : (T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d)).map S] gT := by
        simpa only [hcoe_nu] using hgT_ae
      filter_upwards [compLp_ae_eq S T,
        ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hgT_ae_map, hgS_ae] with x hx h1 h2
      rw [hx, Function.comp_apply, h1, Function.comp_apply, h2]
    rw [coe_pushforwardP2, coe_pushforwardP2, Measure.map_congr hcomp_ae,
      ← Measure.map_map hgT_meas hgS_meas, ← Measure.map_congr hgS_ae, ← hcoe_nu,
      Measure.map_congr hgT_ae]
  have hcomp_norm : ∀ T : Lp (Euc d) 2 (ν : Measure (Euc d)),
      ‖compLp S T - S‖ ^ 2 = ‖T - idLp ν‖ ^ 2 := fun T ↦ by
    calc ‖compLp S T - S‖ ^ 2
        = ‖compLp S T - compLp S (idLp ν)‖ ^ 2 := by rw [hcomp_id]
      _ = ‖compLp S (T - idLp ν)‖ ^ 2 := by rw [compLp_sub]
      _ = ‖T - idLp ν‖ ^ 2 := by rw [norm_compLp]
  have hpush_S : pushforwardP2 μ S = ν := rfl
  constructor
  · intro hjko
    obtain ⟨Topt, hTopt_push, hTopt_norm⟩ := exists_optimal_transportMap_Lp hν_ac μNext
    let Ttilde : Lp (Euc d) 2 (μ : Measure (Euc d)) := compLp S Topt
    refine ⟨Ttilde, fun U _ ↦ ?_, (hcomp_push Topt).trans hTopt_push |>.symm⟩
    obtain ⟨TU, hTU_push, hTU_norm⟩ :=
      exists_optimal_transportMap_Lp hν_ac (pushforwardP2 μ U)
    have h1 : luuSubObj Fp Fm τ μ Ttilde + c₀ = jkoObj Fp τ ν μNext := by
      rw [hluu_eq, hcomp_push, hcomp_norm, hTopt_push, hTopt_norm, jkoObj]
      ring
    have h2 : jkoObj Fp τ ν μNext ≤ jkoObj Fp τ ν (pushforwardP2 μ U) :=
      hjko (Set.mem_univ _)
    have h3 : jkoObj Fp τ ν (pushforwardP2 μ U) ≤ luuSubObj Fp Fm τ μ U + c₀ := by
      rw [jkoObj, hluu_eq, ← hpush_S]
      have hd : dist (pushforwardP2 μ U) (pushforwardP2 μ S) ^ 2 ≤ ‖U - S‖ ^ 2 :=
        dist_pushforwardP2_sq_le_norm_sub_sq μ U S
      have hpos : 0 ≤ 1 / (2 * τ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hd hpos]
    exact (add_le_add_iff_right c₀).mp (h1.trans_le (h2.trans h3))
  · rintro ⟨Ttilde, hmin, rfl⟩ η _
    obtain ⟨Tη, hTη_push, hTη_norm⟩ := exists_optimal_transportMap_Lp hν_ac η
    have h1 : jkoObj Fp τ ν (pushforwardP2 μ Ttilde) ≤ luuSubObj Fp Fm τ μ Ttilde + c₀ := by
      rw [jkoObj, hluu_eq, ← hpush_S]
      have hd : dist (pushforwardP2 μ Ttilde) (pushforwardP2 μ S) ^ 2 ≤ ‖Ttilde - S‖ ^ 2 :=
        dist_pushforwardP2_sq_le_norm_sub_sq μ Ttilde S
      have hpos : 0 ≤ 1 / (2 * τ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hd hpos]
    have h2 : luuSubObj Fp Fm τ μ Ttilde + c₀ ≤
        luuSubObj Fp Fm τ μ (compLp S Tη) + c₀ :=
      (add_le_add_iff_right c₀).mpr (hmin (Set.mem_univ _))
    have h3 : luuSubObj Fp Fm τ μ (compLp S Tη) + c₀ = jkoObj Fp τ ν η := by
      rw [hluu_eq, hcomp_push, hcomp_norm, hTη_push, hTη_norm, jkoObj]
      ring
    exact (h1.trans h2).trans_eq h3

/-! ### 7. Relative Convexity and Smoothness Rates (Appendix A, Propositions A.1 & A.2) -/

/-- The geometric convergence factor in Appendix A, Eq. (27):
$\frac{(1 - \alpha)^k}{\sum_{j=0}^{k-1} (1 - \alpha)^j}$, which equals
$\frac{\alpha}{(1 - \alpha)^{-k} - 1}$ for $\alpha \in (0, 1)$ and $1/k$ at $\alpha = 0$. -/
noncomputable def mirrorDescentRateFactor (α : ℝ) (k : ℕ) : ℝ :=
  (1 - α) ^ k / (∑ j ∈ Finset.range k, (1 - α) ^ j)

private lemma sum_geom_pos {α : ℝ} (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ j ∈ Finset.range k, (1 - α) ^ j := by
  have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.2 hk
  have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ (1 - α) ^ j := fun j _ ↦ pow_nonneg (by linarith) j
  calc (0 : ℝ) < (1 - α) ^ 0 := by norm_num
    _ ≤ ∑ j ∈ Finset.range k, (1 - α) ^ j :=
        Finset.single_le_sum hnonneg h0_mem

theorem mirrorDescentRateFactor_eq_formula {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    mirrorDescentRateFactor α k = α / ((1 - α) ^ (-(k : ℤ)) - 1) := by
  by_cases hk : k = 0
  · subst hk; simp [mirrorDescentRateFactor]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have h1α : 1 - α ≠ 0 := by linarith
    have hgeom : α * (∑ j ∈ Finset.range k, (1 - α) ^ j) = 1 - (1 - α) ^ k := by
      have h := geom_sum_mul (1 - α) k
      linarith
    have hpow_ne : (1 - α) ^ k ≠ 0 := pow_ne_zero k h1α
    have hsum_ne : (∑ j ∈ Finset.range k, (1 - α) ^ j) ≠ 0 := (sum_geom_pos hα1.le hk1).ne'
    have hz : (1 - α) ^ (-(k : ℤ)) = ((1 - α) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hden_ne : (1 - α) ^ (-(k : ℤ)) - 1 ≠ 0 := by
      rw [hz]
      intro heq
      have hinv : ((1 - α) ^ k)⁻¹ = 1 := sub_eq_zero.mp heq
      have h1 : (1 - α) ^ k = 1 := inv_eq_one.mp hinv
      rw [h1] at hgeom
      have h0 : α * ∑ j ∈ Finset.range k, (1 - α) ^ j = 0 := by linarith
      exact hsum_ne ((mul_eq_zero.mp h0).resolve_left hα0.ne')
    rw [mirrorDescentRateFactor, div_eq_div_iff hsum_ne hden_ne, hz]
    calc (1 - α) ^ k * (((1 - α) ^ k)⁻¹ - 1)
        = (1 - α) ^ k * ((1 - α) ^ k)⁻¹ - (1 - α) ^ k := by ring
      _ = 1 - (1 - α) ^ k := by rw [mul_inv_cancel₀ hpow_ne]
      _ = α * ∑ j ∈ Finset.range k, (1 - α) ^ j := hgeom.symm

theorem mirrorDescentRateFactor_le_sublinear {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    mirrorDescentRateFactor α k ≤ (1 - α) / k := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hsum_pos := sum_geom_pos hα1 hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hsum_ge : (k : ℝ) * (1 - α) ^ (k - 1) ≤ ∑ j ∈ Finset.range k, (1 - α) ^ j := by
    calc (k : ℝ) * (1 - α) ^ (k - 1)
        = ∑ _j ∈ Finset.range k, (1 - α) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k, (1 - α) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.1 hj)
          rcases eq_or_lt_of_le h1α with hzero | hpos
          · rw [← hzero]
            by_cases hk1 : k - 1 = 0
            · have hj0 : j = 0 := by omega
              simp [hj0, hk1]
            · simp [zero_pow hk1]
          · exact pow_le_pow_of_le_one h1α (by linarith) hj_le
  rw [mirrorDescentRateFactor, div_le_div_iff₀ hsum_pos hk_pos]
  have hpow_split : (1 - α) ^ k = (1 - α) * (1 - α) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  calc (1 - α) ^ k * k
      = (1 - α) * ((k : ℝ) * (1 - α) ^ (k - 1)) := by rw [hpow_split]; ring
    _ ≤ (1 - α) * ∑ j ∈ Finset.range k, (1 - α) ^ j :=
        mul_le_mul_of_nonneg_left hsum_ge h1α

private lemma compLp_idLp_wassersteinGrad {d : ℕ} (F : P2 d → ℝ) (μ : P2 d) :
    compLp (idLp μ) (wassersteinGrad F (pushforwardP2 μ (idLp μ))) = wassersteinGrad F μ := by
  ext1
  have hcongr : (wassersteinGrad F (pushforwardP2 μ (idLp μ)) : Euc d → Euc d) =
      (wassersteinGrad F μ : Euc d → Euc d) := by
    rw [pushforwardP2_idLp]
  filter_upwards [compLp_idLp μ (wassersteinGrad F (pushforwardP2 μ (idLp μ)))] with x hx
  rw [hx, hcongr]

/-- **Proposition A.1 (`appendix.tex`, lines 37–47 — Mirror Descent Convergence for WCCCP)**:
let $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$ with $\mathcal{F}^+, \mathcal{F}^-$ totally
convex and W-differentiable, $0 \le \alpha \le \beta \le 1$, and $(\mu_k)_{k \ge 0},
(T_{k+1})_{k \ge 1}$ WCCCP iterates. Suppose for each $k \ge 0$ there is a Bregman optimal map
$T^{\mu_k, \nu} \in L^2(\mu_k)$ from $\mu_k$ to $\nu$ for $\mathcal{F}^+$
(`IsBregmanOptimalMap Fp (μSeq k) ν (T_nu k)`), $\mathcal{F}$ is $\beta$-smooth relative to
$\mathcal{F}^+$ along $T_{k+1}$ and $\mathrm{id}$, and $\mathcal{F}$ is $\alpha$-convex relative
to $\mathcal{F}^+$ along $T^{\mu_k, \nu}$ and $\mathrm{id}$. Then:
1. For all $k \ge 1$ (Eq. (27)):
   $\mathcal{F}(\mu_k) - \mathcal{F}(\nu) \le
   \frac{(1 - \alpha)^k}{\sum_{j=0}^{k-1} (1 - \alpha)^j} \mathcal{W}_{\mathcal{F}^+}(\nu, \mu_0)
   \le \frac{1 - \alpha}{k} \mathcal{W}_{\mathcal{F}^+}(\nu, \mu_0)$
   (where the middle factor equals $\frac{\alpha}{(1 - \alpha)^{-k} - 1}$ for $\alpha \in (0, 1)$);
2. If $\nu = \mu^*$ minimizes $\mathcal{F}$ (Eq. (28)), then for all $k \ge 0$:
   $\mathcal{W}_{\mathcal{F}^+}(\mu^*, \mu_k) \le
   (1 - \alpha)^k \mathcal{W}_{\mathcal{F}^+}(\mu^*, \mu_0)$. -/
theorem prop_cv_mirror_descent_wcccp {d : ℕ} {F Fp Fm : P2 d → ℝ} {α β : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    {ν : P2 d} {T_nu : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hF : ∀ μ', F μ' = Fp μ' - Fm μ')
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFp_step : ∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFp_id : ∀ k, HasLiftedGradAt Fp (μSeq k) (idLp (μSeq k)))
    (hFm_diff : ∀ k, IsWDifferentiableAt Fm (μSeq k))
    (hFp_conv : IsTotallyConvex 0 Fp) (hFm_conv : IsTotallyConvex 0 Fm)
    (hT_nu : ∀ k, IsBregmanOptimalMap Fp (μSeq k) ν (T_nu k))
    (hsmooth : ∀ k, IsRelativelySmoothAlong β F Fp (μSeq k) (TSeq k) (idLp (μSeq k)))
    (hconv : ∀ k, IsRelativelyConvexAlong α F Fp (μSeq k) (T_nu k) (idLp (μSeq k))) :
    (∀ k ≥ 1,
      F (μSeq k) - F ν ≤ mirrorDescentRateFactor α k * bregmanWassersteinDist Fp ν (μSeq 0) ∧
        mirrorDescentRateFactor α k * bregmanWassersteinDist Fp ν (μSeq 0) ≤
          ((1 - α) / k) * bregmanWassersteinDist Fp ν (μSeq 0)) ∧
      ((∀ μ', F ν ≤ F μ') → ∀ k : ℕ,
        bregmanWassersteinDist Fp ν (μSeq k) ≤
          (1 - α) ^ k * bregmanWassersteinDist Fp ν (μSeq 0)) := by
  have hF_eq : F = fun μ' ↦ Fp μ' - Fm μ' := funext hF
  have hW_nonneg : ∀ k, 0 ≤ bregmanWassersteinDist Fp ν (μSeq k) := fun k ↦ by
    rw [(hT_nu k).dist_eq]
    simpa using (isTotallyConvex_iff.mp hFp_conv) (μSeq k) (T_nu k) (idLp (μSeq k))
  have honestep : ∀ k : ℕ,
      (F (μSeq (k + 1)) - F ν) + bregmanWassersteinDist Fp ν (μSeq (k + 1)) ≤
        (1 - α) * bregmanWassersteinDist Fp ν (μSeq k) := fun k ↦ by
    have hsm := hsmooth k
    have hcv := hconv k
    rw [isRelativelySmoothAlong_iff, wassersteinBregmanDiv_idLp, wassersteinBregmanDiv_idLp,
      ← (hseq k).2] at hsm
    rw [isRelativelyConvexAlong_iff, wassersteinBregmanDiv_idLp, wassersteinBregmanDiv_idLp,
      (hT_nu k).pushforward_eq] at hcv
    have hFp_breg_nonneg : 0 ≤ wassersteinBregmanDiv Fp (μSeq k) (TSeq k) (idLp (μSeq k)) := by
      simpa using (isTotallyConvex_iff.mp hFp_conv) (μSeq k) (TSeq k) (idLp (μSeq k))
    have hβ_le : β * wassersteinBregmanDiv Fp (μSeq k) (TSeq k) (idLp (μSeq k)) ≤
        wassersteinBregmanDiv Fp (μSeq k) (TSeq k) (idLp (μSeq k)) :=
      mul_le_of_le_one_left hFp_breg_nonneg hβ1
    have h3pt := wassersteinBregmanDiv_three_point Fp (μSeq k) (TSeq k) (T_nu k) (idLp (μSeq k))
    have hFp_diff_k : IsWDifferentiableAt Fp (μSeq k) := by
      simpa only [pushforwardP2_idLp] using (hasLiftedGradAt_iff.mp (hFp_id k)).1
    have hfoc : compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
        wassersteinGrad Fp (μSeq k) = -wassersteinGrad F (μSeq k) := by
      rw [hF_eq, wassersteinGrad_sub hFp_diff_k (hFm_diff k), wcccpStep_foc (hseq k) (hFp_step k)]
      abel
    rw [compLp_idLp_wassersteinGrad, hfoc, inner_neg_left] at h3pt
    have hW_next : bregmanWassersteinDist Fp ν (μSeq (k + 1)) ≤
        wassersteinBregmanDiv Fp (μSeq k) (T_nu k) (TSeq k) := by
      rw [← (hT_nu k).pushforward_eq, (hseq k).2]
      exact bregmanWassersteinDist_le_wassersteinBregmanDiv Fp (μSeq k) (T_nu k) (TSeq k)
    have hW_curr : bregmanWassersteinDist Fp ν (μSeq k) =
        wassersteinBregmanDiv Fp (μSeq k) (T_nu k) (idLp (μSeq k)) := (hT_nu k).dist_eq
    have hinner_diff : inner ℝ (wassersteinGrad F (μSeq k)) (T_nu k - TSeq k) =
        inner ℝ (wassersteinGrad F (μSeq k)) (T_nu k - idLp (μSeq k)) -
          inner ℝ (wassersteinGrad F (μSeq k)) (TSeq k - idLp (μSeq k)) := by
      rw [← inner_sub_right]; congr 1; abel
    rw [wassersteinBregmanDiv_idLp, ← (hseq k).2] at hβ_le
    rw [wassersteinBregmanDiv_idLp, (hT_nu k).pushforward_eq] at h3pt
    rw [wassersteinBregmanDiv_idLp, ← (hseq k).2] at h3pt
    rw [hW_curr, wassersteinBregmanDiv_idLp, (hT_nu k).pushforward_eq]
    linarith [hsm, hβ_le, hcv, h3pt, hW_next, hinner_diff]
  have hmin_bound : (∀ μ', F ν ≤ F μ') → ∀ k : ℕ,
      bregmanWassersteinDist Fp ν (μSeq k) ≤
        (1 - α) ^ k * bregmanWassersteinDist Fp ν (μSeq 0) := by
    intro hmin k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := honestep k
      have h2 : 0 ≤ F (μSeq (k + 1)) - F ν := sub_nonneg.2 (hmin _)
      calc bregmanWassersteinDist Fp ν (μSeq (k + 1))
          ≤ (1 - α) * bregmanWassersteinDist Fp ν (μSeq k) := by linarith
        _ ≤ (1 - α) * ((1 - α) ^ k * bregmanWassersteinDist Fp ν (μSeq 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - α) ^ (k + 1) * bregmanWassersteinDist Fp ν (μSeq 0) := by ring
  have hmono : ∀ j k, j ≤ k → F (μSeq k) ≤ F (μSeq j) := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hm_conv : 0 ≤ wassersteinBregmanDiv Fm (μSeq m) (TSeq m) (idLp (μSeq m)) := by
        simpa using (isTotallyConvex_iff.mp hFm_conv) (μSeq m) (TSeq m) (idLp (μSeq m))
      exact (wcccp_monotone hF (hseq m) hm_conv).trans ih
  refine ⟨fun k hk ↦ ?_, hmin_bound⟩
  have h1α : 0 ≤ 1 - α := by linarith [hαβ.trans hβ1]
  have htele : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * (F (μSeq (j + 1)) - F ν)) +
        bregmanWassersteinDist Fp ν (μSeq m) ≤
        (1 - α) ^ m * bregmanWassersteinDist Fp ν (μSeq 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ j ∈ Finset.range m, (1 - α) ^ (m + 1 - 1 - j) * (F (μSeq (j + 1)) - F ν) =
          (1 - α) * ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * (F (μSeq (j + 1)) - F ν) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.1 hj
        have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']; ring
      have hlast : m + 1 - 1 - m = 0 := by omega
      rw [hsplit, hlast, pow_zero, one_mul]
      have hstep_m := honestep m
      have hih_mul := mul_le_mul_of_nonneg_left ih h1α
      calc (1 - α) * (∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * (F (μSeq (j + 1)) - F ν)) +
            (F (μSeq (m + 1)) - F ν) + bregmanWassersteinDist Fp ν (μSeq (m + 1))
          ≤ (1 - α) * ((1 - α) ^ m * bregmanWassersteinDist Fp ν (μSeq 0) -
              bregmanWassersteinDist Fp ν (μSeq m)) +
            (1 - α) * bregmanWassersteinDist Fp ν (μSeq m) := by linarith
        _ = (1 - α) ^ (m + 1) * bregmanWassersteinDist Fp ν (μSeq 0) := by ring
  have hsum_reindex : ∑ j ∈ Finset.range k, (1 - α) ^ (k - 1 - j) =
      ∑ j ∈ Finset.range k, (1 - α) ^ j := by
    refine Finset.sum_bij (fun j _ ↦ k - 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hj ⊢; omega
    · rw [Finset.mem_range] at hj₁ hj₂; omega
    · refine ⟨k - 1 - j, ?_, ?_⟩
      · rw [Finset.mem_range] at hj ⊢; omega
      · rw [Finset.mem_range] at hj; omega
  have hlhs : (∑ j ∈ Finset.range k, (1 - α) ^ j) * (F (μSeq k) - F ν) ≤
      ∑ j ∈ Finset.range k, (1 - α) ^ (k - 1 - j) * (F (μSeq (j + 1)) - F ν) := by
    rw [← hsum_reindex, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono (j + 1) k hj_lt) _)
      (pow_nonneg h1α _)
  have hsum_pos := sum_geom_pos (hαβ.trans hβ1) hk
  have hrate1 : F (μSeq k) - F ν ≤
      mirrorDescentRateFactor α k * bregmanWassersteinDist Fp ν (μSeq 0) := by
    rw [mirrorDescentRateFactor, div_mul_eq_mul_div, le_div_iff₀ hsum_pos, mul_comm]
    linarith [htele k, hlhs, hW_nonneg k]
  refine ⟨hrate1, mul_le_mul_of_nonneg_right
    (mirrorDescentRateFactor_le_sublinear hα0 (hαβ.trans hβ1) hk) (hW_nonneg 0)⟩

/-- **Proposition A.2 (`\label{theorem:cv_dca_bpp_v3}` — Linear Convergence via Bregman Proximal
Descent)**: let $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$ with $\mathcal{F}^+, \mathcal{F}^-$
W-differentiable and $\mathcal{F}^-$ totally convex, let $\mu^* \in \mathcal{P}_2(\mathbb{R}^d)$
minimize $\mathcal{F}$, and let $\alpha \ge 0$. Suppose for each $k \ge 0$ there is a Bregman
optimal map $T_k^* \in L^2(\mu_k)$ from $\mu_k$ to $\mu^*$ for $\mathcal{F}^-$
(`IsBregmanOptimalMap Fm (μSeq k) μStar (T_star k)`) and $\mathcal{F}$ is $\alpha$-convex relative
to $\mathcal{F}^-$ along $T_k^*$ and $T_{k+1}$. Then for all $k \ge 0$ (Eq. (29)):
$\mathcal{W}_{\mathcal{F}^-}(\mu^*, \mu_k) \le \bigl(\frac{1}{1+\alpha}\bigr)^k
\mathcal{W}_{\mathcal{F}^-}(\mu^*, \mu_0)$ and
$\mathcal{F}(\mu_{k+1}) - \mathcal{F}(\mu^*) \le \bigl(\frac{1}{1+\alpha}\bigr)^k
\mathcal{W}_{\mathcal{F}^-}(\mu^*, \mu_0)$. -/
theorem theorem_cv_dca_bpp_v3 {d : ℕ} {F Fp Fm : P2 d → ℝ} {α : ℝ} {μStar : P2 d}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    {T_star : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hα : 0 ≤ α) (hmin : ∀ ν, F μStar ≤ F ν)
    (hF : ∀ ν, F ν = Fp ν - Fm ν) (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFp_step : ∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFm_diff : ∀ k, IsWDifferentiableAt Fm (μSeq k))
    (hFm_conv : IsTotallyConvex 0 Fm)
    (hT_star : ∀ k, IsBregmanOptimalMap Fm (μSeq k) μStar (T_star k))
    (hconv : ∀ k, IsRelativelyConvexAlong α F Fm (μSeq k) (T_star k) (TSeq k)) :
    ∀ k : ℕ,
      bregmanWassersteinDist Fm μStar (μSeq k) ≤
          (1 / (1 + α)) ^ k * bregmanWassersteinDist Fm μStar (μSeq 0) ∧
        F (μSeq (k + 1)) - F μStar ≤
          (1 / (1 + α)) ^ k * bregmanWassersteinDist Fm μStar (μSeq 0) := by
  have hF_eq : F = fun ν ↦ Fp ν - Fm ν := funext hF
  have h1α_pos : 0 < 1 + α := by linarith
  have honestep_W : ∀ k : ℕ,
      bregmanWassersteinDist Fm μStar (μSeq (k + 1)) ≤
        (1 / (1 + α)) * bregmanWassersteinDist Fm μStar (μSeq k) := fun k ↦ by
    have hcv := hconv k
    rw [isRelativelyConvexAlong_iff, wassersteinBregmanDiv_def F, wassersteinBregmanDiv_def Fm,
      (hT_star k).pushforward_eq] at hcv
    have hFm_next : IsWDifferentiableAt Fm (pushforwardP2 (μSeq k) (TSeq k)) :=
      (hseq k).2 ▸ hFm_diff (k + 1)
    have hgrad_next : compLp (TSeq k) (wassersteinGrad F (pushforwardP2 (μSeq k) (TSeq k))) =
        -(compLp (TSeq k) (wassersteinGrad Fm (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fm (μSeq k)) := by
      rw [hF_eq, wassersteinGrad_sub (hasLiftedGradAt_iff.mp (hFp_step k)).1 hFm_next,
        compLp_sub, wcccpStep_foc (hseq k) (hFp_step k)]
      abel
    have hdiv_eq : wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k) =
        Fm μStar - Fm (pushforwardP2 (μSeq k) (TSeq k)) -
          inner ℝ (compLp (TSeq k) (wassersteinGrad Fm (pushforwardP2 (μSeq k) (TSeq k))))
            (T_star k - TSeq k) := by
      rw [wassersteinBregmanDiv_def Fm, (hT_star k).pushforward_eq]
    have hF_push : F (pushforwardP2 (μSeq k) (TSeq k)) = F (μSeq (k + 1)) :=
      congrArg F (hseq k).2.symm
    have hF_le : F μStar - F (μSeq (k + 1)) ≤ 0 := sub_nonpos.2 (hmin _)
    rw [← hdiv_eq, hgrad_next, inner_neg_left, hF_push] at hcv
    have hinner_ge : α * wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k) ≤
        inner ℝ (compLp (TSeq k) (wassersteinGrad Fm (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fm (μSeq k)) (T_star k - TSeq k) := by linarith
    have h3pt := wassersteinBregmanDiv_three_point Fm (μSeq k) (TSeq k) (T_star k) (idLp (μSeq k))
    rw [compLp_idLp_wassersteinGrad] at h3pt
    have hFm_step_nonneg : 0 ≤ wassersteinBregmanDiv Fm (μSeq k) (TSeq k) (idLp (μSeq k)) := by
      simpa using (isTotallyConvex_iff.mp hFm_conv) (μSeq k) (TSeq k) (idLp (μSeq k))
    have hW_curr : bregmanWassersteinDist Fm μStar (μSeq k) =
        wassersteinBregmanDiv Fm (μSeq k) (T_star k) (idLp (μSeq k)) := (hT_star k).dist_eq
    have hW_next : bregmanWassersteinDist Fm μStar (μSeq (k + 1)) ≤
        wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k) := by
      rw [← (hT_star k).pushforward_eq, (hseq k).2]
      exact bregmanWassersteinDist_le_wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k)
    have hkey : (1 + α) * wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k) ≤
        bregmanWassersteinDist Fm μStar (μSeq k) := by
      rw [hW_curr]
      linarith [hinner_ge, h3pt, hFm_step_nonneg]
    calc bregmanWassersteinDist Fm μStar (μSeq (k + 1))
        ≤ wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k) := hW_next
      _ = (1 / (1 + α)) * ((1 + α) * wassersteinBregmanDiv Fm (μSeq k) (T_star k) (TSeq k)) := by
          field_simp
      _ ≤ (1 / (1 + α)) * bregmanWassersteinDist Fm μStar (μSeq k) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
  have hW_rate : ∀ k : ℕ, bregmanWassersteinDist Fm μStar (μSeq k) ≤
      (1 / (1 + α)) ^ k * bregmanWassersteinDist Fm μStar (μSeq 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc bregmanWassersteinDist Fm μStar (μSeq (k + 1))
          ≤ (1 / (1 + α)) * bregmanWassersteinDist Fm μStar (μSeq k) := honestep_W k
        _ ≤ (1 / (1 + α)) * ((1 / (1 + α)) ^ k * bregmanWassersteinDist Fm μStar (μSeq 0)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / (1 + α)) ^ (k + 1) * bregmanWassersteinDist Fm μStar (μSeq 0) := by ring
  intro k
  refine ⟨hW_rate k, ?_⟩
  have hbreg_min := (wcccpStep_iff_bregProx hF (TSeq k)).mp (hseq k)
  have hopt_le : bregProxObj F Fm (μSeq k) (TSeq k) ≤ bregProxObj F Fm (μSeq k) (T_star k) :=
    hbreg_min.1 (Set.mem_univ _)
  simp only [bregProxObj, ← (hseq k).2, (hT_star k).pushforward_eq,
    ← (hT_star k).dist_eq] at hopt_le
  have hFm_step_nonneg : 0 ≤ wassersteinBregmanDiv Fm (μSeq k) (TSeq k) (idLp (μSeq k)) := by
    simpa using (isTotallyConvex_iff.mp hFm_conv) (μSeq k) (TSeq k) (idLp (μSeq k))
  linarith [hW_rate k]

/-! ### 8. Wasserstein DC Polyak–Łojasiewicz Inequality (Appendix B, Definition B.1 & Prop. B.1) -/

/-- **Definition B.1 (`\label{def:PL_oiko}` — Wasserstein DC Polyak–Łojasiewicz Inequality)**:
$\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$ satisfies the $(\eta_1, \eta_2)$-Wasserstein DC-PL
inequality if $\eta_1, \eta_2 \ge 0$ with $\eta_1 + \eta_2 > 0$, $\mathcal{F}$ is bounded from
below, and for every WCCCP step $(\mu, \mu_{\mathrm{next}}, \bar{T})$,
$\eta_1 (\mathcal{F}(\mu) - \inf \mathcal{F}) +
\eta_2 (\mathcal{F}(\bar{T}_\# \mu) - \inf \mathcal{F})
\le D_{\mathcal{F}^-}^\mu(\bar{T}, \mathrm{id}) + D_{\mathcal{F}^+}^\mu(\mathrm{id}, \bar{T})$
(Eq. (33)). -/
def SatisfiesWassersteinDCPL {d : ℕ} (F Fp Fm : P2 d → ℝ) (η₁ η₂ : ℝ) : Prop :=
  0 ≤ η₁ ∧ 0 ≤ η₂ ∧ 0 < η₁ + η₂ ∧ BddBelow (Set.range F) ∧
    ∀ (μ μNext : P2 d) (T : Lp (Euc d) 2 (μ : Measure (Euc d))),
      IsWCCCPStep Fp Fm μ μNext T →
      η₁ * (F μ - ⨅ ν : P2 d, F ν) + η₂ * (F μNext - ⨅ ν : P2 d, F ν) ≤
        wassersteinBregmanDiv Fm μ T (idLp μ) + wassersteinBregmanDiv Fp μ (idLp μ) T

/-- **Proposition B.1 (`\label{prop:wasserstein_DC_PL}` — Linear Convergence under Wasserstein
DC-PL)**: if $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$ satisfies the
$(\eta_1, \eta_2)$-Wasserstein DC-PL inequality and $\mathcal{F}^+$ is smooth along iterates, then
for all $k \ge 0$ (Eq. (34)): $\mathcal{F}(\mu_k) - \inf \mathcal{F} \le
\bigl(\frac{1 - \eta_1}{1 + \eta_2}\bigr)^k (\mathcal{F}(\mu_0) - \inf \mathcal{F})$. -/
theorem prop_wasserstein_DC_PL {d : ℕ} {F Fp Fm : P2 d → ℝ} {η₁ η₂ : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hPL : SatisfiesWassersteinDCPL F Fp Fm η₁ η₂)
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFp : ∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k)) :
    ∀ k : ℕ,
      F (μSeq k) - ⨅ ν : P2 d, F ν ≤
        ((1 - η₁) / (1 + η₂)) ^ k * (F (μSeq 0) - ⨅ ν : P2 d, F ν) := by
  obtain ⟨hη₁, hη₂, _, hbdd, hpl_ineq⟩ := hPL
  have h1η₂ : 0 < 1 + η₂ := by linarith
  have hnonneg_gap : ∀ m : ℕ, 0 ≤ F (μSeq m) - ⨅ ν : P2 d, F ν := fun m ↦
    sub_nonneg.2 (ciInf_le hbdd (μSeq m))
  have honestep : ∀ m : ℕ,
      (1 + η₂) * (F (μSeq (m + 1)) - ⨅ ν : P2 d, F ν) ≤
        (1 - η₁) * (F (μSeq m) - ⨅ ν : P2 d, F ν) := fun m ↦ by
    have hdesc := ((prop_descent_lemma hF (hseq m)).2.2 (hFp m)).2
    have hpl_m := hpl_ineq (μSeq m) (μSeq (m + 1)) (TSeq m) (hseq m)
    linarith
  rcases eq_or_lt_of_le (hnonneg_gap 0) with hzero | hpos
  · have hall_zero : ∀ k : ℕ, F (μSeq k) - ⨅ ν : P2 d, F ν = 0 := fun k ↦ by
      induction k with
      | zero => exact hzero.symm
      | succ k ih =>
        have h1 := honestep k
        rw [ih, mul_zero] at h1
        have hle : F (μSeq (k + 1)) - ⨅ ν : P2 d, F ν ≤ 0 :=
          nonpos_of_mul_nonpos_right h1 h1η₂
        exact le_antisymm hle (hnonneg_gap (k + 1))
    intro k
    rw [hall_zero k, ← hzero, mul_zero]
  · have h1η₁ : 0 ≤ 1 - η₁ := by
      have h1 := honestep 0
      have hlhs : 0 ≤ (1 + η₂) * (F (μSeq 1) - ⨅ ν : P2 d, F ν) :=
        mul_nonneg h1η₂.le (hnonneg_gap 1)
      exact nonneg_of_mul_nonneg_left (hlhs.trans h1) hpos
    have hratio : 0 ≤ (1 - η₁) / (1 + η₂) := div_nonneg h1η₁ h1η₂.le
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := honestep k
      have hstep_div : F (μSeq (k + 1)) - ⨅ ν : P2 d, F ν ≤
          ((1 - η₁) / (1 + η₂)) * (F (μSeq k) - ⨅ ν : P2 d, F ν) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1η₂, mul_comm]
        exact h1
      calc F (μSeq (k + 1)) - ⨅ ν : P2 d, F ν
          ≤ ((1 - η₁) / (1 + η₂)) * (F (μSeq k) - ⨅ ν : P2 d, F ν) := hstep_div
        _ ≤ ((1 - η₁) / (1 + η₂)) *
              (((1 - η₁) / (1 + η₂)) ^ k * (F (μSeq 0) - ⨅ ν : P2 d, F ν)) :=
            mul_le_mul_of_nonneg_left ih hratio
        _ = ((1 - η₁) / (1 + η₂)) ^ (k + 1) * (F (μSeq 0) - ⨅ ν : P2 d, F ν) := by ring

end WCCCP

end Papers.arxiv_2606_27767
