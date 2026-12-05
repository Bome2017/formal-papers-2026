module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.AffineRepresentation
public import Papers.arxiv_2610_40312.SmoothApproximation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Positive Linear Parts and Normalized Directional Gaps

This module formalizes the construction, uniqueness, positivity, reference-gap weighted bounds,
strictly positive scales, and normalization of the directional linear parts $T_0, m_0, T, m$ on the
endpoint-vanishing smooth direction space $V$, together with the normalized primal and dual
directional gaps $d_U, d_W$ and their common level-set and strict-ordering equivalence on
$\mathcal{L}^\uparrow$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_40312.primalLinearPart` and `Papers.arxiv_2610_40312.dualLinearPart`:
  the unique unnormalized linear functionals $T_0, m_0 : V \to \mathbb{R}$ recovering
  $U(L) - U(E) = T_0(L - E)$ on $\mathcal{L} \cap C^\infty([0, 1])$ and
  $W_Y(E) - W_Y(F) = m_0(F - E)$ on $Y \cap C^\infty([0, 1])$.
* `Papers.arxiv_2610_40312.U_sub_equalityCurve_eq_primalLinearPart`,
  `Papers.arxiv_2610_40312.existsUnique_primalLinearPart`,
  `Papers.arxiv_2610_40312.W_Y_equalityCurve_sub_eq_dualLinearPart`, and
  `Papers.arxiv_2610_40312.existsUnique_dualLinearPart`: directional recovery and uniqueness.
* `Papers.arxiv_2610_40312.primalLinearPart_nonneg`,
  `Papers.arxiv_2610_40312.dualLinearPart_nonneg`,
  `Papers.arxiv_2610_40312.abs_primalLinearPart_le_norm_divRefGap`, and
  `Papers.arxiv_2610_40312.abs_dualLinearPart_le_norm_divRefGap`: positivity and unnormalized
  reference-gap weighted bounds.
* `Papers.arxiv_2610_40312.primalScale`, `Papers.arxiv_2610_40312.dualScale`,
  `Papers.arxiv_2610_40312.primalScale_pos`, `Papers.arxiv_2610_40312.dualScale_pos`,
  `Papers.arxiv_2610_40312.primalScale_eq_quotient`, and
  `Papers.arxiv_2610_40312.dualScale_eq_quotient`: strictly positive normalization scales
  $\sigma_U = T_0(q) > 0$ and $\sigma_W = m_0(q) > 0$ and their reference-curve quotient formulas.
* `Papers.arxiv_2610_40312.normPrimalFunctional`, `Papers.arxiv_2610_40312.normDualFunctional`,
  and `Papers.arxiv_2610_40312.max_abs_normFunctionals_le`: normalized positive linear
  functionals $T = \sigma_U^{-1} T_0$ and $m = \sigma_W^{-1} m_0$ satisfying $T(q) = m(q) = 1$ and
  $\max\{|T(h)|, |m(h)|\} \le \|h / q\|_\infty \le C_q \|h'\|_\infty$.
* `Papers.arxiv_2610_40312.normPrimalGap`, `Papers.arxiv_2610_40312.normDualGap`,
  `Papers.arxiv_2610_40312.normPrimalGap_eq_normPrimalFunctional`,
  `Papers.arxiv_2610_40312.normDualGap_eq_normDualFunctional`,
  `Papers.arxiv_2610_40312.normPrimalGap_eq_iff_normDualGap_eq`, and
  `Papers.arxiv_2610_40312.normPrimalGap_lt_iff_normDualGap_lt`: normalized directional gaps
  $d_U, d_W$, their smooth functional formulas, and their common fibre ordering on
  $\mathcal{L}^\uparrow$.

## Source correspondence

* Subsection 3.3 (`\label{subsec:positive-linear-parts}`, lines 1254–1805 of `arXiv:2610.40312v1`):
  * Proposition 1 (`\label{prop:positive-directions}`, lines 1264–1721), including
    `\eqref{eq:original-primal-direction}`, `\eqref{eq:original-dual-direction}`,
    `\eqref{eq:positive-weighted-bound}`, `\eqref{eq:two-chart-positivity}`,
    `\eqref{eq:generic-linear-part}`, and `\eqref{eq:unnormalized-weighted-bound}`.
  * Reference-curve scale quotients, normalized directional gaps, and common fibre ordering
    (`\eqref{eq:normalized-directional-gaps}` and `\eqref{eq:normalized-fibres}`,
    lines 1723–1805).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open Filter Set
open scoped unitInterval Topology ContDiff

variable {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}

/-! ### 1. Second-Derivative Algebra and Admissible Signed Perturbations -/

private theorem iteratedDerivIcc_two_eq_derivIcc_smoothDeriv {f : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 f x = derivIcc (smoothDeriv f) x := by
  rw [iteratedDerivIcc_def, iteratedDerivWithin_succ, iteratedDerivWithin_one, derivIcc_def]
  exact (derivWithin_congr (fun y hy ↦ extendIcc_smoothDeriv_of_mem_smoothIcc hf hy)
    (extendIcc_smoothDeriv_of_mem_smoothIcc hf hx)).symm

private theorem abs_derivIcc_le_norm_of_smooth {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : |derivIcc f x| ≤ ‖smoothDeriv f‖ := by
  rw [← extendIcc_smoothDeriv_of_mem_smoothIcc hf hx]
  exact abs_extendIcc_le_norm (smoothDeriv f) x

private theorem abs_iteratedDerivIcc_two_le_norm {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : |iteratedDerivIcc 2 f x| ≤ ‖smoothDeriv (smoothDeriv f)‖ := by
  rw [iteratedDerivIcc_two_eq_derivIcc_smoothDeriv hf hx]
  exact abs_derivIcc_le_norm_of_smooth (smoothDeriv_mem_smoothIcc f) hx

private theorem iteratedDerivIcc_two_equalityCurve {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 equalityCurve x = 0 := by
  rw [iteratedDerivIcc_two_eq_derivIcc_smoothDeriv equalityCurve_mem_smoothIcc hx,
    smoothDeriv_equalityCurve, derivIcc_one hx]

private theorem iteratedDerivIcc_two_add {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (f + g) x = iteratedDerivIcc 2 f x + iteratedDerivIcc 2 g x := by
  rw [iteratedDerivIcc_two_eq_derivIcc_smoothDeriv (add_mem_smoothIcc hf hg) hx,
    smoothDeriv_add hf hg,
    derivIcc_add (smoothDeriv_mem_smoothIcc f) (smoothDeriv_mem_smoothIcc g) hx,
    ← iteratedDerivIcc_two_eq_derivIcc_smoothDeriv hf hx,
    ← iteratedDerivIcc_two_eq_derivIcc_smoothDeriv hg hx]

private theorem iteratedDerivIcc_two_sub {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (f - g) x = iteratedDerivIcc 2 f x - iteratedDerivIcc 2 g x := by
  rw [iteratedDerivIcc_two_eq_derivIcc_smoothDeriv (sub_mem_smoothIcc hf hg) hx,
    smoothDeriv_sub hf hg,
    derivIcc_sub (smoothDeriv_mem_smoothIcc f) (smoothDeriv_mem_smoothIcc g) hx,
    ← iteratedDerivIcc_two_eq_derivIcc_smoothDeriv hf hx,
    ← iteratedDerivIcc_two_eq_derivIcc_smoothDeriv hg hx]

private theorem iteratedDerivIcc_two_smul (c : ℝ) {f : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (c • f) x = c * iteratedDerivIcc 2 f x := by
  rw [iteratedDerivIcc_two_eq_derivIcc_smoothDeriv (smul_mem_smoothIcc c hf) hx,
    smoothDeriv_smul c hf, derivIcc_smul c (smoothDeriv_mem_smoothIcc f) hx,
    ← iteratedDerivIcc_two_eq_derivIcc_smoothDeriv hf hx]

/-- Symmetric admissible step interval $I_\tau(h)$ controlled by the slope margin $1 - \tau$
and curvature margin $\tau a_q$. -/
private def admStepInterval (q : C(unitInterval, ℝ)) (τ : ℝ) (h : C(unitInterval, ℝ)) : Set ℝ :=
  {t : ℝ | |t| * ‖smoothDeriv h‖ < 1 - τ ∧
    |t| * ‖smoothDeriv (smoothDeriv h)‖ < τ * refCurvMin q}

/-- Canonical positive admissible step size inside $I_\tau(h)$. -/
private noncomputable def admStep (q : C(unitInterval, ℝ)) (τ : ℝ)
    (h : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * min ((1 - τ) / (‖smoothDeriv h‖ + 1))
    ((τ * refCurvMin q) / (‖smoothDeriv (smoothDeriv h)‖ + 1))

private theorem zero_mem_admStepInterval {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h : C(unitInterval, ℝ)) :
    (0 : ℝ) ∈ admStepInterval q τ h :=
  ⟨by simp [sub_pos.mpr hτ.2], by simpa using mul_pos hτ.1 (refCurvMin_pos hq)⟩

private theorem mem_admStepInterval_of_abs_le {q : C(unitInterval, ℝ)} {τ : ℝ}
    {h : C(unitInterval, ℝ)} {s t : ℝ} (ht : t ∈ admStepInterval q τ h) (hle : |s| ≤ |t|) :
    s ∈ admStepInterval q τ h :=
  ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) ht.1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) ht.2⟩

private theorem neg_mem_admStepInterval {q : C(unitInterval, ℝ)} {τ : ℝ}
    {h : C(unitInterval, ℝ)} {t : ℝ} (ht : t ∈ admStepInterval q τ h) :
    -t ∈ admStepInterval q τ h :=
  mem_admStepInterval_of_abs_le ht (by rw [abs_neg])

private theorem abs_mem_admStepInterval {q : C(unitInterval, ℝ)} {τ : ℝ}
    {h : C(unitInterval, ℝ)} {t : ℝ} (ht : t ∈ admStepInterval q τ h) :
    |t| ∈ admStepInterval q τ h :=
  mem_admStepInterval_of_abs_le ht (by rw [abs_abs])

private theorem admStep_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h : C(unitInterval, ℝ)) : 0 < admStep q τ h :=
  mul_pos (by norm_num) (lt_min (div_pos (sub_pos.mpr hτ.2) (by positivity))
    (div_pos (mul_pos hτ.1 (refCurvMin_pos hq)) (by positivity)))

private theorem admStep_mem {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h : C(unitInterval, ℝ)) :
    admStep q τ h ∈ admStepInterval q τ h := by
  have hpos := admStep_pos hq hτ h
  have h1 : 0 < (1 - τ) / (‖smoothDeriv h‖ + 1) := div_pos (sub_pos.mpr hτ.2) (by positivity)
  have h2 : 0 < (τ * refCurvMin q) / (‖smoothDeriv (smoothDeriv h)‖ + 1) :=
    div_pos (mul_pos hτ.1 (refCurvMin_pos hq)) (by positivity)
  have hlt1 : admStep q τ h < (1 - τ) / (‖smoothDeriv h‖ + 1) := by
    have hle := min_le_left ((1 - τ) / (‖smoothDeriv h‖ + 1))
      ((τ * refCurvMin q) / (‖smoothDeriv (smoothDeriv h)‖ + 1))
    dsimp [admStep]; linarith
  have hlt2 : admStep q τ h < (τ * refCurvMin q) / (‖smoothDeriv (smoothDeriv h)‖ + 1) := by
    have hle := min_le_right ((1 - τ) / (‖smoothDeriv h‖ + 1))
      ((τ * refCurvMin q) / (‖smoothDeriv (smoothDeriv h)‖ + 1))
    dsimp [admStep]; linarith
  refine ⟨?_, ?_⟩ <;> rw [abs_of_pos hpos]
  · linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < ‖smoothDeriv h‖ + 1)).mp hlt1,
      mul_le_mul_of_nonneg_left (by linarith : ‖smoothDeriv h‖ ≤ ‖smoothDeriv h‖ + 1) hpos.le]
  · linarith [
      (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖smoothDeriv (smoothDeriv h)‖ + 1)).mp hlt2,
      mul_le_mul_of_nonneg_left
        (by linarith : ‖smoothDeriv (smoothDeriv h)‖ ≤ ‖smoothDeriv (smoothDeriv h)‖ + 1) hpos.le]

private theorem add_mem_admStepInterval_of_two_mul {q : C(unitInterval, ℝ)}
    {τ : ℝ} {h k : C(unitInterval, ℝ)} (hh : h ∈ SmoothIcc) (hk : k ∈ SmoothIcc)
    {t : ℝ} (ht_h : 2 * t ∈ admStepInterval q τ h) (ht_k : 2 * t ∈ admStepInterval q τ k) :
    t ∈ admStepInterval q τ (h + k) := by
  have hd1 : ‖smoothDeriv (h + k)‖ ≤ ‖smoothDeriv h‖ + ‖smoothDeriv k‖ := by
    rw [smoothDeriv_add hh hk]; exact norm_add_le _ _
  have hd2 : ‖smoothDeriv (smoothDeriv (h + k))‖ ≤
      ‖smoothDeriv (smoothDeriv h)‖ + ‖smoothDeriv (smoothDeriv k)‖ := by
    rw [smoothDeriv_add hh hk,
      smoothDeriv_add (smoothDeriv_mem_smoothIcc h) (smoothDeriv_mem_smoothIcc k)]
    exact norm_add_le _ _
  have habs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh1 := ht_h.1; have hk1 := ht_k.1; have hh2 := ht_h.2; have hk2 := ht_k.2
  rw [habs] at hh1 hk1 hh2 hk2
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hd1 (abs_nonneg t)],
    by linarith [mul_le_mul_of_nonneg_left hd2 (abs_nonneg t)]⟩

private theorem primalPerturb_mem_strictLorenzDomain {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h : SmoothDirection)
    {t : ℝ} (ht : t ∈ admStepInterval q τ h.1) :
    equalityCurve - τ • q + t • h.1 ∈ StrictLorenzDomain := by
  have hq_sm : q ∈ SmoothIcc := hq.mem_smoothDirection.1
  have hB_sm : equalityCurve - τ • q ∈ SmoothIcc :=
    sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq_sm)
  have hP_sm : equalityCurve - τ • q + t • h.1 ∈ SmoothIcc :=
    add_mem_smoothIcc hB_sm (smul_mem_smoothIcc t h.2.1)
  refine mem_strictLorenzDomain_of_smooth hP_sm
    (by simp [hq.mem_smoothDirection.2.1, h.2.2.1])
    (by simp [hq.mem_smoothDirection.2.2, h.2.2.2]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [derivIcc_add hB_sm (smul_mem_smoothIcc t h.2.1) hx,
      derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq_sm) hx,
      derivIcc_equalityCurve hx, derivIcc_smul τ hq_sm hx, derivIcc_smul t h.2.1 hx]
    have hq_le : derivIcc q x ≤ 1 := by
      have h1 := abs_derivIcc_le_norm_of_smooth hq_sm hx
      rw [hq.norm_deriv_eq_one] at h1; exact le_of_abs_le h1
    have hh_ge : -(|t| * ‖smoothDeriv h.1‖) ≤ t * derivIcc h.1 x := by
      have h1 : |t * derivIcc h.1 x| ≤ |t| * ‖smoothDeriv h.1‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_derivIcc_le_norm_of_smooth h.2.1 hx) (abs_nonneg t)
      exact neg_le_of_abs_le h1
    linarith [mul_le_mul_of_nonneg_left hq_le hτ.1.le, ht.1]
  · rw [iteratedDerivIcc_two_add hB_sm (smul_mem_smoothIcc t h.2.1) hx,
      iteratedDerivIcc_two_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq_sm) hx,
      iteratedDerivIcc_two_equalityCurve hx, iteratedDerivIcc_two_smul τ hq_sm hx,
      iteratedDerivIcc_two_smul t h.2.1 hx]
    have hq2 := mul_le_mul_of_nonneg_left (le_neg_iteratedDerivIcc_two hq hx) hτ.1.le
    have hh2 : -(|t| * ‖smoothDeriv (smoothDeriv h.1)‖) ≤ t * iteratedDerivIcc 2 h.1 x := by
      have h1 : |t * iteratedDerivIcc 2 h.1 x| ≤ |t| * ‖smoothDeriv (smoothDeriv h.1)‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_iteratedDerivIcc_two_le_norm h.2.1 hx) (abs_nonneg t)
      exact neg_le_of_abs_le h1
    linarith [ht.2]

private theorem dualPerturb_mem_inverseLorenzDomain {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h : SmoothDirection)
    {t : ℝ} (ht : t ∈ admStepInterval q τ h.1) :
    equalityCurve + τ • q + t • h.1 ∈ InverseLorenzDomain := by
  have hq_sm : q ∈ SmoothIcc := hq.mem_smoothDirection.1
  have hB_sm : equalityCurve + τ • q ∈ SmoothIcc :=
    add_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq_sm)
  have hP_sm : equalityCurve + τ • q + t • h.1 ∈ SmoothIcc :=
    add_mem_smoothIcc hB_sm (smul_mem_smoothIcc t h.2.1)
  refine mem_inverseLorenzDomain_of_smooth hP_sm
    (by simp [hq.mem_smoothDirection.2.1, h.2.2.1])
    (by simp [hq.mem_smoothDirection.2.2, h.2.2.2]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [derivIcc_add hB_sm (smul_mem_smoothIcc t h.2.1) hx,
      derivIcc_add equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq_sm) hx,
      derivIcc_equalityCurve hx, derivIcc_smul τ hq_sm hx, derivIcc_smul t h.2.1 hx]
    have hq_ge : -1 ≤ derivIcc q x := by
      have h1 := abs_derivIcc_le_norm_of_smooth hq_sm hx
      rw [hq.norm_deriv_eq_one] at h1; exact neg_le_of_abs_le h1
    have hh_ge : -(|t| * ‖smoothDeriv h.1‖) ≤ t * derivIcc h.1 x := by
      have h1 : |t * derivIcc h.1 x| ≤ |t| * ‖smoothDeriv h.1‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_derivIcc_le_norm_of_smooth h.2.1 hx) (abs_nonneg t)
      exact neg_le_of_abs_le h1
    linarith [mul_le_mul_of_nonneg_left hq_ge hτ.1.le, ht.1]
  · rw [iteratedDerivIcc_two_add hB_sm (smul_mem_smoothIcc t h.2.1) hx,
      iteratedDerivIcc_two_add equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq_sm) hx,
      iteratedDerivIcc_two_equalityCurve hx, iteratedDerivIcc_two_smul τ hq_sm hx,
      iteratedDerivIcc_two_smul t h.2.1 hx]
    have hq2 := mul_le_mul_of_nonneg_left (le_neg_iteratedDerivIcc_two hq hx) hτ.1.le
    have hh2 : t * iteratedDerivIcc 2 h.1 x ≤ |t| * ‖smoothDeriv (smoothDeriv h.1)‖ := by
      have h1 : |t * iteratedDerivIcc 2 h.1 x| ≤ |t| * ‖smoothDeriv (smoothDeriv h.1)‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_iteratedDerivIcc_two_le_norm h.2.1 hx) (abs_nonneg t)
      exact le_of_abs_le h1
    linarith [ht.2]

/-- For a reference gap $q$ and $\tau \in (0, 1)$, the primal reference curve $E - \tau q$ belongs
to $\mathcal{L}^\uparrow$. -/
theorem equalityCurve_sub_smul_refGap_mem_strictLorenzDomain {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    equalityCurve - τ • q ∈ StrictLorenzDomain := by
  simpa using primalPerturb_mem_strictLorenzDomain hq hτ 0 (zero_mem_admStepInterval hq hτ 0)

/-- Smoothness of the primal reference curve $E - \tau q$. -/
theorem equalityCurve_sub_smul_refGap_mem_smoothIcc {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (τ : ℝ) : equalityCurve - τ • q ∈ SmoothIcc :=
  sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq.mem_smoothDirection.1)

/-- For a reference gap $q$ and $\tau \in (0, 1)$, the dual reference curve $E + \tau q$ belongs
to the inverse chart $Y$. -/
theorem equalityCurve_add_smul_refGap_mem_inverseLorenzDomain {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    equalityCurve + τ • q ∈ InverseLorenzDomain := by
  simpa using dualPerturb_mem_inverseLorenzDomain hq hτ 0 (zero_mem_admStepInterval hq hτ 0)

/-- Smoothness of the dual reference curve $E + \tau q$. -/
theorem equalityCurve_add_smul_refGap_mem_smoothIcc {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (τ : ℝ) : equalityCurve + τ • q ∈ SmoothIcc :=
  add_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc τ hq.mem_smoothDirection.1)

/-! ### 2. Generic Directional Linearization on Convex Curve Charts -/

section GenericChartLinearization

private noncomputable def dirQuotient (V_map : C(unitInterval, ℝ) → ℝ)
    (B : C(unitInterval, ℝ)) (h : SmoothDirection) (t : ℝ) : ℝ :=
  (V_map (B + t • h.1) - V_map B) / t

private noncomputable def dirSlope (V_map : C(unitInterval, ℝ) → ℝ)
    (B q : C(unitInterval, ℝ)) (τ : ℝ) (h : SmoothDirection) : ℝ :=
  dirQuotient V_map B h (admStep q τ h.1)

private theorem half_mem_Icc_zero_one : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

private theorem dirQuotient_eq_of_pos_le {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    (h : SmoothDirection) {s t : ℝ} (hs_pos : 0 < s) (hst : s ≤ t)
    (ht : t ∈ admStepInterval q τ h.1) :
    dirQuotient V_map B h s = dirQuotient V_map B h t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
  have hB_mem : B ∈ D := by simpa using hB_pert 0 (zero_mem_admStepInterval hq hτ 0)
  have hdiv_mem : s / t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs_pos.le ht_pos.le, (div_le_one ht_pos).mpr hst⟩
  have hmix : primalMixture (s / t) (B + t • h.1) B = B + s • h.1 := by
    ext x
    simp only [primalMixture_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    calc s / t * (B x + t * h.1 x) + (1 - s / t) * B x
        = B x + (s / t * t) * h.1 x := by ring
      _ = B x + s * h.1 x := by rw [div_mul_cancel₀ s ht_pos.ne']
  have haff := hV_aff (hB_pert h ht) hB_mem hdiv_mem
  rw [hmix] at haff
  dsimp [dirQuotient]; rw [haff]; field_simp [hs_pos.ne', ht_pos.ne']; ring

private theorem dirQuotient_neg_eq {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} {τ : ℝ}
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    (h : SmoothDirection) {t : ℝ} (ht_pos : 0 < t) (ht : t ∈ admStepInterval q τ h.1) :
    dirQuotient V_map B h (-t) = dirQuotient V_map B h t := by
  have hmix : primalMixture (1 / 2) (B + t • h.1) (B + (-t) • h.1) = B := by
    ext x
    simp only [primalMixture_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have haff := hV_aff (hB_pert h ht) (hB_pert h (neg_mem_admStepInterval ht)) half_mem_Icc_zero_one
  rw [hmix] at haff
  dsimp [dirQuotient]
  have hne : -t ≠ 0 := neg_ne_zero.mpr ht_pos.ne'
  field_simp [ht_pos.ne', hne]; linarith

private theorem dirQuotient_indep {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    (h : SmoothDirection) {s t : ℝ} (hs_ne : s ≠ 0) (ht_ne : t ≠ 0)
    (hs : s ∈ admStepInterval q τ h.1) (ht : t ∈ admStepInterval q τ h.1) :
    dirQuotient V_map B h s = dirQuotient V_map B h t := by
  have h_abs : ∀ {u : ℝ}, u ≠ 0 → u ∈ admStepInterval q τ h.1 →
      dirQuotient V_map B h u = dirQuotient V_map B h |u| := fun {u} hu_ne hu ↦ by
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have heq : u = -|u| := by rw [abs_of_neg hu_neg, neg_neg]
      conv_lhs => rw [heq]
      exact dirQuotient_neg_eq hV_aff hB_pert h (abs_pos.mpr hu_ne) (abs_mem_admStepInterval hu)
    · rw [abs_of_pos hu_pos]
  rw [h_abs hs_ne hs, h_abs ht_ne ht]
  rcases le_total |s| |t| with hle | hle
  · exact dirQuotient_eq_of_pos_le hV_aff hq hτ hB_pert h (abs_pos.mpr hs_ne) hle
      (abs_mem_admStepInterval ht)
  · exact (dirQuotient_eq_of_pos_le hV_aff hq hτ hB_pert h (abs_pos.mpr ht_ne) hle
      (abs_mem_admStepInterval hs)).symm

private theorem sub_eq_mul_dirSlope {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    (h : SmoothDirection) {t : ℝ} (ht : t ∈ admStepInterval q τ h.1) :
    V_map (B + t • h.1) - V_map B = t * dirSlope V_map B q τ h := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hq_eq := dirQuotient_indep hV_aff hq hτ hB_pert h ht0
      (admStep_pos hq hτ h.1).ne' ht (admStep_mem hq hτ h.1)
    dsimp [dirSlope]; rw [← hq_eq, dirQuotient, mul_div_cancel₀ _ ht0]

private theorem dirSlope_smul {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    (a : ℝ) (h : SmoothDirection) :
    dirSlope V_map B q τ (a • h) = a * dirSlope V_map B q τ h := by
  by_cases ha : a = 0
  · subst ha; rw [zero_smul, zero_mul]
    have ht_pos := admStep_pos hq hτ (0 : C(unitInterval, ℝ))
    have hinc := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert 0
      (admStep_mem hq hτ (0 : C(unitInterval, ℝ)))
    simp only [Submodule.coe_zero, smul_zero, add_zero, sub_self] at hinc
    exact (mul_eq_zero.mp hinc.symm).resolve_left ht_pos.ne'
  · have hr1 := admStep_pos hq hτ (a • h).1
    let t : ℝ := min (admStep q τ (a • h).1) (admStep q τ h.1 / |a|)
    have ht_pos : 0 < t := lt_min hr1 (div_pos (admStep_pos hq hτ h.1) (abs_pos.mpr ha))
    have ht_ah : t ∈ admStepInterval q τ (a • h).1 :=
      mem_admStepInterval_of_abs_le (admStep_mem hq hτ (a • h).1)
        (by rw [abs_of_pos ht_pos, abs_of_pos hr1]; exact min_le_left _ _)
    have hat_h : a * t ∈ admStepInterval q τ h.1 := by
      refine mem_admStepInterval_of_abs_le (admStep_mem hq hτ h.1) ?_
      rw [abs_mul, abs_of_pos ht_pos, abs_of_pos (admStep_pos hq hτ h.1)]
      have hm := mul_le_mul_of_nonneg_left (min_le_right _ _ : t ≤ _) (abs_nonneg a)
      rwa [mul_div_cancel₀ _ (abs_pos.mpr ha).ne'] at hm
    have hsmul : B + t • (a • h).1 = B + (a * t) • h.1 := by
      rw [Submodule.coe_smul_of_tower, smul_smul, mul_comm]
    have h1 := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert (a • h) ht_ah
    rw [hsmul, sub_eq_mul_dirSlope hV_aff hq hτ hB_pert h hat_h] at h1
    exact mul_left_cancel₀ ht_pos.ne' (by linarith)

private theorem dirSlope_add {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    (h k : SmoothDirection) :
    dirSlope V_map B q τ (h + k) = dirSlope V_map B q τ h + dirSlope V_map B q τ k := by
  let t : ℝ := (1 / 2) * min (admStep q τ h.1) (admStep q τ k.1)
  have ht_pos : 0 < t :=
    mul_pos (by norm_num) (lt_min (admStep_pos hq hτ h.1) (admStep_pos hq hτ k.1))
  have h2t_h : 2 * t ∈ admStepInterval q τ h.1 := by
    refine mem_admStepInterval_of_abs_le (admStep_mem hq hτ h.1) ?_
    rw [abs_of_pos (by positivity : 0 < 2 * t), abs_of_pos (admStep_pos hq hτ h.1)]
    have hle := min_le_left (admStep q τ h.1) (admStep q τ k.1)
    dsimp [t]; linarith
  have h2t_k : 2 * t ∈ admStepInterval q τ k.1 := by
    refine mem_admStepInterval_of_abs_le (admStep_mem hq hτ k.1) ?_
    rw [abs_of_pos (by positivity : 0 < 2 * t), abs_of_pos (admStep_pos hq hτ k.1)]
    have hle := min_le_right (admStep q τ h.1) (admStep q τ k.1)
    dsimp [t]; linarith
  have ht_hk : t ∈ admStepInterval q τ (h + k).1 :=
    add_mem_admStepInterval_of_two_mul h.2.1 k.2.1 h2t_h h2t_k
  have hmix : B + t • (h + k).1 =
      primalMixture (1 / 2) (B + (2 * t) • h.1) (B + (2 * t) • k.1) := by
    ext x
    simp only [Submodule.coe_add, primalMixture_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have haff := hV_aff (hB_pert h h2t_h) (hB_pert k h2t_k) half_mem_Icc_zero_one
  have hinc_hk := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert (h + k) ht_hk
  have hinc_h := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert h h2t_h
  have hinc_k := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert k h2t_k
  rw [hmix, haff] at hinc_hk
  exact mul_left_cancel₀ ht_pos.ne' (by linarith)

private noncomputable def chartLinearMap {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    {B q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D) :
    SmoothDirection →ₗ[ℝ] ℝ where
  toFun := dirSlope V_map B q τ
  map_add' := dirSlope_add hV_aff hq hτ hB_pert
  map_smul' a h := by simp [dirSlope_smul hV_aff hq hτ hB_pert a h]

private theorem chartLinearMap_sub_base {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    (h_endpts : ∀ P ∈ D, P 0 = 0 ∧ P 1 = 1)
    {B q : C(unitInterval, ℝ)} (hB_smooth : B ∈ SmoothIcc)
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    {P : C(unitInterval, ℝ)} (hPD : P ∈ D) (hPsmooth : P ∈ SmoothIcc) :
    have hPB : P - B ∈ SmoothDirection := by
      have hB_D : B ∈ D := by simpa using hB_pert 0 (zero_mem_admStepInterval hq hτ 0)
      exact ⟨sub_mem_smoothIcc hPsmooth hB_smooth,
        by simp [(h_endpts P hPD).1, (h_endpts B hB_D).1],
        by simp [(h_endpts P hPD).2, (h_endpts B hB_D).2]⟩
    chartLinearMap hV_aff hq hτ hB_pert ⟨P - B, hPB⟩ = V_map P - V_map B := by
  intro hPB
  have hB_D : B ∈ D := by simpa using hB_pert 0 (zero_mem_admStepInterval hq hτ 0)
  let d : SmoothDirection := ⟨P - B, hPB⟩
  let t : ℝ := min (1 / 2) (admStep q τ d.1)
  have ht_pos : 0 < t := lt_min (by norm_num) (admStep_pos hq hτ d.1)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩
  have ht_adm : t ∈ admStepInterval q τ d.1 :=
    mem_admStepInterval_of_abs_le (admStep_mem hq hτ d.1)
      (by rw [abs_of_pos ht_pos, abs_of_pos (admStep_pos hq hτ d.1)]; exact min_le_right _ _)
  have hmix : B + t • d.1 = primalMixture t P B := by
    ext x
    simp only [d, primalMixture_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, smul_eq_mul]
    ring
  have hinc := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert d ht_adm
  rw [hmix, hV_aff hPD hB_D ht_Icc] at hinc
  exact mul_left_cancel₀ ht_pos.ne' (by change t * dirSlope V_map B q τ d = _; linarith)

private theorem chartLinearMap_recovery {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    (hE_mem : equalityCurve ∈ D) (h_endpts : ∀ P ∈ D, P 0 = 0 ∧ P 1 = 1)
    {B q : C(unitInterval, ℝ)} (hB_smooth : B ∈ SmoothIcc)
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    {P : C(unitInterval, ℝ)} (hPD : P ∈ D) (hPsmooth : P ∈ SmoothIcc)
    (hPE : P - equalityCurve ∈ SmoothDirection) :
    chartLinearMap hV_aff hq hτ hB_pert ⟨P - equalityCurve, hPE⟩ =
      V_map P - V_map equalityCurve := by
  have hB_D : B ∈ D := by simpa using hB_pert 0 (zero_mem_admStepInterval hq hτ 0)
  have hPB : P - B ∈ SmoothDirection :=
    ⟨sub_mem_smoothIcc hPsmooth hB_smooth,
      by simp [(h_endpts P hPD).1, (h_endpts B hB_D).1],
      by simp [(h_endpts P hPD).2, (h_endpts B hB_D).2]⟩
  have hEB : equalityCurve - B ∈ SmoothDirection :=
    ⟨sub_mem_smoothIcc equalityCurve_mem_smoothIcc hB_smooth,
      by simp [(h_endpts B hB_D).1], by simp [(h_endpts B hB_D).2]⟩
  have hsub_eq : (⟨P - equalityCurve, hPE⟩ : SmoothDirection) =
      ⟨P - B, hPB⟩ - ⟨equalityCurve - B, hEB⟩ := by apply Subtype.ext; ext x; simp
  rw [hsub_eq, map_sub,
    chartLinearMap_sub_base hV_aff h_endpts hB_smooth hq hτ hB_pert hPD hPsmooth,
    chartLinearMap_sub_base hV_aff h_endpts hB_smooth hq hτ hB_pert hE_mem
      equalityCurve_mem_smoothIcc]
  ring

private theorem chartLinearMap_unique {D : Set C(unitInterval, ℝ)}
    {V_map : C(unitInterval, ℝ) → ℝ} (hV_aff : IsAffineOn D V_map)
    (h_endpts : ∀ P ∈ D, P 0 = 0 ∧ P 1 = 1)
    {B q : C(unitInterval, ℝ)} (hB_smooth : B ∈ SmoothIcc)
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_pert : ∀ (h : SmoothDirection) {t : ℝ}, t ∈ admStepInterval q τ h.1 → B + t • h.1 ∈ D)
    {Γ : SmoothDirection →ₗ[ℝ] ℝ}
    (hΓ : ∀ ⦃P : C(unitInterval, ℝ)⦄, P ∈ D → P ∈ SmoothIcc →
      ∀ (hPE : P - equalityCurve ∈ SmoothDirection),
      V_map P - V_map equalityCurve = Γ ⟨P - equalityCurve, hPE⟩) :
    Γ = chartLinearMap hV_aff hq hτ hB_pert := by
  ext h
  let t : ℝ := admStep q τ h.1
  have ht_pos : 0 < t := admStep_pos hq hτ h.1
  have ht_adm : t ∈ admStepInterval q τ h.1 := admStep_mem hq hτ h.1
  have hB_D : B ∈ D := by simpa using hB_pert 0 (zero_mem_admStepInterval hq hτ 0)
  have hBt_D : B + t • h.1 ∈ D := hB_pert h ht_adm
  have hBt_sm : B + t • h.1 ∈ SmoothIcc := add_mem_smoothIcc hB_smooth (smul_mem_smoothIcc t h.2.1)
  have hBE : B - equalityCurve ∈ SmoothDirection :=
    ⟨sub_mem_smoothIcc hB_smooth equalityCurve_mem_smoothIcc,
      by simp [(h_endpts B hB_D).1], by simp [(h_endpts B hB_D).2]⟩
  have hBtE : B + t • h.1 - equalityCurve ∈ SmoothDirection :=
    ⟨sub_mem_smoothIcc hBt_sm equalityCurve_mem_smoothIcc,
      by simp [(h_endpts _ hBt_D).1], by simp [(h_endpts _ hBt_D).2]⟩
  have hth_eq : t • h = ⟨B + t • h.1 - equalityCurve, hBtE⟩ - ⟨B - equalityCurve, hBE⟩ := by
    apply Subtype.ext; ext x
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, smul_eq_mul]
    ring
  have hΓ_step : t * Γ h = V_map (B + t • h.1) - V_map B := by
    calc t * Γ h = Γ (t • h) := by rw [map_smul, smul_eq_mul]
      _ = Γ ⟨B + t • h.1 - equalityCurve, hBtE⟩ - Γ ⟨B - equalityCurve, hBE⟩ := by
        rw [hth_eq, map_sub]
      _ = (V_map (B + t • h.1) - V_map equalityCurve) - (V_map B - V_map equalityCurve) := by
        rw [← hΓ hBt_D hBt_sm hBtE, ← hΓ hB_D hB_smooth hBE]
      _ = V_map (B + t • h.1) - V_map B := by ring
  have hinc := sub_eq_mul_dirSlope hV_aff hq hτ hB_pert h ht_adm
  exact mul_left_cancel₀ ht_pos.ne' (by change t * Γ h = t * dirSlope V_map B q τ h; linarith)

end GenericChartLinearization

/-! ### 3. Unnormalized Linear Parts $T_0$ and $m_0$ -/

private theorem isAffineOn_neg_W_Y (reps : AffineReps r) :
    IsAffineOn InverseLorenzDomain (fun F ↦ -reps.W_Y F) := by
  intro F G hF hG l hl; dsimp; rw [reps.affine_W_Y hF hG hl]; ring

private theorem half_mem_Ioo_zero_one : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

/-- The unique unnormalized primal linear part $T_0 : V \to \mathbb{R}$ associated to a pair of
affine representatives $(U, W_Y)$. -/
noncomputable def primalLinearPart (reps : AffineReps r) : SmoothDirection →ₗ[ℝ] ℝ where
  toFun h :=
    let B := equalityCurve - (1 / 2 : ℝ) • defaultReferenceGap
    let t := (1 / 2 : ℝ) * min ((1 - (1 / 2 : ℝ)) / (‖smoothDeriv h.1‖ + 1))
      (((1 / 2 : ℝ) * refCurvMin defaultReferenceGap) /
        (‖smoothDeriv (smoothDeriv h.1)‖ + 1))
    (reps.U (B + t • h.1) - reps.U B) / t
  map_add' := by
    exact dirSlope_add reps.affine_U isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
      (fun v _ hv ↦ (primalPerturb_mem_strictLorenzDomain
        isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one v hv).1)
  map_smul' a h := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact dirSlope_smul reps.affine_U isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
      (fun v _ hv ↦ (primalPerturb_mem_strictLorenzDomain
        isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one v hv).1) a h

/-- The unique unnormalized dual linear part $m_0 : V \to \mathbb{R}$ associated to a pair of
affine representatives $(U, W_Y)$. -/
noncomputable def dualLinearPart (reps : AffineReps r) : SmoothDirection →ₗ[ℝ] ℝ where
  toFun h :=
    let B := equalityCurve + (1 / 2 : ℝ) • defaultReferenceGap
    let t := (1 / 2 : ℝ) * min ((1 - (1 / 2 : ℝ)) / (‖smoothDeriv h.1‖ + 1))
      (((1 / 2 : ℝ) * refCurvMin defaultReferenceGap) /
        (‖smoothDeriv (smoothDeriv h.1)‖ + 1))
    ((-reps.W_Y (B + t • h.1)) - (-reps.W_Y B)) / t
  map_add' := by
    exact dirSlope_add (isAffineOn_neg_W_Y reps) isReferenceGap_defaultReferenceGap
      half_mem_Ioo_zero_one (fun v _ hv ↦ dualPerturb_mem_inverseLorenzDomain
        isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one v hv)
  map_smul' a h := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact dirSlope_smul (isAffineOn_neg_W_Y reps) isReferenceGap_defaultReferenceGap
      half_mem_Ioo_zero_one (fun v _ hv ↦ dualPerturb_mem_inverseLorenzDomain
        isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one v hv) a h

private theorem primalLinearPart_eq_chartLinearMap (reps : AffineReps r) :
    primalLinearPart reps =
      chartLinearMap reps.affine_U isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
        (fun h _ ht ↦ (primalPerturb_mem_strictLorenzDomain
          isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one h ht).1) :=
  LinearMap.ext fun _ ↦ rfl

private theorem dualLinearPart_eq_chartLinearMap (reps : AffineReps r) :
    dualLinearPart reps =
      chartLinearMap (isAffineOn_neg_W_Y reps) isReferenceGap_defaultReferenceGap
        half_mem_Ioo_zero_one
        (fun h _ ht ↦ dualPerturb_mem_inverseLorenzDomain
          isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one h ht) :=
  LinearMap.ext fun _ ↦ rfl

/-- Primal directional recovery: $U(L) - U(E) = T_0(L - E)$ for every smooth Lorenz curve
$L \in \mathcal{L} \cap C^\infty([0, 1])$. -/
theorem U_sub_equalityCurve_eq_primalLinearPart (reps : AffineReps r)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    reps.U L - reps.U equalityCurve =
      primalLinearPart reps
        ⟨L - equalityCurve, sub_equalityCurve_mem_smoothDirection hL hSmooth⟩ := by
  rw [primalLinearPart_eq_chartLinearMap]
  exact (chartLinearMap_recovery reps.affine_U equalityCurve_mem_lorenzDomain
    (fun _ hP ↦ ⟨hP.1, hP.2.1⟩)
    (equalityCurve_sub_smul_refGap_mem_smoothIcc isReferenceGap_defaultReferenceGap (1 / 2))
    isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
    (fun h _ ht ↦ (primalPerturb_mem_strictLorenzDomain
      isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one h ht).1)
    hL hSmooth (sub_equalityCurve_mem_smoothDirection hL hSmooth)).symm

/-- Uniqueness of the primal linear part $T_0$ among all linear functionals on $V$ recovering
$U(L) - U(E)$ on $\mathcal{L} \cap C^\infty([0, 1])$. -/
theorem primalLinearPart_unique (reps : AffineReps r) {Γ : SmoothDirection →ₗ[ℝ] ℝ}
    (hΓ : ∀ ⦃L : C(unitInterval, ℝ)⦄ (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc),
      reps.U L - reps.U equalityCurve =
        Γ ⟨L - equalityCurve, sub_equalityCurve_mem_smoothDirection hL hSmooth⟩) :
    Γ = primalLinearPart reps := by
  rw [primalLinearPart_eq_chartLinearMap]
  exact chartLinearMap_unique reps.affine_U (fun _ hP ↦ ⟨hP.1, hP.2.1⟩)
    (equalityCurve_sub_smul_refGap_mem_smoothIcc isReferenceGap_defaultReferenceGap (1 / 2))
    isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
    (fun h _ ht ↦ (primalPerturb_mem_strictLorenzDomain
      isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one h ht).1)
    (fun _ hPD hPsmooth _ ↦ hΓ hPD hPsmooth)

/-- Existence and uniqueness of the unnormalized primal linear part $T_0 : V \to \mathbb{R}$. -/
theorem existsUnique_primalLinearPart (reps : AffineReps r) :
    ∃! T₀ : SmoothDirection →ₗ[ℝ] ℝ,
      ∀ ⦃L : C(unitInterval, ℝ)⦄ (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc),
        reps.U L - reps.U equalityCurve =
          T₀ ⟨L - equalityCurve, sub_equalityCurve_mem_smoothDirection hL hSmooth⟩ :=
  ⟨primalLinearPart reps,
    fun _ hL hSmooth ↦ U_sub_equalityCurve_eq_primalLinearPart reps hL hSmooth,
    fun _ hΓ ↦ primalLinearPart_unique reps hΓ⟩

/-- Dual directional recovery: $W_Y(E) - W_Y(F) = m_0(F - E)$ for every smooth inverse-chart curve
$F \in Y \cap C^\infty([0, 1])$. -/
theorem W_Y_equalityCurve_sub_eq_dualLinearPart (reps : AffineReps r)
    {F : C(unitInterval, ℝ)} (hF : F ∈ InverseLorenzDomain) (hSmooth : F ∈ SmoothIcc) :
    reps.W_Y equalityCurve - reps.W_Y F =
      dualLinearPart reps
        ⟨F - equalityCurve, inverse_sub_equalityCurve_mem_smoothDirection hF hSmooth⟩ := by
  rw [dualLinearPart_eq_chartLinearMap]
  have hrec := chartLinearMap_recovery (isAffineOn_neg_W_Y reps)
    equalityCurve_mem_inverseLorenzDomain (fun _ hP ↦ ⟨hP.1, hP.2.1⟩)
    (equalityCurve_add_smul_refGap_mem_smoothIcc isReferenceGap_defaultReferenceGap (1 / 2))
    isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
    (fun h _ ht ↦ dualPerturb_mem_inverseLorenzDomain
      isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one h ht)
    hF hSmooth (inverse_sub_equalityCurve_mem_smoothDirection hF hSmooth)
  linarith

/-- Uniqueness of the dual linear part $m_0$ among all linear functionals on $V$ recovering
$W_Y(E) - W_Y(F)$ on $Y \cap C^\infty([0, 1])$. -/
theorem dualLinearPart_unique (reps : AffineReps r) {Γ : SmoothDirection →ₗ[ℝ] ℝ}
    (hΓ : ∀ ⦃F : C(unitInterval, ℝ)⦄ (hF : F ∈ InverseLorenzDomain) (hSmooth : F ∈ SmoothIcc),
      reps.W_Y equalityCurve - reps.W_Y F =
        Γ ⟨F - equalityCurve, inverse_sub_equalityCurve_mem_smoothDirection hF hSmooth⟩) :
    Γ = dualLinearPart reps := by
  rw [dualLinearPart_eq_chartLinearMap]
  exact chartLinearMap_unique (isAffineOn_neg_W_Y reps) (fun _ hP ↦ ⟨hP.1, hP.2.1⟩)
    (equalityCurve_add_smul_refGap_mem_smoothIcc isReferenceGap_defaultReferenceGap (1 / 2))
    isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one
    (fun h _ ht ↦ dualPerturb_mem_inverseLorenzDomain
      isReferenceGap_defaultReferenceGap half_mem_Ioo_zero_one h ht)
    (fun _ hPD hPsmooth _ ↦ by linarith [hΓ hPD hPsmooth])

/-- Existence and uniqueness of the unnormalized dual linear part $m_0 : V \to \mathbb{R}$. -/
theorem existsUnique_dualLinearPart (reps : AffineReps r) :
    ∃! m₀ : SmoothDirection →ₗ[ℝ] ℝ,
      ∀ ⦃F : C(unitInterval, ℝ)⦄ (hF : F ∈ InverseLorenzDomain) (hSmooth : F ∈ SmoothIcc),
        reps.W_Y equalityCurve - reps.W_Y F =
          m₀ ⟨F - equalityCurve, inverse_sub_equalityCurve_mem_smoothDirection hF hSmooth⟩ :=
  ⟨dualLinearPart reps,
    fun _ hF hSmooth ↦ W_Y_equalityCurve_sub_eq_dualLinearPart reps hF hSmooth,
    fun _ hΓ ↦ dualLinearPart_unique reps hΓ⟩

/-- Primal deficiency formula $D_U(L) = T_0(E - L)$ on $\mathcal{L} \cap C^\infty([0, 1])$. -/
theorem primalDeficiency_eq_primalLinearPart (reps : AffineReps r)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    primalDeficiency reps L =
      primalLinearPart reps
        ⟨equalityCurve - L, equalityCurve_sub_mem_smoothDirection hL hSmooth⟩ := by
  have hneg : (⟨equalityCurve - L, equalityCurve_sub_mem_smoothDirection hL hSmooth⟩ :
      SmoothDirection) =
      -⟨L - equalityCurve, sub_equalityCurve_mem_smoothDirection hL hSmooth⟩ := by
    apply Subtype.ext; ext x; simp
  rw [primalDeficiency_def, hneg, map_neg,
    ← U_sub_equalityCurve_eq_primalLinearPart reps hL hSmooth]
  ring

/-- Dual deficiency formula $D_W(L) = m_0(L^{-1} - E)$ for $L \in \mathcal{L}^\uparrow$ with
$L^{-1} \in C^\infty([0, 1])$. -/
theorem dualDeficiency_eq_dualLinearPart (reps : AffineReps r)
    {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hSmooth : curveInv L ∈ SmoothIcc) :
    dualDeficiency reps L =
      dualLinearPart reps ⟨curveInv L - equalityCurve,
        inverse_sub_equalityCurve_mem_smoothDirection
          (curveInv_mem_inverseLorenzDomain hL) hSmooth⟩ := by
  rw [dualDeficiency_eq_W_Y_sub,
    W_Y_equalityCurve_sub_eq_dualLinearPart reps (curveInv_mem_inverseLorenzDomain hL) hSmooth]

/-! ### 4. Positivity and Unnormalized Weighted Bounds -/

/-- Positivity of $T_0$: if $h \in V$ is pointwise nonnegative on $[0, 1]$, then $T_0(h) \ge 0$. -/
theorem primalLinearPart_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {h : SmoothDirection} (hh : ∀ x : unitInterval, 0 ≤ h.1 x) :
    0 ≤ primalLinearPart reps h := by
  let q₀ := defaultReferenceGap
  have hq₀ := isReferenceGap_defaultReferenceGap
  let B := equalityCurve - (1 / 2 : ℝ) • q₀
  let t := admStep q₀ (1 / 2) h.1
  have ht_pos : 0 < t := admStep_pos hq₀ half_mem_Ioo_zero_one h.1
  have ht_adm : t ∈ admStepInterval q₀ (1 / 2) h.1 := admStep_mem hq₀ half_mem_Ioo_zero_one h.1
  have hB_dom : B ∈ LorenzDomain :=
    (equalityCurve_sub_smul_refGap_mem_strictLorenzDomain hq₀ half_mem_Ioo_zero_one).1
  have hBt_dom : B + t • h.1 ∈ LorenzDomain :=
    (primalPerturb_mem_strictLorenzDomain hq₀ half_mem_Ioo_zero_one h ht_adm).1
  have hmono : reps.U B ≤ reps.U (B + t • h.1) :=
    U_mono_of_pointwise reps hr.weakDominance hBt_dom hB_dom fun x ↦ by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ht_pos.le (hh x)]
  have hinc := sub_eq_mul_dirSlope reps.affine_U hq₀ half_mem_Ioo_zero_one
    (fun v _ hv ↦ (primalPerturb_mem_strictLorenzDomain hq₀ half_mem_Ioo_zero_one v hv).1)
    h ht_adm
  rw [primalLinearPart_eq_chartLinearMap]
  exact nonneg_of_mul_nonneg_right (by change 0 ≤ t * dirSlope _ _ _ _ h; linarith) ht_pos

/-- Positivity of $m_0$: if $h \in V$ is pointwise nonnegative on $[0, 1]$, then $m_0(h) \ge 0$. -/
theorem dualLinearPart_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {h : SmoothDirection} (hh : ∀ x : unitInterval, 0 ≤ h.1 x) :
    0 ≤ dualLinearPart reps h := by
  let q₀ := defaultReferenceGap
  have hq₀ := isReferenceGap_defaultReferenceGap
  let B := equalityCurve + (1 / 2 : ℝ) • q₀
  let t := admStep q₀ (1 / 2) h.1
  have ht_pos : 0 < t := admStep_pos hq₀ half_mem_Ioo_zero_one h.1
  have ht_adm : t ∈ admStepInterval q₀ (1 / 2) h.1 := admStep_mem hq₀ half_mem_Ioo_zero_one h.1
  have hB_dom : B ∈ InverseLorenzDomain :=
    equalityCurve_add_smul_refGap_mem_inverseLorenzDomain hq₀ half_mem_Ioo_zero_one
  have hBt_dom : B + t • h.1 ∈ InverseLorenzDomain :=
    dualPerturb_mem_inverseLorenzDomain hq₀ half_mem_Ioo_zero_one h ht_adm
  have hanti : reps.W_Y (B + t • h.1) ≤ reps.W_Y B :=
    W_Y_anti_of_pointwise reps hr.weakDominance hBt_dom hB_dom fun x ↦ by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ht_pos.le (hh x)]
  have hinc := sub_eq_mul_dirSlope (isAffineOn_neg_W_Y reps) hq₀ half_mem_Ioo_zero_one
    (fun v _ hv ↦ dualPerturb_mem_inverseLorenzDomain hq₀ half_mem_Ioo_zero_one v hv)
    h ht_adm
  rw [dualLinearPart_eq_chartLinearMap]
  have hnn : 0 ≤ t * dirSlope (fun F ↦ -reps.W_Y F) B q₀ (1 / 2) h := by linarith
  exact nonneg_of_mul_nonneg_right hnn ht_pos

private theorem abs_apply_le_norm_divRefGap_mul {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    (h : SmoothDirection) (x : unitInterval) : |h.1 x| ≤ ‖divRefGap q h.1‖ * q x := by
  have hfac : h.1 x = q x * divRefGap q h.1 x := by
    simpa [ContinuousMap.mul_apply] using
      (congr_arg (fun f : C(unitInterval, ℝ) ↦ f x) (mul_divRefGap hq h.2)).symm
  rw [hfac, abs_mul, abs_of_nonneg (refGap_nonneg hq x), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ContinuousMap.norm_coe_le_norm (divRefGap q h.1) x) (refGap_nonneg hq x)

/-- Unnormalized primal weighted bound $|T_0(h)| \le \|h / q\|_\infty T_0(q)$. -/
theorem abs_primalLinearPart_le_norm_divRefGap (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    |primalLinearPart reps h| ≤
      ‖divRefGap q h.1‖ * primalLinearPart reps ⟨q, hq.mem_smoothDirection⟩ := by
  let M := ‖divRefGap q h.1‖
  let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
  have h_sub : 0 ≤ primalLinearPart reps (M • qDir - h) :=
    primalLinearPart_nonneg hr reps (h := M • qDir - h) fun x ↦ by
      have hb := (abs_le.mp (abs_apply_le_norm_divRefGap_mul hq h x)).2
      change 0 ≤ M * q x - h.1 x; linarith
  have h_add : 0 ≤ primalLinearPart reps (M • qDir + h) :=
    primalLinearPart_nonneg hr reps (h := M • qDir + h) fun x ↦ by
      have hb := (abs_le.mp (abs_apply_le_norm_divRefGap_mul hq h x)).1
      change 0 ≤ M * q x + h.1 x; linarith
  rw [map_sub, map_smul, smul_eq_mul] at h_sub
  rw [map_add, map_smul, smul_eq_mul] at h_add
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unnormalized dual weighted bound $|m_0(h)| \le \|h / q\|_\infty m_0(q)$. -/
theorem abs_dualLinearPart_le_norm_divRefGap (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    |dualLinearPart reps h| ≤
      ‖divRefGap q h.1‖ * dualLinearPart reps ⟨q, hq.mem_smoothDirection⟩ := by
  let M := ‖divRefGap q h.1‖
  let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
  have h_sub : 0 ≤ dualLinearPart reps (M • qDir - h) :=
    dualLinearPart_nonneg hr reps (h := M • qDir - h) fun x ↦ by
      have hb := (abs_le.mp (abs_apply_le_norm_divRefGap_mul hq h x)).2
      change 0 ≤ M * q x - h.1 x; linarith
  have h_add : 0 ≤ dualLinearPart reps (M • qDir + h) :=
    dualLinearPart_nonneg hr reps (h := M • qDir + h) fun x ↦ by
      have hb := (abs_le.mp (abs_apply_le_norm_divRefGap_mul hq h x)).1
      change 0 ≤ M * q x + h.1 x; linarith
  rw [map_sub, map_smul, smul_eq_mul] at h_sub
  rw [map_add, map_smul, smul_eq_mul] at h_add
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 5. Strictly Positive Scales, Reference Quotients, and Normalized Functionals -/

/-- The primal scale constant $\sigma_U := T_0(q)$ associated to a reference direction $q \in V$
(defaulting to $0$ outside $V$). -/
noncomputable def primalScale (reps : AffineReps r) (q : C(unitInterval, ℝ)) : ℝ :=
  @dite _ (q ∈ SmoothDirection) (Classical.propDecidable _)
    (fun hq ↦ primalLinearPart reps ⟨q, hq⟩) (fun _ ↦ 0)

theorem primalScale_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    primalScale reps q =
      @dite _ (q ∈ SmoothDirection) (Classical.propDecidable _)
        (fun hq ↦ primalLinearPart reps ⟨q, hq⟩) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem primalScale_of_mem_smoothDirection (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection) :
    primalScale reps q = primalLinearPart reps ⟨q, hq⟩ :=
  dite_eq_left_of_eq_true (eq_true hq)

theorem primalScale_of_isReferenceGap (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    primalScale reps q = primalLinearPart reps ⟨q, hq.mem_smoothDirection⟩ :=
  primalScale_of_mem_smoothDirection reps hq.mem_smoothDirection

/-- The dual scale constant $\sigma_W := m_0(q)$ associated to a reference direction $q \in V$
(defaulting to $0$ outside $V$). -/
noncomputable def dualScale (reps : AffineReps r) (q : C(unitInterval, ℝ)) : ℝ :=
  @dite _ (q ∈ SmoothDirection) (Classical.propDecidable _)
    (fun hq ↦ dualLinearPart reps ⟨q, hq⟩) (fun _ ↦ 0)

theorem dualScale_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    dualScale reps q =
      @dite _ (q ∈ SmoothDirection) (Classical.propDecidable _)
        (fun hq ↦ dualLinearPart reps ⟨q, hq⟩) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem dualScale_of_mem_smoothDirection (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection) :
    dualScale reps q = dualLinearPart reps ⟨q, hq⟩ :=
  dite_eq_left_of_eq_true (eq_true hq)

theorem dualScale_of_isReferenceGap (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    dualScale reps q = dualLinearPart reps ⟨q, hq.mem_smoothDirection⟩ :=
  dualScale_of_mem_smoothDirection reps hq.mem_smoothDirection

/-- Smoothness of the inverse curve $(E - t q)^{-1}$ on $[0, 1]$ for $q$ a reference gap and
$t \in (0, 1)$. -/
theorem curveInv_sub_smul_refGap_mem_smoothIcc {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    curveInv (equalityCurve - t • q) ∈ SmoothIcc := by
  let R := equalityCurve - t • q
  let G := curveInv R
  have hR_strict : R ∈ StrictLorenzDomain :=
    equalityCurve_sub_smul_refGap_mem_strictLorenzDomain hq ht
  have hR_sm : R ∈ SmoothIcc := equalityCurve_sub_smul_refGap_mem_smoothIcc hq t
  have hinv := invertible_of_mem_strictLorenzDomain hR_strict
  have hR'_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < derivIcc R x := fun x hx ↦ by
    rw [derivIcc_sub equalityCurve_mem_smoothIcc
      (smul_mem_smoothIcc t hq.mem_smoothDirection.1) hx,
      derivIcc_equalityCurve hx, derivIcc_smul t hq.mem_smoothDirection.1 hx]
    have hq_le : derivIcc q x ≤ 1 := by
      have h1 := abs_derivIcc_le_norm_of_smooth hq.mem_smoothDirection.1 hx
      rw [hq.norm_deriv_eq_one] at h1; exact le_of_abs_le h1
    linarith [mul_le_mul_of_nonneg_left hq_le ht.1.le, ht.2]
  have hmaps : Set.MapsTo (extendIcc G) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun y _ ↦ extendIcc_curveInv_mem_Icc hinv y
  have hG_deriv : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (extendIcc G) ((derivIcc R (extendIcc G y))⁻¹) (Set.Icc 0 1) y := by
    intro y hy
    have hGy : extendIcc G y ∈ Set.Icc (0 : ℝ) 1 := extendIcc_curveInv_mem_Icc hinv y
    have hf' : derivIcc R (extendIcc G y) ≠ 0 := (hR'_pos _ hGy).ne'
    have hst : Tendsto (extendIcc G) (𝓝[Set.Icc 0 1] y) (𝓝[Set.Icc 0 1] (extendIcc G y)) :=
      (continuous_extendIcc G).continuousWithinAt.tendsto_nhdsWithin hmaps
    have hcomp_ev : extendIcc R ∘ extendIcc G =ᶠ[𝓝[Set.Icc 0 1] y] id :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦
        extendIcc_extendIcc_curveInv hinv hz)
    let f'symm : ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivIcc R (extendIcc G y))⁻¹
    have hleft : Function.LeftInverse f'symm
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivIcc R (extendIcc G y))) :=
      fun u ↦ by simp [f'symm, hf']
    have hfd := (HasFDerivWithinAt.of_comp_of_leftInverse hst
      (hasDerivWithinAt_extendIcc hR_sm hGy).hasFDerivWithinAt
      (hasDerivWithinAt_id y (Set.Icc 0 1)).hasFDerivWithinAt hcomp_ev hleft hy).hasDerivWithinAt
    simpa [f'symm] using hfd
  have hphi : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (derivIcc R x)⁻¹) (Set.Icc 0 1) :=
    (contDiffOn_derivIcc hR_sm).inv fun x hx ↦ (hR'_pos x hx).ne'
  rw [mem_smoothIcc_iff, contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_extendIcc G (Set.Icc 0 1))
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one]
    refine ⟨fun y hy ↦ (hG_deriv y hy).differentiableWithinAt, by simp, ?_⟩
    refine ((hphi.of_le (WithTop.coe_le_coe.mpr le_top)).comp ih hmaps).congr fun y hy ↦ ?_
    exact (hG_deriv y hy).derivWithin (uniqueDiffOn_Icc_zero_one y hy)

/-- Strict positivity of the primal scale $\sigma_U = T_0(q) > 0$ for any reference gap $q$. -/
theorem primalScale_pos (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) : 0 < primalScale reps q := by
  rw [primalScale_of_isReferenceGap reps hq]
  refine lt_of_le_of_ne
    (primalLinearPart_nonneg hr reps (h := ⟨q, hq.mem_smoothDirection⟩) (refGap_nonneg hq))
    fun hzero ↦ ?_
  have hT0_zero : ∀ h : SmoothDirection, primalLinearPart reps h = 0 := fun h ↦ by
    have hb := abs_primalLinearPart_le_norm_divRefGap hr reps hq h
    rw [← hzero, mul_zero] at hb; exact abs_nonpos_iff.mp hb
  have hU_const : ∀ L ∈ LorenzDomain, reps.U L = reps.U equalityCurve := fun L hL ↦ by
    by_contra hne
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuousOn reps.continuousOn_U hL
      (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_norm_bernsteinCurve_sub L).eventually (Iio_mem_nhds hδ_pos))
    let n := max N 2
    have hBn_dom : bernsteinCurve n L ∈ LorenzDomain :=
      bernsteinCurve_mem_lorenzDomain hL (le_max_right N 2)
    have hrec := U_sub_equalityCurve_eq_primalLinearPart reps hBn_dom
      (bernsteinCurve_mem_smoothIcc n L)
    rw [hT0_zero] at hrec
    have hU_Bn : reps.U (bernsteinCurve n L) = reps.U equalityCurve := by linarith
    have hlt := hδ hBn_dom (hN n (le_max_left N 2))
    rw [hU_Bn, abs_sub_comm] at hlt; exact lt_irrefl _ hlt
  obtain ⟨x, y, hx, hy, hxy⟩ := reps.nonconst_U
  exact hxy (by rw [hU_const x hx, hU_const y hy])

/-- Strict positivity of the dual scale $\sigma_W = m_0(q) > 0$ for any reference gap $q$. -/
theorem dualScale_pos (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) : 0 < dualScale reps q := by
  rw [dualScale_of_isReferenceGap reps hq]
  refine lt_of_le_of_ne
    (dualLinearPart_nonneg hr reps (h := ⟨q, hq.mem_smoothDirection⟩) (refGap_nonneg hq))
    fun hzero ↦ ?_
  have hm0_zero : ∀ h : SmoothDirection, dualLinearPart reps h = 0 := fun h ↦ by
    have hb := abs_dualLinearPart_le_norm_divRefGap hr reps hq h
    rw [← hzero, mul_zero] at hb; exact abs_nonpos_iff.mp hb
  let R := equalityCurve - (1 / 2 : ℝ) • q
  have hR_strict : R ∈ StrictLorenzDomain :=
    equalityCurve_sub_smul_refGap_mem_strictLorenzDomain hq half_mem_Ioo_zero_one
  have hR_sm : R ∈ SmoothIcc := equalityCurve_sub_smul_refGap_mem_smoothIcc hq (1 / 2)
  have hG_sm : curveInv R ∈ SmoothIcc :=
    curveInv_sub_smul_refGap_mem_smoothIcc hq half_mem_Ioo_zero_one
  have hER_eq : (⟨equalityCurve - R, equalityCurve_sub_mem_smoothDirection hR_strict.1 hR_sm⟩ :
      SmoothDirection) = (1 / 2 : ℝ) • ⟨q, hq.mem_smoothDirection⟩ := by
    apply Subtype.ext; ext x; simp [R]
  have hDU_pos : primalDeficiency reps equalityCurve < primalDeficiency reps R := by
    rw [primalDeficiency_equalityCurve, primalDeficiency_eq_primalLinearPart reps hR_strict.1 hR_sm,
      hER_eq, map_smul, smul_eq_mul, ← primalScale_of_isReferenceGap reps hq]
    exact mul_pos (by norm_num) (primalScale_pos hr reps hq)
  have hDW_lt :=
    (primalDeficiency_lt_iff_dualDeficiency_lt reps equalityCurve_mem_strictLorenzDomain
      hR_strict).mp hDU_pos
  rw [dualDeficiency_equalityCurve, dualDeficiency_eq_dualLinearPart reps hR_strict hG_sm,
    hm0_zero] at hDW_lt
  exact lt_irrefl 0 hDW_lt

/-- Reference-curve difference quotient identity $\sigma_U = \frac{U(E) - U(E - \tau q)}{\tau}$ for
every $\tau \in (0, 1)$. -/
theorem primalScale_eq_quotient (reps : AffineReps r) {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    primalScale reps q = (reps.U equalityCurve - reps.U (equalityCurve - τ • q)) / τ := by
  have hB_dom : equalityCurve - τ • q ∈ LorenzDomain :=
    (equalityCurve_sub_smul_refGap_mem_strictLorenzDomain hq hτ).1
  have hB_sm : equalityCurve - τ • q ∈ SmoothIcc :=
    equalityCurve_sub_smul_refGap_mem_smoothIcc hq τ
  have hrec := U_sub_equalityCurve_eq_primalLinearPart reps hB_dom hB_sm
  have hdir : (⟨equalityCurve - τ • q - equalityCurve,
      sub_equalityCurve_mem_smoothDirection hB_dom hB_sm⟩ : SmoothDirection) =
      -(τ • ⟨q, hq.mem_smoothDirection⟩) := by apply Subtype.ext; ext x; simp
  rw [hdir, map_neg, map_smul, smul_eq_mul, ← primalScale_of_isReferenceGap reps hq] at hrec
  field_simp [hτ.1.ne']; linarith

/-- Reference-curve difference quotient identity $\sigma_W = \frac{W_Y(E) - W_Y(E + \tau q)}{\tau}$
for every $\tau \in (0, 1)$. -/
theorem dualScale_eq_quotient (reps : AffineReps r) {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    dualScale reps q = (reps.W_Y equalityCurve - reps.W_Y (equalityCurve + τ • q)) / τ := by
  have hB_dom : equalityCurve + τ • q ∈ InverseLorenzDomain :=
    equalityCurve_add_smul_refGap_mem_inverseLorenzDomain hq hτ
  have hB_sm : equalityCurve + τ • q ∈ SmoothIcc :=
    equalityCurve_add_smul_refGap_mem_smoothIcc hq τ
  have hrec := W_Y_equalityCurve_sub_eq_dualLinearPart reps hB_dom hB_sm
  have hdir : (⟨equalityCurve + τ • q - equalityCurve,
      inverse_sub_equalityCurve_mem_smoothDirection hB_dom hB_sm⟩ : SmoothDirection) =
      τ • ⟨q, hq.mem_smoothDirection⟩ := by apply Subtype.ext; ext x; simp
  rw [hdir, map_smul, smul_eq_mul, ← dualScale_of_isReferenceGap reps hq] at hrec
  rw [hrec]
  exact (mul_div_cancel_left₀ (dualScale reps q) hτ.1.ne').symm

/-- The normalized primal linear functional $T := \sigma_U^{-1} T_0 : V \to \mathbb{R}$. -/
noncomputable def normPrimalFunctional (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    SmoothDirection →ₗ[ℝ] ℝ :=
  (primalScale reps q)⁻¹ • primalLinearPart reps

theorem normPrimalFunctional_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    normPrimalFunctional reps q = (primalScale reps q)⁻¹ • primalLinearPart reps := rfl

@[simp, grind =]
theorem normPrimalFunctional_apply (reps : AffineReps r) (q : C(unitInterval, ℝ))
    (h : SmoothDirection) :
    normPrimalFunctional reps q h = primalLinearPart reps h / primalScale reps q := by
  rw [normPrimalFunctional_def, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- The normalized dual linear functional $m := \sigma_W^{-1} m_0 : V \to \mathbb{R}$. -/
noncomputable def normDualFunctional (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    SmoothDirection →ₗ[ℝ] ℝ :=
  (dualScale reps q)⁻¹ • dualLinearPart reps

theorem normDualFunctional_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    normDualFunctional reps q = (dualScale reps q)⁻¹ • dualLinearPart reps := rfl

@[simp, grind =]
theorem normDualFunctional_apply (reps : AffineReps r) (q : C(unitInterval, ℝ))
    (h : SmoothDirection) :
    normDualFunctional reps q h = dualLinearPart reps h / dualScale reps q := by
  rw [normDualFunctional_def, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- Normalization $T(q) = 1$ for the normalized primal functional. -/
theorem normPrimalFunctional_refGap (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normPrimalFunctional reps q ⟨q, hq.mem_smoothDirection⟩ = 1 := by
  rw [normPrimalFunctional_apply, ← primalScale_of_isReferenceGap reps hq,
    div_self (primalScale_pos hr reps hq).ne']

/-- Proof-irrelevant variant of $T(q) = 1$ for any witness $q \in V$. -/
theorem normPrimalFunctional_apply_self (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (hq_dir : q ∈ SmoothDirection) :
    normPrimalFunctional reps q ⟨q, hq_dir⟩ = 1 :=
  normPrimalFunctional_refGap hr reps hq

/-- Normalization $m(q) = 1$ for the normalized dual functional. -/
theorem normDualFunctional_refGap (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normDualFunctional reps q ⟨q, hq.mem_smoothDirection⟩ = 1 := by
  rw [normDualFunctional_apply, ← dualScale_of_isReferenceGap reps hq,
    div_self (dualScale_pos hr reps hq).ne']

/-- Proof-irrelevant variant of $m(q) = 1$ for any witness $q \in V$. -/
theorem normDualFunctional_apply_self (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (hq_dir : q ∈ SmoothDirection) :
    normDualFunctional reps q ⟨q, hq_dir⟩ = 1 :=
  normDualFunctional_refGap hr reps hq

/-- Unnormalized recovery $T_0 = \sigma_U T$. -/
theorem primalLinearPart_eq_primalScale_smul (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    primalLinearPart reps = primalScale reps q • normPrimalFunctional reps q := by
  rw [normPrimalFunctional_def, smul_smul, mul_inv_cancel₀ (primalScale_pos hr reps hq).ne',
    one_smul]

/-- Unnormalized recovery $m_0 = \sigma_W m$. -/
theorem dualLinearPart_eq_dualScale_smul (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    dualLinearPart reps = dualScale reps q • normDualFunctional reps q := by
  rw [normDualFunctional_def, smul_smul, mul_inv_cancel₀ (dualScale_pos hr reps hq).ne',
    one_smul]

/-- Positivity of the normalized primal functional $T$: $h \ge 0 \implies T(h) \ge 0$. -/
theorem normPrimalFunctional_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {h : SmoothDirection}
    (hh : ∀ x : unitInterval, 0 ≤ h.1 x) : 0 ≤ normPrimalFunctional reps q h := by
  rw [normPrimalFunctional_apply]
  exact div_nonneg (primalLinearPart_nonneg hr reps hh) (primalScale_pos hr reps hq).le

/-- Positivity of the normalized dual functional $m$: $h \ge 0 \implies m(h) \ge 0$. -/
theorem normDualFunctional_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {h : SmoothDirection}
    (hh : ∀ x : unitInterval, 0 ≤ h.1 x) : 0 ≤ normDualFunctional reps q h := by
  rw [normDualFunctional_apply]
  exact div_nonneg (dualLinearPart_nonneg hr reps hh) (dualScale_pos hr reps hq).le

/-- Weighted bound $|T(h)| \le \|h / q\|_\infty$ for the normalized primal functional. -/
theorem abs_normPrimalFunctional_le_norm_divRefGap (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    |normPrimalFunctional reps q h| ≤ ‖divRefGap q h.1‖ := by
  have hσ := primalScale_pos hr reps hq
  rw [normPrimalFunctional_apply, abs_div, abs_of_pos hσ, div_le_iff₀ hσ,
    primalScale_of_isReferenceGap reps hq]
  exact abs_primalLinearPart_le_norm_divRefGap hr reps hq h

/-- Weighted bound $|m(h)| \le \|h / q\|_\infty$ for the normalized dual functional. -/
theorem abs_normDualFunctional_le_norm_divRefGap (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    |normDualFunctional reps q h| ≤ ‖divRefGap q h.1‖ := by
  have hσ := dualScale_pos hr reps hq
  rw [normDualFunctional_apply, abs_div, abs_of_pos hσ, div_le_iff₀ hσ,
    dualScale_of_isReferenceGap reps hq]
  exact abs_dualLinearPart_le_norm_divRefGap hr reps hq h

/-- Derivative norm bound $|T(h)| \le C_q \|h'\|_\infty$ for the normalized primal functional. -/
theorem abs_normPrimalFunctional_le (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    |normPrimalFunctional reps q h| ≤ refScaleConst q * ‖smoothDeriv h.1‖ :=
  le_trans (abs_normPrimalFunctional_le_norm_divRefGap hr reps hq h) (norm_divRefGap_le hq h.2)

/-- Derivative norm bound $|m(h)| \le C_q \|h'\|_\infty$ for the normalized dual functional. -/
theorem abs_normDualFunctional_le (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    |normDualFunctional reps q h| ≤ refScaleConst q * ‖smoothDeriv h.1‖ :=
  le_trans (abs_normDualFunctional_le_norm_divRefGap hr reps hq h) (norm_divRefGap_le hq h.2)

/-- Combined weighted bound $\max\{|T(h)|, |m(h)|\} \le \|h / q\|_\infty \le C_q \|h'\|_\infty$ on
$V$. -/
theorem max_abs_normFunctionals_le (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    max |normPrimalFunctional reps q h| |normDualFunctional reps q h| ≤ ‖divRefGap q h.1‖ ∧
      ‖divRefGap q h.1‖ ≤ refScaleConst q * ‖smoothDeriv h.1‖ :=
  ⟨max_le (abs_normPrimalFunctional_le_norm_divRefGap hr reps hq h)
      (abs_normDualFunctional_le_norm_divRefGap hr reps hq h),
    norm_divRefGap_le hq h.2⟩

/-! ### 6. Normalized Directional Gaps and Common Fibres -/

/-- The normalized primal directional gap $d_U(L) := D_U(L) / \sigma_U$. -/
noncomputable def normPrimalGap (reps : AffineReps r) (q L : C(unitInterval, ℝ)) : ℝ :=
  primalDeficiency reps L / primalScale reps q

theorem normPrimalGap_def (reps : AffineReps r) (q L : C(unitInterval, ℝ)) :
    normPrimalGap reps q L = primalDeficiency reps L / primalScale reps q := rfl

@[simp]
theorem normPrimalGap_equalityCurve (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    normPrimalGap reps q equalityCurve = 0 := by simp [normPrimalGap]

/-- The normalized dual directional gap $d_W(L) := D_W(L) / \sigma_W$. -/
noncomputable def normDualGap (reps : AffineReps r) (q L : C(unitInterval, ℝ)) : ℝ :=
  dualDeficiency reps L / dualScale reps q

theorem normDualGap_def (reps : AffineReps r) (q L : C(unitInterval, ℝ)) :
    normDualGap reps q L = dualDeficiency reps L / dualScale reps q := rfl

@[simp]
theorem normDualGap_equalityCurve (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    normDualGap reps q equalityCurve = 0 := by simp [normDualGap]

/-- Nonnegativity of $d_U(L)$ on $\mathcal{L}$. -/
theorem normPrimalGap_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) : 0 ≤ normPrimalGap reps q L :=
  div_nonneg (primalDeficiency_nonneg reps hr.weakDominance hL) (primalScale_pos hr reps hq).le

/-- Nonnegativity of $d_W(L)$ on $\mathcal{L}^\uparrow$. -/
theorem normDualGap_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) : 0 ≤ normDualGap reps q L :=
  div_nonneg (dualDeficiency_nonneg reps hr.weakDominance hL) (dualScale_pos hr reps hq).le

/-- Primal-mixture affinity of $d_U$ on $\mathcal{L}$. -/
theorem normPrimalGap_primalMixture (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) {L M : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    normPrimalGap reps q (primalMixture l L M) =
      l * normPrimalGap reps q L + (1 - l) * normPrimalGap reps q M := by
  rw [normPrimalGap_def, normPrimalGap_def, normPrimalGap_def,
    primalDeficiency_primalMixture reps hl hL hM]
  ring

/-- Dual-mixture affinity of $d_W$ on $\mathcal{L}^\uparrow$. -/
theorem normDualGap_dualMixture (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) {L M : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    normDualGap reps q (dualMixture l L M) =
      l * normDualGap reps q L + (1 - l) * normDualGap reps q M := by
  rw [normDualGap_def, normDualGap_def, normDualGap_def,
    dualDeficiency_dualMixture reps hl hL hM]
  ring

/-- Smooth primal directional gap identity $d_U(L) = T(E - L)$ for
$L \in \mathcal{L} \cap C^\infty([0, 1])$. -/
theorem normPrimalGap_eq_normPrimalFunctional (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    normPrimalGap reps q L =
      normPrimalFunctional reps q
        ⟨equalityCurve - L, equalityCurve_sub_mem_smoothDirection hL hSmooth⟩ := by
  rw [normPrimalGap_def, normPrimalFunctional_apply,
    primalDeficiency_eq_primalLinearPart reps hL hSmooth]

/-- Smooth dual directional gap identity $d_W(L) = m(L^{-1} - E)$ for
$L \in \mathcal{L}^\uparrow$ with $L^{-1} \in C^\infty([0, 1])$. -/
theorem normDualGap_eq_normDualFunctional (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hSmooth : curveInv L ∈ SmoothIcc) :
    normDualGap reps q L =
      normDualFunctional reps q ⟨curveInv L - equalityCurve,
        inverse_sub_equalityCurve_mem_smoothDirection
          (curveInv_mem_inverseLorenzDomain hL) hSmooth⟩ := by
  rw [normDualGap_def, normDualFunctional_apply,
    dualDeficiency_eq_dualLinearPart reps hL hSmooth]

/-- Scaled primal deficiency identity $D_U(L) = \sigma_U T(E - L)$ on
$\mathcal{L} \cap C^\infty([0, 1])$. -/
theorem primalDeficiency_eq_primalScale_mul_normPrimalFunctional (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    primalDeficiency reps L =
      primalScale reps q * normPrimalFunctional reps q
        ⟨equalityCurve - L, equalityCurve_sub_mem_smoothDirection hL hSmooth⟩ := by
  rw [← normPrimalGap_eq_normPrimalFunctional reps q hL hSmooth, normPrimalGap_def,
    mul_div_cancel₀ _ (primalScale_pos hr reps hq).ne']

/-- Scaled primal difference identity $U(L) - U(E) = \sigma_U T(L - E)$ on
$\mathcal{L} \cap C^\infty([0, 1])$. -/
theorem U_sub_equalityCurve_eq_primalScale_mul_normPrimalFunctional (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    reps.U L - reps.U equalityCurve =
      primalScale reps q * normPrimalFunctional reps q
        ⟨L - equalityCurve, sub_equalityCurve_mem_smoothDirection hL hSmooth⟩ := by
  rw [normPrimalFunctional_apply, mul_div_cancel₀ _ (primalScale_pos hr reps hq).ne',
    U_sub_equalityCurve_eq_primalLinearPart reps hL hSmooth]

/-- Common level-set equivalence $d_U(L) = d_U(M) \iff d_W(L) = d_W(M)$ on
$\mathcal{L}^\uparrow$. -/
theorem normPrimalGap_eq_iff_normDualGap_eq (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L M : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    normPrimalGap reps q L = normPrimalGap reps q M ↔
      normDualGap reps q L = normDualGap reps q M := by
  rw [normPrimalGap_def, normPrimalGap_def, normDualGap_def, normDualGap_def,
    div_left_inj₀ (primalScale_pos hr reps hq).ne',
    div_left_inj₀ (dualScale_pos hr reps hq).ne']
  exact primalDeficiency_eq_iff_dualDeficiency_eq reps hL hM

/-- Common strict-ordering equivalence $d_U(L) < d_U(M) \iff d_W(L) < d_W(M)$ on
$\mathcal{L}^\uparrow$. -/
theorem normPrimalGap_lt_iff_normDualGap_lt (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L M : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    normPrimalGap reps q L < normPrimalGap reps q M ↔
      normDualGap reps q L < normDualGap reps q M := by
  rw [normPrimalGap_def, normPrimalGap_def, normDualGap_def, normDualGap_def,
    div_lt_div_iff_of_pos_right (primalScale_pos hr reps hq),
    div_lt_div_iff_of_pos_right (dualScale_pos hr reps hq)]
  exact primalDeficiency_lt_iff_dualDeficiency_lt reps hL hM

/-- Common weak-ordering equivalence $d_U(L) \le d_U(M) \iff d_W(L) \le d_W(M)$ on
$\mathcal{L}^\uparrow$. -/
theorem normPrimalGap_le_iff_normDualGap_le (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L M : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    normPrimalGap reps q L ≤ normPrimalGap reps q M ↔
      normDualGap reps q L ≤ normDualGap reps q M := by
  rw [normPrimalGap_def, normPrimalGap_def, normDualGap_def, normDualGap_def,
    div_le_div_iff_of_pos_right (primalScale_pos hr reps hq),
    div_le_div_iff_of_pos_right (dualScale_pos hr reps hq)]
  exact primalDeficiency_le_iff_dualDeficiency_le reps hL hM

/-- Preference representation via the normalized primal gap: $d_U(L) \le d_U(M) \iff L \succsim M$
on $\mathcal{L}$. -/
theorem normPrimalGap_le_iff_rel (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L M : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    normPrimalGap reps q L ≤ normPrimalGap reps q M ↔ r L M := by
  rw [normPrimalGap_def, normPrimalGap_def,
    div_le_div_iff_of_pos_right (primalScale_pos hr reps hq),
    primalDeficiency_def, primalDeficiency_def, reps.represents_U hL hM]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2610_40312
