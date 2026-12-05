module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2608_08683.Defs
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dyadic Localization and Hilbert--Schmidt Size Bound

This module constructs the smooth Littlewood--Paley dyadic decomposition in $(x, y, t)$ for the
$(2+1)$-dimensional binomial oscillatory integral operator $T_\lambda$, establishes operator-norm
convergence $T_\lambda = \sum T_\lambda^{\ell,m,n}$, and proves the localized Hilbert--Schmidt
size bound $\|T_\lambda^{\ell,m,n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \lesssim
2^{(\ell+m+n)/2}$ (`\label{lem:size}`).

## Main declarations

* `Papers.arxiv_2608_08683.lpCutoff`, `Papers.arxiv_2608_08683.dyadicPhi`: canonical smooth
  bump function with radii $r_{\mathrm{in}} = 1, r_{\mathrm{out}} = 2$ and Littlewood--Paley
  dyadic cutoff $\varphi_j(s) = \varphi(2^{-j} s) - \varphi(2^{-(j-1)} s)$ supported in
  $\{2^{j-1} \le |s| \le 2^{j+1}\}$.
* `Papers.arxiv_2608_08683.dyadicAmp`, `Papers.arxiv_2608_08683.dyadicOscOp`: dyadically
  localized amplitude $a_{\ell,m,n}(x,y,t) = a(x,y,t)\varphi_\ell(x)\varphi_m(y)\varphi_n(t)$
  and bundled localized operator $T_\lambda^{\ell,m,n}$.
* `Papers.arxiv_2608_08683.exists_norm_iteratedDeriv_dyadicAmp_t_le`: uniform $t$-derivative
  estimates $|\partial_t^N a_{\ell,m,n}(x,y,t)| \le C 2^{-nN}$ for $N \in \{0, 1, 2\}$.
* `Papers.arxiv_2608_08683.norm_dyadicOscOp_le_size`,
  `Papers.arxiv_2608_08683.norm_dyadicOscOp_le_size_of_hasCompactSupport`: Lemma 2
  (`\label{lem:size}`) Hilbert--Schmidt size estimate
  $\|T_\lambda^{\ell,m,n}\| \le C A_{\ell,m,n}$.
* `Papers.arxiv_2608_08683.hasSum_dyadicOscOp`,
  `Papers.arxiv_2608_08683.norm_binomialOscOp_le_tsum_le_one`,
  `Papers.arxiv_2608_08683.hasSum_dyadicOscOp_le_zero`,
  `Papers.arxiv_2608_08683.norm_binomialOscOp_le_tsum_le_zero`: operator-norm convergence of
  the dyadic decomposition $T_\lambda = \sum T_\lambda^{\ell,m,n}$ for amplitudes supported in
  $[-1, 1]^3$.

## Source correspondence

* `L2-estimate.tex`:
  * Section 2.2 `\label{subsec:dyadic}`, `\label{eq:Tlmn_def}` (lines 465--523):
    `lpCutoff`, `dyadicPhi`, `dyadicAmp`, `dyadicOscOp`,
    `exists_norm_iteratedDeriv_dyadicAmp_t_le`, `hasSum_dyadicOscOp`,
    `norm_binomialOscOp_le_tsum_le_one`, `hasSum_dyadicOscOp_le_zero`,
    `norm_binomialOscOp_le_tsum_le_zero`.
  * Lemma 2 `\label{lem:size}` (lines 554--601):
    `norm_dyadicOscOp_le_size`, `norm_dyadicOscOp_le_size_of_hasCompactSupport`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2608_08683

/-! ### Littlewood--Paley Cutoff $\varphi_j$ on $\mathbb{R}$ -/

section Cutoff

/-- Canonical smooth radial bump function on $\mathbb{R}$ with $r_{\mathrm{in}} = 1$ and
$r_{\mathrm{out}} = 2$. -/
def lpCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

@[simp]
lemma lpCutoff_rIn : lpCutoff.rIn = 1 := by rw [lpCutoff]

@[simp]
lemma lpCutoff_rOut : lpCutoff.rOut = 2 := by rw [lpCutoff]

/-- Smooth Littlewood--Paley dyadic cutoff $\varphi_j(s)$ supported in
$\{s \in \mathbb{R} : 2^{j-1} \le |s| \le 2^{j+1}\}$. -/
def dyadicPhi (j : ℤ) (s : ℝ) : ℝ :=
  lpCutoff.littlewoodPaley j s

lemma dyadicPhi_def (j : ℤ) (s : ℝ) :
    dyadicPhi j s = lpCutoff.littlewoodPaley j s := by
  rw [dyadicPhi]

lemma dyadicPhi_apply (j : ℤ) (s : ℝ) :
    dyadicPhi j s =
      lpCutoff (((2 : ℝ) ^ j)⁻¹ * s) - lpCutoff (((2 : ℝ) ^ (j - 1))⁻¹ * s) := by
  rw [dyadicPhi_def, lpCutoff.littlewoodPaley_apply, smul_eq_mul, smul_eq_mul]

/-- Smoothness of each Littlewood--Paley cutoff $\varphi_j$. -/
theorem contDiff_dyadicPhi (j : ℤ) {n : ℕ∞} : ContDiff ℝ n (dyadicPhi j) := by
  rw [funext (dyadicPhi_def j)]
  exact lpCutoff.contDiff_littlewoodPaley j

/-- Continuity of each Littlewood--Paley cutoff $\varphi_j$. -/
theorem continuous_dyadicPhi (j : ℤ) : Continuous (dyadicPhi j) :=
  (contDiff_dyadicPhi (n := (⊤ : ℕ∞)) j).continuous

/-- Vanishing of $\varphi_j(s)$ for $|s| \le 2^{j-1}$. -/
theorem dyadicPhi_eq_zero_of_abs_le {j : ℤ} {s : ℝ} (hs : |s| ≤ (2 : ℝ) ^ (j - 1)) :
    dyadicPhi j s = 0 := by
  rw [dyadicPhi_def]
  apply lpCutoff.littlewoodPaley_eq_zero_of_norm_le
  simpa [Real.norm_eq_abs] using hs

/-- Vanishing of $\varphi_j(s)$ for $2^{j+1} \le |s|$. -/
theorem dyadicPhi_eq_zero_of_le_abs {j : ℤ} {s : ℝ} (hs : (2 : ℝ) ^ (j + 1) ≤ |s|) :
    dyadicPhi j s = 0 := by
  rw [dyadicPhi_def]
  apply lpCutoff.littlewoodPaley_eq_zero_of_le_norm
  rw [Real.norm_eq_abs, lpCutoff_rOut, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) j]
  exact hs

/-- Annular topological support containment
$\mathrm{supp}\,\varphi_j \subseteq \{s : 2^{j-1} \le |s| \le 2^{j+1}\}$. -/
theorem tsupport_dyadicPhi_subset (j : ℤ) :
    tsupport (dyadicPhi j) ⊆
      {s : ℝ | (2 : ℝ) ^ (j - 1) ≤ |s| ∧ |s| ≤ (2 : ℝ) ^ (j + 1)} := by
  intro s hs
  rw [funext (dyadicPhi_def j)] at hs
  have h := lpCutoff.tsupport_littlewoodPaley_subset j hs
  simpa only [Set.mem_ofPred_eq, lpCutoff_rIn, mul_one, lpCutoff_rOut, Real.norm_eq_abs,
    ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) j] using h

/-- Interval containment $\mathrm{supp}\,\varphi_j \subseteq [-2^{j+1}, 2^{j+1}]$. -/
theorem tsupport_dyadicPhi_subset_Icc (j : ℤ) :
    tsupport (dyadicPhi j) ⊆ Set.Icc (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)) := by
  intro s hs
  exact abs_le.mp (tsupport_dyadicPhi_subset j hs).2

/-- Compact support of $\varphi_j$. -/
theorem hasCompactSupport_dyadicPhi (j : ℤ) : HasCompactSupport (dyadicPhi j) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 : ℝ) ^ (j + 1)) (b := (2 : ℝ) ^ (j + 1)))
    ((subset_tsupport _).trans (tsupport_dyadicPhi_subset_Icc j))

/-- Pointwise bound $|\varphi_j(s)| \le 1$. -/
theorem abs_dyadicPhi_le_one (j : ℤ) (s : ℝ) : |dyadicPhi j s| ≤ 1 := by
  rw [dyadicPhi_apply, abs_le]
  have h1 := lpCutoff.nonneg' (((2 : ℝ) ^ j)⁻¹ * s)
  have h2 := lpCutoff.le_one (x := ((2 : ℝ) ^ j)⁻¹ * s)
  have h3 := lpCutoff.nonneg' (((2 : ℝ) ^ (j - 1))⁻¹ * s)
  have h4 := lpCutoff.le_one (x := ((2 : ℝ) ^ (j - 1))⁻¹ * s)
  constructor <;> linarith

/-- Pointwise bound $|\varphi_j(s)| \le 2$. -/
theorem abs_dyadicPhi_le (j : ℤ) (s : ℝ) : |dyadicPhi j s| ≤ 2 :=
  (abs_dyadicPhi_le_one j s).trans (by norm_num)

/-- Uniform scale-invariant derivative bounds $|\varphi_j^{(N)}(s)| \le B_N / 2^{jN}$. -/
theorem exists_norm_iteratedDeriv_dyadicPhi_le (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℤ) (s : ℝ),
      ‖iteratedDeriv N (dyadicPhi j) s‖ ≤ B / ((2 : ℝ) ^ j) ^ N := by
  obtain ⟨B, hB0, hB⟩ := lpCutoff.exists_norm_iteratedFDeriv_littlewoodPaley_le N
  refine ⟨B, hB0, fun j s ↦ ?_⟩
  rw [funext (dyadicPhi_def j), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
  exact hB j s

/-- Lebesgue measure bound $|\mathrm{supp}\,\varphi_j| \le 2^{j+2}$. -/
theorem volume_tsupport_dyadicPhi_le (j : ℤ) :
    volume (tsupport (dyadicPhi j)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) := by
  calc volume (tsupport (dyadicPhi j))
      ≤ volume (Set.Icc (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1))) :=
        measure_mono (tsupport_dyadicPhi_subset_Icc j)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (j + 1) - -(2 : ℝ) ^ (j + 1)) := Real.volume_Icc
    _ = ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) := by
        congr 1
        have h : (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ ((j + 1) + 1) := by ring_nf
        rw [h, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (j + 1)]
        ring

end Cutoff

/-! ### Localized Amplitudes $a_{\ell,m,n}$ and $t$-Derivative Bounds -/

section LocalizedAmplitude

/-- Dyadically localized amplitude
$a_{\ell,m,n}(x, y, t) = a(x, y, t)\,\varphi_\ell(x)\,\varphi_m(y)\,\varphi_n(t)$. -/
def dyadicAmp (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) (q : ℝ × ℝ × ℝ) : ℂ :=
  a q * (dyadicPhi ℓ q.1 : ℂ) * (dyadicPhi m q.2.1 : ℂ) * (dyadicPhi n q.2.2 : ℂ)

lemma dyadicAmp_def (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) (q : ℝ × ℝ × ℝ) :
    dyadicAmp a ℓ m n q =
      a q * (dyadicPhi ℓ q.1 : ℂ) * (dyadicPhi m q.2.1 : ℂ) * (dyadicPhi n q.2.2 : ℂ) := by
  rw [dyadicAmp]

/-- Continuity of the localized amplitude $a_{\ell,m,n}$. -/
theorem continuous_dyadicAmp {a : ℝ × ℝ × ℝ → ℂ} (ha : Continuous a) (ℓ m n : ℤ) :
    Continuous (dyadicAmp a ℓ m n) := by
  rw [funext (dyadicAmp_def a ℓ m n)]
  refine (((ha.mul ?_).mul ?_).mul ?_)
  · exact Complex.continuous_ofReal.comp ((continuous_dyadicPhi ℓ).comp continuous_fst)
  · exact Complex.continuous_ofReal.comp
      ((continuous_dyadicPhi m).comp (continuous_fst.comp continuous_snd))
  · exact Complex.continuous_ofReal.comp
      ((continuous_dyadicPhi n).comp (continuous_snd.comp continuous_snd))

/-- Support containment for $a_{\ell,m,n}$ inside $\mathrm{supp}\,a$ intersected with the
product of dyadic cutoff supports. -/
theorem tsupport_dyadicAmp_subset (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) :
    tsupport (dyadicAmp a ℓ m n) ⊆
      tsupport a ∩
        (tsupport (dyadicPhi ℓ) ×ˢ (tsupport (dyadicPhi m) ×ˢ tsupport (dyadicPhi n))) := by
  refine closure_minimal (fun q hq ↦ ?_) ?_
  · rw [Function.mem_support, dyadicAmp_def] at hq
    have h123 : a q * (dyadicPhi ℓ q.1 : ℂ) * (dyadicPhi m q.2.1 : ℂ) ≠ 0 :=
      left_ne_zero_of_mul hq
    have h12 : a q * (dyadicPhi ℓ q.1 : ℂ) ≠ 0 := left_ne_zero_of_mul h123
    have haq : a q ≠ 0 := left_ne_zero_of_mul h12
    have hℓq : dyadicPhi ℓ q.1 ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul h12
    have hmq : dyadicPhi m q.2.1 ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul h123
    have hnq : dyadicPhi n q.2.2 ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul hq
    exact ⟨subset_tsupport a haq, subset_tsupport _ hℓq, subset_tsupport _ hmq,
      subset_tsupport _ hnq⟩
  · exact (isClosed_tsupport a).inter ((isClosed_tsupport _).prod
      ((isClosed_tsupport _).prod (isClosed_tsupport _)))

/-- Compact support of $a_{\ell,m,n}$ for every amplitude $a$ and scales
$\ell, m, n \in \mathbb{Z}$. -/
theorem hasCompactSupport_dyadicAmp (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) :
    HasCompactSupport (dyadicAmp a ℓ m n) := by
  have hcpt : IsCompact
      (tsupport (dyadicPhi ℓ) ×ˢ (tsupport (dyadicPhi m) ×ˢ tsupport (dyadicPhi n))) :=
    (hasCompactSupport_dyadicPhi ℓ).prod
      ((hasCompactSupport_dyadicPhi m).prod (hasCompactSupport_dyadicPhi n))
  exact hcpt.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_dyadicAmp_subset a ℓ m n).trans Set.inter_subset_right)

/-- Lebesgue volume bound $|\mathrm{supp}\,a_{\ell,m,n}| \le 2^{\ell + m + n + 6}$. -/
theorem volume_tsupport_dyadicAmp_le (a : ℝ × ℝ × ℝ → ℂ) (ℓ m n : ℤ) :
    volume (tsupport (dyadicAmp a ℓ m n)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (ℓ + m + n + 6)) := by
  have hsub : tsupport (dyadicAmp a ℓ m n) ⊆
      tsupport (dyadicPhi ℓ) ×ˢ (tsupport (dyadicPhi m) ×ˢ tsupport (dyadicPhi n)) :=
    (tsupport_dyadicAmp_subset a ℓ m n).trans Set.inter_subset_right
  calc volume (tsupport (dyadicAmp a ℓ m n))
      ≤ volume (tsupport (dyadicPhi ℓ) ×ˢ (tsupport (dyadicPhi m) ×ˢ tsupport (dyadicPhi n))) :=
        measure_mono hsub
    _ = volume (tsupport (dyadicPhi ℓ)) *
          (volume (tsupport (dyadicPhi m)) * volume (tsupport (dyadicPhi n))) := by
        erw [Measure.prod_prod, Measure.prod_prod]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (ℓ + 2)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (m + 2)) * ENNReal.ofReal ((2 : ℝ) ^ (n + 2))) :=
        mul_le_mul' (volume_tsupport_dyadicPhi_le ℓ)
          (mul_le_mul' (volume_tsupport_dyadicPhi_le m) (volume_tsupport_dyadicPhi_le n))
    _ = ENNReal.ofReal ((2 : ℝ) ^ (ℓ + m + n + 6)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h2 : (2 : ℝ) ≠ 0 := by norm_num
        rw [← zpow_add₀ h2, ← zpow_add₀ h2]
        congr 1
        omega

private lemma deriv_slice_t_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ × ℝ → E} (hg : Differentiable ℝ g) (x y t : ℝ) :
    deriv (fun s ↦ g (x, y, s)) t = fderiv ℝ g (x, y, t) (0, 0, 1) := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (x, y, s)) (0, 0, 1) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  exact ((hg (x, y, t)).hasFDerivAt.comp_hasDerivAt t hγ).deriv

/-- Uniform bound on $\partial_t^i a(x, y, t)$ ($0 \le i \le 2$) over the compact cube
$[-4, 4]^3$ for $a \in C^2(\mathbb{R}^3; \mathbb{C})$. -/
theorem exists_norm_iteratedDeriv_t_le_on_cube4 {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ q ∈ Set.Icc (-4 : ℝ) 4 ×ˢ (Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-4 : ℝ) 4),
        ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i (fun s ↦ a (q.1, q.2.1, s)) q.2.2‖ ≤ M := by
  set K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-4 : ℝ) 4 ×ˢ (Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-4 : ℝ) 4)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let a₁ : ℝ × ℝ × ℝ → ℂ := fun q ↦ fderiv ℝ a q (0, 0, 1)
  have ha_diff : Differentiable ℝ a := ha.differentiable (by simp)
  have ha₁_cd : ContDiff ℝ 1 a₁ :=
    (ha.contDiff_fderiv_apply (m := 1) le_rfl).comp (contDiff_id.prodMk contDiff_const)
  have ha₁_diff : Differentiable ℝ a₁ := ha₁_cd.differentiable one_ne_zero
  let a₂ : ℝ × ℝ × ℝ → ℂ := fun q ↦ fderiv ℝ a₁ q (0, 0, 1)
  have ha₂_cont : Continuous a₂ :=
    (ha₁_cd.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn ha₁_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn ha₂_cont.continuousOn
  refine ⟨max 0 (max M₀ (max M₁ M₂)), le_max_left _ _, fun q hq i hi ↦ ?_⟩
  interval_cases i
  · simp only [iteratedDeriv_zero]
    exact (hM₀ q hq).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [iteratedDeriv_one, deriv_slice_t_eq_fderiv ha_diff]
    exact (hM₁ q hq).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hd1 : deriv (fun s ↦ a (q.1, q.2.1, s)) = fun s ↦ a₁ (q.1, q.2.1, s) := by
      ext s
      exact deriv_slice_t_eq_fderiv ha_diff q.1 q.2.1 s
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
      deriv_slice_t_eq_fderiv ha₁_diff]
    exact (hM₂ q hq).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Helper Leibniz bound for $s \mapsto a(x, y, s) \cdot c \cdot \eta(s)$ when $\eta \in C^\infty$
satisfies $|\eta^{(k)}(s)| \le B_k / 2^{nk}$ with $n \le 1$. -/
theorem norm_iteratedDeriv_mul_cutoff_le {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a)
    {M B₀ B₁ B₂ : ℝ} (hM0 : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    {x y t : ℝ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) (ht : |t| ≤ 4)
    (hMa : ∀ q ∈ Set.Icc (-4 : ℝ) 4 ×ˢ (Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-4 : ℝ) 4),
      ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i (fun s ↦ a (q.1, q.2.1, s)) q.2.2‖ ≤ M)
    {c : ℂ} (hc : ‖c‖ ≤ 1) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {n : ℤ} (hn : n ≤ 1)
    (hBη0 : ‖iteratedDeriv 0 η t‖ ≤ B₀ / ((2 : ℝ) ^ n) ^ 0)
    (hBη1 : ‖iteratedDeriv 1 η t‖ ≤ B₁ / ((2 : ℝ) ^ n) ^ 1)
    (hBη2 : ‖iteratedDeriv 2 η t‖ ≤ B₂ / ((2 : ℝ) ^ n) ^ 2)
    {N : ℕ} (hN : N ≤ 2) :
    ‖iteratedDeriv N (fun s ↦ c * (a (x, y, s) * (η s : ℂ))) t‖ ≤
      16 * M * max B₀ (max B₁ B₂) * ((2 : ℝ) ^ n)⁻¹ ^ N := by
  set B := max B₀ (max B₁ B₂)
  have hB_nn : 0 ≤ B := hB₀.trans (le_max_left _ _)
  have hq : (x, y, t) ∈ Set.Icc (-4 : ℝ) 4 ×ˢ (Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-4 : ℝ) 4) :=
    ⟨abs_le.mp hx, abs_le.mp hy, abs_le.mp ht⟩
  have hf_cd : ContDiff ℝ 2 (fun s : ℝ ↦ a (x, y, s)) :=
    ha.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hg_cd : ContDiff ℝ 2 (fun s : ℝ ↦ (η s : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hη).of_le (by simp)
  have hf_at : ContDiffAt ℝ N (fun s : ℝ ↦ a (x, y, s)) t :=
    (hf_cd.of_le (by exact_mod_cast hN)).contDiffAt
  have hg_at : ContDiffAt ℝ N (fun s : ℝ ↦ (η s : ℂ)) t :=
    (hg_cd.of_le (by exact_mod_cast hN)).contDiffAt
  have hg_deriv : ∀ j : ℕ, j ≤ 2 →
      ‖iteratedDeriv j (fun s : ℝ ↦ (η s : ℂ)) t‖ ≤ B * ((2 : ℝ) ^ n)⁻¹ ^ j := by
    intro j hj
    have heq : (fun s : ℝ ↦ (η s : ℂ)) = fun s : ℝ ↦ η s • (1 : ℂ) := by
      ext s; simp
    rw [heq, iteratedDeriv_smul_const ((hη.of_le (by simp)).contDiffAt) (1 : ℂ), norm_smul,
      norm_one, mul_one, inv_pow, ← div_eq_mul_inv]
    interval_cases j
    · exact hBη0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact hBη1.trans (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · exact hBη2.trans (div_le_div_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  have h2n : (1 : ℝ) ≤ 2 * ((2 : ℝ) ^ n)⁻¹ := by
    have hle : (2 : ℝ) ^ n ≤ 2 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← div_eq_mul_inv, one_le_div hpos]
    exact hle
  have hscale : ∀ i : ℕ, i ≤ N →
      ((2 : ℝ) ^ n)⁻¹ ^ (N - i) ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ n)⁻¹ ^ N := by
    intro i hi
    have h1 : (1 : ℝ) ≤ (2 * ((2 : ℝ) ^ n)⁻¹) ^ i := one_le_pow₀ h2n
    calc ((2 : ℝ) ^ n)⁻¹ ^ (N - i)
        = 1 * ((2 : ℝ) ^ n)⁻¹ ^ (N - i) := (one_mul _).symm
      _ ≤ (2 * ((2 : ℝ) ^ n)⁻¹) ^ i * ((2 : ℝ) ^ n)⁻¹ ^ (N - i) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ i * (((2 : ℝ) ^ n)⁻¹ ^ i * ((2 : ℝ) ^ n)⁻¹ ^ (N - i)) := by
          rw [mul_pow, mul_assoc]
      _ = (2 : ℝ) ^ i * ((2 : ℝ) ^ n)⁻¹ ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hi]
  rw [iteratedDeriv_const_mul_field, norm_mul, iteratedDeriv_fun_mul hf_at hg_at]
  have hsum_le :
      ‖∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℂ) * iteratedDeriv i (fun s ↦ a (x, y, s)) t *
            iteratedDeriv (N - i) (fun s ↦ (η s : ℂ)) t‖ ≤
        16 * M * B * ((2 : ℝ) ^ n)⁻¹ ^ N := by
    calc ‖∑ i ∈ Finset.range (N + 1),
            (N.choose i : ℂ) * iteratedDeriv i (fun s ↦ a (x, y, s)) t *
              iteratedDeriv (N - i) (fun s ↦ (η s : ℂ)) t‖
        ≤ ∑ i ∈ Finset.range (N + 1),
            ‖(N.choose i : ℂ) * iteratedDeriv i (fun s ↦ a (x, y, s)) t *
              iteratedDeriv (N - i) (fun s ↦ (η s : ℂ)) t‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N + 1),
            (N.choose i : ℝ) * (2 : ℝ) ^ i * (M * B * ((2 : ℝ) ^ n)⁻¹ ^ N) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hfa := hMa (x, y, t) hq i (hiN.trans hN)
          have hgη := hg_deriv (N - i) ((Nat.sub_le N i).trans hN)
          calc (N.choose i : ℝ) * ‖iteratedDeriv i (fun s ↦ a (x, y, s)) t‖ *
                ‖iteratedDeriv (N - i) (fun s ↦ (η s : ℂ)) t‖
              ≤ (N.choose i : ℝ) * M * (B * ((2 : ℝ) ^ n)⁻¹ ^ (N - i)) := by
                gcongr
            _ = (N.choose i : ℝ) * M * B * ((2 : ℝ) ^ n)⁻¹ ^ (N - i) := by ring
            _ ≤ (N.choose i : ℝ) * M * B * ((2 : ℝ) ^ i * ((2 : ℝ) ^ n)⁻¹ ^ N) :=
                mul_le_mul_of_nonneg_left (hscale i hiN) (by positivity)
            _ = (N.choose i : ℝ) * (2 : ℝ) ^ i * (M * B * ((2 : ℝ) ^ n)⁻¹ ^ N) := by ring
      _ ≤ 16 * M * B * ((2 : ℝ) ^ n)⁻¹ ^ N := by
          rw [← Finset.sum_mul]
          have hcoef : ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (2 : ℝ) ^ i ≤ 16 := by
            interval_cases N <;> norm_num [Finset.sum_range_succ]
          calc (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (2 : ℝ) ^ i) *
                (M * B * ((2 : ℝ) ^ n)⁻¹ ^ N)
              ≤ 16 * (M * B * ((2 : ℝ) ^ n)⁻¹ ^ N) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = 16 * M * B * ((2 : ℝ) ^ n)⁻¹ ^ N := by ring
  calc ‖c‖ * ‖∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℂ) * iteratedDeriv i (fun s ↦ a (x, y, s)) t *
            iteratedDeriv (N - i) (fun s ↦ (η s : ℂ)) t‖
      ≤ 1 * (16 * M * B * ((2 : ℝ) ^ n)⁻¹ ^ N) :=
        mul_le_mul hc hsum_le (norm_nonneg _) zero_le_one
    _ = 16 * M * B * ((2 : ℝ) ^ n)⁻¹ ^ N := one_mul _

/-- Uniform $t$-derivative bounds $|\partial_t^N a_{\ell,m,n}(x,y,t)| \le C 2^{-nN}$ for
$N \in \{0, 1, 2\}$ and $\ell, m, n \le 1$. -/
theorem exists_norm_iteratedDeriv_dyadicAmp_t_le {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
        ∀ (x y t : ℝ), ∀ N ∈ ({0, 1, 2} : Finset ℕ),
          ‖iteratedDeriv N (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) t‖ ≤
            C * ((2 : ℝ) ^ n)⁻¹ ^ N := by
  obtain ⟨M, hM0, hMa⟩ := exists_norm_iteratedDeriv_t_le_on_cube4 ha
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 0
  obtain ⟨B₁, _, hB₁⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 1
  obtain ⟨B₂, _, hB₂⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 2
  set C := 16 * M * max B₀ (max B₁ B₂)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ max B₀ (max B₁ B₂) := hB₀0.trans (le_max_left _ _)
    positivity
  refine ⟨C, hC0, fun {ℓ m n} hℓ hm hn x y t N hN ↦ ?_⟩
  have hN2 : N ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN
    omega
  have hrhs_nn : 0 ≤ C * ((2 : ℝ) ^ n)⁻¹ ^ N := by positivity
  have hzero_deriv : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := by
    interval_cases N <;> simp
  by_cases hx4 : |x| ≤ 4
  · by_cases hy4 : |y| ≤ 4
    · by_cases ht4 : |t| ≤ 4
      · have heq : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) =
            fun s ↦ ((dyadicPhi ℓ x : ℂ) * (dyadicPhi m y : ℂ)) *
              (a (x, y, s) * (dyadicPhi n s : ℂ)) := by
          ext s
          rw [dyadicAmp_def]
          ring
        have hc : ‖(dyadicPhi ℓ x : ℂ) * (dyadicPhi m y : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [abs_dyadicPhi_le_one ℓ x, abs_dyadicPhi_le_one m y,
            abs_nonneg (dyadicPhi ℓ x), abs_nonneg (dyadicPhi m y)]
        rw [heq]
        exact norm_iteratedDeriv_mul_cutoff_le ha hM0 hB₀0 hx4 hy4 ht4 hMa hc
          (contDiff_dyadicPhi n) hn (hB₀ n t) (hB₁ n t) (hB₂ n t) hN2
      · have ht4' : 4 < |t| := lt_of_not_ge ht4
        have hopen : IsOpen {s : ℝ | (2 : ℝ) ^ (n + 1) < |s|} :=
          isOpen_lt continuous_const continuous_abs
        have ht_mem : t ∈ {s : ℝ | (2 : ℝ) ^ (n + 1) < |s|} := by
          have hle : (2 : ℝ) ^ (n + 1) ≤ 4 := by
            calc (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 4 := by norm_num
          exact hle.trans_lt ht4'
        have hev : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds ht_mem] with s hs
          rw [dyadicAmp_def, dyadicPhi_eq_zero_of_le_abs (le_of_lt hs)]
          simp
        rw [hev.iteratedDeriv_eq N, hzero_deriv, norm_zero]
        exact hrhs_nn
    · have hy4' : 4 < |y| := lt_of_not_ge hy4
      have hy0 : dyadicPhi m y = 0 := by
        apply dyadicPhi_eq_zero_of_le_abs
        have hle : (2 : ℝ) ^ (m + 1) ≤ 4 := by
          calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num
        exact hle.trans hy4'.le
      have heq : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) = fun _ ↦ (0 : ℂ) := by
        ext s; simp [dyadicAmp_def, hy0]
      rw [heq, hzero_deriv, norm_zero]
      exact hrhs_nn
  · have hx4' : 4 < |x| := lt_of_not_ge hx4
    have hx0 : dyadicPhi ℓ x = 0 := by
      apply dyadicPhi_eq_zero_of_le_abs
      have hle : (2 : ℝ) ^ (ℓ + 1) ≤ 4 := by
        calc (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      exact hle.trans hx4'.le
    have heq : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) = fun _ ↦ (0 : ℂ) := by
      ext s; simp [dyadicAmp_def, hx0]
    rw [heq, hzero_deriv, norm_zero]
    exact hrhs_nn

end LocalizedAmplitude

/-! ### Localized Operators $T_\lambda^{\ell,m,n}$, Size Bound, and Dyadic Summation -/

section LocalizedOperator

/-- Dyadically localized binomial oscillatory integral operator $T_\lambda^{\ell,m,n}$. -/
def dyadicOscOp (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ) (ha : Continuous a)
    (ℓ m n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  binomialOscOp k kP kQ (dyadicAmp a ℓ m n) lam
    (continuous_dyadicAmp ha ℓ m n) (hasCompactSupport_dyadicAmp a ℓ m n)

lemma dyadicOscOp_def (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ) (ha : Continuous a)
    (ℓ m n : ℤ) :
    dyadicOscOp k kP kQ a lam ha ℓ m n =
      binomialOscOp k kP kQ (dyadicAmp a ℓ m n) lam
        (continuous_dyadicAmp ha ℓ m n) (hasCompactSupport_dyadicAmp a ℓ m n) := by
  rw [dyadicOscOp]

/-- Vanishing of $T_\lambda^{\ell,m,n}$ whenever $1 \le \ell \vee 1 \le m \vee 1 \le n$ and
$\mathrm{supp}\,a \subseteq [-1, 1]^3$. -/
theorem dyadicOscOp_eq_zero_of_one_le (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {ℓ m n : ℤ} (hpos : 1 ≤ ℓ ∨ 1 ≤ m ∨ 1 ≤ n) :
    dyadicOscOp k kP kQ a lam ha ℓ m n = 0 := by
  have hamp0 : dyadicAmp a ℓ m n = 0 := by
    ext q
    rw [Pi.zero_apply, dyadicAmp_def]
    by_cases hq : q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    · rcases hq with ⟨hx, hy, ht⟩
      rcases hpos with hℓ | hm | hn
      · have h1 : |q.1| ≤ (2 : ℝ) ^ (ℓ - 1) :=
          (abs_le.mpr hx).trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        simp [dyadicPhi_eq_zero_of_abs_le h1]
      · have h1 : |q.2.1| ≤ (2 : ℝ) ^ (m - 1) :=
          (abs_le.mpr hy).trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        simp [dyadicPhi_eq_zero_of_abs_le h1]
      · have h1 : |q.2.2| ≤ (2 : ℝ) ^ (n - 1) :=
          (abs_le.mpr ht).trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        simp [dyadicPhi_eq_zero_of_abs_le h1]
    · have ha0 : a q = 0 := by
        by_contra hne
        exact hq (hsupp (subset_tsupport a hne))
      simp [ha0]
  rw [dyadicOscOp_def, ← binomialOscOp_zero_amp k kP kQ lam]
  exact binomialOscOp_congr_amp k kP kQ _ _ lam _ _ _ _ fun x y t _ _ _ ↦ by
    rw [hamp0]

/-- Vanishing of $T_\lambda^{\ell,m,n}$ whenever $\ell > 1 \vee m > 1 \vee n > 1$ and
$\mathrm{supp}\,a \subseteq [-1, 1]^3$. -/
theorem dyadicOscOp_eq_zero_of_gt_one (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {ℓ m n : ℤ} (hpos : 1 < ℓ ∨ 1 < m ∨ 1 < n) :
    dyadicOscOp k kP kQ a lam ha ℓ m n = 0 := by
  refine dyadicOscOp_eq_zero_of_one_le k kP kQ lam ha hsupp ?_
  rcases hpos with h | h | h <;> [exact Or.inl h.le; exact Or.inr (Or.inl h.le);
    exact Or.inr (Or.inr h.le)]

private lemma norm_dyadicOscOp_le_of_bound_on_tsupport (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ}
    (lam : ℝ) (ha : Continuous a) {ℓ m n : ℤ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ tsupport (dyadicAmp a ℓ m n), ‖a q‖ ≤ M) :
    ‖dyadicOscOp k kP kQ a lam ha ℓ m n‖ ≤ 8 * M * dyadicA ℓ m n := by
  let μ₃ : Measure ((ℝ × ℝ) × ℝ) := (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)
  let S : Set ((ℝ × ℝ) × ℝ) :=
    (tsupport (dyadicPhi ℓ) ×ˢ tsupport (dyadicPhi m)) ×ˢ tsupport (dyadicPhi n)
  have hS_meas : MeasurableSet S :=
    ((isClosed_tsupport _).measurableSet.prod (isClosed_tsupport _).measurableSet).prod
      (isClosed_tsupport _).measurableSet
  let g : (ℝ × ℝ) × ℝ → ℂ := fun p ↦ dyadicAmp a ℓ m n (p.1.1, p.1.2, p.2)
  have hg_meas : AEStronglyMeasurable g μ₃ :=
    ((continuous_dyadicAmp ha ℓ m n).comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
  have hg_le : ∀ p : (ℝ × ℝ) × ℝ, ‖g p‖ₑ ≤ ‖(S.indicator fun _ ↦ M) p‖ₑ := by
    intro p
    by_cases hp : (p.1.1, p.1.2, p.2) ∈ tsupport (dyadicAmp a ℓ m n)
    · have hpS : p ∈ S := by
        have hsub := (tsupport_dyadicAmp_subset a ℓ m n hp).2
        exact ⟨⟨hsub.1, hsub.2.1⟩, hsub.2.2⟩
      rw [Set.indicator_of_mem hpS]
      have hnorm : ‖g p‖ ≤ M := by
        dsimp only [g]
        rw [dyadicAmp_def, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        calc ‖a (p.1.1, p.1.2, p.2)‖ * |dyadicPhi ℓ p.1.1| *
              |dyadicPhi m p.1.2| * |dyadicPhi n p.2|
            ≤ M * 1 * 1 * 1 := by
              gcongr
              · exact hM _ hp
              · exact abs_dyadicPhi_le_one ℓ p.1.1
              · exact abs_dyadicPhi_le_one m p.1.2
              · exact abs_dyadicPhi_le_one n p.2
          _ = M := by ring
      rw [← Real.norm_of_nonneg hM0] at hnorm
      exact eNorm_le_iff_norm_le.mpr hnorm
    · have hg0 : g p = 0 := by
        dsimp only [g]
        by_contra hne
        exact hp (subset_tsupport _ hne)
      simp [hg0]
  have hvol_S : μ₃ S ≤ ENNReal.ofReal ((2 : ℝ) ^ (ℓ + m + n + 6)) := by
    dsimp only [μ₃, S]
    erw [Measure.prod_prod, Measure.prod_prod]
    calc (volume (tsupport (dyadicPhi ℓ)) * volume (tsupport (dyadicPhi m))) *
          volume (tsupport (dyadicPhi n))
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ (ℓ + 2)) * ENNReal.ofReal ((2 : ℝ) ^ (m + 2))) *
            ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) :=
          mul_le_mul' (mul_le_mul' (volume_tsupport_dyadicPhi_le ℓ)
            (volume_tsupport_dyadicPhi_le m)) (volume_tsupport_dyadicPhi_le n)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (ℓ + m + n + 6)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2 : (2 : ℝ) ≠ 0 := by norm_num
          rw [← zpow_add₀ h2, ← zpow_add₀ h2]
          congr 1
          omega
  have heLp : eLpNorm g 2 μ₃ ≤ ENNReal.ofReal (8 * M * dyadicA ℓ m n) := by
    calc eLpNorm g 2 μ₃
        ≤ eLpNorm (S.indicator fun _ ↦ M) 2 μ₃ := eLpNorm_mono_eNorm hg_meas hg_le
      _ ≤ ‖M‖ₑ * μ₃ S ^ (1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const_le M 2 hS_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((2 : ℝ) ^ (ℓ + m + n + 6)) ^ (1 / (2 : ℝ)) := by
          rw [Real.eNorm_eq_ofReal hM0]
          simp only [ENNReal.toReal_ofNat]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hvol_S (by positivity))
      _ = ENNReal.ofReal (8 * M * dyadicA ℓ m n) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hM0]
          congr 1
          rw [dyadicA_def]
          have h2pos : (0 : ℝ) < 2 := by norm_num
          have hpow : ((2 : ℝ) ^ (ℓ + m + n + 6)) ^ (1 / (2 : ℝ)) =
              8 * (2 : ℝ) ^ (((ℓ + m + n : ℤ) : ℝ) / 2) := by
            rw [← Real.rpow_intCast (2 : ℝ) (ℓ + m + n + 6),
              ← Real.rpow_mul h2pos.le]
            have hexp : ((ℓ + m + n + 6 : ℤ) : ℝ) * (1 / 2 : ℝ) =
                (3 : ℝ) + ((ℓ + m + n : ℤ) : ℝ) / 2 := by
              push_cast; ring
            rw [hexp, Real.rpow_add h2pos]
            norm_num
          rw [hpow]
          ring
  have h1 := norm_binomialOscOp_le_eLpNorm k kP kQ (dyadicAmp a ℓ m n) lam
    (continuous_dyadicAmp ha ℓ m n) (hasCompactSupport_dyadicAmp a ℓ m n)
  rw [← dyadicOscOp_def k kP kQ a lam ha ℓ m n] at h1
  have hrhs_nn : 0 ≤ 8 * M * dyadicA ℓ m n := by
    have := dyadicA_pos ℓ m n
    positivity
  exact h1.trans (ENNReal.toReal_le_of_le_ofReal hrhs_nn heLp)

/-- Hilbert--Schmidt size bound
$\|T_\lambda^{\ell,m,n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \le C A_{\ell,m,n}$
uniformly in $\lambda \in \mathbb{R}$ and $\ell, m, n \le 1$. -/
theorem norm_dyadicOscOp_le_size (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (ha : Continuous a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
      ‖dyadicOscOp k kP kQ a lam ha ℓ m n‖ ≤ C * dyadicA ℓ m n := by
  set K₄ : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-4 : ℝ) 4 ×ˢ (Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-4 : ℝ) 4)
  have hK₄ : IsCompact K₄ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₀, hM₀⟩ := hK₄.exists_bound_of_continuousOn ha.continuousOn
  set M := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  refine ⟨8 * M + 1, by positivity, fun lam {ℓ m n} hℓ hm hn ↦ ?_⟩
  have hbound : ∀ q ∈ tsupport (dyadicAmp a ℓ m n), ‖a q‖ ≤ M := by
    intro q hq
    have hsub := (tsupport_dyadicAmp_subset a ℓ m n hq).2
    have hx : |q.1| ≤ 4 := (tsupport_dyadicPhi_subset ℓ hsub.1).2.trans
      (by calc (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num)
    have hy : |q.2.1| ≤ 4 := (tsupport_dyadicPhi_subset m hsub.2.1).2.trans
      (by calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num)
    have ht : |q.2.2| ≤ 4 := (tsupport_dyadicPhi_subset n hsub.2.2).2.trans
      (by calc (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num)
    have hq4 : q ∈ K₄ := ⟨abs_le.mp hx, abs_le.mp hy, abs_le.mp ht⟩
    exact (hM₀ q hq4).trans (le_max_right 0 M₀)
  calc ‖dyadicOscOp k kP kQ a lam ha ℓ m n‖
      ≤ 8 * M * dyadicA ℓ m n :=
        norm_dyadicOscOp_le_of_bound_on_tsupport k kP kQ lam ha hM_nn hbound
    _ ≤ (8 * M + 1) * dyadicA ℓ m n :=
        mul_le_mul_of_nonneg_right (by linarith) (dyadicA_pos ℓ m n).le

/-- Global Hilbert--Schmidt size bound across all $\ell, m, n \in \mathbb{Z}$ for compactly
supported continuous amplitudes $a$. -/
theorem norm_dyadicOscOp_le_size_of_hasCompactSupport (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ}
    (ha : Continuous a) (hsupp : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (ℓ m n : ℤ),
      ‖dyadicOscOp k kP kQ a lam ha ℓ m n‖ ≤ C * dyadicA ℓ m n := by
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous ha
  set M := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  refine ⟨8 * M + 1, by positivity, fun lam ℓ m n ↦ ?_⟩
  have hbound : ∀ q ∈ tsupport (dyadicAmp a ℓ m n), ‖a q‖ ≤ M := fun q _ ↦
    (hM₀ q).trans (le_max_right 0 M₀)
  calc ‖dyadicOscOp k kP kQ a lam ha ℓ m n‖
      ≤ 8 * M * dyadicA ℓ m n :=
        norm_dyadicOscOp_le_of_bound_on_tsupport k kP kQ lam ha hM_nn hbound
    _ ≤ (8 * M + 1) * dyadicA ℓ m n :=
        mul_le_mul_of_nonneg_right (by linarith) (dyadicA_pos ℓ m n).le

private lemma summable_two_rpow_div_two_le_one :
    Summable (fun j : {j : ℤ // j ≤ 1} ↦ (2 : ℝ) ^ ((j.1 : ℝ) / 2)) := by
  let e : ℕ ≃ {j : ℤ // j ≤ 1} :=
    { toFun := fun d ↦ ⟨1 - (d : ℤ), by omega⟩
      invFun := fun j ↦ (1 - j.1).toNat
      left_inv := fun d ↦ by simp
      right_inv := fun j ↦ by
        ext
        have hj := j.2
        dsimp only
        omega }
  rw [← e.summable_iff]
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hr_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 1 := Real.rpow_zero 2
  have hgeom : Summable (fun d : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  refine hgeom.congr fun d ↦ ?_
  change (2 : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d =
    (2 : ℝ) ^ (((1 - (d : ℤ) : ℤ) : ℝ) / 2)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

private lemma summable_dyadicA_le_one :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      dyadicA p.1.1 p.2.1.1 p.2.2.1) := by
  have h1 := summable_two_rpow_div_two_le_one
  have h23 : Summable (fun q : {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      (2 : ℝ) ^ ((q.1.1 : ℝ) / 2) * (2 : ℝ) ^ ((q.2.1 : ℝ) / 2)) :=
    Summable.mul_of_nonneg h1 h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h123 : Summable (fun p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      (2 : ℝ) ^ ((p.1.1 : ℝ) / 2) *
        ((2 : ℝ) ^ ((p.2.1.1 : ℝ) / 2) * (2 : ℝ) ^ ((p.2.2.1 : ℝ) / 2))) :=
    Summable.mul_of_nonneg h1 h23 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine h123.congr fun p ↦ ?_
  rw [dyadicA_def, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

/-- Summability of the operator norms $\sum_{\ell, m, n \le 1} \|T_\lambda^{\ell,m,n}\|$. -/
theorem summable_norm_dyadicOscOp_le_one (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a) :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      ‖dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1‖) := by
  obtain ⟨C, _, hC⟩ := norm_dyadicOscOp_le_size k kP kQ ha
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ hC lam p.1.2 p.2.1.2 p.2.2.2) (summable_dyadicA_le_one.mul_left C)

private def dyadicSeg1 (M : ℕ) : Finset {j : ℤ // j ≤ 1} :=
  (Finset.Ioc (-(M : ℤ)) 1).subtype (fun j ↦ j ≤ 1)

private def dyadicCube1 (M : ℕ) :
    Finset ({ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1}) :=
  dyadicSeg1 M ×ˢ (dyadicSeg1 M ×ˢ dyadicSeg1 M)

private lemma volume_prod_Icc3 {x₁ x₂ y₁ y₂ t₁ t₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ))
        ((Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) ×ˢ Set.Icc t₁ t₂) =
      ENNReal.ofReal ((x₂ - x₁) * (y₂ - y₁) * (t₂ - t₁)) := by
  erw [Measure.prod_prod, Measure.prod_prod]
  rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hx),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

private lemma norm_sum_dyadicCube1_sub_le (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    (hsupp_cpt : HasCompactSupport a) {Ma : ℝ} (hMa_nn : 0 ≤ Ma)
    (hMa : ∀ q : ℝ × ℝ × ℝ, ‖a q‖ ≤ Ma) (M : ℕ) :
    ‖(∑ p ∈ dyadicCube1 M, dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1) -
        binomialOscOp k kP kQ a lam ha hsupp_cpt‖ ≤
      Ma * Real.sqrt (48 * (2⁻¹ : ℝ) ^ M) := by
  obtain ⟨hc_sum, hs_sum, hsum_eq⟩ := binomialOscOp_sum_amp (dyadicCube1 M) k kP kQ
    (fun p ↦ dyadicAmp a p.1.1 p.2.1.1 p.2.2.1) lam
    (fun p _ ↦ continuous_dyadicAmp ha p.1.1 p.2.1.1 p.2.2.1)
    (fun p _ ↦ hasCompactSupport_dyadicAmp a p.1.1 p.2.1.1 p.2.2.1)
  have hsum_attach :
      (∑ p ∈ (dyadicCube1 M).attach,
          binomialOscOp k kP kQ (dyadicAmp a p.1.1.1 p.1.2.1.1 p.1.2.2.1) lam
            (continuous_dyadicAmp ha p.1.1.1 p.1.2.1.1 p.1.2.2.1)
            (hasCompactSupport_dyadicAmp a p.1.1.1 p.1.2.1.1 p.1.2.2.1)) =
        ∑ p ∈ dyadicCube1 M, dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1 := by
    refine (Finset.sum_congr rfl fun p _ ↦
      (dyadicOscOp_def k kP kQ a lam ha p.1.1.1 p.1.2.1.1 p.1.2.2.1).symm).trans ?_
    exact Finset.sum_attach (dyadicCube1 M)
      (fun p ↦ dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1)
  set dAmp : ℝ × ℝ × ℝ → ℂ := (∑ p ∈ dyadicCube1 M, dyadicAmp a p.1.1 p.2.1.1 p.2.2.1) - a
  have hc_d : Continuous dAmp := hc_sum.sub ha
  have hs_d : HasCompactSupport dAmp := hs_sum.sub hsupp_cpt
  have hadd_eq :
      binomialOscOp k kP kQ dAmp lam hc_d hs_d + binomialOscOp k kP kQ a lam ha hsupp_cpt =
        ∑ p ∈ dyadicCube1 M, dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1 := by
    rw [← binomialOscOp_add_amp, ← hsum_attach, ← hsum_eq]
    exact binomialOscOp_congr_amp k kP kQ (dAmp + a) _ lam (hc_d.add ha) (hs_d.add hsupp_cpt)
      hc_sum hs_sum fun _ _ _ _ _ _ ↦ sub_add_cancel _ _
  have hop_sub :
      (∑ p ∈ dyadicCube1 M, dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1) -
          binomialOscOp k kP kQ a lam ha hsupp_cpt =
        binomialOscOp k kP kQ dAmp lam hc_d hs_d :=
    (eq_sub_of_add_eq hadd_eq).symm
  rw [hop_sub]
  have hdAmp_eval : ∀ x y t : ℝ, (x, y, t) ∈
      Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) →
      dAmp (x, y, t) =
        a (x, y, t) * (((1 - lpCutoff ((2 : ℝ) ^ M * x)) *
          (1 - lpCutoff ((2 : ℝ) ^ M * y)) *
          (1 - lpCutoff ((2 : ℝ) ^ M * t)) - 1 : ℝ) : ℂ) := by
    intro x y t hq
    have hseg_sum : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 →
        ∑ j ∈ dyadicSeg1 M, (dyadicPhi j.1 s : ℂ) = ((1 - lpCutoff ((2 : ℝ) ^ M * s) : ℝ) : ℂ) := by
      intro s hs
      have hsub_eq : ∑ j ∈ dyadicSeg1 M, (dyadicPhi j.1 s : ℂ) =
          ∑ j ∈ Finset.Ioc (-(M : ℤ)) 1, (dyadicPhi j s : ℂ) :=
        Finset.sum_subtype_of_mem (fun j : ℤ ↦ (dyadicPhi j s : ℂ))
          (fun j hj ↦ (Finset.mem_Ioc.mp hj).2)
      rw [hsub_eq, ← Complex.ofReal_sum]
      congr 1
      have hsum_lp : ∑ j ∈ Finset.Ioc (-(M : ℤ)) 1, dyadicPhi j s =
          lpCutoff (((2 : ℝ) ^ (1 : ℤ))⁻¹ • s) -
            lpCutoff (((2 : ℝ) ^ (-(M : ℤ)))⁻¹ • s) := by
        simp_rw [dyadicPhi_def]
        exact lpCutoff.sum_littlewoodPaley_Ioc (by omega : -(M : ℤ) ≤ 1) s
      have h1 : lpCutoff (((2 : ℝ) ^ (1 : ℤ))⁻¹ • s) = 1 := by
        apply lpCutoff.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, lpCutoff_rIn, smul_eq_mul,
          zpow_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        have hs_abs : |s| ≤ 1 := abs_le.mpr hs
        linarith
      have h2 : (((2 : ℝ) ^ (-(M : ℤ)))⁻¹ • s) = (2 : ℝ) ^ M * s := by
        rw [zpow_neg, inv_inv, zpow_natCast, smul_eq_mul]
      rw [hsum_lp, h1, h2]
    have hcube_sum : (∑ p ∈ dyadicCube1 M, dyadicAmp a p.1.1 p.2.1.1 p.2.2.1) (x, y, t) =
        a (x, y, t) * (∑ ℓ ∈ dyadicSeg1 M, (dyadicPhi ℓ.1 x : ℂ)) *
          (∑ m ∈ dyadicSeg1 M, (dyadicPhi m.1 y : ℂ)) *
          (∑ n ∈ dyadicSeg1 M, (dyadicPhi n.1 t : ℂ)) := by
      rw [Finset.sum_apply, dyadicCube1, Finset.sum_product,
        Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_product _ _ _]
      simp_rw [dyadicAmp_def, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [dAmp, Pi.sub_apply]
    rw [hcube_sum, hseg_sum x hq.1, hseg_sum y hq.2.1, hseg_sum t hq.2.2]
    push_cast
    ring
  set rM : ℝ := 2 * (2⁻¹ : ℝ) ^ M
  have hrM_pos : 0 < rM := by positivity
  set Sx : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc (-rM) rM ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (-1 : ℝ) 1
  set Sy : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-rM) rM) ×ˢ Set.Icc (-1 : ℝ) 1
  set St : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (-rM) rM
  set EM : Set ((ℝ × ℝ) × ℝ) := (Sx ∪ Sy) ∪ St
  have hEM_meas : MeasurableSet EM :=
    (((isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet).prod
        isClosed_Icc.measurableSet).union
      ((isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet).prod
        isClosed_Icc.measurableSet)).union
      ((isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet).prod
        isClosed_Icc.measurableSet)
  set μ₃ : Measure ((ℝ × ℝ) × ℝ) := (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)
  set gM : (ℝ × ℝ) × ℝ → ℂ := fun p ↦ dAmp (p.1.1, p.1.2, p.2)
  have hgM_meas : AEStronglyMeasurable gM μ₃ :=
    (hc_d.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
  have hgM_le : ∀ p : (ℝ × ℝ) × ℝ, ‖gM p‖ₑ ≤ ‖(EM.indicator fun _ ↦ Ma) p‖ₑ := by
    intro p
    by_cases hq1 :
        (p.1.1, p.1.2, p.2) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    · by_cases hpE : p ∈ EM
      · rw [Set.indicator_of_mem hpE]
        have hnorm : ‖gM p‖ ≤ Ma := by
          dsimp only [gM]
          rw [hdAmp_eval p.1.1 p.1.2 p.2 hq1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          set ux := 1 - lpCutoff ((2 : ℝ) ^ M * p.1.1)
          set uy := 1 - lpCutoff ((2 : ℝ) ^ M * p.1.2)
          set ut := 1 - lpCutoff ((2 : ℝ) ^ M * p.2)
          have hux0 : 0 ≤ ux := sub_nonneg.mpr lpCutoff.le_one
          have hux1 : ux ≤ 1 := sub_le_self _ (lpCutoff.nonneg' _)
          have huy0 : 0 ≤ uy := sub_nonneg.mpr lpCutoff.le_one
          have huy1 : uy ≤ 1 := sub_le_self _ (lpCutoff.nonneg' _)
          have hut0 : 0 ≤ ut := sub_nonneg.mpr lpCutoff.le_one
          have hut1 : ut ≤ 1 := sub_le_self _ (lpCutoff.nonneg' _)
          have hprod0 : 0 ≤ ux * uy * ut := mul_nonneg (mul_nonneg hux0 huy0) hut0
          have hxy1 : ux * uy ≤ 1 := by nlinarith
          have hxy0 : 0 ≤ ux * uy := mul_nonneg hux0 huy0
          have hprod1 : ux * uy * ut ≤ 1 := by nlinarith
          have habs : |ux * uy * ut - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc ‖a (p.1.1, p.1.2, p.2)‖ * |ux * uy * ut - 1|
              ≤ Ma * 1 := mul_le_mul (hMa (p.1.1, p.1.2, p.2)) habs (abs_nonneg _) hMa_nn
            _ = Ma := mul_one Ma
        rw [← Real.norm_of_nonneg hMa_nn] at hnorm
        exact eNorm_le_iff_norm_le.mpr hnorm
      · have hx_out : ¬ (p.1.1 ∈ Set.Icc (-rM) rM) := fun hx ↦
          hpE (Or.inl (Or.inl ⟨⟨hx, hq1.2.1⟩, hq1.2.2⟩))
        have hy_out : ¬ (p.1.2 ∈ Set.Icc (-rM) rM) := fun hy ↦
          hpE (Or.inl (Or.inr ⟨⟨hq1.1, hy⟩, hq1.2.2⟩))
        have ht_out : ¬ (p.2 ∈ Set.Icc (-rM) rM) := fun ht ↦
          hpE (Or.inr ⟨⟨hq1.1, hq1.2.1⟩, ht⟩)
        have hlp_zero : ∀ s : ℝ, ¬ (s ∈ Set.Icc (-rM) rM) → lpCutoff ((2 : ℝ) ^ M * s) = 0 := by
          intro s hs_out
          have hs_abs : rM < |s| := by
            by_contra hle
            exact hs_out (abs_le.mp (le_of_not_gt hle))
          apply lpCutoff.zero_of_le_dist
          rw [dist_zero_right, Real.norm_eq_abs, lpCutoff_rOut, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
          have hmul : (2 : ℝ) ^ M * rM = 2 := by
            dsimp only [rM]
            calc (2 : ℝ) ^ M * (2 * (2⁻¹ : ℝ) ^ M)
                = 2 * ((2 : ℝ) * 2⁻¹) ^ M := by rw [mul_pow]; ring
              _ = 2 := by norm_num
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
        have hg0 : gM p = 0 := by
          dsimp only [gM]
          rw [hdAmp_eval p.1.1 p.1.2 p.2 hq1, hlp_zero p.1.1 hx_out,
            hlp_zero p.1.2 hy_out, hlp_zero p.2 ht_out]
          simp
        simp [hg0]
    · have ha0 : a (p.1.1, p.1.2, p.2) = 0 := by
        by_contra hne
        exact hq1 (hsupp (subset_tsupport a hne))
      have hg0 : gM p = 0 := by
        dsimp only [gM, dAmp, Pi.sub_apply]
        rw [Finset.sum_apply]
        simp [dyadicAmp_def, ha0]
      simp [hg0]
  have hvol_EM : μ₃ EM ≤ ENNReal.ofReal (48 * (2⁻¹ : ℝ) ^ M) := by
    have hSx : μ₃ Sx = ENNReal.ofReal (8 * rM) := by
      rw [volume_prod_Icc3 (by linarith) (by norm_num)]
      congr 1; ring
    have hSy : μ₃ Sy = ENNReal.ofReal (8 * rM) := by
      rw [volume_prod_Icc3 (by norm_num) (by linarith)]
      congr 1; ring
    have hSt : μ₃ St = ENNReal.ofReal (8 * rM) := by
      rw [volume_prod_Icc3 (by norm_num) (by norm_num)]
      congr 1; ring
    calc μ₃ EM
        ≤ μ₃ (Sx ∪ Sy) + μ₃ St := measure_union_le _ _
      _ ≤ (μ₃ Sx + μ₃ Sy) + μ₃ St := add_le_add (measure_union_le _ _) le_rfl
      _ = ENNReal.ofReal (48 * (2⁻¹ : ℝ) ^ M) := by
          rw [hSx, hSy, hSt, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp only [rM]
          ring
  have heLp : eLpNorm gM 2 μ₃ ≤ ENNReal.ofReal (Ma * Real.sqrt (48 * (2⁻¹ : ℝ) ^ M)) := by
    calc eLpNorm gM 2 μ₃
        ≤ eLpNorm (EM.indicator fun _ ↦ Ma) 2 μ₃ := eLpNorm_mono_eNorm hgM_meas hgM_le
      _ ≤ ‖Ma‖ₑ * μ₃ EM ^ (1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const_le Ma 2 hEM_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal Ma * ENNReal.ofReal (48 * (2⁻¹ : ℝ) ^ M) ^ (1 / (2 : ℝ)) := by
          rw [Real.eNorm_eq_ofReal hMa_nn]
          simp only [ENNReal.toReal_ofNat]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hvol_EM (by positivity))
      _ = ENNReal.ofReal (Ma * Real.sqrt (48 * (2⁻¹ : ℝ) ^ M)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul hMa_nn]
  exact (norm_binomialOscOp_le_eLpNorm k kP kQ dAmp lam hc_d hs_d).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) heLp)

/-- Operator-norm convergence $T_\lambda = \sum_{\ell, m, n \le 1} T_\lambda^{\ell,m,n}$ when
$\mathrm{supp}\,a \subseteq [-1, 1]^3$. -/
theorem hasSum_dyadicOscOp (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {hsupp_cpt : HasCompactSupport a} :
    HasSum (fun p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1)
      (binomialOscOp k kP kQ a lam ha hsupp_cpt) := by
  have hsum : Summable (fun p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1) :=
    (summable_norm_dyadicOscOp_le_one k kP kQ lam ha).of_norm
  have hcube_atTop : Tendsto dyadicCube1 atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup (fun p ↦ max ((-p.1.1).toNat + 1)
      (max ((-p.2.1.1).toNat + 1) ((-p.2.2.1).toNat + 1))), fun M hM p hp ↦ ?_⟩
    have hpM := (Finset.le_sup hp).trans hM
    have h1 : (-p.1.1).toNat + 1 ≤ M := (le_max_left _ _).trans hpM
    have h2 : (-p.2.1.1).toNat + 1 ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hpM)
    have h3 : (-p.2.2.1).toNat + 1 ≤ M :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hpM)
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · simp only [dyadicSeg1, Finset.mem_subtype, Finset.mem_Ioc]
      exact ⟨by omega, p.1.2⟩
    · simp only [dyadicSeg1, Finset.mem_subtype, Finset.mem_Ioc]
      exact ⟨by omega, p.2.1.2⟩
    · simp only [dyadicSeg1, Finset.mem_subtype, Finset.mem_Ioc]
      exact ⟨by omega, p.2.2.2⟩
  have htend_tsum := hsum.hasSum.comp hcube_atTop
  obtain ⟨M₀, hM₀⟩ := hsupp_cpt.exists_bound_of_continuous ha
  set Ma := max 0 M₀
  have hMa_nn : 0 ≤ Ma := le_max_left 0 M₀
  have hMa : ∀ q : ℝ × ℝ × ℝ, ‖a q‖ ≤ Ma := fun q ↦ (hM₀ q).trans (le_max_right 0 M₀)
  have htend_rhs : Tendsto (fun M : ℕ ↦ Ma * Real.sqrt (48 * (2⁻¹ : ℝ) ^ M)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun M : ℕ ↦ (2⁻¹ : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h48 : Tendsto (fun M : ℕ ↦ 48 * (2⁻¹ : ℝ) ^ M) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow0.const_mul 48
    have hsqrt0 : Tendsto (fun M : ℕ ↦ Real.sqrt (48 * (2⁻¹ : ℝ) ^ M)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp h48
    simpa only [mul_zero] using hsqrt0.const_mul Ma
  have htend_op : Tendsto
      (fun M : ℕ ↦ ∑ p ∈ dyadicCube1 M, dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1)
      atTop (𝓝 (binomialOscOp k kP kQ a lam ha hsupp_cpt)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (norm_sum_dyadicCube1_sub_le k kP kQ lam ha hsupp hsupp_cpt hMa_nn hMa) htend_rhs
  have heq := tendsto_nhds_unique htend_tsum htend_op
  exact heq ▸ hsum.hasSum

/-- Operator-norm triangle inequality $\|T_\lambda\| \le \sum_{\ell, m, n \le 1}
\|T_\lambda^{\ell,m,n}\|$ when $\mathrm{supp}\,a \subseteq [-1, 1]^3$. -/
theorem norm_binomialOscOp_le_tsum_le_one (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {hsupp_cpt : HasCompactSupport a} :
    ‖binomialOscOp k kP kQ a lam ha hsupp_cpt‖ ≤
      ∑' p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1},
        ‖dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1‖ := by
  rw [← (hasSum_dyadicOscOp k kP kQ lam ha hsupp (hsupp_cpt := hsupp_cpt)).tsum_eq]
  exact norm_tsum_le_tsum_norm (summable_norm_dyadicOscOp_le_one k kP kQ lam ha)

/-- Operator-norm convergence $T_\lambda = \sum_{\ell, m, n \le 0} T_\lambda^{\ell,m,n}$ indexed
over $\mathbb{Z}_{\le 0}^3$ when $\mathrm{supp}\,a \subseteq [-1, 1]^3$. -/
theorem hasSum_dyadicOscOp_le_zero (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {hsupp_cpt : HasCompactSupport a} :
    HasSum (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1)
      (binomialOscOp k kP kQ a lam ha hsupp_cpt) := by
  let emb : ({ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) →
      ({ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1}) :=
    fun p ↦ (⟨p.1.1, p.1.2.trans zero_le_one⟩, ⟨p.2.1.1, p.2.1.2.trans zero_le_one⟩,
      ⟨p.2.2.1, p.2.2.2.trans zero_le_one⟩)
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    rcases p with ⟨⟨ℓ₁, _⟩, ⟨m₁, _⟩, ⟨n₁, _⟩⟩
    rcases q with ⟨⟨ℓ₂, _⟩, ⟨m₂, _⟩, ⟨n₂, _⟩⟩
    simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl, rfl⟩
    rfl
  have hcomp := (hemb_inj.hasSum_iff (f := fun p : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} ×
        {n : ℤ // n ≤ 1} ↦ dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1) ?_).mpr
    (hasSum_dyadicOscOp k kP kQ lam ha hsupp (hsupp_cpt := hsupp_cpt))
  · exact hcomp
  · intro p hp
    have hpos : 1 ≤ p.1.1 ∨ 1 ≤ p.2.1.1 ∨ 1 ≤ p.2.2.1 := by
      by_cases h1 : p.1.1 ≤ 0
      · by_cases h2 : p.2.1.1 ≤ 0
        · by_cases h3 : p.2.2.1 ≤ 0
          · exact False.elim (hp ⟨(⟨p.1.1, h1⟩, ⟨p.2.1.1, h2⟩, ⟨p.2.2.1, h3⟩), rfl⟩)
          · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
    exact dyadicOscOp_eq_zero_of_one_le k kP kQ lam ha hsupp hpos

/-- Summability of the operator norms $\sum_{\ell, m, n \le 0} \|T_\lambda^{\ell,m,n}\|$. -/
theorem summable_norm_dyadicOscOp_le_zero (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a) :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      ‖dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1‖) := by
  let emb : ({ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) →
      ({ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1}) :=
    fun p ↦ (⟨p.1.1, p.1.2.trans zero_le_one⟩, ⟨p.2.1.1, p.2.1.2.trans zero_le_one⟩,
      ⟨p.2.2.1, p.2.2.2.trans zero_le_one⟩)
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    rcases p with ⟨⟨ℓ₁, _⟩, ⟨m₁, _⟩, ⟨n₁, _⟩⟩
    rcases q with ⟨⟨ℓ₂, _⟩, ⟨m₂, _⟩, ⟨n₂, _⟩⟩
    simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl, rfl⟩
    rfl
  exact ((summable_norm_dyadicOscOp_le_one k kP kQ lam ha).comp_injective hemb_inj).congr
    (fun _ ↦ rfl)

/-- Operator-norm triangle inequality $\|T_\lambda\| \le \sum_{\ell, m, n \le 0}
\|T_\lambda^{\ell,m,n}\|$ indexed over $\mathbb{Z}_{\le 0}^3$ when
$\mathrm{supp}\,a \subseteq [-1, 1]^3$. -/
theorem norm_binomialOscOp_le_tsum_le_zero (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {hsupp_cpt : HasCompactSupport a} :
    ‖binomialOscOp k kP kQ a lam ha hsupp_cpt‖ ≤
      ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        ‖dyadicOscOp k kP kQ a lam ha p.1.1 p.2.1.1 p.2.2.1‖ := by
  rw [← (hasSum_dyadicOscOp_le_zero k kP kQ lam ha hsupp (hsupp_cpt := hsupp_cpt)).tsum_eq]
  exact norm_tsum_le_tsum_norm (summable_norm_dyadicOscOp_le_zero k kP kQ lam ha)

end LocalizedOperator

end Papers.arxiv_2608_08683
