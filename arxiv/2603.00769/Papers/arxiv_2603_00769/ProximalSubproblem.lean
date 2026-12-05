module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiming Song, Jinda Yang, Yuran Yang,
   Jianhua Yuan, "An Inexact Alternating Direction Method of Multipliers for Constrained
   Parabolic Optimal Distributed Control Problems", arXiv:2603.00769,
   https://arxiv.org/abs/2603.00769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Nonsmooth Box-$L^1$ Regularizer and Closed-Form $z$-Subproblem Solver

This module develops the measure-theoretic control-constraint geometry, nonsmooth $L^1$-plus-box
functional, subdifferential monotonicity, and closed-form proximal $z$-subproblem solver for the
inexact alternating direction method of multipliers (ADMM) of Song, Yang, Yang, and Yuan
(`arXiv:2603.00769`).

All function-space results are formulated over an arbitrary measurable space $(\alpha, \mu)$ on the
real Hilbert space `MeasureTheory.Lp ℝ 2 μ`, so specialization to a space-time control cylinder
$G = \Omega_{\mathrm{sub}} \times (0, T)$ requires no carrier conversion.

## Main declarations

- **Box-admissible controls, $L^1$ functional on $L^2(\mu)$, and nonsmooth subdifferential**:
  `Papers.«arxiv-2603.00769».admissibleBox`, `Papers.«arxiv-2603.00769».convex_admissibleBox`,
  `Papers.«arxiv-2603.00769».isClosed_admissibleBox`,
  `Papers.«arxiv-2603.00769».constControlLp`, `Papers.«arxiv-2603.00769».l1NormLp`,
  `Papers.«arxiv-2603.00769».abs_l1NormLp_sub_le`,
  `Papers.«arxiv-2603.00769».nonsmoothReg`,
  `Papers.«arxiv-2603.00769».MemSubdiffNonsmoothReg`,
  `Papers.«arxiv-2603.00769».inner_sub_nonneg_of_memSubdiffNonsmoothReg`.
- **Pointwise and $L^2(\mu)$ closed-form $z$-subproblem solver**:
  `Papers.«arxiv-2603.00769».scalarBoxProj`, `Papers.«arxiv-2603.00769».scalarBoxSoft`,
  `Papers.«arxiv-2603.00769».firmly_nonexpansive_scalarBoxSoft`,
  `Papers.«arxiv-2603.00769».scalarBoxSoft_vi_nonneg`,
  `Papers.«arxiv-2603.00769».proximal_gap_scalarBoxSoft`,
  `Papers.«arxiv-2603.00769».lpBoxProj`, `Papers.«arxiv-2603.00769».lpSoftThreshold`,
  `Papers.«arxiv-2603.00769».lpBoxSoft`,
  `Papers.«arxiv-2603.00769».firmly_nonexpansive_lpBoxSoft`,
  `Papers.«arxiv-2603.00769».vi_iff_eq_lpBoxSoft`,
  `Papers.«arxiv-2603.00769».zSubproblem_min_iff_eq_lpBoxSoft`,
  `Papers.«arxiv-2603.00769».memSubdiffNonsmoothReg_neg_dualUpdate_of_eq_lpBoxSoft`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2603.00769`):
- Section 1, eq. `\label{eq:control constraint}`: `admissibleBox`, `convex_admissibleBox`,
  `isClosed_admissibleBox`, `constControlLp`, `nonempty_admissibleBox`.
- Section 2, eqs. `\label{eq:reformulated model problem}`, `\label{eq:classic ADMM-z}`,
  `\label{eq:inexact ADMM-z}`, and Section 3.2, eqs. `\label{eq: OptCondition of Classic ADMM-z}`,
  `\label{eq:desent of exact 1}`: `l1NormLp`, `nonsmoothReg`, `MemSubdiffNonsmoothReg`,
  `scalarBoxProj`, `scalarBoxSoft`, `lpBoxProj`, `lpSoftThreshold`, `lpBoxSoft`,
  `vi_iff_eq_lpBoxSoft`, `zSubproblem_min_iff_eq_lpBoxSoft`,
  `memSubdiffNonsmoothReg_neg_dualUpdate_of_eq_lpBoxSoft`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_00769

/-! ### 1. Box-admissible controls, $L^1$ functional on $L^2(\mu)$, and nonsmooth subdifferential -/

section BoxAndL1

variable {α : Type*} [MeasurableSpace α]

/-- Box-constrained admissible set $\mathcal{C} = \{u \in L^2(\mu) \mid a \le u \le b\text{ a.e.}\}$
for real bounds $a, b \in \mathbb{R}$. -/
def admissibleBox (μ : Measure α) (a b : ℝ) : Set (Lp ℝ 2 μ) :=
  {u | ∀ᵐ p ∂μ, a ≤ u p ∧ u p ≤ b}

lemma admissibleBox_def (μ : Measure α) (a b : ℝ) :
    admissibleBox μ a b = {u | ∀ᵐ p ∂μ, a ≤ u p ∧ u p ≤ b} := rfl

@[simp, grind =]
lemma mem_admissibleBox_iff {μ : Measure α} {a b : ℝ} {u : Lp ℝ 2 μ} :
    u ∈ admissibleBox μ a b ↔ ∀ᵐ p ∂μ, a ≤ u p ∧ u p ≤ b := Iff.rfl

/-- `admissibleBox μ a b` is convex in $L^2(\mu)$ for any $\mu$ and $a, b \in \mathbb{R}$. -/
theorem convex_admissibleBox (μ : Measure α) (a b : ℝ) : Convex ℝ (admissibleBox μ a b) := by
  intro u hu v hv s t hs ht hst
  rw [mem_admissibleBox_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (s • u) (t • v), Lp.coeFn_smul s u,
    Lp.coeFn_smul t v] with p hup hvp hadd hsu htv
  rw [hadd, Pi.add_apply, hsu, htv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc
      a = s * a + t * a := by linear_combination -a * hst
      _ ≤ s * u p + t * v p :=
        add_le_add (mul_le_mul_of_nonneg_left hup.1 hs) (mul_le_mul_of_nonneg_left hvp.1 ht)
  · calc
      s * u p + t * v p ≤ s * b + t * b :=
        add_le_add (mul_le_mul_of_nonneg_left hup.2 hs) (mul_le_mul_of_nonneg_left hvp.2 ht)
      _ = b := by linear_combination b * hst

/-- `admissibleBox μ a b` is closed in the norm topology of $L^2(\mu)$. -/
theorem isClosed_admissibleBox (μ : Measure α) (a b : ℝ) : IsClosed (admissibleBox μ a b) := by
  refine IsSeqClosed.isClosed fun f u hf hlim ↦ ?_
  rw [mem_admissibleBox_iff]
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hf_all : ∀ᵐ p ∂μ, ∀ n : ℕ, a ≤ f n p ∧ f n p ≤ b :=
    ae_all_iff.mpr fun n ↦ mem_admissibleBox_iff.mp (hf n)
  filter_upwards [hf_all, hφ] with p hp hφp
  exact isClosed_Icc.mem_of_tendsto hφp (Eventually.of_forall fun k ↦ hp (φ k))

/-- Constant control $p \mapsto c$ as an element of $L^2(\mu)$ on a finite measure space. -/
noncomputable def constControlLp (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) : Lp ℝ 2 μ :=
  (memLp_const c).toLp (fun _ ↦ c)

/-- Any representative of `constControlLp μ c` equals $c$ $\mu$-almost everywhere. -/
theorem constControlLp_ae_eq (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) :
    (constControlLp μ c : α → ℝ) =ᵐ[μ] fun _ ↦ c :=
  MemLp.coeFn_toLp (memLp_const c)

@[simp, grind =]
lemma constControlLp_zero (μ : Measure α) [IsFiniteMeasure μ] : constControlLp μ 0 = 0 :=
  MemLp.toLp_zero _

/-- When $a \le c \le b$, the constant control $c$ belongs to `admissibleBox μ a b`. -/
theorem constControlLp_mem_admissibleBox (μ : Measure α) [IsFiniteMeasure μ]
    {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) : constControlLp μ c ∈ admissibleBox μ a b := by
  rw [mem_admissibleBox_iff]
  filter_upwards [constControlLp_ae_eq μ c] with p hp
  rw [hp]
  exact ⟨hac, hcb⟩

/-- On a finite measure space, `admissibleBox μ a b` is nonempty whenever $a \le b$. -/
theorem nonempty_admissibleBox (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    (admissibleBox μ a b).Nonempty :=
  ⟨constControlLp μ a, constControlLp_mem_admissibleBox μ le_rfl hab⟩

/-- The $L^1(\mu)$ norm functional $\|u\|_1 = \int |u(p)| \, d\mu(p)$ on $u \in L^2(\mu)$. -/
noncomputable def l1NormLp {μ : Measure α} (u : Lp ℝ 2 μ) : ℝ := ∫ p, |u p| ∂μ

lemma l1NormLp_def {μ : Measure α} (u : Lp ℝ 2 μ) : l1NormLp u = ∫ p, |u p| ∂μ := rfl

/-- `l1NormLp u` is nonnegative for every $u \in L^2(\mu)$. -/
theorem l1NormLp_nonneg {μ : Measure α} (u : Lp ℝ 2 μ) : 0 ≤ l1NormLp u :=
  integral_nonneg fun p ↦ abs_nonneg (u p)

@[simp, grind =]
lemma l1NormLp_zero (μ : Measure α) : l1NormLp (0 : Lp ℝ 2 μ) = 0 := by
  rw [l1NormLp_def]
  have h0 : (fun p ↦ |(0 : Lp ℝ 2 μ) p|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with p hp
    rw [hp, Pi.zero_apply, abs_zero]
  rw [integral_congr_ae h0, integral_zero]

@[simp, grind =]
lemma l1NormLp_neg {μ : Measure α} (u : Lp ℝ 2 μ) : l1NormLp (-u) = l1NormLp u := by
  rw [l1NormLp_def, l1NormLp_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg u] with p hp
  rw [hp, Pi.neg_apply, abs_neg]

/-- Absolute homogeneity of `l1NormLp` with respect to real scalar multiplication. -/
theorem l1NormLp_smul {μ : Measure α} (c : ℝ) (u : Lp ℝ 2 μ) :
    l1NormLp (c • u) = |c| * l1NormLp u := by
  rw [l1NormLp_def, l1NormLp_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c u] with p hp
  rw [hp, Pi.smul_apply, smul_eq_mul, abs_mul]

/-- On a finite measure space, $p \mapsto |u(p)|$ is $\mu$-integrable for every $u \in L^2(\mu)$. -/
theorem integrable_abs_lp_two {μ : Measure α} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) :
    Integrable (fun p ↦ |u p|) μ :=
  ((Lp.memLp u).integrable one_le_two).abs

/-- Subadditivity of `l1NormLp` on $L^2(\mu)$ when $\mu$ is finite. -/
theorem l1NormLp_add_le {μ : Measure α} [IsFiniteMeasure μ] (u v : Lp ℝ 2 μ) :
    l1NormLp (u + v) ≤ l1NormLp u + l1NormLp v := by
  rw [l1NormLp_def, l1NormLp_def, l1NormLp_def,
    ← integral_add (integrable_abs_lp_two u) (integrable_abs_lp_two v)]
  refine integral_mono_ae (integrable_abs_lp_two (u + v))
    ((integrable_abs_lp_two u).add (integrable_abs_lp_two v)) ?_
  filter_upwards [Lp.coeFn_add u v] with p hp
  exact hp.symm ▸ abs_add_le (u p) (v p)

/-- On a finite measure space, `l1NormLp` is convex on $L^2(\mu)$. -/
theorem convexOn_l1NormLp (μ : Measure α) [IsFiniteMeasure μ] :
    ConvexOn ℝ Set.univ (l1NormLp (μ := μ)) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht _ ↦ (l1NormLp_add_le _ _).trans_eq ?_⟩
  rw [l1NormLp_smul, l1NormLp_smul, abs_of_nonneg hs, abs_of_nonneg ht, smul_eq_mul, smul_eq_mul]

private lemma norm_sq_lp_eq_integral_sq {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ p, (u p) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [sq])

private lemma integrable_sq_lp {μ : Measure α} (u : Lp ℝ 2 μ) :
    Integrable (fun p ↦ (u p) ^ 2) μ := by
  simpa only [RCLike.inner_apply, conj_trivial, sq] using L2.integrable_inner (𝕜 := ℝ) u u

/-- Cauchy–Schwarz bound $\|u\|_1 \le \sqrt{\mu(\alpha)} \, \|u\|_2$ on $L^2(\mu)$ for
finite $\mu$. -/
theorem l1NormLp_le_sqrt_measure_mul_norm {μ : Measure α} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) :
    l1NormLp u ≤ Real.sqrt (μ.real Set.univ) * ‖u‖ := by
  let one : Lp ℝ 2 μ := constControlLp μ 1
  let uAbs : Lp ℝ 2 μ := |u|
  have hone_sq : ‖one‖ ^ 2 = μ.real Set.univ := by
    rw [norm_sq_lp_eq_integral_sq]
    have hae : (fun p ↦ (one p) ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [constControlLp_ae_eq μ 1] with p hp
      rw [hp, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
  have hone_norm : ‖one‖ = Real.sqrt (μ.real Set.univ) := by
    rw [← hone_sq, Real.sqrt_sq (norm_nonneg _)]
  have huAbs_norm : ‖uAbs‖ = ‖u‖ := by
    have hsq : ‖uAbs‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral_sq, norm_sq_lp_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs u] with p hp
      rw [hp, sq_abs]
    nlinarith [norm_nonneg uAbs, norm_nonneg u]
  have hinner : ⟪one, uAbs⟫_ℝ = l1NormLp u := by
    rw [L2.inner_def, l1NormLp_def]
    refine integral_congr_ae ?_
    filter_upwards [constControlLp_ae_eq μ 1, Lp.coeFn_abs u] with p hp1 hpa
    dsimp only [one, uAbs]
    simp only [RCLike.inner_apply, conj_trivial, hp1, hpa, mul_one]
  calc
    l1NormLp u = ⟪one, uAbs⟫_ℝ := hinner.symm
    _ ≤ ‖one‖ * ‖uAbs‖ := real_inner_le_norm one uAbs
    _ = Real.sqrt (μ.real Set.univ) * ‖u‖ := by rw [hone_norm, huAbs_norm]

/-- Lipschitz bound $|\|u\|_1 - \|v\|_1| \le \sqrt{\mu(\alpha)} \, \|u - v\|_2$ on $L^2(\mu)$. -/
theorem abs_l1NormLp_sub_le {μ : Measure α} [IsFiniteMeasure μ] (u v : Lp ℝ 2 μ) :
    |l1NormLp u - l1NormLp v| ≤ Real.sqrt (μ.real Set.univ) * ‖u - v‖ := by
  have h1 : l1NormLp u - l1NormLp v ≤ l1NormLp (u - v) := by
    have h := l1NormLp_add_le (u - v) v
    rw [sub_add_cancel] at h
    linarith
  have h2 : l1NormLp v - l1NormLp u ≤ l1NormLp (u - v) := by
    have h := l1NormLp_add_le (v - u) u
    rw [sub_add_cancel, show v - u = -(u - v) by abel, l1NormLp_neg] at h
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (l1NormLp_le_sqrt_measure_mul_norm (u - v))

/-- On a finite measure space, `l1NormLp` is continuous on $L^2(\mu)$. -/
@[continuity, fun_prop]
theorem continuous_l1NormLp {μ : Measure α} [IsFiniteMeasure μ] :
    Continuous (l1NormLp (μ := μ)) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt (μ.real Set.univ)))
    fun u v ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact abs_l1NormLp_sub_le u v

/-- Extended-real nonsmooth regularizer $R(z) = \gamma_s \|z\|_1 + I_{\mathcal{C}}(z)$ on
$L^2(\mu)$, taking value $\gamma_s \|z\|_1$ on `admissibleBox μ a b` and $\top$ outside. -/
noncomputable def nonsmoothReg (μ : Measure α) (γ_s a b : ℝ) (z : Lp ℝ 2 μ) : EReal := by
  classical exact if z ∈ admissibleBox μ a b then ((γ_s * l1NormLp z : ℝ) : EReal) else ⊤

lemma nonsmoothReg_def (μ : Measure α) (γ_s a b : ℝ) (z : Lp ℝ 2 μ) :
    nonsmoothReg μ γ_s a b z = @ite EReal (z ∈ admissibleBox μ a b) (Classical.propDecidable _)
      ((γ_s * l1NormLp z : ℝ) : EReal) ⊤ := rfl

/-- On `admissibleBox μ a b`, `nonsmoothReg` evaluates to $(\gamma_s \|z\|_1 : \mathrm{EReal})$. -/
theorem nonsmoothReg_of_mem {μ : Measure α} {γ_s a b : ℝ} {z : Lp ℝ 2 μ}
    (hz : z ∈ admissibleBox μ a b) :
    nonsmoothReg μ γ_s a b z = ((γ_s * l1NormLp z : ℝ) : EReal) := by
  simp only [nonsmoothReg_def, hz, ↓reduceIte]

/-- Outside `admissibleBox μ a b`, `nonsmoothReg` evaluates to $\top$. -/
theorem nonsmoothReg_of_notMem {μ : Measure α} {γ_s a b : ℝ} {z : Lp ℝ 2 μ}
    (hz : z ∉ admissibleBox μ a b) : nonsmoothReg μ γ_s a b z = ⊤ := by
  simp only [nonsmoothReg_def, hz, ↓reduceIte]

/-- `nonsmoothReg` never takes the value $\bot$. -/
theorem nonsmoothReg_ne_bot (μ : Measure α) (γ_s a b : ℝ) (z : Lp ℝ 2 μ) :
    nonsmoothReg μ γ_s a b z ≠ ⊥ := by
  by_cases hz : z ∈ admissibleBox μ a b
  · exact nonsmoothReg_of_mem hz ▸ EReal.coe_ne_bot _
  · exact nonsmoothReg_of_notMem hz ▸ top_ne_bot

@[simp, grind =]
theorem nonsmoothReg_eq_top_iff {μ : Measure α} {γ_s a b : ℝ} {z : Lp ℝ 2 μ} :
    nonsmoothReg μ γ_s a b z = ⊤ ↔ z ∉ admissibleBox μ a b := by
  by_cases hz : z ∈ admissibleBox μ a b
  · rw [nonsmoothReg_of_mem hz]
    exact ⟨fun h ↦ False.elim (EReal.coe_ne_top _ h), fun h ↦ False.elim (h hz)⟩
  · exact ⟨fun _ ↦ hz, fun _ ↦ nonsmoothReg_of_notMem hz⟩

/-- Real Hilbert-space subdifferential membership $g \in \partial R(z)$ for
$R(z) = \gamma_s \|z\|_1 + I_{\mathcal{C}}(z)$ on $L^2(\mu)$. -/
def MemSubdiffNonsmoothReg (μ : Measure α) (γ_s a b : ℝ) (z g : Lp ℝ 2 μ) : Prop :=
  z ∈ admissibleBox μ a b ∧
    ∀ w ∈ admissibleBox μ a b, ⟪g, w - z⟫_ℝ ≤ γ_s * l1NormLp w - γ_s * l1NormLp z

lemma memSubdiffNonsmoothReg_def (μ : Measure α) (γ_s a b : ℝ) (z g : Lp ℝ 2 μ) :
    MemSubdiffNonsmoothReg μ γ_s a b z g = (z ∈ admissibleBox μ a b ∧
      ∀ w ∈ admissibleBox μ a b, ⟪g, w - z⟫_ℝ ≤ γ_s * l1NormLp w - γ_s * l1NormLp z) := rfl

@[simp, grind =]
lemma memSubdiffNonsmoothReg_iff {μ : Measure α} {γ_s a b : ℝ} {z g : Lp ℝ 2 μ} :
    MemSubdiffNonsmoothReg μ γ_s a b z g ↔ z ∈ admissibleBox μ a b ∧
      ∀ w ∈ admissibleBox μ a b, ⟪g, w - z⟫_ℝ ≤ γ_s * l1NormLp w - γ_s * l1NormLp z := Iff.rfl

/-- Extended-real subgradient inequality: if $g \in \partial R(z)$, then
$R(z) + \langle g, w - z \rangle \le R(w)$ for every $w \in L^2(\mu)$. -/
theorem nonsmoothReg_add_inner_le_of_memSubdiffNonsmoothReg {μ : Measure α} {γ_s a b : ℝ}
    {z g : Lp ℝ 2 μ} (hg : MemSubdiffNonsmoothReg μ γ_s a b z g) (w : Lp ℝ 2 μ) :
    nonsmoothReg μ γ_s a b z + ((⟪g, w - z⟫_ℝ : ℝ) : EReal) ≤ nonsmoothReg μ γ_s a b w := by
  rw [nonsmoothReg_of_mem hg.1]
  by_cases hw : w ∈ admissibleBox μ a b
  · rw [nonsmoothReg_of_mem hw, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hg.2 w hw]
  · exact nonsmoothReg_of_notMem hw ▸ le_top

/-- Monotonicity of $\partial R$: if $g_1 \in \partial R(z_1)$ and $g_2 \in \partial R(z_2)$,
then $0 \le \langle g_1 - g_2, z_1 - z_2 \rangle$. -/
theorem inner_sub_nonneg_of_memSubdiffNonsmoothReg {μ : Measure α} {γ_s a b : ℝ}
    {z₁ g₁ z₂ g₂ : Lp ℝ 2 μ} (h₁ : MemSubdiffNonsmoothReg μ γ_s a b z₁ g₁)
    (h₂ : MemSubdiffNonsmoothReg μ γ_s a b z₂ g₂) : 0 ≤ ⟪g₁ - g₂, z₁ - z₂⟫_ℝ := by
  have h12 := h₁.2 z₂ h₂.1
  have h21 := h₂.2 z₁ h₁.1
  have hflip : -⟪g₁, z₂ - z₁⟫_ℝ = ⟪g₁, z₁ - z₂⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

end BoxAndL1

/-! ### 2. Pointwise and $L^2(\mu)$ closed-form $z$-subproblem solver $P_{\mathcal{C}}(S_\tau)$ -/

section ScalarProximal

/-- Scalar box-projection operator $P_{[a,b]}(v) = \min(b, \max(v, a))$. -/
def scalarBoxProj (a b v : ℝ) : ℝ := min b (max v a)

lemma scalarBoxProj_def (a b v : ℝ) : scalarBoxProj a b v = min b (max v a) := rfl

@[simp, grind =]
lemma scalarBoxProj_apply (a b v : ℝ) : scalarBoxProj a b v = min b (max v a) := rfl

/-- When $a \le b$, `scalarBoxProj a b v` lies in $[a, b]$ for every $v \in \mathbb{R}$. -/
theorem scalarBoxProj_mem_Icc {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    scalarBoxProj a b v ∈ Set.Icc a b :=
  ⟨le_min hab (le_max_right v a), min_le_left b (max v a)⟩

/-- `scalarBoxProj a b` fixes every point of $[a, b]$. -/
theorem scalarBoxProj_eq_self {a b v : ℝ} (hv : v ∈ Set.Icc a b) : scalarBoxProj a b v = v := by
  rw [scalarBoxProj_def, max_eq_left hv.1, min_eq_right hv.2]

/-- Scalar box projection $v \mapsto \min(b, \max(v, a))$ is monotone nondecreasing. -/
theorem monotone_scalarBoxProj (a b : ℝ) : Monotone (scalarBoxProj a b) :=
  fun _ _ hxy ↦ min_le_min_left b (max_le_max_right a hxy)

/-- Continuity of `scalarBoxProj a b`. -/
@[continuity, fun_prop]
theorem continuous_scalarBoxProj (a b : ℝ) : Continuous (scalarBoxProj a b) := by
  rw [show scalarBoxProj a b = _ from funext (scalarBoxProj_def a b)]
  fun_prop

/-- The residual map $v \mapsto v - P_{[a,b]}(v)$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_sub_scalarBoxProj (a b : ℝ) : Monotone (fun v ↦ v - scalarBoxProj a b v) := by
  intro x y hxy
  dsimp only [scalarBoxProj]
  rcases max_cases x a with ⟨hxa, hxa'⟩ | ⟨hxa, hxa'⟩ <;>
    rcases max_cases y a with ⟨hya, hya'⟩ | ⟨hya, hya'⟩ <;>
    rcases min_cases b (max x a) with ⟨hbx, hbx'⟩ | ⟨hbx, hbx'⟩ <;>
    rcases min_cases b (max y a) with ⟨hby, hby'⟩ | ⟨hby, hby'⟩ <;> linarith

/-- Composite scalar box-soft-thresholding operator $T(v) = P_{[a,b]}(S_\tau(v))$. -/
def scalarBoxSoft (a b τ v : ℝ) : ℝ := scalarBoxProj a b (Real.softThreshold τ v)

lemma scalarBoxSoft_def (a b τ v : ℝ) :
    scalarBoxSoft a b τ v = scalarBoxProj a b (Real.softThreshold τ v) := rfl

/-- When $a \le b$, `scalarBoxSoft a b τ v` lies in $[a, b]$ for every $\tau, v \in \mathbb{R}$. -/
theorem scalarBoxSoft_mem_Icc {a b : ℝ} (hab : a ≤ b) (τ v : ℝ) :
    scalarBoxSoft a b τ v ∈ Set.Icc a b :=
  scalarBoxProj_mem_Icc hab (Real.softThreshold τ v)

/-- Scalar box-soft-thresholding $v \mapsto P_{[a,b]}(S_\tau(v))$ is monotone nondecreasing. -/
theorem monotone_scalarBoxSoft (a b τ : ℝ) : Monotone (scalarBoxSoft a b τ) :=
  (monotone_scalarBoxProj a b).comp (Real.monotone_softThreshold τ)

/-- For $0 \le \tau$, the residual $v \mapsto v - P_{[a,b]}(S_\tau(v))$ is monotone. -/
theorem monotone_sub_scalarBoxSoft (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Monotone (fun v ↦ v - scalarBoxSoft a b τ v) := by
  intro y x hyx
  dsimp only
  have h1 := Real.monotone_sub_softThreshold hτ hyx
  have h2 := monotone_sub_scalarBoxProj a b (Real.monotone_softThreshold τ hyx)
  rw [scalarBoxSoft_def, scalarBoxSoft_def]
  linarith

/-- Scalar firm nonexpansiveness of `scalarBoxSoft` for $0 \le \tau$:
$(T(x) - T(y))^2 + ((x - T(x)) - (y - T(y)))^2 \le (x - y)^2$. -/
theorem firmly_nonexpansive_scalarBoxSoft (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x y : ℝ) :
    (scalarBoxSoft a b τ x - scalarBoxSoft a b τ y) ^ 2 +
      ((x - scalarBoxSoft a b τ x) - (y - scalarBoxSoft a b τ y)) ^ 2 ≤ (x - y) ^ 2 := by
  have hcross : 0 ≤ (scalarBoxSoft a b τ x - scalarBoxSoft a b τ y) *
      ((x - scalarBoxSoft a b τ x) - (y - scalarBoxSoft a b τ y)) := by
    rcases le_total y x with hyx | hxy
    · exact mul_nonneg (sub_nonneg.mpr (monotone_scalarBoxSoft a b τ hyx))
        (sub_nonneg.mpr (monotone_sub_scalarBoxSoft a b hτ hyx))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (monotone_scalarBoxSoft a b τ hxy))
        (sub_nonpos.mpr (monotone_sub_scalarBoxSoft a b hτ hxy))
  have hid : (x - y) ^ 2 = (scalarBoxSoft a b τ x - scalarBoxSoft a b τ y) ^ 2 +
      ((x - scalarBoxSoft a b τ x) - (y - scalarBoxSoft a b τ y)) ^ 2 +
      2 * ((scalarBoxSoft a b τ x - scalarBoxSoft a b τ y) *
        ((x - scalarBoxSoft a b τ x) - (y - scalarBoxSoft a b τ y))) := by ring
  linarith

/-- Pointwise $1$-Lipschitz bound $|T(x) - T(y)| \le |x - y|$ for `scalarBoxSoft` ($0 \le \tau$). -/
theorem abs_scalarBoxSoft_sub_le (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x y : ℝ) :
    |scalarBoxSoft a b τ x - scalarBoxSoft a b τ y| ≤ |x - y| := by
  rw [← sq_le_sq]
  linarith [firmly_nonexpansive_scalarBoxSoft a b hτ x y,
    sq_nonneg ((x - scalarBoxSoft a b τ x) - (y - scalarBoxSoft a b τ y))]

/-- Pointwise variational inequality for $z^* = P_{[a,b]}(S_{\gamma_s/\beta}(w))$: for $a \le b$,
$0 \le \gamma_s$, $0 < \beta$, and $z \in [a, b]$,
$0 \le \gamma_s |z| - \gamma_s |z^*| + \beta (z^* - w)(z - z^*)$. -/
theorem scalarBoxSoft_vi_nonneg {a b γ_s β : ℝ} (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β)
    (w : ℝ) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    0 ≤ γ_s * |z| - γ_s * |scalarBoxSoft a b (γ_s / β) w| +
      β * (scalarBoxSoft a b (γ_s / β) w - w) * (z - scalarBoxSoft a b (γ_s / β) w) := by
  set τ := γ_s / β
  have hτ : 0 ≤ τ := div_nonneg hγs hβ.le
  have hβτ : β * τ = γ_s := mul_div_cancel₀ γ_s hβ.ne'
  set s := Real.softThreshold τ w
  rcases lt_or_ge s a with hsa | has
  · have hz_star : scalarBoxSoft a b τ w = a := by
      rw [scalarBoxSoft_def, scalarBoxProj_def, max_eq_right hsa.le, min_eq_right hab]
    rw [hz_star]
    have hza : 0 ≤ z - a := sub_nonneg.mpr hz.1
    rcases le_or_gt 0 a with ha0 | ha0
    · have hw_le : w ≤ a + τ := by
        by_contra hgt
        push Not at hgt
        linarith [Real.softThreshold_of_ge hτ (show τ ≤ w by linarith)]
      rw [abs_of_nonneg (ha0.trans hz.1), abs_of_nonneg ha0]
      have h2 : β * (-τ) ≤ β * (a - w) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
      nlinarith
    · have hw_lt : w < -τ := (Real.softThreshold_neg_iff hτ).mp (hsa.trans ha0)
      have hs_eq : s = w + τ := Real.softThreshold_of_le_neg hτ hw_lt.le
      have h2 : β * τ ≤ β * (a - w) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
      have htri : |a| ≤ |z| + |a - z| := by simpa only [add_sub_cancel] using abs_add_le z (a - z)
      have h_az : |a - z| = z - a := by rw [abs_sub_comm, abs_of_nonneg hza]
      nlinarith
  · rcases le_or_gt s b with hsb | hbs
    · rw [scalarBoxSoft_def, scalarBoxProj_eq_self ⟨has, hsb⟩]
      have hgap := Real.proximal_gap_softThreshold hτ w z
      have hquad : (1 / 2) * (w - z) ^ 2 - (1 / 2) * (w - s) ^ 2 - (1 / 2) * (z - s) ^ 2 =
          (s - w) * (z - s) := by ring
      have hmul := mul_nonneg hβ.le (show 0 ≤ τ * (|z| - |s|) + (s - w) * (z - s) by linarith)
      have hexp : β * (τ * (|z| - |s|) + (s - w) * (z - s)) =
          γ_s * |z| - γ_s * |s| + β * (s - w) * (z - s) := by linear_combination (|z| - |s|) * hβτ
      linarith
    · have hz_star : scalarBoxSoft a b τ w = b := by
        rw [scalarBoxSoft_def, scalarBoxProj_def, max_eq_left (hab.trans hbs.le),
          min_eq_left hbs.le]
      rw [hz_star]
      have hbz : 0 ≤ b - z := sub_nonneg.mpr hz.2
      rcases le_or_gt b 0 with hb0 | hb0
      · have hw_ge : b - τ ≤ w := by
          by_contra hlt
          push Not at hlt
          linarith [Real.softThreshold_of_le_neg hτ (show w ≤ -τ by linarith)]
        rw [abs_of_nonpos (hz.2.trans hb0), abs_of_nonpos hb0]
        have h2 : β * (-τ) ≤ β * (w - b) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        nlinarith
      · have hw_gt : τ < w := (Real.softThreshold_pos_iff hτ).mp (hb0.trans hbs)
        have hs_eq : s = w - τ := Real.softThreshold_of_ge hτ hw_gt.le
        have h2 : β * τ ≤ β * (w - b) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have htri : |b| ≤ |z| + |b - z| := by simpa only [add_sub_cancel] using abs_add_le z (b - z)
        have h_bz : |b - z| = b - z := abs_of_nonneg hbz
        nlinarith

/-- Scalar quadratic strong-convexity gap for $z^* = P_{[a,b]}(S_{\gamma_s/\beta}(w))$: for
$a \le b$, $0 \le \gamma_s$, $0 < \beta$, and every $z \in [a, b]$,
$\gamma_s |z^*| + \frac{\beta}{2}(w - z^*)^2 + \frac{\beta}{2}(z - z^*)^2 \le
\gamma_s |z| + \frac{\beta}{2}(w - z)^2$. -/
theorem proximal_gap_scalarBoxSoft {a b γ_s β : ℝ} (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β)
    (w : ℝ) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    γ_s * |scalarBoxSoft a b (γ_s / β) w| +
        (β / 2) * (w - scalarBoxSoft a b (γ_s / β) w) ^ 2 +
        (β / 2) * (z - scalarBoxSoft a b (γ_s / β) w) ^ 2 ≤
      γ_s * |z| + (β / 2) * (w - z) ^ 2 := by
  have hvi := scalarBoxSoft_vi_nonneg hab hγs hβ w hz
  set z_star := scalarBoxSoft a b (γ_s / β) w
  have hid : (β / 2) * (w - z) ^ 2 - (β / 2) * (w - z_star) ^ 2 - (β / 2) * (z - z_star) ^ 2 =
      β * (z_star - w) * (z - z_star) := by ring
  linarith

end ScalarProximal

section LpProximal

variable {α : Type*} [MeasurableSpace α]

private lemma softThreshold_zero_right_all (τ : ℝ) : Real.softThreshold τ 0 = 0 := by
  have h := Real.softThreshold_neg τ 0
  rw [neg_zero] at h
  linarith

private lemma abs_max_zero_sub_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  rcases max_cases u 0 with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ <;>
    rcases max_cases v 0 with ⟨hv, hv'⟩ | ⟨hv, hv'⟩
  · rw [hu, hv]
  · rw [hu, hv]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (u - v)], by linarith [le_abs_self (u - v)]⟩
  · rw [hu, hv]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (u - v)], by linarith [abs_nonneg (u - v)]⟩
  · rw [hu, hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma lipschitzWith_two_softThreshold (τ : ℝ) :
    LipschitzWith 2 (Real.softThreshold τ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_two, Real.dist_eq, Real.dist_eq, Real.softThreshold_def, Real.softThreshold_def]
  have h1 : |max (x - τ) 0 - max (y - τ) 0| ≤ |x - y| := by
    simpa only [sub_sub_sub_cancel_right] using abs_max_zero_sub_le (x - τ) (y - τ)
  have h2 : |max (-x - τ) 0 - max (-y - τ) 0| ≤ |x - y| := by
    have h := abs_max_zero_sub_le (-x - τ) (-y - τ)
    rwa [show -x - τ - (-y - τ) = -(x - y) by ring, abs_neg] at h
  calc
    |(max (x - τ) 0 - max (-x - τ) 0) - (max (y - τ) 0 - max (-y - τ) 0)|
        = |(max (x - τ) 0 - max (y - τ) 0) + -(max (-x - τ) 0 - max (-y - τ) 0)| := by ring_nf
    _ ≤ |max (x - τ) 0 - max (y - τ) 0| + |-(max (-x - τ) 0 - max (-y - τ) 0)| := abs_add_le _ _
    _ = |max (x - τ) 0 - max (y - τ) 0| + |max (-x - τ) 0 - max (-y - τ) 0| := by rw [abs_neg]
    _ ≤ |x - y| + |x - y| := add_le_add h1 h2
    _ = 2 * |x - y| := by ring

/-- Pointwise soft-thresholding operator $S_\tau$ lifted to $L^2(\mu)$. -/
@[no_expose]
noncomputable def lpSoftThreshold (μ : Measure α) (τ : ℝ) (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (lipschitzWith_two_softThreshold τ).compLp (softThreshold_zero_right_all τ) v

/-- Almost-everywhere pointwise formula for `lpSoftThreshold`. -/
theorem lpSoftThreshold_ae_eq (μ : Measure α) (τ : ℝ) (v : Lp ℝ 2 μ) :
    (lpSoftThreshold μ τ v : α → ℝ) =ᵐ[μ] fun p ↦ Real.softThreshold τ (v p) :=
  (lipschitzWith_two_softThreshold τ).coeFn_compLp (softThreshold_zero_right_all τ) v

@[simp, grind =]
lemma lpSoftThreshold_zero (μ : Measure α) (τ : ℝ) : lpSoftThreshold μ τ 0 = 0 :=
  (lipschitzWith_two_softThreshold τ).compLp_zero (softThreshold_zero_right_all τ)

private lemma memLp_scalarBoxProj (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (v : Lp ℝ 2 μ) : MemLp (fun p ↦ scalarBoxProj a b (v p)) 2 μ := by
  refine MemLp.of_bound
    ((continuous_scalarBoxProj a b).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (max |a| |b|) (Eventually.of_forall fun p ↦ ?_)
  obtain ⟨hlow, hhigh⟩ := scalarBoxProj_mem_Icc hab (v p)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr
    ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
     by linarith [le_abs_self b, le_max_right |a| |b|]⟩

/-- Pointwise box-projection operator $P_{\mathcal{C}}$ lifted to $L^2(\mu)$ on a finite measure
space for $a \le b$. -/
@[no_expose]
noncomputable def lpBoxProj (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_scalarBoxProj μ hab v).toLp (fun p ↦ scalarBoxProj a b (v p))

/-- Almost-everywhere pointwise formula for `lpBoxProj`. -/
theorem lpBoxProj_ae_eq (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (v : Lp ℝ 2 μ) : (lpBoxProj μ hab v : α → ℝ) =ᵐ[μ] fun p ↦ scalarBoxProj a b (v p) :=
  MemLp.coeFn_toLp (memLp_scalarBoxProj μ hab v)

/-- `lpBoxProj μ hab v` lies in `admissibleBox μ a b`. -/
theorem lpBoxProj_mem_admissibleBox (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (v : Lp ℝ 2 μ) : lpBoxProj μ hab v ∈ admissibleBox μ a b := by
  rw [mem_admissibleBox_iff]
  filter_upwards [lpBoxProj_ae_eq μ hab v] with p hp
  exact hp ▸ scalarBoxProj_mem_Icc hab (v p)

/-- Closed-form $L^2(\mu)$ proximal box-soft-thresholding operator $P_{\mathcal{C}}(S_\tau(v))$
on a finite measure space for $a \le b$. -/
noncomputable def lpBoxSoft (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (τ : ℝ) (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lpBoxProj μ hab (lpSoftThreshold μ τ v)

lemma lpBoxSoft_def (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (τ : ℝ) (v : Lp ℝ 2 μ) : lpBoxSoft μ hab τ v = lpBoxProj μ hab (lpSoftThreshold μ τ v) := rfl

/-- Almost-everywhere pointwise evaluation of `lpBoxSoft` via `scalarBoxSoft`. -/
theorem lpBoxSoft_ae_eq (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (τ : ℝ) (v : Lp ℝ 2 μ) :
    (lpBoxSoft μ hab τ v : α → ℝ) =ᵐ[μ] fun p ↦ scalarBoxSoft a b τ (v p) := by
  filter_upwards [lpBoxProj_ae_eq μ hab (lpSoftThreshold μ τ v),
    lpSoftThreshold_ae_eq μ τ v] with p hp1 hp2
  rw [lpBoxSoft_def, hp1, hp2, scalarBoxSoft_def]

/-- `lpBoxSoft μ hab τ v` always belongs to `admissibleBox μ a b`. -/
theorem lpBoxSoft_mem_admissibleBox (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (τ : ℝ) (v : Lp ℝ 2 μ) : lpBoxSoft μ hab τ v ∈ admissibleBox μ a b :=
  lpBoxProj_mem_admissibleBox μ hab (lpSoftThreshold μ τ v)

/-- Hilbert-space firm nonexpansiveness of `lpBoxSoft` on $L^2(\mu)$ for $a \le b$ and $0 \le \tau$:
$\|T(v_1) - T(v_2)\|^2 + \|(v_1 - T(v_1)) - (v_2 - T(v_2))\|^2 \le \|v_1 - v_2\|^2$. -/
theorem firmly_nonexpansive_lpBoxSoft (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {τ : ℝ} (hτ : 0 ≤ τ) (v₁ v₂ : Lp ℝ 2 μ) :
    ‖lpBoxSoft μ hab τ v₁ - lpBoxSoft μ hab τ v₂‖ ^ 2 +
      ‖(v₁ - lpBoxSoft μ hab τ v₁) - (v₂ - lpBoxSoft μ hab τ v₂)‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
  let dT := lpBoxSoft μ hab τ v₁ - lpBoxSoft μ hab τ v₂
  let dR := (v₁ - lpBoxSoft μ hab τ v₁) - (v₂ - lpBoxSoft μ hab τ v₂)
  let dv := v₁ - v₂
  rw [norm_sq_lp_eq_integral_sq dT, norm_sq_lp_eq_integral_sq dR, norm_sq_lp_eq_integral_sq dv,
    ← integral_add (integrable_sq_lp dT) (integrable_sq_lp dR)]
  refine integral_mono_ae ((integrable_sq_lp dT).add (integrable_sq_lp dR))
    (integrable_sq_lp dv) ?_
  filter_upwards [lpBoxSoft_ae_eq μ hab τ v₁, lpBoxSoft_ae_eq μ hab τ v₂,
    Lp.coeFn_sub (lpBoxSoft μ hab τ v₁) (lpBoxSoft μ hab τ v₂),
    Lp.coeFn_sub (v₁ - lpBoxSoft μ hab τ v₁) (v₂ - lpBoxSoft μ hab τ v₂),
    Lp.coeFn_sub v₁ (lpBoxSoft μ hab τ v₁),
    Lp.coeFn_sub v₂ (lpBoxSoft μ hab τ v₂),
    Lp.coeFn_sub v₁ v₂] with p hT1 hT2 hdT hdR hr1 hr2 hdv
  dsimp only [dT, dR, dv, Pi.add_apply]
  rw [hdT, hdR, hdv, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hr1, hr2, Pi.sub_apply,
    Pi.sub_apply, hT1, hT2]
  exact firmly_nonexpansive_scalarBoxSoft a b hτ (v₁ p) (v₂ p)

/-- Nonexpansiveness ($1$-Lipschitz property) of `lpBoxSoft` on $L^2(\mu)$ for $0 \le \tau$. -/
theorem norm_lpBoxSoft_sub_le (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {τ : ℝ} (hτ : 0 ≤ τ) (v₁ v₂ : Lp ℝ 2 μ) :
    ‖lpBoxSoft μ hab τ v₁ - lpBoxSoft μ hab τ v₂‖ ≤ ‖v₁ - v₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [firmly_nonexpansive_lpBoxSoft μ hab hτ v₁ v₂,
    sq_nonneg ‖(v₁ - lpBoxSoft μ hab τ v₁) - (v₂ - lpBoxSoft μ hab τ v₂)‖]

private lemma dualUpdate_eq_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β : ℝ} (hβ : β ≠ 0) (u_hat lam_hat z : E) :
    lam_hat - β • (u_hat - z) = β • (z - (u_hat - β⁻¹ • lam_hat)) := by
  rw [smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hβ, one_smul]
  abel

/-- Exact $L^2(\mu)$ variational inequality for the closed-form $z$-subproblem solution
$z^* = P_{\mathcal{C}}(S_{\gamma_s/\beta}(\hat{u} - \beta^{-1}\hat{\lambda}))$. -/
theorem lpBoxSoft_vi_nonneg {μ : Measure α} [IsFiniteMeasure μ] {a b γ_s β : ℝ}
    (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β) (u_hat lam_hat : Lp ℝ 2 μ)
    {z : Lp ℝ 2 μ} (hz : z ∈ admissibleBox μ a b) :
    0 ≤ γ_s * l1NormLp z -
        γ_s * l1NormLp (lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)) +
        ⟪z - lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat),
          lam_hat - β • (u_hat - lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat))⟫_ℝ := by
  let w := u_hat - β⁻¹ • lam_hat
  let z_star := lpBoxSoft μ hab (γ_s / β) w
  change 0 ≤ γ_s * l1NormLp z - γ_s * l1NormLp z_star +
    ⟪z - z_star, lam_hat - β • (u_hat - z_star)⟫_ℝ
  have hint1 : Integrable (fun p ↦ γ_s * |z p| - γ_s * |z_star p|) μ :=
    ((integrable_abs_lp_two z).const_mul γ_s).sub ((integrable_abs_lp_two z_star).const_mul γ_s)
  have hint2 : Integrable (fun p ↦ ⟪(z - z_star) p, (β • (z_star - w)) p⟫_ℝ) μ :=
    L2.integrable_inner (𝕜 := ℝ) (z - z_star) (β • (z_star - w))
  rw [dualUpdate_eq_smul_sub hβ.ne' u_hat lam_hat z_star, l1NormLp_def, l1NormLp_def,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_abs_lp_two z).const_mul γ_s)
      ((integrable_abs_lp_two z_star).const_mul γ_s),
    L2.inner_def, ← integral_add hint1 hint2]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mem_admissibleBox_iff.mp hz, lpBoxSoft_ae_eq μ hab (γ_s / β) w,
    Lp.coeFn_sub z z_star, Lp.coeFn_smul β (z_star - w), Lp.coeFn_sub z_star w]
    with p hzp hstar hsub1 hsmul hsub2
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsub1, hsmul, hsub2,
    RCLike.inner_apply, conj_trivial]
  have hvi := scalarBoxSoft_vi_nonneg hab hγs hβ (w p) hzp
  rw [← hstar] at hvi
  dsimp only [z_star, w] at hvi ⊢
  linarith

/-- Exact equivalence between the ADMM $z$-subproblem variational inequality on
`admissibleBox μ a b` and the closed-form formula
$z_{\mathrm{cand}} = P_{\mathcal{C}}(S_{\gamma_s/\beta}(\hat{u} - \beta^{-1}\hat{\lambda}))$. -/
theorem vi_iff_eq_lpBoxSoft {μ : Measure α} [IsFiniteMeasure μ] {a b γ_s β : ℝ}
    (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β) (u_hat lam_hat z_cand : Lp ℝ 2 μ) :
    (z_cand ∈ admissibleBox μ a b ∧
        ∀ z ∈ admissibleBox μ a b,
          0 ≤ γ_s * l1NormLp z - γ_s * l1NormLp z_cand +
            ⟪z - z_cand, lam_hat - β • (u_hat - z_cand)⟫_ℝ) ↔
      z_cand = lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat) := by
  let w := u_hat - β⁻¹ • lam_hat
  let z_star := lpBoxSoft μ hab (γ_s / β) w
  constructor
  · rintro ⟨hmem, hvi⟩
    have h1 := hvi z_star (lpBoxSoft_mem_admissibleBox μ hab (γ_s / β) w)
    have h2 := lpBoxSoft_vi_nonneg hab hγs hβ u_hat lam_hat hmem
    rw [dualUpdate_eq_smul_sub hβ.ne' u_hat lam_hat z_cand] at h1
    rw [dualUpdate_eq_smul_sub hβ.ne' u_hat lam_hat z_star] at h2
    have hsum : ⟪z_star - z_cand, β • (z_cand - w)⟫_ℝ + ⟪z_cand - z_star, β • (z_star - w)⟫_ℝ =
        -β * ‖z_cand - z_star‖ ^ 2 := by
      rw [inner_smul_right, inner_smul_right, show z_star - z_cand = -(z_cand - z_star) by abel,
        inner_neg_left, ← inner_neg_right, ← mul_add, ← inner_add_right,
        show -(z_cand - w) + (z_star - w) = -(z_cand - z_star) by abel,
        inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    dsimp only [z_star, w] at h1 h2 hsum
    have hsq_le : ‖z_cand - z_star‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hβ
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  · rintro rfl
    exact ⟨lpBoxSoft_mem_admissibleBox μ hab (γ_s / β) w,
      fun z hz ↦ lpBoxSoft_vi_nonneg hab hγs hβ u_hat lam_hat hz⟩

private lemma smoothAugmented_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (u_hat lam_hat z z₀ : H) :
    (-⟪lam_hat, u_hat - z⟫_ℝ + (β / 2) * ‖u_hat - z‖ ^ 2) -
        (-⟪lam_hat, u_hat - z₀⟫_ℝ + (β / 2) * ‖u_hat - z₀‖ ^ 2) =
      ⟪z - z₀, lam_hat - β • (u_hat - z₀)⟫_ℝ + (β / 2) * ‖z - z₀‖ ^ 2 := by
  have hnorm : ‖u_hat - z‖ ^ 2 =
      ‖u_hat - z₀‖ ^ 2 - 2 * ⟪u_hat - z₀, z - z₀⟫_ℝ + ‖z - z₀‖ ^ 2 := by
    rw [show u_hat - z = (u_hat - z₀) - (z - z₀) by abel, norm_sub_sq_real]
  have hlin : -⟪lam_hat, u_hat - z⟫_ℝ - -⟪lam_hat, u_hat - z₀⟫_ℝ = ⟪z - z₀, lam_hat⟫_ℝ := by
    rw [sub_neg_eq_add, neg_add_eq_sub, ← inner_sub_right,
      show u_hat - z₀ - (u_hat - z) = z - z₀ by abel, real_inner_comm]
  have hinner : ⟪z - z₀, lam_hat - β • (u_hat - z₀)⟫_ℝ =
      ⟪z - z₀, lam_hat⟫_ℝ - β * ⟪u_hat - z₀, z - z₀⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right, real_inner_comm (u_hat - z₀)]
  rw [hnorm, hinner]
  linarith

/-- Strong-convexity gap on `admissibleBox μ a b` for the closed-form $z$-subproblem minimizer
$z^* = P_{\mathcal{C}}(S_{\gamma_s/\beta}(\hat{u} - \beta^{-1}\hat{\lambda}))$. -/
theorem zSubproblem_proximal_gap_lpBoxSoft {μ : Measure α} [IsFiniteMeasure μ] {a b γ_s β : ℝ}
    (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β) (u_hat lam_hat : Lp ℝ 2 μ)
    {z : Lp ℝ 2 μ} (hz : z ∈ admissibleBox μ a b) :
    γ_s * l1NormLp (lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)) +
        (-⟪lam_hat, u_hat - lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)⟫_ℝ +
          (β / 2) * ‖u_hat - lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)‖ ^ 2) +
        (β / 2) * ‖z - lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)‖ ^ 2 ≤
      γ_s * l1NormLp z + (-⟪lam_hat, u_hat - z⟫_ℝ + (β / 2) * ‖u_hat - z‖ ^ 2) := by
  have hvi := lpBoxSoft_vi_nonneg hab hγs hβ u_hat lam_hat hz
  have hdiff :=
    smoothAugmented_diff β u_hat lam_hat z (lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat))
  linarith

/-- Unique global optimality of
$P_{\mathcal{C}}(S_{\gamma_s/\beta}(\hat{u} - \beta^{-1}\hat{\lambda}))$ for the extended-real ADMM
$z$-subproblem objective on $L^2(\mu)$. -/
theorem zSubproblem_min_iff_eq_lpBoxSoft {μ : Measure α} [IsFiniteMeasure μ] {a b γ_s β : ℝ}
    (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β) (u_hat lam_hat z_cand : Lp ℝ 2 μ) :
    (∀ z : Lp ℝ 2 μ,
        nonsmoothReg μ γ_s a b z_cand +
            ((-⟪lam_hat, u_hat - z_cand⟫_ℝ + (β / 2) * ‖u_hat - z_cand‖ ^ 2 : ℝ) : EReal) ≤
          nonsmoothReg μ γ_s a b z +
            ((-⟪lam_hat, u_hat - z⟫_ℝ + (β / 2) * ‖u_hat - z‖ ^ 2 : ℝ) : EReal)) ↔
      z_cand = lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat) := by
  set z_star := lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)
  have hstar_mem : z_star ∈ admissibleBox μ a b :=
    lpBoxSoft_mem_admissibleBox μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat)
  constructor
  · intro hmin
    have hle := hmin z_star
    rw [nonsmoothReg_of_mem hstar_mem, ← EReal.coe_add] at hle
    have hcand_mem : z_cand ∈ admissibleBox μ a b := by
      by_contra hnot
      rw [nonsmoothReg_of_notMem hnot, EReal.top_add_coe, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    rw [nonsmoothReg_of_mem hcand_mem, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hgap := zSubproblem_proximal_gap_lpBoxSoft hab hγs hβ u_hat lam_hat hcand_mem
    have hsq_le : ‖z_cand - z_star‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (half_pos hβ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  · rintro rfl z
    rw [nonsmoothReg_of_mem hstar_mem, ← EReal.coe_add]
    by_cases hz : z ∈ admissibleBox μ a b
    · rw [nonsmoothReg_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hgap := zSubproblem_proximal_gap_lpBoxSoft hab hγs hβ u_hat lam_hat hz
      have hsq : 0 ≤ (β / 2) * ‖z - z_star‖ ^ 2 := by positivity
      linarith
    · rw [nonsmoothReg_of_notMem hz, EReal.top_add_coe]
      exact le_top

/-- Subdifferential optimality of the ADMM dual update: if
$z_{\mathrm{cand}} = P_{\mathcal{C}}(S_{\gamma_s/\beta}(\hat{u} - \beta^{-1}\hat{\lambda}))$ and
$\lambda_{\mathrm{next}} = \hat{\lambda} - \beta (\hat{u} - z_{\mathrm{cand}})$, then
$-\lambda_{\mathrm{next}} \in \partial R(z_{\mathrm{cand}})$. -/
theorem memSubdiffNonsmoothReg_neg_dualUpdate_of_eq_lpBoxSoft
    {μ : Measure α} [IsFiniteMeasure μ] {a b γ_s β : ℝ}
    (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβ : 0 < β) {u_hat lam_hat z_cand lam_next : Lp ℝ 2 μ}
    (hz : z_cand = lpBoxSoft μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat))
    (hlam : lam_next = lam_hat - β • (u_hat - z_cand)) :
    MemSubdiffNonsmoothReg μ γ_s a b z_cand (-lam_next) := by
  subst hz hlam
  refine ⟨lpBoxSoft_mem_admissibleBox μ hab (γ_s / β) (u_hat - β⁻¹ • lam_hat), fun w hw ↦ ?_⟩
  have hvi := lpBoxSoft_vi_nonneg hab hγs hβ u_hat lam_hat hw
  rw [inner_neg_left, real_inner_comm]
  linarith

end LpProximal

end Papers.arxiv_2603_00769
