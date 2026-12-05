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

public import Papers.arxiv_2610_40312.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Inverse Perturbation Family and Joint Smoothness

This module formalizes the exact parameter domain $I_g$ for smooth endpoint-vanishing
perturbations $E - t g$ of the equality curve $E(x) = x$ on $[0, 1]$, the inverse family
$F_g(t, \cdot) = (E - t g)^{-1}$, joint continuity in $(t, y)$, first spatial and parameter
derivatives, spatial $C^\infty([0, 1])$ smoothness, and joint $C^\infty$ smoothness on
$I_g \times [0, 1]$ up to the spatial endpoints.

## Main declarations

* `Papers.arxiv_2610_40312.deltaSlope`: the local slope $\Delta_g(t, x) = 1 - t g'(x)$.
* `Papers.arxiv_2610_40312.minSlope`: the minimum slope
  $\mu_g(t) = \min_{x \in [0, 1]} \Delta_g(t, x)$.
* `Papers.arxiv_2610_40312.invParamDomain`: the admissible parameter domain
  $I_g = \{t \in \mathbb{R} : \mu_g(t) > 0\}$.
* `Papers.arxiv_2610_40312.minDeriv` and `Papers.arxiv_2610_40312.maxDeriv`: the extreme
  derivatives $m_g = \min_{[0, 1]} g'$ and $M_g = \max_{[0, 1]} g'$.
* `Papers.arxiv_2610_40312.invPerturb`: the inverse family $F_g(t, \cdot) = (E - t g)^{-1}$ on
  $[0, 1]$.
* `Papers.arxiv_2610_40312.abs_invPerturb_sub_le` and
  `Papers.arxiv_2610_40312.continuousOn_invPerturb_joint`: joint continuity modulus and
  joint continuity on $I_g \times [0, 1]$.
* `Papers.arxiv_2610_40312.invPerturb_mem_smoothIcc`,
  `Papers.arxiv_2610_40312.derivIcc_invPerturb`,
  `Papers.arxiv_2610_40312.hasDerivAt_invPerturb_param`, and
  `Papers.arxiv_2610_40312.contDiffOn_invPerturb_joint`: spatial smoothness, first-order
  derivatives, and joint $C^\infty$ smoothness on $I_g \times [0, 1]$.

## Source correspondence

* Subsection 3.4, Lemma 2 (`\label{lem:inverse-variation}`, lines 1807–2085):
  * Slope margin and parameter domain (`\label{eq:inverse-exact-parameter-domain}`,
    lines 1828–1938): `deltaSlope`, `minSlope`, `invParamDomain`, `minDeriv`, `maxDeriv`,
    `abs_minSlope_sub_le`, `isOpen_invParamDomain`, `zero_mem_invParamDomain`,
    `convex_invParamDomain`, `minSlope_of_nonneg`, `minSlope_of_nonpos`,
    `invParamDomain_of_eq_zero`, `invParamDomain_of_ne_zero`.
  * Inverse family, difference identity, joint continuity modulus, first derivatives, and joint
    $C^\infty$ smoothness (`\label{eq:inverse-defining-identity}`, lines 1840–1841 and
    1930–2085): `invPerturb`,
    `invPerturb_sub_smul_eq`, `invPerturb_comp_self`, `abs_invPerturb_sub_le`,
    `invPerturb_mem_smoothIcc`, `derivIcc_invPerturb`, `hasDerivAt_invPerturb_param`,
    `hasFDerivWithinAt_invPerturb_joint`, `contDiffOn_invPerturb_joint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open scoped unitInterval Topology ContDiff

/-! ### 1. Slope margin $\Delta_g(t, x)$, minimum slope $\mu_g(t)$, and parameter domain $I_g$ -/

/-- The local slope $\Delta_g(t, x) := 1 - t g'(x)$ of the perturbed map $x \mapsto x - t g(x)$. -/
noncomputable def deltaSlope (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  1 - t * derivIcc g x

theorem deltaSlope_def (g : C(unitInterval, ℝ)) (t x : ℝ) :
    deltaSlope g t x = 1 - t * derivIcc g x := rfl

@[simp, grind =]
theorem deltaSlope_zero_left (g : C(unitInterval, ℝ)) (x : ℝ) :
    deltaSlope g 0 x = 1 := by simp [deltaSlope]

theorem deltaSlope_sub_deltaSlope (g : C(unitInterval, ℝ)) (t s x : ℝ) :
    deltaSlope g t x - deltaSlope g s x = -(t - s) * derivIcc g x := by
  dsimp [deltaSlope]; ring

theorem deltaSlope_affine_comb (g : C(unitInterval, ℝ)) (a b s t x : ℝ) (hab : a + b = 1) :
    deltaSlope g (a * s + b * t) x = a * deltaSlope g s x + b * deltaSlope g t x := by
  have hb : b = 1 - a := by linarith
  subst hb; dsimp [deltaSlope]; ring

/-- The minimum slope $\mu_g(t) := \inf_{x \in [0, 1]} \Delta_g(t, x)$. -/
noncomputable def minSlope (g : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  sInf (deltaSlope g t '' Set.Icc 0 1)

theorem minSlope_def (g : C(unitInterval, ℝ)) (t : ℝ) :
    minSlope g t = sInf (deltaSlope g t '' Set.Icc 0 1) := rfl

/-- The admissible parameter domain $I_g := \{t \in \mathbb{R} : \mu_g(t) > 0\}$. -/
def invParamDomain (g : C(unitInterval, ℝ)) : Set ℝ :=
  {t : ℝ | 0 < minSlope g t}

theorem invParamDomain_def (g : C(unitInterval, ℝ)) :
    invParamDomain g = {t : ℝ | 0 < minSlope g t} := rfl

@[simp, grind =]
theorem mem_invParamDomain_iff (g : C(unitInterval, ℝ)) (t : ℝ) :
    t ∈ invParamDomain g ↔ 0 < minSlope g t := Iff.rfl

/-- The minimum derivative $m_g := \inf_{x \in [0, 1]} g'(x)$. -/
noncomputable def minDeriv (g : C(unitInterval, ℝ)) : ℝ :=
  sInf (derivIcc g '' Set.Icc 0 1)

theorem minDeriv_def (g : C(unitInterval, ℝ)) :
    minDeriv g = sInf (derivIcc g '' Set.Icc 0 1) := rfl

/-- The maximum derivative $M_g := \sup_{x \in [0, 1]} g'(x)$. -/
noncomputable def maxDeriv (g : C(unitInterval, ℝ)) : ℝ :=
  sSup (derivIcc g '' Set.Icc 0 1)

theorem maxDeriv_def (g : C(unitInterval, ℝ)) :
    maxDeriv g = sSup (derivIcc g '' Set.Icc 0 1) := rfl

theorem abs_derivIcc_le_norm_smoothDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |derivIcc g x| ≤ ‖smoothDeriv g‖ := by
  rw [← extendIcc_smoothDeriv_of_mem_smoothIcc hg hx]
  exact abs_extendIcc_le_norm (smoothDeriv g) x

theorem continuousOn_deltaSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t : ℝ) :
    ContinuousOn (deltaSlope g t) (Set.Icc 0 1) :=
  continuousOn_const.sub (continuousOn_const.mul (continuousOn_derivIcc hg))

theorem contDiffOn_deltaSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t : ℝ) :
    ContDiffOn ℝ ∞ (deltaSlope g t) (Set.Icc 0 1) :=
  contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_derivIcc hg))

private theorem isCompact_image_deltaSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t : ℝ) :
    IsCompact (deltaSlope g t '' Set.Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_deltaSlope hg t)

private theorem bddBelow_image_deltaSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t : ℝ) :
    BddBelow (deltaSlope g t '' Set.Icc 0 1) :=
  (isCompact_image_deltaSlope hg t).bddBelow

private theorem nonempty_Icc_zero_one : (Set.Icc (0 : ℝ) 1).Nonempty :=
  Set.nonempty_Icc.mpr zero_le_one

theorem minSlope_le_deltaSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    minSlope g t ≤ deltaSlope g t x :=
  csInf_le (bddBelow_image_deltaSlope hg t) ⟨x, hx, rfl⟩

theorem le_minSlope_iff {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t c : ℝ) :
    c ≤ minSlope g t ↔ ∀ x ∈ Set.Icc 0 1, c ≤ deltaSlope g t x := by
  rw [minSlope, le_csInf_iff (bddBelow_image_deltaSlope hg t)
    (nonempty_Icc_zero_one.image (deltaSlope g t)), Set.forall_mem_image]

theorem exists_deltaSlope_eq_minSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) (t : ℝ) :
    ∃ x ∈ Set.Icc 0 1, deltaSlope g t x = minSlope g t :=
  (isCompact_image_deltaSlope hg t).sInf_mem (nonempty_Icc_zero_one.image (deltaSlope g t))

theorem deltaSlope_pos {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    {t : ℝ} (ht : t ∈ invParamDomain g) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < deltaSlope g t x :=
  lt_of_lt_of_le ht (minSlope_le_deltaSlope hg t hx)

theorem deltaSlope_ne_zero {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    {t : ℝ} (ht : t ∈ invParamDomain g) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    deltaSlope g t x ≠ 0 :=
  (deltaSlope_pos hg ht hx).ne'

@[simp]
theorem minSlope_zero (g : C(unitInterval, ℝ)) : minSlope g 0 = 1 := by
  have himg : deltaSlope g 0 '' Set.Icc 0 1 = {1} := by
    ext y
    simp only [Set.mem_image, deltaSlope_zero_left, exists_and_right, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨nonempty_Icc_zero_one, hy.symm⟩⟩
  rw [minSlope, himg, csInf_singleton]

theorem zero_mem_invParamDomain (g : C(unitInterval, ℝ)) : (0 : ℝ) ∈ invParamDomain g := by
  rw [mem_invParamDomain_iff, minSlope_zero]; exact zero_lt_one

theorem abs_minSlope_sub_le (g : C(unitInterval, ℝ)) (hg : g ∈ SmoothDirection) (t s : ℝ) :
    |minSlope g t - minSlope g s| ≤ |t - s| * ‖smoothDeriv g‖ := by
  rw [abs_sub_le_iff]
  have hbound : ∀ u v : ℝ, minSlope g u - minSlope g v ≤ |u - v| * ‖smoothDeriv g‖ := by
    intro u v
    have hle : minSlope g u - |u - v| * ‖smoothDeriv g‖ ≤ minSlope g v := by
      rw [le_minSlope_iff hg.1]
      intro x hx
      have hdiff : |deltaSlope g u x - deltaSlope g v x| ≤ |u - v| * ‖smoothDeriv g‖ := by
        rw [deltaSlope_sub_deltaSlope, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (abs_derivIcc_le_norm_smoothDeriv hg.1 hx) (abs_nonneg _)
      linarith [minSlope_le_deltaSlope hg.1 u hx, (abs_le.mp hdiff).2]
    linarith
  exact ⟨hbound t s, by simpa [abs_sub_comm] using hbound s t⟩

@[continuity, fun_prop]
theorem continuous_minSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) :
    Continuous (minSlope g) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (‖smoothDeriv g‖ + 1), div_pos hε (by positivity), fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have h1 := abs_minSlope_sub_le g hg s t
  have h2 : |s - t| * ‖smoothDeriv g‖ ≤ |s - t| * (‖smoothDeriv g‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith [(lt_div_iff₀ (by positivity)).mp hs]

theorem isOpen_invParamDomain {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) :
    IsOpen (invParamDomain g) :=
  isOpen_lt continuous_const (continuous_minSlope hg)

theorem convex_invParamDomain (g : C(unitInterval, ℝ)) :
    Convex ℝ (invParamDomain g) := by
  intro s hs t ht a b ha hb hab
  rw [mem_invParamDomain_iff] at hs ht ⊢
  have hbdd_s : BddBelow (deltaSlope g s '' Set.Icc 0 1) := by
    by_contra hnb; rw [minSlope, Real.sInf_of_not_bddBelow hnb] at hs; exact lt_irrefl 0 hs
  have hbdd_t : BddBelow (deltaSlope g t '' Set.Icc 0 1) := by
    by_contra hnb; rw [minSlope, Real.sInf_of_not_bddBelow hnb] at ht; exact lt_irrefl 0 ht
  have hpos : 0 < a * minSlope g s + b * minSlope g t := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hs) (mul_nonneg hb ht.le)
  refine lt_of_lt_of_le hpos (le_csInf (nonempty_Icc_zero_one.image _) ?_)
  rintro _ ⟨x, hx, rfl⟩
  simp only [smul_eq_mul]
  rw [deltaSlope_affine_comb g a b s t x hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (csInf_le hbdd_s ⟨x, hx, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (csInf_le hbdd_t ⟨x, hx, rfl⟩) hb)

theorem one_sub_abs_mul_norm_le_minSlope {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    (t : ℝ) :
    1 - |t| * ‖smoothDeriv g‖ ≤ minSlope g t := by
  rw [le_minSlope_iff hg.1]
  intro x hx
  have h : t * derivIcc g x ≤ |t| * ‖smoothDeriv g‖ :=
    calc t * derivIcc g x ≤ |t * derivIcc g x| := le_abs_self _
      _ = |t| * |derivIcc g x| := abs_mul t _
      _ ≤ |t| * ‖smoothDeriv g‖ :=
        mul_le_mul_of_nonneg_left (abs_derivIcc_le_norm_smoothDeriv hg.1 hx) (abs_nonneg t)
  dsimp [deltaSlope]; linarith

theorem mem_invParamDomain_of_abs_mul_norm_lt_one {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {t : ℝ} (ht : |t| * ‖smoothDeriv g‖ < 1) :
    t ∈ invParamDomain g := by
  rw [mem_invParamDomain_iff]; linarith [one_sub_abs_mul_norm_le_minSlope hg t]

theorem Icc_subset_invParamDomain_of_mul_norm_lt_one {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {ρ : ℝ} (hρ : ρ * ‖smoothDeriv g‖ < 1) :
    Set.Icc (-ρ) ρ ⊆ invParamDomain g := by
  intro t ht
  apply mem_invParamDomain_of_abs_mul_norm_lt_one hg
  by_cases hρ0 : 0 ≤ ρ
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg _)) hρ
  · exfalso; linarith [ht.1, ht.2]

theorem sInf_minSlope_pos_of_isCompact {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_sub : K ⊆ invParamDomain g) :
    0 < sInf (minSlope g '' K) := by
  obtain ⟨s, hsK, hseq⟩ :=
    (hK_comp.image (continuous_minSlope hg)).sInf_mem (hK_ne.image (minSlope g))
  rw [← hseq]; exact hK_sub hsK

theorem minSlope_le_deltaSlope_on_compact {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) {s : ℝ} (hs : s ∈ K) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    sInf (minSlope g '' K) ≤ deltaSlope g s x :=
  le_trans (csInf_le (hK_comp.image (continuous_minSlope hg)).bddBelow ⟨s, hs, rfl⟩)
    (minSlope_le_deltaSlope hg.1 s hx)

theorem exists_pos_le_deltaSlope_on_Icc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ invParamDomain g) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 1, δ ≤ deltaSlope g s x :=
  ⟨sInf (minSlope g '' Set.Icc a b),
    sInf_minSlope_pos_of_isCompact hg isCompact_Icc (Set.nonempty_Icc.mpr hab) hsub,
    fun _ hs _ hx ↦ minSlope_le_deltaSlope_on_compact hg isCompact_Icc hs hx⟩

/-! ### 2. Exact parameter domain characterization in terms of $m_g$ and $M_g$ -/

private theorem isCompact_image_derivIcc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) :
    IsCompact (derivIcc g '' Set.Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_derivIcc hg)

theorem minDeriv_le_derivIcc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    minDeriv g ≤ derivIcc g x :=
  csInf_le (isCompact_image_derivIcc hg).bddBelow ⟨x, hx, rfl⟩

theorem derivIcc_le_maxDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc g x ≤ maxDeriv g :=
  le_csSup (isCompact_image_derivIcc hg).bddAbove ⟨x, hx, rfl⟩

theorem exists_derivIcc_eq_minDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) :
    ∃ x ∈ Set.Icc 0 1, derivIcc g x = minDeriv g :=
  (isCompact_image_derivIcc hg).sInf_mem (nonempty_Icc_zero_one.image (derivIcc g))

theorem exists_derivIcc_eq_maxDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) :
    ∃ x ∈ Set.Icc 0 1, derivIcc g x = maxDeriv g :=
  (isCompact_image_derivIcc hg).sSup_mem (nonempty_Icc_zero_one.image (derivIcc g))

theorem minSlope_of_nonneg {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : 0 ≤ t) :
    minSlope g t = 1 - t * maxDeriv g := by
  apply le_antisymm
  · obtain ⟨x, hx, hxeq⟩ := exists_derivIcc_eq_maxDeriv hg.1
    rw [← hxeq]; exact minSlope_le_deltaSlope hg.1 t hx
  · rw [le_minSlope_iff hg.1]
    intro x hx; dsimp [deltaSlope]
    linarith [mul_le_mul_of_nonneg_left (derivIcc_le_maxDeriv hg.1 hx) ht]

theorem minSlope_of_nonpos {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ≤ 0) :
    minSlope g t = 1 - t * minDeriv g := by
  apply le_antisymm
  · obtain ⟨x, hx, hxeq⟩ := exists_derivIcc_eq_minDeriv hg.1
    rw [← hxeq]; exact minSlope_le_deltaSlope hg.1 t hx
  · rw [le_minSlope_iff hg.1]
    intro x hx; dsimp [deltaSlope]
    linarith [mul_le_mul_of_nonpos_left (minDeriv_le_derivIcc hg.1 hx) ht]

theorem minDeriv_lt_zero_and_maxDeriv_pos {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    (hne : g ≠ 0) :
    minDeriv g < 0 ∧ 0 < maxDeriv g := by
  have hex : ∃ x : unitInterval, g x ≠ 0 := by
    by_contra! hall; apply hne; ext x; exact hall x
  obtain ⟨x, hx_ne⟩ := hex
  have hx0 : (0 : ℝ) < x := by
    rcases eq_or_lt_of_le x.2.1 with h0 | hpos
    · exfalso; apply hx_ne
      have hxeq : x = 0 := Subtype.ext h0.symm
      rw [hxeq, hg.2.1]
    · exact hpos
  have hx1 : (x : ℝ) < 1 := by
    rcases eq_or_lt_of_le x.2.2 with h1 | hlt
    · exfalso; apply hx_ne
      have hxeq : x = 1 := Subtype.ext h1
      rw [hxeq, hg.2.2]
    · exact hlt
  have hdiff_on : DifferentiableOn ℝ (extendIcc g) (Set.Icc 0 1) :=
    hg.1.differentiableOn (by simp)
  have hderiv_eq : ∀ c ∈ Set.Ioo (0 : ℝ) 1, deriv (extendIcc g) c = derivIcc g c :=
    fun c hc ↦ by rw [derivIcc_def, derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope (extendIcc g) hx0
    (continuousOn_extendIcc g _)
    (hdiff_on.mono (Set.Ioo_subset_Ioo_right hx1.le |>.trans Set.Ioo_subset_Icc_self))
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope (extendIcc g) hx1
    (continuousOn_extendIcc g _)
    (hdiff_on.mono (Set.Ioo_subset_Ioo_left hx0.le |>.trans Set.Ioo_subset_Icc_self))
  have hc₁_Ioo : c₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc₁.1, hc₁.2.trans hx1⟩
  have hc₂_Ioo : c₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0.trans hc₂.1, hc₂.2⟩
  have hc₁_Icc : c₁ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc₁_Ioo
  have hc₂_Icc : c₂ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc₂_Ioo
  rw [hderiv_eq c₁ hc₁_Ioo, extendIcc_coe, extendIcc_of_le_zero g le_rfl, hg.2.1, sub_zero,
    sub_zero] at hslope₁
  rw [hderiv_eq c₂ hc₂_Ioo, extendIcc_of_one_le g le_rfl, extendIcc_coe, hg.2.2,
    zero_sub] at hslope₂
  have hsub1_pos : (0 : ℝ) < 1 - x := sub_pos.mpr hx1
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · exact ⟨lt_of_le_of_lt (minDeriv_le_derivIcc hg.1 hc₁_Icc)
      (hslope₁ ▸ div_neg_of_neg_of_pos hneg hx0),
      lt_of_lt_of_le (hslope₂ ▸ div_pos (neg_pos.mpr hneg) hsub1_pos)
        (derivIcc_le_maxDeriv hg.1 hc₂_Icc)⟩
  · exact ⟨lt_of_le_of_lt (minDeriv_le_derivIcc hg.1 hc₂_Icc)
      (hslope₂ ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hsub1_pos),
      lt_of_lt_of_le (hslope₁ ▸ div_pos hpos hx0) (derivIcc_le_maxDeriv hg.1 hc₁_Icc)⟩

private theorem derivIcc_zero (x : ℝ) : derivIcc 0 x = 0 := by
  have hzero : extendIcc (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := rfl
  simp [derivIcc_def, hzero]

theorem invParamDomain_of_eq_zero {g : C(unitInterval, ℝ)} (h : g = 0) :
    invParamDomain g = Set.univ := by
  subst h; ext t
  simp only [mem_invParamDomain_iff, Set.mem_univ, iff_true]
  have himg : deltaSlope 0 t '' Set.Icc 0 1 = {1} := by
    ext y
    simp only [Set.mem_image, deltaSlope, derivIcc_zero, mul_zero, sub_zero, exists_and_right,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨nonempty_Icc_zero_one, hy.symm⟩⟩
  rw [minSlope, himg, csInf_singleton]; exact zero_lt_one

theorem invParamDomain_of_ne_zero {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    (hne : g ≠ 0) :
    invParamDomain g = Set.Ioo (1 / minDeriv g) (1 / maxDeriv g) := by
  obtain ⟨hm_neg, hM_pos⟩ := minDeriv_lt_zero_and_maxDeriv_pos hg hne
  ext t
  rw [mem_invParamDomain_iff, Set.mem_Ioo]
  rcases le_total 0 t with ht_nonneg | ht_nonpos
  · rw [minSlope_of_nonneg hg ht_nonneg]
    have hleft : 1 / minDeriv g < t :=
      lt_of_lt_of_le (div_neg_of_pos_of_neg zero_lt_one hm_neg) ht_nonneg
    simp only [hleft, true_and, sub_pos]
    exact (lt_div_iff₀ hM_pos).symm
  · rw [minSlope_of_nonpos hg ht_nonpos]
    have hright : t < 1 / maxDeriv g :=
      lt_of_le_of_lt ht_nonpos (div_pos zero_lt_one hM_pos)
    simp only [hright, and_true, sub_pos]
    have hm_ne : minDeriv g ≠ 0 := hm_neg.ne
    have hneg_pos : 0 < -minDeriv g := neg_pos.mpr hm_neg
    have h1 : (1 / minDeriv g) * (-minDeriv g) = -1 := by field_simp [hm_ne]
    constructor
    · intro h
      have hmul : (1 / minDeriv g) * (-minDeriv g) < t * (-minDeriv g) := by linarith
      exact lt_of_mul_lt_mul_right hmul hneg_pos.le
    · intro h
      have hmul := mul_lt_mul_of_pos_right h hneg_pos
      linarith

/-! ### 3. Inverse family $F_g(t, \cdot) = (E - t g)^{-1}$ and joint continuity modulus -/

private theorem hasDerivWithinAt_extendIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivWithinAt (extendIcc f) (derivIcc f x) (Set.Icc 0 1) x :=
  (hf.differentiableOn (by simp) x hx).hasDerivWithinAt

theorem extendIcc_sub_eq_mul_integral_derivIcc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    extendIcc g a - extendIcc g b =
      (a - b) * ∫ r in (0 : ℝ)..1, derivIcc g (b + r * (a - b)) := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, b + r * (a - b) ∈ Set.Icc 0 1 := by
    intro r hr
    have heq : b + r * (a - b) = (1 - r) * b + r * a := by ring
    rw [heq]; exact convex_Icc 0 1 hb ha (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have hmaps : Set.MapsTo (fun r : ℝ ↦ b + r * (a - b)) (Set.Icc 0 1) (Set.Icc 0 1) := hseg
  have hcont_phi : ContinuousOn (fun r : ℝ ↦ extendIcc g (b + r * (a - b))) (Set.Icc 0 1) :=
    (continuous_extendIcc g).comp_continuousOn (by fun_prop)
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ extendIcc g (b + r * (a - b)))
        (derivIcc g (b + r * (a - b)) * (a - b)) r := by
    intro r hr
    have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
    have hinner : HasDerivWithinAt (fun r : ℝ ↦ b + r * (a - b)) (a - b) (Set.Icc 0 1) r := by
      simpa using (((hasDerivAt_id r).mul_const (a - b)).const_add b).hasDerivWithinAt
    exact ((hasDerivWithinAt_extendIcc hg (hseg r hr_Icc)).comp r hinner hmaps).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
  have hint_cont : ContinuousOn (fun r : ℝ ↦ derivIcc g (b + r * (a - b))) (Set.Icc 0 1) :=
    (continuousOn_derivIcc hg).comp (by fun_prop) hmaps
  have hint : IntervalIntegrable (fun r : ℝ ↦ derivIcc g (b + r * (a - b)) * (a - b))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]; exact hint_cont.mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont_phi hderiv hint
  have h1 : b + 1 * (a - b) = a := by ring
  have h0 : b + 0 * (a - b) = b := by ring
  rw [h1, h0] at hftc
  rw [← hftc, intervalIntegral.integral_mul_const, mul_comm]

theorem minSlope_le_one_sub_mul_integral_derivIcc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc)
    (t : ℝ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    minSlope g t ≤ 1 - t * ∫ r in (0 : ℝ)..1, derivIcc g (b + r * (a - b)) := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, b + r * (a - b) ∈ Set.Icc 0 1 := by
    intro r hr
    have heq : b + r * (a - b) = (1 - r) * b + r * a := by ring
    rw [heq]; exact convex_Icc 0 1 hb ha (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have hint_deriv : IntervalIntegrable (fun r : ℝ ↦ derivIcc g (b + r * (a - b)))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_derivIcc hg).comp (by fun_prop) hseg
  have heq : 1 - t * (∫ r in (0 : ℝ)..1, derivIcc g (b + r * (a - b))) =
      ∫ r in (0 : ℝ)..1, deltaSlope g t (b + r * (a - b)) := by
    simp only [deltaSlope]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_deriv.const_mul t),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
  have hconst : minSlope g t = ∫ _ in (0 : ℝ)..1, minSlope g t := by
    rw [intervalIntegral.integral_const]; simp
  rw [heq, hconst]
  exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (intervalIntegrable_const.sub (hint_deriv.const_mul t)) fun r hr ↦
      minSlope_le_deltaSlope hg t (hseg r hr)

theorem strictMono_perturbCurve {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    StrictMono (equalityCurve - t • g) := by
  intro a b hab
  change (a : ℝ) - t * g a < (b : ℝ) - t * g b
  have hftc := extendIcc_sub_eq_mul_integral_derivIcc hg.1 b.2 a.2
  rw [extendIcc_coe, extendIcc_coe] at hftc
  have hdiff : ((b : ℝ) - t * g b) - ((a : ℝ) - t * g a) =
      ((b : ℝ) - (a : ℝ)) * (1 - t * ∫ r in (0 : ℝ)..1, derivIcc g (a + r * (b - a))) := by
    linear_combination -t * hftc
  rw [← sub_pos, hdiff]
  exact mul_pos (sub_pos.mpr hab)
    (lt_of_lt_of_le ht (minSlope_le_one_sub_mul_integral_derivIcc hg.1 t b.2 a.2))

theorem perturbCurve_mem_Icc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (x : unitInterval) :
    (equalityCurve - t • g) x ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := (strictMono_perturbCurve hg ht).monotone
  have h0 : (equalityCurve - t • g) 0 = 0 := by simp [hg.2.1]
  have h1 : (equalityCurve - t • g) 1 = 1 := by simp [hg.2.2]
  exact ⟨h0 ▸ hmono (unitInterval.nonneg x), h1 ▸ hmono (unitInterval.le_one x)⟩

/-- The order isomorphism of `[0, 1]` induced by $E - t g$ for $g \in V$ and $t \in I_g$. -/
noncomputable def perturbOrderIso {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective
    (fun x : unitInterval ↦ ⟨(equalityCurve - t • g) x, perturbCurve_mem_Icc hg ht x⟩)
    (fun a b hab ↦ strictMono_perturbCurve hg ht hab)
    (by
      intro y
      have h0 : extendIcc (equalityCurve - t • g) 0 = 0 := by
        rw [extendIcc_of_le_zero _ le_rfl]; simp [hg.2.1]
      have h1 : extendIcc (equalityCurve - t • g) 1 = 1 := by
        rw [extendIcc_of_one_le _ le_rfl]; simp [hg.2.2]
      have hivt := intermediate_value_Icc zero_le_one
        (continuousOn_extendIcc (equalityCurve - t • g) (Set.Icc 0 1))
      rw [h0, h1] at hivt
      obtain ⟨x, hx, hxy⟩ := hivt y.2
      exact ⟨⟨x, hx⟩, Subtype.ext (by simpa [extendIcc_of_mem _ hx] using hxy)⟩)

/-- The inverse perturbation family $F_g(t, \cdot) = (E - t g)^{-1}$ on $[0, 1]$ for
$g \in V$ and $t \in I_g$ (defaulting to `equalityCurve` outside $V \times I_g$). -/
noncomputable def invPerturb (g : C(unitInterval, ℝ)) (t : ℝ) : C(unitInterval, ℝ) :=
  @dite _ (g ∈ SmoothDirection ∧ t ∈ invParamDomain g) (Classical.propDecidable _)
    (fun h ↦
      ⟨fun y : unitInterval ↦ ((perturbOrderIso h.1 h.2).symm y : ℝ),
        continuous_subtype_val.comp (perturbOrderIso h.1 h.2).symm.continuous⟩)
    (fun _ ↦ equalityCurve)

theorem invPerturb_of_mem {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    invPerturb g t =
      ⟨fun y : unitInterval ↦ ((perturbOrderIso hg ht).symm y : ℝ),
        continuous_subtype_val.comp (perturbOrderIso hg ht).symm.continuous⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨hg, ht⟩)

theorem invPerturb_of_not_mem (g : C(unitInterval, ℝ)) (t : ℝ)
    (h : ¬(g ∈ SmoothDirection ∧ t ∈ invParamDomain g)) :
    invPerturb g t = equalityCurve :=
  dite_eq_right_of_eq_false (eq_false h)

theorem invPerturb_mem_Icc (g : C(unitInterval, ℝ)) (t : ℝ) (y : unitInterval) :
    (invPerturb g t y : ℝ) ∈ Set.Icc 0 1 := by
  by_cases h : g ∈ SmoothDirection ∧ t ∈ invParamDomain g
  · rw [invPerturb_of_mem h.1 h.2]; exact ((perturbOrderIso h.1 h.2).symm y).2
  · rw [invPerturb_of_not_mem g t h]; exact y.2

theorem extendIcc_invPerturb_mem_Icc (g : C(unitInterval, ℝ)) (t : ℝ) (y : ℝ) :
    extendIcc (invPerturb g t) y ∈ Set.Icc 0 1 :=
  invPerturb_mem_Icc g t (Set.projIcc 0 1 zero_le_one y)

theorem strictMono_invPerturb {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    StrictMono (invPerturb g t) := by
  intro a b hab
  rw [invPerturb_of_mem hg ht]
  exact (perturbOrderIso hg ht).symm.strictMono hab

theorem invPerturb_sub_smul_eq {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (y : unitInterval) :
    invPerturb g t y - t * extendIcc g (invPerturb g t y) = (y : ℝ) := by
  have happ : invPerturb g t y = ((perturbOrderIso hg ht).symm y : ℝ) := by
    rw [invPerturb_of_mem hg ht]; rfl
  rw [happ, extendIcc_coe]
  exact congr_arg Subtype.val ((perturbOrderIso hg ht).apply_symm_apply y)

theorem extendIcc_invPerturb_sub_smul_eq {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    extendIcc (invPerturb g t) y - t * extendIcc g (extendIcc (invPerturb g t) y) = y := by
  rw [extendIcc_of_mem _ hy]
  exact invPerturb_sub_smul_eq hg ht ⟨y, hy⟩

theorem invPerturb_comp_self {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (x : unitInterval) :
    extendIcc (invPerturb g t) ((x : ℝ) - t * g x) = (x : ℝ) := by
  have hmem : (x : ℝ) - t * g x ∈ Set.Icc 0 1 := perturbCurve_mem_Icc hg ht x
  rw [extendIcc_of_mem _ hmem, invPerturb_of_mem hg ht]
  exact congr_arg Subtype.val ((perturbOrderIso hg ht).symm_apply_apply x)

@[simp]
theorem invPerturb_zero_right (g : C(unitInterval, ℝ)) (t : ℝ) :
    invPerturb g t 0 = 0 := by
  by_cases h : g ∈ SmoothDirection ∧ t ∈ invParamDomain g
  · have hcomp := invPerturb_comp_self h.1 h.2 0
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, h.1.2.1, mul_zero, sub_zero, ← h0, extendIcc_coe] at hcomp
    exact hcomp
  · rw [invPerturb_of_not_mem g t h]; rfl

@[simp]
theorem invPerturb_one_right (g : C(unitInterval, ℝ)) (t : ℝ) :
    invPerturb g t 1 = 1 := by
  by_cases h : g ∈ SmoothDirection ∧ t ∈ invParamDomain g
  · have hcomp := invPerturb_comp_self h.1 h.2 1
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, h.1.2.2, mul_zero, sub_zero, ← h1, extendIcc_coe] at hcomp
    exact hcomp
  · rw [invPerturb_of_not_mem g t h]; rfl

@[simp]
theorem invPerturb_zero_left (g : C(unitInterval, ℝ)) :
    invPerturb g 0 = equalityCurve := by
  by_cases hg : g ∈ SmoothDirection
  · ext y; simpa using invPerturb_sub_smul_eq hg (zero_mem_invParamDomain g) y
  · exact invPerturb_of_not_mem g 0 fun h ↦ hg h.1

/-- The integral difference identity `\eqref{eq:inverse-difference-identity}` for the inverse
family $F_g$. -/
theorem invPerturb_sub_mul_one_sub_integral_eq {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t s : ℝ} (ht : t ∈ invParamDomain g) (hs : s ∈ invParamDomain g) (y z : unitInterval) :
    (invPerturb g t y - invPerturb g s z) *
        (1 - t * ∫ r in (0 : ℝ)..1,
          derivIcc g (invPerturb g s z + r * (invPerturb g t y - invPerturb g s z))) =
      ((y : ℝ) - (z : ℝ)) + (t - s) * extendIcc g (invPerturb g s z) := by
  have h1 := invPerturb_sub_smul_eq hg ht y
  have h2 := invPerturb_sub_smul_eq hg hs z
  have hftc := extendIcc_sub_eq_mul_integral_derivIcc hg.1
    (invPerturb_mem_Icc g t y) (invPerturb_mem_Icc g s z)
  calc (invPerturb g t y - invPerturb g s z) *
        (1 - t * ∫ r in (0 : ℝ)..1,
          derivIcc g (invPerturb g s z + r * (invPerturb g t y - invPerturb g s z)))
      = (invPerturb g t y - invPerturb g s z) -
          t * ((invPerturb g t y - invPerturb g s z) *
            ∫ r in (0 : ℝ)..1,
              derivIcc g (invPerturb g s z + r * (invPerturb g t y - invPerturb g s z))) := by
        ring
    _ = (invPerturb g t y - invPerturb g s z) -
          t * (extendIcc g (invPerturb g t y) - extendIcc g (invPerturb g s z)) := by
        rw [← hftc]
    _ = ((y : ℝ) - (z : ℝ)) + (t - s) * extendIcc g (invPerturb g s z) := by
        linear_combination h1 - h2

/-- The joint continuity modulus `\eqref{eq:inverse-joint-modulus}` for $F_g(t, y) - F_g(s, z)$. -/
theorem abs_invPerturb_sub_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t s : ℝ} (ht : t ∈ invParamDomain g) (hs : s ∈ invParamDomain g) (y z : unitInterval) :
    |invPerturb g t y - invPerturb g s z| ≤
      (|(y : ℝ) - (z : ℝ)| + |t - s| * ‖g‖) / minSlope g t := by
  have ha := invPerturb_mem_Icc g t y
  have hb := invPerturb_mem_Icc g s z
  have hslope := minSlope_le_one_sub_mul_integral_derivIcc hg.1 t ha hb
  have hfac_pos : 0 < 1 - t * ∫ r in (0 : ℝ)..1,
      derivIcc g (invPerturb g s z + r * (invPerturb g t y - invPerturb g s z)) :=
    lt_of_lt_of_le ht hslope
  rw [le_div_iff₀ ht]
  calc |invPerturb g t y - invPerturb g s z| * minSlope g t
      ≤ |invPerturb g t y - invPerturb g s z| *
          (1 - t * ∫ r in (0 : ℝ)..1,
            derivIcc g (invPerturb g s z + r * (invPerturb g t y - invPerturb g s z))) :=
        mul_le_mul_of_nonneg_left hslope (abs_nonneg _)
    _ = |((y : ℝ) - (z : ℝ)) + (t - s) * extendIcc g (invPerturb g s z)| := by
        rw [← abs_of_pos hfac_pos, ← abs_mul, invPerturb_sub_mul_one_sub_integral_eq hg ht hs y z]
    _ ≤ |(y : ℝ) - (z : ℝ)| + |(t - s) * extendIcc g (invPerturb g s z)| := abs_add_le _ _
    _ ≤ |(y : ℝ) - (z : ℝ)| + |t - s| * ‖g‖ := by
        rw [abs_mul]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (abs_extendIcc_le_norm g _) (abs_nonneg _)) _

theorem abs_extendIcc_invPerturb_sub_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t s : ℝ} (ht : t ∈ invParamDomain g) (hs : s ∈ invParamDomain g)
    {y z : ℝ} (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    |extendIcc (invPerturb g t) y - extendIcc (invPerturb g s) z| ≤
      (|y - z| + |t - s| * ‖g‖) / minSlope g t := by
  rw [extendIcc_of_mem _ hy, extendIcc_of_mem _ hz]
  exact abs_invPerturb_sub_le hg ht hs ⟨y, hy⟩ ⟨z, hz⟩

theorem continuousAt_invPerturb_param {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (y : ℝ) :
    ContinuousAt (fun s ↦ extendIcc (invPerturb g s) y) t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_invParamDomain hg) t ht
  have hμ : 0 < minSlope g t := ht
  refine ⟨min r (ε * minSlope g t / (‖g‖ + 1)),
    lt_min hr_pos (div_pos (mul_pos hε hμ) (by positivity)), fun s hs ↦ ?_⟩
  have hs_mem : s ∈ invParamDomain g := hr_sub (lt_of_lt_of_le hs (min_le_left _ _))
  have hs_bound : |s - t| < ε * minSlope g t / (‖g‖ + 1) :=
    lt_of_lt_of_le hs (min_le_right _ _)
  rw [Real.dist_eq]
  have hmod := abs_invPerturb_sub_le hg ht hs_mem
    (Set.projIcc 0 1 zero_le_one y) (Set.projIcc 0 1 zero_le_one y)
  simp only [sub_self, abs_zero, zero_add] at hmod
  rw [extendIcc_def, extendIcc_def, abs_sub_comm]
  refine lt_of_le_of_lt hmod ?_
  rw [div_lt_iff₀ hμ, abs_sub_comm]
  calc |s - t| * ‖g‖ ≤ |s - t| * (‖g‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < ε * minSlope g t := (lt_div_iff₀ (by positivity)).mp hs_bound

theorem continuousOn_invPerturb_param {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    (y : ℝ) :
    ContinuousOn (fun s ↦ extendIcc (invPerturb g s) y) (invParamDomain g) :=
  fun _ ht ↦ (continuousAt_invPerturb_param hg ht y).continuousWithinAt

theorem continuousOn_invPerturb_joint {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) :
    ContinuousOn (fun p : ℝ × ℝ ↦ extendIcc (invPerturb g p.1) p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hμ : 0 < minSlope g t := ht
  refine ⟨ε * minSlope g t / (‖g‖ + 2), div_pos (mul_pos hε hμ) (by positivity), ?_⟩
  rintro ⟨s, z⟩ ⟨hs, hz⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (abs_extendIcc_invPerturb_sub_le hg ht hs hy hz) ?_
  rw [div_lt_iff₀ hμ, abs_sub_comm y z, abs_sub_comm t s]
  have ha : |z - y| ≤ max |s - t| |z - y| := le_max_right _ _
  have hb : |s - t| * ‖g‖ ≤ max |s - t| |z - y| * ‖g‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2 : max |s - t| |z - y| < ε * minSlope g t / (‖g‖ + 2) := max_lt hdist.1 hdist.2
  have hnonneg : 0 ≤ max |s - t| |z - y| := le_trans (abs_nonneg _) (le_max_left _ _)
  have h3 : max |s - t| |z - y| * (1 + ‖g‖) ≤ max |s - t| |z - y| * (‖g‖ + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hnonneg
  linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < ‖g‖ + 2)).mp h2]

/-! ### 4. First spatial and parameter derivatives and spatial smoothness of $F_g(t, \cdot)$ -/

private theorem hasDerivWithinAt_of_comp_eq {S T : Set ℝ} {a f' h' : ℝ} {G f h : ℝ → ℝ}
    (ha : a ∈ S) (hG_cont : ContinuousWithinAt G S a) (hG_maps : Set.MapsTo G S T)
    (hf : HasDerivWithinAt f f' T (G a)) (hh : HasDerivWithinAt h h' S a) (hf' : f' ≠ 0)
    (hcomp : ∀ x ∈ S, f (G x) = h x) :
    HasDerivWithinAt G (h' / f') S a := by
  have hst : Filter.Tendsto G (𝓝[S] a) (𝓝[T] (G a)) := hG_cont.tendsto_nhdsWithin hG_maps
  have hcomp_ev : f ∘ G =ᶠ[𝓝[S] a] h :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hcomp)
  let f'symm : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f'⁻¹
  have hf'symm : Function.LeftInverse f'symm (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') :=
    fun x ↦ by simp [f'symm, hf']
  have hfd := (HasFDerivWithinAt.of_comp_of_leftInverse hst hf.hasFDerivWithinAt
    hh.hasFDerivWithinAt hcomp_ev hf'symm ha).hasDerivWithinAt
  simpa [f'symm, div_eq_mul_inv] using hfd

private theorem hasDerivWithinAt_perturbCurve_extendIcc {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothIcc) (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun z : ℝ ↦ z - t * extendIcc g z) (deltaSlope g t x) (Set.Icc 0 1) x := by
  simpa [deltaSlope] using
    (hasDerivWithinAt_id x (Set.Icc 0 1)).fun_sub ((hasDerivWithinAt_extendIcc hg hx).const_mul t)

theorem hasDerivWithinAt_extendIcc_invPerturb {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivWithinAt (extendIcc (invPerturb g t))
      (1 / deltaSlope g t (extendIcc (invPerturb g t) y)) (Set.Icc 0 1) y := by
  have hFy : extendIcc (invPerturb g t) y ∈ Set.Icc 0 1 := extendIcc_invPerturb_mem_Icc g t y
  exact hasDerivWithinAt_of_comp_eq hy
    (continuous_extendIcc (invPerturb g t)).continuousWithinAt
    (fun z _ ↦ extendIcc_invPerturb_mem_Icc g t z)
    (hasDerivWithinAt_perturbCurve_extendIcc hg.1 t hFy)
    (hasDerivWithinAt_id y (Set.Icc 0 1))
    (deltaSlope_ne_zero hg.1 ht hFy)
    (fun _ hz ↦ extendIcc_invPerturb_sub_smul_eq hg ht hz)

/-- The spatial derivative formula `\eqref{eq:inverse-first-derivatives}`:
$\partial_y F_g(t, y) = \frac{1}{\Delta_g(t, F_g(t, y))}$. -/
theorem derivIcc_invPerturb {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    derivIcc (invPerturb g t) y = 1 / deltaSlope g t (extendIcc (invPerturb g t) y) :=
  (hasDerivWithinAt_extendIcc_invPerturb hg ht hy).derivWithin (uniqueDiffOn_Icc_zero_one y hy)

theorem invPerturb_mem_smoothIcc {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    invPerturb g t ∈ SmoothIcc := by
  rw [mem_smoothIcc_iff, contDiffOn_infty]
  have hphi : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (deltaSlope g t x)⁻¹) (Set.Icc 0 1) :=
    (contDiffOn_deltaSlope hg.1 t).inv fun _ hx ↦ deltaSlope_ne_zero hg.1 ht hx
  have hdiff : DifferentiableOn ℝ (extendIcc (invPerturb g t)) (Set.Icc 0 1) :=
    fun _ hy ↦ (hasDerivWithinAt_extendIcc_invPerturb hg ht hy).differentiableWithinAt
  have hmaps : Set.MapsTo (extendIcc (invPerturb g t)) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun y _ ↦ extendIcc_invPerturb_mem_Icc g t y
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_extendIcc (invPerturb g t) (Set.Icc 0 1))
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one]
    refine ⟨hdiff, by simp, ?_⟩
    refine ((hphi.of_le (WithTop.coe_le_coe.mpr le_top)).comp ih hmaps).congr fun y hy ↦ ?_
    rw [← derivIcc_def, derivIcc_invPerturb hg ht hy, one_div]; rfl

theorem invPerturb_sub_equalityCurve_mem_smoothDirection {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g) :
    invPerturb g t - equalityCurve ∈ SmoothDirection :=
  ⟨sub_mem_smoothIcc (invPerturb_mem_smoothIcc hg ht) equalityCurve_mem_smoothIcc,
    by simp, by simp⟩

private theorem hasDerivAt_add_sub_mul_of_continuousAt {φ : ℝ → ℝ} {t y : ℝ}
    (hφ : ContinuousAt φ t) :
    HasDerivAt (fun s : ℝ ↦ y + (s - t) * φ s) (φ t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcongr : slope (fun s : ℝ ↦ y + (s - t) * φ s) t =ᶠ[𝓝[≠] t] φ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
    simp [slope_def_field, hne]
  exact (hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

theorem hasDerivAt_extendIcc_invPerturb_param {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ extendIcc (invPerturb g s) y)
      (extendIcc g (extendIcc (invPerturb g t) y) /
        deltaSlope g t (extendIcc (invPerturb g t) y)) t := by
  have hFt : extendIcc (invPerturb g t) y ∈ Set.Icc 0 1 := extendIcc_invPerturb_mem_Icc g t y
  have hφ : ContinuousAt (fun s : ℝ ↦ extendIcc g (extendIcc (invPerturb g s) y)) t :=
    (continuous_extendIcc g).continuousAt.comp (continuousAt_invPerturb_param hg ht y)
  have hwithin := hasDerivWithinAt_of_comp_eq ht
    (continuousAt_invPerturb_param hg ht y).continuousWithinAt
    (fun s _ ↦ extendIcc_invPerturb_mem_Icc g s y)
    (hasDerivWithinAt_perturbCurve_extendIcc hg.1 t hFt)
    ((hasDerivAt_add_sub_mul_of_continuousAt (y := y) hφ).hasDerivWithinAt)
    (deltaSlope_ne_zero hg.1 ht hFt)
    (fun s hs ↦ by linarith [extendIcc_invPerturb_sub_smul_eq hg hs hy])
  exact hwithin.hasDerivAt ((isOpen_invParamDomain hg).mem_nhds ht)

/-- The parameter derivative formula `\eqref{eq:inverse-first-derivatives}`:
$\partial_t F_g(t, y) = \frac{g(F_g(t, y))}{\Delta_g(t, F_g(t, y))}$. -/
theorem hasDerivAt_invPerturb_param {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (y : unitInterval) :
    HasDerivAt (fun s : ℝ ↦ (invPerturb g s y : ℝ))
      (g ⟨invPerturb g t y, invPerturb_mem_Icc g t y⟩ /
        deltaSlope g t (invPerturb g t y)) t := by
  simpa [extendIcc_coe, extendIcc_of_mem g (invPerturb_mem_Icc g t y)] using
    hasDerivAt_extendIcc_invPerturb_param hg ht y.2

/-! ### 5. Joint Fréchet derivative and joint $C^\infty$ smoothness on $I_g \times [0, 1]$ -/

private theorem hasFDerivWithinAt_add_sub_mul_fst {S : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hφ : ContinuousWithinAt φ S p) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.2 + (q.1 - p.1) * φ q)
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (φ p) • ContinuousLinearMap.fst ℝ ℝ ℝ) S p := by
  have hzero : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (q.1 - p.1) * (φ q - φ p))
      (0 : ℝ × ℝ →L[ℝ] ℝ) S p := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.continuousWithinAt_iff] at hφ
    obtain ⟨δ, hδ_pos, hδ⟩ := hφ c hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun q hqp hqS ↦ ?_⟩
    have hdiff : |φ q - φ p| ≤ c :=
      le_of_lt (by simpa [Real.dist_eq] using hδ hqS hqp)
    have hfst : |q.1 - p.1| ≤ ‖q - p‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    calc ‖(q.1 - p.1) * (φ q - φ p) - (p.1 - p.1) * (φ p - φ p) -
            (0 : ℝ × ℝ →L[ℝ] ℝ) (q - p)‖
        = |q.1 - p.1| * |φ q - φ p| := by simp [Real.norm_eq_abs]
      _ ≤ ‖q - p‖ * c := mul_le_mul hfst hdiff (abs_nonneg _) (norm_nonneg _)
      _ = c * ‖q - p‖ := mul_comm _ _
  have hlin : HasFDerivWithinAt
      (fun q : ℝ × ℝ ↦ q.2 + (q.1 - p.1) * φ p)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (φ p) • ContinuousLinearMap.fst ℝ ℝ ℝ) S p := by
    have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) S p :=
      hasFDerivWithinAt_snd
    have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (q.1 - p.1) * φ p)
        ((φ p) • ContinuousLinearMap.fst ℝ ℝ ℝ) S p := by
      have hfst : HasFDerivWithinAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) S p :=
        hasFDerivWithinAt_fst
      exact ((hfst.sub_const p.1).const_smul (φ p)).congr
        (fun q _ ↦ by simp [smul_eq_mul, mul_comm]) (by simp)
    exact h1.add h2
  refine (hlin.add hzero).congr (fun q _ ↦ by dsimp; ring) (by dsimp; ring) |>.congr_fderiv ?_
  simp

/-- Joint Fréchet differentiability of $(t, y) \mapsto F_g(t, y)$ on $I_g \times [0, 1]$ up to the
spatial endpoints, with derivative
$(dt, dy) \mapsto \frac{g(F_g(t, y))\,dt + dy}{\Delta_g(t, F_g(t, y))}$
(`\label{eq:inverse-first-derivatives}`, lines 1977–2007). -/
theorem hasFDerivWithinAt_invPerturb_joint {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {p : ℝ × ℝ} (hp : p ∈ invParamDomain g ×ˢ Set.Icc 0 1) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ extendIcc (invPerturb g q.1) q.2)
      ((deltaSlope g p.1 (extendIcc (invPerturb g p.1) p.2))⁻¹ •
        (ContinuousLinearMap.snd ℝ ℝ ℝ +
          (extendIcc g (extendIcc (invPerturb g p.1) p.2)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ))
      (invParamDomain g ×ˢ Set.Icc 0 1) p := by
  let S : Set (ℝ × ℝ) := invParamDomain g ×ˢ Set.Icc 0 1
  let F : ℝ × ℝ → ℝ := fun q ↦ extendIcc (invPerturb g q.1) q.2
  have hFp : F p ∈ Set.Icc (0 : ℝ) 1 := extendIcc_invPerturb_mem_Icc g p.1 p.2
  have hF_cont : ContinuousWithinAt F S p := (continuousOn_invPerturb_joint hg) p hp
  have hst : Filter.Tendsto F (𝓝[S] p) (𝓝[Set.Icc 0 1] (F p)) :=
    hF_cont.tendsto_nhdsWithin fun q _ ↦ extendIcc_invPerturb_mem_Icc g q.1 q.2
  have hf : HasFDerivWithinAt (fun x : ℝ ↦ x - p.1 * extendIcc g x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deltaSlope g p.1 (F p)))
      (Set.Icc 0 1) (F p) :=
    (hasDerivWithinAt_perturbCurve_extendIcc hg.1 p.1 hFp).hasFDerivWithinAt
  have hφ_cont : ContinuousWithinAt (fun q : ℝ × ℝ ↦ extendIcc g (F q)) S p :=
    (continuous_extendIcc g).continuousAt.comp_continuousWithinAt hF_cont
  have hh := hasFDerivWithinAt_add_sub_mul_fst hφ_cont
  have hcomp : ((fun x : ℝ ↦ x - p.1 * extendIcc g x) ∘ F) =ᶠ[𝓝[S] p]
      (fun q : ℝ × ℝ ↦ q.2 + (q.1 - p.1) * extendIcc g (F q)) :=
    eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun q hq ↦ by
      dsimp [F]; linarith [extendIcc_invPerturb_sub_smul_eq hg hq.1 hq.2]
  have hd_ne : deltaSlope g p.1 (F p) ≠ 0 := deltaSlope_ne_zero hg.1 hp.1 hFp
  let f'symm : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (deltaSlope g p.1 (F p))⁻¹
  have hf'symm : Function.LeftInverse f'symm
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deltaSlope g p.1 (F p))) :=
    fun x ↦ by simp [f'symm, hd_ne]
  have hres := HasFDerivWithinAt.of_comp_of_leftInverse hst hf hh hcomp hf'symm hp
  refine hres.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp [f'symm, F]; ring

private theorem contDiffOn_deltaSlope_joint {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothIcc) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ deltaSlope g q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 1) := by
  have hderiv_snd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ derivIcc g q.2)
      (Set.univ ×ˢ Set.Icc 0 1) :=
    (contDiffOn_derivIcc hg).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  exact contDiffOn_const.sub (contDiff_fst.contDiffOn.mul hderiv_snd)

/-- **Joint smoothness of $F_g(t, y)$** (Lemma 2,
lines 1840–1841 and 1977–2085): $(t, y) \mapsto F_g(t, y)$ is jointly $C^\infty$ on
$I_g \times [0, 1]$ up to the spatial endpoints $y = 0, 1$. -/
theorem contDiffOn_invPerturb_joint {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ extendIcc (invPerturb g p.1) p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) := by
  let S : Set (ℝ × ℝ) := invParamDomain g ×ˢ Set.Icc 0 1
  let F : ℝ × ℝ → ℝ := fun p ↦ extendIcc (invPerturb g p.1) p.2
  have hS_ud : UniqueDiffOn ℝ S :=
    (isOpen_invParamDomain hg).uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
  have hdiff : DifferentiableOn ℝ F S :=
    fun p hp ↦ (hasFDerivWithinAt_invPerturb_joint hg hp).differentiableWithinAt
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, F p)) S (invParamDomain g ×ˢ Set.Icc 0 1) :=
    fun p hp ↦ ⟨hp.1, extendIcc_invPerturb_mem_Icc g p.1 p.2⟩
  have h_delta : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ deltaSlope g q.1 q.2) S :=
    (contDiffOn_deltaSlope_joint hg.1).mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)
  have h_inv_delta : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (deltaSlope g q.1 q.2)⁻¹) S :=
    h_delta.inv fun q hq ↦ deltaSlope_ne_zero hg.1 hq.1 hq.2
  have h_g_snd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ extendIcc g q.2) S :=
    hg.1.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_invPerturb_joint hg)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_apply hS_ud]
    refine ⟨hdiff, by simp, fun v ↦ ?_⟩
    have hgraph : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ (p.1, F p)) S :=
      contDiff_fst.contDiffOn.prodMk ih
    have hinv_comp : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ (deltaSlope g p.1 (F p))⁻¹) S :=
      (h_inv_delta.of_le (WithTop.coe_le_coe.mpr le_top)).comp hgraph hmaps
    have hg_comp : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ extendIcc g (F p)) S :=
      (h_g_snd.of_le (WithTop.coe_le_coe.mpr le_top)).comp hgraph hmaps
    have hrhs : ContDiffOn ℝ n
        (fun p : ℝ × ℝ ↦ (deltaSlope g p.1 (F p))⁻¹ * (v.2 + extendIcc g (F p) * v.1)) S :=
      hinv_comp.mul (contDiffOn_const.add (hg_comp.mul contDiffOn_const))
    refine hrhs.congr fun p hp ↦ ?_
    have hfd := (hasFDerivWithinAt_invPerturb_joint hg hp).fderivWithin (hS_ud p hp)
    rw [hfd]; simp [F]; ring

end Papers.arxiv_2610_40312
