module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.SobolevAlgebra
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Mild Solutions of the Periodic Navier–Stokes Equations and Parabolic Regularity

Formalizes mild solutions on arbitrary intervals $[t_0, T]$ (`\label{defn:solution}`,
`\eqref{eqn:LerayNSE int'd}`), uniqueness via Duhamel contraction, autonomous time translation
and gluing, automatic $L^2_t \dot{H}^{\sigma+1}$ regularity, and
$C^1([t_0, T]; \dot{H}^{\sigma-2}) \cap C^2([t_0, T]; \dot{H}^{\sigma-4})$ time regularity
(including shell-projected derivatives for `\eqref{eqn:rj'}` and `\eqref{eqn:rj''}`) from
Niko Nikov and Leonardo Tolomeo, *"Gaussian measures under the Navier–Stokes and heat flows are
mutually singular"*, `arXiv:2610.23591`.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{defn:solution}`, lines 270–282) and
  Section 4 (`\label{sec:local}`, lines 834, 881, 920–935).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Bilinear Nonlinearity `nseBOn`, Laplacian `torusLaplacianTo`, and Helpers -/

private def fourierCoeffCLM (d : ℕ) (s : ℝ) (n : Fin d → ℤ) : Hdot d s →L[ℝ] CVec d :=
  { toFun := fun u ↦ Hdot.fourierCoeff u n, map_add' := fun u v ↦ Hdot.fourierCoeff_add u v n,
    map_smul' := fun r u ↦ Hdot.fourierCoeff_smul r u n, cont := Hdot.continuous_fourierCoeff n }
@[simp] private theorem fourierCoeffCLM_apply (d : ℕ) (s : ℝ) (n : Fin d → ℤ) (u : Hdot d s) :
    fourierCoeffCLM d s n u = Hdot.fourierCoeff u n := by rfl
private theorem embed_embed {d : ℕ} {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : Hdot d s₃) : Hdot.embed h₁ (Hdot.embed h₂ u) = Hdot.embed (h₁.trans h₂) u :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp
private theorem norm_heatSemigroupTo_sub_one_le {d : ℕ} (σ : ℝ) {t : ℝ} (ht : 0 < t)
    (u : Hdot d (σ - 1)) : ‖heatSemigroupTo (σ - 1) σ ht u‖ ≤ (Real.sqrt (2 * t))⁻¹ * ‖u‖ := by
  rw [← embed_heatSemigroupTo (by linarith : σ ≤ σ - 1 + 1) ht u]
  exact (Hdot.norm_embed_le _ _).trans (norm_heatSemigroupTo_add_one_le (σ - 1) ht u)
private theorem heatSemigroup_heatSemigroupTo {d : ℕ} (s₁ s₂ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 < t₂) (u : Hdot d s₁) : heatSemigroup t₁ (heatSemigroupTo s₁ s₂ ht₂ u) =
      heatSemigroupTo s₁ s₂ (by linarith : 0 < t₁ + t₂) u := Hdot.ext_fourierCoeff fun n ↦ by
  rw [fourierCoeff_heatSemigroup_of_nonneg ht₁, fourierCoeff_heatSemigroupTo,
    fourierCoeff_heatSemigroupTo, smul_smul, ← Real.exp_add]; congr 2; ring
private theorem embed_heatSemigroupTo_eq_heatSemigroup {d : ℕ} {s₁ s₂ : ℝ} (h : s₂ ≤ s₁)
    {t : ℝ} (ht : 0 < t) (u : Hdot d s₁) :
    heatSemigroupTo s₁ s₂ ht u = heatSemigroup t (Hdot.embed h u) :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp [ht.le]

/-- Continuous bilinear form packaging `nseB` as $\dot{H}^s \times \dot{H}^{s+1} \to \dot{H}^s$
for $s > d / 2$. -/
def nseBCLM {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Hdot d s →L[ℝ] Hdot d (s + 1) →L[ℝ] Hdot d s :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (nseB hs) (nseB_add_left hs) (nseB_smul_left hs)
    (nseB_add_right hs) (nseB_smul_right hs)) (Classical.choose (norm_nseB_le hs))
    (Classical.choose_spec (norm_nseB_le hs)).2
@[simp] theorem nseBCLM_apply {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : Hdot d s)
    (v : Hdot d (s + 1)) : nseBCLM hs u v = nseB hs u v := by rfl

/-- Diagonal Navier–Stokes nonlinearity $B(u) := B(u, u) \in \dot{H}^{\sigma - 1}$ for
$u \in \dot{H}^\sigma$, $\sigma > d / 2 + 1$. -/
def nseBOn {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : Hdot d σ) : Hdot d (σ - 1) :=
  nseB (by linarith : (d : ℝ) / 2 < σ - 1) (Hdot.embed (by linarith : σ - 1 ≤ σ) u)
    (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) u)
theorem nseBOn_def {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : Hdot d σ) :
    nseBOn hσ u = nseB (by linarith : (d : ℝ) / 2 < σ - 1)
      (Hdot.embed (by linarith : σ - 1 ≤ σ) u)
      (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) u) := by rfl
@[simp] theorem fourierCoeff_nseBOn {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : Hdot d σ)
    (n : Fin d → ℤ) : Hdot.fourierCoeff (nseBOn hσ u) n = if n = 0 then 0 else -modeProjVec n
      (∑' n₁ : Fin d → ℤ, (I * cvecDot (Hdot.fourierCoeff u n₁) (freqCVec n - freqCVec n₁)) •
        Hdot.fourierCoeff u (n - n₁)) := by simp [nseBOn_def]
@[simp] theorem isDivFree_nseBOn {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : Hdot d σ) :
    IsDivFree (nseBOn hσ u) := isDivFree_nseB _ _ _
@[simp] theorem nseBOn_zero {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) :
    nseBOn hσ (0 : Hdot d σ) = 0 := by simp [nseBOn_def]
theorem embed_nseBOn {d : ℕ} {s σ : ℝ} (h : s ≤ σ - 1) (hs : (d : ℝ) / 2 < s)
    (hσ : (d : ℝ) / 2 + 1 < σ) (u : Hdot d σ) : Hdot.embed h (nseBOn hσ u) =
      nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed (by linarith : s + 1 ≤ σ) u) := by
  rw [nseBOn_def, embed_nseB h hs]; congr 1 <;> exact embed_embed _ _ u
theorem nseBOn_sub {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u v : Hdot d σ) :
    nseBOn hσ u - nseBOn hσ v = nseB (by linarith : (d : ℝ) / 2 < σ - 1)
      (Hdot.embed (by linarith : σ - 1 ≤ σ) (u - v))
      (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) u) + nseB (by linarith : (d : ℝ) / 2 < σ - 1)
      (Hdot.embed (by linarith : σ - 1 ≤ σ) v)
      (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) (u - v)) := by
  simp only [nseBOn_def, map_sub, nseB_sub_left, nseB_sub_right]; abel
theorem norm_nseBOn_le {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) :
    ∃ C > 0, ∀ u : Hdot d σ, ‖nseBOn hσ u‖ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := norm_nseB_le (d := d) (by linarith : (d : ℝ) / 2 < σ - 1)
  refine ⟨C, hC, fun u ↦ (hbd _ _).trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Hdot.norm_embed_le _ u) hC.le)
    (Hdot.norm_embed_le _ u) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem norm_nseBOn_sub_le {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) :
    ∃ C > 0, ∀ u v : Hdot d σ, ‖nseBOn hσ u - nseBOn hσ v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_nseB_le (d := d) (by linarith : (d : ℝ) / 2 < σ - 1)
  refine ⟨C, hC, fun u v ↦ ?_⟩; rw [nseBOn_sub]; refine (norm_add_le _ _).trans ?_
  have h1 : ‖nseB (by linarith : (d : ℝ) / 2 < σ - 1)
      (Hdot.embed (by linarith : σ - 1 ≤ σ) (u - v))
      (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) u)‖ ≤ C * ‖u - v‖ * ‖u‖ :=
    (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (Hdot.norm_embed_le _ _) hC.le)
      (Hdot.norm_embed_le _ _) (norm_nonneg _) (by positivity))
  have h2 : ‖nseB (by linarith : (d : ℝ) / 2 < σ - 1)
      (Hdot.embed (by linarith : σ - 1 ≤ σ) v)
      (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) (u - v))‖ ≤ C * ‖v‖ * ‖u - v‖ :=
    (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (Hdot.norm_embed_le _ _) hC.le)
      (Hdot.norm_embed_le _ _) (norm_nonneg _) (by positivity))
  linarith
theorem continuous_nseBOn {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) :
    Continuous (nseBOn (d := d) hσ) :=
  ((nseBCLM (d := d) (by linarith : (d : ℝ) / 2 < σ - 1)).comp
    (Hdot.embed (by linarith : σ - 1 ≤ σ))).continuous.clm_apply
    (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ)).continuous

/-- Cross-Sobolev Laplacian $\Delta : \dot{H}^{s_1}(\mathbb{T}^d) \to
\dot{H}^{s_2}(\mathbb{T}^d)$ for $s_2 + 2 \le s_1$. -/
def torusLaplacianTo {d : ℕ} (s₁ s₂ : ℝ) (h : s₂ + 2 ≤ s₁) : Hdot d s₁ →L[ℝ] Hdot d s₂ :=
  torusLaplacian.comp (Hdot.embed h)
theorem torusLaplacianTo_def {d : ℕ} (s₁ s₂ : ℝ) (h : s₂ + 2 ≤ s₁) (u : Hdot d s₁) :
    torusLaplacianTo s₁ s₂ h u = torusLaplacian (Hdot.embed h u) := by rfl
@[simp] theorem fourierCoeff_torusLaplacianTo {d : ℕ} (s₁ s₂ : ℝ) (h : s₂ + 2 ≤ s₁)
    (u : Hdot d s₁) (n : Fin d → ℤ) : Hdot.fourierCoeff (torusLaplacianTo s₁ s₂ h u) n =
      -(freqSq n : ℂ) • Hdot.fourierCoeff u n := by simp [torusLaplacianTo_def]
@[simp] theorem torusLaplacianTo_heatSemigroup {d : ℕ} (s₁ s₂ : ℝ) (h : s₂ + 2 ≤ s₁) (t : ℝ)
    (u : Hdot d s₁) : torusLaplacianTo s₁ s₂ h (heatSemigroup t u) =
      heatSemigroup t (torusLaplacianTo s₁ s₂ h u) := Hdot.ext_fourierCoeff fun n ↦ by
  simp only [fourierCoeff_torusLaplacianTo, fourierCoeff_heatSemigroup]; rw [smul_comm]
@[simp] theorem projShellTo_torusLaplacianTo {d : ℕ} (s₁ s₂ s' : ℝ) (h : s₂ + 2 ≤ s₁) (j : ℕ)
    (u : Hdot d s₁) : projShellTo s₂ s' j (torusLaplacianTo s₁ s₂ h u) =
      -(j : ℝ) • projShellTo s₁ s' j u := Hdot.ext_fourierCoeff fun n ↦ by
  simp only [fourierCoeff_projShellTo, fourierCoeff_torusLaplacianTo, Hdot.fourierCoeff_smul]
  split_ifs with hn; exacts [by subst hn; ext i; simp [Complex.real_smul], by simp]
@[simp] theorem projShell_torusLaplacianTo {d : ℕ} (s₁ s₂ : ℝ) (h : s₂ + 2 ≤ s₁) (j : ℕ)
    (u : Hdot d s₁) : projShell j (torusLaplacianTo s₁ s₂ h u) =
      -(j : ℝ) • projShell j (Hdot.embed (by linarith : s₂ ≤ s₁) u) := by
  rw [← projShellTo_self s₂ j, projShellTo_torusLaplacianTo]
  exact Hdot.ext_fourierCoeff fun _ ↦ by simp
private theorem projShell_embed_eq_projShellTo {d : ℕ} {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) (j : ℕ)
    (u : Hdot d s₁) : projShell j (Hdot.embed h u) = projShellTo s₁ s₂ j u :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp

private def projLeTo {d : ℕ} (s₁ s₂ : ℝ) (J : ℕ) : Hdot d s₁ →L[ℝ] Hdot d s₂ :=
  ∑ j ∈ Finset.range (J + 1), projShellTo s₁ s₂ j
@[simp] private theorem fourierCoeff_projLeTo {d : ℕ} (s₁ s₂ : ℝ) (J : ℕ) (u : Hdot d s₁)
    (n : Fin d → ℤ) : Hdot.fourierCoeff (projLeTo s₁ s₂ J u) n =
      if freqSq n ≤ J then Hdot.fourierCoeff u n else 0 := by
  simp only [projLeTo, FunLike.coe_sum, Finset.sum_apply, ← fourierCoeffCLM_apply d s₂ n, map_sum]
  simp [Finset.sum_ite_eq]

/-! ### 2. Duhamel Integral `duhamelNSE` and Basic Properties -/

/-- Integrand $S(t - r) B(u(r))$ for the Navier–Stokes Duhamel formula ($0$ for $r \ge t$). -/
def duhamelNSEIntegrand {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    (t r : ℝ) : Hdot d σ :=
  if h : r < t then heatSemigroupTo (σ - 1) σ (sub_pos.mpr h) (nseBOn hσ (u r)) else 0
theorem duhamelNSEIntegrand_def {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    (t r : ℝ) : duhamelNSEIntegrand hσ u t r = if h : r < t then
      heatSemigroupTo (σ - 1) σ (sub_pos.mpr h) (nseBOn hσ (u r)) else 0 := by rfl
theorem duhamelNSEIntegrand_of_lt {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    {t r : ℝ} (h : r < t) : duhamelNSEIntegrand hσ u t r =
      heatSemigroupTo (σ - 1) σ (sub_pos.mpr h) (nseBOn hσ (u r)) := dite_eq_left h
theorem duhamelNSEIntegrand_of_le {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    {t r : ℝ} (h : t ≤ r) : duhamelNSEIntegrand hσ u t r = 0 := dite_eq_right (not_lt.mpr h)
theorem norm_duhamelNSEIntegrand_le {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    (u : ℝ → Hdot d σ) (t r : ℝ) : ‖duhamelNSEIntegrand hσ u t r‖ ≤
      (if r < t then (Real.sqrt (2 * (t - r)))⁻¹ * ‖nseBOn hσ (u r)‖ else 0) := by
  by_cases h : r < t
  · simp only [duhamelNSEIntegrand_of_lt hσ u h, h, ↓reduceIte]
    exact norm_heatSemigroupTo_sub_one_le σ (sub_pos.mpr h) (nseBOn hσ (u r))
  · simp [duhamelNSEIntegrand_of_le hσ u (not_lt.mp h), h]

/-- Navier–Stokes Duhamel integral $\int_{t_0}^t S(t - r) B(u(r)) \,\mathrm{d}r$ in
$\dot{H}^\sigma(\mathbb{T}^d)$. -/
def duhamelNSE {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    (t₀ t : ℝ) : Hdot d σ := ∫ r in Set.Ioc t₀ t, duhamelNSEIntegrand hσ u t r
theorem duhamelNSE_def {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    (t₀ t : ℝ) : duhamelNSE hσ u t₀ t = ∫ r in Set.Ioc t₀ t, duhamelNSEIntegrand hσ u t r := by rfl
theorem duhamelNSE_of_le {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    {t₀ t : ℝ} (ht : t ≤ t₀) : duhamelNSE hσ u t₀ t = 0 := by
  simp [duhamelNSE_def, Set.Ioc_eq_empty_of_le ht]
@[simp] theorem duhamelNSE_self {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) (u : ℝ → Hdot d σ)
    (t₀ : ℝ) : duhamelNSE hσ u t₀ t₀ = 0 := duhamelNSE_of_le hσ u le_rfl
theorem duhamelNSE_congr {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) {u₁ u₂ : ℝ → Hdot d σ}
    {t₀ t : ℝ} (h : Set.EqOn u₁ u₂ (Set.Icc t₀ t)) :
    duhamelNSE hσ u₁ t₀ t = duhamelNSE hσ u₂ t₀ t := by
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  by_cases hrt : r < t
  · rw [duhamelNSEIntegrand_of_lt hσ u₁ hrt, duhamelNSEIntegrand_of_lt hσ u₂ hrt, h ⟨hr.1.le, hr.2⟩]
  · rw [duhamelNSEIntegrand_of_le hσ u₁ (not_lt.mp hrt),
      duhamelNSEIntegrand_of_le hσ u₂ (not_lt.mp hrt)]

private theorem continuousOn_duhamelNSEIntegrand {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T)) (ht : t ≤ T) :
    ContinuousOn (duhamelNSEIntegrand hσ u t) (Set.Ioo t₀ t) := by
  intro r₀ hr₀; set ε : ℝ := (t - r₀) / 2; have hε : 0 < ε := by dsimp [ε]; linarith [hr₀.2]
  let g (r : ℝ) := heatSemigroup (t - r - ε) (heatSemigroupTo (σ - 1) σ hε (nseBOn hσ (u r)))
  have heq : ∀ r ∈ Set.Ioo t₀ (t - ε), duhamelNSEIntegrand hσ u t r = g r := fun r ⟨_, hr2⟩ ↦
    Hdot.ext_fourierCoeff fun n ↦ by
      rw [duhamelNSEIntegrand_of_lt hσ u (by linarith : r < t)]
      simp only [g, fourierCoeff_heatSemigroup_of_nonneg (by linarith : 0 ≤ t - r - ε),
        fourierCoeff_heatSemigroupTo, smul_smul, ← Real.exp_add]; congr 2; ring
  have hcont : ContinuousOn g (Set.Ioo t₀ (t - ε)) :=
    continuous_heatSemigroup_pair.comp_continuousOn
      (((continuous_const.sub continuous_id).sub continuous_const).continuousOn.prodMk
        (((heatSemigroupTo (σ - 1) σ hε).continuous.comp (continuous_nseBOn hσ)).comp_continuousOn
          (hu.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith))))))
  have hnhds : Set.Ioo t₀ (t - ε) ∈ 𝓝 r₀ :=
    isOpen_Ioo.mem_nhds ⟨hr₀.1, by dsimp [ε]; linarith [hr₀.2]⟩
  exact (hcont.continuousAt hnhds).continuousWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhds) heq)
    (heq r₀ ⟨hr₀.1, by dsimp [ε]; linarith [hr₀.2]⟩)
private theorem inv_sqrt_two_mul_eq (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (2 * x))⁻¹ = (Real.sqrt 2)⁻¹ * x ^ (-1 / 2 : ℝ) := by
  rw [Real.sqrt_mul (by norm_num), mul_inv, mul_comm (Real.sqrt 2)⁻¹, Real.sqrt_eq_rpow,
    ← Real.rpow_neg hx, show -(1 / 2 : ℝ) = -1 / 2 by ring, mul_comm]
private theorem integrableOn_inv_sqrt_sub {t₀ t : ℝ} (ht : t₀ ≤ t) :
    IntegrableOn (fun r ↦ (Real.sqrt (2 * (t - r)))⁻¹) (Set.Ioc t₀ t) volume := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t₀)
    (r := -1 / 2) (by norm_num)).comp_sub_left t |>.symm
  rw [sub_sub_cancel, sub_zero] at hi
  refine ((hi.const_mul (Real.sqrt 2)⁻¹).congr_ae ?_).1
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le ht] at hr; exact (inv_sqrt_two_mul_eq (t - r) (sub_nonneg.mpr hr.2)).symm
private theorem integral_inv_sqrt_sub {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ∫ r in Set.Ioc t₀ t, (Real.sqrt (2 * (t - r)))⁻¹ = Real.sqrt (2 * (t - t₀)) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hcongr : ∫ r in t₀..t, (Real.sqrt (2 * (t - r)))⁻¹ =
      ∫ r in t₀..t, (Real.sqrt 2)⁻¹ * (t - r) ^ (-1 / 2 : ℝ) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
      rw [Set.uIoc_of_le ht] at hr; exact inv_sqrt_two_mul_eq (t - r) (sub_nonneg.mpr hr.2))
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) t, sub_self, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), sub_zero, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; ring

theorem integrableOn_duhamelNSEIntegrand {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T)) (ht : t ∈ Set.Icc t₀ T) :
    IntegrableOn (duhamelNSEIntegrand hσ u t) (Set.Ioc t₀ t) volume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    ((continuous_nseBOn hσ).comp_continuousOn hu)
  have hcongr : volume.restrict (Set.Ioo t₀ t) = volume.restrict (Set.Ioc t₀ t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  refine ((integrableOn_inv_sqrt_sub ht.1).mul_const (max M 0)).mono'
    (hcongr ▸ (continuousOn_duhamelNSEIntegrand hσ hu ht.2).aestronglyMeasurable measurableSet_Ioo)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  refine (norm_duhamelNSEIntegrand_le hσ u t r).trans ?_
  split_ifs <;> [exact mul_le_mul_of_nonneg_left
    ((hM r ⟨hr.1.le, hr.2.trans ht.2⟩).trans (le_max_left M 0)) (by positivity); positivity]

theorem norm_duhamelNSE_le_of_bound {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ t M : ℝ} (ht : t₀ ≤ t) (hM : 0 ≤ M)
    (hu : IntegrableOn (duhamelNSEIntegrand hσ u t) (Set.Ioc t₀ t) volume)
    (hbd : ∀ r ∈ Set.Ioc t₀ t, ‖nseBOn hσ (u r)‖ ≤ M) :
    ‖duhamelNSE hσ u t₀ t‖ ≤ Real.sqrt (2 * (t - t₀)) * M := by
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hu.norm
    ((integrableOn_inv_sqrt_sub ht).mul_const M) measurableSet_Ioc fun r hr ↦
    (norm_duhamelNSEIntegrand_le hσ u t r).trans (by
      split_ifs <;> [exact mul_le_mul_of_nonneg_left (hbd r hr) (by positivity);
        positivity])).trans_eq ?_)
  rw [integral_mul_const, integral_inv_sqrt_sub ht]

theorem duhamelNSE_split {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) {u : ℝ → Hdot d σ}
    {t₀ T t₁ t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T)) (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t)
    (ht : t ≤ T) : duhamelNSE hσ u t₀ t =
      heatSemigroup (t - t₁) (duhamelNSE hσ u t₀ t₁) + duhamelNSE hσ u t₁ t := by
  have hi := integrableOn_duhamelNSEIntegrand hσ hu ⟨ht₀.trans ht₁, ht⟩
  have hdisj : Disjoint (Set.Ioc t₀ t₁) (Set.Ioc t₁ t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [duhamelNSE_def, ← Set.Ioc_union_Ioc_eq_Ioc ht₀ ht₁, setIntegral_union hdisj measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc_right ht₁)) (hi.mono_set (Set.Ioc_subset_Ioc_left ht₀))]
  congr 1
  have hhs := (heatSemigroup (d := d) (s := σ) (t - t₁)).integral_comp_comm
    (integrableOn_duhamelNSEIntegrand hσ hu ⟨ht₀, ht₁.trans ht⟩)
  have hcongr : volume.restrict (Set.Ioo t₀ t₁) = volume.restrict (Set.Ioc t₀ t₁) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [duhamelNSE_def, ← hhs]; refine integral_congr_ae ?_
  filter_upwards [hcongr ▸ ae_restrict_mem (measurableSet_Ioo (a := t₀) (b := t₁))] with r hr
  rw [duhamelNSEIntegrand_of_lt hσ u (hr.2.trans_le ht₁), duhamelNSEIntegrand_of_lt hσ u hr.2,
    heatSemigroup_heatSemigroupTo _ _ (sub_nonneg.mpr ht₁) (sub_pos.mpr hr.2)]
  congr 1; ring_nf

theorem continuousOn_duhamelNSE {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) {u : ℝ → Hdot d σ}
    {t₀ T : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T)) :
    ContinuousOn (duhamelNSE hσ u t₀) (Set.Icc t₀ T) := by
  by_cases ht₀T : T < t₀; · simp [Set.Icc_eq_empty_of_lt ht₀T]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    ((continuous_nseBOn hσ).comp_continuousOn hu)
  set M : ℝ := max M₀ 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  rw [Metric.continuousOn_iff]; intro t₀' ht₀' ε hε
  set δ₁ : ℝ := (ε / (4 * M)) ^ 2 / 2; have hδ₁ : 0 < δ₁ := by positivity
  have hsmall : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T → b - a < δ₁ → ‖duhamelNSE hσ u a b‖ < ε / 4 := by
    intro a b ha hab hb hlen
    have hbd := norm_duhamelNSE_le_of_bound hσ hab hM.le
      ((integrableOn_duhamelNSEIntegrand hσ hu ⟨ha.trans hab, hb⟩).mono_set
        (Set.Ioc_subset_Ioc_left ha))
      fun r hr ↦ (hM₀ r ⟨ha.trans hr.1.le, hr.2.trans hb⟩).trans (le_max_left M₀ 1)
    have hlt := Real.sqrt_lt_sqrt (by positivity) (by linarith : 2 * (b - a) < 2 * δ₁)
    rw [show Real.sqrt (2 * δ₁) = ε / (4 * M) by
      dsimp [δ₁]; rw [mul_div_cancel₀ _ (by norm_num), Real.sqrt_sq (by positivity)]] at hlt
    exact (hbd.trans_lt (mul_lt_mul_of_pos_right hlt hM)).trans_eq (by field_simp [hM.ne'])
  by_cases hleft : t₀ < t₀'
  · set s : ℝ := max t₀ (t₀' - δ₁ / 2)
    have hts : s < t₀' := max_lt hleft (by linarith); have hst₀ : t₀ ≤ s := le_max_left _ _
    have hlen_s : t₀' - s ≤ δ₁ / 2 := by linarith [le_max_right t₀ (t₀' - δ₁ / 2)]
    set w : Hdot d σ := duhamelNSE hσ u t₀ s
    obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuousAt_iff.mp
      (continuous_heatSemigroup_apply w).continuousAt (ε / 2) (half_pos hε)
    refine ⟨min (t₀' - s) δ₂, lt_min (sub_pos.mpr hts) hδ₂, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hst : s ≤ t := by linarith [min_le_left (t₀' - s) δ₂]
    have hdh : ‖heatSemigroup (t - s) w - heatSemigroup (t₀' - s) w‖ < ε / 2 := by
      rw [← dist_eq_norm]; refine hcont (by
        rw [Real.dist_eq, abs_lt, show (t - s) - (t₀' - s) = t - t₀' by ring]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hdist.1,
          lt_of_lt_of_le hdist.2 (min_le_right _ _)⟩)
    have ht_bd := hsmall s t hst₀ hst ht.2 (by linarith [min_le_left (t₀' - s) δ₂])
    have ht0_bd := hsmall s t₀' hst₀ hts.le ht₀'.2 (by linarith)
    rw [dist_eq_norm, duhamelNSE_split hσ hu hst₀ hst ht.2,
      duhamelNSE_split hσ hu hst₀ hts.le ht₀'.2,
      show (heatSemigroup (t - s) w + duhamelNSE hσ u s t) -
        (heatSemigroup (t₀' - s) w + duhamelNSE hσ u s t₀') =
        (heatSemigroup (t - s) w - heatSemigroup (t₀' - s) w) +
          (duhamelNSE hσ u s t - duhamelNSE hσ u s t₀') by abel]
    exact ((norm_add_le _ _).trans_lt (add_lt_add hdh
      ((norm_sub_le _ _).trans_lt (add_lt_add ht_bd ht0_bd)))).trans_eq (by ring)
  · have ht_eq : t₀' = t₀ := le_antisymm (not_lt.mp hleft) ht₀'.1
    refine ⟨δ₁, hδ₁, fun t ht hdist ↦ ?_⟩
    rw [ht_eq, duhamelNSE_self, dist_zero_right]
    rw [ht_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdist
    exact lt_trans (hsmall t₀ t le_rfl ht.1 ht.2 hdist) (by linarith)

theorem fourierCoeff_duhamelNSE {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T))
    (ht : t ∈ Set.Icc t₀ T) (n : Fin d → ℤ) : Hdot.fourierCoeff (duhamelNSE hσ u t₀ t) n =
      ∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * (freqSq n : ℝ)) •
        Hdot.fourierCoeff (nseBOn hσ (u r)) n := by
  have hclm := ((fourierCoeffCLM d σ n).integral_comp_comm
    (integrableOn_duhamelNSEIntegrand hσ hu ht)).symm
  have hcongr : volume.restrict (Set.Ioo t₀ t) = volume.restrict (Set.Ioc t₀ t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [duhamelNSE_def, ← fourierCoeffCLM_apply d σ n, hclm]; refine integral_congr_ae ?_
  filter_upwards [hcongr ▸ ae_restrict_mem (measurableSet_Ioo (a := t₀) (b := t))] with r hr
  rw [duhamelNSEIntegrand_of_lt hσ u hr.2, fourierCoeffCLM_apply, fourierCoeff_heatSemigroupTo]

theorem isDivFree_duhamelNSE {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    (u : ℝ → Hdot d σ) (t₀ t : ℝ) : IsDivFree (duhamelNSE hσ u t₀ t) := by
  rw [isDivFree_iff_lerayProj_eq_self]
  by_cases hi : IntegrableOn (duhamelNSEIntegrand hσ u t) (Set.Ioc t₀ t) volume
  · rw [duhamelNSE_def, ← (lerayProj (d := d) (s := σ)).integral_comp_comm hi]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    by_cases hrt : r < t
    · rw [duhamelNSEIntegrand_of_lt hσ u hrt, lerayProj_heatSemigroupTo,
        isDivFree_iff_lerayProj_eq_self.mp (isDivFree_nseBOn hσ (u r))]
    · rw [duhamelNSEIntegrand_of_le hσ u (not_lt.mp hrt), map_zero]
  · rw [duhamelNSE_def, integral_undef hi, map_zero]

theorem duhamelNSE_comp_add {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    (u : ℝ → Hdot d σ) (a t₀ t : ℝ) :
    duhamelNSE hσ (fun s ↦ u (a + s)) t₀ t = duhamelNSE hσ u (a + t₀) (a + t) := by
  by_cases ht : t ≤ t₀; · rw [duhamelNSE_of_le hσ _ ht, duhamelNSE_of_le hσ _ (by linarith)]
  have hle : t₀ ≤ t := (not_le.mp ht).le
  rw [duhamelNSE_def, duhamelNSE_def, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le (by linarith : a + t₀ ≤ a + t), add_comm a t₀, add_comm a t,
    ← intervalIntegral.integral_comp_add_right (fun r ↦ duhamelNSEIntegrand hσ u (t + a) r) a]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_; rw [add_comm r a, add_comm t a]
  by_cases hrt : r < t
  · rw [duhamelNSEIntegrand_of_lt hσ _ hrt, duhamelNSEIntegrand_of_lt hσ u (by linarith)]
    exact Hdot.ext_fourierCoeff fun n ↦ by
      rw [fourierCoeff_heatSemigroupTo, fourierCoeff_heatSemigroupTo]; congr 2; ring
  · rw [duhamelNSEIntegrand_of_le hσ _ (not_lt.mp hrt),
      duhamelNSEIntegrand_of_le hσ u (by linarith [not_lt.mp hrt])]

/-! ### 3. Mild Solutions (`defn:solution`), $L^2_t \dot{H}^{\sigma+1}$, Uniqueness & Flow Maps -/

/-- Mild solution of the periodic Navier–Stokes equations on $[t_0, T]$
(`\label{defn:solution}`, `\eqref{eqn:LerayNSE int'd}`, Section 4). -/
def IsMildSolutionOn (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t₀ T : ℝ)
    (u : ℝ → Hdot d σ) : Prop :=
  t₀ ≤ T ∧ ContinuousOn u (Set.Icc t₀ T) ∧ (∀ t ∈ Set.Icc t₀ T, IsDivFree (u t)) ∧
  (∃ v : ℝ → Hdot d (σ + 1), AEStronglyMeasurable v (volume.restrict (Set.Icc t₀ T)) ∧
    IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Icc t₀ T) volume ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), Hdot.embed (by linarith : σ ≤ σ + 1) (v t) = u t)) ∧
  (∀ t ∈ Set.Icc t₀ T, u t = heatSemigroup (t - t₀) (u t₀) + duhamelNSE (by linarith) u t₀ t)
theorem isMildSolutionOn_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} : IsMildSolutionOn d σ hσ t₀ T u ↔ t₀ ≤ T ∧ ContinuousOn u (Set.Icc t₀ T) ∧
      (∀ t ∈ Set.Icc t₀ T, IsDivFree (u t)) ∧ (∃ v : ℝ → Hdot d (σ + 1),
        AEStronglyMeasurable v (volume.restrict (Set.Icc t₀ T)) ∧
        IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Icc t₀ T) volume ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
          Hdot.embed (by linarith : σ ≤ σ + 1) (v t) = u t)) ∧ (∀ t ∈ Set.Icc t₀ T,
        u t = heatSemigroup (t - t₀) (u t₀) + duhamelNSE (by linarith) u t₀ t) := Iff.rfl
theorem IsMildSolutionOn.le {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (h : IsMildSolutionOn d σ hσ t₀ T u) : t₀ ≤ T := h.1
theorem IsMildSolutionOn.continuousOn {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (h : IsMildSolutionOn d σ hσ t₀ T u) :
    ContinuousOn u (Set.Icc t₀ T) := h.2.1
theorem IsMildSolutionOn.isDivFree {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (h : IsMildSolutionOn d σ hσ t₀ T u) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    IsDivFree (u t) := h.2.2.1 t ht
theorem IsMildSolutionOn.exists_l2_add_one {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {t₀ T : ℝ} {u : ℝ → Hdot d σ} (h : IsMildSolutionOn d σ hσ t₀ T u) :
    ∃ v : ℝ → Hdot d (σ + 1), AEStronglyMeasurable v (volume.restrict (Set.Icc t₀ T)) ∧
      IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Icc t₀ T) volume ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        Hdot.embed (by linarith : σ ≤ σ + 1) (v t) = u t) := h.2.2.2.1
theorem IsMildSolutionOn.duhamel {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (h : IsMildSolutionOn d σ hσ t₀ T u) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    u t = heatSemigroup (t - t₀) (u t₀) + duhamelNSE (by linarith) u t₀ t := h.2.2.2.2 t ht

/-- Mild solution of the periodic Navier–Stokes equations on $[0, T]$. -/
def IsMildSolution (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (T : ℝ)
    (u : ℝ → Hdot d σ) : Prop := IsMildSolutionOn d σ hσ 0 T u
theorem isMildSolution_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {T : ℝ}
    {u : ℝ → Hdot d σ} : IsMildSolution d σ hσ T u ↔ IsMildSolutionOn d σ hσ 0 T u := Iff.rfl

private theorem integral_exp_neg_sub_le (a c t₁ t₂ : ℝ) (ha : 0 < a) (ht : t₁ ≤ t₂) :
    ∫ r in Set.Ioc t₁ t₂, Real.exp (-(c - r) * a) ≤ a⁻¹ * Real.exp (-(c - t₂) * a) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hd : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt (fun τ ↦ a⁻¹ * Real.exp (-(c - τ) * a))
      (Real.exp (-(c - r) * a)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ -(c - τ) * a) a r := by
      simpa using ((hasDerivAt_const r c).sub (hasDerivAt_id r)).neg.mul_const a
    convert (h1.exp.const_mul a⁻¹) using 1; field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ ↦ Real.exp (-(c - τ) * a)).intervalIntegrable _ _)]
  linarith [show 0 ≤ a⁻¹ * Real.exp (-(c - t₁) * a) by positivity]
private theorem integral_exp_neg_sub_left_le (a c t₁ t₂ : ℝ) (ha : 0 < a) (ht : t₁ ≤ t₂) :
    ∫ t in Set.Ioc t₁ t₂, Real.exp (-(t - c) * a) ≤ a⁻¹ * Real.exp (-(t₁ - c) * a) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hd : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun τ ↦ -a⁻¹ * Real.exp (-(τ - c) * a))
      (Real.exp (-(t - c) * a)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ -(τ - c) * a) (-a) t := by
      simpa using ((hasDerivAt_id t).sub_const c).neg.mul_const a
    convert (h1.exp.const_mul (-a⁻¹)) using 1; field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ ↦ Real.exp (-(τ - c) * a)).intervalIntegrable _ _)]
  linarith [show 0 ≤ a⁻¹ * Real.exp (-(t₂ - c) * a) by positivity]

private theorem mode_duhamel_lintegral_bound {d : ℕ} {a t₀ T : ℝ} (ha : 0 < a)
    {f : ℝ → CVec d} (hf : ContinuousOn f (Set.Icc t₀ T)) :
    ∫⁻ t in Set.Ioc t₀ T,
        ENNReal.ofReal (a ^ 2 * ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • f r‖ ^ 2) ≤
      ∫⁻ r in Set.Ioc t₀ T, ENNReal.ofReal (‖f r‖ ^ 2) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn hf.norm
  set M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hf_bd : ∀ r ∈ Set.Icc t₀ T, ‖f r‖ ≤ M := fun r hr ↦ by
    have h := hM₀ r hr; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc t₀ T)) :=
    (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let μ := volume.restrict (Set.Ioc t₀ T)
  let L : ℝ → ℝ → ℝ≥0∞ := fun t r ↦
    if r < t then ENNReal.ofReal (Real.exp (-(t - r) * a) * ‖f r‖ ^ 2) else 0
  have hpt : ∀ t ∈ Set.Ioc t₀ T,
      ENNReal.ofReal (a ^ 2 * ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • f r‖ ^ 2) ≤
        ENNReal.ofReal a * ∫⁻ r in Set.Ioc t₀ T, L t r := fun t ht ↦ by
    have hnorm : ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • f r‖ ≤
        ∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) * ‖f r‖ :=
      (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioc
        fun r _ ↦ by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
    have : IsFiniteMeasure (volume.restrict (Set.Ioc t₀ t)) := ⟨by simp⟩
    let g1 (r : ℝ) := Real.exp (-(t - r) * a / 2)
    let g2 (r : ℝ) := Real.exp (-(t - r) * a / 2) * ‖f r‖
    have hg2m : AEStronglyMeasurable g2 (volume.restrict (Set.Ioc t₀ t)) :=
      (by fun_prop : Continuous g1).aestronglyMeasurable.mul
        ((hmeas_f.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)).norm)
    have h1m : MemLp g1 2 (volume.restrict (Set.Ioc t₀ t)) := MemLp.of_bound
      (by fun_prop : Continuous g1).aestronglyMeasurable 1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [sub_nonneg.mpr hr.2])
    have h2m : MemLp g2 2 (volume.restrict (Set.Ioc t₀ t)) := MemLp.of_bound hg2m M (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (by dsimp [g2]; positivity)]
      exact (mul_le_mul_of_nonneg_left (hf_bd r ⟨hr.1.le, hr.2.trans ht.2⟩)
        (Real.exp_pos _).le).trans (mul_le_of_le_one_left hM
        (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hr.2]))))
    have h12 : (fun r ↦ g1 r * g2 r) = fun r ↦ Real.exp (-(t - r) * a) * ‖f r‖ :=
      funext fun r ↦ by dsimp [g1, g2]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h1sq : (fun r ↦ g1 r ^ 2) = fun r ↦ Real.exp (-(t - r) * a) :=
      funext fun r ↦ by dsimp [g1]; rw [sq, ← Real.exp_add]; congr 1; ring
    have h2sq : (fun r ↦ g2 r ^ 2) = fun r ↦ Real.exp (-(t - r) * a) * ‖f r‖ ^ 2 :=
      funext fun r ↦ by dsimp [g2]; rw [mul_pow, sq, ← Real.exp_add]; congr 2; ring
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1m h2m
    rw [h12, h1sq, h2sq] at hcs
    have hI1 : ∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) ≤ a⁻¹ := by
      simpa using integral_exp_neg_sub_le a t t₀ t ha ht.1.le
    have hreal : a ^ 2 * ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • f r‖ ^ 2 ≤
        a * ∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) * ‖f r‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hcs.trans
        (mul_le_mul_of_nonneg_right hI1 (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by
          positivity)))) (sq_nonneg a)).trans_eq (by field_simp [ha.ne'])
    have hg2int : IntegrableOn (fun r ↦ Real.exp (-(t - r) * a) * ‖f r‖ ^ 2) (Set.Ioc t₀ t)
        volume := by rw [← h2sq]; exact h2m.integrable_sq
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    have hcongr : volume.restrict (Set.Ioo t₀ t) = volume.restrict (Set.Ioc t₀ t) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [ENNReal.ofReal_mul ha.le, ofReal_integral_eq_lintegral_ofReal hg2int
      (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ by positivity)), ← hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun r ↦ ?_
    by_cases hr : r ∈ Set.Ioo t₀ t
    · rw [Set.indicator_of_mem hr,
        Set.indicator_of_mem (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2) hr)]
      simp [L, hr.2]
    · by_cases hrT : r ∈ Set.Ioc t₀ T
      · have hnot : ¬r < t := fun hlt ↦ hr ⟨hrT.1, hlt⟩
        rw [Set.indicator_of_notMem hr, Set.indicator_of_mem hrT]; simp [L, hnot]
      · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hrT]
  have hmeas_L : AEMeasurable (Function.uncurry L) (μ.prod μ) := by
    let L₀ : ℝ → ℝ → ℝ≥0∞ := fun t r ↦
      if r < t then ENNReal.ofReal (Real.exp (-(t - r) * a) * ‖hmeas_f.mk f r‖ ^ 2) else 0
    have hmL₀ : Measurable (Function.uncurry L₀) := Measurable.ite
      (measurableSet_lt measurable_snd measurable_fst)
      (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) * a)).mul
        ((hmeas_f.stronglyMeasurable_mk.measurable.comp
          measurable_snd).norm.pow_const 2))).ennreal_ofReal measurable_const
    exact hmL₀.aemeasurable.congr (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hmeas_f.ae_eq_mk] with p hp
      change L₀ p.1 p.2 = L p.1 p.2; dsimp [L, L₀]; rw [← hp])
  have h1 : ∫⁻ t in Set.Ioc t₀ T,
      ENNReal.ofReal (a ^ 2 * ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • f r‖ ^ 2) ≤
      ENNReal.ofReal a * ∫⁻ t in Set.Ioc t₀ T, ∫⁻ r in Set.Ioc t₀ T, L t r := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
  have h2 : ∫⁻ r in Set.Ioc t₀ T, ∫⁻ t in Set.Ioc t₀ T, L t r ≤
      ∫⁻ r in Set.Ioc t₀ T, ENNReal.ofReal a⁻¹ * ENNReal.ofReal (‖f r‖ ^ 2) := by
    refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r hr ↦ ?_)
    have heq_r : ∫⁻ t in Set.Ioc t₀ T, L t r =
        (∫⁻ t in Set.Ioc r T, ENNReal.ofReal (Real.exp (-(t - r) * a))) *
          ENNReal.ofReal (‖f r‖ ^ 2) := by
      rw [← lintegral_mul_const _ (by fun_prop : Measurable fun t ↦
        ENNReal.ofReal (Real.exp (-(t - r) * a))),
        ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht1 : t ∈ Set.Ioc t₀ T <;> by_cases ht2 : t ∈ Set.Ioc r T
      · rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
        simp [L, ht2.1, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · have hnot : ¬r < t := fun hlt ↦ ht2 ⟨hlt, ht1.2⟩
        rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2]; simp [L, hnot]
      · exact absurd ⟨hr.1.trans ht2.1, ht2.2⟩ ht1
      · rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    rw [heq_r]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hint_e : IntegrableOn (fun t ↦ Real.exp (-(t - r) * a)) (Set.Ioc r T) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_e
      (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal (by simpa using integral_exp_neg_sub_left_le a r r T ha hr.2)
  refine (h1.trans ((MeasureTheory.lintegral_lintegral_swap hmeas_L).symm ▸
    mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r _ ↦ ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

/-- Any continuous Duhamel solution $u \in C([t_0, T]; \dot{H}^\sigma)$ automatically belongs to
$L^2([t_0, T]; \dot{H}^{\sigma+1})$. -/
theorem exists_l2_add_one_of_duhamel {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ) {t₀ T : ℝ}
    (ht₀ : t₀ ≤ T) {u : ℝ → Hdot d σ} (hu_cont : ContinuousOn u (Set.Icc t₀ T))
    (hu_duh : ∀ t ∈ Set.Icc t₀ T,
      u t = heatSemigroup (t - t₀) (u t₀) + duhamelNSE hσ u t₀ t) :
    ∃ v : ℝ → Hdot d (σ + 1), AEStronglyMeasurable v (volume.restrict (Set.Icc t₀ T)) ∧
      IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Icc t₀ T) volume ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        Hdot.embed (by linarith : σ ≤ σ + 1) (v t) = u t) := by
  let g (n : Fin d → ℤ) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((freqSq n : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2)
  have hg_meas : ∀ n, AEMeasurable (g n) (volume.restrict (Set.Icc t₀ T)) := fun n ↦
    ((((Hdot.continuous_fourierCoeff n).norm.pow 2).const_mul _).comp_continuousOn
      hu_cont |>.aestronglyMeasurable measurableSet_Icc).aemeasurable.ennreal_ofReal
  have hmode : ∀ n : Fin d → ℤ, ∫⁻ t in Set.Icc t₀ T, g n t ≤
      ENNReal.ofReal ((freqSq n : ℝ) ^ σ * ‖Hdot.fourierCoeff (u t₀) n‖ ^ 2) +
        2 * ∫⁻ r in Set.Ioc t₀ T, ENNReal.ofReal ((freqSq n : ℝ) ^ (σ - 1) *
          ‖Hdot.fourierCoeff (nseBOn hσ (u r)) n‖ ^ 2) := fun n ↦ by
    by_cases hn : n = 0; · subst hn; simp [g]
    set a : ℝ := (freqSq n : ℝ); have ha : 0 < a := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    let c₀ := Hdot.fourierCoeff (u t₀) n; let b := fun r ↦ Hdot.fourierCoeff (nseBOn hσ (u r)) n
    have hpow1 : a ^ (σ + 1) = a ^ σ * a := Real.rpow_add_one ha.ne' σ
    have hpow2 : a ^ (σ + 1) = a ^ (σ - 1) * a ^ 2 := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; congr 1; ring
    have hpt_le : ∀ t ∈ Set.Ioc t₀ T, g n t ≤
        ENNReal.ofReal (2 * (a ^ σ * (a * ‖Real.exp (-(t - t₀) * a) • c₀‖ ^ 2))) +
        ENNReal.ofReal (2 * (a ^ (σ - 1) * (a ^ 2 *
          ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • b r‖ ^ 2))) := fun t ht ↦ by
      have hfc : Hdot.fourierCoeff (u t) n = Real.exp (-(t - t₀) * a) • c₀ +
          ∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • b r := by
        rw [hu_duh t ⟨ht.1.le, ht.2⟩, Hdot.fourierCoeff_add,
          fourierCoeff_heatSemigroup_of_nonneg (sub_nonneg.mpr ht.1.le),
          fourierCoeff_duhamelNSE hσ hu_cont ⟨ht.1.le, ht.2⟩]
      have hsq : ‖Hdot.fourierCoeff (u t) n‖ ^ 2 ≤ 2 * ‖Real.exp (-(t - t₀) * a) • c₀‖ ^ 2 +
          2 * ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • b r‖ ^ 2 := by
        rw [hfc]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
          nlinarith [sq_nonneg (‖Real.exp (-(t - t₀) * a) • c₀‖ -
            ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • b r‖)])
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      calc a ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2
          ≤ a ^ (σ + 1) * (2 * ‖Real.exp (-(t - t₀) * a) • c₀‖ ^ 2 + 2 * ‖∫ r in Set.Ioc t₀ t,
              Real.exp (-(t - r) * a) • b r‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by rw [mul_add]; congr 1 <;> [rw [hpow1]; rw [hpow2]] <;> ring
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    refine (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt_le)).trans ?_
    rw [lintegral_add_left' (Measurable.aemeasurable <| by fun_prop)]; refine add_le_add ?_ ?_
    · have hint_h : IntegrableOn (fun t ↦ 2 * (a ^ σ * (a * ‖Real.exp (-(t - t₀) * a) • c₀‖ ^ 2)))
          (Set.Ioc t₀ T) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_h
        (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_; rw [integral_const_mul, integral_const_mul]
      have heq : (fun t ↦ a * ‖Real.exp (-(t - t₀) * a) • c₀‖ ^ 2) =
          fun t ↦ (a * ‖c₀‖ ^ 2) * Real.exp (-(t - t₀) * (2 * a)) := funext fun t ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
        push_cast; ring_nf
      have hhb : ∫ t in Set.Ioc t₀ T, a * ‖Real.exp (-(t - t₀) * a) • c₀‖ ^ 2 ≤
          1 / 2 * ‖c₀‖ ^ 2 := by
        rw [heq, integral_const_mul]
        have hi := mul_le_mul_of_nonneg_left
          (integral_exp_neg_sub_left_le (2 * a) t₀ t₀ T (by positivity) ht₀) (by positivity :
            0 ≤ a * ‖c₀‖ ^ 2)
        rw [sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one] at hi
        exact hi.trans_eq (by field_simp [ha.ne'])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhb (by positivity))
        (by norm_num)).trans_eq (by ring)
    · have hfc_cont : ContinuousOn b (Set.Icc t₀ T) :=
        ((Hdot.continuous_fourierCoeff n).comp (continuous_nseBOn hσ)).comp_continuousOn hu_cont
      have h1 : (fun t ↦ ENNReal.ofReal (2 * (a ^ (σ - 1) * (a ^ 2 *
          ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • b r‖ ^ 2)))) = fun t ↦
          (2 * ENNReal.ofReal (a ^ (σ - 1))) * ENNReal.ofReal (a ^ 2 *
            ‖∫ r in Set.Ioc t₀ t, Real.exp (-(t - r) * a) • b r‖ ^ 2) := funext fun t ↦ by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat]; ring
      have h2 : (fun r ↦ ENNReal.ofReal (a ^ (σ - 1) * ‖b r‖ ^ 2)) =
          fun r ↦ ENNReal.ofReal (a ^ (σ - 1)) * ENNReal.ofReal (‖b r‖ ^ 2) :=
        funext fun _ ↦ ENNReal.ofReal_mul (by positivity)
      rw [h1, lintegral_const_mul' _ _ (by finiteness), h2,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mode_duhamel_lintegral_bound ha hfc_cont) (by positivity)) (by positivity)
  have htsum_lt : ∫⁻ t in Set.Icc t₀ T, ∑' n, g n t < ⊤ := by
    rw [lintegral_tsum hg_meas]
    have hsum1 : ∑' n, ENNReal.ofReal ((freqSq n : ℝ) ^ σ * ‖Hdot.fourierCoeff (u t₀) n‖ ^ 2) =
        ENNReal.ofReal (‖u t₀‖ ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (Hdot.summable_fourierCoeff _),
        Hdot.norm_sq_eq_tsum]
    have hmeas_b : ∀ n, AEMeasurable (fun r ↦ ENNReal.ofReal ((freqSq n : ℝ) ^ (σ - 1) *
        ‖Hdot.fourierCoeff (nseBOn hσ (u r)) n‖ ^ 2)) (volume.restrict (Set.Ioc t₀ T)) := fun n ↦
      ((((Hdot.continuous_fourierCoeff n).norm.pow 2).const_mul _).comp
        (continuous_nseBOn hσ)).comp_continuousOn (hu_cont.mono Set.Ioc_subset_Icc_self)
          |>.aestronglyMeasurable measurableSet_Ioc |>.aemeasurable.ennreal_ofReal
    have hsum2 : ∑' n, ∫⁻ r in Set.Ioc t₀ T, ENNReal.ofReal ((freqSq n : ℝ) ^ (σ - 1) *
        ‖Hdot.fourierCoeff (nseBOn hσ (u r)) n‖ ^ 2) < ⊤ := by
      rw [← lintegral_tsum hmeas_b]
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
        ((continuous_nseBOn hσ).comp_continuousOn hu_cont)
      refine (setLIntegral_mono_ae' (g := fun _ ↦ ENNReal.ofReal (max M 0 ^ 2)) measurableSet_Ioc
        (Eventually.of_forall fun r hr ↦ ?_)).trans_lt (by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (Hdot.summable_fourierCoeff _),
        ← Hdot.norm_sq_eq_tsum]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((hM r ⟨hr.1.le, hr.2⟩).trans (le_max_left M 0)) 2)
    calc ∑' n, ∫⁻ t in Set.Icc t₀ T, g n t
        ≤ ∑' n, (ENNReal.ofReal ((freqSq n : ℝ) ^ σ * ‖Hdot.fourierCoeff (u t₀) n‖ ^ 2) +
            2 * ∫⁻ r in Set.Ioc t₀ T, ENNReal.ofReal ((freqSq n : ℝ) ^ (σ - 1) *
              ‖Hdot.fourierCoeff (nseBOn hσ (u r)) n‖ ^ 2)) :=
          CompleteLattice.summable.tsum_le_tsum hmode CompleteLattice.summable
      _ = ENNReal.ofReal (‖u t₀‖ ^ 2) + 2 * ∑' n, ∫⁻ r in Set.Ioc t₀ T,
            ENNReal.ofReal ((freqSq n : ℝ) ^ (σ - 1) *
              ‖Hdot.fourierCoeff (nseBOn hσ (u r)) n‖ ^ 2) := by
          rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, hsum1,
            ENNReal.tsum_mul_left]
      _ < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by norm_num) hsum2⟩
  have hae_sum : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2 :=
    (ae_lt_top' (AEMeasurable.tsum hg_meas) htsum_lt.ne).mono fun t ht ↦ by
      simpa [g, ENNReal.toReal_ofReal (by positivity :
        0 ≤ (freqSq _ : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) _‖ ^ 2)] using
        ENNReal.summable_toReal ht.ne
  classical
  let v (t : ℝ) : Hdot d (σ + 1) :=
    if h : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2
    then Hdot.ofFourierModes (Hdot.fourierCoeff (u t)) (Hdot.fourierCoeff_zero _)
      (Hdot.cvecConj_fourierCoeff _) h else 0
  have hv_eq : ∀ t (ht : Summable fun n : Fin d → ℤ ↦
      (freqSq n : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2), v t = Hdot.ofFourierModes
        (Hdot.fourierCoeff (u t)) (Hdot.fourierCoeff_zero _) (Hdot.cvecConj_fourierCoeff _) ht :=
    fun _ ht ↦ dite_eq_left ht
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc t₀ T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun J ↦
      ((projLeTo σ (σ + 1) J).continuous.comp_continuousOn hu_cont).aestronglyMeasurable
        measurableSet_Icc) (hae_sum.mono fun t ht ↦ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ J, ‖projLeTo σ (σ + 1) J (u t) - v t‖ ^ 2 = ∑' n : Fin d → ℤ, if J < freqSq n then
        (freqSq n : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2 else 0 := fun J ↦ by
      rw [Hdot.norm_sq_eq_tsum]; congr 1; funext n
      rw [Hdot.fourierCoeff_sub, fourierCoeff_projLeTo, hv_eq t ht,
        Hdot.fourierCoeff_ofFourierModes]
      split_ifs with h1 h2 <;> first | omega | simp
    have ht0 : Tendsto (fun J ↦ ∑' n : Fin d → ℤ, if J < freqSq n then
        (freqSq n : ℝ) ^ (σ + 1) * ‖Hdot.fourierCoeff (u t) n‖ ^ 2 else 0) atTop (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = ∑' _ : Fin d → ℤ, (0 : ℝ) by simp]
      refine tendsto_tsum_of_dominated_convergence ht (fun n ↦ tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨freqSq n, fun J hJ ↦ by simp [not_lt.mpr hJ]⟩))
        (Eventually.of_forall fun J n ↦ by
          split_ifs
          · rw [Real.norm_of_nonneg (by positivity)]
          · rw [norm_zero]
            exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp ht0
    simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun J ↦ ?_; change _ = ‖projLeTo σ (σ + 1) J (u t) - v t‖
    rw [← hsq J, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨v, hv_meas, ⟨hv_meas.norm.pow 2, ?_⟩, hae_sum.mono fun t ht ↦
    Hdot.ext_fourierCoeff fun n ↦ by simp [hv_eq t ht]⟩
  have hae_norm : (fun t ↦ ENNReal.ofReal ‖‖v t‖ ^ 2‖) =ᵐ[volume.restrict (Set.Icc t₀ T)]
      fun t ↦ ∑' n, g n t := hae_sum.mono fun t ht ↦ by
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg ‖v t‖), Hdot.norm_sq_eq_tsum]
    simp_rw [hv_eq t ht, Hdot.fourierCoeff_ofFourierModes]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ht
  rw [hasFiniteIntegral_iff_norm, lintegral_congr_ae hae_norm]; exact htsum_lt

/-- Construct `IsMildSolutionOn` from continuity, divergence-free initial datum, and the
Duhamel integral identity. -/
theorem isMildSolutionOn_of_duhamel {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) {t₀ T : ℝ}
    (ht₀ : t₀ ≤ T) {u : ℝ → Hdot d σ} (hu_cont : ContinuousOn u (Set.Icc t₀ T))
    (hu0 : IsDivFree (u t₀)) (hu_duh : ∀ t ∈ Set.Icc t₀ T,
      u t = heatSemigroup (t - t₀) (u t₀) + duhamelNSE (by linarith) u t₀ t) :
    IsMildSolutionOn d σ hσ t₀ T u :=
  ⟨ht₀, hu_cont, fun t ht ↦ by
    rw [hu_duh t ht, ← mem_hdotDiv_iff]
    exact (HdotDiv d σ).add_mem (mem_hdotDiv_iff.mpr (isDivFree_heatSemigroup (t - t₀) hu0))
      (mem_hdotDiv_iff.mpr (isDivFree_duhamelNSE _ u t₀ t)),
    exists_l2_add_one_of_duhamel (by linarith) ht₀ hu_cont hu_duh, hu_duh⟩

/-- Uniqueness of mild solutions on $[t_0, T]$ with identical initial data $u_1(t_0) = u_2(t_0)$. -/
theorem eqOn_of_isMildSolutionOn {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u₁ u₂ : ℝ → Hdot d σ} (hu₁ : IsMildSolutionOn d σ hσ t₀ T u₁)
    (hu₂ : IsMildSolutionOn d σ hσ t₀ T u₂) (h0 : u₁ t₀ = u₂ t₀) :
    Set.EqOn u₁ u₂ (Set.Icc t₀ T) := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    hu₁.continuousOn
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    hu₂.continuousOn
  obtain ⟨C₀, hC₀, hlip⟩ := norm_nseBOn_sub_le (d := d) (by linarith : (d : ℝ) / 2 + 1 < σ)
  set C : ℝ := C₀ * (max R₁ 0 + max R₂ 0) + 1; have hC : 0 < C := by positivity
  set δ : ℝ := 1 / (8 * C ^ 2); have hδ : 0 < δ := by positivity
  have hsqrt_d : Real.sqrt (2 * δ) * C = 1 / 2 := by
    have h2d : 2 * δ = (1 / (2 * C)) ^ 2 := by dsimp [δ]; ring
    rw [h2d, Real.sqrt_sq (by positivity)]; field_simp [hC.ne']
  have hstep : ∀ t₁ ∈ Set.Icc t₀ T, (∀ r ∈ Set.Icc t₀ t₁, u₁ r = u₂ r) →
      ∀ r ∈ Set.Icc t₀ (min T (t₁ + δ)), u₁ r = u₂ r := by
    intro t₁ ht₁ heq
    set t₂ : ℝ := min T (t₁ + δ)
    have ht₁₂ : t₁ ≤ t₂ := le_min ht₁.2 (by linarith)
    have ht₂T : t₂ ≤ T := min_le_left _ _
    obtain ⟨t_star, ht_star, hmax⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMaxOn
      ⟨t₁, le_rfl, ht₁₂⟩ ((hu₁.continuousOn.sub hu₂.continuousOn).norm.mono
        (Set.Icc_subset_Icc ht₁.1 ht₂T))
    set M : ℝ := ‖u₁ t_star - u₂ t_star‖
    have hbd_M : ∀ t ∈ Set.Icc t₁ t₂, ‖u₁ t - u₂ t‖ ≤ M / 2 := fun t ht ↦ by
      have ht_full : t ∈ Set.Icc t₀ T := ⟨ht₁.1.trans ht.1, ht.2.trans ht₂T⟩
      have hi1 := integrableOn_duhamelNSEIntegrand (by linarith) hu₁.continuousOn ht_full
      have hi2 := integrableOn_duhamelNSEIntegrand (by linarith) hu₂.continuousOn ht_full
      have hdisj : Disjoint (Set.Ioc t₀ t₁) (Set.Ioc t₁ t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
      have hsub : u₁ t - u₂ t = ∫ r in Set.Ioc t₀ t,
          (duhamelNSEIntegrand (by linarith) u₁ t r -
            duhamelNSEIntegrand (by linarith) u₂ t r) := by
        rw [hu₁.duhamel ht_full, hu₂.duhamel ht_full, h0, add_sub_add_left_eq_sub, duhamelNSE_def,
          duhamelNSE_def, integral_sub hi1 hi2]
      have hi12 : IntegrableOn (fun r ↦ duhamelNSEIntegrand (by linarith) u₁ t r -
          duhamelNSEIntegrand (by linarith) u₂ t r) (Set.Ioc t₀ t) volume := hi1.sub hi2
      rw [← Set.Ioc_union_Ioc_eq_Ioc ht₁.1 ht.1, setIntegral_union hdisj measurableSet_Ioc
        (hi12.mono_set (Set.Ioc_subset_Ioc_right ht.1))
        (hi12.mono_set (Set.Ioc_subset_Ioc_left ht₁.1))] at hsub
      have hz : ∫ r in Set.Ioc t₀ t₁, (duhamelNSEIntegrand (by linarith) u₁ t r -
          duhamelNSEIntegrand (by linarith) u₂ t r) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
          by_cases hrt : r < t
          · rw [duhamelNSEIntegrand_of_lt _ u₁ hrt, duhamelNSEIntegrand_of_lt _ u₂ hrt,
              heq r ⟨hr.1.le, hr.2⟩, sub_self]
          · rw [duhamelNSEIntegrand_of_le _ _ (not_lt.mp hrt),
              duhamelNSEIntegrand_of_le _ _ (not_lt.mp hrt), sub_self]
      rw [hz, zero_add] at hsub
      have hnorm : ‖u₁ t - u₂ t‖ ≤
          ∫ r in Set.Ioc t₁ t, (Real.sqrt (2 * (t - r)))⁻¹ * (C * M) := by
        rw [hsub]
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          ((hi1.sub hi2).mono_set (Set.Ioc_subset_Ioc_left ht₁.1)).norm
          ((integrableOn_inv_sqrt_sub ht.1).mul_const (C * M)) measurableSet_Ioc fun r hr ↦ ?_)
        by_cases hrt : r < t
        · rw [duhamelNSEIntegrand_of_lt _ u₁ hrt, duhamelNSEIntegrand_of_lt _ u₂ hrt, ← map_sub]
          refine (norm_heatSemigroupTo_sub_one_le σ (sub_pos.mpr hrt) _).trans ?_
          have hrT : r ∈ Set.Icc t₀ T := ⟨ht₁.1.trans hr.1.le, hr.2.trans ht_full.2⟩
          have hle_C : C₀ * (‖u₁ r‖ + ‖u₂ r‖) ≤ C := (mul_le_mul_of_nonneg_left
            (add_le_add ((hR₁ r hrT).trans (le_max_left R₁ 0))
              ((hR₂ r hrT).trans (le_max_left R₂ 0))) hC₀.le).trans (by dsimp [C]; linarith)
          exact mul_le_mul_of_nonneg_left ((hlip (u₁ r) (u₂ r)).trans (mul_le_mul hle_C
            (hmax ⟨hr.1.le, hr.2.trans ht.2⟩) (norm_nonneg _) (by positivity))) (by positivity)
        · rw [duhamelNSEIntegrand_of_le _ _ (not_lt.mp hrt),
            duhamelNSEIntegrand_of_le _ _ (not_lt.mp hrt), sub_self, norm_zero]
          exact mul_nonneg (by positivity) (mul_nonneg hC.le (norm_nonneg _))
      rw [integral_mul_const, integral_inv_sqrt_sub ht.1] at hnorm
      exact hnorm.trans (by
        calc Real.sqrt (2 * (t - t₁)) * (C * M) ≤ Real.sqrt (2 * δ) * (C * M) :=
              mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt (by linarith [ht.2, min_le_right T (t₁ + δ)])) (by positivity)
          _ = (Real.sqrt (2 * δ) * C) * M := by ring
          _ = M / 2 := by rw [hsqrt_d]; ring)
    have hM0 : M = 0 := le_antisymm (by linarith [hbd_M t_star ht_star]) (norm_nonneg _)
    intro r hr; rcases le_total r t₁ with h | h
    · exact heq r ⟨hr.1, h⟩
    · exact sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm ((hbd_M r ⟨h, hr.2⟩).trans (by linarith)) (norm_nonneg _)))
  have hind : ∀ k : ℕ, ∀ r ∈ Set.Icc t₀ (min T (t₀ + (k : ℝ) * δ)), u₁ r = u₂ r := by
    intro k; induction k with
    | zero =>
      intro r hr; rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hu₁.le] at hr
      rw [le_antisymm hr.2 hr.1, h0]
    | succ k ih =>
      set t₁ : ℝ := min T (t₀ + (k : ℝ) * δ)
      have hmin : min T (t₀ + ((k + 1 : ℕ) : ℝ) * δ) = min T (t₁ + δ) := by
        rcases le_total T (t₀ + (k : ℝ) * δ) with h | h
        · have ht1 : t₁ = T := min_eq_left h
          rw [ht1, min_eq_left (by push_cast; linarith), min_eq_left (by linarith)]
        · have ht1 : t₁ = t₀ + (k : ℝ) * δ := min_eq_right h
          rw [ht1]; push_cast; ring_nf
      rw [hmin]
      refine hstep t₁ ⟨le_min hu₁.le ?_, min_le_left _ _⟩ ih
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_ge ((T - t₀) / δ)
  have hT_eq : min T (t₀ + (k : ℝ) * δ) = T :=
    min_eq_left (by linarith [(div_le_iff₀ hδ).mp hk])
  intro t ht; refine hind k t ?_; rwa [hT_eq]

theorem eqOn_of_isMildSolution {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {T : ℝ}
    {u₁ u₂ : ℝ → Hdot d σ} (hu₁ : IsMildSolution d σ hσ T u₁)
    (hu₂ : IsMildSolution d σ hσ T u₂) (h0 : u₁ 0 = u₂ 0) :
    Set.EqOn u₁ u₂ (Set.Icc 0 T) := eqOn_of_isMildSolutionOn hu₁ hu₂ h0
theorem IsMildSolutionOn.congr {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u₁ u₂ : ℝ → Hdot d σ} (hu₁ : IsMildSolutionOn d σ hσ t₀ T u₁)
    (h : Set.EqOn u₁ u₂ (Set.Icc t₀ T)) : IsMildSolutionOn d σ hσ t₀ T u₂ := by
  refine isMildSolutionOn_of_duhamel hσ hu₁.le (hu₁.continuousOn.congr h.symm)
    (h ⟨le_rfl, hu₁.le⟩ ▸ hu₁.isDivFree ⟨le_rfl, hu₁.le⟩) fun t ht ↦ ?_
  rw [← h ht, ← h ⟨le_rfl, hu₁.le⟩,
    ← duhamelNSE_congr (by linarith) (h.mono (Set.Icc_subset_Icc_right ht.2))]
  exact hu₁.duhamel ht
theorem IsMildSolutionOn.mono {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T t₁ T₁ : ℝ}
    {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ t₀ T u) (ht₀ : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T₁) (hT₁ : T₁ ≤ T) : IsMildSolutionOn d σ hσ t₁ T₁ u := by
  refine isMildSolutionOn_of_duhamel hσ ht₁ (hu.continuousOn.mono (Set.Icc_subset_Icc ht₀ hT₁))
    (hu.isDivFree ⟨ht₀, ht₁.trans hT₁⟩) fun t ht ↦ ?_
  have ht_full : t ∈ Set.Icc t₀ T := ⟨ht₀.trans ht.1, ht.2.trans hT₁⟩
  rw [hu.duhamel ht_full, duhamelNSE_split _ hu.continuousOn ht₀ ht.1 ht_full.2,
    hu.duhamel ⟨ht₀, ht₁.trans hT₁⟩, map_add, ← heatSemigroup_add (sub_nonneg.mpr ht.1)
      (sub_nonneg.mpr ht₀)]
  simp [sub_add_sub_cancel, add_assoc]
theorem IsMildSolutionOn.comp_add {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {a t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ (a + t₀) (a + T) u) :
    IsMildSolutionOn d σ hσ t₀ T (fun t ↦ u (a + t)) := by
  refine isMildSolutionOn_of_duhamel hσ (by linarith [hu.le])
    (hu.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (hu.isDivFree ⟨le_rfl, hu.le⟩) fun t ht ↦ ?_
  rw [duhamelNSE_comp_add, show t - t₀ = (a + t) - (a + t₀) by ring]
  exact hu.duhamel ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem IsMildSolutionOn.comp_add_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {a t₀ T : ℝ}
    {u : ℝ → Hdot d σ} : IsMildSolutionOn d σ hσ t₀ T (fun t ↦ u (a + t)) ↔
      IsMildSolutionOn d σ hσ (a + t₀) (a + T) u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add⟩
  rw [show t₀ = -a + (a + t₀) by ring, show T = -a + (a + T) by ring] at h
  exact (h.comp_add (a := -a)).congr fun t _ ↦ by simp [add_neg_cancel_left]
theorem isMildSolution_shift_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {T₀ T : ℝ}
    {u : ℝ → Hdot d σ} :
    IsMildSolution d σ hσ (T - T₀) (fun t ↦ u (T₀ + t)) ↔ IsMildSolutionOn d σ hσ T₀ T u := by
  rw [isMildSolution_iff, IsMildSolutionOn.comp_add_iff]; simp
theorem IsMildSolutionOn.trans {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T₁ T₂ : ℝ}
    {u : ℝ → Hdot d σ} (h₁ : IsMildSolutionOn d σ hσ t₀ T₁ u)
    (h₂ : IsMildSolutionOn d σ hσ T₁ T₂ u) : IsMildSolutionOn d σ hσ t₀ T₂ u := by
  have hcont : ContinuousOn u (Set.Icc t₀ T₂) := by
    rw [← Set.Icc_union_Icc_eq_Icc h₁.le h₂.le]
    exact h₁.continuousOn.union_of_isClosed h₂.continuousOn isClosed_Icc isClosed_Icc
  refine isMildSolutionOn_of_duhamel hσ (h₁.le.trans h₂.le) hcont
    (h₁.isDivFree ⟨le_rfl, h₁.le⟩) fun t ht ↦ ?_
  by_cases ht1 : t ≤ T₁; · exact h₁.duhamel ⟨ht.1, ht1⟩
  have hT₁t : T₁ ≤ t := (not_le.mp ht1).le
  rw [h₂.duhamel ⟨hT₁t, ht.2⟩, h₁.duhamel ⟨h₁.le, le_rfl⟩, map_add,
    ← heatSemigroup_add (sub_nonneg.mpr hT₁t) (sub_nonneg.mpr h₁.le),
    duhamelNSE_split _ hcont h₁.le hT₁t ht.2]
  simp [sub_add_sub_cancel, add_assoc]

/-! ### 4. Parabolic Regularity $C^1_{\dot{H}^{\sigma-2}} \cap C^2_{\dot{H}^{\sigma-4}}$ -/

private theorem exists_slope_exp_neg {a t τ : ℝ} (hlt : τ < t) : ∃ ξ ∈ Set.Ioo τ t,
    (τ - t)⁻¹ * (Real.exp (-τ * a) - Real.exp (-t * a)) = -a * Real.exp (-ξ * a) := by
  obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Real.exp (-x * a))
    (fun x ↦ -(a * Real.exp (-x * a))) hlt (Continuous.continuousOn (by fun_prop)) fun x _ ↦ by
      have h1 : HasDerivAt (fun τ ↦ -τ * a) (-a) x := by
        simpa using (hasDerivAt_id x).neg.mul_const a
      convert h1.exp using 1; ring
  have hne1 : τ - t ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hmul : (t - τ) * -(a * Real.exp (-ξ * a)) = Real.exp (-t * a) - Real.exp (-τ * a) := by
    rw [hm, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  refine ⟨ξ, hξ, ?_⟩
  rw [show Real.exp (-τ * a) - Real.exp (-t * a) =
    -((t - τ) * -(a * Real.exp (-ξ * a))) by rw [hmul]; ring]
  field_simp [hne1]; ring
private theorem abs_slope_exp_neg_le {a t τ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hne : τ ≠ t) : |(τ - t)⁻¹ * (Real.exp (-τ * a) - Real.exp (-t * a))| ≤ a := by
  wlog hlt : τ < t generalizing τ t
  · rw [← neg_sub t τ, ← neg_sub (Real.exp (-t * a)) (Real.exp (-τ * a)), inv_neg, neg_mul_neg]
    exact this hτ ht hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  obtain ⟨ξ, hξ, hslope⟩ := exists_slope_exp_neg (a := a) hlt
  rw [hslope, neg_mul, abs_neg, abs_mul, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hτ.trans hξ.1.le)) ha))

theorem hasDerivWithinAt_heatSemigroup_embed {d : ℕ} (s : ℝ) (u₀ : Hdot d (s + 2)) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ Hdot.embed (by linarith : s ≤ s + 2) (heatSemigroup τ u₀))
      (heatSemigroup t (torusLaplacian u₀)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ τ in 𝓝[Set.Ici 0 \ {t}] t, 0 ≤ τ ∧ τ ≠ t :=
    eventually_nhdsWithin_of_forall fun _ hτ ↦ ⟨hτ.1, hτ.2⟩
  let term (τ : ℝ) (n : Fin d → ℤ) : ℝ :=
    ((τ - t)⁻¹ * (Real.exp (-max τ 0 * (freqSq n : ℝ)) -
      Real.exp (-max t 0 * (freqSq n : ℝ))) +
      (freqSq n : ℝ) * Real.exp (-max t 0 * (freqSq n : ℝ))) ^ 2 *
      ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u₀ n‖ ^ 2)
  have hnorm_eq : ∀ τ, ‖slope (fun x ↦ Hdot.embed (by linarith : s ≤ s + 2)
      (heatSemigroup x u₀)) t τ - heatSemigroup t (torusLaplacian u₀)‖ ^ 2 =
      ∑' n, term τ n := fun τ ↦ by
    rw [Hdot.norm_sq_eq_tsum]; congr 1; funext n
    rw [Hdot.fourierCoeff_sub, slope_def_module, Hdot.fourierCoeff_smul, Hdot.fourierCoeff_sub,
      Hdot.fourierCoeff_embed, Hdot.fourierCoeff_embed, fourierCoeff_heatSemigroup,
      fourierCoeff_heatSemigroup, fourierCoeff_heatSemigroup, fourierCoeff_torusLaplacian]
    have hc : (τ - t)⁻¹ • (Real.exp (-max τ 0 * (freqSq n : ℝ)) • Hdot.fourierCoeff u₀ n -
        Real.exp (-max t 0 * (freqSq n : ℝ)) • Hdot.fourierCoeff u₀ n) -
        Real.exp (-max t 0 * (freqSq n : ℝ)) • (-(freqSq n : ℂ) • Hdot.fourierCoeff u₀ n) =
        (((τ - t)⁻¹ * (Real.exp (-max τ 0 * (freqSq n : ℝ)) -
          Real.exp (-max t 0 * (freqSq n : ℝ))) +
          (freqSq n : ℝ) * Real.exp (-max t 0 * (freqSq n : ℝ)))) • Hdot.fourierCoeff u₀ n := by
      ext i; simp [Complex.real_smul]; ring
    rw [hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; dsimp [term]; ring
  have hsq : Tendsto (fun τ ↦ ∑' n, term τ n) (𝓝[Set.Ici 0 \ {t}] t) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∑' _ : Fin d → ℤ, (0 : ℝ) by simp]
    refine tendsto_tsum_of_dominated_convergence (f := term)
      ((Hdot.summable_fourierCoeff u₀).mul_left 4) (fun n ↦ ?_)
      (hev.mono fun τ ⟨hτ0, hτne⟩ n ↦ ?_)
    · have hd : HasDerivAt (fun x ↦ Real.exp (-x * (freqSq n : ℝ)))
          (-(freqSq n : ℝ) * Real.exp (-t * (freqSq n : ℝ))) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).neg.mul_const (freqSq n : ℝ)).exp
      have hlim := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (s := Set.Ici 0 \ {t}) t fun _ hx ↦ hx.2)).add_const
        ((freqSq n : ℝ) * Real.exp (-t * (freqSq n : ℝ)))
      simp only [neg_mul, neg_add_cancel] at hlim
      have hcon : Tendsto (fun τ ↦ ((τ - t)⁻¹ * (Real.exp (-max τ 0 * (freqSq n : ℝ)) -
          Real.exp (-max t 0 * (freqSq n : ℝ))) +
          (freqSq n : ℝ) * Real.exp (-max t 0 * (freqSq n : ℝ))))
          (𝓝[Set.Ici 0 \ {t}] t) (𝓝 0) :=
        hlim.congr' (hev.mono fun τ ⟨hτ0, _⟩ ↦ by
          simp [slope, max_eq_left hτ0, max_eq_left ht, smul_eq_mul])
      simpa [term] using (hcon.pow 2).mul_const ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u₀ n‖ ^ 2)
    · dsimp [term]; rw [abs_of_nonneg (by positivity), max_eq_left hτ0, max_eq_left ht]
      by_cases hn : n = 0; · subst hn; simp
      have ha : (0 : ℝ) < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
      have hpow : (freqSq n : ℝ) ^ (s + 2) = (freqSq n : ℝ) ^ s * (freqSq n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (freqSq n : ℝ) 2, ← Real.rpow_add ha]; norm_num
      have hmvt : |(τ - t)⁻¹ * (Real.exp (-τ * (freqSq n : ℝ)) - Real.exp (-t * (freqSq n : ℝ))) +
          (freqSq n : ℝ) * Real.exp (-t * (freqSq n : ℝ))| ≤ 2 * (freqSq n : ℝ) := by
        have h1 := abs_slope_exp_neg_le ha.le ht hτ0 hτne
        have h2 : |(freqSq n : ℝ) * Real.exp (-t * (freqSq n : ℝ))| ≤ (freqSq n : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr (by nlinarith))
        exact (abs_add_le _ _).trans (by linarith)
      have hsq_le := pow_le_pow_left₀ (abs_nonneg _) hmvt 2; rw [sq_abs] at hsq_le
      calc _ ≤ (2 * (freqSq n : ℝ)) ^ 2 * ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u₀ n‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
        _ = 4 * ((freqSq n : ℝ) ^ (s + 2) * ‖Hdot.fourierCoeff u₀ n‖ ^ 2) := by rw [hpow]; ring
  have hsqrt : Tendsto (fun τ ↦ Real.sqrt (∑' n, term τ n)) (𝓝[Set.Ici 0 \ {t}] t) (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
  exact hsqrt.congr fun τ ↦ by rw [← hnorm_eq τ, Real.sqrt_sq (norm_nonneg _)]

private theorem norm_heatSemigroup_slope_sub_laplacian_le {d : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    (y : Hdot d (s + 2)) :
    ‖h⁻¹ • (Hdot.embed (by linarith : s ≤ s + 2) (heatSemigroup h y) -
      Hdot.embed (by linarith : s ≤ s + 2) y) - torusLaplacian y‖ ≤ ‖y‖ := by
  have hsq : ‖h⁻¹ • (Hdot.embed (by linarith : s ≤ s + 2) (heatSemigroup h y) -
      Hdot.embed (by linarith : s ≤ s + 2) y) - torusLaplacian y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [Hdot.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum y]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (Hdot.summable_fourierCoeff _)
      (Hdot.summable_fourierCoeff y)
    by_cases hn : n = 0; · subst hn; simp
    have ha : (0 : ℝ) < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    have hpow : (freqSq n : ℝ) ^ (s + 2) = (freqSq n : ℝ) ^ s * (freqSq n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (freqSq n : ℝ) 2, ← Real.rpow_add ha]; norm_num
    obtain ⟨ξ, hξ, hm⟩ := exists_slope_exp_neg (a := (freqSq n : ℝ)) hh
    have hslope : h⁻¹ * (Real.exp (-h * (freqSq n : ℝ)) - 1) =
        -(freqSq n : ℝ) * Real.exp (-ξ * (freqSq n : ℝ)) := by
      rw [← hm]; simp only [neg_zero, zero_mul, Real.exp_zero, zero_sub, inv_neg]; ring
    have hcoeff : Hdot.fourierCoeff (h⁻¹ • (Hdot.embed (by linarith : s ≤ s + 2)
        (heatSemigroup h y) - Hdot.embed (by linarith : s ≤ s + 2) y) - torusLaplacian y) n =
        ((freqSq n : ℝ) * (1 - Real.exp (-ξ * (freqSq n : ℝ)))) • Hdot.fourierCoeff y n := by
      rw [Hdot.fourierCoeff_sub, Hdot.fourierCoeff_smul, Hdot.fourierCoeff_sub,
        Hdot.fourierCoeff_embed, Hdot.fourierCoeff_embed,
        fourierCoeff_heatSemigroup_of_nonneg hh.le, fourierCoeff_torusLaplacian]
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      have hc' : (↑(h⁻¹) : ℂ) * (Real.exp (-h * (freqSq n : ℝ)) - 1) =
          -(freqSq n : ℝ) * Real.exp (-ξ * (freqSq n : ℝ)) := by exact_mod_cast hslope
      linear_combination (Hdot.fourierCoeff y n).ofLp i * hc'
    have hexp1 : Real.exp (-ξ * (freqSq n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hξ.1.le) ha.le)
    have hle1 : (1 - Real.exp (-ξ * (freqSq n : ℝ))) ^ 2 ≤ 1 := by
      have := Real.exp_pos (-ξ * (freqSq n : ℝ)); nlinarith
    rw [hcoeff, norm_smul, Real.norm_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hexp1)),
      mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
    calc (freqSq n : ℝ) ^ s * (freqSq n : ℝ) ^ 2 * (1 - Real.exp (-ξ * (freqSq n : ℝ))) ^ 2 *
          ‖Hdot.fourierCoeff y n‖ ^ 2
        ≤ (freqSq n : ℝ) ^ s * (freqSq n : ℝ) ^ 2 * 1 * ‖Hdot.fourierCoeff y n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (by positivity)) (sq_nonneg _)
      _ = (freqSq n : ℝ) ^ (s + 2) * ‖Hdot.fourierCoeff y n‖ ^ 2 := by rw [hpow]; ring
  nlinarith [norm_nonneg (h⁻¹ • (Hdot.embed (by linarith : s ≤ s + 2) (heatSemigroup h y) -
    Hdot.embed (by linarith : s ≤ s + 2) y) - torusLaplacian y), norm_nonneg y]

private theorem duhamelNSE_slope_norm_lt {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T))
    (ht : t ∈ Set.Icc t₀ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b, a ∈ Set.Icc t₀ T → b ∈ Set.Icc t₀ T → a < b → t ∈ Set.Icc a b →
      b - a < δ → ‖(b - a)⁻¹ • Hdot.embed (by linarith : σ - 2 ≤ σ)
        (duhamelNSE hσ u a b) - Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u t))‖ <
        ε := by
  let E := Hdot.embed (d := d) (by linarith : σ - 2 ≤ σ)
  let f₂ : ℝ → Hdot d (σ - 2) := fun r ↦ Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u r))
  obtain ⟨δ₁, hδ₁, hhs⟩ := Metric.continuousAt_iff.mp
    ((continuous_heatSemigroup_apply (f₂ t)).continuousAt (x := 0)) (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hf₂⟩ := Metric.continuousOn_iff.mp
    (((Hdot.embed (by linarith : σ - 2 ≤ σ - 1)).continuous.comp
      (continuous_nseBOn hσ)).comp_continuousOn hu) t ht (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a b ha hb hab htab hlen ↦ ?_⟩
  have hint_ab :=
    (integrableOn_duhamelNSEIntegrand hσ hu hb).mono_set (Set.Ioc_subset_Ioc_left ha.1)
  have h1 : E (duhamelNSE hσ u a b) = ∫ r in Set.Ioc a b, E (duhamelNSEIntegrand hσ u b r) := by
    rw [duhamelNSE_def]; exact (E.integral_comp_comm hint_ab).symm
  have hconst : (b - a) • f₂ t = ∫ _ in Set.Ioc a b, f₂ t := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le]
  have hdiff : (b - a)⁻¹ • E (duhamelNSE hσ u a b) - f₂ t =
      (b - a)⁻¹ • ∫ r in Set.Ioc a b, (E (duhamelNSEIntegrand hσ u b r) - f₂ t) := by
    rw [h1, integral_sub (E.integrable_comp hint_ab)
      (integrableOn_const measure_Ioc_lt_top.ne eNorm_ne_top), smul_sub, ← hconst, smul_smul,
      inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)]
  have hbd : ∀ r ∈ Set.Ioo a b, ‖E (duhamelNSEIntegrand hσ u b r) - f₂ t‖ ≤ 2 * ε / 3 :=
    fun r hr ↦ by
    rw [duhamelNSEIntegrand_of_lt hσ u hr.2, embed_heatSemigroupTo,
      embed_heatSemigroupTo_eq_heatSemigroup (by linarith : σ - 2 ≤ σ - 1) (sub_pos.mpr hr.2)]
    have he1 : ‖heatSemigroup (b - r) (f₂ r) - heatSemigroup (b - r) (f₂ t)‖ < ε / 3 := by
      rw [← map_sub]
      have h3 := hf₂ r ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩ (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) (by linarith [htab.2, hr.1]),
          lt_of_lt_of_le (by linarith [htab.1, hr.2]) (min_le_right _ _)⟩)
      rw [dist_eq_norm] at h3; exact (norm_heatSemigroup_le (b - r) _).trans_lt h3
    have he2 : ‖heatSemigroup (b - r) (f₂ t) - f₂ t‖ < ε / 3 := by
      have h4 := hhs (x := b - r) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hr.2)]
        exact lt_of_lt_of_le (by linarith [hr.1]) (min_le_left _ _))
      simpa [dist_eq_norm] using h4
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_lt_add he1 he2).le.trans_eq (by ring))
  have hcongr : volume.restrict (Set.Ioo a b) = volume.restrict (Set.Ioc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hle_int := (norm_integral_le_integral_norm _).trans (setIntegral_mono_ae_restrict
    ((E.integrable_comp hint_ab).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).norm
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hcongr ▸ ae_restrict_of_forall_mem measurableSet_Ioo hbd))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul] at hle_int
  calc (b - a)⁻¹ * ‖∫ r in Set.Ioc a b, _‖ ≤ (b - a)⁻¹ * ((b - a) * (2 * ε / 3)) :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (sub_pos.mpr hab).le)
    _ = 2 * ε / 3 := by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]
    _ < ε := by linarith

private theorem norm_add₄_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private theorem heatSemigroup_slope_tendsto_zero {d : ℕ} {σ : ℝ} (v : Hdot d σ) {t : ℝ}
    {s : Set ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[s] t) (𝓝[Set.Ici 0 \ {0}] 0)) :
    Tendsto (fun τ ↦ (g τ)⁻¹ • (Hdot.embed (by linarith : σ - 2 ≤ σ) (heatSemigroup (g τ) v) -
        Hdot.embed (by linarith : σ - 2 ≤ σ) v) - torusLaplacianTo σ (σ - 2) (by linarith) v)
      (𝓝[s] t) (𝓝 0) := by
  have hheat0 := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_heatSemigroup_embed (σ - 2)
      (Hdot.embed (by linarith : σ - 2 + 2 ≤ σ) v) le_rfl)
  have hcomp := (tendsto_iff_norm_sub_tendsto_zero.mp hheat0).comp hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [slope, torusLaplacianTo_def, embed_embed, sub_zero, Function.comp_def] using hcomp

private theorem hasDerivWithinAt_duhamelNSE_embed_left {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T))
    (ht : t ∈ Set.Icc t₀ T) :
    Tendsto (fun τ ↦ ‖slope (fun x ↦ Hdot.embed (by linarith : σ - 2 ≤ σ) (duhamelNSE hσ u t₀ x))
        t τ - (torusLaplacianTo σ (σ - 2) (by linarith) (duhamelNSE hσ u t₀ t) +
          Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u t)))‖)
      (𝓝[Set.Ico t₀ t] t) (𝓝 0) := by
  let E : Hdot d σ →L[ℝ] Hdot d (σ - 2) := Hdot.embed (by linarith : σ - 2 ≤ σ)
  let L : Hdot d σ →L[ℝ] Hdot d (σ - 2) := torusLaplacianTo σ (σ - 2) (by linarith)
  let f₂ : Hdot d (σ - 2) := Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u t))
  have hw_cont : ContinuousOn (duhamelNSE hσ u t₀) (Set.Icc t₀ T) := continuousOn_duhamelNSE hσ hu
  have hsub_lim : Tendsto (fun τ : ℝ ↦ t - τ) (𝓝[Set.Ico t₀ t] t) (𝓝 0) := by
    have h : Tendsto (fun τ : ℝ ↦ t - τ) (𝓝[Set.Ico t₀ t] t) (𝓝 (t - t)) :=
      ((continuousWithinAt_const (b := t)).sub continuousWithinAt_id).tendsto
    rwa [sub_self] at h
  have h0' := heatSemigroup_slope_tendsto_zero (duhamelNSE hσ u t₀ t) (tendsto_nhdsWithin_iff.mpr
    ⟨hsub_lim, eventually_nhdsWithin_of_forall fun τ hτ ↦
      ⟨sub_nonneg.mpr hτ.2.le, sub_ne_zero.mpr hτ.2.ne'⟩⟩)
  have hdiff_w : Tendsto (fun τ ↦ ‖duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t‖)
      (𝓝[Set.Ico t₀ t] t) (𝓝 0) :=
    tendsto_norm_zero.comp (tendsto_sub_nhds_zero_iff.mpr ((hw_cont t ht).mono_left
      (nhdsWithin_mono t (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))))
  have hL_diff : Tendsto (fun τ ↦ ‖L (duhamelNSE hσ u t₀ τ) - L (duhamelNSE hσ u t₀ t)‖)
      (𝓝[Set.Ico t₀ t] t) (𝓝 0) :=
    tendsto_norm_zero.comp (tendsto_sub_nhds_zero_iff.mpr
      ((L.continuous.continuousAt.comp_continuousWithinAt (hw_cont t ht)).mono_left
        (nhdsWithin_mono t (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))))
  have htail_L : Tendsto (fun τ ↦ ‖(t - τ)⁻¹ • E (duhamelNSE hσ u τ t) - f₂‖)
      (𝓝[Set.Ico t₀ t] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := duhamelNSE_slope_norm_lt hσ hu ht hε
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun τ ⟨hdist, hτ⟩ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2), neg_sub] at hdist
    dsimp only [Set.mem_ofPred_eq]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hbd τ t ⟨hτ.1, hτ.2.le.trans ht.2⟩ ht hτ.2 ⟨hτ.2.le, le_rfl⟩ hdist
  have hzero : Tendsto (fun τ ↦
      ‖(t - τ)⁻¹ • (E (heatSemigroup (t - τ) (duhamelNSE hσ u t₀ t)) -
          E (duhamelNSE hσ u t₀ t)) - L (duhamelNSE hσ u t₀ t)‖ +
        ‖duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t‖ +
        ‖L (duhamelNSE hσ u t₀ τ) - L (duhamelNSE hσ u t₀ t)‖ +
        ‖(t - τ)⁻¹ • E (duhamelNSE hσ u τ t) - f₂‖) (𝓝[Set.Ico t₀ t] t) (𝓝 0) := by
    simpa [E, L] using (((tendsto_norm_zero.comp h0').add hdiff_w).add hL_diff).add htail_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
  have heq : slope (fun x ↦ E (duhamelNSE hσ u t₀ x)) t τ - (L (duhamelNSE hσ u t₀ t) + f₂) =
      ((t - τ)⁻¹ • (E (heatSemigroup (t - τ) (duhamelNSE hσ u t₀ t)) -
          E (duhamelNSE hσ u t₀ t)) - L (duhamelNSE hσ u t₀ t)) +
        ((t - τ)⁻¹ • (E (heatSemigroup (t - τ) (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)) -
            E (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)) -
          L (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)) +
        (L (duhamelNSE hσ u t₀ τ) - L (duhamelNSE hσ u t₀ t)) +
        ((t - τ)⁻¹ • E (duhamelNSE hσ u τ t) - f₂) := by
    have hsplit_eq : heatSemigroup (t - τ) (duhamelNSE hσ u t₀ t) +
        heatSemigroup (t - τ) (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t) =
        heatSemigroup (t - τ) (duhamelNSE hσ u t₀ τ) := by rw [← map_add, add_sub_cancel]
    have hadd : E (heatSemigroup (t - τ) (duhamelNSE hσ u t₀ τ)) + E (duhamelNSE hσ u τ t) =
        E (duhamelNSE hσ u t₀ t) := by
      rw [← map_add, ← duhamelNSE_split hσ hu hτ.1 hτ.2.le ht.2]
    rw [slope_def_module, ← neg_sub t τ, inv_neg, neg_smul, ← smul_neg, neg_sub]
    symm
    calc _ = (t - τ)⁻¹ • (E (heatSemigroup (t - τ) (duhamelNSE hσ u t₀ t) +
            heatSemigroup (t - τ) (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)) -
            E (duhamelNSE hσ u t₀ t + (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)) +
            E (duhamelNSE hσ u τ t)) - L (duhamelNSE hσ u t₀ t) - f₂ := by
          simp only [map_add, map_sub, smul_add, smul_sub]; abel
      _ = (t - τ)⁻¹ • (E (duhamelNSE hσ u t₀ t) - E (duhamelNSE hσ u t₀ τ)) -
            (L (duhamelNSE hσ u t₀ t) + f₂) := by
          rw [hsplit_eq, add_sub_cancel, sub_add_eq_add_sub, hadd]; abel
  have hT : ‖(t - τ)⁻¹ • (E (heatSemigroup (t - τ) (duhamelNSE hσ u t₀ τ -
        duhamelNSE hσ u t₀ t)) - E (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)) -
      L (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t)‖ ≤
      ‖duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t‖ := by
    have hnb := norm_heatSemigroup_slope_sub_laplacian_le (σ - 2) (sub_pos.mpr hτ.2)
      (Hdot.embed (by linarith : σ - 2 + 2 ≤ σ) (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t))
    simpa [E, L, torusLaplacianTo_def, embed_embed] using
      hnb.trans (Hdot.norm_embed_le _ (duhamelNSE hσ u t₀ τ - duhamelNSE hσ u t₀ t))
  exact (congrArg norm heq).trans_le ((norm_add₄_le _ _ _ _).trans (by linarith [hT]))

private theorem hasDerivWithinAt_duhamelNSE_embed_right {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T))
    (ht : t ∈ Set.Icc t₀ T) :
    Tendsto (fun τ ↦ ‖slope (fun x ↦ Hdot.embed (by linarith : σ - 2 ≤ σ) (duhamelNSE hσ u t₀ x))
        t τ - (torusLaplacianTo σ (σ - 2) (by linarith) (duhamelNSE hσ u t₀ t) +
          Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u t)))‖)
      (𝓝[Set.Ioc t T] t) (𝓝 0) := by
  let E : Hdot d σ →L[ℝ] Hdot d (σ - 2) := Hdot.embed (by linarith : σ - 2 ≤ σ)
  let L : Hdot d σ →L[ℝ] Hdot d (σ - 2) := torusLaplacianTo σ (σ - 2) (by linarith)
  let f₂ : Hdot d (σ - 2) := Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u t))
  have hsub_lim : Tendsto (fun τ : ℝ ↦ τ - t) (𝓝[Set.Ioc t T] t) (𝓝 0) := by
    have h : Tendsto (fun τ : ℝ ↦ τ - t) (𝓝[Set.Ioc t T] t) (𝓝 (t - t)) :=
      (continuousWithinAt_id.sub (continuousWithinAt_const (b := t))).tendsto
    rwa [sub_self] at h
  have h0' := heatSemigroup_slope_tendsto_zero (duhamelNSE hσ u t₀ t) (tendsto_nhdsWithin_iff.mpr
    ⟨hsub_lim, eventually_nhdsWithin_of_forall fun τ hτ ↦
      ⟨sub_nonneg.mpr hτ.1.le, sub_ne_zero.mpr hτ.1.ne'⟩⟩)
  have htail_R : Tendsto (fun τ ↦ ‖(τ - t)⁻¹ • E (duhamelNSE hσ u t τ) - f₂‖)
      (𝓝[Set.Ioc t T] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := duhamelNSE_slope_norm_lt hσ hu ht hε
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun τ ⟨hdist, hτ⟩ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)] at hdist
    dsimp only [Set.mem_ofPred_eq]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hbd t τ ht ⟨ht.1.trans hτ.1.le, hτ.2⟩ hτ.1 ⟨le_rfl, hτ.1.le⟩ hdist
  have hzero : Tendsto (fun τ ↦
      ‖(τ - t)⁻¹ • (E (heatSemigroup (τ - t) (duhamelNSE hσ u t₀ t)) -
          E (duhamelNSE hσ u t₀ t)) - L (duhamelNSE hσ u t₀ t)‖ +
        ‖(τ - t)⁻¹ • E (duhamelNSE hσ u t τ) - f₂‖) (𝓝[Set.Ioc t T] t) (𝓝 0) := by
    simpa [E, L] using (tendsto_norm_zero.comp h0').add htail_R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
  have heq : slope (fun x ↦ E (duhamelNSE hσ u t₀ x)) t τ - (L (duhamelNSE hσ u t₀ t) + f₂) =
      ((τ - t)⁻¹ • (E (heatSemigroup (τ - t) (duhamelNSE hσ u t₀ t)) -
          E (duhamelNSE hσ u t₀ t)) - L (duhamelNSE hσ u t₀ t)) +
        ((τ - t)⁻¹ • E (duhamelNSE hσ u t τ) - f₂) := by
    rw [slope_def_module, duhamelNSE_split hσ hu ht.1 hτ.1.le hτ.2, map_add]
    simp only [smul_add, smul_sub]; abel
  exact (congrArg norm heq).trans_le (norm_add_le _ _)

theorem hasDerivWithinAt_duhamelNSE_embed {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u : ℝ → Hdot d σ} {t₀ T t : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T))
    (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun τ ↦ Hdot.embed (by linarith : σ - 2 ≤ σ) (duhamelNSE hσ u t₀ τ))
      (torusLaplacianTo σ (σ - 2) (by linarith) (duhamelNSE hσ u t₀ t) +
        Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn hσ (u t)))
      (Set.Icc t₀ T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsplit : Set.Icc t₀ T \ {t} = Set.Ico t₀ t ∪ Set.Ioc t T := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_Ico, Set.mem_Ioc]
    exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans ht.2⟩, h2.ne⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1.le, h2⟩, h1.ne'⟩)⟩
  rw [hsplit, nhdsWithin_union, tendsto_sup]
  exact ⟨hasDerivWithinAt_duhamelNSE_embed_left hσ hu ht,
    hasDerivWithinAt_duhamelNSE_embed_right hσ hu ht⟩

theorem hasDerivWithinAt_isMildSolutionOn {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ t₀ T u) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun τ ↦ Hdot.embed (by linarith : σ - 2 ≤ σ) (u τ))
      (torusLaplacianTo σ (σ - 2) (by linarith) (u t) +
        Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u t)))
      (Set.Icc t₀ T) t := by
  have hid : HasDerivWithinAt (fun τ : ℝ ↦ τ - t₀) 1 (Set.Icc t₀ T) t := by
    simpa using (hasDerivWithinAt_id t (Set.Icc t₀ T)).sub_const t₀
  have h1 : HasDerivWithinAt (fun τ ↦ Hdot.embed (by linarith : σ - 2 ≤ σ)
      (heatSemigroup (τ - t₀) (u t₀)))
      (heatSemigroup (t - t₀) (torusLaplacianTo σ (σ - 2) (by linarith) (u t₀)))
      (Set.Icc t₀ T) t := by
    have hh := (hasDerivWithinAt_heatSemigroup_embed (σ - 2)
      (Hdot.embed (by linarith : σ - 2 + 2 ≤ σ) (u t₀)) (sub_nonneg.mpr ht.1)).scomp t hid
      (fun _ hx ↦ Set.mem_Ici.mpr (sub_nonneg.mpr hx.1))
    simpa [Function.comp_def, torusLaplacianTo_def, embed_embed, one_smul] using hh
  have hsum := h1.add (hasDerivWithinAt_duhamelNSE_embed (by linarith) hu.continuousOn ht)
  have hval : torusLaplacianTo σ (σ - 2) (by linarith) (u t) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u t)) =
      heatSemigroup (t - t₀) (torusLaplacianTo σ (σ - 2) (by linarith) (u t₀)) +
      (torusLaplacianTo σ (σ - 2) (by linarith) (duhamelNSE (by linarith) u t₀ t) +
        Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u t))) := by
    rw [hu.duhamel ht, map_add, torusLaplacianTo_heatSemigroup]; abel
  rw [hval]
  exact hsum.congr (fun τ hτ ↦ by rw [hu.duhamel hτ, map_add]; rfl)
    (by rw [hu.duhamel ht, map_add]; rfl)

theorem continuousOn_deriv_isMildSolutionOn {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ}
    {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ t₀ T u) :
    ContinuousOn (fun t ↦ torusLaplacianTo σ (σ - 2) (by linarith) (u t) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u t))) (Set.Icc t₀ T) :=
  ((torusLaplacianTo σ (σ - 2) _).continuous.comp_continuousOn hu.continuousOn).add
    (((Hdot.embed _).continuous.comp (continuous_nseBOn _)).comp_continuousOn hu.continuousOn)

/-- Second-derivative bilinear nonlinearity
$B(u', u) + B(u, u') \in \dot{H}^{\sigma - 3}(\mathbb{T}^d)$ for $u \in \dot{H}^\sigma$ and
$u' \in \dot{H}^{\sigma - 2}$. -/
def secondDerivNonlin {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 3 < σ) (u : Hdot d σ)
    (u' : Hdot d (σ - 2)) : Hdot d (σ - 3) :=
  nseB (by linarith : (d : ℝ) / 2 < σ - 3) (Hdot.embed (by linarith : σ - 3 ≤ σ - 2) u')
    (Hdot.embed (by linarith : σ - 3 + 1 ≤ σ) u) +
  nseB (by linarith : (d : ℝ) / 2 < σ - 3) (Hdot.embed (by linarith : σ - 3 ≤ σ) u)
    (Hdot.embed (by linarith : σ - 3 + 1 ≤ σ - 2) u')
theorem secondDerivNonlin_def {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 3 < σ) (u : Hdot d σ)
    (u' : Hdot d (σ - 2)) : secondDerivNonlin hσ u u' =
      nseB (by linarith : (d : ℝ) / 2 < σ - 3) (Hdot.embed (by linarith : σ - 3 ≤ σ - 2) u')
        (Hdot.embed (by linarith : σ - 3 + 1 ≤ σ) u) +
      nseB (by linarith : (d : ℝ) / 2 < σ - 3) (Hdot.embed (by linarith : σ - 3 ≤ σ) u)
        (Hdot.embed (by linarith : σ - 3 + 1 ≤ σ - 2) u') := by rfl
@[simp] theorem isDivFree_secondDerivNonlin {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 3 < σ)
    (u : Hdot d σ) (u' : Hdot d (σ - 2)) : IsDivFree (secondDerivNonlin hσ u u') := by
  rw [secondDerivNonlin_def, ← mem_hdotDiv_iff]
  exact (HdotDiv d (σ - 3)).add_mem (mem_hdotDiv_iff.mpr (isDivFree_nseB _ _ _))
    (mem_hdotDiv_iff.mpr (isDivFree_nseB _ _ _))

theorem hasDerivWithinAt_deriv_isMildSolutionOn {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {t₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ t₀ T u) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ T) :
    let u' := fun τ ↦ torusLaplacianTo σ (σ - 2) (by linarith) (u τ) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u τ))
    HasDerivWithinAt (fun τ ↦ Hdot.embed (by linarith : σ - 4 ≤ σ - 2) (u' τ))
      (torusLaplacianTo (σ - 2) (σ - 4) (by linarith) (u' t) +
        Hdot.embed (by linarith : σ - 4 ≤ σ - 3) (secondDerivNonlin (by linarith) (u t) (u' t)))
      (Set.Icc t₀ T) t := by
  intro u'; have hσ4 : (d : ℝ) / 2 < σ - 4 := by linarith
  have hu₂ := hasDerivWithinAt_isMildSolutionOn hu ht
  let L := torusLaplacianTo (d := d) (σ - 2) (σ - 4) (by linarith)
  let B := nseBCLM (d := d) hσ4
  let E₀ := Hdot.embed (d := d) (by linarith : σ - 4 ≤ σ - 2)
  let E₁ := Hdot.embed (d := d) (by linarith : σ - 4 + 1 ≤ σ - 2)
  have hL := L.hasFDerivAt.comp_hasDerivWithinAt t hu₂
  have hB := ((B.comp E₀).hasFDerivAt.comp_hasDerivWithinAt t hu₂).clm_apply
    (E₁.hasFDerivAt.comp_hasDerivWithinAt t hu₂)
  have hfc_eq : ∀ τ, Hdot.embed (by linarith : σ - 4 ≤ σ - 2) (u' τ) =
      L (Hdot.embed (by linarith : σ - 2 ≤ σ) (u τ)) +
        (B.comp E₀) (Hdot.embed (by linarith : σ - 2 ≤ σ) (u τ))
          (E₁ (Hdot.embed (by linarith : σ - 2 ≤ σ) (u τ))) := fun τ ↦ by
    dsimp [u', L, B, E₀, E₁]
    rw [map_add, embed_embed, embed_nseBOn (by linarith) hσ4 (by linarith)]
    congr 1; · exact Hdot.ext_fourierCoeff fun _ ↦ by simp
    · simp only [nseBCLM_apply]
      exact congrArg₂ (nseB _) (Hdot.ext_fourierCoeff fun _ ↦ by simp)
        (Hdot.ext_fourierCoeff fun _ ↦ by simp)
  refine ((hL.add hB).congr (fun τ _ ↦ hfc_eq τ) (hfc_eq t)).congr_deriv ?_
  dsimp [u', L, B, E₀, E₁]; congr 1
  conv_rhs =>
    rw [secondDerivNonlin_def, map_add, embed_nseB (by linarith : σ - 4 ≤ σ - 3) hσ4,
      embed_nseB (by linarith : σ - 4 ≤ σ - 3) hσ4]
  simp only [nseBCLM_apply]
  congr 1 <;> exact congrArg₂ (nseB _) (Hdot.ext_fourierCoeff fun _ ↦ by simp)
    (Hdot.ext_fourierCoeff fun _ ↦ by simp)

theorem continuousOn_second_deriv_isMildSolutionOn {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {t₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ t₀ T u) :
    let u' := fun τ ↦ torusLaplacianTo σ (σ - 2) (by linarith) (u τ) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u τ))
    ContinuousOn (fun t ↦ torusLaplacianTo (σ - 2) (σ - 4) (by linarith) (u' t) +
      Hdot.embed (by linarith : σ - 4 ≤ σ - 3)
        (secondDerivNonlin (by linarith) (u t) (u' t))) (Set.Icc t₀ T) := by
  intro u'; have hu' := continuousOn_deriv_isMildSolutionOn hu
  let B := nseBCLM (d := d) (by linarith : (d : ℝ) / 2 < σ - 3)
  refine ((torusLaplacianTo _ _ _).continuous.comp_continuousOn hu').add
    ((Hdot.embed _).continuous.comp_continuousOn ?_)
  simp_rw [secondDerivNonlin_def]
  exact (((B.comp (Hdot.embed (by linarith : σ - 3 ≤ σ - 2))).continuous.comp_continuousOn
    hu').clm_apply ((Hdot.embed (by linarith : σ - 3 + 1 ≤ σ)).continuous.comp_continuousOn
    hu.continuousOn)).add (((B.comp
    (Hdot.embed (by linarith : σ - 3 ≤ σ))).continuous.comp_continuousOn hu.continuousOn).clm_apply
    ((Hdot.embed (by linarith : σ - 3 + 1 ≤ σ - 2)).continuous.comp_continuousOn hu'))

theorem hasDerivWithinAt_projShellTo_isMildSolutionOn {d : ℕ} {σ : ℝ}
    {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ} {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ t₀ T u) (s : ℝ) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun τ ↦ projShellTo σ s j (u τ))
      (-(j : ℝ) • projShellTo σ s j (u t) +
        projShellTo (σ - 1) s j (nseBOn (by linarith) (u t))) (Set.Icc t₀ T) t := by
  convert ((projShellTo (d := d) (σ - 2) s j).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_isMildSolutionOn hu ht)).congr
    (f₁ := fun τ ↦ projShellTo σ s j (u τ))
    (fun τ _ ↦ Hdot.ext_fourierCoeff fun _ ↦ by simp)
    (Hdot.ext_fourierCoeff fun _ ↦ by simp) using 1
  rw [map_add, projShellTo_torusLaplacianTo]; congr 1; exact Hdot.ext_fourierCoeff fun _ ↦ by simp

theorem hasDerivWithinAt_projShellTo_deriv_isMildSolutionOn {d : ℕ} {σ : ℝ}
    {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ} {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ t₀ T u) (s : ℝ) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    let u' := fun τ ↦ torusLaplacianTo σ (σ - 2) (by linarith) (u τ) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u τ))
    HasDerivWithinAt (fun τ ↦ -(j : ℝ) • projShellTo σ s j (u τ) +
        projShellTo (σ - 1) s j (nseBOn (by linarith) (u τ)))
      ((j : ℝ) ^ 2 • projShellTo σ s j (u t) -
        (j : ℝ) • projShellTo (σ - 1) s j (nseBOn (by linarith) (u t)) +
        projShellTo (σ - 3) s j (secondDerivNonlin (by linarith) (u t) (u' t)))
      (Set.Icc t₀ T) t := by
  intro u'
  have heq : ∀ τ, -(j : ℝ) • projShellTo σ s j (u τ) +
      projShellTo (σ - 1) s j (nseBOn (by linarith) (u τ)) =
      projShellTo (σ - 4) s j (Hdot.embed (by linarith : σ - 4 ≤ σ - 2) (u' τ)) := fun τ ↦
    Hdot.ext_fourierCoeff fun n ↦ by
      simp only [u', map_add, Hdot.fourierCoeff_add, Hdot.fourierCoeff_smul,
        fourierCoeff_projShellTo, fourierCoeff_torusLaplacianTo, Hdot.fourierCoeff_embed]
      split_ifs with hn; exacts [by subst hn; ext i; simp [Complex.real_smul], by simp]
  refine (((projShellTo (d := d) (σ - 4) s j).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_deriv_isMildSolutionOn hu ht)).congr
    (fun τ _ ↦ heq τ) (heq t)).congr_deriv ?_
  refine Hdot.ext_fourierCoeff fun n ↦ ?_
  simp only [u', map_add, Hdot.fourierCoeff_add, Hdot.fourierCoeff_sub, Hdot.fourierCoeff_smul,
    fourierCoeff_projShellTo, fourierCoeff_torusLaplacianTo, Hdot.fourierCoeff_embed]
  split_ifs with hn
  · subst hn; ext i; by_cases hz : n = 0; · simp [hz]
    · simp [hz, Complex.real_smul]; ring
  · simp

theorem hasDerivWithinAt_projShell_isMildSolutionOn {d : ℕ} {σ : ℝ}
    {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ} {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ t₀ T u) {s : ℝ} (hs : s ≤ σ - 1) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun τ ↦ projShell j (Hdot.embed (by linarith : s ≤ σ) (u τ)))
      (-(j : ℝ) • projShell j (Hdot.embed (by linarith : s ≤ σ) (u t)) +
        projShell j (Hdot.embed hs (nseBOn (by linarith) (u t)))) (Set.Icc t₀ T) t := by
  refine ((hasDerivWithinAt_projShellTo_isMildSolutionOn hu s j ht).congr
    (fun τ _ ↦ projShell_embed_eq_projShellTo _ j _)
    (projShell_embed_eq_projShellTo _ j _)).congr_deriv ?_
  simp only [projShell_embed_eq_projShellTo]

theorem hasDerivWithinAt_projShell_deriv_isMildSolutionOn {d : ℕ} {σ : ℝ}
    {hσ : (d : ℝ) / 2 + 6 < σ} {t₀ T : ℝ} {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ t₀ T u) {s : ℝ} (hs : s ≤ σ - 3) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ T) :
    let u' := fun τ ↦ torusLaplacianTo σ (σ - 2) (by linarith) (u τ) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u τ))
    HasDerivWithinAt (fun τ ↦ -(j : ℝ) • projShell j (Hdot.embed (by linarith : s ≤ σ) (u τ)) +
        projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u τ))))
      ((j : ℝ) ^ 2 • projShell j (Hdot.embed (by linarith : s ≤ σ) (u t)) -
        (j : ℝ) • projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u t))) +
        projShell j (Hdot.embed hs (secondDerivNonlin (by linarith) (u t) (u' t))))
      (Set.Icc t₀ T) t := by
  intro u'
  refine ((hasDerivWithinAt_projShellTo_deriv_isMildSolutionOn hu s j ht).congr
    (fun τ _ ↦ by simp only [projShell_embed_eq_projShellTo])
    (by simp only [projShell_embed_eq_projShellTo])).congr_deriv ?_
  simp only [u', projShell_embed_eq_projShellTo]

end Papers.arxiv_2610_23591
