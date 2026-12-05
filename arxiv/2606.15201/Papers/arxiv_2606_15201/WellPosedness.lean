module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman-PINN Framework for Epidemic Models: Parameter Inference and
   Forecasting", arXiv:2606.15201 (v1), https://arxiv.org/abs/2606.15201. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2606_15201.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Well-Posedness, Positivity, Conservation, and Simplex Invariance for the SEIRSD System

Smoothness and local Lipschitz regularity of the unnormalized and dimensionless normalized SEIRSD
vector fields, total-population conservation, living-population monotonicity and exponential
positivity lower bounds, barrier nonnegativity and strict compartment positivity, global forward
existence and uniqueness of solutions, dimensionless scaling equivalence, and forward invariance of
the normalized simplex `simplexDelta`.

## Main declarations

* `Papers.arxiv_2606_15201.contDiffOn_seirsdField`, `locallyLipschitzOn_seirsdField`,
  `contDiffOn_normalizedField`, `locallyLipschitzOn_normalizedField`: smoothness and local
  Lipschitz continuity on `{N_L > 0}` and `{d < 1}`.
* `Papers.arxiv_2606_15201.hasDerivWithinAt_totalPop_of_seirsd`,
  `hasDerivAt_totalPop_of_seirsd`, `totalPop_eq_of_seirsd_Ico`, `totalPop_eq_of_seirsd_Ici`:
  pointwise and integrated total-population conservation `N(t) = N(0)`.
* `Papers.arxiv_2606_15201.hasDerivWithinAt_livingPop_of_seirsd`,
  `hasDerivAt_livingPop_of_seirsd`, `antitoneOn_livingPop_of_seirsd`,
  `coord_nonneg_of_seirsd_Ico`, `livingPop_ge_exp_of_seirsd_Ico`,
  `livingPop_ge_exp_of_seirsd_Ici`, `strict_pos_of_seirsd_Ico`,
  `strict_pos_of_seirsd_Ici`: living-population rate `N_L' = -μ I`, monotonicity, barrier
  nonnegativity, exponential `N_L` lower bound, and strict positivity of `(S, E, I)`.
* `Papers.arxiv_2606_15201.existsUnique_global_seirsd`: global forward existence, uniqueness,
  nonnegativity, conservation, and boundedness for the unnormalized SEIRSD system.
* `Papers.arxiv_2606_15201.hasDerivAt_normalized_iff_seirsd`,
  `deceased_eq_one_sub_of_normalized`, `existsUnique_global_normalized_simplexDelta`,
  `mpox_global_seirsd_witness`: dimensionless scaling equivalence, deceased-fraction conservation
  relation, global well-posedness and forward invariance of `simplexDelta`, and Mpox witness.

## Source correspondence

* `paper.tex` (`arXiv:2606.15201v1`), Section 2:
  total-population conservation (Equation (3)) and `Ω` invariance (lines 298–307),
  living-population monotonicity and positivity (lines 308–312), local Lipschitz regularity
  (line 311), global well-posedness (Corollary 1, lines 317–319), dimensionless normalization
  (Equations (4)–(6)) and `Δ` forward invariance (lines 323–353), and Mpox benchmark
  parameters (Section 5.1, Table 1, Table 3, lines 858–877, 966–978).
-/

public section

namespace Papers.arxiv_2606_15201

open Filter Function Metric Real Set
open scoped ContDiff Topology

private noncomputable def coordCLM (j : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp (EuclideanSpace.equiv (Fin 5) ℝ).toContinuousLinearMap

private theorem coordCLM_apply (j : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    coordCLM j x = x j := rfl

/-! ### 1. Smoothness and local Lipschitz regularity -/

/-- The unnormalized SEIRSD vector field `seirsdField` is `C^n` (for every `n : ℕ∞ω`, including
`C^∞` and real-analytic `⊤`) on the open feasible half-space `livingPosDomain = {x | 0 < N_L(x)}`.
-/
theorem contDiffOn_seirsdField (β σ γ μ α : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (seirsdField β σ γ μ α) livingPosDomain := by
  have hc : ∀ j : Fin 5,
      ContDiffOn ℝ n (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j) livingPosDomain :=
    fun j ↦ (coordCLM j).contDiff.contDiffOn
  have hL : ContDiffOn ℝ n livingPop livingPosDomain := by
    have h := livingPopCLM.contDiff (n := n).contDiffOn (s := livingPosDomain)
    exact h.congr fun x _ ↦ (livingPopCLM_apply x).symm
  have hne : ∀ x ∈ livingPosDomain, livingPop x ≠ 0 :=
    fun _ hx ↦ (mem_livingPosDomain_iff.mp hx).ne'
  have hinc : ContDiffOn ℝ n
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 0 * x 2 / livingPop x) livingPosDomain :=
    ((hc 0).mul (hc 2)).div hL hne
  refine (contDiffOn_piLp (p := 2)).mpr fun j ↦ ?_
  fin_cases j
  · change ContDiffOn ℝ n (fun x ↦ seirsdField β σ γ μ α x 0) livingPosDomain
    simp only [seirsdField_zero]
    exact (contDiffOn_const.mul hinc).add (contDiffOn_const.mul (hc 3))
  · change ContDiffOn ℝ n (fun x ↦ seirsdField β σ γ μ α x 1) livingPosDomain
    simp only [seirsdField_one]
    exact (contDiffOn_const.mul hinc).sub (contDiffOn_const.mul (hc 1))
  · change ContDiffOn ℝ n (fun x ↦ seirsdField β σ γ μ α x 2) livingPosDomain
    simp only [seirsdField_two]
    exact (contDiffOn_const.mul (hc 1)).sub (contDiffOn_const.mul (hc 2))
  · change ContDiffOn ℝ n (fun x ↦ seirsdField β σ γ μ α x 3) livingPosDomain
    simp only [seirsdField_three]
    exact (contDiffOn_const.mul (hc 2)).sub (contDiffOn_const.mul (hc 3))
  · change ContDiffOn ℝ n (fun x ↦ seirsdField β σ γ μ α x 4) livingPosDomain
    simp only [seirsdField_four]
    exact contDiffOn_const.mul (hc 2)

/-- The unnormalized SEIRSD vector field `seirsdField` is locally Lipschitz on `livingPosDomain`. -/
theorem locallyLipschitzOn_seirsdField (β σ γ μ α : ℝ) :
    LocallyLipschitzOn livingPosDomain (seirsdField β σ γ μ α) :=
  (contDiffOn_seirsdField β σ γ μ α (n := 1)).locallyLipschitzOn convex_livingPosDomain

private theorem isOpen_deceasedLtOne :
    IsOpen {x : EuclideanSpace ℝ (Fin 5) | x 4 < 1} :=
  isOpen_lt (coordCLM 4).continuous continuous_const

private theorem convex_deceasedLtOne :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 5) | x 4 < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢
    subst hab
    simpa using hy
  · nlinarith

/-- The dimensionless normalized vector field `normalizedField` is `C^n` (for every `n : ℕ∞ω`) on
the open half-space `{x | x 4 < 1}` where `1 - d > 0`. -/
theorem contDiffOn_normalizedField (β σ γ μ α : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (normalizedField β σ γ μ α) {x | x 4 < 1} := by
  let U : Set (EuclideanSpace ℝ (Fin 5)) := {x | x 4 < 1}
  have hc : ∀ j : Fin 5, ContDiffOn ℝ n (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j) U :=
    fun j ↦ (coordCLM j).contDiff.contDiffOn
  have hden : ContDiffOn ℝ n (fun x : EuclideanSpace ℝ (Fin 5) ↦ 1 - x 4) U :=
    contDiffOn_const.sub (hc 4)
  have hne : ∀ x ∈ U, 1 - x 4 ≠ 0 := fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have hinc : ContDiffOn ℝ n
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 0 * x 2 / (1 - x 4)) U :=
    ((hc 0).mul (hc 2)).div hden hne
  refine (contDiffOn_piLp (p := 2)).mpr fun j ↦ ?_
  fin_cases j
  · change ContDiffOn ℝ n (fun x ↦ normalizedField β σ γ μ α x 0) U
    simp only [normalizedField_zero]
    exact (contDiffOn_const.mul hinc).add (contDiffOn_const.mul (hc 3))
  · change ContDiffOn ℝ n (fun x ↦ normalizedField β σ γ μ α x 1) U
    simp only [normalizedField_one]
    exact (contDiffOn_const.mul hinc).sub (contDiffOn_const.mul (hc 1))
  · change ContDiffOn ℝ n (fun x ↦ normalizedField β σ γ μ α x 2) U
    simp only [normalizedField_two]
    exact (contDiffOn_const.mul (hc 1)).sub (contDiffOn_const.mul (hc 2))
  · change ContDiffOn ℝ n (fun x ↦ normalizedField β σ γ μ α x 3) U
    simp only [normalizedField_three]
    exact (contDiffOn_const.mul (hc 2)).sub (contDiffOn_const.mul (hc 3))
  · change ContDiffOn ℝ n (fun x ↦ normalizedField β σ γ μ α x 4) U
    simp only [normalizedField_four]
    exact contDiffOn_const.mul (hc 2)

/-- The dimensionless normalized vector field `normalizedField` is locally Lipschitz on
`{x | x 4 < 1}`. -/
theorem locallyLipschitzOn_normalizedField (β σ γ μ α : ℝ) :
    LocallyLipschitzOn {x | x 4 < 1} (normalizedField β σ γ μ α) :=
  (contDiffOn_normalizedField β σ γ μ α (n := 1)).locallyLipschitzOn convex_deceasedLtOne

/-! ### 2. Total-population conservation -/

/-- Along any curve with within-set derivative `seirsdField β σ γ μ α (x t)`, the total population
`totalPop (x τ)` has within-set derivative `0`. -/
theorem hasDerivWithinAt_totalPop_of_seirsd {β σ γ μ α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ totalPop (x τ)) 0 s t := by
  have h := totalPopCLM.hasFDerivAt.comp_hasDerivWithinAt t hx
  simpa only [Function.comp_def, totalPopCLM_apply, totalPop_seirsdField] using h

/-- Along any curve with derivative `seirsdField β σ γ μ α (x t)`, the total population
`totalPop (x τ)` has derivative `0`. -/
theorem hasDerivAt_totalPop_of_seirsd {β σ γ μ α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hx : HasDerivAt x (seirsdField β σ γ μ α (x t)) t) :
    HasDerivAt (fun τ ↦ totalPop (x τ)) 0 t := by
  have h := totalPopCLM.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, totalPopCLM_apply, totalPop_seirsdField] using h

private lemma eq_at_zero_of_hasDerivWithinAt_zero_Ico {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ s ∈ Ico 0 T, HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    f t = f 0 := by
  have hf_cont : ContinuousOn f (Ico 0 T) := fun s hs ↦
    ((hf s hs).mono Ico_subset_Ici_self).continuousWithinAt
  have hf_r : ∀ s ∈ Ico 0 T, HasDerivWithinAt f 0 (Ici s) s := fun s hs ↦
    (hf s hs).mono (Ici_subset_Ici.mpr hs.1)
  have hle : f t ≤ f 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hf_cont hf_r le_rfl (fun _ _ _ ↦ le_rfl) t ht
  have hge : -f t ≤ -f 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hf_cont.neg
      (fun s hs ↦ by simpa using (hf_r s hs).neg) le_rfl (fun _ _ _ ↦ le_rfl) t ht
  linarith

/-- Any trajectory solving `seirsdField` on `[0, T)` conserves total population:
`totalPop (x t) = totalPop (x 0)` for all `t ∈ [0, T)`. -/
theorem totalPop_eq_of_seirsd_Ico {β σ γ μ α T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalPop (x t) = totalPop (x 0) :=
  eq_at_zero_of_hasDerivWithinAt_zero_Ico
    (fun s hs ↦ hasDerivWithinAt_totalPop_of_seirsd (hx s hs)) ht

/-- Any trajectory solving `seirsdField` on `[0, ∞)` conserves total population:
`totalPop (x t) = totalPop (x 0)` for all `t ≥ 0`. -/
theorem totalPop_eq_of_seirsd_Ici {β σ γ μ α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    totalPop (x t) = totalPop (x 0) :=
  totalPop_eq_of_seirsd_Ico (T := t + 1) (fun s hs ↦ hx s hs.1) ⟨ht, by linarith⟩

/-! ### 3. Living-population monotonicity, barrier nonnegativity, and exponential positivity -/

/-- Along any curve with within-set derivative `seirsdField β σ γ μ α (x t)`, the living population
`livingPop (x τ)` has within-set derivative `-μ * x t 2`. -/
theorem hasDerivWithinAt_livingPop_of_seirsd {β σ γ μ α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ livingPop (x τ)) (-μ * x t 2) s t := by
  have h := livingPopCLM.hasFDerivAt.comp_hasDerivWithinAt t hx
  simpa only [Function.comp_def, livingPopCLM_apply, livingPop_seirsdField] using h

/-- Along any curve with derivative `seirsdField β σ γ μ α (x t)`, the living population
`livingPop (x τ)` has derivative `-μ * x t 2`. -/
theorem hasDerivAt_livingPop_of_seirsd {β σ γ μ α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hx : HasDerivAt x (seirsdField β σ γ μ α (x t)) t) :
    HasDerivAt (fun τ ↦ livingPop (x τ)) (-μ * x t 2) t := by
  have h := livingPopCLM.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, livingPopCLM_apply, livingPop_seirsdField] using h

/-- When `0 ≤ μ` and the infected compartment `x t 2` stays nonnegative on `[0, ∞)`, the living
population `livingPop (x t)` is nonincreasing (`AntitoneOn`) on `[0, ∞)`. -/
theorem antitoneOn_livingPop_of_seirsd {β σ γ μ α : ℝ} (hμ : 0 ≤ μ)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    (hI : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t 2) :
    AntitoneOn (fun t ↦ livingPop (x t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ -μ * x t 2) ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivWithinAt_livingPop_of_seirsd (hx t ht)).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact ((hasDerivWithinAt_livingPop_of_seirsd (hx t ht.le)).hasDerivAt
      (Ici_mem_nhds ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (hI t ht.le)

private lemma hasDerivWithinAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x v s t)
    (j : Fin 5) :
    HasDerivWithinAt (fun τ ↦ x τ j) (v j) s t := by
  have h := (coordCLM j).hasFDerivAt.comp_hasDerivWithinAt t hx
  simpa only [Function.comp_def, coordCLM_apply] using h

private lemma hasDerivAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {t : ℝ} (hx : HasDerivAt x v t) (j : Fin 5) :
    HasDerivAt (fun τ ↦ x τ j) (v j) t := by
  have h := (coordCLM j).hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, coordCLM_apply] using h

private lemma mul_exp_neg_le_of_deriv_ge_neg_mul {f f' : ℝ → ℝ} {c T : ℝ}
    (hf : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici 0) s)
    (hge : ∀ s ∈ Ico 0 T, -c * f s ≤ f' s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    f 0 * Real.exp (-c * t) ≤ f t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * f s
  have hg_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt g (Real.exp (c * s) * (c * f s + f' s)) (Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (c * τ)) (Real.exp (c * s) * c) (Ici 0) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ c * τ) c s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul c
      exact h1.exp.hasDerivWithinAt
    exact (hexp.mul (hf s hs)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (f' := fun s ↦ Real.exp (c * s) * (c * f s + f' s)) ?_ ?_ ?_
    · exact fun s hs ↦ ((hg_deriv s hs).mono Ico_subset_Ici_self).continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      exact ((hg_deriv s ⟨hs.1.le, hs.2⟩).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      have hlin : 0 ≤ c * f s + f' s := by linarith [hge s ⟨hs.1.le, hs.2⟩]
      exact mul_nonneg (Real.exp_pos _).le hlin
  have h0t : g 0 ≤ g t := hg_mono ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
  have hmul := mul_le_mul_of_nonneg_left h0t (Real.exp_pos (-c * t)).le
  have hexp_cancel : Real.exp (-c * t) * (Real.exp (c * t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hg0 : Real.exp (-c * t) * g 0 = f 0 * Real.exp (-c * t) := by
    dsimp only [g]
    rw [mul_zero, Real.exp_zero, one_mul, mul_comm]
  linarith

private lemma incidence_lower_bound_at_barrier {β S I N M E : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hM : 0 ≤ M) (hE : 0 < E)
    (hMI : β * |I| / N ≤ M) (hMS : β * |S| / N ≤ M)
    (hS : -E ≤ S) (hI : -E ≤ I) :
    -M * E ≤ β * (S * I / N) := by
  rcases le_or_gt 0 S with hS0 | hS_neg
  · rcases le_or_gt 0 I with hI0 | hI_neg
    · have h1 : 0 ≤ β * (S * I / N) := by positivity
      have h2 : 0 ≤ M * E := mul_nonneg hM hE.le
      linarith
    · have hI_abs : |I| ≤ E := by rw [abs_of_neg hI_neg]; linarith
      have hprod : (β * |S| / N) * |I| ≤ M * E :=
        mul_le_mul hMS hI_abs (abs_nonneg I) hM
      have heq : β * (S * I / N) = -((β * |S| / N) * |I|) := by
        rw [abs_of_nonneg hS0, abs_of_neg hI_neg]
        ring
      linarith
  · rcases le_or_gt 0 I with hI0 | hI_neg
    · have hS_abs : |S| ≤ E := by rw [abs_of_neg hS_neg]; linarith
      have hprod : (β * |I| / N) * |S| ≤ M * E :=
        mul_le_mul hMI hS_abs (abs_nonneg S) hM
      have heq : β * (S * I / N) = -((β * |I| / N) * |S|) := by
        rw [abs_of_neg hS_neg, abs_of_nonneg hI0]
        ring
      linarith
    · have hSI : 0 < S * I := mul_pos_of_neg_of_neg hS_neg hI_neg
      have h1 : 0 < β * (S * I / N) := by positivity
      have h2 : 0 ≤ M * E := mul_nonneg hM hE.le
      linarith

private lemma seirsdField_barrier_deriv_pos {β σ γ μ α M E : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    (hM_nn : 0 ≤ M) (hE_pos : 0 < E) {z : EuclideanSpace ℝ (Fin 5)}
    (hNz : 0 < livingPop z) (hMI : β * |z 2| / livingPop z ≤ M)
    (hMS : β * |z 0| / livingPop z ≤ M)
    (hz_ge : ∀ i : Fin 4, -E ≤ z i.castSucc) {i₀ : Fin 4}
    (hzi₀ : z i₀.castSucc = -E) :
    0 < seirsdField β σ γ μ α z i₀.castSucc + (M + α + σ + γ + μ + 1) * E := by
  have hge0 : -E ≤ z 0 := hz_ge 0
  have hge1 : -E ≤ z 1 := hz_ge 1
  have hge2 : -E ≤ z 2 := hz_ge 2
  have hge3 : -E ≤ z 3 := hz_ge 3
  fin_cases i₀
  · have hz0 : z 0 = -E := hzi₀
    change 0 < seirsdField β σ γ μ α z 0 + (M + α + σ + γ + μ + 1) * E
    rw [seirsdField_zero]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_abs_le (z 2)) hβ.le) hNz.le
    have h2 : -M ≤ β * z 2 / livingPop z := by
      have hneg_div : β * -|z 2| / livingPop z = -(β * |z 2| / livingPop z) := by ring
      linarith
    have h3 : -M * E ≤ -β * (z 0 * z 2 / livingPop z) := by
      have hm := mul_le_mul_of_nonneg_right h2 hE_pos.le
      have heq : -β * (z 0 * z 2 / livingPop z) = (β * z 2 / livingPop z) * E := by
        rw [hz0]; ring
      linarith
    nlinarith
  · have hz1 : z 1 = -E := hzi₀
    change 0 < seirsdField β σ γ μ α z 1 + (M + α + σ + γ + μ + 1) * E
    rw [seirsdField_one, hz1]
    have hinc := incidence_lower_bound_at_barrier hβ hNz hM_nn hE_pos hMI hMS hge0 hge2
    nlinarith
  · have hz2 : z 2 = -E := hzi₀
    change 0 < seirsdField β σ γ μ α z 2 + (M + α + σ + γ + μ + 1) * E
    rw [seirsdField_two, hz2]
    nlinarith
  · have hz3 : z 3 = -E := hzi₀
    change 0 < seirsdField β σ γ μ α z 3 + (M + α + σ + γ + μ + 1) * E
    rw [seirsdField_three, hz3]
    nlinarith

/-- **Positivity barrier on `[0, T)`**: along any trajectory `x` solving `seirsdField` on `[0, T)`
inside `livingPosDomain` with `0 < β`, `0 < σ`, `0 < γ`, `0 < μ`, `0 ≤ α`, and nonnegative initial
coordinates `∀ j, 0 ≤ x 0 j`, every compartment `x t j` remains nonnegative on `[0, T)`. -/
theorem coord_nonneg_of_seirsd_Ico {β σ γ μ α T : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx0 : ∀ j : Fin 5, 0 ≤ x 0 j)
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingPosDomain ∧ HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, ∀ j : Fin 5, 0 ≤ x t j := by
  have hseir : ∀ t₁ ∈ Ico 0 T, ∀ k : Fin 4, 0 ≤ x t₁ k.castSucc := by
    intro t₁ ht₁ k
    rcases eq_or_lt_of_le ht₁.1 with h0 | ht₁_pos
    · rw [← h0]; exact hx0 k.castSucc
    · by_contra hneg_k
      have hxk_lt : x t₁ k.castSucc < 0 := not_le.mp hneg_k
      have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
      have hx_cont : ContinuousOn x (Icc 0 t₁) := fun s hs ↦
        ((hx s (hsub hs)).2.mono Icc_subset_Ici_self).continuousWithinAt
      have hL_cont : ContinuousOn (fun s ↦ livingPop (x s)) (Icc 0 t₁) :=
        (livingPopCLM.continuous.comp_continuousOn hx_cont).congr fun s _ ↦
          (livingPopCLM_apply (x s)).symm
      have hL_ne : ∀ s ∈ Icc 0 t₁, livingPop (x s) ≠ 0 :=
        fun s hs ↦ (mem_livingPosDomain_iff.mp (hx s (hsub hs)).1).ne'
      have hg2_cont : ContinuousOn (fun s ↦ β * |x s 2| / livingPop (x s)) (Icc 0 t₁) :=
        ((continuousOn_const.mul ((coordCLM 2).continuous.comp_continuousOn hx_cont).abs)).div
          hL_cont hL_ne
      have hg0_cont : ContinuousOn (fun s ↦ β * |x s 0| / livingPop (x s)) (Icc 0 t₁) :=
        ((continuousOn_const.mul ((coordCLM 0).continuous.comp_continuousOn hx_cont).abs)).div
          hL_cont hL_ne
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg2_cont
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg0_cont
      let M : ℝ := max (max M₂ M₀) 0
      have hMI : ∀ s ∈ Icc 0 t₁, β * |x s 2| / livingPop (x s) ≤ M := fun s hs ↦ by
        have h1 : β * |x s 2| / livingPop (x s) ≤ M₂ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM₂ s hs)
        exact h1.trans ((le_max_left M₂ M₀).trans (le_max_left _ _))
      have hMS : ∀ s ∈ Icc 0 t₁, β * |x s 0| / livingPop (x s) ≤ M := fun s hs ↦ by
        have h1 : β * |x s 0| / livingPop (x s) ≤ M₀ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM₀ s hs)
        exact h1.trans ((le_max_right M₂ M₀).trans (le_max_left _ _))
      let L : ℝ := M + α + σ + γ + μ + 1
      let ε : ℝ := -x t₁ k.castSucc / (2 * Real.exp (L * t₁))
      have hε_pos : 0 < ε := div_pos (neg_pos.mpr hxk_lt) (by positivity)
      let b : Fin 4 → ℝ → ℝ := fun i s ↦ x s i.castSucc + ε * Real.exp (L * s)
      have hb_cont : ∀ i : Fin 4, ContinuousOn (b i) (Icc 0 t₁) := fun i ↦
        ((coordCLM i.castSucc).continuous.comp_continuousOn hx_cont).add
          (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul
            continuous_id')).continuousOn)
      let Bad : Set ℝ := ⋃ i : Fin 4, {s ∈ Icc 0 t₁ | b i s ≤ 0}
      have hBad_closed : IsClosed Bad := isClosed_iUnion_of_finite fun i ↦
        (hb_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have ht₁_Bad : t₁ ∈ Bad := by
        refine mem_iUnion.mpr ⟨k, ⟨ht₁_pos.le, le_rfl⟩, ?_⟩
        have hcancel : ε * Real.exp (L * t₁) = -x t₁ k.castSucc / 2 := by
          dsimp only [ε]
          have hpos : Real.exp (L * t₁) ≠ 0 := (Real.exp_pos _).ne'
          field_simp
        dsimp only [b]; linarith
      let tstar : ℝ := sInf Bad
      have htstar_Bad : tstar ∈ Bad := hBad_closed.csInf_mem ⟨t₁, ht₁_Bad⟩
        ⟨0, fun _ hs ↦ by rcases mem_iUnion.mp hs with ⟨i, hi⟩; exact hi.1.1⟩
      rcases mem_iUnion.mp htstar_Bad with ⟨i₀, htstar_Icc, hbi₀_le⟩
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_Icc.1 fun h0_eq ↦ by
        have hb0 : 0 < b i₀ 0 := by
          dsimp only [b]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith [hx0 i₀.castSucc]
        rw [← h0_eq] at hbi₀_le; linarith
      have hbefore : ∀ s ∈ Ico 0 tstar, ∀ i : Fin 4, 0 < b i s := fun s hs i ↦ by
        by_contra hle
        exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ hr ↦ by
          rcases mem_iUnion.mp hr with ⟨j, hj⟩; exact hj.1.1⟩
          (mem_iUnion.mpr ⟨i, ⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, not_lt.mp hle⟩))
      have hge_at_tstar : ∀ i : Fin 4, 0 ≤ b i tstar := fun i ↦
        ge_of_tendsto ((hb_cont i tstar htstar_Icc).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT htstar_pos)
            fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htstar_Icc.2⟩)))
          (mem_of_superset (Ioo_mem_nhdsLT htstar_pos)
            fun s hs ↦ (hbefore s ⟨hs.1.le, hs.2⟩ i).le)
      have hbi₀_eq : b i₀ tstar = 0 := le_antisymm hbi₀_le (hge_at_tstar i₀)
      let E : ℝ := ε * Real.exp (L * tstar)
      have htstar_Ico : tstar ∈ Ico 0 T := hsub htstar_Icc
      have hb_deriv_at : HasDerivAt (b i₀)
          (seirsdField β σ γ μ α (x tstar) i₀.castSucc + L * E) tstar := by
        have hcoord := hasDerivAt_coord
          ((hx tstar htstar_Ico).2.hasDerivAt (Ici_mem_nhds htstar_pos)) i₀.castSucc
        have h1 : HasDerivAt (fun s : ℝ ↦ L * s) L tstar := by
          simpa only [mul_one] using (hasDerivAt_id' tstar).const_mul L
        exact hcoord.add ((h1.exp.const_mul ε).congr_deriv (by dsimp only [E]; ring))
      have hb'_pos : 0 < seirsdField β σ γ μ α (x tstar) i₀.castSucc + L * E :=
        seirsdField_barrier_deriv_pos hβ hσ hγ hμ hα (le_max_right _ _)
          (mul_pos hε_pos (Real.exp_pos _))
          (mem_livingPosDomain_iff.mp (hx tstar htstar_Ico).1)
          (hMI tstar htstar_Icc) (hMS tstar htstar_Icc)
          (fun i ↦ by have h := hge_at_tstar i; dsimp only [b, E] at h ⊢; linarith)
          (by dsimp only [b, E] at hbi₀_eq ⊢; linarith)
      have hslope : Tendsto (slope (b i₀) tstar) (𝓝[<] tstar)
          (𝓝 (seirsdField β σ γ μ α (x tstar) i₀.castSucc + L * E)) :=
        (hasDerivAt_iff_tendsto_slope.mp hb_deriv_at).mono_left
          (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
      obtain ⟨s, hs_pos, hs_Ioo⟩ :=
        ((hslope.eventually (Ioi_mem_nhds hb'_pos)).and (Ioo_mem_nhdsLT htstar_pos)).exists
      have hsl_neg : slope (b i₀) tstar s < 0 := by
        rw [slope_def_field, hbi₀_eq, sub_zero]
        exact div_neg_of_pos_of_neg (hbefore s ⟨hs_Ioo.1.le, hs_Ioo.2⟩ i₀) (sub_neg.mpr hs_Ioo.2)
      linarith [show 0 < slope (b i₀) tstar s from hs_pos]
  intro t ht j
  fin_cases j
  · exact hseir t ht 0
  · exact hseir t ht 1
  · exact hseir t ht 2
  · exact hseir t ht 3
  · have hD : x 0 4 * Real.exp (-0 * t) ≤ x t 4 :=
      mul_exp_neg_le_of_deriv_ge_neg_mul (c := 0)
        (fun s hs ↦ by
          simpa only [seirsdField_four] using hasDerivWithinAt_coord (hx s hs).2 4)
        (fun s hs ↦ by have hI : 0 ≤ x s 2 := hseir s hs 2; nlinarith) ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hD
    exact (hx0 4).trans hD

/-- **Exponential living-population lower bound on `[0, T)`**: when `0 ≤ μ` and every compartment
stays nonnegative on `[0, T)`, any trajectory solving `seirsdField` on `[0, T)` satisfies
`livingPop (x 0) * exp (-μ * t) ≤ livingPop (x t)`. -/
theorem livingPop_ge_exp_of_seirsd_Ico {β σ γ μ α T : ℝ} (hμ : 0 ≤ μ)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    (hnn : ∀ t ∈ Ico 0 T, ∀ j : Fin 5, 0 ≤ x t j) {t : ℝ} (ht : t ∈ Ico 0 T) :
    livingPop (x 0) * Real.exp (-μ * t) ≤ livingPop (x t) := by
  refine mul_exp_neg_le_of_deriv_ge_neg_mul (c := μ)
    (fun s hs ↦ hasDerivWithinAt_livingPop_of_seirsd (hx s hs)) (fun s hs ↦ ?_) ht
  rw [livingPop_def]
  nlinarith [hnn s hs 0, hnn s hs 1, hnn s hs 3]

/-- **Exponential living-population lower bound on `[0, ∞)`**: when `0 ≤ μ` and every compartment
stays nonnegative on `[0, ∞)`, any trajectory solving `seirsdField` on `[0, ∞)` satisfies
`livingPop (x 0) * exp (-μ * t) ≤ livingPop (x t)`. -/
theorem livingPop_ge_exp_of_seirsd_Ici {β σ γ μ α : ℝ} (hμ : 0 ≤ μ)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    (hnn : ∀ t ∈ Ici (0 : ℝ), ∀ j : Fin 5, 0 ≤ x t j) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    livingPop (x 0) * Real.exp (-μ * t) ≤ livingPop (x t) :=
  livingPop_ge_exp_of_seirsd_Ico (T := t + 1) hμ (fun s hs ↦ hx s hs.1)
    (fun s hs ↦ hnn s hs.1) ⟨ht, by linarith⟩

/-- **Strict positivity of `(S, E, I)` on `[0, T)`**: for admissible initial conditions
`IsAdmissibleInitial (x 0)` and `0 < β`, `0 < σ`, `0 < γ`, `0 < μ`, `0 ≤ α`, any solution of
`seirsdField` on `[0, T)` inside `livingPosDomain` keeps `S(t) > 0`, `E(t) > 0`, and `I(t) > 0`. -/
theorem strict_pos_of_seirsd_Ico {β σ γ μ α T : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx0 : IsAdmissibleInitial (x 0))
    (hx : ∀ t ∈ Ico 0 T,
      x t ∈ livingPosDomain ∧ HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 := by
  have hnn := coord_nonneg_of_seirsd_Ico hβ hσ hγ hμ hα hx0.coord_nonneg hx
  rcases isAdmissibleInitial_iff.mp hx0 with ⟨hS0, hE0, hI0, -, -⟩
  have hS : x 0 0 * Real.exp (-β * t) ≤ x t 0 := by
    refine mul_exp_neg_le_of_deriv_ge_neg_mul (c := β)
      (fun s hs ↦ by simpa only [seirsdField_zero] using hasDerivWithinAt_coord (hx s hs).2 0)
      (fun s hs ↦ ?_) ht
    have hL : 0 < livingPop (x s) := mem_livingPosDomain_iff.mp (hx s hs).1
    have hI_le : x s 2 ≤ livingPop (x s) := by
      rw [livingPop_def]
      linarith [hnn s hs 0, hnn s hs 1, hnn s hs 3]
    have hdiv_le : x s 0 * x s 2 / livingPop (x s) ≤ x s 0 := by
      rw [div_le_iff₀ hL]
      exact mul_le_mul_of_nonneg_left hI_le (hnn s hs 0)
    have hR : 0 ≤ α * x s 3 := mul_nonneg hα (hnn s hs 3)
    nlinarith
  have hE : x 0 1 * Real.exp (-σ * t) ≤ x t 1 := by
    refine mul_exp_neg_le_of_deriv_ge_neg_mul (c := σ)
      (fun s hs ↦ by simpa only [seirsdField_one] using hasDerivWithinAt_coord (hx s hs).2 1)
      (fun s hs ↦ ?_) ht
    have hL : 0 < livingPop (x s) := mem_livingPosDomain_iff.mp (hx s hs).1
    have hinc : 0 ≤ β * (x s 0 * x s 2 / livingPop (x s)) :=
      mul_nonneg hβ.le (div_nonneg (mul_nonneg (hnn s hs 0) (hnn s hs 2)) hL.le)
    linarith
  have hI : x 0 2 * Real.exp (-(γ + μ) * t) ≤ x t 2 := by
    refine mul_exp_neg_le_of_deriv_ge_neg_mul (c := γ + μ)
      (fun s hs ↦ by simpa only [seirsdField_two] using hasDerivWithinAt_coord (hx s hs).2 2)
      (fun s hs ↦ ?_) ht
    have hEs : 0 ≤ σ * x s 1 := mul_nonneg hσ.le (hnn s hs 1)
    linarith
  exact ⟨lt_of_lt_of_le (mul_pos hS0 (Real.exp_pos _)) hS,
    lt_of_lt_of_le (mul_pos hE0 (Real.exp_pos _)) hE,
    lt_of_lt_of_le (mul_pos hI0 (Real.exp_pos _)) hI⟩

/-- **Strict positivity of `(S, E, I)` on `[0, ∞)`**: for admissible initial conditions
`IsAdmissibleInitial (x 0)` and `0 < β`, `0 < σ`, `0 < γ`, `0 < μ`, `0 ≤ α`, any global solution
of `seirsdField` on `[0, ∞)` inside `livingPosDomain` keeps `S(t) > 0`, `E(t) > 0`, and
`I(t) > 0`. -/
theorem strict_pos_of_seirsd_Ici {β σ γ μ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx0 : IsAdmissibleInitial (x 0))
    (hx : ∀ t ∈ Ici (0 : ℝ),
      x t ∈ livingPosDomain ∧ HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 :=
  strict_pos_of_seirsd_Ico (T := t + 1) hβ hσ hγ hμ hα hx0 (fun s hs ↦ hx s hs.1)
    ⟨ht, by linarith⟩

/-! ### 4. Global existence, uniqueness, positivity, and boundedness -/

private lemma existsUnique_global_seirsd_of_nonneg_livingPos {β σ γ μ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀_nn : ∀ j : Fin 5, 0 ≤ x₀ j)
    (hx₀_dom : x₀ ∈ livingPosDomain) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ livingPosDomain ∧
        x t ∈ omegaSet (totalPop x₀) ∧
        (∀ j : Fin 5, x t j ≤ totalPop x₀) ∧
        HasDerivAt x (seirsdField β σ γ μ α (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ livingPosDomain ∧
          HasDerivWithinAt y (seirsdField β σ γ μ α (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  have hv_c1 : ContDiffOn ℝ 1 (seirsdField β σ γ μ α) livingPosDomain :=
    contDiffOn_seirsdField β σ γ μ α
  obtain ⟨J, x, hJ_open, hJ_ord, h0J, hx0, hx_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_livingPosDomain hv_c1 hx₀_dom
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      have hb_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      let K : Set (EuclideanSpace ℝ (Fin 5)) :=
        {z | (∀ j : Fin 5, 0 ≤ z j) ∧ totalPop z = totalPop x₀ ∧
          livingPop x₀ * Real.exp (-μ * sSup J) ≤ livingPop z}
      have hK_closed : IsClosed K := by
        have hc1 : IsClosed {z : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, 0 ≤ z j} := by
          have heq : {z : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, 0 ≤ z j} =
              ⋂ j : Fin 5, {z | 0 ≤ z j} := by ext z; simp
          rw [heq]
          exact isClosed_iInter fun j ↦ isClosed_le continuous_const (coordCLM j).continuous
        have hc2 : IsClosed {z : EuclideanSpace ℝ (Fin 5) | totalPop z = totalPop x₀} := by
          have hcont : Continuous totalPop := by
            simpa only [funext totalPopCLM_apply] using totalPopCLM.continuous
          exact isClosed_eq hcont continuous_const
        have hc3 : IsClosed
            {z : EuclideanSpace ℝ (Fin 5) |
              livingPop x₀ * Real.exp (-μ * sSup J) ≤ livingPop z} := by
          have hcont : Continuous livingPop := by
            simpa only [funext livingPopCLM_apply] using livingPopCLM.continuous
          exact isClosed_le continuous_const hcont
        exact hc1.inter (hc2.inter hc3)
      have hK_bdd : Bornology.IsBounded K := by
        refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 5)))
          (r := 3 * totalPop x₀)).subset fun z hz ↦ ?_
        rw [mem_closedBall, dist_zero_right]
        have hz_om : z ∈ omegaSet (totalPop x₀) := mem_omegaSet_iff.mpr ⟨hz.1, hz.2.1⟩
        have hN_nn : 0 ≤ totalPop x₀ := (hz.1 0).trans (coord_le_of_mem_omegaSet hz_om 0)
        have hsq : ∀ j : Fin 5, z j ^ 2 ≤ totalPop x₀ ^ 2 := fun j ↦
          sq_le_sq' (by linarith [hz.1 j]) (coord_le_of_mem_omegaSet hz_om j)
        have hnorm_sq : ‖z‖ ^ 2 ≤ (3 * totalPop x₀) ^ 2 := by
          rw [norm_sq_eq_sum_compartments]
          nlinarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4]
        exact le_of_sq_le_sq hnorm_sq (by positivity)
      have hK : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
      have hKU : K ⊆ livingPosDomain := fun z hz ↦ by
        rw [mem_livingPosDomain_iff]
        have hL0 : 0 < livingPop x₀ := mem_livingPosDomain_iff.mp hx₀_dom
        exact lt_of_lt_of_le (mul_pos hL0 (Real.exp_pos _)) hz.2.2
      have hx_Ico : ∀ t ∈ Ico 0 (sSup J),
          x t ∈ livingPosDomain ∧ HasDerivWithinAt x (seirsdField β σ γ μ α (x t)) (Ici 0) t :=
        fun t ht ↦ ⟨(hx_sol t (hIco_sub ht)).1, (hx_sol t (hIco_sub ht)).2.hasDerivWithinAt⟩
      have hx_nn : ∀ t ∈ Ico 0 (sSup J), ∀ j : Fin 5, 0 ≤ x t j :=
        coord_nonneg_of_seirsd_Ico hβ hσ hγ hμ hα (hx0.symm ▸ hx₀_nn) hx_Ico
      have hx_trap : ∀ t ∈ Ico 0 (sSup J), x t ∈ K := fun t ht ↦ by
        refine ⟨hx_nn t ht, ?_, ?_⟩
        · rw [totalPop_eq_of_seirsd_Ico (fun s hs ↦ (hx_Ico s hs).2) ht, hx0]
        · have hexp_le : Real.exp (-μ * sSup J) ≤ Real.exp (-μ * t) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.2])
          have hL0_nn : 0 ≤ livingPop x₀ := (mem_livingPosDomain_iff.mp hx₀_dom).le
          have hge := livingPop_ge_exp_of_seirsd_Ico hμ.le (fun s hs ↦ (hx_Ico s hs).2) hx_nn ht
          rw [hx0] at hge
          exact (mul_le_mul_of_nonneg_left hexp_le hL0_nn).trans hge
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos) (hescape hbdd K hK hKU)).exists
      exact ht_notK (hx_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨x, hx0, fun t ht ↦ ?_, fun y hy0 hy ↦ ?_⟩
  · have hx_Ico : ∀ s ∈ Ico 0 (t + 1),
        x s ∈ livingPosDomain ∧ HasDerivWithinAt x (seirsdField β σ γ μ α (x s)) (Ici 0) s :=
      fun s hs ↦ ⟨(hx_sol s (hIci_sub hs.1)).1, (hx_sol s (hIci_sub hs.1)).2.hasDerivWithinAt⟩
    have ht_Ico : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith [show 0 ≤ t from ht]⟩
    have hnn : ∀ j : Fin 5, 0 ≤ x t j :=
      coord_nonneg_of_seirsd_Ico hβ hσ hγ hμ hα (hx0.symm ▸ hx₀_nn) hx_Ico t ht_Ico
    have htot : totalPop (x t) = totalPop x₀ := by
      rw [totalPop_eq_of_seirsd_Ico (fun s hs ↦ (hx_Ico s hs).2) ht_Ico, hx0]
    have hom : x t ∈ omegaSet (totalPop x₀) := mem_omegaSet_iff.mpr ⟨hnn, htot⟩
    exact ⟨(hx_sol t (hIci_sub ht)).1, hom, coord_le_of_mem_omegaSet hom,
      (hx_sol t (hIci_sub ht)).2⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_livingPosDomain hv_c1 hy
      (fun t ht ↦ ⟨(hx_sol t (hIci_sub ht)).1, (hx_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
      (hy0.trans hx0.symm)

/-- **Global well-posedness of the unnormalized SEIRSD model**: for any parameters
`0 < β`, `0 < σ`, `0 < γ`, `0 < μ`, `0 ≤ α` and admissible initial state `IsAdmissibleInitial x₀`,
the unnormalized SEIRSD system admits a unique global forward solution `x` on `[0, ∞)` that remains
in `livingPosDomain ∩ omegaSet (totalPop x₀)` with every compartment in `[0, totalPop x₀]`. -/
theorem existsUnique_global_seirsd {β σ γ μ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : IsAdmissibleInitial x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ livingPosDomain ∧
        x t ∈ omegaSet (totalPop x₀) ∧
        (∀ j : Fin 5, x t j ≤ totalPop x₀) ∧
        HasDerivAt x (seirsdField β σ γ μ α (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ livingPosDomain ∧
          HasDerivWithinAt y (seirsdField β σ γ μ α (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) :=
  existsUnique_global_seirsd_of_nonneg_livingPos hβ hσ hγ hμ hα hx₀.coord_nonneg
    (mem_livingPosDomain_iff.mpr hx₀.livingPop_pos)

/-! ### 5. Dimensionless normalization and forward invariance of `simplexDelta` -/

/-- Along any curve with within-set derivative `normalizedField β σ γ μ α (x t)`, the sum of
fractions `totalPop (x τ)` has within-set derivative `0`. -/
theorem hasDerivWithinAt_totalPop_of_normalized {β σ γ μ α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (normalizedField β σ γ μ α (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ totalPop (x τ)) 0 s t := by
  have h := totalPopCLM.hasFDerivAt.comp_hasDerivWithinAt t hx
  simpa only [Function.comp_def, totalPopCLM_apply, totalPop_normalizedField] using h

/-- Any trajectory solving `normalizedField` on `[0, ∞)` conserves `totalPop`:
`totalPop (x t) = totalPop (x 0)` for all `t ≥ 0`. -/
theorem totalPop_eq_of_normalized_Ici {β σ γ μ α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (normalizedField β σ γ μ α (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    totalPop (x t) = totalPop (x 0) :=
  eq_at_zero_of_hasDerivWithinAt_zero_Ico (T := t + 1)
    (fun s hs ↦ hasDerivWithinAt_totalPop_of_normalized (hx s hs.1)) ⟨ht, by linarith⟩

/-- Along any normalized trajectory `x` on `[0, ∞)` with unit initial fraction sum
`totalPop (x 0) = 1`, the deceased fraction satisfies the algebraic conservation closure
`d(t) = 1 - s(t) - e(t) - i(t) - r(t)`. -/
theorem deceased_eq_one_sub_of_normalized {β σ γ μ α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx0 : totalPop (x 0) = 1)
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (normalizedField β σ γ μ α (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    x t 4 = 1 - x t 0 - x t 1 - x t 2 - x t 3 := by
  have htot : totalPop (x t) = 1 := (totalPop_eq_of_normalized_Ici hx ht).trans hx0
  rw [totalPop_def] at htot
  linarith

/-- Along any unnormalized trajectory `X` on `[0, ∞)` with `totalPop (X 0) = N₀` (`N₀ > 0`), the
living population factors through the normalized deceased fraction as
`livingPop (X t) = N₀ * (1 - (N₀⁻¹ • X t) 4)`. -/
theorem livingPop_eq_mul_one_sub_deceased_of_seirsd {β σ γ μ α N₀ : ℝ} (hN₀ : 0 < N₀)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} (hX0 : totalPop (X 0) = N₀)
    (hX : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (seirsdField β σ γ μ α (X t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    livingPop (X t) = N₀ * (1 - (N₀⁻¹ • X t) 4) := by
  have htot : totalPop (X t) = N₀ := (totalPop_eq_of_seirsd_Ici hX ht).trans hX0
  rw [livingPop_eq_totalPop_sub_deceased, htot, PiLp.smul_apply, smul_eq_mul]
  field_simp [hN₀.ne']

/-- **Dimensionless scaling equivalence**: for `N₀ > 0` and any trajectory `X` with
`totalPop (X 0) = N₀`, the rescaled fraction trajectory `x t := N₀⁻¹ • X t` solves
`normalizedField` on `[0, ∞)` if and only if `X` solves `seirsdField` on `[0, ∞)`. -/
theorem hasDerivAt_normalized_iff_seirsd {β σ γ μ α N₀ : ℝ} (hN₀ : 0 < N₀)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} (hX0 : totalPop (X 0) = N₀) :
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun τ ↦ N₀⁻¹ • X τ) (normalizedField β σ γ μ α (N₀⁻¹ • X t)) t) ↔
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivAt X (seirsdField β σ γ μ α (X t)) t) := by
  constructor
  · intro hx t ht
    have hx0_one : totalPop (N₀⁻¹ • X 0) = 1 := by
      rw [totalPop_smul, hX0, inv_mul_cancel₀ hN₀.ne']
    have htot_one : totalPop (N₀⁻¹ • X t) = 1 :=
      (totalPop_eq_of_normalized_Ici (fun s hs ↦ (hx s hs).hasDerivWithinAt) ht).trans hx0_one
    have hfield_eq : normalizedField β σ γ μ α (N₀⁻¹ • X t) =
        seirsdField β σ γ μ α (N₀⁻¹ • X t) :=
      normalizedField_eq_seirsdField_of_totalPop_eq_one β σ γ μ α htot_one
    have hsmul : HasDerivAt (fun τ ↦ N₀ • (N₀⁻¹ • X τ))
        (N₀ • normalizedField β σ γ μ α (N₀⁻¹ • X t)) t :=
      (hx t ht).const_smul N₀
    have hfun : (fun τ ↦ N₀ • (N₀⁻¹ • X τ)) = X := by
      ext τ j
      simp [smul_inv_smul₀ hN₀.ne']
    have hrhs : N₀ • normalizedField β σ γ μ α (N₀⁻¹ • X t) = seirsdField β σ γ μ α (X t) := by
      rw [hfield_eq, ← seirsdField_smul β σ γ μ α hN₀.ne', smul_inv_smul₀ hN₀.ne']
    rwa [hfun, hrhs] at hsmul
  · intro hX t ht
    have htot : totalPop (X t) = N₀ :=
      (totalPop_eq_of_seirsd_Ici (fun s hs ↦ (hX s hs).hasDerivWithinAt) ht).trans hX0
    have htot_one : totalPop (N₀⁻¹ • X t) = 1 := by
      rw [totalPop_smul, htot, inv_mul_cancel₀ hN₀.ne']
    have hsmul : HasDerivAt (fun τ ↦ N₀⁻¹ • X τ) (N₀⁻¹ • seirsdField β σ γ μ α (X t)) t :=
      (hX t ht).const_smul N₀⁻¹
    have hrhs : N₀⁻¹ • seirsdField β σ γ μ α (X t) = normalizedField β σ γ μ α (N₀⁻¹ • X t) := by
      rw [← seirsdField_smul β σ γ μ α (inv_ne_zero hN₀.ne'),
        normalizedField_eq_seirsdField_of_totalPop_eq_one β σ γ μ α htot_one]
    rwa [hrhs] at hsmul

/-- **Global well-posedness and forward invariance of `simplexDelta` for the normalized SEIRSD
system**: for `0 < β`, `0 < σ`, `0 < γ`, `0 < μ`, `0 ≤ α` and any initial state
`x₀ ∈ simplexDelta`, `normalizedField` admits a unique global forward solution `x` on `[0, ∞)`
(among trajectories keeping `y t 4 < 1`) that remains in `simplexDelta`, so every state fraction
lies in `[0, 1]` and `x t 4 < 1` for all `t ≥ 0`. -/
theorem existsUnique_global_normalized_simplexDelta {β σ γ μ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ simplexDelta) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ simplexDelta ∧
        (∀ j : Fin 5, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        x t 4 < 1 ∧
        HasDerivAt x (normalizedField β σ γ μ α (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5), y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ),
          y t 4 < 1 ∧
          HasDerivWithinAt y (normalizedField β σ γ μ α (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  rcases mem_simplexDelta_iff.mp hx₀ with ⟨hx₀_nn, hx₀_tot, -⟩
  obtain ⟨x, hx0, hx_sol, -⟩ := existsUnique_global_seirsd_of_nonneg_livingPos
    hβ hσ hγ hμ hα hx₀_nn (simplexDelta_subset_livingPosDomain hx₀)
  have hx_delta : ∀ t ∈ Ici (0 : ℝ),
      x t ∈ simplexDelta ∧ HasDerivAt x (normalizedField β σ γ μ α (x t)) t := by
    intro t ht
    obtain ⟨ht_dom, ht_om, -, ht_deriv⟩ := hx_sol t ht
    rcases mem_omegaSet_iff.mp ht_om with ⟨ht_nn, ht_tot⟩
    rw [hx₀_tot] at ht_tot
    have hd_lt : x t 4 < 1 := by
      have hL : 0 < livingPop (x t) := mem_livingPosDomain_iff.mp ht_dom
      rw [livingPop_eq_totalPop_sub_deceased, ht_tot] at hL
      linarith
    have hfield : normalizedField β σ γ μ α (x t) = seirsdField β σ γ μ α (x t) :=
      normalizedField_eq_seirsdField_of_totalPop_eq_one β σ γ μ α ht_tot
    exact ⟨mem_simplexDelta_iff.mpr ⟨ht_nn, ht_tot, hd_lt⟩, hfield ▸ ht_deriv⟩
  refine ⟨x, hx0, fun t ht ↦ ?_, fun y hy0 hy ↦ ?_⟩
  · obtain ⟨hmem, hderiv⟩ := hx_delta t ht
    exact ⟨hmem, fun j ↦ coord_mem_Icc_of_mem_simplexDelta hmem j,
      (mem_simplexDelta_iff.mp hmem).2.2, hderiv⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_deceasedLtOne
      (contDiffOn_normalizedField β σ γ μ α (n := 1)) hy
      (fun t ht ↦ ⟨(mem_simplexDelta_iff.mp (hx_delta t ht).1).2.2,
        (hx_delta t ht).2.hasDerivWithinAt⟩)
      (hy0.trans hx0.symm)

/-- **Concrete Mpox global well-posedness and simplex-invariance witness**: instantiating both
`existsUnique_global_seirsd` and `existsUnique_global_normalized_simplexDelta` on the paper's Mpox
clade Ib parameters `(β, σ, γ, μ, α) = (0.25, 0.13, 0.052, 0.005, 0.1)` and positive epidemic
initial state `(S₀, E₀, I₀, R₀, D₀) = (990, 5, 5, 0, 0)` (with normalized initial state
`(0.99, 0.005, 0.005, 0, 0) ∈ Δ`) yields unique global solutions conserving `N = 1000` and `Δ`. -/
theorem mpox_global_seirsd_witness :
    (∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
      X 0 = mkCompartments 990 5 5 0 0 ∧
      ∀ t ∈ Ici (0 : ℝ),
        X t ∈ livingPosDomain ∧
        X t ∈ omegaSet 1000 ∧
        0 < X t 0 ∧ 0 < X t 1 ∧ 0 < X t 2 ∧
        HasDerivAt X (seirsdField 0.25 0.13 0.052 0.005 0.1 (X t)) t) ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      x 0 = mkCompartments (990 / 1000) (5 / 1000) (5 / 1000) 0 0 ∧
      ∀ t ∈ Ici (0 : ℝ),
        x t ∈ simplexDelta ∧
        (∀ j : Fin 5, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        HasDerivAt x (normalizedField 0.25 0.13 0.052 0.005 0.1 (x t)) t) := by
  have hβ : (0 : ℝ) < 0.25 := by norm_num
  have hσ : (0 : ℝ) < 0.13 := by norm_num
  have hγ : (0 : ℝ) < 0.052 := by norm_num
  have hμ : (0 : ℝ) < 0.005 := by norm_num
  have hα : (0 : ℝ) ≤ 0.1 := by norm_num
  let X₀ : EuclideanSpace ℝ (Fin 5) := mkCompartments 990 5 5 0 0
  have hX₀ : IsAdmissibleInitial X₀ := by
    rw [isAdmissibleInitial_iff]
    simp only [X₀, mkCompartments_zero, mkCompartments_one, mkCompartments_two,
      mkCompartments_three, mkCompartments_four]
    norm_num
  have htot₀ : totalPop X₀ = 1000 := by
    simp only [X₀, totalPop_mkCompartments]
    norm_num
  obtain ⟨X, hX0, hX_sol, -⟩ := existsUnique_global_seirsd hβ hσ hγ hμ hα hX₀
  let x₀ : EuclideanSpace ℝ (Fin 5) := mkCompartments (990 / 1000) (5 / 1000) (5 / 1000) 0 0
  have hx₀ : x₀ ∈ simplexDelta := by
    rw [mem_simplexDelta_iff]
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · fin_cases j <;> simp [x₀] <;> norm_num
    · simp only [x₀, totalPop_mkCompartments]
      norm_num
    · simp [x₀]
  obtain ⟨x, hx0, hx_sol, -⟩ := existsUnique_global_normalized_simplexDelta hβ hσ hγ hμ hα hx₀
  refine ⟨⟨X, hX0, fun t ht ↦ ?_⟩, ⟨x, hx0, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hdom, hom, -, hderiv⟩ := hX_sol t ht
    rw [htot₀] at hom
    have hpos := strict_pos_of_seirsd_Ico (T := t + 1) hβ hσ hγ hμ hα
      (hX0.symm ▸ hX₀)
      (fun s hs ↦ ⟨(hX_sol s hs.1).1, (hX_sol s hs.1).2.2.2.hasDerivWithinAt⟩)
      ⟨ht, by linarith [show 0 ≤ t from ht]⟩
    exact ⟨hdom, hom, hpos.1, hpos.2.1, hpos.2.2, hderiv⟩
  · obtain ⟨hmem, hbnd, -, hderiv⟩ := hx_sol t ht
    exact ⟨hmem, hbnd, hderiv⟩

end Papers.arxiv_2606_15201
