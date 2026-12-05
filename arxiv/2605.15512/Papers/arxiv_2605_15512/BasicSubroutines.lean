module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Papers.arxiv_2605_15512.Framework

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Combination

/-!
# Basic Subroutines: Closed-Loop Frank-Wolfe and Matching Pursuit

Verification of subroutine admissibility (`IsAdmissibleSubroutine`) and iteration lower bounds for
the closed-loop Frank-Wolfe (`\label{alg:fw-sub}`) and Matching Pursuit (`\label{alg:mp-sub}`)
subroutines from Sections 2.1 and 2.2 of *Auto-Conditioned Frank-Wolfe Algorithms*
(`arXiv:2605.15512`), together with a direct proof of the polar inequality on the linear span of a
symmetric bounded dictionary.

## Main declarations

- `Papers.«arxiv-2605.15512».cfwSubroutine`: closed-loop Frank-Wolfe subroutine
  (`\label{alg:fw-sub}`).
- `Papers.«arxiv-2605.15512».cfw_goodIterSet_eq_univ`,
  `Papers.«arxiv-2605.15512».cfw_good_sig_card_ge`,
  `Papers.«arxiv-2605.15512».cfw_isAdmissibleSubroutine`: `\label{eq:fw:lb}` and
  `\label{lem:fw-sub}`.
- `Papers.«arxiv-2605.15512».IsRegularDictionary`: regular dictionary condition
  (`\label{ass:mp}`).
- `Papers.«arxiv-2605.15512».atomicRadius`: atomic radius `R_{\mathcal{A}}` (`\label{ass:mp}`).
- `Papers.«arxiv-2605.15512».symm_zero_mem_convexHull`,
  `Papers.«arxiv-2605.15512».symm_convexHull_neg`,
  `Papers.«arxiv-2605.15512».mem_span_convexHull_absorbs`,
  `Papers.«arxiv-2605.15512».symm_subspace_polar_ineq`: direct proof of the polar inequality on
  `Submodule.span ℝ A` for symmetric bounded dictionaries.
- `Papers.«arxiv-2605.15512».mpSubroutine`: Matching Pursuit subroutine (`\label{alg:mp-sub}`).
- `Papers.«arxiv-2605.15512».mp_goodIterSet_eq_univ`,
  `Papers.«arxiv-2605.15512».mp_good_sig_card_ge`,
  `Papers.«arxiv-2605.15512».mp_convex_gap_atomicRadius`,
  `Papers.«arxiv-2605.15512».mp_isAdmissibleSubroutine`: `\label{lem:mp-sub}`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{alg:fw-sub}`, `\label{lem:fw-sub}`,
  `\label{eq:fw:lb}`, `\label{alg:mp-sub}`, `\label{ass:mp}`, `\label{lem:mp-sub}`.

## Formalization notes

The `0 < L₀` / `0 ≤ L₀` standing requirements follow `\label{lemma:index}` as noted in
`Papers/arxiv-2605.15512/Framework.lean`.
-/

public section

namespace Papers.arxiv_2605_15512

open Set
open scoped Pointwise RealInnerProductSpace

private lemma good_sig_card_ge_nat_of_eq_univ {E St : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (hG : goodIterSet f gradf rSeq sub lmo x₀ L₀ = Set.univ) (t : ℕ) :
    t + 1 ≤
      (goodIterSet f gradf rSeq sub lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard +
        Nat.floor (Real.logb η (L / (r * L₀))) := by
  classical
  set p := fun k : ℕ ↦ k ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η
  have hcompl := card_compl_sigDescentSet_inter_le hsmooth hdamp sub lmo x₀ hη hL₀_pos hL₀_le t
  have hset_good :
      goodIterSet f gradf rSeq sub lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t =
      (((Finset.range (t + 1)).filter p : Finset ℕ) : Set ℕ) := by
    ext k
    simp [hG, p, Set.mem_Iic, and_comm]
  have hset_compl :
      (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ ∩ Set.Iic t =
      (((Finset.range (t + 1)).filter (fun k ↦ ¬ p k) : Finset ℕ) : Set ℕ) := by
    ext k
    simp [p, Set.mem_Iic, and_comm]
  rw [hset_good, Set.ncard_coe_finset]
  rw [hset_compl, Set.ncard_coe_finset] at hcompl
  have hpart : ((Finset.range (t + 1)).filter p).card +
      ((Finset.range (t + 1)).filter (fun k ↦ ¬ p k)).card = t + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  omega

section ClosedLoopFrankWolfe

/-- Closed-loop Frank-Wolfe direction subroutine (`\label{alg:fw-sub}`): returns
`d_t = x_t - v_t` and `γ_t^{\max} = 1` with trivial state `Unit`. -/
def cfwSubroutine (E : Type*) [Sub E] : AcFwSubroutine E Unit where
  init _ := ()
  step _ x v _ := (x - v, (1 : WithTop ℝ))
  advance _ _ _ _ _ _ := ()

/-- Defining expression of `cfwSubroutine`. -/
theorem cfwSubroutine_def (E : Type*) [Sub E] :
    cfwSubroutine E =
      ⟨fun _ ↦ (), fun _ x v _ ↦ (x - v, (1 : WithTop ℝ)), fun _ _ _ _ _ _ ↦ ()⟩ := by
  simp [cfwSubroutine]

@[simp]
theorem cfwSubroutine_init (E : Type*) [Sub E] (x₀ : E) :
    (cfwSubroutine E).init x₀ = () := by
  simp [cfwSubroutine]

@[simp]
theorem cfwSubroutine_step (E : Type*) [Sub E] (t : ℕ) (x v : E) (st : Unit) :
    (cfwSubroutine E).step t x v st = (x - v, (1 : WithTop ℝ)) := by
  simp [cfwSubroutine]

@[simp]
theorem cfwSubroutine_advance (E : Type*) [Sub E] (t : ℕ) (x v : E) (γ : ℝ) (acc : Bool)
    (st : Unit) :
    (cfwSubroutine E).advance t x v γ acc st = () := by
  simp [cfwSubroutine]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
theorem cfwSubroutine_dir (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwDir f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t =
      acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t -
        acFwV f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t := by
  rw [acFwDir_def, cfwSubroutine_step]

@[simp]
theorem cfwSubroutine_gammaMax (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwGammaMax f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t = (1 : WithTop ℝ) := by
  rw [acFwGammaMax_def, cfwSubroutine_step]

/-- For `cfwSubroutine`, every iteration is a good iteration (`\mathcal{G} = \mathbb{Z}_+`). -/
theorem cfw_goodIterSet_eq_univ (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) :
    goodIterSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ = Set.univ := by
  ext t
  simp [mem_goodIterSet_iff]

/-- Natural-number form of `\label{eq:fw:lb}` for `cfwSubroutine`:
`t + 1 ≤ |\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| + ⌊log_η(L / (r L_0))⌋`. -/
theorem cfw_good_sig_card_ge_nat {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    t + 1 ≤
      (goodIterSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η ∩ Set.Iic t).ncard +
        Nat.floor (Real.logb η (L / (r * L₀))) :=
  good_sig_card_ge_nat_of_eq_univ hsmooth hdamp (cfwSubroutine E) lmo x₀ hη hL₀_pos hL₀_le
    (cfw_goodIterSet_eq_univ f gradf rSeq lmo x₀ L₀) t

/-- **Cardinality lower bound (`\label{eq:fw:lb}`)** for `cfwSubroutine`:
`|\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| ≥ t + 1 - ⌊log_η(L / (r L_0))⌋`. -/
theorem cfw_good_sig_card_ge {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    ((t : ℝ) + 1) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) ≤
      ((goodIterSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) := by
  have hnat : (t + 1 : ℝ) ≤
      ((goodIterSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ ∩
          sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) +
        (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) := by
    exact_mod_cast cfw_good_sig_card_ge_nat hsmooth hdamp lmo x₀ hη hL₀_pos hL₀_le t
  linarith

private lemma cfw_dir_nonneg_of_mem {gradf : E → E} {A : Set E} {x v : E}
    (hx : x ∈ convexHull ℝ A) (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    0 ≤ ⟪gradf x, x - v⟫ := by
  let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ (-gradf x) : E →ₗ[ℝ] ℝ)
  have hlin : ∀ q ∈ A, φ q ≤ ⟪-gradf x, v⟫ := fun q hq ↦ by
    change ⟪-gradf x, q⟫ ≤ ⟪-gradf x, v⟫
    simp only [inner_neg_left, neg_le_neg_iff]
    exact hmin hq
  have hhull : φ x ≤ ⟪-gradf x, v⟫ := IsLinearMap.le_of_mem_convexHull φ.isLinear hlin hx
  change ⟪-gradf x, x⟫ ≤ ⟪-gradf x, v⟫ at hhull
  simp only [inner_neg_left, neg_le_neg_iff] at hhull
  rw [inner_sub_right]
  linarith

/-- **Lemma (`\label{lem:fw-sub}`):** the closed-loop Frank-Wolfe subroutine `cfwSubroutine`
satisfies Condition 2 (`IsAdmissibleSubroutine`) on `X = convexHull ℝ A` with `R = 1` in the
convex case. -/
theorem cfw_isAdmissibleSubroutine (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) {A : Set E} {D_A : ℝ} {xStar : E}
    (hAne : A.Nonempty) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) (hL₀ : 0 ≤ L₀) :
    IsAdmissibleSubroutine f gradf rSeq (cfwSubroutine E) lmo x₀ L₀
      (convexHull ℝ A) D_A xStar := by
  have hcomb : ∀ {x v : E} {γ : ℝ}, x ∈ convexHull ℝ A → v ∈ A → 0 ≤ γ → γ ≤ 1 →
      x - γ • (x - v) ∈ convexHull ℝ A := by
    intro x v γ hx hv hγ0 hγ1
    have heq : x - γ • (x - v) = (1 - γ) • x + γ • v := by module
    rw [heq]
    exact (convex_convexHull ℝ A) hx (subset_convexHull ℝ A hv) (sub_nonneg.mpr hγ1) hγ0
      (sub_add_cancel 1 γ)
  have hx_mem : ∀ t, acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t ∈ convexHull ℝ A := by
    intro t
    induction t with
    | zero => simpa [acFwX_zero] using hx₀
    | succ k ih =>
      rw [acFwX_succ]
      split_ifs
      · rw [acFwXBar_def, cfwSubroutine_dir, acFwV_def]
        have hdir_k : 0 ≤ ⟪gradf (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k),
            acFwDir f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k⟫ := by
          rw [cfwSubroutine_dir, acFwV_def]
          exact cfw_dir_nonneg_of_mem ih (hlmo k _).2
        have hγ_nonneg : 0 ≤ acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k := by
          rw [acFwGamma_def]
          refine cappedStep_nonneg (div_nonneg hdir_k ?_) (by simp)
          exact mul_nonneg (acFwL_nonneg f gradf rSeq (cfwSubroutine E) lmo x₀ hL₀ k) (sq_nonneg _)
        have hγ_le : acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k ≤ 1 := by
          have htop : (acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k : WithTop ℝ) ≤
              acFwGammaMax f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k := by
            rw [acFwGamma_def]
            exact cappedStep_le_right _ _
          rw [cfwSubroutine_gammaMax] at htop
          exact_mod_cast htop
        exact hcomb ih (hlmo k _).1 hγ_nonneg hγ_le
      · exact ih
  obtain ⟨a₀, ha₀⟩ := hAne
  have hDA_nonneg : 0 ≤ D_A := by simpa using hAdiam a₀ ha₀ a₀ ha₀
  have hAbdd : Bornology.IsBounded A :=
    Metric.isBounded_iff.mpr ⟨D_A, fun x hx y hy ↦ by simpa [dist_eq_norm] using hAdiam x hx y hy⟩
  have hdiam_le : Metric.diam (convexHull ℝ A) ≤ D_A := by
    rw [convexHull_diam]
    exact Metric.diam_le_of_forall_dist_le hDA_nonneg fun x hx y hy ↦ by
      simpa [dist_eq_norm] using hAdiam x hx y hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [cfwSubroutine_dir, acFwV_def]
    have hv : lmo t (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t) ∈ convexHull ℝ A :=
      subset_convexHull ℝ A (hlmo t _).1
    calc ‖acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t -
          lmo t (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t)‖
        = dist (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t)
            (lmo t (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t)) := (dist_eq_norm _ _).symm
      _ ≤ Metric.diam (convexHull ℝ A) :=
          Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr hAbdd) (hx_mem t) hv
      _ ≤ D_A := hdiam_le
  · intro t
    simp
  · intro t γ hγ0 hγmax
    rw [cfwSubroutine_dir, acFwV_def]
    rw [cfwSubroutine_gammaMax] at hγmax
    have hγ1 : γ ≤ 1 := by exact_mod_cast hγmax
    exact hcomb (hx_mem t) (hlmo t _).1 hγ0 hγ1
  · intro t
    rw [cfwSubroutine_dir, acFwV_def]
    exact cfw_dir_nonneg_of_mem (hx_mem t) (hlmo t _).2
  · rw [cfw_goodIterSet_eq_univ]
    exact Set.infinite_univ
  · intro hf
    refine ⟨1, le_rfl, fun t ↦ ?_⟩
    rw [div_one, cfwSubroutine_dir, acFwV_def]
    exact frankWolfeGap_convex_ge hf hgrad hxStar (hlmo t _).2

end ClosedLoopFrankWolfe

section RegularDictionaryAndPolar

/-- **Regular dictionary (`\label{ass:mp}`):** `A` is origin-symmetric (`∀ a ∈ A, -a ∈ A`), and
whenever `f` is convex on `Set.univ`, the atomic gauges `gauge (convexHull ℝ A) (x - xStar)` are
bounded above over the initial feasible sublevel set `{x ∈ span ℝ A | f x ≤ f x₀}`. -/
structure IsRegularDictionary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (f : E → ℝ) (x₀ xStar : E) : Prop where
  /-- Origin symmetry of the dictionary `A`. -/
  symm : ∀ a ∈ A, -a ∈ A
  /-- Boundedness of the atomic gauge on the initial sublevel set when `f` is convex. -/
  bdd_atomic : ConvexOn ℝ Set.univ f →
    BddAbove ((fun x ↦ gauge (convexHull ℝ A) (x - xStar)) ''
      {x ∈ (Submodule.span ℝ A : Set E) | f x ≤ f x₀})

@[simp]
theorem isRegularDictionary_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {f : E → ℝ} {x₀ xStar : E} :
    IsRegularDictionary A f x₀ xStar ↔
      (∀ a ∈ A, -a ∈ A) ∧
      (ConvexOn ℝ Set.univ f →
        BddAbove ((fun x ↦ gauge (convexHull ℝ A) (x - xStar)) ''
          {x ∈ (Submodule.span ℝ A : Set E) | f x ≤ f x₀})) :=
  ⟨fun h ↦ ⟨h.symm, h.bdd_atomic⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Atomic radius `R_{\mathcal{A}}` from `\label{ass:mp}` (`unified.tex:472`):
`max 1 (sSup {gauge (convexHull ℝ A) (x - xStar) | x ∈ span ℝ A, f x ≤ f x₀})`. -/
noncomputable def atomicRadius {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (f : E → ℝ) (x₀ xStar : E) : ℝ :=
  max 1 (sSup ((fun x ↦ gauge (convexHull ℝ A) (x - xStar)) ''
    {x ∈ (Submodule.span ℝ A : Set E) | f x ≤ f x₀}))

/-- Defining formula for `atomicRadius`. -/
theorem atomicRadius_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (f : E → ℝ) (x₀ xStar : E) :
    atomicRadius A f x₀ xStar =
      max 1 (sSup ((fun x ↦ gauge (convexHull ℝ A) (x - xStar)) ''
        {x ∈ (Submodule.span ℝ A : Set E) | f x ≤ f x₀})) := by
  simp [atomicRadius]

/-- The atomic radius satisfies `1 ≤ atomicRadius A f x₀ xStar`. -/
theorem one_le_atomicRadius {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (f : E → ℝ) (x₀ xStar : E) :
    1 ≤ atomicRadius A f x₀ xStar := by
  rw [atomicRadius_def]
  exact le_max_left _ _

/-- Every point `x ∈ span ℝ A` in the sublevel set `{x | f x ≤ f x₀}` has atomic gauge at most
`atomicRadius A f x₀ xStar`, provided the image gauge set is bounded above. -/
theorem gauge_sub_le_atomicRadius {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {f : E → ℝ} {x₀ xStar x : E}
    (hbdd : BddAbove ((fun y ↦ gauge (convexHull ℝ A) (y - xStar)) ''
      {y ∈ (Submodule.span ℝ A : Set E) | f y ≤ f x₀}))
    (hx : x ∈ Submodule.span ℝ A) (hfx : f x ≤ f x₀) :
    gauge (convexHull ℝ A) (x - xStar) ≤ atomicRadius A f x₀ xStar := by
  rw [atomicRadius_def]
  exact le_max_of_le_right (le_csSup hbdd ⟨x, ⟨hx, hfx⟩, rfl⟩)

/-- For a nonempty symmetric set `A`, the origin `0` lies in `convexHull ℝ A`. -/
theorem symm_zero_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (hAne : A.Nonempty) (hsymm : ∀ a ∈ A, -a ∈ A) :
    (0 : E) ∈ convexHull ℝ A := by
  obtain ⟨a, ha⟩ := hAne
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-a) ∈ convexHull ℝ A :=
    (convex_convexHull ℝ A) (subset_convexHull ℝ A ha) (subset_convexHull ℝ A (hsymm a ha))
      (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-a) = 0 := by module
  rwa [hzero] at hmid

/-- For a symmetric set `A`, `convexHull ℝ A` is closed under negation. -/
theorem symm_convexHull_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (hsymm : ∀ a ∈ A, -a ∈ A) {x : E} (hx : x ∈ convexHull ℝ A) :
    -x ∈ convexHull ℝ A := by
  have hneg : -A ⊆ A := fun a ha ↦ by simpa using hsymm (-a) ha
  have hx' : -x ∈ -convexHull ℝ A := Set.neg_mem_neg.mpr hx
  rw [← convexHull_neg] at hx'
  exact convexHull_mono hneg hx'

/-- For a nonempty symmetric set `A`, `convexHull ℝ A` absorbs every singleton `{y}` with
`y ∈ Submodule.span ℝ A`. -/
theorem mem_span_convexHull_absorbs {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (hAne : A.Nonempty) (hsymm : ∀ a ∈ A, -a ∈ A)
    {y : E} (hy : y ∈ Submodule.span ℝ A) :
    Absorbs ℝ (convexHull ℝ A) {y} := by
  have h0 : (0 : E) ∈ convexHull ℝ A := symm_zero_mem_convexHull hAne hsymm
  have hconv : Convex ℝ (convexHull ℝ A) := convex_convexHull ℝ A
  induction hy using Submodule.span_induction with
  | mem a ha =>
    rw [absorbs_iff_norm]
    refine ⟨1, fun c hc ↦ ?_⟩
    rw [Set.singleton_subset_iff]
    have hc_ne : c ≠ 0 := by
      intro hcz
      norm_num [hcz] at hc
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc_ne]
    have hinv_abs : |c⁻¹| ≤ 1 := by
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ (by simpa [Real.norm_eq_abs] using hc)
    rcases le_total 0 c⁻¹ with hpos | hneg
    · have h1 : c⁻¹ ≤ 1 := (abs_of_nonneg hpos) ▸ hinv_abs
      have hmem : (1 - c⁻¹) • (0 : E) + c⁻¹ • a ∈ convexHull ℝ A :=
        hconv h0 (subset_convexHull ℝ A ha) (sub_nonneg.mpr h1) hpos (sub_add_cancel 1 c⁻¹)
      simpa using hmem
    · have h1 : -c⁻¹ ≤ 1 := (abs_of_nonpos hneg) ▸ hinv_abs
      have hmem : (1 - -c⁻¹) • (0 : E) + (-c⁻¹) • (-a) ∈ convexHull ℝ A :=
        hconv h0 (subset_convexHull ℝ A (hsymm a ha)) (sub_nonneg.mpr h1)
          (neg_nonneg.mpr hneg) (sub_add_cancel 1 (-c⁻¹))
      simpa [smul_neg, neg_smul] using hmem
  | zero => exact Set.singleton_zero (α := E) ▸ Absorbs.zero h0
  | add x z _ _ hx hz =>
    rw [absorbs_iff_norm] at hx hz ⊢
    obtain ⟨r₁, hr₁⟩ := hx
    obtain ⟨r₂, hr₂⟩ := hz
    refine ⟨2 * max (max r₁ r₂) 1, fun c hc ↦ ?_⟩
    rw [Set.singleton_subset_iff]
    have hc_pos : 0 < |c| := by
      have : (2 : ℝ) ≤ 2 * max (max r₁ r₂) 1 := by nlinarith [le_max_right (max r₁ r₂) 1]
      linarith [show |c| = ‖c‖ from rfl]
    have hc_ne : c ≠ 0 := abs_pos.mp hc_pos
    have hc2_norm : max r₁ r₂ ≤ ‖c / 2‖ := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      have hle : 2 * max (max r₁ r₂) 1 ≤ |c| := hc
      have hmax : max r₁ r₂ ≤ max (max r₁ r₂) 1 := le_max_left _ _
      linarith
    have hx_mem : (c / 2)⁻¹ • x ∈ convexHull ℝ A := by
      have hc2_ne : c / 2 ≠ 0 := div_ne_zero hc_ne two_ne_zero
      have hsub := hr₁ (c / 2) ((le_max_left r₁ r₂).trans hc2_norm)
      rw [Set.singleton_subset_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc2_ne] at hsub
      exact hsub
    have hz_mem : (c / 2)⁻¹ • z ∈ convexHull ℝ A := by
      have hc2_ne : c / 2 ≠ 0 := div_ne_zero hc_ne two_ne_zero
      have hsub := hr₂ (c / 2) ((le_max_right r₁ r₂).trans hc2_norm)
      rw [Set.singleton_subset_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc2_ne] at hsub
      exact hsub
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc_ne]
    have hmid : (1 / 2 : ℝ) • ((c / 2)⁻¹ • x) + (1 / 2 : ℝ) • ((c / 2)⁻¹ • z) ∈
        convexHull ℝ A :=
      hconv hx_mem hz_mem (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • ((c / 2)⁻¹ • x) + (1 / 2 : ℝ) • ((c / 2)⁻¹ • z) = c⁻¹ • (x + z) := by
      simp only [smul_smul, smul_add]
      have hcoef : (1 / 2 : ℝ) * (c / 2)⁻¹ = c⁻¹ := by field_simp [hc_ne]
      rw [hcoef]
    rwa [heq] at hmid
  | smul a x _ hx =>
    by_cases ha : a = 0
    · subst ha
      simpa using (Set.singleton_zero (α := E) ▸ Absorbs.zero h0)
    · rw [absorbs_iff_norm] at hx ⊢
      obtain ⟨r, hr⟩ := hx
      refine ⟨‖a‖ * max r 1, fun c hc ↦ ?_⟩
      rw [Set.singleton_subset_iff]
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hca : r ≤ ‖c / a‖ := by
        rw [norm_div, le_div_iff₀ ha_pos]
        have h1 : ‖a‖ * r ≤ ‖a‖ * max r 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha_pos.le
        linarith
      have hx_mem := hr (c / a) hca
      rw [Set.singleton_subset_iff] at hx_mem
      obtain ⟨z, hz, hzx⟩ := Set.mem_smul_set.mp hx_mem
      refine Set.mem_smul_set.mpr ⟨z, hz, ?_⟩
      calc c • z = (a * (c / a)) • z := by rw [mul_div_cancel₀ _ ha]
        _ = a • ((c / a) • z) := mul_smul _ _ _
        _ = a • x := by rw [hzx]

private lemma symm_subspace_polar_ineq_of_bddAbove {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} (hAne : A.Nonempty) (hsymm : ∀ a ∈ A, -a ∈ A) (g : E)
    (hBdd : BddAbove ((fun a ↦ ⟪g, a⟫) '' A)) {y : E} (hy : y ∈ Submodule.span ℝ A) :
    ⟪g, y⟫ ≤ gauge (convexHull ℝ A) y * sSup ((fun a ↦ ⟪g, a⟫) '' A) := by
  set S : ℝ := sSup ((fun a ↦ ⟪g, a⟫) '' A)
  have ⟨a₀, ha₀⟩ := hAne
  have hS_nonneg : 0 ≤ S := by
    have h1 : ⟪g, a₀⟫ ≤ S := le_csSup hBdd ⟨a₀, ha₀, rfl⟩
    have h2 : ⟪g, -a₀⟫ ≤ S := le_csSup hBdd ⟨-a₀, hsymm a₀ ha₀, rfl⟩
    rw [inner_neg_right] at h2
    linarith
  have h_abs : Absorbs ℝ (convexHull ℝ A) {y} := mem_span_convexHull_absorbs hAne hsymm hy
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := h_abs.exists_pos
  have hgauge_ne : {r : ℝ | 0 < r ∧ y ∈ r • convexHull ℝ A}.Nonempty := by
    refine ⟨r₁, hr₁_pos, ?_⟩
    exact hr₁ r₁ (le_abs_self r₁) rfl
  have hhull_le : ∀ z ∈ convexHull ℝ A, ⟪g, z⟫ ≤ S := by
    intro z hz
    let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ g : E →ₗ[ℝ] ℝ)
    have hlin : ∀ a ∈ A, φ a ≤ S := fun a ha ↦ le_csSup hBdd ⟨a, ha, rfl⟩
    exact IsLinearMap.le_of_mem_convexHull φ.isLinear hlin hz
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hS1_pos : 0 < S + 1 := by linarith
  have hε_pos : 0 < δ / (S + 1) := div_pos hδ hS1_pos
  have hlt : sInf {r : ℝ | r ∈ Set.Ioi 0 ∧ y ∈ r • convexHull ℝ A} <
      gauge (convexHull ℝ A) y + δ / (S + 1) := by
    rw [← gauge_def]
    exact lt_add_of_pos_right _ hε_pos
  obtain ⟨b, ⟨hb_pos, hb_mem⟩, hb_lt⟩ := exists_lt_of_csInf_lt hgauge_ne hlt
  obtain ⟨z, hz, hzy⟩ := Set.mem_smul_set.mp hb_mem
  calc ⟪g, y⟫ = b * ⟪g, z⟫ := by rw [← hzy, real_inner_smul_right]
    _ ≤ b * S := mul_le_mul_of_nonneg_left (hhull_le z hz) hb_pos.le
    _ ≤ (gauge (convexHull ℝ A) y + δ / (S + 1)) * S :=
        mul_le_mul_of_nonneg_right hb_lt.le hS_nonneg
    _ = gauge (convexHull ℝ A) y * S + δ * (S / (S + 1)) := by ring
    _ ≤ gauge (convexHull ℝ A) y * S + δ * 1 := by
        gcongr
        exact (div_le_one hS1_pos).mpr (by linarith)
    _ = gauge (convexHull ℝ A) y * S + δ := by ring

/-- **Polar inequality on symmetric span** (Rockafellar, Theorem 15.1): for a nonempty
origin-symmetric bounded dictionary `A` and any `y ∈ Submodule.span ℝ A`,
`⟪g, y⟫ ≤ gauge (convexHull ℝ A) y * sSup ((fun a ↦ ⟪g, a⟫) '' A)`. -/
theorem symm_subspace_polar_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} {D_A : ℝ} (hAne : A.Nonempty) (hsymm : ∀ a ∈ A, -a ∈ A)
    (hAdiam : ∀ a ∈ A, ∀ b ∈ A, ‖a - b‖ ≤ D_A) (g : E) {y : E}
    (hy : y ∈ Submodule.span ℝ A) :
    ⟪g, y⟫ ≤ gauge (convexHull ℝ A) y * sSup ((fun a ↦ ⟪g, a⟫) '' A) := by
  have hBdd : BddAbove ((fun a ↦ ⟪g, a⟫) '' A) := by
    refine ⟨‖g‖ * (D_A / 2), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h2a : 2 * ‖a‖ ≤ D_A := by
      have hsub : a - (-a) = (2 : ℝ) • a := by module
      have h := hAdiam a ha (-a) (hsymm a ha)
      rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two] at h
      exact h
    calc ⟪g, a⟫ ≤ ‖g‖ * ‖a‖ := real_inner_le_norm g a
      _ ≤ ‖g‖ * (D_A / 2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg g)
  exact symm_subspace_polar_ineq_of_bddAbove hAne hsymm g hBdd hy

end RegularDictionaryAndPolar

section MatchingPursuit

/-- Matching Pursuit direction subroutine (`\label{alg:mp-sub}`): returns `d_t = -v_t` and
`γ_t^{\max} = ⊤` with trivial state `Unit`. -/
def mpSubroutine (E : Type*) [Neg E] : AcFwSubroutine E Unit where
  init _ := ()
  step _ _ v _ := (-v, ⊤)
  advance _ _ _ _ _ _ := ()

/-- Defining expression of `mpSubroutine`. -/
theorem mpSubroutine_def (E : Type*) [Neg E] :
    mpSubroutine E = ⟨fun _ ↦ (), fun _ _ v _ ↦ (-v, ⊤), fun _ _ _ _ _ _ ↦ ()⟩ := by
  simp [mpSubroutine]

@[simp]
theorem mpSubroutine_init (E : Type*) [Neg E] (x₀ : E) :
    (mpSubroutine E).init x₀ = () := by
  simp [mpSubroutine]

@[simp]
theorem mpSubroutine_step (E : Type*) [Neg E] (t : ℕ) (x v : E) (st : Unit) :
    (mpSubroutine E).step t x v st = (-v, ⊤) := by
  simp [mpSubroutine]

@[simp]
theorem mpSubroutine_advance (E : Type*) [Neg E] (t : ℕ) (x v : E) (γ : ℝ) (acc : Bool)
    (st : Unit) :
    (mpSubroutine E).advance t x v γ acc st = () := by
  simp [mpSubroutine]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
theorem mpSubroutine_dir (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwDir f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t =
      -acFwV f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t := by
  rw [acFwDir_def, mpSubroutine_step]

@[simp]
theorem mpSubroutine_gammaMax (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwGammaMax f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t = ⊤ := by
  rw [acFwGammaMax_def, mpSubroutine_step]

/-- For `mpSubroutine`, every iteration is a good iteration (`\mathcal{G} = \mathbb{Z}_+`). -/
theorem mp_goodIterSet_eq_univ (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) :
    goodIterSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ = Set.univ := by
  ext t
  simp [mem_goodIterSet_iff]

/-- Natural-number form of `\label{eq:fw:lb}` for `mpSubroutine`:
`t + 1 ≤ |\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| + ⌊log_η(L / (r L_0))⌋`. -/
theorem mp_good_sig_card_ge_nat {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    t + 1 ≤
      (goodIterSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ η ∩ Set.Iic t).ncard +
        Nat.floor (Real.logb η (L / (r * L₀))) :=
  good_sig_card_ge_nat_of_eq_univ hsmooth hdamp (mpSubroutine E) lmo x₀ hη hL₀_pos hL₀_le
    (mp_goodIterSet_eq_univ f gradf rSeq lmo x₀ L₀) t

/-- **Cardinality lower bound (`\label{eq:fw:lb}`)** for `mpSubroutine`:
`|\mathcal{G} ∩ \mathcal{I}_η ∩ [t]| ≥ t + 1 - ⌊log_η(L / (r L_0))⌋`. -/
theorem mp_good_sig_card_ge {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    ((t : ℝ) + 1) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) ≤
      ((goodIterSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ ∩
        sigDescentSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) := by
  have hnat : (t + 1 : ℝ) ≤
      ((goodIterSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ ∩
          sigDescentSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ) +
        (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) := by
    exact_mod_cast mp_good_sig_card_ge_nat hsmooth hdamp lmo x₀ hη hL₀_pos hL₀_le t
  linarith

private lemma mp_acFwX_mem_span (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    {x₀ : E} (L₀ : ℝ) {A : Set E} (hx₀ : x₀ ∈ Submodule.span ℝ A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x)) (t : ℕ) :
    acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t ∈ Submodule.span ℝ A := by
  induction t with
  | zero => simpa [acFwX_zero] using hx₀
  | succ k ih =>
    rw [acFwX_succ]
    split_ifs
    · rw [acFwXBar_def, mpSubroutine_dir, acFwV_def, smul_neg, sub_neg_eq_add]
      exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ (Submodule.subset_span (hlmo k _).1))
    · exact ih

private lemma mp_dir_nonneg {gradf : E → E} {A : Set E} (hsymm : ∀ a ∈ A, -a ∈ A)
    {x v : E} (hv : v ∈ A) (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    0 ≤ ⟪gradf x, -v⟫ := by
  have hle : ⟪gradf x, v⟫ ≤ ⟪gradf x, -v⟫ := hmin (hsymm v hv)
  rw [inner_neg_right] at hle ⊢
  linarith

/-- Convexity gap inequality for `mpSubroutine` with `R = atomicRadius A f x₀ xStar`:
`(f x_t - f xStar) / atomicRadius A f x₀ xStar ≤ ⟪gradf x_t, d_t⟫`. -/
theorem mp_convex_gap_atomicRadius (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) {A : Set E} {xStar : E}
    (hAne : A.Nonempty)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hreg : IsRegularDictionary A f x₀ xStar) (hf : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) (t : ℕ) :
    (f (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t) - f xStar) /
        atomicRadius A f x₀ xStar ≤
      ⟪gradf (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t),
        acFwDir f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t⟫ := by
  set x_t := acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t
  set v_t := lmo t x_t
  set R := atomicRadius A f x₀ xStar
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (one_le_atomicRadius A f x₀ xStar)
  have hx_span : x_t ∈ Submodule.span ℝ A :=
    mp_acFwX_mem_span f gradf rSeq lmo L₀ hx₀ hlmo t
  have hsub_span : x_t - xStar ∈ Submodule.span ℝ A := Submodule.sub_mem _ hx_span hxStar
  have hfx_le : f x_t ≤ f x₀ := by
    have hle := acFw_apply_antitone f gradf rSeq (mpSubroutine E) lmo x₀ L₀ (Nat.zero_le t)
    simpa [acFwX_zero] using hle
  have hgauge_le : gauge (convexHull ℝ A) (x_t - xStar) ≤ R :=
    gauge_sub_le_atomicRadius (hreg.bdd_atomic hf) hx_span hfx_le
  have hv_mem : v_t ∈ A := (hlmo t x_t).1
  have hv_min : IsMinOn (fun u ↦ ⟪gradf x_t, u⟫) A v_t := (hlmo t x_t).2
  have hsup_eq : sSup ((fun a ↦ ⟪gradf x_t, a⟫) '' A) = ⟪gradf x_t, -v_t⟫ := by
    have hne : ((fun a ↦ ⟪gradf x_t, a⟫) '' A).Nonempty := hAne.image _
    have hupper : ∀ s ∈ (fun a ↦ ⟪gradf x_t, a⟫) '' A, s ≤ ⟪gradf x_t, -v_t⟫ := by
      rintro _ ⟨a, ha, rfl⟩
      have hle : ⟪gradf x_t, v_t⟫ ≤ ⟪gradf x_t, -a⟫ := hv_min (hreg.symm a ha)
      rw [inner_neg_right] at hle ⊢
      linarith
    have hbdd : BddAbove ((fun a ↦ ⟪gradf x_t, a⟫) '' A) := ⟨⟪gradf x_t, -v_t⟫, hupper⟩
    refine le_antisymm (csSup_le hne hupper) ?_
    exact le_csSup hbdd ⟨-v_t, hreg.symm v_t hv_mem, rfl⟩
  have hBdd : BddAbove ((fun a ↦ ⟪gradf x_t, a⟫) '' A) := by
    refine ⟨⟪gradf x_t, -v_t⟫, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hle : ⟪gradf x_t, v_t⟫ ≤ ⟪gradf x_t, -a⟫ := hv_min (hreg.symm a ha)
    rw [inner_neg_right] at hle ⊢
    linarith
  have hpolar := symm_subspace_polar_ineq_of_bddAbove hAne hreg.symm (gradf x_t) hBdd hsub_span
  rw [hsup_eq] at hpolar
  have hconv : f x_t + ⟪gradf x_t, xStar - x_t⟫ ≤ f xStar :=
    hf.add_inner_le_of_hasFDerivAt (hgrad x_t) xStar
  have hgap1 : f x_t - f xStar ≤ ⟪gradf x_t, x_t - xStar⟫ := by
    have hneg : xStar - x_t = -(x_t - xStar) := by abel
    rw [hneg, inner_neg_right] at hconv
    linarith
  have hdir_nonneg : 0 ≤ ⟪gradf x_t, -v_t⟫ := mp_dir_nonneg hreg.symm hv_mem hv_min
  have hgap2 : f x_t - f xStar ≤ R * ⟪gradf x_t, -v_t⟫ :=
    hgap1.trans (hpolar.trans (mul_le_mul_of_nonneg_right hgauge_le hdir_nonneg))
  rw [mpSubroutine_dir, acFwV_def, div_le_iff₀ hR_pos]
  linarith

/-- **Lemma (`\label{lem:mp-sub}`):** under regularity (`IsRegularDictionary`), the Matching
Pursuit subroutine `mpSubroutine` satisfies Condition 2 (`IsAdmissibleSubroutine`) on
`X = (Submodule.span ℝ A : Set E)` with `R = atomicRadius A f x₀ xStar` in the convex case. -/
theorem mp_isAdmissibleSubroutine (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ) (lmo : ℕ → E → E)
    (x₀ : E) (L₀ : ℝ) {A : Set E} {D_A : ℝ} {xStar : E}
    (hAne : A.Nonempty) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hreg : IsRegularDictionary A f x₀ xStar)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsAdmissibleSubroutine f gradf rSeq (mpSubroutine E) lmo x₀ L₀
      (Submodule.span ℝ A : Set E) D_A xStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [mpSubroutine_dir, acFwV_def, norm_neg]
    set v := lmo t (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t)
    have hv : v ∈ A := (hlmo t _).1
    have h2v : 2 * ‖v‖ ≤ D_A := by
      have hsub : v - (-v) = (2 : ℝ) • v := by module
      have h := hAdiam v hv (-v) (hreg.symm v hv)
      rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two] at h
      exact h
    linarith [norm_nonneg v]
  · intro t
    simp
  · intro t γ _ _
    rw [mpSubroutine_dir, acFwV_def, smul_neg, sub_neg_eq_add]
    have hx_t : acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t ∈ Submodule.span ℝ A :=
      mp_acFwX_mem_span f gradf rSeq lmo L₀ hx₀ hlmo t
    exact Submodule.add_mem _ hx_t (Submodule.smul_mem _ _ (Submodule.subset_span (hlmo t _).1))
  · intro t
    rw [mpSubroutine_dir, acFwV_def]
    exact mp_dir_nonneg hreg.symm (hlmo t _).1 (hlmo t _).2
  · rw [mp_goodIterSet_eq_univ]
    exact Set.infinite_univ
  · intro hf
    exact ⟨atomicRadius A f x₀ xStar, one_le_atomicRadius A f x₀ xStar,
      mp_convex_gap_atomicRadius f gradf rSeq lmo x₀ L₀ hAne hlmo hx₀ hxStar hreg hf hgrad⟩

end MatchingPursuit

end Papers.arxiv_2605_15512
