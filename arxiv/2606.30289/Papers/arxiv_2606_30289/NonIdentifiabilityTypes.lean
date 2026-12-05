module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torkel E Loman, Alexander P Browning, Ruth
   E Baker, "Structural functional identifiability and model discovery in differential equation
   models", arXiv:2606.30289, https://arxiv.org/abs/2606.30289. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30289.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Different Forms of Structural Functional Non-Identifiability and Local Ambiguities

Formalizes Section 5, Appendix A.3, and Appendix C of Loman, Browning, and Baker, *Structural
functional identifiability and model discovery in differential equation models*
(`arXiv:2606.30289`), under standard Lean axioms.

## Main declarations and source correspondence

* `eq_or_eq_of_clopen_branches`: two-branch rigidity under transverse coincidence crossings.
* `f2fVectorField`, `sameObservedOutputs_f2f`, `f2f_secondOrder_io_eq`, `f2f_secondOrder_rhs_eq`,
  `f2f_isStructurallyNonIdentifiableOn_g`, `f2f_isStructurallyNonIdentifiableOn_f`
  (`prop:f2f_nonident`, `eq:f2f_nonident_expr`, `eq:f2f_nonident_dY2dt2`, `main.tex` 370–845).
* `pureScalingVectorField`, `isLocallyInvertible_comp_div`, `pureScaling_trajectory_elimination`,
  `sameObservedOutputs_pureScaling`, `pureScaling_isStructurallyNonIdentifiableOn`
  (`prop:pure_nonident`, `eq:pure_nonident_expr`, `eq:fonly_nonident_Xeq`, `main.tex` 394–863).
* `hillGRNVectorField`, `hillGRN_isScalarLocallyIdentifiable_K`, `reciprocalODEVectorField`,
  `sameObservedOutputs_reciprocal_inv`, `reciprocal_isLocallyIdentifiable`,
  `reciprocal_exists_branch_switch` (`sec:local_global`, `prop:local_global`, `main.tex` 414–872).
* `signAmbiguityVectorField`, `labelPermVectorField`, `argReflectVectorField`,
  `coordSwapVectorField` and their local, non-global, coincidence-point, and `C¹` branch-switching
  theorems (`appendix:local_identifiability_examples`, `main.tex` 1112–1197).

## Formalization Notes

Restricting output-equivalent `C¹` functions in `prop:local_global` and Appendix C to two branches
requires transverse crossings at coincidence points (cf. `main.tex`, lines 871, 1130, 1152, 1174,
1196); concrete `C¹` tangential branch-switching witnesses are proved alongside the transverse
local identifiability theorems (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_30289

open Set Filter Topology
open scoped ContDiff ENNReal

section BranchRigidity

private lemma vectorField_eq_of_sameObservedOutputs_id {P X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {F : P → X → X} {θ₁ θ₂ : P}
    (hv₁ : ContDiff ℝ 1 (F θ₁)) (hsame : SameObservedOutputs F id id θ₁ θ₂)
    (x₀ : X) : F θ₂ x₀ = F θ₁ x₀ := by
  obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ := hsame.exists_trajectory_from hv₁ x₀
  have hev : γ₂ =ᶠ[𝓝 0] γ₁ :=
    Filter.eventuallyEq_of_mem (hγ₁.isOpen.mem_nhds hγ₁.zero_mem) hout
  have heq := (hγ₂.hasDerivAt_zero.congr_of_eventuallyEq hev.symm).unique hγ₁.hasDerivAt_zero
  change γ₂ 0 = x₀ at hic; rwa [hic, hγ₁0] at heq

private lemma sub_mul_sub_of_sum_mul_eq {a b c d : ℝ} (hs : a + b = c + d) (hm : a * b = c * d) :
    (a - c) * (a - d) = 0 := by linear_combination a * hs - hm

private lemma eq_of_sum_mul_coincidence {a b c : ℝ} (hs : a + b = c + c) (hm : a * b = c * c) :
    a = c ∧ b = c := by
  have ha : a = c := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination a * hs - hm))
  exact ⟨ha, by linarith⟩

private lemma eventually_eq_branch {g₁ g₂ h : ℝ → ℝ} (hg₂ : Differentiable ℝ g₂)
    (hh : Differentiable ℝ h) (hbranch : ∀ y, h y = g₁ y ∨ h y = g₂ y) {x : ℝ} (hh₁ : h x = g₁ x)
    (hsep : h x ≠ g₂ x ∨ deriv h x - deriv g₂ x ≠ 0) : ∀ᶠ y in 𝓝 x, h y = g₁ y := by
  by_cases hne : h x ≠ g₂ x
  · filter_upwards [(isOpen_ne_fun hh.continuous hg₂.continuous).mem_nhds hne] with y hy
      using (hbranch y).resolve_right hy
  · have hd := hsep.resolve_left hne; push Not at hne
    have hhas : HasDerivAt (fun y ↦ h y - g₂ y) (deriv h x - deriv g₂ x) x :=
      (hh x).hasDerivAt.sub (hg₂ x).hasDerivAt
    filter_upwards [eventually_nhdsWithin_iff.mp
      (hhas.eventually_ne (c := 0) (by simpa [hne] using hd))] with y hy
    exact if hyx : y = x then hyx ▸ hh₁
      else (hbranch y).resolve_right fun hy₂ ↦ hy hyx (sub_eq_zero.mpr hy₂)

/-- Two-branch rigidity for differentiable scalar functions: if `(h x - g₁ x) * (h x - g₂ x) = 0`
for all `x : ℝ` and `g₁, g₂` intersect transversely (`deriv g₁ x ≠ deriv g₂ x` whenever
`g₁ x = g₂ x`), then `h = g₁` globally or `h = g₂` globally. -/
theorem eq_or_eq_of_clopen_branches {g₁ g₂ h : ℝ → ℝ} (hg₁ : Differentiable ℝ g₁)
    (hg₂ : Differentiable ℝ g₂) (hh : Differentiable ℝ h)
    (hprod : ∀ x : ℝ, (h x - g₁ x) * (h x - g₂ x) = 0)
    (htrans : ∀ x : ℝ, g₁ x = g₂ x → deriv g₁ x ≠ deriv g₂ x) : h = g₁ ∨ h = g₂ := by
  let U₁ : Set ℝ := {x : ℝ | ∀ᶠ y in 𝓝 x, h y = g₁ y}
  let U₂ : Set ℝ := {x : ℝ | ∀ᶠ y in 𝓝 x, h y = g₂ y}
  have hopen_ev : ∀ P : ℝ → Prop, IsOpen {x : ℝ | ∀ᶠ y in 𝓝 x, P y} := fun P ↦
    isOpen_iff_forall_mem_open.mpr fun _ hx ↦ by
      obtain ⟨t, htP, ht_open, hxt⟩ := eventually_nhds_iff.mp hx
      exact ⟨t, fun _ hz ↦ eventually_nhds_iff.mpr ⟨t, htP, ht_open, hz⟩, ht_open, hxt⟩
  have hbranch : ∀ y : ℝ, h y = g₁ y ∨ h y = g₂ y := fun y ↦
    (mul_eq_zero.mp (hprod y)).imp sub_eq_zero.mp sub_eq_zero.mp
  have hbranch' : ∀ y : ℝ, h y = g₂ y ∨ h y = g₁ y := fun y ↦ (hbranch y).symm
  have hcov : (univ : Set ℝ) ⊆ U₁ ∪ U₂ := fun x _ ↦ by
    by_cases hgg : g₁ x = g₂ x
    · have hh₁ : h x = g₁ x := (hbranch x).elim id fun hx₂ ↦ hx₂.trans hgg.symm
      by_cases hd₂ : deriv h x - deriv g₂ x = 0
      · exact Or.inr (eventually_eq_branch hg₁ hh hbranch' (hh₁.trans hgg)
          (Or.inr fun hd₁ ↦ htrans x hgg (by linarith)))
      · exact Or.inl (eventually_eq_branch hg₂ hh hbranch hh₁ (Or.inr hd₂))
    · exact (hbranch x).imp
        (fun hx₁ ↦ eventually_eq_branch hg₂ hh hbranch hx₁
          (Or.inl fun heq ↦ hgg (hx₁.symm.trans heq)))
        (fun hx₂ ↦ eventually_eq_branch hg₁ hh hbranch' hx₂
          (Or.inl fun heq ↦ hgg (heq.symm.trans hx₂)))
  have hdisj : ¬ ((univ : Set ℝ) ∩ (U₁ ∩ U₂)).Nonempty := fun ⟨x, _, hx₁, hx₂⟩ ↦ by
    have hev : g₁ =ᶠ[𝓝 x] g₂ := Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hx₁) hx₂
    exact htrans x hev.eq_of_nhds hev.deriv.eq_of_nhds
  by_cases hU₂_ne : ((univ : Set ℝ) ∩ U₂).Nonempty
  · have hU₁_emp : ¬ ((univ : Set ℝ) ∩ U₁).Nonempty := fun hU₁_ne ↦
      hdisj (isPreconnected_univ U₁ U₂ (hopen_ev _) (hopen_ev _) hcov hU₁_ne hU₂_ne)
    exact Or.inr (funext fun x ↦ (hcov (mem_univ x)).elim
      (fun hx₁ ↦ absurd ⟨x, mem_univ x, hx₁⟩ hU₁_emp) EventuallyEq.eq_of_nhds)
  · exact Or.inl (funext fun x ↦ (hcov (mem_univ x)).elim
      EventuallyEq.eq_of_nhds (fun hx₂ ↦ absurd ⟨x, mem_univ x, hx₂⟩ hU₂_ne))

private lemma eq_or_neg_of_continuous {D₁ D₂ : ℝ → ℝ} (h₁ : Continuous D₁) (h₂ : Continuous D₂)
    (hne : ∀ s, D₁ s ≠ 0) (halt : ∀ s, D₂ s = D₁ s ∨ D₂ s = -D₁ s) : D₂ = D₁ ∨ D₂ = -D₁ := by
  let S₁ : Set ℝ := {s | D₂ s ≠ -D₁ s}; let S₂ : Set ℝ := {s | D₂ s ≠ D₁ s}
  have hcov : (univ : Set ℝ) ⊆ S₁ ∪ S₂ := fun s _ ↦
    (halt s).imp (fun hp _ ↦ hne s (by linarith)) (fun hn _ ↦ hne s (by linarith))
  have hdisj : ¬ ((univ : Set ℝ) ∩ (S₁ ∩ S₂)).Nonempty := fun ⟨s, _, hs₁, hs₂⟩ ↦
    (halt s).elim hs₂ hs₁
  by_cases hS₂_ne : ((univ : Set ℝ) ∩ S₂).Nonempty
  · have hS₁_emp : ¬ ((univ : Set ℝ) ∩ S₁).Nonempty := fun hS₁_ne ↦ hdisj
      (isPreconnected_univ S₁ S₂ (isOpen_ne_fun h₂ h₁.neg)
        (isOpen_ne_fun h₂ h₁) hcov hS₁_ne hS₂_ne)
    exact Or.inr (funext fun s ↦ (halt s).resolve_left fun hp ↦
      hS₁_emp ⟨s, mem_univ s, fun _ ↦ hne s (by linarith)⟩)
  · exact Or.inl (funext fun s ↦ (halt s).resolve_right fun hn ↦
      hS₂_ne ⟨s, mem_univ s, fun _ ↦ hne s (by linarith)⟩)

private noncomputable def signedSq (u : ℝ) : ℝ := if 0 ≤ u then u ^ 2 else -(u ^ 2)
private lemma signedSq_sq (u : ℝ) : (signedSq u) ^ 2 = u ^ 4 := by
  dsimp only [signedSq]; split_ifs <;> ring

private lemma hasDerivAt_signedSq (u : ℝ) :
    HasDerivAt signedSq (if 0 ≤ u then 2 * u else -(2 * u)) u := by
  have hpow : ∀ w : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * w) w := fun w ↦ by
    simpa using hasDerivAt_pow 2 w
  rcases lt_trichotomy 0 u with hpos | rfl | hneg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h]; refine (hpow u).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with z hz using ite_eq_left_iff.mpr fun h ↦ absurd hz.le h
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 |(0 : ℝ)|) :=
      (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    rw [abs_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, (by simp [signedSq] : signedSq 0 = 0), sub_zero, smul_eq_mul]
    dsimp only [signedSq]; split_ifs with htle <;>
      [rw [abs_of_nonneg htle]; rw [abs_of_neg (not_le.mp htle)]] <;> field_simp [ht]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)]
    refine (hpow u).neg.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with z hz
      using ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)

private lemma contDiff_one_signedSq : ContDiff ℝ 1 signedSq := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun u ↦ (hasDerivAt_signedSq u).differentiableAt, ?_⟩
  rw [show deriv signedSq = fun u : ℝ ↦ if 0 ≤ u then 2 * u else -(2 * u) from
    funext fun u ↦ (hasDerivAt_signedSq u).deriv]
  exact continuous_if_le continuous_const continuous_id
    (continuous_const.mul continuous_id).continuousOn
    (continuous_const.mul continuous_id).neg.continuousOn fun _ h ↦ by subst h; norm_num

private lemma max_abs_pos_of_lt {a b : ℝ} (hab : a < b) : 0 < max |a| |b| :=
  if ha : a = 0 then lt_of_lt_of_le (abs_pos.mpr (by linarith : b ≠ 0)) (le_max_right |a| |b|)
  else lt_of_lt_of_le (abs_pos.mpr ha) (le_max_left |a| |b|)

private lemma isStructurallyNonIdentifiableOn_mono {P X Y Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Θ : Set P} {F : P → X → X}
    {H : X → Y} {icObs : X → Z} {comp : P → (U → ℝ)} {S T : Set U} {θ₁ : P} (hST : S ⊆ T)
    (hT : IsStructurallyNonIdentifiableOn Θ F H icObs comp T θ₁) :
    IsStructurallyNonIdentifiableOn Θ F H icObs comp S θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff] at hT ⊢
  refine ⟨hT.1, fun ⟨_, ε, hε, hloc⟩ ↦ hT.2 ⟨hT.1, ε, hε, fun θ₂ hθ₂ hsame hlt ↦
    hloc θ₂ hθ₂ hsame ?_⟩⟩
  rw [supEdistOn_def] at hlt ⊢
  exact lt_of_le_of_lt
    (iSup₂_le fun _ hu ↦ le_biSup (fun x ↦ edist (comp θ₁ x) (comp θ₂ x)) (hST hu)) hlt

end BranchRigidity

section FunctionToFunction

/-- Planar autonomous vector field `X₁' = f(X₂) + d * X₁`, `X₂' = X₁ - g(X₂)`. -/
def f2fVectorField (θ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 p.2 + θ.2.2 * p.1, p.1 - θ.2.1 p.2)
theorem f2fVectorField_def (θ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ) :
    f2fVectorField θ = fun p : ℝ × ℝ ↦ (θ.1 p.2 + θ.2.2 * p.1, p.1 - θ.2.1 p.2) := by rfl
@[simp] theorem f2fVectorField_apply (θ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ) (p : ℝ × ℝ) :
    f2fVectorField θ p = (θ.1 p.2 + θ.2.2 * p.1, p.1 - θ.2.1 p.2) := by rfl

/-- Admissible `C¹` triplets `(f, g, d)` for the function-to-function model. -/
def f2fAdmissible : Set ((ℝ → ℝ) × (ℝ → ℝ) × ℝ) := {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2.1}
theorem f2fAdmissible_def : f2fAdmissible =
    {θ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2.1} := by rfl
@[simp] theorem mem_f2fAdmissible_iff {θ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ} :
    θ ∈ f2fAdmissible ↔ ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2.1 := by rfl

/-- Compensated function `g₂(x) = g₁(x) + (d₂ - d₁) * x` preserving `X₂` dynamics. -/
def f2fCompensatedG (g₁ : ℝ → ℝ) (d₁ d₂ x : ℝ) : ℝ := g₁ x + (d₂ - d₁) * x
theorem f2fCompensatedG_def (g₁ : ℝ → ℝ) (d₁ d₂ : ℝ) :
    f2fCompensatedG g₁ d₁ d₂ = fun x : ℝ ↦ g₁ x + (d₂ - d₁) * x := by rfl
@[simp] theorem f2fCompensatedG_apply (g₁ : ℝ → ℝ) (d₁ d₂ x : ℝ) :
    f2fCompensatedG g₁ d₁ d₂ x = g₁ x + (d₂ - d₁) * x := by rfl

/-- Compensated function `f₂(x) = f₁(x) + d₁ g₁(x) - d₂ g₁(x) - d₂ (d₂ - d₁) x`. -/
def f2fCompensatedF (f₁ g₁ : ℝ → ℝ) (d₁ d₂ x : ℝ) : ℝ :=
  f₁ x + d₁ * g₁ x - d₂ * g₁ x - d₂ * (d₂ - d₁) * x
theorem f2fCompensatedF_def (f₁ g₁ : ℝ → ℝ) (d₁ d₂ : ℝ) : f2fCompensatedF f₁ g₁ d₁ d₂ =
    fun x : ℝ ↦ f₁ x + d₁ * g₁ x - d₂ * g₁ x - d₂ * (d₂ - d₁) * x := by rfl
@[simp] theorem f2fCompensatedF_apply (f₁ g₁ : ℝ → ℝ) (d₁ d₂ x : ℝ) :
    f2fCompensatedF f₁ g₁ d₁ d₂ x = f₁ x + d₁ * g₁ x - d₂ * g₁ x - d₂ * (d₂ - d₁) * x := by rfl

theorem f2fCompensated_mem_admissible {θ₁ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ f2fAdmissible) (d₂ : ℝ) :
    (f2fCompensatedF θ₁.1 θ₁.2.1 θ₁.2.2 d₂, f2fCompensatedG θ₁.2.1 θ₁.2.2 d₂, d₂) ∈
      f2fAdmissible := by
  rcases mem_f2fAdmissible_iff.mp hθ₁ with ⟨hf₁, hg₁⟩
  rw [mem_f2fAdmissible_iff, f2fCompensatedF_def, f2fCompensatedG_def]
  exact ⟨(((hf₁.add (contDiff_const.mul hg₁)).sub (contDiff_const.mul hg₁)).sub
    (contDiff_const.mul contDiff_id)), hg₁.add (contDiff_const.mul contDiff_id)⟩

/-- Second-order input-output identity `X₂'' = X₂' * (d - g'(X₂)) + f(X₂) + d * g(X₂)`. -/
theorem f2f_secondOrder_io_eq {θ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ} (hg : ContDiff ℝ 1 θ.2.1)
    {J : Set ℝ} {γ : ℝ → ℝ × ℝ} (hγ : IsAutonomousSolutionOn (f2fVectorField θ) J γ)
    {t : ℝ} (ht : t ∈ J) : deriv (deriv (fun s ↦ (γ s).2)) t =
      deriv (fun s ↦ (γ s).2) t * (θ.2.2 - deriv θ.2.1 ((γ t).2)) +
        θ.1 ((γ t).2) + θ.2.2 * θ.2.1 ((γ t).2) := by
  have hev : deriv (fun s ↦ (γ s).2) =ᶠ[𝓝 t] fun s ↦ (γ s).1 - θ.2.1 ((γ s).2) := by
    filter_upwards [hγ.isOpen.mem_nhds ht] with s hs
    simpa [f2fVectorField_apply] using (hγ.hasDerivAt_snd hs).deriv
  have hd_snd : HasDerivAt (fun s ↦ (γ s).2) ((γ t).1 - θ.2.1 ((γ t).2)) t := by
    simpa [f2fVectorField_apply] using hγ.hasDerivAt_snd ht
  have hd_g := (hg.differentiable one_ne_zero ((γ t).2)).hasDerivAt.comp t hd_snd
  have hd2 := ((hγ.hasDerivAt_fst ht).sub hd_g).congr_of_eventuallyEq hev
  rw [hd2.deriv, f2fVectorField_apply, hev.eq_of_nhds]; ring

/-- Eliminating the unobserved state `X₁` shows the compensated triple leaves the `X₂`
second-order input-output equation invariant. -/
theorem f2f_secondOrder_rhs_eq {f₁ g₁ : ℝ → ℝ} {d₁ : ℝ} (d₂ y₂ y₂' : ℝ)
    (hg₁ : DifferentiableAt ℝ g₁ y₂) :
    y₂' * (d₂ - deriv (f2fCompensatedG g₁ d₁ d₂) y₂) + f2fCompensatedF f₁ g₁ d₁ d₂ y₂ +
      d₂ * f2fCompensatedG g₁ d₁ d₂ y₂ = y₂' * (d₁ - deriv g₁ y₂) + f₁ y₂ + d₁ * g₁ y₂ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (d₂ - d₁) * x) (d₂ - d₁) y₂ := by
    simpa using (hasDerivAt_id y₂).const_mul (d₂ - d₁)
  have hdg : HasDerivAt (f2fCompensatedG g₁ d₁ d₂) (deriv g₁ y₂ + (d₂ - d₁)) y₂ := by
    rw [f2fCompensatedG_def]; exact hg₁.hasDerivAt.add hlin
  rw [hdg.deriv, f2fCompensatedF_apply, f2fCompensatedG_apply]; ring

/-- Every choice of `d₂ : ℝ` and its compensated functions `(f₂, g₂, d₂)` produces identical
observed `X₂` trajectories to `(f₁, g₁, d₁)`. -/
theorem sameObservedOutputs_f2f (f₁ g₁ : ℝ → ℝ) (d₁ d₂ : ℝ) :
    SameObservedOutputs f2fVectorField Prod.snd Prod.snd
      (f₁, g₁, d₁) (f2fCompensatedF f₁ g₁ d₁ d₂, f2fCompensatedG g₁ d₁ d₂, d₂) := by
  let L : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun δ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ + δ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact sameObservedOutputs_of_conjugacy (Φ := fun p ↦ L (d₂ - d₁) p) (Ψ := fun p ↦ L (d₁ - d₂) p)
    (Φ' := fun _ ↦ L (d₂ - d₁)) (Ψ' := fun _ ↦ L (d₁ - d₂))
    (fun _ ↦ (L (d₂ - d₁)).hasFDerivAt) (fun _ ↦ (L (d₁ - d₂)).hasFDerivAt)
    (fun _ ↦ Prod.ext (by simp [L]; ring) (by simp [L]))
    (fun _ ↦ Prod.ext (by simp [L]; ring) (by simp [L]; ring))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Structural non-identifiability of `g` on `[a, b]` (`a < b`) in `f2fVectorField`. -/
theorem f2f_isStructurallyNonIdentifiableOn_g {θ₁ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ f2fAdmissible) {a b : ℝ} (hab : a < b) :
    IsStructurallyNonIdentifiableOn f2fAdmissible f2fVectorField Prod.snd Prod.snd
      (fun θ ↦ θ.2.1) (Icc a b) θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let M : ℝ := max |a| |b|; have hM : 0 < M := max_abs_pos_of_lt hab
  let δ : ℝ := ε / (2 * M); have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hM)
  let d₂ : ℝ := θ₁.2.2 + δ
  let θ₂ := (f2fCompensatedF θ₁.1 θ₁.2.1 θ₁.2.2 d₂, f2fCompensatedG θ₁.2.1 θ₁.2.2 d₂, d₂)
  have hsup : supEdistOn (Icc a b) θ₁.2.1 θ₂.2.1 < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (δ := ε / 2) (by linarith) (by linarith) fun x hx ↦ ?_
    rw [show θ₁.2.1 x - θ₂.2.1 x = -δ * x by
      dsimp only [θ₂, d₂]; rw [f2fCompensatedG_apply]; ring, abs_mul, abs_neg, abs_of_pos hδ]
    have hmul := mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hx.1 hx.2) hδ.le
    have hδM : δ * M = ε / 2 := by dsimp only [δ]; field_simp [hM.ne']
    linarith
  have heq := hloc θ₂ (f2fCompensated_mem_admissible hθ₁ d₂)
    (by rcases θ₁ with ⟨f₁, g₁, d₁⟩; exact sameObservedOutputs_f2f f₁ g₁ d₁ d₂) hsup
  let x₀ : ℝ := if a = 0 then b else a
  have hx₀_ne : x₀ ≠ 0 := by dsimp only [x₀]; split_ifs with ha <;> [linarith; exact ha]
  have hdiff₀ : θ₂.2.1 x₀ - θ₁.2.1 x₀ = δ * x₀ := by
    dsimp only [θ₂, d₂]; rw [f2fCompensatedG_apply]; ring
  rw [congrFun heq x₀, sub_self] at hdiff₀; exact mul_ne_zero hδ.ne' hx₀_ne hdiff₀.symm

/-- Structural non-identifiability of `f` on `[a, b]` (`a < b`) in `f2fVectorField`. -/
theorem f2f_isStructurallyNonIdentifiableOn_f {θ₁ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ f2fAdmissible) {a b : ℝ} (hab : a < b) :
    IsStructurallyNonIdentifiableOn f2fAdmissible f2fVectorField Prod.snd Prod.snd
      Prod.fst (Icc a b) θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let h : ℝ → ℝ := fun x ↦ θ₁.2.1 x + θ₁.2.2 * x
  have hh_cont : Continuous h :=
    (mem_f2fAdmissible_iff.mp hθ₁).2.continuous.add (continuous_const.mul continuous_id)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hh_cont.continuousOn
  let M : ℝ := max |a| |b|; have hM : 0 < M := max_abs_pos_of_lt hab
  let K : ℝ := max B 0 + M + 1; have hK_pos : 0 < K := by positivity
  let δ₀ : ℝ := min 1 (ε / (2 * K))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hε (mul_pos zero_lt_two hK_pos))
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_bound : δ₀ * K ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * K))) hK_pos.le
    have hrhs : ε / (2 * K) * K = ε / 2 := by field_simp [hK_pos.ne']
    linarith
  have heq_s : ∀ s : ℝ, |s| = δ₀ →
      θ₁.1 = f2fCompensatedF θ₁.1 θ₁.2.1 θ₁.2.2 (θ₁.2.2 + s) := fun s hs ↦ by
    refine hloc (f2fCompensatedF θ₁.1 θ₁.2.1 θ₁.2.2 (θ₁.2.2 + s),
      f2fCompensatedG θ₁.2.1 θ₁.2.2 (θ₁.2.2 + s), θ₁.2.2 + s)
      (f2fCompensated_mem_admissible hθ₁ _)
      (by rcases θ₁ with ⟨f₁, g₁, d₁⟩; exact sameObservedOutputs_f2f f₁ g₁ d₁ (d₁ + s)) ?_
    refine supEdistOn_lt_ofReal_of_le (δ := ε / 2) (by linarith) (by linarith) fun x hx ↦ ?_
    have hxB : |h x| ≤ max B 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left B 0)
    have hxM : |x| ≤ M := abs_le_max_abs_abs hx.1 hx.2
    rw [show θ₁.1 x - f2fCompensatedF θ₁.1 θ₁.2.1 θ₁.2.2 (θ₁.2.2 + s) x =
      s * h x + s ^ 2 * x by dsimp only [h]; rw [f2fCompensatedF_apply]; ring]
    have htri := abs_add_le (s * h x) (s ^ 2 * x); rw [abs_mul, abs_mul, abs_pow, hs] at htri
    have hs2 : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    have ht1 : δ₀ * |h x| ≤ δ₀ * max B 0 := mul_le_mul_of_nonneg_left hxB hδ₀_pos.le
    have ht2 : δ₀ ^ 2 * |x| ≤ δ₀ * M := le_trans (mul_le_mul_of_nonneg_right hs2 (abs_nonneg x))
      (mul_le_mul_of_nonneg_left hxM hδ₀_pos.le)
    dsimp only [K] at hδ₀_bound; linarith
  let x₀ : ℝ := if a = 0 then b else a
  have hx₀_ne : x₀ ≠ 0 := by dsimp only [x₀]; split_ifs with ha <;> [linarith; exact ha]
  have hp := congrFun (heq_s δ₀ (abs_of_pos hδ₀_pos)) x₀
  have hn := congrFun (heq_s (-δ₀) (by rw [abs_neg, abs_of_pos hδ₀_pos])) x₀
  rw [f2fCompensatedF_apply] at hp hn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hδ₀_pos.ne')) hx₀_ne (by linarith)

/-- Global non-identifiability of `g` under `X₂` observation in `f2fVectorField`. -/
theorem f2f_isGloballyNonIdentifiable_g {θ₁ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ f2fAdmissible) :
    IsGloballyNonIdentifiable f2fAdmissible f2fVectorField Prod.snd Prod.snd (fun θ ↦ θ.2.1) θ₁ :=
  (f2f_isStructurallyNonIdentifiableOn_g hθ₁ zero_lt_one).isGloballyNonIdentifiable

/-- Global non-identifiability of `f` under `X₂` observation in `f2fVectorField`. -/
theorem f2f_isGloballyNonIdentifiable_f {θ₁ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ f2fAdmissible) :
    IsGloballyNonIdentifiable f2fAdmissible f2fVectorField Prod.snd Prod.snd Prod.fst θ₁ :=
  (f2f_isStructurallyNonIdentifiableOn_f hθ₁ zero_lt_one).isGloballyNonIdentifiable

/-- Global non-identifiability of `d` under `X₂` observation in `f2fVectorField`. -/
theorem f2f_isGloballyNonIdentifiable_d {θ₁ : (ℝ → ℝ) × (ℝ → ℝ) × ℝ} (hθ₁ : θ₁ ∈ f2fAdmissible) :
    IsGloballyNonIdentifiable f2fAdmissible f2fVectorField Prod.snd Prod.snd (fun θ ↦ θ.2.2) θ₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, (f2fCompensatedF θ₁.1 θ₁.2.1 θ₁.2.2 (θ₁.2.2 + 1),
    f2fCompensatedG θ₁.2.1 θ₁.2.2 (θ₁.2.2 + 1), θ₁.2.2 + 1),
    f2fCompensated_mem_admissible hθ₁ (θ₁.2.2 + 1),
    by rcases θ₁ with ⟨f₁, g₁, d₁⟩; exact sameObservedOutputs_f2f f₁ g₁ d₁ (d₁ + 1), by simp⟩

end FunctionToFunction

section PureScaling

/-- Planar autonomous vector field `X₁' = f(X₂) - X₁`, `X₂' = (X₁ - 1) * X₂`. -/
def pureScalingVectorField (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p.2 - p.1, (p.1 - 1) * p.2)
theorem pureScalingVectorField_def (f : ℝ → ℝ) :
    pureScalingVectorField f = fun p : ℝ × ℝ ↦ (f p.2 - p.1, (p.1 - 1) * p.2) := by rfl
@[simp] theorem pureScalingVectorField_apply (f : ℝ → ℝ) (p : ℝ × ℝ) :
    pureScalingVectorField f p = (f p.2 - p.1, (p.1 - 1) * p.2) := by rfl

/-- Admissible class of locally invertible unknown functions for `pureScalingVectorField`. -/
def pureScalingAdmissible : Set (ℝ → ℝ) := {f | IsLocallyInvertible f}
theorem pureScalingAdmissible_def : pureScalingAdmissible = {f | IsLocallyInvertible f} := by rfl
@[simp] theorem mem_pureScalingAdmissible_iff {f : ℝ → ℝ} :
    f ∈ pureScalingAdmissible ↔ IsLocallyInvertible f := by rfl

/-- Nonzero argument scaling `x ↦ f (x / k)` preserves `IsLocallyInvertible`. -/
theorem isLocallyInvertible_comp_div {f : ℝ → ℝ} (hf : IsLocallyInvertible f) {k : ℝ}
    (hk : k ≠ 0) : IsLocallyInvertible (fun x : ℝ ↦ f (x / k)) := by
  have hderiv : ∀ y : ℝ, deriv (fun x : ℝ ↦ f (x / k)) y = deriv f (y / k) * (1 / k) := fun y ↦ by
    have hd₁ : HasDerivAt (fun x : ℝ ↦ x / k) (1 / k) y := by
      simpa using (hasDerivAt_id y).div_const k
    exact ((hf.contDiff.differentiable one_ne_zero (y / k)).hasDerivAt.comp y hd₁).deriv
  rw [isLocallyInvertible_iff]
  refine ⟨hf.contDiff_two.comp (contDiff_id.div_const k), fun x hx ↦ ?_⟩
  rw [hderiv x] at hx
  have hfx0 : deriv f (x / k) = 0 := (mul_eq_zero.mp hx).resolve_right (one_div_ne_zero hk)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((isLocallyInvertible_iff.mp hf).2 (x / k) hfx0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ * |k|, mul_pos hδ (abs_pos.mpr hk), fun y hy hyx ↦ ?_⟩
  have hyk_dist : dist (y / k) (x / k) < δ := by
    rw [Real.dist_eq] at hy ⊢; rw [show y / k - x / k = (y - x) / k by ring, abs_div]
    exact (div_lt_iff₀ (abs_pos.mpr hk)).mpr hy
  rw [hderiv y]; exact mul_ne_zero
    (hball hyk_dist fun heq ↦ hyx (by simpa [hk] using congrArg (· * k) heq)) (one_div_ne_zero hk)

/-- Trajectory elimination identity `(γ t).1 = deriv g (u t) * deriv u t / g (u t) + 1` for a
differentiable local left-inverse `g` of `f` around `(γ t).2 ≠ 0`. -/
theorem pureScaling_trajectory_elimination {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {J : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsAutonomousSolutionOn (pureScalingVectorField f) J γ) {t : ℝ}
    (ht : t ∈ J) (hinv : (g ∘ f) =ᶠ[𝓝 ((γ t).2)] id) (hg : DifferentiableAt ℝ g (f ((γ t).2)))
    (hy₂ : (γ t).2 ≠ 0) : let u : ℝ → ℝ := fun s ↦ deriv (fun r ↦ (γ r).1) s + (γ s).1
      (γ t).1 = deriv g (u t) * deriv u t / g (u t) + 1 := by
  intro u
  have hu_ev : u =ᶠ[𝓝 t] fun s ↦ f ((γ s).2) := by
    filter_upwards [hγ.isOpen.mem_nhds ht] with s hs
    dsimp only [u]; rw [(hγ.hasDerivAt_fst hs).deriv, pureScalingVectorField_apply]; ring
  have hd_snd : HasDerivAt (fun s ↦ (γ s).2) (((γ t).1 - 1) * (γ t).2) t := by
    simpa [pureScalingVectorField_apply] using hγ.hasDerivAt_snd ht
  have hdu := ((hf.differentiable one_ne_zero ((γ t).2)).hasDerivAt.comp t
    hd_snd).congr_of_eventuallyEq hu_ev
  have hchain : deriv g (f ((γ t).2)) * deriv f ((γ t).2) = 1 :=
    ((hg.hasDerivAt.comp ((γ t).2)
      (hf.differentiable one_ne_zero ((γ t).2)).hasDerivAt).congr_of_eventuallyEq
      hinv.symm).unique (hasDerivAt_id ((γ t).2))
  have hgf : g (f ((γ t).2)) = (γ t).2 := hinv.eq_of_nhds
  rw [hu_ev.eq_of_nhds, hgf, hdu.deriv]
  have hmul : deriv g (f ((γ t).2)) * (deriv f ((γ t).2) * (((γ t).1 - 1) * (γ t).2)) =
      ((γ t).1 - 1) * (γ t).2 := by linear_combination (((γ t).1 - 1) * (γ t).2) * hchain
  rw [hmul, mul_div_cancel_right₀ _ hy₂]; ring

/-- Scaling `x ↦ f₁ (x / k)` (`k ≠ 0`) preserves observed `X₁` trajectories. -/
theorem sameObservedOutputs_pureScaling (f₁ : ℝ → ℝ) {k : ℝ} (hk : k ≠ 0) :
    SameObservedOutputs pureScalingVectorField Prod.fst Prod.fst f₁ (fun x ↦ f₁ (x / k)) := by
  let Φ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Ψ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact sameObservedOutputs_of_conjugacy
    (Φ := fun p ↦ Φ p) (Ψ := fun p ↦ Ψ p) (Φ' := fun _ ↦ Φ) (Ψ' := fun _ ↦ Ψ)
    (fun _ ↦ Φ.hasFDerivAt) (fun _ ↦ Ψ.hasFDerivAt)
    (fun _ ↦ Prod.ext (by simp [Φ, mul_div_cancel_left₀ _ hk]) (by simp [Φ]; ring))
    (fun _ ↦ Prod.ext (by simp [Ψ, div_eq_inv_mul]) (by simp [Ψ]; ring))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every locally invertible `f₁` is structurally non-identifiable on `[a, b]` (`a < b`) in
`pureScalingVectorField` when only `X₁` is observed. -/
theorem pureScaling_isStructurallyNonIdentifiableOn {f₁ : ℝ → ℝ}
    (hf₁ : f₁ ∈ pureScalingAdmissible) {a b : ℝ} (hab : a < b) :
    IsStructurallyNonIdentifiableOn pureScalingAdmissible
      pureScalingVectorField Prod.fst Prod.fst id (Icc a b) f₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hf₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  have hf₁_inv : IsLocallyInvertible f₁ := mem_pureScalingAdmissible_iff.mp hf₁
  obtain ⟨x₀, hx₀_ball, hx₀_reg⟩ :=
    Metric.dense_iff.mp hf₁_inv.dense_deriv_ne_zero (3 / 2 : ℝ) (1 / 2) (by norm_num)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx₀_ball
  have hx₀_ne : x₀ ≠ 0 := by linarith [hx₀_ball.1]
  let M : ℝ := max |a| |b|; have hM : 0 < M := max_abs_pos_of_lt hab
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := -2 * M) (b := 2 * M) |>.uniformContinuousOn_of_continuous
      hf₁_inv.contDiff.continuous.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hf₁_inv.contDiff.differentiable one_ne_zero x₀).hasDerivAt.eventually_ne
      (c := f₁ x₀) hx₀_reg))
  let s : ℝ := min (1 / 2) (min (η / (4 * M)) (δ / (2 * |x₀|)))
  have hs_pos : 0 < s := lt_min (by norm_num)
    (lt_min (div_pos hη (by linarith)) (div_pos hδ (mul_pos zero_lt_two (abs_pos.mpr hx₀_ne))))
  let k : ℝ := 1 + s; have hk_gt_one : 1 < k := by dsimp only [k]; linarith
  have hk_ne : k ≠ 0 := by linarith
  have hdiv_dist : ∀ z : ℝ, |z - z / k| ≤ |z| * s := fun z ↦ by
    rw [show z - z / k = z * s / k by dsimp only [k]; field_simp [hk_ne]; ring,
      abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos (by linarith : 0 < k)]
    exact div_le_self (mul_nonneg (abs_nonneg z) hs_pos.le) hk_gt_one.le
  have hsup : supEdistOn (Icc a b) f₁ (fun x ↦ f₁ (x / k)) < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (δ := ε / 2) (by linarith) (by linarith) fun x hx ↦ ?_
    have hxM : |x| ≤ M := abs_le_max_abs_abs hx.1 hx.2
    have hxk_abs : |x / k| ≤ M := by
      rw [abs_div, abs_of_pos (by linarith : 0 < k)]
      exact div_le_of_le_mul₀ (by linarith) (by linarith) (by nlinarith)
    have hle : |x| * s ≤ M * (η / (4 * M)) :=
      mul_le_mul hxM (le_trans (min_le_right _ _) (min_le_left _ _)) hs_pos.le hM.le
    have hMη : M * (η / (4 * M)) = η / 4 := by field_simp [hM.ne']
    rw [abs_le] at hxM hxk_abs
    exact (Real.dist_eq (f₁ x) (f₁ (x / k)) ▸ hη_dist x ⟨by linarith, by linarith⟩
      (x / k) ⟨by linarith, by linarith⟩ (by rw [Real.dist_eq]; linarith [hdiv_dist x])).le
  have heq := hloc (fun x ↦ f₁ (x / k))
    (mem_pureScalingAdmissible_iff.mpr (isLocallyInvertible_comp_div hf₁_inv hk_ne))
    (sameObservedOutputs_pureScaling f₁ hk_ne) hsup
  have hle_x₀ : |x₀| * s ≤ |x₀| * (δ / (2 * |x₀|)) :=
    mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (abs_nonneg x₀)
  have hx₀δ : |x₀| * (δ / (2 * |x₀|)) = δ / 2 := by field_simp [(abs_pos.mpr hx₀_ne).ne']
  exact hδ_ne (by rw [dist_comm, Real.dist_eq]; linarith [hdiv_dist x₀])
    (fun hdiv ↦ mul_ne_zero hx₀_ne hs_pos.ne'
      (by have hmul := (div_eq_iff hk_ne).mp hdiv; dsimp only [k] at hmul; linarith))
    (congrFun heq x₀).symm

/-- Every locally invertible `f₁` is structurally non-identifiable on `(a, b)` (`a < b`) in
`pureScalingVectorField` when only `X₁` is observed. -/
theorem pureScaling_isStructurallyNonIdentifiableOn_Ioo {f₁ : ℝ → ℝ}
    (hf₁ : f₁ ∈ pureScalingAdmissible) {a b : ℝ} (hab : a < b) : IsStructurallyNonIdentifiableOn
      pureScalingAdmissible pureScalingVectorField Prod.fst Prod.fst id (Ioo a b) f₁ :=
  isStructurallyNonIdentifiableOn_mono Ioo_subset_Icc_self
    (pureScaling_isStructurallyNonIdentifiableOn hf₁ hab)

/-- Every locally invertible `f₁` is globally non-identifiable under `X₁` observation in
`pureScalingVectorField`. -/
theorem pureScaling_isGloballyNonIdentifiable {f₁ : ℝ → ℝ} (hf₁ : f₁ ∈ pureScalingAdmissible) :
    IsGloballyNonIdentifiable pureScalingAdmissible pureScalingVectorField
      Prod.fst Prod.fst id f₁ :=
  (pureScaling_isStructurallyNonIdentifiableOn hf₁ zero_lt_one).isGloballyNonIdentifiable

end PureScaling

section LocalVsGlobal

/-- Parametric self-activating gene regulatory network `X' = X^2 / (X^2 + K^2) - d * X`. -/
noncomputable def hillGRNVectorField (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  x ^ 2 / (x ^ 2 + p.1 ^ 2) - p.2 * x
theorem hillGRNVectorField_def (p : ℝ × ℝ) :
    hillGRNVectorField p = fun x : ℝ ↦ x ^ 2 / (x ^ 2 + p.1 ^ 2) - p.2 * x := by rfl
@[simp] theorem hillGRNVectorField_apply (p : ℝ × ℝ) (x : ℝ) :
    hillGRNVectorField p x = x ^ 2 / (x ^ 2 + p.1 ^ 2) - p.2 * x := by rfl

/-- Negating `K` preserves observed trajectories in `hillGRNVectorField`. -/
theorem sameObservedOutputs_hillGRN_neg (K d : ℝ) :
    SameObservedOutputs hillGRNVectorField id id (K, d) (-K, d) :=
  sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by simp

/-- Observational equivalence in `hillGRNVectorField` (`K₁ ≠ 0`) forces `d₂ = d₁` and
`K₂ ^ 2 = K₁ ^ 2`. -/
theorem hillGRN_eq_of_sameObservedOutputs {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁.1 ≠ 0)
    (hsame : SameObservedOutputs hillGRNVectorField id id p₁ p₂) :
    p₂.2 = p₁.2 ∧ p₂.1 ^ 2 = p₁.1 ^ 2 := by
  have hv₁ : ContDiff ℝ 1 (hillGRNVectorField p₁) := by
    rw [hillGRNVectorField_def]
    exact ((contDiff_id.pow 2).div ((contDiff_id.pow 2).add contDiff_const) fun _ ↦
      by positivity [sq_pos_of_ne_zero hp₁]).sub (contDiff_const.mul contDiff_id)
  have h1 := vectorField_eq_of_sameObservedOutputs_id hv₁ hsame 1
  have hm1 := vectorField_eq_of_sameObservedOutputs_id hv₁ hsame (-1)
  simp only [hillGRNVectorField_apply] at h1 hm1; refine ⟨by linarith, ?_⟩
  have hfrac : (1 : ℝ) / (1 + p₂.1 ^ 2) = 1 / (1 + p₁.1 ^ 2) := by linarith
  have hpos₁ : 0 < 1 + p₁.1 ^ 2 := by positivity
  have hpos₂ : 0 < 1 + p₂.1 ^ 2 := by positivity
  field_simp [hpos₁.ne', hpos₂.ne'] at hfrac; linarith

/-- Global identifiability of `d` in `hillGRNVectorField` when `K₁ ≠ 0`. -/
theorem hillGRN_isGloballyIdentifiable_d {p₁ : ℝ × ℝ} (hp₁ : p₁.1 ≠ 0) :
    IsGloballyIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id Prod.snd p₁ :=
  isGloballyIdentifiable_iff.mpr
    ⟨hp₁, fun _ _ hsame ↦ (hillGRN_eq_of_sameObservedOutputs hp₁ hsame).1.symm⟩

/-- Global identifiability of `K ^ 2` in `hillGRNVectorField` when `K₁ ≠ 0`. -/
theorem hillGRN_isGloballyIdentifiable_K_sq {p₁ : ℝ × ℝ} (hp₁ : p₁.1 ≠ 0) :
    IsGloballyIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id (fun p ↦ p.1 ^ 2) p₁ :=
  isGloballyIdentifiable_iff.mpr
    ⟨hp₁, fun _ _ hsame ↦ (hillGRN_eq_of_sameObservedOutputs hp₁ hsame).2.symm⟩

/-- Global non-identifiability of `K` in `hillGRNVectorField` when `K₁ ≠ 0`. -/
theorem hillGRN_isGloballyNonIdentifiable_K {p₁ : ℝ × ℝ} (hp₁ : p₁.1 ≠ 0) :
    IsGloballyNonIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id Prod.fst p₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨hp₁, (-p₁.1, p₁.2), neg_ne_zero.mpr hp₁,
    sameObservedOutputs_hillGRN_neg p₁.1 p₁.2, fun hneg ↦ hp₁ (by dsimp at hneg; linarith)⟩

/-- Scalar local identifiability of `K` in `hillGRNVectorField` when `K₁ ≠ 0`. -/
theorem hillGRN_isScalarLocallyIdentifiable_K {p₁ : ℝ × ℝ} (hp₁ : p₁.1 ≠ 0) :
    IsScalarLocallyIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id Prod.fst p₁ :=
  isScalarLocallyIdentifiable_of_two_candidates hp₁ (-p₁.1) fun _ _ hsame ↦
    sq_eq_sq_iff_eq_or_eq_neg.mp (hillGRN_eq_of_sameObservedOutputs hp₁ hsame).2

/-- Global identifiability of `K` in `hillGRNVectorField` under the positivity constraint
`K > 0`. -/
theorem hillGRN_isGloballyIdentifiable_K_of_pos {p₁ : ℝ × ℝ} (hp₁ : 0 < p₁.1) :
    IsGloballyIdentifiable {p : ℝ × ℝ | 0 < p.1} hillGRNVectorField id id Prod.fst p₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hp₁, fun _ (hp₂ : 0 < _) hsame ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hillGRN_eq_of_sameObservedOutputs hp₁.ne' hsame).2).elim
      Eq.symm fun _ ↦ by linarith⟩

/-- Scalar autonomous ODE `X' = f(X) + 1 / f(X)`. -/
noncomputable def reciprocalODEVectorField (f : ℝ → ℝ) (x : ℝ) : ℝ := f x + 1 / f x
theorem reciprocalODEVectorField_def (f : ℝ → ℝ) :
    reciprocalODEVectorField f = fun x : ℝ ↦ f x + 1 / f x := by rfl
@[simp] theorem reciprocalODEVectorField_apply (f : ℝ → ℝ) (x : ℝ) :
    reciprocalODEVectorField f x = f x + 1 / f x := by rfl

/-- Admissible nowhere-vanishing `C¹` functions for `reciprocalODEVectorField`. -/
def reciprocalAdmissible : Set (ℝ → ℝ) := {f | ContDiff ℝ 1 f ∧ ∀ x, f x ≠ 0}
theorem reciprocalAdmissible_def :
    reciprocalAdmissible = {f : ℝ → ℝ | ContDiff ℝ 1 f ∧ ∀ x, f x ≠ 0} := by rfl
@[simp] theorem mem_reciprocalAdmissible_iff {f : ℝ → ℝ} :
    f ∈ reciprocalAdmissible ↔ ContDiff ℝ 1 f ∧ ∀ x, f x ≠ 0 := by rfl

theorem inv_mem_reciprocalAdmissible {f₁ : ℝ → ℝ} (hf₁ : f₁ ∈ reciprocalAdmissible) :
    (fun x ↦ 1 / f₁ x) ∈ reciprocalAdmissible := by
  rcases mem_reciprocalAdmissible_iff.mp hf₁ with ⟨hc, hne⟩
  exact mem_reciprocalAdmissible_iff.mpr
    ⟨contDiff_const.div hc hne, fun x ↦ one_div_ne_zero (hne x)⟩

/-- Reciprocal inversion `x ↦ 1 / f₁ x` produces identical observed dynamics in
`reciprocalODEVectorField`. -/
theorem sameObservedOutputs_reciprocal_inv (f₁ : ℝ → ℝ) :
    SameObservedOutputs reciprocalODEVectorField id id f₁ (fun x ↦ 1 / f₁ x) :=
  sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by
    simp [reciprocalODEVectorField_apply, add_comm]

/-- Global non-identifiability in `reciprocalODEVectorField` whenever `f₁ x ^ 2 ≠ 1` at some
point. -/
theorem reciprocal_isGloballyNonIdentifiable {f₁ : ℝ → ℝ} (hf₁ : f₁ ∈ reciprocalAdmissible)
    (hne_one : ∃ x : ℝ, (f₁ x) ^ 2 ≠ 1) :
    IsGloballyNonIdentifiable reciprocalAdmissible reciprocalODEVectorField id id id f₁ := by
  obtain ⟨x₀, hx₀⟩ := hne_one
  refine isGloballyNonIdentifiable_iff.mpr
    ⟨hf₁, fun x ↦ 1 / f₁ x, inv_mem_reciprocalAdmissible hf₁,
      sameObservedOutputs_reciprocal_inv f₁, fun heq ↦ hx₀ ?_⟩
  have hval : f₁ x₀ = 1 / f₁ x₀ := congrFun heq x₀
  field_simp [(mem_reciprocalAdmissible_iff.mp hf₁).2 x₀] at hval; exact hval

/-- Two-branch classification for `reciprocalODEVectorField` under transverse `{±1}` crossing. -/
theorem reciprocal_eq_or_inv_of_sameObservedOutputs {f₁ f₂ : ℝ → ℝ}
    (hf₁ : f₁ ∈ reciprocalAdmissible) (hf₂ : f₂ ∈ reciprocalAdmissible)
    (htrans : ∀ x : ℝ, (f₁ x) ^ 2 = 1 → deriv f₁ x ≠ 0)
    (hsame : SameObservedOutputs reciprocalODEVectorField id id f₁ f₂) :
    f₂ = f₁ ∨ f₂ = fun x ↦ 1 / f₁ x := by
  rcases mem_reciprocalAdmissible_iff.mp hf₁ with ⟨hc₁, hne₁⟩
  rcases mem_reciprocalAdmissible_iff.mp hf₂ with ⟨hc₂, hne₂⟩
  have hv₁ : ContDiff ℝ 1 (reciprocalODEVectorField f₁) := by
    rw [reciprocalODEVectorField_def]; exact hc₁.add (contDiff_const.div hc₁ hne₁)
  refine eq_or_eq_of_clopen_branches (hc₁.differentiable one_ne_zero)
    ((contDiff_const.div hc₁ hne₁).differentiable one_ne_zero)
    (hc₂.differentiable one_ne_zero) (fun x ↦ ?_) (fun x hx ↦ ?_)
  · have hvec := vectorField_eq_of_sameObservedOutputs_id hv₁ hsame x
    simp only [reciprocalODEVectorField_apply] at hvec; have h₁ := hne₁ x; have h₂ := hne₂ x
    have hpoly : (f₂ x - f₁ x) * (f₁ x * f₂ x - 1) = 0 := by field_simp [h₁, h₂] at hvec; linarith
    have hfac : f₁ x * ((f₂ x - f₁ x) * (f₂ x - 1 / f₁ x)) =
        (f₂ x - f₁ x) * (f₁ x * f₂ x - 1) := by field_simp [h₁]
    exact (mul_eq_zero.mp (hfac.trans hpoly)).resolve_left h₁
  · have h₁ := hne₁ x; have hsq : (f₁ x) ^ 2 = 1 := by field_simp [h₁] at hx; exact hx
    have hdf₁ := htrans x hsq
    have hd_inv : HasDerivAt (fun y : ℝ ↦ (f₁ y)⁻¹) (-deriv f₁ x / (f₁ x) ^ 2) x :=
      ((hc₁.differentiable one_ne_zero x).hasDerivAt).inv h₁
    rw [show (fun y : ℝ ↦ 1 / f₁ y) = fun y ↦ (f₁ y)⁻¹ from funext fun y ↦ one_div (f₁ y),
      hd_inv.deriv, hsq, div_one]; exact fun heq ↦ hdf₁ (by linarith)

/-- Local structural identifiability of `f₁` in `reciprocalODEVectorField` under transverse
`{±1}` crossings. -/
theorem reciprocal_isLocallyIdentifiable {f₁ : ℝ → ℝ} (hf₁ : f₁ ∈ reciprocalAdmissible)
    (htrans : ∀ x : ℝ, (f₁ x) ^ 2 = 1 → deriv f₁ x ≠ 0) :
    IsLocallyIdentifiable reciprocalAdmissible reciprocalODEVectorField id id id f₁ :=
  isLocallyIdentifiable_of_two_candidates hf₁ (fun x ↦ 1 / f₁ x)
    fun _ hf₂ hsame ↦ reciprocal_eq_or_inv_of_sameObservedOutputs hf₁ hf₂ htrans hsame

/-- Instantiation on `Real.exp`: locally identifiable yet globally non-identifiable in
`reciprocalODEVectorField`. -/
theorem reciprocal_exp_locally_not_globally_identifiable :
    IsLocallyIdentifiable reciprocalAdmissible reciprocalODEVectorField id id id Real.exp ∧
    IsGloballyNonIdentifiable reciprocalAdmissible reciprocalODEVectorField id id id
      Real.exp := by
  have hexp : Real.exp ∈ reciprocalAdmissible :=
    mem_reciprocalAdmissible_iff.mpr ⟨Real.contDiff_exp, Real.exp_ne_zero⟩
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  exact ⟨reciprocal_isLocallyIdentifiable hexp fun x _ ↦ by rw [Real.deriv_exp]; positivity,
    reciprocal_isGloballyNonIdentifiable hexp ⟨1, by nlinarith⟩⟩

/-- Tangential branch-switching witness `exp(x^2)` vs `exp(signedSq x)` for `f + 1 / f`. -/
theorem reciprocal_exists_branch_switch :
    ∃ f₁ f₂ : ℝ → ℝ, f₁ ∈ reciprocalAdmissible ∧ f₂ ∈ reciprocalAdmissible ∧
      SameObservedOutputs reciprocalODEVectorField id id f₁ f₂ ∧
      f₂ ≠ f₁ ∧ f₂ ≠ fun x ↦ 1 / f₁ x := by
  let f₁ : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2); let f₂ : ℝ → ℝ := fun x ↦ Real.exp (signedSq x)
  refine ⟨f₁, f₂, mem_reciprocalAdmissible_iff.mpr
      ⟨Real.contDiff_exp.comp (contDiff_id.pow 2), fun _ ↦ Real.exp_ne_zero _⟩,
    mem_reciprocalAdmissible_iff.mpr
      ⟨Real.contDiff_exp.comp contDiff_one_signedSq, fun _ ↦ Real.exp_ne_zero _⟩,
    sameObservedOutputs_of_vectorField_eq id id fun x ↦ ?_,
    fun heq ↦ by have h := Real.exp_injective (congrFun heq (-1)); norm_num [signedSq] at h,
    fun heq ↦ ?_⟩
  · simp only [reciprocalODEVectorField_apply, f₁, f₂, signedSq]
    split_ifs <;> [rfl; rw [Real.exp_neg, inv_eq_one_div, one_div_one_div, add_comm]]
  · have hval : Real.exp (signedSq 1) = Real.exp (-(1 ^ 2 : ℝ)) := by
      simpa [f₁, f₂, Real.exp_neg, one_div] using congrFun heq 1
    have h := Real.exp_injective hval; norm_num [signedSq] at h

end LocalVsGlobal

section AppendixCLocalModels

private lemma sumMul_branch {P : Type*} {F : P → ℝ × ℝ → ℝ × ℝ} {A B : P → ℝ × ℝ → ℝ}
    (hF : ∀ θ p, F θ p = (A θ p + B θ p, A θ p * B θ p)) {θ₁ θ₂ : P}
    (hA₁ : ContDiff ℝ 1 (A θ₁)) (hB₁ : ContDiff ℝ 1 (B θ₁))
    (hsame : SameObservedOutputs F id id θ₁ θ₂) (p : ℝ × ℝ) :
    (A θ₂ p + B θ₂ p = A θ₁ p + B θ₁ p) ∧ (A θ₂ p * B θ₂ p = A θ₁ p * B θ₁ p) := by
  have hv₁ : ContDiff ℝ 1 (F θ₁) := by
    rw [funext (hF θ₁)]; exact (hA₁.add hB₁).prodMk (hA₁.mul hB₁)
  have hvec := vectorField_eq_of_sameObservedOutputs_id hv₁ hsame p
  rw [hF θ₂ p, hF θ₁ p] at hvec; exact ⟨congrArg Prod.fst hvec, congrArg Prod.snd hvec⟩

/-- Scalar sign-ambiguity model `X' = f(X)^2` with observed `X`. -/
def signAmbiguityVectorField (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x) ^ 2
theorem signAmbiguityVectorField_def (f : ℝ → ℝ) :
    signAmbiguityVectorField f = fun x : ℝ ↦ (f x) ^ 2 := by rfl
@[simp] theorem signAmbiguityVectorField_apply (f : ℝ → ℝ) (x : ℝ) :
    signAmbiguityVectorField f x = (f x) ^ 2 := by rfl

/-- Negating `f₁` produces identical observed dynamics in `signAmbiguityVectorField`. -/
theorem sameObservedOutputs_signAmbiguity_neg (f₁ : ℝ → ℝ) :
    SameObservedOutputs signAmbiguityVectorField id id f₁ (-f₁) :=
  sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by simp

/-- Global non-identifiability in `signAmbiguityVectorField` when `f₁` does not vanish
identically. -/
theorem signAmbiguity_isGloballyNonIdentifiable {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hne : ∃ x : ℝ, f₁ x ≠ 0) :
    IsGloballyNonIdentifiable {f | ContDiff ℝ 1 f} signAmbiguityVectorField id id id f₁ := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine isGloballyNonIdentifiable_iff.mpr ⟨hf₁, -f₁, hf₁.neg,
    sameObservedOutputs_signAmbiguity_neg f₁, fun heq ↦ hx₀ ?_⟩
  have hval : f₁ x₀ = -f₁ x₀ := congrFun heq x₀; linarith

/-- Pointwise global identifiability at any zero `f₁ x = 0` in `signAmbiguityVectorField`. -/
theorem signAmbiguity_isGloballyIdentifiable_at_root {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    {x : ℝ} (hx : f₁ x = 0) :
    IsGloballyIdentifiable {f | ContDiff ℝ 1 f} signAmbiguityVectorField id id (fun f ↦ f x) f₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hf₁, fun _ _ hsame ↦ by
    have hv₁ : ContDiff ℝ 1 (signAmbiguityVectorField f₁) := by
      rw [signAmbiguityVectorField_def]; exact hf₁.pow 2
    have hvec := vectorField_eq_of_sameObservedOutputs_id hv₁ hsame x
    simp only [signAmbiguityVectorField_apply, hx, zero_pow two_ne_zero] at hvec
    exact hx.trans (sq_eq_zero_iff.mp hvec).symm⟩

/-- Local structural identifiability in `signAmbiguityVectorField` under simple roots. -/
theorem signAmbiguity_isLocallyIdentifiable {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (htrans : ∀ x : ℝ, f₁ x = 0 → deriv f₁ x ≠ 0) :
    IsLocallyIdentifiable {f | ContDiff ℝ 1 f} signAmbiguityVectorField id id id f₁ := by
  have hv₁ : ContDiff ℝ 1 (signAmbiguityVectorField f₁) := by
    rw [signAmbiguityVectorField_def]; exact hf₁.pow 2
  refine isLocallyIdentifiable_of_two_candidates hf₁ (-f₁)
    fun f₂ (hf₂ : ContDiff ℝ 1 f₂) hsame ↦
      eq_or_eq_of_clopen_branches (hf₁.differentiable one_ne_zero)
        (hf₁.neg.differentiable one_ne_zero) (hf₂.differentiable one_ne_zero)
        (fun x ↦ ?_) (fun x hx ↦ ?_)
  · have hvec := vectorField_eq_of_sameObservedOutputs_id hv₁ hsame x
    simp only [signAmbiguityVectorField_apply, id_eq, Pi.neg_apply] at hvec ⊢
    linear_combination hvec
  · dsimp only [id_eq, Pi.neg_apply] at hx; have hd := htrans x (by linarith)
    rw [((hf₁.differentiable one_ne_zero x).hasDerivAt.neg).deriv]
    exact fun heq ↦ hd (by dsimp only [id_eq] at heq; linarith)

/-- Tangential `C¹` branch-switching witness `x ^ 2` vs `signedSq x` in `f(X)^2`. -/
theorem signAmbiguity_exists_branch_switch :
    ∃ f₁ f₂ : ℝ → ℝ, ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 f₂ ∧
      SameObservedOutputs signAmbiguityVectorField id id f₁ f₂ ∧ f₂ ≠ f₁ ∧ f₂ ≠ -f₁ :=
  ⟨fun x ↦ x ^ 2, signedSq, contDiff_id.pow 2, contDiff_one_signedSq,
    sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by
      simp only [signAmbiguityVectorField_apply, signedSq_sq]; ring,
    fun heq ↦ by have h := congrFun heq (-1); norm_num [signedSq] at h,
    fun heq ↦ by have h := congrFun heq 1; norm_num [signedSq] at h⟩

/-- Two-state function-label permutation model `X₁' = f(X₁) + g(X₁)`, `X₂' = f(X₁) * g(X₁)`. -/
def labelPermVectorField (θ : (ℝ → ℝ) × (ℝ → ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 p.1 + θ.2 p.1, θ.1 p.1 * θ.2 p.1)
theorem labelPermVectorField_def (θ : (ℝ → ℝ) × (ℝ → ℝ)) :
    labelPermVectorField θ = fun p : ℝ × ℝ ↦ (θ.1 p.1 + θ.2 p.1, θ.1 p.1 * θ.2 p.1) := by rfl
@[simp] theorem labelPermVectorField_apply (θ : (ℝ → ℝ) × (ℝ → ℝ)) (p : ℝ × ℝ) :
    labelPermVectorField θ p = (θ.1 p.1 + θ.2 p.1, θ.1 p.1 * θ.2 p.1) := by rfl

/-- Swapping `(f, g)` preserves observed dynamics in `labelPermVectorField`. -/
theorem sameObservedOutputs_labelPerm_swap (θ₁ : (ℝ → ℝ) × (ℝ → ℝ)) :
    SameObservedOutputs labelPermVectorField id id θ₁ θ₁.swap :=
  sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by ext <;> simp [add_comm, mul_comm]

/-- Global non-identifiability of `f` in `labelPermVectorField` when `f ≠ g`. -/
theorem labelPerm_isGloballyNonIdentifiable_fst {θ₁ : (ℝ → ℝ) × (ℝ → ℝ)}
    (hθ₁ : ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2) (hne : θ₁.1 ≠ θ₁.2) :
    IsGloballyNonIdentifiable {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2}
      labelPermVectorField id id Prod.fst θ₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₁.swap, ⟨hθ₁.2, hθ₁.1⟩,
    sameObservedOutputs_labelPerm_swap θ₁, hne⟩

/-- Global non-identifiability of `g` in `labelPermVectorField` when `f ≠ g`. -/
theorem labelPerm_isGloballyNonIdentifiable_snd {θ₁ : (ℝ → ℝ) × (ℝ → ℝ)}
    (hθ₁ : ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2) (hne : θ₁.1 ≠ θ₁.2) :
    IsGloballyNonIdentifiable {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2}
      labelPermVectorField id id Prod.snd θ₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₁.swap, ⟨hθ₁.2, hθ₁.1⟩,
    sameObservedOutputs_labelPerm_swap θ₁, hne.symm⟩

/-- Pointwise global identifiability at coincidence points `θ₁.1 x = θ₁.2 x` in
`labelPermVectorField`. -/
theorem labelPerm_isGloballyIdentifiable_at_coincidence {θ₁ : (ℝ → ℝ) × (ℝ → ℝ)}
    (hθ₁ : ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2) {x : ℝ} (hx : θ₁.1 x = θ₁.2 x) :
    IsGloballyIdentifiable {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2}
      labelPermVectorField id id (fun θ ↦ (θ.1 x, θ.2 x)) θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ _ hsame ↦ by
    obtain ⟨hs, hm⟩ := sumMul_branch labelPermVectorField_apply
      (hθ₁.1.comp contDiff_fst) (hθ₁.2.comp contDiff_fst) hsame (x, 0)
    dsimp only at hs hm; rw [← hx] at hs hm
    rcases eq_of_sum_mul_coincidence hs hm with ⟨h₁, h₂⟩
    exact Prod.ext h₁.symm (hx.symm.trans h₂.symm)⟩

/-- Two-branch classification `θ₂ = θ₁ ∨ θ₂ = θ₁.swap` under transverse coincidence crossings in
`labelPermVectorField`. -/
theorem labelPerm_eq_or_swap_of_sameObservedOutputs {θ₁ θ₂ : (ℝ → ℝ) × (ℝ → ℝ)}
    (hθ₁ : ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2) (hθ₂ : ContDiff ℝ 1 θ₂.1 ∧ ContDiff ℝ 1 θ₂.2)
    (htrans : ∀ x : ℝ, θ₁.1 x = θ₁.2 x → deriv θ₁.1 x ≠ deriv θ₁.2 x)
    (hsame : SameObservedOutputs labelPermVectorField id id θ₁ θ₂) : θ₂ = θ₁ ∨ θ₂ = θ₁.swap := by
  have hsm := fun x ↦ sumMul_branch labelPermVectorField_apply
    (hθ₁.1.comp contDiff_fst) (hθ₁.2.comp contDiff_fst) hsame (x, 0)
  rcases eq_or_eq_of_clopen_branches (hθ₁.1.differentiable one_ne_zero)
    (hθ₁.2.differentiable one_ne_zero) (hθ₂.1.differentiable one_ne_zero)
    (fun x ↦ sub_mul_sub_of_sum_mul_eq (hsm x).1 (hsm x).2) htrans with h₁ | h₂
  · exact Or.inl (Prod.ext h₁ (funext fun x ↦ by have := congrFun h₁ x; linarith [(hsm x).1]))
  · exact Or.inr (Prod.ext h₂ (funext fun x ↦ by
      have := congrFun h₂ x; dsimp only [Prod.swap]; linarith [(hsm x).1]))

/-- Local structural identifiability of `f` under transverse crossings in
`labelPermVectorField`. -/
theorem labelPerm_isLocallyIdentifiable_fst {θ₁ : (ℝ → ℝ) × (ℝ → ℝ)}
    (hθ₁ : ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2)
    (htrans : ∀ x : ℝ, θ₁.1 x = θ₁.2 x → deriv θ₁.1 x ≠ deriv θ₁.2 x) :
    IsLocallyIdentifiable {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2}
      labelPermVectorField id id Prod.fst θ₁ :=
  isLocallyIdentifiable_of_two_candidates hθ₁ θ₁.2 fun _ hθ₂ hsame ↦
    (labelPerm_eq_or_swap_of_sameObservedOutputs hθ₁ hθ₂ htrans hsame).imp
      (congrArg Prod.fst) (congrArg Prod.fst)

/-- Local structural identifiability of `g` under transverse crossings in
`labelPermVectorField`. -/
theorem labelPerm_isLocallyIdentifiable_snd {θ₁ : (ℝ → ℝ) × (ℝ → ℝ)}
    (hθ₁ : ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2)
    (htrans : ∀ x : ℝ, θ₁.1 x = θ₁.2 x → deriv θ₁.1 x ≠ deriv θ₁.2 x) :
    IsLocallyIdentifiable {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2}
      labelPermVectorField id id Prod.snd θ₁ :=
  isLocallyIdentifiable_of_two_candidates hθ₁ θ₁.1 fun _ hθ₂ hsame ↦
    (labelPerm_eq_or_swap_of_sameObservedOutputs hθ₁ hθ₂ htrans hsame).imp
      (congrArg Prod.snd) (congrArg Prod.snd)

/-- Tangential `C¹` branch-switching witness in `labelPermVectorField`. -/
theorem labelPerm_exists_branch_switch :
    ∃ θ₁ θ₂ : (ℝ → ℝ) × (ℝ → ℝ),
      (ContDiff ℝ 1 θ₁.1 ∧ ContDiff ℝ 1 θ₁.2) ∧ (ContDiff ℝ 1 θ₂.1 ∧ ContDiff ℝ 1 θ₂.2) ∧
      SameObservedOutputs labelPermVectorField id id θ₁ θ₂ ∧ θ₂ ≠ θ₁ ∧ θ₂ ≠ θ₁.swap :=
  ⟨(fun x ↦ x ^ 2, fun x ↦ -(x ^ 2)), (signedSq, -signedSq),
    ⟨contDiff_id.pow 2, (contDiff_id.pow 2).neg⟩,
    ⟨contDiff_one_signedSq, contDiff_one_signedSq.neg⟩,
    sameObservedOutputs_of_vectorField_eq id id fun p ↦ Prod.ext (by simp)
      (by simp only [labelPermVectorField_apply, Pi.neg_apply]
          linear_combination signedSq_sq p.1),
    fun heq ↦ by have h := congrFun (congrArg Prod.fst heq) (-1); norm_num [signedSq] at h,
    fun heq ↦ by have h := congrFun (congrArg Prod.fst heq) 1; norm_num [signedSq] at h⟩

/-- Two-state argument-reflection model `X₁' = f(X₁) + f(-X₁)`, `X₂' = f(X₁) * f(-X₁)`. -/
def argReflectVectorField (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p.1 + f (-p.1), f p.1 * f (-p.1))
theorem argReflectVectorField_def (f : ℝ → ℝ) :
    argReflectVectorField f = fun p : ℝ × ℝ ↦ (f p.1 + f (-p.1), f p.1 * f (-p.1)) := by rfl
@[simp] theorem argReflectVectorField_apply (f : ℝ → ℝ) (p : ℝ × ℝ) :
    argReflectVectorField f p = (f p.1 + f (-p.1), f p.1 * f (-p.1)) := by rfl

/-- Reflecting the argument `x ↦ f₁ (-x)` preserves observed dynamics in
`argReflectVectorField`. -/
theorem sameObservedOutputs_argReflect_neg (f₁ : ℝ → ℝ) :
    SameObservedOutputs argReflectVectorField id id f₁ (fun x ↦ f₁ (-x)) :=
  sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by ext <;> simp [add_comm, mul_comm]

/-- Global non-identifiability in `argReflectVectorField` whenever `f₁` is not even. -/
theorem argReflect_isGloballyNonIdentifiable {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hne : ∃ x : ℝ, f₁ x ≠ f₁ (-x)) :
    IsGloballyNonIdentifiable {f | ContDiff ℝ 1 f} argReflectVectorField id id id f₁ := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact isGloballyNonIdentifiable_iff.mpr ⟨hf₁, fun x ↦ f₁ (-x), hf₁.comp contDiff_id.neg,
    sameObservedOutputs_argReflect_neg f₁, fun heq ↦ hx₀ (congrFun heq x₀)⟩

/-- Pointwise global identifiability at even coincidence points `f₁ x = f₁ (-x)` in
`argReflectVectorField`. -/
theorem argReflect_isGloballyIdentifiable_at_coincidence {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    {x : ℝ} (hx : f₁ x = f₁ (-x)) :
    IsGloballyIdentifiable {f | ContDiff ℝ 1 f} argReflectVectorField id id (fun f ↦ f x) f₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hf₁, fun _ _ hsame ↦ by
    obtain ⟨hs, hm⟩ := sumMul_branch (A := fun f p ↦ f p.1) (B := fun f p ↦ f (-p.1))
      argReflectVectorField_apply (hf₁.comp contDiff_fst) (hf₁.comp contDiff_fst.neg) hsame (x, 0)
    dsimp only at hs hm; rw [← hx] at hs hm; exact (eq_of_sum_mul_coincidence hs hm).1.symm⟩

/-- Local structural identifiability in `argReflectVectorField` under transverse coincidence
crossings. -/
theorem argReflect_isLocallyIdentifiable {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (htrans : ∀ x : ℝ, f₁ x = f₁ (-x) → deriv f₁ x ≠ -deriv f₁ (-x)) :
    IsLocallyIdentifiable {f | ContDiff ℝ 1 f} argReflectVectorField id id id f₁ := by
  refine isLocallyIdentifiable_of_two_candidates hf₁ (fun x ↦ f₁ (-x))
    fun f₂ (hf₂ : ContDiff ℝ 1 f₂) hsame ↦
      eq_or_eq_of_clopen_branches (hf₁.differentiable one_ne_zero)
        ((hf₁.comp contDiff_id.neg).differentiable one_ne_zero)
        (hf₂.differentiable one_ne_zero) (fun x ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hs, hm⟩ := sumMul_branch (A := fun f p ↦ f p.1) (B := fun f p ↦ f (-p.1))
      argReflectVectorField_apply (hf₁.comp contDiff_fst) (hf₁.comp contDiff_fst.neg) hsame (x, 0)
    exact sub_mul_sub_of_sum_mul_eq hs hm
  · have hd : HasDerivAt (fun y : ℝ ↦ f₁ (-y)) (deriv f₁ (-x) * (-1)) x :=
      (hf₁.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg
    rw [hd.deriv, mul_neg_one]; exact htrans x hx

/-- Tangential `C¹` branch-switching witness in `argReflectVectorField`. -/
theorem argReflect_exists_branch_switch :
    ∃ f₁ f₂ : ℝ → ℝ, ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 f₂ ∧
      SameObservedOutputs argReflectVectorField id id f₁ f₂ ∧
      f₂ ≠ f₁ ∧ f₂ ≠ fun x ↦ f₁ (-x) := by
  let f₁ : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ x * signedSq (1 - x ^ 2)
  refine ⟨f₁, f₂, contDiff_id.mul ((contDiff_const.sub (contDiff_id.pow 2)).pow 2),
    contDiff_id.mul (contDiff_one_signedSq.comp (contDiff_const.sub (contDiff_id.pow 2))),
    sameObservedOutputs_of_vectorField_eq id id fun p ↦ Prod.ext
      (by simp only [argReflectVectorField_apply, f₁, f₂, neg_sq]; ring)
      (by simp only [argReflectVectorField_apply, f₁, f₂, neg_sq]
          linear_combination p.1 ^ 2 * signedSq_sq (1 - p.1 ^ 2)),
    fun heq ↦ by have h := congrFun heq 2; norm_num [f₁, f₂, signedSq] at h,
    fun heq ↦ by have h := congrFun heq (1 / 2); norm_num [f₁, f₂, signedSq] at h⟩

/-- Planar input-coordinate swap model `X₁' = f(X₁, X₂) + f(X₂, X₁)`,
`X₂' = f(X₁, X₂) * f(X₂, X₁)`. -/
def coordSwapVectorField (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p + f p.swap, f p * f p.swap)
theorem coordSwapVectorField_def (f : ℝ × ℝ → ℝ) :
    coordSwapVectorField f = fun p : ℝ × ℝ ↦ (f p + f p.swap, f p * f p.swap) := by rfl
@[simp] theorem coordSwapVectorField_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coordSwapVectorField f p = (f p + f p.swap, f p * f p.swap) := by rfl

/-- Swapping the two input coordinates preserves observed dynamics in `coordSwapVectorField`. -/
theorem sameObservedOutputs_coordSwap (f₁ : ℝ × ℝ → ℝ) :
    SameObservedOutputs coordSwapVectorField id id f₁ (f₁ ∘ Prod.swap) :=
  sameObservedOutputs_of_vectorField_eq id id fun _ ↦ by ext <;> simp [add_comm, mul_comm]

/-- Global non-identifiability in `coordSwapVectorField` whenever `f₁` is asymmetric. -/
theorem coordSwap_isGloballyNonIdentifiable {f₁ : ℝ × ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hne : ∃ p : ℝ × ℝ, f₁ p ≠ f₁ p.swap) :
    IsGloballyNonIdentifiable {f | ContDiff ℝ 1 f} coordSwapVectorField id id id f₁ := by
  obtain ⟨p₀, hp₀⟩ := hne
  exact isGloballyNonIdentifiable_iff.mpr
    ⟨hf₁, f₁ ∘ Prod.swap, hf₁.comp (contDiff_snd.prodMk contDiff_fst),
      sameObservedOutputs_coordSwap f₁, fun heq ↦ hp₀ (congrFun heq p₀)⟩

/-- Pointwise global identifiability at diagonal/symmetric points `f₁ p = f₁ p.swap` in
`coordSwapVectorField`. -/
theorem coordSwap_isGloballyIdentifiable_at_coincidence {f₁ : ℝ × ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    {p : ℝ × ℝ} (hp : f₁ p = f₁ p.swap) :
    IsGloballyIdentifiable {f | ContDiff ℝ 1 f} coordSwapVectorField id id (fun f ↦ f p) f₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hf₁, fun _ _ hsame ↦ by
    obtain ⟨hs, hm⟩ := sumMul_branch (A := id) (B := fun f q ↦ f q.swap)
      coordSwapVectorField_apply hf₁ (hf₁.comp (contDiff_snd.prodMk contDiff_fst)) hsame p
    dsimp only [id_eq] at hs hm; rw [← hp] at hs hm
    exact (eq_of_sum_mul_coincidence hs hm).1.symm⟩

/-- Under anti-diagonal directional transversality across `{p | f₁ p = f₁ p.swap}`, every
output-equivalent `C¹` function `f₂` satisfies `f₂ = f₁ ∨ f₂ = f₁ ∘ Prod.swap`. -/
theorem coordSwap_eq_or_swap_of_sameObservedOutputs {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂) (htrans : ∀ p : ℝ × ℝ, f₁ p = f₁ p.swap →
      fderiv ℝ f₁ p (1, -1) ≠ fderiv ℝ f₁ p.swap (-1, 1))
    (hsame : SameObservedOutputs coordSwapVectorField id id f₁ f₂) :
    f₂ = f₁ ∨ f₂ = f₁ ∘ Prod.swap := by
  have hsm := fun p ↦ sumMul_branch (A := id) (B := fun f q ↦ f q.swap) coordSwapVectorField_apply
    hf₁ (hf₁.comp (contDiff_snd.prodMk contDiff_fst)) hsame p
  have hslice_pos : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → ∀ s t : ℝ,
      HasDerivAt (fun u ↦ f (s + u, s - u)) (fderiv ℝ f (s + t, s - t) (1, -1)) t :=
    fun f hf s t ↦ by
      have h₁ : HasDerivAt (fun u : ℝ ↦ s + u) 1 t := by simpa using (hasDerivAt_id t).const_add s
      have h₂ : HasDerivAt (fun u : ℝ ↦ s - u) (0 - 1) t :=
        (hasDerivAt_const t s).sub (hasDerivAt_id t)
      rw [zero_sub] at h₂
      exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (h₁.prodMk h₂)
  have hslice_neg : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → ∀ s t : ℝ,
      HasDerivAt (fun u ↦ f (s - u, s + u)) (fderiv ℝ f (s - t, s + t) (-1, 1)) t :=
    fun f hf s t ↦ by
      have h₁ : HasDerivAt (fun u : ℝ ↦ s - u) (0 - 1) t :=
        (hasDerivAt_const t s).sub (hasDerivAt_id t)
      rw [zero_sub] at h₁
      have h₂ : HasDerivAt (fun u : ℝ ↦ s + u) 1 t := by simpa using (hasDerivAt_id t).const_add s
      exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (h₁.prodMk h₂)
  have hslice_alt : ∀ s : ℝ,
      (fun t ↦ f₂ (s + t, s - t)) = (fun t ↦ f₁ (s + t, s - t)) ∨
      (fun t ↦ f₂ (s + t, s - t)) = (fun t ↦ f₁ (s - t, s + t)) := fun s ↦
    eq_or_eq_of_clopen_branches (fun t ↦ (hslice_pos f₁ hf₁ s t).differentiableAt)
      (fun t ↦ (hslice_neg f₁ hf₁ s t).differentiableAt)
      (fun t ↦ (hslice_pos f₂ hf₂ s t).differentiableAt)
      (fun t ↦ sub_mul_sub_of_sum_mul_eq (hsm (s + t, s - t)).1 (hsm (s + t, s - t)).2)
      (fun t ht ↦ by
        rw [(hslice_pos f₁ hf₁ s t).deriv, (hslice_neg f₁ hf₁ s t).deriv]
        exact htrans (s + t, s - t) ht)
  let D₁ : ℝ → ℝ := fun s ↦ fderiv ℝ f₁ (s, s) (1, -1)
  let D₂ : ℝ → ℝ := fun s ↦ fderiv ℝ f₂ (s, s) (1, -1)
  have hneg_vec : ((-1 : ℝ), (1 : ℝ)) = -((1 : ℝ), (-1 : ℝ)) := by ext <;> norm_num
  have hD₁_ne : ∀ s : ℝ, D₁ s ≠ 0 := fun s hs0 ↦ htrans (s, s) rfl (by
    dsimp only [Prod.swap]; rw [hneg_vec, ContinuousLinearMap.map_neg]
    dsimp only [D₁] at hs0; linarith)
  have hD_pos : ∀ s, (fun t ↦ f₂ (s + t, s - t)) = (fun t ↦ f₁ (s + t, s - t)) → D₂ s = D₁ s :=
    fun s hpos ↦ by
      have hd₁ := (hslice_pos f₁ hf₁ s 0).deriv; have hd₂ := (hslice_pos f₂ hf₂ s 0).deriv
      rw [hpos] at hd₂; simpa [D₁, D₂] using hd₂.symm.trans hd₁
  have hD_neg : ∀ s, (fun t ↦ f₂ (s + t, s - t)) = (fun t ↦ f₁ (s - t, s + t)) → D₂ s = -D₁ s :=
    fun s hneg ↦ by
      have hd₁ := (hslice_neg f₁ hf₁ s 0).deriv; have hd₂ := (hslice_pos f₂ hf₂ s 0).deriv
      rw [hneg] at hd₂
      have h0 : fderiv ℝ f₂ (s, s) (1, -1) = fderiv ℝ f₁ (s, s) (-1, 1) := by
        simpa using hd₂.symm.trans hd₁
      rwa [hneg_vec, ContinuousLinearMap.map_neg] at h0
  have hD₁_cont : Continuous D₁ :=
    ((hf₁.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_id)).clm_apply
      continuous_const
  have hD₂_cont : Continuous D₂ :=
    ((hf₂.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_id)).clm_apply
      continuous_const
  have hpair₁ : ∀ x y : ℝ, ((x + y) / 2 + (x - y) / 2, (x + y) / 2 - (x - y) / 2) = (x, y) :=
    fun x y ↦ by ext <;> ring
  have hpair₂ : ∀ x y : ℝ, ((x + y) / 2 - (x - y) / 2, (x + y) / 2 + (x - y) / 2) = (y, x) :=
    fun x y ↦ by ext <;> ring
  rcases eq_or_neg_of_continuous hD₁_cont hD₂_cont hD₁_ne
    (fun s ↦ (hslice_alt s).imp (hD_pos s) (hD_neg s)) with hpos_all | hneg_all
  · refine Or.inl (funext fun ⟨x, y⟩ ↦ (hslice_alt ((x + y) / 2)).elim
      (fun hp ↦ by simpa [hpair₁ x y] using congrFun hp ((x - y) / 2)) fun hn ↦ ?_)
    have h₁ : D₂ ((x + y) / 2) = D₁ ((x + y) / 2) := congrFun hpos_all ((x + y) / 2)
    exact absurd (by linarith [hD_neg ((x + y) / 2) hn]) (hD₁_ne ((x + y) / 2))
  · refine Or.inr (funext fun ⟨x, y⟩ ↦ (hslice_alt ((x + y) / 2)).elim (fun hp ↦ ?_)
      fun hn ↦ by simpa [hpair₁ x y, hpair₂ x y] using congrFun hn ((x - y) / 2))
    have h₁ : D₂ ((x + y) / 2) = -D₁ ((x + y) / 2) := congrFun hneg_all ((x + y) / 2)
    exact absurd (by linarith [hD_pos ((x + y) / 2) hp]) (hD₁_ne ((x + y) / 2))

/-- Local structural identifiability in `coordSwapVectorField` under anti-diagonal
transversality. -/
theorem coordSwap_isLocallyIdentifiable {f₁ : ℝ × ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (htrans : ∀ p : ℝ × ℝ, f₁ p = f₁ p.swap →
      fderiv ℝ f₁ p (1, -1) ≠ fderiv ℝ f₁ p.swap (-1, 1)) :
    IsLocallyIdentifiable {f | ContDiff ℝ 1 f} coordSwapVectorField id id id f₁ :=
  isLocallyIdentifiable_of_two_candidates hf₁ (f₁ ∘ Prod.swap)
    fun _ hf₂ hsame ↦ coordSwap_eq_or_swap_of_sameObservedOutputs hf₁ hf₂ htrans hsame

/-- Instantiation on `Prod.fst`: locally identifiable yet globally non-identifiable in
`coordSwapVectorField`. -/
theorem coordSwap_fst_locally_not_globally_identifiable :
    IsLocallyIdentifiable {f | ContDiff ℝ 1 f} coordSwapVectorField id id id Prod.fst ∧
    IsGloballyNonIdentifiable {f | ContDiff ℝ 1 f} coordSwapVectorField id id id Prod.fst := by
  refine ⟨coordSwap_isLocallyIdentifiable contDiff_fst fun _ _ ↦ ?_,
    coordSwap_isGloballyNonIdentifiable contDiff_fst ⟨(1, 0), by norm_num⟩⟩
  rw [show fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ from
    funext fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv]; norm_num

/-- Tangential `C¹` branch-switching witness in `coordSwapVectorField`. -/
theorem coordSwap_exists_branch_switch :
    ∃ f₁ f₂ : ℝ × ℝ → ℝ, ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 f₂ ∧
      SameObservedOutputs coordSwapVectorField id id f₁ f₂ ∧ f₂ ≠ f₁ ∧ f₂ ≠ f₁ ∘ Prod.swap := by
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) * (p.1 + p.2) ^ 2
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) * signedSq (p.1 + p.2)
  refine ⟨f₁, f₂, (contDiff_fst.sub contDiff_snd).mul ((contDiff_fst.add contDiff_snd).pow 2),
    (contDiff_fst.sub contDiff_snd).mul
      (contDiff_one_signedSq.comp (contDiff_fst.add contDiff_snd)),
    sameObservedOutputs_of_vectorField_eq id id fun p ↦ Prod.ext
      (by simp only [coordSwapVectorField_apply, f₁, f₂, Prod.fst_swap, Prod.snd_swap]
          rw [add_comm p.2 p.1]; ring)
      (by simp only [coordSwapVectorField_apply, f₁, f₂, Prod.fst_swap, Prod.snd_swap]
          rw [add_comm p.2 p.1]; linear_combination (p.1 - p.2) ^ 2 * signedSq_sq (p.1 + p.2)),
    fun heq ↦ by have h := congrFun heq (-1, 0); norm_num [f₁, f₂, signedSq] at h,
    fun heq ↦ by have h := congrFun heq (1, 0); norm_num [f₁, f₂, signedSq] at h⟩

end AppendixCLocalModels

end Papers.arxiv_2606_30289
