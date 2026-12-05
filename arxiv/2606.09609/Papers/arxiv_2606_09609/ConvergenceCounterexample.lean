module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09609.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refutation of Theorem 9 (Local Fourth-Order Convergence of SOS-PDVIRK4)

This module proves under standard Lean axioms that Theorem 9 (`\label{thm:convergence}`,
`PDVI.tex:823-834`) of Huang, Li, and Wang (`arXiv:2606.09609`) is false as stated, even when
all of its hypotheses `(B1)`–`(B4)` hold together with Assumption 1 (`SatisfiesAssCore`),
complex nonsingularity (`IsNonsingular`), the Archimedean condition (`SatisfiesArchimedean`),
and empty singular locus (`Σ = ∅`).

## Mathematical Obstructions

1. **Smooth fold on `Graph(𝒮)` (`cubicCuspPDVI`)**: With `K = [-2, 2]`, `F(x, u) = u³ - x`,
   `f(x, u) = 1 + u`, `x₀ = 0`, and `T = 1/2`, `Graph(𝒮)` over `𝒩 = (-2, 2)` is a single
   connected `C^∞` 1-manifold `u ↦ (u³, u)`, and `𝒮(x) = {x^{1/3}}` is a singleton on `𝒩`.
   However, the projection `(x, u) ↦ x` has a cubic fold at `(0, 0)`, so the closed-loop vector
   field `x ↦ 1 + x^{1/3}` is only `C^{1/3}` at `x = 0`. Every RK4 branch trace suffers a step-1
   error at least `(1/50) h^{4/3}`, refuting `O(h⁴)`.

2. **Piecewise-linear active-set corner (`cornerPDVI`)**: With `K = [0, 2]`, `F(x, u) = u - x`,
   `f(x, u) = 1 + u`, `x₀ = -1/3`, and `T = 1`, `𝒮(x) = {max(0, min(2, x))}` is single-valued
   and globally 1-Lipschitz, yet its derivative jumps across `x = 0` at `t = 1/3`. For step sizes
   `h = 2 / (3 (2 N + 1))` placing the corner at the midpoint of step `N`, every RK4 trace
   incurs an error at least `h² / 24`, refuting `O(h⁴)`.

## Main declarations

- `Papers.«arxiv-2606.09609».exists_isRK4BranchTrace_of_isCompact`: non-vacuous existence of RK4
  branch traces when `K` is compact and `𝒟 = ℝ^n`.
- `Papers.«arxiv-2606.09609».cubicCuspPDVI` and
  `Papers.«arxiv-2606.09609».thm9_counterexample_cubic`: smooth-manifold fold counterexample
  refuting `O(h⁴)` RK4 convergence.
- `Papers.«arxiv-2606.09609».cornerPDVI` and
  `Papers.«arxiv-2606.09609».thm9_corner_counterexample`: globally Lipschitz active-set corner
  witness refuting `O(h⁴)` convergence.

## Source correspondence

- `PDVI.tex:811-834` (`\label{thm:convergence}`): refuted by `thm9_counterexample_cubic` and
  `thm9_corner_counterexample`.
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2606_09609

/-! ### 1. General RK4 Trace Existence and 1D PDVI Helpers -/

section Helpers

variable {n m p : ℕ}

private lemma exists_isClosestSol_of_isCompact {P : PDVISystem n m p}
    (hK : IsCompact P.feasibleSet) (hD : P.paramFeasibleSet = Set.univ)
    (y : Fin n → ℝ) (uPrev : Fin m → ℝ) :
    ∃ uSel : Fin m → ℝ, P.IsClosestSol y uPrev uSel := by
  have hne : (P.solSet y).Nonempty := by rw [← P.mem_paramFeasibleSet_iff, hD]; trivial
  have hcomp : IsCompact (P.solSet y) :=
    hK.of_isClosed_subset (P.isClosed_solSet y) (P.solSet_subset_feasibleSet y)
  have htoLp : Continuous (fun v : Fin m → ℝ ↦ WithLp.toLp 2 v) :=
    LinearMap.continuous_of_finiteDimensional
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
  obtain ⟨uSel, huMem, huMin⟩ :=
    hcomp.exists_isMinOn hne (htoLp.dist continuous_const).continuousOn
  exact ⟨uSel, P.isClosestSol_iff.mpr ⟨huMem, fun v hv ↦ huMin hv⟩⟩

/-- When `P.feasibleSet` is compact and `P.paramFeasibleSet = Set.univ`, every initial pair
`(x₀, u₀)` with `u₀ ∈ P.solSet x₀` extends to a full RK4 branch trace for any step size `h`. -/
theorem exists_isRK4BranchTrace_of_isCompact {P : PDVISystem n m p}
    (hK : IsCompact P.feasibleSet) (hD : P.paramFeasibleSet = Set.univ)
    (h : ℝ) (x₀ : Fin n → ℝ) {u₀ : Fin m → ℝ} (hu₀ : u₀ ∈ P.solSet x₀) :
    ∃ (xSeq : ℕ → Fin n → ℝ) (uSeq : ℕ → Fin m → ℝ),
      uSeq 0 = u₀ ∧ P.IsRK4BranchTrace h x₀ xSeq uSeq := by
  classical
  let pick (y : Fin n → ℝ) (uPrev : Fin m → ℝ) : Fin m → ℝ :=
    (exists_isClosestSol_of_isCompact hK hD y uPrev).choose
  have hpick (y : Fin n → ℝ) (uPrev : Fin m → ℝ) : P.IsClosestSol y uPrev (pick y uPrev) :=
    (exists_isClosestSol_of_isCompact hK hD y uPrev).choose_spec
  let step : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) := fun ⟨y₁, uP⟩ ↦
    let v₁ := pick y₁ uP; let y₂ := y₁ + (h / 2) • P.evalf y₁ v₁
    let v₂ := pick y₂ v₁; let y₃ := y₁ + (h / 2) • P.evalf y₂ v₂
    let v₃ := pick y₃ v₂; let y₄ := y₁ + h • P.evalf y₃ v₃
    let v₄ := pick y₄ v₃
    let xNext := y₁ + (h / 6) •
      (P.evalf y₁ v₁ + (2 : ℝ) • P.evalf y₂ v₂ + (2 : ℝ) • P.evalf y₃ v₃ + P.evalf y₄ v₄)
    (xNext, pick xNext v₄)
  let seq : ℕ → (Fin n → ℝ) × (Fin m → ℝ) := fun k ↦ Nat.rec (x₀, u₀) (fun _ q ↦ step q) k
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, P.isRK4BranchTrace_iff.mpr ⟨rfl, hu₀, ?_⟩⟩
  intro k
  let y₁ := (seq k).1; let v₁ := pick y₁ (seq k).2
  let y₂ := y₁ + (h / 2) • P.evalf y₁ v₁; let v₂ := pick y₂ v₁
  let y₃ := y₁ + (h / 2) • P.evalf y₂ v₂; let v₃ := pick y₃ v₂
  let y₄ := y₁ + h • P.evalf y₃ v₃; let v₄ := pick y₄ v₃
  exact ⟨v₁, v₂, v₃, v₄, hpick y₁ (seq k).2, hpick y₂ v₁, hpick y₃ v₂, hpick y₄ v₃, rfl,
    hpick _ v₄⟩

private lemma isNonsingular_interval_constraints {a b : ℝ} (hab : a ≠ b) (P : PDVISystem 1 1 2)
    (hg0 : P.g 0 = MvPolynomial.X 0 - MvPolynomial.C a)
    (hg1 : P.g 1 = MvPolynomial.C b - MvPolynomial.X 0) :
    P.IsNonsingular := by
  rw [P.isNonsingular_iff]
  intro z
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hval0 : MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g 0)) =
      z 0 - (a : ℂ) := by simp [hg0]
  have hval1 : MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g 1)) =
      (b : ℂ) - z 0 := by simp [hg1]
  have hsub : ∀ j : {k : Fin 2 // MvPolynomial.eval z
      (MvPolynomial.map (algebraMap ℝ ℂ) (P.g k)) = 0}, j = i := by
    rintro ⟨j, hj⟩; rcases i with ⟨k, hk⟩; apply Subtype.ext
    fin_cases j <;> fin_cases k
    · rfl
    · change MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g 0)) = 0 at hj
      change MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g 1)) = 0 at hk
      rw [hval0] at hj; rw [hval1] at hk
      exact absurd (Complex.ofReal_injective (by linear_combination -hj - hk)) hab
    · change MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g 1)) = 0 at hj
      change MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) (P.g 0)) = 0 at hk
      rw [hval1] at hj; rw [hval0] at hk
      exact absurd (Complex.ofReal_injective (by linear_combination -hk - hj)) hab
    · rfl
  have hsum := congr_fun hc 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single i (fun b _ hbi ↦ absurd (hsub b) hbi)
    (fun h ↦ absurd (Finset.mem_univ i) h)] at hsum
  have hnz : MvPolynomial.eval z
      (MvPolynomial.pderiv 0 (MvPolynomial.map (algebraMap ℝ ℂ) (P.g i.1))) ≠ 0 := by
    rcases i with ⟨k, _⟩; fin_cases k <;> simp [hg0, hg1]
  exact (mul_eq_zero.mp hsum).resolve_right hnz

private lemma solSet_eq_singleton_interval {P : PDVISystem 1 1 2} {a b : ℝ} (hab : a ≤ b)
    {φ ψ : ℝ → ℝ} (hmono : StrictMono φ) (hinv : ∀ r, φ (ψ r) = r)
    (hK : ∀ u : Fin 1 → ℝ, u ∈ P.feasibleSet ↔ a ≤ u 0 ∧ u 0 ≤ b)
    (hF : ∀ x u : Fin 1 → ℝ, P.evalF x u 0 = φ (u 0) - x 0) (x : Fin 1 → ℝ) :
    P.solSet x = {![max a (min b (ψ (x 0)))]} := by
  ext u
  rw [PDVISystem.mem_solSet_iff, Set.mem_singleton_iff]
  simp only [hK, Fin.sum_univ_one, hF]
  let s := max a (min b (ψ (x 0)))
  have hs_b : a ≤ s ∧ s ≤ b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  constructor
  · rintro ⟨⟨hu1, hu2⟩, hvi⟩
    have hu_eq : u 0 = s := by
      by_cases hlt : ψ (x 0) < a
      · have hs : s = a := by dsimp [s]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
        rw [hs]; by_contra hne
        have hgt : a < u 0 := lt_of_le_of_ne hu1 (Ne.symm hne)
        have h1 : x 0 < φ (u 0) := by simpa [hinv] using hmono (lt_trans hlt hgt)
        have ht := hvi ![a] ⟨le_rfl, hab⟩; simp only [Matrix.cons_val_zero] at ht; nlinarith
      · by_cases hgt : b < ψ (x 0)
        · have hs : s = b := by dsimp [s]; rw [min_eq_left hgt.le, max_eq_right hab]
          rw [hs]; by_contra hne
          have hlt2 : u 0 < b := lt_of_le_of_ne hu2 hne
          have h1 : φ (u 0) < x 0 := by simpa [hinv] using hmono (lt_trans hlt2 hgt)
          have ht := hvi ![b] ⟨hab, le_rfl⟩; simp only [Matrix.cons_val_zero] at ht; nlinarith
        · have hge := not_lt.mp hlt; have hle := not_lt.mp hgt
          have hs : s = ψ (x 0) := by dsimp [s]; rw [min_eq_right hle, max_eq_right hge]
          rw [hs]
          have ht := hvi ![ψ (x 0)] ⟨hge, hle⟩; simp only [Matrix.cons_val_zero] at ht
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h1
          · have h2 : φ (u 0) < x 0 := by simpa [hinv] using hmono h1
            nlinarith
          · have h2 : x 0 < φ (u 0) := by simpa [hinv] using hmono h1
            nlinarith
    ext i; rw [Fin.eq_zero i]; exact hu_eq
  · rintro rfl
    refine ⟨hs_b, fun z hz ↦ ?_⟩
    change 0 ≤ (φ s - x 0) * (z 0 - s)
    by_cases hlt : ψ (x 0) < a
    · have hs : s = a := by dsimp [s]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      rw [hs]; have h1 : x 0 < φ a := by simpa [hinv] using hmono hlt
      nlinarith [hz.1]
    · by_cases hgt : b < ψ (x 0)
      · have hs : s = b := by dsimp [s]; rw [min_eq_left hgt.le, max_eq_right hab]
        rw [hs]; have h1 : φ b < x 0 := by simpa [hinv] using hmono hgt
        nlinarith [hz.2]
      · have hs : s = ψ (x 0) := by
          dsimp [s]; rw [min_eq_right (not_lt.mp hgt), max_eq_right (not_lt.mp hlt)]
        rw [hs, hinv]; simp

private lemma rk4_step_scalar {P : PDVISystem 1 1 2} {ψ : ℝ → ℝ}
    (hf : ∀ y w, P.evalf y w 0 = 1 + w 0) (hS : ∀ y, P.solSet y = {![ψ (y 0)]})
    {h : ℝ} {x₀ : Fin 1 → ℝ} {xSeq uSeq : ℕ → Fin 1 → ℝ}
    (htrace : P.IsRK4BranchTrace h x₀ xSeq uSeq) (k : ℕ) :
    let y₁ := xSeq k 0; let v₁ := ψ y₁
    let y₂ := y₁ + (h / 2) * (1 + v₁); let v₂ := ψ y₂
    let y₃ := y₁ + (h / 2) * (1 + v₂); let v₃ := ψ y₃
    let y₄ := y₁ + h * (1 + v₃); let v₄ := ψ y₄
    xSeq (k + 1) 0 =
      y₁ + (h / 6) * ((1 + v₁) + 2 * (1 + v₂) + 2 * (1 + v₃) + (1 + v₄)) := by
  obtain ⟨_, _, hstep⟩ := (P.isRK4BranchTrace_iff).mp htrace
  obtain ⟨v₁, v₂, v₃, v₄, hv₁, hv₂, hv₃, hv₄, hxnext, _⟩ := hstep k
  have hcl : ∀ {y uP v : Fin 1 → ℝ}, P.IsClosestSol y uP v → v 0 = ψ (y 0) := by
    intro y uP v hcl
    have hmem : v ∈ ({![ψ (y 0)]} : Set (Fin 1 → ℝ)) := hS y ▸ (P.isClosestSol_iff.mp hcl).1
    rw [Set.mem_singleton_iff.mp hmem]; rfl
  have e1 : v₁ 0 = ψ (xSeq k 0) := hcl hv₁
  have e2 : v₂ 0 = ψ (xSeq k 0 + (h / 2) * (1 + ψ (xSeq k 0))) := by
    rw [hcl hv₂]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf, e1]
  have e3 : v₃ 0 = ψ (xSeq k 0 + (h / 2) * (1 + v₂ 0)) := by
    rw [hcl hv₃]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf]
  have e4 : v₄ 0 = ψ (xSeq k 0 + h * (1 + v₃ 0)) := by
    rw [hcl hv₄]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf]
  have hx := congr_fun hxnext 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf] at hx
  dsimp only; rw [hx, e4, e3, e2, e1]

private lemma hasDerivAt_fin1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (![f s] : Fin 1 → ℝ)) ![f'] t := by
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hL := L.hasFDerivAt.comp_hasDerivAt t hf
  have hfn : (⇑L ∘ f) = (fun s ↦ (![f s] : Fin 1 → ℝ)) := by ext s i; rw [Fin.eq_zero i]; rfl
  have hval : L f' = (![f'] : Fin 1 → ℝ) := by ext i; rw [Fin.eq_zero i]; rfl
  rwa [hfn, hval] at hL

private lemma isCaratheodorySol_of_c1_scalar {P : PDVISystem 1 1 2} {T x₀ M : ℝ}
    {xS uS : ℝ → ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hf : ∀ y w, P.evalf y w 0 = 1 + w 0)
    (hu_cont : Continuous uS) (hx0 : xS 0 = x₀)
    (hu_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, |uS t| ≤ M)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt xS (1 + uS t) t)
    (hvi : ∀ t ∈ Set.Icc (0 : ℝ) T, ![uS t] ∈ P.solSet ![xS t]) :
    P.IsCaratheodorySol T ![x₀] (fun t ↦ ![xS t]) (fun t ↦ ![uS t]) := by
  rw [PDVISystem.isCaratheodorySol_iff]
  have hderiv_v : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ (![xS s] : Fin 1 → ℝ)) (P.evalf ![xS t] ![uS t]) t := by
    intro t ht
    have hEq : (![1 + uS t] : Fin 1 → ℝ) = P.evalf ![xS t] ![uS t] := by
      ext i; rw [Fin.eq_zero i, hf]; rfl
    exact hEq ▸ hasDerivAt_fin1 (hderiv t ht)
  have hcont_f : ContinuousOn (fun s ↦ P.evalf ![xS s] ![uS s]) (Set.Icc 0 T) := by
    refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
    rw [Fin.eq_zero i]
    have heq : (fun s ↦ P.evalf ![xS s] ![uS s] 0) = fun s ↦ 1 + uS s := by
      ext s; rw [hf]; rfl
    rw [heq]; exact continuous_const.add hu_cont
  refine ⟨hT, ?_, (continuous_pi fun i ↦ by fin_cases i; exact hu_cont).measurable.nullMeasurable,
    ?_, ae_restrict_of_forall_mem measurableSet_Icc hderiv_v,
    ae_restrict_of_forall_mem measurableSet_Icc hvi, by ext i; fin_cases i; exact hx0⟩
  · rw [ODE.isAbsolutelyContinuousOn_iff]
    refine ⟨fun s ↦ P.evalf ![xS s] ![uS s], hcont_f.intervalIntegrable_of_Icc hT.le,
      fun t ht ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv_v s
        (Set.uIcc_of_le hT.le ▸ Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht) hs))
      ((hcont_f.intervalIntegrable_of_Icc hT.le).mono_set
        (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
    abel_nf at hftc ⊢; rw [hftc]; abel
  · refine ⟨M, ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg hM]
    intro i; fin_cases i; simpa [Real.norm_eq_abs] using hu_bdd t ht

private lemma isCaratheodorySol_eq_integral_scalar {P : PDVISystem 1 1 2}
    {T : ℝ} {x₀ : Fin 1 → ℝ} {x u : ℝ → Fin 1 → ℝ} {ψ : ℝ → ℝ}
    (hsol : P.IsCaratheodorySol T x₀ x u)
    (hf : ∀ y w, P.evalf y w 0 = 1 + w 0) (hS : ∀ y, P.solSet y = {![ψ (y 0)]}) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, x t 0 = x₀ 0 + ∫ s in (0 : ℝ)..t, (1 + ψ (x s 0)) := by
  obtain ⟨hT, hAC, _, _, hderiv, hvi, hx0⟩ := (P.isCaratheodorySol_iff).mp hsol
  obtain ⟨v, hv_int, hv_rep⟩ := (ODE.isAbsolutelyContinuousOn_iff).mp hAC
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t 0 = 1 + ψ (x t 0) := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hv_rep,
      hderiv, hvi] with t hvt hdt hut
    have hveq : v t = P.evalf (x t) (u t) := hvt.unique hdt
    have hueq : u t = ![ψ (x t 0)] := Set.mem_singleton_iff.mp (hS (x t) ▸ hut)
    rw [hveq, hf, hueq]; rfl
  intro t ht
  have hrep_t := congr_fun (hv_rep t ht) 0
  rw [Pi.add_apply, hx0] at hrep_t
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hproj_int : (∫ s in (0 : ℝ)..t, v s) 0 = ∫ s in (0 : ℝ)..t, v s 0 := by
    have hv_sub := hv_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
    simpa [proj0] using (proj0.intervalIntegral_comp_comm hv_sub).symm
  rw [hrep_t, hproj_int]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le ht.1]
  have hsub : Set.Ioc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hae_eq)]
    with s hs hsm using hs hsm

end Helpers

/-! ### 2. Real Cube Root Helper -/

section RealCbrt

/-- The signed real cube root `r ↦ sign(r) |r|^{1/3}`. -/
noncomputable def realCbrt (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ ((1 : ℝ) / 3) else -((-r) ^ ((1 : ℝ) / 3))

theorem realCbrt_def :
    realCbrt = fun r ↦ if 0 ≤ r then r ^ ((1 : ℝ) / 3) else -((-r) ^ ((1 : ℝ) / 3)) := by rfl

theorem realCbrt_apply (r : ℝ) :
    realCbrt r = if 0 ≤ r then r ^ ((1 : ℝ) / 3) else -((-r) ^ ((1 : ℝ) / 3)) := by rfl

theorem realCbrt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : realCbrt r = r ^ ((1 : ℝ) / 3) := by
  rw [realCbrt_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

theorem realCbrt_of_neg {r : ℝ} (hr : r < 0) : realCbrt r = -((-r) ^ ((1 : ℝ) / 3)) := by
  rw [realCbrt_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)

@[simp]
theorem realCbrt_zero : realCbrt 0 = 0 := by simp [realCbrt_of_nonneg]

@[simp]
theorem realCbrt_pow_three (r : ℝ) : realCbrt r ^ 3 = r := by
  by_cases hr : 0 ≤ r
  · rw [realCbrt_of_nonneg hr, ← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  · have hneg : r < 0 := not_le.mp hr
    rw [realCbrt_of_neg hneg]
    have hpow : ((-r) ^ ((1 : ℝ) / 3)) ^ 3 = -r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    calc (-((-r) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-r) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      _ = r := by rw [hpow]; ring

private lemma strictMono_pow_three : StrictMono (fun u : ℝ ↦ u ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

theorem pow_three_eq_iff (u r : ℝ) : u ^ 3 = r ↔ u = realCbrt r :=
  ⟨fun h ↦ strictMono_pow_three.injective (h.trans (realCbrt_pow_three r).symm),
   fun h ↦ h ▸ realCbrt_pow_three r⟩

theorem continuous_realCbrt : Continuous realCbrt := by
  have h1 : Continuous (fun r : ℝ ↦ r ^ ((1 : ℝ) / 3)) :=
    Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h2 : Continuous (fun r : ℝ ↦ -((-r) ^ ((1 : ℝ) / 3))) := (h1.comp continuous_neg).neg
  rw [realCbrt_def]
  exact Continuous.if_le h1 h2 continuous_const continuous_id fun r hr ↦ by
    have : r = 0 := hr.symm; subst this; norm_num

end RealCbrt

/-! ### 3. Primary Smooth-Manifold Counterexample (`cubicCuspPDVI`) -/

section CubicCusp

/-- Primary smooth-manifold PDVI counterexample to Theorem 9:
`K = [-2, 2]`, `F(x, u) = u³ - x`, `f(x, u) = 1 + u`, `x₀ = 0`, `T = 1/2`. -/
noncomputable def cubicCuspPDVI : PDVISystem 1 1 2 where
  f := ![1 + MvPolynomial.X (Sum.inr 0)]
  F := ![MvPolynomial.X (Sum.inr 0) ^ 3 - MvPolynomial.X (Sum.inl 0)]
  g := ![MvPolynomial.X 0 + 2, 2 - MvPolynomial.X 0]

/-- Open neighborhood `𝒩 = (-2, 2)` of the exact trajectory for `cubicCuspPDVI`. -/
def cubicCuspNbhd : Set (Fin 1 → ℝ) := {x | -2 < x 0 ∧ x 0 < 2}

theorem cubicCuspNbhd_def : cubicCuspNbhd = {x : Fin 1 → ℝ | -2 < x 0 ∧ x 0 < 2} := by rfl

@[simp]
theorem mem_cubicCuspNbhd_iff {x : Fin 1 → ℝ} : x ∈ cubicCuspNbhd ↔ -2 < x 0 ∧ x 0 < 2 :=
  Iff.rfl

theorem isOpen_cubicCuspNbhd : IsOpen cubicCuspNbhd :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)

theorem cubicCuspPDVI_evalf (x u : Fin 1 → ℝ) : cubicCuspPDVI.evalf x u 0 = 1 + u 0 := by
  simp [cubicCuspPDVI]

theorem cubicCuspPDVI_evalF (x u : Fin 1 → ℝ) : cubicCuspPDVI.evalF x u 0 = u 0 ^ 3 - x 0 := by
  simp [cubicCuspPDVI]

theorem cubicCuspPDVI_mem_feasibleSet_iff {u : Fin 1 → ℝ} :
    u ∈ cubicCuspPDVI.feasibleSet ↔ -2 ≤ u 0 ∧ u 0 ≤ 2 := by
  rw [PDVISystem.mem_feasibleSet_iff, Fin.forall_fin_two]
  have h0 : cubicCuspPDVI.evalg u 0 = u 0 + 2 := by simp [cubicCuspPDVI]
  have h1 : cubicCuspPDVI.evalg u 1 = 2 - u 0 := by simp [cubicCuspPDVI]
  rw [h0, h1]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith

theorem cubicCuspPDVI_feasibleSet_eq :
    cubicCuspPDVI.feasibleSet = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-2 : ℝ) 2) := by
  ext u
  rw [cubicCuspPDVI_mem_feasibleSet_iff]
  simp only [Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_Icc]

theorem cubicCuspPDVI_interior_nonempty : (interior cubicCuspPDVI.feasibleSet).Nonempty := by
  refine ⟨![0], mem_interior.mpr ⟨cubicCuspNbhd, ?_, isOpen_cubicCuspNbhd, by norm_num⟩⟩
  intro u hu; rw [cubicCuspPDVI_mem_feasibleSet_iff]; exact ⟨hu.1.le, hu.2.le⟩

theorem cubicCuspPDVI_isNonsingular : cubicCuspPDVI.IsNonsingular := by
  refine isNonsingular_interval_constraints (a := -2) (b := 2) (by norm_num) cubicCuspPDVI ?_ ?_
  · change MvPolynomial.X 0 + 2 = MvPolynomial.X 0 - MvPolynomial.C (-2 : ℝ)
    rw [map_neg, map_ofNat, sub_neg_eq_add]
  · change 2 - MvPolynomial.X 0 = MvPolynomial.C (2 : ℝ) - MvPolynomial.X 0; rw [map_ofNat]

theorem cubicCuspPDVI_assCore : cubicCuspPDVI.SatisfiesAssCore := by
  refine ⟨⟨![0], cubicCuspPDVI_mem_feasibleSet_iff.mpr (by norm_num)⟩, ?_,
    fun u _ ↦ PDVISystem.IsNonsingular.hasLICQAt cubicCuspPDVI cubicCuspPDVI_isNonsingular u⟩
  rw [cubicCuspPDVI_feasibleSet_eq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem cubicCuspPDVI_satisfiesArchimedean : cubicCuspPDVI.SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  let p0 : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (1 / 2 : ℝ) * (2 - MvPolynomial.X 0)
  let p1 : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (1 / 2 : ℝ) * (2 + MvPolynomial.X 0)
  refine ⟨4, by norm_num, 0, ![p0 ^ 2, p1 ^ 2], IsSumSq.zero,
    fun i ↦ by fin_cases i <;> exact (IsSquare.sq _).isSumSq, ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  change MvPolynomial.C (4 : ℝ) - MvPolynomial.X 0 ^ 2 =
    0 + (p0 ^ 2 * (MvPolynomial.X 0 + 2) + p1 ^ 2 * (2 - MvPolynomial.X 0))
  have h4 : (MvPolynomial.C (4 : ℝ) : MvPolynomial (Fin 1) ℝ) = 4 := map_ofNat _ 4
  have hhalf : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) ^ 2 =
      MvPolynomial.C (1 / 4 : ℝ) := by rw [← map_pow]; norm_num
  have hq : (4 : MvPolynomial (Fin 1) ℝ) * MvPolynomial.C (1 / 4 : ℝ) = 1 := by
    rw [← h4, ← map_mul]; norm_num
  dsimp [p0, p1]; rw [h4, mul_pow, mul_pow, hhalf]
  calc (4 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.X 0 ^ 2
      = ((4 : MvPolynomial (Fin 1) ℝ) * MvPolynomial.C (1 / 4 : ℝ)) *
          (4 - MvPolynomial.X 0 ^ 2) := by rw [hq, one_mul]
    _ = 0 + (MvPolynomial.C (1 / 4 : ℝ) * (2 - MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 0 + 2) +
          MvPolynomial.C (1 / 4 : ℝ) * (2 + MvPolynomial.X 0) ^ 2 * (2 - MvPolynomial.X 0)) := by
        ring

/-- Clamped real cube-root control map `x ↦ clamp_{[-2, 2]}(x^{1/3})`. -/
noncomputable def cubicCuspSolMap (r : ℝ) : ℝ := max (-2) (min 2 (realCbrt r))

theorem cubicCuspSolMap_def :
    cubicCuspSolMap = fun r ↦ max (-2) (min 2 (realCbrt r)) := by rfl

theorem cubicCuspSolMap_apply (r : ℝ) :
    cubicCuspSolMap r = max (-2) (min 2 (realCbrt r)) := by rfl

theorem continuous_cubicCuspSolMap : Continuous cubicCuspSolMap :=
  continuous_const.max (continuous_const.min continuous_realCbrt)

/-- For every `x : Fin 1 → ℝ`, `cubicCuspPDVI.solSet x` is the singleton
`{![cubicCuspSolMap (x 0)]}`. -/
theorem cubicCuspPDVI_solSet_eq (x : Fin 1 → ℝ) :
    cubicCuspPDVI.solSet x = {![cubicCuspSolMap (x 0)]} :=
  solSet_eq_singleton_interval (by norm_num) strictMono_pow_three realCbrt_pow_three
    (fun _ ↦ cubicCuspPDVI_mem_feasibleSet_iff) cubicCuspPDVI_evalF x

theorem cubicCuspPDVI_paramFeasibleSet : cubicCuspPDVI.paramFeasibleSet = Set.univ := by
  ext x; simp [cubicCuspPDVI_solSet_eq]

/-- On `𝒩 = (-2, 2)`, `u ∈ 𝒮(x)` holds if and only if `u 0 ^ 3 = x 0`. -/
theorem cubicCuspPDVI_solSet_eq_on_nbhd {x : Fin 1 → ℝ} (hx : x ∈ cubicCuspNbhd)
    {u : Fin 1 → ℝ} : u ∈ cubicCuspPDVI.solSet x ↔ u 0 ^ 3 = x 0 := by
  rw [cubicCuspPDVI_solSet_eq, Set.mem_singleton_iff]
  have hcb_lo : -2 < realCbrt (x 0) := by
    by_contra h
    have h1 := strictMono_pow_three.monotone (not_lt.mp h)
    rw [realCbrt_pow_three] at h1; linarith [hx.1]
  have hcb_hi : realCbrt (x 0) < 2 := by
    by_contra h
    have h1 := strictMono_pow_three.monotone (not_lt.mp h)
    rw [realCbrt_pow_three] at h1; linarith [hx.2]
  have hmap : cubicCuspSolMap (x 0) = realCbrt (x 0) := by
    rw [cubicCuspSolMap_apply, min_eq_right hcb_hi.le, max_eq_right hcb_lo.le]
  rw [hmap, pow_three_eq_iff]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; fin_cases i; exact h⟩

/-- Smooth embedding `u ↦ (u³, u)` parametrizing `Graph(𝒮)` over `𝒩`. -/
def cubicCuspEmb (u : ℝ) : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![u ^ 3] ![u]

/-- Smooth projection inverse `(x, u) ↦ u` for `cubicCuspEmb`. -/
def cubicCuspProj (z : Fin 1 ⊕ Fin 1 → ℝ) : ℝ := z (Sum.inr 0)

theorem cubicCuspEmb_def : cubicCuspEmb = fun u ↦ Sum.elim ![u ^ 3] ![u] := by rfl
theorem cubicCuspProj_def : cubicCuspProj = fun z ↦ z (Sum.inr 0) := by rfl

/-- Over `𝒩`, `cubicCuspPDVI.graphS` is a single connected `C^∞` 1-manifold parametrized by
`cubicCuspEmb` on `(-2^{1/3}, 2^{1/3})` with smooth left inverse `cubicCuspProj`. -/
theorem cubicCuspPDVI_graphS_smooth_manifold :
    ContDiff ℝ ∞ cubicCuspEmb ∧ ContDiff ℝ ∞ cubicCuspProj ∧
    (∀ u : ℝ, cubicCuspProj (cubicCuspEmb u) = u) ∧
    cubicCuspPDVI.graphS ∩ {z | z ∘ Sum.inl ∈ cubicCuspNbhd} =
      cubicCuspEmb '' Set.Ioo (-(2 : ℝ) ^ ((1 : ℝ) / 3)) ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨?_, ?_, fun _ ↦ rfl, ?_⟩
  · rw [cubicCuspEmb_def, contDiff_pi]
    rintro (i | j)
    · fin_cases i; exact contDiff_id.pow 3
    · fin_cases j; exact contDiff_id
  · rw [cubicCuspProj_def]; exact contDiff_apply ℝ (fun _ ↦ ℝ) (Sum.inr (0 : Fin 1))
  · have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hneg2 : (-(2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = -2 := by
      calc (-(2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = -(((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
        _ = -2 := by rw [h2pow]
    ext z
    simp only [Set.mem_inter_iff, PDVISystem.mem_graphS_iff, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hsol, hnbhd⟩
      have hcube : (z (Sum.inr 0)) ^ 3 = z (Sum.inl 0) :=
        (cubicCuspPDVI_solSet_eq_on_nbhd hnbhd).mp hsol
      rw [mem_cubicCuspNbhd_iff] at hnbhd
      dsimp only [Function.comp] at hnbhd
      refine ⟨z (Sum.inr 0), ⟨?_, ?_⟩, ?_⟩
      · by_contra h
        have h1 := strictMono_pow_three.monotone (not_lt.mp h)
        rw [hneg2, hcube] at h1; linarith [hnbhd.1]
      · by_contra h
        have h1 := strictMono_pow_three.monotone (not_lt.mp h)
        rw [h2pow, hcube] at h1; linarith [hnbhd.2]
      · ext (i | j)
        · fin_cases i; exact hcube
        · fin_cases j; rfl
    · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
      have hnbhd : (cubicCuspEmb u) ∘ Sum.inl ∈ cubicCuspNbhd := by
        rw [mem_cubicCuspNbhd_iff]; change -2 < u ^ 3 ∧ u ^ 3 < 2
        exact ⟨by linarith [strictMono_pow_three hlo], by linarith [strictMono_pow_three hhi]⟩
      exact ⟨(cubicCuspPDVI_solSet_eq_on_nbhd hnbhd).mpr rfl, hnbhd⟩

/-! ### 4. Exact Carathéodory Solution of `cubicCuspPDVI` -/

/-- Antiderivative `Φ(u) = (3/2) u² - 3 u + 3 log(1 + u)` of `3 u² / (1 + u)` on `[0, ∞)`. -/
noncomputable def cubicPhi (u : ℝ) : ℝ := (3 / 2) * u ^ 2 - 3 * u + 3 * Real.log (1 + u)

theorem cubicPhi_def :
    cubicPhi = fun u ↦ (3 / 2) * u ^ 2 - 3 * u + 3 * Real.log (1 + u) := by rfl

theorem cubicPhi_apply (u : ℝ) :
    cubicPhi u = (3 / 2) * u ^ 2 - 3 * u + 3 * Real.log (1 + u) := by rfl

@[simp]
theorem cubicPhi_zero : cubicPhi 0 = 0 := by simp [cubicPhi_apply]

theorem hasDerivAt_cubicPhi {u : ℝ} (hu : -1 < u) :
    HasDerivAt cubicPhi (3 * u ^ 2 / (1 + u)) u := by
  have h1 : 1 + u ≠ 0 := by linarith
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 u := hasDerivAt_id u
  have hpoly : HasDerivAt (fun s : ℝ ↦ (3 / 2) * s ^ 2 - 3 * s) (3 * u - 3) u :=
    (((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ)).sub (hid.const_mul (3 : ℝ))).congr_deriv
      (by norm_num; ring)
  have hlog : HasDerivAt (fun s : ℝ ↦ 3 * Real.log (1 + s)) (3 / (1 + u)) u :=
    (((hid.const_add (1 : ℝ)).log h1).const_mul (3 : ℝ)).congr_deriv (by ring)
  rw [cubicPhi_def]
  exact (hpoly.add hlog).congr_deriv (by field_simp [h1]; ring)

theorem continuousOn_cubicPhi_Ici : ContinuousOn cubicPhi (Set.Ici 0) :=
  fun u hu ↦
    (hasDerivAt_cubicPhi (by linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt

theorem strictMonoOn_cubicPhi_Ici : StrictMonoOn cubicPhi (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_cubicPhi_Ici fun u hu ↦ ?_
  rw [interior_Ici] at hu
  rw [(hasDerivAt_cubicPhi (by linarith [Set.mem_Ioi.mp hu])).deriv]
  have hu_pos : 0 < u := hu; positivity

theorem strictMonoOn_cubicPhi : StrictMonoOn cubicPhi (Set.Icc 0 1) :=
  strictMonoOn_cubicPhi_Ici.mono Set.Icc_subset_Ici_self

theorem half_lt_cubicPhi_one : (1 / 2 : ℝ) < cubicPhi 1 := by
  rw [cubicPhi_apply]
  have hexp2 : Real.exp 2 < 8 := by
    have he := Real.exp_one_lt_d9; have he_pos := Real.exp_pos 1
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith
  have hlog : (2 : ℝ) < 3 * Real.log 2 := by
    have h8 : Real.exp (3 * Real.log 2) = 8 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    exact Real.exp_lt_exp.mp (h8.symm ▸ hexp2)
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  linarith [h1 ▸ hlog]

private lemma cubicPhi_nonneg_of_deriv {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' u) u)
    (hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g' u) : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ g u := by
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        rw [(hderiv u (Set.Ioi_subset_Ici_self hu)).deriv]; exact hnn u hu)
  intro u hu; simpa [hg0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu

theorem cubicPhi_bounds {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 3 / (1 + u) ≤ cubicPhi u ∧ cubicPhi u ≤ u ^ 3 := by
  refine ⟨?_, ?_⟩
  · have h := cubicPhi_nonneg_of_deriv
      (g := fun s ↦ cubicPhi s - s ^ 3 / (1 + s)) (g' := fun s ↦ s ^ 3 / (1 + s) ^ 2) (by simp)
      (fun s hs ↦ by
        have hs1 : 1 + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
        have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
        have hq := (hasDerivAt_pow 3 s).div (hid.const_add 1) hs1
        exact ((hasDerivAt_cubicPhi (by linarith [Set.mem_Ici.mp hs])).sub hq).congr_deriv
          (by field_simp [hs1]; ring))
      (fun s hs ↦ by have : 0 < s := hs; positivity) u hu.1
    linarith
  · have h := cubicPhi_nonneg_of_deriv
      (g := fun s ↦ s ^ 3 - cubicPhi s) (g' := fun s ↦ 3 * s ^ 3 / (1 + s)) (by simp)
      (fun s hs ↦ by
        have hs1 : 1 + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
        exact ((hasDerivAt_pow 3 s).sub
          (hasDerivAt_cubicPhi (by linarith [Set.mem_Ici.mp hs]))).congr_deriv
          (by field_simp [hs1]; ring))
      (fun s hs ↦ by have : 0 < s := hs; positivity) u hu.1
    linarith

theorem cubicPhi_lower_order4 {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 - (3 / 4) * u ^ 4 ≤ cubicPhi u := by
  have h := cubicPhi_nonneg_of_deriv
    (g := fun s ↦ cubicPhi s - (s ^ 3 - (3 / 4) * s ^ 4)) (g' := fun s ↦ 3 * s ^ 4 / (1 + s))
    (by simp)
    (fun s hs ↦ by
      have hs1 : 1 + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
      have hp := (hasDerivAt_pow 3 s).sub ((hasDerivAt_pow 4 s).const_mul (3 / 4 : ℝ))
      exact ((hasDerivAt_cubicPhi (by linarith [Set.mem_Ici.mp hs])).sub hp).congr_deriv
        (by field_simp [hs1]; ring))
    (fun s hs ↦ by have : 0 < s := hs; positivity) u hu
  linarith

theorem cubicPhi_upper_order5 {u : ℝ} (hu : 0 ≤ u) :
    cubicPhi u ≤ u ^ 3 - (3 / 4) * u ^ 4 + (3 / 5) * u ^ 5 := by
  have h := cubicPhi_nonneg_of_deriv
    (g := fun s ↦ (s ^ 3 - (3 / 4) * s ^ 4 + (3 / 5) * s ^ 5) - cubicPhi s)
    (g' := fun s ↦ 3 * s ^ 5 / (1 + s)) (by simp)
    (fun s hs ↦ by
      have hs1 : 1 + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
      have hp := ((hasDerivAt_pow 3 s).sub
        ((hasDerivAt_pow 4 s).const_mul (3 / 4 : ℝ))).add
        ((hasDerivAt_pow 5 s).const_mul (3 / 5 : ℝ))
      exact (hp.sub (hasDerivAt_cubicPhi (by linarith [Set.mem_Ici.mp hs]))).congr_deriv
        (by field_simp [hs1]; ring))
    (fun s hs ↦ by have : 0 < s := hs; positivity) u hu
  linarith

/-- Surjectivity of `cubicPhi` from `[0, 1]` onto `[0, cubicPhi 1]`. -/
theorem cubicPhi_surj_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (cubicPhi 1)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, cubicPhi u = t := by
  have himg := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) (by norm_num)
    (continuousOn_cubicPhi_Ici.mono Set.Icc_subset_Ici_self)
  rw [cubicPhi_zero] at himg; exact himg ht

private lemma clamp_cubicPhi_mem (t : ℝ) :
    max 0 (min (cubicPhi 1) t) ∈ Set.Icc (0 : ℝ) (cubicPhi 1) :=
  ⟨le_max_left _ _, max_le (by linarith [half_lt_cubicPhi_one]) (min_le_left _ _)⟩

/-- Exact scalar control trajectory `u*(t) = Φ⁻¹(clamp_{[0, Φ(1)]}(t))`, continuous on `ℝ`. -/
noncomputable def uExactScalar (t : ℝ) : ℝ :=
  (cubicPhi_surj_Icc (clamp_cubicPhi_mem t)).choose

theorem uExactScalar_mem_Icc (t : ℝ) : uExactScalar t ∈ Set.Icc (0 : ℝ) 1 :=
  (cubicPhi_surj_Icc (clamp_cubicPhi_mem t)).choose_spec.1

theorem cubicPhi_uExactScalar_clamp (t : ℝ) :
    cubicPhi (uExactScalar t) = max 0 (min (cubicPhi 1) t) :=
  (cubicPhi_surj_Icc (clamp_cubicPhi_mem t)).choose_spec.2

theorem cubicPhi_uExactScalar {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (cubicPhi 1)) :
    cubicPhi (uExactScalar t) = t := by
  rw [cubicPhi_uExactScalar_clamp, min_eq_right ht.2, max_eq_right ht.1]

theorem uExactScalar_cubicPhi {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    uExactScalar (cubicPhi u) = u := by
  have ht : cubicPhi u ∈ Set.Icc (0 : ℝ) (cubicPhi 1) :=
    ⟨calc (0 : ℝ) = cubicPhi 0 := cubicPhi_zero.symm
        _ ≤ cubicPhi u := strictMonoOn_cubicPhi.monotoneOn (by norm_num) hu hu.1,
     strictMonoOn_cubicPhi.monotoneOn hu (by norm_num) hu.2⟩
  exact strictMonoOn_cubicPhi.injOn (uExactScalar_mem_Icc _) hu (cubicPhi_uExactScalar ht)

@[simp]
theorem uExactScalar_zero : uExactScalar 0 = 0 := by
  simpa using uExactScalar_cubicPhi (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)

theorem uExactScalar_pos {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (cubicPhi 1)) :
    0 < uExactScalar t := by
  rcases eq_or_lt_of_le (uExactScalar_mem_Icc t).1 with h0 | hpos
  · exfalso; have heq := cubicPhi_uExactScalar ⟨ht.1.le, ht.2⟩
    rw [← h0, cubicPhi_zero] at heq; linarith [ht.1]
  · exact hpos

theorem continuous_uExactScalar : Continuous uExactScalar := by
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) (cubicPhi 1) :=
    { toFun := fun u ↦ ⟨cubicPhi u.1,
        ⟨calc (0 : ℝ) = cubicPhi 0 := cubicPhi_zero.symm
            _ ≤ cubicPhi u.1 := strictMonoOn_cubicPhi.monotoneOn (by norm_num) u.2 u.2.1,
         strictMonoOn_cubicPhi.monotoneOn u.2 (by norm_num) u.2.2⟩⟩
      invFun := fun t ↦ ⟨uExactScalar t.1, uExactScalar_mem_Icc t.1⟩
      left_inv := fun u ↦ Subtype.ext (uExactScalar_cubicPhi u.2)
      right_inv := fun t ↦ Subtype.ext (cubicPhi_uExactScalar t.2) }
  have he_cont : Continuous e := Continuous.subtype_mk
    ((continuousOn_cubicPhi_Ici.mono Set.Icc_subset_Ici_self).comp_continuous
      continuous_subtype_val fun u ↦ u.2) _
  have hsymm : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e) he_cont).symm.continuous
  have hclamp : Continuous (fun t : ℝ ↦
      (⟨max 0 (min (cubicPhi 1) t), clamp_cubicPhi_mem t⟩ : Set.Icc (0 : ℝ) (cubicPhi 1))) :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have heq : (fun t : ℝ ↦ (e.symm ⟨max 0 (min (cubicPhi 1) t), clamp_cubicPhi_mem t⟩).1) =
      uExactScalar := by
    ext t
    exact strictMonoOn_cubicPhi.injOn (uExactScalar_mem_Icc _) (uExactScalar_mem_Icc _)
      ((cubicPhi_uExactScalar (clamp_cubicPhi_mem t)).trans (cubicPhi_uExactScalar_clamp t).symm)
  rw [← heq]; exact (continuous_subtype_val.comp hsymm).comp hclamp

/-- Exact scalar state trajectory `x*(t) = (u*(t))³` for `t ≥ 0`, extended by `t` for `t < 0`
so `x*` is `C¹` across `t = 0`. -/
noncomputable def xExactScalar (t : ℝ) : ℝ := if t < 0 then t else uExactScalar t ^ 3

theorem xExactScalar_def :
    xExactScalar = fun t ↦ if t < 0 then t else uExactScalar t ^ 3 := by rfl

theorem xExactScalar_apply (t : ℝ) :
    xExactScalar t = if t < 0 then t else uExactScalar t ^ 3 := by rfl

theorem xExactScalar_of_nonneg {t : ℝ} (ht : 0 ≤ t) : xExactScalar t = uExactScalar t ^ 3 := by
  rw [xExactScalar_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

@[simp]
theorem xExactScalar_zero : xExactScalar 0 = 0 := by rw [xExactScalar_of_nonneg le_rfl]; simp

/-- Exact state trajectory `x*(t) = ![xExactScalar t]` for `cubicCuspPDVI`. -/
noncomputable def xExact (t : ℝ) : Fin 1 → ℝ := ![xExactScalar t]

/-- Exact control trajectory `u*(t) = ![uExactScalar t]` for `cubicCuspPDVI`. -/
noncomputable def uExact (t : ℝ) : Fin 1 → ℝ := ![uExactScalar t]

theorem xExact_def : xExact = fun t ↦ ![xExactScalar t] := by rfl
theorem uExact_def : uExact = fun t ↦ ![uExactScalar t] := by rfl

@[simp] theorem xExact_apply_zero (t : ℝ) : xExact t 0 = xExactScalar t := by rfl
@[simp] theorem uExact_apply_zero (t : ℝ) : uExact t 0 = uExactScalar t := by rfl

theorem xExact_zero : xExact 0 = ![0] := by ext i; fin_cases i; simp

theorem xExact_mem_nbhd {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    xExact t ∈ cubicCuspNbhd := by
  have hu := uExactScalar_mem_Icc t
  rw [mem_cubicCuspNbhd_iff, xExact_apply_zero, xExactScalar_of_nonneg ht.1]
  have hlo : (0 : ℝ) ≤ uExactScalar t ^ 3 := pow_nonneg hu.1 3
  have hhi : uExactScalar t ^ 3 ≤ 1 := by simpa using strictMono_pow_three.monotone hu.2
  constructor <;> linarith

theorem hasDerivAt_xExactScalar_zero : HasDerivAt xExactScalar 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousAt_iff.mp continuous_uExactScalar.continuousAt)
    (ε / 3) (by linarith)
  have hphi1_pos : 0 < cubicPhi 1 := by linarith [half_lt_cubicPhi_one]
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨min δ (cubicPhi 1), lt_min hδpos hphi1_pos, fun t ⟨ht_ball, ht_ne⟩ ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht_ball
  simp only [Set.mem_ofPred_eq, zero_add, xExactScalar_zero, sub_zero, smul_eq_mul, Real.dist_eq]
  rcases lt_or_gt_of_ne ht_ne with hneg | hpos
  · rw [xExactScalar_apply, ite_eq_left_iff.mpr fun h ↦ absurd hneg h, inv_mul_cancel₀ ht_ne,
      sub_self, abs_zero]
    exact hε
  · have ht_Icc : t ∈ Set.Icc (0 : ℝ) (cubicPhi 1) :=
      ⟨hpos.le, (le_of_lt (abs_lt.mp ht_ball).2).trans (min_le_right _ _)⟩
    rw [xExactScalar_of_nonneg hpos.le]
    let u := uExactScalar t
    have hu_mem := uExactScalar_mem_Icc t
    have hu_pos : 0 < u := uExactScalar_pos ⟨hpos, ht_Icc.2⟩
    have hphi_eq : cubicPhi u = t := cubicPhi_uExactScalar ht_Icc
    have h4 : u ^ 3 - (3 / 4) * u ^ 4 ≤ t := hphi_eq ▸ cubicPhi_lower_order4 hu_mem.1
    have hu4 : u ^ 4 ≤ u ^ 3 := by
      calc u ^ 4 = u ^ 3 * u := by ring
        _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu_mem.2 (pow_nonneg hu_mem.1 3)
        _ = u ^ 3 := mul_one _
    have hlo : (1 / 4 : ℝ) * u ^ 3 ≤ t := by linarith
    have hge1 : 1 ≤ t⁻¹ * u ^ 3 := by
      rw [← div_eq_inv_mul, one_le_div hpos]; exact hphi_eq ▸ (cubicPhi_bounds hu_mem).2
    have hdiff_le : t⁻¹ * u ^ 3 - 1 ≤ 3 * u := by
      have h1 : t⁻¹ * u ^ 3 - 1 = (u ^ 3 - t) / t := by field_simp [ht_ne]
      rw [h1, div_le_iff₀ hpos]
      calc u ^ 3 - t ≤ (3 / 4 : ℝ) * u ^ 4 := by linarith
        _ = 3 * u * ((1 / 4 : ℝ) * u ^ 3) := by ring
        _ ≤ 3 * u * t := mul_le_mul_of_nonneg_left hlo (by linarith)
    have hu_lt : u < ε / 3 := by
      have hdu := hδ (by
        rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht_ball (min_le_left _ _))
      rwa [uExactScalar_zero, Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hdu
    rw [abs_of_nonneg (sub_nonneg.mpr hge1)]; linarith

theorem hasDerivAt_xExactScalar {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt xExactScalar (1 + uExactScalar t) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simpa using hasDerivAt_xExactScalar_zero
  · have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) (cubicPhi 1) :=
      ⟨hpos, lt_of_le_of_lt ht.2 half_lt_cubicPhi_one⟩
    let u := uExactScalar t
    have hu_pos : 0 < u := uExactScalar_pos ⟨hpos, ht_Ioo.2.le⟩
    have hinv_eq : ∀ᶠ s in 𝓝 t, cubicPhi (uExactScalar s) = s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with s hs
      exact cubicPhi_uExactScalar ⟨hs.1.le, hs.2.le⟩
    have hu_deriv : HasDerivAt uExactScalar ((3 * u ^ 2 / (1 + u))⁻¹) t :=
      (hasDerivAt_cubicPhi (by linarith)).of_local_left_inverse
        continuous_uExactScalar.continuousAt (by positivity) hinv_eq
    have hpow_deriv : HasDerivAt (fun s ↦ uExactScalar s ^ 3) (1 + u) t :=
      (hu_deriv.pow 3).congr_deriv (by
        have hu_ne : uExactScalar t ≠ 0 := hu_pos.ne'
        have h1u : 1 + uExactScalar t ≠ 0 := by linarith
        dsimp only [u]; norm_num; field_simp [hu_ne, h1u])
    refine hpow_deriv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
    exact xExactScalar_of_nonneg (Set.mem_Ioi.mp hs).le

theorem cubicCuspPDVI_isCaratheodorySol :
    cubicCuspPDVI.IsCaratheodorySol (1 / 2) ![0] xExact uExact := by
  rw [xExact_def, uExact_def]
  refine isCaratheodorySol_of_c1_scalar (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
    cubicCuspPDVI_evalf continuous_uExactScalar xExactScalar_zero
    (fun t _ ↦ by have hu := uExactScalar_mem_Icc t; rw [abs_of_nonneg hu.1]; exact hu.2)
    (fun t ht ↦ hasDerivAt_xExactScalar ht) fun t ht ↦ ?_
  change uExact t ∈ cubicCuspPDVI.solSet (xExact t)
  rw [cubicCuspPDVI_solSet_eq_on_nbhd (xExact_mem_nbhd ht)]
  simp [xExactScalar_of_nonneg ht.1]

/-- `xExact` is the unique Carathéodory solution of `cubicCuspPDVI` on `[0, 1/2]` from
`x₀ = 0`. -/
theorem cubicCuspPDVI_caratheodorySol_unique {x u : ℝ → Fin 1 → ℝ}
    (hsol : cubicCuspPDVI.IsCaratheodorySol (1 / 2) ![0] x u) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), x t = xExact t := by
  have hint := isCaratheodorySol_eq_integral_scalar hsol
    cubicCuspPDVI_evalf cubicCuspPDVI_solSet_eq
  have hx_cont : ContinuousOn (fun t ↦ x t 0) (Set.Icc 0 (1 / 2)) :=
    (continuous_apply 0).comp_continuousOn
      ((cubicCuspPDVI.isCaratheodorySol_iff.mp hsol).2.1.continuousOn (by norm_num))
  have hpsi_cont : ContinuousOn (fun s ↦ 1 + cubicCuspSolMap (x s 0)) (Set.Icc 0 (1 / 2)) :=
    continuousOn_const.add (continuous_cubicCuspSolMap.comp_continuousOn hx_cont)
  have hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ x s 0) (1 + cubicCuspSolMap (x t 0)) t := by
    intro t ht
    have h1 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, (1 + cubicCuspSolMap (x s 0)))
        (1 + cubicCuspSolMap (x t 0)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hpsi_cont.intervalIntegrable_of_Icc (by norm_num)).mono_set
          (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1.le, ht.2.le⟩)))
        ((hpsi_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hpsi_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr; simpa using hint r hr
  have hx0 : x 0 0 = 0 := by simpa using hint 0 (by norm_num)
  have hpos_of_gt : ∀ r : ℝ, -1 / 2 ≤ r → 0 < 1 + cubicCuspSolMap r := by
    intro r hr
    have hcb : -1 < realCbrt r := by
      by_contra h
      have h1 := strictMono_pow_three.monotone (not_lt.mp h)
      rw [realCbrt_pow_three] at h1; linarith
    have hmin : (-1 : ℝ) < min 2 (realCbrt r) := lt_min (by norm_num) hcb
    have hmax : (-1 : ℝ) < max (-2) (min 2 (realCbrt r)) := lt_max_of_lt_right hmin
    rw [cubicCuspSolMap_apply]; linarith
  have hx_gt_neg_half : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), -1 / 2 < x t 0 := by
    let B : Set ℝ := Set.Icc (0 : ℝ) (1 / 2) ∩ (fun s ↦ x s 0) ⁻¹' Set.Iic (-1 / 2)
    have hB_closed : IsClosed B := hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hle₁⟩ := hnot
    have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
    let s₀ := sInf B
    have hs₀_mem : s₀ ∈ B := hB_closed.csInf_mem ⟨t₁, ht₁, hle₁⟩ hB_bdd
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_mem.1.1 with h0 | hpos
      · exfalso; have hle := hs₀_mem.2; rw [Set.mem_preimage, Set.mem_Iic, ← h0, hx0] at hle
        norm_num at hle
      · exact hpos
    have hmono : MonotoneOn (fun s ↦ x s 0) (Set.Icc 0 s₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s₀)
        (hx_cont.mono (Set.Icc_subset_Icc_right hs₀_mem.1.2))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hx_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 hs₀_mem.1.2⟩).differentiableAt
            |>.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_gt : -1 / 2 < x s 0 := by
            by_contra hle
            exact not_lt.mpr (csInf_le hB_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₀_mem.1.2⟩,
              not_lt.mp hle⟩) hs.2
          rw [(hx_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 hs₀_mem.1.2⟩).deriv]
          exact (hpos_of_gt _ hs_gt.le).le)
    have hge0 := hmono ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ hs₀_pos.le
    have hs₀_le : x s₀ 0 ≤ -1 / 2 := hs₀_mem.2
    linarith
  have hx_strictMono : StrictMonoOn (fun s ↦ x s 0) (Set.Icc 0 (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hx_cont fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hx_deriv s hs).deriv]
      exact hpos_of_gt _ (hx_gt_neg_half s ⟨hs.1.le, hs.2.le⟩).le
  have hx_upper : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), x t 0 ≤ 3 / 2 := by
    intro t ht
    have hle : x t 0 = ∫ s in (0 : ℝ)..t, (1 + cubicCuspSolMap (x s 0)) := by
      simpa using hint t ht
    rw [hle]
    have hbound : ∫ s in (0 : ℝ)..t, (1 + cubicCuspSolMap (x s 0)) ≤
        ∫ _s in (0 : ℝ)..t, (3 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1
        ((hpsi_cont.intervalIntegrable_of_Icc (by norm_num)).mono_set
          (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
        intervalIntegrable_const fun s _ ↦ by
          have : cubicCuspSolMap (x s 0) ≤ 2 := max_le (by norm_num) (min_le_left _ _)
          linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound; linarith [ht.2]
  let H : ℝ → ℝ := fun s ↦ cubicPhi (realCbrt (x s 0)) - s
  have hH_cont : ContinuousOn H (Set.Icc 0 (1 / 2)) := by
    refine (continuousOn_cubicPhi_Ici.comp (continuous_realCbrt.comp_continuousOn hx_cont)
      fun s hs ↦ ?_).sub continuousOn_id
    have hx_nn : 0 ≤ x s 0 := by rw [← hx0]; exact hx_strictMono.monotoneOn (by norm_num) hs hs.1
    change 0 ≤ realCbrt (x s 0); rw [realCbrt_of_nonneg hx_nn]; exact Real.rpow_nonneg hx_nn _
  have hH_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt H 0 t := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
    have hx_pos : 0 < x t 0 := by rw [← hx0]; exact hx_strictMono (by norm_num) ht_Icc ht.1
    let w := realCbrt (x t 0)
    have hw_pos : 0 < w := by
      dsimp [w]; rw [realCbrt_of_nonneg hx_pos.le]; exact Real.rpow_pos_of_pos hx_pos _
    have hw_le2 : w ≤ 2 := by
      by_contra h
      have h1 := strictMono_pow_three (not_le.mp h)
      have hw3 : w ^ 3 = x t 0 := realCbrt_pow_three _
      linarith [hx_upper t ht_Icc]
    have hpsi_eq : cubicCuspSolMap (x t 0) = w := by
      rw [cubicCuspSolMap_apply, min_eq_right hw_le2, max_eq_right (by linarith)]
    have hcbrt_deriv : HasDerivAt realCbrt (1 / (3 * w ^ 2)) (x t 0) := by
      have hr := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hx_pos.ne')
      have hcongr : ∀ᶠ r in 𝓝 (x t 0), realCbrt r = r ^ ((1 : ℝ) / 3) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with r hr
        exact realCbrt_of_nonneg (Set.mem_Ioi.mp hr).le
      refine (hr.congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hpow_neg : (x t 0) ^ ((1 : ℝ) / 3 - 1) = (w ^ 2)⁻¹ := by
        have hw_eq : w = (x t 0) ^ ((1 : ℝ) / 3) := realCbrt_of_nonneg hx_pos.le
        rw [hw_eq, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, ← Real.rpow_neg hx_pos.le]
        congr 1; norm_num
      rw [hpow_neg]
      have hw2 : w ^ 2 ≠ 0 := by positivity
      field_simp [hw2]
    have hxd : HasDerivAt (fun s ↦ x s 0) (1 + w) t := by rw [← hpsi_eq]; exact hx_deriv t ht
    have hcomp : HasDerivAt (fun s ↦ cubicPhi (realCbrt (x s 0))) 1 t := by
      change HasDerivAt (cubicPhi ∘ realCbrt ∘ fun s ↦ x s 0) 1 t
      refine ((hasDerivAt_cubicPhi (by linarith : -1 < w)).comp t
        (hcbrt_deriv.comp t hxd)).congr_deriv ?_
      have hw2 : w ^ 2 ≠ 0 := by positivity
      have h1w : 1 + w ≠ 0 := by linarith
      field_simp [hw2, h1w]
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    exact (hcomp.sub hid).congr_deriv (by ring)
  have hH_mono : MonotoneOn H (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hH_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hH_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hH_deriv s hs).deriv])
  have hH_anti : AntitoneOn H (Set.Icc 0 (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hH_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hH_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hH_deriv s hs).deriv])
  intro t ht
  have hHt : H t = 0 := by
    have h0 : H 0 = 0 := by simp [H, hx0]
    exact le_antisymm (h0 ▸ hH_anti (by norm_num) ht ht.1) (h0 ▸ hH_mono (by norm_num) ht ht.1)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) (cubicPhi 1) := ⟨ht.1, ht.2.trans half_lt_cubicPhi_one.le⟩
  have hx_nn : 0 ≤ x t 0 := by rw [← hx0]; exact hx_strictMono.monotoneOn (by norm_num) ht ht.1
  have hw_nn : 0 ≤ realCbrt (x t 0) := by
    rw [realCbrt_of_nonneg hx_nn]; exact Real.rpow_nonneg hx_nn _
  have hu_eq : realCbrt (x t 0) = uExactScalar t :=
    strictMonoOn_cubicPhi_Ici.injOn hw_nn (uExactScalar_mem_Icc t).1
      ((sub_eq_zero.mp hHt).trans (cubicPhi_uExactScalar ht_Icc).symm)
  ext i; rw [Fin.eq_zero i]
  rw [xExact_apply_zero, xExactScalar_of_nonneg ht.1, ← hu_eq, realCbrt_pow_three]

/-! ### 5. Quantitative Step-1 Error Bound and Disproof of Theorem 9 (`cubicCuspPDVI`) -/

/-- Sharp lower bound on `xExactScalar h` for small step sizes `0 < h ≤ 10⁻⁶`. -/
theorem xExactScalar_lower_bound {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 1000000) :
    h + (73 / 100) * (h ^ ((1 : ℝ) / 3)) ^ 4 ≤ xExactScalar h := by
  have hh_Icc : h ∈ Set.Icc (0 : ℝ) (cubicPhi 1) := ⟨hh0.le, by linarith [half_lt_cubicPhi_one]⟩
  let u := uExactScalar h; let r := h ^ ((1 : ℝ) / 3)
  have hu_mem := uExactScalar_mem_Icc h
  have hphi_eq : cubicPhi u = h := cubicPhi_uExactScalar hh_Icc
  have hr_pow : r ^ 3 = h := by
    simpa [r, realCbrt_of_nonneg hh0.le] using realCbrt_pow_three h
  have hu_ge_r : r ≤ u := by
    have hle : r ^ 3 ≤ u ^ 3 := hr_pow.symm ▸ hphi_eq ▸ (cubicPhi_bounds hu_mem).2
    by_contra hlt; exact not_lt.mpr hle (strictMono_pow_three (not_le.mp hlt))
  have hu_le_small : u ≤ 1 / 50 := by
    have h4 : u ^ 3 - (3 / 4) * u ^ 4 ≤ h := hphi_eq ▸ cubicPhi_lower_order4 hu_mem.1
    have hu4 : u ^ 4 ≤ u ^ 3 := by
      calc u ^ 4 = u ^ 3 * u := by ring
        _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu_mem.2 (pow_nonneg hu_mem.1 3)
        _ = u ^ 3 := mul_one _
    have hpow : u ^ 3 ≤ (1 / 50 : ℝ) ^ 3 := by linarith
    by_contra hgt; exact not_lt.mpr hpow (strictMono_pow_three (not_le.mp hgt))
  have h5 : h ≤ u ^ 3 - (3 / 4) * u ^ 4 + (3 / 5) * u ^ 5 :=
    hphi_eq ▸ cubicPhi_upper_order5 hu_mem.1
  have hterm : (73 / 100 : ℝ) * u ^ 4 ≤ (3 / 4) * u ^ 4 - (3 / 5) * u ^ 5 := by
    have hu4_nn : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have hr4_le : r ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hh0.le _) hu_ge_r 4
  rw [xExactScalar_of_nonneg hh0.le]; linarith

/-- For every `0 < h ≤ 10⁻⁶` and every RK4 branch trace on `cubicCuspPDVI`, the step-1 error is
at least `(1 / 50) * h^{4/3}`. -/
theorem cubicCuspPDVI_rk4_step1_error {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 1000000)
    {xSeq uSeq : ℕ → Fin 1 → ℝ} (htrace : cubicCuspPDVI.IsRK4BranchTrace h ![0] xSeq uSeq) :
    (1 / 50) * (h ^ ((1 : ℝ) / 3)) ^ 4 ≤ ‖xSeq 1 - xExact h‖ := by
  have hx0 : xSeq 0 0 = 0 := by rw [(cubicCuspPDVI.isRK4BranchTrace_iff.mp htrace).1]; rfl
  have hstep0 := rk4_step_scalar cubicCuspPDVI_evalf cubicCuspPDVI_solSet_eq htrace 0
  dsimp only at hstep0; rw [hx0] at hstep0
  let r := h ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hh0 _
  have hr_pow : r ^ 3 = h := by
    simpa [r, realCbrt_of_nonneg hh0.le] using realCbrt_pow_three h
  have hr_le : r ≤ 1 / 100 := by
    have hpow : r ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := by rw [hr_pow]; linarith
    by_contra hgt; exact not_lt.mpr hpow (strictMono_pow_three (not_le.mp hgt))
  have hcbrt_lt : ∀ {y c : ℝ}, 0 ≤ y → y < c ^ 3 → cubicCuspSolMap y < c := by
    intro y c hy hlt
    have hcb_lt : realCbrt y < c := by
      by_contra hge
      have h1 := strictMono_pow_three.monotone (not_lt.mp hge)
      rw [realCbrt_pow_three] at h1; linarith
    have hcb_nn : 0 ≤ realCbrt y := by
      rw [realCbrt_of_nonneg hy]; exact Real.rpow_nonneg hy _
    rw [cubicCuspSolMap_apply]
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) hcb_lt)
  have hpsi_nn : ∀ {y : ℝ}, 0 ≤ y → 0 ≤ cubicCuspSolMap y := by
    intro y hy; rw [cubicCuspSolMap_apply]
    refine le_max_of_le_right (le_min (by norm_num) ?_)
    rw [realCbrt_of_nonneg hy]; exact Real.rpow_nonneg hy _
  have hv1 : cubicCuspSolMap 0 = 0 := by rw [cubicCuspSolMap_apply]; norm_num
  rw [hv1] at hstep0
  have hv2_lt : cubicCuspSolMap (0 + h / 2 * (1 + 0)) < (4 / 5) * r := by
    refine hcbrt_lt (by linarith) ?_
    have h1 : ((4 / 5) * r) ^ 3 = (64 / 125) * h := by rw [← hr_pow]; ring
    linarith
  have hy3_nn : 0 ≤ 0 + h / 2 * (1 + cubicCuspSolMap (0 + h / 2 * (1 + 0))) := by
    have := hpsi_nn (y := 0 + h / 2 * (1 + 0)) (by linarith); positivity
  have hv3_lt : cubicCuspSolMap (0 + h / 2 * (1 + cubicCuspSolMap (0 + h / 2 * (1 + 0)))) <
      (4 / 5) * r := by
    refine hcbrt_lt hy3_nn ?_
    have h1 : ((4 / 5) * r) ^ 3 = (64 / 125) * h := by rw [← hr_pow]; ring
    nlinarith
  have hy4_nn : 0 ≤ 0 + h * (1 + cubicCuspSolMap
      (0 + h / 2 * (1 + cubicCuspSolMap (0 + h / 2 * (1 + 0))))) := by
    have := hpsi_nn hy3_nn; positivity
  have hv4_lt : cubicCuspSolMap (0 + h * (1 + cubicCuspSolMap
      (0 + h / 2 * (1 + cubicCuspSolMap (0 + h / 2 * (1 + 0)))))) < (101 / 100) * r := by
    refine hcbrt_lt hy4_nn ?_
    have h1 : ((101 / 100) * r) ^ 3 = (1030301 / 1000000) * h := by rw [← hr_pow]; ring
    nlinarith
  have hx1_upper : xSeq 1 0 < h + (71 / 100) * r ^ 4 := by
    have hr4 : (h / 6) * ((421 / 100) * r) = (421 / 600) * r ^ 4 := by rw [← hr_pow]; ring
    have hr4_pos : 0 < r ^ 4 := by positivity
    nlinarith
  have hexact_lower := xExactScalar_lower_bound hh0 hh1
  have hgap : (1 / 50) * r ^ 4 ≤ xExact h 0 - xSeq 1 0 := by rw [xExact_apply_zero]; linarith
  have hdiff_nn : 0 ≤ xExact h 0 - xSeq 1 0 := by
    have hr4_pos : 0 < r ^ 4 := by positivity
    linarith
  calc (1 / 50) * r ^ 4 ≤ |xSeq 1 0 - xExact h 0| := by
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn]; exact hgap
    _ = ‖(xSeq 1 - xExact h) 0‖ := rfl
    _ ≤ ‖xSeq 1 - xExact h‖ := norm_le_pi_norm (xSeq 1 - xExact h) 0

/-- **Disproof of Theorem 9 (`\label{thm:convergence}`, `PDVI.tex:823-834`)**: on `cubicCuspPDVI`
(which satisfies Assumption 1, `IsNonsingular`, `SatisfiesArchimedean`, and `(B1)`–`(B4)` with
`Graph(𝒮)` a single `C^∞` manifold and `Σ = ∅`), no `O(h⁴)` RK4 convergence bound holds. -/
theorem thm9_counterexample_cubic :
    ¬ ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioo (0 : ℝ) h₀, ∀ xSeq uSeq,
      cubicCuspPDVI.IsRK4BranchTrace h ![0] xSeq uSeq →
        ∀ k : ℕ, (k : ℝ) * h ≤ 1 / 2 → ‖xSeq k - xExact ((k : ℝ) * h)‖ ≤ C * h ^ 4 := by
  rintro ⟨h₀, hh₀, C, hC, hbound⟩
  let h : ℝ := min (h₀ / 2) (min (1 / 1000000) ((1 / (100 * C)) ^ 3))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hh_lt_h0 : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh_le_small : h ≤ 1 / 1000000 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_C : h ≤ (1 / (100 * C)) ^ 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hu0 : (![0] : Fin 1 → ℝ) ∈ cubicCuspPDVI.solSet ![0] :=
    (cubicCuspPDVI_solSet_eq_on_nbhd (by simp)).mpr (by norm_num)
  obtain ⟨xSeq, uSeq, _, htrace⟩ := exists_isRK4BranchTrace_of_isCompact
    cubicCuspPDVI_assCore.compact cubicCuspPDVI_paramFeasibleSet h ![0] hu0
  have hstep1 := hbound h ⟨hh_pos, hh_lt_h0⟩ xSeq uSeq htrace 1 (by simp; linarith)
  simp only [Nat.cast_one, one_mul] at hstep1
  have herr := cubicCuspPDVI_rk4_step1_error hh_pos hh_le_small htrace
  let r := h ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hh_pos _
  have hr_pow : r ^ 3 = h := by
    simpa [r, realCbrt_of_nonneg hh_pos.le] using realCbrt_pow_three h
  have hr_le_C : r ≤ 1 / (100 * C) := by
    have hle : r ^ 3 ≤ (1 / (100 * C)) ^ 3 := by rw [hr_pow]; exact hh_le_C
    by_contra hgt; exact not_lt.mpr hle (strictMono_pow_three (not_le.mp hgt))
  have hr_le1 : r ≤ 1 := by
    have hle : r ^ 3 ≤ (1 : ℝ) ^ 3 := by rw [hr_pow]; linarith
    by_contra hgt; exact not_lt.mpr hle (strictMono_pow_three (not_le.mp hgt))
  have hCr1 : C * r ≤ 1 / 100 := by
    calc C * r ≤ C * (1 / (100 * C)) := mul_le_mul_of_nonneg_left hr_le_C hC.le
      _ = 1 / 100 := by field_simp [hC.ne']
  have hCh4 : C * h ^ 4 ≤ (1 / 100) * r ^ 4 := by
    have h1 : C * h ^ 4 = (C * r) * r ^ 11 := by rw [← hr_pow]; ring
    have hr7 : r ^ 7 ≤ 1 := by
      calc r ^ 7 ≤ 1 ^ 7 := pow_le_pow_left₀ hr_pos.le hr_le1 7
        _ = 1 := one_pow 7
    have hr11 : r ^ 11 ≤ r ^ 4 := by
      calc r ^ 11 = r ^ 4 * r ^ 7 := by ring
        _ ≤ r ^ 4 * 1 := mul_le_mul_of_nonneg_left hr7 (by positivity)
        _ = r ^ 4 := mul_one _
    rw [h1]
    calc (C * r) * r ^ 11 ≤ (1 / 100) * r ^ 11 := mul_le_mul_of_nonneg_right hCr1 (by positivity)
      _ ≤ (1 / 100) * r ^ 4 := mul_le_mul_of_nonneg_left hr11 (by norm_num)
  have hr4_pos : 0 < r ^ 4 := by positivity
  linarith

end CubicCusp

/-! ### 6. Piecewise-Linear Lipschitz Corner Witness (`cornerPDVI`) -/

section CornerWitness

/-- Piecewise-linear Lipschitz active-set corner PDVI witness:
`K = [0, 2]`, `F(x, u) = u - x`, `f(x, u) = 1 + u`, `x₀ = -1/3`, `T = 1`. -/
noncomputable def cornerPDVI : PDVISystem 1 1 2 where
  f := ![1 + MvPolynomial.X (Sum.inr 0)]
  F := ![MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0)]
  g := ![MvPolynomial.X 0, 2 - MvPolynomial.X 0]

theorem cornerPDVI_evalf (x u : Fin 1 → ℝ) : cornerPDVI.evalf x u 0 = 1 + u 0 := by
  simp [cornerPDVI]

theorem cornerPDVI_evalF (x u : Fin 1 → ℝ) : cornerPDVI.evalF x u 0 = u 0 - x 0 := by
  simp [cornerPDVI]

theorem cornerPDVI_mem_feasibleSet_iff {u : Fin 1 → ℝ} :
    u ∈ cornerPDVI.feasibleSet ↔ 0 ≤ u 0 ∧ u 0 ≤ 2 := by
  rw [PDVISystem.mem_feasibleSet_iff, Fin.forall_fin_two]
  have h0 : cornerPDVI.evalg u 0 = u 0 := by simp [cornerPDVI]
  have h1 : cornerPDVI.evalg u 1 = 2 - u 0 := by simp [cornerPDVI]
  rw [h0, h1]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith

theorem cornerPDVI_feasibleSet_eq :
    cornerPDVI.feasibleSet = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 2) := by
  ext u
  rw [cornerPDVI_mem_feasibleSet_iff]
  simp only [Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_Icc]

theorem cornerPDVI_isNonsingular : cornerPDVI.IsNonsingular := by
  refine isNonsingular_interval_constraints (a := 0) (b := 2) (by norm_num) cornerPDVI ?_ ?_
  · change MvPolynomial.X 0 = MvPolynomial.X 0 - MvPolynomial.C (0 : ℝ)
    rw [map_zero, sub_zero]
  · change 2 - MvPolynomial.X 0 = MvPolynomial.C (2 : ℝ) - MvPolynomial.X 0; rw [map_ofNat]

theorem cornerPDVI_assCore : cornerPDVI.SatisfiesAssCore := by
  refine ⟨⟨![0], cornerPDVI_mem_feasibleSet_iff.mpr (by norm_num)⟩, ?_,
    fun u _ ↦ PDVISystem.IsNonsingular.hasLICQAt cornerPDVI cornerPDVI_isNonsingular u⟩
  rw [cornerPDVI_feasibleSet_eq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem cornerPDVI_satisfiesArchimedean : cornerPDVI.SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  let p0 : MvPolynomial (Fin 1) ℝ := 2 - MvPolynomial.X 0
  let p1 : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  refine ⟨4, by norm_num, p0 ^ 2, ![p0 ^ 2, p1 ^ 2], (IsSquare.sq p0).isSumSq,
    fun i ↦ by fin_cases i <;> exact (IsSquare.sq _).isSumSq, ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  change MvPolynomial.C (4 : ℝ) - MvPolynomial.X 0 ^ 2 =
    p0 ^ 2 + (p0 ^ 2 * MvPolynomial.X 0 + p1 ^ 2 * (2 - MvPolynomial.X 0))
  rw [map_ofNat]; dsimp [p0, p1]; ring

/-- Clamped projection control map `x ↦ max(0, min(2, x))` for `cornerPDVI`. -/
def cornerSolMap (r : ℝ) : ℝ := max 0 (min 2 r)

theorem cornerSolMap_def : cornerSolMap = fun r ↦ max 0 (min 2 r) := by rfl
theorem cornerSolMap_apply (r : ℝ) : cornerSolMap r = max 0 (min 2 r) := by rfl

theorem cornerPDVI_solSet_eq (x : Fin 1 → ℝ) :
    cornerPDVI.solSet x = {![cornerSolMap (x 0)]} :=
  solSet_eq_singleton_interval (by norm_num) strictMono_id (fun _ ↦ rfl)
    (fun _ ↦ cornerPDVI_mem_feasibleSet_iff) cornerPDVI_evalF x

theorem cornerPDVI_paramFeasibleSet : cornerPDVI.paramFeasibleSet = Set.univ := by
  ext x; simp [cornerPDVI_solSet_eq]

/-- Exact scalar state trajectory for `cornerPDVI`: `-1/3 + t` on `t ≤ 1/3`, and
`exp(t - 1/3) - 1` on `t ≥ 1/3`. -/
noncomputable def cornerExactScalar (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then -1 / 3 + t else Real.exp (t - 1 / 3) - 1

/-- Exact scalar control trajectory for `cornerPDVI`. -/
noncomputable def cornerControlScalar (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then 0 else Real.exp (t - 1 / 3) - 1

/-- Exact state trajectory `x*(t) = ![cornerExactScalar t]` for `cornerPDVI`. -/
noncomputable def cornerExact (t : ℝ) : Fin 1 → ℝ := ![cornerExactScalar t]

/-- Exact control trajectory `u*(t) = ![cornerControlScalar t]` for `cornerPDVI`. -/
noncomputable def cornerControl (t : ℝ) : Fin 1 → ℝ := ![cornerControlScalar t]

theorem cornerExactScalar_def :
    cornerExactScalar = fun t ↦ if t ≤ 1 / 3 then -1 / 3 + t else Real.exp (t - 1 / 3) - 1 := by
  rfl

theorem cornerExactScalar_apply (t : ℝ) :
    cornerExactScalar t = if t ≤ 1 / 3 then -1 / 3 + t else Real.exp (t - 1 / 3) - 1 := by rfl

theorem cornerControlScalar_def :
    cornerControlScalar = fun t ↦ if t ≤ 1 / 3 then 0 else Real.exp (t - 1 / 3) - 1 := by rfl

theorem cornerControlScalar_apply (t : ℝ) :
    cornerControlScalar t = if t ≤ 1 / 3 then 0 else Real.exp (t - 1 / 3) - 1 := by rfl

@[simp] theorem cornerExact_apply_zero (t : ℝ) : cornerExact t 0 = cornerExactScalar t := by rfl
@[simp] theorem cornerControl_apply_zero (t : ℝ) : cornerControl t 0 = cornerControlScalar t := by
  rfl

private lemma exp_two_thirds_lt_three : Real.exp (2 / 3 : ℝ) < 3 := by
  have he := Real.exp_one_lt_d9; have he_pos := Real.exp_pos 1
  have hexp2 : Real.exp 2 < 27 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith
  have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra h
  have h3 := strictMono_pow_three.monotone (not_lt.mp h)
  rw [hpow] at h3; linarith

theorem continuous_cornerControlScalar : Continuous cornerControlScalar := by
  rw [cornerControlScalar_def]
  exact Continuous.if_le continuous_const
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub continuous_const)
    continuous_id continuous_const fun t ht ↦ by subst ht; simp

theorem hasDerivAt_cornerExactScalar (t : ℝ) :
    HasDerivAt cornerExactScalar (1 + cornerControlScalar t) t := by
  rcases lt_trichotomy t (1 / 3) with hlt | rfl | hgt
  · have h1 : HasDerivAt (fun s : ℝ ↦ -1 / 3 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (-1 / 3 : ℝ)
    have hcongr : ∀ᶠ s in 𝓝 t, cornerExactScalar s = -1 / 3 + s := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      rw [cornerExactScalar_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hs).le h
    have hc : 1 + cornerControlScalar t = 1 := by
      rw [cornerControlScalar_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h, add_zero]
    rw [hc]; exact h1.congr_of_eventuallyEq hcongr
  · have hc : 1 + cornerControlScalar (1 / 3) = 1 := by
      rw [cornerControlScalar_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, add_zero]
    rw [hc, hasDerivAt_iff_tendsto_slope_zero]
    have hleft : Tendsto (fun s : ℝ ↦ s⁻¹ • (cornerExactScalar (1 / 3 + s) -
        cornerExactScalar (1 / 3))) (𝓝[<] 0) (𝓝 1) := by
      have hcongr : ∀ᶠ s in 𝓝[<] (0 : ℝ),
          s⁻¹ • (cornerExactScalar (1 / 3 + s) - cornerExactScalar (1 / 3)) = 1 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_neg : s < 0 := hs
        rw [cornerExactScalar_apply, cornerExactScalar_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, smul_eq_mul]
        have : -1 / 3 + (1 / 3 + s) - (-1 / 3 + 1 / 3) = s := by ring
        rw [this, inv_mul_cancel₀ hs_neg.ne]
      exact tendsto_const_nhds.congr' (hcongr.mono fun _ h ↦ h.symm)
    have hright : Tendsto (fun s : ℝ ↦ s⁻¹ • (cornerExactScalar (1 / 3 + s) -
        cornerExactScalar (1 / 3))) (𝓝[>] 0) (𝓝 1) := by
      have hexp0 : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) 1 0 := by
        simpa using (Real.hasDerivAt_exp 0).sub_const 1
      have hts := (hasDerivAt_iff_tendsto_slope_zero.mp hexp0).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hs))
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := hs
      rw [cornerExactScalar_apply, cornerExactScalar_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      simp only [zero_add, Real.exp_zero, sub_self, sub_zero, add_sub_cancel_left]
      congr 1; ring
    rw [show 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Set.Iio_union_Ioi],
      tendsto_sup]
    exact ⟨hleft, hright⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 1 / 3) - 1) (Real.exp (t - 1 / 3)) t := by
      simpa using (((hasDerivAt_id t).sub_const (1 / 3 : ℝ)).exp).sub_const 1
    have hcongr : ∀ᶠ s in 𝓝 t, cornerExactScalar s = Real.exp (s - 1 / 3) - 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      rw [cornerExactScalar_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Set.mem_Ioi.mp hs))
    have hc : 1 + cornerControlScalar t = Real.exp (t - 1 / 3) := by
      rw [cornerControlScalar_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]; ring
    rw [hc]; exact h1.congr_of_eventuallyEq hcongr

theorem cornerPDVI_isCaratheodorySol :
    cornerPDVI.IsCaratheodorySol 1 ![-1 / 3] cornerExact cornerControl := by
  refine isCaratheodorySol_of_c1_scalar (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)
    cornerPDVI_evalf continuous_cornerControlScalar
    (by rw [cornerExactScalar_apply, ite_eq_left_iff.mpr (by norm_num)]; norm_num)
    ?_ (fun t _ ↦ hasDerivAt_cornerExactScalar t) ?_
  · intro t ht; rw [cornerControlScalar_apply]; split_ifs with hle
    · norm_num
    · have hge : 0 ≤ Real.exp (t - 1 / 3) - 1 := by
        linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ t - 1 / 3)]
      have hlt : Real.exp (t - 1 / 3) - 1 ≤ 2 := by
        linarith [Real.exp_le_exp.mpr (by linarith [ht.2] : t - 1 / 3 ≤ 2 / 3),
          exp_two_thirds_lt_three]
      rw [abs_of_nonneg hge]; exact hlt
  · intro t ht
    rw [cornerPDVI_solSet_eq, Set.mem_singleton_iff]
    ext i; fin_cases i
    change cornerControlScalar t = cornerSolMap (cornerExactScalar t)
    rw [cornerControlScalar_apply, cornerExactScalar_apply, cornerSolMap_apply]
    split_ifs with hle
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · have hge : 0 ≤ Real.exp (t - 1 / 3) - 1 := by
        linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ t - 1 / 3)]
      have hlt : Real.exp (t - 1 / 3) - 1 ≤ 2 := by
        linarith [Real.exp_le_exp.mpr (by linarith [ht.2] : t - 1 / 3 ≤ 2 / 3),
          exp_two_thirds_lt_three]
      rw [min_eq_right hlt, max_eq_right hge]

/-- `cornerExact` is the unique Carathéodory solution of `cornerPDVI` on `[0, 1]` from
`x₀ = -1/3`. -/
theorem cornerPDVI_caratheodorySol_unique {x u : ℝ → Fin 1 → ℝ}
    (hsol : cornerPDVI.IsCaratheodorySol 1 ![-1 / 3] x u) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = cornerExact t := by
  have hint_x := isCaratheodorySol_eq_integral_scalar hsol cornerPDVI_evalf cornerPDVI_solSet_eq
  have hint_ex := isCaratheodorySol_eq_integral_scalar cornerPDVI_isCaratheodorySol
    cornerPDVI_evalf cornerPDVI_solSet_eq
  have hx_cont : ContinuousOn (fun t ↦ x t 0) (Set.Icc 0 1) :=
    (continuous_apply 0).comp_continuousOn
      ((cornerPDVI.isCaratheodorySol_iff.mp hsol).2.1.continuousOn (by norm_num))
  have hex_cont : ContinuousOn (fun t ↦ cornerExact t 0) (Set.Icc 0 1) :=
    (continuous_apply 0).comp_continuousOn
      ((cornerPDVI.isCaratheodorySol_iff.mp cornerPDVI_isCaratheodorySol).2.1.continuousOn
        (by norm_num))
  have hlip : ∀ a b : ℝ, |cornerSolMap a - cornerSolMap b| ≤ |a - b| := by
    intro a b; rw [cornerSolMap_apply, cornerSolMap_apply]; simp only [max_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hcont_sol : Continuous cornerSolMap :=
    continuous_const.max (continuous_const.min continuous_id)
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |x t 0 - cornerExact t 0| ≤
        0 + ∫ s in (0 : ℝ)..t, (1 : ℝ) * |x s 0 - cornerExact s 0| := by
    intro t ht
    rw [zero_add, hint_x t ht, hint_ex t ht]
    have hi1 : IntervalIntegrable (fun s ↦ 1 + cornerSolMap (x s 0)) volume 0 t :=
      ((continuousOn_const.add (hcont_sol.comp_continuousOn hx_cont)).intervalIntegrable_of_Icc
        (by norm_num)).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
    have hi2 : IntervalIntegrable (fun s ↦ 1 + cornerSolMap (cornerExact s 0)) volume 0 t :=
      ((continuousOn_const.add (hcont_sol.comp_continuousOn hex_cont)).intervalIntegrable_of_Icc
        (by norm_num)).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
    have hdiff : ((-1 / 3 : ℝ) + ∫ s in (0 : ℝ)..t, (1 + cornerSolMap (x s 0))) -
        ((-1 / 3 : ℝ) + ∫ s in (0 : ℝ)..t, (1 + cornerSolMap (cornerExact s 0))) =
        ∫ s in (0 : ℝ)..t, (cornerSolMap (x s 0) - cornerSolMap (cornerExact s 0)) := by
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    simp only [Matrix.cons_val_zero]; rw [hdiff]
    calc |∫ s in (0 : ℝ)..t, (cornerSolMap (x s 0) - cornerSolMap (cornerExact s 0))|
        ≤ ∫ s in (0 : ℝ)..t, |cornerSolMap (x s 0) - cornerSolMap (cornerExact s 0)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) * |x s 0 - cornerExact s 0| :=
          intervalIntegral.integral_mono_on ht.1
            (((hcont_sol.comp_continuousOn hx_cont).sub
              (hcont_sol.comp_continuousOn hex_cont)).abs.intervalIntegrable_of_Icc
              (by norm_num) |>.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
            ((continuousOn_const.mul (hx_cont.sub hex_cont).abs).intervalIntegrable_of_Icc
              (by norm_num) |>.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
            fun s _ ↦ by simpa using hlip (x s 0) (cornerExact s 0)
  have hle0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hx_cont.sub hex_cont).abs (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ zero_le_one) hgron
  intro t ht
  have heq : x t 0 = cornerExact t 0 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hle0 t ht))
  ext i; fin_cases i; exact heq

/-- For `h = 2 / (3 (2 N + 1))` placing the active-set corner `t = 1/3` at the midpoint of step
`N`, every RK4 branch trace of `cornerPDVI` incurs error at least `h² / 24` at step `N + 1`. -/
theorem cornerPDVI_rk4_corner_error (N : ℕ) {xSeq uSeq : ℕ → Fin 1 → ℝ}
    (htrace : cornerPDVI.IsRK4BranchTrace (2 / (3 * (2 * (N : ℝ) + 1))) ![-1 / 3] xSeq uSeq) :
    (2 / (3 * (2 * (N : ℝ) + 1))) ^ 2 / 24 ≤
      ‖xSeq (N + 1) - cornerExact (((N + 1 : ℕ) : ℝ) * (2 / (3 * (2 * (N : ℝ) + 1))))‖ := by
  let h : ℝ := 2 / (3 * (2 * (N : ℝ) + 1))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_lt2 : h < 2 := by
    dsimp [h]; rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hNh : (N : ℝ) * h = 1 / 3 - h / 2 := by
    dsimp [h]; have hden : 3 * (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hsol_nonpos : ∀ {y : ℝ}, y ≤ 0 → cornerSolMap y = 0 := by
    intro y hy; rw [cornerSolMap_apply, min_eq_right (by linarith), max_eq_left hy]
  have hpref : ∀ j ≤ N, xSeq j 0 = -1 / 3 + (j : ℝ) * h := by
    intro j
    induction j with
    | zero => intro _; rw [(cornerPDVI.isRK4BranchTrace_iff.mp htrace).1]; simp
    | succ j ih =>
      intro hjN
      have hj_eq := ih (Nat.le_of_succ_le hjN)
      have hj_le : (j : ℝ) ≤ (N : ℝ) - 1 := by
        have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
        linarith
      have hy1_le : xSeq j 0 ≤ -(3 / 2) * h := by
        rw [hj_eq]; have := mul_le_mul_of_nonneg_right hj_le hh_pos.le; linarith
      have hst := rk4_step_scalar cornerPDVI_evalf cornerPDVI_solSet_eq htrace j
      dsimp only at hst
      rw [hsol_nonpos (by linarith), hsol_nonpos (by linarith),
        hsol_nonpos (by linarith), hsol_nonpos (by linarith)] at hst
      push_cast; linarith
  have hxN : xSeq N 0 = -h / 2 := by rw [hpref N le_rfl, hNh]; ring
  have hstN := rk4_step_scalar cornerPDVI_evalf cornerPDVI_solSet_eq htrace N
  dsimp only at hstN; rw [hxN] at hstN
  have hs1 : cornerSolMap (-h / 2) = 0 := hsol_nonpos (by linarith)
  have hs2 : cornerSolMap (-h / 2 + h / 2 * (1 + 0)) = 0 := hsol_nonpos (by linarith)
  have hs4 : cornerSolMap (-h / 2 + h * (1 + 0)) = h / 2 := by
    have : -h / 2 + h * (1 + 0) = h / 2 := by ring
    rw [this, cornerSolMap_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
  change xSeq (N + 1) 0 = -h / 2 + h / 6 *
    (1 + cornerSolMap (-h / 2) +
      2 * (1 + cornerSolMap (-h / 2 + h / 2 * (1 + cornerSolMap (-h / 2)))) +
      2 * (1 + cornerSolMap (-h / 2 + h / 2 * (1 + cornerSolMap (-h / 2 + h / 2 *
        (1 + cornerSolMap (-h / 2)))))) +
      (1 + cornerSolMap (-h / 2 + h * (1 + cornerSolMap (-h / 2 + h / 2 *
        (1 + cornerSolMap (-h / 2 + h / 2 * (1 + cornerSolMap (-h / 2))))))))) at hstN
  rw [hs1, hs2, hs2, hs4] at hstN
  have hgap : h ^ 2 / 24 ≤ cornerExact (((N + 1 : ℕ) : ℝ) * h) 0 - xSeq (N + 1) 0 := by
    have hexact_val : cornerExact (((N + 1 : ℕ) : ℝ) * h) 0 = Real.exp (h / 2) - 1 := by
      rw [show ((N + 1 : ℕ) : ℝ) * h = 1 / 3 + h / 2 by push_cast; linarith,
        cornerExact_apply_zero, cornerExactScalar_apply,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (by linarith)]
      ring_nf
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ h / 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [hexact_val]; linarith
  calc h ^ 2 / 24
      ≤ |xSeq (N + 1) 0 - cornerExact (((N + 1 : ℕ) : ℝ) * h) 0| := by
        rw [abs_sub_comm, abs_of_nonneg (le_trans (by positivity) hgap)]
        exact hgap
    _ ≤ ‖xSeq (N + 1) - cornerExact (((N + 1 : ℕ) : ℝ) * h)‖ :=
        norm_le_pi_norm (xSeq (N + 1) - cornerExact (((N + 1 : ℕ) : ℝ) * h)) 0

/-- Piecewise-linear Lipschitz active-set corner refutation of `O(h⁴)` RK4 convergence. -/
theorem thm9_corner_counterexample :
    ¬ ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioo (0 : ℝ) h₀, ∀ xSeq uSeq,
      cornerPDVI.IsRK4BranchTrace h ![-1 / 3] xSeq uSeq →
        ∀ k : ℕ, (k : ℝ) * h ≤ 1 → ‖xSeq k - cornerExact ((k : ℝ) * h)‖ ≤ C * h ^ 4 := by
  rintro ⟨h₀, hh₀, C, hC, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / h₀) (24 * C + 1))
  let h : ℝ := 2 / (3 * (2 * (N : ℝ) + 1))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hN_pos : 0 < (N : ℝ) := by
    have : 1 < (N : ℝ) := lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hN; linarith
  have hh_le_invN : h < 1 / (N : ℝ) := by
    dsimp [h]; rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
  have hh_lt_h0 : h < h₀ := by
    have h1 : 1 / h₀ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have h2 : 1 / (N : ℝ) < h₀ := by
      rw [div_lt_iff₀ hN_pos]; rwa [div_lt_iff₀ hh₀, mul_comm] at h1
    exact lt_trans hh_le_invN h2
  have h24Ch_lt1 : 24 * C * h < 1 := by
    have h1 : 24 * C < (N : ℝ) := by linarith [lt_of_le_of_lt (le_max_right _ _) hN]
    calc 24 * C * h < 24 * C * (1 / (N : ℝ)) := mul_lt_mul_of_pos_left hh_le_invN (by positivity)
      _ = 24 * C / (N : ℝ) := by ring
      _ < 1 := (div_lt_one hN_pos).mpr h1
  have hh_lt1 : h < 1 :=
    lt_trans hh_le_invN ((div_lt_one hN_pos).mpr
      (lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hN))
  have hu0 : (![0] : Fin 1 → ℝ) ∈ cornerPDVI.solSet ![-1 / 3] := by
    rw [cornerPDVI_solSet_eq, Set.mem_singleton_iff]; ext i; fin_cases i
    change (0 : ℝ) = cornerSolMap (-1 / 3); rw [cornerSolMap_apply]; norm_num
  obtain ⟨xSeq, uSeq, _, htrace⟩ := exists_isRK4BranchTrace_of_isCompact
    cornerPDVI_assCore.compact cornerPDVI_paramFeasibleSet h ![-1 / 3] hu0
  have htN1_le : ((N + 1 : ℕ) : ℝ) * h ≤ 1 := by
    dsimp [h]; rw [mul_div_assoc', div_le_one (by positivity)]; push_cast; linarith
  have hcontra : h ^ 2 / 24 ≤ C * h ^ 4 :=
    (cornerPDVI_rk4_corner_error N htrace).trans
      (hbound h ⟨hh_pos, hh_lt_h0⟩ xSeq uSeq htrace (N + 1) htN1_le)
  have h1 : 1 ≤ 24 * C * h ^ 2 :=
    le_of_mul_le_mul_right (by nlinarith : 1 * h ^ 2 ≤ (24 * C * h ^ 2) * h ^ 2) (by positivity)
  have h2 : 24 * C * h ^ 2 < 24 * C * h :=
    mul_lt_mul_of_pos_left (by nlinarith : h ^ 2 < h) (by positivity)
  linarith

end CornerWitness

end Papers.arxiv_2606_09609
