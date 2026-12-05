module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Hazel Diken, "A generalisation
   of g-rectifying and g-normal curves in Lorentzian n-space", arXiv:2603.28779,
   https://arxiv.org/abs/2603.28779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lorentzian Space, $g$-Position Vector Fields, and Frenet Frames

This module establishes the ambient Lorentzian geometry, $g$-position vector fields, and
Frenet–Serret frame structures in Lorentzian $n$-space $L^n = L^{m+1}$ used throughout the
formalization of Almaz and Diken (*A Generalization of $g$-rectifying curves and $g$-normal
curves in Lorentzian $n$-Space*, `arXiv:2603.28779`):

* `LorentzSpace m := ℝ × EuclideanSpace ℝ (Fin m)` equipped with `TauCeti.lorentzForm`, whose
  evaluation `TauCeti.lorentzForm (x₀, x) (y₀, y) = ⟪x, y⟫_ℝ - x₀ * y₀` realizes the Lorentzian
  scalar product of signature $(1, m)$ in equation `(2.1)`.
* Causal classification of vectors (`IsSpacelike`, `IsTimelike`, `IsNull`), product-rule
  derivatives of `TauCeti.lorentzForm`, and constancy along convex intervals.
* Definitions 1 and 2 (`IsEuclideanRectifying`, `IsEuclideanNormal`): classical Euclidean
  rectifying and normal curves in $E^n$ (equations `(2.3)`–`(2.4)`).
* The $g$-position vector field predicate `IsGPositionField` ($\xi_g'(s) = g(s) T_\xi(s)$) and
  integral realization `gPositionField` (equations `(2.5)`–`(2.6)`).
* `SpacelikeFrenetFrame`: unit-speed spacelike curve in $L^{r+2}$ ($n = r + 2 \ge 3$) with
  non-degenerate orthonormal Frenet frame $\{T, N, B_0, \dots, B_{r-1}\}$, frame signatures
  $\varepsilon_N, \varepsilon_B(i) \in \{\pm 1\}$, nowhere-vanishing curvatures, Frenet–Serret
  system `(2.2)`, and orthogonal basis decomposition.
* `NullFrenetFrame`: pseudo-arc-length null curve in $L^{r+2}$ ($n = r + 2 \ge 3$) with null
  Frenet frame $\{T, N, B_0, \dots, B_{r-1}\}$ satisfying inner products `(3.24b)`, Frenet
  system `(3.24a)`, and orthogonal basis decomposition.

## Main declarations

* `Papers.arxiv_2603_28779.LorentzSpace`, `Papers.arxiv_2603_28779.IsSpacelike`,
  `Papers.arxiv_2603_28779.IsTimelike`, `Papers.arxiv_2603_28779.IsNull`
* `Papers.arxiv_2603_28779.hasDerivAt_lorentzForm`,
  `Papers.arxiv_2603_28779.hasDerivAt_lorentzSqNorm`,
  `Papers.arxiv_2603_28779.eq_const_of_hasDerivAt_zero`
* `Papers.arxiv_2603_28779.IsEuclideanRectifying`,
  `Papers.arxiv_2603_28779.IsEuclideanNormal`
* `Papers.arxiv_2603_28779.IsGPositionField`, `Papers.arxiv_2603_28779.gPositionField`
* `Papers.arxiv_2603_28779.SpacelikeFrenetFrame`,
  `Papers.arxiv_2603_28779.SpacelikeFrenetFrame.coord_decomp`
* `Papers.arxiv_2603_28779.NullFrenetFrame`,
  `Papers.arxiv_2603_28779.NullFrenetFrame.coord_decomp`

## Source correspondence

* Section 2, `(2.1)`: `LorentzSpace`, `IsSpacelike`, `IsTimelike`, `IsNull`.
* Section 2, `(2.2)`: `SpacelikeFrenetFrame`.
* Section 2, Definitions 1–2 & `(2.3)`–`(2.4)`: `IsEuclideanRectifying`, `IsEuclideanNormal`.
* Section 2, `(2.5)`–`(2.6)`: `IsGPositionField`, `gPositionField`,
  `isGPositionField_gPositionField`.
* Subsection 3.1, `(3.24a)`–`(3.24b)`: `NullFrenetFrame`.

## Formalization Notes

* Section 2 (prose following `(2.1)`): the source text prints "$g(W,W)=0$ and $W=0$" for null
  vectors; as used throughout Subsection 3.1 (`(3.24b)`), a null vector satisfies
  $\langle W, W \rangle = 0$ and $W \neq 0$, formalized in `IsNull`.
-/

public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_28779

/-- Lorentzian `(m + 1)`-space $L^{m+1} = \mathbb{R} \times \mathbb{R}^m$, equipped with the
Lorentzian scalar product `TauCeti.lorentzForm` of signature `(1, m)`. -/
abbrev LorentzSpace (m : ℕ) := ℝ × EuclideanSpace ℝ (Fin m)

section CausalAndCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `v` in `ℝ × E` is **spacelike** if `TauCeti.lorentzForm v v > 0`. -/
def IsSpacelike (v : ℝ × E) : Prop :=
  0 < TauCeti.lorentzForm v v

/-- A vector `v` in `ℝ × E` is **timelike** if `TauCeti.lorentzForm v v < 0`. -/
def IsTimelike (v : ℝ × E) : Prop :=
  TauCeti.lorentzForm v v < 0

/-- A vector `v` in `ℝ × E` is **null** (lightlike) if `TauCeti.lorentzForm v v = 0` and `v ≠ 0`. -/
def IsNull (v : ℝ × E) : Prop :=
  TauCeti.lorentzForm v v = 0 ∧ v ≠ 0

@[simp]
theorem isSpacelike_iff (v : ℝ × E) : IsSpacelike v ↔ 0 < TauCeti.lorentzForm v v := Iff.rfl

@[simp]
theorem isTimelike_iff (v : ℝ × E) : IsTimelike v ↔ TauCeti.lorentzForm v v < 0 := Iff.rfl

@[simp]
theorem isNull_iff (v : ℝ × E) : IsNull v ↔ TauCeti.lorentzForm v v = 0 ∧ v ≠ 0 := Iff.rfl

/-- Product rule for `TauCeti.lorentzForm` along two differentiable curves. -/
theorem hasDerivAt_lorentzForm {u v : ℝ → ℝ × E} {u' v' : ℝ × E} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ TauCeti.lorentzForm (u t) (v t))
      (TauCeti.lorentzForm u' (v s) + TauCeti.lorentzForm (u s) v') s := by
  have h1 : HasDerivAt (fun t ↦ (u t).1) u'.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s hu
  have h2 : HasDerivAt (fun t ↦ (u t).2) u'.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s hu
  have k1 : HasDerivAt (fun t ↦ (v t).1) v'.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s hv
  have k2 : HasDerivAt (fun t ↦ (v t).2) v'.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s hv
  have hcomb : HasDerivAt (fun t ↦ ⟪(u t).2, (v t).2⟫ - (u t).1 * (v t).1)
      ((⟪u'.2, (v s).2⟫ + ⟪(u s).2, v'.2⟫) - (u'.1 * (v s).1 + (u s).1 * v'.1)) s :=
    ((h2.inner (𝕜 := ℝ) k2).sub (h1.mul k1)).congr_deriv (by ring)
  have heq : (fun t ↦ TauCeti.lorentzForm (u t) (v t)) =
      fun t ↦ ⟪(u t).2, (v t).2⟫ - (u t).1 * (v t).1 :=
    funext fun t ↦ TauCeti.lorentzForm_apply (u t) (v t)
  rw [heq]
  convert hcomb using 1
  simp only [TauCeti.lorentzForm_apply]
  ring

/-- Derivative of the Lorentzian square norm `t ↦ TauCeti.lorentzForm (u t) (u t)`. -/
theorem hasDerivAt_lorentzSqNorm {u : ℝ → ℝ × E} {u' : ℝ × E} {s : ℝ}
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t ↦ TauCeti.lorentzForm (u t) (u t))
      (2 * TauCeti.lorentzForm u' (u s)) s := by
  convert hasDerivAt_lorentzForm hu hu using 1
  rw [TauCeti.lorentzForm_comm (u s) u', two_mul]

/-- A vector-valued function with zero derivative everywhere on a convex set is constant there. -/
theorem vec_eq_const_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → F}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  rcases eq_or_ne s₁ s₂ with rfl | hne
  · rfl
  · have hlt : min s₁ s₂ < max s₁ s₂ := by
      rcases lt_or_gt_of_ne hne with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    have hsub : Icc (min s₁ s₂) (max s₁ s₂) ⊆ I := by
      simpa only [uIcc] using hI.ordConnected.uIcc_subset hs₁ hs₂
    have hs₁_mem : s₁ ∈ Icc (min s₁ s₂) (max s₁ s₂) := ⟨min_le_left _ _, le_max_left _ _⟩
    have hs₂_mem : s₂ ∈ Icc (min s₁ s₂) (max s₁ s₂) := ⟨min_le_right _ _, le_max_right _ _⟩
    exact (convex_Icc (min s₁ s₂) (max s₁ s₂)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hf s (hsub hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hf s (hsub hs)).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc hlt s hs)]
        simp)
      hs₁_mem hs₂_mem

/-- A real-valued function with zero derivative everywhere on a convex set is constant there. -/
theorem eq_const_of_hasDerivAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ :=
  vec_eq_const_of_hasDerivAt_zero hI hf hs₁ hs₂

/-- Definition 1 (`arXiv:2603.28779`, Section 2, `(2.3)`): a curve `ξ : I → E^n` in Euclidean
$n$-space with principal normal vector field `N` is a **rectifying curve** if its position vector
always lies in the orthogonal complement $N(s)^\perp$, i.e., `⟪ξ s, N s⟫ = 0` for all `s ∈ I`. -/
def IsEuclideanRectifying {n : ℕ} (I : Set ℝ)
    (ξ N : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s ∈ I, ⟪ξ s, N s⟫ = 0

/-- Definition 2 (`arXiv:2603.28779`, Section 2, `(2.4)`): a curve `ξ : I → E^n` in Euclidean
$n$-space with tangent vector field `T` is a **normal curve** if its position vector always lies
in the orthogonal complement $T(s)^\perp$, i.e., `⟪ξ s, T s⟫ = 0` for all `s ∈ I`. -/
def IsEuclideanNormal {n : ℕ} (I : Set ℝ)
    (ξ T : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s ∈ I, ⟪ξ s, T s⟫ = 0

@[simp]
theorem isEuclideanRectifying_iff {n : ℕ} (I : Set ℝ)
    (ξ N : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsEuclideanRectifying I ξ N ↔ ∀ s ∈ I, ⟪ξ s, N s⟫ = 0 := Iff.rfl

@[simp]
theorem isEuclideanNormal_iff {n : ℕ} (I : Set ℝ)
    (ξ T : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsEuclideanNormal I ξ T ↔ ∀ s ∈ I, ⟪ξ s, T s⟫ = 0 := Iff.rfl

/-- A curve `ξg : ℝ → ℝ × E` is a **$g$-position vector field** of `ξ` along `I` with respect
to `g : ℝ → ℝ` if `ξg'(s) = g(s) • deriv ξ s` for all `s ∈ I` (equations `(2.5)`–`(2.6)`). -/
def IsGPositionField (I : Set ℝ) (ξ : ℝ → ℝ × E) (g : ℝ → ℝ) (ξg : ℝ → ℝ × E) : Prop :=
  ∀ s ∈ I, HasDerivAt ξg (g s • deriv ξ s) s

@[simp]
theorem isGPositionField_iff (I : Set ℝ) (ξ : ℝ → ℝ × E) (g : ℝ → ℝ) (ξg : ℝ → ℝ × E) :
    IsGPositionField I ξ g ξg ↔ ∀ s ∈ I, HasDerivAt ξg (g s • deriv ξ s) s :=
  Iff.rfl

/-- Explicit integral construction $\xi_g(s) = v_0 + \int_{s_0}^s g(u)\,\xi'(u)\,du$ of a
$g$-position vector field on an open interval. -/
noncomputable def gPositionField (ξ : ℝ → ℝ × E) (g : ℝ → ℝ) (s₀ : ℝ) (v₀ : ℝ × E) (s : ℝ) :
    ℝ × E :=
  v₀ + ∫ u in s₀..s, g u • deriv ξ u

/-- On an open interval `I`, if `u ↦ g u • deriv ξ u` is continuous on `I`, then
`gPositionField ξ g s₀ v₀` is a $g$-position vector field of `ξ` on `I`. -/
theorem isGPositionField_gPositionField [CompleteSpace E] {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I)
    {ξ : ℝ → ℝ × E} {g : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ g u • deriv ξ u) I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (v₀ : ℝ × E) :
    IsGPositionField I ξ g (gPositionField ξ g s₀ v₀) := by
  intro s hs
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (hconv.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter hI s hs)
    (hcont.continuousAt (hI.mem_nhds hs))
  change HasDerivAt (fun t ↦ v₀ + ∫ u in s₀..t, g u • deriv ξ u) (g s • deriv ξ s) s
  exact hderiv.const_add v₀

end CausalAndCalculus

/-! ### Spacelike Frenet Frame in $L^{r+2}$ ($n = r + 2 \ge 3$) -/

section SpacelikeFrenet

/-- A unit-speed spacelike curve $\xi : I \to L^{r+2}$ ($n = r + 2 \ge 3$) equipped with its
non-degenerate orthonormal Frenet frame $\{T, N, B_0, \dots, B_{r-1}\}$, signatures
$\varepsilon_N, \varepsilon_B(i) \in \{\pm 1\}$, nowhere-vanishing curvatures
$\kappa_1, \kappa_2, \kappa_B$, and Frenet–Serret equations `(2.2)`. -/
structure SpacelikeFrenetFrame (r : ℕ) (I : Set ℝ) (ξ : ℝ → LorentzSpace (r + 1)) where
  /-- Number of binormal vectors is at least `1` (`n = r + 2 ≥ 3`). -/
  hr : 1 ≤ r
  /-- Unit tangent vector field $T = \xi'$. -/
  T : ℝ → LorentzSpace (r + 1)
  /-- Unit principal normal vector field $N$. -/
  N : ℝ → LorentzSpace (r + 1)
  /-- Binormal vector fields $B_0, \dots, B_{r-1}$ (representing $B_1, \dots, B_{n-2}$). -/
  B : Fin r → ℝ → LorentzSpace (r + 1)
  /-- Causal indicator $\varepsilon_1 = \langle N, N \rangle \in \{\pm 1\}$. -/
  sigN : ℝ
  /-- Causal indicators $\varepsilon_{i+2} = \langle B_i, B_i \rangle \in \{\pm 1\}$. -/
  sigB : Fin r → ℝ
  /-- First curvature $\kappa_1$. -/
  kappa1 : ℝ → ℝ
  /-- Second curvature $\kappa_2$. -/
  kappa2 : ℝ → ℝ
  /-- Higher curvatures $\kappa_{j+3}$ for $j \in \mathrm{Fin}\,(r - 1)$. -/
  kappaB : Fin (r - 1) → ℝ → ℝ
  /-- Differentiability and unit spacelike speed $\langle T, T \rangle = 1$. -/
  unit_speed : ∀ s ∈ I, HasDerivAt ξ (T s) s ∧ TauCeti.lorentzForm (T s) (T s) = 1
  /-- $\varepsilon_1^2 = 1$. -/
  sigN_sq : sigN ^ 2 = 1
  /-- $\varepsilon_{i+2}^2 = 1$ for every binormal. -/
  sigB_sq : ∀ i : Fin r, sigB i ^ 2 = 1
  /-- Nowhere-vanishing first curvature $\kappa_1(s) \neq 0$. -/
  kappa1_ne : ∀ s ∈ I, kappa1 s ≠ 0
  /-- Nowhere-vanishing second curvature $\kappa_2(s) \neq 0$. -/
  kappa2_ne : ∀ s ∈ I, kappa2 s ≠ 0
  /-- Nowhere-vanishing higher curvatures $\kappa_{j+3}(s) \neq 0$. -/
  kappaB_ne : ∀ (j : Fin (r - 1)) (s : ℝ), s ∈ I → kappaB j s ≠ 0
  /-- $\langle N, N \rangle = \varepsilon_1$. -/
  norm_N : ∀ s ∈ I, TauCeti.lorentzForm (N s) (N s) = sigN
  /-- $\langle B_i, B_i \rangle = \varepsilon_{i+2}$. -/
  norm_B : ∀ (i : Fin r) (s : ℝ), s ∈ I → TauCeti.lorentzForm (B i s) (B i s) = sigB i
  /-- $\langle T, N \rangle = 0$. -/
  ortho_TN : ∀ s ∈ I, TauCeti.lorentzForm (T s) (N s) = 0
  /-- $\langle T, B_i \rangle = 0$. -/
  ortho_TB : ∀ (i : Fin r) (s : ℝ), s ∈ I → TauCeti.lorentzForm (T s) (B i s) = 0
  /-- $\langle N, B_i \rangle = 0$. -/
  ortho_NB : ∀ (i : Fin r) (s : ℝ), s ∈ I → TauCeti.lorentzForm (N s) (B i s) = 0
  /-- $\langle B_i, B_j \rangle = 0$ for $i \neq j$. -/
  ortho_BB : ∀ {i j : Fin r}, i ≠ j → ∀ s ∈ I, TauCeti.lorentzForm (B i s) (B j s) = 0
  /-- First Frenet equation $T' = \kappa_1 N$. -/
  deriv_T : ∀ s ∈ I, HasDerivAt T (kappa1 s • N s) s
  /-- Second Frenet equation $N' = -\varepsilon_1 \kappa_1 T + \kappa_2 B_0$. -/
  deriv_N : ∀ s ∈ I,
    HasDerivAt N ((-sigN * kappa1 s) • T s + kappa2 s • B ⟨0, hr⟩ s) s
  /-- Binormal Frenet equations `(2.2)` for $B_i'$. -/
  deriv_B : ∀ (i : Fin r) (s : ℝ), s ∈ I →
    HasDerivAt (B i)
      ((if h0 : i.1 = 0 then
          (-sigN * sigB i * kappa2 s) • N s
        else
          (-sigB ⟨i.1 - 1, by omega⟩ * sigB i *
            kappaB ⟨i.1 - 1, by omega⟩ s) • B ⟨i.1 - 1, by omega⟩ s) +
       (if hlast : i.1 + 1 < r then
          kappaB ⟨i.1, by omega⟩ s • B ⟨i.1 + 1, hlast⟩ s
        else 0)) s

namespace SpacelikeFrenetFrame

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)} (F : SpacelikeFrenetFrame r I ξ)

lemma sigN_ne_zero : F.sigN ≠ 0 := by
  intro h
  have := F.sigN_sq
  rw [h] at this
  norm_num at this

lemma sigB_ne_zero (i : Fin r) : F.sigB i ≠ 0 := by
  intro h
  have := F.sigB_sq i
  rw [h] at this
  norm_num at this

/-- Any vector `v` in $L^{r+2}$ expands uniquely in the non-degenerate orthonormal frame
$\{T(s), N(s), B_0(s), \dots, B_{r-1}(s)\}$. -/
theorem coord_decomp {s : ℝ} (hs : s ∈ I) (v : LorentzSpace (r + 1)) :
    v = TauCeti.lorentzForm v (F.T s) • F.T s +
        (F.sigN * TauCeti.lorentzForm v (F.N s)) • F.N s +
        ∑ i : Fin r, (F.sigB i * TauCeti.lorentzForm v (F.B i s)) • F.B i s := by
  let e : Fin (r + 2) → LorentzSpace (r + 1) :=
    Fin.cases (F.T s) (Fin.cases (F.N s) fun i ↦ F.B i s)
  let σ : Fin (r + 2) → ℝ :=
    Fin.cases 1 (Fin.cases F.sigN F.sigB)
  have hortho : ∀ a b : Fin (r + 2), a ≠ b → TauCeti.lorentzForm (e a) (e b) = 0 := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b' =>
        cases b' using Fin.cases with
        | zero => exact F.ortho_TN s hs
        | succ j => exact F.ortho_TB j s hs
    | succ a' =>
      cases a' using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rw [TauCeti.lorentzForm_comm]; exact F.ortho_TN s hs
        | succ b' =>
          cases b' using Fin.cases with
          | zero => exact absurd rfl hab
          | succ j => exact F.ortho_NB j s hs
      | succ i =>
        cases b using Fin.cases with
        | zero => rw [TauCeti.lorentzForm_comm]; exact F.ortho_TB i s hs
        | succ b' =>
          cases b' using Fin.cases with
          | zero => rw [TauCeti.lorentzForm_comm]; exact F.ortho_NB i s hs
          | succ j =>
            have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
            exact F.ortho_BB hij s hs
  have hnorm : ∀ a : Fin (r + 2), TauCeti.lorentzForm (e a) (e a) = σ a := by
    intro a
    refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun i ↦ ?_) a') a
    · exact (F.unit_speed s hs).2
    · exact F.norm_N s hs
    · exact F.norm_B i s hs
  have hσ_ne : ∀ a : Fin (r + 2), σ a ≠ 0 := by
    intro a
    refine Fin.cases one_ne_zero (fun a' ↦ Fin.cases F.sigN_ne_zero F.sigB_ne_zero a') a
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h0 : TauCeti.lorentzForm (∑ b, c b • e b) (e a) = 0 := by rw [hc, map_zero, zero_apply]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single a] at h0
    · rw [hnorm a] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hσ_ne a)
    · intro b _ hba
      rw [hortho b a hba, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hfinrank : Module.finrank ℝ (LorentzSpace (r + 1)) = Fintype.card (Fin (r + 2)) := by
    simp [LorentzSpace, Module.finrank_prod, Fintype.card_fin]
    omega
  let b : Module.Basis (Fin (r + 2)) ℝ (LorentzSpace (r + 1)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hfinrank.symm
  have hv : v = ∑ a : Fin (r + 2), b.repr v a • e a := by
    simpa [b] using (b.sum_repr v).symm
  have hcoord : ∀ a : Fin (r + 2), b.repr v a = σ a * TauCeti.lorentzForm v (e a) := by
    intro a
    have hpair : TauCeti.lorentzForm v (e a) = b.repr v a * σ a := by
      conv_lhs => rw [hv]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [hnorm a]
      · intro k _ hka
        rw [hortho k a hka, mul_zero]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    have hσ2 : σ a ^ 2 = 1 := by
      refine Fin.cases (one_pow 2) (fun a' ↦ Fin.cases F.sigN_sq F.sigB_sq a') a
    calc b.repr v a = b.repr v a * σ a ^ 2 := by rw [hσ2, mul_one]
      _ = σ a * (b.repr v a * σ a) := by ring
      _ = σ a * TauCeti.lorentzForm v (e a) := by rw [hpair]
  have hsum : ∑ a : Fin (r + 2), b.repr v a • e a =
      TauCeti.lorentzForm v (F.T s) • F.T s +
      (F.sigN * TauCeti.lorentzForm v (F.N s)) • F.N s +
      ∑ i : Fin r, (F.sigB i * TauCeti.lorentzForm v (F.B i s)) • F.B i s := by
    simp only [hcoord]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [e, σ, Fin.cases_zero, Fin.cases_succ, one_mul, add_assoc]
  exact hv.trans hsum

/-- Lorentzian square norm of a vector expanded in the spacelike Frenet frame. -/
theorem lorentzSqNorm_linearComb {s : ℝ} (hs : s ∈ I) (w₀ wN : ℝ) (w : Fin r → ℝ) :
    let v := w₀ • F.T s + wN • F.N s + ∑ i : Fin r, w i • F.B i s
    TauCeti.lorentzForm v v = w₀ ^ 2 + F.sigN * wN ^ 2 + ∑ i : Fin r, F.sigB i * w i ^ 2 := by
  intro v
  have hT : TauCeti.lorentzForm v (F.T s) = w₀ := by
    simp [v, (F.unit_speed s hs).2, F.ortho_TN s hs, F.ortho_TB _ s hs,
      TauCeti.lorentzForm_comm (F.N s) (F.T s), TauCeti.lorentzForm_comm (F.B _ s) (F.T s)]
  have hN : TauCeti.lorentzForm v (F.N s) = F.sigN * wN := by
    simp [v, F.norm_N s hs, F.ortho_TN s hs, F.ortho_NB _ s hs,
      TauCeti.lorentzForm_comm (F.B _ s) (F.N s), mul_comm]
  have hB : ∀ i : Fin r, TauCeti.lorentzForm v (F.B i s) = F.sigB i * w i := by
    intro i
    simp only [v, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply,
      F.ortho_TB i s hs, F.ortho_NB i s hs]
    rw [Finset.sum_eq_single i]
    · rw [F.norm_B i s hs]; ring
    · intro j _ hji
      rw [F.ortho_BB hji s hs, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc TauCeti.lorentzForm v v
      = w₀ * TauCeti.lorentzForm (F.T s) v + wN * TauCeti.lorentzForm (F.N s) v +
          ∑ i : Fin r, w i * TauCeti.lorentzForm (F.B i s) v := by
        conv_lhs => arg 1; dsimp only [v]
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply]
    _ = w₀ * TauCeti.lorentzForm v (F.T s) + wN * TauCeti.lorentzForm v (F.N s) +
          ∑ i : Fin r, w i * TauCeti.lorentzForm v (F.B i s) := by
        simp only [TauCeti.lorentzForm_comm]
    _ = w₀ ^ 2 + F.sigN * wN ^ 2 + ∑ i : Fin r, F.sigB i * w i ^ 2 := by
        simp only [hT, hN, hB]
        have hsum_eq : ∑ i : Fin r, w i * (F.sigB i * w i) =
            ∑ i : Fin r, F.sigB i * w i ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_eq]
        ring

end SpacelikeFrenetFrame

end SpacelikeFrenet

/-! ### Null Frenet Frame in $L^{r+2}$ ($n = r + 2 \ge 3$) -/

section NullFrenet

/-- A pseudo-arc-length null curve $\xi : I \to L^{r+2}$ ($n = r + 2 \ge 3$) equipped with its
null Frenet frame $\{T, N, B_0, \dots, B_{r-1}\}$ (where $B_0$ denotes $B_1^\xi$ and
$B_{i-1}$ denotes $B_i^\xi$ for $i \ge 2$), inner products `(3.24b)`, nowhere-vanishing
curvatures, and null Frenet–Serret equations `(3.24a)`. -/
structure NullFrenetFrame (r : ℕ) (I : Set ℝ) (ξ : ℝ → LorentzSpace (r + 1)) where
  /-- Number of binormal vectors is at least `1` (`n = r + 2 ≥ 3`). -/
  hr : 1 ≤ r
  /-- Null tangent vector field $T = \xi'$. -/
  T : ℝ → LorentzSpace (r + 1)
  /-- Unit spacelike principal normal vector field $N$. -/
  N : ℝ → LorentzSpace (r + 1)
  /-- Binormal vector fields $B_0, \dots, B_{r-1}$ (representing $B_1^\xi, \dots, B_{n-2}^\xi$). -/
  B : Fin r → ℝ → LorentzSpace (r + 1)
  /-- First curvature $\kappa_1$. -/
  kappa1 : ℝ → ℝ
  /-- Second curvature $\kappa_2$. -/
  kappa2 : ℝ → ℝ
  /-- Higher curvatures $\kappa_{j+3}$ for $j \in \mathrm{Fin}\,(r - 2)$. -/
  kappaB : Fin (r - 2) → ℝ → ℝ
  /-- Velocity $T = \xi'$, $\langle T, T \rangle = 0$, and $T(s) \neq 0$. -/
  null_speed : ∀ s ∈ I, HasDerivAt ξ (T s) s ∧ TauCeti.lorentzForm (T s) (T s) = 0 ∧ T s ≠ 0
  /-- Nowhere-vanishing first curvature $\kappa_1(s) \neq 0$. -/
  kappa1_ne : ∀ s ∈ I, kappa1 s ≠ 0
  /-- Nowhere-vanishing second curvature $\kappa_2(s) \neq 0$. -/
  kappa2_ne : ∀ s ∈ I, kappa2 s ≠ 0
  /-- Nowhere-vanishing higher curvatures $\kappa_{j+3}(s) \neq 0$. -/
  kappaB_ne : ∀ (j : Fin (r - 2)) (s : ℝ), s ∈ I → kappaB j s ≠ 0
  /-- $\langle B_0, B_0 \rangle = 0$ (equation `(3.24b)`). -/
  norm_B0 : ∀ s ∈ I, TauCeti.lorentzForm (B ⟨0, hr⟩ s) (B ⟨0, hr⟩ s) = 0
  /-- $\langle T, B_0 \rangle = 1$ (equation `(3.24b)`). -/
  inner_TB0 : ∀ s ∈ I, TauCeti.lorentzForm (T s) (B ⟨0, hr⟩ s) = 1
  /-- $\langle N, N \rangle = 1$ (equation `(3.24b)`). -/
  norm_N : ∀ s ∈ I, TauCeti.lorentzForm (N s) (N s) = 1
  /-- $\langle B_i, B_i \rangle = 1$ for $i \ge 1$ (equation `(3.24b)`). -/
  norm_B_succ : ∀ (i : Fin r), i.1 ≠ 0 → ∀ s ∈ I, TauCeti.lorentzForm (B i s) (B i s) = 1
  /-- $\langle T, N \rangle = 0$. -/
  ortho_TN : ∀ s ∈ I, TauCeti.lorentzForm (T s) (N s) = 0
  /-- $\langle T, B_i \rangle = 0$ for $i \ge 1$. -/
  ortho_TB_succ : ∀ (i : Fin r), i.1 ≠ 0 → ∀ s ∈ I, TauCeti.lorentzForm (T s) (B i s) = 0
  /-- $\langle N, B_i \rangle = 0$. -/
  ortho_NB : ∀ (i : Fin r) (s : ℝ), s ∈ I → TauCeti.lorentzForm (N s) (B i s) = 0
  /-- $\langle B_i, B_j \rangle = 0$ for $i \neq j$. -/
  ortho_BB : ∀ {i j : Fin r}, i ≠ j → ∀ s ∈ I, TauCeti.lorentzForm (B i s) (B j s) = 0
  /-- First null Frenet equation $T' = N$. -/
  deriv_T : ∀ s ∈ I, HasDerivAt T (N s) s
  /-- Second null Frenet equation $N' = \kappa_1 T - B_0$. -/
  deriv_N : ∀ s ∈ I, HasDerivAt N (kappa1 s • T s - B ⟨0, hr⟩ s) s
  /-- Binormal null Frenet equations `(3.24a)` for $B_i'$. -/
  deriv_B : ∀ (i : Fin r) (s : ℝ), s ∈ I →
    HasDerivAt (B i)
      (if h0 : i.1 = 0 then
        (-kappa1 s) • N s +
          (if h1 : 1 < r then kappa2 s • B ⟨1, h1⟩ s else 0)
      else if h1 : i.1 = 1 then
        (-kappa2 s) • T s +
          (if h2 : 2 < r then kappaB ⟨0, by omega⟩ s • B ⟨2, h2⟩ s else 0)
      else
        (-kappaB ⟨i.1 - 2, by omega⟩ s) • B ⟨i.1 - 1, by omega⟩ s +
          (if hlast : i.1 + 1 < r then
            kappaB ⟨i.1 - 1, by omega⟩ s • B ⟨i.1 + 1, hlast⟩ s
          else 0)) s

namespace NullFrenetFrame

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)} (F : NullFrenetFrame r I ξ)

/-- Any vector `v` in $L^{r+2}$ expands uniquely in the null Frenet frame
$\{T(s), N(s), B_0(s), \dots, B_{r-1}(s)\}$. -/
theorem coord_decomp {s : ℝ} (hs : s ∈ I) (v : LorentzSpace (r + 1)) :
    v = TauCeti.lorentzForm v (F.B ⟨0, F.hr⟩ s) • F.T s +
        TauCeti.lorentzForm v (F.N s) • F.N s +
        TauCeti.lorentzForm v (F.T s) • F.B ⟨0, F.hr⟩ s +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
          TauCeti.lorentzForm v (F.B i s) • F.B i s := by
  let e : Fin (r + 2) → LorentzSpace (r + 1) :=
    Fin.cases (F.T s) (Fin.cases (F.N s) fun i ↦ F.B i s)
  have hpair_eval : ∀ (c : Fin (r + 2) → ℝ) (z : LorentzSpace (r + 1)),
      TauCeti.lorentzForm (∑ a, c a • e a) z =
        c 0 * TauCeti.lorentzForm (F.T s) z +
        c (Fin.succ 0) * TauCeti.lorentzForm (F.N s) z +
        ∑ i : Fin r, c i.succ.succ * TauCeti.lorentzForm (F.B i s) z := by
    intro c z
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [e, Fin.cases_zero, Fin.cases_succ, add_assoc]
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have htest : ∀ z : LorentzSpace (r + 1),
        TauCeti.lorentzForm (∑ b, c b • e b) z = 0 := fun z ↦ by
      rw [hc, map_zero, zero_apply]
    refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun i ↦ ?_) a') a
    · have h0 := htest (F.B ⟨0, F.hr⟩ s)
      rw [hpair_eval, F.inner_TB0 s hs, mul_one,
        F.ortho_NB ⟨0, F.hr⟩ s hs, mul_zero, add_zero] at h0
      rw [Finset.sum_eq_zero, add_zero] at h0
      · exact h0
      · intro j _
        by_cases hj : j = ⟨0, F.hr⟩
        · subst hj; rw [F.norm_B0 s hs, mul_zero]
        · rw [F.ortho_BB hj s hs, mul_zero]
    · have h0 := htest (F.N s)
      rw [hpair_eval, F.ortho_TN s hs, mul_zero, zero_add, F.norm_N s hs, mul_one] at h0
      rw [Finset.sum_eq_zero, add_zero] at h0
      · exact h0
      · intro j _
        rw [TauCeti.lorentzForm_comm, F.ortho_NB j s hs, mul_zero]
    · by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, F.hr⟩ := Fin.ext hi0
        subst hi_eq
        have h0 := htest (F.T s)
        rw [hpair_eval, (F.null_speed s hs).2.1, mul_zero, zero_add,
          TauCeti.lorentzForm_comm (F.N s) (F.T s), F.ortho_TN s hs, mul_zero, zero_add] at h0
        rw [Finset.sum_eq_single ⟨0, F.hr⟩] at h0
        · rw [TauCeti.lorentzForm_comm, F.inner_TB0 s hs, mul_one] at h0
          exact h0
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          rw [TauCeti.lorentzForm_comm, F.ortho_TB_succ j hj0 s hs, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have h0 := htest (F.B i s)
        rw [hpair_eval, F.ortho_TB_succ i hi0 s hs, mul_zero, zero_add,
          F.ortho_NB i s hs, mul_zero, zero_add] at h0
        rw [Finset.sum_eq_single i] at h0
        · rw [F.norm_B_succ i hi0 s hs, mul_one] at h0
          exact h0
        · intro j _ hji
          rw [F.ortho_BB hji s hs, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
  have hfinrank : Module.finrank ℝ (LorentzSpace (r + 1)) = Fintype.card (Fin (r + 2)) := by
    simp [LorentzSpace, Module.finrank_prod, Fintype.card_fin]
    omega
  let b : Module.Basis (Fin (r + 2)) ℝ (LorentzSpace (r + 1)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hfinrank.symm
  have hv : v = ∑ a : Fin (r + 2), b.repr v a • e a := by
    simpa [b] using (b.sum_repr v).symm
  have hpair_B0 : TauCeti.lorentzForm v (F.B ⟨0, F.hr⟩ s) = b.repr v 0 := by
    conv_lhs => rw [hv]
    rw [hpair_eval, F.inner_TB0 s hs, mul_one,
      F.ortho_NB ⟨0, F.hr⟩ s hs, mul_zero, add_zero]
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    by_cases hj : j = ⟨0, F.hr⟩
    · subst hj; rw [F.norm_B0 s hs, mul_zero]
    · rw [F.ortho_BB hj s hs, mul_zero]
  have hpair_N : TauCeti.lorentzForm v (F.N s) = b.repr v (Fin.succ 0) := by
    conv_lhs => rw [hv]
    rw [hpair_eval, F.ortho_TN s hs, mul_zero, zero_add, F.norm_N s hs, mul_one]
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    rw [TauCeti.lorentzForm_comm, F.ortho_NB j s hs, mul_zero]
  have hpair_T : TauCeti.lorentzForm v (F.T s) = b.repr v (⟨0, F.hr⟩ : Fin r).succ.succ := by
    conv_lhs => rw [hv]
    rw [hpair_eval, (F.null_speed s hs).2.1, mul_zero, zero_add,
      TauCeti.lorentzForm_comm (F.N s) (F.T s), F.ortho_TN s hs, mul_zero, zero_add]
    rw [Finset.sum_eq_single ⟨0, F.hr⟩]
    · rw [TauCeti.lorentzForm_comm, F.inner_TB0 s hs, mul_one]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      rw [TauCeti.lorentzForm_comm, F.ortho_TB_succ j hj0 s hs, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hpair_B : ∀ (i : Fin r), i.1 ≠ 0 →
      TauCeti.lorentzForm v (F.B i s) = b.repr v i.succ.succ := by
    intro i hi0
    conv_lhs => rw [hv]
    rw [hpair_eval, F.ortho_TB_succ i hi0 s hs, mul_zero, zero_add,
      F.ortho_NB i s hs, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [F.norm_B_succ i hi0 s hs, mul_one]
    · intro j _ hji
      rw [F.ortho_BB hji s hs, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hsplit : ∑ i : Fin r, b.repr v i.succ.succ • F.B i s =
      b.repr v (⟨0, F.hr⟩ : Fin r).succ.succ • F.B ⟨0, F.hr⟩ s +
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
        b.repr v i.succ.succ • F.B i s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ i.1 = 0)]
    have hfilt0 : Finset.univ.filter (fun i : Fin r ↦ i.1 = 0) = {⟨0, F.hr⟩} := by
      ext i
      simp [Fin.ext_iff]
    rw [hfilt0, Finset.sum_singleton]
  calc v = ∑ a : Fin (r + 2), b.repr v a • e a := hv
    _ = b.repr v 0 • F.T s + b.repr v (Fin.succ 0) • F.N s +
          ∑ i : Fin r, b.repr v i.succ.succ • F.B i s := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [e, Fin.cases_zero, Fin.cases_succ, add_assoc]
    _ = TauCeti.lorentzForm v (F.B ⟨0, F.hr⟩ s) • F.T s +
        TauCeti.lorentzForm v (F.N s) • F.N s +
        TauCeti.lorentzForm v (F.T s) • F.B ⟨0, F.hr⟩ s +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
          TauCeti.lorentzForm v (F.B i s) • F.B i s := by
        rw [hsplit, ← add_assoc, hpair_B0, hpair_N, hpair_T]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hpair_B i (Finset.mem_filter.mp hi).2]

/-- Lorentzian square norm of a vector expanded in the null Frenet frame. -/
theorem lorentzSqNorm_linearComb {s : ℝ} (hs : s ∈ I) (w₀ wN : ℝ) (w : Fin r → ℝ) :
    let v := w₀ • F.T s + wN • F.N s + ∑ i : Fin r, w i • F.B i s
    TauCeti.lorentzForm v v =
      2 * w₀ * w ⟨0, F.hr⟩ + wN ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0), w i ^ 2 := by
  intro v
  have hT : TauCeti.lorentzForm v (F.T s) = w ⟨0, F.hr⟩ := by
    simp only [v, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum,
      sum_apply, (F.null_speed s hs).2.1, TauCeti.lorentzForm_comm (F.N s) (F.T s),
      F.ortho_TN s hs, mul_zero, zero_add]
    rw [Finset.sum_eq_single ⟨0, F.hr⟩]
    · rw [TauCeti.lorentzForm_comm, F.inner_TB0 s hs, mul_one]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      rw [TauCeti.lorentzForm_comm, F.ortho_TB_succ j hj0 s hs, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hN : TauCeti.lorentzForm v (F.N s) = wN := by
    simp only [v, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum,
      sum_apply, F.ortho_TN s hs, F.norm_N s hs, mul_zero, mul_one, zero_add]
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    rw [TauCeti.lorentzForm_comm, F.ortho_NB j s hs, mul_zero]
  have hB0 : TauCeti.lorentzForm v (F.B ⟨0, F.hr⟩ s) = w₀ := by
    simp only [v, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum,
      sum_apply, F.inner_TB0 s hs, mul_one, F.ortho_NB ⟨0, F.hr⟩ s hs, mul_zero, add_zero]
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    by_cases hj : j = ⟨0, F.hr⟩
    · subst hj; rw [F.norm_B0 s hs, mul_zero]
    · rw [F.ortho_BB hj s hs, mul_zero]
  have hB_succ : ∀ (i : Fin r), i.1 ≠ 0 → TauCeti.lorentzForm v (F.B i s) = w i := by
    intro i hi0
    simp only [v, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum,
      sum_apply, F.ortho_TB_succ i hi0 s hs, F.ortho_NB i s hs, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [F.norm_B_succ i hi0 s hs, mul_one]
    · intro j _ hji
      rw [F.ortho_BB hji s hs, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hsum_split : ∑ i : Fin r, w i * TauCeti.lorentzForm v (F.B i s) =
      w ⟨0, F.hr⟩ * TauCeti.lorentzForm v (F.B ⟨0, F.hr⟩ s) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
        w i * TauCeti.lorentzForm v (F.B i s) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ i.1 = 0)]
    have hfilt0 : Finset.univ.filter (fun i : Fin r ↦ i.1 = 0) = {⟨0, F.hr⟩} := by
      ext i
      simp [Fin.ext_iff]
    rw [hfilt0, Finset.sum_singleton, add_comm]
  calc TauCeti.lorentzForm v v
      = w₀ * TauCeti.lorentzForm (F.T s) v + wN * TauCeti.lorentzForm (F.N s) v +
          ∑ i : Fin r, w i * TauCeti.lorentzForm (F.B i s) v := by
        conv_lhs => arg 1; dsimp only [v]
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply]
    _ = w₀ * TauCeti.lorentzForm v (F.T s) + wN * TauCeti.lorentzForm v (F.N s) +
          ∑ i : Fin r, w i * TauCeti.lorentzForm v (F.B i s) := by
        simp only [TauCeti.lorentzForm_comm]
    _ = 2 * w₀ * w ⟨0, F.hr⟩ + wN ^ 2 +
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0), w i ^ 2 := by
        rw [hsum_split, hT, hN, hB0]
        have hsum_sq : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
            w i * TauCeti.lorentzForm v (F.B i s) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0), w i ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hB_succ i (Finset.mem_filter.mp hi).2, sq]
        rw [hsum_sq]
        ring

end NullFrenetFrame

end NullFrenet

end Papers.arxiv_2603_28779
