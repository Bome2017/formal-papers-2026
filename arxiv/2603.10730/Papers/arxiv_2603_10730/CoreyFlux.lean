module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter von Schultzendorff, Jakub Wiktor
   Both, Jan Martin Nordbotten, Tor Harald Sandve, "Efficient design of continuation methods for
   hyperbolic transport problems in porous media", arXiv:2603.10730,
   https://arxiv.org/abs/2603.10730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Buckley--Leverett PDE and Constitutive Fractional-Flow Models

This module formalizes the continuous one-dimensional Buckley--Leverett conservation law and the
constitutive fractional-flow models studied by von Schultzendorff, Both, Nordbotten, and Sandve
(`arXiv:2603.10730v1`).

## Main declarations

* `IsBuckleyLeverettClassicalSol`: classical solution predicate for
  $\partial_t S(x, t) + (v / \phi) \partial_x f(S(x, t)) = 0$ on $(0, L) \times (0, T)$ with
  initial saturation $S_0$ and inlet saturation $S_i$.
* `isBuckleyLeverettClassicalSol_timeRescale_iff`: equivalence under time rescaling
  $\tilde{t} = (v / \phi) t$ reducing $v / \phi > 0$ to unit speed $v / \phi = 1$.
* `coreyRelPermW`, `coreyRelPermN`, `coreyFlux`: general power-law Corey relative permeabilities
  and fractional flow $S^{n_w} / (S^{n_w} + M (1 - S)^{n_n})$, together with endpoint values,
  saturation bounds, and phase-relabeling symmetry
  $1 - f_{n_w, n_n, M}(1 - S) = f_{n_n, n_w, M^{-1}}(S)$.
* `quadCoreyFlux`, `quadCoreyInflection`: quadratic Corey fractional flow ($n_w = n_n = 2$),
  $C^\infty$ regularity, exact first and second derivatives, immobile endpoint degeneracy
  $f'(0) = f'(1) = 0$, unique interior inflection point, and failure of global convexity/concavity.
* `linearRelPermFlux`: linear relative permeability fractional flow ($n_w = n_n = 1$), strict
  monotonicity on $[0, 1]$, strict concavity for $0 < M < 1$, identity for $M = 1$, and strict
  convexity for $1 < M$.
* `quadCoreyConcaveHull`, `quadCoreyConvexHull`: Welge tangent upper concave hull and lower
  convex hull of the quadratic Corey flux, establishing tangency, global $C^1$ differentiability,
  extremal majorant/minorant properties, and the Rankine--Hugoniot and Oleinik entropy
  conditions.
-/

@[expose] public section

namespace Papers.arxiv_2603_10730

noncomputable section

/-! ### Continuous 1D Buckley--Leverett PDE -/

/-- Classical solution predicate for the continuous one-dimensional Buckley--Leverett equation
$\partial_t S(x, t) + (v / \phi) \partial_x (f(S(x, t))) = 0$ on $(0, L) \times (0, T)$ with
uniform initial saturation $S(x, 0) = S_0$ on $[0, L]$ and inlet boundary saturation
$S(0, t) = S_i$ on $[0, T]$. -/
def IsBuckleyLeverettClassicalSol (L T v phi : ℝ) (f : ℝ → ℝ)
    (S₀ S_i : ℝ) (S : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (S x) t ∧
    DifferentiableAt ℝ (fun y ↦ S y t) x ∧
    DifferentiableAt ℝ (fun y ↦ f (S y t)) x ∧
    deriv (S x) t + (v / phi) * deriv (fun y ↦ f (S y t)) x = 0) ∧
  (∀ x ∈ Set.Icc 0 L, S x 0 = S₀) ∧
  (∀ t ∈ Set.Icc 0 T, S 0 t = S_i)

theorem isBuckleyLeverettClassicalSol_def (L T v phi : ℝ) (f : ℝ → ℝ)
    (S₀ S_i : ℝ) (S : ℝ → ℝ → ℝ) :
    IsBuckleyLeverettClassicalSol L T v phi f S₀ S_i S ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (S x) t ∧
        DifferentiableAt ℝ (fun y ↦ S y t) x ∧
        DifferentiableAt ℝ (fun y ↦ f (S y t)) x ∧
        deriv (S x) t + (v / phi) * deriv (fun y ↦ f (S y t)) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, S x 0 = S₀) ∧
      (∀ t ∈ Set.Icc 0 T, S 0 t = S_i) :=
  Iff.rfl

/-- Constant saturation fields satisfy the classical Buckley--Leverett equation whenever the
initial and inlet saturations coincide. -/
theorem isBuckleyLeverettClassicalSol_const (L T v phi : ℝ) (f : ℝ → ℝ) (S₀ : ℝ) :
    IsBuckleyLeverettClassicalSol L T v phi f S₀ S₀ (fun _ _ ↦ S₀) := by
  refine ⟨fun x _ t _ ↦ ⟨differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, ?_⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp

/-- Rescaling time by $\tilde{t} = (v / \phi) t$ for $v / \phi > 0$ transforms the
Buckley--Leverett problem on $[0, L] \times [0, T]$ equivalently into the unit-speed problem
($v / \phi = 1$) on $[0, L] \times [0, (v / \phi) T]$. -/
theorem isBuckleyLeverettClassicalSol_timeRescale_iff {L T v phi : ℝ} (hvphi : 0 < v / phi)
    (f : ℝ → ℝ) (S₀ S_i : ℝ) (S : ℝ → ℝ → ℝ) :
    IsBuckleyLeverettClassicalSol L T v phi f S₀ S_i S ↔
      IsBuckleyLeverettClassicalSol L ((v / phi) * T) 1 1 f S₀ S_i
        (fun x t_tilde ↦ S x ((phi / v) * t_tilde)) := by
  have hvphi_ne : v / phi ≠ 0 := hvphi.ne'
  have hv : v ≠ 0 := left_ne_zero_of_mul hvphi_ne
  have hphi : phi ≠ 0 := by
    intro h0
    simp [h0] at hvphi_ne
  have hphiv : 0 < phi / v := by
    rw [← inv_div]
    exact inv_pos.mpr hvphi
  have hprod1 : (phi / v) * (v / phi) = 1 := by field_simp
  have hprod2 : (v / phi) * (phi / v) = 1 := by field_simp
  have hdiff_iff : ∀ (x u : ℝ),
      DifferentiableAt ℝ (fun s ↦ S x ((phi / v) * s)) u ↔
        DifferentiableAt ℝ (S x) ((phi / v) * u) := by
    intro x u
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp u ((hasDerivAt_id u).const_mul (phi / v)).differentiableAt⟩
    have hinv : (v / phi) * ((phi / v) * u) = u := by
      calc (v / phi) * ((phi / v) * u) = ((v / phi) * (phi / v)) * u := by ring
        _ = u := by rw [hprod2, one_mul]
    have h' : DifferentiableAt ℝ (fun s ↦ S x ((phi / v) * s)) ((v / phi) * ((phi / v) * u)) := by
      rwa [hinv]
    have hcomp : DifferentiableAt ℝ ((fun s ↦ S x ((phi / v) * s)) ∘ (fun r ↦ (v / phi) * r))
        ((phi / v) * u) :=
      h'.comp ((phi / v) * u)
        (((hasDerivAt_id ((phi / v) * u)).const_mul (v / phi)).differentiableAt)
    have hfun : ((fun s ↦ S x ((phi / v) * s)) ∘ (fun r ↦ (v / phi) * r)) = S x := by
      ext r
      simp only [Function.comp_apply]
      congr 1
      calc (phi / v) * ((v / phi) * r) = ((phi / v) * (v / phi)) * r := by ring
        _ = r := by rw [hprod1, one_mul]
    rwa [hfun] at hcomp
  have hderiv_eq : ∀ (x u : ℝ), DifferentiableAt ℝ (S x) ((phi / v) * u) →
      deriv (fun s ↦ S x ((phi / v) * s)) u = deriv (S x) ((phi / v) * u) * (phi / v) := by
    intro x u hSt
    have hd := hSt.hasDerivAt.comp u ((hasDerivAt_id u).const_mul (phi / v))
    simpa [Function.comp_def] using hd.deriv
  constructor
  · rintro ⟨hpde, hic, hbc⟩
    refine ⟨fun x hx t_tilde ht_tilde ↦ ?_, fun x hx ↦ by simpa using hic x hx, fun t_tilde ht ↦ ?_⟩
    · have ht : (phi / v) * t_tilde ∈ Set.Ioo 0 T := by
        refine ⟨mul_pos hphiv ht_tilde.1, ?_⟩
        calc (phi / v) * t_tilde < (phi / v) * ((v / phi) * T) :=
              mul_lt_mul_of_pos_left ht_tilde.2 hphiv
          _ = ((phi / v) * (v / phi)) * T := by ring
          _ = T := by rw [hprod1, one_mul]
      obtain ⟨hSt, hSx, hfSx, heq⟩ := hpde x hx ((phi / v) * t_tilde) ht
      refine ⟨(hdiff_iff x t_tilde).mpr hSt, hSx, hfSx, ?_⟩
      rw [hderiv_eq x t_tilde hSt, div_one, one_mul]
      calc deriv (S x) ((phi / v) * t_tilde) * (phi / v) +
            deriv (fun y ↦ f (S y ((phi / v) * t_tilde))) x
          = deriv (S x) ((phi / v) * t_tilde) * (phi / v) +
              (((v / phi) * (phi / v)) *
                deriv (fun y ↦ f (S y ((phi / v) * t_tilde))) x) := by
            rw [hprod2, one_mul]
        _ = (deriv (S x) ((phi / v) * t_tilde) +
              (v / phi) * deriv (fun y ↦ f (S y ((phi / v) * t_tilde))) x) * (phi / v) := by
            ring
        _ = 0 * (phi / v) := by rw [heq]
        _ = 0 := zero_mul _
    · have ht' : (phi / v) * t_tilde ∈ Set.Icc 0 T := by
        refine ⟨mul_nonneg hphiv.le ht.1, ?_⟩
        calc (phi / v) * t_tilde ≤ (phi / v) * ((v / phi) * T) :=
              mul_le_mul_of_nonneg_left ht.2 hphiv.le
          _ = ((phi / v) * (v / phi)) * T := by ring
          _ = T := by rw [hprod1, one_mul]
      exact hbc ((phi / v) * t_tilde) ht'
  · rintro ⟨hpde, hic, hbc⟩
    refine ⟨fun x hx t ht ↦ ?_, fun x hx ↦ by simpa using hic x hx, fun t ht ↦ ?_⟩
    · set t_tilde := (v / phi) * t
      have ht_eq : (phi / v) * t_tilde = t := by
        calc (phi / v) * ((v / phi) * t) = ((phi / v) * (v / phi)) * t := by ring
          _ = t := by rw [hprod1, one_mul]
      have ht_tilde : t_tilde ∈ Set.Ioo 0 ((v / phi) * T) :=
        ⟨mul_pos hvphi ht.1, mul_lt_mul_of_pos_left ht.2 hvphi⟩
      obtain ⟨hSt_tilde, hSx, hfSx, heq⟩ := hpde x hx t_tilde ht_tilde
      have hSt : DifferentiableAt ℝ (S x) t := by
        rw [← ht_eq]
        exact (hdiff_iff x t_tilde).mp hSt_tilde
      dsimp only at hSx hfSx heq
      rw [ht_eq] at hSx hfSx
      refine ⟨hSt, hSx, hfSx, ?_⟩
      have hSt' : DifferentiableAt ℝ (S x) ((phi / v) * t_tilde) := by rwa [ht_eq]
      rw [hderiv_eq x t_tilde hSt', ht_eq, div_one, one_mul] at heq
      calc deriv (S x) t + (v / phi) * deriv (fun y ↦ f (S y t)) x
          = deriv (S x) t * ((phi / v) * (v / phi)) +
              (v / phi) * deriv (fun y ↦ f (S y t)) x := by
            rw [hprod1, mul_one]
        _ = (deriv (S x) t * (phi / v) + deriv (fun y ↦ f (S y t)) x) * (v / phi) := by ring
        _ = 0 * (v / phi) := by rw [heq]
        _ = 0 := zero_mul _
    · set t_tilde := (v / phi) * t
      have ht_eq : (phi / v) * t_tilde = t := by
        calc (phi / v) * ((v / phi) * t) = ((phi / v) * (v / phi)) * t := by ring
          _ = t := by rw [hprod1, one_mul]
      have ht_tilde : t_tilde ∈ Set.Icc 0 ((v / phi) * T) :=
        ⟨mul_nonneg hvphi.le ht.1, mul_le_mul_of_nonneg_left ht.2 hvphi.le⟩
      have h := hbc t_tilde ht_tilde
      dsimp only at h
      rwa [ht_eq] at h

/-! ### General Corey Relative Permeabilities and Fractional Flow -/

/-- Wetting-phase Corey relative permeability $k_{r,\mathrm{w}}(S) = S^{n_w}$. -/
def coreyRelPermW (nW S : ℝ) : ℝ := S ^ nW

/-- Non-wetting-phase Corey relative permeability $k_{r,\mathrm{n}}(S) = (1 - S)^{n_n}$. -/
def coreyRelPermN (nN S : ℝ) : ℝ := (1 - S) ^ nN

/-- General Corey fractional flow function
$f(S) = S^{n_w} / (S^{n_w} + M (1 - S)^{n_n})$ for viscosity ratio $M = \mu_w / \mu_n$. -/
def coreyFlux (nW nN M S : ℝ) : ℝ :=
  coreyRelPermW nW S / (coreyRelPermW nW S + M * coreyRelPermN nN S)

theorem coreyRelPermW_def (nW S : ℝ) : coreyRelPermW nW S = S ^ nW := rfl

theorem coreyRelPermN_def (nN S : ℝ) : coreyRelPermN nN S = (1 - S) ^ nN := rfl

theorem coreyFlux_def (nW nN M S : ℝ) :
    coreyFlux nW nN M S = coreyRelPermW nW S / (coreyRelPermW nW S + M * coreyRelPermN nN S) :=
  rfl

/-- Strict positivity of the total mobility denominator $S^{n_w} + M (1 - S)^{n_n}$ on $[0, 1]$
whenever $n_w > 0$ and $M > 0$. -/
theorem coreyFlux_denom_pos {nW nN M S : ℝ} (hnW : 0 < nW) (hM : 0 < M)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    0 < coreyRelPermW nW S + M * coreyRelPermN nN S := by
  rcases eq_or_lt_of_le hS.1 with rfl | hS0
  · simp [coreyRelPermW, coreyRelPermN, Real.zero_rpow hnW.ne', hM]
  · have h1 : 0 < coreyRelPermW nW S := Real.rpow_pos_of_pos hS0 nW
    have h2 : 0 ≤ M * coreyRelPermN nN S :=
      mul_nonneg hM.le (Real.rpow_nonneg (sub_nonneg.mpr hS.2) nN)
    linarith

@[simp]
theorem coreyFlux_zero {nW nN : ℝ} (hnW : 0 < nW) (M : ℝ) :
    coreyFlux nW nN M 0 = 0 := by
  simp [coreyFlux, coreyRelPermW, Real.zero_rpow hnW.ne']

@[simp]
theorem coreyFlux_one {nW nN : ℝ} (hnN : 0 < nN) (M : ℝ) :
    coreyFlux nW nN M 1 = 1 := by
  simp [coreyFlux, coreyRelPermW, coreyRelPermN, Real.zero_rpow hnN.ne']

/-- The Corey fractional flow maps $[0, 1]$ into $[0, 1]$ for positive wetting exponent and
viscosity ratio. -/
theorem coreyFlux_mem_Icc {nW nN M S : ℝ} (hnW : 0 < nW) (hM : 0 < M)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    coreyFlux nW nN M S ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < coreyRelPermW nW S + M * coreyRelPermN nN S :=
    coreyFlux_denom_pos hnW hM hS
  have hnum : 0 ≤ coreyRelPermW nW S := Real.rpow_nonneg hS.1 nW
  have hnonwet : 0 ≤ M * coreyRelPermN nN S :=
    mul_nonneg hM.le (Real.rpow_nonneg (sub_nonneg.mpr hS.2) nN)
  refine ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr ?_⟩
  linarith

/-- The Corey fractional flow maps $(0, 1)$ into $(0, 1)$ for positive viscosity ratio. -/
theorem coreyFlux_mem_Ioo {nW nN M S : ℝ} (hM : 0 < M)
    (hS : S ∈ Set.Ioo (0 : ℝ) 1) :
    coreyFlux nW nN M S ∈ Set.Ioo (0 : ℝ) 1 := by
  have hnum : 0 < coreyRelPermW nW S := Real.rpow_pos_of_pos hS.1 nW
  have hnonwet : 0 < M * coreyRelPermN nN S :=
    mul_pos hM (Real.rpow_pos_of_pos (sub_pos.mpr hS.2) nN)
  have hden : 0 < coreyRelPermW nW S + M * coreyRelPermN nN S := by linarith
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- Phase-relabeling symmetry of the Corey fractional flow: exchanging wetting and non-wetting
phases ($S \mapsto 1 - S$, $(n_w, n_n) \mapsto (n_n, n_w)$, $M \mapsto M^{-1}$) gives
$1 - f_{n_w, n_n, M}(1 - S) = f_{n_n, n_w, M^{-1}}(S)$ on $[0, 1]$. -/
theorem one_sub_coreyFlux_one_sub {nW nN M S : ℝ} (hnW : 0 < nW) (hnN : 0 < nN) (hM : 0 < M)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    1 - coreyFlux nW nN M (1 - S) = coreyFlux nN nW M⁻¹ S := by
  have h1S : 1 - S ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hS.2, sub_le_self 1 hS.1⟩
  have hden1 : coreyRelPermW nW (1 - S) + M * coreyRelPermN nN (1 - S) ≠ 0 :=
    (coreyFlux_denom_pos hnW hM h1S).ne'
  have hden2 : coreyRelPermW nN S + M⁻¹ * coreyRelPermN nW S ≠ 0 :=
    (coreyFlux_denom_pos hnN (inv_pos.mpr hM) hS).ne'
  have hrel : coreyRelPermN nN (1 - S) = coreyRelPermW nN S := by
    simp [coreyRelPermN, coreyRelPermW]
  have hrel' : coreyRelPermW nW (1 - S) = coreyRelPermN nW S := rfl
  have hM' : M ≠ 0 := hM.ne'
  rw [coreyFlux, coreyFlux]
  have hinv : coreyRelPermW nN S / (coreyRelPermW nN S + M⁻¹ * coreyRelPermN nW S) =
      (M * coreyRelPermW nN S) / (M * coreyRelPermW nN S + coreyRelPermN nW S) := by
    field_simp
  rw [hinv]
  have hden3 : M * coreyRelPermW nN S + coreyRelPermN nW S ≠ 0 := by
    rw [← hrel, ← hrel', add_comm]
    exact hden1
  field_simp
  rw [hrel, hrel']
  ring

/-! ### Quadratic Corey Fractional Flow ($n_w = n_n = 2$) -/

/-- Quadratic Corey fractional flow $f(S) = S^2 / (S^2 + M (1 - S)^2)$. -/
def quadCoreyFlux (M S : ℝ) : ℝ := S ^ 2 / (S ^ 2 + M * (1 - S) ^ 2)

theorem quadCoreyFlux_def (M S : ℝ) :
    quadCoreyFlux M S = S ^ 2 / (S ^ 2 + M * (1 - S) ^ 2) := rfl

theorem quadCoreyFlux_eq_coreyFlux (M S : ℝ) :
    quadCoreyFlux M S = coreyFlux 2 2 M S := by
  simp [quadCoreyFlux, coreyFlux, coreyRelPermW, coreyRelPermN]

/-- For $M > 0$, the quadratic Corey denominator $S^2 + M (1 - S)^2$ is strictly positive on
all of $\mathbb{R}$. -/
theorem quadCoreyFlux_denom_pos {M : ℝ} (hM : 0 < M) (S : ℝ) :
    0 < S ^ 2 + M * (1 - S) ^ 2 := by
  rcases eq_or_ne S 0 with rfl | hS
  · simpa using hM
  · have h1 : 0 < S ^ 2 := sq_pos_of_ne_zero hS
    have h2 : 0 ≤ M * (1 - S) ^ 2 := mul_nonneg hM.le (sq_nonneg _)
    linarith

@[simp]
theorem quadCoreyFlux_zero (M : ℝ) : quadCoreyFlux M 0 = 0 := by
  simp [quadCoreyFlux]

@[simp]
theorem quadCoreyFlux_one (M : ℝ) : quadCoreyFlux M 1 = 1 := by
  simp [quadCoreyFlux]

theorem quadCoreyFlux_mem_Icc {M S : ℝ} (hM : 0 < M) (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    quadCoreyFlux M S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [quadCoreyFlux_eq_coreyFlux]
  exact coreyFlux_mem_Icc two_pos hM hS

theorem one_sub_quadCoreyFlux_one_sub {M : ℝ} (hM : 0 < M) (S : ℝ) :
    1 - quadCoreyFlux M (1 - S) = quadCoreyFlux M⁻¹ S := by
  have hden2 : (1 - S) ^ 2 + M * S ^ 2 ≠ 0 := by
    have h := (quadCoreyFlux_denom_pos hM (1 - S)).ne'
    rwa [sub_sub_cancel] at h
  have hden3 : S ^ 2 + M⁻¹ * (1 - S) ^ 2 ≠ 0 :=
    (quadCoreyFlux_denom_pos (inv_pos.mpr hM) S).ne'
  have hM' : M ≠ 0 := hM.ne'
  simp only [quadCoreyFlux, sub_sub_cancel]
  rw [one_sub_div hden2]
  have hnum : (1 - S) ^ 2 + M * S ^ 2 - (1 - S) ^ 2 = M * S ^ 2 := by ring
  rw [hnum, div_eq_div_iff hden2 hden3]
  calc M * S ^ 2 * (S ^ 2 + M⁻¹ * (1 - S) ^ 2)
      = S ^ 2 * (M * S ^ 2 + (M * M⁻¹) * (1 - S) ^ 2) := by ring
    _ = S ^ 2 * ((1 - S) ^ 2 + M * S ^ 2) := by rw [mul_inv_cancel₀ hM']; ring

/-- Smoothness ($C^\infty$) of the quadratic Corey fractional flow on $\mathbb{R}$ for $M > 0$. -/
theorem contDiff_quadCoreyFlux {M : ℝ} (hM : 0 < M) : ContDiff ℝ ⊤ (quadCoreyFlux M) := by
  unfold quadCoreyFlux
  refine (contDiff_id.pow 2).div ?_ fun S ↦ (quadCoreyFlux_denom_pos hM S).ne'
  exact (contDiff_id.pow 2).add (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))

private lemma hasDerivAt_quadCoreyDenom (M S : ℝ) :
    HasDerivAt (fun x ↦ x ^ 2 + M * (1 - x) ^ 2) (2 * S - 2 * M * (1 - S)) S := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * S) S := by simpa using hasDerivAt_pow 2 S
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) S := by
    simpa using (hasDerivAt_id S).const_sub (1 : ℝ)
  have h3 : HasDerivAt ((fun y : ℝ ↦ y ^ 2) ∘ fun x : ℝ ↦ 1 - x) (2 * (1 - S) * (-1)) S := by
    simpa using (hasDerivAt_pow 2 (1 - S)).comp S h2
  have h4 := h1.add (h3.const_mul M)
  have heq : 2 * S + M * (2 * (1 - S) * -1) = 2 * S - 2 * M * (1 - S) := by ring
  rwa [heq] at h4

/-- First derivative of the quadratic Corey fractional flow:
$f'(S) = 2 M S (1 - S) / (S^2 + M (1 - S)^2)^2$. -/
theorem deriv_quadCoreyFlux {M : ℝ} (hM : 0 < M) (S : ℝ) :
    deriv (quadCoreyFlux M) S = 2 * M * S * (1 - S) / (S ^ 2 + M * (1 - S) ^ 2) ^ 2 := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * S) S := by simpa using hasDerivAt_pow 2 S
  have hden := hasDerivAt_quadCoreyDenom M S
  have hne : S ^ 2 + M * (1 - S) ^ 2 ≠ 0 := (quadCoreyFlux_denom_pos hM S).ne'
  have hd := hnum.div hden hne
  refine hd.deriv.trans ?_
  congr 1
  ring

/-- Second derivative of the quadratic Corey fractional flow:
$f''(S) = 2 M (M (1 - S)^2 (1 + 2 S) - S^2 (3 - 2 S)) / (S^2 + M (1 - S)^2)^3$. -/
theorem deriv_deriv_quadCoreyFlux {M : ℝ} (hM : 0 < M) (S : ℝ) :
    deriv (deriv (quadCoreyFlux M)) S =
      2 * M * (M * (1 - S) ^ 2 * (1 + 2 * S) - S ^ 2 * (3 - 2 * S)) /
        (S ^ 2 + M * (1 - S) ^ 2) ^ 3 := by
  have hfn : deriv (quadCoreyFlux M) =
      fun x ↦ 2 * M * x * (1 - x) / (x ^ 2 + M * (1 - x) ^ 2) ^ 2 := by
    ext x
    exact deriv_quadCoreyFlux hM x
  rw [hfn]
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * M * x * (1 - x)) (2 * M * (1 - 2 * S)) S := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * M * x) (2 * M) S := by
      simpa using (hasDerivAt_id S).const_mul (2 * M)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) S := by
      simpa using (hasDerivAt_id S).const_sub (1 : ℝ)
    have h3 := h1.mul h2
    have heq : 2 * M * (1 - S) + 2 * M * S * -1 = 2 * M * (1 - 2 * S) := by ring
    rwa [heq] at h3
  have hden0 := hasDerivAt_quadCoreyDenom M S
  have hden : HasDerivAt ((fun y : ℝ ↦ y ^ 2) ∘ fun x : ℝ ↦ x ^ 2 + M * (1 - x) ^ 2)
      (2 * (S ^ 2 + M * (1 - S) ^ 2) * (2 * S - 2 * M * (1 - S))) S := by
    simpa using (hasDerivAt_pow 2 (S ^ 2 + M * (1 - S) ^ 2)).comp S hden0
  have hne0 : S ^ 2 + M * (1 - S) ^ 2 ≠ 0 := (quadCoreyFlux_denom_pos hM S).ne'
  have hne : (S ^ 2 + M * (1 - S) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne0
  have hd := hnum.div hden hne
  refine hd.deriv.trans ?_
  dsimp only [Function.comp_apply]
  field_simp
  ring

private lemma differentiable_quadCoreyFlux {M : ℝ} (hM : 0 < M) :
    Differentiable ℝ (quadCoreyFlux M) :=
  (contDiff_quadCoreyFlux hM).differentiable (by decide)

private lemma continuous_deriv_quadCoreyFlux {M : ℝ} (hM : 0 < M) :
    Continuous (deriv (quadCoreyFlux M)) := by
  have hfn : deriv (quadCoreyFlux M) =
      fun x ↦ 2 * M * x * (1 - x) / (x ^ 2 + M * (1 - x) ^ 2) ^ 2 := by
    ext x
    exact deriv_quadCoreyFlux hM x
  rw [hfn]
  refine Continuous.div ?_ ?_ fun x ↦ pow_ne_zero 2 (quadCoreyFlux_denom_pos hM x).ne'
  · fun_prop
  · fun_prop

private lemma differentiable_deriv_quadCoreyFlux {M : ℝ} (hM : 0 < M) :
    Differentiable ℝ (deriv (quadCoreyFlux M)) := by
  have hfn : deriv (quadCoreyFlux M) =
      fun x ↦ 2 * M * x * (1 - x) / (x ^ 2 + M * (1 - x) ^ 2) ^ 2 := by
    ext x
    exact deriv_quadCoreyFlux hM x
  rw [hfn]
  refine Differentiable.div ?_ ?_ fun x ↦ pow_ne_zero 2 (quadCoreyFlux_denom_pos hM x).ne'
  · fun_prop
  · fun_prop

/-- Immobile endpoint degeneracy at $S = 0$: $f'(0) = 0$. -/
@[simp]
theorem deriv_quadCoreyFlux_zero {M : ℝ} (hM : 0 < M) :
    deriv (quadCoreyFlux M) 0 = 0 := by
  simp [deriv_quadCoreyFlux hM]

/-- Immobile endpoint degeneracy at $S = 1$: $f'(1) = 0$. -/
@[simp]
theorem deriv_quadCoreyFlux_one {M : ℝ} (hM : 0 < M) :
    deriv (quadCoreyFlux M) 1 = 0 := by
  simp [deriv_quadCoreyFlux hM]

/-- Strict positivity of $f'(S)$ on $(0, 1)$ for the quadratic Corey flux. -/
theorem deriv_quadCoreyFlux_pos {M : ℝ} (hM : 0 < M) {S : ℝ} (hS : S ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (quadCoreyFlux M) S := by
  rw [deriv_quadCoreyFlux hM]
  refine div_pos ?_ (pow_pos (quadCoreyFlux_denom_pos hM S) 2)
  exact mul_pos (mul_pos (mul_pos two_pos hM) hS.1) (sub_pos.mpr hS.2)

/-- Smooth Hermite cubic polynomial $p(S) = S^2 (3 - 2 S)$ governing the inflection locus of the
quadratic Corey flux. -/
def hermiteCubic (S : ℝ) : ℝ := S ^ 2 * (3 - 2 * S)

theorem hermiteCubic_strictMonoOn : StrictMonoOn hermiteCubic (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · unfold hermiteCubic
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt hermiteCubic (6 * x * (1 - x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun t : ℝ ↦ 3 - 2 * t) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (3 : ℝ)
      have h3 := h1.mul h2
      have heq : 2 * x * (3 - 2 * x) + x ^ 2 * -2 = 6 * x * (1 - x) := by ring
      rwa [heq] at h3
    rw [hd.deriv]
    exact mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2)

theorem exists_quadCoreyInflection {M : ℝ} (hM : 0 < M) :
    ∃ S ∈ Set.Ioo (0 : ℝ) 1, S ^ 2 * (3 - 2 * S) = M / (1 + M) := by
  have hcont : ContinuousOn hermiteCubic (Set.Icc 0 1) := by
    unfold hermiteCubic
    fun_prop
  have hmem : M / (1 + M) ∈ Set.Ioo (hermiteCubic 0) (hermiteCubic 1) := by
    norm_num [hermiteCubic]
    exact ⟨div_pos hM (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  obtain ⟨S, hS, hval⟩ := intermediate_value_Ioo zero_le_one hcont hmem
  exact ⟨S, hS, hval⟩

/-- Unique interior inflection saturation $S_{\mathrm{infl}} \in (0, 1)$ of the quadratic Corey
fractional flow, characterized by $f''(S_{\mathrm{infl}}) = 0$, equivalently
$S_{\mathrm{infl}}^2 (3 - 2 S_{\mathrm{infl}}) = M / (1 + M)$. -/
def quadCoreyInflection (M : ℝ) : ℝ :=
  if hM : 0 < M then Classical.choose (exists_quadCoreyInflection hM) else 1 / 2

theorem quadCoreyInflection_mem_Ioo {M : ℝ} (hM : 0 < M) :
    quadCoreyInflection M ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [quadCoreyInflection, hM, ↓reduceDIte]
  exact (Classical.choose_spec (exists_quadCoreyInflection hM)).1

theorem quadCoreyInflection_spec {M : ℝ} (hM : 0 < M) :
    (quadCoreyInflection M) ^ 2 * (3 - 2 * quadCoreyInflection M) = M / (1 + M) := by
  simp only [quadCoreyInflection, hM, ↓reduceDIte]
  exact (Classical.choose_spec (exists_quadCoreyInflection hM)).2

theorem quadCoreyInflection_unique {M S : ℝ} (hM : 0 < M) (hS : S ∈ Set.Icc (0 : ℝ) 1)
    (heq : S ^ 2 * (3 - 2 * S) = M / (1 + M)) :
    S = quadCoreyInflection M := by
  have hi := quadCoreyInflection_mem_Ioo hM
  refine hermiteCubic_strictMonoOn.injOn hS (Set.Ioo_subset_Icc_self hi) ?_
  change S ^ 2 * (3 - 2 * S) = (quadCoreyInflection M) ^ 2 * (3 - 2 * quadCoreyInflection M)
  rw [heq, quadCoreyInflection_spec hM]

@[simp]
theorem quadCoreyInflection_one : quadCoreyInflection 1 = 1 / 2 := by
  symm
  refine quadCoreyInflection_unique one_pos ⟨by norm_num, by norm_num⟩ ?_
  norm_num

private lemma quadCoreySecondDeriv_numer (M S : ℝ) :
    M * (1 - S) ^ 2 * (1 + 2 * S) - S ^ 2 * (3 - 2 * S) =
      M - (1 + M) * (S ^ 2 * (3 - 2 * S)) := by
  ring

/-- Vanishing of the second derivative at the inflection point: $f''(S_{\mathrm{infl}}) = 0$. -/
theorem deriv_deriv_quadCoreyFlux_inflection {M : ℝ} (hM : 0 < M) :
    deriv (deriv (quadCoreyFlux M)) (quadCoreyInflection M) = 0 := by
  rw [deriv_deriv_quadCoreyFlux hM, quadCoreySecondDeriv_numer, quadCoreyInflection_spec hM]
  have h1M : 1 + M ≠ 0 := by linarith
  have hnum : M - (1 + M) * (M / (1 + M)) = 0 := by
    field_simp
    ring
  rw [hnum, mul_zero, zero_div]

/-- Strict convexity ($f''(S) > 0$) of the quadratic Corey flux on $(0, S_{\mathrm{infl}})$. -/
theorem deriv_deriv_quadCoreyFlux_pos {M : ℝ} (hM : 0 < M)
    {S : ℝ} (hS : S ∈ Set.Ioo (0 : ℝ) (quadCoreyInflection M)) :
    0 < deriv (deriv (quadCoreyFlux M)) S := by
  have hi := quadCoreyInflection_mem_Ioo hM
  have hS_Icc : S ∈ Set.Icc (0 : ℝ) 1 := ⟨hS.1.le, (hS.2.trans hi.2).le⟩
  have hi_Icc : quadCoreyInflection M ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hi
  have hmono : S ^ 2 * (3 - 2 * S) <
      (quadCoreyInflection M) ^ 2 * (3 - 2 * quadCoreyInflection M) :=
    hermiteCubic_strictMonoOn hS_Icc hi_Icc hS.2
  rw [quadCoreyInflection_spec hM] at hmono
  rw [deriv_deriv_quadCoreyFlux hM, quadCoreySecondDeriv_numer]
  refine div_pos ?_ (pow_pos (quadCoreyFlux_denom_pos hM S) 3)
  have h1M : 0 < 1 + M := by linarith
  have hlt : (1 + M) * (S ^ 2 * (3 - 2 * S)) < M := by linarith [(lt_div_iff₀ h1M).mp hmono]
  exact mul_pos (mul_pos two_pos hM) (sub_pos.mpr hlt)

/-- Strict concavity ($f''(S) < 0$) of the quadratic Corey flux on $(S_{\mathrm{infl}}, 1)$. -/
theorem deriv_deriv_quadCoreyFlux_neg {M : ℝ} (hM : 0 < M)
    {S : ℝ} (hS : S ∈ Set.Ioo (quadCoreyInflection M) 1) :
    deriv (deriv (quadCoreyFlux M)) S < 0 := by
  have hi := quadCoreyInflection_mem_Ioo hM
  have hS_Icc : S ∈ Set.Icc (0 : ℝ) 1 := ⟨(hi.1.trans hS.1).le, hS.2.le⟩
  have hi_Icc : quadCoreyInflection M ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hi
  have hmono : (quadCoreyInflection M) ^ 2 * (3 - 2 * quadCoreyInflection M) <
      S ^ 2 * (3 - 2 * S) :=
    hermiteCubic_strictMonoOn hi_Icc hS_Icc hS.1
  rw [quadCoreyInflection_spec hM] at hmono
  rw [deriv_deriv_quadCoreyFlux hM, quadCoreySecondDeriv_numer]
  refine div_neg_of_neg_of_pos ?_ (pow_pos (quadCoreyFlux_denom_pos hM S) 3)
  have h1M : 0 < 1 + M := by linarith
  have hgt : M < (1 + M) * (S ^ 2 * (3 - 2 * S)) := by linarith [(div_lt_iff₀ h1M).mp hmono]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos hM) (sub_neg.mpr hgt)

/-- The quadratic Corey flux is not convex on $[0, 1]$ for any $M > 0$. -/
theorem not_convexOn_quadCoreyFlux {M : ℝ} (hM : 0 < M) :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (quadCoreyFlux M) := by
  intro hconv
  have hmono := hconv.monotoneOn_deriv fun x _ ↦ differentiable_quadCoreyFlux hM x
  have hi := quadCoreyInflection_mem_Ioo hM
  set s₁ := (quadCoreyInflection M + 1) / 2
  set s₂ := (s₁ + 1) / 2
  have hs₁_gt : quadCoreyInflection M < s₁ := by dsimp only [s₁]; linarith [hi.2]
  have hs₁_lt : s₁ < 1 := by dsimp only [s₁]; linarith [hi.2]
  have hs₂_gt : s₁ < s₂ := by dsimp only [s₂]; linarith
  have hs₂_lt : s₂ < 1 := by dsimp only [s₂]; linarith
  have hanti : StrictAntiOn (deriv (quadCoreyFlux M)) (Set.Icc s₁ s₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s₁ s₂)
      (continuous_deriv_quadCoreyFlux hM).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    exact deriv_deriv_quadCoreyFlux_neg hM ⟨hs₁_gt.trans hx.1, hx.2.trans hs₂_lt⟩
  have hlt := hanti ⟨le_rfl, hs₂_gt.le⟩ ⟨hs₂_gt.le, le_rfl⟩ hs₂_gt
  have hle := hmono ⟨(hi.1.trans hs₁_gt).le, hs₁_lt.le⟩
    ⟨(hi.1.trans (hs₁_gt.trans hs₂_gt)).le, hs₂_lt.le⟩ hs₂_gt.le
  linarith

/-- The quadratic Corey flux is not concave on $[0, 1]$ for any $M > 0$. -/
theorem not_concaveOn_quadCoreyFlux {M : ℝ} (hM : 0 < M) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (quadCoreyFlux M) := by
  intro hconc
  have hmono := hconc.neg.monotoneOn_deriv fun x _ ↦ (differentiable_quadCoreyFlux hM x).neg
  have hi := quadCoreyInflection_mem_Ioo hM
  set s₁ := quadCoreyInflection M / 3
  set s₂ := 2 * quadCoreyInflection M / 3
  have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; linarith [hi.1]
  have hs₂_gt : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith [hi.1]
  have hs₂_lt : s₂ < quadCoreyInflection M := by dsimp only [s₂]; linarith [hi.1]
  have hsmono : StrictMonoOn (deriv (quadCoreyFlux M)) (Set.Icc s₁ s₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₁ s₂)
      (continuous_deriv_quadCoreyFlux hM).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    exact deriv_deriv_quadCoreyFlux_pos hM ⟨hs₁_pos.trans hx.1, hx.2.trans hs₂_lt⟩
  have hlt := hsmono ⟨le_rfl, hs₂_gt.le⟩ ⟨hs₂_gt.le, le_rfl⟩ hs₂_gt
  have hle := hmono ⟨hs₁_pos.le, (hs₂_gt.trans (hs₂_lt.trans hi.2)).le⟩
    ⟨(hs₁_pos.trans hs₂_gt).le, (hs₂_lt.trans hi.2).le⟩ hs₂_gt.le
  simp only [deriv.neg] at hle
  linarith

/-! ### Linear Relative Permeability Fractional Flow ($n_w = n_n = 1$) -/

/-- Fractional flow for linear relative permeabilities ($n_w = n_n = 1$):
$f_{\mathrm{lin}}(S) = S / (S + M (1 - S))$. -/
def linearRelPermFlux (M S : ℝ) : ℝ := S / (S + M * (1 - S))

theorem linearRelPermFlux_def (M S : ℝ) :
    linearRelPermFlux M S = S / (S + M * (1 - S)) := rfl

theorem linearRelPermFlux_eq_coreyFlux (M S : ℝ) :
    linearRelPermFlux M S = coreyFlux 1 1 M S := by
  simp [linearRelPermFlux, coreyFlux, coreyRelPermW, coreyRelPermN]

theorem linearRelPermFlux_denom_pos {M S : ℝ} (hM : 0 < M) (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    0 < S + M * (1 - S) := by
  simpa [coreyRelPermW, coreyRelPermN] using coreyFlux_denom_pos (nN := 1) zero_lt_one hM hS

@[simp]
theorem linearRelPermFlux_zero (M : ℝ) : linearRelPermFlux M 0 = 0 := by
  simp [linearRelPermFlux]

@[simp]
theorem linearRelPermFlux_one (M : ℝ) : linearRelPermFlux M 1 = 1 := by
  simp [linearRelPermFlux]

theorem linearRelPermFlux_mem_Icc {M S : ℝ} (hM : 0 < M) (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    linearRelPermFlux M S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [linearRelPermFlux_eq_coreyFlux]
  exact coreyFlux_mem_Icc zero_lt_one hM hS

@[simp]
theorem linearRelPermFlux_one_eq_id (S : ℝ) : linearRelPermFlux 1 S = S := by
  simp [linearRelPermFlux]

/-- Derivative of the linear-relative-permeability fractional flow on $[0, 1]$:
$f_{\mathrm{lin}}'(S) = M / (S + M (1 - S))^2$. -/
theorem deriv_linearRelPermFlux {M S : ℝ} (hM : 0 < M) (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    deriv (linearRelPermFlux M) S = M / (S + M * (1 - S)) ^ 2 := by
  have hden : HasDerivAt (fun x : ℝ ↦ x + M * (1 - x)) (1 - M) S := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) S := by
      simpa using (hasDerivAt_id S).const_sub (1 : ℝ)
    have h2 := (hasDerivAt_id S).add (h1.const_mul M)
    have heq : 1 + M * -1 = 1 - M := by ring
    rwa [heq] at h2
  have hne : S + M * (1 - S) ≠ 0 := (linearRelPermFlux_denom_pos hM hS).ne'
  have hd := (hasDerivAt_id S).div hden hne
  refine hd.deriv.trans ?_
  simp only [id_eq]
  congr 1
  ring

theorem deriv_linearRelPermFlux_pos {M S : ℝ} (hM : 0 < M) (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    0 < deriv (linearRelPermFlux M) S := by
  rw [deriv_linearRelPermFlux hM hS]
  exact div_pos hM (pow_pos (linearRelPermFlux_denom_pos hM hS) 2)

@[simp]
theorem deriv_linearRelPermFlux_zero {M : ℝ} (hM : 0 < M) :
    deriv (linearRelPermFlux M) 0 = M⁻¹ := by
  rw [deriv_linearRelPermFlux hM ⟨le_rfl, zero_le_one⟩]
  have hM' : M ≠ 0 := hM.ne'
  field_simp
  ring

@[simp]
theorem deriv_linearRelPermFlux_one {M : ℝ} (hM : 0 < M) :
    deriv (linearRelPermFlux M) 1 = M := by
  rw [deriv_linearRelPermFlux hM ⟨zero_le_one, le_rfl⟩]
  simp

/-- For $0 < M < 1$, the linear-relative-permeability fractional flow is strictly concave on
$[0, 1]$. -/
theorem strictConcaveOn_linearRelPermFlux {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (linearRelPermFlux M) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) ?_ ?_
  · refine continuousOn_id.div ?_ fun S hS ↦ (linearRelPermFlux_denom_pos hM0 hS).ne'
    fun_prop
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [deriv_linearRelPermFlux hM0 (Set.Ioo_subset_Icc_self hx),
      deriv_linearRelPermFlux hM0 (Set.Ioo_subset_Icc_self hy)]
    have hdx : 0 < x + M * (1 - x) := linearRelPermFlux_denom_pos hM0 (Set.Ioo_subset_Icc_self hx)
    have hdy : 0 < y + M * (1 - y) := linearRelPermFlux_denom_pos hM0 (Set.Ioo_subset_Icc_self hy)
    have hdlt : x + M * (1 - x) < y + M * (1 - y) := by nlinarith
    exact div_lt_div_of_pos_left hM0 (pow_pos hdx 2) (pow_lt_pow_left₀ hdlt hdx.le two_ne_zero)

/-- For $1 < M$, the linear-relative-permeability fractional flow is strictly convex on $[0, 1]$. -/
theorem strictConvexOn_linearRelPermFlux {M : ℝ} (hM1 : 1 < M) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (linearRelPermFlux M) := by
  have hM0 : 0 < M := zero_lt_one.trans hM1
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) ?_ ?_
  · refine continuousOn_id.div ?_ fun S hS ↦ (linearRelPermFlux_denom_pos hM0 hS).ne'
    fun_prop
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [deriv_linearRelPermFlux hM0 (Set.Ioo_subset_Icc_self hx),
      deriv_linearRelPermFlux hM0 (Set.Ioo_subset_Icc_self hy)]
    have hdx : 0 < x + M * (1 - x) := linearRelPermFlux_denom_pos hM0 (Set.Ioo_subset_Icc_self hx)
    have hdy : 0 < y + M * (1 - y) := linearRelPermFlux_denom_pos hM0 (Set.Ioo_subset_Icc_self hy)
    have hdlt : y + M * (1 - y) < x + M * (1 - x) := by nlinarith
    exact div_lt_div_of_pos_left hM0 (pow_pos hdy 2) (pow_lt_pow_left₀ hdlt hdy.le two_ne_zero)

/-! ### Welge Upper Concave Hull and Lower Convex Hull -/

/-- Welge tangent shock saturation $S_s = \sqrt{M / (1 + M)}$ from $S = 0$ for the quadratic
Corey fractional flow. -/
def welgeConcaveShockSat (M : ℝ) : ℝ := Real.sqrt (M / (1 + M))

/-- Welge Rankine--Hugoniot shock speed $\sigma_s = f(S_s) / S_s$ from $S = 0$. -/
def welgeConcaveShockSpeed (M : ℝ) : ℝ :=
  quadCoreyFlux M (welgeConcaveShockSat M) / welgeConcaveShockSat M

/-- Upper concave hull of the quadratic Corey fractional flow on $[0, 1]$, obtained by replacing
$f$ on $[0, S_s]$ with the tangent chord from $(0, 0)$ to $(S_s, f(S_s))$. -/
def quadCoreyConcaveHull (M S : ℝ) : ℝ :=
  if S ≤ welgeConcaveShockSat M then welgeConcaveShockSpeed M * S else quadCoreyFlux M S

theorem welgeConcaveShockSat_sq {M : ℝ} (hM : 0 < M) :
    (welgeConcaveShockSat M) ^ 2 = M / (1 + M) :=
  Real.sq_sqrt (div_nonneg hM.le (by linarith))

theorem welgeConcaveShockSat_mem_Ioo {M : ℝ} (hM : 0 < M) :
    welgeConcaveShockSat M ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hM (by linarith)), ?_⟩
  rw [welgeConcaveShockSat, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
  linarith

/-- The Welge tangency saturation $S_s$ lies strictly above the inflection point
$S_{\mathrm{infl}}$. -/
theorem quadCoreyInflection_lt_welgeConcaveShockSat {M : ℝ} (hM : 0 < M) :
    quadCoreyInflection M < welgeConcaveShockSat M := by
  have hi := quadCoreyInflection_mem_Ioo hM
  have hs := welgeConcaveShockSat_mem_Ioo hM
  by_contra! hle
  have hmono := hermiteCubic_strictMonoOn.monotoneOn
    (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self hi) hle
  change (welgeConcaveShockSat M) ^ 2 * (3 - 2 * welgeConcaveShockSat M) ≤
    (quadCoreyInflection M) ^ 2 * (3 - 2 * quadCoreyInflection M) at hmono
  rw [quadCoreyInflection_spec hM, ← welgeConcaveShockSat_sq hM] at hmono
  nlinarith [sq_pos_of_pos hs.1, sub_pos.mpr hs.2]

private lemma welge_denom_identity {M : ℝ} (hM : 0 < M) :
    (welgeConcaveShockSat M) ^ 2 + M * (1 - welgeConcaveShockSat M) ^ 2 =
      2 * M * (1 - welgeConcaveShockSat M) := by
  have hsq := welgeConcaveShockSat_sq hM
  have h1M : 1 + M ≠ 0 := by linarith
  have hM_eq : (1 + M) * (welgeConcaveShockSat M) ^ 2 = M := by
    rw [hsq]
    field_simp
  linarith [show (welgeConcaveShockSat M) ^ 2 + M * (1 - welgeConcaveShockSat M) ^ 2 -
    2 * M * (1 - welgeConcaveShockSat M) =
      (1 + M) * (welgeConcaveShockSat M) ^ 2 - M by ring]

/-- Simplified expression $\sigma_s = S_s / (2 M (1 - S_s))$ for the Welge shock speed. -/
theorem welgeConcaveShockSpeed_eq {M : ℝ} (hM : 0 < M) :
    welgeConcaveShockSpeed M =
      welgeConcaveShockSat M / (2 * M * (1 - welgeConcaveShockSat M)) := by
  have hs := welgeConcaveShockSat_mem_Ioo hM
  have hs_ne : welgeConcaveShockSat M ≠ 0 := hs.1.ne'
  rw [welgeConcaveShockSpeed, quadCoreyFlux, welge_denom_identity hM]
  field_simp

theorem welgeConcaveShockSpeed_pos {M : ℝ} (hM : 0 < M) :
    0 < welgeConcaveShockSpeed M := by
  have hs := welgeConcaveShockSat_mem_Ioo hM
  rw [welgeConcaveShockSpeed_eq hM]
  exact div_pos hs.1 (mul_pos (mul_pos two_pos hM) (sub_pos.mpr hs.2))

/-- Exact Welge tangency identity $\sigma_s = f'(S_s)$. -/
theorem welgeConcaveShockSpeed_eq_deriv {M : ℝ} (hM : 0 < M) :
    welgeConcaveShockSpeed M = deriv (quadCoreyFlux M) (welgeConcaveShockSat M) := by
  rw [welgeConcaveShockSpeed_eq hM, deriv_quadCoreyFlux hM, welge_denom_identity hM]
  have hs := welgeConcaveShockSat_mem_Ioo hM
  have hden_ne : 2 * M * (1 - welgeConcaveShockSat M) ≠ 0 :=
    (mul_pos (mul_pos two_pos hM) (sub_pos.mpr hs.2)).ne'
  field_simp

@[simp]
theorem quadCoreyConcaveHull_zero {M : ℝ} (hM : 0 < M) :
    quadCoreyConcaveHull M 0 = 0 := by
  have hs := welgeConcaveShockSat_mem_Ioo hM
  simp [quadCoreyConcaveHull, hs.1.le]

@[simp]
theorem quadCoreyConcaveHull_one {M : ℝ} (hM : 0 < M) :
    quadCoreyConcaveHull M 1 = 1 := by
  have hs := welgeConcaveShockSat_mem_Ioo hM
  simp [quadCoreyConcaveHull, not_le.mpr hs.2]

private lemma welge_upper_tangent_ineq {M : ℝ} (hM : 0 < M) {S : ℝ} (hS : 0 ≤ S) :
    quadCoreyFlux M S ≤ welgeConcaveShockSpeed M * S := by
  rw [welgeConcaveShockSpeed_eq hM, quadCoreyFlux]
  set s := welgeConcaveShockSat M
  have hs := welgeConcaveShockSat_mem_Ioo hM
  have hsq := welgeConcaveShockSat_sq hM
  have h1M : 1 + M ≠ 0 := by linarith
  have hM_eq : (1 + M) * s ^ 2 = M := by
    rw [hsq]
    field_simp
  have hden1 : 0 < S ^ 2 + M * (1 - S) ^ 2 := quadCoreyFlux_denom_pos hM S
  have hden2 : 0 < 2 * M * (1 - s) := mul_pos (mul_pos two_pos hM) (sub_pos.mpr hs.2)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden1 hden2]
  have hid : s * (S ^ 2 + M * (1 - S) ^ 2) - 2 * M * (1 - s) * S =
      (1 + M) * s * (s - S) ^ 2 := by
    calc s * (S ^ 2 + M * (1 - S) ^ 2) - 2 * M * (1 - s) * S
        = (1 + M) * s * S ^ 2 + M * (s - 2 * S) := by ring
      _ = (1 + M) * s * S ^ 2 + ((1 + M) * s ^ 2) * (s - 2 * S) := by
          congr 2
          exact hM_eq.symm
      _ = (1 + M) * s * (s - S) ^ 2 := by ring
  have hnonneg : 0 ≤ (1 + M) * s * (s - S) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hs.1.le) (sq_nonneg _)
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · simp
  · have hstep : 2 * M * (1 - s) * S ≤ s * (S ^ 2 + M * (1 - S) ^ 2) := by linarith
    have hmul : S * (2 * M * (1 - s) * S) ≤ S * (s * (S ^ 2 + M * (1 - S) ^ 2)) :=
      mul_le_mul_of_nonneg_left hstep hS
    linarith [show S ^ 2 * (2 * M * (1 - s)) = S * (2 * M * (1 - s) * S) by ring,
      show s * S * (S ^ 2 + M * (1 - S) ^ 2) = S * (s * (S ^ 2 + M * (1 - S) ^ 2)) by ring]

/-- The quadratic Corey flux lies everywhere below its upper concave hull on $[0, 1]$. -/
theorem quadCoreyFlux_le_quadCoreyConcaveHull {M S : ℝ} (hM : 0 < M)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    quadCoreyFlux M S ≤ quadCoreyConcaveHull M S := by
  unfold quadCoreyConcaveHull
  split_ifs with hle
  · exact welge_upper_tangent_ineq hM hS.1
  · exact le_rfl

private lemma hasDerivAt_quadCoreyConcaveHull {M : ℝ} (hM : 0 < M) (S : ℝ) :
    HasDerivAt (quadCoreyConcaveHull M)
      (if S ≤ welgeConcaveShockSat M then welgeConcaveShockSpeed M
       else deriv (quadCoreyFlux M) S) S := by
  set s := welgeConcaveShockSat M
  rcases lt_trichotomy S s with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hd : HasDerivAt (fun x ↦ welgeConcaveShockSpeed M * x) (welgeConcaveShockSpeed M) S := by
      simpa using (hasDerivAt_id S).const_mul (welgeConcaveShockSpeed M)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt] with x hx
    unfold quadCoreyConcaveHull
    change (if x ≤ s then welgeConcaveShockSpeed M * x else quadCoreyFlux M x) =
      welgeConcaveShockSpeed M * x
    simp only [hx, ↓reduceIte]
  · simp only [le_rfl, ↓reduceIte]
    have hd_f : HasDerivAt (quadCoreyFlux M) (welgeConcaveShockSpeed M) s := by
      rw [welgeConcaveShockSpeed_eq_deriv hM]
      exact (differentiable_quadCoreyFlux hM s).hasDerivAt
    have hd_lin : HasDerivAt (fun x ↦ welgeConcaveShockSpeed M * x)
        (welgeConcaveShockSpeed M) s := by
      simpa using (hasDerivAt_id s).const_mul (welgeConcaveShockSpeed M)
    have hval : welgeConcaveShockSpeed M * s = quadCoreyFlux M s := by
      have hs := welgeConcaveShockSat_mem_Ioo hM
      rw [welgeConcaveShockSpeed]
      exact div_mul_cancel₀ _ hs.1.ne'
    rw [hasDerivAt_iff_tendsto_slope] at hd_f hd_lin ⊢
    rw [Metric.tendsto_nhds] at hd_f hd_lin ⊢
    intro ε hε
    filter_upwards [hd_f ε hε, hd_lin ε hε] with x hxf hxlin
    simp only [slope_def_field, quadCoreyConcaveHull, s, le_rfl, ↓reduceIte, hval]
    by_cases hle : x ≤ welgeConcaveShockSat M
    · simp only [hle, ↓reduceIte]
      simpa [slope_def_field, s, hval] using hxlin
    · simp only [hle, ↓reduceIte]
      simpa [slope_def_field, s] using hxf
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hd : HasDerivAt (quadCoreyFlux M) (deriv (quadCoreyFlux M) S) S :=
      (differentiable_quadCoreyFlux hM S).hasDerivAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    unfold quadCoreyConcaveHull
    change (if x ≤ s then welgeConcaveShockSpeed M * x else quadCoreyFlux M x) =
      quadCoreyFlux M x
    simp only [not_le.mpr hx, ↓reduceIte]

/-- Global $C^1$ differentiability of the upper concave hull across the Welge tangency point. -/
theorem differentiableAt_quadCoreyConcaveHull {M : ℝ} (hM : 0 < M) (S : ℝ) :
    DifferentiableAt ℝ (quadCoreyConcaveHull M) S :=
  (hasDerivAt_quadCoreyConcaveHull hM S).differentiableAt

/-- Exact piecewise derivative formula for the upper concave hull. -/
theorem deriv_quadCoreyConcaveHull {M : ℝ} (hM : 0 < M) (S : ℝ) :
    deriv (quadCoreyConcaveHull M) S =
      if S ≤ welgeConcaveShockSat M then welgeConcaveShockSpeed M
      else deriv (quadCoreyFlux M) S :=
  (hasDerivAt_quadCoreyConcaveHull hM S).deriv

theorem deriv_quadCoreyConcaveHull_nonneg {M S : ℝ} (hM : 0 < M)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ deriv (quadCoreyConcaveHull M) S := by
  rw [deriv_quadCoreyConcaveHull hM]
  split_ifs with hle
  · exact (welgeConcaveShockSpeed_pos hM).le
  · rcases eq_or_lt_of_le hS.2 with rfl | hlt
    · simp [deriv_quadCoreyFlux_one hM]
    · have hs := welgeConcaveShockSat_mem_Ioo hM
      exact (deriv_quadCoreyFlux_pos hM ⟨hs.1.trans (not_le.mp hle), hlt⟩).le

theorem deriv_quadCoreyConcaveHull_pos {M S : ℝ} (hM : 0 < M)
    (hS : S ∈ Set.Ico (0 : ℝ) 1) :
    0 < deriv (quadCoreyConcaveHull M) S := by
  rw [deriv_quadCoreyConcaveHull hM]
  split_ifs with hle
  · exact welgeConcaveShockSpeed_pos hM
  · have hs := welgeConcaveShockSat_mem_Ioo hM
    exact deriv_quadCoreyFlux_pos hM ⟨hs.1.trans (not_le.mp hle), hS.2⟩

/-- Global concavity of the upper concave hull on $[0, 1]$. -/
theorem concaveOn_quadCoreyConcaveHull {M : ℝ} (hM : 0 < M) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (quadCoreyConcaveHull M) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
    (fun S _ ↦ (differentiableAt_quadCoreyConcaveHull hM S).continuousAt.continuousWithinAt)
    (fun S _ ↦ (differentiableAt_quadCoreyConcaveHull hM S).differentiableWithinAt) ?_
  rw [interior_Icc]
  set s := welgeConcaveShockSat M
  have hs := welgeConcaveShockSat_mem_Ioo hM
  have hinfl := quadCoreyInflection_lt_welgeConcaveShockSat hM
  have hanti_right : AntitoneOn (deriv (quadCoreyFlux M)) (Set.Icc s 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s 1)
      (continuous_deriv_quadCoreyFlux hM).continuousOn
      (differentiable_deriv_quadCoreyFlux hM).differentiableOn ?_
    intro z hz
    rw [interior_Icc] at hz
    exact (deriv_deriv_quadCoreyFlux_neg hM ⟨hinfl.trans hz.1, hz.2⟩).le
  intro x hx y hy hxy
  rw [deriv_quadCoreyConcaveHull hM x, deriv_quadCoreyConcaveHull hM y]
  change (if y ≤ s then welgeConcaveShockSpeed M else deriv (quadCoreyFlux M) y) ≤
    (if x ≤ s then welgeConcaveShockSpeed M else deriv (quadCoreyFlux M) x)
  by_cases hxs : x ≤ s <;> by_cases hys : y ≤ s
  · simp only [hys, hxs, ↓reduceIte, le_rfl]
  · simp only [hys, hxs, ↓reduceIte, welgeConcaveShockSpeed_eq_deriv hM]
    exact hanti_right ⟨le_rfl, hs.2.le⟩ ⟨(not_le.mp hys).le, hy.2.le⟩ (not_le.mp hys).le
  · exact absurd (hxy.trans hys) hxs
  · simp only [hys, hxs, ↓reduceIte]
    exact hanti_right ⟨(not_le.mp hxs).le, hx.2.le⟩ ⟨(not_le.mp hys).le, hy.2.le⟩ hxy

/-- Least concave majorant property: every concave function on $[0, 1]$ dominating the quadratic
Corey flux also dominates `quadCoreyConcaveHull M`. -/
theorem quadCoreyConcaveHull_le_of_concaveOn {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hle : ∀ S ∈ Set.Icc (0 : ℝ) 1, quadCoreyFlux M S ≤ g S)
    {S : ℝ} (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    quadCoreyConcaveHull M S ≤ g S := by
  unfold quadCoreyConcaveHull
  split_ifs with hle_s
  · set s := welgeConcaveShockSat M
    have hs := welgeConcaveShockSat_mem_Ioo hM
    set t := S / s
    have ht0 : 0 ≤ t := div_nonneg hS.1 hs.1.le
    have ht1 : t ≤ 1 := (div_le_one hs.1).mpr hle_s
    have hcombo : (1 - t) • (0 : ℝ) + t • s = S := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ S hs.1.ne'
    have hconc := hg.2 ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hs)
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [hcombo, smul_eq_mul, smul_eq_mul] at hconc
    have hg0 : 0 ≤ g 0 := by simpa using hle 0 ⟨le_rfl, zero_le_one⟩
    have hgs : quadCoreyFlux M s ≤ g s := hle s (Set.Ioo_subset_Icc_self hs)
    have hlin : welgeConcaveShockSpeed M * S = t * quadCoreyFlux M s := by
      rw [welgeConcaveShockSpeed]
      dsimp [t]
      ring
    rw [hlin]
    nlinarith
  · exact hle S hS

/-- Rankine--Hugoniot jump condition and Oleinik entropy inequality for the Welge shock from
$S = 0$ to $S_s$. -/
theorem oleinik_entropy_quadCoreyConcaveHull {M : ℝ} (hM : 0 < M) :
    (quadCoreyFlux M (welgeConcaveShockSat M) - quadCoreyFlux M 0 =
      welgeConcaveShockSpeed M * (welgeConcaveShockSat M - 0)) ∧
    (∀ S ∈ Set.Icc (0 : ℝ) (welgeConcaveShockSat M),
      quadCoreyFlux M S ≤ welgeConcaveShockSpeed M * S) := by
  have hs := welgeConcaveShockSat_mem_Ioo hM
  refine ⟨?_, fun S hS ↦ welge_upper_tangent_ineq hM hS.1⟩
  rw [quadCoreyFlux_zero, sub_zero, sub_zero, welgeConcaveShockSpeed]
  exact (div_mul_cancel₀ _ hs.1.ne').symm

/-- Welge tangent shock saturation $1 - \sqrt{M^{-1} / (1 + M^{-1})}$ from $S = 1$ for the
lower convex hull. -/
def welgeConvexShockSat (M : ℝ) : ℝ := 1 - welgeConcaveShockSat M⁻¹

/-- Welge shock speed from $S = 1$ to `welgeConvexShockSat M`. -/
def welgeConvexShockSpeed (M : ℝ) : ℝ := welgeConcaveShockSpeed M⁻¹

/-- Lower convex hull of the quadratic Corey fractional flow on $[0, 1]$, obtained by phase
duality from the upper concave hull at inverse viscosity ratio $M^{-1}$. -/
def quadCoreyConvexHull (M S : ℝ) : ℝ :=
  1 - quadCoreyConcaveHull M⁻¹ (1 - S)

theorem welgeConvexShockSat_mem_Ioo {M : ℝ} (hM : 0 < M) :
    welgeConvexShockSat M ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs := welgeConcaveShockSat_mem_Ioo (inv_pos.mpr hM)
  exact ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩

theorem welgeConvexShockSpeed_pos {M : ℝ} (hM : 0 < M) :
    0 < welgeConvexShockSpeed M :=
  welgeConcaveShockSpeed_pos (inv_pos.mpr hM)

private lemma quadCoreyFlux_dual {M : ℝ} (hM : 0 < M) (x : ℝ) :
    quadCoreyFlux M x = 1 - quadCoreyFlux M⁻¹ (1 - x) := by
  have h := one_sub_quadCoreyFlux_one_sub hM (1 - x)
  rw [sub_sub_cancel] at h
  linarith

theorem welgeConvexShockSpeed_eq_deriv {M : ℝ} (hM : 0 < M) :
    welgeConvexShockSpeed M = deriv (quadCoreyFlux M) (welgeConvexShockSat M) := by
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  have hsym : quadCoreyFlux M = fun x ↦ 1 - quadCoreyFlux M⁻¹ (1 - x) :=
    funext (quadCoreyFlux_dual hM)
  have hd : HasDerivAt (fun x ↦ 1 - quadCoreyFlux M⁻¹ (1 - x))
      (deriv (quadCoreyFlux M⁻¹) (1 - welgeConvexShockSat M)) (welgeConvexShockSat M) := by
    have hf : HasDerivAt (quadCoreyFlux M⁻¹)
        (deriv (quadCoreyFlux M⁻¹) (1 - welgeConvexShockSat M)) (1 - welgeConvexShockSat M) :=
      (differentiable_quadCoreyFlux hMinv _).hasDerivAt
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (welgeConvexShockSat M) := by
      simpa using (hasDerivAt_id (welgeConvexShockSat M)).const_sub (1 : ℝ)
    have hcomp := (hf.comp (welgeConvexShockSat M) hsub).const_sub (1 : ℝ)
    have heq : -(deriv (quadCoreyFlux M⁻¹) (1 - welgeConvexShockSat M) * -1) =
        deriv (quadCoreyFlux M⁻¹) (1 - welgeConvexShockSat M) := by ring
    rwa [heq] at hcomp
  rw [welgeConvexShockSpeed, welgeConcaveShockSpeed_eq_deriv hMinv, hsym, hd.deriv]
  simp [welgeConvexShockSat]

@[simp]
theorem quadCoreyConvexHull_zero {M : ℝ} (hM : 0 < M) :
    quadCoreyConvexHull M 0 = 0 := by
  simp [quadCoreyConvexHull, quadCoreyConcaveHull_one (inv_pos.mpr hM)]

@[simp]
theorem quadCoreyConvexHull_one {M : ℝ} (hM : 0 < M) :
    quadCoreyConvexHull M 1 = 1 := by
  simp [quadCoreyConvexHull, quadCoreyConcaveHull_zero (inv_pos.mpr hM)]

/-- The lower convex hull lies everywhere below the quadratic Corey flux on $[0, 1]$. -/
theorem quadCoreyConvexHull_le_quadCoreyFlux {M S : ℝ} (hM : 0 < M)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    quadCoreyConvexHull M S ≤ quadCoreyFlux M S := by
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  have h1S : 1 - S ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hS.2, sub_le_self 1 hS.1⟩
  have hle := quadCoreyFlux_le_quadCoreyConcaveHull hMinv h1S
  rw [quadCoreyFlux_dual hM S]
  unfold quadCoreyConvexHull
  linarith

/-- Global $C^1$ differentiability of the lower convex hull across the Welge tangency point. -/
theorem differentiableAt_quadCoreyConvexHull {M : ℝ} (hM : 0 < M) (S : ℝ) :
    DifferentiableAt ℝ (quadCoreyConvexHull M) S := by
  have hd1 := (differentiableAt_quadCoreyConcaveHull (inv_pos.mpr hM) (1 - S)).hasDerivAt
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) S := by
    simpa using (hasDerivAt_id S).const_sub (1 : ℝ)
  exact ((hd1.comp S hd2).const_sub (1 : ℝ)).differentiableAt

/-- Global convexity of the lower convex hull on $[0, 1]$. -/
theorem convexOn_quadCoreyConvexHull {M : ℝ} (hM : 0 < M) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (quadCoreyConvexHull M) := by
  have hconc := concaveOn_quadCoreyConcaveHull (inv_pos.mpr hM)
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  have h1 : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
    simp only [smul_eq_mul]
    nlinarith
  have hc := hconc.2 hx' hy' ha hb hab
  rw [← h1] at hc
  simp only [quadCoreyConvexHull, smul_eq_mul] at hc ⊢
  nlinarith

/-- Greatest convex minorant property: every convex function on $[0, 1]$ bounded above by the
quadratic Corey flux is also bounded above by `quadCoreyConvexHull M`. -/
theorem le_quadCoreyConvexHull_of_convexOn {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hle : ∀ S ∈ Set.Icc (0 : ℝ) 1, g S ≤ quadCoreyFlux M S)
    {S : ℝ} (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    g S ≤ quadCoreyConvexHull M S := by
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  set g_dual : ℝ → ℝ := fun u ↦ 1 - g (1 - u)
  have hg_dual : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g_dual := by
    refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
    have h1 : 1 - (a • u + b • v) = a • (1 - u) + b • (1 - v) := by
      simp only [smul_eq_mul]
      nlinarith
    have hc := hg.2 hu' hv' ha hb hab
    rw [← h1] at hc
    simp only [g_dual, smul_eq_mul] at hc ⊢
    nlinarith
  have hle_dual : ∀ u ∈ Set.Icc (0 : ℝ) 1, quadCoreyFlux M⁻¹ u ≤ g_dual u := by
    intro u hu
    have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    have hgu := hle (1 - u) hu'
    rw [quadCoreyFlux_dual hM (1 - u), sub_sub_cancel] at hgu
    dsimp [g_dual]
    linarith
  have h1S : 1 - S ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hS.2, sub_le_self 1 hS.1⟩
  have hmaj := quadCoreyConcaveHull_le_of_concaveOn hMinv hg_dual hle_dual h1S
  dsimp [g_dual] at hmaj
  rw [sub_sub_cancel] at hmaj
  unfold quadCoreyConvexHull
  linarith

/-- Rankine--Hugoniot jump condition and Oleinik entropy inequality for the lower convex hull
shock from `welgeConvexShockSat M` to $S = 1$. -/
theorem oleinik_entropy_quadCoreyConvexHull {M : ℝ} (hM : 0 < M) :
    (quadCoreyFlux M 1 - quadCoreyFlux M (welgeConvexShockSat M) =
      welgeConvexShockSpeed M * (1 - welgeConvexShockSat M)) ∧
    (∀ S ∈ Set.Icc (welgeConvexShockSat M) 1,
      quadCoreyFlux M (welgeConvexShockSat M) +
        welgeConvexShockSpeed M * (S - welgeConvexShockSat M) ≤ quadCoreyFlux M S) := by
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  obtain ⟨hrh, hol⟩ := oleinik_entropy_quadCoreyConcaveHull hMinv
  rw [quadCoreyFlux_zero, sub_zero, sub_zero] at hrh
  set s := welgeConcaveShockSat M⁻¹
  have hfs : quadCoreyFlux M (welgeConvexShockSat M) = 1 - quadCoreyFlux M⁻¹ s := by
    rw [quadCoreyFlux_dual hM (welgeConvexShockSat M), welgeConvexShockSat, sub_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [quadCoreyFlux_one, hfs, welgeConvexShockSpeed, welgeConvexShockSat]
    have h1 : 1 - (1 - s) = s := by ring
    rw [h1, hrh]
    ring
  · intro S hS
    have h1S : 1 - S ∈ Set.Icc (0 : ℝ) s := ⟨sub_nonneg.mpr hS.2, by
      have : 1 - s ≤ S := hS.1
      linarith⟩
    have holS := hol (1 - S) h1S
    rw [quadCoreyFlux_dual hM S, hfs, welgeConvexShockSpeed, welgeConvexShockSat]
    dsimp only [s] at hrh hfs ⊢
    have hprod : welgeConcaveShockSpeed M⁻¹ * (S - (1 - welgeConcaveShockSat M⁻¹)) =
        welgeConcaveShockSpeed M⁻¹ * welgeConcaveShockSat M⁻¹ -
          welgeConcaveShockSpeed M⁻¹ * (1 - S) := by ring
    linarith

end

end Papers.arxiv_2603_10730
