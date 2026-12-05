module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, "Variational and Majorization Principles in Lattice Reduction", arXiv:2604.27801,
   https://arxiv.org/abs/2604.27801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2604_27801.PerSwapStructure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lovász-Compatible Score Families, Thermal Selectors, ROI Lower Bound, and Witnesses

This module formalizes Section 5 (Subsections 5.1–5.4) and Appendix B (C.1, C.3) of
Javier Blanco-Romero and Florina Almenares Mendoza, *Variational and Majorization Principles in
Lattice Reduction* (`arXiv:2604.27801`), together with concrete intended-domain non-vacuity
witnesses for all headline theorems:

* **Definition 6** (`\label{def:lovasz_compatible}`, Eq. (12)): Lovász-compatible scores and
  the differentiable necessary condition `∂_{k-1} f(p) ≥ ∂_k f(p)` when `p_{k-1} > p_k`.
* **Proposition 5**: two families of Lovász-compatible scores
  ((i) symmetric strictly Schur-convex; (ii) position-weighted separable `∑ w_i ψ(p_i)` with
  `w_1 > ... > w_d > 0` and convex strictly increasing `ψ`), plus necessity of strict weight
  ordering for affine `ψ` and exact `↔ StrictConvexOn` characterization for equal weights.
* **Corollary 6**: separable strictly convex scores, the thermal
  family `φ_α`, uniqueness of the magnitude- and position-independent `r`-gradient at `α = 1`
  (SS-GG), Pot-DeepLLL (`ψ(p) = 2 p`, `w_i = d - i + 1`), and the mixed family `f_{α,β}`.
* **Section 5.1 asymptotics**: small-`α` Taylor expansion `Δφ_α = 2 α² ΔV + O(α³)` (matching
  Deep-Var ranking for small `α > 0`) and large-`α` limit `φ_α(r)^{1/α} → max_i r_i`.
* **Section 5.3 Thermal-Adaptive selector**: log-space CV schedule `α_0`, log-gradient range
  identity, exact `q`-ary anchor `CV_0 = 1 ⟹ α_0 = 1`, and Lovász-compatibility for `α_min > 0`.
* **Proposition 7** (`\label{prop:roi}`, Eq. (15)): ROI efficiency `η(k, j) = ΔV(k, j) / (k - j)`
  and equivalent-work lower bound `W ≥ ΔV_tot / max η`, plus constant-depth reduction to Deep-Var.
* **Appendix B (C.1)**: `schurTopK K` is symmetric and Schur-convex yet not Lovász-compatible
  for `d ≥ 3`.
* **Intended-domain non-vacuity witnesses**: concrete 2D and 3D linearly independent Euclidean
  lattice bases witnessing Theorem 1, Corollary 2, Proposition 3, Proposition 4, Definition 2,
  Remark 4, and Proposition 7.

## Main definitions

* `Papers.arxiv_2604_27801.IsLovaszCompatible`: Definition 6.
* `Papers.arxiv_2604_27801.thermalPotential`, `thermalLogScore`, `potDeepLLLScore`,
  `mixedLogScore`: standard separable score families (Eq. (9), Corollary 6, Appendix C.3).
* `Papers.arxiv_2604_27801.logNormSqMean`, `logNormSqStd`, `logNormSqCV`,
  `thermalAdaptiveAlpha`: Thermal-Adaptive calibration (Section 5.3).
* `Papers.arxiv_2604_27801.roiEfficiency`, `equivalentWork`: G-DLLL efficiency and total
  equivalent swap depth (Proposition 7).

## Main results

* `IsStrictSchurConvex.isLovaszCompatible`, `isLovaszCompatible_weighted_separable`,
  `isLovaszCompatible_equal_weights_iff_strictConvexOn`: Proposition 5.
* `isLovaszCompatible_separable_strictConvex`, `thermalLogScore_isLovaszCompatible`,
  `thermalGradient_indep_iff_eq_one`, `potDeepLLLScore_isLovaszCompatible`,
  `mixedLogScore_isLovaszCompatible`: Corollary 6.
* `thermalDrop_sub_two_mul_sq_isBigO`, `tendsto_thermalPotential_rpow_inv`: Section 5.1 limits.
* `thermalAdaptiveAlpha_qary_anchor`: Section 5.3 `q`-ary anchor.
* `roi_lower_bound`: Proposition 7.
* `schurTopK_not_isLovaszCompatible`: Appendix B (C.1) counterexample.
-/

public section

open Finset Filter Topology Asymptotics InnerProductSpace Cslib.Algorithms.LatticeReduction

namespace Papers.arxiv_2604_27801

/-! ### Definition 6 (Lovász-compatible score) and Proposition 5 (Two compatible families) -/

section LovaszCompatible

variable {d : ℕ}

/-- **Definition 6 (`\label{def:lovasz_compatible}`, Eq. (12))**: a score `f : (Fin d → ℝ) → ℝ`
is *Lovász-compatible* if for every profile `p`, every adjacent pair `(i, j)` (`j = i + 1`) with
`p_i > p_j`, and every `ε ∈ (0, p_i - p_j)`, `f (T_{i,j,ε} p) < f p`. -/
def IsLovaszCompatible (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (p : Fin d → ℝ) (i j : Fin d), (j : ℕ) = i + 1 → p j < p i →
    ∀ ε : ℝ, 0 < ε → ε < p i - p j → f (tTransform p i j ε) < f p

/-- Characterization of `IsLovaszCompatible`. -/
theorem isLovaszCompatible_iff {f : (Fin d → ℝ) → ℝ} :
    IsLovaszCompatible f ↔
      ∀ (p : Fin d → ℝ) (i j : Fin d), (j : ℕ) = i + 1 → p j < p i →
        ∀ ε : ℝ, 0 < ε → ε < p i - p j → f (tTransform p i j ε) < f p :=
  Iff.rfl

/-- Every Lovász-compatible score strictly decreases at every non-degenerate Lovász swap. -/
theorem IsLovaszCompatible.swap_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : (Fin d → ℝ) → ℝ} (hf : IsLovaszCompatible f) {δ : ℝ} (hδ : δ ≤ 1)
    {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hviol : ¬ ExchangeCondAt δ b i j) (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    f (gsoLogNorm (b ∘ Equiv.swap i j)) < f (gsoLogNorm b) := by
  obtain ⟨hlt, ε, hε0, hεlt, heq⟩ := per_swap_tTransform hδ hb hij hviol hμ
  rw [heq]
  exact hf (gsoLogNorm b) i j hij hlt ε hε0 hεlt

/-- **Section 5.2 (Differentiable necessary condition)**: if `f` is Lovász-compatible and
differentiable at `p` with `p_i > p_j` (`j = i + 1`), then `∂_i f(p) ≥ ∂_j f(p)`. -/
theorem IsLovaszCompatible.fderiv_single_le {f : (Fin d → ℝ) → ℝ} (hf : IsLovaszCompatible f)
    {p : Fin d → ℝ} (hdiff : DifferentiableAt ℝ f p) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hlt : p j < p i) :
    fderiv ℝ f p (Pi.single j 1) ≤ fderiv ℝ f p (Pi.single i 1) := by
  let v : Fin d → ℝ := Pi.single (M := fun _ ↦ ℝ) j 1 - Pi.single (M := fun _ ↦ ℝ) i 1
  have hpath : ∀ ε : ℝ, tTransform p i j ε = p + ε • v := fun ε ↦ tTransform_eq_add_smul p i j ε
  have hγ : HasDerivAt (fun ε : ℝ ↦ p + ε • v) v 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ ε • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using h1.const_add p
  have hdiff' : HasFDerivAt f (fderiv ℝ f p) ((fun ε : ℝ ↦ p + ε • v) 0) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := hdiff'.comp_hasDerivAt (0 : ℝ) hγ
  have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx ↦ ne_of_gt hx
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), slope (f ∘ fun t : ℝ ↦ p + t • v) 0 ε ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with ε hε
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, zero_smul, add_zero, sub_zero,
      ← hpath]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hf p i j hij hlt ε hε.1 hε.2).le) hε.1.le
  have hle : fderiv ℝ f p v ≤ 0 := le_of_tendsto hslope hev
  have hv_map : fderiv ℝ f p v = fderiv ℝ f p (Pi.single j 1) - fderiv ℝ f p (Pi.single i 1) :=
    map_sub (fderiv ℝ f p) _ _
  linarith

/-- **Proposition 5(i)**: every strictly Schur-convex score is
Lovász-compatible. -/
theorem IsStrictSchurConvex.isLovaszCompatible {f : (Fin d → ℝ) → ℝ}
    (hf : IsStrictSchurConvex f) : IsLovaszCompatible f := by
  intro p i j _ hlt ε hε0 hεlt
  have hstep : IsTTransformStep p (tTransform p i j ε) :=
    isTTransformStep_iff.2 ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩
  exact hf.lt_of_majorized_ne hstep.tTransformMajorizedBy hstep.ne

/-- **Proposition 5(i) (Classical MOA form)**: every symmetric classically strictly Schur-convex
score is Lovász-compatible. -/
theorem IsMOAStrictSchurConvex.isLovaszCompatible {f : (Fin d → ℝ) → ℝ}
    (hf : IsMOAStrictSchurConvex f) : IsLovaszCompatible f :=
  hf.isStrictSchurConvex.isLovaszCompatible

/-- **Proposition 5(ii)**: a position-weighted separable score
`f(p) = ∑ w_i ψ(p_i)` with strictly decreasing positive weights `w_1 > ... > w_d > 0` and
convex strictly increasing `ψ` is Lovász-compatible. -/
theorem isLovaszCompatible_weighted_separable {w : Fin d → ℝ} (hw_anti : StrictAnti w)
    (hw_pos : ∀ i, 0 < w i) {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_mono : StrictMono ψ) :
    IsLovaszCompatible (fun p : Fin d → ℝ ↦ ∑ i, w i * ψ (p i)) := by
  intro p i j hij hlt ε hε0 hεlt
  have hij_lt : i < j := Fin.lt_def.2 (by omega)
  have hne : i ≠ j := hij_lt.ne
  have hdiff : ∑ m, w m * ψ (p m) - ∑ m, w m * ψ (tTransform p i j ε m) =
      w j * (ψ (p i) + ψ (p j) - ψ (p i - ε) - ψ (p j + ε)) +
        (w i - w j) * (ψ (p i) - ψ (p i - ε)) := by
    rw [← sum_sub_distrib]
    have hzero : ∀ m ∈ univ, m ∉ ({i, j} : Finset (Fin d)) →
        w m * ψ (p m) - w m * ψ (tTransform p i j ε m) = 0 := by
      intro m _ hm
      simp only [mem_insert, mem_singleton, not_or] at hm
      rw [tTransform_apply_of_ne p hm.1 hm.2, sub_self]
    rw [← sum_subset (subset_univ ({i, j} : Finset (Fin d))) hzero, sum_pair hne,
      tTransform_apply_left p hne, tTransform_apply_right p hne]
    ring
  have hconv_pair : 0 ≤ ψ (p i) + ψ (p j) - ψ (p i - ε) - ψ (p j + ε) := by
    have h := convexOn_pair_tTransform_le hψ_conv (Set.mem_univ _) (Set.mem_univ _) hlt
      hε0.le hεlt.le
    linarith
  have hterm1 : 0 ≤ w j * (ψ (p i) + ψ (p j) - ψ (p i - ε) - ψ (p j + ε)) :=
    mul_nonneg (hw_pos j).le hconv_pair
  have hterm2 : 0 < (w i - w j) * (ψ (p i) - ψ (p i - ε)) :=
    mul_pos (sub_pos.2 (hw_anti hij_lt)) (sub_pos.2 (hψ_mono (by linarith)))
  linarith

/-- **Proposition 5 (Necessity of strict weight ordering for affine `ψ`)**: if `ψ(x) = c x + b`
is affine and two adjacent weights coincide (`w_i = w_j`, `j = i + 1`), then `∑ w_m ψ(p_m)` is
not Lovász-compatible. -/
theorem not_isLovaszCompatible_affine_of_eq_weights {w : Fin d → ℝ} {i j : Fin d}
    (hij : (j : ℕ) = i + 1) (hw : w i = w j) (c b : ℝ) :
    ¬ IsLovaszCompatible (fun p : Fin d → ℝ ↦ ∑ m, w m * (c * p m + b)) := by
  intro hcompat
  have hne : i ≠ j := (Fin.lt_def.2 (by omega)).ne
  let p : Fin d → ℝ := Pi.single (M := fun _ ↦ ℝ) i 1
  have hpi : p i = 1 := by simp [p]
  have hpj : p j = 0 := by simp [p, hne.symm]
  have hlt : p j < p i := by rw [hpi, hpj]; norm_num
  have hstrict := hcompat p i j hij hlt (1 / 2) (by norm_num) (by rw [hpi, hpj]; norm_num)
  have heq : ∑ m, w m * (c * tTransform p i j (1 / 2) m + b) = ∑ m, w m * (c * p m + b) := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have hzero : ∀ m ∈ univ, m ∉ ({i, j} : Finset (Fin d)) →
        w m * (c * tTransform p i j (1 / 2) m + b) - w m * (c * p m + b) = 0 := by
      intro m _ hm
      simp only [mem_insert, mem_singleton, not_or] at hm
      rw [tTransform_apply_of_ne p hm.1 hm.2, sub_self]
    rw [← sum_subset (subset_univ ({i, j} : Finset (Fin d))) hzero, sum_pair hne,
      tTransform_apply_left p hne, tTransform_apply_right p hne, hw]
    ring
  linarith

/-- Helper lemma: a convex function on `ℝ` that is strictly midpoint-convex is strictly convex. -/
private theorem strictConvexOn_of_convexOn_midpoint_lt {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmid : ∀ x y : ℝ, x < y → ψ ((x + y) / 2) < (ψ x + ψ y) / 2) :
    StrictConvexOn ℝ Set.univ ψ := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  -- Reduce to the ordered case `u < v`.
  have hord : ∀ {u v s t : ℝ}, u < v → 0 < s → 0 < t → s + t = 1 →
      ψ (s * u + t * v) < s * ψ u + t * ψ v := by
    intro u v s t huv hs ht hst
    set z := s * u + t * v
    have hzu : u < z := by
      have hsub : z - u = t * (v - u) := by dsimp only [z]; linear_combination u * hst
      nlinarith [mul_pos ht (sub_pos.2 huv)]
    have hzv : z < v := by
      have hsub : v - z = s * (v - u) := by dsimp only [z]; linear_combination -v * hst
      nlinarith [mul_pos hs (sub_pos.2 huv)]
    set δ := min (z - u) (v - z)
    have hδ0 : 0 < δ := lt_min (sub_pos.2 hzu) (sub_pos.2 hzv)
    set u' := z - δ
    set v' := z + δ
    have hu'lt : u' < v' := by linarith
    have hz_mid : z = (u' + v') / 2 := by dsimp only [u', v']; ring
    have hα0 : 0 ≤ (u' - u) / (v - u) := div_nonneg (by linarith [min_le_left (z - u) (v - z)])
      (sub_pos.2 huv).le
    have hα1 : (u' - u) / (v - u) ≤ 1 := div_le_one_of_le₀
      (by linarith [min_le_left (z - u) (v - z)]) (sub_pos.2 huv).le
    have hβ0 : 0 ≤ (v' - u) / (v - u) := div_nonneg (by linarith [min_le_right (z - u) (v - z)])
      (sub_pos.2 huv).le
    have hβ1 : (v' - u) / (v - u) ≤ 1 := div_le_one_of_le₀
      (by linarith [min_le_right (z - u) (v - z)]) (sub_pos.2 huv).le
    set α := (u' - u) / (v - u)
    set β := (v' - u) / (v - u)
    have hu'_eq : (1 - α) • u + α • v = u' := by
      simp only [smul_eq_mul, α]; field_simp [sub_ne_zero.2 huv.ne']; ring
    have hv'_eq : (1 - β) • u + β • v = v' := by
      simp only [smul_eq_mul, β]; field_simp [sub_ne_zero.2 huv.ne']; ring
    have hc1 := hconv.2 (Set.mem_univ u) (Set.mem_univ v) (sub_nonneg.2 hα1) hα0 (by ring)
    have hc2 := hconv.2 (Set.mem_univ u) (Set.mem_univ v) (sub_nonneg.2 hβ1) hβ0 (by ring)
    rw [hu'_eq] at hc1
    rw [hv'_eq] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    have hαβ : (α + β) / 2 = t := by
      have h1 : (α + β) / 2 = (z - u) / (v - u) := by
        dsimp only [α, β, u', v']; ring
      have h2 : z - u = t * (v - u) := by
        dsimp only [z]; linear_combination u * hst
      rw [h1, h2, mul_div_cancel_right₀ t (sub_ne_zero.2 huv.ne')]
    have hm := hmid u' v' hu'lt
    rw [← hz_mid] at hm
    have hlin : ((1 - α) * ψ u + α * ψ v + ((1 - β) * ψ u + β * ψ v)) / 2 =
        s * ψ u + t * ψ v := by
      linear_combination -ψ u * (hst + hαβ) + ψ v * hαβ
    linarith
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hord hlt ha hb hab
  · simpa [add_comm] using hord hgt hb ha (by linarith)

/-- **Proposition 5 (Equal-weight characterization)**: for `2 ≤ d`, equal positive weights
`w_0 > 0`, and convex `ψ`, the equal-weight separable score `∑ w_0 ψ(p_i)` is Lovász-compatible
if and only if `ψ` is strictly convex on `ℝ`. -/
theorem isLovaszCompatible_equal_weights_iff_strictConvexOn (hd : 2 ≤ d) {w₀ : ℝ} (hw₀ : 0 < w₀)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    IsLovaszCompatible (fun p : Fin d → ℝ ↦ ∑ i, w₀ * ψ (p i)) ↔ StrictConvexOn ℝ Set.univ ψ := by
  constructor
  · intro hcompat
    refine strictConvexOn_of_convexOn_midpoint_lt hψ fun x y hxy ↦ ?_
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    have hij : (j : ℕ) = i + 1 := rfl
    have hne : i ≠ j := by simp [i, j, Fin.ext_iff]
    let p : Fin d → ℝ := fun m ↦ if m = i then y else if m = j then x else 0
    have hpi : p i = y := by simp [p]
    have hpj : p j = x := by simp [p, hne.symm]
    have hstrict := hcompat p i j hij (by rw [hpi, hpj]; exact hxy) ((y - x) / 2)
      (by linarith) (by rw [hpi, hpj]; linarith)
    have hdiff := sum_tTransform_sub_sum (fun t ↦ w₀ * ψ t) p hne ((y - x) / 2)
    rw [hpi, hpj] at hdiff
    have hmid1 : y - (y - x) / 2 = (x + y) / 2 := by ring
    have hmid2 : x + (y - x) / 2 = (x + y) / 2 := by ring
    rw [hmid1, hmid2] at hdiff
    have hneg : w₀ * (2 * ψ ((x + y) / 2) - (ψ y + ψ x)) < 0 := by linarith
    have hlt_zero : 2 * ψ ((x + y) / 2) - (ψ y + ψ x) < 0 :=
      (mul_neg_iff.1 hneg).resolve_right (fun h ↦ by linarith [h.1]) |>.2
    linarith
  · intro hstrict
    have hsc : StrictConvexOn ℝ Set.univ (fun t ↦ w₀ * ψ t) := by
      refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have h := hstrict.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
      simp only [smul_eq_mul] at h
      nlinarith
    exact (isStrictSchurConvex_sum_of_strictConvexOn hsc).isLovaszCompatible

end LovaszCompatible

/-! ### Corollary 6 (Standard separable instances) and Section 5.1 Thermal asymptotics -/

section StandardScores

variable {d : ℕ}

/-- **Corollary 6 (`\label{cor:standard_scores}`, symmetric separable)**: if `ψ` is strictly convex
on `ℝ`, then `f(p) = ∑ ψ(p_i)` is Lovász-compatible. -/
theorem isLovaszCompatible_separable_strictConvex {ψ : ℝ → ℝ}
    (hψ : StrictConvexOn ℝ Set.univ ψ) :
    IsLovaszCompatible (fun p : Fin d → ℝ ↦ ∑ i, ψ (p i)) :=
  (isStrictSchurConvex_sum_of_strictConvexOn hψ).isLovaszCompatible

/-- Thermal potential in squared GSO norm coordinates: `φ_α(r) = ∑ r_i ^ α` (Eq. (9)). -/
@[expose] noncomputable def thermalPotential (α : ℝ) (r : Fin d → ℝ) : ℝ :=
  ∑ i, r i ^ α

/-- Thermal potential in log-norm coordinates: `φ_α(p) = ∑ exp (2 α p_i)` (Eq. (9)). -/
@[expose] noncomputable def thermalLogScore (α : ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i, Real.exp (2 * α * p i)

/-- Equivalence `φ_α(r) = ∑ exp (2 α p_i)` when `r_i = exp (2 p_i)` (Eq. (9)). -/
theorem thermalPotential_eq_thermalLogScore (α : ℝ) (p : Fin d → ℝ) :
    thermalPotential α (fun i ↦ Real.exp (2 * p i)) = thermalLogScore α p := by
  unfold thermalPotential thermalLogScore
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_mul]
  ring_nf

/-- Equivalence on a linearly independent basis `b`: `φ_α(r) = thermalLogScore α (gsoLogNorm b)`. -/
theorem thermalPotential_gsoNormSq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    thermalPotential α (gsoNormSq b) = thermalLogScore α (gsoLogNorm b) := by
  rw [← thermalPotential_eq_thermalLogScore]
  unfold thermalPotential
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [exp_two_mul_gsoLogNorm hb i]

/-- For `α > 0`, `x ↦ exp (2 α x)` is strictly convex on `ℝ`. -/
theorem strictConvexOn_exp_two_mul {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (2 * α * x)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : 2 * α * x ≠ 2 * α * y := fun h ↦ hxy (mul_left_cancel₀ (by positivity) h)
  have h := strictConvexOn_exp.2 (Set.mem_univ (2 * α * x)) (Set.mem_univ (2 * α * y)) hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have harg : 2 * α * (a * x + b * y) = a * (2 * α * x) + b * (2 * α * y) := by ring
  rwa [harg]

/-- **Corollary 6 (`\label{cor:standard_scores}`, thermal family)**: for every `α > 0`,
`thermalLogScore α` is strictly Schur-convex and Lovász-compatible. -/
theorem thermalLogScore_isStrictSchurConvex {α : ℝ} (hα : 0 < α) :
    IsStrictSchurConvex (thermalLogScore (d := d) α) :=
  isStrictSchurConvex_sum_of_strictConvexOn (strictConvexOn_exp_two_mul hα)

/-- **Corollary 6 (`\label{cor:standard_scores}`, thermal family)**: for every `α > 0`,
`thermalLogScore α` is Lovász-compatible. -/
theorem thermalLogScore_isLovaszCompatible {α : ℝ} (hα : 0 < α) :
    IsLovaszCompatible (thermalLogScore (d := d) α) :=
  (thermalLogScore_isStrictSchurConvex hα).isLovaszCompatible

/-- Section 5.1: at a degenerate adjacent swap (`μ_{j,i} = 0`), `thermalLogScore α` is unchanged. -/
theorem thermalLogScore_swap_eq_of_coeff_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (α : ℝ) {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) (hμ : gramSchmidtCoeff ℝ b j i = 0) :
    thermalLogScore α (gsoLogNorm (b ∘ Equiv.swap i j)) = thermalLogScore α (gsoLogNorm b) := by
  rw [gsoLogNorm_swap_of_coeff_eq_zero hb hij hμ]
  exact (isSymmetric_sum (fun x ↦ Real.exp (2 * α * x))).comp_perm (Equiv.swap i j) (gsoLogNorm b)

/-- At `α = 1`, `thermalPotential 1 r = ∑ r_i` recovers SS-GG (Section 5.1 & Corollary 6). -/
@[simp]
theorem thermalPotential_one (r : Fin d → ℝ) :
    thermalPotential 1 r = ∑ i, r i := by
  simp [thermalPotential]

/-- **Corollary 6 (`r`-gradient of `φ_α`)**: for `r > 0`, the derivative of `r ↦ r ^ α` is
`α * r ^ (α - 1)`. -/
theorem hasDerivAt_thermal_coord (α : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ x ^ α) (α * r ^ (α - 1)) r :=
  Real.hasDerivAt_rpow_const (Or.inl hr.ne')

/-- **Corollary 6 (SS-GG gradient characterization)**: for `α > 0`, the `r`-gradient
`r ↦ α r^{α - 1}` is independent of magnitude on `(0, ∞)` if and only if `α = 1`. -/
theorem thermalGradient_indep_iff_eq_one {α : ℝ} (hα : 0 < α) :
    (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → α * r₁ ^ (α - 1) = α * r₂ ^ (α - 1)) ↔ α = 1 := by
  constructor
  · intro h
    have h12 := h 1 2 zero_lt_one zero_lt_two
    have hrpow : (2 : ℝ) ^ (α - 1) = 1 := by
      have hcancel := mul_left_cancel₀ hα.ne' h12
      simpa using hcancel.symm
    have hlog := congrArg Real.log hrpow
    rw [Real.log_rpow zero_lt_two, Real.log_one] at hlog
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hsub : α - 1 = 0 := (mul_eq_zero.1 hlog).resolve_right hlog2
    linarith
  · rintro rfl r₁ r₂ _ _
    simp

/-- Pot-DeepLLL log-score `f(p) = ∑_{i=1}^d (d - i + 1) * (2 p_i) = 2 Φ(p)` (Corollary 6). -/
@[expose] def potDeepLLLScore (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((d - i.val : ℕ) : ℝ) * (2 * p i)

/-- Relation `potDeepLLLScore p = 2 * lllPotential p` (Corollary 6). -/
theorem potDeepLLLScore_eq_two_mul_lllPotential (p : Fin d → ℝ) :
    potDeepLLLScore p = 2 * lllPotential p := by
  unfold potDeepLLLScore
  rw [lllPotential_eq_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ by ring

/-- Relation `log (Pot B) = potDeepLLLScore (gsoLogNorm b)` (Corollary 6). -/
theorem log_basisPot_eq_potDeepLLLScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    Real.log (basisPot b) = potDeepLLLScore (gsoLogNorm b) := by
  rw [log_basisPot_eq_two_mul_lllPotential hb, potDeepLLLScore_eq_two_mul_lllPotential]

/-- **Corollary 6 (`\label{cor:standard_scores}`, Pot-DeepLLL)**: `potDeepLLLScore` is
Lovász-compatible (as the affine instance `ψ(p) = 2 p`, `w_i = d - i + 1` of Proposition 5(ii)). -/
theorem potDeepLLLScore_isLovaszCompatible :
    IsLovaszCompatible (potDeepLLLScore (d := d)) := by
  have hw_anti : StrictAnti (fun i : Fin d ↦ ((d - i.val : ℕ) : ℝ)) := by
    intro a b hab
    exact Nat.cast_lt.2 (Nat.sub_lt_sub_left a.isLt hab)
  have hw_pos : ∀ i : Fin d, 0 < ((d - i.val : ℕ) : ℝ) := fun i ↦
    Nat.cast_pos.2 (Nat.sub_pos_of_lt i.isLt)
  have hψ_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ 2 * x) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have hψ_mono : StrictMono (fun x : ℝ ↦ 2 * x) := fun _ _ h ↦ by linarith
  exact isLovaszCompatible_weighted_separable hw_anti hw_pos hψ_conv hψ_mono

/-- Mixed thermal-weighted score `f_{α,β}(p) = ∑ (d - i + 1)^β exp (2 α p_i)`
(Corollary 6 & Appendix C.3). -/
@[expose] noncomputable def mixedLogScore (α β : ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((d - i.val : ℕ) : ℝ) ^ β * Real.exp (2 * α * p i)

/-- **Corollary 6 (`\label{cor:standard_scores}`, mixed family `f_{α,β}`)**: for every `α > 0`
and `β ≥ 0`, `mixedLogScore α β` is Lovász-compatible (for `β > 0` via Proposition 5(ii) and for
`β = 0` via the thermal family). -/
theorem mixedLogScore_isLovaszCompatible {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    IsLovaszCompatible (mixedLogScore (d := d) α β) := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · have heq : mixedLogScore (d := d) α 0 = thermalLogScore α := by
      ext p; simp [mixedLogScore, thermalLogScore]
    rw [heq]
    exact thermalLogScore_isLovaszCompatible hα
  · have hw_anti : StrictAnti (fun i : Fin d ↦ ((d - i.val : ℕ) : ℝ) ^ β) := by
      intro a b hab
      have hlt : ((d - b.val : ℕ) : ℝ) < ((d - a.val : ℕ) : ℝ) :=
        Nat.cast_lt.2 (Nat.sub_lt_sub_left a.isLt hab)
      exact Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt hβpos
    have hw_pos : ∀ i : Fin d, 0 < ((d - i.val : ℕ) : ℝ) ^ β := fun i ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt i.isLt)) β
    have hψ_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (2 * α * x)) :=
      (strictConvexOn_exp_two_mul hα).convexOn
    have hψ_mono : StrictMono (fun x : ℝ ↦ Real.exp (2 * α * x)) := fun _ _ h ↦
      Real.exp_lt_exp.2 (by nlinarith)
    exact isLovaszCompatible_weighted_separable hw_anti hw_pos hψ_conv hψ_mono

/-- Elementary cubic remainder bound for `exp`: for `|x| ≤ 1`,
`|exp x - (1 + x + x² / 2)| ≤ |x|³`. -/
private theorem abs_exp_sub_quad_le_cube {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  rcases le_or_gt 0 x with hx0 | hxneg
  · have hx1 : x ≤ 1 := (le_abs_self x).trans hx
    have hlo : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg hx0 3
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at h
      linarith
    have hhi : Real.exp x ≤ 1 + x + x ^ 2 / 2 + (2 / 9 : ℝ) * x ^ 3 := by
      have h := Real.exp_bound' hx0 hx1 (n := 3) (by decide)
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
        pow_zero, pow_one, div_one, zero_add] at h
      linarith
    rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith)]
    nlinarith [pow_nonneg hx0 3]
  · set y := -x
    have hy0 : 0 < y := neg_pos.2 hxneg
    have hy1 : y ≤ 1 := by
      have h := abs_le.1 hx
      linarith
    have hlo : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg hy0.le 3
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at h
      linarith
    have hhi : Real.exp y ≤ 1 + y + y ^ 2 / 2 + (2 / 9 : ℝ) * y ^ 3 := by
      have h := Real.exp_bound' hy0.le hy1 (n := 3) (by decide)
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
        pow_zero, pow_one, div_one, zero_add] at h
      linarith
    have hexp_ge1 : 1 ≤ Real.exp y := Real.one_le_exp hy0.le
    have hq_pos : 0 < 1 - y + y ^ 2 / 2 := by nlinarith
    have hprod_lo : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y := by
      have h1 : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) = 1 + y ^ 4 / 4 := by ring
      have h2 := mul_le_mul_of_nonneg_left hlo hq_pos.le
      nlinarith [sq_nonneg (y ^ 2)]
    have hprod_hi : (1 - y + y ^ 2 / 2) * Real.exp y ≤ 1 + y ^ 3 := by
      have h2 := mul_le_mul_of_nonneg_left hhi hq_pos.le
      have hpoly : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + (2 / 9) * y ^ 3) - (1 + y ^ 3) =
          -(y ^ 3 / 36) * (28 - y - 4 * y ^ 2) := by ring
      have hpos_fac : 0 ≤ 28 - y - 4 * y ^ 2 := by nlinarith
      have hle0 : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + (2 / 9) * y ^ 3) ≤ 1 + y ^ 3 := by
        nlinarith [pow_nonneg hy0.le 3]
      linarith
    have hexp_eq : Real.exp x = (Real.exp y)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp only [y]; ring
    have hquad_eq : 1 + x + x ^ 2 / 2 = 1 - y + y ^ 2 / 2 := by dsimp only [y]; ring
    have hdiff_eq : Real.exp x - (1 + x + x ^ 2 / 2) =
        (1 - (1 - y + y ^ 2 / 2) * Real.exp y) / Real.exp y := by
      rw [hexp_eq, hquad_eq]
      field_simp [(Real.exp_pos y).ne']
    have hle_zero : Real.exp x - (1 + x + x ^ 2 / 2) ≤ 0 := by
      rw [hdiff_eq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos y).le
    have hge_neg : -y ^ 3 ≤ Real.exp x - (1 + x + x ^ 2 / 2) := by
      rw [hdiff_eq, le_div_iff₀ (Real.exp_pos y)]
      nlinarith [pow_nonneg hy0.le 3]
    rw [abs_of_neg hxneg, abs_of_nonpos hle_zero]
    linarith

/-- **Section 5.1 (Small-`α` Taylor expansion)**: for any two profiles `p, p'` with equal sum
`∑ p_i = ∑ p'_i`, `Δφ_α = 2 α² Δ(∑ p_i²) + O(α³)` as `α → 0`. -/
theorem thermalDrop_sub_two_mul_sq_isBigO {p p' : Fin d → ℝ} (hsum : ∑ i, p i = ∑ i, p' i) :
    (fun α : ℝ ↦
        (thermalLogScore α p - thermalLogScore α p') -
          2 * α ^ 2 * (profileSumSq p - profileSumSq p')) =O[𝓝 0] (fun α : ℝ ↦ α ^ 3) := by
  let M : ℝ := 1 + ∑ i : Fin d, (|p i| + |p' i|)
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, (|p i| + |p' i|) :=
      sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hp_le : ∀ i : Fin d, |p i| ≤ M := fun i ↦ by
    have h1 : |p i| ≤ |p i| + |p' i| := le_add_of_nonneg_right (abs_nonneg _)
    have h2 : |p i| + |p' i| ≤ ∑ m : Fin d, (|p m| + |p' m|) :=
      single_le_sum (f := fun m : Fin d ↦ |p m| + |p' m|)
        (fun m _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ i)
    linarith
  have hp'_le : ∀ i : Fin d, |p' i| ≤ M := fun i ↦ by
    have h1 : |p' i| ≤ |p i| + |p' i| := le_add_of_nonneg_left (abs_nonneg _)
    have h2 : |p i| + |p' i| ≤ ∑ m : Fin d, (|p m| + |p' m|) :=
      single_le_sum (f := fun m : Fin d ↦ |p m| + |p' m|)
        (fun m _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ i)
    linarith
  let C : ℝ := 16 * (d : ℝ) * M ^ 3
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : Set.Ioo (-(1 / (2 * M))) (1 / (2 * M)) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.2 (by positivity)) (by positivity)
  filter_upwards [hmem] with α hα
  have hα_abs : |α| ≤ 1 / (2 * M) := by
    rw [abs_le]; exact ⟨hα.1.le, hα.2.le⟩
  have hbound : ∀ q : Fin d → ℝ, (∀ i, |q i| ≤ M) →
      |∑ i, (Real.exp (2 * α * q i) - (1 + 2 * α * q i + 2 * α ^ 2 * q i ^ 2))| ≤
        8 * (d : ℝ) * M ^ 3 * |α| ^ 3 := by
    intro q hq
    calc |∑ i, (Real.exp (2 * α * q i) - (1 + 2 * α * q i + 2 * α ^ 2 * q i ^ 2))|
        ≤ ∑ i, |Real.exp (2 * α * q i) - (1 + 2 * α * q i + 2 * α ^ 2 * q i ^ 2)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (2 * M * |α|) ^ 3 := by
          refine sum_le_sum fun i _ ↦ ?_
          have harg : |2 * α * q i| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc 2 * |α| * |q i| ≤ 2 * (1 / (2 * M)) * M := by gcongr; exact hq i
              _ = 1 := by field_simp [hM_pos.ne']
          have hcub := abs_exp_sub_quad_le_cube harg
          have hquad : 1 + 2 * α * q i + (2 * α * q i) ^ 2 / 2 =
              1 + 2 * α * q i + 2 * α ^ 2 * q i ^ 2 := by ring
          rw [hquad] at hcub
          refine hcub.trans ?_
          have hle : |2 * α * q i| ≤ 2 * M * |α| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hqi := hq i
            nlinarith [abs_nonneg α]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 3
      _ = 8 * (d : ℝ) * M ^ 3 * |α| ^ 3 := by
          rw [sum_const, card_fin, nsmul_eq_mul]; ring
  have hrewrite : (thermalLogScore α p - thermalLogScore α p') -
        2 * α ^ 2 * (profileSumSq p - profileSumSq p') =
      ∑ i, (Real.exp (2 * α * p i) - (1 + 2 * α * p i + 2 * α ^ 2 * p i ^ 2)) -
        ∑ i, (Real.exp (2 * α * p' i) - (1 + 2 * α * p' i + 2 * α ^ 2 * p' i ^ 2)) := by
    unfold thermalLogScore
    rw [profileSumSq_eq_sum, profileSumSq_eq_sum]
    simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hrewrite]
  have htri := abs_sub
    (∑ i, (Real.exp (2 * α * p i) - (1 + 2 * α * p i + 2 * α ^ 2 * p i ^ 2)))
    (∑ i, (Real.exp (2 * α * p' i) - (1 + 2 * α * p' i + 2 * α ^ 2 * p' i ^ 2)))
  have h1 := hbound p hp_le
  have h2 := hbound p' hp'_le
  dsimp only [C]
  linarith

/-- **Section 5.1 (Small-`α` ranking equivalence with Deep-Var)**: if candidate 1 achieves strictly
larger variance drop than candidate 2 (both conserving `∑ p_i`), then for all sufficiently small
`α > 0`, `Δφ_α(1) > Δφ_α(2)`. -/
theorem thermalDrop_ranking_eventually_eq_variance {p₁ p₁' p₂ p₂' : Fin d → ℝ}
    (hsum₁ : ∑ i, p₁ i = ∑ i, p₁' i) (hsum₂ : ∑ i, p₂ i = ∑ i, p₂' i)
    (hvar : profileSumSq p₂ - profileSumSq p₂' < profileSumSq p₁ - profileSumSq p₁') :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      thermalLogScore α p₂ - thermalLogScore α p₂' <
        thermalLogScore α p₁ - thermalLogScore α p₁' := by
  have hO₁ := thermalDrop_sub_two_mul_sq_isBigO hsum₁
  have hO₂ := thermalDrop_sub_two_mul_sq_isBigO hsum₂
  have hO := hO₁.sub hO₂
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  set gap := (profileSumSq p₁ - profileSumSq p₁') - (profileSumSq p₂ - profileSumSq p₂')
  have hgap : 0 < gap := sub_pos.2 hvar
  let δ : ℝ := gap / (|C| + 1)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  filter_upwards [nhdsWithin_le_nhds hC, Ioo_mem_nhdsGT hδ] with α hαC hαIoo
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hαIoo.1] at hαC
  have hC_le : C * α ^ 3 ≤ |C| * α ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hαIoo.1.le 3)
  have hrem_lt : |C| * α ^ 3 < 2 * α ^ 2 * gap := by
    have hα_lt : α * (|C| + 1) < gap := (lt_div_iff₀ (by positivity)).1 hαIoo.2
    have h1 : |C| * α < 2 * gap := by nlinarith [hαIoo.1, abs_nonneg C]
    have h2 : |C| * α * α ^ 2 < 2 * gap * α ^ 2 :=
      mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hαIoo.1)
    linarith
  have hlow := (abs_le.1 hαC).1
  linarith

/-- **Section 5.1 (Large-`α` max-norm limit)**: for `d > 0` and positive `r : Fin d → ℝ`,
`(∑ r_i ^ α) ^ (1 / α) → max_i r_i` as `α → ∞`. -/
theorem tendsto_thermalPotential_rpow_inv [NeZero d] {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    Tendsto (fun α : ℝ ↦ thermalPotential α r ^ α⁻¹) atTop (𝓝 (univ.sup' univ_nonempty r)) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' univ_nonempty r
  set M := univ.sup' univ_nonempty r
  have hM_eq : M = r i₀ := hi₀
  have hM_pos : 0 < M := hM_eq ▸ hr i₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hupper_tendsto : Tendsto (fun α : ℝ ↦ (d : ℝ) ^ α⁻¹ * M) atTop (𝓝 M) := by
    have hinv : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hpow : Tendsto (fun α : ℝ ↦ (d : ℝ) ^ α⁻¹) atTop (𝓝 ((d : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hd_pos.ne').tendsto.comp hinv
    simpa [Real.rpow_zero] using hpow.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with α hα
    have hα_pos : 0 < α := hα
    have hsingle : M ^ α ≤ thermalPotential α r := by
      unfold thermalPotential
      rw [hM_eq]
      exact single_le_sum (fun i _ ↦ (Real.rpow_pos_of_pos (hr i) α).le) (mem_univ i₀)
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hM_pos α).le hsingle
      (inv_nonneg.2 hα_pos.le)
    rwa [← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with α hα
    have hα_pos : 0 < α := hα
    have hsum_le : thermalPotential α r ≤ (d : ℝ) * M ^ α := by
      unfold thermalPotential
      calc ∑ i : Fin d, r i ^ α
          ≤ ∑ _i : Fin d, M ^ α :=
            sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hr i).le (le_sup' r (mem_univ i)) hα_pos.le
        _ = (d : ℝ) * M ^ α := by rw [sum_const, card_fin, nsmul_eq_mul]
    have hsum_nonneg : 0 ≤ thermalPotential α r :=
      sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hr i) α).le
    have hpow := Real.rpow_le_rpow hsum_nonneg hsum_le (inv_nonneg.2 hα_pos.le)
    rw [Real.mul_rpow hd_pos.le (Real.rpow_pos_of_pos hM_pos α).le,
      ← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
    exact hpow

end StandardScores

/-! ### Section 5.3 Thermal-Adaptive selector -/

section ThermalAdaptive

variable {d : ℕ}

/-- Log-space mean `μ_0 = (1 / d) ∑ log r_i` (Section 5.3). -/
@[expose] noncomputable def logNormSqMean (r : Fin d → ℝ) : ℝ :=
  (∑ i, Real.log (r i)) / (d : ℝ)

/-- Log-space standard deviation `σ_0 = √((1 / d) ∑ (log r_i - μ_0)²)` (Section 5.3). -/
@[expose] noncomputable def logNormSqStd (r : Fin d → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (Real.log (r i) - logNormSqMean r) ^ 2) / (d : ℝ))

/-- Log-space coefficient of variation `CV_0 = σ_0 / |μ_0|` (Section 5.3). -/
@[expose] noncomputable def logNormSqCV (r : Fin d → ℝ) : ℝ :=
  logNormSqStd r / |logNormSqMean r|

/-- Thermal-Adaptive schedule `α_0 = max (α_min, (2 / (1 + CV_0)) ^ γ)` (Eq. (12)). -/
@[expose] noncomputable def thermalAdaptiveAlpha (α_min γ : ℝ) (r : Fin d → ℝ) : ℝ :=
  max α_min ((2 / (1 + logNormSqCV r)) ^ γ)

/-- Section 5.3: the log of the ratio between the largest and smallest per-entry `r`-gradient
of `φ_α` (for `α ≥ 1` and `r_i > 0`) equals `(α - 1) (max log r_i - min log r_i)`. -/
theorem log_thermalGradient_ratio [NeZero d] {α : ℝ} (hα : 1 ≤ α) {r : Fin d → ℝ}
    (hr : ∀ i, 0 < r i) :
    Real.log ((α * (univ.sup' univ_nonempty r) ^ (α - 1)) /
        (α * (univ.inf' univ_nonempty r) ^ (α - 1))) =
      (α - 1) * (Real.log (univ.sup' univ_nonempty r) - Real.log (univ.inf' univ_nonempty r)) := by
  obtain ⟨i₁, -, hi₁⟩ := exists_mem_eq_sup' univ_nonempty r
  obtain ⟨i₂, -, hi₂⟩ := exists_mem_eq_inf' univ_nonempty r
  have hmax_pos : 0 < univ.sup' univ_nonempty r := hi₁ ▸ hr i₁
  have hmin_pos : 0 < univ.inf' univ_nonempty r := hi₂ ▸ hr i₂
  have hα_pos : 0 < α := by linarith
  rw [mul_div_mul_left _ _ hα_pos.ne',
    Real.log_div (Real.rpow_pos_of_pos hmax_pos _).ne' (Real.rpow_pos_of_pos hmin_pos _).ne',
    Real.log_rpow hmax_pos, Real.log_rpow hmin_pos]
  ring

/-- **Section 5.3 (`q`-ary anchor)**: for an idealized half-rank `q`-ary profile of dimension
`2 m` (`m ≥ 1`, `q > 1`) with `m` entries equal to `q²` and `m` entries equal to `1`,
`μ_0 = log q`, `σ_0 = log q`, `CV_0 = 1`, and `α_0 = 1` for every `α_min ≤ 1` and `γ ∈ ℝ`. -/
theorem thermalAdaptiveAlpha_qary_anchor {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 1 < q) :
    let r : Fin (2 * m) → ℝ := fun i ↦ if i.val < m then q ^ 2 else 1
    logNormSqMean r = Real.log q ∧
      logNormSqStd r = Real.log q ∧
      logNormSqCV r = 1 ∧
      ∀ {α_min γ : ℝ}, α_min ≤ 1 → thermalAdaptiveAlpha α_min γ r = 1 := by
  intro r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq
  have hcard_lt : (univ.filter (fun i : Fin (2 * m) ↦ i.val < m)).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hcard_ge : (univ.filter (fun i : Fin (2 * m) ↦ ¬ i.val < m)).card = m := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
      (fun i : Fin (2 * m) ↦ i.val < m)
    rw [card_univ, Fintype.card_fin, hcard_lt] at htot
    omega
  have hmean : logNormSqMean r = Real.log q := by
    unfold logNormSqMean
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin (2 * m) ↦ i.val < m)]
    have h1 : ∑ i ∈ univ.filter (fun i : Fin (2 * m) ↦ i.val < m), Real.log (r i) =
        (m : ℝ) * (2 * Real.log q) := by
      have hc : ∀ i ∈ univ.filter (fun i : Fin (2 * m) ↦ i.val < m),
          Real.log (r i) = 2 * Real.log q := by
        intro i hi
        simp only [r, (mem_filter.1 hi).2, ↓reduceIte, Real.log_pow, Nat.cast_ofNat]
      rw [sum_congr rfl hc, sum_const, hcard_lt, nsmul_eq_mul]
    have h2 : ∑ i ∈ univ.filter (fun i : Fin (2 * m) ↦ ¬ i.val < m), Real.log (r i) = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      simp [r, (mem_filter.1 hi).2]
    rw [h1, h2, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_pos.ne']
  have hstd : logNormSqStd r = Real.log q := by
    unfold logNormSqStd
    rw [hmean]
    have hsq : ∀ i : Fin (2 * m), (Real.log (r i) - Real.log q) ^ 2 = (Real.log q) ^ 2 := by
      intro i
      by_cases hi : i.val < m
      · simp only [r, hi, ↓reduceIte, Real.log_pow, Nat.cast_ofNat]; ring
      · simp only [r, hi, ↓reduceIte, Real.log_one]; ring
    simp_rw [hsq, sum_const, card_fin, nsmul_eq_mul]
    have hd_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [mul_div_cancel_left₀ _ hd_ne, Real.sqrt_sq hlogq_pos.le]
  have hcv : logNormSqCV r = 1 := by
    unfold logNormSqCV
    rw [hstd, hmean, abs_of_pos hlogq_pos, div_self hlogq_pos.ne']
  refine ⟨hmean, hstd, hcv, fun {α_min γ} hα ↦ ?_⟩
  unfold thermalAdaptiveAlpha
  rw [hcv]
  have htwo : (2 : ℝ) / (1 + 1) = 1 := by norm_num
  rw [htwo, Real.one_rpow]
  exact max_eq_right hα

/-- For every floor `α_min > 0`, the Thermal-Adaptive exponent `α_0` is strictly positive, so the
resulting thermal score is strictly Schur-convex and Lovász-compatible (Section 5.3). -/
theorem thermalAdaptive_isLovaszCompatible {α_min : ℝ} (hα : 0 < α_min) (γ : ℝ)
    (r : Fin d → ℝ) :
    0 < thermalAdaptiveAlpha α_min γ r ∧
      IsLovaszCompatible (thermalLogScore (d := d) (thermalAdaptiveAlpha α_min γ r)) := by
  have hpos : 0 < thermalAdaptiveAlpha α_min γ r := lt_of_lt_of_le hα (le_max_left _ _)
  exact ⟨hpos, thermalLogScore_isLovaszCompatible hpos⟩

end ThermalAdaptive

/-! ### Proposition 7 (ROI lower bound on equivalent work, Section 5.4) -/

section ROIBound

variable {d : ℕ}

/-- ROI efficiency `η(k, j) = ΔV(k, j) / (k - j)` of a deep insertion from `k` to `j < k`
(Proposition 7). -/
@[expose] noncomputable def roiEfficiency (p p' : Fin d → ℝ) (k j : Fin d) : ℝ :=
  (profileSumSq p - profileSumSq p') / ((k.val - j.val : ℕ) : ℝ)

/-- Total equivalent adjacent-swap work `W = ∑_s (k_s - j_s)` over `T` insertions
(Proposition 7). -/
@[expose] def equivalentWork {T : ℕ} (ks js : Fin T → Fin d) : ℕ :=
  ∑ s : Fin T, ((ks s).val - (js s).val)

/-- Telescoping identity for `profileSumSq` along any trajectory of `T` insertions. -/
private theorem profileSumSq_telescoping {T : ℕ} (p : Fin (T + 1) → Fin d → ℝ) :
    profileSumSq (p 0) - profileSumSq (p (Fin.last T)) =
      ∑ s : Fin T, (profileSumSq (p s.castSucc) - profileSumSq (p s.succ)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [← ih (fun t ↦ p t.castSucc)]
    have h0 : (0 : Fin (T + 1)).castSucc = (0 : Fin (T + 2)) := Fin.ext rfl
    have hlast_succ : (Fin.last T).succ = Fin.last (T + 1) := Fin.ext rfl
    rw [h0, hlast_succ]
    ring

/-- **Proposition 7 (Upper-bound form)**: along any trajectory of `T` deep insertions with
`j_s < k_s` and ROI efficiency bounded above by `η_max`,
`ΔV_tot ≤ W * η_max`, and if `0 < η_max`, `ΔV_tot / η_max ≤ W`. -/
theorem roi_lower_bound_of_le {T : ℕ} (p : Fin (T + 1) → Fin d → ℝ) {ks js : Fin T → Fin d}
    (hjk : ∀ s : Fin T, js s < ks s) {η_max : ℝ}
    (hη : ∀ s : Fin T, roiEfficiency (p s.castSucc) (p s.succ) (ks s) (js s) ≤ η_max) :
    profileSumSq (p 0) - profileSumSq (p (Fin.last T)) ≤ (equivalentWork ks js : ℝ) * η_max ∧
      (0 < η_max →
        (profileSumSq (p 0) - profileSumSq (p (Fin.last T))) / η_max ≤
          (equivalentWork ks js : ℝ)) := by
  have hmul : profileSumSq (p 0) - profileSumSq (p (Fin.last T)) ≤
      (equivalentWork ks js : ℝ) * η_max := by
    rw [profileSumSq_telescoping p]
    calc ∑ s : Fin T, (profileSumSq (p s.castSucc) - profileSumSq (p s.succ))
        = ∑ s : Fin T,
            (((ks s).val - (js s).val : ℕ) : ℝ) *
              roiEfficiency (p s.castSucc) (p s.succ) (ks s) (js s) := by
          refine sum_congr rfl fun s _ ↦ ?_
          have hpos : (0 : ℝ) < (((ks s).val - (js s).val : ℕ) : ℝ) :=
            Nat.cast_pos.2 (Nat.sub_pos_of_lt (hjk s))
          unfold roiEfficiency
          rw [mul_div_cancel₀ _ hpos.ne']
      _ ≤ ∑ s : Fin T, (((ks s).val - (js s).val : ℕ) : ℝ) * η_max :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hη s) (Nat.cast_nonneg _)
      _ = (equivalentWork ks js : ℝ) * η_max := by
          rw [← sum_mul, equivalentWork, Nat.cast_sum]
  exact ⟨hmul, fun hpos ↦ (div_le_iff₀ hpos).2 hmul⟩

/-- **Proposition 7 (`\label{prop:roi}`, Eq. (15))**: over `T > 0` deep insertions with `j_s < k_s`
and positive variance drop `ΔV_s > 0`, the maximum ROI efficiency is strictly positive and
`W ≥ ΔV_tot / max_s η(k_s, j_s)`. -/
theorem roi_lower_bound {T : ℕ} [NeZero T] (p : Fin (T + 1) → Fin d → ℝ) {ks js : Fin T → Fin d}
    (hjk : ∀ s : Fin T, js s < ks s)
    (hpos : ∀ s : Fin T, 0 < profileSumSq (p s.castSucc) - profileSumSq (p s.succ)) :
    let η : Fin T → ℝ := fun s ↦ roiEfficiency (p s.castSucc) (p s.succ) (ks s) (js s)
    0 < univ.sup' univ_nonempty η ∧
      (profileSumSq (p 0) - profileSumSq (p (Fin.last T))) / univ.sup' univ_nonempty η ≤
        (equivalentWork ks js : ℝ) := by
  intro η
  have hη_pos : 0 < η 0 := by
    unfold η roiEfficiency
    exact div_pos (hpos 0) (Nat.cast_pos.2 (Nat.sub_pos_of_lt (hjk 0)))
  have hmax_pos : 0 < univ.sup' univ_nonempty η :=
    lt_of_lt_of_le hη_pos (le_sup' η (mem_univ 0))
  refine ⟨hmax_pos, (roi_lower_bound_of_le p hjk fun s ↦ le_sup' η (mem_univ s)).2 hmax_pos⟩

/-- Section 5.4: when two candidates share the same positive depth `k₁ - j₁ = k₂ - j₂ > 0`,
`roiEfficiency` ranks them identically to variance descent `ΔV`. -/
theorem roi_ranking_eq_variance_of_const_depth (p p₁ p₂ : Fin d → ℝ) {k₁ j₁ k₂ j₂ : Fin d}
    (h1 : j₁ < k₁) (heq : k₁.val - j₁.val = k₂.val - j₂.val) :
    roiEfficiency p p₁ k₁ j₁ < roiEfficiency p p₂ k₂ j₂ ↔
      profileSumSq p - profileSumSq p₁ < profileSumSq p - profileSumSq p₂ := by
  have hpos : (0 : ℝ) < ((k₁.val - j₁.val : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.sub_pos_of_lt h1)
  unfold roiEfficiency
  rw [← heq]
  exact div_lt_div_iff_of_pos_right hpos

end ROIBound

/-! ### Appendix B (C.1): Non-Lovász-compatibility of `Schur-K` -/

section SchurKCounterexample

variable {d : ℕ}

/-- **Appendix B (C.1)**: for `3 ≤ d` and any `K : ℕ`, `schurTopK K` is symmetric and weakly
Schur-convex, yet not Lovász-compatible, showing that *strictness* in Proposition 5(i) is
essential. -/
theorem schurTopK_not_isLovaszCompatible (K : ℕ) (hd : 3 ≤ d) :
    IsSymmetric (schurTopK (d := d) K) ∧
      IsSchurConvex (schurTopK (d := d) K) ∧
      ¬ IsLovaszCompatible (schurTopK (d := d) K) := by
  refine ⟨schurTopK_isSymmetric K, schurTopK_isSchurConvex K, fun hcompat ↦ ?_⟩
  obtain ⟨p, i, j, ε, hij, hlt, hε0, hεlt, heq⟩ := exists_adj_tTransform_schurTopK_eq (d := d) K hd
  have hstrict := hcompat p i j hij hlt ε hε0 hεlt
  linarith

end SchurKCounterexample

/-! ### Intended-domain joint-hypothesis non-vacuity witnesses -/

section Witnesses

/-- Concrete 2D intended-domain witness inhabiting all hypotheses of Theorem 1, Corollary 2, and
Proposition 4 simultaneously: a linearly independent size-reduced Euclidean basis with `μ_{1,0} ≠ 0`
violating the Lovász condition at `δ = 3 / 4` (and `δ = 99 / 100`), producing a genuine 1-step
non-degenerate swap trajectory with strictly positive variance dissipation. -/
theorem witness_theorem1_cor2_prop4 :
    ∃ (b : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ b ∧
      IsSizeReduced b ∧
      ¬ ExchangeCondAt (3 / 4) b 0 1 ∧
      gramSchmidtCoeff ℝ b 1 0 ≠ 0 ∧
      TTransformMajorizedBy (gsoLogNorm (b ∘ Equiv.swap 0 1)) (gsoLogNorm b) ∧
      profileSumSq (gsoLogNorm (b ∘ Equiv.swap 0 1)) < profileSumSq (gsoLogNorm b) ∧
      profileVariance (gsoLogNorm (b ∘ Equiv.swap 0 1)) < profileVariance (gsoLogNorm b) := by
  obtain ⟨b, hli, hsize, -, hviol, hμ, -⟩ := anchored_gsa_score_increases_on_valid_swap
  exact ⟨b, hli, hsize, hviol, hμ,
    per_swap_majorization (by norm_num) hli (by decide) hviol hμ,
    sum_sq_decrease_of_lovasz_swap (by norm_num) hli (by decide) hviol hμ,
    variance_decrease_of_lovasz_swap (by norm_num) hli (by decide) hviol hμ⟩

/-- Concrete 3D intended-domain witness for Proposition 3 (`d = 3`, `δ = 3 / 4`, `L = 0`): exhibits
both the GSA minimizer and a distinct feasible profile with strictly larger sum of squares. -/
theorem witness_prop3_gsa_strict_gap :
    ∃ (p : Fin 3 → ℝ),
      ∑ i, p i = 0 ∧
      (∀ i j : Fin 3, (j : ℕ) = i + 1 → worstCaseLogGap (3 / 4) ≤ p i - p j) ∧
      profileSumSq (gsaProfile 3 0 (worstCaseLogGap (3 / 4))) < profileSumSq p := by
  let c := worstCaseLogGap (3 / 4)
  have hc : 0 < c := worstCaseLogGap_pos (by norm_num) (by norm_num)
  let p : Fin 3 → ℝ := ![2 * c, 0, -(2 * c)]
  have hsum : ∑ i, p i = 0 := by simp [Fin.sum_univ_three, p]
  have hgap : ∀ i j : Fin 3, (j : ℕ) = i + 1 → c ≤ p i - p j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hmin := (gsaProfile_unique_minimizer (d := 3) (by norm_num) (by norm_num)
    (by decide) 0).2.2.2 p hsum hgap
  have hne : p ≠ gsaProfile 3 0 c := by
    intro heq
    have h0 := congr_fun heq 0
    rw [gsaProfile_eq] at h0
    simp only [p, Matrix.cons_val_zero, zero_div, Fin.val_zero, Nat.cast_zero,
      Nat.cast_ofNat] at h0
    linarith
  exact ⟨p, hsum, hgap, lt_of_le_of_ne hmin.1 (Ne.symm (mt hmin.2.1 hne))⟩

/-- Concrete 3D intended-domain witness for Definition 2 (deep insertion with depth `k - j = 2`),
Remark 4 (Eq. (13)), and Proposition 7 (ROI lower bound with `W = 2` and `ΔV > 0`):
basis `b 0 = (4, 0, 0)`, `b 1 = (0, 2, 0)`, `b 2 = (1, 1 / 2, 1)` in `ℝ³` satisfies
`P_0 = 9 / 4 < (3 / 4) * 16 = 12`, strictly decreases `∑ p_i²`, and achieves `W = 2`. -/
theorem witness_deepInsert_remark4_prop7 :
    ∃ (b : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      LinearIndependent ℝ b ∧
      IsGenLovaszAdmissible (3 / 4) b 2 0 ∧
      0 < profileSumSq (gsoLogNorm b) -
        profileSumSq (gsoLogNorm (deepInsertBasis b (Fin.zero_le 2))) ∧
      (profileSumSq (gsoLogNorm b) -
        profileSumSq (gsoLogNorm (deepInsertBasis b (Fin.zero_le 2)))) /
          roiEfficiency (gsoLogNorm b)
            (gsoLogNorm (deepInsertBasis b (Fin.zero_le 2))) 2 0 ≤ 2 := by
  let b : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![4, 0, 0], WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![1, 1 / 2, 1]]
  have hgs0 : gramSchmidt ℝ b 0 = WithLp.toLp 2 ![4, 0, 0] := by
    rw [← bot_eq_zero, gramSchmidt_bot]; rfl
  have hgs1 : gramSchmidt ℝ b 1 = WithLp.toLp 2 ![0, 2, 0] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · have : WithLp.toLp 2 (![0, 2, 0] : Fin 3 → ℝ) - b 1 = 0 := by
        ext k; fin_cases k <;> simp [b]
      rw [this]; exact zero_mem _
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ inner ℝ (WithLp.toLp 2 (![0, 2, 0] : Fin 3 → ℝ)) u = 0)
        ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, hi, rfl⟩
      have hi0 : i = 0 := by
        fin_cases i <;> [rfl; exact absurd hi (by decide); exact absurd hi (by decide)]
      subst hi0
      simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hgs2 : gramSchmidt ℝ b 2 = WithLp.toLp 2 ![0, 0, 1] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · have hsub : WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) - b 2 =
          (-1 / 4 : ℝ) • b 0 + (-1 / 4 : ℝ) • b 1 := by
        ext k; fin_cases k <;> simp [b]; norm_num
      rw [hsub]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, rfl⟩))
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ inner ℝ (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)) u = 0)
        ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, hi, rfl⟩
      fin_cases i
      · simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      · simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      · exact absurd hi (by decide)
  have hr0 : gsoNormSq b 0 = 16 := by
    rw [gsoNormSq_eq_norm_sq, hgs0, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
  have hr1 : gsoNormSq b 1 = 4 := by
    rw [gsoNormSq_eq_norm_sq, hgs1, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
  have hr2 : gsoNormSq b 2 = 1 := by
    rw [gsoNormSq_eq_norm_sq, hgs2, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hli : LinearIndependent ℝ b := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
      det_gram_eq_prod_norm_gramSchmidt_sq, Fin.prod_univ_three]
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← gsoNormSq_eq_norm_sq]
    rw [hr0, hr1, hr2]; norm_num
  have hμ20 : gramSchmidtCoeff ℝ b 2 0 = 1 / 4 := by
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hnorm : ‖gramSchmidt ℝ b 0‖ ^ 2 = 16 := (gsoNormSq_eq_norm_sq b 0).symm.trans hr0
    rw [hnorm, hgs0]
    simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  have hμ21 : gramSchmidtCoeff ℝ b 2 1 = 1 / 4 := by
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hnorm : ‖gramSchmidt ℝ b 1‖ ^ 2 = 4 := (gsoNormSq_eq_norm_sq b 1).symm.trans hr1
    rw [hnorm, hgs1]
    simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hP2 : projTailNormSq b 2 2 = 1 := by rw [projTailNormSq_self, hr2]
  have hP1 : projTailNormSq b 2 1 = 5 / 4 := by
    rw [projTailNormSq_succ b (ℓ' := 2) rfl (by decide), hP2, hμ21, hr1]; norm_num
  have hP0 : projTailNormSq b 2 0 = 9 / 4 := by
    rw [projTailNormSq_succ b (ℓ' := 1) rfl (by decide), hP1, hμ20, hr0]; norm_num
  have hadm : IsGenLovaszAdmissible (3 / 4) b 2 0 := by
    rw [isGenLovaszAdmissible_iff]
    exact ⟨by decide, by rw [hP0, hr0]; norm_num⟩
  let b' := deepInsertBasis b (Fin.zero_le 2)
  have hr'0 : gsoNormSq b' 0 = 9 / 4 := by
    rw [gsoNormSq_deepInsertBasis_at b (by decide), hP0]
  have hr'1 : gsoNormSq b' 1 = 80 / 9 := by
    rw [gsoNormSq_deepInsertBasis_mid hli (j := 0) (ℓ := 0) (ℓ' := 1) le_rfl rfl (by decide),
      hr0, hP1, hP0]
    norm_num
  have hr'2 : gsoNormSq b' 2 = 16 / 5 := by
    rw [gsoNormSq_deepInsertBasis_mid hli (j := 0) (ℓ := 1) (ℓ' := 2) (by decide) rfl (by decide),
      hr1, hP2, hP1]
    norm_num
  -- Compare `∑ p_i² = (1 / 4) ∑ (log r_i)²` before and after insertion:
  -- pre-insertion equals `5 (log 2)²`; post-insertion is bounded above by `(127 / 32) (log 2)²`
  -- using `9/4 < 2^{3/2}`, `80/9 < 2^{13/4}`, and `16/5 < 2^{7/4}`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpre : profileSumSq (gsoLogNorm b) = 5 * (Real.log 2) ^ 2 := by
    rw [profileSumSq_eq_sum, Fin.sum_univ_three, gsoLogNorm_eq_half_log_gsoNormSq,
      gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq, hr0, hr1, hr2]
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h16, h4, Real.log_one]; ring
  have hlog_r'0 : 0 ≤ Real.log (9 / 4 : ℝ) ∧ Real.log (9 / 4 : ℝ) < (3 / 2) * Real.log 2 := by
    refine ⟨Real.log_nonneg (by norm_num), ?_⟩
    have h2 : Real.log ((9 / 4 : ℝ) ^ (2 : ℕ)) < Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h2
    norm_num at h2
    linarith
  have hlog_r'1 : 0 ≤ Real.log (80 / 9 : ℝ) ∧ Real.log (80 / 9 : ℝ) < (13 / 4) * Real.log 2 := by
    refine ⟨Real.log_nonneg (by norm_num), ?_⟩
    have h4 : Real.log ((80 / 9 : ℝ) ^ (4 : ℕ)) < Real.log ((2 : ℝ) ^ (13 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h4
    norm_num at h4
    linarith
  have hlog_r'2 : 0 ≤ Real.log (16 / 5 : ℝ) ∧ Real.log (16 / 5 : ℝ) < (7 / 4) * Real.log 2 := by
    refine ⟨Real.log_nonneg (by norm_num), ?_⟩
    have h4 : Real.log ((16 / 5 : ℝ) ^ (4 : ℕ)) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h4
    norm_num at h4
    linarith
  have hpost_lt : profileSumSq (gsoLogNorm b') < 5 * (Real.log 2) ^ 2 := by
    rw [profileSumSq_eq_sum, Fin.sum_univ_three, gsoLogNorm_eq_half_log_gsoNormSq,
      gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq, hr'0, hr'1, hr'2]
    have hs0 : Real.log (9 / 4 : ℝ) ^ 2 < ((3 / 2) * Real.log 2) ^ 2 :=
      sq_lt_sq' (by linarith) hlog_r'0.2
    have hs1 : Real.log (80 / 9 : ℝ) ^ 2 < ((13 / 4) * Real.log 2) ^ 2 :=
      sq_lt_sq' (by linarith) hlog_r'1.2
    have hs2 : Real.log (16 / 5 : ℝ) ^ 2 < ((7 / 4) * Real.log 2) ^ 2 :=
      sq_lt_sq' (by linarith) hlog_r'2.2
    nlinarith [sq_pos_of_pos hlog2_pos]
  have hdrop_pos : 0 < profileSumSq (gsoLogNorm b) - profileSumSq (gsoLogNorm b') := by
    linarith
  have hroi := roi_lower_bound (T := 1) ![gsoLogNorm b, gsoLogNorm b']
    (ks := fun _ ↦ (2 : Fin 3)) (js := fun _ ↦ (0 : Fin 3)) (fun _ ↦ by decide) (fun s ↦ by
      fin_cases s; exact hdrop_pos)
  refine ⟨b, hli, hadm, hdrop_pos, ?_⟩
  have hroi_val := hroi.2
  simp only [Fin.last, Matrix.cons_val_zero, equivalentWork,
    Fin.sum_univ_one] at hroi_val
  have hsup1 : univ.sup' univ_nonempty (fun _ : Fin 1 ↦
      roiEfficiency (gsoLogNorm b) (gsoLogNorm b') 2 0) =
      roiEfficiency (gsoLogNorm b) (gsoLogNorm b') 2 0 := by
    simp
  have hsup_eq : univ.sup' univ_nonempty
      (fun s : Fin 1 ↦ roiEfficiency (![gsoLogNorm b, gsoLogNorm b'] s.castSucc)
        (![gsoLogNorm b, gsoLogNorm b'] s.succ) 2 0) =
      roiEfficiency (gsoLogNorm b) (gsoLogNorm b') 2 0 := by
    rw [← hsup1]
    congr 1; ext s; fin_cases s; rfl
  rw [hsup_eq] at hroi_val
  simpa using hroi_val

/-- **Section 5.1 (Non-extension of per-swap majorization to deep insertions)**: there exists a
size-reduced 3D Euclidean basis `b` and a generalized-Lovász-admissible deep insertion of `b_2` at
position `0` (`δ = 3 / 4`) whose post-insertion log-norm profile is NOT majorized (neither in the
T-transform order nor in the classical Marshall–Olkin–Arnold order) by the pre-insertion profile.
Concretely, `b 0 = (4, 0, 0)`, `b 1 = (0, 2, 0)`, `b 2 = (0, 1, 2)` has `r = (16, 4, 4)`,
`P_0 = 5 < (3 / 4) * 16`, and post-insertion `r'_2 = 16 / 5 < 4 = min_i r_i`. -/
theorem exists_deepInsert_not_majorized :
    ∃ (b : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      LinearIndependent ℝ b ∧
      IsSizeReduced b ∧
      IsGenLovaszAdmissible (3 / 4) b 2 0 ∧
      ¬ IsClassicalMajorizedBy (gsoLogNorm (deepInsertBasis b (Fin.zero_le 2))) (gsoLogNorm b) ∧
      ¬ TTransformMajorizedBy (gsoLogNorm (deepInsertBasis b (Fin.zero_le 2))) (gsoLogNorm b) := by
  let b : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![4, 0, 0], WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![0, 1, 2]]
  have hgs0 : gramSchmidt ℝ b 0 = WithLp.toLp 2 ![4, 0, 0] := by
    rw [← bot_eq_zero, gramSchmidt_bot]; rfl
  have hgs1 : gramSchmidt ℝ b 1 = WithLp.toLp 2 ![0, 2, 0] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · have : WithLp.toLp 2 (![0, 2, 0] : Fin 3 → ℝ) - b 1 = 0 := by
        ext k; fin_cases k <;> simp [b]
      rw [this]; exact zero_mem _
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ inner ℝ (WithLp.toLp 2 (![0, 2, 0] : Fin 3 → ℝ)) u = 0)
        ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, hi, rfl⟩
      have hi0 : i = 0 := by
        fin_cases i <;> [rfl; exact absurd hi (by decide); exact absurd hi (by decide)]
      subst hi0
      simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hgs2 : gramSchmidt ℝ b 2 = WithLp.toLp 2 ![0, 0, 2] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · have hsub : WithLp.toLp 2 (![0, 0, 2] : Fin 3 → ℝ) - b 2 = (-1 / 2 : ℝ) • b 1 := by
        ext k; fin_cases k <;> simp [b]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, rfl⟩)
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ inner ℝ (WithLp.toLp 2 (![0, 0, 2] : Fin 3 → ℝ)) u = 0)
        ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, hi, rfl⟩
      fin_cases i
      · simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      · simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      · exact absurd hi (by decide)
  have hr0 : gsoNormSq b 0 = 16 := by
    rw [gsoNormSq_eq_norm_sq, hgs0, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
  have hr1 : gsoNormSq b 1 = 4 := by
    rw [gsoNormSq_eq_norm_sq, hgs1, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
  have hr2 : gsoNormSq b 2 = 4 := by
    rw [gsoNormSq_eq_norm_sq, hgs2, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
  have hli : LinearIndependent ℝ b := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
      det_gram_eq_prod_norm_gramSchmidt_sq, Fin.prod_univ_three]
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← gsoNormSq_eq_norm_sq]
    rw [hr0, hr1, hr2]; norm_num
  have hμ10 : gramSchmidtCoeff ℝ b 1 0 = 0 := by
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hgs0]
    simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hμ20 : gramSchmidtCoeff ℝ b 2 0 = 0 := by
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hgs0]
    simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hμ21 : gramSchmidtCoeff ℝ b 2 1 = 1 / 2 := by
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hnorm : ‖gramSchmidt ℝ b 1‖ ^ 2 = 4 := (gsoNormSq_eq_norm_sq b 1).symm.trans hr1
    rw [hnorm, hgs1]
    simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  have hsize : IsSizeReduced b := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · change |gramSchmidtCoeff ℝ b 1 0| ≤ 1 / 2; rw [hμ10]; norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · change |gramSchmidtCoeff ℝ b 2 0| ≤ 1 / 2; rw [hμ20]; norm_num
    · change |gramSchmidtCoeff ℝ b 2 1| ≤ 1 / 2; rw [hμ21]; norm_num
    · exact absurd hij (by decide)
  have hP2 : projTailNormSq b 2 2 = 4 := by rw [projTailNormSq_self, hr2]
  have hP1 : projTailNormSq b 2 1 = 5 := by
    rw [projTailNormSq_succ b (ℓ' := 2) rfl (by decide), hP2, hμ21, hr1]; norm_num
  have hP0 : projTailNormSq b 2 0 = 5 := by
    rw [projTailNormSq_succ b (ℓ' := 1) rfl (by decide), hP1, hμ20, hr0]; norm_num
  have hadm : IsGenLovaszAdmissible (3 / 4) b 2 0 := by
    rw [isGenLovaszAdmissible_iff]
    exact ⟨by decide, by rw [hP0, hr0]; norm_num⟩
  let b' := deepInsertBasis b (Fin.zero_le 2)
  have hli' : LinearIndependent ℝ b' := LinearIndependent.deepInsertBasis hli (Fin.zero_le 2)
  have hr'2 : gsoNormSq b' 2 = 16 / 5 := by
    rw [gsoNormSq_deepInsertBasis_mid hli (j := 0) (ℓ := 1) (ℓ' := 2) (by decide) rfl (by decide),
      hr1, hP2, hP1]
    norm_num
  have hnot_cl : ¬ IsClassicalMajorizedBy (gsoLogNorm b') (gsoLogNorm b) := by
    intro hcl
    let S : Set (Fin 3 → ℝ) := {z | gsoLogNorm b 2 ≤ z 2}
    have hSconv : Convex ℝ S := by
      intro x hx y hy a c ha hc hac
      simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      calc gsoLogNorm b 2 = (a + c) * gsoLogNorm b 2 := by rw [hac, one_mul]
        _ = a * gsoLogNorm b 2 + c * gsoLogNorm b 2 := add_mul _ _ _
        _ ≤ a * x 2 + c * y 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    have hSsub : (Set.range fun σ : Equiv.Perm (Fin 3) ↦ gsoLogNorm b ∘ σ) ⊆ S := by
      rintro _ ⟨σ, rfl⟩
      simp only [S, Set.mem_ofPred_eq, Function.comp_apply]
      have hge : gsoNormSq b 2 ≤ gsoNormSq b (σ 2) := by
        generalize σ 2 = k
        fin_cases k
        · change gsoNormSq b 2 ≤ gsoNormSq b 0; rw [hr0, hr2]; norm_num
        · change gsoNormSq b 2 ≤ gsoNormSq b 1; rw [hr1, hr2]
        · exact le_rfl
      rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq]
      have hlog := Real.log_le_log (gsoNormSq_pos hli 2) hge
      linarith
    have hmem : gsoLogNorm b' ∈ S := convexHull_min hSsub hSconv (isClassicalMajorizedBy_iff.1 hcl)
    have hlt : gsoLogNorm b' 2 < gsoLogNorm b 2 :=
      (gsoLogNorm_lt_iff hli' hli 2 2).2 (by rw [hr'2, hr2]; norm_num)
    exact not_lt.2 hmem hlt
  exact ⟨b, hli, hsize, hadm, hnot_cl, fun h ↦ hnot_cl h.isClassicalMajorizedBy⟩

end Witnesses

end Papers.arxiv_2604_27801
