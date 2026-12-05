module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.MonotoneInverses
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Concrete Mirror Map Potentials and Regularity Verification

Section 1.2 and the mirror-map examples of Li & Wei (*On the Policy Convergence of Policy Mirror
Descent Methods*, `arXiv:2607.11626v1`): verification of Assumption 1.1 (`IsAdmissiblePotential`),
boundary differentiability regimes (`IsCase1`–`IsCase4`), domains, first and second derivatives,
$C^2$ regularity on $\mathrm{int}(\mathrm{dom}\,\psi)$, and closed-form dual inverses
$\varphi^{-1}$ and $\chi^{-1}$ for all six standard mirror maps:

1. `sqPotential`: squared Euclidean potential $\psi(x) = \frac{1}{2} x^2$ (Case 1).
2. `tsallisGt1Potential q` ($q > 1$): Tsallis entropy $\psi(x) = \frac{1}{q-1} |x|^q$ (Case 1).
3. `shannonPotential`: negative Shannon entropy $\psi(x) = x \ln x - x$ on $[0, \infty)$ (Case 2).
4. `tsallisLt1Potential q` ($0 < q < 1$): Tsallis entropy $\psi(x) = \frac{1}{q-1} x^q$ on
   $[0, \infty)$ (Case 2).
5. `hellingerPotential`: Hellinger mapping $\psi(x) = -\sqrt{1 - x^2}$ on $[-1, 1]$ (Case 3).
6. `fermiDiracPotential`: Fermi--Dirac entropy $\psi(x) = x \ln x + (1 - x) \ln(1 - x)$ on
   $[0, 1]$ (Case 4).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis

namespace Papers.arxiv_2607_11626

/-! ### Local Regularity and Convexity Helpers -/

section Helpers

private lemma hasDerivAt_congr_of_isOpen {s : Set ℝ} (hs : IsOpen s) {f u : ℝ → ℝ} {u' x : ℝ}
    (hfu : Set.EqOn f u s) (hx : x ∈ s) (hu : HasDerivAt u u' x) : HasDerivAt f u' x :=
  hu.congr_of_eventuallyEq (Filter.eventually_of_mem (hs.mem_nhds hx) fun _ hz ↦ hfu hz)

private lemma deriv2_congr_of_isOpen {s : Set ℝ} (hs : IsOpen s) {f u : ℝ → ℝ}
    (hfu : Set.EqOn f u s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv f) x = deriv (deriv u) x := by
  have h1 : deriv f =ᶠ[𝓝 x] deriv u := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hs.mem_nhds hy) fun _ hz ↦ hfu hz)
  exact h1.deriv_eq

private lemma inGamma0_and_strictConvexOn_of_ite {ψ : ℝ → EReal} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (hcont : ContinuousOn u Ω)
    (hψeq : ∀ x, (x ∈ Ω → ψ x = (u x : EReal)) ∧ (x ∉ Ω → ψ x = ⊤))
    (hdom : {x : ℝ | ψ x ≠ ⊤} = Ω)
    (hpos : ∀ x ∈ interior Ω, 0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x) :
    InGamma0 ψ ∧ StrictConvexOn ℝ (interior {x : ℝ | ψ x ≠ ⊤}) (fun z ↦ (ψ z).toReal) := by
  classical
  have htoReal : Set.EqOn (fun z ↦ (ψ z).toReal) u Ω := fun z hz ↦ by
    change (ψ z).toReal = u z
    rw [(hψeq z).1 hz, EReal.toReal_coe]
  have hderiv2_u : ∀ x ∈ interior Ω, 0 < (deriv^[2] u) x := fun x hx ↦ by
    change 0 < deriv (deriv u) x
    rw [← deriv2_congr_of_isOpen isOpen_interior (htoReal.mono interior_subset) hx]
    exact hpos x hx
  have hconv : ConvexOn ℝ Ω u := (strictConvexOn_of_deriv2_pos hconvΩ hcont hderiv2_u).convexOn
  have hEq : ψ = fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤ := by
    ext x; by_cases hx : x ∈ Ω
    · simp only [hx, ↓reduceIte, (hψeq x).1 hx]
    · simp only [hx, ↓reduceIte, (hψeq x).2 hx]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact inGamma0_ite_of_isClosed_convexOn hne hclosed hcont hconv
  · rw [hdom]
    have hcont_int : ContinuousOn (fun z ↦ (ψ z).toReal) (interior Ω) :=
      (hcont.mono interior_subset).congr fun z hz ↦ htoReal (interior_subset hz)
    refine strictConvexOn_of_deriv2_pos hconvΩ.interior hcont_int fun x hx ↦ ?_
    rw [interior_interior] at hx
    exact hpos x hx

private lemma hasDerivAt_tsallis_pos {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ ↦ (q - 1)⁻¹ * z ^ q) (q / (q - 1) * x ^ (q - 1)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul (q - 1)⁻¹
  rwa [show (q - 1)⁻¹ * (q * x ^ (q - 1)) = q / (q - 1) * x ^ (q - 1) by
    rw [div_eq_inv_mul]; ring] at h

end Helpers

/-! ### 1. Squared Euclidean Potential (Case 1) -/

section SqPotential

/-- Squared Euclidean mirror map $\psi(x) = \frac{1}{2} x^2$ on $\mathbb{R}$. -/
def sqPotential : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)

/-- Definitional equation for `sqPotential`. -/
theorem sqPotential_def :
    sqPotential = fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `sqPotential`. -/
theorem sqPotential_apply (x : ℝ) :
    sqPotential x = (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal) := rfl

/-- `sqPotential` is finite everywhere on $\mathbb{R}$. -/
theorem sqPotential_ne_top (x : ℝ) : sqPotential x ≠ ⊤ := EReal.coe_ne_top _

/-- Real representative of `sqPotential`. -/
theorem sqPotential_toReal (x : ℝ) : (sqPotential x).toReal = (1 / 2 : ℝ) * x ^ 2 := rfl

/-- Effective domain of `sqPotential` is $\mathbb{R}$. -/
theorem dom_sqPotential : {x : ℝ | sqPotential x ≠ ⊤} = Set.univ :=
  Set.eq_univ_iff_forall.mpr sqPotential_ne_top

/-- Interior of the effective domain of `sqPotential` is $\mathbb{R}$. -/
theorem interior_dom_sqPotential : interior {x : ℝ | sqPotential x ≠ ⊤} = Set.univ := by
  rw [dom_sqPotential, interior_univ]

/-- Frontier of the effective domain of `sqPotential` is empty. -/
theorem frontier_dom_sqPotential : frontier {x : ℝ | sqPotential x ≠ ⊤} = ∅ := by
  rw [dom_sqPotential, frontier_univ]

/-- `HasDerivAt` for the real representative of `sqPotential`. -/
theorem hasDerivAt_sqPotential_toReal (x : ℝ) :
    HasDerivAt (fun z ↦ (sqPotential z).toReal) x x := by
  have h := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = x by push_cast; ring] at h

/-- First derivative of `sqPotential`: $\psi'(x) = x$. -/
theorem deriv_sqPotential_toReal (x : ℝ) :
    deriv (fun z ↦ (sqPotential z).toReal) x = x :=
  (hasDerivAt_sqPotential_toReal x).deriv

/-- `sqPotential` is $C^2$ on $\mathrm{int}(\mathrm{dom}\,\psi) = \mathbb{R}$. -/
theorem contDiffOn_sqPotential :
    ContDiffOn ℝ 2 (fun z ↦ (sqPotential z).toReal)
      (interior {x : ℝ | sqPotential x ≠ ⊤}) := by
  rw [interior_dom_sqPotential]
  exact (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn

/-- Second derivative of `sqPotential`: $\psi''(x) = 1$. -/
theorem deriv2_sqPotential_toReal (x : ℝ) :
    deriv (deriv (fun z ↦ (sqPotential z).toReal)) x = 1 := by
  have hfun : deriv (fun z ↦ (sqPotential z).toReal) = id := funext deriv_sqPotential_toReal
  rw [hfun, deriv_id]

/-- Strict positivity of $\psi''$ for `sqPotential`. -/
theorem deriv2_sqPotential_pos :
    ∀ x ∈ interior {x : ℝ | sqPotential x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (sqPotential z).toReal)) x := fun x _ ↦ by
  rw [deriv2_sqPotential_toReal]; exact zero_lt_one

/-- `sqPotential` is an admissible Legendre potential. -/
theorem isAdmissiblePotential_sqPotential : IsAdmissiblePotential sqPotential := by
  have hcont : ContinuousOn (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) Set.univ :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have hgs := inGamma0_and_strictConvexOn_of_ite (ψ := sqPotential) Set.univ_nonempty
    isClosed_univ convex_univ hcont
    (fun x ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd (Set.mem_univ x) h⟩) dom_sqPotential
    fun x _ ↦ by rw [deriv2_sqPotential_toReal]; exact zero_lt_one
  exact
    { Icc_subset_dom := by rw [dom_sqPotential]; exact Set.subset_univ _
      inGamma0 := hgs.1
      differentiableOn_interior := fun x _ ↦
        (hasDerivAt_sqPotential_toReal x).differentiableAt.differentiableWithinAt
      tendsto_abs_deriv_frontier := fun x hx ↦ by
        rw [frontier_dom_sqPotential] at hx; exact absurd hx (Set.notMem_empty x)
      strictConvexOn_interior := hgs.2 }

/-- `sqPotential` belongs to Case 1 (differentiable at both $0$ and $1$). -/
theorem isCase1_sqPotential : IsCase1 sqPotential := by
  rw [isCase1_iff, interior_dom_sqPotential]; exact ⟨Set.mem_univ _, Set.mem_univ _⟩

end SqPotential

/-! ### 2. Tsallis Entropy Potential with $q > 1$ (Case 1) -/

section TsallisGt1Potential

/-- Tsallis entropy mirror map $\psi(x) = \frac{1}{q-1} |x|^q$ for $q > 1$ on $\mathbb{R}$. -/
def tsallisGt1Potential (q : ℝ) : ℝ → EReal :=
  fun x ↦ (((q - 1)⁻¹ * |x| ^ q : ℝ) : EReal)

/-- Definitional equation for `tsallisGt1Potential`. -/
theorem tsallisGt1Potential_def (q : ℝ) :
    tsallisGt1Potential q = fun x ↦ (((q - 1)⁻¹ * |x| ^ q : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `tsallisGt1Potential`. -/
theorem tsallisGt1Potential_apply (q x : ℝ) :
    tsallisGt1Potential q x = (((q - 1)⁻¹ * |x| ^ q : ℝ) : EReal) := rfl

/-- `tsallisGt1Potential` is finite everywhere on $\mathbb{R}$. -/
theorem tsallisGt1Potential_ne_top (q x : ℝ) : tsallisGt1Potential q x ≠ ⊤ := EReal.coe_ne_top _

/-- Real representative of `tsallisGt1Potential`. -/
theorem tsallisGt1Potential_toReal (q x : ℝ) :
    (tsallisGt1Potential q x).toReal = (q - 1)⁻¹ * |x| ^ q := rfl

/-- Real representative of `tsallisGt1Potential` for $x \ge 0$. -/
theorem tsallisGt1Potential_toReal_of_nonneg {q x : ℝ} (hx : 0 ≤ x) :
    (tsallisGt1Potential q x).toReal = (q - 1)⁻¹ * x ^ q := by
  rw [tsallisGt1Potential_toReal, abs_of_nonneg hx]

/-- Effective domain of `tsallisGt1Potential q` is $\mathbb{R}$. -/
theorem dom_tsallisGt1Potential (q : ℝ) :
    {x : ℝ | tsallisGt1Potential q x ≠ ⊤} = Set.univ :=
  Set.eq_univ_iff_forall.mpr (tsallisGt1Potential_ne_top q)

/-- Interior of the effective domain of `tsallisGt1Potential q` is $\mathbb{R}$. -/
theorem interior_dom_tsallisGt1Potential (q : ℝ) :
    interior {x : ℝ | tsallisGt1Potential q x ≠ ⊤} = Set.univ := by
  rw [dom_tsallisGt1Potential, interior_univ]

/-- Frontier of the effective domain of `tsallisGt1Potential q` is empty. -/
theorem frontier_dom_tsallisGt1Potential (q : ℝ) :
    frontier {x : ℝ | tsallisGt1Potential q x ≠ ⊤} = ∅ := by
  rw [dom_tsallisGt1Potential, frontier_univ]

/-- `HasDerivAt` for `tsallisGt1Potential q` when $x > 0$. -/
theorem hasDerivAt_tsallisGt1Potential_toReal_of_pos {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ (tsallisGt1Potential q z).toReal) (q / (q - 1) * x ^ (q - 1)) x :=
  hasDerivAt_congr_of_isOpen isOpen_Ioi
    (fun _ hz ↦ tsallisGt1Potential_toReal_of_nonneg hz.le) hx (hasDerivAt_tsallis_pos hx)

/-- `HasDerivAt` for `tsallisGt1Potential q` when $x < 0$. -/
theorem hasDerivAt_tsallisGt1Potential_toReal_of_neg {q x : ℝ} (hx : x < 0) :
    HasDerivAt (fun z ↦ (tsallisGt1Potential q z).toReal)
      (-(q / (q - 1) * (-x) ^ (q - 1))) x := by
  have hneg := ((hasDerivAt_neg x).rpow_const (p := q)
    (Or.inl (neg_pos.mpr hx).ne')).const_mul (q - 1)⁻¹
  rw [show (q - 1)⁻¹ * (-1 * q * (-x) ^ (q - 1)) = -(q / (q - 1) * (-x) ^ (q - 1)) by
    rw [div_eq_inv_mul]; ring] at hneg
  exact hasDerivAt_congr_of_isOpen isOpen_Iio
    (fun z hz ↦ by rw [tsallisGt1Potential_toReal, abs_of_neg hz]) hx hneg

/-- `HasDerivAt` for `tsallisGt1Potential q` at $x = 0$ when $q > 1$. -/
theorem hasDerivAt_tsallisGt1Potential_toReal_zero {q : ℝ} (hq : 1 < q) :
    HasDerivAt (fun z ↦ (tsallisGt1Potential q z).toReal) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hcont : Continuous (fun h : ℝ ↦ |q - 1|⁻¹ * |h| ^ (q - 1)) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hq1.le)
  have htend : Tendsto (fun h : ℝ ↦ |q - 1|⁻¹ * |h| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
    simpa [abs_zero, Real.zero_rpow hq1.ne'] using (hcont.continuousAt (x := 0)).tendsto
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [htend.eventually (gt_mem_nhds hc)] with h hh
  have hf0 : (tsallisGt1Potential q 0).toReal = 0 := by
    rw [tsallisGt1Potential_toReal, abs_zero, Real.zero_rpow hq0, mul_zero]
  simp only [zero_add, hf0, sub_zero, smul_zero, Real.norm_eq_abs]
  rw [tsallisGt1Potential_toReal, abs_mul, abs_inv,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) q)]
  by_cases h0 : h = 0
  · subst h0; simp [Real.zero_rpow hq0]
  · rw [show |h| ^ q = |h| ^ (q - 1) * |h| by
      rw [← Real.rpow_add_one (abs_pos.mpr h0).ne', sub_add_cancel], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)

/-- Full first derivative formula for `tsallisGt1Potential q` ($q > 1$) on $\mathbb{R}$. -/
theorem deriv_tsallisGt1Potential_toReal {q : ℝ} (hq : 1 < q) (x : ℝ) :
    deriv (fun z ↦ (tsallisGt1Potential q z).toReal) x =
      if 0 ≤ x then q / (q - 1) * x ^ (q - 1) else -(q / (q - 1) * (-x) ^ (q - 1)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [hx.not_ge, ↓reduceIte]; exact (hasDerivAt_tsallisGt1Potential_toReal_of_neg hx).deriv
  · simp only [le_refl, ↓reduceIte, Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero]
    exact (hasDerivAt_tsallisGt1Potential_toReal_zero hq).deriv
  · simp only [hx.le, ↓reduceIte]; exact (hasDerivAt_tsallisGt1Potential_toReal_of_pos hx).deriv

/-- Derivative of `tsallisGt1Potential q` ($q > 1$) for $x \ge 0$. -/
theorem deriv_tsallisGt1Potential_toReal_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    deriv (fun z ↦ (tsallisGt1Potential q z).toReal) x = q / (q - 1) * x ^ (q - 1) := by
  simp only [deriv_tsallisGt1Potential_toReal hq, hx, ↓reduceIte]

/-- Derivative of `tsallisGt1Potential q` ($q > 1$) for $x \le 0$. -/
theorem deriv_tsallisGt1Potential_toReal_of_nonpos {q x : ℝ} (hq : 1 < q) (hx : x ≤ 0) :
    deriv (fun z ↦ (tsallisGt1Potential q z).toReal) x =
      -(q / (q - 1) * (-x) ^ (q - 1)) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp only [deriv_tsallisGt1Potential_toReal hq, le_refl, ↓reduceIte, neg_zero,
      Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero]
  · simp only [deriv_tsallisGt1Potential_toReal hq, hlt.not_ge, ↓reduceIte]

/-- Derivative of `tsallisGt1Potential q` ($q > 1$) at $x = 0$. -/
theorem deriv_tsallisGt1Potential_toReal_zero {q : ℝ} (hq : 1 < q) :
    deriv (fun z ↦ (tsallisGt1Potential q z).toReal) 0 = 0 :=
  (hasDerivAt_tsallisGt1Potential_toReal_zero hq).deriv

/-- Derivative of `tsallisGt1Potential q` ($q > 1$) at $x = 1$. -/
theorem deriv_tsallisGt1Potential_toReal_one {q : ℝ} (hq : 1 < q) :
    deriv (fun z ↦ (tsallisGt1Potential q z).toReal) 1 = q / (q - 1) := by
  rw [deriv_tsallisGt1Potential_toReal_of_nonneg hq zero_le_one, Real.one_rpow, mul_one]

private lemma strictMono_deriv_tsallisGt1Potential {q : ℝ} (hq : 1 < q) :
    StrictMono (deriv (fun z ↦ (tsallisGt1Potential q z).toReal)) := by
  have hq0 : 0 < q / (q - 1) := div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  intro x y hxy
  rw [deriv_tsallisGt1Potential_toReal hq x, deriv_tsallisGt1Potential_toReal hq y]
  split_ifs with hx hy hy
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hq1) hq0
  · linarith
  · have : 0 < q / (q - 1) * (-x) ^ (q - 1) :=
      mul_pos hq0 (Real.rpow_pos_of_pos (neg_pos.mpr (not_le.mp hx)) _)
    have := mul_nonneg hq0.le (Real.rpow_nonneg hy (q - 1))
    linarith
  · have hy_pos : 0 < -y := neg_pos.mpr (not_le.mp hy)
    have hmul := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy_pos.le (neg_lt_neg hxy) hq1) hq0
    linarith

/-- `tsallisGt1Potential q` ($q > 1$) is an admissible Legendre potential. -/
theorem isAdmissiblePotential_tsallisGt1Potential {q : ℝ} (hq : 1 < q) :
    IsAdmissiblePotential (tsallisGt1Potential q) where
  Icc_subset_dom := by rw [dom_tsallisGt1Potential]; exact Set.subset_univ _
  inGamma0 := by
    let u : ℝ → ℝ := fun x ↦ (q - 1)⁻¹ * |x| ^ q
    have hcont : ContinuousOn u Set.univ :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦
        Or.inr (zero_le_one.trans hq.le))).continuousOn
    have hdiff : Differentiable ℝ u := fun x ↦ by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact (hasDerivAt_tsallisGt1Potential_toReal_of_neg hx).differentiableAt
      · exact (hasDerivAt_tsallisGt1Potential_toReal_zero hq).differentiableAt
      · exact (hasDerivAt_tsallisGt1Potential_toReal_of_pos hx).differentiableAt
    have hconv : ConvexOn ℝ Set.univ u :=
      Monotone.convexOn_univ_of_deriv hdiff (strictMono_deriv_tsallisGt1Potential hq).monotone
    have hEq : tsallisGt1Potential q =
        fun x ↦ if x ∈ (Set.univ : Set ℝ) then (u x : EReal) else ⊤ := by
      ext x; simp only [Set.mem_univ, ↓reduceIte, u, tsallisGt1Potential_apply]
    rw [hEq]
    exact inGamma0_ite_of_isClosed_convexOn Set.univ_nonempty isClosed_univ hcont hconv
  differentiableOn_interior := fun x _ ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hasDerivAt_tsallisGt1Potential_toReal_of_neg hx).differentiableAt
        |>.differentiableWithinAt
    · exact (hasDerivAt_tsallisGt1Potential_toReal_zero hq).differentiableAt
        |>.differentiableWithinAt
    · exact (hasDerivAt_tsallisGt1Potential_toReal_of_pos hx).differentiableAt
        |>.differentiableWithinAt
  tendsto_abs_deriv_frontier := fun x hx ↦ by
    rw [frontier_dom_tsallisGt1Potential] at hx; exact absurd hx (Set.notMem_empty x)
  strictConvexOn_interior := by
    rw [interior_dom_tsallisGt1Potential]
    have hcont : Continuous (fun x : ℝ ↦ (tsallisGt1Potential q x).toReal) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hq.le))
    exact StrictMono.strictConvexOn_univ_of_deriv hcont (strictMono_deriv_tsallisGt1Potential hq)

/-- `tsallisGt1Potential q` belongs to Case 1 (differentiable at both $0$ and $1$). -/
theorem isCase1_tsallisGt1Potential (q : ℝ) : IsCase1 (tsallisGt1Potential q) := by
  rw [isCase1_iff, interior_dom_tsallisGt1Potential]; exact ⟨Set.mem_univ _, Set.mem_univ _⟩

end TsallisGt1Potential

/-! ### 3. Negative Shannon Entropy Potential (Case 2) -/

section ShannonPotential

/-- Negative Shannon entropy mirror map $\psi(x) = x \ln x - x$ on $[0, \infty)$. -/
def shannonPotential : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then ((x * Real.log x - x : ℝ) : EReal) else ⊤

/-- Definitional equation for `shannonPotential`. -/
theorem shannonPotential_def :
    shannonPotential =
      fun x ↦ if 0 ≤ x then ((x * Real.log x - x : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `shannonPotential` on $[0, \infty)$. -/
theorem shannonPotential_apply_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    shannonPotential x = ((x * Real.log x - x : ℝ) : EReal) := by
  simp only [shannonPotential, hx, ↓reduceIte]

/-- Evaluation of `shannonPotential` on $(-\infty, 0)$. -/
theorem shannonPotential_apply_of_neg {x : ℝ} (hx : x < 0) :
    shannonPotential x = ⊤ := by
  simp only [shannonPotential, hx.not_ge, ↓reduceIte]

/-- Real representative of `shannonPotential` on $[0, \infty)$. -/
theorem shannonPotential_toReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (shannonPotential x).toReal = x * Real.log x - x := by
  rw [shannonPotential_apply_of_nonneg hx, EReal.toReal_coe]

/-- Effective domain membership characterization for `shannonPotential`. -/
theorem shannonPotential_ne_top_iff (x : ℝ) : shannonPotential x ≠ ⊤ ↔ 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · simp only [shannonPotential_apply_of_nonneg hx, ne_eq, EReal.coe_ne_top, not_false_eq_true, hx]
  · simp only [shannonPotential_apply_of_neg (not_le.mp hx), ne_eq, not_true_eq_false, hx]

/-- Effective domain of `shannonPotential` is $[0, \infty)$. -/
theorem dom_shannonPotential : {x : ℝ | shannonPotential x ≠ ⊤} = Set.Ici (0 : ℝ) := by
  ext x; exact shannonPotential_ne_top_iff x

/-- Interior of the effective domain of `shannonPotential` is $(0, \infty)$. -/
theorem interior_dom_shannonPotential :
    interior {x : ℝ | shannonPotential x ≠ ⊤} = Set.Ioi (0 : ℝ) := by
  rw [dom_shannonPotential, interior_Ici]

/-- Frontier of the effective domain of `shannonPotential` is $\{0\}$. -/
theorem frontier_dom_shannonPotential :
    frontier {x : ℝ | shannonPotential x ≠ ⊤} = {(0 : ℝ)} := by
  rw [dom_shannonPotential, frontier_Ici]

/-- `HasDerivAt` for `shannonPotential` on $(0, \infty)$. -/
theorem hasDerivAt_shannonPotential_toReal {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ (shannonPotential z).toReal) (Real.log x) x := by
  have hu : HasDerivAt (fun z : ℝ ↦ z * Real.log z - z) ((Real.log x + 1) - 1) x :=
    (Real.hasDerivAt_mul_log hx.ne').fun_sub (hasDerivAt_id x)
  rw [add_sub_cancel_right] at hu
  exact hasDerivAt_congr_of_isOpen isOpen_Ioi
    (fun _ hz ↦ shannonPotential_toReal_of_nonneg hz.le) hx hu

/-- First derivative of `shannonPotential` on $(0, \infty)$: $\psi'(x) = \ln x$. -/
theorem deriv_shannonPotential_toReal {x : ℝ} (hx : 0 < x) :
    deriv (fun z ↦ (shannonPotential z).toReal) x = Real.log x :=
  (hasDerivAt_shannonPotential_toReal hx).deriv

/-- First derivative of `shannonPotential` at $x = 1$. -/
theorem deriv_shannonPotential_toReal_one :
    deriv (fun z ↦ (shannonPotential z).toReal) 1 = 0 := by
  rw [deriv_shannonPotential_toReal zero_lt_one, Real.log_one]

/-- `shannonPotential` is $C^2$ on $\mathrm{int}(\mathrm{dom}\,\psi) = (0, \infty)$. -/
theorem contDiffOn_shannonPotential :
    ContDiffOn ℝ 2 (fun z ↦ (shannonPotential z).toReal)
      (interior {x : ℝ | shannonPotential x ≠ ⊤}) := by
  rw [interior_dom_shannonPotential]
  have hcont : ContDiffOn ℝ 2 (fun z : ℝ ↦ z * Real.log z - z) (Set.Ioi 0) :=
    (contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)).sub contDiffOn_id
  exact hcont.congr fun z hz ↦ shannonPotential_toReal_of_nonneg hz.le

/-- Second derivative of `shannonPotential` on $(0, \infty)$: $\psi''(x) = x^{-1}$. -/
theorem deriv2_shannonPotential_toReal {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun z ↦ (shannonPotential z).toReal)) x = x⁻¹ := by
  have h1 : deriv (fun z ↦ (shannonPotential z).toReal) =ᶠ[𝓝 x] Real.log := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_shannonPotential_toReal hy
  rw [h1.deriv_eq, Real.deriv_log]

/-- Strict positivity of $\psi''$ for `shannonPotential` on $(0, \infty)$. -/
theorem deriv2_shannonPotential_pos :
    ∀ x ∈ interior {x : ℝ | shannonPotential x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (shannonPotential z).toReal)) x := fun x hx ↦ by
  rw [interior_dom_shannonPotential, Set.mem_Ioi] at hx
  rw [deriv2_shannonPotential_toReal hx]
  exact inv_pos.mpr hx

/-- `shannonPotential` is an admissible Legendre potential. -/
theorem isAdmissiblePotential_shannonPotential : IsAdmissiblePotential shannonPotential := by
  have hgs := inGamma0_and_strictConvexOn_of_ite Set.nonempty_Ici isClosed_Ici (convex_Ici 0)
    (Real.continuous_mul_log.sub continuous_id).continuousOn
    (fun x ↦ ⟨fun hx ↦ shannonPotential_apply_of_nonneg hx,
      fun hx ↦ shannonPotential_apply_of_neg (not_le.mp hx)⟩)
    dom_shannonPotential fun x hx ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [deriv2_shannonPotential_toReal hx]
      exact inv_pos.mpr hx
  refine
    { Icc_subset_dom := by rw [dom_shannonPotential]; exact Set.Icc_subset_Ici_self
      inGamma0 := hgs.1
      differentiableOn_interior := fun x hx ↦ by
        rw [interior_dom_shannonPotential, Set.mem_Ioi] at hx
        exact (hasDerivAt_shannonPotential_toReal hx).differentiableAt.differentiableWithinAt
      tendsto_abs_deriv_frontier := fun x hx u hu hlim ↦ by
        rw [frontier_dom_shannonPotential, Set.mem_singleton_iff] at hx; subst hx
        rw [interior_dom_shannonPotential] at hu
        have hlim_gt : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hu)
        have hlog : Tendsto (fun k ↦ Real.log (u k)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hlim_gt
        exact (tendsto_abs_atBot_atTop.comp hlog).congr fun k ↦ by
          change |Real.log (u k)| = _
          rw [deriv_shannonPotential_toReal (hu k)]
      strictConvexOn_interior := hgs.2 }

/-- `shannonPotential` belongs to Case 2 (non-differentiable at $0$, differentiable at $1$). -/
theorem isCase2_shannonPotential : IsCase2 shannonPotential := by
  rw [isCase2_iff, interior_dom_shannonPotential]
  exact ⟨fun h ↦ lt_irrefl _ h, zero_lt_one⟩

/-- Dual mirror map $\varphi(x) = -\psi'(x) = -\ln x$ for `shannonPotential` on $(0, \infty)$. -/
theorem phiFun_shannonPotential_eq {x : ℝ} (hx : 0 < x) :
    phiFun shannonPotential x = -Real.log x := by
  rw [phiFun_def, deriv_shannonPotential_toReal hx]

/-- Closed-form inverse $\varphi^{-1}(y) = e^{-y}$ for `shannonPotential` when $y > 0$. -/
theorem phiInv_shannonPotential_eq {y : ℝ} (hy : 0 < y) :
    phiInv shannonPotential y = Real.exp (-y) := by
  have hx : Real.exp (-y) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)⟩
  have hphi : phiFun shannonPotential (Real.exp (-y)) = y := by
    rw [phiFun_shannonPotential_eq hx.1, Real.log_exp, neg_neg]
  conv_lhs => rw [← hphi, phiInv_def]
  exact strictAntiInv_apply (strictAntiOn_phiFun isAdmissiblePotential_shannonPotential) hx

end ShannonPotential

/-! ### 4. Tsallis Entropy Potential with $0 < q < 1$ (Case 2) -/

section TsallisLt1Potential

/-- Tsallis entropy mirror map $\psi(x) = \frac{1}{q-1} x^q$ for $0 < q < 1$ on $[0, \infty)$. -/
def tsallisLt1Potential (q : ℝ) : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then (((q - 1)⁻¹ * x ^ q : ℝ) : EReal) else ⊤

/-- Definitional equation for `tsallisLt1Potential`. -/
theorem tsallisLt1Potential_def (q : ℝ) :
    tsallisLt1Potential q =
      fun x ↦ if 0 ≤ x then (((q - 1)⁻¹ * x ^ q : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `tsallisLt1Potential` on $[0, \infty)$. -/
theorem tsallisLt1Potential_apply_of_nonneg (q : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    tsallisLt1Potential q x = (((q - 1)⁻¹ * x ^ q : ℝ) : EReal) := by
  simp only [tsallisLt1Potential, hx, ↓reduceIte]

/-- Evaluation of `tsallisLt1Potential` on $(-\infty, 0)$. -/
theorem tsallisLt1Potential_apply_of_neg (q : ℝ) {x : ℝ} (hx : x < 0) :
    tsallisLt1Potential q x = ⊤ := by
  simp only [tsallisLt1Potential, hx.not_ge, ↓reduceIte]

/-- Real representative of `tsallisLt1Potential` on $[0, \infty)$. -/
theorem tsallisLt1Potential_toReal_of_nonneg (q : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (tsallisLt1Potential q x).toReal = (q - 1)⁻¹ * x ^ q := by
  rw [tsallisLt1Potential_apply_of_nonneg q hx, EReal.toReal_coe]

/-- Effective domain membership characterization for `tsallisLt1Potential`. -/
theorem tsallisLt1Potential_ne_top_iff (q x : ℝ) : tsallisLt1Potential q x ≠ ⊤ ↔ 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · simp only [tsallisLt1Potential_apply_of_nonneg q hx, ne_eq, EReal.coe_ne_top,
      not_false_eq_true, hx]
  · simp only [tsallisLt1Potential_apply_of_neg q (not_le.mp hx), ne_eq, not_true_eq_false, hx]

/-- Effective domain of `tsallisLt1Potential q` is $[0, \infty)$. -/
theorem dom_tsallisLt1Potential (q : ℝ) :
    {x : ℝ | tsallisLt1Potential q x ≠ ⊤} = Set.Ici (0 : ℝ) := by
  ext x; exact tsallisLt1Potential_ne_top_iff q x

/-- Interior of the effective domain of `tsallisLt1Potential q` is $(0, \infty)$. -/
theorem interior_dom_tsallisLt1Potential (q : ℝ) :
    interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤} = Set.Ioi (0 : ℝ) := by
  rw [dom_tsallisLt1Potential, interior_Ici]

/-- Frontier of the effective domain of `tsallisLt1Potential q` is $\{0\}$. -/
theorem frontier_dom_tsallisLt1Potential (q : ℝ) :
    frontier {x : ℝ | tsallisLt1Potential q x ≠ ⊤} = {(0 : ℝ)} := by
  rw [dom_tsallisLt1Potential, frontier_Ici]

/-- `HasDerivAt` for `tsallisLt1Potential q` on $(0, \infty)$. -/
theorem hasDerivAt_tsallisLt1Potential_toReal {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ (tsallisLt1Potential q z).toReal) (q / (q - 1) * x ^ (q - 1)) x :=
  hasDerivAt_congr_of_isOpen isOpen_Ioi
    (fun _ hz ↦ tsallisLt1Potential_toReal_of_nonneg q hz.le) hx (hasDerivAt_tsallis_pos hx)

/-- First derivative of `tsallisLt1Potential q` on $(0, \infty)$. -/
theorem deriv_tsallisLt1Potential_toReal {q x : ℝ} (hx : 0 < x) :
    deriv (fun z ↦ (tsallisLt1Potential q z).toReal) x = q / (q - 1) * x ^ (q - 1) :=
  (hasDerivAt_tsallisLt1Potential_toReal hx).deriv

/-- First derivative of `tsallisLt1Potential q` at $x = 1$. -/
theorem deriv_tsallisLt1Potential_toReal_one (q : ℝ) :
    deriv (fun z ↦ (tsallisLt1Potential q z).toReal) 1 = q / (q - 1) := by
  rw [deriv_tsallisLt1Potential_toReal zero_lt_one, Real.one_rpow, mul_one]

/-- `tsallisLt1Potential q` is $C^2$ on $\mathrm{int}(\mathrm{dom}\,\psi) = (0, \infty)$. -/
theorem contDiffOn_tsallisLt1Potential (q : ℝ) :
    ContDiffOn ℝ 2 (fun z ↦ (tsallisLt1Potential q z).toReal)
      (interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤}) := by
  rw [interior_dom_tsallisLt1Potential]
  have hcont : ContDiffOn ℝ 2 (fun z : ℝ ↦ (q - 1)⁻¹ * z ^ q) (Set.Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx)
  exact hcont.congr fun z hz ↦ tsallisLt1Potential_toReal_of_nonneg q hz.le

/-- Second derivative of `tsallisLt1Potential q` ($q \ne 1$) on $(0, \infty)$. -/
theorem deriv2_tsallisLt1Potential_toReal {q x : ℝ} (hq : q ≠ 1) (hx : 0 < x) :
    deriv (deriv (fun z ↦ (tsallisLt1Potential q z).toReal)) x = q * x ^ (q - 2) := by
  have h1 : deriv (fun z ↦ (tsallisLt1Potential q z).toReal) =ᶠ[𝓝 x]
      fun z ↦ q / (q - 1) * z ^ (q - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_tsallisLt1Potential_toReal hy
  have hu := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).const_mul (q / (q - 1))
  rw [h1.deriv_eq, hu.deriv, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hq)]
  ring_nf

/-- Strict positivity of $\psi''$ for `tsallisLt1Potential q` ($0 < q < 1$) on $(0, \infty)$. -/
theorem deriv2_tsallisLt1Potential_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ x ∈ interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (tsallisLt1Potential q z).toReal)) x := fun x hx ↦ by
  rw [interior_dom_tsallisLt1Potential, Set.mem_Ioi] at hx
  rw [deriv2_tsallisLt1Potential_toReal hq1.ne hx]
  exact mul_pos hq0 (Real.rpow_pos_of_pos hx _)

/-- `tsallisLt1Potential q` ($0 < q < 1$) is an admissible Legendre potential. -/
theorem isAdmissiblePotential_tsallisLt1Potential {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsAdmissiblePotential (tsallisLt1Potential q) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (q - 1)⁻¹ * x ^ q) (Set.Ici 0) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le)).continuousOn
  have hgs := inGamma0_and_strictConvexOn_of_ite Set.nonempty_Ici isClosed_Ici (convex_Ici 0) hcont
    (fun x ↦ ⟨fun hx ↦ tsallisLt1Potential_apply_of_nonneg q hx,
      fun hx ↦ tsallisLt1Potential_apply_of_neg q (not_le.mp hx)⟩)
    (dom_tsallisLt1Potential q) fun x hx ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [deriv2_tsallisLt1Potential_toReal hq1.ne hx]
      exact mul_pos hq0 (Real.rpow_pos_of_pos hx _)
  refine
    { Icc_subset_dom := by rw [dom_tsallisLt1Potential]; exact Set.Icc_subset_Ici_self
      inGamma0 := hgs.1
      differentiableOn_interior := fun x hx ↦ by
        rw [interior_dom_tsallisLt1Potential, Set.mem_Ioi] at hx
        exact (hasDerivAt_tsallisLt1Potential_toReal hx).differentiableAt.differentiableWithinAt
      tendsto_abs_deriv_frontier := fun x hx u hu hlim ↦ by
        rw [frontier_dom_tsallisLt1Potential, Set.mem_singleton_iff] at hx; subst hx
        rw [interior_dom_tsallisLt1Potential] at hu
        have hlim_gt : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hu)
        have hrpow : Tendsto (fun k ↦ (u k) ^ (q - 1)) atTop atTop :=
          (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hq1)).comp hlim_gt
        have hc : 0 < |q / (q - 1)| :=
          abs_pos.mpr (div_ne_zero hq0.ne' (sub_ne_zero.mpr hq1.ne))
        refine (hrpow.const_mul_atTop hc).congr fun k ↦ ?_
        rw [deriv_tsallisLt1Potential_toReal (hu k), abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (hu k) _)]
      strictConvexOn_interior := hgs.2 }

/-- `tsallisLt1Potential q` belongs to Case 2 (non-differentiable at $0$, differentiable at $1$). -/
theorem isCase2_tsallisLt1Potential (q : ℝ) : IsCase2 (tsallisLt1Potential q) := by
  rw [isCase2_iff, interior_dom_tsallisLt1Potential]
  exact ⟨fun h ↦ lt_irrefl _ h, zero_lt_one⟩

/-- Dual mirror map $\varphi(x) = -\psi'(x) = \frac{q}{1-q} x^{q-1}$ for
`tsallisLt1Potential q` on $(0, \infty)$. -/
theorem phiFun_tsallisLt1Potential_eq (q : ℝ) {x : ℝ} (hx : 0 < x) :
    phiFun (tsallisLt1Potential q) x = q / (1 - q) * x ^ (q - 1) := by
  rw [phiFun_def, deriv_tsallisLt1Potential_toReal hx, ← neg_mul, ← div_neg, neg_sub]

/-- Closed-form inverse $\varphi^{-1}(y) = \bigl(\frac{q}{(1-q)y}\bigr)^{\frac{1}{1-q}}$ for
`tsallisLt1Potential q` ($0 < q < 1$) when $y > \frac{q}{1 - q}$. -/
theorem phiInv_tsallisLt1Potential_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y : ℝ}
    (hy : q / (1 - q) < y) :
    phiInv (tsallisLt1Potential q) y = (q / ((1 - q) * y)) ^ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hy_pos : 0 < y := (div_pos hq0 h1q).trans hy
  have hbase_pos : 0 < q / ((1 - q) * y) := div_pos hq0 (mul_pos h1q hy_pos)
  have hbase_lt : q / ((1 - q) * y) < 1 := by
    rw [div_lt_one (mul_pos h1q hy_pos)]; exact (div_lt_iff₀' h1q).mp hy
  set x : ℝ := (q / ((1 - q) * y)) ^ (1 - q)⁻¹
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hbase_pos _, Real.rpow_lt_one hbase_pos.le hbase_lt (inv_pos.mpr h1q)⟩
  have hphi : phiFun (tsallisLt1Potential q) x = y := by
    rw [phiFun_tsallisLt1Potential_eq q hx.1]
    dsimp only [x]
    rw [← Real.rpow_mul hbase_pos.le, show (1 - q)⁻¹ * (q - 1) = (-1 : ℝ) by
      rw [show q - 1 = -(1 - q) by ring, mul_neg, inv_mul_cancel₀ h1q.ne']]
    rw [Real.rpow_neg_one, inv_div]
    field_simp [hq0.ne', h1q.ne']
  conv_lhs => rw [← hphi, phiInv_def]
  exact strictAntiInv_apply
    (strictAntiOn_phiFun (isAdmissiblePotential_tsallisLt1Potential hq0 hq1)) hx

end TsallisLt1Potential

/-! ### 5. Hellinger Mapping Potential (Case 3) -/

section HellingerPotential

/-- Hellinger mirror map $\psi(x) = -\sqrt{1 - x^2}$ on $[-1, 1]$. -/
def hellingerPotential : ℝ → EReal :=
  fun x ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then ((-Real.sqrt (1 - x ^ 2) : ℝ) : EReal) else ⊤

/-- Definitional equation for `hellingerPotential`. -/
theorem hellingerPotential_def :
    hellingerPotential =
      fun x ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then ((-Real.sqrt (1 - x ^ 2) : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation of `hellingerPotential` on $[-1, 1]$. -/
theorem hellingerPotential_apply_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    hellingerPotential x = ((-Real.sqrt (1 - x ^ 2) : ℝ) : EReal) := by
  simp only [hellingerPotential, hx, ↓reduceIte]

/-- Evaluation of `hellingerPotential` outside $[-1, 1]$. -/
theorem hellingerPotential_apply_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    hellingerPotential x = ⊤ := by
  simp only [hellingerPotential, hx, ↓reduceIte]

/-- Real representative of `hellingerPotential` on $[-1, 1]$. -/
theorem hellingerPotential_toReal_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (hellingerPotential x).toReal = -Real.sqrt (1 - x ^ 2) := by
  rw [hellingerPotential_apply_of_mem hx, EReal.toReal_coe]

/-- Effective domain membership characterization for `hellingerPotential`. -/
theorem hellingerPotential_ne_top_iff (x : ℝ) :
    hellingerPotential x ≠ ⊤ ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · simp only [hellingerPotential_apply_of_mem hx, ne_eq, EReal.coe_ne_top, not_false_eq_true, hx]
  · simp only [hellingerPotential_apply_of_notMem hx, ne_eq, not_true_eq_false, hx]

/-- Effective domain of `hellingerPotential` is $[-1, 1]$. -/
theorem dom_hellingerPotential :
    {x : ℝ | hellingerPotential x ≠ ⊤} = Set.Icc (-1 : ℝ) 1 := by
  ext x; exact hellingerPotential_ne_top_iff x

/-- Interior of the effective domain of `hellingerPotential` is $(-1, 1)$. -/
theorem interior_dom_hellingerPotential :
    interior {x : ℝ | hellingerPotential x ≠ ⊤} = Set.Ioo (-1 : ℝ) 1 := by
  rw [dom_hellingerPotential, interior_Icc]

/-- Frontier of the effective domain of `hellingerPotential` is $\{-1, 1\}$. -/
theorem frontier_dom_hellingerPotential :
    frontier {x : ℝ | hellingerPotential x ≠ ⊤} = {(-1 : ℝ), 1} := by
  rw [dom_hellingerPotential, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma one_sub_sq_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]

private lemma hasDerivAt_one_sub_sq (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * x) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
  rwa [show (0 : ℝ) - ((2 : ℕ) : ℝ) * x ^ (2 - 1) = -2 * x by norm_num] at h

/-- `HasDerivAt` for `hellingerPotential` on $(-1, 1)$. -/
theorem hasDerivAt_hellingerPotential_toReal {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z ↦ (hellingerPotential z).toReal) (x / Real.sqrt (1 - x ^ 2)) x := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hx
  have hsqrt := ((hasDerivAt_one_sub_sq x).sqrt hpos.ne').neg
  rw [show -((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) = x / Real.sqrt (1 - x ^ 2) by ring] at hsqrt
  exact hasDerivAt_congr_of_isOpen isOpen_Ioo
    (fun _ hz ↦ hellingerPotential_toReal_of_mem (Set.Ioo_subset_Icc_self hz)) hx hsqrt

/-- First derivative of `hellingerPotential` on $(-1, 1)$: $\psi'(x) = x / \sqrt{1 - x^2}$. -/
theorem deriv_hellingerPotential_toReal {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun z ↦ (hellingerPotential z).toReal) x = x / Real.sqrt (1 - x ^ 2) :=
  (hasDerivAt_hellingerPotential_toReal hx).deriv

/-- First derivative of `hellingerPotential` at $x = 0$. -/
theorem deriv_hellingerPotential_toReal_zero :
    deriv (fun z ↦ (hellingerPotential z).toReal) 0 = 0 := by
  rw [deriv_hellingerPotential_toReal (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1), zero_div]

/-- `hellingerPotential` is $C^2$ on $\mathrm{int}(\mathrm{dom}\,\psi) = (-1, 1)$. -/
theorem contDiffOn_hellingerPotential :
    ContDiffOn ℝ 2 (fun z ↦ (hellingerPotential z).toReal)
      (interior {x : ℝ | hellingerPotential x ≠ ⊤}) := by
  rw [interior_dom_hellingerPotential]
  have hsub : ContDiffOn ℝ 2 (fun z : ℝ ↦ 1 - z ^ 2) (Set.Ioo (-1 : ℝ) 1) :=
    contDiffOn_const.sub (contDiffOn_id.pow 2)
  have hsqrt := (hsub.sqrt fun z hz ↦ (one_sub_sq_pos_of_mem_Ioo hz).ne').neg
  exact hsqrt.congr fun z hz ↦ hellingerPotential_toReal_of_mem (Set.Ioo_subset_Icc_self hz)

/-- Second derivative of `hellingerPotential` on $(-1, 1)$. -/
theorem deriv2_hellingerPotential_toReal {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (fun z ↦ (hellingerPotential z).toReal)) x =
      ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))⁻¹ := by
  have h1 : deriv (fun z ↦ (hellingerPotential z).toReal) =ᶠ[𝓝 x]
      fun z ↦ z / Real.sqrt (1 - z ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_hellingerPotential_toReal hy
  have hpos := one_sub_sq_pos_of_mem_Ioo hx
  have hs_pos := Real.sqrt_pos.mpr hpos
  have hquot : HasDerivAt (fun z : ℝ ↦ z / Real.sqrt (1 - z ^ 2)) _ x :=
    (hasDerivAt_id x).fun_div ((hasDerivAt_one_sub_sq x).sqrt hpos.ne') hs_pos.ne'
  rw [h1.deriv_eq, hquot.deriv]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
  change (1 * Real.sqrt (1 - x ^ 2) - x * (-2 * x / (2 * Real.sqrt (1 - x ^ 2)))) /
      Real.sqrt (1 - x ^ 2) ^ 2 = ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))⁻¹
  field_simp [hpos.ne', hs_pos.ne']
  rw [hsq]
  ring

/-- Strict positivity of $\psi''$ for `hellingerPotential` on $(-1, 1)$. -/
theorem deriv2_hellingerPotential_pos :
    ∀ x ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (hellingerPotential z).toReal)) x := fun x hx ↦ by
  rw [interior_dom_hellingerPotential] at hx
  rw [deriv2_hellingerPotential_toReal hx]
  have hpos := one_sub_sq_pos_of_mem_Ioo hx
  exact inv_pos.mpr (mul_pos hpos (Real.sqrt_pos.mpr hpos))

/-- `hellingerPotential` is an admissible Legendre potential. -/
theorem isAdmissiblePotential_hellingerPotential : IsAdmissiblePotential hellingerPotential := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -Real.sqrt (1 - x ^ 2)) (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_const.sub (continuous_pow 2)).sqrt.neg).continuousOn
  have hgs := inGamma0_and_strictConvexOn_of_ite (Set.nonempty_Icc.mpr (by norm_num)) isClosed_Icc
    (convex_Icc (-1) 1) hcont
    (fun x ↦ ⟨fun hx ↦ hellingerPotential_apply_of_mem hx,
      fun hx ↦ hellingerPotential_apply_of_notMem hx⟩)
    dom_hellingerPotential fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [deriv2_hellingerPotential_toReal hx]
      have hpos := one_sub_sq_pos_of_mem_Ioo hx
      exact inv_pos.mpr (mul_pos hpos (Real.sqrt_pos.mpr hpos))
  refine
    { Icc_subset_dom := by
        rw [dom_hellingerPotential]
        exact Set.Icc_subset_Icc (by norm_num) le_rfl
      inGamma0 := hgs.1
      differentiableOn_interior := fun x hx ↦ by
        rw [interior_dom_hellingerPotential] at hx
        exact (hasDerivAt_hellingerPotential_toReal hx).differentiableAt.differentiableWithinAt
      tendsto_abs_deriv_frontier := fun x hx u hu hlim ↦ by
        rw [frontier_dom_hellingerPotential] at hx
        rw [interior_dom_hellingerPotential] at hu
        have hax : |x| = 1 := by rcases hx with rfl | rfl <;> norm_num
        have h1x : 1 - x ^ 2 = 0 := by rcases hx with rfl | rfl <;> norm_num
        have hlim_abs : Tendsto (fun k ↦ |u k|) atTop (𝓝 (1 : ℝ)) := by
          simpa [hax] using hlim.abs
        have hsq : Tendsto (fun k ↦ 1 - (u k) ^ 2) atTop (𝓝 (0 : ℝ)) := by
          simpa [h1x] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.pow 2)
        have hlim_sqrt0 : Tendsto (fun k ↦ Real.sqrt (1 - (u k) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
          have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
          rwa [Real.sqrt_zero] at h0
        have hlim_sqrt : Tendsto (fun k ↦ Real.sqrt (1 - (u k) ^ 2)) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_sqrt0
            (Eventually.of_forall fun k ↦ Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo (hu k)))
        have hprod := hlim_abs.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hlim_sqrt)
        refine hprod.congr fun k ↦ ?_
        change |u k| * (Real.sqrt (1 - (u k) ^ 2))⁻¹ = _
        rw [deriv_hellingerPotential_toReal (hu k), abs_div,
          abs_of_pos (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo (hu k))), div_eq_mul_inv]
      strictConvexOn_interior := hgs.2 }

/-- `hellingerPotential` belongs to Case 3 (differentiable at $0$, non-differentiable at $1$). -/
theorem isCase3_hellingerPotential : IsCase3 hellingerPotential := by
  rw [isCase3_iff, interior_dom_hellingerPotential]
  exact ⟨⟨by norm_num, zero_lt_one⟩, fun h ↦ lt_irrefl _ h.2⟩

/-- Dual mirror map $\chi(x) = \psi'(1 - x) = \frac{1 - x}{\sqrt{1 - (1 - x)^2}}$ for
`hellingerPotential` on $(0, 1)$. -/
theorem chiFun_hellingerPotential_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    chiFun hellingerPotential x = (1 - x) / Real.sqrt (1 - (1 - x) ^ 2) := by
  rw [chiFun_def]
  exact deriv_hellingerPotential_toReal ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Closed-form inverse $\chi^{-1}(y) = \frac{1}{\sqrt{1 + y^2}(\sqrt{1 + y^2} + y)}$ for
`hellingerPotential` when $y > 0$. -/
theorem chiInv_hellingerPotential_eq {y : ℝ} (hy : 0 < y) :
    chiInv hellingerPotential y =
      1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y)) := by
  set s : ℝ := Real.sqrt (1 + y ^ 2)
  have hs_sq : s ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs_gt_one : 1 < s := by
    have h1 : (1 : ℝ) < s ^ 2 := by linarith [sq_pos_of_pos hy]
    nlinarith [Real.sqrt_nonneg (1 + y ^ 2)]
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt_one
  have hden_gt_one : 1 < s * (s + y) := by nlinarith
  set x : ℝ := 1 / (s * (s + y))
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one (zero_lt_one.trans hden_gt_one),
      (div_lt_one (zero_lt_one.trans hden_gt_one)).mpr hden_gt_one⟩
  have h1mx : 1 - x = y / s := by
    dsimp only [x]
    have hsy_pos : 0 < s + y := add_pos hs_pos hy
    rw [sub_eq_iff_eq_add]
    field_simp [hs_pos.ne', hsy_pos.ne']
    nlinarith [hs_sq]
  have hchi : chiFun hellingerPotential x = y := by
    rw [chiFun_hellingerPotential_eq hx, h1mx]
    have hrad : 1 - (y / s) ^ 2 = (1 / s) ^ 2 := by field_simp [hs_pos.ne']; linarith [hs_sq]
    rw [hrad, Real.sqrt_sq (one_div_nonneg.mpr hs_pos.le)]
    field_simp [hs_pos.ne']
  conv_lhs => rw [← hchi, chiInv_def]
  exact strictAntiInv_apply (strictAntiOn_chiFun isAdmissiblePotential_hellingerPotential) hx

end HellingerPotential

/-! ### 6. Fermi--Dirac Entropy Potential (Case 4) -/

section FermiDiracPotential

/-- Fermi--Dirac entropy mirror map $\psi(x) = x \ln x + (1 - x) \ln(1 - x)$ on $[0, 1]$. -/
def fermiDiracPotential : ℝ → EReal :=
  fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then
    ((x * Real.log x + (1 - x) * Real.log (1 - x) : ℝ) : EReal) else ⊤

/-- Definitional equation for `fermiDiracPotential`. -/
theorem fermiDiracPotential_def :
    fermiDiracPotential =
      fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then
        ((x * Real.log x + (1 - x) * Real.log (1 - x) : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `fermiDiracPotential` on $[0, 1]$. -/
theorem fermiDiracPotential_apply_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fermiDiracPotential x = ((x * Real.log x + (1 - x) * Real.log (1 - x) : ℝ) : EReal) := by
  simp only [fermiDiracPotential, hx, ↓reduceIte]

/-- Evaluation of `fermiDiracPotential` outside $[0, 1]$. -/
theorem fermiDiracPotential_apply_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    fermiDiracPotential x = ⊤ := by
  simp only [fermiDiracPotential, hx, ↓reduceIte]

/-- Real representative of `fermiDiracPotential` on $[0, 1]$. -/
theorem fermiDiracPotential_toReal_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fermiDiracPotential x).toReal = x * Real.log x + (1 - x) * Real.log (1 - x) := by
  rw [fermiDiracPotential_apply_of_mem hx, EReal.toReal_coe]

/-- Effective domain membership characterization for `fermiDiracPotential`. -/
theorem fermiDiracPotential_ne_top_iff (x : ℝ) :
    fermiDiracPotential x ≠ ⊤ ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp only [fermiDiracPotential_apply_of_mem hx, ne_eq, EReal.coe_ne_top, not_false_eq_true, hx]
  · simp only [fermiDiracPotential_apply_of_notMem hx, ne_eq, not_true_eq_false, hx]

/-- Effective domain of `fermiDiracPotential` is $[0, 1]$. -/
theorem dom_fermiDiracPotential :
    {x : ℝ | fermiDiracPotential x ≠ ⊤} = Set.Icc (0 : ℝ) 1 := by
  ext x; exact fermiDiracPotential_ne_top_iff x

/-- Interior of the effective domain of `fermiDiracPotential` is $(0, 1)$. -/
theorem interior_dom_fermiDiracPotential :
    interior {x : ℝ | fermiDiracPotential x ≠ ⊤} = Set.Ioo (0 : ℝ) 1 := by
  rw [dom_fermiDiracPotential, interior_Icc]

/-- Frontier of the effective domain of `fermiDiracPotential` is $\{0, 1\}$. -/
theorem frontier_dom_fermiDiracPotential :
    frontier {x : ℝ | fermiDiracPotential x ≠ ⊤} = {(0 : ℝ), 1} := by
  rw [dom_fermiDiracPotential, frontier_Icc zero_le_one]

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  rwa [show (0 : ℝ) - 1 = -1 by ring] at h

/-- `HasDerivAt` for `fermiDiracPotential` on $(0, 1)$. -/
theorem hasDerivAt_fermiDiracPotential_toReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z ↦ (fermiDiracPotential z).toReal) (Real.log (x / (1 - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h2 := (Real.hasDerivAt_mul_log hx1).comp x (hasDerivAt_one_sub x)
  have hsum := (Real.hasDerivAt_mul_log hx0).fun_add h2
  rw [show (Real.log x + 1) + (Real.log (1 - x) + 1) * (-1) = Real.log (x / (1 - x)) by
    rw [Real.log_div hx0 hx1]; ring] at hsum
  exact hasDerivAt_congr_of_isOpen isOpen_Ioo
    (fun _ hz ↦ fermiDiracPotential_toReal_of_mem (Set.Ioo_subset_Icc_self hz)) hx hsum

/-- First derivative of `fermiDiracPotential` on $(0, 1)$: $\psi'(x) = \ln(x / (1 - x))$. -/
theorem deriv_fermiDiracPotential_toReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z ↦ (fermiDiracPotential z).toReal) x = Real.log (x / (1 - x)) :=
  (hasDerivAt_fermiDiracPotential_toReal hx).deriv

/-- `fermiDiracPotential` is $C^2$ on $\mathrm{int}(\mathrm{dom}\,\psi) = (0, 1)$. -/
theorem contDiffOn_fermiDiracPotential :
    ContDiffOn ℝ 2 (fun z ↦ (fermiDiracPotential z).toReal)
      (interior {x : ℝ | fermiDiracPotential x ≠ ⊤}) := by
  rw [interior_dom_fermiDiracPotential]
  have h1 : ContDiffOn ℝ 2 (fun z : ℝ ↦ z * Real.log z) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ hx.1.ne')
  have h2 : ContDiffOn ℝ 2 (fun z : ℝ ↦ (1 - z) * Real.log (1 - z)) (Set.Ioo (0 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).mul
      (Real.contDiffOn_log.comp (contDiffOn_const.sub contDiffOn_id)
        fun _ hx ↦ (sub_pos.mpr hx.2).ne')
  exact (h1.add h2).congr fun z hz ↦ fermiDiracPotential_toReal_of_mem (Set.Ioo_subset_Icc_self hz)

/-- Second derivative of `fermiDiracPotential` on $(0, 1)$. -/
theorem deriv2_fermiDiracPotential_toReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (fun z ↦ (fermiDiracPotential z).toReal)) x = (x * (1 - x))⁻¹ := by
  have h1 : deriv (fun z ↦ (fermiDiracPotential z).toReal) =ᶠ[𝓝 x]
      fun z ↦ Real.log z - Real.log (1 - z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [deriv_fermiDiracPotential_toReal hy, Real.log_div hy.1.ne' (sub_pos.mpr hy.2).ne']
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log z - Real.log (1 - z)) _ x :=
    (Real.hasDerivAt_log hx0).fun_sub ((hasDerivAt_one_sub x).log hx1)
  rw [h1.deriv_eq, hlog.deriv]
  field_simp [hx0, hx1]
  ring

/-- Strict positivity of $\psi''$ for `fermiDiracPotential` on $(0, 1)$. -/
theorem deriv2_fermiDiracPotential_pos :
    ∀ x ∈ interior {x : ℝ | fermiDiracPotential x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (fermiDiracPotential z).toReal)) x := fun x hx ↦ by
  rw [interior_dom_fermiDiracPotential] at hx
  rw [deriv2_fermiDiracPotential_toReal hx]
  exact inv_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))

/-- `fermiDiracPotential` is an admissible Legendre potential. -/
theorem isAdmissiblePotential_fermiDiracPotential : IsAdmissiblePotential fermiDiracPotential := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log x + (1 - x) * Real.log (1 - x))
      (Set.Icc (0 : ℝ) 1) :=
    (Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn
  have hgs := inGamma0_and_strictConvexOn_of_ite (Set.nonempty_Icc.mpr zero_le_one) isClosed_Icc
    (convex_Icc 0 1) hcont
    (fun x ↦ ⟨fun hx ↦ fermiDiracPotential_apply_of_mem hx,
      fun hx ↦ fermiDiracPotential_apply_of_notMem hx⟩)
    dom_fermiDiracPotential fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [deriv2_fermiDiracPotential_toReal hx]
      exact inv_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))
  refine
    { Icc_subset_dom := by rw [dom_fermiDiracPotential]
      inGamma0 := hgs.1
      differentiableOn_interior := fun x hx ↦ by
        rw [interior_dom_fermiDiracPotential] at hx
        exact (hasDerivAt_fermiDiracPotential_toReal hx).differentiableAt.differentiableWithinAt
      tendsto_abs_deriv_frontier := fun x hx u hu hlim ↦ by
        rw [frontier_dom_fermiDiracPotential] at hx
        rw [interior_dom_fermiDiracPotential] at hu
        have heq (k : ℕ) : |deriv (fun z ↦ (fermiDiracPotential z).toReal) (u k)| =
            |Real.log (u k) - Real.log (1 - u k)| := by
          rw [deriv_fermiDiracPotential_toReal (hu k),
            Real.log_div (hu k).1.ne' (sub_pos.mpr (hu k).2).ne']
        simp_rw [heq]
        rcases hx with rfl | rfl
        · have hu_gt : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
              (Eventually.of_forall fun k ↦ (hu k).1)
          have hlog0 : Tendsto (fun k ↦ Real.log (u k)) atTop atBot :=
            Real.tendsto_log_nhdsGT_zero.comp hu_gt
          have h1u : Tendsto (fun k ↦ 1 - u k) atTop (𝓝 (1 : ℝ)) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
          have hlog1 : Tendsto (fun k ↦ Real.log (1 - u k)) atTop (𝓝 (0 : ℝ)) := by
            have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1u
            rwa [Real.log_one] at h0
          exact tendsto_abs_atBot_atTop.comp
            ((hlog0.atBot_add hlog1.neg).congr fun k ↦ (sub_eq_add_neg _ _).symm)
        · have h1u_gt : Tendsto (fun k ↦ 1 - u k) atTop (𝓝[>] (0 : ℝ)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (Eventually.of_forall fun k ↦ sub_pos.mpr (hu k).2)
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
          have hlog0 : Tendsto (fun k ↦ Real.log (u k)) atTop (𝓝 (0 : ℝ)) := by
            have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
            rwa [Real.log_one] at h0
          have hlog1 : Tendsto (fun k ↦ Real.log (1 - u k)) atTop atBot :=
            Real.tendsto_log_nhdsGT_zero.comp h1u_gt
          exact tendsto_abs_atTop_atTop.comp
            ((hlog0.add_atTop (tendsto_neg_atTop_iff.mpr hlog1)).congr
              fun k ↦ (sub_eq_add_neg _ _).symm)
      strictConvexOn_interior := hgs.2 }

/-- `fermiDiracPotential` belongs to Case 4 (non-differentiable at both $0$ and $1$). -/
theorem isCase4_fermiDiracPotential : IsCase4 fermiDiracPotential := by
  rw [isCase4_iff, interior_dom_fermiDiracPotential]
  exact ⟨fun h ↦ lt_irrefl _ h.1, fun h ↦ lt_irrefl _ h.2⟩

/-- Dual mirror map $\varphi(x) = -\psi'(x) = \ln\bigl(\frac{1-x}{x}\bigr)$ for
`fermiDiracPotential` on $(0, 1)$. -/
theorem phiFun_fermiDiracPotential_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    phiFun fermiDiracPotential x = Real.log ((1 - x) / x) := by
  rw [phiFun_def, deriv_fermiDiracPotential_toReal hx, ← Real.log_inv, inv_div]

/-- Dual mirror map $\chi(x) = \psi'(1 - x) = \ln\bigl(\frac{1-x}{x}\bigr)$ for
`fermiDiracPotential` on $(0, 1)$. -/
theorem chiFun_fermiDiracPotential_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    chiFun fermiDiracPotential x = Real.log ((1 - x) / x) := by
  rw [chiFun_def]
  have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
  rw [deriv_fermiDiracPotential_toReal hx', sub_sub_cancel]

private lemma inv_exp_add_one_mem_Ioo_and_log (y : ℝ) :
    (Real.exp y + 1)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Real.log ((1 - (Real.exp y + 1)⁻¹) / (Real.exp y + 1)⁻¹) = y := by
  have he : 0 < Real.exp y := Real.exp_pos y
  refine ⟨⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
  have hratio : (1 - (Real.exp y + 1)⁻¹) / (Real.exp y + 1)⁻¹ = Real.exp y := by
    field_simp [(by linarith : Real.exp y + 1 ≠ 0)]; ring
  rw [hratio, Real.log_exp]

/-- Closed-form inverse $\varphi^{-1}(y) = (e^y + 1)^{-1}$ for `fermiDiracPotential`. -/
theorem phiInv_fermiDiracPotential_eq (y : ℝ) :
    phiInv fermiDiracPotential y = (Real.exp y + 1)⁻¹ := by
  obtain ⟨hx, hlog⟩ := inv_exp_add_one_mem_Ioo_and_log y
  have hphi : phiFun fermiDiracPotential (Real.exp y + 1)⁻¹ = y := by
    rw [phiFun_fermiDiracPotential_eq hx, hlog]
  conv_lhs => rw [← hphi, phiInv_def]
  exact strictAntiInv_apply (strictAntiOn_phiFun isAdmissiblePotential_fermiDiracPotential) hx

/-- Closed-form inverse $\chi^{-1}(y) = (e^y + 1)^{-1}$ for `fermiDiracPotential`. -/
theorem chiInv_fermiDiracPotential_eq (y : ℝ) :
    chiInv fermiDiracPotential y = (Real.exp y + 1)⁻¹ := by
  obtain ⟨hx, hlog⟩ := inv_exp_add_one_mem_Ioo_and_log y
  have hchi : chiFun fermiDiracPotential (Real.exp y + 1)⁻¹ = y := by
    rw [chiFun_fermiDiracPotential_eq hx, hlog]
  conv_lhs => rw [← hchi, chiInv_def]
  exact strictAntiInv_apply (strictAntiOn_chiFun isAdmissiblePotential_fermiDiracPotential) hx

end FermiDiracPotential

end Papers.arxiv_2607_11626
