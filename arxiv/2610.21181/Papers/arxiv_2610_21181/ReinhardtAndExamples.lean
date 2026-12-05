module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21181.Defs
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Adjoin.FG

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Integral.Torus.Basic
import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-!
# Reinhardt Polynomial Hulls and Cone Examples

This module formalizes Proposition 5.1 and Examples 4.4, 5.2, 5.5, 5.7, and 5.9 from
Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`), under standard Lean
axioms:

* **Proposition 5.1**: Characterization of `algHull (polyCone Γ h0) K` for compact Reinhardt
  `K ⊆ (ℂ*)ⁿ` via monomial bounds on `M_Γ` and `Log z ∈ conv(Log K) - Γ_M^∨`.
* **Example 5.2**: `S = conv{0, (1, √2)}` has trivial lattice monoid, constant `𝒫^S`, and hull
  `ℂ²`.
* **Example 4.4**: `Γ₀ = {x ∈ ℝ₊³ : x₃ ≤ x₁ + x₂ + √(x₁ x₂)}` is non-polyhedral with
  non-finitely generated `𝒫^{Γ₀}`, `e₁, e₂ ∈ G_{Γ₀}`, and `Γ₀`-convex certificate sets
  `K_{r,s}`.
* **Example 5.5**: `Γ_π = {x ∈ ℝ₊ⁿ : π √(x₂² + ⋯ + xₙ²) ≤ x₁}` (`n ≥ 2`) satisfies `(A1)`--`(A2)`.
* **Example 5.7**: `Γ = {x ∈ ℝ₊³ : 2 x₂ ≤ x₁ ≤ 3 x₂, x₃ ≤ √(x₁ x₂)}` avoids `e₁, e₂, e₃`.
* **Example 5.9**: `S = {x ∈ ℝ₊² : x₁ ≤ 1, x₂ ≤ x₁(1 - x₁)}` generates a non-closed cone.

## Main declarations

* `Papers.arxiv_2610_21181.logMap`, `Papers.arxiv_2610_21181.supportFunction`,
  `Papers.arxiv_2610_21181.latticeClosedCone`, `Papers.arxiv_2610_21181.dualCone`,
  `Papers.arxiv_2610_21181.dualCone_dualCone_eq`,
  `Papers.arxiv_2610_21181.reinhardt_algHull_tfae`: Proposition 5.1 on
  canonical `Complex.IsReinhardt`.
* `Papers.arxiv_2610_21181.irrationalRaySet`, `Papers.arxiv_2610_21181.irrationalRayCone`,
  `Papers.arxiv_2610_21181.coneMonoid_irrationalRayCone_eq_bot`,
  `Papers.arxiv_2610_21181.polyCone_irrationalRayCone_eq_bot`,
  `Papers.arxiv_2610_21181.algHull_irrationalRayCone_unitTorus2`,
  `Papers.arxiv_2610_21181.latticeClosedCone_irrationalRayCone_eq_bot`,
  `Papers.arxiv_2610_21181.dualCone_irrationalRayCone_eq`: Example 5.2.
* `Papers.arxiv_2610_21181.certificateCone`, `Papers.arxiv_2610_21181.IsPolyhedralCone`,
  `Papers.arxiv_2610_21181.not_isPolyhedralCone_certificateCone`,
  `Papers.arxiv_2610_21181.not_fg_polyCone_certificateCone`,
  `Papers.arxiv_2610_21181.certificateK`, `Papers.arxiv_2610_21181.isCompact_certificateK`,
  `Papers.arxiv_2610_21181.certificateK_norm_bound`: Example 4.4.
* `Papers.arxiv_2610_21181.piCone`, `Papers.arxiv_2610_21181.piCone_anchor_strict`: cone and
  Lindemann strictness for Example 5.5.
* `Papers.arxiv_2610_21181.blockCone`, `Papers.arxiv_2610_21181.single_notMem_blockCone`,
  `Papers.arxiv_2610_21181.blockCone_lattice_witnesses`: cone for Example 5.7.
* `Papers.arxiv_2610_21181.nonclosedRaySet`,
  `Papers.arxiv_2610_21181.coneOfSet_nonclosedRaySet`,
  `Papers.arxiv_2610_21181.not_isClosed_coneOfSet_nonclosedRaySet`,
  `Papers.arxiv_2610_21181.not_fg_polySet_nonclosedRaySet`: Example 5.9.

## Source correspondence

* Section 4: `certificateCone`, `IsPolyhedralCone`,
  `not_isPolyhedralCone_certificateCone`, `not_fg_polyCone_certificateCone`,
  `e0_mem_goodExponentsCone_certificateCone`, `e1_mem_goodExponentsCone_certificateCone`,
  `certificateK`, `isCompact_certificateK`, `certificateK_meets_hyperplanes_and_avoids_axis`,
  `certificateK_norm_bound`.
* Section 5: `reinhardt_algHull_tfae`,
  `coneMonoid_irrationalRayCone_eq_bot`, `polyCone_irrationalRayCone_eq_bot`,
  `algHull_irrationalRayCone_unitTorus2`, `latticeClosedCone_irrationalRayCone_eq_bot`,
  `dualCone_irrationalRayCone_eq`, `piCone`, `piCone_anchor_strict`, `blockCone`,
  `single_notMem_blockCone`, `blockCone_lattice_witnesses`, `nonclosedRaySet`,
  `coneOfSet_nonclosedRaySet`, `not_isClosed_coneOfSet_nonclosedRaySet`,
  `not_fg_polySet_nonclosedRaySet`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric MvPolynomial Real Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Section 1: Reinhardt Sets, Dual Cones, and Proposition 5.1 -/

section Reinhardt

variable {n : ℕ}

/-- The coordinatewise logarithmic map `Log : ℂⁿ → ℝⁿ`, `z ↦ (log ‖z₁‖, …, log ‖zₙ‖)`. -/
noncomputable def logMap (z : Fin n → ℂ) : Fin n → ℝ := fun j ↦ Real.log ‖z j‖

@[simp] theorem logMap_apply (z : Fin n → ℂ) (j : Fin n) : logMap z j = Real.log ‖z j‖ := rfl

/-- The support function `h_A(s) = sup_{a ∈ A} ⟨s, a⟩` of a subset `A ⊆ ℝⁿ`. -/
noncomputable def supportFunction (A : Set (Fin n → ℝ)) (s : Fin n → ℝ) : ℝ :=
  sSup ((fun a ↦ ∑ j, s j * a j) '' A)

/-- Definitional unfolding of `supportFunction`. -/
theorem supportFunction_def (A : Set (Fin n → ℝ)) (s : Fin n → ℝ) :
    supportFunction A s = sSup ((fun a ↦ ∑ j, s j * a j) '' A) := rfl

/-- The closed convex cone `Γ_M = cl(cone(M_Γ))` generated by the lattice exponent monoid `M_Γ`. -/
noncomputable def latticeClosedCone (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    Set (Fin n → ℝ) :=
  closure ((ConvexCone.hull ℝ (toRealVec '' (coneMonoid Γ h0 : Set (Fin n →₀ ℕ)))) :
    Set (Fin n → ℝ))

/-- The dual cone `C^∨ = {v ∈ ℝⁿ : ∀ s ∈ C, 0 ≤ ⟨v, s⟩}` of a subset `C ⊆ ℝⁿ`. -/
def dualCone (C : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := {v | ∀ s ∈ C, 0 ≤ ∑ j, v j * s j}

@[simp] theorem mem_dualCone_iff {C : Set (Fin n → ℝ)} {v : Fin n → ℝ} :
    v ∈ dualCone C ↔ ∀ s ∈ C, 0 ≤ ∑ j, v j * s j := Iff.rfl

/-- The dual cone `dualCone C` is closed in `ℝⁿ`. -/
theorem isClosed_dualCone (C : Set (Fin n → ℝ)) : IsClosed (dualCone C) := by
  rw [show dualCone C = ⋂ (s : C), {v : Fin n → ℝ | 0 ≤ ∑ j, v j * s.1 j} by ext v; simp]
  exact isClosed_iInter fun s ↦ isClosed_le continuous_const (by fun_prop)

/-- The dual cone `dualCone C` is convex in `ℝⁿ`. -/
theorem convex_dualCone (C : Set (Fin n → ℝ)) : Convex ℝ (dualCone C) := by
  intro u hu v hv a b ha hb _ s hs
  rw [show ∑ j, (a • u + b • v) j * s j = a * (∑ j, u j * s j) + b * (∑ j, v j * s j) by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]]
  exact add_nonneg (mul_nonneg ha (hu s hs)) (mul_nonneg hb (hv s hs))

/-- Zero lies in `dualCone C`. -/
theorem zero_mem_dualCone (C : Set (Fin n → ℝ)) : (0 : Fin n → ℝ) ∈ dualCone C := fun _ _ ↦ by simp

/-- `dualCone C` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualCone {C : Set (Fin n → ℝ)} {v : Fin n → ℝ} (hv : v ∈ dualCone C)
    {t : ℝ} (ht : 0 ≤ t) : t • v ∈ dualCone C := fun s hs ↦ by
  rw [show ∑ j, (t • v) j * s j = t * ∑ j, v j * s j by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]]
  exact mul_nonneg ht (hv s hs)

private lemma linearMap_eq_sum (f : (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    f w = ∑ j, f (Pi.single j 1) * w j := by
  have hw : w = ∑ j, w j • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hw]; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Bipolar theorem in `ℝⁿ`: for a nonempty closed convex cone `C`, `C^{∨∨} = C`. -/
theorem dualCone_dualCone_eq {C : Set (Fin n → ℝ)} (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (hC0 : (0 : Fin n → ℝ) ∈ C) (hCsmul : ∀ (t : ℝ) {x : Fin n → ℝ}, 0 ≤ t → x ∈ C → t • x ∈ C) :
    dualCone (dualCone C) = C := by
  refine subset_antisymm (fun s hs ↦ by_contra fun hsC ↦ ?_) (fun s hs v hv ↦ ?_)
  · obtain ⟨f, u, hfs, hfu⟩ := geometric_hahn_banach_point_closed hCconv hCclosed hsC
    let v : Fin n → ℝ := fun j ↦ f (Pi.single j 1)
    have hu0 : u < 0 := by simpa using hfu 0 hC0
    have hv : v ∈ dualCone C := by
      intro x hx; by_contra hneg; push Not at hneg
      set t : ℝ := (|u| + 1) / (-(∑ j, v j * x j))
      have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have htx := hfu (t • x) (hCsmul t ht hx)
      rw [linearMap_eq_sum, show ∑ j, v j * (t • x) j = t * ∑ j, v j * x j by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]] at htx
      have hval : t * ∑ j, v j * x j = -(|u| + 1) := by
        dsimp [t]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
      linarith [neg_abs_le u]
    have hvs : 0 ≤ ∑ j, v j * s j := by simpa only [mul_comm] using hs v hv
    rw [linearMap_eq_sum] at hfs; linarith
  · rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (s j) (v j)]; exact hv s hs

private lemma dualCone_dualCone_latticeClosedCone_eq (Γ : ConvexCone ℝ (Fin n → ℝ))
    (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    dualCone (dualCone (latticeClosedCone Γ h0)) = latticeClosedCone Γ h0 := by
  let Kcone := ConvexCone.hull ℝ (toRealVec '' (coneMonoid Γ h0 : Set (Fin n →₀ ℕ)))
  have hmem0 : (0 : Fin n → ℝ) ∈ latticeClosedCone Γ h0 :=
    subset_closure (ConvexCone.subset_hull ⟨0, (coneMonoid Γ h0).zero_mem, by simp⟩)
  refine dualCone_dualCone_eq Kcone.convex.closure isClosed_closure hmem0 fun t y ht hy ↦ ?_
  rcases ht.eq_or_lt with rfl | htpos
  · simpa using hmem0
  · refine ((image_closure_subset_closure_image (continuous_const_smul t)).trans
      (isClosed_closure.closure_subset_iff.2 ?_)) ⟨y, hy, rfl⟩
    rintro _ ⟨w, hw, rfl⟩; exact subset_closure (Kcone.smul_mem htpos hw)

private lemma isClosed_add_of_isCompact {K Q : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hQ : IsClosed Q) : IsClosed (K + Q) := by
  rw [← isSeqClosed_iff_isClosed]; intro u w hu hlim
  choose y hy v hv huv using fun m ↦ Set.mem_add.1 (hu m)
  obtain ⟨y₀, hy₀, φ, hφ_mono, hy_lim⟩ := hK.tendsto_subseq hy
  have hv_lim : Tendsto (v ∘ φ) atTop (𝓝 (w - y₀)) := by
    rw [show (v ∘ φ) = fun m ↦ u (φ m) - y (φ m) from funext fun m ↦ eq_sub_of_add_eq' (huv (φ m))]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub hy_lim
  exact ⟨y₀, hy₀, w - y₀, hQ.mem_of_tendsto hv_lim (Eventually.of_forall fun m ↦ hv (φ m)),
    add_sub_cancel y₀ w⟩

private lemma eval_monomial_one (w : Fin n → ℂ) (α : Fin n →₀ ℕ) :
    eval w (monomial α (1 : ℂ)) = ∏ j, w j ^ α j := by
  rw [eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

private lemma continuousOn_logMap_of_ne_zero {K : Set (Fin n → ℂ)}
    (hKtorus : ∀ z ∈ K, ∀ j, z j ≠ 0) : ContinuousOn logMap K :=
  continuousOn_pi.2 fun j ↦
    (continuous_norm.comp (continuous_apply j)).continuousOn.log fun z hz ↦
      norm_ne_zero_iff.2 (hKtorus z hz j)

private lemma norm_eval_monomial_one_eq_exp {w : Fin n → ℂ} (hw : ∀ j, w j ≠ 0)
    (α : Fin n →₀ ℕ) :
    ‖eval w (monomial α (1 : ℂ))‖ = Real.exp (∑ j, toRealVec α j * logMap w j) := by
  rw [eval_monomial_one, norm_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_pow, toRealVec_apply, logMap_apply, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (norm_pos_iff.2 (hw j)), mul_comm]

private lemma supportFunction_le_of_forall_le {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    {s : Fin n → ℝ} {b : ℝ} (hb : ∀ a ∈ A, ∑ j, s j * a j ≤ b) : supportFunction A s ≤ b :=
  csSup_le (hAne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hb a ha)

private lemma le_supportFunction_of_mem {A : Set (Fin n → ℝ)} (hAcmp : IsCompact A)
    {s a : Fin n → ℝ} (ha : a ∈ A) : ∑ j, s j * a j ≤ supportFunction A s :=
  le_csSup (hAcmp.image (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ∑ j, s j * y j)).bddAbove
    ⟨a, ha, rfl⟩

private lemma exists_mem_eq_supportFunction {A : Set (Fin n → ℝ)} (hAcmp : IsCompact A)
    (hAne : A.Nonempty) (s : Fin n → ℝ) : ∃ a ∈ A, ∑ j, s j * a j = supportFunction A s := by
  obtain ⟨a, ha, hmax⟩ := hAcmp.exists_isMaxOn hAne
    (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ∑ j, s j * y j).continuousOn
  exact ⟨a, ha, le_antisymm (le_supportFunction_of_mem hAcmp ha)
    (supportFunction_le_of_forall_le hAne fun _ hy ↦ hmax hy)⟩

private lemma supportFunction_smul_nonneg {A : Set (Fin n → ℝ)} (hAcmp : IsCompact A)
    (hAne : A.Nonempty) {c : ℝ} (hc : 0 ≤ c) (s : Fin n → ℝ) :
    supportFunction A (c • s) = c * supportFunction A s := by
  obtain ⟨a₁, ha₁, hmax₁⟩ := exists_mem_eq_supportFunction hAcmp hAne (c • s)
  obtain ⟨a₂, ha₂, hmax₂⟩ := exists_mem_eq_supportFunction hAcmp hAne s
  have hsmul (a : Fin n → ℝ) : ∑ j, (c • s) j * a j = c * ∑ j, s j * a j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  refine le_antisymm ?_ ?_
  · rw [← hmax₁, ← hmax₂, hsmul]
    exact mul_le_mul_of_nonneg_left ((le_supportFunction_of_mem hAcmp ha₁).trans hmax₂.symm.le) hc
  · rw [← hmax₂, ← hsmul]; exact le_supportFunction_of_mem hAcmp ha₂

private lemma continuous_supportFunction {A : Set (Fin n → ℝ)} (hAcmp : IsCompact A)
    (hAne : A.Nonempty) : Continuous (supportFunction A) := by
  obtain ⟨M, hM⟩ := hAcmp.isBounded.exists_pos_norm_le
  have hMpos : 0 < M := hM.1; have hden : 0 < (n : ℝ) * M + 1 := by positivity
  refine Metric.continuous_iff.2 fun s ε hε ↦
    ⟨ε / ((n : ℝ) * M + 1), div_pos hε hden, fun s' hs' ↦ ?_⟩
  have hdiff (u v : Fin n → ℝ) :
      supportFunction A u - supportFunction A v ≤ (n : ℝ) * M * dist u v := by
    obtain ⟨a, ha, hmax⟩ := exists_mem_eq_supportFunction hAcmp hAne u; rw [← hmax]
    calc ∑ j, u j * a j - supportFunction A v
        ≤ ∑ j, u j * a j - ∑ j, v j * a j :=
          sub_le_sub_left (le_supportFunction_of_mem hAcmp (s := v) ha) _
      _ = ∑ j, (u j - v j) * a j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ‖∑ j, (u j - v j) * a j‖ := Real.le_norm_self _
      _ ≤ ∑ j : Fin n, ‖(u j - v j) * a j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, dist u v * M := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, ← dist_eq_norm]
          exact mul_le_mul (dist_le_pi_dist u v j) ((norm_le_pi_norm a j).trans (hM.2 a ha))
            (norm_nonneg _) dist_nonneg
      _ = (n : ℝ) * M * dist u v := by simp [mul_comm, mul_left_comm, mul_assoc]
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 := hdiff s' s; have h2 := hdiff s s'; rw [dist_comm] at h2
  have hlt2 : dist s' s * ((n : ℝ) * M + 1) < ε := (lt_div_iff₀ hden).1 hs'
  have hd0 : 0 ≤ dist s' s := dist_nonneg
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every point of `closure (ConvexCone.hull ℝ (toRealVec '' M))` is arbitrarily close to
`(b : ℝ)⁻¹ • toRealVec γ` for some `γ ∈ M` and integer `b ≥ 1`. -/
private lemma mem_closure_convexCone_toRealVec_iff_rational {M : AddSubmonoid (Fin n →₀ ℕ)}
    {s : Fin n → ℝ} :
    s ∈ closure ((ConvexCone.hull ℝ (toRealVec '' (M : Set (Fin n →₀ ℕ)))) : Set (Fin n → ℝ)) ↔
      ∀ ε > 0, ∃ (γ : Fin n →₀ ℕ) (b : ℕ), γ ∈ M ∧ 1 ≤ b ∧
        dist ((b : ℝ)⁻¹ • toRealVec γ) s < ε := by
  let Kcone : ConvexCone ℝ (Fin n → ℝ) := ConvexCone.hull ℝ (toRealVec '' (M : Set (Fin n →₀ ℕ)))
  let Qset : Set (Fin n → ℝ) :=
    {y | ∃ (γ : Fin n →₀ ℕ) (b : ℕ), γ ∈ M ∧ 1 ≤ b ∧ y = (b : ℝ)⁻¹ • toRealVec γ}
  have hQsub : Qset ⊆ (Kcone : Set (Fin n → ℝ)) := by
    rintro _ ⟨γ, b, hγ, hb, rfl⟩
    exact Kcone.smul_mem (inv_pos.2 (Nat.cast_pos.2 hb)) (ConvexCone.subset_hull ⟨γ, hγ, rfl⟩)
  let Qcone : ConvexCone ℝ (Fin n → ℝ) :=
    { carrier := closure Qset
      smul_mem' := fun c hc y hy ↦ by
        have hsub : (fun q : ℚ ↦ (q : ℝ) • y) '' {q : ℚ | 0 < q} ⊆ closure Qset := by
          rintro _ ⟨q, hq, rfl⟩; rw [Metric.mem_closure_iff] at hy ⊢; intro ε hε
          obtain ⟨_, ⟨γ, b, hγ, hb, rfl⟩, hwy⟩ := hy (ε / (q : ℝ)) (div_pos hε (Rat.cast_pos.2 hq))
          refine ⟨((q.den * b : ℕ) : ℝ)⁻¹ • toRealVec (q.num.natAbs • γ),
            ⟨q.num.natAbs • γ, q.den * b, M.nsmul_mem hγ _, Nat.mul_pos q.pos hb, rfl⟩, ?_⟩
          have hnum : (q.num : ℝ) = ((q.num.natAbs : ℕ) : ℝ) := by
            have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq.le)
            conv_lhs => rw [← h1]
            simp
          have hq_eq : (q : ℝ) = ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) := by
            rw [Rat.cast_def, hnum]
          rw [show ((q.den * b : ℕ) : ℝ)⁻¹ • toRealVec (q.num.natAbs • γ) =
              (q : ℝ) • ((b : ℝ)⁻¹ • toRealVec γ) by
            rw [toRealVec_nsmul, smul_smul, smul_smul, hq_eq, Nat.cast_mul, mul_inv]; congr 1; ring,
            dist_smul₀, Real.norm_of_nonneg (Rat.cast_pos.2 hq).le]
          exact (mul_lt_mul_of_pos_left hwy (Rat.cast_pos.2 hq)).trans_eq
            (mul_div_cancel₀ _ (Rat.cast_pos.2 hq).ne')
        have hcl_q : c ∈ closure ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | 0 < q}) := by
          rw [Metric.mem_closure_iff]; intro ε hε
          obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn
            (show max 0 (c - ε) < c from max_lt hc (sub_lt_self c hε))
          refine ⟨(q : ℝ), ⟨q, Rat.cast_pos.1 ((le_max_left 0 (c - ε)).trans_lt hq0), rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hqc.le)]; linarith [(max_lt_iff.1 hq0).2]
        have hsub' : (fun r : ℝ ↦ r • y) '' ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | 0 < q}) ⊆
            closure Qset := by
          rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hsub ⟨q, hq, rfl⟩
        exact (image_closure_subset_closure_image (continuous_id.smul continuous_const)).trans
          (isClosed_closure.closure_subset_iff.2 hsub') ⟨c, hcl_q, rfl⟩
      add_mem' := fun x hx y hy ↦ by
        rw [Metric.mem_closure_iff] at hx hy ⊢; intro ε hε
        obtain ⟨w₁, ⟨γ₁, b₁, hγ₁, hb₁, rfl⟩, hw₁⟩ := hx (ε / 2) (half_pos hε)
        obtain ⟨w₂, ⟨γ₂, b₂, hγ₂, hb₂, rfl⟩, hw₂⟩ := hy (ε / 2) (half_pos hε)
        refine ⟨((b₁ * b₂ : ℕ) : ℝ)⁻¹ • toRealVec (b₂ • γ₁ + b₁ • γ₂),
          ⟨b₂ • γ₁ + b₁ • γ₂, b₁ * b₂, M.add_mem (M.nsmul_mem hγ₁ _) (M.nsmul_mem hγ₂ _),
            Nat.mul_pos hb₁ hb₂, rfl⟩, ?_⟩
        rw [show ((b₁ * b₂ : ℕ) : ℝ)⁻¹ • toRealVec (b₂ • γ₁ + b₁ • γ₂) =
            (b₁ : ℝ)⁻¹ • toRealVec γ₁ + (b₂ : ℝ)⁻¹ • toRealVec γ₂ by
          rw [toRealVec_add, toRealVec_nsmul, toRealVec_nsmul, smul_add, smul_smul, smul_smul,
            Nat.cast_mul, mul_inv]
          congr 2 <;> field_simp [Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hb₁),
            Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hb₂)]]
        exact (dist_add_add_le _ _ _ _).trans_lt (by linarith) }
  have hKsub : (Kcone : Set (Fin n → ℝ)) ⊆ closure Qset :=
    ConvexCone.hull_min (R := ℝ) (M := Fin n → ℝ) (C := Qcone)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact subset_closure ⟨γ, (1 : ℕ), hγ, le_rfl, by simp⟩)
  constructor
  · intro hs ε hε
    obtain ⟨y, ⟨γ, b, hγ, hb, rfl⟩, hy⟩ :=
      (Metric.mem_closure_iff.1 ((isClosed_closure.closure_subset_iff.2 hKsub) hs)) ε hε
    exact ⟨γ, b, hγ, hb, by rwa [dist_comm]⟩
  · intro hall; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨γ, b, hγ, hb, hdist⟩ := hall ε hε
    exact ⟨(b : ℝ)⁻¹ • toRealVec γ, hQsub ⟨γ, b, hγ, hb, rfl⟩, by rwa [dist_comm]⟩

/-- Cauchy coefficient bound for a polynomial on a compact Reinhardt subset of `(ℂ*)ⁿ`. -/
private lemma norm_coeff_mul_norm_monomial_le_of_isReinhardt {K : Set (Fin n → ℂ)}
    (hKrein : Complex.IsReinhardt K) (hKtorus : ∀ z ∈ K, ∀ j, z j ≠ 0)
    {q : MvPolynomial (Fin n) ℂ} {c : ℝ} (hc : ∀ u ∈ K, ‖eval u q‖ ≤ c)
    (w : Fin n → ℂ) (hw : w ∈ K) (α : Fin n →₀ ℕ) :
    ‖q.coeff α‖ * ‖eval w (monomial α (1 : ℂ))‖ ≤ c := by
  let R : Fin n → ℝ := fun j ↦ ‖w j‖
  have hR : ∀ j, 0 < R j := fun j ↦ norm_pos_iff.2 (hKtorus w hw j)
  have hsphere_mem : ∀ u ∈ univ.pi (fun j ↦ sphere (0 : ℂ) (R j)), u ∈ K := fun u hu ↦
    (Complex.isReinhardt_iff.1 hKrein) hw fun j ↦ by simpa [R] using hu j trivial
  have hcoeff : ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) *
      (∯ u in T(0, R), (∏ j, (u j - (0 : Fin n → ℂ) j) ^ (α j + 1))⁻¹ • eval u q) =
      q.coeff α := by
    have hintegrand : (fun u : Fin n → ℂ ↦
        (∏ j, (u j - (0 : Fin n → ℂ) j) ^ (α j + 1))⁻¹ • eval u q) =
        fun u : Fin n → ℂ ↦ ∑ β ∈ q.support, (∏ j, u j ^ β j / u j ^ (α j + 1)) * q.coeff β := by
      ext u; simp only [Pi.zero_apply, sub_zero, smul_eq_mul]
      conv_lhs => rw [q.as_sum]; rw [eval_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ ↦ pow_zero _), mul_left_comm, mul_comm (q.coeff β)]
        congr 1
        simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
    rw [hintegrand]
    have hint (β : Fin n →₀ ℕ) :
        TorusIntegrable (fun u : Fin n → ℂ ↦
          (∏ j, u j ^ β j / u j ^ (α j + 1)) * q.coeff β) 0 R := by
      refine Continuous.integrableOn_Icc (Continuous.mul ?_ continuous_const)
      refine continuous_finsetProd _ fun j _ ↦ Continuous.div ?_ ?_ fun θ ↦ ?_
      exacts [by fun_prop [torusMap], by fun_prop [torusMap],
        by simp [torusMap, (hR j).ne', Complex.exp_ne_zero]]
    rw [TauCeti.torusIntegral_finsetSum q.support (fun β _ ↦ hint β)]
    simp_rw [← smul_eq_mul, TauCeti.torusIntegral_smul_const,
      TauCeti.torusIntegral_prod_pow_div_pow (fun j ↦ α j) _ hR]
    by_cases hα : α ∈ q.support
    · rw [Finset.sum_eq_single α]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        simp [← mul_assoc, ← mul_pow]
      · intro β _ hβα; simp [show (fun j ↦ β j) ≠ (fun j ↦ α j) from fun h ↦ hβα (DFunLike.ext' h)]
      · intro hnot; exact (hnot hα).elim
    · rw [Finset.sum_eq_zero]
      · simp [notMem_support_iff.1 hα]
      · intro β hβ
        simp [show (fun j ↦ β j) ≠ (fun j ↦ α j) from fun h ↦ hα (DFunLike.ext' h ▸ hβ)]
  have hbound := TauCeti.norm_torusIntegral_cauchyCoeff_le (f := fun u ↦ eval u q)
    (c := 0) hR (fun u hu ↦ hc u (hsphere_mem u hu)) (fun j ↦ α j)
  rw [smul_eq_mul, hcoeff] at hbound
  rw [eval_monomial_one, norm_prod]; simp only [norm_pow, R] at hbound ⊢
  calc ‖q.coeff α‖ * ∏ j, ‖w j‖ ^ α j
      ≤ (c * ∏ j, ‖w j‖⁻¹ ^ α j) * ∏ j, ‖w j‖ ^ α j :=
        mul_le_mul_of_nonneg_right hbound
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _)
    _ = c * ∏ j : Fin n, (‖w j‖⁻¹ ^ α j * ‖w j‖ ^ α j) := by rw [mul_assoc, Finset.prod_mul_distrib]
    _ = c := by
        rw [Finset.prod_eq_one fun j _ ↦ by rw [← mul_pow, inv_mul_cancel₀ (hR j).ne', one_pow],
          mul_one]

/-- Support cardinality bound for powers of a multivariate polynomial:
`#(p^k).support ≤ (k + 1)^(#p.support)`. -/
private lemma card_support_pow_le (p : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    (p ^ k).support.card ≤ (k + 1) ^ p.support.card := by
  classical
  let box (m : ℕ) : Finset (p.support → ℕ) := Fintype.piFinset fun _ ↦ Finset.Iic m
  let φ (f : p.support → ℕ) : Fin n →₀ ℕ := ∑ α : p.support, f α • α.1
  have hsub : ∀ m : ℕ, (p ^ m).support ⊆ (box m).image φ := by
    intro m; induction m with
    | zero =>
      intro γ hγ; rw [pow_zero, support_one, Finset.mem_singleton] at hγ; subst hγ
      exact Finset.mem_image.2 ⟨fun _ ↦ 0, by simp [box], by simp [φ]⟩
    | succ m ih =>
      intro γ hγ; rw [pow_succ'] at hγ
      obtain ⟨β, hβ, δ, hδ, rfl⟩ := Finset.mem_add.1 (support_mul p (p ^ m) hγ)
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (ih hδ)
      let f' : p.support → ℕ := fun α ↦ f α + if α.1 = β then 1 else 0
      refine Finset.mem_image.2 ⟨f', ?_, ?_⟩
      · simp only [box, Fintype.mem_piFinset, Finset.mem_Iic] at hf ⊢
        intro α; have := hf α; dsimp [f']; split_ifs <;> omega
      · dsimp [φ, f']; simp only [add_smul, Finset.sum_add_distrib]; rw [add_comm]; congr 1
        rw [Finset.sum_eq_single ⟨β, hβ⟩]
        · simp
        · intro α _ hne; have hne' : α.1 ≠ β := fun h ↦ hne (Subtype.ext h); simp [hne']
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  calc (p ^ k).support.card ≤ ((box k).image φ).card := Finset.card_le_card (hsub k)
    _ ≤ (box k).card := Finset.card_image_le
    _ = (k + 1) ^ p.support.card := by simp [box, Nat.card_Iic]

private lemma tendsto_rpow_pow_inv_mul_const (N : ℕ) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ N) ^ ((1 : ℝ) / k) * c) atTop (𝓝 c) := by
  have hsqrt_top : Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun B ↦ eventually_atTop.2 ⟨Nat.ceil (max B 0 ^ 2), fun k hk ↦ ?_⟩
    have h1 : max B 0 ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
    calc B ≤ max B 0 := le_max_left _ _
      _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt h1
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (k + 1 : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hsqrt_top)
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hlog_le : Real.log (k + 1 : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by
      have hsq : Real.log (k + 1 : ℝ) = 2 * Real.log (Real.sqrt (k + 1 : ℝ)) := by
        have h2 : (2 : ℝ) * Real.log (Real.sqrt (k + 1 : ℝ)) =
            Real.log ((Real.sqrt (k + 1 : ℝ)) ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
        rw [h2, Real.sq_sqrt (by positivity)]
      have hsqrt_le : Real.sqrt (k + 1 : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        calc Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (4 * (k : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
          _ = 2 * Real.sqrt (k : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < k + 1))]
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hkpos.le)]
    calc Real.log (k + 1 : ℝ) / (k : ℝ) ≤ (4 * Real.sqrt (k : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hkpos.le
      _ = 4 / Real.sqrt (k : ℝ) := by
          rw [div_eq_div_iff hkpos.ne' (Real.sqrt_pos.2 hkpos).ne', mul_assoc,
            Real.mul_self_sqrt hkpos.le]
  have hbase : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) ^ ((1 : ℝ) / k)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (Real.log (k + 1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
    refine hexp.congr fun k ↦ ?_
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), div_eq_mul_inv,
      one_div, mul_comm]
  have hpowN : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ N) ^ ((1 : ℝ) / k)) atTop (𝓝 1) := by
    simpa using (hbase.pow N).congr fun k ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), one_div, mul_comm]
  simpa using hpowN.mul_const c

/-- **Proposition 5.1**: For a convex cone `Γ ⊆ ℝ₊ⁿ` with `0 ∈ Γ`, a
compact Reinhardt subset `K ⊆ (ℂ*)ⁿ` with `A = Log K`, and `z ∈ (ℂ*)ⁿ`, the following are
equivalent:
1. `z ∈ K̂^Γ`;
2. `|z^α| ≤ ‖z^α‖_K` for all `α ∈ M_Γ`;
3. `Log z ∈ conv(Log K) - Γ_M^∨`. -/
theorem reinhardt_algHull_tfae {Γ : ConvexCone ℝ (Fin n → ℝ)} (h0 : (0 : Fin n → ℝ) ∈ Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKrein : Complex.IsReinhardt K)
    (hKtorus : ∀ z ∈ K, ∀ j, z j ≠ 0) {z : Fin n → ℂ} (hztorus : ∀ j, z j ≠ 0) :
    [z ∈ algHull (polyCone Γ h0) K,
     ∀ α ∈ coneMonoid Γ h0, ∀ c : ℝ,
       (∀ w ∈ K, ‖eval w (monomial α 1)‖ ≤ c) → ‖eval z (monomial α 1)‖ ≤ c,
     logMap z ∈ convexHull ℝ (logMap '' K) - dualCone (latticeClosedCone Γ h0)].TFAE := by
  tfae_have 1 → 2 := fun hz α hα c hc ↦
    hz (monomial α 1) (monomial_mem_polyCone hα 1) c hc
  tfae_have 2 → 1 := by
    intro h2 p hp c hc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exfalso; have h0le := h2 0 (coneMonoid Γ h0).zero_mem 0 (by simp); simp at h0le; linarith
    · obtain ⟨w₀, hw₀⟩ := hKne
      have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc w₀ hw₀)
      obtain ⟨N, hN⟩ : ∃ N, p.support.card = N := ⟨_, rfl⟩
      have hpow_bound : ∀ k : ℕ, 1 ≤ k → ‖eval z p‖ ^ k ≤ (k + 1 : ℝ) ^ N * c ^ k := by
        intro k hk
        have hpk_mem : p ^ k ∈ polyCone Γ h0 := Subalgebra.pow_mem _ hp k
        have hpk_K : ∀ u ∈ K, ‖eval u (p ^ k)‖ ≤ c ^ k := fun u hu ↦ by
          rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc u hu) k
        have hterm : ∀ α ∈ (p ^ k).support,
            ‖(p ^ k).coeff α‖ * ‖eval z (monomial α (1 : ℂ))‖ ≤ c ^ k := by
          intro α hα
          have hαM : α ∈ coneMonoid Γ h0 := (mem_polyCone_iff.1 hpk_mem) α hα
          rcases (norm_nonneg ((p ^ k).coeff α)).eq_or_lt with h0c | hposc
          · rw [← h0c, zero_mul]; exact pow_nonneg hc0 k
          · have hmono_K : ∀ w ∈ K,
                ‖eval w (monomial α (1 : ℂ))‖ ≤ c ^ k / ‖(p ^ k).coeff α‖ := fun w hw ↦ by
              rw [le_div_iff₀' hposc]
              exact norm_coeff_mul_norm_monomial_le_of_isReinhardt hKrein hKtorus hpk_K w hw α
            have hmono_z := h2 α hαM (c ^ k / ‖(p ^ k).coeff α‖) hmono_K
            rwa [le_div_iff₀' hposc] at hmono_z
        calc
          ‖eval z p‖ ^ k = ‖eval z (p ^ k)‖ := by rw [map_pow, norm_pow]
          _ = ‖∑ α ∈ (p ^ k).support, eval z (monomial α ((p ^ k).coeff α))‖ := by
              conv_lhs => rw [(p ^ k).as_sum, eval_sum]
          _ ≤ ∑ α ∈ (p ^ k).support, ‖eval z (monomial α ((p ^ k).coeff α))‖ :=
              norm_sum_le _ _
          _ = ∑ α ∈ (p ^ k).support, ‖(p ^ k).coeff α‖ * ‖eval z (monomial α (1 : ℂ))‖ := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [eval_monomial, eval_monomial_one, Finsupp.prod_of_support_subset _
                (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), norm_mul, mul_comm]
          _ ≤ ∑ _ ∈ (p ^ k).support, c ^ k := Finset.sum_le_sum hterm
          _ = ((p ^ k).support.card : ℝ) * c ^ k := by simp
          _ ≤ ((k + 1 : ℝ) ^ N) * c ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc0 k)
              rw [← hN]; exact_mod_cast card_support_pow_le p k
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_rpow_pow_inv_mul_const N c)
        (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      calc
        ‖eval z p‖ = (‖eval z p‖ ^ (k : ℝ)) ^ ((1 : ℝ) / k) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hkpos.ne', Real.rpow_one]
        _ = (‖eval z p‖ ^ k) ^ ((1 : ℝ) / k) := by rw [Real.rpow_natCast]
        _ ≤ ((k + 1 : ℝ) ^ N * c ^ k) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (hpow_bound k hk) (by positivity)
        _ = ((k + 1 : ℝ) ^ N) ^ ((1 : ℝ) / k) * (c ^ (k : ℝ)) ^ ((1 : ℝ) / k) := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg hc0 k), Real.rpow_natCast]
        _ = ((k + 1 : ℝ) ^ N) ^ ((1 : ℝ) / k) * c := by
          rw [← Real.rpow_mul hc0, mul_one_div_cancel hkpos.ne', Real.rpow_one]
  tfae_have 2 ↔ 3 := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨fun h2 ↦ absurd (by simpa using h2 0 (coneMonoid Γ h0).zero_mem 0 (by simp))
        (by norm_num), fun h3 ↦ by simp at h3⟩
    · set A : Set (Fin n → ℝ) := logMap '' K
      have hAcmp : IsCompact A := hK.image_of_continuousOn (continuousOn_logMap_of_ne_zero hKtorus)
      have hAne : A.Nonempty := hKne.image _; set ΓM : Set (Fin n → ℝ) := latticeClosedCone Γ h0
      have h2_iff :
          (∀ α ∈ coneMonoid Γ h0, ∀ c : ℝ,
            (∀ w ∈ K, ‖eval w (monomial α 1)‖ ≤ c) → ‖eval z (monomial α 1)‖ ≤ c) ↔
          (∀ s ∈ ΓM, ∑ j, s j * logMap z j ≤ supportFunction A s) := by
        constructor
        · intro h2
          have hlat (α : Fin n →₀ ℕ) (hα : α ∈ coneMonoid Γ h0) :
              ∑ j, toRealVec α j * logMap z j ≤ supportFunction A (toRealVec α) := by
            have hz := h2 α hα _ fun w hw ↦ by
              rw [norm_eval_monomial_one_eq_exp (hKtorus w hw) α, Real.exp_le_exp]
              exact le_supportFunction_of_mem hAcmp ⟨w, hw, rfl⟩
            rwa [norm_eval_monomial_one_eq_exp hztorus α, Real.exp_le_exp] at hz
          have hclosed : IsClosed {s : Fin n → ℝ | ∑ j, s j * logMap z j ≤ supportFunction A s} :=
            isClosed_le (by fun_prop) (continuous_supportFunction hAcmp hAne)
          intro s hs
          have hex (m : ℕ) := (mem_closure_convexCone_toRealVec_iff_rational.1 hs)
            (1 / ((m : ℝ) + 1)) (by positivity)
          let γ (m : ℕ) := (hex m).choose; let b (m : ℕ) := (hex m).choose_spec.choose
          have htend : Tendsto (fun m : ℕ ↦ (b m : ℝ)⁻¹ • toRealVec (γ m)) atTop (𝓝 s) := by
            rw [tendsto_iff_dist_tendsto_zero]
            refine squeeze_zero (fun _ ↦ dist_nonneg)
              (fun m ↦ (hex m).choose_spec.choose_spec.2.2.le) ?_
            exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine hclosed.mem_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
          have hbinv : 0 ≤ (b m : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
          change ∑ j, ((b m : ℝ)⁻¹ • toRealVec (γ m)) j * logMap z j ≤
            supportFunction A ((b m : ℝ)⁻¹ • toRealVec (γ m))
          rw [show ∑ j, ((b m : ℝ)⁻¹ • toRealVec (γ m)) j * logMap z j =
              (b m : ℝ)⁻¹ * ∑ j, toRealVec (γ m) j * logMap z j by
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum],
            supportFunction_smul_nonneg hAcmp hAne hbinv]
          exact mul_le_mul_of_nonneg_left
            (hlat (γ m) (hex m).choose_spec.choose_spec.1) hbinv
        · intro hΓM α hα c hc
          obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hmax⟩ := exists_mem_eq_supportFunction hAcmp hAne (toRealVec α)
          have hle1 : ∑ j, toRealVec α j * logMap z j ≤ ∑ j, toRealVec α j * logMap w₀ j :=
            (hΓM _ (subset_closure (ConvexCone.subset_hull ⟨α, hα, rfl⟩))).trans hmax.symm.le
          calc ‖eval z (monomial α (1 : ℂ))‖
            _ = Real.exp (∑ j, toRealVec α j * logMap z j) :=
                norm_eval_monomial_one_eq_exp hztorus α
            _ ≤ Real.exp (∑ j, toRealVec α j * logMap w₀ j) := Real.exp_le_exp.2 hle1
            _ = ‖eval w₀ (monomial α (1 : ℂ))‖ :=
                (norm_eval_monomial_one_eq_exp (hKtorus w₀ hw₀) α).symm
            _ ≤ c := hc w₀ hw₀
      rw [h2_iff]; constructor
      · intro hΓM; by_contra hxT
        have hTclosed : IsClosed (convexHull ℝ A - dualCone ΓM) := by
          rw [sub_eq_add_neg]
          exact isClosed_add_of_isCompact hAcmp.convexHull (isClosed_dualCone ΓM).neg
        obtain ⟨f, u, hfx, hfu⟩ := geometric_hahn_banach_point_closed
          ((convex_convexHull ℝ A).sub (convex_dualCone ΓM)) hTclosed hxT
        let s : Fin n → ℝ := fun j ↦ -(f (Pi.single j 1))
        have hf_apply (w : Fin n → ℝ) : f w = -(∑ j, s j * w j) := by
          rw [linearMap_eq_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [s]; ring
        have hs_dual2 : s ∈ dualCone (dualCone ΓM) := by
          intro v hv; by_contra hneg; push Not at hneg
          have hneg' : ∑ j, v j * s j < 0 := by simpa only [mul_comm] using hneg
          obtain ⟨a₀, ha₀⟩ := hAne
          set t : ℝ := (|∑ j, s j * a₀ j + u| + 1) / (-(∑ j, v j * s j))
          have hlt := hfu _ ⟨a₀, subset_convexHull ℝ A ha₀, t • v,
            smul_mem_dualCone hv (div_nonneg (by positivity) (by linarith)), rfl⟩
          rw [hf_apply, show ∑ j, s j * (a₀ - t • v) j = (∑ j, s j * a₀ j) - t * ∑ j, v j * s j by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
              Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring] at hlt
          have hval : t * ∑ j, v j * s j = -(|∑ j, s j * a₀ j + u| + 1) := by
            dsimp [t]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
          linarith [neg_le_abs (∑ j, s j * a₀ j + u)]
        have hsΓM : s ∈ ΓM := by
          have heq := dualCone_dualCone_latticeClosedCone_eq Γ h0
          change s ∈ latticeClosedCone Γ h0; rw [← heq]; exact hs_dual2
        obtain ⟨a, ha, hmax⟩ := exists_mem_eq_supportFunction hAcmp hAne s
        have hlt := hfu (a - 0) ⟨a, subset_convexHull ℝ A ha, 0, zero_mem_dualCone ΓM, rfl⟩
        rw [sub_zero, hf_apply] at hlt; rw [hf_apply] at hfx
        exact (hΓM s hsΓM).not_gt (by linarith)
      · rintro ⟨y, hy, v, hv, hzyv⟩ s hs; rw [← hzyv]
        have hsub_sum : ∑ j, s j * (y - v) j = (∑ j, s j * y j) - ∑ j, v j * s j := by
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hsub_sum]
        have hy_le : ∑ j, s j * y j ≤ supportFunction A s := by
          refine (convexHull_min (s := A) (t := {y | ∑ j, s j * y j ≤ supportFunction A s})
            (fun a ha ↦ le_supportFunction_of_mem hAcmp ha) ?_) hy
          intro w₁ hw₁ w₂ hw₂ a b ha hb hab; dsimp only [mem_ofPred_eq] at hw₁ hw₂ ⊢
          rw [show ∑ j, s j * (a • w₁ + b • w₂) j =
              a * (∑ j, s j * w₁ j) + b * (∑ j, s j * w₂ j) by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm,
              Finset.sum_add_distrib, ← Finset.mul_sum]]
          have h1 := mul_le_mul_of_nonneg_left hw₁ ha; have h2 := mul_le_mul_of_nonneg_left hw₂ hb
          have h3 : (a + b) * supportFunction A s = supportFunction A s := by rw [hab, one_mul]
          linarith
        linarith [hv s hs]
  tfae_finish

end Reinhardt

/-! ### Section 2: Irrational Ray with Trivial Monoid -/

section IrrationalRay

/-- The closed segment `S = conv{0, (1, √2)}` in `ℝ²`. -/
noncomputable def irrationalRaySet : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({(0 : Fin 2 → ℝ), ![1, Real.sqrt 2]} : Set (Fin 2 → ℝ))

/-- Zero lies in `irrationalRaySet`. -/
theorem zero_mem_irrationalRaySet : (0 : Fin 2 → ℝ) ∈ irrationalRaySet :=
  subset_convexHull ℝ _ (by simp)

/-- `irrationalRaySet` is contained in the nonnegative orthant `ℝ₊²`. -/
theorem irrationalRaySet_subset_positiveOrthant : irrationalRaySet ⊆ positiveOrthant 2 := by
  refine convexHull_min ?_ fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  rintro x (rfl | h) i
  · simp
  · rw [mem_singleton_iff] at h; subst h; fin_cases i <;> simp [Real.sqrt_nonneg]

/-- The irrational ray `ℝ₊ S` generated by `conv{0, (1, √2)}`. -/
noncomputable def irrationalRayCone : ConvexCone ℝ (Fin 2 → ℝ) := coneOfSet irrationalRaySet

/-- Zero lies in `irrationalRayCone`. -/
theorem zero_mem_irrationalRayCone : (0 : Fin 2 → ℝ) ∈ irrationalRayCone :=
  ConvexCone.subset_hull zero_mem_irrationalRaySet

/-- The lattice exponent monoid of `ℝ₊ conv{0, (1, √2)}` is trivial. -/
theorem coneMonoid_irrationalRayCone_eq_bot :
    coneMonoid irrationalRayCone zero_mem_irrationalRayCone = ⊥ := by
  rw [eq_bot_iff]; intro α hα; rw [AddSubmonoid.mem_bot]
  obtain ⟨t, s, _, hs, hts⟩ :=
    (mem_coneOfSet_of_convex (convex_convexHull ℝ _) zero_mem_irrationalRaySet).1 hα
  have hseg : irrationalRaySet ⊆
      {x : Fin 2 → ℝ | ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ x = c • ![1, Real.sqrt 2]} := by
    refine convexHull_min ?_ ?_
    · rintro x (rfl | h)
      · exact ⟨0, le_rfl, zero_le_one, by simp⟩
      · rw [mem_singleton_iff] at h; subst h; exact ⟨1, zero_le_one, le_rfl, by simp⟩
    · rintro _ ⟨c₁, hc₁0, hc₁1, rfl⟩ _ ⟨c₂, hc₂0, hc₂1, rfl⟩ a b ha hb hab
      exact ⟨a * c₁ + b * c₂, by positivity, by nlinarith, by rw [add_smul, smul_smul, smul_smul]⟩
  obtain ⟨c, _, _, rfl⟩ := hseg hs
  have h0 := congr_fun hts 0; have h1 := congr_fun hts 1
  simp only [toRealVec_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, mul_one] at h0 h1
  have hrel : (α 1 : ℝ) = (α 0 : ℝ) * Real.sqrt 2 := by rw [h1, h0]; ring
  by_cases ha0 : α 0 = 0
  · have ha1 : α 1 = 0 := Nat.cast_eq_zero.1 (by rw [hrel, ha0]; simp)
    ext i; fin_cases i <;> simp [ha0, ha1]
  · exfalso; have ha0pos : (0 : ℝ) < (α 0 : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero ha0)
    have hsq : Real.sqrt 2 = ((α 1 : ℚ) / (α 0 : ℚ) : ℚ) := by
      push_cast; rw [eq_div_iff ha0pos.ne', mul_comm, hrel]
    exact irrational_sqrt_two ⟨(α 1 : ℚ) / (α 0 : ℚ), hsq.symm⟩

/-- The polynomial algebra `𝒫^S` for `S = conv{0, (1, √2)}` consists only of constants. -/
theorem polyCone_irrationalRayCone_eq_bot :
    polyCone irrationalRayCone zero_mem_irrationalRayCone = ⊥ := by
  rw [eq_bot_iff]; intro p hp; rw [Algebra.mem_bot]; refine ⟨p.coeff 0, ?_⟩
  rw [p.as_sum, algebraMap_eq]
  have hsub : p.support ⊆ {0} := fun α hα ↦ by
    have hαbot : α ∈ coneMonoid irrationalRayCone zero_mem_irrationalRayCone :=
      (mem_polyCone_iff.1 hp) α hα
    rw [coneMonoid_irrationalRayCone_eq_bot, AddSubmonoid.mem_bot] at hαbot; simp [hαbot]
  rw [Finset.sum_subset hsub (fun α _ hnot ↦ by simp [notMem_support_iff.1 hnot]),
    Finset.sum_singleton, monomial_zero', coeff_C]; simp

/-- The unit torus `𝕋² = {(z₁, z₂) ∈ ℂ² : |z₁| = |z₂| = 1}`. -/
def unitTorus2 : Set (Fin 2 → ℂ) := {z | ∀ j, ‖z j‖ = 1}

/-- The `S`-polynomial hull of `𝕋²` for `S = conv{0, (1, √2)}` is all of `ℂ²`. -/
theorem algHull_irrationalRayCone_unitTorus2 :
    algHull (polyCone irrationalRayCone zero_mem_irrationalRayCone) unitTorus2 = Set.univ := by
  rw [polyCone_irrationalRayCone_eq_bot, Set.eq_univ_iff_forall]
  intro z b hb c hc; obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hb
  simpa using hc (fun _ ↦ 1) (fun _ ↦ by simp)

/-- For `S = conv{0, (1, √2)}`, the lattice-generated closed cone `Γ_M` is `{0}`. -/
theorem latticeClosedCone_irrationalRayCone_eq_bot :
    latticeClosedCone irrationalRayCone zero_mem_irrationalRayCone = {0} := by
  rw [latticeClosedCone, coneMonoid_irrationalRayCone_eq_bot]
  have himg : toRealVec '' ((⊥ : AddSubmonoid (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) =
      ({0} : Set (Fin 2 → ℝ)) := by simp
  have hcone : (ConvexCone.hull ℝ ({0} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = {0} := by
    refine le_antisymm ?_ fun x hx ↦ by
      rw [mem_singleton_iff.1 hx]; exact ConvexCone.subset_hull (mem_singleton 0)
    let C0 : ConvexCone ℝ (Fin 2 → ℝ) :=
      { carrier := {0}
        smul_mem' := fun _ _ _ hx ↦ by simp [mem_singleton_iff.1 hx]
        add_mem' := fun _ hx _ hy ↦ by simp [mem_singleton_iff.1 hx, mem_singleton_iff.1 hy] }
    exact ConvexCone.hull_min (C := C0) fun _ hx ↦ hx
  rw [himg, hcone, closure_singleton]

/-- **Example 5.2**: The dual cone of `ℝ₊ conv{0, (1, √2)}` itself
gives the half-plane `{v ∈ ℝ² : v₀ + √2 v₁ ≥ 0}` (so `-Γ^∨ = {x : x₀ + √2 x₁ ≤ 0}`). -/
theorem dualCone_irrationalRayCone_eq :
    dualCone (irrationalRayCone : Set (Fin 2 → ℝ)) =
      {v : Fin 2 → ℝ | 0 ≤ v 0 + Real.sqrt 2 * v 1} := by
  ext v; rw [mem_dualCone_iff, mem_ofPred_eq]; constructor
  · intro hv
    have hray : (![1, Real.sqrt 2] : Fin 2 → ℝ) ∈ (irrationalRayCone : Set (Fin 2 → ℝ)) :=
      ConvexCone.subset_hull (subset_convexHull ℝ _ (by simp))
    simpa [Fin.sum_univ_two, mul_comm] using hv _ hray
  · intro hv s hs
    have hconv_irr : Convex ℝ irrationalRaySet := convex_convexHull ℝ _
    obtain ⟨t, u, ht, hu, rfl⟩ := (mem_coneOfSet_of_convex hconv_irr zero_mem_irrationalRaySet).1 hs
    have hseg : irrationalRaySet ⊆
        {x : Fin 2 → ℝ | ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ x = c • ![1, Real.sqrt 2]} := by
      refine convexHull_min ?_ ?_
      · rintro x (rfl | h)
        · exact ⟨0, le_rfl, zero_le_one, by simp⟩
        · rw [mem_singleton_iff] at h; subst h; exact ⟨1, zero_le_one, le_rfl, by simp⟩
      · rintro _ ⟨c₁, hc₁0, hc₁1, rfl⟩ _ ⟨c₂, hc₂0, hc₂1, rfl⟩ a b ha hb hab
        exact ⟨a * c₁ + b * c₂, by positivity, by nlinarith, by rw [add_smul, smul_smul, smul_smul]⟩
    obtain ⟨c, hc0, _, rfl⟩ := hseg hu
    rw [show ∑ j : Fin 2, v j * (t • (c • ![1, Real.sqrt 2])) j =
        (t * c) * (v 0 + Real.sqrt 2 * v 1) by simp [Fin.sum_univ_two]; ring]
    exact mul_nonneg (mul_nonneg ht hc0) hv

end IrrationalRay

/-! ### Section 3: Curved Non-Polyhedral Cone and Certificate Set -/

section CertificateCone

private lemma sqrt_mul_add_sqrt_mul_le {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    Real.sqrt (a₀ * a₁) + Real.sqrt (b₀ * b₁) ≤ Real.sqrt ((a₀ + b₀) * (a₁ + b₁)) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (a₀ * a₁) + Real.sqrt (b₀ * b₁)),
    Real.sqrt_le_sqrt_iff (by positivity), add_sq, Real.sq_sqrt (mul_nonneg ha₀ ha₁),
    Real.sq_sqrt (mul_nonneg hb₀ hb₁), mul_assoc, ← Real.sqrt_mul (mul_nonneg ha₀ ha₁)]
  have h1 : Real.sqrt (a₀ * a₁ * (b₀ * b₁)) = Real.sqrt (a₀ * b₁) * Real.sqrt (b₀ * a₁) := by
    rw [← Real.sqrt_mul (mul_nonneg ha₀ hb₁)]; congr 1; ring
  have h2 := two_mul_le_add_sq (Real.sqrt (a₀ * b₁)) (Real.sqrt (b₀ * a₁))
  rw [Real.sq_sqrt (mul_nonneg ha₀ hb₁), Real.sq_sqrt (mul_nonneg hb₀ ha₁)] at h2; nlinarith

private lemma support_subset_closure_biUnion {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ Algebra.adjoin ℂ (S : Set (MvPolynomial (Fin n) ℂ)))
    {α : Fin n →₀ ℕ} (hα : α ∈ p.support) :
    α ∈ AddSubmonoid.closure ((S.biUnion MvPolynomial.support : Finset (Fin n →₀ ℕ)) :
      Set (Fin n →₀ ℕ)) := by
  induction hp using Algebra.adjoin_induction generalizing α with
  | mem x hx => exact AddSubmonoid.subset_closure (Finset.mem_biUnion.2 ⟨x, hx, hα⟩)
  | algebraMap r =>
    rw [algebraMap_eq, support_C] at hα; split_ifs at hα
    · simp at hα
    · simp only [Finset.mem_singleton] at hα; subst hα; exact (AddSubmonoid.closure _).zero_mem
  | add x y _ _ ihx ihy =>
    rcases Finset.mem_union.1 (support_add hα) with h | h; exacts [ihx h, ihy h]
  | mul x y _ _ ihx ihy =>
    obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
    exact (AddSubmonoid.closure _).add_mem (ihx hβ) (ihy hγ)

private lemma biUnion_support_mem_cone {n : ℕ} {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    (hS : Algebra.adjoin ℂ (S : Set (MvPolynomial (Fin n) ℂ)) = polyCone Γ h0)
    {β : Fin n →₀ ℕ} (hβ : β ∈ S.biUnion MvPolynomial.support) : toRealVec β ∈ Γ := by
  obtain ⟨p, hpS, hpβ⟩ := Finset.mem_biUnion.1 hβ
  exact (mem_polyCone_iff.1 (by rw [← hS]; exact Algebra.subset_adjoin hpS)) β hpβ

private lemma sqrt_smul_le {c x₀ x₁ x₂ : ℝ} (hc : 0 ≤ c) (hx : x₂ ≤ Real.sqrt (x₀ * x₁)) :
    c * x₂ ≤ Real.sqrt ((c * x₀) * (c * x₁)) := by
  rw [show (c * x₀) * (c * x₁) = c ^ 2 * (x₀ * x₁) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; nlinarith

/-- The curved exponent cone `Γ₀ = {x ∈ ℝ₊³ : x₃ ≤ x₁ + x₂ + √(x₁ x₂)}`. -/
noncomputable def certificateCone : ConvexCone ℝ (Fin 3 → ℝ) where
  carrier := {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧
    x 2 ≤ x 0 + x 1 + Real.sqrt (x 0 * x 1)}
  smul_mem' c hc x hx := ⟨mul_nonneg hc.le hx.1, mul_nonneg hc.le hx.2.1, mul_nonneg hc.le hx.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul]
       have hsq := sqrt_smul_le hc.le (le_rfl : Real.sqrt (x 0 * x 1) ≤ Real.sqrt (x 0 * x 1))
       linarith [mul_le_mul_of_nonneg_left hx.2.2.2 hc.le]⟩
  add_mem' x hx y hy :=
    ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, add_nonneg hx.2.2.1 hy.2.2.1,
      by simp only [Pi.add_apply]
         linarith [hx.2.2.2, hy.2.2.2, sqrt_mul_add_sqrt_mul_le hx.1 hx.2.1 hy.1 hy.2.1]⟩

/-- Zero lies in the curved certificate cone `Γ₀`. -/
theorem zero_mem_certificateCone : (0 : Fin 3 → ℝ) ∈ certificateCone :=
  ⟨le_rfl, le_rfl, le_rfl, by simp⟩

/-- `Γ₀` is an exponent cone in `ℝ₊³`. -/
theorem isExponentCone_certificateCone : IsExponentCone certificateCone where
  zero_mem := zero_mem_certificateCone
  subset_positiveOrthant _ hx i := by fin_cases i <;> [exact hx.1; exact hx.2.1; exact hx.2.2.1]

/-- `Γ₀` is closed in `ℝ³`. -/
theorem isClosed_certificateCone : IsClosed (certificateCone : Set (Fin 3 → ℝ)) := by
  have h1 : IsClosed ({x : Fin 3 → ℝ | 0 ≤ x 0} ∩ {x | 0 ≤ x 1}) :=
    (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))
  have h2 : IsClosed ({x : Fin 3 → ℝ | 0 ≤ x 2} ∩ {x | x 2 ≤ x 0 + x 1 + Real.sqrt (x 0 * x 1)}) :=
    (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  convert h1.inter h2 using 1; ext x; simp [certificateCone, and_assoc]

/-- `Γ₀` has nonempty interior in `ℝ³`. -/
theorem nonempty_interior_certificateCone :
    (interior (certificateCone : Set (Fin 3 → ℝ))).Nonempty := by
  refine ⟨![2, 2, 1], mem_interior.2 ⟨Metric.ball (![2, 2, 1] : Fin 3 → ℝ) (1 / 2), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hc (i : Fin 3) : |x i - (![2, 2, 1] : Fin 3 → ℝ) i| < 1 / 2 := by
    simpa [Real.dist_eq] using (dist_le_pi_dist x (![2, 2, 1] : Fin 3 → ℝ) i).trans_lt hx
  have h0 := abs_sub_lt_iff.1 (hc 0); have h1 := abs_sub_lt_iff.1 (hc 1)
  have h2 := abs_sub_lt_iff.1 (hc 2)
  change x 0 - 2 < 1 / 2 ∧ 2 - x 0 < 1 / 2 at h0; change x 1 - 2 < 1 / 2 ∧ 2 - x 1 < 1 / 2 at h1
  change x 2 - 1 < 1 / 2 ∧ 1 - x 2 < 1 / 2 at h2
  exact ⟨by linarith, by linarith, by linarith, by linarith [Real.sqrt_nonneg (x 0 * x 1)]⟩

/-- A convex cone `C ⊆ ℝⁿ` is *polyhedral* if it is generated by finitely many rays. -/
def IsPolyhedralCone {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (v : Fin m → (Fin n → ℝ)), C = (ConvexCone.hull ℝ (Set.range v) : Set (Fin n → ℝ))

private lemma certificateCone_boundary_proportional {a b : Fin 3 → ℝ}
    (ha : a ∈ certificateCone) (hb : b ∈ certificateCone)
    (hbd : (a + b) 2 = (a + b) 0 + (a + b) 1 + Real.sqrt ((a + b) 0 * (a + b) 1)) :
    a 0 * b 1 = b 0 * a 1 := by
  simp only [Pi.add_apply] at hbd
  have heq : Real.sqrt (a 0 * a 1) + Real.sqrt (b 0 * b 1) =
      Real.sqrt ((a 0 + b 0) * (a 1 + b 1)) :=
    le_antisymm (sqrt_mul_add_sqrt_mul_le ha.1 ha.2.1 hb.1 hb.2.1)
      (by linarith [ha.2.2.2, hb.2.2.2])
  have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) heq
  have hmul : Real.sqrt (a 0 * a 1 * (b 0 * b 1)) =
      Real.sqrt (a 0 * b 1) * Real.sqrt (b 0 * a 1) := by
    rw [← Real.sqrt_mul (mul_nonneg ha.1 hb.2.1)]; congr 1; ring
  rw [Real.sq_sqrt (mul_nonneg (add_nonneg ha.1 hb.1) (add_nonneg ha.2.1 hb.2.1)), add_sq,
    Real.sq_sqrt (mul_nonneg ha.1 ha.2.1), Real.sq_sqrt (mul_nonneg hb.1 hb.2.1),
    mul_assoc, ← Real.sqrt_mul (mul_nonneg ha.1 ha.2.1), hmul, ← mul_assoc] at hsq
  have hmid : Real.sqrt (a 0 * b 1) = Real.sqrt (b 0 * a 1) := by
    have hdiff : (Real.sqrt (a 0 * b 1) - Real.sqrt (b 0 * a 1)) ^ 2 = 0 := by
      nlinarith [Real.sq_sqrt (mul_nonneg ha.1 hb.2.1), Real.sq_sqrt (mul_nonneg hb.1 ha.2.1),
        sub_sq (Real.sqrt (a 0 * b 1)) (Real.sqrt (b 0 * a 1))]
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hdiff)
  have hsq2 := congr_arg (fun t : ℝ ↦ t ^ 2) hmid
  rwa [Real.sq_sqrt (mul_nonneg ha.1 hb.2.1), Real.sq_sqrt (mul_nonneg hb.1 ha.2.1)] at hsq2

private lemma rayPoint_mem_certificateCone (k : ℕ) :
    (![1, ((k + 1 : ℝ) ^ 2), 1 + (k + 1 : ℝ) ^ 2 + (k + 1 : ℝ)] : Fin 3 → ℝ) ∈
      certificateCone := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨zero_le_one, by dsimp; positivity, by dsimp; positivity, ?_⟩
  change 1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ≤
    1 + ((k : ℝ) + 1) ^ 2 + Real.sqrt (1 * ((k : ℝ) + 1) ^ 2)
  rw [one_mul, Real.sqrt_sq hk.le]

private lemma certificateCone_no_finite_ray_cover {ι : Type*} [Finite ι] (v : ι → (Fin 3 → ℝ))
    (hv : ∀ i, v i ∈ certificateCone)
    (hcover : ∀ k : ℕ,
      (![1, ((k + 1 : ℝ) ^ 2), 1 + (k + 1 : ℝ) ^ 2 + (k + 1 : ℝ)] : Fin 3 → ℝ) ∈
        ConvexCone.hull ℝ (Set.range v)) : False := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let r (k : ℕ) : Fin 3 → ℝ := ![1, ((k + 1 : ℝ) ^ 2), 1 + (k + 1 : ℝ) ^ 2 + (k + 1 : ℝ)]
  have hr_bd (k : ℕ) : (r k) 2 = (r k) 0 + (r k) 1 + Real.sqrt ((r k) 0 * (r k) 1) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    change 1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) =
      1 + ((k : ℝ) + 1) ^ 2 + Real.sqrt (1 * ((k : ℝ) + 1) ^ 2)
    rw [one_mul, Real.sqrt_sq hk.le]
  have hmem_comb : ∀ k : ℕ, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ r k = ∑ i, c i • v i := by
    intro k
    let Kcone : ConvexCone ℝ (Fin 3 → ℝ) :=
      { carrier := {x | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
        smul_mem' := fun a ha _ ⟨c, hc, hx⟩ ↦ ⟨fun i ↦ a * c i,
          fun i ↦ mul_nonneg ha.le (hc i), by rw [hx, Finset.smul_sum]; simp [smul_smul]⟩
        add_mem' := fun _ ⟨c₁, hc₁, hx₁⟩ _ ⟨c₂, hc₂, hx₂⟩ ↦ ⟨fun i ↦ c₁ i + c₂ i,
          fun i ↦ add_nonneg (hc₁ i) (hc₂ i), by
            rw [hx₁, hx₂, ← Finset.sum_add_distrib]; simp [add_smul]⟩ }
    exact (ConvexCone.hull_min (R := ℝ) (M := Fin 3 → ℝ) (s := Set.range v) (C := Kcone) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩)) (hcover k)
  have hex_idx : ∀ k : ℕ, ∃ i : ι, 0 < (v i) 0 ∧ (v i) 0 * ((k + 1 : ℝ) ^ 2) = (v i) 1 := by
    intro k; obtain ⟨c, hc, hrk⟩ := hmem_comb k
    have hsum0 : (r k) 0 = ∑ i, c i * (v i) 0 := by rw [hrk]; simp
    have hex0 : ∃ i, 0 < c i * (v i) 0 := by
      by_contra hall; push Not at hall
      linarith [show (r k) 0 = 1 from rfl,
        (Finset.sum_nonpos fun i _ ↦ hall i : ∑ i : ι, c i * (v i) 0 ≤ 0)]
    obtain ⟨i, hci_vi⟩ := hex0
    have hci_pos : 0 < c i := lt_of_le_of_ne (hc i) fun h0 ↦ by simp [← h0] at hci_vi
    have hvi0 : 0 < (v i) 0 := (mul_pos_iff_of_pos_left hci_pos).1 hci_vi; refine ⟨i, hvi0, ?_⟩
    let a : Fin 3 → ℝ := c i • v i; let b : Fin 3 → ℝ := ∑ j ∈ Finset.univ.erase i, c j • v j
    have hab_eq : a + b = r k := by
      dsimp [a, b]; rw [Finset.add_sum_erase Finset.univ (fun j ↦ c j • v j) (Finset.mem_univ i),
        ← hrk]
    have hb_mem : b ∈ certificateCone := by
      have hsub_cone : ∀ t : Finset ι, (∑ j ∈ t, c j • v j) ∈ certificateCone := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using zero_mem_certificateCone
        | insert j t' hj ih =>
          rw [Finset.sum_insert hj]; rcases (hc j).eq_or_lt with h0 | hpos
          · simp [← h0, ih]
          · exact certificateCone.add_mem (certificateCone.smul_mem hpos (hv j)) ih
      exact hsub_cone _
    have hprop := certificateCone_boundary_proportional
      (certificateCone.smul_mem hci_pos (hv i)) hb_mem (by rw [hab_eq]; exact hr_bd k)
    have hprop2 : a 0 * (r k) 1 = (r k) 0 * a 1 := by
      rw [show (r k) 1 = a 1 + b 1 by rw [← hab_eq]; rfl,
        show (r k) 0 = a 0 + b 0 by rw [← hab_eq]; rfl]; nlinarith
    dsimp [a] at hprop2
    simp only [show (r k) 1 = (k + 1 : ℝ) ^ 2 from rfl,
      show (r k) 0 = 1 from rfl, one_mul] at hprop2
    have hassoc : c i * (v i) 0 * (k + 1 : ℝ) ^ 2 = c i * ((v i) 0 * (k + 1 : ℝ) ^ 2) := by ring
    exact mul_left_cancel₀ hci_pos.ne' (by linarith)
  choose f hf0 hfeq using hex_idx
  obtain ⟨k₁, k₂, hne, hfk⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h1 := hfeq k₁; have h2 := hfeq k₂; rw [hfk] at h1
  have hsq_eq : ((k₁ : ℝ) + 1) ^ 2 = ((k₂ : ℝ) + 1) ^ 2 :=
    mul_left_cancel₀ (hf0 k₂).ne' (h1.trans h2.symm)
  exact hne (Nat.cast_injective (add_right_cancel
    (by nlinarith [show (0 : ℝ) < (k₁ : ℝ) + 1 by positivity,
      show (0 : ℝ) < (k₂ : ℝ) + 1 by positivity] : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1)))

/-- `Γ₀` is not a polyhedral cone. -/
theorem not_isPolyhedralCone_certificateCone :
    ¬ IsPolyhedralCone (certificateCone : Set (Fin 3 → ℝ)) := by
  rintro ⟨m, v, hC⟩
  refine certificateCone_no_finite_ray_cover v
    (fun i ↦ by rw [← SetLike.mem_coe, hC]; exact ConvexCone.subset_hull ⟨i, rfl⟩)
    (fun k ↦ by rw [← SetLike.mem_coe, ← hC]; exact rayPoint_mem_certificateCone k)

/-- The polynomial algebra `𝒫^{Γ₀}` is not finitely generated. -/
theorem not_fg_polyCone_certificateCone :
    ¬ (polyCone certificateCone zero_mem_certificateCone).FG := by
  rintro ⟨S, hS⟩; let G : Finset (Fin 3 →₀ ℕ) := S.biUnion MvPolynomial.support
  let rays : Option G → (Fin 3 → ℝ) := Option.elim' 0 fun β ↦ toRealVec β.1
  refine certificateCone_no_finite_ray_cover rays
    (fun o ↦ Option.casesOn o zero_mem_certificateCone fun β ↦ biUnion_support_mem_cone hS β.2)
    (fun k ↦ ?_)
  let αk : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, (k + 1) ^ 2, 1 + (k + 1) ^ 2 + (k + 1)]
  have hrk_eq : (![1, ((k + 1 : ℝ) ^ 2), 1 + (k + 1 : ℝ) ^ 2 + (k + 1 : ℝ)] : Fin 3 → ℝ) =
      toRealVec αk := by ext i; fin_cases i <;> simp [αk]
  have hαk_cl := support_subset_closure_biUnion S (by
    rw [hS]; exact monomial_mem_polyCone (by rw [← hrk_eq]; exact rayPoint_mem_certificateCone k) 1)
    (α := αk) (by simp)
  have hmem_cone : ∀ β ∈ AddSubmonoid.closure (G : Set (Fin 3 →₀ ℕ)),
      toRealVec β ∈ ConvexCone.hull ℝ (Set.range rays) := by
    intro β hβ; induction hβ using AddSubmonoid.closure_induction with
    | mem γ hγ => exact ConvexCone.subset_hull ⟨some ⟨γ, hγ⟩, rfl⟩
    | zero => rw [toRealVec_zero]; exact ConvexCone.subset_hull ⟨none, rfl⟩
    | add x y _ _ ihx ihy => rw [toRealVec_add]; exact (ConvexCone.hull ℝ _).add_mem ihx ihy
  rw [hrk_eq]; exact hmem_cone αk hαk_cl

private lemma basis_mem_goodExponentsCone_certificateCone (i : Fin 2) :
    Finsupp.single i.castSucc 1 ∈
      goodExponentsCone certificateCone zero_mem_certificateCone := by
  rw [mem_goodExponentsCone_iff]
  fin_cases i <;> refine ⟨⟨by simp, by simp, by simp, by simp⟩, fun j ↦ ?_⟩
  · fin_cases j <;> [refine ⟨by simp, by simp, by simp, by simp⟩;
      refine ⟨by simp, by simp, by simp, by simp; norm_num⟩;
      refine ⟨by simp, by simp, by simp, by simp⟩]
  · fin_cases j <;> [refine ⟨by simp, by simp, by simp, by simp; norm_num⟩;
      refine ⟨by simp, by simp, by simp, by simp⟩;
      refine ⟨by simp, by simp, by simp, by simp⟩]

/-- The first coordinate basis vector `e₁` is a good exponent of `Γ₀`. -/
theorem e0_mem_goodExponentsCone_certificateCone :
    Finsupp.single (0 : Fin 3) 1 ∈ goodExponentsCone certificateCone zero_mem_certificateCone :=
  basis_mem_goodExponentsCone_certificateCone 0

/-- The second coordinate basis vector `e₂` is a good exponent of `Γ₀`. -/
theorem e1_mem_goodExponentsCone_certificateCone :
    Finsupp.single (1 : Fin 3) 1 ∈ goodExponentsCone certificateCone zero_mem_certificateCone :=
  basis_mem_goodExponentsCone_certificateCone 1

/-- The compact `Γ₀`-convex certificate set
`K_{r,s} = {z ∈ ℂ³ : |z₁ - 1|² + |z₂ - 1|² ≤ r², |z₁ z₃| ≤ s, |z₂ z₃| ≤ s}`. -/
def certificateK (r s : ℝ) : Set (Fin 3 → ℂ) :=
  {z | ‖z 0 - 1‖ ^ 2 + ‖z 1 - 1‖ ^ 2 ≤ r ^ 2 ∧ ‖z 0 * z 2‖ ≤ s ∧ ‖z 1 * z 2‖ ≤ s}

/-- `K_{r,s}` is compact for `0 ≤ r < √2` and `s > 0`. -/
theorem isCompact_certificateK {r s : ℝ} (hr0 : 0 ≤ r) (hr2 : r < Real.sqrt 2) (hs : 0 < s) :
    IsCompact (certificateK r s) := by
  have hclosed : IsClosed (certificateK r s) := by
    have h1 : IsClosed ({z : Fin 3 → ℂ | ‖z 0 - 1‖ ^ 2 + ‖z 1 - 1‖ ^ 2 ≤ r ^ 2} ∩
        {z | ‖z 0 * z 2‖ ≤ s}) :=
      (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    have h2 : IsClosed {z : Fin 3 → ℂ | ‖z 1 * z 2‖ ≤ s} :=
      isClosed_le (by fun_prop) continuous_const
    convert h1.inter h2 using 1; ext z; simp [certificateK, and_assoc]
  let c : ℝ := (Real.sqrt 2 - r) / Real.sqrt 2
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hcpos : 0 < c := div_pos (sub_pos.2 hr2) hsqrt2
  have hbdd : Bornology.IsBounded (certificateK r s) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℂ)]
    refine ⟨max (r + 1) (s / c), fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (le_max_of_le_right (div_nonneg hs.le hcpos.le))]
    have hz0 : ‖z 0 - 1‖ ≤ r := by nlinarith [hz.1, sq_nonneg ‖z 1 - 1‖, norm_nonneg (z 0 - 1), hr0]
    have hz1 : ‖z 1 - 1‖ ≤ r := by nlinarith [hz.1, sq_nonneg ‖z 0 - 1‖, norm_nonneg (z 1 - 1), hr0]
    have hmax_ge : c ≤ max ‖z 0‖ ‖z 1‖ := by
      by_contra hlt; push Not at hlt
      have hd0 : 1 - c < ‖z 0 - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z 0); rw [norm_one, norm_sub_rev] at this
        linarith [(max_lt_iff.1 hlt).1]
      have hd1 : 1 - c < ‖z 1 - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z 1); rw [norm_one, norm_sub_rev] at this
        linarith [(max_lt_iff.1 hlt).2]
      have h1c : 1 - c = r / Real.sqrt 2 := by dsimp [c]; rw [one_sub_div hsqrt2.ne']; ring
      have hsq_eq : 2 * (1 - c) ^ 2 = r ^ 2 := by
        rw [h1c, div_pow, Real.sq_sqrt zero_le_two]; ring
      nlinarith [hz.1, show 0 ≤ 1 - c by rw [h1c]; positivity]
    have hz2_norm : ‖z 2‖ ≤ s / c := by
      rw [le_div_iff₀' hcpos]
      calc c * ‖z 2‖ ≤ max ‖z 0‖ ‖z 1‖ * ‖z 2‖ := mul_le_mul_of_nonneg_right hmax_ge (norm_nonneg _)
        _ = max ‖z 0 * z 2‖ ‖z 1 * z 2‖ := by
            rw [max_mul_of_nonneg _ _ (norm_nonneg _), norm_mul, norm_mul]
        _ ≤ s := max_le hz.2.1 hz.2.2
    have hnorm_le (u : ℂ) (hu : ‖u - 1‖ ≤ r) : ‖u‖ ≤ r + 1 := by
      have h1 := norm_le_insert' u (1 : ℂ); rw [norm_one] at h1; linarith
    intro i; fin_cases i
    exacts [(hnorm_le (z 0) hz0).trans (le_max_left _ _),
      (hnorm_le (z 1) hz1).trans (le_max_left _ _), hz2_norm.trans (le_max_right _ _)]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- `K_{r,s}` meets `{z₁ = 0}` and `{z₂ = 0}` while avoiding `{z₁ = z₂ = 0}`. -/
theorem certificateK_meets_hyperplanes_and_avoids_axis {r s : ℝ} (hr1 : 1 < r)
    (hr2 : r < Real.sqrt 2) (hs : 0 < s) :
    (![0, 1, 0] : Fin 3 → ℂ) ∈ certificateK r s ∧
    (![1, 0, 0] : Fin 3 → ℂ) ∈ certificateK r s ∧
    ∀ z ∈ certificateK r s, ¬ (z 0 = 0 ∧ z 1 = 0) := by
  refine ⟨⟨?_, by simp [hs.le], by simp [hs.le]⟩, ⟨?_, by simp [hs.le], by simp [hs.le]⟩, ?_⟩
  · change ‖(0 : ℂ) - 1‖ ^ 2 + ‖(1 : ℂ) - 1‖ ^ 2 ≤ r ^ 2
    simp only [zero_sub, sub_self, norm_neg, norm_one, norm_zero]; nlinarith
  · change ‖(1 : ℂ) - 1‖ ^ 2 + ‖(0 : ℂ) - 1‖ ^ 2 ≤ r ^ 2
    simp only [zero_sub, sub_self, norm_neg, norm_one, norm_zero]; nlinarith
  · rintro z hz ⟨hz0, hz1⟩; have h2 := hz.1; simp [hz0, hz1] at h2
    have h1 : r ^ 2 < Real.sqrt 2 ^ 2 := pow_lt_pow_left₀ hr2 (zero_lt_one.trans hr1).le two_ne_zero
    rw [Real.sq_sqrt zero_le_two] at h1; linarith

/-- Uniform norm estimate `‖1 - (z₁ + z₂) / 2‖_{K_{r,s}} ≤ r / √2 < 1` for `0 ≤ r < √2`. -/
theorem certificateK_norm_bound {r s : ℝ} (hr0 : 0 ≤ r) (hr2 : r < Real.sqrt 2)
    {z : Fin 3 → ℂ} (hz : z ∈ certificateK r s) :
    ‖1 - (z 0 + z 1) / 2‖ ≤ r / Real.sqrt 2 ∧ r / Real.sqrt 2 < 1 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  refine ⟨?_, (div_lt_one hsqrt2).2 hr2⟩
  have h2 : ‖1 - (z 0 + z 1) / 2‖ ≤ (‖z 0 - 1‖ + ‖z 1 - 1‖) / 2 := by
    rw [show 1 - (z 0 + z 1) / 2 = ((1 - z 0) + (1 - z 1)) / 2 by ring,
      norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc ‖(1 - z 0) + (1 - z 1)‖ ≤ ‖1 - z 0‖ + ‖1 - z 1‖ := norm_add_le _ _
      _ = ‖z 0 - 1‖ + ‖z 1 - 1‖ := by rw [norm_sub_rev (1 : ℂ) (z 0), norm_sub_rev (1 : ℂ) (z 1)]
  have hsum_le : ‖z 0 - 1‖ + ‖z 1 - 1‖ ≤ r * Real.sqrt 2 := by
    have hsq : (‖z 0 - 1‖ + ‖z 1 - 1‖) ^ 2 ≤ (r * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith [hz.1, sq_nonneg (‖z 0 - 1‖ - ‖z 1 - 1‖)]
    nlinarith [norm_nonneg (z 0 - 1), norm_nonneg (z 1 - 1), mul_nonneg hr0 (Real.sqrt_nonneg 2)]
  calc ‖1 - (z 0 + z 1) / 2‖ ≤ (‖z 0 - 1‖ + ‖z 1 - 1‖) / 2 := h2
    _ ≤ (r * Real.sqrt 2) / 2 := div_le_div_of_nonneg_right hsum_le zero_le_two
    _ = r / Real.sqrt 2 := by
        rw [div_eq_div_iff zero_lt_two.ne' hsqrt2.ne', mul_assoc, Real.mul_self_sqrt zero_le_two]

end CertificateCone

/-! ### Section 4: Transcendental Cone `Γ_π` -/

section PiCone

/-- Embedding `Fin (n - 1) → Fin n` sending `j ↦ j + 1`. -/
def succFin {n : ℕ} (j : Fin (n - 1)) : Fin n := ⟨(j : ℕ) + 1, by omega⟩

/-- Every shifted index `succFin j` is nonzero. -/
theorem succFin_ne_zero {n : ℕ} [NeZero n] (j : Fin (n - 1)) : succFin j ≠ 0 := by
  simp [succFin, Fin.ext_iff]

/-- The shifted index embedding `succFin` is injective. -/
theorem succFin_injective {n : ℕ} : Function.Injective (@succFin n) := fun a b h ↦
  Fin.ext (by have := congr_arg Fin.val h; dsimp [succFin] at this; omega)

/-- The transcendental cone `Γ_π = {x ∈ ℝ₊ⁿ : π √(x₂² + ⋯ + xₙ²) ≤ x₁}`. -/
noncomputable def piCone (n : ℕ) [NeZero n] : ConvexCone ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
    Real.pi * Real.sqrt (∑ j : Fin (n - 1), x (succFin j) ^ 2) ≤ x (0 : Fin n)}
  smul_mem' c hc x hx := ⟨fun j ↦ mul_nonneg hc.le (hx.1 j), by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ j : Fin (n - 1), (c * x (succFin j)) ^ 2 =
        c ^ 2 * ∑ j : Fin (n - 1), x (succFin j) ^ 2 by simp only [mul_pow, ← Finset.mul_sum],
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    nlinarith [hx.2, Real.pi_pos]⟩
  add_mem' x hx y hy := ⟨fun j ↦ add_nonneg (hx.1 j) (hy.1 j), by
    let u : EuclideanSpace ℝ (Fin (n - 1)) :=
      (WithLp.equiv 2 (Fin (n - 1) → ℝ)).symm fun j ↦ x (succFin j)
    let v : EuclideanSpace ℝ (Fin (n - 1)) :=
      (WithLp.equiv 2 (Fin (n - 1) → ℝ)).symm fun j ↦ y (succFin j)
    have hnorm (w : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin (n - 1)))
        (hz : ∀ j, z j = w (succFin j)) :
        ‖z‖ = Real.sqrt (∑ j : Fin (n - 1), w (succFin j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hz j, Real.norm_eq_abs, sq_abs]
    have hu := hnorm x u fun _ ↦ rfl; have hv := hnorm y v fun _ ↦ rfl
    have huv := hnorm (x + y) (u + v) fun _ ↦ rfl
    change Real.pi * Real.sqrt (∑ j : Fin (n - 1), (x + y) (succFin j) ^ 2) ≤ (x + y) 0
    rw [← huv]; have hx2 : Real.pi * ‖u‖ ≤ x 0 := by rw [hu]; exact hx.2
    have hy2 : Real.pi * ‖v‖ ≤ y 0 := by rw [hv]; exact hy.2
    simp only [Pi.add_apply]; nlinarith [norm_add_le u v, hx2, hy2, Real.pi_pos]⟩

/-- `Γ_π` is an exponent cone in `ℝ₊ⁿ`. -/
theorem isExponentCone_piCone (n : ℕ) [NeZero n] : IsExponentCone (piCone n) where
  zero_mem := ⟨fun _ ↦ le_rfl, by simp⟩
  subset_positiveOrthant _ hx := hx.1

/-- `Γ_π` is closed in `ℝⁿ`. -/
theorem isClosed_piCone (n : ℕ) [NeZero n] : IsClosed (piCone n : Set (Fin n → ℝ)) := by
  have h1 : IsClosed (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) :=
    isClosed_iInter fun j ↦ isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {x : Fin n → ℝ |
      Real.pi * Real.sqrt (∑ j : Fin (n - 1), x (succFin j) ^ 2) ≤ x 0} :=
    isClosed_le (by fun_prop) (by fun_prop)
  convert h1.inter h2 using 1; ext x; simp [piCone]

/-- `Γ_π` has nonempty interior in `ℝⁿ` for `n ≥ 2`. -/
theorem nonempty_interior_piCone {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (interior (piCone n : Set (Fin n → ℝ))).Nonempty := by
  let x₀ : Fin n → ℝ := fun i ↦ if i = 0 then 4 * (n : ℝ) + 1 else 1
  refine ⟨x₀, mem_interior.2 ⟨Metric.ball x₀ (1 / 2), fun x hx ↦ ⟨fun i ↦ ?_, ?_⟩,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  · have hi := abs_sub_lt_iff.1 (by simpa [Real.dist_eq] using (dist_le_pi_dist x x₀ i).trans_lt hx)
    by_cases hi0 : i = 0
    · subst hi0; simp [x₀] at hi; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · simp [x₀, hi0] at hi; linarith
  · have h0 := abs_sub_lt_iff.1 (by simpa [Real.dist_eq] using (dist_le_pi_dist x x₀ 0).trans_lt hx)
    simp only [x₀, ↓reduceIte] at h0
    have hsum_le : ∑ j : Fin (n - 1), x (succFin j) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc ∑ j : Fin (n - 1), x (succFin j) ^ 2
          ≤ ∑ _ : Fin (n - 1), (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hj := abs_sub_lt_iff.1
              (by simpa [Real.dist_eq] using (dist_le_pi_dist x x₀ (succFin j)).trans_lt hx)
            simp [x₀, succFin_ne_zero j] at hj; nlinarith
        _ = ((n - 1 : ℕ) : ℝ) * 4 := by simp
        _ ≤ (n : ℝ) ^ 2 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
            nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hsqrt_le : Real.sqrt (∑ j : Fin (n - 1), x (succFin j) ^ 2) ≤ (n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg n)]; exact Real.sqrt_le_sqrt hsum_le
    nlinarith [Real.pi_lt_four, Real.pi_pos]

/-- The anchor unit vector `e₁` lies in `Γ_π`. -/
theorem single_zero_mem_piCone (n : ℕ) [NeZero n] :
    (Pi.single (0 : Fin n) (1 : ℝ) : Fin n → ℝ) ∈ piCone n := by
  refine ⟨fun j ↦ by by_cases hj : j = 0 <;> simp [hj], ?_⟩
  have hsum : ∑ j : Fin (n - 1),
      (Pi.single (0 : Fin n) (1 : ℝ) : Fin n → ℝ) (succFin j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [Pi.single_eq_of_ne (succFin_ne_zero j)]; norm_num
  rw [hsum, Real.sqrt_zero, mul_zero, Pi.single_eq_same]; exact zero_le_one

/-- `4 e₁ + e_j` lies in `Γ_π` for every coordinate index `j`. -/
theorem four_single_zero_add_mem_piCone {n : ℕ} [NeZero n] (j : Fin n) :
    (4 : ℝ) • (Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
      (Pi.single j 1 : Fin n → ℝ) ∈ piCone n := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> norm_num
  · by_cases hj : j = 0
    · subst hj
      have hsum : ∑ i : Fin (n - 1),
          ((4 : ℝ) • (Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
            (Pi.single 0 1 : Fin n → ℝ)) (succFin i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Pi.single_eq_of_ne (succFin_ne_zero i)]
      rw [hsum, Real.sqrt_zero, mul_zero]; simp; norm_num
    · have h0 : ((4 : ℝ) • (Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
          (Pi.single j 1 : Fin n → ℝ)) 0 = 4 := by
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      have hsum : ∑ i : Fin (n - 1),
          ((4 : ℝ) • (Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
            (Pi.single j 1 : Fin n → ℝ)) (succFin i) ^ 2 ≤ 1 := by
        have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
        let idx : Fin (n - 1) := ⟨(j : ℕ) - 1, by omega⟩
        have hidx_eq : succFin idx = j := Fin.ext (by dsimp [idx, succFin]; omega)
        rw [Finset.sum_eq_single idx]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Pi.single_eq_of_ne (succFin_ne_zero idx), hidx_eq, Pi.single_eq_same]; norm_num
        · intro i _ hi
          have hne_j : succFin i ≠ j := fun h ↦ hi (succFin_injective (h.trans hidx_eq.symm))
          simp [Pi.single_eq_of_ne (succFin_ne_zero i), Pi.single_eq_of_ne hne_j]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [h0]
      have hsqrt : Real.sqrt (∑ i : Fin (n - 1),
          ((4 : ℝ) • (Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
            (Pi.single j 1 : Fin n → ℝ)) (succFin i) ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt hsum).trans_eq Real.sqrt_one
      nlinarith [Real.pi_lt_four, Real.pi_pos]

private lemma transcendental_pi : Transcendental ℚ Real.pi := by
  rintro ⟨p, hp0, hp⟩
  have halgC : IsAlgebraic ℚ (Real.pi : ℂ) := ⟨p, hp0, by
    have hp' := congr_arg (algebraMap ℝ ℂ) hp
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul,
      map_pow, map_zero, IsScalarTower.algebraMap_apply ℚ ℝ ℂ] at hp' ⊢; exact hp'⟩
  have halgI : IsAlgebraic ℚ Complex.I := ⟨Polynomial.X ^ 2 + 1,
    fun h ↦ by have := congr_arg (fun q : Polynomial ℚ ↦ q.eval 0) h; simp at this, by simp⟩
  let u : integralClosure ℚ ℂ := ⟨(Real.pi : ℂ) * Complex.I,
    (isAlgebraic_iff_isIntegral.1 halgC).mul (isAlgebraic_iff_isIntegral.1 halgI)⟩
  have hu_ne : u ≠ 0 := fun h ↦ by
    have hval : (Real.pi : ℂ) * Complex.I = 0 := congr_arg Subtype.val h; simp at hval
  have hli := TauCeti.linearIndependent_exp (![0, u] : Fin 2 → integralClosure ℚ ℂ)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [hu_ne.symm])
  have h0 := (Fintype.linearIndependent_iff.1 hli (![1, 1] : Fin 2 → integralClosure ℚ ℂ)) (by
    rw [Fin.sum_univ_two]; simp [u, Complex.exp_pi_mul_I]) 0
  simp at h0

/-- Every nonzero lattice point `α ∈ M_{Γ_π}` satisfies `α - δ e₁ ∈ Γ_π` for some `δ > 0`. -/
theorem piCone_anchor_strict {n : ℕ} [NeZero n] {α : Fin n →₀ ℕ}
    (hα : α ∈ coneMonoid (piCone n) (isExponentCone_piCone n).zero_mem) (hne : α ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ toRealVec α - δ • Pi.single 0 1 ∈ piCone n := by
  let S2 : ℕ := ∑ j : Fin (n - 1), (α (succFin j)) ^ 2
  have hS2_cast : (S2 : ℝ) = ∑ j : Fin (n - 1), toRealVec α (succFin j) ^ 2 := by simp [S2]
  have hstrict : Real.pi * Real.sqrt (S2 : ℝ) < (α 0 : ℝ) := by
    refine lt_of_le_of_ne (by rw [hS2_cast]; exact hα.2) fun heq ↦ ?_
    by_cases hS20 : S2 = 0
    · rw [hS20, Nat.cast_zero, Real.sqrt_zero, mul_zero] at heq; apply hne; ext i
      by_cases hi : i = 0
      · subst hi; exact Nat.cast_eq_zero.1 heq.symm
      · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
        let idx : Fin (n - 1) := ⟨(i : ℕ) - 1, by omega⟩
        have hterm0 := (Finset.sum_eq_zero_iff.1 hS20) idx (Finset.mem_univ _)
        rw [show succFin idx = i by ext; dsimp [idx, succFin]; omega] at hterm0
        exact sq_eq_zero_iff.1 hterm0
    · exfalso; have hS2pos : (0 : ℝ) < (S2 : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hS20)
      have hrat : Real.pi ^ 2 = (((α 0 : ℚ) ^ 2 / (S2 : ℚ) : ℚ) : ℝ) := by
        push_cast; rw [eq_div_iff hS2pos.ne', ← Real.sq_sqrt (Nat.cast_nonneg S2), ← mul_pow, heq]
      exact transcendental_pi ⟨Polynomial.X ^ 2 - Polynomial.C ((α 0 : ℚ) ^ 2 / (S2 : ℚ)),
        fun h ↦ by have := congr_arg (fun p : Polynomial ℚ ↦ p.coeff 2) h; simp at this,
        by simp [hrat]⟩
  refine ⟨((α 0 : ℝ) - Real.pi * Real.sqrt (S2 : ℝ)) / 2, by linarith, fun j ↦ ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj; simp only [Pi.sub_apply, toRealVec_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, mul_one]; linarith [show 0 ≤ Real.pi * Real.sqrt (S2 : ℝ) by positivity]
    · simp only [Pi.sub_apply, toRealVec_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hj, mul_zero, sub_zero]; exact Nat.cast_nonneg _
  · have hsum_eq : ∑ j : Fin (n - 1),
        (toRealVec α - (((α 0 : ℝ) - Real.pi * Real.sqrt (S2 : ℝ)) / 2) •
          (Pi.single 0 1 : Fin n → ℝ)) (succFin j) ^ 2 = (S2 : ℝ) := by
      rw [hS2_cast]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.single_eq_of_ne (succFin_ne_zero j)]
    rw [hsum_eq]; simp only [Pi.sub_apply, toRealVec_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one]; linarith

end PiCone

/-! ### Section 5: Block-Criterion Cone Without Coordinate Axes -/

section BlockCone

/-- The exponent cone `Γ = {x ∈ ℝ₊³ : 2 x₂ ≤ x₁ ≤ 3 x₂, x₃ ≤ √(x₁ x₂)}`. -/
noncomputable def blockCone : ConvexCone ℝ (Fin 3 → ℝ) where
  carrier := {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧
    2 * x 1 ≤ x 0 ∧ x 0 ≤ 3 * x 1 ∧ x 2 ≤ Real.sqrt (x 0 * x 1)}
  smul_mem' c hc x hx := ⟨mul_nonneg hc.le hx.1, mul_nonneg hc.le hx.2.1, mul_nonneg hc.le hx.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2.2.1],
    by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2.2.2.1],
    by simp only [Pi.smul_apply, smul_eq_mul]; exact sqrt_smul_le hc.le hx.2.2.2.2.2⟩
  add_mem' x hx y hy :=
    ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, add_nonneg hx.2.2.1 hy.2.2.1,
      by simp only [Pi.add_apply]; linarith [hx.2.2.2.1, hy.2.2.2.1],
      by simp only [Pi.add_apply]; linarith [hx.2.2.2.2.1, hy.2.2.2.2.1],
      by simp only [Pi.add_apply]
         linarith [hx.2.2.2.2.2, hy.2.2.2.2.2, sqrt_mul_add_sqrt_mul_le hx.1 hx.2.1 hy.1 hy.2.1]⟩

/-- `blockCone` is an exponent cone in `ℝ₊³`. -/
theorem isExponentCone_blockCone : IsExponentCone blockCone where
  zero_mem := ⟨le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
  subset_positiveOrthant _ hx i := by fin_cases i <;> [exact hx.1; exact hx.2.1; exact hx.2.2.1]

/-- `blockCone` is closed in `ℝ³`. -/
theorem isClosed_blockCone : IsClosed (blockCone : Set (Fin 3 → ℝ)) := by
  have h1 : IsClosed (({x : Fin 3 → ℝ | 0 ≤ x 0} ∩ {x | 0 ≤ x 1}) ∩ {x | 0 ≤ x 2}) :=
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_le continuous_const (by fun_prop))
  have h2 : IsClosed (({x : Fin 3 → ℝ | 2 * x 1 ≤ x 0} ∩ {x | x 0 ≤ 3 * x 1}) ∩
      {x | x 2 ≤ Real.sqrt (x 0 * x 1)}) :=
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  convert h1.inter h2 using 1; ext x; simp [blockCone, and_assoc]

/-- `blockCone` contains none of the standard basis vectors `e_j`. -/
theorem single_notMem_blockCone (j : Fin 3) : Pi.single j (1 : ℝ) ∉ blockCone := by
  intro h; have h1 := h.2.2.2.1; have h2 := h.2.2.2.2.1; have h3 := h.2.2.2.2.2
  fin_cases j <;> simp at h1 h2 h3 <;> linarith

/-- Lattice exponent witnesses `(2,1,0)`, `(3,1,0)`, and `(2,1,1)` in `M_{Γ}`. -/
theorem blockCone_lattice_witnesses :
    Finsupp.equivFunOnFinite.symm ![2, 1, 0] ∈
      coneMonoid blockCone isExponentCone_blockCone.zero_mem ∧
    Finsupp.equivFunOnFinite.symm ![3, 1, 0] ∈
      coneMonoid blockCone isExponentCone_blockCone.zero_mem ∧
    Finsupp.equivFunOnFinite.symm ![2, 1, 1] ∈
      coneMonoid blockCone isExponentCone_blockCone.zero_mem := by
  refine ⟨⟨by simp, by simp, by simp, by simp, by norm_num, by simp [Real.sqrt_nonneg]⟩,
    ⟨by simp, by simp, by simp, by norm_num, by norm_num, by simp [Real.sqrt_nonneg]⟩,
    ⟨by simp, by simp, by simp, by norm_num, by norm_num, ?_⟩⟩
  simp only [toRealVec_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one]
  have h2 : (![2, 1, 1] 2 : ℕ) = 1 := rfl
  rw [h2, Nat.cast_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)

end BlockCone

/-! ### Section 6: Compact Convex Set Generating a Non-Closed Cone -/

section NonclosedCone

/-- The compact convex set `S = {x ∈ ℝ₊² : 0 ≤ x₁ ≤ 1, x₂ ≤ x₁ (1 - x₁)}`. -/
def nonclosedRaySet : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 * (1 - x 0)}

/-- Zero lies in `nonclosedRaySet`. -/
theorem zero_mem_nonclosedRaySet : (0 : Fin 2 → ℝ) ∈ nonclosedRaySet :=
  ⟨le_rfl, zero_le_one, le_rfl, by simp⟩

/-- `nonclosedRaySet` is compact in `ℝ²`. -/
theorem isCompact_nonclosedRaySet : IsCompact nonclosedRaySet := by
  have hclosed : IsClosed nonclosedRaySet := by
    have h1 : IsClosed ({x : Fin 2 → ℝ | 0 ≤ x 0} ∩ {x | x 0 ≤ 1}) :=
      (isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const)
    have h2 : IsClosed ({x : Fin 2 → ℝ | 0 ≤ x 1} ∩ {x | x 1 ≤ x 0 * (1 - x 0)}) :=
      (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
    convert h1.inter h2 using 1; ext x; simp [nonclosedRaySet, and_assoc]
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]; refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i
  · change ‖x 0‖ ≤ 1; rw [Real.norm_of_nonneg hx.1]; exact hx.2.1
  · change ‖x 1‖ ≤ 1; rw [Real.norm_of_nonneg hx.2.2.1]; nlinarith [hx.1, hx.2.1, hx.2.2.2]

/-- `nonclosedRaySet` is convex in `ℝ²`. -/
theorem convex_nonclosedRaySet : Convex ℝ nonclosedRaySet := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1],
    add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hid : (a * x 0 + b * y 0) * (1 - (a * x 0 + b * y 0)) -
      (a * (x 0 * (1 - x 0)) + b * (y 0 * (1 - y 0))) =
      a * b * (x 0 - y 0) ^ 2 + (1 - (a + b)) * (a * x 0 ^ 2 + b * y 0 ^ 2) := by ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb]

/-- Explicit formula `ℝ₊ S = {0} ∪ {x ∈ ℝ² : x₁ > 0, 0 ≤ x₂ < x₁}`. -/
theorem coneOfSet_nonclosedRaySet :
    (coneOfSet nonclosedRaySet : Set (Fin 2 → ℝ)) =
      ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ∪ {x | 0 < x 0 ∧ 0 ≤ x 1 ∧ x 1 < x 0} := by
  ext x
  rw [SetLike.mem_coe, mem_coneOfSet_of_convex convex_nonclosedRaySet zero_mem_nonclosedRaySet]
  simp only [mem_union, mem_singleton_iff, mem_ofPred_eq]; constructor
  · rintro ⟨t, s, ht, hs, rfl⟩; rcases ht.eq_or_lt with rfl | htpos
    · left; simp
    · rcases hs.1.eq_or_lt with hs0 | hs0pos
      · left; have hs1 : s 1 = 0 := le_antisymm (by nlinarith [hs.2.2.2, hs0.symm]) hs.2.2.1
        ext i; fin_cases i <;> simp [hs0.symm, hs1]
      · right; refine ⟨mul_pos htpos hs0pos, mul_nonneg htpos.le hs.2.2.1, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hs.2.2.2, mul_pos hs0pos hs0pos]
  · rintro (rfl | ⟨hx0, hx1, hx10⟩)
    · exact ⟨0, 0, le_rfl, zero_mem_nonclosedRaySet, by simp⟩
    · let δ : ℝ := (x 0 - x 1) / x 0; have hδpos : 0 < δ := div_pos (sub_pos.2 hx10) hx0
      have hδle1 : δ ≤ 1 := (div_le_one hx0).2 (by linarith)
      let t : ℝ := x 0 / δ; have htpos : 0 < t := div_pos hx0 hδpos; let s : Fin 2 → ℝ := t⁻¹ • x
      have hs0 : s 0 = δ := by dsimp [s, t]; rw [inv_div, div_mul_cancel₀ _ hx0.ne']
      have hs1 : s 1 = δ * (x 1 / x 0) := by dsimp [s, t]; rw [inv_div]; ring
      refine ⟨t, s, htpos.le, ⟨by linarith, by linarith,
        by rw [hs1]; exact mul_nonneg hδpos.le (div_nonneg hx1 hx0.le),
        by rw [hs0, hs1, show 1 - δ = x 1 / x 0 by dsimp [δ]; rw [one_sub_div hx0.ne']; ring]⟩, ?_⟩
      ext i; fin_cases i <;> simp [s, Pi.smul_apply, smul_eq_mul, htpos.ne']

/-- The generated cone `ℝ₊ S` is not closed. -/
theorem not_isClosed_coneOfSet_nonclosedRaySet :
    ¬ IsClosed (coneOfSet nonclosedRaySet : Set (Fin 2 → ℝ)) := by
  intro hclosed; let u (k : ℕ) : Fin 2 → ℝ := ![1, 1 - 1 / ((k : ℝ) + 1)]
  have hu_mem (k : ℕ) : u k ∈ (coneOfSet nonclosedRaySet : Set (Fin 2 → ℝ)) := by
    rw [coneOfSet_nonclosedRaySet]; right; have hk : 0 < (k : ℝ) + 1 := by positivity
    refine ⟨zero_lt_one, ?_, ?_⟩
    · change 0 ≤ 1 - 1 / ((k : ℝ) + 1); linarith [(div_le_one hk).2 (by linarith : (1 : ℝ) ≤ k + 1)]
    · change 1 - 1 / ((k : ℝ) + 1) < 1; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have htend : Tendsto u atTop (𝓝 (![1, 1] : Fin 2 → ℝ)) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simp [u]
    · simpa [u] using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rcases (coneOfSet_nonclosedRaySet ▸ hclosed.mem_of_tendsto htend
    (Eventually.of_forall hu_mem)) with h0 | hlt
  · have := congr_fun h0 0; simp at this
  · have := hlt.2.2; simp at this

/-- The polynomial algebra `𝒫^S` for `S = {x ∈ ℝ₊² : x₁ ≤ 1, x₂ ≤ x₁(1 - x₁)}` is not
finitely generated. -/
theorem not_fg_polySet_nonclosedRaySet :
    ¬ (polyCone (coneOfSet nonclosedRaySet)
      (ConvexCone.subset_hull zero_mem_nonclosedRaySet)).FG := by
  rintro ⟨S, hS⟩; let G : Finset (Fin 2 →₀ ℕ) := S.biUnion MvPolynomial.support
  have hG_cone (β : Fin 2 →₀ ℕ) (hβ : β ∈ G) : β = 0 ∨ β 1 < β 0 := by
    have hmem := biUnion_support_mem_cone hS hβ
    rw [← SetLike.mem_coe, coneOfSet_nonclosedRaySet] at hmem
    rcases hmem with h0 | hlt
    · exact Or.inl (toRealVec_injective (by simpa using h0))
    · exact Or.inr (Nat.cast_lt.1 hlt.2.2)
  let M : ℕ := G.sup (fun β ↦ β 0) + 1
  have hbound : ∀ δ ∈ AddSubmonoid.closure (G : Set (Fin 2 →₀ ℕ)),
      (δ 0 : ℝ) ≤ (M : ℝ) * ((δ 0 : ℝ) - (δ 1 : ℝ)) := by
    intro δ hδ; induction hδ using AddSubmonoid.closure_induction with
    | mem β hβ =>
      rcases hG_cone β hβ with rfl | hlt
      · simp
      · have hleM : (β 0 : ℝ) ≤ (M : ℝ) :=
          Nat.cast_le.2 ((Finset.le_sup (f := fun γ : Fin 2 →₀ ℕ ↦ γ 0) hβ).trans (Nat.le_succ _))
        have hdiff1 : (1 : ℝ) ≤ (β 0 : ℝ) - (β 1 : ℝ) := by
          have : ((β 1 + 1 : ℕ) : ℝ) ≤ (β 0 : ℝ) := Nat.cast_le.2 hlt; push_cast at this; linarith
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
      linarith [show (M : ℝ) * (((x 0 : ℝ) + (y 0 : ℝ)) - ((x 1 : ℝ) + (y 1 : ℝ))) =
        (M : ℝ) * ((x 0 : ℝ) - (x 1 : ℝ)) + (M : ℝ) * ((y 0 : ℝ) - (y 1 : ℝ)) by ring]
  let γM : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![M + 1, M]
  have hγM0 : (γM 0 : ℝ) = (M : ℝ) + 1 := by simp [γM]
  have hγM1 : (γM 1 : ℝ) = (M : ℝ) := by simp [γM]
  have hγM_cone : toRealVec γM ∈ (coneOfSet nonclosedRaySet : Set (Fin 2 → ℝ)) := by
    rw [coneOfSet_nonclosedRaySet]; right
    refine ⟨?_, ?_, ?_⟩
    · rw [toRealVec_apply, hγM0]; positivity
    · rw [toRealVec_apply, hγM1]; exact Nat.cast_nonneg M
    · rw [toRealVec_apply, toRealVec_apply, hγM0, hγM1]; linarith
  have hγM_bound := hbound γM (support_subset_closure_biUnion S
    (by rw [hS]; exact monomial_mem_polyCone hγM_cone 1) (α := γM) (by simp))
  rw [hγM0, hγM1] at hγM_bound; ring_nf at hγM_bound; linarith

end NonclosedCone

end Papers.arxiv_2610_21181
