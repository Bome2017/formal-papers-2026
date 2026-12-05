module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2611_11442.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Whitney Covering and Smooth Partition of Unity

Formalizes Section 3.1 Lemma `lem:whitney_covering` (`main.tex`,
lines 326--360) of Xin--Xie--Gong (`arXiv:2611.11442v2`) on a bounded open set
`Ω ⊆ ℝ^d` (`EuclideanSpace ℝ (Fin d)`, `0 < d`):

* Closed axis-aligned cubes `closedCube` and open cubes `openCube`.
* Maximal good dyadic Whitney cubes `WhitneyIndex Ω`, with closed cubes `whitneyCube i`
  (pairwise disjoint interiors, union `Ω`) and concentric `(9 / 8)`-dilated open cubes
  `whitneyOpenCube i` (compactly contained in `Ω`, locally finite cover of `Ω`, bounded
  overlap `≤ whitneyOverlapConst d`, and two-sided boundary-distance equivalence
  `whitneyLowerConst d * ℓ_i ≤ boundaryDist Ω x ≤ whitneyUpperConst d * ℓ_i`).
* Smooth partition of unity `whitneyPartition hd hΩ_bdd i : 𝓓(whitneyOpenCube i, ℝ)`
  satisfying `0 ≤ ψ_i ≤ 1`, `∑' i, ψ_i x = 1` on `Ω`,
  `‖∇ ψ_i(x)‖ ≤ whitneyGradConst d * ℓ_i⁻¹`, and
  `boundaryDist Ω x * ‖∇ ψ_i(x)‖ ≤ whitneyWeightedGradConst d`.
* Packaging theorem `lem_whitney_covering`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace RealInnerProductSpace Topology

section Cubes

variable {d : ℕ}

/-- Closed axis-aligned cube in `ℝ^d` with center `c` and side length `ℓ`. -/
def closedCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, |x j - c j| ≤ ℓ / 2}

/-- Unfolding identity for `closedCube`. -/
theorem closedCube_def (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    closedCube c ℓ = {x | ∀ j : Fin d, |x j - c j| ≤ ℓ / 2} := by unfold closedCube; rfl

/-- Membership characterization for `closedCube`. -/
@[simp] theorem mem_closedCube_iff {c x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} :
    x ∈ closedCube c ℓ ↔ ∀ j : Fin d, |x j - c j| ≤ ℓ / 2 := by unfold closedCube; rfl

/-- Open axis-aligned cube in `ℝ^d` with center `c` and side length `ℓ`. -/
def openCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | ∀ j : Fin d, |x j - c j| < ℓ / 2}, by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |x j - c j| < ℓ / 2} =
      ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x j - c j| < ℓ / 2} by ext x; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).sub continuous_const).abs continuous_const⟩

/-- Carrier set of `openCube`. -/
theorem coe_openCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ j : Fin d, |x j - c j| < ℓ / 2} := by unfold openCube; rfl

/-- Membership characterization for `openCube`. -/
theorem mem_openCube_iff {c x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} :
    x ∈ (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ j : Fin d, |x j - c j| < ℓ / 2 := by unfold openCube; rfl

theorem mem_openCube_self (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    c ∈ (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) := fun _ ↦ by simpa using half_pos hℓ

theorem openCube_nonempty (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).Nonempty := ⟨c, mem_openCube_self c hℓ⟩

theorem openCube_subset_closedCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedCube c ℓ :=
  fun _ hx j ↦ ((mem_openCube_iff.mp hx) j).le

theorem closedCube_subset_openCube (c : EuclideanSpace ℝ (Fin d)) {ℓ₁ ℓ₂ : ℝ} (h : ℓ₁ < ℓ₂) :
    closedCube c ℓ₁ ⊆ (openCube c ℓ₂ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun _ hx j ↦ lt_of_le_of_lt ((mem_closedCube_iff.mp hx) j) (div_lt_div_of_pos_right h two_pos)

theorem isClosed_closedCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    IsClosed (closedCube c ℓ) := by
  rw [show closedCube c ℓ = ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x j - c j| ≤ ℓ / 2}
    by ext x; simp]
  exact isClosed_iInter fun j ↦ isClosed_le
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).sub continuous_const).abs continuous_const

theorem dist_le_of_mem_closedCube {c x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx : x ∈ closedCube c ℓ) : dist x c ≤ Real.sqrt d * ℓ / 2 := by
  rw [dist_eq_norm]; refine le_of_sq_le_sq ?_ (by positivity); rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun j _ ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mem_closedCube_iff.mp hx j) 2 :
      (∑ j : Fin d, ‖x j - c j‖ ^ 2) ≤ ∑ _j : Fin d, (ℓ / 2) ^ 2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (Real.sqrt d * ℓ / 2) ^ 2 = (d : ℝ) * (ℓ / 2) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring]

theorem isBounded_closedCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    IsBounded (closedCube c ℓ) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact isBounded_iff_forall_norm_le.mpr
      ⟨0, fun x _ ↦ by rw [Subsingleton.elim x 0, norm_zero]⟩
  · by_cases hℓ : 0 ≤ ℓ
    · refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + Real.sqrt d * ℓ / 2, fun x hx ↦ ?_⟩
      have h1 := norm_add_le (x - c) c
      have h2 := dist_le_of_mem_closedCube hℓ hx
      rw [sub_add_cancel] at h1; rw [dist_eq_norm] at h2; linarith
    · rw [show closedCube c ℓ = ∅ by
        ext x; simp only [mem_closedCube_iff, mem_empty_iff_false, iff_false, not_forall, not_le]
        exact ⟨⟨0, Nat.pos_of_ne_zero hd0⟩,
          lt_of_lt_of_le (div_neg_of_neg_of_pos (not_le.mp hℓ) two_pos) (abs_nonneg _)⟩]
      exact isBounded_empty

theorem isCompact_closedCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    IsCompact (closedCube c ℓ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedCube c ℓ) (isBounded_closedCube c ℓ)

theorem closure_openCube (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    closure (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) = closedCube c ℓ := by
  refine le_antisymm (closure_minimal (openCube_subset_closedCube c ℓ) (isClosed_closedCube c ℓ))
    fun x hx ↦ mem_closure_iff_seq_limit.mpr
      ⟨fun n : ℕ ↦ c + (1 - 1 / ((n : ℝ) + 2)) • (x - c), fun n ↦ ?_, ?_⟩
  · rw [mem_openCube_iff]; intro j
    have hc1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    have hc2 : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
    rw [show (c + (1 - 1 / ((n : ℝ) + 2)) • (x - c)) j - c j =
        (1 - 1 / ((n : ℝ) + 2)) * (x j - c j) by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul], abs_mul, abs_of_nonneg hc1]
    exact (mul_le_mul_of_nonneg_left (mem_closedCube_iff.mp hx j) hc1).trans_lt
      ((mul_lt_mul_of_pos_right hc2 (half_pos hℓ)).trans_eq (one_mul _))
  · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    simpa using (tendsto_const_nhds (x := c)).add (htend.smul (tendsto_const_nhds (x := x - c)))

theorem interior_closedCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    interior (closedCube c ℓ) = (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine subset_antisymm ?_
    (interior_maximal (openCube_subset_closedCube c ℓ) (openCube c ℓ).isOpen)
  intro x hx; rw [mem_openCube_iff]; intro j
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx; obtain ⟨r, hr_pos, hr_sub⟩ := hx
  let δ := r / 2; have hδ_pos : 0 < δ := half_pos hr_pos
  have hpm : ∀ s : ℝ, |s| = 1 → |(x j - c j) + s * δ| ≤ ℓ / 2 := fun s hs ↦ by
    have hmem : x + (s * δ) • EuclideanSpace.single j (1 : ℝ) ∈ closedCube c ℓ := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
        Real.norm_eq_abs, norm_one, mul_one, abs_mul, hs, one_mul, abs_of_pos hδ_pos]
      exact half_lt_self hr_pos
    simpa [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, add_sub_right_comm] using
      mem_closedCube_iff.mp hmem j
  have h1 := hpm 1 abs_one; have h2 := hpm (-1) (by norm_num)
  rw [one_mul] at h1; rw [neg_one_mul, ← sub_eq_add_neg] at h2
  rcases le_or_gt 0 (x j - c j) with hnn | hneg
  · rw [abs_of_nonneg (add_nonneg hnn hδ_pos.le)] at h1; rw [abs_of_nonneg hnn]; linarith
  · rw [abs_of_neg (sub_neg.mpr (lt_trans hneg hδ_pos))] at h2; rw [abs_of_neg hneg]; linarith

end Cubes

section DyadicGrid

variable {d : ℕ}

/-- Side length `2^(-k)` of a dyadic cube at scale `k : ℤ`. -/
def dyadicSide (k : ℤ) : ℝ := (2 : ℝ) ^ (-k)

/-- Unfolding identity for `dyadicSide`. -/
theorem dyadicSide_def (k : ℤ) : dyadicSide k = (2 : ℝ) ^ (-k) := by unfold dyadicSide; rfl

theorem dyadicSide_pos (k : ℤ) : 0 < dyadicSide k := by rw [dyadicSide_def]; positivity

/-- Center of the dyadic cube `(k, m) : ℤ × (Fin d → ℤ)`. -/
def dyadicCenter (k : ℤ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (2 : ℝ) ^ (-k) * ((m j : ℝ) + 1 / 2))

/-- Unfolding identity for `dyadicCenter`. -/
theorem dyadicCenter_def (k : ℤ) (m : Fin d → ℤ) :
    dyadicCenter k m = WithLp.toLp 2 (fun j ↦ (2 : ℝ) ^ (-k) * ((m j : ℝ) + 1 / 2)) := by
  unfold dyadicCenter; rfl

/-- Coordinate evaluation for `dyadicCenter`. -/
@[simp] theorem dyadicCenter_apply (k : ℤ) (m : Fin d → ℤ) (j : Fin d) :
    dyadicCenter k m j = (2 : ℝ) ^ (-k) * ((m j : ℝ) + 1 / 2) := by unfold dyadicCenter; rfl

/-- Parent dyadic cube of `(k, m)`. -/
def dyadicParent (p : ℤ × (Fin d → ℤ)) : ℤ × (Fin d → ℤ) := (p.1 - 1, fun j ↦ p.2 j / 2)

/-- Unfolding identity for `dyadicParent`. -/
theorem dyadicParent_def (p : ℤ × (Fin d → ℤ)) :
    dyadicParent p = (p.1 - 1, fun j ↦ p.2 j / 2) := by unfold dyadicParent; rfl

/-- Scale of `dyadicParent`. -/
@[simp] theorem dyadicParent_fst (p : ℤ × (Fin d → ℤ)) : (dyadicParent p).1 = p.1 - 1 := by
  unfold dyadicParent; rfl

/-- Grid index of `dyadicParent`. -/
@[simp] theorem dyadicParent_snd (p : ℤ × (Fin d → ℤ)) (j : Fin d) :
    (dyadicParent p).2 j = p.2 j / 2 := by unfold dyadicParent; rfl

private def dyadicAncestor (n : ℕ) (p : ℤ × (Fin d → ℤ)) : ℤ × (Fin d → ℤ) :=
  dyadicParent^[n] p

private lemma dyadicAncestor_fst (n : ℕ) (p : ℤ × (Fin d → ℤ)) :
    (dyadicAncestor n p).1 = p.1 - (n : ℤ) := by
  induction n with
  | zero => simp [dyadicAncestor]
  | succ n ih =>
    rw [dyadicAncestor, Function.iterate_succ_apply']
    change (dyadicParent (dyadicAncestor n p)).1 = p.1 - ((n + 1 : ℕ) : ℤ)
    rw [dyadicParent_fst, ih]; omega

/-- A dyadic cube `p = (k, m)` is *good* for `Ω` if its center lies in `Ω` and
`3 √d 2^(-k) < δ(c(k, m))`. -/
def IsGoodCube (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℤ × (Fin d → ℤ)) : Prop :=
  dyadicCenter p.1 p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    3 * Real.sqrt d * dyadicSide p.1 < boundaryDist Ω (dyadicCenter p.1 p.2)

/-- Unfolding identity for `IsGoodCube`. -/
theorem isGoodCube_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℤ × (Fin d → ℤ)) :
    IsGoodCube Ω p ↔ dyadicCenter p.1 p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      3 * Real.sqrt d * dyadicSide p.1 < boundaryDist Ω (dyadicCenter p.1 p.2) := by
  unfold IsGoodCube; rfl

/-- Characterization of `IsGoodCube`. -/
theorem isGoodCube_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℤ × (Fin d → ℤ)} :
    IsGoodCube Ω p ↔ dyadicCenter p.1 p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      3 * Real.sqrt d * dyadicSide p.1 < boundaryDist Ω (dyadicCenter p.1 p.2) := by
  unfold IsGoodCube; rfl

/-- A dyadic cube is *maximal good* if it is good and its parent is not good. -/
def IsMaximalGoodCube (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℤ × (Fin d → ℤ)) : Prop :=
  IsGoodCube Ω p ∧ ¬ IsGoodCube Ω (dyadicParent p)

/-- Unfolding identity for `IsMaximalGoodCube`. -/
theorem isMaximalGoodCube_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℤ × (Fin d → ℤ)) :
    IsMaximalGoodCube Ω p ↔ IsGoodCube Ω p ∧ ¬ IsGoodCube Ω (dyadicParent p) := by
  unfold IsMaximalGoodCube; rfl

/-- Characterization of `IsMaximalGoodCube`. -/
theorem isMaximalGoodCube_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℤ × (Fin d → ℤ)} :
    IsMaximalGoodCube Ω p ↔ IsGoodCube Ω p ∧ ¬ IsGoodCube Ω (dyadicParent p) := by
  unfold IsMaximalGoodCube; rfl

private lemma dyadicSide_pred (k : ℤ) : dyadicSide (k - 1) = 2 * dyadicSide k := by
  rw [dyadicSide_def, dyadicSide_def, show -(k - 1) = -k + 1 by ring,
    zpow_add₀ (by norm_num), zpow_one, mul_comm]

private lemma closedCube_dyadic_iff {k : ℤ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube (dyadicCenter k m) (dyadicSide k) ↔
      ∀ j : Fin d, (2 : ℝ) ^ (-k) * (m j : ℝ) ≤ x j ∧
        x j ≤ (2 : ℝ) ^ (-k) * ((m j : ℝ) + 1) := by
  simp only [mem_closedCube_iff, dyadicCenter_apply, dyadicSide_def]
  exact forall_congr' fun j ↦ by
    rw [abs_sub_le_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma openCube_dyadic_iff {k : ℤ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (openCube (dyadicCenter k m) (dyadicSide k) : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ j : Fin d, (2 : ℝ) ^ (-k) * (m j : ℝ) < x j ∧
        x j < (2 : ℝ) ^ (-k) * ((m j : ℝ) + 1) := by
  simp only [mem_openCube_iff, dyadicCenter_apply, dyadicSide_def]
  exact forall_congr' fun j ↦ by
    rw [abs_sub_lt_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma dyadic_parent_bounds (p : ℤ × (Fin d → ℤ)) (j : Fin d) :
    (2 : ℝ) ^ (-(p.1 - 1)) * (p.2 j / 2 : ℤ) ≤ (2 : ℝ) ^ (-p.1) * (p.2 j : ℝ) ∧
      (2 : ℝ) ^ (-p.1) * ((p.2 j : ℝ) + 1) ≤ (2 : ℝ) ^ (-(p.1 - 1)) * ((p.2 j / 2 : ℤ) + 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-p.1) := by positivity
  have hpow : (2 : ℝ) ^ (-(p.1 - 1)) = 2 * (2 : ℝ) ^ (-p.1) := dyadicSide_pred p.1
  have hlow : (2 : ℝ) * (p.2 j / 2 : ℤ) ≤ p.2 j := by
    exact_mod_cast (by omega : 2 * (p.2 j / 2) ≤ p.2 j)
  have hhigh : (p.2 j : ℝ) + 1 ≤ 2 * ((p.2 j / 2 : ℤ) + 1) := by
    exact_mod_cast (by omega : p.2 j + 1 ≤ 2 * (p.2 j / 2 + 1))
  rw [hpow]; exact ⟨by nlinarith, by nlinarith⟩

private lemma dist_dyadicCenter_dyadicParent_le (p : ℤ × (Fin d → ℤ)) :
    dist (dyadicCenter p.1 p.2) (dyadicCenter (dyadicParent p).1 (dyadicParent p).2) ≤
      Real.sqrt d * dyadicSide p.1 / 2 := by
  refine dist_le_of_mem_closedCube (dyadicSide_pos p.1).le ?_
  rw [mem_closedCube_iff]; intro j
  simp only [dyadicCenter_apply, dyadicParent_fst, dyadicParent_snd, dyadicSide_def]
  rw [show (2 : ℝ) ^ (-(p.1 - 1)) = 2 * (2 : ℝ) ^ (-p.1) from dyadicSide_pred p.1]
  have hdiv : (p.2 j : ℝ) = 2 * (p.2 j / 2 : ℤ) + (p.2 j % 2 : ℤ) := by
    exact_mod_cast (Int.mul_ediv_add_emod (p.2 j) 2).symm
  have hdiff : (2 : ℝ) ^ (-p.1) * ((p.2 j : ℝ) + 1 / 2) -
      2 * (2 : ℝ) ^ (-p.1) * (((p.2 j / 2 : ℤ) : ℝ) + 1 / 2) =
      (2 : ℝ) ^ (-p.1) * ((p.2 j % 2 : ℤ) - 1 / 2) := by rw [hdiv]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-p.1))]
  rcases (by omega : p.2 j % 2 = 0 ∨ p.2 j % 2 = 1) with h | h <;>
    simp [h] <;> norm_num <;> linarith

private lemma isGoodCube_of_isGoodCube_dyadicParent {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℤ × (Fin d → ℤ)} (hp : IsGoodCube Ω (dyadicParent p)) : IsGoodCube Ω p := by
  rw [isGoodCube_iff] at hp ⊢; obtain ⟨hc_mem, hc_bd⟩ := hp
  have hdist := dist_dyadicCenter_dyadicParent_le p
  rw [show dyadicSide (dyadicParent p).1 = 2 * dyadicSide p.1 by simp [dyadicSide_pred]] at hc_bd
  have hside_pos : 0 < dyadicSide p.1 := dyadicSide_pos p.1
  have hsqrt_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hdist_lt :
      dist (dyadicCenter p.1 p.2) (dyadicCenter (dyadicParent p).1 (dyadicParent p).2) <
        boundaryDist Ω (dyadicCenter (dyadicParent p).1 (dyadicParent p).2) :=
    lt_of_le_of_lt (hdist.trans (by nlinarith)) hc_bd
  refine ⟨ball_subset_of_le_boundaryDist hc_mem le_rfl (Metric.mem_ball.mpr hdist_lt), ?_⟩
  have hlip := abs_boundaryDist_sub_le Ω (dyadicCenter (dyadicParent p).1 (dyadicParent p).2)
    (dyadicCenter p.1 p.2)
  rw [dist_comm] at hlip; linarith [(abs_le.mp hlip).2]

private lemma isGoodCube_of_isGoodCube_dyadicAncestor {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {p : ℤ × (Fin d → ℤ)} (hn : IsGoodCube Ω (dyadicAncestor n p)) : IsGoodCube Ω p := by
  induction n generalizing p with
  | zero => simpa [dyadicAncestor] using hn
  | succ _ ih =>
    rw [dyadicAncestor, Function.iterate_succ_apply'] at hn
    exact ih (isGoodCube_of_isGoodCube_dyadicParent hn)

private lemma isGoodCube_of_isGoodCube_dyadicAncestor_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {m n : ℕ} (hmn : m ≤ n) {p : ℤ × (Fin d → ℤ)} (hn : IsGoodCube Ω (dyadicAncestor n p)) :
    IsGoodCube Ω (dyadicAncestor m p) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [show dyadicAncestor (m + r) p = dyadicAncestor r (dyadicAncestor m p) from by
    simp only [dyadicAncestor]; rw [add_comm, Function.iterate_add_apply]] at hn
  exact isGoodCube_of_isGoodCube_dyadicAncestor hn

private lemma boundaryDist_le_of_isBounded (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Ω x ≤ M := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (|R| + 1)
  have hx₀_not : x₀ ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun hx₀ ↦ by
    have hmem := hR hx₀
    rw [mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hmem
    linarith [le_abs_self R]
  refine ⟨|R| + (|R| + 1) + 1, by positivity, fun x hx ↦ ?_⟩
  rw [boundaryDist_def, Metric.infDist_frontier_eq_infDist_compl Ω.isOpen hx]
  have hxR : ‖x‖ ≤ |R| := (dist_zero_right x ▸ mem_closedBall.mp (hR hx)).trans (le_abs_self R)
  have hx₀_norm : ‖x₀‖ = |R| + 1 := by
    simp [x₀, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |R| + 1)]
  linarith [Metric.infDist_le_dist_of_mem (s := (Ω : Set (EuclideanSpace ℝ (Fin d)))ᶜ) (x := x)
    hx₀_not, (dist_eq_norm x x₀).le.trans (norm_sub_le x x₀)]

private lemma exists_not_isGoodCube_dyadicAncestor (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (p : ℤ × (Fin d → ℤ)) :
    ∃ n : ℕ, ¬ IsGoodCube Ω (dyadicAncestor n p) := by
  obtain ⟨M, _, hM⟩ := boundaryDist_le_of_isBounded hd hΩ_bdd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hside_pos : 0 < dyadicSide p.1 := dyadicSide_pos p.1
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (3 * Real.sqrt d * dyadicSide p.1))
  refine ⟨n, fun hgood ↦ ?_⟩
  rw [isGoodCube_iff] at hgood; have hbd_le := hM _ hgood.1
  have hside_eq : dyadicSide (dyadicAncestor n p).1 = (2 : ℝ) ^ n * dyadicSide p.1 := by
    rw [dyadicSide_def, dyadicSide_def, dyadicAncestor_fst,
      show -(p.1 - (n : ℤ)) = (n : ℤ) + (-p.1) by ring, zpow_add₀ (by norm_num), zpow_natCast]
  have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hdiv := (div_lt_iff₀ (by positivity : 0 < 3 * Real.sqrt d * dyadicSide p.1)).mp
    (lt_of_lt_of_le hn h2n)
  have hlt : M < 3 * Real.sqrt d * dyadicSide (dyadicAncestor n p).1 := by rw [hside_eq]; linarith
  linarith [hgood.2]

private lemma mem_closedCube_dyadicAncestor {n : ℕ} {p : ℤ × (Fin d → ℤ)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube (dyadicCenter p.1 p.2) (dyadicSide p.1)) :
    x ∈ closedCube (dyadicCenter (dyadicAncestor n p).1 (dyadicAncestor n p).2)
      (dyadicSide (dyadicAncestor n p).1) := by
  induction n with
  | zero => simpa [dyadicAncestor] using hx
  | succ _ ih =>
    rw [dyadicAncestor, Function.iterate_succ_apply']
    rw [closedCube_dyadic_iff] at ih ⊢; intro j
    obtain ⟨hl, hh⟩ := dyadic_parent_bounds _ j; obtain ⟨h1, h2⟩ := ih j
    exact ⟨hl.trans h1, h2.trans hh⟩

private lemma mem_openCube_dyadicAncestor {n : ℕ} {p : ℤ × (Fin d → ℤ)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (openCube (dyadicCenter p.1 p.2) (dyadicSide p.1) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ (openCube (dyadicCenter (dyadicAncestor n p).1 (dyadicAncestor n p).2)
      (dyadicSide (dyadicAncestor n p).1) : Set (EuclideanSpace ℝ (Fin d))) := by
  induction n with
  | zero => simpa [dyadicAncestor] using hx
  | succ _ ih =>
    rw [dyadicAncestor, Function.iterate_succ_apply']
    rw [openCube_dyadic_iff] at ih ⊢; intro j
    obtain ⟨hl, hh⟩ := dyadic_parent_bounds _ j; obtain ⟨h1, h2⟩ := ih j
    exact ⟨lt_of_le_of_lt hl h1, lt_of_lt_of_le h2 hh⟩

private lemma exists_isMaximalGoodCube_of_mem (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ p : ℤ × (Fin d → ℤ), IsMaximalGoodCube Ω p ∧
      x ∈ closedCube (dyadicCenter p.1 p.2) (dyadicSide p.1) := by
  have hr_pos : 0 < boundaryDist Ω x := boundaryDist_pos_of_isBounded hd hΩ_bdd hx
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * Real.sqrt d / boundaryDist Ω x)
  let p : ℤ × (Fin d → ℤ) := ((K : ℤ), fun j ↦ Int.floor (x j * (2 : ℝ) ^ (K : ℤ)))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (K : ℤ) := by positivity
  have hx_mem : x ∈ closedCube (dyadicCenter p.1 p.2) (dyadicSide p.1) := by
    rw [closedCube_dyadic_iff]; intro j
    have hf1 : (p.2 j : ℝ) ≤ x j * (2 : ℝ) ^ (K : ℤ) := Int.floor_le _
    have hf2 : x j * (2 : ℝ) ^ (K : ℤ) < (p.2 j : ℝ) + 1 := Int.lt_floor_add_one _
    rw [show p.1 = (K : ℤ) from rfl, zpow_neg]
    exact ⟨(mul_le_mul_of_nonneg_left hf1 (by positivity)).trans_eq (by field_simp [h2k_pos.ne']),
      (by field_simp [h2k_pos.ne'] :
        x j = ((2 : ℝ) ^ (K : ℤ))⁻¹ * (x j * (2 : ℝ) ^ (K : ℤ))).trans_le
        (mul_le_mul_of_nonneg_left hf2.le (by positivity))⟩
  have hside_lt : 4 * Real.sqrt d * dyadicSide p.1 < boundaryDist Ω x := by
    have hK2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    have hdiv := (div_lt_iff₀ hr_pos).mp (lt_of_lt_of_le hK hK2)
    rw [dyadicSide_def, show p.1 = (K : ℤ) from rfl, zpow_neg, zpow_natCast]
    exact (mul_lt_mul_of_pos_right
      (by linarith : 4 * Real.sqrt d < (2 : ℝ) ^ K * boundaryDist Ω x)
      (by positivity : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹)).trans_eq (by field_simp)
  have hgood0 : IsGoodCube Ω p := by
    rw [isGoodCube_iff]
    have hdist_xc : dist (dyadicCenter p.1 p.2) x ≤ Real.sqrt d * dyadicSide p.1 / 2 := by
      rw [dist_comm]; exact dist_le_of_mem_closedCube (dyadicSide_pos p.1).le hx_mem
    have hdist_lt := hdist_xc.trans_lt (lt_trans (by nlinarith [dyadicSide_pos p.1]) hside_lt)
    refine ⟨ball_subset_of_le_boundaryDist hx le_rfl (Metric.mem_ball.mpr hdist_lt), ?_⟩
    have hlip := abs_boundaryDist_sub_le Ω x (dyadicCenter p.1 p.2)
    rw [dist_comm] at hlip; linarith [(abs_le.mp hlip).2, dyadicSide_pos p.1]
  classical
  have hex_not := exists_not_isGoodCube_dyadicAncestor hd hΩ_bdd p
  let n₀ := Nat.find hex_not
  have hn₀_not : ¬ IsGoodCube Ω (dyadicAncestor n₀ p) := Nat.find_spec hex_not
  have hn₀_pos : 0 < n₀ := by
    by_contra h0; rw [show n₀ = 0 by omega, dyadicAncestor] at hn₀_not; exact hn₀_not hgood0
  have hn₁_succ : dyadicParent (dyadicAncestor (n₀ - 1) p) = dyadicAncestor n₀ p := by
    rw [dyadicAncestor, dyadicAncestor, ← Function.iterate_succ_apply' dyadicParent (n₀ - 1) p]
    congr 1; omega
  exact ⟨dyadicAncestor (n₀ - 1) p,
    ⟨by by_contra hnot; exact (Nat.find_min hex_not (Nat.sub_lt hn₀_pos Nat.one_pos)) hnot,
      hn₁_succ ▸ hn₀_not⟩,
    mem_closedCube_dyadicAncestor hx_mem⟩

private lemma closedCube_dilated_subset_of_isGoodCube {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℤ × (Fin d → ℤ)} (hp : IsGoodCube Ω p) :
    closedCube (dyadicCenter p.1 p.2) ((9 / 8 : ℝ) * dyadicSide p.1) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx; rw [isGoodCube_iff] at hp
  have hdist := dist_le_of_mem_closedCube (mul_nonneg (by norm_num) (dyadicSide_pos p.1).le) hx
  have h1 : Real.sqrt d * ((9 / 8 : ℝ) * dyadicSide p.1) / 2 ≤
      3 * Real.sqrt d * dyadicSide p.1 := by
    have := Real.sqrt_nonneg d; have := (dyadicSide_pos p.1).le; nlinarith
  exact ball_subset_of_le_boundaryDist hp.1 le_rfl
    (Metric.mem_ball.mpr (lt_of_le_of_lt (hdist.trans h1) hp.2))

private lemma boundaryDist_bounds_of_isMaximalGoodCube
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℤ × (Fin d → ℤ)} (hp : IsMaximalGoodCube Ω p)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedCube (dyadicCenter p.1 p.2) ((9 / 8 : ℝ) * dyadicSide p.1)) :
    (39 / 16 : ℝ) * Real.sqrt d * dyadicSide p.1 ≤ boundaryDist Ω x ∧
      boundaryDist Ω x ≤ (113 / 16 : ℝ) * Real.sqrt d * dyadicSide p.1 := by
  rw [isMaximalGoodCube_iff, isGoodCube_iff] at hp; obtain ⟨⟨hc_mem, hc_bd⟩, hpar_not⟩ := hp
  have hdist_xc := dist_le_of_mem_closedCube (mul_nonneg (by norm_num) (dyadicSide_pos p.1).le) hx
  have hlip_xc := abs_boundaryDist_sub_le Ω (dyadicCenter p.1 p.2) x; rw [dist_comm] at hlip_xc
  refine ⟨by linarith [(abs_le.mp hlip_xc).2], ?_⟩
  let q := dyadicParent p
  have hdist_cp := dist_dyadicCenter_dyadicParent_le p
  have hq_mem : dyadicCenter q.1 q.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ball_subset_of_le_boundaryDist hc_mem le_rfl (Metric.mem_ball.mpr ?_); rw [dist_comm]
    have := Real.sqrt_nonneg d; have := (dyadicSide_pos p.1).le
    exact lt_of_le_of_lt (hdist_cp.trans (by nlinarith)) hc_bd
  have hq_bd : boundaryDist Ω (dyadicCenter q.1 q.2) ≤ 3 * Real.sqrt d * dyadicSide q.1 :=
    by_contra fun hlt ↦ hpar_not ⟨hq_mem, not_le.mp hlt⟩
  rw [show dyadicSide q.1 = 2 * dyadicSide p.1 from by simp [q, dyadicSide_pred]] at hq_bd
  linarith [dist_triangle x (dyadicCenter p.1 p.2) (dyadicCenter q.1 q.2),
    (abs_le.mp (abs_boundaryDist_sub_le Ω x (dyadicCenter q.1 q.2))).2]

private lemma dyadic_openCube_eq_of_mem_same_level {k : ℤ} {m₁ m₂ : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)}
    (h1 : x ∈ (openCube (dyadicCenter k m₁) (dyadicSide k) : Set (EuclideanSpace ℝ (Fin d))))
    (h2 : x ∈ (openCube (dyadicCenter k m₂) (dyadicSide k) : Set (EuclideanSpace ℝ (Fin d)))) :
    m₁ = m₂ := by
  rw [openCube_dyadic_iff] at h1 h2; funext j
  obtain ⟨a1, b1⟩ := h1 j; obtain ⟨a2, b2⟩ := h2 j
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  have : m₁ j < m₂ j + 1 := by exact_mod_cast (by nlinarith : (m₁ j : ℝ) < (m₂ j : ℝ) + 1)
  have : m₂ j < m₁ j + 1 := by exact_mod_cast (by nlinarith : (m₂ j : ℝ) < (m₁ j : ℝ) + 1)
  omega

private lemma dyadic_disjoint_openCube_of_ne_maximal {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p₁ p₂ : ℤ × (Fin d → ℤ)} (hp₁ : IsMaximalGoodCube Ω p₁) (hp₂ : IsMaximalGoodCube Ω p₂)
    (hne : p₁ ≠ p₂) :
    Disjoint (openCube (dyadicCenter p₁.1 p₁.2) (dyadicSide p₁.1) :
        Set (EuclideanSpace ℝ (Fin d)))
      (openCube (dyadicCenter p₂.1 p₂.2) (dyadicSide p₂.1) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Set.disjoint_left]
  suffices hle : ∀ {a b : ℤ × (Fin d → ℤ)}, IsMaximalGoodCube Ω a → IsMaximalGoodCube Ω b →
      a ≠ b → a.1 ≤ b.1 → ∀ x,
      x ∈ (openCube (dyadicCenter a.1 a.2) (dyadicSide a.1) : Set (EuclideanSpace ℝ (Fin d))) →
      x ∉ (openCube (dyadicCenter b.1 b.2) (dyadicSide b.1) : Set (EuclideanSpace ℝ (Fin d))) by
    intro x hx₁ hx₂; rcases le_or_gt p₁.1 p₂.1 with h | h
    · exact hle hp₁ hp₂ hne h x hx₁ hx₂
    · exact hle hp₂ hp₁ hne.symm h.le x hx₂ hx₁
  intro a b ha hb hab hle x hxa hxb
  rcases eq_or_lt_of_le hle with hk_eq | hk_lt
  · exact hab (Prod.ext hk_eq (dyadic_openCube_eq_of_mem_same_level (hk_eq ▸ hxa) hxb))
  · let n : ℕ := (b.1 - a.1).toNat; have hn_pos : 0 < n := by omega
    have hfst : (dyadicAncestor n b).1 = a.1 := by rw [dyadicAncestor_fst]; omega
    exact hb.2 (isGoodCube_of_isGoodCube_dyadicAncestor_le hn_pos ((Prod.ext hfst
      (dyadic_openCube_eq_of_mem_same_level (hfst ▸ mem_openCube_dyadicAncestor (n := n) hxb)
        hxa)) ▸ ha.1))

private lemma dyadic_level_diff_le_one_of_mem_dilated (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p₁ p₂ : ℤ × (Fin d → ℤ)}
    (hp₁ : IsMaximalGoodCube Ω p₁) (hp₂ : IsMaximalGoodCube Ω p₂) {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x ∈ closedCube (dyadicCenter p₁.1 p₁.2) ((9 / 8 : ℝ) * dyadicSide p₁.1))
    (hx₂ : x ∈ closedCube (dyadicCenter p₂.1 p₂.2) ((9 / 8 : ℝ) * dyadicSide p₂.1)) :
    |p₁.1 - p₂.1| ≤ 1 := by
  have hle : ∀ {a b : ℤ × (Fin d → ℤ)}, IsMaximalGoodCube Ω a → IsMaximalGoodCube Ω b →
      x ∈ closedCube (dyadicCenter a.1 a.2) ((9 / 8 : ℝ) * dyadicSide a.1) →
      x ∈ closedCube (dyadicCenter b.1 b.2) ((9 / 8 : ℝ) * dyadicSide b.1) → b.1 - a.1 ≤ 1 := by
    intro a b ha hb hxa hxb
    have hle12 := (boundaryDist_bounds_of_isMaximalGoodCube ha hxa).1.trans
      (boundaryDist_bounds_of_isMaximalGoodCube hb hxb).2
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have : 39 * (Real.sqrt d * dyadicSide a.1) ≤ 113 * (Real.sqrt d * dyadicSide b.1) := by
      linarith
    have : 39 * dyadicSide a.1 ≤ 113 * dyadicSide b.1 := by nlinarith [hsqrt_pos]
    have hratio : dyadicSide a.1 < (2 : ℝ) ^ (2 : ℤ) * dyadicSide b.1 := by
      simpa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] using
        (by linarith [dyadicSide_pos b.1] : dyadicSide a.1 < 4 * dyadicSide b.1)
    have hpow : (2 : ℝ) ^ (b.1 - a.1) < (2 : ℝ) ^ (2 : ℤ) := by
      have heq : (2 : ℝ) ^ (b.1 - a.1) = dyadicSide a.1 / dyadicSide b.1 := by
        rw [dyadicSide_def, dyadicSide_def, sub_eq_neg_add, add_comm,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg, div_eq_mul_inv, inv_inv,
          mul_comm]
      rw [heq, div_lt_iff₀ (dyadicSide_pos b.1)]; exact hratio
    have hlt := (StrictMono.lt_iff_lt fun _ _ hab ↦ zpow_lt_zpow_right₀ (by norm_num) hab).mp hpow
    omega
  rw [abs_le]; have := hle hp₁ hp₂ hx₁ hx₂; have := hle hp₂ hp₁ hx₂ hx₁; omega

private lemma dyadic_scaled_coord_lt {k : ℤ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (openCube (dyadicCenter k m) ((9 / 8 : ℝ) * dyadicSide k) :
      Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    |x j * (2 : ℝ) ^ k - ((m j : ℝ) + 1 / 2)| < 9 / 16 := by
  have hlt := mem_openCube_iff.mp hx j; rw [dyadicCenter_apply, dyadicSide_def, zpow_neg] at hlt
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_sub_lt_iff] at hlt ⊢
  have hrr : (9 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹ / 2 * (2 : ℝ) ^ k = 9 / 16 := by
    field_simp [h2k_pos.ne']; norm_num
  have hr1 : (x j - ((2 : ℝ) ^ k)⁻¹ * ((m j : ℝ) + 1 / 2)) * (2 : ℝ) ^ k =
      x j * (2 : ℝ) ^ k - ((m j : ℝ) + 1 / 2) := by field_simp [h2k_pos.ne']
  have hr2 : (((2 : ℝ) ^ k)⁻¹ * ((m j : ℝ) + 1 / 2) - x j) * (2 : ℝ) ^ k =
      ((m j : ℝ) + 1 / 2) - x j * (2 : ℝ) ^ k := by field_simp [h2k_pos.ne']
  exact ⟨by linarith [mul_lt_mul_of_pos_right hlt.1 h2k_pos],
    by linarith [mul_lt_mul_of_pos_right hlt.2 h2k_pos]⟩

private lemma dyadic_dilated_cover_finset_at_level (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ s : Finset (Fin d → ℤ), s.card ≤ 2 ^ d ∧ ∀ m : Fin d → ℤ,
      x ∈ (openCube (dyadicCenter k m) ((9 / 8 : ℝ) * dyadicSide k) :
        Set (EuclideanSpace ℝ (Fin d))) → m ∈ s := by
  let B : Fin d → Finset ℤ := fun j ↦
    Finset.Icc (Int.floor (x j * (2 : ℝ) ^ k + 1 / 2) - 1) (Int.floor (x j * (2 : ℝ) ^ k + 1 / 2))
  refine ⟨Fintype.piFinset B, ?_, fun m hm ↦ Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_congr rfl fun j _ ↦ show (B j).card = 2 from by
      rw [Int.card_Icc]; omega, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hsc := abs_sub_lt_iff.mp (dyadic_scaled_coord_lt hm j)
    have hf1 := Int.floor_le (x j * (2 : ℝ) ^ k + 1 / 2)
    have hf2 := Int.lt_floor_add_one (x j * (2 : ℝ) ^ k + 1 / 2)
    have : Int.floor (x j * (2 : ℝ) ^ k + 1 / 2) - 2 < m j := by
      exact_mod_cast (by linarith [hsc.1, hf1] :
        (Int.floor (x j * (2 : ℝ) ^ k + 1 / 2) : ℝ) - 2 < m j)
    have : m j < Int.floor (x j * (2 : ℝ) ^ k + 1 / 2) + 1 := by
      exact_mod_cast (by linarith [hsc.2, hf2] :
        (m j : ℝ) < Int.floor (x j * (2 : ℝ) ^ k + 1 / 2) + 1)
    rw [Finset.mem_Icc]; omega

private lemma dyadic_dilated_box_finset (k : ℤ) (c₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ s : Finset (Fin d → ℤ), ∀ m : Fin d → ℤ, ∀ x : EuclideanSpace ℝ (Fin d),
      (∀ j : Fin d, |x j - c₀ j| ≤ r) →
      x ∈ (openCube (dyadicCenter k m) ((9 / 8 : ℝ) * dyadicSide k) :
        Set (EuclideanSpace ℝ (Fin d))) → m ∈ s := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let L : Fin d → ℤ := fun j ↦ Int.floor ((c₀ j - |r|) * (2 : ℝ) ^ k) - 2
  let U : Fin d → ℤ := fun j ↦ Int.ceil ((c₀ j + |r|) * (2 : ℝ) ^ k) + 2
  refine ⟨Fintype.piFinset (fun j ↦ Finset.Icc (L j) (U j)), fun m x hx_box hx_cube ↦ ?_⟩
  rw [Fintype.mem_piFinset]; intro j
  have hsc := abs_sub_lt_iff.mp (dyadic_scaled_coord_lt hx_cube j)
  have hxj := abs_sub_le_iff.mp ((hx_box j).trans (le_abs_self r))
  have := mul_le_mul_of_nonneg_right (by linarith [hxj.2] : c₀ j - |r| ≤ x j) h2k_pos.le
  have := mul_le_mul_of_nonneg_right (by linarith [hxj.1] : x j ≤ c₀ j + |r|) h2k_pos.le
  have hL : (L j : ℝ) ≤ m j := by
    have := Int.floor_le ((c₀ j - |r|) * (2 : ℝ) ^ k)
    simp only [L, Int.cast_sub, Int.cast_ofNat]; linarith [hsc.1]
  have hU : (m j : ℝ) ≤ U j := by
    have := Int.le_ceil ((c₀ j + |r|) * (2 : ℝ) ^ k)
    simp only [U, Int.cast_add, Int.cast_ofNat]; linarith [hsc.2]
  rw [Finset.mem_Icc]; exact ⟨by exact_mod_cast hL, by exact_mod_cast hU⟩

end DyadicGrid

section WhitneyCoveringFamily

variable {d : ℕ}

/-- Index type of maximal good dyadic Whitney cubes for an open set `Ω ⊆ ℝ^d`. -/
structure WhitneyIndex (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type where
  /-- Dyadic grid coordinates `(k, m)` of the Whitney cube. -/
  val : ℤ × (Fin d → ℤ)
  /-- Maximality and goodness certificate in `Ω`. -/
  isMaximalGood : IsMaximalGoodCube Ω val

/-- Extensionality for `WhitneyIndex`. -/
@[ext] theorem whitneyIndex_ext {Ω : Opens (EuclideanSpace ℝ (Fin d))} {i j : WhitneyIndex Ω}
    (h : i.val = j.val) : i = j := by
  cases i; cases j; simp only at h; subst h; rfl

instance (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Countable (WhitneyIndex Ω) :=
  Function.Injective.countable (f := WhitneyIndex.val) fun _ _ h ↦ whitneyIndex_ext h

/-- Center `c_Q` of a Whitney cube `Q`. -/
def whitneyCenter {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    EuclideanSpace ℝ (Fin d) := dyadicCenter i.val.1 i.val.2

/-- Unfolding identity for `whitneyCenter`. -/
theorem whitneyCenter_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    whitneyCenter i = dyadicCenter i.val.1 i.val.2 := by unfold whitneyCenter; rfl

/-- Coordinate evaluation of `whitneyCenter`. -/
@[simp] theorem whitneyCenter_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω)
    (j : Fin d) : whitneyCenter i j = (2 : ℝ) ^ (-i.val.1) * ((i.val.2 j : ℝ) + 1 / 2) := by
  unfold whitneyCenter; simp [dyadicCenter_apply]

/-- Side length `ℓ_Q` of a Whitney cube `Q`. -/
def whitneySide {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) : ℝ :=
  dyadicSide i.val.1

/-- Unfolding identity for `whitneySide`. -/
theorem whitneySide_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    whitneySide i = dyadicSide i.val.1 := by unfold whitneySide; rfl

theorem whitneySide_pos {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    0 < whitneySide i := by rw [whitneySide_def]; exact dyadicSide_pos i.val.1

/-- Closed Whitney cube `Q` in `ℝ^d`. -/
def whitneyCube {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    Set (EuclideanSpace ℝ (Fin d)) := closedCube (whitneyCenter i) (whitneySide i)

/-- Unfolding identity for `whitneyCube`. -/
theorem whitneyCube_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    whitneyCube i = closedCube (whitneyCenter i) (whitneySide i) := by unfold whitneyCube; rfl

/-- Membership characterization for `whitneyCube`. -/
@[simp] theorem mem_whitneyCube_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {i : WhitneyIndex Ω}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ whitneyCube i ↔ ∀ j : Fin d, |x j - whitneyCenter i j| ≤ whitneySide i / 2 := by
  unfold whitneyCube; rfl

/-- Concentrically `(9 / 8)`-dilated open Whitney cube `U_Q = int((9 / 8) Q)`. -/
def whitneyOpenCube {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i)

/-- Unfolding identity for `whitneyOpenCube`. -/
theorem whitneyOpenCube_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    whitneyOpenCube i = openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) := by
  unfold whitneyOpenCube; rfl

/-- Carrier set of `whitneyOpenCube`. -/
theorem coe_whitneyOpenCube {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) =
      (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
        Set (EuclideanSpace ℝ (Fin d))) := by unfold whitneyOpenCube; rfl

/-- Membership characterization for `whitneyOpenCube`. -/
theorem mem_whitneyOpenCube_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {i : WhitneyIndex Ω} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ j : Fin d, |x j - whitneyCenter i j| < (9 / 8 : ℝ) * whitneySide i / 2 := by
  unfold whitneyOpenCube; rfl

/-- Dimension-dependent lower constant `c_d` for `c_d ℓ_Q ≤ δ(x)` on `U_Q`. -/
def whitneyLowerConst (d : ℕ) : ℝ := (39 / 16 : ℝ) * Real.sqrt d

/-- Unfolding identity for `whitneyLowerConst`. -/
theorem whitneyLowerConst_def (d : ℕ) :
    whitneyLowerConst d = (39 / 16 : ℝ) * Real.sqrt d := by unfold whitneyLowerConst; rfl

theorem whitneyLowerConst_pos (hd : 0 < d) : 0 < whitneyLowerConst d := by
  rw [whitneyLowerConst_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))

/-- Dimension-dependent upper constant `C_d` for `δ(x) ≤ C_d ℓ_Q` on `U_Q`. -/
def whitneyUpperConst (d : ℕ) : ℝ := (113 / 16 : ℝ) * Real.sqrt d

/-- Unfolding identity for `whitneyUpperConst`. -/
theorem whitneyUpperConst_def (d : ℕ) :
    whitneyUpperConst d = (113 / 16 : ℝ) * Real.sqrt d := by unfold whitneyUpperConst; rfl

theorem whitneyUpperConst_pos (hd : 0 < d) : 0 < whitneyUpperConst d := by
  rw [whitneyUpperConst_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))

/-- Natural-number overlap bound `3 * 2^d` for dilated Whitney cubes. -/
def whitneyOverlapNat (d : ℕ) : ℕ := 3 * 2 ^ d

/-- Unfolding identity for `whitneyOverlapNat`. -/
theorem whitneyOverlapNat_def (d : ℕ) : whitneyOverlapNat d = 3 * 2 ^ d := by
  unfold whitneyOverlapNat; rfl

/-- Real overlap constant `N_d = 3 * 2^d` for `∑_Q χ_{U_Q} ≤ N_d`. -/
def whitneyOverlapConst (d : ℕ) : ℝ := (whitneyOverlapNat d : ℝ)

/-- Unfolding identity for `whitneyOverlapConst`. -/
theorem whitneyOverlapConst_def (d : ℕ) :
    whitneyOverlapConst d = (whitneyOverlapNat d : ℝ) := by unfold whitneyOverlapConst; rfl

theorem whitneyOverlapConst_pos (d : ℕ) : 0 < whitneyOverlapConst d := by
  rw [whitneyOverlapConst_def, whitneyOverlapNat_def]; positivity

theorem whitneyCube_isClosed {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    IsClosed (whitneyCube i) := whitneyCube_def i ▸ isClosed_closedCube _ _

theorem whitneyCube_isCompact {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    IsCompact (whitneyCube i) := whitneyCube_def i ▸ isCompact_closedCube _ _

theorem whitneyCube_subset_whitneyOpenCube {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) :
    whitneyCube i ⊆ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [whitneyCube_def, coe_whitneyOpenCube]
  exact closedCube_subset_openCube _ (lt_mul_of_one_lt_left (whitneySide_pos i) (by norm_num))

theorem whitneyOpenCube_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  coe_whitneyOpenCube i ▸ openCube_nonempty _ (mul_pos (by norm_num) (whitneySide_pos i))

theorem closure_whitneyOpenCube_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    closure (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) =
      closedCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :=
  coe_whitneyOpenCube i ▸ closure_openCube _ (mul_pos (by norm_num) (whitneySide_pos i))

theorem closure_whitneyOpenCube_isCompact {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) :
    IsCompact (closure (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) :=
  closure_whitneyOpenCube_eq i ▸ isCompact_closedCube _ _

theorem closure_whitneyOpenCube_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) :
    closure (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [closure_whitneyOpenCube_eq, whitneyCenter_def, whitneySide_def]
  exact closedCube_dilated_subset_of_isGoodCube i.isMaximalGood.1

theorem whitneyOpenCube_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  subset_closure.trans (closure_whitneyOpenCube_subset i)

theorem whitneyCube_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    whitneyCube i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (whitneyCube_subset_whitneyOpenCube i).trans (whitneyOpenCube_subset i)

theorem volume_whitneyOpenCube_pos {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) :
    0 < (volume (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
  ENNReal.toReal_pos
    ((whitneyOpenCube i).isOpen.measure_pos volume (whitneyOpenCube_nonempty i)).ne'
    (lt_of_le_of_lt (measure_mono subset_closure)
      (closure_whitneyOpenCube_isCompact i).measure_lt_top).ne

theorem whitneyCube_pairwise_disjoint_interior {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    Pairwise (fun i j : WhitneyIndex Ω ↦
      Disjoint (interior (whitneyCube i)) (interior (whitneyCube j))) := by
  intro i j hij
  rw [whitneyCube_def, whitneyCube_def, interior_closedCube, interior_closedCube,
    whitneyCenter_def, whitneyCenter_def, whitneySide_def, whitneySide_def]
  exact dyadic_disjoint_openCube_of_ne_maximal i.isMaximalGood j.isMaximalGood
    fun h ↦ hij (whitneyIndex_ext h)

theorem iUnion_whitneyCube_eq (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (⋃ i : WhitneyIndex Ω, whitneyCube i) = (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  refine subset_antisymm (iUnion_subset fun i ↦ whitneyCube_subset i) fun x hx ↦ ?_
  obtain ⟨p, hp_max, hp_mem⟩ := exists_isMaximalGoodCube_of_mem hd hΩ_bdd hx
  exact mem_iUnion.mpr ⟨⟨p, hp_max⟩,
    by simpa [whitneyCube_def, whitneyCenter_def, whitneySide_def] using hp_mem⟩

theorem iUnion_whitneyOpenCube_eq (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (⋃ i : WhitneyIndex Ω, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) =
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  refine subset_antisymm (iUnion_subset fun i ↦ whitneyOpenCube_subset i) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_whitneyCube_eq hd hΩ_bdd).symm ▸ hx)
  exact mem_iUnion.mpr ⟨i, whitneyCube_subset_whitneyOpenCube i hi⟩

theorem boundaryDist_bounds_of_mem_whitneyOpenCube {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) :
    whitneyLowerConst d * whitneySide i ≤ boundaryDist Ω x ∧
      boundaryDist Ω x ≤ whitneyUpperConst d * whitneySide i := by
  rw [coe_whitneyOpenCube] at hx
  have hx_clos := openCube_subset_closedCube _ _ hx
  rw [whitneyCenter_def, whitneySide_def] at hx_clos
  simpa [whitneyLowerConst_def, whitneyUpperConst_def, whitneySide_def] using
    boundaryDist_bounds_of_isMaximalGoodCube i.isMaximalGood hx_clos

theorem whitneySide_inv_le_of_mem_whitneyOpenCube (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {i j : WhitneyIndex Ω}
    {x : EuclideanSpace ℝ (Fin d)}
    (hi : x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))))
    (hj : x ∈ (whitneyOpenCube j : Set (EuclideanSpace ℝ (Fin d)))) :
    (whitneySide j)⁻¹ ≤ 2 * (whitneySide i)⁻¹ := by
  rw [coe_whitneyOpenCube, whitneyCenter_def, whitneySide_def] at hi hj
  have hdiff := dyadic_level_diff_le_one_of_mem_dilated hd i.isMaximalGood j.isMaximalGood
    (openCube_subset_closedCube _ _ hi) (openCube_subset_closedCube _ _ hj)
  have hjle : j.val.1 ≤ i.val.1 + 1 := by
    have := (abs_le.mp hdiff).1; have := (abs_le.mp hdiff).2; omega
  rw [whitneySide_def, whitneySide_def, dyadicSide_def, dyadicSide_def, zpow_neg, zpow_neg,
    inv_inv, inv_inv]
  calc (2 : ℝ) ^ j.val.1
      ≤ (2 : ℝ) ^ (i.val.1 + 1) := zpow_le_zpow_right₀ (by norm_num) hjle
    _ = 2 * (2 : ℝ) ^ i.val.1 := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

private def whitneyIndex_of_levelFinsets {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [DecidablePred (IsMaximalGoodCube Ω)]
    (levels : Finset ℤ) (sk : (k : ℤ) → k ∈ levels → Finset (Fin d → ℤ)) :
    Finset (WhitneyIndex Ω) :=
  let pairSet : Finset (ℤ × (Fin d → ℤ)) :=
    levels.attach.biUnion fun ⟨k, hk⟩ ↦
      (sk k hk).map ⟨fun m ↦ (k, m), fun _ _ h ↦ by cases h; rfl⟩
  (pairSet.filter (IsMaximalGoodCube Ω)).attach.map
    ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg WhitneyIndex.val h)⟩

private lemma mem_whitneyIndex_of_levelFinsets {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [DecidablePred (IsMaximalGoodCube Ω)]
    {levels : Finset ℤ} {sk : (k : ℤ) → k ∈ levels → Finset (Fin d → ℤ)}
    {i : WhitneyIndex Ω} (hi : i.val.1 ∈ levels) (hm : ∀ h, i.val.2 ∈ sk i.val.1 h) :
    i ∈ whitneyIndex_of_levelFinsets levels sk := by
  refine Finset.mem_map.mpr ⟨⟨i.val, Finset.mem_filter.mpr ⟨?_, i.isMaximalGood⟩⟩,
    Finset.mem_attach _ _, whitneyIndex_ext rfl⟩
  rw [Finset.mem_biUnion]
  exact ⟨⟨i.val.1, hi⟩, Finset.mem_attach _ _,
    Finset.mem_map.mpr ⟨i.val.2, hm hi, Prod.ext rfl rfl⟩⟩

theorem whitneyOpenCube_overlap_finset (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d)) :
    ∃ s : Finset (WhitneyIndex Ω), s.card ≤ whitneyOverlapNat d ∧
      ∀ i : WhitneyIndex Ω, x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) → i ∈ s := by
  classical
  by_cases hex : ∃ i₀ : WhitneyIndex Ω, x ∈ (whitneyOpenCube i₀ : Set (EuclideanSpace ℝ (Fin d)))
  · obtain ⟨i₀, hi₀⟩ := hex
    let levels : Finset ℤ := Finset.Icc (i₀.val.1 - 1) (i₀.val.1 + 1)
    choose sk hsk_card hsk_mem using fun k (_ : k ∈ levels) ↦
      dyadic_dilated_cover_finset_at_level k x
    refine ⟨whitneyIndex_of_levelFinsets levels sk, ?_, fun i hi ↦ ?_⟩
    · dsimp only [whitneyIndex_of_levelFinsets]
      rw [Finset.card_map, Finset.card_attach]
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _]
      have hcard3 : (∑ k ∈ levels.attach, (sk k.1 k.2).card) ≤ ∑ _k ∈ levels.attach, 2 ^ d :=
        Finset.sum_le_sum fun k _ ↦ hsk_card k.1 k.2
      have hlevels_card : levels.attach.card = 3 := by rw [Finset.card_attach, Int.card_Icc]; omega
      rw [Finset.sum_const, hlevels_card, smul_eq_mul, ← whitneyOverlapNat_def d] at hcard3
      exact hcard3
    · rw [coe_whitneyOpenCube, whitneyCenter_def, whitneySide_def] at hi₀ hi
      have hdiff := dyadic_level_diff_le_one_of_mem_dilated hd i₀.isMaximalGood i.isMaximalGood
        (openCube_subset_closedCube _ _ hi₀) (openCube_subset_closedCube _ _ hi)
      exact mem_whitneyIndex_of_levelFinsets
        (by rw [Finset.mem_Icc]; have := abs_le.mp hdiff; omega)
        fun hk ↦ hsk_mem i.val.1 hk i.val.2 hi
  · refine ⟨∅, Nat.zero_le _, fun i hi ↦ absurd ⟨i, hi⟩ hex⟩

theorem whitneyOpenCube_overlap_finite (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d)) :
    {i : WhitneyIndex Ω | x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))}.Finite :=
  let ⟨s, _, hs⟩ := whitneyOpenCube_overlap_finset hd (Ω := Ω) x
  s.finite_toSet.subset fun _ hi ↦ hs _ hi

theorem tsum_indicator_whitneyOpenCube_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d)) :
    ∑' i : WhitneyIndex Ω,
        Set.indicator (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ (1 : ℝ)) x ≤
      whitneyOverlapConst d := by
  obtain ⟨s, hs_card, hs_mem⟩ := whitneyOpenCube_overlap_finset hd (Ω := Ω) x
  rw [tsum_eq_sum fun i hi ↦ Set.indicator_of_notMem (fun hmem ↦ hi (hs_mem i hmem)) _]
  refine (Finset.sum_le_sum fun i _ ↦
    Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x :
      (∑ i ∈ s, Set.indicator (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))
        (fun _ ↦ (1 : ℝ)) x) ≤ ∑ _i ∈ s, (1 : ℝ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, whitneyOverlapConst_def]; exact_mod_cast hs_card

theorem whitneyOpenCube_locallyFinite (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (s : Finset (WhitneyIndex Ω)),
      x ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ i ∉ s, Disjoint (V : Set (EuclideanSpace ℝ (Fin d)))
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp ((iUnion_whitneyCube_eq hd hΩ_bdd).symm ▸ hx)
  let levels : Finset ℤ := Finset.Icc (i₀.val.1 - 1) (i₀.val.1 + 1)
  choose sk hsk using fun k (_ : k ∈ levels) ↦
    dyadic_dilated_box_finset k (whitneyCenter i₀) ((9 / 8 : ℝ) * whitneySide i₀ / 2)
  refine ⟨whitneyOpenCube i₀, whitneyIndex_of_levelFinsets levels sk,
    whitneyCube_subset_whitneyOpenCube i₀ hi₀, whitneyOpenCube_subset i₀, fun i hi ↦ ?_⟩
  rw [Set.disjoint_left]; intro y hyV hyi
  have hyV_mem := mem_whitneyOpenCube_iff.mp hyV
  rw [coe_whitneyOpenCube, whitneyCenter_def, whitneySide_def] at hyV hyi
  have hdiff := dyadic_level_diff_le_one_of_mem_dilated hd i₀.isMaximalGood i.isMaximalGood
    (openCube_subset_closedCube _ _ hyV) (openCube_subset_closedCube _ _ hyi)
  exact hi (mem_whitneyIndex_of_levelFinsets
    (by rw [Finset.mem_Icc]; have := abs_le.mp hdiff; omega)
    fun hk ↦ hsk i.val.1 hk i.val.2 y (fun j ↦ (hyV_mem j).le) hyi)

end WhitneyCoveringFamily

section SmoothPartitionOfUnity

variable {d : ℕ}

private def smoothTransitionDerivBound : ℝ :=
  max 1 (Classical.choose Real.smoothTransition.exists_forall_norm_deriv_le)

private lemma smoothTransitionDerivBound_pos : 0 < smoothTransitionDerivBound :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma norm_deriv_smoothTransition_le (τ : ℝ) :
    ‖deriv Real.smoothTransition τ‖ ≤ smoothTransitionDerivBound :=
  (Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_le τ).trans
    (le_max_right _ _)

/-- Universal derivative bound for the 1D unit-cube smooth cutoff. -/
def whitneyCutoffDerivBound : ℝ := smoothTransitionDerivBound * (2048 / 33)

theorem whitneyCutoffDerivBound_pos : 0 < whitneyCutoffDerivBound := by
  unfold whitneyCutoffDerivBound; exact mul_pos smoothTransitionDerivBound_pos (by norm_num)

private def unitIntervalCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (((17 / 32 : ℝ) ^ 2 - t ^ 2) / (33 / 1024))

private lemma contDiff_unitIntervalCutoff : ContDiff ℝ ∞ unitIntervalCutoff := by
  unfold unitIntervalCutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private lemma unitIntervalCutoff_nonneg (t : ℝ) : 0 ≤ unitIntervalCutoff t :=
  Real.smoothTransition.nonneg _

private lemma unitIntervalCutoff_le_one (t : ℝ) : unitIntervalCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma unitIntervalCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    unitIntervalCutoff t = 1 := by
  unfold unitIntervalCutoff; refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num), one_mul]
  have : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  linarith

private lemma unitIntervalCutoff_eq_zero {t : ℝ} (ht : 17 / 32 ≤ |t|) :
    unitIntervalCutoff t = 0 := by
  unfold unitIntervalCutoff; refine Real.smoothTransition.zero_of_nonpos ?_
  have : (17 / 32 : ℝ) ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) ht 2
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr this) (by norm_num)

private lemma hasDerivAt_unitIntervalCutoff (t : ℝ) :
    HasDerivAt unitIntervalCutoff
      (deriv Real.smoothTransition (((17 / 32 : ℝ) ^ 2 - t ^ 2) / (33 / 1024)) *
        (-2 * t / (33 / 1024))) t := by
  unfold unitIntervalCutoff
  have h1 : HasDerivAt (fun s : ℝ ↦ ((17 / 32 : ℝ) ^ 2 - s ^ 2) / (33 / 1024))
      ((-2 * t) / (33 / 1024)) t := by
    convert ((hasDerivAt_const t ((17 / 32 : ℝ) ^ 2)).sub (hasDerivAt_pow 2 t)).div_const
      (33 / 1024 : ℝ) using 1; ring
  exact h1.smoothTransition

private lemma abs_deriv_unitIntervalCutoff_le (t : ℝ) :
    |deriv unitIntervalCutoff t| ≤ whitneyCutoffDerivBound := by
  unfold whitneyCutoffDerivBound
  by_cases ht : |t| < 1
  · rw [(hasDerivAt_unitIntervalCutoff t).deriv, abs_mul]
    have h1 : |deriv Real.smoothTransition (((17 / 32 : ℝ) ^ 2 - t ^ 2) / (33 / 1024))| ≤
        smoothTransitionDerivBound := by
      simpa [Real.norm_eq_abs] using norm_deriv_smoothTransition_le _
    have h2 : |-2 * t / (33 / 1024)| ≤ 2048 / 33 := by
      have hnum : |-2 * t| ≤ 2 := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 33 / 1024)]
      exact (div_le_div_of_nonneg_right hnum (by norm_num)).trans_eq (by norm_num)
    exact mul_le_mul h1 h2 (abs_nonneg _) smoothTransitionDerivBound_pos.le
  · have hge : 1 ≤ |t| := not_lt.mp ht
    have hev : unitIntervalCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball t (1 / 4), Metric.ball_mem_nhds t (by norm_num), fun s hs ↦ by
          have hdist : |s - t| < 1 / 4 := by simpa [Real.dist_eq] using hs
          have := abs_sub_abs_le_abs_sub t s; rw [abs_sub_comm] at this
          exact unitIntervalCutoff_eq_zero (by linarith)⟩
    rw [hev.deriv_eq, deriv_const]
    simpa using mul_nonneg smoothTransitionDerivBound_pos.le (by norm_num : (0 : ℝ) ≤ 2048 / 33)

private def coordProj (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

@[simp] private lemma coordProj_apply (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj j x = x j := rfl

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {V : Set E} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) V) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑ i ∈ s, f i x) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffOn_const]
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def cubeCutoff (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, unitIntervalCutoff ((x j - c j) / ℓ)

private lemma contDiff_cubeCutoff (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    ContDiff ℝ ∞ (cubeCutoff c ℓ) := by
  unfold cubeCutoff
  exact contDiff_finset_prod Finset.univ fun j _ ↦
    contDiff_unitIntervalCutoff.comp (((coordProj j).contDiff.sub contDiff_const).div_const ℓ)

private lemma cubeCutoff_nonneg (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cubeCutoff c ℓ x :=
  Finset.prod_nonneg fun _ _ ↦ unitIntervalCutoff_nonneg _

private lemma cubeCutoff_le_one (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : cubeCutoff c ℓ x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ unitIntervalCutoff_nonneg _)
    fun _ _ ↦ unitIntervalCutoff_le_one _

private lemma cubeCutoff_eq_one {c x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hx : x ∈ closedCube c ℓ) : cubeCutoff c ℓ x = 1 := by
  unfold cubeCutoff; refine Finset.prod_eq_one fun j _ ↦ unitIntervalCutoff_eq_one ?_
  rw [abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]; linarith [mem_closedCube_iff.mp hx j]

private lemma cubeCutoff_eq_zero_of_notMem {c x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hx : x ∉ closedCube c ((17 / 16 : ℝ) * ℓ)) : cubeCutoff c ℓ x = 0 := by
  simp only [mem_closedCube_iff, not_forall, not_le] at hx
  obtain ⟨j, hj⟩ := hx; unfold cubeCutoff
  refine Finset.prod_eq_zero (Finset.mem_univ j) (unitIntervalCutoff_eq_zero ?_)
  rw [abs_div, abs_of_pos hℓ, le_div_iff₀ hℓ]; linarith

private lemma norm_fderiv_cubeCutoff_le (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (cubeCutoff c ℓ) x‖ ≤ Real.sqrt d * whitneyCutoffDerivBound * ℓ⁻¹ := by
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j y ↦ unitIntervalCutoff ((y j - c j) / ℓ)
  let g' : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦
    (deriv unitIntervalCutoff ((x j - c j) / ℓ) * ℓ⁻¹) • coordProj j
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (g j) (g' j) x := fun j _ ↦ by
    have hsub0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j - c j)
        (coordProj j - 0) x := (coordProj j).hasFDerivAt.sub (hasFDerivAt_const (c j) x)
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j - c j) (coordProj j) x := by
      rwa [sub_zero] at hsub0
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j - c j) / ℓ)
        (ℓ⁻¹ • coordProj j) x := by simpa [div_eq_inv_mul] using hsub.const_mul ℓ⁻¹
    have hcomp := (hasDerivAt_unitIntervalCutoff ((x j - c j) / ℓ)).comp_hasFDerivAt x hlin
    rwa [← (hasDerivAt_unitIntervalCutoff ((x j - c j) / ℓ)).deriv, smul_smul] at hcomp
  rw [show cubeCutoff c ℓ = fun y ↦ ∏ j ∈ (Finset.univ : Finset (Fin d)), g j y by rfl,
    (HasFDerivAt.finsetProd hg).fderiv]
  have hconst_nn := mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) whitneyCutoffDerivBound_pos.le)
    (inv_nonneg.mpr hℓ.le)
  refine ContinuousLinearMap.opNorm_le_bound _ hconst_nn fun v ↦ ?_
  let w : Fin d → ℝ := fun j ↦
    (∏ k ∈ Finset.univ.erase j, g k x) * (deriv unitIntervalCutoff ((x j - c j) / ℓ) * ℓ⁻¹)
  have heval : (∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, g k x) • g' j) v =
      ⟪WithLp.toLp 2 w, v⟫_ℝ := by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, g', smul_eq_mul, coordProj_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w]; ring
  rw [heval, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm (WithLp.toLp 2 w) v).trans
    (mul_le_mul_of_nonneg_right (le_of_sq_le_sq ?_ hconst_nn) (norm_nonneg v))
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun j _ ↦ ?_ :
      (∑ j : Fin d, ‖w j‖ ^ 2) ≤ ∑ _j : Fin d, (whitneyCutoffDerivBound * ℓ⁻¹) ^ 2).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have hprod_le : |∏ k ∈ Finset.univ.erase j, g k x| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ unitIntervalCutoff_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ unitIntervalCutoff_nonneg _)
        fun _ _ ↦ unitIntervalCutoff_le_one _
    have hw_abs : |w j| ≤ whitneyCutoffDerivBound * ℓ⁻¹ := by
      dsimp only [w]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hℓ)]
      simpa using mul_le_mul hprod_le
        (mul_le_mul_of_nonneg_right (abs_deriv_unitIntervalCutoff_le ((x j - c j) / ℓ))
          (inv_pos.mpr hℓ).le) (by positivity) zero_le_one
    exact pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (Real.sqrt d * whitneyCutoffDerivBound * ℓ⁻¹) ^ 2 =
        (d : ℝ) * (whitneyCutoffDerivBound * ℓ⁻¹) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring]

private def whitneyBump {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := cubeCutoff (whitneyCenter i) (whitneySide i) x

private lemma tsupport_whitneyBump_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) :
    tsupport (whitneyBump i) ⊆ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) := by
  have hsub : Function.support (whitneyBump i) ⊆
      closedCube (whitneyCenter i) ((17 / 16 : ℝ) * whitneySide i) := fun _ hx ↦
    by_contra fun hnot ↦ hx (cubeCutoff_eq_zero_of_notMem (whitneySide_pos i) hnot)
  rw [coe_whitneyOpenCube]
  exact (closure_minimal hsub (isClosed_closedCube _ _)).trans
    (closedCube_subset_openCube _ (mul_lt_mul_of_pos_right (by norm_num) (whitneySide_pos i)))

private def whitneyBumpSum (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑' i : WhitneyIndex Ω, whitneyBump i x

private def whitneyPartitionFn {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := whitneyBump i x / whitneyBumpSum Ω x

private lemma whitneyBump_local_finset (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (s : Finset (WhitneyIndex Ω)),
      x ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ i ∉ s, ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))), whitneyBump i y = 0) ∧
      (∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
        whitneyBumpSum Ω y = ∑ i ∈ s, whitneyBump i y) ∧
      (∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))), 1 ≤ whitneyBumpSum Ω y) := by
  obtain ⟨V, s, hxV, hVΩ, hdisj⟩ := whitneyOpenCube_locallyFinite hd hΩ_bdd hx
  have hzero : ∀ i ∉ s, ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))), whitneyBump i y = 0 :=
    fun i hi y hyV ↦ by_contra fun hne ↦
      (Set.disjoint_left.mp (hdisj i hi) hyV) (tsupport_whitneyBump_subset i (subset_closure hne))
  have hsum_eq : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
      whitneyBumpSum Ω y = ∑ i ∈ s, whitneyBump i y :=
    fun y hyV ↦ tsum_eq_sum fun i hi ↦ hzero i hi y hyV
  refine ⟨V, s, hxV, hVΩ, hzero, hsum_eq, fun y hyV ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp ((iUnion_whitneyCube_eq hd hΩ_bdd).symm ▸ hVΩ hyV)
  have hj_s : j ∈ s := by_contra fun hnot ↦
    (Set.disjoint_left.mp (hdisj j hnot) hyV) (whitneyCube_subset_whitneyOpenCube j hj)
  rw [hsum_eq y hyV]
  have h1 : whitneyBump j y = 1 := cubeCutoff_eq_one (whitneySide_pos j) hj
  have hle := Finset.single_le_sum (fun i _ ↦ cubeCutoff_nonneg (whitneyCenter i) (whitneySide i) y)
    hj_s
  change 1 ≤ ∑ i ∈ s, cubeCutoff (whitneyCenter i) (whitneySide i) y
  change cubeCutoff (whitneyCenter j) (whitneySide j) y = 1 at h1; linarith

private lemma contDiff_whitneyPartitionFn (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω) :
    ContDiff ℝ ∞ (whitneyPartitionFn i) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx_supp : x ∈ closedCube (whitneyCenter i) ((17 / 16 : ℝ) * whitneySide i)
  · have hx_open : x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [coe_whitneyOpenCube]
      exact closedCube_subset_openCube _
        (mul_lt_mul_of_pos_right (by norm_num) (whitneySide_pos i)) hx_supp
    obtain ⟨V, s, hxV, _, _, hsum_eq, hsum_ge⟩ :=
      whitneyBump_local_finset hd hΩ_bdd (whitneyOpenCube_subset i hx_open)
    have hcd_div := (contDiff_cubeCutoff (whitneyCenter i) (whitneySide i)).contDiffOn.div
      (contDiffOn_finset_sum s fun j _ ↦ (contDiff_cubeCutoff _ _).contDiffOn)
      fun y hyV ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ((hsum_eq y hyV) ▸ (hsum_ge y hyV)))
    exact (hcd_div.contDiffAt (V.isOpen.mem_nhds hxV)).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) fun y hyV ↦ by
        simp [whitneyPartitionFn, whitneyBump, hsum_eq y hyV]
  · have hev : whitneyPartitionFn i =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
      Filter.eventuallyEq_of_mem ((isClosed_closedCube _ _).isOpen_compl.mem_nhds hx_supp)
        fun y hy ↦ by
          simp [whitneyPartitionFn, whitneyBump,
            cubeCutoff_eq_zero_of_notMem (whitneySide_pos i) hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma tsupport_whitneyPartitionFn_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) :
    tsupport (whitneyPartitionFn i) ⊆ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) :=
  (closure_mono fun _ hx ↦ by
    simp only [Function.mem_support, whitneyPartitionFn] at hx ⊢
    exact left_ne_zero_of_mul hx).trans (tsupport_whitneyBump_subset i)

private lemma hasCompactSupport_whitneyPartitionFn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : WhitneyIndex Ω) : HasCompactSupport (whitneyPartitionFn i) :=
  HasCompactSupport.of_support_subset_isCompact (closure_whitneyOpenCube_isCompact i)
    (Function.support_subset_iff'.mpr fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (subset_closure (tsupport_whitneyPartitionFn_subset i hmem)))

/-- Dimension-dependent gradient bound constant `A_d` for `‖∇ ψ_Q‖ ≤ A_d ℓ_Q⁻¹`. -/
def whitneyGradConst (d : ℕ) : ℝ :=
  (1 + 2 * whitneyOverlapConst d) * Real.sqrt d * whitneyCutoffDerivBound

/-- Unfolding identity for `whitneyGradConst`. -/
theorem whitneyGradConst_def (d : ℕ) :
    whitneyGradConst d =
      (1 + 2 * whitneyOverlapConst d) * Real.sqrt d * whitneyCutoffDerivBound := by
  unfold whitneyGradConst; rfl

theorem whitneyGradConst_pos (hd : 0 < d) : 0 < whitneyGradConst d := by
  rw [whitneyGradConst_def]
  have : 0 < 1 + 2 * whitneyOverlapConst d := by have := whitneyOverlapConst_pos d; positivity
  exact mul_pos (mul_pos this (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)))
    whitneyCutoffDerivBound_pos

/-- Dimension-dependent weighted gradient bound constant `B_d = C_d * A_d`. -/
def whitneyWeightedGradConst (d : ℕ) : ℝ := whitneyUpperConst d * whitneyGradConst d

/-- Unfolding identity for `whitneyWeightedGradConst`. -/
theorem whitneyWeightedGradConst_def (d : ℕ) :
    whitneyWeightedGradConst d = whitneyUpperConst d * whitneyGradConst d := by
  unfold whitneyWeightedGradConst; rfl

theorem whitneyWeightedGradConst_pos (hd : 0 < d) : 0 < whitneyWeightedGradConst d :=
  mul_pos (whitneyUpperConst_pos hd) (whitneyGradConst_pos hd)

/-- Smooth partition of unity `ψ_Q ∈ C_c^∞(U_Q)` subordinate to `whitneyOpenCube i`. -/
def whitneyPartition (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω) :
    𝓓(whitneyOpenCube i, ℝ) :=
  ⟨whitneyPartitionFn i, contDiff_whitneyPartitionFn hd hΩ_bdd i,
    hasCompactSupport_whitneyPartitionFn i, tsupport_whitneyPartitionFn_subset i⟩

theorem whitneyPartition_eq_zero_of_notMem (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) :
    (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦
    hx ((whitneyPartition hd hΩ_bdd i).tsupport_subset hmem)

theorem whitneyPartition_nonneg (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  change 0 ≤ whitneyPartitionFn i x; rw [whitneyPartitionFn]
  exact div_nonneg (cubeCutoff_nonneg _ _ x) (tsum_nonneg fun _ ↦ cubeCutoff_nonneg _ _ x)

theorem whitneyPartition_le_one (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ 1 := by
  change whitneyPartitionFn i x ≤ 1; rw [whitneyPartitionFn]
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
  · obtain ⟨V, s, hxV, _, hzero, hsum_eq, hsum_ge⟩ := whitneyBump_local_finset hd hΩ_bdd hx
    have hden_pos : 0 < whitneyBumpSum Ω x := lt_of_lt_of_le zero_lt_one (hsum_ge x hxV)
    rw [div_le_one hden_pos]
    by_cases his : i ∈ s
    · rw [hsum_eq x hxV]; exact Finset.single_le_sum (fun _ _ ↦ cubeCutoff_nonneg _ _ x) his
    · rw [hzero i his x hxV]; exact hden_pos.le
  · have h0 : whitneyBump i x = 0 := by_contra fun hne ↦
      hx (whitneyOpenCube_subset i (tsupport_whitneyBump_subset i (subset_closure hne)))
    simp [h0]

theorem whitneyPartition_locallyFinite (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (s : Finset (WhitneyIndex Ω)),
      x ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ i ∉ s, ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y = 0) ∧
      (∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i ∈ s, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y = 1) := by
  obtain ⟨V, s, hxV, hVΩ, hzero, hsum_eq, hsum_ge⟩ := whitneyBump_local_finset hd hΩ_bdd hx
  refine ⟨V, s, hxV, hVΩ, fun i hi y hyV ↦ by
      change whitneyPartitionFn i y = 0; rw [whitneyPartitionFn, hzero i hi y hyV, zero_div],
    fun y hyV ↦ by
      change ∑ i ∈ s, whitneyPartitionFn i y = 1
      simp_rw [whitneyPartitionFn, ← Finset.sum_div, ← hsum_eq y hyV]
      exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (hsum_ge y hyV)))⟩

theorem whitneyPartition_hasSum_one (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    HasSum (fun i : WhitneyIndex Ω ↦
      (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) 1 :=
  let ⟨_, _, hxV, _, hzero, hsum⟩ := whitneyPartition_locallyFinite hd hΩ_bdd hx
  hsum _ hxV ▸ hasSum_sum_of_ne_finset_zero fun i hi ↦ hzero i hi _ hxV

theorem whitneyPartition_tsum_eq_one (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∑' i : WhitneyIndex Ω,
      (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 :=
  (whitneyPartition_hasSum_one hd hΩ_bdd hx).tsum_eq

private lemma hasFDerivAt_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) {f : ι → E → F}
    {f' : ι → E →L[ℝ] F} {x : E} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
      funext fun y ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem whitneyPartition_tsum_gradient_eq_zero (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∑' i : WhitneyIndex Ω,
      gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  obtain ⟨V, s, hxV, _, hzero, hsum⟩ := whitneyPartition_locallyFinite hd hΩ_bdd hx
  rw [tsum_eq_sum fun i hi ↦ by
    have hev : (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) fun y hyV ↦ hzero i hi y hyV
    rw [gradient, hev.fderiv_eq]; simp]
  have hsum_ev :
      (fun y ↦ ∑ i ∈ s, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᶠ[𝓝 x]
        fun _ ↦ (1 : ℝ) := Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) hsum
  have heq_fderiv : ∑ i ∈ s, fderiv ℝ
      (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    rw [← (hasFDerivAt_finset_sum s fun i _ ↦
      ((whitneyPartition hd hΩ_bdd i).contDiff.differentiable (by simp) x).hasFDerivAt).fderiv,
      hsum_ev.fderiv_eq]; simp
  simpa [gradient, map_sum, map_zero] using
    congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm heq_fderiv

theorem norm_gradient_whitneyPartition_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤
      whitneyGradConst d * (whitneySide i)⁻¹ := by
  classical
  by_cases hxU : x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))
  · obtain ⟨V, s, hxV, _, _, hsum_eq, hsum_ge⟩ :=
      whitneyBump_local_finset hd hΩ_bdd (whitneyOpenCube_subset i hxU)
    let S_s : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j ∈ s, whitneyBump j y
    have hS_pos : 1 ≤ S_s x := by dsimp only [S_s]; rw [← hsum_eq x hxV]; exact hsum_ge x hxV
    have hS_ne : S_s x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hS_pos)
    have hdiff_bump : ∀ j : WhitneyIndex Ω, DifferentiableAt ℝ (whitneyBump j) x :=
      fun _ ↦ (contDiff_cubeCutoff _ _).differentiable (by simp) x
    have hinv_S : HasFDerivAt (fun y ↦ (S_s y)⁻¹)
        ((-(S_s x ^ 2)⁻¹) • ∑ j ∈ s, fderiv ℝ (whitneyBump j) x) x := by
      have := (hasDerivAt_inv hS_ne).comp_hasFDerivAt x
        (hasFDerivAt_finset_sum s fun j _ ↦ (hdiff_bump j).hasFDerivAt)
      convert this using 1; ext v; simp
    have hmul : HasFDerivAt (fun y ↦ whitneyBump i y * (S_s y)⁻¹)
        (whitneyBump i x • (-(S_s x ^ 2)⁻¹ • ∑ j ∈ s, fderiv ℝ (whitneyBump j) x) +
          (S_s x)⁻¹ • fderiv ℝ (whitneyBump i) x) x := (hdiff_bump i).hasFDerivAt.mul hinv_S
    have hev : (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x]
        fun y ↦ whitneyBump i y * (S_s y)⁻¹ :=
      Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) fun y hyV ↦ by
        change whitneyPartitionFn i y = whitneyBump i y * (S_s y)⁻¹
        simp only [whitneyPartitionFn, S_s, hsum_eq y hyV, div_eq_mul_inv]
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hev.fderiv_eq, hmul.fderiv]
    have hS_fderiv_norm : ‖∑ j ∈ s, fderiv ℝ (whitneyBump j) x‖ ≤
        whitneyOverlapConst d *
          (2 * Real.sqrt d * whitneyCutoffDerivBound * (whitneySide i)⁻¹) := by
      let s' := s.filter fun j ↦ x ∈ (whitneyOpenCube j : Set (EuclideanSpace ℝ (Fin d)))
      rw [show ∑ j ∈ s, fderiv ℝ (whitneyBump j) x = ∑ j ∈ s', fderiv ℝ (whitneyBump j) x by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rfl
        · exact fderiv_of_notMem_tsupport ℝ fun hmem ↦ hj (tsupport_whitneyBump_subset j hmem)]
      obtain ⟨t, ht_card, ht_mem⟩ := whitneyOpenCube_overlap_finset hd (Ω := Ω) x
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
        2 * Real.sqrt d * whitneyCutoffDerivBound * (whitneySide i)⁻¹) fun j hj ↦
        (norm_fderiv_cubeCutoff_le (whitneyCenter j) (whitneySide_pos j) x).trans
          ((mul_le_mul_of_nonneg_left (whitneySide_inv_le_of_mem_whitneyOpenCube hd hxU
            (Finset.mem_filter.mp hj).2)
            (mul_nonneg (Real.sqrt_nonneg d) whitneyCutoffDerivBound_pos.le)).trans_eq
            (by ring))).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, whitneyOverlapConst_def]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Finset.card_le_card fun j hj ↦
          ht_mem j (Finset.mem_filter.mp hj).2).trans ht_card)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg d))
          whitneyCutoffDerivBound_pos.le) (inv_nonneg.mpr (whitneySide_pos i).le))
    have hinv_le1 : |(S_s x)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hS_pos))]
      exact inv_le_one_of_one_le₀ hS_pos
    have hcoeff_le1 : |whitneyBump i x * -(S_s x ^ 2)⁻¹| ≤ 1 := by
      change |cubeCutoff (whitneyCenter i) (whitneySide i) x * -(S_s x ^ 2)⁻¹| ≤ 1
      rw [abs_mul, abs_neg, abs_of_nonneg (cubeCutoff_nonneg _ _ x),
        abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hS_ne))]
      simpa using mul_le_mul (cubeCutoff_le_one _ _ x)
        (inv_le_one_of_one_le₀ (one_le_pow₀ hS_pos)) (inv_nonneg.mpr (sq_nonneg _)) zero_le_one
    refine (norm_add_le _ _).trans ?_
    rw [smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hcoeff_le1 hS_fderiv_norm (norm_nonneg _) zero_le_one
    have h2 : |(S_s x)⁻¹| * ‖fderiv ℝ (whitneyBump i) x‖ ≤
        1 * (Real.sqrt d * whitneyCutoffDerivBound * (whitneySide i)⁻¹) :=
      mul_le_mul hinv_le1 (norm_fderiv_cubeCutoff_le (whitneyCenter i) (whitneySide_pos i) x)
        (norm_nonneg _) zero_le_one
    linarith [show whitneyGradConst d * (whitneySide i)⁻¹ =
      1 * (whitneyOverlapConst d * (2 * Real.sqrt d * whitneyCutoffDerivBound *
        (whitneySide i)⁻¹)) + 1 * (Real.sqrt d * whitneyCutoffDerivBound *
        (whitneySide i)⁻¹) by rw [whitneyGradConst_def]; ring]
  · rw [TauCeti.gradient_of_notMem_tsupport
      fun hmem ↦ hxU ((whitneyPartition hd hΩ_bdd i).tsupport_subset hmem), norm_zero]
    exact mul_nonneg (whitneyGradConst_pos hd).le (inv_nonneg.mpr (whitneySide_pos i).le)

theorem boundaryDist_mul_norm_gradient_whitneyPartition_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : WhitneyIndex Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist Ω x *
        ‖gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤
      whitneyWeightedGradConst d := by
  by_cases hxU : x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))
  · have hside_pos := whitneySide_pos i
    refine (mul_le_mul (boundaryDist_bounds_of_mem_whitneyOpenCube i hxU).2
      (norm_gradient_whitneyPartition_le hd hΩ_bdd i x) (norm_nonneg _)
      (mul_nonneg (whitneyUpperConst_pos hd).le hside_pos.le)).trans_eq ?_
    rw [whitneyWeightedGradConst_def]; field_simp [hside_pos.ne']
  · rw [TauCeti.gradient_of_notMem_tsupport
      fun hmem ↦ hxU ((whitneyPartition hd hΩ_bdd i).tsupport_subset hmem), norm_zero, mul_zero]
    exact (whitneyWeightedGradConst_pos hd).le

end SmoothPartitionOfUnity

section MainLemma

/-- **Lemma `lem:whitney_covering` (`main.tex:326-360`)**:
For `0 < d` and a bounded open set `Ω ⊆ ℝ^d`, there exist a countable index type `ι`,
centers `c i`, closed cubes `Q i = closedCube (c i) (ℓ i)` with side lengths `ℓ i > 0`,
concentric `(9 / 8)`-dilated open cubes `U i = openCube (c i) ((9 / 8 : ℝ) * ℓ i)`,
dimension-only positive constants `c_d, C_d, N_d, A_d, B_d`, and smooth cutoff
functions `ψ i ∈ C_c^∞(U i)` forming a locally finite partition of unity on `Ω` with all
Whitney bounds. -/
theorem lem_whitney_covering {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (ι : Type) (_ : Countable ι)
      (c : ι → EuclideanSpace ℝ (Fin d))
      (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
      (ℓ : ι → ℝ)
      (U : ι → Opens (EuclideanSpace ℝ (Fin d)))
      (ψ : ∀ i : ι, 𝓓(U i, ℝ)),
      (∀ i, IsClosed (Q i) ∧ 0 < ℓ i ∧
        Q i = closedCube (c i) (ℓ i) ∧
        U i = openCube (c i) ((9 / 8 : ℝ) * ℓ i)) ∧
      Pairwise (fun i j ↦ Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ i, IsCompact (closure (U i : Set (EuclideanSpace ℝ (Fin d)))) ∧
        closure (U i : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (⋃ i, (U i : Set (EuclideanSpace ℝ (Fin d)))) =
        (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (s : Finset ι),
          x ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
          ∀ i ∉ s, Disjoint (V : Set (EuclideanSpace ℝ (Fin d)))
            (U i : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ i, ∀ x ∈ (U i : Set (EuclideanSpace ℝ (Fin d))),
        whitneyLowerConst d * ℓ i ≤ boundaryDist Ω x ∧
        boundaryDist Ω x ≤ whitneyUpperConst d * ℓ i) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ∑' i : ι, Set.indicator (U i : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ (1 : ℝ)) x ≤
          whitneyOverlapConst d) ∧
      (∀ i x, 0 ≤ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x ∧
        (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ 1) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        HasSum (fun i ↦ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x) 1) ∧
      (∀ i x, ‖gradient (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤
        whitneyGradConst d * (ℓ i)⁻¹) ∧
      (∀ i, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        boundaryDist Ω x * ‖gradient (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤
          whitneyWeightedGradConst d) :=
  ⟨WhitneyIndex Ω, inferInstance, whitneyCenter, whitneyCube, whitneySide, whitneyOpenCube,
    whitneyPartition hd hΩ_bdd,
    fun i ↦ ⟨whitneyCube_isClosed i, whitneySide_pos i, whitneyCube_def i, whitneyOpenCube_def i⟩,
    whitneyCube_pairwise_disjoint_interior, iUnion_whitneyCube_eq hd hΩ_bdd,
    fun i ↦ ⟨closure_whitneyOpenCube_isCompact i, closure_whitneyOpenCube_subset i⟩,
    iUnion_whitneyOpenCube_eq hd hΩ_bdd,
    fun _ hx ↦ let ⟨V, s, hxV, _, hdisj⟩ := whitneyOpenCube_locallyFinite hd hΩ_bdd hx
      ⟨V, s, hxV, hdisj⟩,
    fun i _ hx ↦ boundaryDist_bounds_of_mem_whitneyOpenCube i hx,
    fun x ↦ tsum_indicator_whitneyOpenCube_le hd x,
    fun i x ↦ ⟨whitneyPartition_nonneg hd hΩ_bdd i x, whitneyPartition_le_one hd hΩ_bdd i x⟩,
    fun _ hx ↦ whitneyPartition_hasSum_one hd hΩ_bdd hx,
    fun i x ↦ norm_gradient_whitneyPartition_le hd hΩ_bdd i x,
    fun i x _ ↦ boundaryDist_mul_norm_gradient_whitneyPartition_le hd hΩ_bdd i x⟩

end MainLemma

end Papers.arxiv_2611_11442
