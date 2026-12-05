module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2606_03553.Formulation
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgradient Calculus and Fenchel Conjugate of the $\ell_1$ Norm (`arXiv:2606.03553v1`)

This module formalizes the convex subdifferential calculus for the coordinate $\ell_1$ norm and
the empirical Adversarial PCA risk $\widehat{\mathcal{R}}_\delta(\beta)$, together with the
bridge to `TauCeti.subdifferential` and the exact Fenchel conjugate `TauCeti.fenchelConjugate`
of `l1VecNorm`.

## Main declarations

* `dotPairing`, `dotPairing_apply`: canonical coordinate dot-product bilinear pairing on
  `Fin m → ℝ`.
* `isSubgradient`, `subdiff`, `mem_subdiff_iff`, `mem_subdiff_iff_mem_subdifferential`,
  `zero_mem_subdiff_iff_isMinOn`: coordinate subdifferential API and equivalence with
  `TauCeti.subdifferential`.
* `convexOn_l1VecNorm`, `convexOn_advPCARisk`: convexity of `l1VecNorm` and `advPCARisk`.
* `l1Subdiff`, `mem_l1Subdiff_iff`, `mem_l1Subdiff_zero_iff`,
  `dotProduct_le_lInfVecNorm_mul_l1VecNorm`, `mem_l1Subdiff_iff_dotProduct_eq`,
  `posSign_mem_l1Subdiff`, `subdiff_l1VecNorm_eq`, `fenchelConjugate_l1VecNorm_eq`:
  explicit $\ell_1$ subdifferential, Hölder bound, and exact Fenchel conjugate of `l1VecNorm`.
* `halfSubdiffAdvPCARisk`, `mem_subdiff_advPCARisk_iff`, `zero_mem_subdiff_advPCARisk_iff`,
  `isMinOn_advPCARisk_iff`: exact subdifferential and global optimality characterization for
  `advPCARisk`.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`):
* Appendix A.5: `convexOn_advPCARisk`, `l1Subdiff`,
  `subdiff_l1VecNorm_eq`, `halfSubdiffAdvPCARisk`, `mem_subdiff_advPCARisk_iff`,
  `zero_mem_subdiff_advPCARisk_iff`, `isMinOn_advPCARisk_iff`.
* Appendix B.4 (Lemma 1, L1048--1058): `dotPairing`,
  `mem_subdiff_iff_mem_subdifferential`, `fenchelConjugate_l1VecNorm_eq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Coordinate bilinear pairing, subgradients, and convexity of `advPCARisk` -/

/-- Canonical coordinate dot-product bilinear pairing `(u, v) ↦ u ⬝ᵥ v` on `Fin m → ℝ`. -/
def dotPairing (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ u ⬝ᵥ v
      map_add' := fun v₁ v₂ ↦ dotProduct_add u v₁ v₂
      map_smul' := fun c v ↦ by simp [dotProduct_smul, smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ add_dotProduct u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v ↦ by simp [smul_dotProduct, smul_eq_mul]

/-- Evaluation of `dotPairing` as the coordinate dot product `u ⬝ᵥ v`. -/
@[simp, grind =]
lemma dotPairing_apply {m : ℕ} (u v : Fin m → ℝ) : dotPairing m u v = u ⬝ᵥ v := rfl

/-- A vector `v` is a subgradient of `f : (Fin m → ℝ) → ℝ` at `β` if
`f β' ≥ f β + v ⬝ᵥ (β' - β)` for all `β' : Fin m → ℝ`. -/
def isSubgradient {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β v : Fin m → ℝ) : Prop :=
  ∀ β' : Fin m → ℝ, f β' ≥ f β + v ⬝ᵥ (β' - β)

/-- Definitional equality for `isSubgradient`. -/
lemma isSubgradient_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β v : Fin m → ℝ) :
    isSubgradient f β v ↔ ∀ β' : Fin m → ℝ, f β' ≥ f β + v ⬝ᵥ (β' - β) :=
  Iff.rfl

/-- Subdifferential $\partial f(\beta)$ of `f : (Fin m → ℝ) → ℝ` at `β`. -/
def subdiff {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {v | isSubgradient f β v}

/-- Definitional equality for `subdiff`. -/
lemma subdiff_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β : Fin m → ℝ) :
    subdiff f β = {v | isSubgradient f β v} := rfl

/-- Membership characterization for `subdiff`. -/
@[simp, grind =]
lemma mem_subdiff_iff {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β v : Fin m → ℝ) :
    v ∈ subdiff f β ↔ ∀ β' : Fin m → ℝ, f β' ≥ f β + v ⬝ᵥ (β' - β) :=
  Iff.rfl

/-- Bridge identifying `subdiff f β` with `TauCeti.subdifferential (dotPairing m)` applied to
the extended-real coercion `x ↦ (f x : EReal)`. -/
theorem mem_subdiff_iff_mem_subdifferential {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β v : Fin m → ℝ) :
    v ∈ subdiff f β ↔
      v ∈ TauCeti.subdifferential (dotPairing m) (fun x ↦ (f x : EReal)) β := by
  rw [mem_subdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun β' ↦ ?_
  rw [dotPairing_apply, dotProduct_comm, ge_iff_le]

/-- Zero belongs to `subdiff f β` if and only if `β` globally minimizes `f` on `Set.univ`. -/
theorem zero_mem_subdiff_iff_isMinOn {m : ℕ} (f : (Fin m → ℝ) → ℝ) (β : Fin m → ℝ) :
    (0 : Fin m → ℝ) ∈ subdiff f β ↔ IsMinOn f Set.univ β := by
  simp [isMinOn_iff]

/-- Convexity of the coordinate $\ell_1$ norm `l1VecNorm` on `Set.univ`. -/
theorem convexOn_l1VecNorm {m : ℕ} : ConvexOn ℝ Set.univ (l1VecNorm (m := m)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1VecNorm_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Convexity of the empirical Adversarial PCA risk `advPCARisk X α δ` for `δ ≥ 0`. -/
theorem convexOn_advPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) : ConvexOn ℝ Set.univ (advPCARisk X α δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [advPCARisk_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : α ⬝ᵥ X i - (a • x + b • y) ⬝ᵥ X i =
      a * (α ⬝ᵥ X i - x ⬝ᵥ X i) + b * (α ⬝ᵥ X i - y ⬝ᵥ X i) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc
      α ⬝ᵥ X i - (a * (x ⬝ᵥ X i) + b * (y ⬝ᵥ X i))
          = (a + b) * (α ⬝ᵥ X i) - (a * (x ⬝ᵥ X i) + b * (y ⬝ᵥ X i)) := by rw [hab, one_mul]
      _ = a * (α ⬝ᵥ X i - x ⬝ᵥ X i) + b * (α ⬝ᵥ X i - y ⬝ᵥ X i) := by ring
  set u₁ : ℝ := |α ⬝ᵥ X i - x ⬝ᵥ X i| + δ * l1VecNorm x
  set u₂ : ℝ := |α ⬝ᵥ X i - y ⬝ᵥ X i| + δ * l1VecNorm y
  set u : ℝ := |α ⬝ᵥ X i - (a • x + b • y) ⬝ᵥ X i| + δ * l1VecNorm (a • x + b • y)
  have hu_nonneg : 0 ≤ u := add_nonneg (abs_nonneg _) (mul_nonneg hδ (l1VecNorm_nonneg _))
  have hl1 : l1VecNorm (a • x + b • y) ≤ a * l1VecNorm x + b * l1VecNorm y :=
    convexOn_l1VecNorm.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hu_le : u ≤ a * u₁ + b * u₂ := by
    have habs : |α ⬝ᵥ X i - (a • x + b • y) ⬝ᵥ X i| ≤
        a * |α ⬝ᵥ X i - x ⬝ᵥ X i| + b * |α ⬝ᵥ X i - y ⬝ᵥ X i| := by
      rw [hlin]
      calc
        |a * (α ⬝ᵥ X i - x ⬝ᵥ X i) + b * (α ⬝ᵥ X i - y ⬝ᵥ X i)|
            ≤ |a * (α ⬝ᵥ X i - x ⬝ᵥ X i)| + |b * (α ⬝ᵥ X i - y ⬝ᵥ X i)| := abs_add_le _ _
        _ = a * |α ⬝ᵥ X i - x ⬝ᵥ X i| + b * |α ⬝ᵥ X i - y ⬝ᵥ X i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hδl1 := mul_le_mul_of_nonneg_left hl1 hδ
    dsimp only [u, u₁, u₂]; linarith
  have hsq_le : u ^ 2 ≤ (a * u₁ + b * u₂) ^ 2 := pow_le_pow_left₀ hu_nonneg hu_le 2
  have hconv_sq : (a * u₁ + b * u₂) ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
    have hdiff : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 =
        a * b * (u₁ - u₂) ^ 2 + (1 - (a + b)) * (a * u₁ ^ 2 + b * u₂ ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₁ - u₂))]
  exact hsq_le.trans hconv_sq

/-! ### 2. Subdifferential and Fenchel conjugate of `l1VecNorm` -/

/-- Explicit coordinate subdifferential $\partial \|\beta\|_1$ of the $\ell_1$ norm on
`Fin m → ℝ`. -/
def l1Subdiff {m : ℕ} (β : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {z | (∀ j : Fin m, |z j| ≤ 1) ∧ (∀ j : Fin m, 0 < β j → z j = 1) ∧
    (∀ j : Fin m, β j < 0 → z j = -1)}

/-- Definitional equality for `l1Subdiff`. -/
lemma l1Subdiff_def {m : ℕ} (β : Fin m → ℝ) :
    l1Subdiff β =
      {z | (∀ j : Fin m, |z j| ≤ 1) ∧ (∀ j : Fin m, 0 < β j → z j = 1) ∧
        (∀ j : Fin m, β j < 0 → z j = -1)} := rfl

/-- Membership characterization for `l1Subdiff`. -/
@[simp, grind =]
lemma mem_l1Subdiff_iff {m : ℕ} (β z : Fin m → ℝ) :
    z ∈ l1Subdiff β ↔
      (∀ j : Fin m, |z j| ≤ 1) ∧ (∀ j : Fin m, 0 < β j → z j = 1) ∧
        (∀ j : Fin m, β j < 0 → z j = -1) := Iff.rfl

/-- At `β = 0`, `l1Subdiff 0` is the $\ell_\infty$ unit ball `{z | lInfVecNorm z ≤ 1}`. -/
lemma mem_l1Subdiff_zero_iff {m : ℕ} (z : Fin m → ℝ) :
    z ∈ l1Subdiff (0 : Fin m → ℝ) ↔ lInfVecNorm z ≤ 1 := by
  rw [mem_l1Subdiff_iff, lInfVecNorm_le_iff zero_le_one]; simp

private lemma dotProduct_le_l1VecNorm_of_abs_le_one {m : ℕ} {z β : Fin m → ℝ}
    (hz : ∀ j : Fin m, |z j| ≤ 1) : z ⬝ᵥ β ≤ l1VecNorm β := by
  rw [dotProduct, l1VecNorm_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    z j * β j ≤ |z j * β j| := le_abs_self _
    _ = |z j| * |β j| := abs_mul _ _
    _ ≤ 1 * |β j| := mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)
    _ = |β j| := one_mul _

/-- Hölder inequality on `Fin m → ℝ`: `u ⬝ᵥ v ≤ lInfVecNorm u * l1VecNorm v`. -/
theorem dotProduct_le_lInfVecNorm_mul_l1VecNorm {m : ℕ} (u v : Fin m → ℝ) :
    u ⬝ᵥ v ≤ lInfVecNorm u * l1VecNorm v := by
  rw [dotProduct, l1VecNorm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    u j * v j ≤ |u j * v j| := le_abs_self _
    _ = |u j| * |v j| := abs_mul _ _
    _ ≤ lInfVecNorm u * |v j| :=
      mul_le_mul_of_nonneg_right (abs_le_lInfVecNorm u j) (abs_nonneg _)

/-- Duality characterization of `l1Subdiff`: `z ∈ l1Subdiff β` if and only if
`lInfVecNorm z ≤ 1` and `z ⬝ᵥ β = l1VecNorm β`. -/
theorem mem_l1Subdiff_iff_dotProduct_eq {m : ℕ} (β z : Fin m → ℝ) :
    z ∈ l1Subdiff β ↔ lInfVecNorm z ≤ 1 ∧ z ⬝ᵥ β = l1VecNorm β := by
  rw [mem_l1Subdiff_iff, lInfVecNorm_le_iff zero_le_one]
  constructor
  · rintro ⟨hz1, hpos, hneg⟩
    refine ⟨hz1, ?_⟩
    rw [dotProduct, l1VecNorm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy (β j) 0 with hj | hj | hj
    · rw [hneg j hj, abs_of_neg hj]; ring
    · rw [hj, mul_zero, abs_zero]
    · rw [hpos j hj, abs_of_pos hj, one_mul]
  · rintro ⟨hz1, hdot⟩
    have hcoord_eq : ∀ j : Fin m, z j * β j = |β j| := fun j ↦ by
      have hle : ∀ i : Fin m, z i * β i ≤ |β i| := fun i ↦ calc
        z i * β i ≤ |z i * β i| := le_abs_self _
        _ = |z i| * |β i| := abs_mul _ _
        _ ≤ 1 * |β i| := mul_le_mul_of_nonneg_right (hz1 i) (abs_nonneg _)
        _ = |β i| := one_mul _
      by_contra hne
      have hsum : ∑ i : Fin m, z i * β i < ∑ i : Fin m, |β i| :=
        Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hne⟩
      rw [← dotProduct, ← l1VecNorm_def, hdot] at hsum
      exact lt_irrefl _ hsum
    refine ⟨hz1, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have heq := hcoord_eq j; rw [abs_of_pos hj] at heq
      exact mul_right_cancel₀ hj.ne' (heq.trans (one_mul (β j)).symm)
    · have heq := hcoord_eq j; rw [abs_of_neg hj] at heq
      have hzj : -z j = 1 := mul_right_cancel₀ hj.ne (by linarith : (-z j) * β j = 1 * β j)
      linarith

/-- Sign-vector witness in `l1Subdiff β`. -/
lemma posSign_mem_l1Subdiff {m : ℕ} (β : Fin m → ℝ) :
    (fun j : Fin m ↦ posSign (β j)) ∈ l1Subdiff β := by
  rw [mem_l1Subdiff_iff]
  refine ⟨fun _ ↦ abs_posSign_le_one _, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp [posSign_def, hj.le]
  · simp [posSign_def, not_le.mpr hj]

private lemma convex_l1Subdiff {m : ℕ} (β : Fin m → ℝ) : Convex ℝ (l1Subdiff β) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_l1Subdiff_iff] at hz₁ hz₂ ⊢
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · calc
      |(a • z₁ + b • z₂) j| = |a * z₁ j + b * z₂ j| := rfl
      _ ≤ |a * z₁ j| + |b * z₂ j| := abs_add_le _ _
      _ = a * |z₁ j| + b * |z₂ j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (hz₁.1 j) ha) (mul_le_mul_of_nonneg_left (hz₂.1 j) hb)
      _ = 1 := by linarith
  · simp [hz₁.2.1 j hj, hz₂.2.1 j hj, hab]
  · simp [hz₁.2.2 j hj, hz₂.2.2 j hj]; linarith

private lemma isCompact_l1Subdiff {m : ℕ} (β : Fin m → ℝ) : IsCompact (l1Subdiff β) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : l1Subdiff β ⊆ Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1 :=
    fun z hz j _ ↦ abs_le.mp (((mem_l1Subdiff_iff β z).mp hz).1 j)
  have hclosed : IsClosed (l1Subdiff β) := by
    have heq : l1Subdiff β =
        {z : Fin m → ℝ | ∀ j : Fin m, -1 ≤ z j ∧ z j ≤ 1} ∩
          ({z : Fin m → ℝ | ∀ j : Fin m, 0 < β j → z j = 1} ∩
            {z : Fin m → ℝ | ∀ j : Fin m, β j < 0 → z j = -1}) := by
      ext z; simp [mem_l1Subdiff_iff, abs_le]
    rw [heq]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦
        IsClosed.inter (isClosed_le continuous_const (continuous_apply j))
          (isClosed_le (continuous_apply j) continuous_const)
    · simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun j ↦ ?_
      by_cases hj : 0 < β j
      · simpa [hj] using isClosed_eq (continuous_apply j) continuous_const
      · simp [hj]
    · simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun j ↦ ?_
      by_cases hj : β j < 0
      · simpa [hj] using isClosed_eq (continuous_apply j) continuous_const
      · simp [hj]
  exact hbox.of_isClosed_subset hclosed hsub

/-- Exact identification of the subdifferential of `l1VecNorm` with `l1Subdiff`. -/
theorem subdiff_l1VecNorm_eq {m : ℕ} (β : Fin m → ℝ) :
    subdiff l1VecNorm β = l1Subdiff β := by
  ext z
  rw [mem_subdiff_iff, mem_l1Subdiff_iff_dotProduct_eq, lInfVecNorm_le_iff zero_le_one]
  constructor
  · intro hz
    have hcoord : ∀ j : Fin m, |z j| ≤ 1 := fun j ↦ by
      have hp := hz (β + Pi.single j 1)
      have hn := hz (β - Pi.single j 1)
      have hdot_p : z ⬝ᵥ (β + Pi.single j 1 - β) = z j := by simp [add_sub_cancel_left]
      have hdot_n : z ⬝ᵥ (β - Pi.single j 1 - β) = -z j := by simp
      have hl1_p : l1VecNorm (β + Pi.single j 1) ≤ l1VecNorm β + 1 := by
        rw [l1VecNorm_def, l1VecNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hrest :
            ∑ i ∈ Finset.univ.erase j, |(β + Pi.single (M := fun _ ↦ ℝ) j 1) i| =
              ∑ i ∈ Finset.univ.erase j, |β i| :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        rw [hrest, Pi.add_apply, Pi.single_eq_same]
        linarith [abs_add_le (β j) 1, show |(1 : ℝ)| = 1 by norm_num]
      have hl1_n : l1VecNorm (β - Pi.single j 1) ≤ l1VecNorm β + 1 := by
        rw [l1VecNorm_def, l1VecNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hrest :
            ∑ i ∈ Finset.univ.erase j, |(β - Pi.single (M := fun _ ↦ ℝ) j 1) i| =
              ∑ i ∈ Finset.univ.erase j, |β i| :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        rw [hrest, Pi.sub_apply, Pi.single_eq_same (M := fun _ ↦ ℝ) j (1 : ℝ)]
        linarith [show |β j - 1| ≤ |β j| + 1 by simpa using abs_sub_le (β j) 0 1]
      rw [hdot_p] at hp; rw [hdot_n] at hn
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hcoord, le_antisymm (dotProduct_le_l1VecNorm_of_abs_le_one hcoord) ?_⟩
    have h0 := hz 0
    rw [l1VecNorm_zero, zero_sub, dotProduct_neg] at h0
    linarith
  · rintro ⟨hcoord, hdot⟩ β'
    have hle := dotProduct_le_l1VecNorm_of_abs_le_one (β := β') hcoord
    rw [dotProduct_sub, hdot]; linarith

/-- Exact Fenchel conjugate of `l1VecNorm` under `dotPairing m`: `0` on the $\ell_\infty$ unit
ball `{z | lInfVecNorm z ≤ 1}` and `⊤` outside it. -/
theorem fenchelConjugate_l1VecNorm_eq {m : ℕ} (z : Fin m → ℝ) :
    TauCeti.fenchelConjugate (dotPairing m) (fun β ↦ (l1VecNorm β : EReal)) z =
      if lInfVecNorm z ≤ 1 then 0 else ⊤ := by
  split_ifs with hz
  · refine le_antisymm (TauCeti.fenchelConjugate_le (B := dotPairing m) fun β ↦ ?_) ?_
    · rw [← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr
        ((dotProduct_comm β z).trans_le
          (dotProduct_le_l1VecNorm_of_abs_le_one ((lInfVecNorm_le_iff zero_le_one).mp hz))))
    · simpa [l1VecNorm_zero] using
        TauCeti.sub_le_fenchelConjugate (B := dotPairing m) (fun β ↦ (l1VecNorm β : EReal)) 0 z
  · rw [lInfVecNorm_le_iff zero_le_one] at hz
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    set F := TauCeti.fenchelConjugate (dotPairing m) (fun β ↦ (l1VecNorm β : EReal)) z
    by_contra hne_top
    have hne_bot : F ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (B := dotPairing m)
        (f := fun β ↦ (l1VecNorm β : EReal)) (x := (0 : Fin m → ℝ)) (EReal.coe_ne_top _) z
    have hF_coe : (F.toReal : EReal) = F := EReal.coe_toReal hne_top hne_bot
    set t : ℝ := max 0 ((F.toReal + 1) / (|z j| - 1))
    have ht_nn : 0 ≤ t := le_max_left _ _
    let β : Fin m → ℝ := Pi.single j (t * posSign (z j))
    have hdot : dotPairing m β z = t * |z j| := by
      rw [dotPairing_apply, dotProduct,
        Finset.sum_eq_single j (fun i _ hi ↦ by simp [β, hi])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))]
      simp only [β, Pi.single_eq_same]
      rw [mul_assoc, posSign_mul_self_eq_abs]
    have hl1 : l1VecNorm β = t := by
      rw [l1VecNorm_def,
        Finset.sum_eq_single j (fun i _ hi ↦ by simp [β, hi])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))]
      simp only [β, Pi.single_eq_same, abs_mul, abs_posSign_eq_one, mul_one, abs_of_nonneg ht_nn]
    have hsub := TauCeti.sub_le_fenchelConjugate (B := dotPairing m)
      (fun x ↦ (l1VecNorm x : EReal)) β z
    change _ ≤ F at hsub
    rw [← EReal.coe_sub, ← hF_coe, EReal.coe_le_coe_iff, hdot, hl1] at hsub
    have hgap_pos : 0 < |z j| - 1 := sub_pos.mpr hj
    have ht_ge : (F.toReal + 1) / (|z j| - 1) ≤ t := le_max_right _ _
    have hmul : F.toReal + 1 ≤ t * (|z j| - 1) := (div_le_iff₀ hgap_pos).mp ht_ge
    linarith

/-! ### 3. Exact subdifferential of the Adversarial PCA risk -/

/-- Half-subdifferential set $\frac{1}{2}\partial \widehat{\mathcal{R}}_\delta(\beta)$:
`Xᵀ X (β - α) + ‖X (β - α)‖₁ δ z - δ ‖β‖₁ Xᵀ s + n δ² ‖β‖₁ z` for `s ∈ ∂‖X(α - β)‖₁` and
`z ∈ ∂‖β‖₁`. -/
def halfSubdiffAdvPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | ∃ s ∈ l1Subdiff (X *ᵥ (α - β)), ∃ z ∈ l1Subdiff β,
    w = Xᵀ *ᵥ (X *ᵥ (β - α)) + (δ * l1VecNorm (X *ᵥ (β - α))) • z -
      (δ * l1VecNorm β) • (Xᵀ *ᵥ s) + ((n : ℝ) * δ ^ 2 * l1VecNorm β) • z}

/-- Definitional equality for `halfSubdiffAdvPCARisk`. -/
lemma halfSubdiffAdvPCARisk_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) :
    halfSubdiffAdvPCARisk X α δ β =
      {w | ∃ s ∈ l1Subdiff (X *ᵥ (α - β)), ∃ z ∈ l1Subdiff β,
        w = Xᵀ *ᵥ (X *ᵥ (β - α)) + (δ * l1VecNorm (X *ᵥ (β - α))) • z -
          (δ * l1VecNorm β) • (Xᵀ *ᵥ s) + ((n : ℝ) * δ ^ 2 * l1VecNorm β) • z} := rfl

private lemma sq_ge_sq_add_two_mul_of_nonneg {u u' step : ℝ} (hu : 0 ≤ u) (_hu' : 0 ≤ u')
    (hstep : u + step ≤ u') : u' ^ 2 ≥ u ^ 2 + 2 * u * step := by
  rcases le_total 0 (u + step) with hc | _hc
  · linarith [pow_le_pow_left₀ hc hstep 2, sq_nonneg step]
  · nlinarith [sq_nonneg u', sq_nonneg u]

private lemma halfSubdiffVec_dotProduct {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (δ : ℝ) (β : Fin d → ℝ) {s : Fin n → ℝ}
    (hs : s ∈ l1Subdiff (X *ᵥ (α - β))) (z Δ : Fin d → ℝ) :
    (Xᵀ *ᵥ (X *ᵥ (β - α)) + (δ * l1VecNorm (X *ᵥ (β - α))) • z -
      (δ * l1VecNorm β) • (Xᵀ *ᵥ s) + ((n : ℝ) * δ ^ 2 * l1VecNorm β) • z) ⬝ᵥ Δ =
      ∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) *
        (-(s i * ((X *ᵥ Δ) i)) + δ * (z ⬝ᵥ Δ)) := by
  have hrow_sub : ∀ i : Fin n, (X *ᵥ (α - β)) i = α ⬝ᵥ X i - β ⬝ᵥ X i := fun i ↦ by
    simp only [Matrix.mulVec_sub, Pi.sub_apply]
    rw [dotProduct_comm α (X i), dotProduct_comm β (X i)]; rfl
  have hs_abs_self : ∀ i : Fin n,
      |α ⬝ᵥ X i - β ⬝ᵥ X i| * s i = α ⬝ᵥ X i - β ⬝ᵥ X i := fun i ↦ by
    have hmem := (mem_l1Subdiff_iff (X *ᵥ (α - β)) s).mp hs
    rcases lt_trichotomy (α ⬝ᵥ X i - β ⬝ᵥ X i) 0 with hlt | heq | hgt
    · rw [hmem.2.2 i (hrow_sub i ▸ hlt), abs_of_neg hlt]; ring
    · rw [heq, abs_zero, zero_mul]
    · rw [hmem.2.1 i (hrow_sub i ▸ hgt), abs_of_pos hgt, mul_one]
  have hl1_eq : l1VecNorm (X *ᵥ (β - α)) = ∑ i : Fin n, |α ⬝ᵥ X i - β ⬝ᵥ X i| := by
    rw [l1VecNorm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : (X *ᵥ (β - α)) i = -(α ⬝ᵥ X i - β ⬝ᵥ X i) := by
      rw [← hrow_sub, ← Pi.neg_apply, ← Matrix.mulVec_neg, neg_sub]
    rw [hxi, abs_neg]
  have htr_dot : ∀ u : Fin n → ℝ, (Xᵀ *ᵥ u) ⬝ᵥ Δ = u ⬝ᵥ (X *ᵥ Δ) := fun u ↦ by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have h1 : (Xᵀ *ᵥ (X *ᵥ (β - α))) ⬝ᵥ Δ =
      ∑ i : Fin n, (-(|α ⬝ᵥ X i - β ⬝ᵥ X i| * s i)) * ((X *ᵥ Δ) i) := by
    rw [htr_dot, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : (X *ᵥ (β - α)) i = -(α ⬝ᵥ X i - β ⬝ᵥ X i) := by
      rw [← hrow_sub, ← Pi.neg_apply, ← Matrix.mulVec_neg, neg_sub]
    conv_lhs => rw [hxi, ← hs_abs_self i]
  have h2 : ((δ * l1VecNorm (X *ᵥ (β - α))) • z) ⬝ᵥ Δ =
      ∑ i : Fin n, |α ⬝ᵥ X i - β ⬝ᵥ X i| * (δ * (z ⬝ᵥ Δ)) := by
    rw [smul_dotProduct, smul_eq_mul, hl1_eq, ← Finset.sum_mul]; ring
  have h3 : ((δ * l1VecNorm β) • (Xᵀ *ᵥ s)) ⬝ᵥ Δ =
      ∑ i : Fin n, (δ * l1VecNorm β) * (s i * ((X *ᵥ Δ) i)) := by
    rw [smul_dotProduct, smul_eq_mul, htr_dot, dotProduct, Finset.mul_sum]
  have h4 : (((n : ℝ) * δ ^ 2 * l1VecNorm β) • z) ⬝ᵥ Δ =
      ∑ _i : Fin n, (δ * l1VecNorm β) * (δ * (z ⬝ᵥ Δ)) := by
    rw [smul_dotProduct, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [add_dotProduct, sub_dotProduct, add_dotProduct, h1, h2, h3, h4,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma halfSubdiffAdvPCARisk_subset {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β w : Fin d → ℝ)
    (hw : w ∈ halfSubdiffAdvPCARisk X α δ β) :
    ((2 : ℝ) • w) ∈ subdiff (advPCARisk X α δ) β := by
  rcases hw with ⟨s, hs, z, hz, rfl⟩
  have hs_sub : s ∈ subdiff l1VecNorm (X *ᵥ (α - β)) := (subdiff_l1VecNorm_eq _).symm ▸ hs
  have hz_sub : z ∈ subdiff l1VecNorm β := (subdiff_l1VecNorm_eq _).symm ▸ hz
  rw [mem_subdiff_iff]
  intro β'
  rw [advPCARisk_def, advPCARisk_def]
  have hs_i : ∀ i : Fin n,
      |α ⬝ᵥ X i - β' ⬝ᵥ X i| - |α ⬝ᵥ X i - β ⬝ᵥ X i| ≥ s i * (-((X i) ⬝ᵥ (β' - β))) :=
    fun i ↦ by
      have hsingle := hs_sub (X *ᵥ (α - β) + Pi.single i (-((X i) ⬝ᵥ (β' - β))))
      have hdot_single : s ⬝ᵥ (X *ᵥ (α - β) + Pi.single i (-((X i) ⬝ᵥ (β' - β))) -
          X *ᵥ (α - β)) = s i * (-((X i) ⬝ᵥ (β' - β))) := by simp [add_sub_cancel_left]
      have hl1_diff :
          l1VecNorm (X *ᵥ (α - β) + Pi.single i (-((X i) ⬝ᵥ (β' - β)))) -
            l1VecNorm (X *ᵥ (α - β)) =
            |α ⬝ᵥ X i - β' ⬝ᵥ X i| - |α ⬝ᵥ X i - β ⬝ᵥ X i| := by
        rw [l1VecNorm_def, l1VecNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest :
            ∑ k ∈ Finset.univ.erase i,
                |(X *ᵥ (α - β) + Pi.single (M := fun _ ↦ ℝ) i (-((X i) ⬝ᵥ (β' - β)))) k| =
              ∑ k ∈ Finset.univ.erase i, |(X *ᵥ (α - β)) k| :=
          Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
        rw [hrest]
        have hi0 : (X *ᵥ (α - β)) i = α ⬝ᵥ X i - β ⬝ᵥ X i := by
          simp only [Matrix.mulVec_sub, Pi.sub_apply]
          rw [dotProduct_comm α (X i), dotProduct_comm β (X i)]; rfl
        have hi1 :
            (X *ᵥ (α - β) + Pi.single (M := fun _ ↦ ℝ) i (-((X i) ⬝ᵥ (β' - β)))) i =
              α ⬝ᵥ X i - β' ⬝ᵥ X i := by
          rw [Pi.add_apply, Pi.single_eq_same (M := fun _ ↦ ℝ) i (-((X i) ⬝ᵥ (β' - β))),
            hi0, dotProduct_sub, dotProduct_comm (X i) β', dotProduct_comm (X i) β]
          ring
        rw [hi1, hi0]; ring
      rw [hdot_single] at hsingle; linarith
  have hz_diff : l1VecNorm β' - l1VecNorm β ≥ z ⬝ᵥ (β' - β) := by linarith [hz_sub β']
  have hsum_ge :
      ∑ i : Fin n, (|α ⬝ᵥ X i - β' ⬝ᵥ X i| + δ * l1VecNorm β') ^ 2 ≥
        ∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2 +
          ∑ i : Fin n, 2 * (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) *
            (-(s i * ((X *ᵥ (β' - β)) i)) + δ * (z ⬝ᵥ (β' - β))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ sq_ge_sq_add_two_mul_of_nonneg
      (add_nonneg (abs_nonneg _) (mul_nonneg hδ (l1VecNorm_nonneg β)))
      (add_nonneg (abs_nonneg _) (mul_nonneg hδ (l1VecNorm_nonneg β'))) ?_
    have h1 := hs_i i
    have h2 := mul_le_mul_of_nonneg_left hz_diff hδ
    have hXΔ : (X *ᵥ (β' - β)) i = X i ⬝ᵥ (β' - β) := rfl
    rw [hXΔ]; linarith
  have hcross_eq :
      ((2 : ℝ) • (Xᵀ *ᵥ (X *ᵥ (β - α)) + (δ * l1VecNorm (X *ᵥ (β - α))) • z -
        (δ * l1VecNorm β) • (Xᵀ *ᵥ s) + ((n : ℝ) * δ ^ 2 * l1VecNorm β) • z)) ⬝ᵥ
          (β' - β) =
      ∑ i : Fin n, 2 * (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) *
        (-(s i * ((X *ᵥ (β' - β)) i)) + δ * (z ⬝ᵥ (β' - β))) := by
    rw [smul_dotProduct, smul_eq_mul, halfSubdiffVec_dotProduct X α δ β hs z (β' - β),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma hahn_banach_fin_closed_point {m : ℕ} (K : Set (Fin m → ℝ))
    (hconv : Convex ℝ K) (hclosed : IsClosed K) {x : Fin m → ℝ} (hx : x ∉ K) :
    ∃ (h : Fin m → ℝ) (c : ℝ), (∀ w ∈ K, w ⬝ᵥ h < c) ∧ c < x ⬝ᵥ h := by
  obtain ⟨f, c, hK, hfx⟩ := geometric_hahn_banach_closed_point hconv hclosed hx
  let h : Fin m → ℝ := fun j ↦ f (Pi.single j 1)
  have hf_eq : ∀ v : Fin m → ℝ, f v = v ⬝ᵥ h := fun v ↦ by
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [h, dotProduct, smul_eq_mul]
  exact ⟨h, c, fun w hw ↦ hf_eq w ▸ hK w hw, hf_eq x ▸ hfx⟩

private lemma abs_add_mul_eventually_linear (a b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < ε →
      |a + t * b| = |a| + t * (if a = 0 then |b| else posSign a * b) := by
  by_cases ha : a = 0
  · exact ⟨1, zero_lt_one, fun t ht _ ↦ by simp [ha, abs_mul, abs_of_nonneg ht]⟩
  · refine ⟨|a| / (|b| + 1), div_pos (abs_pos.mpr ha) (by positivity), fun t ht hlt ↦ ?_⟩
    have htb : t * |b| < |a| := by
      linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < |b| + 1)).mp hlt]
    have habs_tb : |t * b| < |a| := by rwa [abs_mul, abs_of_nonneg ht]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have habs : |a| = -a := abs_of_neg ha_neg
      have hneg : a + t * b < 0 := by nlinarith [le_abs_self (t * b), habs_tb, habs]
      rw [abs_of_neg hneg, habs, show posSign a = -1 by simp [posSign_def, not_le.mpr ha_neg]]
      simp [ha]; ring
    · have habs : |a| = a := abs_of_pos ha_pos
      have hpos : 0 < a + t * b := by nlinarith [neg_abs_le (t * b), habs_tb, habs]
      rw [abs_of_pos hpos, habs, show posSign a = 1 by simp [posSign_def, ha_pos.le]]
      simp [ha]

private lemma isCompact_and_convex_halfSubdiffAdvPCARisk {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ) (β : Fin d → ℝ) :
    IsCompact (halfSubdiffAdvPCARisk X α δ β) ∧ Convex ℝ (halfSubdiffAdvPCARisk X α δ β) := by
  let C : Set ((Fin n → ℝ) × (Fin d → ℝ)) := l1Subdiff (X *ᵥ (α - β)) ×ˢ l1Subdiff β
  let Φ : (Fin n → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) := fun p ↦
    Xᵀ *ᵥ (X *ᵥ (β - α)) + (δ * l1VecNorm (X *ᵥ (β - α))) • p.2 -
      (δ * l1VecNorm β) • (Xᵀ *ᵥ p.1) + ((n : ℝ) * δ ^ 2 * l1VecNorm β) • p.2
  have hC_comp : IsCompact C := (isCompact_l1Subdiff _).prod (isCompact_l1Subdiff _)
  have hC_conv : Convex ℝ C := (convex_l1Subdiff _).prod (convex_l1Subdiff _)
  have hΦ_cont : Continuous Φ := by
    have hmul : Continuous (fun q : Fin n → ℝ ↦ Xᵀ *ᵥ q) :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have hsnd : Continuous (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ p.2) := continuous_snd
    exact (((continuous_const.add (hsnd.const_smul (δ * l1VecNorm (X *ᵥ (β - α))))).sub
      ((hmul.comp continuous_fst).const_smul (δ * l1VecNorm β))).add
        (hsnd.const_smul ((n : ℝ) * δ ^ 2 * l1VecNorm β)))
  have himg_eq : Φ '' C = halfSubdiffAdvPCARisk X α δ β := by
    ext w
    rw [halfSubdiffAdvPCARisk_def]
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, C, Φ, Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, z, ⟨hs, hz⟩, hw⟩ ↦ ⟨s, hs, z, hz, hw.symm⟩,
      fun ⟨s, hs, z, hz, hw⟩ ↦ ⟨s, z, ⟨hs, hz⟩, hw.symm⟩⟩
  rw [← himg_eq]
  refine ⟨hC_comp.image hΦ_cont, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  rcases hy₁ with ⟨p₁, hp₁, rfl⟩
  rcases hy₂ with ⟨p₂, hp₂, rfl⟩
  refine ⟨a • p₁ + b • p₂, hC_conv hp₁ hp₂ ha hb hab, ?_⟩
  ext j
  simp only [Φ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
  have hab1 : (Xᵀ *ᵥ (X *ᵥ (β - α))) j =
      a * (Xᵀ *ᵥ (X *ᵥ (β - α))) j + b * (Xᵀ *ᵥ (X *ᵥ (β - α))) j := by
    calc (Xᵀ *ᵥ (X *ᵥ (β - α))) j = (a + b) * (Xᵀ *ᵥ (X *ᵥ (β - α))) j := by rw [hab, one_mul]
      _ = a * (Xᵀ *ᵥ (X *ᵥ (β - α))) j + b * (Xᵀ *ᵥ (X *ᵥ (β - α))) j := by ring
  conv_lhs => rw [hab1]
  ring

private lemma subset_halfSubdiffAdvPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) (β v : Fin d → ℝ)
    (hv : v ∈ subdiff (advPCARisk X α δ) β) :
    ((1 / 2 : ℝ) • v) ∈ halfSubdiffAdvPCARisk X α δ β := by
  obtain ⟨hK_comp, hK_conv⟩ := isCompact_and_convex_halfSubdiffAdvPCARisk X α δ β
  by_contra hnot
  obtain ⟨h, c, hK_lt, hc_lt⟩ :=
    hahn_banach_fin_closed_point _ hK_conv hK_comp.isClosed hnot
  let sStar : Fin n → ℝ := fun i ↦
    if (X *ᵥ (α - β)) i = 0 then -posSign ((X *ᵥ h) i) else posSign ((X *ᵥ (α - β)) i)
  let zStar : Fin d → ℝ := fun j ↦
    if β j = 0 then posSign (h j) else posSign (β j)
  have hsStar : sStar ∈ l1Subdiff (X *ᵥ (α - β)) := by
    rw [mem_l1Subdiff_iff]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only [sStar]; split_ifs
      · rw [abs_neg]; exact abs_posSign_le_one _
      · exact abs_posSign_le_one _
    · simp [sStar, posSign_def, hi.ne', hi.le]
    · simp [sStar, posSign_def, hi.ne, not_le.mpr hi]
  have hzStar : zStar ∈ l1Subdiff β := by
    rw [mem_l1Subdiff_iff]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [zStar]; split_ifs <;> exact abs_posSign_le_one _
    · simp [zStar, posSign_def, hj.ne', hj.le]
    · simp [zStar, posSign_def, hj.ne, not_le.mpr hj]
  let wStar : Fin d → ℝ :=
    Xᵀ *ᵥ (X *ᵥ (β - α)) + (δ * l1VecNorm (X *ᵥ (β - α))) • zStar -
      (δ * l1VecNorm β) • (Xᵀ *ᵥ sStar) + ((n : ℝ) * δ ^ 2 * l1VecNorm β) • zStar
  have hwStar_mem : wStar ∈ halfSubdiffAdvPCARisk X α δ β := ⟨sStar, hsStar, zStar, hzStar, rfl⟩
  have hΦ_lt : wStar ⬝ᵥ h < ((1 / 2 : ℝ) • v) ⬝ᵥ h := lt_trans (hK_lt _ hwStar_mem) hc_lt
  have hrow_sub : ∀ i : Fin n, (X *ᵥ (α - β)) i = α ⬝ᵥ X i - β ⬝ᵥ X i := fun i ↦ by
    simp only [Matrix.mulVec_sub, Pi.sub_apply]
    rw [dotProduct_comm α (X i), dotProduct_comm β (X i)]; rfl
  have h_res_lin : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < ε →
      |α ⬝ᵥ X i - (β + t • h) ⬝ᵥ X i| =
        |α ⬝ᵥ X i - β ⬝ᵥ X i| + t * (-sStar i * ((X *ᵥ h) i)) := fun i ↦ by
    obtain ⟨ε, hε, hlin⟩ := abs_add_mul_eventually_linear ((X *ᵥ (α - β)) i) (-((X *ᵥ h) i))
    refine ⟨ε, hε, fun t ht hlt ↦ ?_⟩
    have h1 : α ⬝ᵥ X i - (β + t • h) ⬝ᵥ X i = (X *ᵥ (α - β)) i + t * (-((X *ᵥ h) i)) := by
      have hXh : (X *ᵥ h) i = h ⬝ᵥ X i := by rw [dotProduct_comm]; rfl
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hrow_sub, hXh]; ring
    rw [h1, show |α ⬝ᵥ X i - β ⬝ᵥ X i| = |(X *ᵥ (α - β)) i| by rw [hrow_sub], hlin t ht hlt]
    congr 1; dsimp only [sStar]; split_ifs
    · rw [abs_neg, ← posSign_mul_self_eq_abs]; ring
    · ring
  have h_beta_lin : ∀ j : Fin d, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < ε →
      |(β + t • h) j| = |β j| + t * (zStar j * h j) := fun j ↦ by
    obtain ⟨ε, hε, hlin⟩ := abs_add_mul_eventually_linear (β j) (h j)
    refine ⟨ε, hε, fun t ht hlt ↦ ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin t ht hlt]
    congr 1; dsimp only [zStar]; split_ifs
    · rw [posSign_mul_self_eq_abs]
    · rfl
  choose εr hεr_pos hεr using h_res_lin
  choose εb hεb_pos hεb using h_beta_lin
  let S_eps : Finset ℝ := ({1} : Finset ℝ) ∪ (Finset.univ.image εr ∪ Finset.univ.image εb)
  have hS_ne : S_eps.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_singleton_self 1)⟩
  set ε₀ : ℝ := S_eps.min' hS_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · rw [Finset.mem_singleton.mp hy1]; exact zero_lt_one
    · rcases Finset.mem_union.mp hy2 with hyr | hyb
      · rcases Finset.mem_image.mp hyr with ⟨i, _, rfl⟩; exact hεr_pos i
      · rcases Finset.mem_image.mp hyb with ⟨j, _, rfl⟩; exact hεb_pos j
  let dr : Fin n → ℝ := fun i ↦ -sStar i * ((X *ᵥ h) i)
  let db : ℝ := zStar ⬝ᵥ h
  have hquad : ∀ t : ℝ, 0 ≤ t → t < ε₀ →
      advPCARisk X α δ (β + t • h) =
        advPCARisk X α δ β + 2 * t * (wStar ⬝ᵥ h) +
          t ^ 2 * ∑ i : Fin n, (dr i + δ * db) ^ 2 := fun t ht hlt ↦ by
    have hl1_t : l1VecNorm (β + t • h) = l1VecNorm β + t * db := by
      rw [l1VecNorm_def, l1VecNorm_def]
      have hterm : ∀ j : Fin d, |(β + t • h) j| = |β j| + t * (zStar j * h j) :=
        fun j ↦ hεb j t ht (lt_of_lt_of_le hlt (Finset.min'_le _ _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hw_dot : wStar ⬝ᵥ h =
        ∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) * (dr i + δ * db) := by
      simpa only [wStar, dr, db, neg_mul] using halfSubdiffVec_dotProduct X α δ β hsStar zStar h
    rw [advPCARisk_def, advPCARisk_def]
    have hterm_t : ∀ i : Fin n,
        (|α ⬝ᵥ X i - (β + t • h) ⬝ᵥ X i| + δ * l1VecNorm (β + t • h)) ^ 2 =
          (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2 +
            2 * t * ((|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) * (dr i + δ * db)) +
            t ^ 2 * (dr i + δ * db) ^ 2 := fun i ↦ by
      have hi_r := hεr i t ht (lt_of_lt_of_le hlt (Finset.min'_le _ _
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
      dsimp only [dr]; rw [hi_r, hl1_t]; ring
    simp_rw [hterm_t, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hw_dot]
  set C2 : ℝ := ∑ i : Fin n, (dr i + δ * db) ^ 2
  set gap : ℝ := ((1 / 2 : ℝ) • v) ⬝ᵥ h - wStar ⬝ᵥ h
  have hgap_pos : 0 < gap := sub_pos.mpr hΦ_lt
  set t : ℝ := min (ε₀ / 2) (gap / (C2 + 1))
  have ht_pos : 0 < t := lt_min (half_pos hε₀_pos) (div_pos hgap_pos (by positivity))
  have ht_lt : t < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hsub_t := (mem_subdiff_iff (advPCARisk X α δ) β v).mp hv (β + t • h)
  rw [hquad t ht_pos.le ht_lt,
    show v ⬝ᵥ (β + t • h - β) = 2 * t * (((1 / 2 : ℝ) • v) ⬝ᵥ h) by
      rw [add_sub_cancel_left, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring] at hsub_t
  have hC2_t : t * C2 ≤ gap := by
    have hle2 : t * (C2 + 1) ≤ gap := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [ht_pos.le]
  have hcontra : 2 * gap ≤ t * C2 :=
    le_of_mul_le_mul_left (by linarith : t * (2 * gap) ≤ t * (t * C2)) ht_pos
  linarith

/-- **Exact subdifferential characterization of `advPCARisk`.** For `δ ≥ 0`,
`v ∈ subdiff (advPCARisk X α δ) β` if and only if
`(1 / 2 : ℝ) • v ∈ halfSubdiffAdvPCARisk X α δ β`. -/
theorem mem_subdiff_advPCARisk_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β v : Fin d → ℝ) :
    v ∈ subdiff (advPCARisk X α δ) β ↔ ((1 / 2 : ℝ) • v) ∈ halfSubdiffAdvPCARisk X α δ β := by
  refine ⟨subset_halfSubdiffAdvPCARisk X α hδ β v, fun hw ↦ ?_⟩
  have h2 := halfSubdiffAdvPCARisk_subset X α hδ β _ hw
  rwa [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2

/-- Characterization of `0 ∈ subdiff (advPCARisk X α δ) β` for `δ ≥ 0`. -/
theorem zero_mem_subdiff_advPCARisk_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) :
    (0 : Fin d → ℝ) ∈ subdiff (advPCARisk X α δ) β ↔
      (0 : Fin d → ℝ) ∈ halfSubdiffAdvPCARisk X α δ β := by
  simpa using mem_subdiff_advPCARisk_iff X α hδ β 0

/-- **Global optimality characterization for `advPCARisk`.** For `δ ≥ 0`, `β` globally minimizes
`advPCARisk X α δ` on `Set.univ` if and only if `0 ∈ halfSubdiffAdvPCARisk X α δ β`. -/
theorem isMinOn_advPCARisk_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) :
    IsMinOn (advPCARisk X α δ) Set.univ β ↔
      (0 : Fin d → ℝ) ∈ halfSubdiffAdvPCARisk X α δ β :=
  (zero_mem_subdiff_iff_isMinOn _ _).symm.trans (zero_mem_subdiff_advPCARisk_iff X α hδ β)

/-- Direct identification of `TauCeti.subdifferential` of `l1VecNorm` with `l1Subdiff`. -/
theorem subdifferential_l1VecNorm_eq {m : ℕ} (β : Fin m → ℝ) :
    TauCeti.subdifferential (dotPairing m) (fun x ↦ (l1VecNorm x : EReal)) β = l1Subdiff β := by
  ext z
  rw [← mem_subdiff_iff_mem_subdifferential, subdiff_l1VecNorm_eq]

/-- Direct characterization of `TauCeti.subdifferential` of `advPCARisk` via
`halfSubdiffAdvPCARisk`. -/
theorem mem_subdifferential_advPCARisk_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β v : Fin d → ℝ) :
    v ∈ TauCeti.subdifferential (dotPairing d) (fun x ↦ (advPCARisk X α δ x : EReal)) β ↔
      ((1 / 2 : ℝ) • v) ∈ halfSubdiffAdvPCARisk X α δ β := by
  rw [← mem_subdiff_iff_mem_subdifferential, mem_subdiff_advPCARisk_iff X α hδ β v]

end Papers.arxiv_2606_03553

end
