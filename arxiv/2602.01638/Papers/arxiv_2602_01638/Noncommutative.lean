module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Spherical Codes", arXiv:2602.01638 (v1), https://arxiv.org/abs/2602.01638 (DOI:
   10.26117/2079-6641-2025-52-3-44-52). Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2602_01638.Classical
public import Papers.arxiv_2602_01638.Defs

/-!
# Noncommutative Spherical Codes and Pfender Linear Programming Bounds

Formalization of the general results from Section 2 of K. Mahesh Krishna, *Noncommutative Spherical
Codes*, arXiv:2602.01638v1 (`CODES.tex`, lines 179–271), covering
modular codes arising from orthonormal bases and frames, the reduction of the commutative `A = ℂ`
case on real vectors to classical spherical codes, the norm-separation consequence, the
noncommutative Pfender linear programming bound on `A⁺`, the noncommutative kissing-number
corollary (`θ = π / 3`), and the subset-domain Pfender bound.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_01638`:

* **Examples, commutative specialization, and norm-separation bound**:
  `Papers.arxiv_2602_01638.IsOrthonormalFamily.isNoncommSphericalCode_of_cos_nonneg`,
  `Papers.arxiv_2602_01638.IsOrthonormalBasis.isNoncommSphericalCode`,
  `Papers.arxiv_2602_01638.isNoncommSphericalCode_stdBasisVec`,
  `Papers.arxiv_2602_01638.isNoncommSphericalCode_of_inner_self_eq_one`,
  `Papers.arxiv_2602_01638.exists_angle_isNoncommSphericalCode_of_inner_self_eq_one`,
  `Papers.arxiv_2602_01638.IsNoncommSphericalCode.norm_sub_ge`, and
  `Papers.arxiv_2602_01638.isNoncommSphericalCode_complex_ofReal_iff`.
* **Noncommutative Pfender bounds**:
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_on_positiveCone`,
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_inv_on_positiveCone`,
  `Papers.arxiv_2602_01638.pfender_bound_noncomm`,
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_inv`,
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_kissing_on_positiveCone`,
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_kissing_inv_on_positiveCone`,
  `Papers.arxiv_2602_01638.noncommDiffInnerSet`,
  `Papers.arxiv_2602_01638.noncommDiffInnerOffDiagSet`,
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_on_diffSet`, and
  `Papers.arxiv_2602_01638.pfender_bound_noncomm_inv_on_diffSet`.

## Source correspondence

* `CODES.tex`, Section 2 (`lines 179–271`):
  - Commutative `A = ℂ` specialization (`line 200`):
    `Papers.arxiv_2602_01638.isNoncommSphericalCode_complex_ofReal_iff`.
  - Example 2.2 (`lines 201–203`):
    `Papers.arxiv_2602_01638.IsOrthonormalBasis.isNoncommSphericalCode`,
    `Papers.arxiv_2602_01638.isNoncommSphericalCode_stdBasisVec`.
  - Example 2.3 (`lines 204–207`):
    `Papers.arxiv_2602_01638.isNoncommSphericalCode_of_inner_self_eq_one` and
    `Papers.arxiv_2602_01638.exists_angle_isNoncommSphericalCode_of_inner_self_eq_one`.
  - Inequality (`\label{PN}`, `lines 208–212`):
    `Papers.arxiv_2602_01638.IsNoncommSphericalCode.norm_sub_ge`.
  - Theorem 2.4 (`\label{PDGSP}`, `lines 214–241`):
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_on_positiveCone`,
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_inv_on_positiveCone`,
    `Papers.arxiv_2602_01638.pfender_bound_noncomm`, and
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_inv`.
  - Corollary 2.5 (`lines 242–253`):
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_kissing_on_positiveCone` and
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_kissing_inv_on_positiveCone`.
  - Theorem 2.6 (`lines 254–270`, generalized without the unused spherical-code hypothesis):
    `Papers.arxiv_2602_01638.noncommDiffInnerSet`,
    `Papers.arxiv_2602_01638.noncommDiffInnerOffDiagSet`,
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_on_diffSet`, and
    `Papers.arxiv_2602_01638.pfender_bound_noncomm_inv_on_diffSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_01638

open scoped ComplexOrder RealInnerProductSpace WithCStarModule

section Helpers

private lemma algebraMap_real_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {r : ℝ} (hr : 0 ≤ r) : (0 : A) ≤ algebraMap ℝ A r := by
  rw [← Real.mul_self_sqrt hr, map_mul]
  have hsa : IsSelfAdjoint (algebraMap ℝ A √r) := IsSelfAdjoint.algebraMap A (star_trivial _)
  simpa [hsa.star_eq] using star_mul_self_nonneg (algebraMap ℝ A √r)

private lemma algebraMap_real_mono {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {r s : ℝ} (hrs : r ≤ s) :
    algebraMap ℝ A r ≤ algebraMap ℝ A s := by
  rw [← sub_nonneg, ← map_sub]
  exact algebraMap_real_nonneg (sub_nonneg.mpr hrs)

end Helpers

section ExamplesAndNormBound

/-- Any orthonormal family `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)` forms a noncommutative `(d, n, θ)`-
spherical code whenever `0 ≤ Real.cos θ`. -/
theorem IsOrthonormalFamily.isNoncommSphericalCode_of_cos_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (hτ : IsOrthonormalFamily A τ) {θ : ℝ} (hθ : 0 ≤ Real.cos θ) :
    IsNoncommSphericalCode d n θ τ := by
  refine ⟨hτ.inner_self_eq_one, fun j k hjk ↦ ?_⟩
  rw [hτ.leftInner_sub_self hjk]
  exact (algebraMap_real_mono (A := A) (show 2 * (1 - Real.cos θ) ≤ 2 by linarith)).trans_eq
    (map_ofNat (algebraMap ℝ A) 2)

/-- An orthonormal basis `τ : Fin d → C⋆ᵐᵒᵈ(A, Fin d → A)` is a noncommutative `(d, d, θ)`-
modular code for every `θ ∈ [0, π / 2)`. -/
theorem IsOrthonormalBasis.isNoncommSphericalCode {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : ℕ} {τ : Fin d → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (hτ : IsOrthonormalBasis A τ) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    IsNoncommSphericalCode d d θ τ :=
  hτ.isOrthonormalFamily.isNoncommSphericalCode_of_cos_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)

/-- The standard basis `stdBasisVec A d` forms a noncommutative `(d, d, θ)`-modular code in
`C⋆ᵐᵒᵈ(A, Fin d → A)` for every `θ ∈ [0, π / 2)`. -/
theorem isNoncommSphericalCode_stdBasisVec (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    IsNoncommSphericalCode d d θ (stdBasisVec A d) :=
  (isOrthonormalBasis_stdBasisVec A d).isNoncommSphericalCode hθ

/-- Any family `τ` in `C⋆ᵐᵒᵈ(A, Fin d → A)` of unit-normed vectors (`leftInner A (τ j) (τ j) = 1`)
satisfying `algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k)` for
all `j ≠ k` is a `(d, n, θ)`-modular code. -/
theorem isNoncommSphericalCode_of_inner_self_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (h1 : ∀ j : Fin n, leftInner A (τ j) (τ j) = 1)
    (hsep : ∀ j k : Fin n, j ≠ k →
      algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k)) :
    IsNoncommSphericalCode d n θ τ :=
  ⟨h1, hsep⟩

/-- Every family `τ` in `C⋆ᵐᵒᵈ(A, Fin d → A)` with `leftInner A (τ j) (τ j) = 1` admits an angle
`θ ∈ [0, 2π)` making it a noncommutative `(d, n, θ)`-modular code. -/
theorem exists_angle_isNoncommSphericalCode_of_inner_self_eq_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (h1 : ∀ j : Fin n, leftInner A (τ j) (τ j) = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), IsNoncommSphericalCode d n θ τ :=
  ⟨0, ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩,
    isNoncommSphericalCode_zero_angle_iff.mpr h1⟩

/-- Every noncommutative `(d, n, θ)`-spherical code over a nontrivial unital C⋆-algebra `A`
satisfies the norm separation inequality `√(2 * (1 - cos θ)) ≤ ‖τ j - τ k‖` for all `j ≠ k`. -/
theorem IsNoncommSphericalCode.norm_sub_ge {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {d n : ℕ} {θ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (hτ : IsNoncommSphericalCode d n θ τ) {j k : Fin n} (hjk : j ≠ k) :
    Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ := by
  have hnonneg : 0 ≤ 2 * (1 - Real.cos θ) := by linarith [Real.cos_le_one θ]
  have hle : algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k) :=
    hτ.le_inner_sub hjk
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (algebraMap_real_nonneg hnonneg)
  rw [norm_algebraMap', Real.norm_of_nonneg hnonneg, ← norm_sq_eq_norm_leftInner_self] at hnorm
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hnorm

private lemma leftInner_complex_ofReal_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    leftInner ℂ
      ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i : Fin d ↦ (x i : ℂ))
      ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i : Fin d ↦ (y i : ℂ)) =
      ((⟪x, y⟫ : ℝ) : ℂ) := by
  rw [leftInner_std_eq, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [WithCStarModule.equiv_symm_pi_apply, mul_comm]

private lemma norm_complex_ofReal_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖(WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i : Fin d ↦ (x i : ℂ)‖ = ‖x‖ := by
  have hsq :
      ‖(WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i : Fin d ↦ (x i : ℂ)‖ ^ 2 =
        ‖x‖ ^ 2 := by
    rw [norm_sq_eq_norm_leftInner_self (A := ℂ), leftInner_complex_ofReal_eq,
      real_inner_self_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i : Fin d ↦ (x i : ℂ)),
    norm_nonneg x]

/-- Commutative `A = ℂ` reduction on real vectors (`CODES.tex`, line 200): embedding a family
`τ : Fin n → EuclideanSpace ℝ (Fin d)` into `C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)` via `ℝ ↪ ℂ` produces a
noncommutative `(d, n, θ)`-spherical code over `ℂ` if and only if `τ` is a classical
`(d, n, θ)`-spherical code in `EuclideanSpace ℝ (Fin d)`. -/
theorem isNoncommSphericalCode_complex_ofReal_iff {d n : ℕ} {θ : ℝ}
    (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsNoncommSphericalCode d n θ
      (fun j : Fin n ↦
        (WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i : Fin d ↦ (τ j i : ℂ)) ↔
      IsSphericalCode d n θ τ := by
  rw [isNoncommSphericalCode_complex_iff]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall₃_congr fun j k _ ↦ ?_)
  · rw [norm_complex_ofReal_eq]
  · rw [leftInner_complex_ofReal_eq, Complex.ofReal_re]

end ExamplesAndNormBound

section PfenderBounds

private lemma pfender_noncomm_core {ι : Type*} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (d : Fin n → Fin n → ι) {d₀ : ι} (hdiag : ∀ j : Fin n, d j j = d₀)
    {φ : ι → ℝ} (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (d j k))
    (hφ_le : ∀ j k : Fin n, j ≠ k → φ (d j k) + c ≤ 0) :
    (n : ℝ) ≤ (φ d₀ + c) / c := by
  let ψ : ι → ℝ := fun x ↦ φ x + c
  have hsum_ge : c * (n : ℝ) ^ 2 ≤ ∑ j : Fin n, ∑ k : Fin n, ψ (d j k) := by
    have hexp : ∑ j : Fin n, ∑ k : Fin n, ψ (d j k) =
        (∑ j : Fin n, ∑ k : Fin n, φ (d j k)) + c * (n : ℝ) ^ 2 := by
      simp_rw [ψ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    linarith
  have hsum_le : ∑ j : Fin n, ∑ k : Fin n, ψ (d j k) ≤ (n : ℝ) * (φ d₀ + c) := by
    have hterm (j : Fin n) : ∑ k : Fin n, ψ (d j k) ≤ φ d₀ + c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hd : ψ (d j j) = φ d₀ + c := by simp [ψ, hdiag j]
      have hoff : ∑ k ∈ Finset.univ.erase j, ψ (d j k) ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ hφ_le j k (Finset.mem_erase.mp hk).1.symm
      linarith
    calc ∑ j : Fin n, ∑ k : Fin n, ψ (d j k)
        ≤ ∑ _j : Fin n, (φ d₀ + c) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * (φ d₀ + c) := by simp; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * (c * (n : ℝ)) ≤ (n : ℝ) * (φ d₀ + c) := by
    nlinarith [hsum_ge, hsum_le]
  have hcn : c * (n : ℝ) ≤ φ d₀ + c := le_of_mul_le_mul_left hmul hn_pos
  exact (le_div_iff₀ hc).mpr (by linarith)

/-- **Noncommutative Pfender linear programming bound** (`A⁺`-domain form): if `τ` is a
noncommutative `(d, n, θ)`-spherical code (`1 ≤ n`), `0 < c`, and `φ : positiveCone A → ℝ`
satisfies `∑ j, ∑ k, φ ⟨leftInner A (τ j - τ k) (τ j - τ k), ...⟩ ≥ 0` and `φ a + c ≤ 0` for
all `a ∈ A⁺` with `algebraMap ℝ A (2 * (1 - cos θ)) ≤ a`, then `n ≤ (φ 0 + c) / c`. -/
theorem pfender_bound_noncomm_on_positiveCone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} (hn : 1 ≤ n) {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} (hτ : IsNoncommSphericalCode d n θ τ)
    {φ : positiveCone A → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
        mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩)
    (hφ_le : ∀ a : positiveCone A,
      algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ (a : A) → φ a + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, zero_mem_positiveCone A⟩ + c) / c := by
  let D : Fin n → Fin n → positiveCone A := fun j k ↦
    ⟨leftInner A (τ j - τ k) (τ j - τ k),
      mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩
  refine pfender_noncomm_core hn hc D (fun j ↦ Subtype.ext (by simp [D])) hφ_pos ?_
  intro j k hjk
  exact hφ_le (D j k) (hτ.le_inner_sub hjk)

/-- **Noncommutative Pfender bound** (inverse `1 / c` form on `A⁺`, valid for all `n : ℕ`):
under the hypotheses of `pfender_bound_noncomm_on_positiveCone` together with `φ 0 + c ≤ 1`,
we have `n ≤ 1 / c`. -/
theorem pfender_bound_noncomm_inv_on_positiveCone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} (hτ : IsNoncommSphericalCode d n θ τ)
    {φ : positiveCone A → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
        mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩)
    (hφ_le : ∀ a : positiveCone A,
      algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ (a : A) → φ a + c ≤ 0)
    (hφ0 : φ ⟨0, zero_mem_positiveCone A⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  by_cases hn : 1 ≤ n
  · exact (pfender_bound_noncomm_on_positiveCone hn hc hτ hφ_pos hφ_le).trans
      (div_le_div_of_nonneg_right hφ0 hc.le)
  · have hn0 : n = 0 := by omega
    subst hn0
    simpa using div_nonneg zero_le_one hc.le

/-- **Noncommutative Pfender bound** (`φ : A → ℝ` form, `1 ≤ n`): for `φ : A → ℝ` satisfying
`∑ j, ∑ k, φ (leftInner A (τ j - τ k) (τ j - τ k)) ≥ 0` and `φ a + c ≤ 0` on
`{a ∈ A⁺ | algebraMap ℝ A (2 * (1 - cos θ)) ≤ a}`, we have `n ≤ (φ 0 + c) / c`. -/
theorem pfender_bound_noncomm {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} (hn : 1 ≤ n) {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} (hτ : IsNoncommSphericalCode d n θ τ)
    {φ : A → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (leftInner A (τ j - τ k) (τ j - τ k)))
    (hφ_le : ∀ a ∈ positiveCone A,
      algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ a → φ a + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  pfender_bound_noncomm_on_positiveCone hn hc hτ (φ := fun a ↦ φ a.1) hφ_pos
    fun a ha ↦ hφ_le a.1 a.2 ha

/-- **Noncommutative Pfender bound** (inverse `1 / c` form for `φ : A → ℝ`, valid for all `n : ℕ`):
under the hypotheses of `pfender_bound_noncomm` together with `φ 0 + c ≤ 1`, we have `n ≤ 1 / c`.
-/
theorem pfender_bound_noncomm_inv {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d n : ℕ} {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} (hτ : IsNoncommSphericalCode d n θ τ)
    {φ : A → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ (leftInner A (τ j - τ k) (τ j - τ k)))
    (hφ_le : ∀ a ∈ positiveCone A,
      algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ a → φ a + c ≤ 0)
    (hφ0 : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  pfender_bound_noncomm_inv_on_positiveCone hc hτ (φ := fun a ↦ φ a.1) hφ_pos
    (fun a ha ↦ hφ_le a.1 a.2 ha) hφ0

/-- **Noncommutative Pfender kissing-number bound** (`θ = π / 3`, `1 ≤ n`): for a noncommutative
`(d, n, π / 3)`-spherical code `τ`, `0 < c`, and `φ : positiveCone A → ℝ` with non-negative code
double sum and `φ a + c ≤ 0` for all `a ∈ A⁺` with `1 ≤ a`, we have `n ≤ (φ 0 + c) / c`. -/
theorem pfender_bound_noncomm_kissing_on_positiveCone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} (hτ : IsNoncommSphericalCode d n (Real.pi / 3) τ)
    {φ : positiveCone A → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
        mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩)
    (hφ_le : ∀ a : positiveCone A, (1 : A) ≤ (a : A) → φ a + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, zero_mem_positiveCone A⟩ + c) / c := by
  refine pfender_bound_noncomm_on_positiveCone hn hc hτ hφ_pos fun a ha ↦ hφ_le a ?_
  rw [Real.cos_pi_div_three, show (2 * (1 - (1 / 2 : ℝ)) : ℝ) = 1 by norm_num, map_one] at ha
  exact ha

/-- **Noncommutative Pfender kissing-number bound** (inverse `1 / c` form, valid for all `n : ℕ`):
under the hypotheses of `pfender_bound_noncomm_kissing_on_positiveCone` together with
`φ 0 + c ≤ 1`, we have `n ≤ 1 / c`. -/
theorem pfender_bound_noncomm_kissing_inv_on_positiveCone {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d n : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} (hτ : IsNoncommSphericalCode d n (Real.pi / 3) τ)
    {φ : positiveCone A → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
        mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩)
    (hφ_le : ∀ a : positiveCone A, (1 : A) ≤ (a : A) → φ a + c ≤ 0)
    (hφ0 : φ ⟨0, zero_mem_positiveCone A⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  refine pfender_bound_noncomm_inv_on_positiveCone hc hτ hφ_pos (fun a ha ↦ hφ_le a ?_) hφ0
  rw [Real.cos_pi_div_three, show (2 * (1 - (1 / 2 : ℝ)) : ℝ) = 1 by norm_num, map_one] at ha
  exact ha

/-- The set `{leftInner A (τ j - τ k) (τ j - τ k) | j, k : ι}` of all pairwise difference
left self-inner products of a family `τ : ι → E`. -/
@[expose]
def noncommDiffInnerSet (A : Type*) {E ι : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E]
    [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]
    (τ : ι → E) : Set A :=
  {a : A | ∃ j k : ι, a = leftInner A (τ j - τ k) (τ j - τ k)}

/-- Definitional characterization of `Papers.arxiv_2602_01638.noncommDiffInnerSet`. -/
lemma noncommDiffInnerSet_def (A : Type*) {E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (τ : ι → E) :
    noncommDiffInnerSet A τ = {a : A | ∃ j k : ι, a = leftInner A (τ j - τ k) (τ j - τ k)} :=
  rfl

@[simp, grind =]
lemma mem_noncommDiffInnerSet_iff {A E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] {τ : ι → E} {a : A} :
    a ∈ noncommDiffInnerSet A τ ↔ ∃ j k : ι, a = leftInner A (τ j - τ k) (τ j - τ k) :=
  Iff.rfl

/-- Every pairwise difference self-inner product belongs to `noncommDiffInnerSet`. -/
lemma leftInner_sub_mem_noncommDiffInnerSet {A E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (τ : ι → E) (j k : ι) :
    leftInner A (τ j - τ k) (τ j - τ k) ∈ noncommDiffInnerSet A τ :=
  ⟨j, k, rfl⟩

/-- When `ι` is nonempty (in particular `1 ≤ n` on `Fin n`), `0 ∈ noncommDiffInnerSet A τ`. -/
lemma zero_mem_noncommDiffInnerSet {A E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] [Nonempty ι] (τ : ι → E) :
    (0 : A) ∈ noncommDiffInnerSet A τ := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨j, j, by simp⟩

/-- When `1 ≤ n`, `0 ∈ noncommDiffInnerSet A τ` for any `τ : Fin n → E`. -/
lemma zero_mem_noncommDiffInnerSet_fin {A E : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] {n : ℕ} (hn : 1 ≤ n) (τ : Fin n → E) :
    (0 : A) ∈ noncommDiffInnerSet A τ :=
  ⟨⟨0, hn⟩, ⟨0, hn⟩, by simp⟩

/-- Every element of `noncommDiffInnerSet A τ` belongs to the positive cone `A⁺`. -/
theorem noncommDiffInnerSet_subset_positiveCone {A E ι : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E]
    [CStarModule A E] (τ : ι → E) :
    noncommDiffInnerSet A τ ⊆ positiveCone A := by
  rintro a ⟨j, k, rfl⟩
  exact mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg

/-- The set `{leftInner A (τ j - τ k) (τ j - τ k) | j ≠ k}` of off-diagonal pairwise
difference left self-inner products of `τ : ι → E`. -/
@[expose]
def noncommDiffInnerOffDiagSet (A : Type*) {E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (τ : ι → E) : Set A :=
  {a : A | ∃ j k : ι, j ≠ k ∧ a = leftInner A (τ j - τ k) (τ j - τ k)}

/-- Definitional characterization of `Papers.arxiv_2602_01638.noncommDiffInnerOffDiagSet`. -/
lemma noncommDiffInnerOffDiagSet_def (A : Type*) {E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (τ : ι → E) :
    noncommDiffInnerOffDiagSet A τ =
      {a : A | ∃ j k : ι, j ≠ k ∧ a = leftInner A (τ j - τ k) (τ j - τ k)} :=
  rfl

@[simp, grind =]
lemma mem_noncommDiffInnerOffDiagSet_iff {A E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] {τ : ι → E} {a : A} :
    a ∈ noncommDiffInnerOffDiagSet A τ ↔
      ∃ j k : ι, j ≠ k ∧ a = leftInner A (τ j - τ k) (τ j - τ k) :=
  Iff.rfl

/-- Every off-diagonal difference self-inner product belongs to `noncommDiffInnerOffDiagSet`. -/
lemma leftInner_sub_mem_noncommDiffInnerOffDiagSet {A E ι : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (τ : ι → E) {j k : ι} (hjk : j ≠ k) :
    leftInner A (τ j - τ k) (τ j - τ k) ∈ noncommDiffInnerOffDiagSet A τ :=
  ⟨j, k, hjk, rfl⟩

/-- **Generalized subset-domain Pfender bound**: for any family `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)`
with `1 ≤ n`, `0 < c`, and `φ : noncommDiffInnerSet A τ → ℝ` satisfying `∑ j, ∑ k, φ (...) ≥ 0`
and `φ a + c ≤ 0` on `noncommDiffInnerOffDiagSet A τ`, we have `n ≤ (φ 0 + c) / c`. -/
theorem pfender_bound_noncomm_on_diffSet {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) {φ : noncommDiffInnerSet A τ → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨leftInner A (τ j - τ k) (τ j - τ k), leftInner_sub_mem_noncommDiffInnerSet τ j k⟩)
    (hφ_le : ∀ a : noncommDiffInnerSet A τ, (a : A) ∈ noncommDiffInnerOffDiagSet A τ →
      φ a + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, zero_mem_noncommDiffInnerSet_fin hn τ⟩ + c) / c := by
  let D : Fin n → Fin n → noncommDiffInnerSet A τ := fun j k ↦
    ⟨leftInner A (τ j - τ k) (τ j - τ k), leftInner_sub_mem_noncommDiffInnerSet τ j k⟩
  refine pfender_noncomm_core hn hc D (fun j ↦ Subtype.ext (by simp [D])) hφ_pos ?_
  intro j k hjk
  exact hφ_le (D j k) (leftInner_sub_mem_noncommDiffInnerOffDiagSet τ hjk)

/-- **Generalized subset-domain Pfender bound** (inverse `1 / c` form): under the hypotheses of
`pfender_bound_noncomm_on_diffSet` together with `φ 0 + c ≤ 1`, we have `n ≤ 1 / c`. -/
theorem pfender_bound_noncomm_inv_on_diffSet {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) {φ : noncommDiffInnerSet A τ → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨leftInner A (τ j - τ k) (τ j - τ k), leftInner_sub_mem_noncommDiffInnerSet τ j k⟩)
    (hφ_le : ∀ a : noncommDiffInnerSet A τ, (a : A) ∈ noncommDiffInnerOffDiagSet A τ →
      φ a + c ≤ 0)
    (hφ0 : φ ⟨0, zero_mem_noncommDiffInnerSet_fin hn τ⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  (pfender_bound_noncomm_on_diffSet hn hc τ hφ_pos hφ_le).trans
    (div_le_div_of_nonneg_right hφ0 hc.le)

end PfenderBounds

end Papers.arxiv_2602_01638

end
