module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite-Support OPUC, Szegő Recurrences, and Termination

This module extends `PaperLib.Analysis.OrthogonalPolynomials.UnitCircle` to finite Borel
measures `μ` on `Circle` of arbitrary support cardinality (finite or infinite), establishing
Gram positive definiteness, orthogonality, uniqueness, forward and inverse Szegő recurrences,
Verblunsky norm bounds, interior root localization below `#supp(μ)`, and termination at `#supp(μ)`.

## Main declarations

* `Papers.«arxiv-2606.02299».circlePolyInner_self_pos_of_natDegree_lt`,
  `Papers.«arxiv-2606.02299».circlePolyInner_self_eq_zero_iff_of_degree_lt_of_le_encard`,
  `Papers.«arxiv-2606.02299».circleGramMatrix_posDef_of_le_encard`,
  `Papers.«arxiv-2606.02299».circleGramMatrix_isUnit_of_le_encard`.
* `Papers.«arxiv-2606.02299».opucPhi_orthog_X_pow_of_le_encard`,
  `Papers.«arxiv-2606.02299».opucPhi_orthog_of_degree_lt_of_le_encard`,
  `Papers.«arxiv-2606.02299».opucPhi_unique_of_le_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_orthog_X_pow_of_le_encard`,
  `Papers.«arxiv-2606.02299».opucNormSq_pos_of_lt_encard`.
* `Papers.«arxiv-2606.02299».opucPhi_succ_eq_of_succ_le_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_succ_eq_of_succ_le_encard`,
  `Papers.«arxiv-2606.02299».opucPhi_succ_eq_inverse_of_succ_le_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_succ_eq_inverse_of_succ_le_encard`,
  `Papers.«arxiv-2606.02299».opucNormSq_succ_of_succ_le_encard`,
  `Papers.«arxiv-2606.02299».norm_verblunskyAlpha_lt_one_of_succ_lt_encard`,
  `Papers.«arxiv-2606.02299».opucRho_succ_pos_of_succ_lt_encard`,
  `Papers.«arxiv-2606.02299».opucPhi_eval_root_norm_lt_one_of_lt_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_eval_ne_zero_of_norm_le_one_of_lt_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_eval_root_one_lt_norm_of_lt_encard`.
* `Papers.«arxiv-2606.02299».opucPhi_eq_prod_support_of_encard`,
  `Papers.«arxiv-2606.02299».opucPhi_eval_eq_zero_of_mem_support_of_encard`,
  `Papers.«arxiv-2606.02299».opucNormSq_eq_zero_of_encard`,
  `Papers.«arxiv-2606.02299».norm_verblunskyAlpha_eq_one_of_encard`,
  `Papers.«arxiv-2606.02299».norm_eq_one_of_opucPhi_eval_eq_zero_of_encard`.

## Source correspondence

* Section 3.2.2 (`arXiv:2606.02299v1`): finite-support OPUC recurrences, Verblunsky norm bounds,
  interior zero localization for `n < #supp(μ)`, and termination at `n = #supp(μ)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02299

open Finset MeasureTheory Polynomial
open scoped ComplexOrder ComplexConjugate Matrix

private lemma continuous_circle_coe' : Continuous ((↑) : Circle → ℂ) :=
  (Isometry.of_dist_eq (fun (_ _ : Circle) ↦ rfl) : Isometry ((↑) : Circle → ℂ)).continuous

private lemma eq_sum_range_of_degree_lt' {p : ℂ[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) :
    p = ∑ k ∈ Finset.range n, C (p.coeff k) * X ^ k := by
  ext m
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))

private lemma degree_le_of_lt_succ' {p : ℂ[X]} {n : ℕ}
    (hp : p.degree < ((n + 1 : ℕ) : WithBot ℕ)) : p.degree ≤ (n : WithBot ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  have hm' : n < m := by exact_mod_cast hm
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr hm'))

private lemma degree_sum_fin_C_mul_X_pow_lt' (n : ℕ) (c : Fin n → ℂ) :
    (∑ i : Fin n, C (c i) * X ^ i.1).degree < ((X : ℂ[X]) ^ n).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_)
  calc
    (C (c i) * X ^ i.1).degree ≤ (C (c i)).degree + (X ^ i.1 : ℂ[X]).degree := degree_mul_le _ _
    _ ≤ 0 + (i.1 : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (i.1 : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt

/-! ### Finite-support Gram definiteness and OPUC orthogonality -/

/-- If `μ` is a finite Borel measure on `Circle` and `p ≠ 0` has
`(p.natDegree : ℕ∞) < μ.support.encard`, then `0 < (circlePolyInner μ p p).re`. -/
theorem circlePolyInner_self_pos_of_natDegree_lt {μ : Measure Circle} [IsFiniteMeasure μ]
    {p : ℂ[X]} (hdeg : (p.natDegree : ℕ∞) < μ.support.encard) (hp : p ≠ 0) :
    0 < (circlePolyInner μ p p).re := by
  let R : Set Circle := {z : Circle | p.eval (z : ℂ) = 0}
  have hsub : ((↑) : Circle → ℂ) '' R ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hz
  have hR_le : R.encard ≤ (p.natDegree : ℕ∞) := by
    calc
      R.encard = (((↑) : Circle → ℂ) '' R).encard := (Circle.coe_injective.encard_image R).symm
      _ ≤ (p.roots.toFinset : Set ℂ).encard := Set.encard_le_encard hsub
      _ = (p.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (Multiset.card p.roots : ℕ∞) := Nat.cast_le.mpr (Multiset.toFinset_card_le _)
      _ ≤ (p.natDegree : ℕ∞) := Nat.cast_le.mpr (Polynomial.card_roots' p)
  have hdiff_ne : (μ.support \ R).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro hsupp_sub
    exact hdeg.not_ge ((Set.encard_le_encard hsupp_sub).trans hR_le)
  obtain ⟨z₀, hz₀_supp, hz₀_ne⟩ := hdiff_ne
  let g : Circle → ℝ := fun z ↦ Complex.normSq (p.eval (z : ℂ))
  have hg_cont : Continuous g :=
    Complex.continuous_normSq.comp (p.continuous.comp continuous_circle_coe')
  have hg_int : Integrable g μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    exact Integrable.of_bound hg_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ hC z trivial)
  have hz₀_mem : z₀ ∈ Function.support g := by
    simpa [g, R, Function.mem_support] using hz₀_ne
  have hpos_meas : 0 < μ (Function.support g) :=
    (Measure.mem_support_iff_forall z₀).mp hz₀_supp (Function.support g)
      (hg_cont.isOpen_support.mem_nhds hz₀_mem)
  have hpos_int : 0 < ∫ z : Circle, g z ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ Complex.normSq_nonneg _) hg_int).mpr hpos_meas
  have hre : (∫ z : Circle, p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ)) ∂μ).re =
      ∫ z : Circle, (p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ))).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (integrable_mul_star_eval_circle μ p p)).symm
  rw [circlePolyInner_def, hre]
  have hfun : (fun z : Circle ↦ (p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ))).re) = g := by
    ext z; simp [g, Complex.mul_conj]
  rwa [hfun]

private lemma circlePolyInner_self_pos_complex_of_natDegree_lt {μ : Measure Circle}
    [IsFiniteMeasure μ] {p : ℂ[X]} (hdeg : (p.natDegree : ℕ∞) < μ.support.encard)
    (hp : p ≠ 0) :
    0 < circlePolyInner μ p p :=
  Complex.pos_iff.mpr
    ⟨circlePolyInner_self_pos_of_natDegree_lt hdeg hp, (circlePolyInner_self_im μ p).symm⟩

/-- For `(n : ℕ∞) ≤ μ.support.encard` and `p.degree < n`, `circlePolyInner μ p p = 0 ↔ p = 0`. -/
theorem circlePolyInner_self_eq_zero_iff_of_degree_lt_of_le_encard {μ : Measure Circle}
    [IsFiniteMeasure μ] {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {p : ℂ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    circlePolyInner μ p p = 0 ↔ p = 0 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hnd : p.natDegree < n := by
    rw [degree_eq_natDegree hne] at hp
    exact WithBot.coe_lt_coe.mp hp
  have hlt : (p.natDegree : ℕ∞) < μ.support.encard := lt_of_lt_of_le (Nat.cast_lt.mpr hnd) hn
  have hpos := circlePolyInner_self_pos_of_natDegree_lt hlt hne
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `(n : ℕ∞) ≤ μ.support.encard`, the `n × n` moment Gram matrix `circleGramMatrix μ n` is
strictly positive definite. -/
theorem circleGramMatrix_posDef_of_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (circleGramMatrix μ n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (circleGramMatrix_isHermitian μ n) fun x hx ↦ ?_
  rw [star_dotProduct_circleGramMatrix_mulVec]
  let p : ℂ[X] := ∑ j : Fin n, C (x j) * X ^ j.1
  have hp_ne : p ≠ 0 := fun hzero ↦ hx <| funext fun j ↦ by
    have hj := congrArg (fun q : ℂ[X] ↦ q.coeff j.1) hzero
    simpa [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using hj
  have hp_deg : p.degree < (n : WithBot ℕ) := by
    simpa [p, degree_X_pow] using degree_sum_fin_C_mul_X_pow_lt' n x
  have hnd : p.natDegree < n := by
    rw [degree_eq_natDegree hp_ne] at hp_deg
    exact WithBot.coe_lt_coe.mp hp_deg
  exact circlePolyInner_self_pos_complex_of_natDegree_lt
    (lt_of_lt_of_le (Nat.cast_lt.mpr hnd) hn) hp_ne

/-- Under `(n : ℕ∞) ≤ μ.support.encard`, `circleGramMatrix μ n` is a unit matrix. -/
theorem circleGramMatrix_isUnit_of_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    IsUnit (circleGramMatrix μ n) :=
  (circleGramMatrix_posDef_of_le_encard hn).isUnit

/-- Orthogonality of `opucPhi μ n` to `X ^ k` (`k < n`) whenever `(n : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhi_orthog_X_pow_of_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {k : ℕ} (hk : k < n) :
    circlePolyInner μ (opucPhi μ n) (X ^ k) = 0 := by
  let b : Fin n → ℂ := fun j ↦ circlePolyInner μ (X ^ n) (X ^ j.1)
  let c : Fin n → ℂ := (circleGramMatrix μ n)⁻¹ *ᵥ b
  let k₀ : Fin n := ⟨k, hk⟩
  have hlin : circlePolyInner μ (opucPhi μ n) (X ^ k) =
      b k₀ - (circleGramMatrix μ n *ᵥ c) k₀ := by
    rw [opucPhi_def, circlePolyInner_sub_left, circlePolyInner_sum_left]
    congr 1
    simp only [Matrix.mulVec, dotProduct, circleGramMatrix_apply, circlePolyInner_C_mul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * circlePolyInner μ (X ^ i.1) (X ^ k) =
      circlePolyInner μ (X ^ i.1) (X ^ k₀.1) * c i
    ring
  have hunit : IsUnit (circleGramMatrix μ n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (circleGramMatrix_isUnit_of_le_encard hn)
  have hsolve : circleGramMatrix μ n *ᵥ c = b := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hlin, hsolve, sub_self]

/-- Orthogonality of `opucPhi μ n` to polynomials of degree `< n` when
`(n : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhi_orthog_of_degree_lt_of_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℂ[X]} (hq : q.degree < (n : WithBot ℕ)) :
    circlePolyInner μ (opucPhi μ n) q = 0 := by
  rw [eq_sum_range_of_degree_lt' hq, circlePolyInner_sum_right]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [circlePolyInner_C_mul_right, opucPhi_orthog_X_pow_of_le_encard hn (Finset.mem_range.mp hk),
    mul_zero]

/-- Uniqueness of `opucPhi μ n` when `(n : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhi_unique_of_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℂ[X]} (hqm : q.Monic)
    (hqd : q.degree = (n : WithBot ℕ)) (hqo : ∀ k < n, circlePolyInner μ q (X ^ k) = 0) :
    q = opucPhi μ n := by
  let r : ℂ[X] := q - opucPhi μ n
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    rw [← hqd]
    exact degree_sub_lt_left (hqd.trans (degree_opucPhi μ n).symm) hqm.ne_zero
      (hqm.leadingCoeff.trans (opucPhi_monic μ n).leadingCoeff.symm)
  have hqr : circlePolyInner μ q r = 0 := by
    rw [eq_sum_range_of_degree_lt' hr_deg, circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [circlePolyInner_C_mul_right, hqo k (Finset.mem_range.mp hk), mul_zero]
  have hpr : circlePolyInner μ (opucPhi μ n) r = 0 :=
    opucPhi_orthog_of_degree_lt_of_le_encard hn hr_deg
  have hrr : circlePolyInner μ r r = 0 := by
    simp only [r, circlePolyInner_sub_left, hqr, hpr, sub_self]
  exact sub_eq_zero.mp
    ((circlePolyInner_self_eq_zero_iff_of_degree_lt_of_le_encard hn hr_deg).mp hrr)

/-- Dual orthogonality of `opucPhiStar μ n` when `(n : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhiStar_orthog_X_pow_of_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    circlePolyInner μ (opucPhiStar μ n) (X ^ k) = 0 := by
  rw [opucPhiStar_def, circlePolyInner_circleStar_X_pow μ (degree_opucPhi μ n).le hkn,
    opucPhi_orthog_X_pow_of_le_encard hn (by omega), map_zero]

private lemma eq_zero_of_degree_le_of_coeff_zero_of_orth_of_le_encard {μ : Measure Circle}
    [IsFiniteMeasure μ] {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {r : ℂ[X]}
    (hr_deg : r.degree ≤ (n : WithBot ℕ)) (hr0 : r.coeff 0 = 0)
    (hr_orth : ∀ k, 1 ≤ k → k ≤ n → circlePolyInner μ r (X ^ k) = 0) :
    r = 0 := by
  have hr_sum : r = ∑ k ∈ Finset.Ico 1 (n + 1), C (r.coeff k) * X ^ k := by
    ext k
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_Ico]
    split_ifs with hk
    · rfl
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact hr0
      · have hkn : n < k := by omega
        exact coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hr_deg (WithBot.coe_lt_coe.mpr hkn))
  have hrr : circlePolyInner μ r r = 0 := by
    conv_lhs => rhs; rw [hr_sum]
    rw [circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_mem := Finset.mem_Ico.mp hk
    rw [circlePolyInner_C_mul_right, hr_orth k hk_mem.1 (Nat.lt_succ_iff.mp hk_mem.2), mul_zero]
  obtain ⟨s, rfl⟩ := Polynomial.X_dvd_iff.mpr hr0
  by_cases hs : s = 0
  · simp [hs]
  · have hs_deg : s.degree < (n : WithBot ℕ) := by
      have hdeg_Xs : (X * s).degree = 1 + s.degree := by rw [degree_mul, degree_X]
      rw [hdeg_Xs, degree_eq_natDegree hs] at hr_deg
      rw [degree_eq_natDegree hs]
      norm_cast at hr_deg ⊢
      omega
    rw [circlePolyInner_X_mul] at hrr
    have hs0 := (circlePolyInner_self_eq_zero_iff_of_degree_lt_of_le_encard hn hs_deg).mp hrr
    simp [hs0]

/-- Strictly positive `opucNormSq μ n` whenever `(n : ℕ∞) < μ.support.encard`. -/
theorem opucNormSq_pos_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    0 < opucNormSq μ n := by
  have hnd : (opucPhi μ n).natDegree = n :=
    natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)
  exact circlePolyInner_self_pos_of_natDegree_lt (by simpa [hnd] using hn)
    (opucPhi_ne_zero μ n)

/-! ### Szegő recurrences and root localization under finite or infinite support -/

/-- Forward Szegő recurrence whenever `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhi_succ_eq_of_succ_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucPhi μ (n + 1) =
      X * opucPhi μ n + C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ n := by
  have hn_le : (n : ℕ∞) ≤ μ.support.encard := le_trans (Nat.cast_le.mpr (Nat.le_succ n)) hn
  let α : ℂ := verblunskyAlpha μ (n + 1)
  let r : ℂ[X] := opucPhi μ (n + 1) - (X * opucPhi μ n + C α * opucPhiStar μ n)
  have hXΦ_monic : (X * opucPhi μ n).Monic := monic_X.mul (opucPhi_monic μ n)
  have hXΦ_deg : (X * opucPhi μ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X, degree_opucPhi, add_comm]; simp [Nat.cast_add]
  have hdiff_deg : (opucPhi μ (n + 1) - X * opucPhi μ n).degree ≤ (n : WithBot ℕ) := by
    refine degree_le_of_lt_succ' ?_
    rw [← degree_opucPhi μ (n + 1)]
    exact degree_sub_lt_left ((degree_opucPhi μ (n + 1)).trans hXΦ_deg.symm)
      (opucPhi_ne_zero μ (n + 1))
      ((opucPhi_monic μ (n + 1)).leadingCoeff.trans hXΦ_monic.leadingCoeff.symm)
  have hr_deg : r.degree ≤ (n : WithBot ℕ) := by
    rw [show r = (opucPhi μ (n + 1) - X * opucPhi μ n) - C α * opucPhiStar μ n by dsimp [r]; ring]
    have hCstar : (C α * opucPhiStar μ n).degree ≤ (n : WithBot ℕ) :=
      (degree_mul_le _ _).trans (by
        simpa using add_le_add degree_C_le (degree_opucPhiStar_le μ n))
    exact (degree_sub_le _ _).trans (max_le hdiff_deg hCstar)
  have hr_coeff0 : r.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [r, α]
  have hr_orth : ∀ k, 1 ≤ k → k ≤ n → circlePolyInner μ r (X ^ k) = 0 := fun k hk1 hkn ↦ by
    have h1 := opucPhi_orthog_X_pow_of_le_encard hn (Nat.lt_succ_of_le hkn)
    have h2 : circlePolyInner μ (X * opucPhi μ n) (X ^ k) = 0 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ', circlePolyInner_X_mul]
      exact opucPhi_orthog_X_pow_of_le_encard hn_le (by omega)
    have h3 : circlePolyInner μ (C α * opucPhiStar μ n) (X ^ k) = 0 := by
      rw [circlePolyInner_C_mul_left, opucPhiStar_orthog_X_pow_of_le_encard hn_le hk1 hkn,
        mul_zero]
    simp only [r, circlePolyInner_sub_left, circlePolyInner_add_left, h1, h2, h3,
      add_zero, sub_zero]
  exact sub_eq_zero.mp
    (eq_zero_of_degree_le_of_coeff_zero_of_orth_of_le_encard hn_le hr_deg hr_coeff0 hr_orth)

/-- Dual forward Szegő recurrence whenever `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhiStar_succ_eq_of_succ_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucPhiStar μ (n + 1) =
      opucPhiStar μ n + C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n := by
  rw [opucPhiStar_def, opucPhi_succ_eq_of_succ_le_encard hn, circleStar_add,
    circleStar_succ_X_mul, circleStar_C_mul, ← opucPhiStar_def, opucPhiStar_def μ n,
    circleStar_succ_of_degree_le (degree_circleStar_le n _),
    circleStar_circleStar (degree_opucPhi μ n).le, ← opucPhiStar_def, mul_assoc]

/-- Inverse Szegő relation for `opucPhi` whenever `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhi_succ_eq_inverse_of_succ_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucPhi μ (n + 1) =
      C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ (n + 1) +
        C (opucRho μ (n + 1) : ℂ) * X * opucPhi μ n := by
  rw [opucPhi_succ_eq_of_succ_le_encard hn, opucPhiStar_succ_eq_of_succ_le_encard hn, opucRho_def]
  have hnorm : verblunskyAlpha μ (n + 1) * starRingEnd ℂ (verblunskyAlpha μ (n + 1)) =
      ((‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    X * opucPhi μ n + C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ n
        = C (verblunskyAlpha μ (n + 1)) * (opucPhiStar μ n +
            C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n) +
          (1 - C (verblunskyAlpha μ (n + 1) * starRingEnd ℂ (verblunskyAlpha μ (n + 1)))) *
            X * opucPhi μ n := by rw [map_mul]; ring
    _ = C (verblunskyAlpha μ (n + 1)) * (opucPhiStar μ n +
            C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n) +
          C ((1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) * X * opucPhi μ n := by
        rw [hnorm]; simp [map_sub]

/-- Inverse Szegő relation for `opucPhiStar` whenever
`((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucPhiStar_succ_eq_inverse_of_succ_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucPhiStar μ (n + 1) =
      C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * opucPhi μ (n + 1) +
        C (opucRho μ (n + 1) : ℂ) * opucPhiStar μ n := by
  rw [opucPhi_succ_eq_of_succ_le_encard hn, opucPhiStar_succ_eq_of_succ_le_encard hn, opucRho_def]
  have hnorm : starRingEnd ℂ (verblunskyAlpha μ (n + 1)) * verblunskyAlpha μ (n + 1) =
      ((‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  calc
    opucPhiStar μ n + C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n
        = C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * (X * opucPhi μ n) +
            C (starRingEnd ℂ (verblunskyAlpha μ (n + 1)) * verblunskyAlpha μ (n + 1) +
              (1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ)) * opucPhiStar μ n := by
          rw [hnorm]; norm_num; ring
    _ = C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) *
            (X * opucPhi μ n + C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ n) +
          C ((1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) * opucPhiStar μ n := by
          rw [map_add, map_mul]; ring

/-- Verblunsky norm recursion whenever `((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem opucNormSq_succ_of_succ_le_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    opucNormSq μ (n + 1) = (1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2) * opucNormSq μ n := by
  let α : ℂ := verblunskyAlpha μ (n + 1)
  have hX_eq : X * opucPhi μ n = opucPhi μ (n + 1) - C α * opucPhiStar μ n :=
    eq_sub_of_add_eq (opucPhi_succ_eq_of_succ_le_encard hn).symm
  have horth1 : circlePolyInner μ (opucPhi μ (n + 1)) (opucPhiStar μ n) = 0 :=
    opucPhi_orthog_of_degree_lt_of_le_encard hn
      (lt_of_le_of_lt (degree_opucPhiStar_le μ n) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
  have horth2 : circlePolyInner μ (opucPhiStar μ n) (opucPhi μ (n + 1)) = 0 := by
    rw [← circlePolyInner_conj_symm, horth1, map_zero]
  have hpyth : circlePolyInner μ (opucPhi μ n) (opucPhi μ n) =
      circlePolyInner μ (opucPhi μ (n + 1)) (opucPhi μ (n + 1)) +
        (α * starRingEnd ℂ α) * circlePolyInner μ (opucPhi μ n) (opucPhi μ n) := calc
    circlePolyInner μ (opucPhi μ n) (opucPhi μ n)
        = circlePolyInner μ (X * opucPhi μ n) (X * opucPhi μ n) :=
          (circlePolyInner_X_mul μ _ _).symm
    _ = circlePolyInner μ (opucPhi μ (n + 1) - C α * opucPhiStar μ n)
          (opucPhi μ (n + 1) - C α * opucPhiStar μ n) := by rw [hX_eq]
    _ = circlePolyInner μ (opucPhi μ (n + 1)) (opucPhi μ (n + 1)) +
          (α * starRingEnd ℂ α) * circlePolyInner μ (opucPhiStar μ n) (opucPhiStar μ n) := by
        simp [horth1, horth2]; ring
    _ = circlePolyInner μ (opucPhi μ (n + 1)) (opucPhi μ (n + 1)) +
          (α * starRingEnd ℂ α) * circlePolyInner μ (opucPhi μ n) (opucPhi μ n) := by
        rw [circlePolyInner_opucPhiStar_self]
  have hre := congrArg Complex.re hpyth
  rw [← coe_opucNormSq μ n, ← coe_opucNormSq μ (n + 1), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
    Complex.ofReal_re] at hre
  linarith

/-- Strict contraction `‖verblunskyAlpha μ (n + 1)‖ < 1` whenever
`((n + 1 : ℕ) : ℕ∞) < μ.support.encard`. -/
theorem norm_verblunskyAlpha_lt_one_of_succ_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    ‖verblunskyAlpha μ (n + 1)‖ < 1 := by
  have hn_lt : (n : ℕ∞) < μ.support.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ n)) hn
  have hpos1 : 0 < opucNormSq μ (n + 1) := opucNormSq_pos_of_lt_encard hn
  rw [opucNormSq_succ_of_succ_le_encard hn.le] at hpos1
  have hfactor : 0 < 1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 :=
    (mul_pos_iff_of_pos_right (opucNormSq_pos_of_lt_encard hn_lt)).mp hpos1
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one
    (by linarith : ‖verblunskyAlpha μ (n + 1)‖ ^ 2 < 1 ^ 2)

/-- Positivity `0 < opucRho μ (n + 1)` whenever `((n + 1 : ℕ) : ℕ∞) < μ.support.encard`. -/
theorem opucRho_succ_pos_of_succ_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    0 < opucRho μ (n + 1) := by
  have hlt := norm_verblunskyAlpha_lt_one_of_succ_lt_encard hn
  have hsq : ‖verblunskyAlpha μ (n + 1)‖ ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  rw [opucRho_def]
  linarith

/-- Whenever `(n : ℕ∞) < μ.support.encard`, every complex root `w` of `opucPhi μ n` satisfies
`‖w‖ < 1`. -/
theorem opucPhi_eval_root_norm_lt_one_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {w : ℂ} (hroot : (opucPhi μ n).eval w = 0) :
    ‖w‖ < 1 := by
  cases n with
  | zero =>
    rw [opucPhi_zero, eval_one] at hroot
    exact absurd hroot one_ne_zero
  | succ m =>
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    have hq_ne : q ≠ 0 := fun hq0 ↦ opucPhi_ne_zero μ (m + 1) (by simpa [hq0] using hq)
    have hq_nd : q.natDegree = m := by
      have hdeg := degree_opucPhi μ (m + 1)
      rw [hq, degree_mul, degree_X_sub_C, degree_eq_natDegree hq_ne] at hdeg
      norm_cast at hdeg
      omega
    have hq_deg : q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hq_ne, hq_nd]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    have hXq : X * q = opucPhi μ (m + 1) + C w * q := by
      have h1 : (X - C w) * q = X * q - C w * q := sub_mul X (C w) q
      rw [← hq] at h1
      exact eq_add_of_sub_eq h1.symm
    have horth1 : circlePolyInner μ (opucPhi μ (m + 1)) q = 0 :=
      opucPhi_orthog_of_degree_lt_of_le_encard hn.le hq_deg
    have horth2 : circlePolyInner μ q (opucPhi μ (m + 1)) = 0 := by
      rw [← circlePolyInner_conj_symm, horth1, map_zero]
    have hpyth : circlePolyInner μ q q =
        circlePolyInner μ (opucPhi μ (m + 1)) (opucPhi μ (m + 1)) +
          (w * starRingEnd ℂ w) * circlePolyInner μ q q := calc
      circlePolyInner μ q q
          = circlePolyInner μ (X * q) (X * q) := (circlePolyInner_X_mul μ q q).symm
      _ = circlePolyInner μ (opucPhi μ (m + 1) + C w * q)
            (opucPhi μ (m + 1) + C w * q) := by rw [hXq]
      _ = circlePolyInner μ (opucPhi μ (m + 1)) (opucPhi μ (m + 1)) +
            (w * starRingEnd ℂ w) * circlePolyInner μ q q := by
          simp [horth1, horth2]; ring
    have hre := congrArg Complex.re hpyth
    have hq_lt : (q.natDegree : ℕ∞) < μ.support.encard := by
      rw [hq_nd]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hn.le
    have hqq_pos : 0 < (circlePolyInner μ q q).re :=
      circlePolyInner_self_pos_of_natDegree_lt hq_lt hq_ne
    have hphi_pos : 0 < opucNormSq μ (m + 1) := opucNormSq_pos_of_lt_encard hn
    have hprod_re : ((w * starRingEnd ℂ w) * circlePolyInner μ q q).re =
        ‖w‖ ^ 2 * (circlePolyInner μ q q).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    rw [Complex.add_re, hprod_re, ← opucNormSq_def] at hre
    have hlt : ‖w‖ ^ 2 * (circlePolyInner μ q q).re < (circlePolyInner μ q q).re := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one
      (by simpa using (mul_lt_iff_lt_one_left hqq_pos).mp hlt)

/-- Whenever `(n : ℕ∞) < μ.support.encard`, `opucPhiStar μ n` does not vanish on `‖w‖ ≤ 1`. -/
theorem opucPhiStar_eval_ne_zero_of_norm_le_one_of_lt_encard {μ : Measure Circle}
    [IsFiniteMeasure μ] {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (opucPhiStar μ n).eval w ≠ 0 := by
  by_cases hw0 : w = 0
  · rw [hw0, eval_zero_opucPhiStar]; exact one_ne_zero
  · rw [opucPhiStar_def, eval_circleStar_eq_pow_mul_conj_eval n (degree_opucPhi μ n).le hw0]
    have hnorm_inv : 1 ≤ ‖(starRingEnd ℂ w)⁻¹‖ := by
      rw [norm_inv, Complex.norm_conj]
      exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
    have hphi : (opucPhi μ n).eval (starRingEnd ℂ w)⁻¹ ≠ 0 := fun hr ↦
      (opucPhi_eval_root_norm_lt_one_of_lt_encard hn hr).not_ge hnorm_inv
    exact mul_ne_zero (pow_ne_zero n hw0)
      ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hphi)

/-- Whenever `(n : ℕ∞) < μ.support.encard`, every root `w` of `opucPhiStar μ n` satisfies
`1 < ‖w‖`. -/
theorem opucPhiStar_eval_root_one_lt_norm_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {w : ℂ} (hroot : (opucPhiStar μ n).eval w = 0) :
    1 < ‖w‖ :=
  lt_of_not_ge fun hw ↦ opucPhiStar_eval_ne_zero_of_norm_le_one_of_lt_encard hn hw hroot

/-! ### Termination at finite support `#supp(μ) = m` -/

/-- When `μ` has finite support `S` of cardinality `m`, `opucPhi μ m` equals the monic product
`∏ w ∈ S, (X - C (w : ℂ))`. -/
theorem opucPhi_eq_prod_support_of_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {m : ℕ} {S : Finset Circle} (hS : (S : Set Circle) = μ.support) (hcard : S.card = m) :
    opucPhi μ m = ∏ w ∈ S, (X - C (w : ℂ)) := by
  have hm_encard : (m : ℕ∞) ≤ μ.support.encard := by
    rw [← hS, Set.encard_coe_eq_coe_finsetCard, hcard]
  let q : ℂ[X] := ∏ w ∈ S, (X - C (w : ℂ))
  have hqm : q.Monic := Polynomial.monic_prod_of_monic S _ fun w _ ↦ monic_X_sub_C (w : ℂ)
  have hq_deg : q.degree = (m : WithBot ℕ) := by
    have hdeg := Polynomial.degree_prod_of_monic
      (f := fun w : Circle ↦ X - C (w : ℂ)) (s := S) (fun w _ ↦ monic_X_sub_C (w : ℂ))
    dsimp only [q]
    rw [hdeg, ← hcard]
    simp [degree_X_sub_C]
  refine (opucPhi_unique_of_le_encard hm_encard hqm hq_deg fun k _ ↦ ?_).symm
  rw [circlePolyInner_def]
  refine integral_eq_zero_of_ae ?_
  have hcompl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hcompl
  intro hz_supp
  apply hz
  have hzS : z ∈ S := by rw [← Finset.mem_coe, hS]; exact hz_supp
  have hq0 : q.eval (z : ℂ) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hzS (by simp)
  simp [hq0]

/-- At termination `μ.support.encard = m`, `opucPhi μ m` vanishes at every point of `μ.support`. -/
theorem opucPhi_eval_eq_zero_of_mem_support_of_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {m : ℕ} (hm : μ.support.encard = (m : ℕ∞)) {z : Circle} (hz : z ∈ μ.support) :
    (opucPhi μ m).eval (z : ℂ) = 0 := by
  have hfin : μ.support.Finite := Set.encard_lt_top_iff.mp (hm ▸ ENat.natCast_lt_top m)
  let S : Finset Circle := hfin.toFinset
  have hS : (S : Set Circle) = μ.support := hfin.coe_toFinset
  have hcard : S.card = m :=
    Nat.cast_injective (hm ▸ hfin.encard_eq_coe_toFinset_card).symm
  rw [opucPhi_eq_prod_support_of_encard hS hcard, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz) (by simp)

/-- At termination `μ.support.encard = m`, `opucNormSq μ m = 0`. -/
theorem opucNormSq_eq_zero_of_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {m : ℕ} (hm : μ.support.encard = (m : ℕ∞)) :
    opucNormSq μ m = 0 := by
  rw [opucNormSq_def, circlePolyInner_def]
  have hint : ∫ z : Circle, (opucPhi μ m).eval (z : ℂ) *
      starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ)) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hcompl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hcompl
    intro hz_supp
    apply hz
    simp [opucPhi_eval_eq_zero_of_mem_support_of_encard hm hz_supp]
  rw [hint, Complex.zero_re]

/-- At termination `μ.support.encard = m` with `1 ≤ m`, `‖verblunskyAlpha μ m‖ = 1`. -/
theorem norm_verblunskyAlpha_eq_one_of_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {m : ℕ} (hm1 : 1 ≤ m) (hm : μ.support.encard = (m : ℕ∞)) :
    ‖verblunskyAlpha μ m‖ = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ μ.support.encard := hm ▸ le_rfl
  have hk_lt : (k : ℕ∞) < μ.support.encard := by
    rw [hm]; exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
  have hsucc := opucNormSq_succ_of_succ_le_encard hle
  rw [opucNormSq_eq_zero_of_encard hm] at hsucc
  rcases mul_eq_zero.mp hsucc.symm with hfac | hk0
  · have hsq : ‖verblunskyAlpha μ (k + 1)‖ ^ 2 = 1 := by linarith
    have hsq' : ‖verblunskyAlpha μ (k + 1)‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsq
    nlinarith [norm_nonneg (verblunskyAlpha μ (k + 1))]
  · exact absurd hk0 (opucNormSq_pos_of_lt_encard hk_lt).ne'

/-- At termination `μ.support.encard = m`, every complex root of `opucPhi μ m` has norm `1`. -/
theorem norm_eq_one_of_opucPhi_eval_eq_zero_of_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {m : ℕ} (hm : μ.support.encard = (m : ℕ∞)) {w : ℂ} (hw : (opucPhi μ m).eval w = 0) :
    ‖w‖ = 1 := by
  have hfin : μ.support.Finite := Set.encard_lt_top_iff.mp (hm ▸ ENat.natCast_lt_top m)
  let S : Finset Circle := hfin.toFinset
  have hS : (S : Set Circle) = μ.support := hfin.coe_toFinset
  have hcard : S.card = m := Nat.cast_injective (hm ▸ hfin.encard_eq_coe_toFinset_card).symm
  rw [opucPhi_eq_prod_support_of_encard hS hcard, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    at hw
  obtain ⟨z, _, hz⟩ := hw
  have hwz : w = (z : ℂ) := sub_eq_zero.mp (by simpa using hz)
  rw [hwz, Circle.norm_coe]

end Papers.arxiv_2606_02299
