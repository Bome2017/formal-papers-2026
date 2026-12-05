module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2605_14157.ArrowEigenvalueBounds

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Principal Angles, Lemma 4, Theorem 5, and Corollary 1 (`arXiv:2605.14157v2`)

Björck–Golub smallest principal angle between subspaces of $\mathbb{R}^n$, the stacked row-space
singular-value lower bound (Lemma 4), the principal-angle block-arrow eigenvalue inclusion
(Theorem 5), and the unregularized block-arrow specialization (Corollary 1) from Susanne Bradley
and Chen Greif (`arXiv:2605.14157v2`, Section 4.3.2), under standard Lean axioms.

## Main definitions

- `minPrincipalAngleCos`, `minPrincipalAngle`, `arrowTau`.

## Main results

- **Principal angles**: `minPrincipalAngleCos_nonneg`, `minPrincipalAngleCos_le_one`,
  `cos_minPrincipalAngle`, `minPrincipalAngle_mem_Icc`,
  `abs_dotProduct_le_minPrincipalAngleCos_mul`, `exists_unit_dotProduct_eq_minPrincipalAngleCos`,
  `minPrincipalAngleCos_lt_one_of_disjoint`, `minPrincipalAngleCos_eq_one_of_ne_bot`,
  `minPrincipalAngleCos_eq_zero_of_orthogonal`, `minPrincipalAngleCos_eq_maxRowSingularValue`.
- **Lemma 4, Theorem 5, Corollary 1 & witnesses**:
  `minRowSingularValue_fromRows_ge_principalAngle`, `principalAngle_lowerBound_pos`,
  `arrowTau_pos`, `arrowTau_le_minRowSingularValue_fromRows`,
  `eigenvalues_arrowMatrix_mem_Icc_union_principalAngle`,
  `eigenvalues_unregArrowMatrix_mem_Icc_union`, `exists_minRowSingularValue_fromRows_lt_min`,
  `lemma4_cor1_nondegenerate_witness`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 4.3.2:
  `\label{lem:sv-lower-bound}` (lines 1286–1296), `\label{thm:sa_eig}` (lines 1401–1408),
  `\label{cor:sa0_eig}` (lines 1440–1449).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix
open scoped BigOperators Finset

/-! ### 1. Björck–Golub Smallest Principal Angle Between Subspaces -/

section PrincipalAngle

variable {n : Type*} [Fintype n]

/-- Cosine $\cos(\theta_{\min}) = \sup \{ u \cdot v : u \in U, v \in V, \|u\|_2 = \|v\|_2 = 1 \}$
of the smallest principal angle between subspaces `U` and `V` of `n → ℝ`. -/
noncomputable def minPrincipalAngleCos (U V : Submodule ℝ (n → ℝ)) : ℝ :=
  sSup { c : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ c = u ⬝ᵥ v }

theorem minPrincipalAngleCos_def (U V : Submodule ℝ (n → ℝ)) :
    minPrincipalAngleCos U V =
      sSup { c : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ c = u ⬝ᵥ v } := by rfl

/-- Smallest principal angle $\theta_{\min} = \arccos(\cos(\theta_{\min})) \in [0, \pi / 2]$
between subspaces `U` and `V` of `n → ℝ`. -/
noncomputable def minPrincipalAngle (U V : Submodule ℝ (n → ℝ)) : ℝ :=
  Real.arccos (minPrincipalAngleCos U V)

theorem minPrincipalAngle_def (U V : Submodule ℝ (n → ℝ)) :
    minPrincipalAngle U V = Real.arccos (minPrincipalAngleCos U V) := by rfl

private lemma abs_dotProduct_le_sqrt_mul_sqrt (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  calc |u ⬝ᵥ v| = Real.sqrt ((u ⬝ᵥ v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) :=
        Real.sqrt_mul (dotProduct_self_nonneg_real u) _

private lemma principalAngleSet_le_one (U V : Submodule ℝ (n → ℝ)) :
    ∀ c ∈ { c : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ c = u ⬝ᵥ v }, c ≤ 1 := by
  rintro c ⟨u, -, v, -, hu, hv, rfl⟩
  have hcs := abs_dotProduct_le_sqrt_mul_sqrt u v
  rw [hu, hv, Real.sqrt_one, mul_one] at hcs
  exact (le_abs_self _).trans hcs

private lemma principalAngleSet_bddAbove (U V : Submodule ℝ (n → ℝ)) :
    BddAbove { c : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ c = u ⬝ᵥ v } :=
  ⟨1, principalAngleSet_le_one U V⟩

private lemma normalize_dotProduct {w : n → ℝ} (hw : w ≠ 0) :
    let r := Real.sqrt (w ⬝ᵥ w)
    0 < r ∧ (r⁻¹ • w) ⬝ᵥ (r⁻¹ • w) = 1 := by
  have hpos : 0 < w ⬝ᵥ w := dotProduct_self_pos hw
  have hr : 0 < Real.sqrt (w ⬝ᵥ w) := Real.sqrt_pos.mpr hpos
  refine ⟨hr, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hr.ne']; exact (Real.sq_sqrt hpos.le).symm

private lemma exists_unit_of_ne_bot {U : Submodule ℝ (n → ℝ)} (hU : U ≠ ⊥) :
    ∃ u ∈ U, u ⬝ᵥ u = 1 := by
  obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  exact ⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, U.smul_mem _ hwU, (normalize_dotProduct hw0).2⟩

theorem minPrincipalAngleCos_nonneg (U V : Submodule ℝ (n → ℝ)) : 0 ≤ minPrincipalAngleCos U V := by
  rw [minPrincipalAngleCos_def]
  set S : Set ℝ := { c : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ c = u ⬝ᵥ v }
  by_cases hS : S.Nonempty
  · obtain ⟨c, u, hu, v, hv, hu1, hv1, rfl⟩ := hS
    by_cases hge : 0 ≤ u ⬝ᵥ v
    · exact hge.trans (le_csSup (principalAngleSet_bddAbove U V) ⟨u, hu, v, hv, hu1, hv1, rfl⟩)
    · exact (show 0 ≤ (-u) ⬝ᵥ v by rw [neg_dotProduct]; linarith).trans
        (le_csSup (principalAngleSet_bddAbove U V)
          ⟨-u, U.neg_mem hu, v, hv, by simp [hu1], hv1, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]

theorem minPrincipalAngleCos_le_one (U V : Submodule ℝ (n → ℝ)) : minPrincipalAngleCos U V ≤ 1 :=
  Real.sSup_le (principalAngleSet_le_one U V) zero_le_one

theorem cos_minPrincipalAngle (U V : Submodule ℝ (n → ℝ)) :
    Real.cos (minPrincipalAngle U V) = minPrincipalAngleCos U V :=
  Real.cos_arccos (by linarith [minPrincipalAngleCos_nonneg U V]) (minPrincipalAngleCos_le_one U V)

theorem minPrincipalAngle_mem_Icc (U V : Submodule ℝ (n → ℝ)) :
    minPrincipalAngle U V ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (minPrincipalAngleCos_nonneg U V)⟩

theorem abs_dotProduct_le_minPrincipalAngleCos_mul {U V : Submodule ℝ (n → ℝ)}
    {u v : n → ℝ} (hu : u ∈ U) (hv : v ∈ V) :
    |u ⬝ᵥ v| ≤ minPrincipalAngleCos U V * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  by_cases hv0 : v = 0
  · subst hv0; simp
  obtain ⟨ha, hu'1⟩ := normalize_dotProduct hu0
  obtain ⟨hb, hv'1⟩ := normalize_dotProduct hv0
  set a := Real.sqrt (u ⬝ᵥ u); set b := Real.sqrt (v ⬝ᵥ v)
  set u' := a⁻¹ • u; set v' := b⁻¹ • v
  have hpos_le : u' ⬝ᵥ v' ≤ minPrincipalAngleCos U V :=
    le_csSup (principalAngleSet_bddAbove U V)
      ⟨u', U.smul_mem a⁻¹ hu, v', V.smul_mem b⁻¹ hv, hu'1, hv'1, rfl⟩
  have hneg_le : -(u' ⬝ᵥ v') ≤ minPrincipalAngleCos U V := by
    rw [← neg_dotProduct]
    exact le_csSup (principalAngleSet_bddAbove U V)
      ⟨-u', U.neg_mem (U.smul_mem a⁻¹ hu), v', V.smul_mem b⁻¹ hv, by simp [hu'1], hv'1, rfl⟩
  have habs : |u' ⬝ᵥ v'| ≤ minPrincipalAngleCos U V := abs_le.mpr ⟨by linarith, hpos_le⟩
  have hscale : u ⬝ᵥ v = (a * b) * (u' ⬝ᵥ v') := by
    simp only [u', v', smul_dotProduct, dotProduct_smul, smul_eq_mul]; field_simp [ha.ne', hb.ne']
  rw [hscale, abs_mul, abs_of_pos (mul_pos ha hb)]
  have hmul := mul_le_mul_of_nonneg_left habs (mul_pos ha hb).le
  linarith

private lemma isCompact_unitSphere_submodule (U : Submodule ℝ (n → ℝ)) :
    IsCompact { u : n → ℝ | u ∈ U ∧ u ⬝ᵥ u = 1 } := by
  have hclosed_dot : IsClosed { u : n → ℝ | u ⬝ᵥ u = 1 } :=
    isClosed_singleton.preimage (continuous_id.dotProduct continuous_id)
  have hbdd : Bornology.IsBounded { u : n → ℝ | u ∈ U ∧ u ⬝ᵥ u = 1 } := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq_le : (u i) ^ 2 ≤ 1 := by
      rw [← hu.2]
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (u i)]
  exact Metric.isCompact_of_isClosed_isBounded
    ((Submodule.isClosed_of_finiteDimensional U).inter hclosed_dot) hbdd

theorem exists_unit_dotProduct_eq_minPrincipalAngleCos {U V : Submodule ℝ (n → ℝ)}
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    ∃ u ∈ U, ∃ v ∈ V, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = minPrincipalAngleCos U V := by
  obtain ⟨u₀, hu₀U, hu₀1⟩ := exists_unit_of_ne_bot hU
  obtain ⟨v₀, hv₀V, hv₀1⟩ := exists_unit_of_ne_bot hV
  have hcont : Continuous (fun p : (n → ℝ) × (n → ℝ) ↦ p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  obtain ⟨⟨u, v⟩, ⟨⟨huU, hu1⟩, ⟨hvV, hv1⟩⟩, hmax⟩ :=
    ((isCompact_unitSphere_submodule U).prod (isCompact_unitSphere_submodule V)).exists_isMaxOn
      ⟨(u₀, v₀), ⟨hu₀U, hu₀1⟩, ⟨hv₀V, hv₀1⟩⟩ hcont.continuousOn
  refine ⟨u, huU, v, hvV, hu1, hv1, ?_⟩
  symm; rw [minPrincipalAngleCos_def]
  refine IsGreatest.csSup_eq ⟨⟨u, huU, v, hvV, hu1, hv1, rfl⟩, ?_⟩
  rintro _ ⟨u', hu'U, v', hv'V, hu'1, hv'1, rfl⟩
  exact hmax (Set.mk_mem_prod ⟨hu'U, hu'1⟩ ⟨hv'V, hv'1⟩)

theorem minPrincipalAngleCos_lt_one_of_disjoint {U V : Submodule ℝ (n → ℝ)}
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) (hdisj : U ⊓ V = ⊥) :
    minPrincipalAngleCos U V < 1 := by
  refine lt_of_le_of_ne (minPrincipalAngleCos_le_one U V) fun heq ↦ ?_
  obtain ⟨u, huU, v, hvV, hu1, hv1, huv⟩ :=
    exists_unit_dotProduct_eq_minPrincipalAngleCos hU hV
  rw [heq] at huv
  have hdiff : (u - v) ⬝ᵥ (u - v) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu1, hv1, huv, dotProduct_comm v u, huv]
    ring
  have huv_eq : u = v :=
    sub_eq_zero.mp (by by_contra hne; exact (dotProduct_self_pos hne).ne' hdiff)
  have hu_inter : u ∈ U ⊓ V := ⟨huU, huv_eq ▸ hvV⟩
  rw [hdisj, Submodule.mem_bot] at hu_inter
  rw [hu_inter, zero_dotProduct] at hu1; norm_num at hu1

theorem minPrincipalAngleCos_eq_one_of_ne_bot {U V : Submodule ℝ (n → ℝ)}
    (hinter : U ⊓ V ≠ ⊥) : minPrincipalAngleCos U V = 1 := by
  obtain ⟨u, ⟨huU, huV⟩, hu1⟩ := exists_unit_of_ne_bot hinter
  exact le_antisymm (minPrincipalAngleCos_le_one U V)
    (le_csSup (principalAngleSet_bddAbove U V) ⟨u, huU, u, huV, hu1, hu1, hu1.symm⟩)

theorem minPrincipalAngleCos_eq_zero_of_orthogonal {U V : Submodule ℝ (n → ℝ)}
    (horth : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ v = 0) : minPrincipalAngleCos U V = 0 :=
  le_antisymm
    (Real.sSup_le (by rintro _ ⟨u, huU, v, hvV, _, _, rfl⟩; exact (horth u huU v hvV).le) le_rfl)
    (minPrincipalAngleCos_nonneg U V)

private lemma eigenvectorBasis_dotProduct_self {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) (k : m) :
    (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis k).ofLp = 1 := by
  have hsq : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [dotProduct, Real.norm_eq_abs, sq] using hsq

private lemma exists_unit_maxRowSingularValue_vec {m n' : Type*} [Fintype m] [Fintype n']
    [DecidableEq m] [Nonempty m] (B : Matrix m n' ℝ) :
    ∃ x : m → ℝ, x ⬝ᵥ x = 1 ∧ (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) = maxRowSingularValue B ^ 2 := by
  have hpsd := Matrix.posSemidef_transpose_mul_self Bᵀ
  obtain ⟨k, hk⟩ := hpsd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  set x : m → ℝ := (hpsd.isHermitian.eigenvectorBasis k).ofLp
  have hx1 : x ⬝ᵥ x = 1 := eigenvectorBasis_dotProduct_self hpsd.isHermitian k
  refine ⟨x, hx1, ?_⟩
  have hquad : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ ((Bᵀᵀ * Bᵀ) *ᵥ x) := by
    rw [transpose_transpose, ← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B]
  have hnn : 0 ≤ maxEig hpsd.isHermitian :=
    (minEig_nonneg_of_posSemidef hpsd).trans (minEig_le_maxEig _)
  rw [hquad, hpsd.isHermitian.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hx1,
    mul_one, hk, ← maxEig_eq_maxEigenvalue, maxRowSingularValue_def, Real.sq_sqrt hnn]

private lemma range_mulVecLin_ne_bot_of_orthonormal {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {W : Submodule ℝ (n → ℝ)} {M : Matrix n k ℝ}
    (hM : Mᵀ * M = 1) (hW : LinearMap.range M.mulVecLin = W) : W ≠ ⊥ := by
  intro hbot
  let i₀ : k := Classical.arbitrary k
  have hm : M *ᵥ Pi.single i₀ (1 : ℝ) = 0 := by
    have : M *ᵥ Pi.single i₀ (1 : ℝ) ∈ W := hW ▸ ⟨Pi.single i₀ 1, rfl⟩
    rwa [hbot, Submodule.mem_bot] at this
  have h1 : (M *ᵥ Pi.single i₀ (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i₀ 1) =
      (Pi.single i₀ (1 : ℝ) : k → ℝ) ⬝ᵥ Pi.single i₀ 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]
  rw [hm, zero_dotProduct] at h1
  have h2 : (Pi.single i₀ (1 : ℝ) : k → ℝ) ⬝ᵥ Pi.single i₀ 1 = 1 := by simp
  linarith

/-- **Björck–Golub (1973) characterization**: if $V_1, V_2$ have orthonormal columns spanning
$U, V \subseteq \mathbb{R}^n$, then $\cos(\theta_{\min}(U, V)) = \sigma^{\max}(V_1^T V_2)$. -/
theorem minPrincipalAngleCos_eq_maxRowSingularValue {k₁ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    [Nonempty k₁] [Nonempty k₂]
    {U V : Submodule ℝ (n → ℝ)} {V₁ : Matrix n k₁ ℝ} {V₂ : Matrix n k₂ ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hU : LinearMap.range V₁.mulVecLin = U)
    (hV₂ : V₂ᵀ * V₂ = 1) (hV : LinearMap.range V₂.mulVecLin = V) :
    minPrincipalAngleCos U V = maxRowSingularValue (V₁ᵀ * V₂) := by
  have hnorm₁ : ∀ x : k₁ → ℝ, (V₁ *ᵥ x) ⬝ᵥ (V₁ *ᵥ x) = x ⬝ᵥ x := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV₁, one_mulVec]
  have hnorm₂ : ∀ y : k₂ → ℝ, (V₂ *ᵥ y) ⬝ᵥ (V₂ *ᵥ y) = y ⬝ᵥ y := fun y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV₂, one_mulVec]
  have hdot : ∀ (x : k₁ → ℝ) (y : k₂ → ℝ),
      (V₁ *ᵥ x) ⬝ᵥ (V₂ *ᵥ y) = y ⬝ᵥ ((V₁ᵀ * V₂)ᵀ *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm,
      transpose_mul, transpose_transpose]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, huU, v, hvV, hu1, hv1, huv⟩ :=
      exists_unit_dotProduct_eq_minPrincipalAngleCos
        (range_mulVecLin_ne_bot_of_orthonormal hV₁ hU)
        (range_mulVecLin_ne_bot_of_orthonormal hV₂ hV)
    rw [← hU] at huU; obtain ⟨x, rfl⟩ := huU
    rw [← hV] at hvV; obtain ⟨y, rfl⟩ := hvV
    change (V₁ *ᵥ x) ⬝ᵥ (V₁ *ᵥ x) = 1 at hu1
    change (V₂ *ᵥ y) ⬝ᵥ (V₂ *ᵥ y) = 1 at hv1
    change (V₁ *ᵥ x) ⬝ᵥ (V₂ *ᵥ y) = minPrincipalAngleCos U V at huv
    have hbound := abs_dotProduct_transpose_le (maxRowSingularValue_nonneg (V₁ᵀ * V₂))
      (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue (V₁ᵀ * V₂)) y x
    rw [← hdot x y, ← hnorm₁ x, ← hnorm₂ y, hu1, hv1, Real.sqrt_one, mul_one, mul_one, huv]
      at hbound
    exact (le_abs_self _).trans hbound
  · set σ : ℝ := maxRowSingularValue (V₁ᵀ * V₂)
    by_cases hσ0 : σ = 0
    · rw [hσ0]; exact minPrincipalAngleCos_nonneg U V
    · have hσ : 0 < σ := lt_of_le_of_ne (maxRowSingularValue_nonneg _) (Ne.symm hσ0)
      obtain ⟨x, hx1, hxquad⟩ := exists_unit_maxRowSingularValue_vec (V₁ᵀ * V₂)
      set y : k₂ → ℝ := σ⁻¹ • ((V₁ᵀ * V₂)ᵀ *ᵥ x)
      have hy1 : y ⬝ᵥ y = 1 := by
        simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul, hxquad]
        rw [show maxRowSingularValue (V₁ᵀ * V₂) = σ from rfl]; field_simp [hσ.ne']
      have huv : (V₁ *ᵥ x) ⬝ᵥ (V₂ *ᵥ y) = σ := by
        rw [hdot x y]
        simp only [y, smul_dotProduct, smul_eq_mul, hxquad]
        rw [show maxRowSingularValue (V₁ᵀ * V₂) = σ from rfl]; field_simp [hσ.ne']
      rw [minPrincipalAngleCos_def]
      exact le_csSup (principalAngleSet_bddAbove U V)
        ⟨V₁ *ᵥ x, hU ▸ ⟨x, rfl⟩, V₂ *ᵥ y, hV ▸ ⟨y, rfl⟩,
          by rwa [hnorm₁], by rwa [hnorm₂], huv.symm⟩

end PrincipalAngle

/-! ### 2. Lemma 4: Singular-Value Lower Bound for Stacked Full-Row-Rank Blocks -/

section Lemma4

private lemma exists_unit_minRowSingularValue_vec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Nonempty m] (B : Matrix m n ℝ) :
    ∃ y : m → ℝ, y ⬝ᵥ y = 1 ∧ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = minRowSingularValue B ^ 2 := by
  have hpsd := Matrix.posSemidef_transpose_mul_self Bᵀ
  obtain ⟨k, hk⟩ := hpsd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  set y : m → ℝ := (hpsd.isHermitian.eigenvectorBasis k).ofLp
  have hy1 : y ⬝ᵥ y = 1 := eigenvectorBasis_dotProduct_self hpsd.isHermitian k
  refine ⟨y, hy1, ?_⟩
  have hquad : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ ((Bᵀᵀ * Bᵀ) *ᵥ y) := by
    rw [transpose_transpose, ← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B]
  rw [hquad, hpsd.isHermitian.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hy1,
    mul_one, hk, ← minEig_eq_minEigenvalue, minRowSingularValue_def,
    Real.sq_sqrt (minEig_nonneg_of_posSemidef hpsd)]

private lemma range_transpose_ne_bot_of_hasFullRowRank {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    LinearMap.range Bᵀ.mulVecLin ≠ ⊥ := by
  classical
  intro hbot
  let i₀ : m := Classical.arbitrary m
  have hm : Bᵀ *ᵥ Pi.single i₀ (1 : ℝ) = 0 := by
    have : Bᵀ *ᵥ Pi.single i₀ (1 : ℝ) ∈ LinearMap.range Bᵀ.mulVecLin := ⟨Pi.single i₀ 1, rfl⟩
    rwa [hbot, Submodule.mem_bot] at this
  have h1 := congr_fun ((hasFullRowRank_iff_transpose_mulVec_zero.mp hB) _ hm) i₀; simp at h1

private lemma disjoint_range_of_hasFullRowRank_fromRows {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hB : (Matrix.fromRows B₁ B₂).HasFullRowRank) :
    LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
  rw [eq_bot_iff]; rintro z ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩; rw [Submodule.mem_bot]
  change B₁ᵀ *ᵥ y₁ = z at hy₁; change B₂ᵀ *ᵥ y₂ = z at hy₂
  have hzero : (Matrix.fromRows B₁ B₂)ᵀ *ᵥ Sum.elim y₁ (-y₂) = 0 := by
    simp only [Matrix.transpose_fromRows, Matrix.fromCols_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, hy₁, hy₂, add_neg_cancel]
  have hy₁0 : y₁ = 0 :=
    funext fun i ↦ congr_fun ((hasFullRowRank_iff_transpose_mulVec_zero.mp hB) _ hzero) (Sum.inl i)
  rw [← hy₁, hy₁0, mulVec_zero]

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]

/-- **Lemma 4 (`\label{lem:sv-lower-bound}`, `bg_arxiv_R.tex:1286-1296`)**: the smallest row
singular value of `[B₁; B₂]` is bounded below by
$\min(\sigma_1^{\min}, \sigma_2^{\min}) \sqrt{1 - \cos(\theta_{\min})}$, where $\theta_{\min}$ is
the smallest principal angle between the row spaces of $B_1$ and $B_2$. -/
theorem minRowSingularValue_fromRows_ge_principalAngle
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    min (minRowSingularValue B₁) (minRowSingularValue B₂) *
        Real.sqrt (1 - Real.cos (minPrincipalAngle
          (LinearMap.range B₁ᵀ.mulVecLin) (LinearMap.range B₂ᵀ.mulVecLin))) ≤
      minRowSingularValue (Matrix.fromRows B₁ B₂) := by
  set U := LinearMap.range B₁ᵀ.mulVecLin; set V := LinearMap.range B₂ᵀ.mulVecLin
  set c : ℝ := minPrincipalAngleCos U V
  set m : ℝ := min (minRowSingularValue B₁) (minRowSingularValue B₂)
  set σ : ℝ := minRowSingularValue (Matrix.fromRows B₁ B₂)
  have hc_nn : 0 ≤ c := minPrincipalAngleCos_nonneg U V
  have hc_le : c ≤ 1 := minPrincipalAngleCos_le_one U V
  have hm_nn : 0 ≤ m := le_min (minRowSingularValue_nonneg B₁) (minRowSingularValue_nonneg B₂)
  have hσ_nn : 0 ≤ σ := minRowSingularValue_nonneg _
  rw [cos_minPrincipalAngle]
  obtain ⟨y, hy_norm, hy_quad⟩ := exists_unit_minRowSingularValue_vec (Matrix.fromRows B₁ B₂)
  let y₁ : n₂ → ℝ := y ∘ Sum.inl; let y₂ : n₃ → ℝ := y ∘ Sum.inr
  have hy_eq : Sum.elim y₁ y₂ = y := by ext (i | j) <;> rfl
  have hnorm_sum : y₁ ⬝ᵥ y₁ + y₂ ⬝ᵥ y₂ = 1 := by
    have h1 : Sum.elim y₁ y₂ ⬝ᵥ Sum.elim y₁ y₂ = y₁ ⬝ᵥ y₁ + y₂ ⬝ᵥ y₂ := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [← h1, hy_eq, hy_norm]
  set u : n₁ → ℝ := B₁ᵀ *ᵥ y₁; set v : n₁ → ℝ := B₂ᵀ *ᵥ y₂
  have hBy : (Matrix.fromRows B₁ B₂)ᵀ *ᵥ y = u + v := by
    rw [← hy_eq, Matrix.transpose_fromRows, Matrix.fromCols_mulVec]; simp [u, v]
  have hcs := abs_dotProduct_le_minPrincipalAngleCos_mul (U := U) (V := V) ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
  have hamgm : 2 * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
    have hsq := sq_nonneg (Real.sqrt (u ⬝ᵥ u) - Real.sqrt (v ⬝ᵥ v))
    rw [sub_sq, Real.sq_sqrt (dotProduct_self_nonneg_real u),
      Real.sq_sqrt (dotProduct_self_nonneg_real v)] at hsq; linarith
  have huv_lo : -(c * (u ⬝ᵥ u + v ⬝ᵥ v)) ≤ 2 * (u ⬝ᵥ v) := by
    change |u ⬝ᵥ v| ≤ c * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) at hcs
    have hmul : 2 * |u ⬝ᵥ v| ≤ c * (2 * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v))) := by
      linarith
    have h2 : c * (2 * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v))) ≤ c * (u ⬝ᵥ u + v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_left hamgm hc_nn
    linarith [neg_abs_le (u ⬝ᵥ v)]
  have hsum_sq : (1 - c) * (u ⬝ᵥ u + v ⬝ᵥ v) ≤ σ ^ 2 := by
    rw [← hy_quad, hBy, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
    linarith
  have hm₁ : m ^ 2 * (y₁ ⬝ᵥ y₁) ≤ u ⬝ᵥ u :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_nn (min_le_left _ _) 2)
      (dotProduct_self_nonneg_real y₁)).trans
      (sq_minRowSingularValue_mul_dotProduct_le_transpose B₁ y₁)
  have hm₂ : m ^ 2 * (y₂ ⬝ᵥ y₂) ≤ v ⬝ᵥ v :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_nn (min_le_right _ _) 2)
      (dotProduct_self_nonneg_real y₂)).trans
      (sq_minRowSingularValue_mul_dotProduct_le_transpose B₂ y₂)
  have hsq_le : (m * Real.sqrt (1 - c)) ^ 2 ≤ σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - c)]
    have hsum_m : m ^ 2 ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
      have h1 : m ^ 2 * (y₁ ⬝ᵥ y₁ + y₂ ⬝ᵥ y₂) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by linarith
      rwa [hnorm_sum, mul_one] at h1
    have hprod := mul_le_mul_of_nonneg_left hsum_m (by linarith : 0 ≤ 1 - c)
    linarith
  nlinarith [mul_nonneg hm_nn (Real.sqrt_nonneg (1 - c))]

/-- Positivity of Lemma 4's principal-angle singular-value lower bound under full row rank of
$B_1$, $B_2$, and $[B_1; B_2]$. -/
theorem principalAngle_lowerBound_pos {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hB : (Matrix.fromRows B₁ B₂).HasFullRowRank) :
    0 < min (minRowSingularValue B₁) (minRowSingularValue B₂) *
      Real.sqrt (1 - Real.cos (minPrincipalAngle
        (LinearMap.range B₁ᵀ.mulVecLin) (LinearMap.range B₂ᵀ.mulVecLin))) := by
  rw [cos_minPrincipalAngle]
  exact mul_pos
    (lt_min (minRowSingularValue_pos_of_hasFullRowRank hB₁)
      (minRowSingularValue_pos_of_hasFullRowRank hB₂))
    (Real.sqrt_pos.mpr (sub_pos.mpr (minPrincipalAngleCos_lt_one_of_disjoint
      (range_transpose_ne_bot_of_hasFullRowRank hB₁)
      (range_transpose_ne_bot_of_hasFullRowRank hB₂)
      (disjoint_range_of_hasFullRowRank_fromRows hB))))

end Lemma4

/-! ### 3. Theorem 5 (Principal-Angle Form) and Corollary 1 (Unregularized $\mathcal{A}_0$) -/

section Theorem5AndCorollary1

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]

/-- Principal-angle lower-bound parameter
$\tau = (1 - \cos(\theta_{\min})) \min(\sigma_1^{\min}, \sigma_2^{\min})$ from Theorem 5
(`bg_arxiv_R.tex:1406`). -/
noncomputable def arrowTau (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : ℝ :=
  (1 - Real.cos (minPrincipalAngle (LinearMap.range B₁ᵀ.mulVecLin)
    (LinearMap.range B₂ᵀ.mulVecLin))) *
    min (minRowSingularValue B₁) (minRowSingularValue B₂)

theorem arrowTau_def (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowTau B₁ B₂ =
      (1 - Real.cos (minPrincipalAngle (LinearMap.range B₁ᵀ.mulVecLin)
        (LinearMap.range B₂ᵀ.mulVecLin))) *
        min (minRowSingularValue B₁) (minRowSingularValue B₂) := by rfl

theorem arrowTau_nonneg (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : 0 ≤ arrowTau B₁ B₂ := by
  rw [arrowTau_def, cos_minPrincipalAngle]
  exact mul_nonneg (sub_nonneg.mpr (minPrincipalAngleCos_le_one _ _))
    (le_min (minRowSingularValue_nonneg B₁) (minRowSingularValue_nonneg B₂))

theorem arrowTau_pos {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    0 < arrowTau B₁ B₂ := by
  rw [arrowTau_def, cos_minPrincipalAngle]
  exact mul_pos (sub_pos.mpr (minPrincipalAngleCos_lt_one_of_disjoint
    (range_transpose_ne_bot_of_hasFullRowRank hB₁)
    (range_transpose_ne_bot_of_hasFullRowRank hB₂) hdisj))
    (lt_min (minRowSingularValue_pos_of_hasFullRowRank hB₁)
      (minRowSingularValue_pos_of_hasFullRowRank hB₂))

theorem arrowTau_le_minRowSingularValue_fromRows (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowTau B₁ B₂ ≤ minRowSingularValue (Matrix.fromRows B₁ B₂) := by
  set U := LinearMap.range B₁ᵀ.mulVecLin; set V := LinearMap.range B₂ᵀ.mulVecLin
  set c : ℝ := minPrincipalAngleCos U V
  have hle : 1 - c ≤ Real.sqrt (1 - c) :=
    Real.le_sqrt_of_sq_le (by nlinarith [minPrincipalAngleCos_nonneg U V,
      minPrincipalAngleCos_le_one U V])
  calc arrowTau B₁ B₂
    _ = (1 - c) * min (minRowSingularValue B₁) (minRowSingularValue B₂) := by
        rw [arrowTau_def, cos_minPrincipalAngle]
    _ ≤ Real.sqrt (1 - c) * min (minRowSingularValue B₁) (minRowSingularValue B₂) :=
        mul_le_mul_of_nonneg_right hle
          (le_min (minRowSingularValue_nonneg B₁) (minRowSingularValue_nonneg B₂))
    _ = min (minRowSingularValue B₁) (minRowSingularValue B₂) *
          Real.sqrt (1 - Real.cos (minPrincipalAngle U V)) := by
            rw [cos_minPrincipalAngle, mul_comm]
    _ ≤ minRowSingularValue (Matrix.fromRows B₁ B₂) :=
        minRowSingularValue_fromRows_ge_principalAngle B₁ B₂

/-- **Theorem 5 (`\label{thm:sa_eig}`, `bg_arxiv_R.tex:1401-1408`)**: under $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, full row rank of $B_1, B_2$, and
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$, every eigenvalue of $\mathcal{A}$
lies in $[q_{\min}^-, (\mu_1^{\max} - \sqrt{(\mu_1^{\max})^2 + 4\tau^2})/2] \cup
[\mu_1^{\min}, p^+]$ with $\tau > 0$. -/
theorem eigenvalues_arrowMatrix_mem_Icc_union_principalAngle
    [DecidableEq n₁] [Nonempty n₁]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_arrowMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂)
    (hRU : (arrowReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
      (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isSymm_arrowReducedUpper _ _ _ _ _)
    (hRL : (arrowReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
      (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isSymm_arrowReducedLower _ _ _ _ _) :
    let μ₁min := minEig hA₁.isHermitian
    let μ₁max := maxEig hA₁.isHermitian
    let τ := arrowTau B₁ B₂
    0 < τ ∧ ∀ k : (n₁ ⊕ n₂) ⊕ n₃,
      hM.eigenvalues k ∈
        Set.Icc hRL.minEigenvalue ((μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * τ ^ 2)) / 2) ∪
          Set.Icc μ₁min hRU.maxEigenvalue := by
  dsimp only
  have hτ_pos : 0 < arrowTau B₁ B₂ := arrowTau_pos hB₁ hB₂ hdisj
  have hsq : arrowTau B₁ B₂ ^ 2 ≤ minRowSingularValue (Matrix.fromRows B₁ B₂) ^ 2 :=
    pow_le_pow_left₀ hτ_pos.le (arrowTau_le_minRowSingularValue_fromRows B₁ B₂) 2
  have hsqrt : Real.sqrt (maxEig hA₁.isHermitian ^ 2 + 4 * arrowTau B₁ B₂ ^ 2) ≤
      Real.sqrt (maxEig hA₁.isHermitian ^ 2 +
        4 * minRowSingularValue (Matrix.fromRows B₁ B₂) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  obtain ⟨_, hmem⟩ :=
    eigenvalues_arrowMatrix_mem_Icc_union hA₁ hA₂ hA₃ hB₁ hB₂ hdisj hM hRU hRL
  exact ⟨hτ_pos, fun k ↦ (hmem k).elim (fun ⟨hlo, hhi⟩ ↦ Or.inl ⟨hlo, by linarith⟩) Or.inr⟩

private lemma minEig_zero {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    minEig (isHermitian_zero : (0 : Matrix m m ℝ).IsHermitian) = 0 := by
  refine le_antisymm ?_ (minEig_nonneg_of_posSemidef PosSemidef.zero)
  let i₀ : m := Classical.arbitrary m
  have h := minEig_mul_dotProduct_le (isHermitian_zero : (0 : Matrix m m ℝ).IsHermitian)
    (Pi.single i₀ (1 : ℝ))
  have h1 : (Pi.single i₀ (1 : ℝ) : m → ℝ) ⬝ᵥ Pi.single i₀ 1 = 1 := by simp
  rw [zero_mulVec, dotProduct_zero, h1, mul_one] at h; exact h

private lemma maxEig_zero {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    maxEig (isHermitian_zero : (0 : Matrix m m ℝ).IsHermitian) = 0 := by
  have hZ : (0 : Matrix m m ℝ).IsHermitian := isHermitian_zero
  refine le_antisymm ?_ (minEig_zero.symm.trans_le (minEig_le_maxEig hZ))
  obtain ⟨k, hk⟩ := hZ.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [maxEig_eq_maxEigenvalue, ← hk]
  have h0 := congr_arg ((hZ.eigenvectorBasis k).ofLp ⬝ᵥ ·) (hZ.mulVec_eigenvectorBasis k)
  rw [zero_mulVec, dotProduct_zero, dotProduct_smul, smul_eq_mul,
    eigenvectorBasis_dotProduct_self hZ k, mul_one] at h0; linarith

private lemma maxEigenvalue_congr {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M N : Matrix m m ℝ} (h : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    hM.maxEigenvalue = hN.maxEigenvalue := by subst h; rfl

private lemma minEigenvalue_congr {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M N : Matrix m m ℝ} (h : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    hM.minEigenvalue = hN.minEigenvalue := by subst h; rfl

/-- **Corollary 1 (`\label{cor:sa0_eig}`, `bg_arxiv_R.tex:1440-1449`)**: for the unregularized
block-arrow matrix $\mathcal{A}_0$ ($A_2 = 0$, $A_3 = 0$), under $A_1 \succ 0$, full row rank of
$B_1, B_2$, and $\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$, every eigenvalue of
$\mathcal{A}_0$ lies in the closed quadratic intervals
$[(\mu_1^{\min} - \sqrt{(\mu_1^{\min})^2 + 4((\sigma_1^{\max})^2 + (\sigma_2^{\max})^2)})/2,
 (\mu_1^{\max} - \sqrt{(\mu_1^{\max})^2 + 4\tau^2})/2] \cup
[\mu_1^{\min},
 (\mu_1^{\max} + \sqrt{(\mu_1^{\max})^2 + 4((\sigma_1^{\max})^2 + (\sigma_2^{\max})^2)})/2]$. -/
theorem eigenvalues_unregArrowMatrix_mem_Icc_union
    [DecidableEq n₁] [Nonempty n₁]
    {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hM : (unregArrowMatrix A₁ B₁ B₂).IsHermitian :=
      (unregArrowMatrix_def A₁ B₁ B₂).symm ▸
        isHermitian_arrowMatrix hA₁.isHermitian isHermitian_zero isHermitian_zero B₁ B₂) :
    let μ₁min := minEig hA₁.isHermitian
    let μ₁max := maxEig hA₁.isHermitian
    let σ₁max := maxRowSingularValue B₁
    let σ₂max := maxRowSingularValue B₂
    let τ := arrowTau B₁ B₂
    ∀ k : (n₁ ⊕ n₂) ⊕ n₃,
      hM.eigenvalues k ∈
        Set.Icc ((μ₁min - Real.sqrt (μ₁min ^ 2 + 4 * (σ₁max ^ 2 + σ₂max ^ 2))) / 2)
          ((μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * τ ^ 2)) / 2) ∪
        Set.Icc μ₁min
          ((μ₁max + Real.sqrt (μ₁max ^ 2 + 4 * (σ₁max ^ 2 + σ₂max ^ 2))) / 2) := by
  dsimp only
  set μ₁min := minEig hA₁.isHermitian; set μ₁max := maxEig hA₁.isHermitian
  set σ₁max := maxRowSingularValue B₁; set σ₂max := maxRowSingularValue B₂
  set s := σ₁max ^ 2 + σ₂max ^ 2
  have hμ₁min_pos : 0 < μ₁min := minEig_pos_of_posDef hA₁
  have hμ₁max_pos : 0 < μ₁max := hμ₁min_pos.trans_le (minEig_le_maxEig hA₁.isHermitian)
  have hσ₁_pos : 0 < σ₁max := (minRowSingularValue_pos_of_hasFullRowRank hB₁).trans_le
    (minRowSingularValue_le_maxRowSingularValue B₁)
  have hσ₂_pos : 0 < σ₂max := (minRowSingularValue_pos_of_hasFullRowRank hB₂).trans_le
    (minRowSingularValue_le_maxRowSingularValue B₂)
  set hZ₂ : (0 : Matrix n₂ n₂ ℝ).IsHermitian := isHermitian_zero
  set hZ₃ : (0 : Matrix n₃ n₃ ℝ).IsHermitian := isHermitian_zero
  let hRU : (arrowReducedUpper μ₁max (minEig hZ₂) (minEig hZ₃) σ₁max σ₂max).IsHermitian :=
    isSymm_arrowReducedUpper _ _ _ _ _
  let hRL : (arrowReducedLower μ₁min (maxEig hZ₂) (maxEig hZ₃) σ₁max σ₂max).IsHermitian :=
    isSymm_arrowReducedLower _ _ _ _ _
  let hRU0 : (arrowReducedUpper μ₁max 0 0 σ₁max σ₂max).IsHermitian :=
    isSymm_arrowReducedUpper _ _ _ _ _
  let hRL0 : (arrowReducedLower μ₁min 0 0 σ₁max σ₂max).IsHermitian :=
    isSymm_arrowReducedLower _ _ _ _ _
  have hp_val : hRU.maxEigenvalue = (μ₁max + Real.sqrt (μ₁max ^ 2 + 4 * s)) / 2 := by
    rw [maxEigenvalue_congr (by rw [minEig_zero, minEig_zero]) hRU hRU0]
    obtain ⟨_, _, _, huniq⟩ := maxEigenvalue_arrowReducedUpper_eq_posRoot
      hμ₁max_pos le_rfl le_rfl hσ₁_pos hσ₂_pos hRU0
    set rP := (μ₁max + Real.sqrt (μ₁max ^ 2 + 4 * s)) / 2
    have hsq : Real.sqrt (μ₁max ^ 2 + 4 * s) ^ 2 = μ₁max ^ 2 + 4 * s :=
      Real.sq_sqrt (by dsimp [s]; positivity)
    refine (huniq rP ?_ ?_).symm
    · have := Real.sqrt_nonneg (μ₁max ^ 2 + 4 * s); dsimp [rP]; linarith
    have hrP_sq : rP ^ 2 - μ₁max * rP - s = 0 := by
      dsimp [rP]; linear_combination (1 / 4 : ℝ) * hsq
    have hlin : (rP - μ₁max) * (rP + 0) * (rP + 0) - σ₁max ^ 2 * (rP + 0) -
        σ₂max ^ 2 * (rP + 0) = rP * (rP ^ 2 - μ₁max * rP - s) := by dsimp [s]; ring
    rw [eval_arrowUpperCubic_eq, hlin, hrP_sq, mul_zero]
  have hq_val : hRL.minEigenvalue = (μ₁min - Real.sqrt (μ₁min ^ 2 + 4 * s)) / 2 := by
    rw [minEigenvalue_congr (by rw [maxEig_zero, maxEig_zero]) hRL hRL0]
    obtain ⟨heval, hneg, _⟩ := arrowLowerCubic_minRoot_eq_minEigenvalue
      hμ₁min_pos le_rfl le_rfl hσ₁_pos hσ₂_pos hRL0
    rw [eval_arrowLowerCubic_eq] at heval
    have hsq : Real.sqrt (μ₁min ^ 2 + 4 * s) ^ 2 = μ₁min ^ 2 + 4 * s :=
      Real.sq_sqrt (by dsimp [s]; positivity)
    set rM := (μ₁min - Real.sqrt (μ₁min ^ 2 + 4 * s)) / 2
    set rP := (μ₁min + Real.sqrt (μ₁min ^ 2 + 4 * s)) / 2
    have hr_sum : rM + rP = μ₁min := by dsimp [rM, rP]; ring
    have hr_prod : rM * rP = -s := by dsimp [rM, rP]; linear_combination -(1 / 4 : ℝ) * hsq
    have hfac : hRL0.minEigenvalue * ((hRL0.minEigenvalue - rM) * (hRL0.minEigenvalue - rP)) =
      0 := by
      have hid : hRL0.minEigenvalue * ((hRL0.minEigenvalue - rM) * (hRL0.minEigenvalue - rP)) =
          (hRL0.minEigenvalue - μ₁min) * (hRL0.minEigenvalue + 0) * (hRL0.minEigenvalue + 0) -
            σ₁max ^ 2 * (hRL0.minEigenvalue + 0) - σ₂max ^ 2 * (hRL0.minEigenvalue + 0) := by
        calc hRL0.minEigenvalue * ((hRL0.minEigenvalue - rM) * (hRL0.minEigenvalue - rP))
            = hRL0.minEigenvalue * (hRL0.minEigenvalue ^ 2 - (rM + rP) * hRL0.minEigenvalue +
                rM * rP) := by ring
          _ = hRL0.minEigenvalue * (hRL0.minEigenvalue ^ 2 - μ₁min * hRL0.minEigenvalue - s) := by
                rw [hr_sum, hr_prod]; ring
          _ = _ := by dsimp [s]; ring
      rw [hid, heval]
    have hrP_pos : 0 < rP := by have := Real.sqrt_nonneg (μ₁min ^ 2 + 4 * s); dsimp [rP]; linarith
    rcases mul_eq_zero.mp hfac with h0 | hprod
    · linarith
    · rcases mul_eq_zero.mp hprod with hm | hp
      · exact sub_eq_zero.mp hm
      · linarith
  have hM' : (arrowMatrix A₁ (0 : Matrix n₂ n₂ ℝ) (0 : Matrix n₃ n₃ ℝ) B₁ B₂).IsHermitian := by
    rw [← unregArrowMatrix_def]; exact hM
  obtain ⟨_, hmem⟩ := eigenvalues_arrowMatrix_mem_Icc_union_principalAngle
    hA₁ PosSemidef.zero PosSemidef.zero hB₁ hB₂ hdisj hM' hRU hRL
  have heig_congr : hM.eigenvalues = hM'.eigenvalues :=
    eigenvalues_congr (unregArrowMatrix_def A₁ B₁ B₂) hM hM'
  rw [heig_congr, hp_val, hq_val] at *
  exact hmem

end Theorem5AndCorollary1

/-! ### 4. Sharpness and Joint Non-Degenerate Witnesses -/

section Witnesses

/-- **Sharpness witness for Lemma 4**: with $B_1 = [1, 0]$ and $B_2 = [1, 1]$ on `Fin 2`,
both blocks have full row rank and disjoint row spaces, yet
$\sigma^{\min}([B_1; B_2]) < \min(\sigma^{\min}(B_1), \sigma^{\min}(B_2))$, showing why the
principal-angle factor $\sqrt{1 - \cos(\theta_{\min})}$ in Lemma 4 is essential. -/
theorem exists_minRowSingularValue_fromRows_lt_min :
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      minRowSingularValue (Matrix.fromRows B₁ B₂) <
        min (minRowSingularValue B₁) (minRowSingularValue B₂) := by
  intro B₁ B₂
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    ext i; fin_cases i; simpa [B₁, mulVec, dotProduct] using congr_fun hy 0
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    ext i; fin_cases i; simpa [B₂, mulVec, dotProduct] using congr_fun hy 1
  have hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩; rw [Submodule.mem_bot]
    change B₁ᵀ *ᵥ y₁ = z at hy₁; change B₂ᵀ *ᵥ y₂ = z at hy₂
    have heq := hy₁.trans hy₂.symm
    have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
    simp [B₁, B₂, mulVec, dotProduct] at h0 h1
    have hy₁0 : y₁ = 0 := by ext i; fin_cases i; simp; linarith
    rw [← hy₁, hy₁0, mulVec_zero]
  have hσ₁ : 1 ≤ minRowSingularValue B₁ := by
    obtain ⟨y, hy1, hyq⟩ := exists_unit_minRowSingularValue_vec B₁
    have hy0 : y 0 * y 0 = 1 := by simpa [dotProduct, Fin.sum_univ_one] using hy1
    rw [show (B₁ᵀ *ᵥ y) ⬝ᵥ (B₁ᵀ *ᵥ y) = 1 by
      simpa [B₁, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one] using hy0] at hyq
    nlinarith [minRowSingularValue_nonneg B₁]
  have hσ₂ : 1 ≤ minRowSingularValue B₂ := by
    obtain ⟨y, hy1, hyq⟩ := exists_unit_minRowSingularValue_vec B₂
    have hy0 : y 0 * y 0 = 1 := by simpa [dotProduct, Fin.sum_univ_one] using hy1
    rw [show (B₂ᵀ *ᵥ y) ⬝ᵥ (B₂ᵀ *ᵥ y) = 2 by
      simp [B₂, mulVec, dotProduct, Fin.sum_univ_two]; linarith] at hyq
    nlinarith [minRowSingularValue_nonneg B₂]
  have hbound := sq_minRowSingularValue_mul_dotProduct_le_transpose (Matrix.fromRows B₁ B₂)
    (Sum.elim ![1] ![-1])
  rw [show Sum.elim ![1] ![-1] ⬝ᵥ Sum.elim ![1] ![-1] = (2 : ℝ) by simp [dotProduct]; norm_num,
    show ((Matrix.fromRows B₁ B₂)ᵀ *ᵥ Sum.elim ![1] ![-1]) ⬝ᵥ
      ((Matrix.fromRows B₁ B₂)ᵀ *ᵥ Sum.elim ![1] ![-1]) = (1 : ℝ) by
      simp [B₁, B₂, mulVec, dotProduct]] at hbound
  exact ⟨hB₁, hB₂, hdisj, by
    have := le_min hσ₁ hσ₂; nlinarith [minRowSingularValue_nonneg (Matrix.fromRows B₁ B₂)]⟩

/-- **Joint non-degenerate witness for Lemma 4, Theorem 5, and Corollary 1** on
`(Fin 2 ⊕ Fin 1) ⊕ Fin 1` with non-orthogonal $B_1 = [1, 0]$, $B_2 = [1, 1]$ and $\tau > 0$. -/
theorem lemma4_cor1_nondegenerate_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    A₁.PosDef ∧ A₂.PosSemidef ∧ A₃.PosSemidef ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      (Matrix.fromRows B₁ B₂).HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      B₁ * B₂ᵀ ≠ 0 ∧ 0 < arrowTau B₁ B₂ := by
  intro A₁ A₂ A₃ B₁ B₂
  obtain ⟨hB₁, hB₂, hdisj, _⟩ := exists_minRowSingularValue_fromRows_lt_min
  have hnonorth : B₁ * B₂ᵀ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [B₁, B₂, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
  exact ⟨Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    posSemidef_fin_one (by norm_num), posSemidef_fin_one (by norm_num),
    hB₁, hB₂, hasFullRowRank_of_disjoint_range hB₁ hB₂ hdisj, hdisj, hnonorth,
    arrowTau_pos hB₁ hB₂ hdisj⟩

end Witnesses

end Papers.arxiv_2605_14157
