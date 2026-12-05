module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_23097.ProbeX15Cert
public import Papers.arxiv_2611_23097.SphereReduction

/-!
# 15-Point Projective Probe $X_{15}$ and Sphere Upper Bound ($m_\perp(\mathbb{S}^2) \le 7/11$)

Formalization of the 15-point projective probe $X_{15}$ (`Table 1`, lines 908–946 of
`main.tex`, `arXiv:2611.23097v1`) and Theorem 1
(`\label{thm_sphere}`: $m_\perp(\mathbb{S}^2) \le 7/11$), combining the projective reduction
`EuclideanGeometry.sphereIndepDensity_le_probeLPVal` with the dual bucket certificate verified in
`Papers.«arxiv-2611.23097».ProbeX15Cert`.

## Main declarations

- **Projective probe $X_{15}$**: `EuclideanGeometry.v15`, `EuclideanGeometry.v15_ne_zero`,
  `EuclideanGeometry.p15`, `EuclideanGeometry.p15_injective`, `EuclideanGeometry.X15`,
  `EuclideanGeometry.X15_card`.
- **Forbidden triples & congruence rows**: `EuclideanGeometry.tris15_mem_projOrthFamily`,
  `EuclideanGeometry.rows15_congr`.
- **LP bound & Theorem 1**: `EuclideanGeometry.probeLPVal_X15_le`,
  `EuclideanGeometry.thm_sphere`.

## Source correspondence

- Section 5 (`Table 1`, lines 908–946): `EuclideanGeometry.v15`, `EuclideanGeometry.p15`,
  `EuclideanGeometry.X15`, `EuclideanGeometry.X15_card`,
  `EuclideanGeometry.probeLPVal_X15_le`.
- Theorem 1 (`\label{thm_sphere}`): `EuclideanGeometry.thm_sphere`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2611_23097

namespace EuclideanGeometry

section ProbeX15

/-- Direction vector in `EuclideanSpace ℝ (Fin 3)` for the `i`-th point of $X_{15}$. -/
noncomputable def v15 (i : Fin 15) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((pts15Vec i).1 : ℝ), ((pts15Vec i).2.1 : ℝ), ((pts15Vec i).2.2 : ℝ)]

/-- Definitional formula for `v15`. -/
theorem v15_def (i : Fin 15) :
    v15 i = WithLp.toLp 2
      ![((pts15Vec i).1 : ℝ), ((pts15Vec i).2.1 : ℝ), ((pts15Vec i).2.2 : ℝ)] := rfl

/-- Coordinate evaluation of `v15`. -/
@[simp, grind =]
theorem v15_apply (i : Fin 15) (k : Fin 3) :
    v15 i k = ![((pts15Vec i).1 : ℝ), ((pts15Vec i).2.1 : ℝ), ((pts15Vec i).2.2 : ℝ)] k := rfl

private lemma inner_v15_eq (i j : Fin 15) :
    ⟪v15 i, v15 j⟫_ℝ = (dot15 (pts15Vec i) (pts15Vec j) : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, dot15_def]
  simp only [v15_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

private lemma norm_sq_v15_eq (i : Fin 15) :
    ‖v15 i‖ ^ 2 = (dot15 (pts15Vec i) (pts15Vec i) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_v15_eq]

/-- Every direction vector `v15 i` is nonzero. -/
theorem v15_ne_zero (i : Fin 15) : v15 i ≠ 0 := by
  intro h0
  have hpos : (0 : ℝ) < dot15 (pts15Vec i) (pts15Vec i) :=
    Int.cast_pos.mpr (dot15_pos_of_fin i)
  have hsq : ‖v15 i‖ ^ 2 = 0 := by simp [h0]
  rw [norm_sq_v15_eq] at hsq
  linarith

/-- The `i`-th point of the 15-point projective probe $X_{15}$ in $\mathbb{RP}^2$. -/
noncomputable def p15 (i : Fin 15) : RP2 :=
  Projectivization.mk ℝ (v15 i) (v15_ne_zero i)

/-- Definitional formula for `p15`. -/
theorem p15_def (i : Fin 15) :
    p15 i = Projectivization.mk ℝ (v15 i) (v15_ne_zero i) := rfl

/-- The projective points `p15 i` are pairwise distinct. -/
theorem p15_injective : Function.Injective p15 := by
  intro i j hij
  rw [p15_def, p15_def] at hij
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hij
  have hc0 : c * ((pts15Vec j).1 : ℝ) = ((pts15Vec i).1 : ℝ) := by
    simpa [v15_apply] using congrArg (· 0) hc
  have hc1 : c * ((pts15Vec j).2.1 : ℝ) = ((pts15Vec i).2.1 : ℝ) := by
    simpa [v15_apply] using congrArg (· 1) hc
  have hc2 : c * ((pts15Vec j).2.2 : ℝ) = ((pts15Vec i).2.2 : ℝ) := by
    simpa [v15_apply] using congrArg (· 2) hc
  have h01r : ((pts15Vec i).1 : ℝ) * ((pts15Vec j).2.1 : ℝ) =
      ((pts15Vec i).2.1 : ℝ) * ((pts15Vec j).1 : ℝ) := by
    rw [← hc1, ← hc0]; ring
  have h02r : ((pts15Vec i).1 : ℝ) * ((pts15Vec j).2.2 : ℝ) =
      ((pts15Vec i).2.2 : ℝ) * ((pts15Vec j).1 : ℝ) := by
    rw [← hc2, ← hc0]; ring
  have h12r : ((pts15Vec i).2.1 : ℝ) * ((pts15Vec j).2.2 : ℝ) =
      ((pts15Vec i).2.2 : ℝ) * ((pts15Vec j).2.1 : ℝ) := by
    rw [← hc2, ← hc1]; ring
  have h01 : (pts15Vec i).1 * (pts15Vec j).2.1 = (pts15Vec i).2.1 * (pts15Vec j).1 := by
    exact_mod_cast h01r
  have h02 : (pts15Vec i).1 * (pts15Vec j).2.2 = (pts15Vec i).2.2 * (pts15Vec j).1 := by
    exact_mod_cast h02r
  have h12 : (pts15Vec i).2.1 * (pts15Vec j).2.2 = (pts15Vec i).2.2 * (pts15Vec j).2.1 := by
    exact_mod_cast h12r
  exact eq_of_pts15_collinear h01 h02 h12

/-- The 15-point projective probe $X_{15} \subseteq \mathbb{RP}^2$ (Table 1). -/
noncomputable def X15 : Finset RP2 :=
  @Finset.image _ _ (Classical.decEq RP2) p15 Finset.univ

/-- Definitional formula for `X15`. -/
theorem X15_def : X15 = @Finset.image _ _ (Classical.decEq RP2) p15 Finset.univ := rfl

/-- The probe $X_{15}$ has exact cardinality `15`. -/
theorem X15_card : X15.card = 15 := by
  classical
  rw [X15_def]
  convert Finset.card_image_of_injective Finset.univ p15_injective
  exact (Finset.card_fin 15).symm

private noncomputable def unitV15 (i : Fin 15) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(1 / ‖v15 i‖) • v15 i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos
      (one_div_pos.mpr (norm_pos_iff.mpr (v15_ne_zero i))), one_div_mul_cancel
      (norm_ne_zero_iff.mpr (v15_ne_zero i))]⟩

private lemma projPi_unitV15 (i : Fin 15) : projPi (unitV15 i) = p15 i := by
  rw [projPi_def, p15_def]
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1 / ‖v15 i‖, rfl⟩

private lemma inner_unitV15_eq_zero {i j : Fin 15}
    (hij : dot15 (pts15Vec i) (pts15Vec j) = 0) :
    ⟪(unitV15 i : EuclideanSpace ℝ (Fin 3)), (unitV15 j : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  change ⟪(1 / ‖v15 i‖) • v15 i, (1 / ‖v15 j‖) • v15 j⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_right, inner_v15_eq, hij]
  simp

/-- Each of the 6 triples in `tris15` maps under `p15` to a forbidden projective orthonormal
triple in `projOrthFamily`. -/
theorem tris15_mem_projOrthFamily :
    ∀ T ∈ tris15, ∃ P ∈ projOrthFamily,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < 15, p15 ⟨i, h⟩ = x := by
  classical
  intro T hT
  obtain ⟨i, j, k, hi, hj, hk, rfl, hij, hik, hjk⟩ := mem_tris15_orth hT
  let P₀ : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {unitV15 ⟨i, hi⟩, unitV15 ⟨j, hj⟩, unitV15 ⟨k, hk⟩}
  have hP₀ : P₀ ∈ orthBasisFamily :=
    ⟨unitV15 ⟨i, hi⟩, unitV15 ⟨j, hj⟩, unitV15 ⟨k, hk⟩,
      inner_unitV15_eq_zero hij, inner_unitV15_eq_zero hik, inner_unitV15_eq_zero hjk, rfl⟩
  refine ⟨P₀.image projPi, (mem_projOrthFamily _).mpr ⟨P₀, hP₀, by simp⟩, fun x hx ↦ ?_⟩
  rw [Finset.mem_image] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨i, by simp, hi, (projPi_unitV15 ⟨i, hi⟩).symm⟩
  · exact ⟨j, by simp, hj, (projPi_unitV15 ⟨j, hj⟩).symm⟩
  · exact ⟨k, by simp, hk, (projPi_unitV15 ⟨k, hk⟩).symm⟩

/-- Every dual congruence row in `rows15Chunks.flatten` corresponds to an $O(3)$-congruent
pair of subsets of $X_{15}$. -/
theorem rows15_congr :
    ∀ r ∈ rows15Chunks.flatten,
      ∃ h : Matrix.orthogonalGroup (Fin 3) ℝ,
        (p15 '' (r.rhs.toFinset : Set (Fin 15))) =
          (h • ·) '' (p15 '' (r.lhs.toFinset : Set (Fin 15))) := by
  intro r hr
  obtain ⟨sgn, hlenR, hlenS, hsgn, hpairs⟩ := exists_gram_of_mem_rows15Chunks hr
  let k := r.lhs.length
  let u : Fin k → EuclideanSpace ℝ (Fin 3) := fun a ↦
    ((sgn[a.val]'(a.isLt.trans_eq hlenS.symm) : ℝ) / ‖v15 r.lhs[a.val]‖) • v15 r.lhs[a.val]
  let w : Fin k → EuclideanSpace ℝ (Fin 3) := fun a ↦
    (1 / ‖v15 (r.rhs[a.val]'(a.isLt.trans_eq hlenR))‖) •
      v15 (r.rhs[a.val]'(a.isLt.trans_eq hlenR))
  have hsgn_ne : ∀ a : Fin k, (sgn[a.val]'(a.isLt.trans_eq hlenS.symm) : ℝ) ≠ 0 := by
    intro a
    rcases hsgn _ (List.getElem_mem (a.isLt.trans_eq hlenS.symm)) with h1 | h1 <;>
      simp [h1]
  have hu : ∀ a : Fin k, u a ≠ 0 := fun a ↦
    smul_ne_zero (div_ne_zero (hsgn_ne a) (norm_ne_zero_iff.mpr (v15_ne_zero _)))
      (v15_ne_zero _)
  have hw : ∀ a : Fin k, w a ≠ 0 := fun a ↦
    smul_ne_zero (one_div_ne_zero (norm_ne_zero_iff.mpr (v15_ne_zero _))) (v15_ne_zero _)
  have huv : ∀ a b : Fin k, ⟪u a, u b⟫_ℝ = ⟪w a, w b⟫_ℝ := by
    intro a b
    obtain ⟨hsign, hsq_int⟩ := hpairs a.val b.val a.isLt b.isLt
    let iL := r.lhs[a.val]
    let jL := r.lhs[b.val]
    let iR := r.rhs[a.val]'(a.isLt.trans_eq hlenR)
    let jR := r.rhs[b.val]'(b.isLt.trans_eq hlenR)
    let sA := sgn[a.val]'(a.isLt.trans_eq hlenS.symm)
    let sB := sgn[b.val]'(b.isLt.trans_eq hlenS.symm)
    let dL : ℝ := ((sA * sB * dot15 (pts15Vec iL) (pts15Vec jL) : ℤ) : ℝ)
    let dR : ℝ := ((dot15 (pts15Vec iR) (pts15Vec jR) : ℤ) : ℝ)
    let nL : ℝ := ((dot15 (pts15Vec iL) (pts15Vec iL) *
      dot15 (pts15Vec jL) (pts15Vec jL) : ℤ) : ℝ)
    let nR : ℝ := ((dot15 (pts15Vec iR) (pts15Vec iR) *
      dot15 (pts15Vec jR) (pts15Vec jR) : ℤ) : ℝ)
    have hnL_pos : 0 < nL := by
      have h1 : (0 : ℝ) < dot15 (pts15Vec iL) (pts15Vec iL) :=
        Int.cast_pos.mpr (dot15_pos_of_fin iL)
      have h2 : (0 : ℝ) < dot15 (pts15Vec jL) (pts15Vec jL) :=
        Int.cast_pos.mpr (dot15_pos_of_fin jL)
      dsimp [nL]
      push_cast
      exact mul_pos h1 h2
    have hnR_pos : 0 < nR := by
      have h1 : (0 : ℝ) < dot15 (pts15Vec iR) (pts15Vec iR) :=
        Int.cast_pos.mpr (dot15_pos_of_fin iR)
      have h2 : (0 : ℝ) < dot15 (pts15Vec jR) (pts15Vec jR) :=
        Int.cast_pos.mpr (dot15_pos_of_fin jR)
      dsimp [nR]
      push_cast
      exact mul_pos h1 h2
    have hu_inner : ⟪u a, u b⟫_ℝ = dL / (‖v15 iL‖ * ‖v15 jL‖) := by
      change ⟪((sA : ℝ) / ‖v15 iL‖) • v15 iL, ((sB : ℝ) / ‖v15 jL‖) • v15 jL⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right, inner_v15_eq]
      dsimp [dL]
      push_cast
      ring
    have hw_inner : ⟪w a, w b⟫_ℝ = dR / (‖v15 iR‖ * ‖v15 jR‖) := by
      change ⟪(1 / ‖v15 iR‖) • v15 iR, (1 / ‖v15 jR‖) • v15 jR⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right, inner_v15_eq]
      dsimp [dR]
      ring
    have hnormL_sq : (‖v15 iL‖ * ‖v15 jL‖) ^ 2 = nL := by
      rw [mul_pow, norm_sq_v15_eq, norm_sq_v15_eq]
      dsimp [nL]
      push_cast
      rfl
    have hnormR_sq : (‖v15 iR‖ * ‖v15 jR‖) ^ 2 = nR := by
      rw [mul_pow, norm_sq_v15_eq, norm_sq_v15_eq]
      dsimp [nR]
      push_cast
      rfl
    have hsq_r : ⟪u a, u b⟫_ℝ ^ 2 = ⟪w a, w b⟫_ℝ ^ 2 := by
      rw [hu_inner, hw_inner, div_pow, div_pow, hnormL_sq, hnormR_sq,
        div_eq_div_iff hnL_pos.ne' hnR_pos.ne']
      dsimp [dL, dR, nL, nR]
      rw [sq, sq]
      exact_mod_cast hsq_int
    have hprod_nonneg : 0 ≤ ⟪u a, u b⟫_ℝ * ⟪w a, w b⟫_ℝ := by
      rw [hu_inner, hw_inner, div_mul_div_comm]
      have hd_nonneg : 0 ≤ dL * dR := by
        dsimp [dL, dR]
        exact_mod_cast hsign
      have hden_pos : 0 < (‖v15 iL‖ * ‖v15 jL‖) * (‖v15 iR‖ * ‖v15 jR‖) :=
        mul_pos (mul_pos (norm_pos_iff.mpr (v15_ne_zero _)) (norm_pos_iff.mpr (v15_ne_zero _)))
          (mul_pos (norm_pos_iff.mpr (v15_ne_zero _)) (norm_pos_iff.mpr (v15_ne_zero _)))
      exact div_nonneg hd_nonneg hden_pos.le
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_r with heq | hneg
    · exact heq
    · have h0 : ⟪w a, w b⟫_ℝ = 0 := by
        nlinarith [mul_self_nonneg ⟪w a, w b⟫_ℝ]
      rw [hneg, h0, neg_zero]
  obtain ⟨g, hg⟩ := exists_orthogonalGroup_smul_mk_eq_of_inner_eq u w hu hw huv
  have hgu : ∀ a : Fin k, g • p15 r.lhs[a.val] = p15 (r.rhs[a.val]'(a.isLt.trans_eq hlenR)) := by
    intro a
    have hmkL : Projectivization.mk ℝ (u a) (hu a) = p15 r.lhs[a.val] := by
      rw [p15_def]
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        ⟨(sgn[a.val]'(a.isLt.trans_eq hlenS.symm) : ℝ) / ‖v15 r.lhs[a.val]‖, rfl⟩
    have hmkR : Projectivization.mk ℝ (w a) (hw a) =
        p15 (r.rhs[a.val]'(a.isLt.trans_eq hlenR)) := by
      rw [p15_def]
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        ⟨1 / ‖v15 (r.rhs[a.val]'(a.isLt.trans_eq hlenR))‖, rfl⟩
    simpa [hmkL, hmkR] using hg a
  refine ⟨g, ?_⟩
  ext x
  simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi_mem, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi_mem
    have haL : a < k := ha.trans_eq hlenR.symm
    refine ⟨p15 r.lhs[a], ⟨r.lhs[a], List.getElem_mem _, rfl⟩, hgu ⟨a, haL⟩⟩
  · rintro ⟨_, ⟨i, hi_mem, rfl⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi_mem
    refine ⟨r.rhs[a]'(ha.trans_eq hlenR), List.getElem_mem _, (hgu ⟨a, ha⟩).symm⟩

/-- The finite projective probe LP optimum on $X_{15}$ satisfies $\Gamma_\perp(X_{15}) \le 7/11$. -/
theorem probeLPVal_X15_le :
    MeasureTheory.probeLPVal (Matrix.orthogonalGroup (Fin 3) ℝ) projOrthFamily X15 (p15 0) ≤
      7 / 11 := by
  have hmem_x : ∀ i : Fin 15, p15 i ∈ X15 := fun i ↦ by
    classical
    rw [X15_def]
    convert Finset.mem_image_of_mem p15 (Finset.mem_univ i)
  have hbound : MeasureTheory.probeLPVal (Matrix.orthogonalGroup (Fin 3) ℝ)
      projOrthFamily X15 (p15 0) ≤ (rhs15 : ℝ) / D15 :=
    MeasureTheory.probeLPVal_le_of_dualBuckets3 p15 0 rfl
      (by rw [D15_def]; norm_num) (by rw [rhs15_def]; norm_num)
      rows15Chunks init15 init15_def
      (fun _ _ ↦ ⟨fun i _ ↦ hmem_x i, fun i _ ↦ hmem_x i⟩)
      rows15_congr tris15 tris15_mem_projOrthFamily
      checkBucketPrefix15_000 checkBucketPrefix15_001 checkBucketPrefix15_010
      checkBucketPrefix15_011 checkBucketPrefix15_100 checkBucketPrefix15_101
      checkBucketPrefix15_110 checkBucketPrefix15_111
  have hratio : (rhs15 : ℝ) / D15 = 7 / 11 := by
    rw [rhs15_def, D15_def]
    norm_num
  linarith

/-- **Theorem 1** (`\label{thm_sphere}`): $m_\perp(\mathbb{S}^2) \le 7/11$. -/
theorem thm_sphere : sphereIndepDensity ≤ 7 / 11 := by
  classical
  have h0 : p15 0 ∈ X15 := by
    rw [X15_def]
    convert Finset.mem_image_of_mem p15 (Finset.mem_univ (0 : Fin 15))
  exact (sphereIndepDensity_le_probeLPVal h0).trans probeLPVal_X15_le

end ProbeX15

end EuclideanGeometry

end Papers.arxiv_2611_23097
