module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Operator Geometry of Hilbert
   Ball Automorphisms", arXiv:2606.18736, https://arxiv.org/abs/2606.18736v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18736.Defs
public import Papers.arxiv_2606_18736.Preliminaries
public import Papers.arxiv_2606_18736.Hyperbolic
public import Papers.arxiv_2606_18736.BhatiaSemrl
public import Papers.arxiv_2606_18736.SmoothnessOrtho

/-!
# Symmetry and Orthogonality Preservation in $M(\mathcal{H})$ and $\mathrm{Aut}(B)$

This module formalizes Section 4 of Saikat Roy, "Operator Geometry of Hilbert Ball Automorphisms"
(`arXiv:2606.18736`), together with the main symmetry and rigidity theorems from Section 1:

* `exists_unitary_apply_eq`: existence of a unitary operator on a complex Hilbert space mapping
  any unit vector $w$ to any unit vector $y$ via a Householder reflector (Lemma 4.1).
* `not_isLeftSymmetricInM` and `isRightSymmetricInM_iff_isPureRotation`: characterization of
  left-symmetric (for nontrivial $\mathcal{H}$) and right-symmetric points of
  $M(\mathcal{H}) \subset \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ (Theorem 1.3),
  together with `not_isSymmetricInM` (Corollary 4.2) and the subsingleton counterexample
  `subsingleton_isSymmetricInM`.
* `BallAut`, `IsPureRotationAut`, `AutBirkhoffOrth`, `PreservesAutOrthBoth`: the group
  $\mathrm{Aut}(B)$ of Möbius automorphisms of the open unit ball $B \subset \mathcal{H}$ and
  its induced Birkhoff--James orthogonality relation $\perp_{\mathrm{Aut}}$.
* `preserves_isPureRotationAut_of_bijective_preservesAutOrthBoth`: any bijective map on
  $\mathrm{Aut}(B)$ preserving $\perp_{\mathrm{Aut}}$ in both directions preserves pure
  rotations (Proposition 4.3).
* `innerAut_preservesAutOrthBoth_iff`: an inner automorphism $\phi \mapsto \psi \phi \psi^{-1}$
  of $\mathrm{Aut}(B)$ preserves $\perp_{\mathrm{Aut}}$ in both directions if and only if $\psi$
  is a pure rotation (Theorem 1.4).

## Source correspondence

* `Manuscript.tex` (`arXiv:2606.18736`):
  - Section 1 (Introduction): Theorem 1.3, induced orthogonality
    $\perp_{\mathrm{Aut}}$, and Theorem 1.4.
  - Section 4: Lemma 4.1, proof of
    Theorem 1.3, Corollary 4.2, Proposition 4.3, and proof of Theorem 1.4.

## Formalization Notes

* In Theorem 1.3 and Corollary 4.2, when $\mathcal{H} = \{0\}$ (`Subsingleton H`), $M(\mathcal{H})$
  consists solely of the identity operator on $\{0\} \oplus \mathbb{C} \cong \mathbb{C}$, which
  is vacuously symmetric in $M(\mathcal{H})$ (`subsingleton_isSymmetricInM`). All non-symmetry
  and rigidity results require `[Nontrivial H]`.
-/

public section

namespace Papers.arxiv_2606_18736

open Filter Topology Metric ContinuousLinearMap
open scoped InnerProductSpace NNReal

section HouseholderHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def unitarySmulId (ζ : ℂ) (hζ : ‖ζ‖ = 1) : unitary (H →L[ℂ] H) :=
  ⟨ζ • ContinuousLinearMap.id ℂ H, by
    rw [Unitary.mem_iff]
    have hmul : starRingEnd ℂ ζ * ζ = 1 := by
      rw [Complex.conj_mul', hζ]
      simp
    have hmul' : ζ * starRingEnd ℂ ζ = 1 := by rw [mul_comm, hmul]
    have hadj : (ζ • ContinuousLinearMap.id ℂ H).adjoint =
        starRingEnd ℂ ζ • ContinuousLinearMap.id ℂ H := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_id]
      rfl
    constructor
    · ext x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, hadj, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, one_apply_eq_self, hmul]
      exact one_smul ℂ x
    · ext x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, hadj, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, one_apply_eq_self, hmul']
      exact one_smul ℂ x⟩

private lemma unitarySmulId_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : H) :
    ((unitarySmulId ζ hζ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x = ζ • x := rfl

private noncomputable def householderOp (z₀ : H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - (2 : ℂ) • (InnerProductSpace.toDual ℂ H z₀).smulRight z₀

private lemma householderOp_apply (z₀ x : H) :
    householderOp z₀ x = x - ((2 : ℂ) * ⟪z₀, x⟫_ℂ) • z₀ := by
  simp [householderOp, mul_smul]

private lemma householderOp_adjoint (z₀ : H) :
    (householderOp z₀).adjoint = householderOp z₀ := by
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [householderOp_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, map_mul, map_ofNat, inner_conj_symm]
  ring

private lemma householderOp_unitary {z₀ : H} (hz₀ : ‖z₀‖ = 1) :
    householderOp z₀ ∈ unitary (H →L[ℂ] H) := by
  have hinner : ⟪z₀, z₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hz₀]
    simp
  have hsq : householderOp z₀ * householderOp z₀ = 1 := by
    ext x
    simp only [mul_apply_eq_comp, one_apply_eq_self,
      householderOp_apply, map_sub, map_smul, hinner]
    module
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, householderOp_adjoint]
  exact ⟨hsq, hsq⟩

end HouseholderHelpers

section HouseholderTheorem

/-- **Lemma 4.1**: For any two unit vectors $y, w \in \partial B$ in a
complex Hilbert space $\mathcal{H}$, there exists a unitary operator $V$ on $\mathcal{H}$ such
that $V w = y$. -/
theorem exists_unitary_apply_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {y w : H} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) :
    ∃ V : unitary (H →L[ℂ] H), (V : H →L[ℂ] H) w = y := by
  by_cases hprop : ∃ c : ℂ, y = c • w
  · rcases hprop with ⟨c, rfl⟩
    have hc : ‖c‖ = 1 := by
      rw [norm_smul, hw, mul_one] at hy
      exact hy
    exact ⟨unitarySmulId c hc, rfl⟩
  · let s : ℂ := ⟪w, y⟫_ℂ
    let μ₀ : ℂ := if s = 0 then 1 else starRingEnd ℂ s / ((‖s‖ : ℝ) : ℂ)
    have hμ₀_norm : ‖μ₀‖ = 1 := by
      dsimp only [μ₀]
      split_ifs with hs0
      · exact norm_one
      · have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
        rw [norm_div, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg s), div_self hns]
    have hμ₀_ne : μ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ₀_norm]; exact one_ne_zero)
    have hμ₀_inner : ⟪w, μ₀ • y⟫_ℂ = ((‖s‖ : ℝ) : ℂ) := by
      rw [inner_smul_right]
      change μ₀ * s = ((‖s‖ : ℝ) : ℂ)
      dsimp only [μ₀]
      split_ifs with hs0
      · simp [hs0]
      · have hnsC : ((‖s‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs0)
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hnsC]
        ring
    have hw_ne : w - μ₀ • y ≠ 0 := by
      intro hsub
      have hw_eq : w = μ₀ • y := sub_eq_zero.mp hsub
      apply hprop
      refine ⟨μ₀⁻¹, ?_⟩
      rw [hw_eq, inv_smul_smul₀ hμ₀_ne]
    let r : ℝ := ‖w - μ₀ • y‖
    have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have hr_sq : r ^ 2 = 2 * (1 - ‖s‖) := by
      have hsub_sq := norm_sub_sq (𝕜 := ℂ) w (μ₀ • y)
      simp only [hw, norm_smul, hμ₀_norm, hy, hμ₀_inner, RCLike.re_to_complex,
        Complex.ofReal_re] at hsub_sq
      dsimp only [r]
      linarith
    let z₀ : H := ((r : ℂ)⁻¹) • (w - μ₀ • y)
    have hz₀_norm : ‖z₀‖ = 1 := by
      simp only [z₀, norm_smul, norm_inv, Complex.norm_real]
      change |r|⁻¹ * r = 1
      rw [abs_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ hr_ne
    have hz₀_inner_w : ⟪z₀, w⟫_ℂ = ((r : ℂ)⁻¹) * ((1 - ‖s‖ : ℝ) : ℂ) := by
      have hconj : ⟪μ₀ • y, w⟫_ℂ = ((‖s‖ : ℝ) : ℂ) := by
        rw [← inner_conj_symm, hμ₀_inner, Complex.conj_ofReal]
      simp only [z₀, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_sub_left, hconj,
        inner_self_eq_norm_sq_to_K, hw]
      simp
    have hRw : householderOp z₀ w = μ₀ • y := by
      rw [householderOp_apply, hz₀_inner_w]
      dsimp only [z₀]
      rw [smul_smul]
      have hcoeff : (2 : ℂ) * (((r : ℂ)⁻¹) * ((1 - ‖s‖ : ℝ) : ℂ)) * ((r : ℂ)⁻¹) = 1 := by
        have hr_sqC : (r : ℂ) ^ 2 = (2 : ℂ) * ((1 - ‖s‖ : ℝ) : ℂ) := by
          exact_mod_cast hr_sq
        field_simp
        linear_combination -hr_sqC
      rw [hcoeff, one_smul]
      abel
    let R : unitary (H →L[ℂ] H) := ⟨householderOp z₀, householderOp_unitary hz₀_norm⟩
    have hstarμ : ‖starRingEnd ℂ μ₀‖ = 1 := by rw [Complex.norm_conj, hμ₀_norm]
    refine ⟨unitarySmulId (starRingEnd ℂ μ₀) hstarμ * R, ?_⟩
    simp only [Submonoid.coe_mul, mul_apply_eq_comp]
    change starRingEnd ℂ μ₀ • householderOp z₀ w = y
    rw [hRw, smul_smul, Complex.conj_mul', hμ₀_norm]
    simp

end HouseholderTheorem

section SymmetryInMHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def unitDir (a : H) : H :=
  ((‖a‖ : ℂ)⁻¹) • a

omit [CompleteSpace H] in
private lemma norm_unitDir {a : H} (ha0 : a ≠ 0) : ‖unitDir a‖ = 1 := by
  simp only [unitDir, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg a)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)

omit [CompleteSpace H] in
private lemma neg_smul_inv_norm_eq_neg_unitDir (x : H) :
    -((‖x‖ : ℂ)⁻¹) • x = -unitDir x := by
  simp [unitDir, neg_smul]

omit [CompleteSpace H] in
private lemma projLine_eq_self_of_mem_span {c x : H} (hx : x ∈ ℂ ∙ c) :
    projLine c x = x := by
  rw [projLine_def]
  exact Submodule.starProjection_eq_self_iff.mpr hx

omit [CompleteSpace H] in
private lemma mem_span_singleton_of_eq_smul {c x : H} (k : ℂ) (hx : x = k • c) :
    x ∈ ℂ ∙ c :=
  Submodule.mem_span_singleton.mpr ⟨k, hx.symm⟩

private lemma inner_mobiusMap_neg_unitDir {a b : H}
    (ha0 : a ≠ 0) (hb : b ∈ ball (0 : H) 1) (hb0 : b ≠ 0) :
    ⟪mobiusMap b 1 (-unitDir a), unitDir b⟫_ℂ =
      (-⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) - (‖b‖ : ℂ)) /
        (1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ)) := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
  have hden : 1 - ⟪b, -unitDir a⟫_ℂ = 1 + ⟪b, a⟫_ℂ / (‖a‖ : ℂ) := by
    simp only [unitDir, inner_neg_right, inner_smul_right, sub_neg_eq_add, div_eq_inv_mul]
  have hden_conj : starRingEnd ℂ (1 - ⟪b, -unitDir a⟫_ℂ) = 1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ) := by
    rw [hden, map_add, map_one, map_div₀, inner_conj_symm, Complex.conj_ofReal]
  have hden_ne : 1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ) ≠ 0 := by
    rw [← hden_conj, map_ne_zero]
    exact one_sub_inner_ne_zero hb (by rw [norm_neg, norm_unitDir ha0])
  rw [mobiusMap_def, inner_smul_left, map_inv₀, hden_conj]
  simp only [OneMemClass.coe_one, one_apply_eq_self, inner_sub_left, inner_add_left]
  have horth : ⟪alpha b • projOrth b (-unitDir a), unitDir b⟫_ℂ = 0 := by
    rw [← algebraMap_smul ℂ (alpha b), inner_smul_left]
    simp only [unitDir, inner_smul_right, inner_projOrth_self, mul_zero]
  have hline : ⟪projLine b (-unitDir a), unitDir b⟫_ℂ =
      -⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) := by
    simp only [unitDir, inner_smul_right, inner_projLine_left, projLine_self,
      inner_neg_left, inner_smul_left, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hbb : ⟪b, unitDir b⟫_ℂ = (‖b‖ : ℂ) := by
    simp only [unitDir, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    field_simp
  rw [horth, hline, hbb, inv_mul_eq_div]
  ring

private lemma inner_sq_eq_of_birkhoffOrth_symm {a b : H}
    (ha : a ∈ ball (0 : H) 1) (ha0 : a ≠ 0) (hb : b ∈ ball (0 : H) 1) (hb0 : b ≠ 0)
    (hnorm_ne : ‖a‖ ≠ ‖b‖) (U V : unitary (H →L[ℂ] H))
    (h1 : BirkhoffOrth (blockOp a U) (blockOp b V))
    (h2 : BirkhoffOrth (blockOp b V) (blockOp a U)) :
    ⟪a, b⟫_ℂ ^ 2 = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
  have horth1 := (birkhoffOrth_blockOp_iff_unitary ha ha0 hb U V).mp h1
  have horth2 := (birkhoffOrth_blockOp_iff_unitary hb hb0 ha V U).mp h2
  rw [neg_smul_inv_norm_eq_neg_unitDir a] at horth1
  rw [neg_smul_inv_norm_eq_neg_unitDir b] at horth2
  have hU_eq : (U : H →L[ℂ] H) (unitDir a) = (V : H →L[ℂ] H) (mobiusMap b 1 (-unitDir a)) := by
    have h := congrArg Neg.neg horth1
    simpa [map_neg] using h
  have hV_eq : (V : H →L[ℂ] H) (unitDir b) = (U : H →L[ℂ] H) (mobiusMap a 1 (-unitDir b)) := by
    have h := congrArg Neg.neg horth2
    simpa [map_neg] using h
  have hinner_eq : ⟪mobiusMap b 1 (-unitDir a), unitDir b⟫_ℂ =
      ⟪unitDir a, mobiusMap a 1 (-unitDir b)⟫_ℂ := by
    calc
      ⟪mobiusMap b 1 (-unitDir a), unitDir b⟫_ℂ
        = ⟪(V : H →L[ℂ] H) (mobiusMap b 1 (-unitDir a)), (V : H →L[ℂ] H) (unitDir b)⟫_ℂ :=
          (unitary_inner_apply V _ _).symm
      _ = ⟪(U : H →L[ℂ] H) (unitDir a), (U : H →L[ℂ] H) (mobiusMap a 1 (-unitDir b))⟫_ℂ := by
          rw [hU_eq, hV_eq]
      _ = ⟪unitDir a, mobiusMap a 1 (-unitDir b)⟫_ℂ := unitary_inner_apply U _ _
  have hrhs : ⟪unitDir a, mobiusMap a 1 (-unitDir b)⟫_ℂ =
      (-⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) - (‖a‖ : ℂ)) /
        (1 + ⟪a, b⟫_ℂ / (‖b‖ : ℂ)) := by
    rw [← inner_conj_symm, inner_mobiusMap_neg_unitDir hb0 ha ha0]
    simp only [map_div₀, map_sub, map_add, map_one, map_neg, map_mul, inner_conj_symm,
      Complex.conj_ofReal, mul_comm (‖b‖ : ℂ) (‖a‖ : ℂ)]
  rw [inner_mobiusMap_neg_unitDir ha0 hb hb0, hrhs] at hinner_eq
  have hden1 : 1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ) ≠ 0 := by
    have h : starRingEnd ℂ (1 - ⟪b, -unitDir a⟫_ℂ) ≠ 0 :=
      star_ne_zero.mpr (one_sub_inner_ne_zero hb (by rw [norm_neg, norm_unitDir ha0]))
    have heq : starRingEnd ℂ (1 - ⟪b, -unitDir a⟫_ℂ) = 1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ) := by
      simp only [unitDir, inner_neg_right, inner_smul_right, sub_neg_eq_add, map_add, map_one,
        map_mul, map_inv₀, Complex.conj_ofReal, div_eq_inv_mul]
      rw [inner_conj_symm]
    rwa [heq] at h
  have hden2 : 1 + ⟪a, b⟫_ℂ / (‖b‖ : ℂ) ≠ 0 := by
    have h := one_sub_inner_ne_zero ha (by rw [norm_neg, norm_unitDir hb0])
    have heq : 1 - ⟪a, -unitDir b⟫_ℂ = 1 + ⟪a, b⟫_ℂ / (‖b‖ : ℂ) := by
      simp only [unitDir, inner_neg_right, inner_smul_right, sub_neg_eq_add, div_eq_inv_mul]
    rwa [heq] at h
  have hcross : (-⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) - (‖b‖ : ℂ)) * (1 + ⟪a, b⟫_ℂ / (‖b‖ : ℂ)) =
      (-⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) - (‖a‖ : ℂ)) * (1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ)) :=
    (div_eq_div_iff hden1 hden2).mp hinner_eq
  have hpoly : (⟪a, b⟫_ℂ ^ 2 - ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ)) * ((‖b‖ : ℂ) - (‖a‖ : ℂ)) = 0 := by
    have hsub : ((‖a‖ : ℂ) ^ 2 * (‖b‖ : ℂ) ^ 2) *
        ((-⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) - (‖b‖ : ℂ)) * (1 + ⟪a, b⟫_ℂ / (‖b‖ : ℂ)) -
         (-⟪a, b⟫_ℂ / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) - (‖a‖ : ℂ)) * (1 + ⟪a, b⟫_ℂ / (‖a‖ : ℂ))) =
        (⟪a, b⟫_ℂ ^ 2 - ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ)) * ((‖b‖ : ℂ) - (‖a‖ : ℂ)) := by
      push_cast
      field_simp
      ring
    rw [sub_eq_zero.mpr hcross, mul_zero] at hsub
    exact hsub.symm
  have hdiff_ne : (‖b‖ : ℂ) - (‖a‖ : ℂ) ≠ 0 := by
    intro h0
    apply hnorm_ne
    exact Complex.ofReal_injective (sub_eq_zero.mp h0).symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hdiff_ne)

private lemma not_isLeftSymmetricInM_of_ne_zero {a : H}
    (ha : a ∈ ball (0 : H) 1) (ha0 : a ≠ 0) (U : unitary (H →L[ℂ] H)) :
    ¬ IsLeftSymmetricInM (blockOp a U) := by
  intro hleft
  let ρ : ℝ := if ‖a‖ = 1 / 2 then 1 / 4 else 1 / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; split_ifs <;> norm_num
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; split_ifs <;> norm_num
  have hρ_ne : ρ ≠ ‖a‖ := by
    dsimp only [ρ]
    split_ifs with hhalf
    · linarith
    · exact Ne.symm hhalf
  let ζ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  have hζ_norm : ‖ζ‖ = 1 := by
    have hnsq : Complex.normSq ζ = 1 := by
      simp only [ζ, Complex.normSq_apply]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      calc
        1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2)
          = 2 * (1 / (Real.sqrt 2 * Real.sqrt 2)) := by ring
        _ = 1 := by rw [h2]; norm_num
    have hsq : ‖ζ‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg ζ]
  have hζ_sq_im : (ζ ^ 2).im = 1 := by
    simp only [ζ, sq, Complex.mul_im]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2)
        = 2 * (1 / (Real.sqrt 2 * Real.sqrt 2)) := by ring
      _ = 1 := by rw [h2]; norm_num
  let b : H := (((ρ / ‖a‖ : ℝ) : ℂ) * ζ) • a
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  have hb_norm : ‖b‖ = ρ := by
    simp only [b, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (le_of_lt hρ_pos) (norm_nonneg a)), hζ_norm, mul_one]
    exact div_mul_cancel₀ ρ hna
  have hb : b ∈ ball (0 : H) 1 := by
    rw [mem_ball_zero_iff, hb_norm]
    exact hρ_lt1
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm]; exact hρ_pos.ne')
  let y : H := (U : H →L[ℂ] H) (-unitDir a)
  let w : H := -(mobiusMap b 1 (-unitDir a))
  have hy_norm : ‖y‖ = 1 := by
    rw [unitary_norm_apply, norm_neg, norm_unitDir ha0]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_neg, mobiusMap_norm_eq_one hb 1 (by rw [norm_neg, norm_unitDir ha0])]
  obtain ⟨V, hVw⟩ := exists_unitary_apply_eq hy_norm hw_norm
  have h1 : BirkhoffOrth (blockOp a U) (blockOp b V) := by
    rw [birkhoffOrth_blockOp_iff_unitary ha ha0 hb U V, neg_smul_inv_norm_eq_neg_unitDir a]
    dsimp only [w, y] at hVw
    rw [map_neg] at hVw
    exact hVw.symm
  have h2 : BirkhoffOrth (blockOp b V) (blockOp a U) :=
    (isLeftSymmetricInM_iff.mp hleft).2 (blockOp b V) (blockOp_mem_autBlockSet hb V) h1
  have hsq := inner_sq_eq_of_birkhoffOrth_symm ha ha0 hb hb0
    (by rw [hb_norm]; exact hρ_ne.symm) U V h1 h2
  have hinner_ab : ⟪a, b⟫_ℂ = ((ρ * ‖a‖ : ℝ) : ℂ) * ζ := by
    simp only [b, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    push_cast
    have hnaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
    field_simp
  have him_lhs : (⟪a, b⟫_ℂ ^ 2).im = (ρ * ‖a‖) ^ 2 := by
    rw [hinner_ab, mul_pow, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hζ_sq_im]
    ring
  have him_rhs : (((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  rw [hsq, him_rhs] at him_lhs
  have hpos : 0 < (ρ * ‖a‖) ^ 2 := sq_pos_of_pos (mul_pos hρ_pos (norm_pos_iff.mpr ha0))
  linarith

omit [CompleteSpace H] in
private lemma birkhoffOrth_of_unitary_inner_eq_zero
    {M N : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)}
    (hM_norm : ‖M‖ = 1) {z : WithLp 2 (H × ℂ)} (hz : ‖z‖ = 1)
    (hMz : ‖M z‖ = 1) (horth : ⟪M z, N z⟫_ℂ = 0) :
    BirkhoffOrth M N := by
  rw [birkhoffOrth_iff]
  intro c
  rw [hM_norm]
  have hinner : ⟪M z, c • N z⟫_ℂ = 0 := by rw [inner_smul_right, horth, mul_zero]
  have hsq : ‖(M + c • N) z‖ ^ 2 = ‖M z‖ ^ 2 + ‖c • N z‖ ^ 2 := by
    rw [add_apply, smul_apply, norm_add_sq (𝕜 := ℂ) (M z) (c • N z), hinner]
    simp
  have hge1 : 1 ≤ ‖(M + c • N) z‖ := by
    have hsq1 : 1 ≤ ‖(M + c • N) z‖ ^ 2 := by rw [hsq, hMz]; linarith [sq_nonneg ‖c • N z‖]
    nlinarith [norm_nonneg ((M + c • N) z)]
  calc
    (1 : ℝ) ≤ ‖(M + c • N) z‖ := hge1
    _ ≤ ‖M + c • N‖ * ‖z‖ := (M + c • N).le_opNorm z
    _ = ‖M + c • N‖ := by rw [hz, mul_one]

private lemma not_isLeftSymmetricInM_zero [Nontrivial H] (U : unitary (H →L[ℂ] H)) :
    ¬ IsLeftSymmetricInM (blockOp (0 : H) U) := by
  intro hleft
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq (E := H) zero_le_one
  let u : H := (U : H →L[ℂ] H) u₀
  have hu : ‖u‖ = 1 := by rw [unitary_norm_apply, hu₀]
  have hM0_norm : ‖blockOp (0 : H) U‖ = 1 := by simp [norm_blockOp]
  by_cases hex : ∃ w : H, ‖w‖ = 1 ∧ ⟪u, w⟫_ℂ = 0
  · rcases hex with ⟨w, hw, huw⟩
    obtain ⟨V, hVw⟩ := exists_unitary_apply_eq hw hu₀
    let b : H := (1 / 2 : ℂ) • u₀
    have hb_norm : ‖b‖ = 1 / 2 := by
      simp only [b, norm_smul, hu₀, mul_one]
      norm_num
    have hb : b ∈ ball (0 : H) 1 := by rw [mem_ball_zero_iff, hb_norm]; norm_num
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm]; norm_num)
    let x₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (u₀, (0 : ℂ))
    have hx₀_norm : ‖x₀‖ = 1 := by
      have hsq : ‖x₀‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [x₀, hu₀]
      nlinarith [norm_nonneg x₀]
    have hMx₀ : blockOp (0 : H) U x₀ = WithLp.toLp 2 (u, (0 : ℂ)) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_ <;> simp [x₀, u, blockOp_apply]
    have hMx₀_norm : ‖blockOp (0 : H) U x₀‖ = 1 := by
      rw [blockOp_zero_norm_apply, hx₀_norm]
    have hu₀_mem : u₀ ∈ ℂ ∙ b := mem_span_singleton_of_eq_smul (2 : ℂ) (by simp [b])
    have hpl : projLine b u₀ = u₀ := projLine_eq_self_of_mem_span hu₀_mem
    have hpo : projOrth b u₀ = 0 := by simp [projOrth_apply, hpl]
    have hNx₀ : blockOp b V x₀ = WithLp.toLp 2 (w, -⟪b, u₀⟫_ℂ) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_ <;> simp [x₀, blockOp_apply, hpl, hpo, hVw]
    have horth : ⟪blockOp (0 : H) U x₀, blockOp b V x₀⟫_ℂ = 0 := by
      rw [hMx₀, hNx₀, WithLp.prod_inner_apply]
      simpa using huw
    have h1 : BirkhoffOrth (blockOp (0 : H) U) (blockOp b V) :=
      birkhoffOrth_of_unitary_inner_eq_zero hM0_norm hx₀_norm hMx₀_norm horth
    have h2 : BirkhoffOrth (blockOp b V) (blockOp (0 : H) U) :=
      (isLeftSymmetricInM_iff.mp hleft).2 (blockOp b V) (blockOp_mem_autBlockSet hb V) h1
    rw [birkhoffOrth_blockOp_iff_unitary hb hb0 (mem_ball_self zero_lt_one) V U] at h2
    have hub : -((‖b‖ : ℂ)⁻¹) • b = -u₀ := by
      rw [hb_norm]
      simp [b]
    rw [hub, mobiusMap_zero_left, OneMemClass.coe_one, one_apply_eq_self, map_neg, map_neg,
      neg_inj, hVw] at h2
    change w = -u at h2
    have h10 : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
        _ = ⟪-u, w⟫_ℂ := by rw [← h2]
        _ = 0 := by rw [inner_neg_left, huw, neg_zero]
    exact one_ne_zero h10
  · push Not at hex
    let ω : ℂ := ⟪u₀, u⟫_ℂ
    have hu_eq : u = ω • u₀ := by
      let y : H := u - ω • u₀
      have huy : ⟪u, (U : H →L[ℂ] H) y⟫_ℂ = 0 := by
        dsimp only [u]
        rw [unitary_inner_apply]
        simp only [y, ω, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀]
        simp
      have hUy0 : (U : H →L[ℂ] H) y = 0 := by
        by_contra hne
        let w : H := ((‖(U : H →L[ℂ] H) y‖ : ℂ)⁻¹) • (U : H →L[ℂ] H) y
        have hw : ‖w‖ = 1 := by
          simp only [w, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
        have huw : ⟪u, w⟫_ℂ = 0 := by
          simp only [w, inner_smul_right, huy, mul_zero]
        exact hex w hw huw
      have hy0 : y = 0 := norm_eq_zero.mp (by rw [← unitary_norm_apply U y, hUy0, norm_zero])
      exact sub_eq_zero.mp hy0
    have hω_norm : ‖ω‖ = 1 := by
      have h1 : ‖ω • u₀‖ = 1 := by rw [← hu_eq, hu]
      rwa [norm_smul, hu₀, mul_one] at h1
    let b : H := (1 / 2 : ℂ) • u₀
    have hb_norm : ‖b‖ = 1 / 2 := by
      simp only [b, norm_smul, hu₀, mul_one]
      norm_num
    have hb : b ∈ ball (0 : H) 1 := by rw [mem_ball_zero_iff, hb_norm]; norm_num
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm]; norm_num)
    let c₁ : ℂ := 1 + (1 / 2 : ℂ) * Complex.I
    let c₂ : ℂ := 1 - (1 / 2 : ℂ) * Complex.I
    have hc_norm : ‖c₁‖ = ‖c₂‖ := by
      have hsq : Complex.normSq c₁ = Complex.normSq c₂ := by
        simp [c₁, c₂, Complex.normSq_apply]
      have hn : ‖c₁‖ ^ 2 = ‖c₂‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
      nlinarith [norm_nonneg c₁, norm_nonneg c₂]
    have hc₂_ne : c₂ ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [c₂] at him
    let ζ : ℂ := -ω * (c₁ / c₂)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_mul, norm_neg, hω_norm, one_mul, norm_div, hc_norm]
      exact div_self (norm_ne_zero_iff.mpr hc₂_ne)
    let V : unitary (H →L[ℂ] H) := unitarySmulId ζ hζ_norm
    let z : WithLp 2 (H × ℂ) := ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (u₀, Complex.I)
    have hz_norm : ‖z‖ = 1 := by
      have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hpair : ‖WithLp.toLp 2 (u₀, Complex.I)‖ ^ 2 = 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [hu₀]
        norm_num
      have hpair_n : ‖WithLp.toLp 2 (u₀, Complex.I)‖ = Real.sqrt 2 := by
        rw [← hpair, Real.sqrt_sq (norm_nonneg _)]
      simp only [z, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h2_pos), hpair_n]
      exact inv_mul_cancel₀ h2_pos.ne'
    have hMz_norm : ‖blockOp (0 : H) U z‖ = 1 := by rw [blockOp_zero_norm_apply, hz_norm]
    have hu₀_mem : u₀ ∈ ℂ ∙ b := mem_span_singleton_of_eq_smul (2 : ℂ) (by simp [b])
    have hpl : projLine b u₀ = u₀ := projLine_eq_self_of_mem_span hu₀_mem
    have hpo : projOrth b u₀ = 0 := by simp [projOrth_apply, hpl]
    have horth : ⟪blockOp (0 : H) U z, blockOp b V z⟫_ℂ = 0 := by
      have hMz : blockOp (0 : H) U z =
          ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (ω • u₀, Complex.I) := by
        rw [map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp [blockOp_apply, u, hu_eq]
      have hNz : blockOp b V z =
          ((Real.sqrt 2 : ℂ)⁻¹) •
            WithLp.toLp 2 ((ζ * c₂) • u₀, -(1 / 2 : ℂ) + Complex.I) := by
        rw [map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · dsimp only [V]
          simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, hpl, hpo, smul_zero,
            add_zero, unitarySmulId_apply, b, c₂]
          module
        · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, b, inner_smul_left,
            inner_self_eq_norm_sq_to_K, hu₀, map_div₀, map_one, map_ofNat]
          norm_num
      rw [hMz, hNz, inner_smul_left, inner_smul_right]
      have hω_conj : starRingEnd ℂ ω * ζ * c₂ = -c₁ := by
        dsimp only [ζ]
        have hmul : starRingEnd ℂ ω * (-ω) = -1 := by
          have h1 : starRingEnd ℂ ω * ω = 1 := by
            rw [Complex.conj_mul', hω_norm]
            simp
          linear_combination -h1
        calc
          starRingEnd ℂ ω * (-ω * (c₁ / c₂)) * c₂
            = (starRingEnd ℂ ω * (-ω)) * ((c₁ / c₂) * c₂) := by ring
          _ = (-1) * c₁ := by rw [hmul, div_mul_cancel₀ _ hc₂_ne]
          _ = -c₁ := by ring
      have hinner_pair : ⟪WithLp.toLp 2 (ω • u₀, Complex.I),
          WithLp.toLp 2 ((ζ * c₂) • u₀, -(1 / 2 : ℂ) + Complex.I)⟫_ℂ = 0 := by
        rw [WithLp.prod_inner_apply]
        simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀,
          RCLike.inner_apply, Complex.conj_I]
        push_cast
        rw [show ζ * c₂ * (starRingEnd ℂ ω * 1 ^ 2) = starRingEnd ℂ ω * ζ * c₂ by ring, hω_conj]
        dsimp only [c₁]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hinner_pair, mul_zero, mul_zero]
    have h1 : BirkhoffOrth (blockOp (0 : H) U) (blockOp b V) :=
      birkhoffOrth_of_unitary_inner_eq_zero hM0_norm hz_norm hMz_norm horth
    have h2 : BirkhoffOrth (blockOp b V) (blockOp (0 : H) U) :=
      (isLeftSymmetricInM_iff.mp hleft).2 (blockOp b V) (blockOp_mem_autBlockSet hb V) h1
    rw [birkhoffOrth_blockOp_iff_unitary hb hb0 (mem_ball_self zero_lt_one) V U] at h2
    have hub : -((‖b‖ : ℂ)⁻¹) • b = -u₀ := by
      rw [hb_norm]
      simp [b]
    rw [hub, mobiusMap_zero_left, OneMemClass.coe_one, one_apply_eq_self, map_neg, map_neg,
      neg_inj] at h2
    have hcoeff_eq : ζ • u₀ = (-ω) • u₀ := by
      dsimp only [V] at h2
      rw [unitarySmulId_apply] at h2
      change ζ • u₀ = -u at h2
      rw [hu_eq] at h2
      rw [h2, neg_smul]
    have hζ_eq : ζ = -ω := smul_left_injective ℂ (by intro h0; simp [h0] at hu₀) hcoeff_eq
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
    have hc_eq : c₁ = c₂ := by
      have hmul : -ω * c₁ = -ω * c₂ := by
        have h := congrArg (fun x ↦ x * c₂) hζ_eq
        dsimp only [ζ] at h
        rw [mul_assoc, div_mul_cancel₀ _ hc₂_ne] at h
        exact h
      exact mul_left_cancel₀ (neg_ne_zero.mpr hω_ne) hmul
    have him := congrArg Complex.im hc_eq
    simp [c₁, c₂] at him
    linarith

end SymmetryInMHelpers

section SymmetryInMLeftTheorem

/-- **Theorem 1.3 (Part 1)**: On a nontrivial complex Hilbert space
$\mathcal{H}$, no element of $M(\mathcal{H})$ is left-symmetric in $M(\mathcal{H})$. -/
theorem not_isLeftSymmetricInM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : M ∈ autBlockSet H) :
    ¬ IsLeftSymmetricInM M := by
  rw [mem_autBlockSet_iff] at hM
  rcases hM with ⟨a, ha, U, rfl⟩
  by_cases ha0 : a = 0
  · subst ha0
    exact not_isLeftSymmetricInM_zero U
  · exact not_isLeftSymmetricInM_of_ne_zero ha ha0 U

end SymmetryInMLeftTheorem

section SymmetryInMRightHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma birkhoffOrth_blockOp_zero_symm
    (U V : unitary (H →L[ℂ] H))
    (h : BirkhoffOrth (blockOp (0 : H) V) (blockOp (0 : H) U)) :
    BirkhoffOrth (blockOp (0 : H) U) (blockOp (0 : H) V) := by
  have hV_norm : ‖blockOp (0 : H) V‖ = 1 := by simp [norm_blockOp]
  have hU_norm : ‖blockOp (0 : H) U‖ = 1 := by simp [norm_blockOp]
  have hV_ne : blockOp (0 : H) V ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hV_norm; exact zero_ne_one hV_norm
  have hU_ne : blockOp (0 : H) U ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hU_norm; exact zero_ne_one hU_norm
  rw [birkhoffOrth_iff_exists_normingSeq_of_ne_zero hV_ne] at h
  rw [birkhoffOrth_iff_exists_normingSeq_of_ne_zero hU_ne]
  rcases h with ⟨x, hx, hinner⟩
  rw [isNormingSeq_iff] at hx
  refine ⟨x, ?_, ?_⟩
  · rw [isNormingSeq_iff]
    refine ⟨hx.1, ?_⟩
    have hconst : (fun n ↦ ‖blockOp (0 : H) U (x n)‖) = fun _ ↦ ‖blockOp (0 : H) U‖ := by
      ext n
      rw [blockOp_zero_norm_apply, hx.1 n, hU_norm]
    rw [hconst]
    exact tendsto_const_nhds
  · have hconj : (fun n ↦ ⟪blockOp (0 : H) U (x n), blockOp (0 : H) V (x n)⟫_ℂ) =
        fun n ↦ starRingEnd ℂ ⟪blockOp (0 : H) V (x n), blockOp (0 : H) U (x n)⟫_ℂ := by
      ext n; exact (inner_conj_symm _ _).symm
    rw [hconj]
    have hconj' := (Complex.continuous_conj.tendsto 0).comp hinner
    simp only [Function.comp_def, map_zero] at hconj'
    exact hconj'

private lemma isRightSymmetricInM_zero (U : unitary (H →L[ℂ] H)) :
    IsRightSymmetricInM (blockOp (0 : H) U) := by
  rw [isRightSymmetricInM_iff]
  refine ⟨blockOp_mem_autBlockSet (mem_ball_self zero_lt_one) U, fun N hN horth ↦ ?_⟩
  rw [mem_autBlockSet_iff] at hN
  rcases hN with ⟨b, hb, V, rfl⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact birkhoffOrth_blockOp_zero_symm U V horth
  · rw [birkhoffOrth_blockOp_iff_unitary hb hb0 (mem_ball_self zero_lt_one) V U,
      neg_smul_inv_norm_eq_neg_unitDir b, mobiusMap_zero_left, OneMemClass.coe_one,
      one_apply_eq_self] at horth
    have horth' : (U : H →L[ℂ] H) (-unitDir b) = -((V : H →L[ℂ] H) (-unitDir b)) := by
      exact neg_eq_iff_eq_neg.mp horth.symm
    let w : WithLp 2 (H × ℂ) := ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (-unitDir b, (1 : ℂ))
    have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hw_norm : ‖w‖ = 1 := by
      have hpair : ‖WithLp.toLp 2 (-unitDir b, (1 : ℂ))‖ ^ 2 = 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [norm_unitDir hb0]
        norm_num
      have hpair_n : ‖WithLp.toLp 2 (-unitDir b, (1 : ℂ))‖ = Real.sqrt 2 := by
        rw [← hpair, Real.sqrt_sq (norm_nonneg _)]
      simp only [w, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h2_pos), hpair_n]
      exact inv_mul_cancel₀ h2_pos.ne'
    have hM_norm : ‖blockOp (0 : H) U‖ = 1 := by simp [norm_blockOp]
    have hMw_norm : ‖blockOp (0 : H) U w‖ = 1 := by rw [blockOp_zero_norm_apply, hw_norm]
    have hinner : ⟪blockOp (0 : H) U w, blockOp b V w⟫_ℂ = 0 := by
      have hMw : blockOp (0 : H) U w =
          ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (-((V : H →L[ℂ] H) (-unitDir b)), (1 : ℂ)) := by
        rw [map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp [blockOp_apply, horth']
      have hneg_mem : -unitDir b ∈ ℂ ∙ b :=
        mem_span_singleton_of_eq_smul (-((‖b‖ : ℂ)⁻¹)) (by simp [unitDir, neg_smul])
      have hpl : projLine b (-unitDir b) = -unitDir b := projLine_eq_self_of_mem_span hneg_mem
      have hpo : projOrth b (-unitDir b) = 0 := by simp [projOrth_apply, hpl]
      have hNw : blockOp b V w =
          ((Real.sqrt 2 : ℂ)⁻¹) •
            WithLp.toLp 2 (((1 + ‖b‖ : ℂ)) • ((V : H →L[ℂ] H) (-unitDir b)),
              (1 + ‖b‖ : ℂ)) := by
        rw [map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, hpl, hpo, smul_zero,
            add_zero, one_smul]
          have hvec : -unitDir b - b = (1 + (‖b‖ : ℂ)) • (-unitDir b) := by
            simp only [unitDir, smul_neg, smul_smul]
            have hnbC : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
            calc
              -((‖b‖ : ℂ)⁻¹ • b) - b = (-((‖b‖ : ℂ)⁻¹) - 1) • b := by module
              _ = (-((1 + (‖b‖ : ℂ)) * (‖b‖ : ℂ)⁻¹)) • b := by
                  congr 1
                  field_simp
                  ring
              _ = -(((1 + (‖b‖ : ℂ)) * (‖b‖ : ℂ)⁻¹) • b) := by rw [neg_smul]
          rw [← map_sub, hvec, map_smul]
        · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, unitDir,
            inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
            RCLike.ofReal_eq_complex_ofReal]
          have hnbC : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
          field_simp
          ring
      rw [hMw, hNw, inner_smul_left, inner_smul_right]
      have hinner_pair :
          ⟪WithLp.toLp 2 (-((V : H →L[ℂ] H) (-unitDir b)), (1 : ℂ)),
            WithLp.toLp 2 (((1 + ‖b‖ : ℂ)) • ((V : H →L[ℂ] H) (-unitDir b)),
              (1 + ‖b‖ : ℂ))⟫_ℂ = 0 := by
        rw [WithLp.prod_inner_apply]
        simp only [inner_neg_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, unitary_norm_apply, norm_neg, norm_unitDir hb0,
          RCLike.inner_apply, map_one]
        ring
      rw [hinner_pair, mul_zero, mul_zero]
    exact birkhoffOrth_of_unitary_inner_eq_zero hM_norm hw_norm hMw_norm hinner

private lemma not_isRightSymmetricInM_of_ne_zero {a : H}
    (ha : a ∈ ball (0 : H) 1) (ha0 : a ≠ 0) (U : unitary (H →L[ℂ] H)) :
    ¬ IsRightSymmetricInM (blockOp a U) := by
  intro hright
  let u_a : H := unitDir a
  have hu_a : ‖u_a‖ = 1 := norm_unitDir ha0
  let u : H := (U : H →L[ℂ] H) u_a
  have hu : ‖u‖ = 1 := by rw [unitary_norm_apply, hu_a]
  by_cases hex : ∃ w : H, ‖w‖ = 1 ∧ ⟪u, w⟫_ℂ = 0
  · rcases hex with ⟨w, hw, huw⟩
    obtain ⟨V, hVw⟩ := exists_unitary_apply_eq hw hu_a
    have hV_norm : ‖blockOp (0 : H) V‖ = 1 := by simp [norm_blockOp]
    let x₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (u_a, (0 : ℂ))
    have hx₀_norm : ‖x₀‖ = 1 := by
      have hsq : ‖x₀‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [x₀, hu_a]
      nlinarith [norm_nonneg x₀]
    have hVx₀_norm : ‖blockOp (0 : H) V x₀‖ = 1 := by rw [blockOp_zero_norm_apply, hx₀_norm]
    have hu_a_mem : u_a ∈ ℂ ∙ a := mem_span_singleton_of_eq_smul ((‖a‖ : ℂ)⁻¹) rfl
    have hpl : projLine a u_a = u_a := projLine_eq_self_of_mem_span hu_a_mem
    have hpo : projOrth a u_a = 0 := by simp [projOrth_apply, hpl]
    have horth : ⟪blockOp (0 : H) V x₀, blockOp a U x₀⟫_ℂ = 0 := by
      have hVx₀ : blockOp (0 : H) V x₀ = WithLp.toLp 2 (w, (0 : ℂ)) := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp [x₀, blockOp_apply, hVw]
      have hUx₀ : blockOp a U x₀ = WithLp.toLp 2 (u, -⟪a, u_a⟫_ℂ) := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp [x₀, u, blockOp_apply, hpl, hpo]
      rw [hVx₀, hUx₀, WithLp.prod_inner_apply]
      simp only [RCLike.inner_apply, map_zero, mul_zero, add_zero]
      rw [← inner_conj_symm, huw, map_zero]
    have h1 : BirkhoffOrth (blockOp (0 : H) V) (blockOp a U) :=
      birkhoffOrth_of_unitary_inner_eq_zero hV_norm hx₀_norm hVx₀_norm horth
    have h2 : BirkhoffOrth (blockOp a U) (blockOp (0 : H) V) :=
      (isRightSymmetricInM_iff.mp hright).2 (blockOp (0 : H) V)
        (blockOp_mem_autBlockSet (mem_ball_self zero_lt_one) V) h1
    rw [birkhoffOrth_blockOp_iff_unitary ha ha0 (mem_ball_self zero_lt_one) U V,
      neg_smul_inv_norm_eq_neg_unitDir a, mobiusMap_zero_left, OneMemClass.coe_one,
      one_apply_eq_self, map_neg, map_neg, neg_inj] at h2
    change u = -((V : H →L[ℂ] H) u_a) at h2
    rw [hVw] at h2
    have h10 : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
        _ = -⟪-w, w⟫_ℂ := by rw [inner_neg_left, neg_neg]
        _ = -⟪u, w⟫_ℂ := by rw [← h2]
        _ = 0 := by rw [huw, neg_zero]
    exact one_ne_zero h10
  · push Not at hex
    have hspan_all : ∀ x : H, x = ⟪u_a, x⟫_ℂ • u_a := by
      intro x
      let y : H := x - ⟪u_a, x⟫_ℂ • u_a
      have huy : ⟪u, (U : H →L[ℂ] H) y⟫_ℂ = 0 := by
        dsimp only [u]
        rw [unitary_inner_apply]
        simp only [y, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_a]
        simp
      have hUy0 : (U : H →L[ℂ] H) y = 0 := by
        by_contra hne
        let w : H := ((‖(U : H →L[ℂ] H) y‖ : ℂ)⁻¹) • (U : H →L[ℂ] H) y
        have hw : ‖w‖ = 1 := by
          simp only [w, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
        exact hex w hw (by simp [w, inner_smul_right, huy])
      have hy0 : y = 0 := norm_eq_zero.mp (by rw [← unitary_norm_apply U y, hUy0, norm_zero])
      exact sub_eq_zero.mp hy0
    have hpl_all : ∀ {c : H}, c ≠ 0 → ∀ x : H, projLine c x = x := by
      intro c hc0 x
      have hx_mem : x ∈ ℂ ∙ c := by
        rw [Submodule.mem_span_singleton]
        refine ⟨⟪u_a, x⟫_ℂ * (⟪u_a, c⟫_ℂ)⁻¹, ?_⟩
        have hc_coeff : ⟪u_a, c⟫_ℂ ≠ 0 := by
          intro h0
          apply hc0
          rw [hspan_all c, h0, zero_smul]
        calc
          (⟪u_a, x⟫_ℂ * (⟪u_a, c⟫_ℂ)⁻¹) • c
            = (⟪u_a, x⟫_ℂ * (⟪u_a, c⟫_ℂ)⁻¹) • (⟪u_a, c⟫_ℂ • u_a) := by rw [← hspan_all c]
          _ = ⟪u_a, x⟫_ℂ • u_a := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc_coeff, mul_one]
          _ = x := (hspan_all x).symm
      exact projLine_eq_self_of_mem_span hx_mem
    have hpo_all : ∀ {c : H}, c ≠ 0 → ∀ x : H, projOrth c x = 0 := by
      intro c hc0 x
      simp [projOrth_apply, hpl_all hc0 x]
    let ω : ℂ := ⟪u_a, u⟫_ℂ
    have hu_eq : u = ω • u_a := hspan_all u
    have hω_norm : ‖ω‖ = 1 := by
      have h1 : ‖ω • u_a‖ = 1 := by rw [← hu_eq, hu]
      rwa [norm_smul, hu_a, mul_one] at h1
    let ρ : ℝ := if ‖a‖ = 1 / 2 then 1 / 4 else 1 / 2
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; split_ifs <;> norm_num
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; split_ifs <;> norm_num
    have hρ_ne : ρ ≠ ‖a‖ := by
      dsimp only [ρ]
      split_ifs with hhalf
      · linarith
      · exact Ne.symm hhalf
    let ζ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
    have hζ_norm : ‖ζ‖ = 1 := by
      have hnsq : Complex.normSq ζ = 1 := by
        simp only [ζ, Complex.normSq_apply]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        calc
          1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2)
            = 2 * (1 / (Real.sqrt 2 * Real.sqrt 2)) := by ring
          _ = 1 := by rw [h2]; norm_num
      have hsq : ‖ζ‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
      nlinarith [norm_nonneg ζ]
    have hζ_sq_ne_one : ζ ^ 2 ≠ 1 := by
      intro h1
      have him := congrArg Complex.im h1
      simp only [ζ, sq, Complex.mul_im, Complex.one_im] at him
      have hpos : 0 < 1 / Real.sqrt 2 * (1 / Real.sqrt 2) +
          1 / Real.sqrt 2 * (1 / Real.sqrt 2) := by positivity
      linarith
    let b : H := (((ρ / ‖a‖ : ℝ) : ℂ) * ζ) • a
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    have hb_norm : ‖b‖ = ρ := by
      simp only [b, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (le_of_lt hρ_pos) (norm_nonneg a)), hζ_norm, mul_one]
      exact div_mul_cancel₀ ρ hna
    have hb : b ∈ ball (0 : H) 1 := by rw [mem_ball_zero_iff, hb_norm]; exact hρ_lt1
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm]; exact hρ_pos.ne')
    let u_b : H := unitDir b
    have hub_eq : u_b = ζ • u_a := by
      simp only [u_b, u_a, unitDir, b, hb_norm, smul_smul]
      congr 1
      have hnaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
      have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
      push_cast
      field_simp
    let r : ℂ := (‖a‖ : ℂ)
    let s : ℂ := (‖b‖ : ℂ)
    have ha_eq : a = r • u_a := by
      simp only [r, u_a, unitDir, smul_smul]
      have hnaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
      rw [mul_inv_cancel₀ hnaC, one_smul]
    have hb_eq : b = (s * ζ) • u_a := by
      have hnbC : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
      have h1 : b = s • u_b := by
        simp only [s, u_b, unitDir, smul_smul]
        rw [mul_inv_cancel₀ hnbC, one_smul]
      rw [h1, hub_eq, smul_smul]
    have hr_conj : starRingEnd ℂ r = r := Complex.conj_ofReal _
    have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
    have hinner_ab : ⟪a, -u_b⟫_ℂ = -(r * ζ) := by
      rw [ha_eq, hub_eq]
      simp only [inner_neg_right, inner_smul_left, inner_smul_right, hr_conj,
        inner_self_eq_norm_sq_to_K, hu_a]
      push_cast
      ring
    have hinner_ba : ⟪b, -u_a⟫_ℂ = -(s * starRingEnd ℂ ζ) := by
      rw [hb_eq]
      simp only [inner_neg_right, inner_smul_left, map_mul, hs_conj,
        inner_self_eq_norm_sq_to_K, hu_a]
      push_cast
      ring
    have hden1_ne : 1 + r * ζ ≠ 0 := by
      have h := one_sub_inner_ne_zero ha (by rw [norm_neg, norm_unitDir hb0])
      change 1 - ⟪a, -u_b⟫_ℂ ≠ 0 at h
      rwa [hinner_ab, sub_neg_eq_add] at h
    have hden2_ne : 1 + s * starRingEnd ℂ ζ ≠ 0 := by
      have h := one_sub_inner_ne_zero hb (by rw [norm_neg, hu_a])
      rwa [hinner_ba, sub_neg_eq_add] at h
    let q₁ : ℂ := -(ζ + r) / (1 + r * ζ)
    let q₂ : ℂ := -(1 + s * ζ) / (1 + s * starRingEnd ℂ ζ)
    have hmob1 : mobiusMap a 1 (-u_b) = q₁ • u_a := by
      have hden : 1 - ⟪a, -u_b⟫_ℂ = 1 + r * ζ := by rw [hinner_ab, sub_neg_eq_add]
      rw [mobiusMap_def, hden, hpl_all ha0, hpo_all ha0]
      simp only [OneMemClass.coe_one, one_apply_eq_self, smul_zero, add_zero, hub_eq, ha_eq]
      rw [← neg_smul, ← sub_smul, smul_smul]
      congr 1
      dsimp only [q₁]
      ring
    have hmob2 : mobiusMap b 1 (-u_a) = q₂ • u_a := by
      have hden : 1 - ⟪b, -u_a⟫_ℂ = 1 + s * starRingEnd ℂ ζ := by rw [hinner_ba, sub_neg_eq_add]
      rw [mobiusMap_def, hden, hpl_all hb0, hpo_all hb0]
      simp only [OneMemClass.coe_one, one_apply_eq_self, smul_zero, add_zero, hb_eq]
      rw [← neg_one_smul ℂ u_a, ← sub_smul, smul_smul]
      congr 1
      dsimp only [q₂]
      ring
    have hq₁_norm : ‖q₁‖ = 1 := by
      have h := mobiusMap_norm_eq_one ha 1 (by rw [norm_neg, norm_unitDir hb0])
      change ‖mobiusMap a 1 (-u_b)‖ = 1 at h
      rwa [hmob1, norm_smul, hu_a, mul_one] at h
    let η : ℂ := ω * q₁ * starRingEnd ℂ ζ
    have hη_norm : ‖η‖ = 1 := by
      simp only [η, norm_mul, hω_norm, hq₁_norm, Complex.norm_conj, hζ_norm, mul_one]
    let V : unitary (H →L[ℂ] H) := unitarySmulId η hη_norm
    have hηζ : η * ζ = ω * q₁ := by
      dsimp only [η]
      have hζ1 : starRingEnd ℂ ζ * ζ = 1 := by
        rw [Complex.conj_mul', hζ_norm]
        simp
      calc
        (ω * q₁ * starRingEnd ℂ ζ) * ζ = (ω * q₁) * (starRingEnd ℂ ζ * ζ) := by ring
        _ = ω * q₁ := by rw [hζ1, mul_one]
    have h1 : BirkhoffOrth (blockOp b V) (blockOp a U) := by
      rw [birkhoffOrth_blockOp_iff_unitary hb hb0 ha V U, neg_smul_inv_norm_eq_neg_unitDir b]
      change (V : H →L[ℂ] H) (-u_b) = -((U : H →L[ℂ] H) (mobiusMap a 1 (-u_b)))
      rw [hmob1, map_neg, map_smul]
      dsimp only [V]
      simp only [unitarySmulId_apply, hub_eq, map_smul, smul_smul]
      change -((ζ * η) • u_a) = -(q₁ • u)
      rw [mul_comm ζ η, hηζ, hu_eq, smul_smul, mul_comm q₁ ω]
    have h2 : BirkhoffOrth (blockOp a U) (blockOp b V) :=
      (isRightSymmetricInM_iff.mp hright).2 (blockOp b V) (blockOp_mem_autBlockSet hb V) h1
    rw [birkhoffOrth_blockOp_iff_unitary ha ha0 hb U V, neg_smul_inv_norm_eq_neg_unitDir a] at h2
    change (U : H →L[ℂ] H) (-u_a) = -((V : H →L[ℂ] H) (mobiusMap b 1 (-u_a))) at h2
    rw [hmob2, map_neg, map_smul] at h2
    dsimp only [V] at h2
    simp only [unitarySmulId_apply, smul_smul] at h2
    have hcoeff2 : -u = -((η * q₂) • u_a) := by
      change -u = -((q₂ * η) • u_a) at h2
      rwa [mul_comm q₂ η] at h2
    rw [hu_eq, ← neg_smul, ← neg_smul] at hcoeff2
    have hω_eq : ω = η * q₂ :=
      neg_inj.mp (smul_left_injective ℂ (by intro h0; simp [h0] at hu_a) hcoeff2)
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
    have hq_prod : q₁ * q₂ = ζ := by
      have h' : ω * ζ = ω * (q₁ * q₂) := by
        calc
          ω * ζ = (η * q₂) * ζ := by rw [← hω_eq]
          _ = (η * ζ) * q₂ := by ring
          _ = (ω * q₁) * q₂ := by rw [hηζ]
          _ = ω * (q₁ * q₂) := by ring
      exact (mul_left_cancel₀ hω_ne h').symm
    have hq_expand : q₁ * q₂ = ((ζ + r) * (1 + s * ζ)) /
        ((1 + r * ζ) * (1 + s * starRingEnd ℂ ζ)) := by
      dsimp only [q₁, q₂]
      rw [div_mul_div_comm, neg_mul_neg]
    rw [hq_expand] at hq_prod
    have hcross : (ζ + r) * (1 + s * ζ) = ζ * ((1 + r * ζ) * (1 + s * starRingEnd ℂ ζ)) :=
      (div_eq_iff (mul_ne_zero hden1_ne hden2_ne)).mp hq_prod
    have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
      rw [mul_comm, Complex.conj_mul', hζ_norm]
      simp
    have hrhs_simpl : ζ * ((1 + r * ζ) * (1 + s * starRingEnd ℂ ζ)) = (ζ + s) * (1 + r * ζ) := by
      calc
        ζ * ((1 + r * ζ) * (1 + s * starRingEnd ℂ ζ))
          = (ζ + s * (ζ * starRingEnd ℂ ζ)) * (1 + r * ζ) := by ring
        _ = (ζ + s) * (1 + r * ζ) := by rw [hζ_conj, mul_one]
    rw [hrhs_simpl] at hcross
    have hpoly : (r - s) * (ζ ^ 2 - 1) = 0 := by
      linear_combination -hcross
    rcases mul_eq_zero.mp hpoly with hrs | hζ1
    · apply hρ_ne
      have hrsR : ‖a‖ = ‖b‖ := Complex.ofReal_injective (sub_eq_zero.mp hrs)
      rw [hb_norm] at hrsR
      exact hrsR.symm
    · exact hζ_sq_ne_one (sub_eq_zero.mp hζ1)

end SymmetryInMRightHelpers

section SymmetryInMRightTheorems

/-- **Theorem 1.3 (Part 2)**: On a complex Hilbert space $\mathcal{H}$,
an element of $M(\mathcal{H})$ is right-symmetric in $M(\mathcal{H})$ if and only if it is a
pure rotation. -/
theorem isRightSymmetricInM_iff_isPureRotation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : M ∈ autBlockSet H) :
    IsRightSymmetricInM M ↔ IsPureRotation M := by
  constructor
  · intro hright
    by_contra hrot
    rw [mem_autBlockSet_iff] at hM
    rcases hM with ⟨a, ha, U, rfl⟩
    have ha0 : a ≠ 0 := by
      intro h0
      exact hrot ((isPureRotation_blockOp_iff ha U).mpr h0)
    exact not_isRightSymmetricInM_of_ne_zero ha ha0 U hright
  · rw [isPureRotation_iff]
    rintro ⟨U, rfl⟩
    exact isRightSymmetricInM_zero U

/-- **Counterexample to Theorem 1.3 and Corollary 4.2 when $\mathcal{H} = \{0\}$**: When
$\mathcal{H}$ is subsingleton, every $M \in M(\mathcal{H})$ is a pure rotation and is
symmetric in $M(\mathcal{H})$. -/
theorem subsingleton_isSymmetricInM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Subsingleton H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : M ∈ autBlockSet H) :
    IsSymmetricInM M := by
  rw [mem_autBlockSet_iff] at hM
  rcases hM with ⟨a, _, U, rfl⟩
  have ha0 : a = 0 := Subsingleton.elim a 0
  subst ha0
  rw [isSymmetricInM_iff]
  refine ⟨?_, isRightSymmetricInM_zero U⟩
  rw [isLeftSymmetricInM_iff]
  refine ⟨blockOp_mem_autBlockSet (mem_ball_self zero_lt_one) U, fun N hN horth ↦ ?_⟩
  rw [mem_autBlockSet_iff] at hN
  rcases hN with ⟨b, _, V, rfl⟩
  have hb0 : b = 0 := Subsingleton.elim b 0
  subst hb0
  exact birkhoffOrth_blockOp_zero_symm V U horth

/-- **Corollary 4.2**: On a nontrivial complex Hilbert space $\mathcal{H}$, $M(\mathcal{H})$
contains no symmetric points. -/
theorem not_isSymmetricInM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : M ∈ autBlockSet H) :
    ¬ IsSymmetricInM M :=
  fun hsym ↦ not_isLeftSymmetricInM hM (isSymmetricInM_iff.mp hsym).1

end SymmetryInMRightTheorems

section AutGroupAndRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The group $\mathrm{Aut}(B)$ of Möbius automorphisms $\phi_{a, U}$ of the open unit ball
$B \subset \mathcal{H}$, parametrized by $(a, U) \in B \times \mathcal{U}(\mathcal{H})$ and
realized faithfully as $M(\mathcal{H}) \subset \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$. -/
@[ext]
structure BallAut where
  /-- The base point $a \in B$ in the Möbius parametrization $\phi_{a, U}$. -/
  param : ball (0 : H) 1
  /-- The unitary factor $U \in \mathcal{U}(\mathcal{H})$ in $\phi_{a, U}$. -/
  unitaryFactor : unitary (H →L[ℂ] H)

/-- Evaluation of $\phi_{a, U} \in \mathrm{Aut}(B)$ on $z \in \mathcal{H}$. -/
@[expose] noncomputable def BallAut.toFun (φ : BallAut H) (z : H) : H :=
  mobiusMap φ.param.1 φ.unitaryFactor z

noncomputable instance instCoeFunBallAut : CoeFun (BallAut H) (fun _ ↦ H → H) where
  coe := BallAut.toFun

@[simp]
theorem BallAut.coe_apply (φ : BallAut H) (z : H) :
    φ z = mobiusMap φ.param.1 φ.unitaryFactor z := rfl

/-- The block operator matrix $M_{\phi_{a, U}} \in M(\mathcal{H})$ associated to
$\phi_{a, U} \in \mathrm{Aut}(B)$. -/
@[expose] noncomputable def BallAut.toBlockOp (φ : BallAut H) :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  blockOp φ.param.1 φ.unitaryFactor

theorem BallAut.toBlockOp_def (φ : BallAut H) :
    φ.toBlockOp = blockOp φ.param.1 φ.unitaryFactor := rfl

theorem BallAut.toBlockOp_mem_autBlockSet (φ : BallAut H) :
    φ.toBlockOp ∈ autBlockSet H :=
  blockOp_mem_autBlockSet φ.param.2 φ.unitaryFactor

theorem BallAut.toBlockOp_injective :
    Function.Injective (BallAut.toBlockOp (H := H)) := by
  intro φ ψ h
  have hp : (φ.param, φ.unitaryFactor) = (ψ.param, ψ.unitaryFactor) := blockOp_injective h
  exact BallAut.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

theorem BallAut.ext_of_mobiusMap {φ ψ : BallAut H}
    (h : ∀ z ∈ ball (0 : H) 1, φ z = ψ z) : φ = ψ := by
  have hzψ := h ψ.param.1 ψ.param.2
  simp only [BallAut.coe_apply, mobiusMap_self] at hzψ
  have ha_eq : ψ.param.1 = φ.param.1 :=
    (mobiusMap_eq_zero_iff φ.param.2 φ.unitaryFactor
      (le_of_lt (mem_ball_zero_iff.mp ψ.param.2))).mp hzψ
  have hU_eq : φ.unitaryFactor = ψ.unitaryFactor := by
    apply Subtype.ext
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp
    · let r : ℂ := ((2 * ‖x‖ : ℝ) : ℂ)⁻¹
      have hr_ne : r ≠ 0 := by
        refine inv_ne_zero ?_
        exact_mod_cast (by positivity : (2 : ℝ) * ‖x‖ ≠ 0)
      let w : H := r • x
      have hw : w ∈ ball (0 : H) 1 := by
        rw [mem_ball_zero_iff]
        simp only [w, r, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖x‖)]
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [inv_mul_eq_div, div_lt_one (by positivity)]
        linarith
      have hnegφ : -φ.param.1 ∈ ball (0 : H) 1 := by
        rw [mem_ball_zero_iff, norm_neg]
        exact mem_ball_zero_iff.mp φ.param.2
      let z : H := mobiusMap (-φ.param.1) 1 w
      have hz : z ∈ ball (0 : H) 1 := mobiusMap_mem_ball hnegφ 1 hw
      have hmz := h z hz
      simp only [BallAut.coe_apply] at hmz
      rw [← ha_eq, mobiusMap_unitary_left ψ.param.1 φ.unitaryFactor z,
        mobiusMap_unitary_left ψ.param.1 ψ.unitaryFactor z] at hmz
      dsimp only [z] at hmz
      rw [← ha_eq,
        mobiusMap_inv_right ψ.param.2 (le_of_lt (mem_ball_zero_iff.mp hw))] at hmz
      exact smul_right_injective H hr_ne (by simpa [w] using hmz)
  exact BallAut.ext (Subtype.ext ha_eq.symm) hU_eq

noncomputable instance instOneBallAut : One (BallAut H) where
  one := ⟨⟨0, mem_ball_self zero_lt_one⟩, 1⟩

noncomputable instance instMulBallAut : Mul (BallAut H) where
  mul φ ψ :=
    ⟨⟨autCompParam ψ.param.1 ψ.unitaryFactor φ.param.1,
      autCompParam_mem_ball φ.param.2 ψ.param.2 ψ.unitaryFactor⟩,
     autCompUnitary φ.param.2 ψ.param.2 φ.unitaryFactor ψ.unitaryFactor⟩

noncomputable instance instInvBallAut : Inv (BallAut H) where
  inv φ :=
    ⟨⟨-((φ.unitaryFactor : H →L[ℂ] H) φ.param.1), by
      rw [mem_ball_zero_iff, norm_neg, unitary_norm_apply]
      exact mem_ball_zero_iff.mp φ.param.2⟩,
     star φ.unitaryFactor⟩

noncomputable instance instGroupBallAut : Group (BallAut H) where
  mul_assoc φ ψ χ := by
    refine BallAut.ext_of_mobiusMap fun z hz ↦ ?_
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hz)
    have hχz := mobiusMap_mem_ball χ.param.2 χ.unitaryFactor hz
    have hχz1 : ‖mobiusMap χ.param.1 χ.unitaryFactor z‖ ≤ 1 :=
      le_of_lt (mem_ball_zero_iff.mp hχz)
    simp only [BallAut.coe_apply]
    dsimp only [HMul.hMul, Mul.mul]
    rw [← mobiusMap_comp_autCompUnitary _ _ _ _ hz1,
      ← mobiusMap_comp_autCompUnitary _ _ _ _ hz1,
      ← mobiusMap_comp_autCompUnitary _ _ _ _ hχz1,
      ← mobiusMap_comp_autCompUnitary _ _ _ _ hz1]
  one_mul φ := by
    refine BallAut.ext_of_mobiusMap fun z hz ↦ ?_
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hz)
    simp only [BallAut.coe_apply]
    dsimp only [HMul.hMul, Mul.mul]
    rw [← mobiusMap_comp_autCompUnitary _ _ _ _ hz1]
    have hp : (1 : BallAut H).param.1 = 0 := rfl
    have hu : (1 : BallAut H).unitaryFactor = 1 := rfl
    rw [hp, hu, mobiusMap_zero_left, OneMemClass.coe_one, one_apply_eq_self]
  mul_one φ := by
    refine BallAut.ext_of_mobiusMap fun z hz ↦ ?_
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hz)
    simp only [BallAut.coe_apply]
    dsimp only [HMul.hMul, Mul.mul]
    rw [← mobiusMap_comp_autCompUnitary _ _ _ _ hz1]
    have hp : (1 : BallAut H).param.1 = 0 := rfl
    have hu : (1 : BallAut H).unitaryFactor = 1 := rfl
    rw [hp, hu, mobiusMap_zero_left, OneMemClass.coe_one, one_apply_eq_self]
  inv_mul_cancel φ := by
    refine BallAut.ext_of_mobiusMap fun z hz ↦ ?_
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hz)
    simp only [BallAut.coe_apply]
    dsimp only [HMul.hMul, Mul.mul, Inv.inv]
    rw [← mobiusMap_comp_autCompUnitary _ _ _ _ hz1,
      mobiusMap_inv_conj_left φ.param.2 φ.unitaryFactor hz1]
    have hp : (1 : BallAut H).param.1 = 0 := rfl
    have hu : (1 : BallAut H).unitaryFactor = 1 := rfl
    rw [hp, hu, mobiusMap_zero_left, OneMemClass.coe_one, one_apply_eq_self]

theorem BallAut.one_apply (z : H) : (1 : BallAut H) z = z := by
  simp only [BallAut.coe_apply]
  have hp : (1 : BallAut H).param.1 = 0 := rfl
  have hu : (1 : BallAut H).unitaryFactor = 1 := rfl
  rw [hp, hu, mobiusMap_zero_left, OneMemClass.coe_one, one_apply_eq_self]

theorem BallAut.mul_apply (φ ψ : BallAut H) {z : H} (hz : ‖z‖ ≤ 1) :
    (φ * ψ) z = φ (ψ z) := by
  simp only [BallAut.coe_apply]
  dsimp only [HMul.hMul, Mul.mul]
  exact (mobiusMap_comp_autCompUnitary φ.param.2 ψ.param.2 φ.unitaryFactor ψ.unitaryFactor hz).symm

theorem BallAut.inv_apply_zero (φ : BallAut H) :
    φ⁻¹ 0 = φ.param.1 := by
  simp only [BallAut.coe_apply, Inv.inv, mobiusMap_zero_right, map_neg, neg_neg,
    unitary_star_apply_apply]

/-- A pure rotation $\phi_{0, U} \in \mathrm{Aut}(B)$. -/
def IsPureRotationAut (φ : BallAut H) : Prop :=
  φ.param.1 = 0

@[simp]
theorem isPureRotationAut_iff {φ : BallAut H} :
    IsPureRotationAut φ ↔ φ.param.1 = 0 :=
  Iff.rfl

theorem isPureRotationAut_iff_isPureRotation_toBlockOp (φ : BallAut H) :
    IsPureRotationAut φ ↔ IsPureRotation φ.toBlockOp := by
  rw [isPureRotationAut_iff, BallAut.toBlockOp_def,
    isPureRotation_blockOp_iff φ.param.2 φ.unitaryFactor]

/-- The induced Birkhoff--James orthogonality relation $\phi \perp_{\mathrm{Aut}} \psi$ on
$\mathrm{Aut}(B)$, defined by $M_\phi \perp_B M_\psi$ in $\mathcal{B}(\mathcal{H} \oplus
\mathbb{C})$. -/
def AutBirkhoffOrth (φ ψ : BallAut H) : Prop :=
  BirkhoffOrth φ.toBlockOp ψ.toBlockOp

@[simp]
theorem autBirkhoffOrth_iff {φ ψ : BallAut H} :
    AutBirkhoffOrth φ ψ ↔ BirkhoffOrth φ.toBlockOp ψ.toBlockOp :=
  Iff.rfl

/-- A map $\Phi : \mathrm{Aut}(B) \to \mathrm{Aut}(B)$ preserves $\perp_{\mathrm{Aut}}$ in
both directions if $\phi \perp_{\mathrm{Aut}} \psi \iff \Phi(\phi) \perp_{\mathrm{Aut}}
\Phi(\psi)$ for all $\phi, \psi \in \mathrm{Aut}(B)$. -/
def PreservesAutOrthBoth (Φ : BallAut H → BallAut H) : Prop :=
  ∀ φ ψ : BallAut H, AutBirkhoffOrth φ ψ ↔ AutBirkhoffOrth (Φ φ) (Φ ψ)

@[simp]
theorem preservesAutOrthBoth_iff {Φ : BallAut H → BallAut H} :
    PreservesAutOrthBoth Φ ↔
      ∀ φ ψ : BallAut H, AutBirkhoffOrth φ ψ ↔ AutBirkhoffOrth (Φ φ) (Φ ψ) :=
  Iff.rfl

end AutGroupAndRigidity

section AutRigidityProposition

/-- **Proposition 4.3**: Any bijective map $\Phi : \mathrm{Aut}(B) \to \mathrm{Aut}(B)$ that
preserves $\perp_{\mathrm{Aut}}$ in both directions preserves pure rotations. -/
theorem preserves_isPureRotationAut_of_bijective_preservesAutOrthBoth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : BallAut H → BallAut H} (hbij : Function.Bijective Φ)
    (hpres : PreservesAutOrthBoth Φ) :
    ∀ φ : BallAut H, IsPureRotationAut φ → IsPureRotationAut (Φ φ) := by
  intro φ hφ
  have hrot : IsPureRotation φ.toBlockOp :=
    (isPureRotationAut_iff_isPureRotation_toBlockOp φ).mp hφ
  have hright : IsRightSymmetricInM φ.toBlockOp :=
    (isRightSymmetricInM_iff_isPureRotation φ.toBlockOp_mem_autBlockSet).mpr hrot
  have hright_img : IsRightSymmetricInM (Φ φ).toBlockOp := by
    rw [isRightSymmetricInM_iff]
    refine ⟨(Φ φ).toBlockOp_mem_autBlockSet, fun N hN horth ↦ ?_⟩
    rw [mem_autBlockSet_iff] at hN
    rcases hN with ⟨c, hc, W, rfl⟩
    let χ₀ : BallAut H := ⟨⟨c, hc⟩, W⟩
    obtain ⟨χ, hχ⟩ := hbij.2 χ₀
    have horth₁ : AutBirkhoffOrth (Φ χ) (Φ φ) := by
      rw [autBirkhoffOrth_iff, hχ]
      exact horth
    have horth₂ : AutBirkhoffOrth χ φ := (hpres χ φ).mpr horth₁
    have horth₃ : AutBirkhoffOrth φ χ :=
      (isRightSymmetricInM_iff.mp hright).2 χ.toBlockOp χ.toBlockOp_mem_autBlockSet horth₂
    have horth₄ : AutBirkhoffOrth (Φ φ) (Φ χ) := (hpres φ χ).mp horth₃
    rw [autBirkhoffOrth_iff, hχ] at horth₄
    exact horth₄
  have hrot_img : IsPureRotation (Φ φ).toBlockOp :=
    (isRightSymmetricInM_iff_isPureRotation (Φ φ).toBlockOp_mem_autBlockSet).mp hright_img
  exact (isPureRotationAut_iff_isPureRotation_toBlockOp (Φ φ)).mpr hrot_img

end AutRigidityProposition

section AutRigidityHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma conj_by_pureRotation (W : unitary (H →L[ℂ] H)) (φ : BallAut H) :
    let ψ : BallAut H := ⟨⟨0, mem_ball_self zero_lt_one⟩, W⟩
    ψ * φ * ψ⁻¹ =
      ⟨⟨(W : H →L[ℂ] H) φ.param.1, by
          rw [mem_ball_zero_iff, unitary_norm_apply]
          exact mem_ball_zero_iff.mp φ.param.2⟩,
       W * φ.unitaryFactor * star W⟩ := by
  intro ψ
  refine BallAut.ext_of_mobiusMap fun z hz ↦ ?_
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hz)
  have hinv_z : ‖ψ⁻¹ z‖ ≤ 1 := by
    simp only [ψ, BallAut.coe_apply, Inv.inv, mobiusMap_zero_left, map_zero, neg_zero,
      unitary_norm_apply]
    exact hz1
  rw [BallAut.mul_apply _ _ hz1, BallAut.mul_apply _ _ hinv_z]
  simp only [ψ, BallAut.coe_apply, Inv.inv, mobiusMap_zero_left, map_zero, neg_zero]
  conv_rhs => rw [← unitary_apply_star_apply W z]
  rw [mobiusMap_unitary_conj W φ.param.1 φ.unitaryFactor]

private lemma opNorm_blockOp_zero_conj (W : unitary (H →L[ℂ] H))
    (A : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :
    ‖(blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W)))‖ = ‖A‖ := by
  have hW_norm : ‖blockOp (0 : H) W‖ = 1 := by simp [norm_blockOp]
  have hsW_norm : ‖blockOp (0 : H) (star W)‖ = 1 := by simp [norm_blockOp]
  apply le_antisymm
  · calc
      ‖(blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W)))‖
        ≤ ‖blockOp (0 : H) W‖ * ‖A.comp (blockOp (0 : H) (star W))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖blockOp (0 : H) W‖ * (‖A‖ * ‖blockOp (0 : H) (star W)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖A‖ := by rw [hW_norm, hsW_norm]; ring
  · have hleft : (blockOp (0 : H) (star W)).comp (blockOp (0 : H) W) =
        ContinuousLinearMap.id ℂ _ := by
      have hmul : star (blockOp (0 : H) W) * blockOp (0 : H) W = 1 :=
        Unitary.coe_star_mul_self ⟨blockOp (0 : H) W, blockOp_zero_unitary W⟩
      have hstar : star (blockOp (0 : H) W) = blockOp (0 : H) (star W) := by
        ext u
        apply ext_inner_right ℂ
        intro v
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        simp only [WithLp.prod_inner_apply, blockOp_apply, projLine_zero, zero_apply,
          projOrth_zero, one_apply_eq_self, alpha_zero, one_smul, zero_add,
          inner_zero_left, neg_zero, map_zero, smul_zero, sub_zero]
        rw [← ContinuousLinearMap.adjoint_inner_left (A := (W : H →L[ℂ] H))]
        rfl
      rw [← hstar]
      exact hmul
    have hA_eq : A = (blockOp (0 : H) (star W)).comp
        (((blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W)))).comp
          (blockOp (0 : H) W)) := by
      ext v
      have h1 := DFunLike.congr_fun hleft v
      have h2 := DFunLike.congr_fun hleft
        (A ((blockOp (0 : H) (star W)) ((blockOp (0 : H) W) v)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2 ⊢
      rw [h2, h1]
    calc
      ‖A‖ = ‖(blockOp (0 : H) (star W)).comp
            (((blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W)))).comp
              (blockOp (0 : H) W))‖ := by
          conv_lhs => rw [hA_eq]
      _ ≤ ‖blockOp (0 : H) (star W)‖ *
            (‖(blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W)))‖ *
              ‖blockOp (0 : H) W‖) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖(blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W)))‖ := by
          rw [hW_norm, hsW_norm]; ring

private lemma birkhoffOrth_blockOp_zero_conj_iff (W : unitary (H →L[ℂ] H))
    (A B : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :
    BirkhoffOrth ((blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W))))
      ((blockOp (0 : H) W).comp (B.comp (blockOp (0 : H) (star W)))) ↔
    BirkhoffOrth A B := by
  simp only [birkhoffOrth_iff]
  refine forall_congr' fun c ↦ ?_
  have hlin : (blockOp (0 : H) W).comp (A.comp (blockOp (0 : H) (star W))) +
      c • (blockOp (0 : H) W).comp (B.comp (blockOp (0 : H) (star W))) =
      (blockOp (0 : H) W).comp ((A + c • B).comp (blockOp (0 : H) (star W))) := by
    ext v
    simp [ContinuousLinearMap.comp_apply]
  rw [hlin, opNorm_blockOp_zero_conj W A, opNorm_blockOp_zero_conj W (A + c • B)]

end AutRigidityHelpers

section AutRigidityTheorem

/-- **Theorem 1.4**: On a complex Hilbert space $\mathcal{H}$, an
inner automorphism $\Phi_\psi(\phi) = \psi \circ \phi \circ \psi^{-1}$ of $\mathrm{Aut}(B)$
preserves $\perp_{\mathrm{Aut}}$ in both directions if and only if $\psi$ is a pure rotation. -/
theorem innerAut_preservesAutOrthBoth_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : BallAut H) :
    PreservesAutOrthBoth (fun φ ↦ ψ * φ * ψ⁻¹) ↔ IsPureRotationAut ψ := by
  constructor
  · intro hpres
    have hbij : Function.Bijective (fun φ : BallAut H ↦ ψ * φ * ψ⁻¹) :=
      (MulAut.conj ψ).bijective
    let φ₁ : BallAut H := ⟨⟨0, mem_ball_self zero_lt_one⟩, -1⟩
    have hφ₁_rot : IsPureRotationAut φ₁ := rfl
    have hconj_rot : IsPureRotationAut (ψ * φ₁ * ψ⁻¹) :=
      preserves_isPureRotationAut_of_bijective_preservesAutOrthBoth hbij hpres φ₁ hφ₁_rot
    have h0 : (ψ * φ₁ * ψ⁻¹) 0 = 0 := by
      simp only [BallAut.coe_apply, isPureRotationAut_iff.mp hconj_rot, mobiusMap_zero_right,
        map_zero, neg_zero]
    have hψinv0 : ‖ψ⁻¹ 0‖ ≤ 1 := by
      rw [BallAut.inv_apply_zero]
      exact le_of_lt (mem_ball_zero_iff.mp ψ.param.2)
    have hφ₁_ψinv0 : ‖φ₁ ψ.param.1‖ ≤ 1 := by
      simp only [φ₁, BallAut.coe_apply, mobiusMap_zero_left, Unitary.coe_neg, OneMemClass.coe_one,
        neg_apply, one_apply_eq_self, norm_neg]
      exact le_of_lt (mem_ball_zero_iff.mp ψ.param.2)
    rw [BallAut.mul_apply _ _ (by simp : ‖(0 : H)‖ ≤ 1),
      BallAut.mul_apply _ _ hψinv0, BallAut.inv_apply_zero] at h0
    rw [BallAut.coe_apply] at h0
    have hneg_eq : φ₁ ψ.param.1 = ψ.param.1 :=
      (mobiusMap_eq_zero_iff ψ.param.2 ψ.unitaryFactor hφ₁_ψinv0).mp h0
    simp only [φ₁, BallAut.coe_apply, mobiusMap_zero_left, Unitary.coe_neg, OneMemClass.coe_one,
      neg_apply, one_apply_eq_self] at hneg_eq
    rw [isPureRotationAut_iff]
    have h2x : (2 : ℂ) • ψ.param.1 = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp hneg_eq
    exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
  · intro hrot φ₁ φ₂
    have hψ : ψ = ⟨⟨0, mem_ball_self zero_lt_one⟩, ψ.unitaryFactor⟩ :=
      BallAut.ext (Subtype.ext (isPureRotationAut_iff.mp hrot)) rfl
    have hconj₁ := conj_by_pureRotation ψ.unitaryFactor φ₁
    have hconj₂ := conj_by_pureRotation ψ.unitaryFactor φ₂
    dsimp only at hconj₁ hconj₂
    rw [← hψ] at hconj₁ hconj₂
    simp only [autBirkhoffOrth_iff, BallAut.toBlockOp_def, hconj₁, hconj₂,
      blockOp_unitary_conj ψ.unitaryFactor]
    exact (birkhoffOrth_blockOp_zero_conj_iff ψ.unitaryFactor _ _).symm

end AutRigidityTheorem

end Papers.arxiv_2606_18736
