module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.SelfAdjointStrongDiam
public import Papers.arxiv_2610_33422.SelfAdjointStrongProps

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Connected Components and Two-Dimensional Structure (`arXiv:2610.33422`)

This module formalizes Theorems 5.3 and 5.4 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`), characterizing the connected components and isolated vertices of
`saStrongNumRadiusGraph H` for `3 ≤ Module.rank ℂ H` and of `hermStrongNumRadiusGraph 2`.

## Main declarations

- `Papers.arxiv_2610_33422.thm_5_3_connected`: connectedness of `saStrongNINumRadiusGraph H` for
  `3 ≤ Module.rank ℂ H`.
- `Papers.arxiv_2610_33422.thm_5_3_isolated_iff`: characterization of isolated vertices of
  `saStrongNumRadiusGraph H` as invertible operators.
- `Papers.arxiv_2610_33422.thm_5_3_components`: connected components of
  `saStrongNumRadiusGraph H` for `3 ≤ Module.rank ℂ H`.
- `Papers.arxiv_2610_33422.hermTwoRankOneSet`: the two-element rank-one component `S_x`.
- `Papers.arxiv_2610_33422.thm_5_4_isolated_iff`, `Papers.arxiv_2610_33422.thm_5_4_components`,
  `Papers.arxiv_2610_33422.thm_5_4_diam_eq_one`: isolated vertices, connected components, and
  diameter `1` of `S_x` in `hermStrongNumRadiusGraph 2`.

## Source correspondence

- `orthograph-SQH.tex`, Section 5, `\label{prop5.5}` (lines
  942–958) and `\label{prop5.6}` (lines 960–982).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate Topology
open Filter ContinuousLinearMap

namespace Papers.arxiv_2610_33422

/-! ### Theorem 5.3: Isolated Vertices and Components for `dim H ≥ 3` -/

section Thm5_3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sa_isolated_of_isUnit {p : ℙ ℝ (SelfAdjointOp H)}
    (hunit : IsUnit (p.rep : H →L[ℂ] H)) :
    ∀ q : ℙ ℝ (SelfAdjointOp H), ¬ (saStrongNumRadiusGraph H).Adj p q := by
  intro q hadj
  rw [saStrongNumRadiusGraph_eq, ← p.mk_rep, ← q.mk_rep,
    ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk] at hadj
  have h0 : (q.rep : H →L[ℂ] H) = 0 :=
    ((IsSelfAdjoint.forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_isUnit p.rep.2).mpr
      hunit) _ q.rep.2 hadj.2.2
  exact q.rep_ne_zero (Subtype.ext h0)

/-- **Theorem 5.3 (connectedness of `NI(ℬ_s(H))`)**: for `3 ≤ Module.rank ℂ H`,
the induced subgraph `saStrongNINumRadiusGraph H` on non-invertible self-adjoint rays is
connected. -/
theorem thm_5_3_connected (hdim : (3 : Cardinal) ≤ Module.rank ℂ H) :
    (saStrongNINumRadiusGraph H).Connected := by
  obtain ⟨p₀, _, _⟩ := prop_5_1_rank_ge_three hdim
  have : Nonempty (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H) := ⟨p₀⟩
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  have hlt_top : (saStrongNINumRadiusGraph H).edist p q ≠ ⊤ := by
    by_cases h3 : Module.rank ℂ H = 3
    · have hle : (saStrongNINumRadiusGraph H).edist p q ≤ 4 := by
        have h1 : (saStrongNINumRadiusGraph H).edist p q ≤
            (saStrongNINumRadiusGraph H).ediam := SimpleGraph.edist_le_ediam
        rwa [thm_5_2_rank_eq_three h3] at h1
      exact ne_top_of_le_ne_top (by decide) hle
    · have h4 : (4 : Cardinal) ≤ Module.rank ℂ H := by
        by_cases hfin : Module.rank ℂ H < Cardinal.aleph0
        · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
          rw [hn] at hdim h3 ⊢
          have h3' : n ≠ 3 := by exact_mod_cast h3
          have hdim' : 3 ≤ n := by exact_mod_cast hdim
          have h4' : 4 ≤ n := by omega
          exact_mod_cast h4'
        · simpa using (Cardinal.natCast_lt_aleph0 (n := 4)).le.trans (not_lt.mp hfin)
      have hle : (saStrongNINumRadiusGraph H).edist p q ≤ 3 := by
        have h1 : (saStrongNINumRadiusGraph H).edist p q ≤
            (saStrongNINumRadiusGraph H).ediam := SimpleGraph.edist_le_ediam
        rwa [thm_5_2_rank_ge_four h4] at h1
      exact ne_top_of_le_ne_top (by decide) hle
  obtain ⟨w⟩ := (saStrongNINumRadiusGraph H).exists_walk_of_edist_ne_top hlt_top
  exact ⟨w⟩

/-- **Theorem 5.3 (isolated vertices)**: for `3 ≤ Module.rank ℂ H`, a vertex `p`
of `saStrongNumRadiusGraph H` is isolated if and only if `IsUnit (p.rep : H →L[ℂ] H)`. -/
theorem thm_5_3_isolated_iff (hdim : (3 : Cardinal) ≤ Module.rank ℂ H)
    (p : ℙ ℝ (SelfAdjointOp H)) :
    (∀ q : ℙ ℝ (SelfAdjointOp H), ¬ (saStrongNumRadiusGraph H).Adj p q) ↔
      IsUnit (p.rep : H →L[ℂ] H) := by
  classical
  refine ⟨fun hiso ↦ ?_, sa_isolated_of_isUnit⟩
  by_contra hnot
  obtain ⟨p₀, q₀, hpq₀⟩ := prop_5_1_rank_ge_three hdim
  have hpq_ne : p₀ ≠ q₀ := by rintro rfl; simp at hpq₀
  let u : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H := ⟨p,
    ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mpr hnot⟩
  let v : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H := if u = p₀ then q₀ else p₀
  have huv_ne : u ≠ v := by by_cases h : u = p₀ <;> simp [v, h, hpq_ne]
  obtain ⟨w⟩ := (thm_5_3_connected hdim).preconnected u v
  generalize hv_eq : v = v' at w huv_ne
  cases w with
  | nil => exact huv_ne rfl
  | @cons _ y _ hadj _ =>
      rw [saStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at hadj; exact hiso y.1 hadj

/-- **Theorem 5.3 (connected components)**: for `3 ≤ Module.rank ℂ H`, every
connected component of `saStrongNumRadiusGraph H` is either a singleton `{p}` for an invertible
operator or the full non-invertible vertex set `nonInvertibleSelfAdjointProjSet H`. -/
theorem thm_5_3_components (hdim : (3 : Cardinal) ≤ Module.rank ℂ H)
    (c : (saStrongNumRadiusGraph H).ConnectedComponent) :
    (∃ p : ℙ ℝ (SelfAdjointOp H), IsUnit (p.rep : H →L[ℂ] H) ∧ c.supp = {p}) ∨
      c.supp = ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H := by
  let p := c.out
  have hc : c = (saStrongNumRadiusGraph H).connectedComponentMk p := c.out_eq.symm
  by_cases hunit : IsUnit (p.rep : H →L[ℂ] H)
  · left; refine ⟨p, hunit, ?_⟩; ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
    exact ⟨fun hr ↦ (eq_of_reachable_of_isolated (sa_isolated_of_isUnit hunit) hr.symm).symm,
      fun hq ↦ hq ▸ SimpleGraph.Reachable.refl q⟩
  · right; ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq,
      ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep]
    refine ⟨fun hr hqunit ↦ hunit ?_, fun hqnot ↦ ?_⟩
    · have heq := eq_of_reachable_of_isolated (sa_isolated_of_isUnit hqunit) hr
      rw [heq] at hqunit; exact hqunit
    · let up : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H :=
        ⟨p, ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mpr hunit⟩
      let uq : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H :=
        ⟨q, ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mpr hqnot⟩
      obtain ⟨w⟩ := (thm_5_3_connected hdim).preconnected up uq
      let f : saStrongNINumRadiusGraph H →g saStrongNumRadiusGraph H :=
        { toFun := Subtype.val, map_rel' := fun h ↦ by
            rw [saStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at h; exact h }
      exact ⟨(w.map f).reverse⟩

end Thm5_3

/-! ### Theorem 5.4: Connected Components and Rank-One Diameter in Dimension `2` -/

section Thm5_4

private lemma eq_sum_orthonormal_pair2 {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) :
    w = ⟪x, w⟫_ℂ • x +
      ⟪Matrix.orthComplementFinTwo x, w⟫_ℂ • Matrix.orthComplementFinTwo x := by
  have hx_norm : (starRingEnd ℂ) (x.ofLp 0) * x.ofLp 0 +
      (starRingEnd ℂ) (x.ofLp 1) * x.ofLp 1 = 1 := by
    have h1 : ⟪x, x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply] at h1
    linear_combination h1
  have ho0 : (Matrix.orthComplementFinTwo x).ofLp 0 = -star (x.ofLp 1) :=
    Matrix.orthComplementFinTwo_apply x 0
  have ho1 : (Matrix.orthComplementFinTwo x).ofLp 1 = star (x.ofLp 0) :=
    Matrix.orthComplementFinTwo_apply x 1
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Complex.star_def, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Fin.zero_eta, ho0, ho1]
    calc w.ofLp 0 = ((starRingEnd ℂ) (x.ofLp 0) * x.ofLp 0 +
          (starRingEnd ℂ) (x.ofLp 1) * x.ofLp 1) * w.ofLp 0 := by rw [hx_norm, one_mul]
      _ = (w.ofLp 0 * (starRingEnd ℂ) (x.ofLp 0) + w.ofLp 1 * (starRingEnd ℂ) (x.ofLp 1)) *
            x.ofLp 0 + (w.ofLp 0 * -(x.ofLp 1) +
            w.ofLp 1 * (x.ofLp 0)) * -(starRingEnd ℂ) (x.ofLp 1) := by ring
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Complex.star_def, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Fin.mk_one, ho0, ho1]
    calc w.ofLp 1 = ((starRingEnd ℂ) (x.ofLp 0) * x.ofLp 0 +
          (starRingEnd ℂ) (x.ofLp 1) * x.ofLp 1) * w.ofLp 1 := by rw [hx_norm, one_mul]
      _ = (w.ofLp 0 * (starRingEnd ℂ) (x.ofLp 0) + w.ofLp 1 * (starRingEnd ℂ) (x.ofLp 1)) *
            x.ofLp 1 + (w.ofLp 0 * -(x.ofLp 1) +
            w.ofLp 1 * (x.ofLp 0)) * (starRingEnd ℂ) (x.ofLp 0) := by ring

private noncomputable def hermRankOneMat (u : EuclideanSpace ℂ (Fin 2)) : HermitianMat 2 :=
  ⟨Matrix.rankOne ℂ u u, Matrix.isHermitian_rankOne_self u⟩

private lemma hermRankOneMat_ne_zero {u : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) :
    hermRankOneMat u ≠ 0 := by
  intro h0
  have hmat : Matrix.rankOne ℂ u u = 0 := congrArg Subtype.val h0
  rw [Matrix.rankOne_eq_zero_iff] at hmat; rcases hmat with rfl | rfl <;> exact hu rfl

private noncomputable def hermRankOneRay (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1) :
    ℙ ℝ (HermitianMat 2) :=
  Projectivization.mk ℝ (hermRankOneMat u)
    (hermRankOneMat_ne_zero fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu)

private lemma hermRankOneRay_congr {u v : EuclideanSpace ℂ (Fin 2)} (h : u = v)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    hermRankOneRay u hu = hermRankOneRay v hv := by
  subst h; rfl

private lemma hermRankOneRay_smul {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) {c : ℂ}
    (hcu : ‖c • u‖ = 1) :
    hermRankOneRay (c • u) hcu = hermRankOneRay u hu := by
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_smul, norm_zero] at hcu; exact zero_ne_one hcu
  rw [hermRankOneRay, hermRankOneRay, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (‖c‖ ^ 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc_ne)), ?_⟩
  ext i j
  simp only [hermRankOneMat, Units.smul_def, Units.val_mk0, selfAdjoint.val_smul,
    Matrix.smul_apply, Matrix.rankOne_def, Matrix.vecMulVec_apply, WithLp.ofLp_smul,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_eq_complex_ofReal]
  have hc_sq : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * star c := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hc_sq]; ring

private lemma orthComplementFinTwo_orthComplementFinTwo (x : EuclideanSpace ℂ (Fin 2)) :
    Matrix.orthComplementFinTwo (Matrix.orthComplementFinTwo x) = (-1 : ℂ) • x := by
  have ho0 : (Matrix.orthComplementFinTwo x).ofLp 0 = -star (x.ofLp 1) :=
    Matrix.orthComplementFinTwo_apply x 0
  have ho1 : (Matrix.orthComplementFinTwo x).ofLp 1 = star (x.ofLp 0) :=
    Matrix.orthComplementFinTwo_apply x 1
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · change (Matrix.orthComplementFinTwo (Matrix.orthComplementFinTwo x)).ofLp 0 =
      ((-1 : ℂ) • x).ofLp 0
    rw [show (Matrix.orthComplementFinTwo (Matrix.orthComplementFinTwo x)).ofLp 0 =
        -star ((Matrix.orthComplementFinTwo x).ofLp 1) from
        Matrix.orthComplementFinTwo_apply _ 0, ho1, star_star]
    simp
  · change (Matrix.orthComplementFinTwo (Matrix.orthComplementFinTwo x)).ofLp 1 =
      ((-1 : ℂ) • x).ofLp 1
    rw [show (Matrix.orthComplementFinTwo (Matrix.orthComplementFinTwo x)).ofLp 1 =
        star ((Matrix.orthComplementFinTwo x).ofLp 0) from
        Matrix.orthComplementFinTwo_apply _ 1, ho0, star_neg, star_star]
    simp

private lemma hermRankOneRay_orthComplement_orthComplement
    {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    hermRankOneRay (Matrix.orthComplementFinTwo (Matrix.orthComplementFinTwo x))
        (Matrix.norm_orthComplementFinTwo (Matrix.norm_orthComplementFinTwo hx)) =
      hermRankOneRay x hx := by
  have h1 : ‖(-1 : ℂ) • x‖ = 1 := by simp [hx]
  rw [hermRankOneRay_congr (orthComplementFinTwo_orthComplementFinTwo x) _ h1,
    hermRankOneRay_smul hx h1]

private lemma toEuclideanCLM_rankOne_eq {u v : EuclideanSpace ℂ (Fin 2)} :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ u v) =
      InnerProductSpace.rankOne ℂ u v := by
  ext w i
  simp only [Matrix.rankOne_def, Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    InnerProductSpace.rankOne_apply, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
    Fin.isValue, PiLp.smul_apply, smul_eq_mul, Complex.star_def]
  ring

private lemma toEuclideanCLM_smul (c : ℂ) (M : ComplexMat 2) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (c • M) = c • Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
  ext w i
  simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]

/-- The two-element rank-one component `S_x = {u ⊗ u^* : u ∈ [x] ∪ [x]^⊥}` in
`Γ(ℍ_2, ⊥⊥_w^s)` for a unit vector `x : EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hermTwoRankOneSet (x : EuclideanSpace ℂ (Fin 2)) :
    Set (ℙ ℝ (HermitianMat 2)) :=
  {p | ∃ (u : EuclideanSpace ℂ (Fin 2)) (hu : u ≠ 0),
    (u ∈ Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ (Fin 2))) ∨
      u ∈ (Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ (Fin 2))))ᗮ) ∧
    p = Projectivization.mk ℝ (hermRankOneMat u) (hermRankOneMat_ne_zero hu)}

@[simp]
theorem mem_hermTwoRankOneSet_iff {x : EuclideanSpace ℂ (Fin 2)} {p : ℙ ℝ (HermitianMat 2)} :
    p ∈ hermTwoRankOneSet x ↔
      ∃ (u : EuclideanSpace ℂ (Fin 2)) (hu : u ≠ 0),
        (u ∈ Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ (Fin 2))) ∨
          u ∈ (Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ (Fin 2))))ᗮ) ∧
        p = Projectivization.mk ℝ ⟨Matrix.rankOne ℂ u u, Matrix.isHermitian_rankOne_self u⟩
          (fun h0 ↦ hu (by
            have hmat : Matrix.rankOne ℂ u u = 0 := congrArg Subtype.val h0
            rw [Matrix.rankOne_eq_zero_iff] at hmat
            rcases hmat with rfl | rfl <;> rfl)) :=
  Iff.rfl

private lemma hermTwoRankOneSet_eq_pair {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    hermTwoRankOneSet x =
      {hermRankOneRay x hx,
        hermRankOneRay (Matrix.orthComplementFinTwo x) (Matrix.norm_orthComplementFinTwo hx)} := by
  let y := Matrix.orthComplementFinTwo x
  have hy : ‖y‖ = 1 := Matrix.norm_orthComplementFinTwo hx
  ext p
  simp only [hermTwoRankOneSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hmem, rfl⟩
    let u₀ : EuclideanSpace ℂ (Fin 2) := ((‖u‖ : ℂ)⁻¹) • u
    have hu₀ : ‖u₀‖ = 1 := unitNormalize_norm hu
    have hray_eq : Projectivization.mk ℝ (hermRankOneMat u) (hermRankOneMat_ne_zero hu) =
        hermRankOneRay u₀ hu₀ := by
      rw [hermRankOneRay, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (‖u‖ ^ 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), ?_⟩
      ext i j
      have hu₀_val : ∀ k : Fin 2, u₀.ofLp k = ((‖u‖ : ℂ)⁻¹) * u.ofLp k := fun _ ↦ rfl
      simp only [hermRankOneMat, Units.smul_def, Units.val_mk0, selfAdjoint.val_smul,
        Matrix.smul_apply, Matrix.rankOne_def, Matrix.vecMulVec_apply, Pi.star_apply,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal]
      rw [hu₀_val i, hu₀_val j, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hne : ((‖u‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      push_cast; field_simp [hne]
    rw [hray_eq]
    rcases hmem with hspan | horth
    · left
      rw [Submodule.mem_span_singleton] at hspan; obtain ⟨c, rfl⟩ := hspan
      have hu₀_eq : u₀ = (((‖c • x‖ : ℂ)⁻¹ * c) • x) := by dsimp [u₀]; rw [smul_smul]
      have hu₀' : ‖(((‖c • x‖ : ℂ)⁻¹ * c) • x)‖ = 1 := by rwa [← hu₀_eq]
      rw [hermRankOneRay_congr hu₀_eq hu₀ hu₀', hermRankOneRay_smul hx hu₀']
    · right
      have hxu : ⟪x, u⟫_ℂ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp horth
      have hu_decomp := eq_sum_orthonormal_pair2 hx u
      rw [hxu, zero_smul, zero_add] at hu_decomp
      have hu₀_eq : u₀ = (((‖u‖ : ℂ)⁻¹ * ⟪y, u⟫_ℂ) • y) := by
        dsimp [u₀, y]; conv_lhs => arg 2; rw [hu_decomp]
        rw [smul_smul]
      have hu₀' : ‖(((‖u‖ : ℂ)⁻¹ * ⟪y, u⟫_ℂ) • y)‖ = 1 := by rwa [← hu₀_eq]
      rw [hermRankOneRay_congr hu₀_eq hu₀ hu₀', hermRankOneRay_smul hy hu₀']
  · rintro (rfl | rfl)
    · exact ⟨x, fun h0 ↦ by rw [h0, norm_zero] at hx; exact zero_ne_one hx,
        Or.inl (Submodule.mem_span_singleton_self x), rfl⟩
    · exact ⟨y, fun h0 ↦ by rw [h0, norm_zero] at hy; exact zero_ne_one hy,
        Or.inr ((Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
          (Matrix.inner_orthComplementFinTwo x)), rfl⟩

private lemma hermRankOneRay_adj_orthComplement
    {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    (hermStrongNumRadiusGraph 2).Adj
      (hermRankOneRay u hu)
      (hermRankOneRay (Matrix.orthComplementFinTwo u) (Matrix.norm_orthComplementFinTwo hu)) := by
  let v := Matrix.orthComplementFinTwo u
  have hv : ‖v‖ = 1 := Matrix.norm_orthComplementFinTwo hu
  have huv : ⟪u, v⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo u
  have hvu : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.mp huv
  rw [hermStrongNumRadiusGraph_eq, hermRankOneRay, hermRankOneRay,
    Matrix.strongNumRadiusOrthographHermitian_adj_mk]
  refine ⟨fun heq ↦ ?_, ?_, ?_⟩
  · rw [Projectivization.mk_eq_mk_iff] at heq; obtain ⟨r, hmat⟩ := heq
    have hmat' : ((r : ℝ) : ℂ) • Matrix.rankOne ℂ v v = Matrix.rankOne ℂ u u := by
      have := congrArg Subtype.val hmat
      simpa [hermRankOneMat, Units.smul_def, selfAdjoint.val_smul,
        RCLike.real_smul_eq_coe_smul] using this
    have hmul : Matrix.rankOne ℂ u u * Matrix.rankOne ℂ u u = 0 := by
      calc Matrix.rankOne ℂ u u * Matrix.rankOne ℂ u u
          = (((r : ℝ) : ℂ) • Matrix.rankOne ℂ v v) * Matrix.rankOne ℂ u u := by rw [hmat']
        _ = ((r : ℝ) : ℂ) • (⟪v, u⟫_ℂ • Matrix.rankOne ℂ v u) := by
            rw [smul_mul_assoc, Matrix.rankOne_mul_rankOne]
        _ = 0 := by rw [hvu, zero_smul, smul_zero]
    rw [Matrix.rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow,
      one_smul] at hmul
    exact hermRankOneMat_ne_zero (fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu)
      (Subtype.ext hmul)
  · rw [← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff]
    dsimp only [hermRankOneMat]; rw [toEuclideanCLM_rankOne_eq, toEuclideanCLM_rankOne_eq]
    refine isStrongNumericalRadiusOrthogonal_of_unit_ker (rankOne_isSelfAdjoint v) hu
      (rankOne_unit_numericalRadius_self hu) ?_
    dsimp only [v] at hvu
    simp only [InnerProductSpace.rankOne_apply, hvu, zero_smul]
  · rw [← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff]
    dsimp only [hermRankOneMat]; rw [toEuclideanCLM_rankOne_eq, toEuclideanCLM_rankOne_eq]
    exact isStrongNumericalRadiusOrthogonal_of_unit_ker (rankOne_isSelfAdjoint u) hv
      (rankOne_unit_numericalRadius_self hv)
      (by simp only [InnerProductSpace.rankOne_apply, huv, zero_smul])

private lemma herm_nonInvertible_eq_rankOneRay (p : ℙ ℝ (HermitianMat 2))
    (hnot : ¬ IsUnit p.rep.1) :
    ∃ (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1), p = hermRankOneRay u hu := by
  let eCLM := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toEquiv
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep.1
  have hTsa : IsSelfAdjoint T := by rw [IsSelfAdjoint, ← map_star, p.rep.2.star_eq]
  have hTne : T ≠ 0 := fun h0 ↦ p.rep_ne_zero (Subtype.ext
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).injective (h0.trans (map_zero _).symm)))
  have hTnot : ¬ IsUnit T := by
    rintro ⟨v, hv⟩; apply hnot
    have hsymm : Matrix.toEuclideanCLM (𝕜 := ℂ) (eCLM.symm (v⁻¹ : _)) = (v⁻¹ : _) :=
      eCLM.apply_symm_apply _
    have hT : (v : _) = Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep.1 := hv
    refine ⟨⟨p.rep.1, eCLM.symm (v⁻¹ : _), ?_, ?_⟩, rfl⟩
    · apply (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (p.rep.1 * eCLM.symm (v⁻¹ : _)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) 1
      rw [map_mul, hsymm, map_one, ← hT]; exact v.mul_inv
    · apply (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (eCLM.symm (v⁻¹ : _) * p.rep.1) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) 1
      rw [map_mul, hsymm, map_one, ← hT]; exact v.inv_mul
  obtain ⟨v, hv, hTv⟩ := sa_exists_unit_ker_of_finiteDimensional hTnot
  let u := Matrix.orthComplementFinTwo v
  have hu : ‖u‖ = 1 := Matrix.norm_orthComplementFinTwo hv
  let r : ℝ := (⟪u, T u⟫_ℂ).re
  have hr_coe : (r : ℂ) = ⟪u, T u⟫_ℂ := sa_inner_self_real hTsa u
  have hTu : T u = (r : ℂ) • u := by
    have h1 := eq_sum_orthonormal_pair2 hv (T u)
    have hinner0 : ⟪v, T u⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hTsa.adjoint_eq, hTv, inner_zero_left]
    rw [hinner0, zero_smul, zero_add, ← hr_coe] at h1; exact h1
  have hperp_u : Matrix.orthComplementFinTwo u = (-1 : ℂ) • v :=
    orthComplementFinTwo_orthComplementFinTwo v
  have hT_eq : T = (r : ℂ) • InnerProductSpace.rankOne ℂ u u := by
    ext w; conv_lhs => rw [eq_sum_orthonormal_pair2 hu w]
    simp only [map_add, map_smul, hTu, hperp_u, hTv, smul_zero, add_zero, smul_smul]
    conv_rhs => simp only [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
    rw [mul_comm]
  have hr_ne : r ≠ 0 := fun hr0 ↦ hTne (by rw [hT_eq, hr0, Complex.ofReal_zero, zero_smul])
  have hp_mat : p.rep = r • hermRankOneMat u := by
    ext i j
    have hmat : p.rep.1 = (r : ℂ) • Matrix.rankOne ℂ u u := by
      apply (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective
      calc Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep.1 = T := rfl
        _ = (r : ℂ) • InnerProductSpace.rankOne ℂ u u := hT_eq
        _ = (r : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ u u) := by
            rw [toEuclideanCLM_rankOne_eq]
        _ = Matrix.toEuclideanCLM (𝕜 := ℂ) ((r : ℂ) • Matrix.rankOne ℂ u u) :=
            (toEuclideanCLM_smul _ _).symm
    simpa [hermRankOneMat, selfAdjoint.val_smul, RCLike.real_smul_eq_coe_smul] using
      congrArg (fun M : ComplexMat 2 ↦ M i j) hmat
  refine ⟨u, hu, ?_⟩
  rw [← p.mk_rep, hermRankOneRay, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 r hr_ne, ?_⟩
  rw [Units.smul_def, Units.val_mk0, hp_mat]

/-- **Theorem 5.4 (isolated vertices)**: a vertex `p` of
`hermStrongNumRadiusGraph 2` is isolated if and only if `IsUnit p.rep.1`. -/
theorem thm_5_4_isolated_iff (p : ℙ ℝ (HermitianMat 2)) :
    (∀ q : ℙ ℝ (HermitianMat 2), ¬ (hermStrongNumRadiusGraph 2).Adj p q) ↔
      IsUnit p.rep.1 := by
  refine ⟨fun hiso ↦ ?_, fun hunit q hadj ↦ ?_⟩
  · by_contra hnot
    obtain ⟨u, hu, rfl⟩ := herm_nonInvertible_eq_rankOneRay p hnot
    exact hiso _ (hermRankOneRay_adj_orthComplement hu)
  · rw [hermStrongNumRadiusGraph_eq, ← p.mk_rep, ← q.mk_rep,
      Matrix.strongNumRadiusOrthographHermitian_adj_mk] at hadj
    have h1 := (Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff q.rep.1 p.rep.1).mpr
      hadj.2.2
    have hunit' : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep.1) := by
      obtain ⟨v, hv⟩ := hunit
      refine ⟨⟨Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep.1,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (v⁻¹ : _), ?_, ?_⟩, rfl⟩
      · rw [← map_mul, ← hv, Units.mul_inv, map_one]
      · rw [← map_mul, ← hv, Units.inv_mul, map_one]
    have hTsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep.1) := by
      rw [IsSelfAdjoint, ← map_star, p.rep.2.star_eq]
    have hQsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) q.rep.1) := by
      rw [IsSelfAdjoint, ← map_star, q.rep.2.star_eq]
    have hq0 : Matrix.toEuclideanCLM (𝕜 := ℂ) q.rep.1 = 0 :=
      ((IsSelfAdjoint.forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_isUnit hTsa).mpr
        hunit') _ hQsa h1
    exact q.rep_ne_zero (Subtype.ext ((Matrix.toEuclideanCLM (𝕜 := ℂ)).injective
      (hq0.trans (map_zero _).symm)))

private lemma hermRankOneRay_adj_iff {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1)
    (q : ℙ ℝ (HermitianMat 2)) :
    (hermStrongNumRadiusGraph 2).Adj (hermRankOneRay u hu) q ↔
      q = hermRankOneRay (Matrix.orthComplementFinTwo u)
        (Matrix.norm_orthComplementFinTwo hu) := by
  refine ⟨fun hadj ↦ ?_, fun hq ↦ hq ▸ hermRankOneRay_adj_orthComplement hu⟩
  have hq_not_unit : ¬ IsUnit q.rep.1 := fun hunit ↦
    (thm_5_4_isolated_iff q).mpr hunit _ hadj.symm
  obtain ⟨w, hw, rfl⟩ := herm_nonInvertible_eq_rankOneRay q hq_not_unit
  rw [hermStrongNumRadiusGraph_eq, hermRankOneRay, hermRankOneRay,
    Matrix.strongNumRadiusOrthographHermitian_adj_mk,
    ← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff] at hadj
  dsimp only [hermRankOneMat] at hadj
  rw [toEuclideanCLM_rankOne_eq, toEuclideanCLM_rankOne_eq] at hadj
  have huw := rankOne_orth_imp_inner_eq_zero hu hw hadj.2.1
  have hw_decomp := eq_sum_orthonormal_pair2 hu w
  rw [huw, zero_smul, zero_add] at hw_decomp
  have hw' : ‖⟪Matrix.orthComplementFinTwo u, w⟫_ℂ • Matrix.orthComplementFinTwo u‖ = 1 := by
    rwa [← hw_decomp]
  rw [hermRankOneRay_congr hw_decomp hw hw',
    hermRankOneRay_smul (Matrix.norm_orthComplementFinTwo hu) hw']

/-- **Theorem 5.4 (connected components)**: every connected component of
`hermStrongNumRadiusGraph 2` is either a singleton `{p}` with `IsUnit p.rep.1` or
`hermTwoRankOneSet x` for some unit vector `x : EuclideanSpace ℂ (Fin 2)`. -/
theorem thm_5_4_components (c : (hermStrongNumRadiusGraph 2).ConnectedComponent) :
    (∃ p : ℙ ℝ (HermitianMat 2), IsUnit p.rep.1 ∧ c.supp = {p}) ∨
      ∃ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧ c.supp = hermTwoRankOneSet x := by
  let p := c.out
  have hc : c = (hermStrongNumRadiusGraph 2).connectedComponentMk p := c.out_eq.symm
  by_cases hunit : IsUnit p.rep.1
  · left; refine ⟨p, hunit, ?_⟩; ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
    exact ⟨fun hr ↦ (eq_of_reachable_of_isolated ((thm_5_4_isolated_iff p).mpr hunit) hr.symm).symm,
      fun hq ↦ hq ▸ SimpleGraph.Reachable.refl q⟩
  · right
    obtain ⟨x, hx, hp_eq⟩ := herm_nonInvertible_eq_rankOneRay p hunit
    refine ⟨x, hx, ?_⟩
    rw [hermTwoRankOneSet_eq_pair hx]; ext q
    rw [hc, hp_eq, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hr ↦ ?_, fun hq ↦ ?_⟩
    · obtain ⟨w⟩ := hr
      have hwalk : ∀ a b : ℙ ℝ (HermitianMat 2),
          (hermStrongNumRadiusGraph 2).Walk a b →
          b = hermRankOneRay x hx →
          a = hermRankOneRay x hx ∨
            a = hermRankOneRay (Matrix.orthComplementFinTwo x)
              (Matrix.norm_orthComplementFinTwo hx) := by
        intro a b w'
        induction w' with
        | nil => intro hb; exact Or.inl hb
        | @cons u v z hadj _ ih =>
            intro hz
            rcases ih hz with rfl | rfl
            · exact Or.inr ((hermRankOneRay_adj_iff hx u).mp hadj.symm)
            · left
              have h1 :=
                (hermRankOneRay_adj_iff (Matrix.norm_orthComplementFinTwo hx) u).mp hadj.symm
              rwa [hermRankOneRay_orthComplement_orthComplement hx] at h1
      exact hwalk q (hermRankOneRay x hx) w rfl
    · rcases hq with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact ⟨(SimpleGraph.Walk.cons (hermRankOneRay_adj_orthComplement hx)
          SimpleGraph.Walk.nil).reverse⟩

/-- **Theorem 5.4 (diameter of `S_x`)**: for every unit vector
`x : EuclideanSpace ℂ (Fin 2)`, the induced subgraph on `hermTwoRankOneSet x` has diameter `1`. -/
theorem thm_5_4_diam_eq_one {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ((hermStrongNumRadiusGraph 2).induce (hermTwoRankOneSet x)).ediam = 1 := by
  let y := Matrix.orthComplementFinTwo x
  have hy : ‖y‖ = 1 := Matrix.norm_orthComplementFinTwo hx
  have hadj := hermRankOneRay_adj_orthComplement hx
  have hx_mem : hermRankOneRay x hx ∈ hermTwoRankOneSet x := by
    rw [hermTwoRankOneSet_eq_pair hx]; exact Or.inl rfl
  have hy_mem : hermRankOneRay y hy ∈ hermTwoRankOneSet x := by
    rw [hermTwoRankOneSet_eq_pair hx]; exact Or.inr rfl
  refine ediam_eq_of_le_of_exists_gt (d := 0) ?_ ⟨⟨hermRankOneRay x hx, hx_mem⟩,
    ⟨hermRankOneRay y hy, hy_mem⟩, ?_⟩
  · rw [SimpleGraph.ediam_le_iff]; intro u v
    have hu : u.1 ∈ hermTwoRankOneSet x := u.2
    have hv : v.1 ∈ hermTwoRankOneSet x := v.2
    simp only [hermTwoRankOneSet_eq_pair hx, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
    · have : u = v := Subtype.ext (hu1.trans hv1.symm); subst this; simp
    · have hadj' : ((hermStrongNumRadiusGraph 2).induce (hermTwoRankOneSet x)).Adj u v := by
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, hu1, hv2]; exact hadj
      exact (((hermStrongNumRadiusGraph 2).induce (hermTwoRankOneSet x)).edist_le
        (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil)).trans le_rfl
    · have hadj' : ((hermStrongNumRadiusGraph 2).induce (hermTwoRankOneSet x)).Adj u v := by
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, hu2, hv1]
        exact hadj.symm
      exact (((hermStrongNumRadiusGraph 2).induce (hermTwoRankOneSet x)).edist_le
        (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil)).trans le_rfl
    · have : u = v := Subtype.ext (hu2.trans hv2.symm); subst this; simp
  · rw [Nat.cast_zero]
    refine SimpleGraph.edist_pos_of_ne fun heq ↦ ?_
    have hray : hermRankOneRay x hx = hermRankOneRay y hy := congrArg Subtype.val heq
    exact (hermStrongNumRadiusGraph 2).loopless.irrefl _ (hray ▸ hadj)

end Thm5_4

end Papers.arxiv_2610_33422
