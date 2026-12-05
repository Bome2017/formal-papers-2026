module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.UnitIntervalRigidityTwo

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rigidity on the `n × n` Unit Matrix Interval `[0, I]` (`3 ≤ n`)

Formalization of Proposition `\ref{nice}` in Section 2 of Peter Šemrl's paper, proving under
standard Lean axioms that every order embedding `φ : [0, I] → S_n` (`3 ≤ n`) fixing `0`,
`(1/2) I`, and `I` and continuous at `0`, `(1/2) I`, and `I` is orthogonal conjugation
`X ↦ O * X * Oᵀ`.

## Main declarations

* `proposition_nice`: every order embedding `φ : [0, I] → S_n` (`3 ≤ n`) fixing `0`, `(1/2) I`,
  and `I` and continuous at `0`, `(1/2) I`, and `I` is orthogonal conjugation `X ↦ O * X * Oᵀ`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 2):
* Proposition `\ref{nice}` (lines 591–645): `proposition_nice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section PropositionNiceHelpers

private lemma symm_le_iff_dotProduct_n {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≤
        v ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [symm_le_iff]
  have hH : ((B : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  refine ⟨fun hP v ↦ ?_, fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  · have hq := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq; linarith
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]; linarith [hv v]

private lemma smul_le_smul_left_n {n : ℕ} {X : SymmetricMatrix n} (hX : 0 ≤ X)
    {a b : ℝ} (hab : a ≤ b) : a • X ≤ b • X := by
  rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← sub_smul]
  exact (by simpa using symm_le_iff.mp hX : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul
    (sub_nonneg.mpr hab)

private lemma unitVec_dotProduct_self_n {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [dotProduct] using h1

private lemma dotProduct_rankOneProjOfUnitVec_n {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (v : Fin n → ℝ) :
    v ⬝ᵥ ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      (x.ofLp ⬝ᵥ v) ^ 2 := by
  have _ := hx
  simp only [coe_rankOneProjOfUnitVec, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
    Finset.mul_sum, Finset.sum_mul, sq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rankOneProjOfUnitVec_mulVec_self_n {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  ext i
  simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
      x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = x.ofLp i
  rw [unitVec_dotProduct_self_n x hx, mul_one]

private lemma eq_rankOneProj_of_mem_span {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hmem : x ∈ Submodule.span ℝ {y}) :
    rankOneProjOfUnitVec x hx = rankOneProjOfUnitVec y hy := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hnorm : |c| = 1 := by
    have h1 := congrArg norm hc
    rwa [norm_smul, hy, mul_one, hx, Real.norm_eq_abs] at h1
  have hcsq : c ^ 2 = 1 := by nlinarith [sq_abs c, hnorm]
  apply Subtype.ext; apply ext_symm
  rw [coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
  ext i j
  simp only [Matrix.vecMulVec_apply, ← hc, PiLp.smul_apply, smul_eq_mul]
  calc (c * y.ofLp i) * (c * y.ofLp j) = c ^ 2 * (y.ofLp i * y.ofLp j) := by ring
    _ = y.ofLp i * y.ofLp j := by rw [hcsq, one_mul]

private lemma linearIndependent_pair_unitVec_of_ne {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : rankOneProjOfUnitVec x hx ≠ rankOneProjOfUnitVec y hy) :
    LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases hs : s = 0
  · subst hs; rw [zero_smul, zero_add, smul_eq_zero] at hst
    exact ⟨rfl, hst.resolve_right fun hy0 ↦ by rw [hy0, norm_zero] at hy; norm_num at hy⟩
  · exfalso; apply hne
    refine eq_rankOneProj_of_mem_span hx hy (Submodule.mem_span_singleton.mpr ⟨-t / s, ?_⟩)
    have h1 : s • x = (-t) • y := by
      have h2 := eq_neg_of_add_eq_zero_left hst
      simpa [neg_smul] using h2
    calc (-t / s) • y = s⁻¹ • ((-t) • y) := by rw [smul_smul]; ring_nf
      _ = s⁻¹ • (s • x) := by rw [← h1]
      _ = x := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]

private lemma finrank_span_pair_unitVec_of_ne {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : rankOneProjOfUnitVec x hx ≠ rankOneProjOfUnitVec y hy) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin n)))) = 2 := by
  have hrange : Set.range ![x, y] = {x, y} := by
    ext z; simp [eq_comm, or_comm]
  rw [← hrange, finrank_span_eq_card (linearIndependent_pair_unitVec_of_ne hx hy hne),
    Fintype.card_fin]

private lemma areOrthogonalProj_unitVec_iff {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    AreOrthogonalProj (rankOneProjOfUnitVec x hx) (rankOneProjOfUnitVec y hy) ↔ ⟪x, y⟫_ℝ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [areOrthogonalProj_iff] at h
    have htr := congrArg Matrix.trace h
    rw [Matrix.trace_zero, trace_mul_rankOneProjOfUnitVec_pair, sq_eq_zero_iff] at htr
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [dotProduct] using htr
  · rw [areOrthogonalProj_iff, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
    have hdot : x.ofLp ⬝ᵥ y.ofLp = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [dotProduct] using h
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    calc ∑ k : Fin n, (x.ofLp i * x.ofLp k) * (y.ofLp k * y.ofLp j)
      _ = x.ofLp i * (x.ofLp ⬝ᵥ y.ofLp) * y.ofLp j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hdot, mul_zero, zero_mul]

private lemma mem_orthogonal_span_of_forall {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (h : ∀ x ∈ S, ⟪x, y⟫_ℝ = 0) :
    y ∈ (Submodule.span ℝ S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact inner_zero_left y
  | add _ _ _ _ ihu ihv => rw [inner_add_left, ihu, ihv, add_zero]
  | smul _ _ _ ihu => rw [inner_smul_left, RCLike.conj_to_real, ihu, mul_zero]

private lemma nice_collinear_of_ortho_inj {n : ℕ} (hn : 2 ≤ n)
    {varphi : RankOneProj n → RankOneProj n} (hvarphi_inj : Function.Injective varphi)
    (hvarphi_ortho : ∀ P Q : RankOneProj n,
      AreOrthogonalProj P Q → AreOrthogonalProj (varphi P) (varphi Q)) :
    ∀ P Q R : RankOneProj n,
      LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range (R.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
          LinearMap.range (Q.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin →
      LinearMap.range ((varphi P).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range ((varphi R).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
          LinearMap.range ((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
  classical
  intro P Q R hcol
  obtain ⟨xP, hxP, rfl⟩ := exists_rankOneProjOfUnitVec P
  obtain ⟨xR, hxR, rfl⟩ := exists_rankOneProjOfUnitVec R
  obtain ⟨xQ, hxQ, rfl⟩ := exists_rankOneProjOfUnitVec Q
  let P₀ := rankOneProjOfUnitVec xP hxP
  let R₀ := rankOneProjOfUnitVec xR hxR
  let Q₀ := rankOneProjOfUnitVec xQ hxQ
  by_cases hRQ : R₀ = Q₀
  · have hRQ' : rankOneProjOfUnitVec xR hxR = rankOneProjOfUnitVec xQ hxQ := hRQ
    have hPR : rankOneProjOfUnitVec xP hxP = rankOneProjOfUnitVec xR hxR := by
      have hsub : Submodule.span ℝ {xP.ofLp} ≤ Submodule.span ℝ {xR.ofLp} := by
        have h1 := hcol
        rw [← hRQ', range_mulVecLin_rankOneProjOfUnitVec, range_mulVecLin_rankOneProjOfUnitVec,
          sup_idem] at h1
        exact h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hsub (Submodule.mem_span_singleton_self xP.ofLp))
      exact eq_rankOneProj_of_mem_span hxP hxR
        (Submodule.mem_span_singleton.mpr ⟨c, PiLp.ext fun i ↦ congr_fun hc i⟩)
    rw [hPR]; exact le_sup_left
  · have hxP_span : xP ∈ Submodule.span ℝ ({xR, xQ} : Set (EuclideanSpace ℝ (Fin n))) := by
      have hmem : xP.ofLp ∈ Submodule.span ℝ {xR.ofLp} ⊔ Submodule.span ℝ {xQ.ofLp} := by
        have hle := hcol
        rw [range_mulVecLin_rankOneProjOfUnitVec, range_mulVecLin_rankOneProjOfUnitVec,
          range_mulVecLin_rankOneProjOfUnitVec] at hle
        exact hle (Submodule.mem_span_singleton_self xP.ofLp)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hx_eq : xP = a • xR + b • xQ := PiLp.ext fun i ↦ (congr_fun huv i).symm
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {xR, xQ}
    let m : ℕ := Module.finrank ℝ (Sᗮ)
    have hfinS : Module.finrank ℝ S = 2 := finrank_span_pair_unitVec_of_ne hxR hxQ hRQ
    have hsum_fin : Module.finrank ℝ S + m = n := by
      simpa [m, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
    have hm_eq : m = n - 2 := by omega
    let b := stdOrthonormalBasis ℝ (Sᗮ)
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ (b j : Sᗮ)
    have hu : ∀ j : Fin m, ‖u j‖ = 1 := fun j ↦ b.orthonormal.1 j
    let U : Fin m → RankOneProj n := fun j ↦ rankOneProjOfUnitVec (u j) (hu j)
    have hu_orth_vec : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ S → ∀ j : Fin m, ⟪u j, z⟫_ℝ = 0 :=
      fun {z} hz j ↦ by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S (u j)).mp (b j).2 z hz
    have hUR : ∀ j : Fin m, AreOrthogonalProj (U j) R₀ := fun j ↦
      (areOrthogonalProj_unitVec_iff (u j) xR (hu j) hxR).mpr
        (hu_orth_vec (Submodule.subset_span (by simp)) j)
    have hUQ : ∀ j : Fin m, AreOrthogonalProj (U j) Q₀ := fun j ↦
      (areOrthogonalProj_unitVec_iff (u j) xQ (hu j) hxQ).mpr
        (hu_orth_vec (Submodule.subset_span (by simp)) j)
    have hUP : ∀ j : Fin m, AreOrthogonalProj (U j) P₀ := fun j ↦
      (areOrthogonalProj_unitVec_iff (u j) xP (hu j) hxP).mpr (hu_orth_vec hxP_span j)
    have hUU : ∀ i j : Fin m, i ≠ j → AreOrthogonalProj (U i) (U j) := fun i j hij ↦
      (areOrthogonalProj_unitVec_iff (u i) (u j) (hu i) (hu j)).mpr
        (by simpa [u] using b.orthonormal.2 hij)
    obtain ⟨yP, hyP, hyP_eq⟩ := exists_rankOneProjOfUnitVec (varphi P₀)
    obtain ⟨yR, hyR, hyR_eq⟩ := exists_rankOneProjOfUnitVec (varphi R₀)
    obtain ⟨yQ, hyQ, hyQ_eq⟩ := exists_rankOneProjOfUnitVec (varphi Q₀)
    have hv_ex : ∀ j : Fin m, ∃ v : EuclideanSpace ℝ (Fin n),
        ∃ hv : ‖v‖ = 1, varphi (U j) = rankOneProjOfUnitVec v hv :=
      fun j ↦ exists_rankOneProjOfUnitVec (varphi (U j))
    choose v hv hv_eq using hv_ex
    have hv_orth : Orthonormal ℝ v := by
      refine ⟨hv, fun {i j} hij ↦ ?_⟩
      have ho := hvarphi_ortho (U i) (U j) (hUU i j hij)
      rw [hv_eq i, hv_eq j, areOrthogonalProj_unitVec_iff] at ho
      exact ho
    let S' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
    have hfinS' : Module.finrank ℝ S' = m := by
      simpa [S'] using finrank_span_eq_card hv_orth.linearIndependent
    have hsum_fin' : Module.finrank ℝ S' + Module.finrank ℝ (S'ᗮ) = n := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S'
    have hfin_orth' : Module.finrank ℝ (S'ᗮ) = 2 := by omega
    have hyR_mem : yR ∈ S'ᗮ := mem_orthogonal_span_of_forall fun _ ⟨j, hj⟩ ↦ by
      subst hj
      have ho := hvarphi_ortho (U j) R₀ (hUR j)
      rw [hv_eq j, hyR_eq, areOrthogonalProj_unitVec_iff] at ho; exact ho
    have hyQ_mem : yQ ∈ S'ᗮ := mem_orthogonal_span_of_forall fun _ ⟨j, hj⟩ ↦ by
      subst hj
      have ho := hvarphi_ortho (U j) Q₀ (hUQ j)
      rw [hv_eq j, hyQ_eq, areOrthogonalProj_unitVec_iff] at ho; exact ho
    have hyP_mem : yP ∈ S'ᗮ := mem_orthogonal_span_of_forall fun _ ⟨j, hj⟩ ↦ by
      subst hj
      have ho := hvarphi_ortho (U j) P₀ (hUP j)
      rw [hv_eq j, hyP_eq, areOrthogonalProj_unitVec_iff] at ho; exact ho
    have hyRQ_ne : rankOneProjOfUnitVec yR hyR ≠ rankOneProjOfUnitVec yQ hyQ := by
      rw [← hyR_eq, ← hyQ_eq]; exact hvarphi_inj.ne hRQ
    have hspan_le : Submodule.span ℝ ({yR, yQ} : Set (EuclideanSpace ℝ (Fin n))) ≤ S'ᗮ :=
      Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
    have hspan_eq : Submodule.span ℝ ({yR, yQ} : Set (EuclideanSpace ℝ (Fin n))) = S'ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hspan_le
        ((finrank_span_pair_unitVec_of_ne hyR hyQ hyRQ_ne).trans hfin_orth'.symm)
    have hyP_span : yP ∈ Submodule.span ℝ ({yR, yQ} : Set (EuclideanSpace ℝ (Fin n))) :=
      hspan_eq ▸ hyP_mem
    have hspan_sup : Submodule.span ℝ ({yR, yQ} : Set (EuclideanSpace ℝ (Fin n))) =
        Submodule.span ℝ {yR} ⊔ Submodule.span ℝ {yQ} := by
      rw [← Set.singleton_union, Submodule.span_union]
    rw [hspan_sup] at hyP_span
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := Submodule.mem_sup.mp hyP_span
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨b', rfl⟩ := Submodule.mem_span_singleton.mp hw₂
    rw [hyP_eq, hyR_eq, hyQ_eq, range_mulVecLin_rankOneProjOfUnitVec,
      range_mulVecLin_rankOneProjOfUnitVec, range_mulVecLin_rankOneProjOfUnitVec,
      Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_sup.mpr ⟨a • yR.ofLp, Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _),
      b' • yQ.ofLp, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext i; exact congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hw_eq

private lemma continuous_symmConj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun X : SymmetricMatrix n ↦ symmConj A X) := by
  refine continuous_induced_rng.mpr ?_
  have hfun : (fun X : SymmetricMatrix n ↦
      ((symmConj A X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) =
      fun X : SymmetricMatrix n ↦ A * (X : Matrix (Fin n) (Fin n) ℝ) * Aᵀ := by
    ext X i j; rw [coe_symmConj]
  change Continuous (fun X : SymmetricMatrix n ↦
    ((symmConj A X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))
  rw [hfun]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

private lemma orderEmb_fixes_proj_ray_Icc_half_one {n : ℕ} (hn : 2 ≤ n)
    {ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hψ : IsOrderEmbeddingOn (Set.Icc 0 1) ψ)
    (h0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hhalf : ψ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1)
    (h1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩)
    (hconthalf : ContinuousAt ψ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩)
    {f : RankOneProj n → ℝ → ℝ}
    (hf : ∀ P : RankOneProj n,
      StrictMonoOn (f P) (Set.Icc 0 1) ∧
      Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      f P 0 = 0 ∧ f P 1 = 1 ∧
      ψ ⟨P.1, proj_mem_Icc_zero_one P⟩ = P.1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        ψ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • P.1) :
    ∀ (R : RankOneProj n) (t : ℝ) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1),
      ψ ⟨t • R.1, smul_proj_mem_Icc_zero_one R ⟨by linarith [ht.1], ht.2⟩⟩ = t • R.1 := by
  obtain ⟨hitem1, _, _, hhalf_add⟩ :=
    corollary_servkia hψ h0 hhalf h1 hcont0 hconthalf hf
  intro R t ht
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · exact (hitem1 R).2.2
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have heq : (⟨(1 : ℝ) • R.1, smul_proj_mem_Icc_zero_one R ⟨by linarith [ht.1], ht.2⟩⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨R.1, proj_mem_Icc_zero_one R⟩ :=
      Subtype.ext (one_smul ℝ R.1)
    rw [heq, one_smul]; exact (hf R).2.2.2.2.1
  have hiff_le : ∀ {s : ℝ}, 1 / 2 < s → s < 1 →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), f R p ≤ s ↔ p ≤ s := by
    intro s hs0 hs1 p hp
    obtain ⟨P, Q, hPQ, hmik⟩ := lemma_mikmik hn R ⟨hs0, hs1⟩
    calc f R p ≤ s
      _ ↔ f R p • R.1 ≤ (1 / 2 : ℝ) • P.1 + Q.1 := (hmik (f R p)).symm
      _ ↔ ψ ⟨p • R.1, smul_proj_mem_Icc_zero_one R hp⟩ ≤
            ψ ⟨(1 / 2 : ℝ) • P.1 + Q.1, half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ := by
          rw [(hf R).2.2.2.2.2 p hp, hhalf_add P Q hPQ]
      _ ↔ p • R.1 ≤ (1 / 2 : ℝ) • P.1 + Q.1 :=
          (isOrderEmbeddingOn_iff.mp hψ _ _).symm
      _ ↔ p ≤ s := hmik p
  have hw_eq : f R t = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw_gt_half : 1 / 2 < f R t := by
        rw [← (hitem1 R).1]
        exact (hf R).1 ⟨by norm_num, by norm_num⟩ ht_Icc ht_gt
      let s : ℝ := (f R t + t) / 2
      have hs0 : 1 / 2 < s := by dsimp only [s]; linarith
      have hs1 : s < 1 := by dsimp only [s]; linarith
      have hts := (hiff_le hs0 hs1 t ht_Icc).mp (by dsimp only [s]; linarith)
      dsimp only [s] at hts; linarith
    · have hw_lt_one : f R t < 1 := by
        rw [← (hf R).2.2.2.1]
        exact (hf R).1 ht_Icc ⟨zero_le_one, le_rfl⟩ ht_lt
      let s : ℝ := (t + f R t) / 2
      have hs0 : 1 / 2 < s := by dsimp only [s]; linarith
      have hs1 : s < 1 := by dsimp only [s]; linarith
      have hts := (hiff_le hs0 hs1 t ht_Icc).mpr (by dsimp only [s]; linarith)
      dsimp only [s] at hts; linarith
  rw [(hf R).2.2.2.2.2 t ht_Icc, hw_eq]

private lemma proj_le_one_sub_of_ortho {n : ℕ} {P Q : RankOneProj n}
    (hQP : AreOrthogonalProj Q P) : Q.1 ≤ 1 - P.1 := by
  have h1 : (Q.1 : Matrix (Fin n) (Fin n) ℝ) * P.1 = 0 := areOrthogonalProj_iff.mp hQP
  have h2 : (P.1 : Matrix (Fin n) (Fin n) ℝ) * Q.1 = 0 := by
    have hT := congr_arg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm Q.1).eq,
      (symm_isSymm P.1).eq] at hT
  let E : Matrix (Fin n) (Fin n) ℝ := (1 : SymmetricMatrix n) - (Q.1 + P.1)
  have hE_symm : E.IsSymm := symm_isSymm ((1 : SymmetricMatrix n) - (Q.1 + P.1))
  have hE_herm : E.IsHermitian := symm_isHermitian ((1 : SymmetricMatrix n) - (Q.1 + P.1))
  have hE_idem : E * E = E := by
    dsimp only [E]; rw [coe_one_symm]
    calc ((1 : Matrix (Fin n) (Fin n) ℝ) - (Q.1 + P.1)) * (1 - (Q.1 + P.1))
      _ = 1 - (Q.1 + P.1) - (Q.1 + P.1) +
            (Q.1 * Q.1 + Q.1 * P.1 + P.1 * Q.1 + P.1 * P.1) := by noncomm_ring
      _ = 1 - (Q.1 + P.1) := by rw [Q.2.1, P.2.1, h1, h2]; abel
  have hE_nonneg : 0 ≤ (1 : SymmetricMatrix n) - (Q.1 + P.1) := by
    rw [symm_le_iff, coe_sub_symm, coe_zero_symm, sub_zero]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hE_herm fun v ↦ ?_
    have hq : star v ⬝ᵥ E *ᵥ v = (E *ᵥ v) ⬝ᵥ (E *ᵥ v) := by
      calc star v ⬝ᵥ E *ᵥ v
        _ = v ⬝ᵥ (E * E) *ᵥ v := by rw [star_trivial, hE_idem]
        _ = (v ᵥ* E) ⬝ᵥ (E *ᵥ v) := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = (Eᵀ *ᵥ v) ⬝ᵥ (E *ᵥ v) := by rw [← Matrix.mulVec_transpose]
        _ = (E *ᵥ v) ⬝ᵥ (E *ᵥ v) := by rw [hE_symm.eq]
    change 0 ≤ star v ⬝ᵥ E *ᵥ v
    rw [hq]; exact dotProduct_self_star_nonneg (E *ᵥ v)
  have hle : Q.1 + P.1 ≤ 1 := sub_nonneg.mp hE_nonneg
  exact le_sub_iff_add_le.mpr hle

private lemma orderEmb_fixes_one_sub_proj {n : ℕ}
    {ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hψ : IsOrderEmbeddingOn (Set.Icc 0 1) ψ)
    (h0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩)
    (hproj : ∀ P : RankOneProj n, ψ ⟨P.1, proj_mem_Icc_zero_one P⟩ = P.1)
    (P : RankOneProj n) :
    ψ ⟨1 - P.1, one_sub_mem_Icc_zero_one_iff.mpr (proj_mem_Icc_zero_one P)⟩ = 1 - P.1 := by
  let M : SymmetricMatrix n :=
    ψ ⟨1 - P.1, one_sub_mem_Icc_zero_one_iff.mpr (proj_mem_Icc_zero_one P)⟩
  have hM0 : 0 ≤ M := by
    calc (0 : SymmetricMatrix n) = ψ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
      _ ≤ M := (isOrderEmbeddingOn_iff.mp hψ ⟨0, zero_mem_Icc_zero_one⟩ _).mp
          (one_sub_mem_Icc_zero_one_iff.mpr (proj_mem_Icc_zero_one P)).1
  have hM1 : M ≤ 1 := by
    calc M ≤ ψ ⟨1, one_mem_Icc_zero_one⟩ :=
          (isOrderEmbeddingOn_iff.mp hψ _ ⟨1, one_mem_Icc_zero_one⟩).mp
            (one_sub_mem_Icc_zero_one_iff.mpr (proj_mem_Icc_zero_one P)).2
      _ = 1 := h1
  obtain ⟨x, hx, hPx⟩ := exists_rankOneProjOfUnitVec P
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := unitVec_dotProduct_self_n x hx
  have h1M_nonneg : 0 ≤ 1 - M := sub_nonneg.mpr hM1
  have h1M_pd : ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp h1M_nonneg
  have h1M_le_P : 1 - M ≤ P.1 := by
    rw [symm_le_iff_dotProduct_n]; intro v
    let c : ℝ := x.ofLp ⬝ᵥ v
    let w : Fin n → ℝ := v - c • x.ofLp
    have hxw : x.ofLp ⬝ᵥ w = 0 := by
      dsimp only [w, c]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hx_dot, mul_one, sub_self]
    have h1Mw : ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
      by_cases hw0 : w = 0
      · rw [hw0, Matrix.mulVec_zero]
      · let y : EuclideanSpace ℝ (Fin n) :=
          ‖WithLp.toLp 2 w‖⁻¹ • WithLp.toLp 2 w
        have hy_ne : ‖WithLp.toLp 2 w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0' ↦
          hw0 (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0') i)
        have hy : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ hy_ne]
        let Q : RankOneProj n := rankOneProjOfUnitVec y hy
        have hy_dot : y.ofLp ⬝ᵥ y.ofLp = 1 := unitVec_dotProduct_self_n y hy
        have hQP : AreOrthogonalProj Q P := by
          rw [hPx, areOrthogonalProj_unitVec_iff]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          have hyx : y.ofLp ⬝ᵥ x.ofLp = 0 := by
            rw [show y.ofLp = ‖WithLp.toLp 2 w‖⁻¹ • w from rfl, smul_dotProduct, smul_eq_mul]
            have : x.ofLp ⬝ᵥ w = w ⬝ᵥ x.ofLp := dotProduct_comm _ _
            rw [← this, hxw, mul_zero]
          simpa [dotProduct] using hyx
        have hQM : Q.1 ≤ M := by
          rw [← hproj Q]
          exact (isOrderEmbeddingOn_iff.mp hψ ⟨Q.1, proj_mem_Icc_zero_one Q⟩ _).mp
            (proj_le_one_sub_of_ortho hQP)
        have h1M_le_1Q : 1 - M ≤ 1 - Q.1 := sub_le_sub_left hQM 1
        have hy_dot0 :
            y.ofLp ⬝ᵥ ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp = 0 := by
          have hlo := symm_le_iff_dotProduct_n.mp h1M_nonneg y.ofLp
          rw [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero] at hlo
          have hqq : y.ofLp ⬝ᵥ ((Q.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp) = 1 := by
            rw [dotProduct_rankOneProjOfUnitVec_n y hy, hy_dot, one_pow]
          have hhi : y.ofLp ⬝ᵥ ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
              y.ofLp ≤ 0 := by
            have hh := symm_le_iff_dotProduct_n.mp h1M_le_1Q y.ofLp
            simp only [coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec,
              dotProduct_sub, hy_dot] at hh ⊢
            rw [hqq, sub_self] at hh
            exact hh
          linarith
        have h1My : ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp = 0 :=
          (h1M_pd.dotProduct_mulVec_zero_iff).mp (by simpa using hy_dot0)
        have hw_eq : w = ‖WithLp.toLp 2 w‖ • y.ofLp := by
          ext i; simp only [y, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
        rw [hw_eq, Matrix.mulVec_smul, h1My, smul_zero]
    have hv_decomp : v = c • x.ofLp + w := by simp [w]
    have hdot_wx : w ⬝ᵥ ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (c • x.ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← (symm_isSymm (1 - M)).eq, Matrix.vecMul_transpose]
      have hcomm : ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w ⬝ᵥ
          (c • x.ofLp) = 0 := by rw [h1Mw, zero_dotProduct]
      exact hcomm
    have hdot_v : v ⬝ᵥ ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
        c ^ 2 * (x.ofLp ⬝ᵥ ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          x.ofLp) := by
      conv_lhs => rw [hv_decomp]
      rw [Matrix.mulVec_add, h1Mw, add_zero, add_dotProduct, hdot_wx, add_zero,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hx_quad_le : x.ofLp ⬝ᵥ ((1 - M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        x.ofLp ≤ 1 := by
      have hMx := symm_le_iff_dotProduct_n.mp hM0 x.ofLp
      rw [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero] at hMx
      rw [coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        hx_dot]
      linarith
    have hP_quad : v ⬝ᵥ (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = c ^ 2 := by
      rw [hPx, dotProduct_rankOneProjOfUnitVec_n x hx v]
    rw [hdot_v, hP_quad]
    exact mul_le_of_le_one_right (sq_nonneg c) hx_quad_le
  obtain ⟨a, ha_mem, ha_eq⟩ := eq_smul_rankOneProj_of_le (R := P) h1M_nonneg h1M_le_P
  let t : ℝ := 1 - a
  have ht_nonneg : 0 ≤ t := sub_nonneg.mpr ha_mem.2
  have hM_eq : M = (1 - P.1) + t • P.1 := by
    have h1 : M = 1 - a • P.1 := by
      calc M = 1 - (1 - M) := (sub_sub_cancel 1 M).symm
        _ = 1 - a • P.1 := by rw [ha_eq]
    rw [h1]; dsimp only [t]; rw [sub_smul, one_smul]; abel
  have ht_eq0 : t = 0 := by
    by_contra ht_ne0
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht_ne0)
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (t / 2) (by positivity)
    let p : ℝ := min (1 / 2 : ℝ) (δ / (2 * (‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1)))
    have hp_pos : 0 < p := by
      have hden : 0 < 2 * (‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1) := by positivity
      exact lt_min (by norm_num) (div_pos hδ_pos hden)
    have hp_le1 : p ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_le1⟩
    let X : Set.Icc (0 : SymmetricMatrix n) 1 := ⟨p • P.1, smul_proj_mem_Icc_zero_one P hp_mem⟩
    have hX_dist : dist X ⟨0, zero_mem_Icc_zero_one⟩ < δ := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm]
      simp only [X, coe_smul_symm, coe_zero_symm, sub_zero, norm_smul,
        Real.norm_of_nonneg hp_pos.le]
      have hp_le_d : p ≤ δ / (2 * (‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1)) := min_le_right _ _
      have h1 : ‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ <
          2 * (‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1) := by
        linarith [norm_nonneg (P.1 : Matrix (Fin n) (Fin n) ℝ)]
      calc p * ‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖
        _ ≤ (δ / (2 * (‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1))) *
              ‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
            mul_le_mul_of_nonneg_right hp_le_d (norm_nonneg _)
        _ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            exact mul_lt_mul_of_pos_left h1 hδ_pos
    have hψX_norm : ‖(ψ X : Matrix (Fin n) (Fin n) ℝ)‖ ≤ t / 2 := by
      have hd := hδ hX_dist
      rw [h0, Subtype.dist_eq, dist_eq_norm, coe_zero_symm, sub_zero] at hd
      exact hd.le
    have hψX_le_half : ψ X ≤ (t / 2 : ℝ) • 1 := by
      have h := (norm_sub_le_iff_Icc_smul_one (by positivity : (0 : ℝ) ≤ t / 2)
        (X := ψ X) (A := 0)).mp (by simpa using hψX_norm)
      simpa using h.2
    have h0ψX : 0 ≤ ψ X := by
      calc (0 : SymmetricMatrix n) = ψ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
        _ ≤ ψ X := (isOrderEmbeddingOn_iff.mp hψ ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
    have hψX_le_P : ψ X ≤ P.1 := by
      calc ψ X ≤ ψ ⟨P.1, proj_mem_Icc_zero_one P⟩ :=
            (isOrderEmbeddingOn_iff.mp hψ X ⟨P.1, proj_mem_Icc_zero_one P⟩).mp
              ((smul_le_smul_left_n P.2.nonneg hp_le1).trans_eq (one_smul ℝ P.1))
        _ = P.1 := hproj P
    obtain ⟨c, _, hc_eq⟩ := eq_smul_rankOneProj_of_le (R := P) h0ψX hψX_le_P
    have hc_le : c ≤ t / 2 := by
      have hq := symm_le_iff_dotProduct_n.mp hψX_le_half x.ofLp
      rw [hc_eq, coe_smul_symm, coe_smul_symm, coe_one_symm, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hPx, rankOneProjOfUnitVec_mulVec_self_n x hx,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx_dot,
        mul_one, mul_one] at hq
      exact hq
    have hψX_le_M : ψ X ≤ M := by
      calc ψ X = c • P.1 := hc_eq
        _ ≤ t • P.1 := smul_le_smul_left_n P.2.nonneg (by linarith)
        _ ≤ (1 - P.1) + t • P.1 := le_add_of_nonneg_left (sub_nonneg.mpr P.2.le_one)
        _ = M := hM_eq.symm
    have hp_le_1P : p • P.1 ≤ 1 - P.1 :=
      (isOrderEmbeddingOn_iff.mp hψ X _).mpr hψX_le_M
    have hq := symm_le_iff_dotProduct_n.mp hp_le_1P x.ofLp
    rw [coe_smul_symm, coe_sub_symm, coe_one_symm, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, hPx, rankOneProjOfUnitVec_mulVec_self_n x hx, dotProduct_smul,
      dotProduct_sub, smul_eq_mul, hx_dot, mul_one, sub_self] at hq
    linarith
  change M = 1 - P.1
  rw [hM_eq, ht_eq0, zero_smul, add_zero]

end PropositionNiceHelpers

section PropositionNice

/-- **Proposition `nice`**: Every order embedding `φ : [0, I] → S_n` (`3 ≤ n`) fixing `0`,
`(1/2) I`, and `I` and continuous at `0`, `(1/2) I`, and `I` is orthogonal conjugation
`X ↦ O * X * Oᵀ`. -/
theorem proposition_nice {n : ℕ} (hn : 3 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hhalf : φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hconthalf : ContinuousAt φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ X : Set.Icc (0 : SymmetricMatrix n) 1,
        (φ X : Matrix (Fin n) (Fin n) ℝ) =
          (O : Matrix (Fin n) (Fin n) ℝ) * X.1 * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  obtain ⟨varphi, f, hvarphi_inj, hf⟩ := corollary_posl2 hφ h0 h1 hcont0 hcont1
  obtain ⟨_, hvarphi_ortho, _, _⟩ :=
    corollary_servkia hφ h0 hhalf h1 hcont0 hconthalf hf
  have hcol := nice_collinear_of_ortho_inj (by omega : 2 ≤ n) hvarphi_inj hvarphi_ortho
  obtain ⟨O, hO⟩ :=
    exists_orthogonal_conj_of_rankOneProj_map hn varphi hvarphi_inj hvarphi_ortho hcol
  let O_inv : Matrix.orthogonalGroup (Fin n) ℝ := O⁻¹
  have hO_inv_coe : (O_inv : Matrix (Fin n) (Fin n) ℝ) =
      (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    change (star (O : Matrix (Fin n) (Fin n) ℝ)) = (O : Matrix (Fin n) (Fin n) ℝ)ᵀ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun X ↦ symmConj (O : Matrix (Fin n) (Fin n) ℝ)ᵀ (φ X)
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    rw [isOrderEmbeddingOn_iff.mp hφ X Y]
    change φ X ≤ φ Y ↔ symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) (φ X) ≤
      symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) (φ Y)
    exact (symmConj_le_iff O_inv (φ X) (φ Y)).symm
  have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [ψ, h0]
  have hψ1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1 := by
    change symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) (φ ⟨1, one_mem_Icc_zero_one⟩) = 1
    rw [h1, symmConj_one_of_mem]
  have hψhalf : ψ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1 := by
    dsimp only [ψ]; rw [hhalf, symmConj_smul]
    change (1 / 2 : ℝ) • symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) 1 = (1 / 2 : ℝ) • 1
    rw [symmConj_one_of_mem]
  have hψ_cont : ∀ X₀ : Set.Icc (0 : SymmetricMatrix n) 1,
      ContinuousAt φ X₀ → ContinuousAt ψ X₀ := fun X₀ hX₀ ↦
    (continuous_symmConj (O : Matrix (Fin n) (Fin n) ℝ)ᵀ).continuousAt.comp hX₀
  have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ := hψ_cont _ hcont0
  have hψ_conthalf : ContinuousAt ψ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ :=
    hψ_cont _ hconthalf
  have hψ_cont1 : ContinuousAt ψ ⟨1, one_mem_Icc_zero_one⟩ := hψ_cont _ hcont1
  have hf_ψ : ∀ P : RankOneProj n,
      StrictMonoOn (f P) (Set.Icc 0 1) ∧
      Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      f P 0 = 0 ∧ f P 1 = 1 ∧
      ψ ⟨P.1, proj_mem_Icc_zero_one P⟩ = P.1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        ψ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • P.1 := fun P ↦ by
    have hP_conj : symmConj (O : Matrix (Fin n) (Fin n) ℝ)ᵀ (varphi P).1 = P.1 := by
      have heq : (varphi P).1 = symmConj (O : Matrix (Fin n) (Fin n) ℝ) P.1 := by
        apply ext_symm; rw [coe_symmConj]; exact hO P
      rw [heq, symmConj_transpose_self]
    refine ⟨(hf P).1, (hf P).2.1, (hf P).2.2.1, (hf P).2.2.2.1, ?_, fun t ht ↦ ?_⟩
    · dsimp only [ψ]; rw [(hf P).2.2.2.2.1, hP_conj]
    · dsimp only [ψ]; rw [(hf P).2.2.2.2.2 t ht, symmConj_smul, hP_conj]
  have hψ_half_one := orderEmb_fixes_proj_ray_Icc_half_one (by omega : 2 ≤ n)
    hψ_emb hψ0 hψhalf hψ1 hψ_cont0 hψ_conthalf hf_ψ
  have hψ_one_sub : ∀ P : RankOneProj n,
      ψ ⟨1 - P.1, one_sub_mem_Icc_zero_one_iff.mpr (proj_mem_Icc_zero_one P)⟩ = 1 - P.1 :=
    orderEmb_fixes_one_sub_proj hψ_emb hψ0 hψ1 hψ_cont0 fun P ↦ (hf_ψ P).2.2.2.2.1
  let invMap : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
    fun X ↦ ⟨1 - X.1, one_sub_mem_Icc_zero_one_iff.mpr X.2⟩
  have hinv_cont : Continuous invMap :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  let η : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun X ↦ 1 - ψ (invMap X)
  have hη_emb : IsOrderEmbeddingOn (Set.Icc 0 1) η := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [η, invMap]; rw [sub_le_sub_iff_left, ← isOrderEmbeddingOn_iff.mp hψ_emb]
    change (X : SymmetricMatrix n) ≤ Y ↔ 1 - (Y : SymmetricMatrix n) ≤ 1 - X
    rw [sub_le_sub_iff_left]
  have hη0 : η ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [η]
    have heq : invMap ⟨0, zero_mem_Icc_zero_one⟩ = ⟨1, one_mem_Icc_zero_one⟩ :=
      Subtype.ext (sub_zero 1)
    rw [heq, hψ1, sub_self]
  have hηhalf : η ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1 := by
    dsimp only [η]
    have heq : invMap ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ =
        ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ := Subtype.ext (by
      apply ext_symm; ext i j; simp [invMap]; ring)
    rw [heq, hψhalf]
    apply ext_symm; ext i j; simp; ring
  have hη1 : η ⟨1, one_mem_Icc_zero_one⟩ = 1 := by
    dsimp only [η]
    have heq : invMap ⟨1, one_mem_Icc_zero_one⟩ = ⟨0, zero_mem_Icc_zero_one⟩ :=
      Subtype.ext (sub_self 1)
    rw [heq, hψ0, sub_zero]
  have hη_cont0 : ContinuousAt η ⟨0, zero_mem_Icc_zero_one⟩ := by
    have heq : invMap ⟨0, zero_mem_Icc_zero_one⟩ = ⟨1, one_mem_Icc_zero_one⟩ :=
      Subtype.ext (sub_zero 1)
    exact continuousAt_const.sub
      (ContinuousAt.comp (g := ψ) (heq ▸ hψ_cont1) hinv_cont.continuousAt)
  have hη_conthalf : ContinuousAt η ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ := by
    have heq : invMap ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ =
        ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ := Subtype.ext (by
      apply ext_symm; ext i j; simp [invMap]; ring)
    have hψ_inv : ContinuousAt ψ (invMap ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩) := by
      rw [heq]; exact hψ_conthalf
    exact continuousAt_const.sub (ContinuousAt.comp (g := ψ) hψ_inv hinv_cont.continuousAt)
  have hη_cont1 : ContinuousAt η ⟨1, one_mem_Icc_zero_one⟩ := by
    have heq : invMap ⟨1, one_mem_Icc_zero_one⟩ = ⟨0, zero_mem_Icc_zero_one⟩ :=
      Subtype.ext (sub_self 1)
    exact continuousAt_const.sub
      (ContinuousAt.comp (g := ψ) (heq ▸ hψ_cont0) hinv_cont.continuousAt)
  obtain ⟨varphiη, fη, _, hfη⟩ := corollary_posl2 hη_emb hη0 hη1 hη_cont0 hη_cont1
  have hvarphiη_id : ∀ P : RankOneProj n, varphiη P = P := fun P ↦ by
    apply Subtype.ext
    rw [← (hfη P).2.2.2.2.1]
    dsimp only [η, invMap]; rw [hψ_one_sub P, sub_sub_cancel]
  have hfη' : ∀ P : RankOneProj n,
      StrictMonoOn (fη P) (Set.Icc 0 1) ∧
      Set.MapsTo (fη P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      fη P 0 = 0 ∧ fη P 1 = 1 ∧
      η ⟨P.1, proj_mem_Icc_zero_one P⟩ = P.1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        η ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = fη P t • P.1 := fun P ↦ by
    have hP := hfη P
    rw [hvarphiη_id P] at hP
    exact hP
  have hη_half_one := orderEmb_fixes_proj_ray_Icc_half_one (by omega : 2 ≤ n)
    hη_emb hη0 hηhalf hη1 hη_cont0 hη_conthalf hfη'
  have hψ_one_sub_ray : ∀ (R : RankOneProj n) (t : ℝ) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1),
      ψ ⟨1 - t • R.1, one_sub_mem_Icc_zero_one_iff.mpr
        (smul_proj_mem_Icc_zero_one R ⟨by linarith [ht.1], ht.2⟩)⟩ = 1 - t • R.1 :=
    fun R t ht ↦ by
      have h1' := hη_half_one R t ht
      dsimp only [η, invMap] at h1'
      calc ψ ⟨1 - t • R.1, one_sub_mem_Icc_zero_one_iff.mpr
            (smul_proj_mem_Icc_zero_one R ⟨by linarith [ht.1], ht.2⟩)⟩
        _ = 1 - (1 - ψ ⟨1 - t • R.1, one_sub_mem_Icc_zero_one_iff.mpr
              (smul_proj_mem_Icc_zero_one R ⟨by linarith [ht.1], ht.2⟩)⟩) := by abel
        _ = 1 - t • R.1 := by rw [h1']
  have hψ_zero_half : ∀ (R : RankOneProj n) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)),
      ψ ⟨s • R.1, smul_proj_mem_Icc_zero_one R ⟨hs.1, by linarith [hs.2]⟩⟩ = s • R.1 := by
    intro R s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have hiff : ∀ {s' : ℝ}, s' ∈ Set.Icc (0 : ℝ) (1 / 2) →
        ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), f R p ≤ s' ↔ p ≤ s' := by
      intro s' hs' p hp
      let t' : ℝ := 1 - s'
      have ht' : t' ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      obtain ⟨xR, hxR, hRxR⟩ := exists_rankOneProjOfUnitVec R
      have hxR_dot : xR.ofLp ⬝ᵥ xR.ofLp = 1 := unitVec_dotProduct_self_n xR hxR
      have hle_iff : ∀ q : ℝ, q • R.1 ≤ 1 - t' • R.1 ↔ q ≤ s' := fun q ↦ by
        refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
        · have hdot := symm_le_iff_dotProduct_n.mp hq xR.ofLp
          rw [hRxR, coe_smul_symm, coe_sub_symm, coe_one_symm, coe_smul_symm,
            Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            rankOneProjOfUnitVec_mulVec_self_n xR hxR, dotProduct_smul, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, hxR_dot, mul_one, mul_one] at hdot
          dsimp only [t'] at hdot; linarith
        · have hq1 : q + t' ≤ 1 := by dsimp only [t']; linarith
          have h1R : 0 ≤ 1 - R.1 := sub_nonneg.mpr R.2.le_one
          have hrem : 0 ≤ (1 - (q + t')) • R.1 := by
            rw [symm_le_iff, coe_smul_symm, coe_zero_symm, sub_zero]
            exact (by simpa using symm_le_iff.mp R.2.nonneg :
              (R.1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul (sub_nonneg.mpr hq1)
          have hdiff : (1 - t' • R.1) - q • R.1 = (1 - R.1) + (1 - (q + t')) • R.1 := by
            simp only [sub_smul, add_smul, one_smul]; abel
          exact sub_nonneg.mp (hdiff ▸ add_nonneg h1R hrem)
      calc f R p ≤ s'
        _ ↔ f R p • R.1 ≤ 1 - t' • R.1 := (hle_iff (f R p)).symm
        _ ↔ ψ ⟨p • R.1, smul_proj_mem_Icc_zero_one R hp⟩ ≤
              ψ ⟨1 - t' • R.1, one_sub_mem_Icc_zero_one_iff.mpr
                (smul_proj_mem_Icc_zero_one R ⟨by linarith [ht'.1], ht'.2⟩)⟩ := by
            rw [(hf_ψ R).2.2.2.2.2 p hp, hψ_one_sub_ray R t' ht']
        _ ↔ p • R.1 ≤ 1 - t' • R.1 := (isOrderEmbeddingOn_iff.mp hψ_emb _ _).symm
        _ ↔ p ≤ s' := hle_iff p
    have hf_le : f R s ≤ s := (hiff hs s hs_Icc).mpr le_rfl
    have hf_ge : s ≤ f R s := by
      by_contra hlt; push Not at hlt
      let s' : ℝ := (f R s + s) / 2
      have hf0 : 0 ≤ f R s := ((hf R).2.1 hs_Icc).1
      have hs' : s' ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨by dsimp only [s']; linarith, by dsimp only [s']; linarith [hs.2]⟩
      have hss' := (hiff hs' s hs_Icc).mp (by dsimp only [s']; linarith)
      dsimp only [s'] at hss'; linarith
    rw [(hf_ψ R).2.2.2.2.2 s hs_Icc, le_antisymm hf_le hf_ge]
  refine ⟨O, eq_orthogonal_conj_of_ray_conj hφ h0 h1 O fun R t ht ↦ ?_⟩
  have hψ_ray : ψ ⟨t • R.1, smul_proj_mem_Icc_zero_one R ht⟩ = t • R.1 := by
    rcases le_total t (1 / 2) with ht1 | ht2
    · exact hψ_zero_half R t ⟨ht.1, ht1⟩
    · exact hψ_half_one R t ⟨ht2, ht.2⟩
  have hconj := congr_arg (symmConj (O : Matrix (Fin n) (Fin n) ℝ)) hψ_ray
  dsimp only [ψ] at hconj
  have hOO : (O : Matrix (Fin n) (Fin n) ℝ) * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.2
  have hleft : symmConj (O : Matrix (Fin n) (Fin n) ℝ)
      (symmConj (O : Matrix (Fin n) (Fin n) ℝ)ᵀ
        (φ ⟨t • R.1, smul_proj_mem_Icc_zero_one R ht⟩)) =
      φ ⟨t • R.1, smul_proj_mem_Icc_zero_one R ht⟩ := by
    apply ext_symm; simp only [coe_symmConj, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hOO, Matrix.mul_one, ← Matrix.mul_assoc, hOO, Matrix.one_mul]
  rw [hleft, symmConj_smul] at hconj
  exact hconj

end PropositionNice

end Papers.arxiv_2606_20126
