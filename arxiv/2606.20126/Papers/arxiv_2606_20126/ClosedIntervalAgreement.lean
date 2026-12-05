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

public import Papers.arxiv_2606_20126.MainTheorem

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Agreement Propagation from `(0, I)` to Non-Extreme Closed-Interval Points

Auxiliary boundary-agreement lemmas for Section 5, Items 5–6 (`Theorem \ref{bzgf}`,
`orderembedreal.tex`, lines 1290–1318) of Peter Šemrl's paper, proved under standard Lean axioms:

* If `f, g : [0, I] → S_n` (`n ≥ 2`) are order embeddings agreeing on `(0, I)` with `g`
  continuous on `[0, I]`, then `f(X) = g(X)` whenever `0 < X` and `X ≠ I` (`eq_on_Icc_case1`),
  and dually whenever `0 < I - X` and `X ≠ 0` (`eq_on_Icc_case2`).

## Main declarations

* `eq_on_Icc_case1`: interior-agreement propagation to `{X ∈ [0, I] : 0 < X ∧ X ≠ I}`.
* `eq_on_Icc_case2`: interior-agreement propagation to `{X ∈ [0, I] : X < I ∧ X ≠ 0}`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 5):
* Proof of `Theorem \ref{bzgf}` (lines 1305–1318): `eq_on_Icc_case1`, `eq_on_Icc_case2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
open scoped LinearAlgebra.Projectivization

section ClosedIntervalAgreementHelpers

private lemma scalar_mem_openMatrixInterval_01_ca {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t • (1 : SymmetricMatrix n) ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨by simpa [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm] using
      Matrix.PosDef.one.smul ht0, ?_⟩
  have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      (t • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (1 - t) • 1 := by ext i j; simp; ring
  rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr ht1)

private lemma symm_le_iff_dotProduct_ca {n : ℕ} {A B : SymmetricMatrix n} :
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

private lemma unitVec_dotProduct_self_ca {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h := real_inner_self_eq_norm_sq x
  rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct] using h

private lemma rankOneProjOfUnitVec_mulVec_self_ca {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  ext i
  simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
      x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, show ∑ j : Fin n, x.ofLp j * x.ofLp j = 1 from unitVec_dotProduct_self_ca x hx,
    mul_one]

private noncomputable def mapEquivHomeo {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V]
    (e : V ≃ₗ[ℝ] V) (he : Continuous e) (he_inv : Continuous e.symm) :
    ℙ ℝ V ≃ₜ ℙ ℝ V where
  toEquiv := Projectivization.mapEquiv e
  continuous_toFun := by
    change Continuous (fun p : ℙ ℝ V ↦ Projectivization.mapEquiv e p)
    rw [Projectivization.isQuotientMap_mk'.continuous_iff]
    change Continuous (fun v : {v : V // v ≠ 0} ↦
      Projectivization.mk ℝ (e v.1) (fun h ↦ v.2 (e.injective (by simpa using h))))
    exact Projectivization.continuous_mk (he.comp continuous_subtype_val) _
  continuous_invFun := by
    change Continuous (fun p : ℙ ℝ V ↦ (Projectivization.mapEquiv e).symm p)
    rw [Projectivization.isQuotientMap_mk'.continuous_iff]
    change Continuous (fun v : {v : V // v ≠ 0} ↦
      Projectivization.mk ℝ (e.symm v.1) (fun h ↦ v.2 (e.symm.injective (by simpa using h))))
    exact Projectivization.continuous_mk (he_inv.comp continuous_subtype_val) _

private lemma mul_vecMulVec_transpose_ca {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    T * Matrix.vecMulVec x x * Tᵀ = Matrix.vecMulVec (T *ᵥ x) (T *ᵥ x) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mul_symm_vecMulVec_ca {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vecMulVec x.ofLp x.ofLp * A * Matrix.vecMulVec x.ofLp x.ofLp =
      (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) • Matrix.vecMulVec x.ofLp x.ofLp := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec]
  calc ∑ k : Fin n, (∑ l : Fin n, x.ofLp i * x.ofLp l * A l k) * (x.ofLp k * x.ofLp j)
    _ = ∑ k : Fin n, ∑ l : Fin n, x.ofLp l * (A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin n, ∑ k : Fin n, x.ofLp l * (A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) :=
        Finset.sum_comm
    _ = ∑ l : Fin n, x.ofLp l * (∑ k : Fin n, A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ l : Fin n, x.ofLp l * ∑ k : Fin n, A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) :=
        (Finset.sum_mul _ _ _).symm

private lemma dense_alpha_lt_one_sub_a {n : ℕ} {X : SymmetricMatrix n} (hX1 : X ≤ 1)
    (hXne : X ≠ 1) {a : ℝ} (ha1 : a < 1) :
    Dense {P : RankOneProj n | alpha (a • 1) P X < 1 - a} := by
  have h1X_ne : ((1 : SymmetricMatrix n) - X : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := fun h0 ↦
    hXne (ext_symm (sub_eq_zero.mp h0).symm)
  have hex_y : ∃ y : EuclideanSpace ℝ (Fin n),
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y.ofLp ≠ 0 := by
    by_contra hall; push Not at hall
    apply h1X_ne; ext i j
    simpa [Matrix.mulVec_single] using congr_fun (hall (WithLp.toLp 2 (Pi.single j 1))) i
  obtain ⟨y, hy⟩ := hex_y
  have hmem_of_mulVec_ne : ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1),
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp ≠ 0 →
      alpha (a • 1) (rankOneProjOfUnitVec x hx) X < 1 - a := fun x hx hx_ne ↦ by
    let P := rankOneProjOfUnitVec x hx
    have hPxx : (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp :=
      rankOneProjOfUnitVec_mulVec_self_ca x hx
    have hx_dot := unitVec_dotProduct_self_ca x hx
    have hle : alpha (a • 1) P X ≤ 1 - a := by
      by_cases hne : {t : ℝ | a • (1 : SymmetricMatrix n) + t • P.1 ≤ X}.Nonempty
      · refine csSup_le hne fun t ht ↦ ?_
        have hq := symm_le_iff_dotProduct_ca.mp (ht.trans hX1) x.ofLp
        simp only [coe_add_symm, coe_smul_symm, coe_one_symm] at hq
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPxx,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx_dot,
          mul_one] at hq
        linarith
      · rw [alpha_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; linarith
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have haX : a • (1 : SymmetricMatrix n) ≤ X := by
      by_contra hnot
      have hsub : ∀ t : ℝ, a • (1 : SymmetricMatrix n) + t • P.1 ≤ X → t ≤ 0 := fun t ht ↦
        by_contra fun ht0 ↦ hnot ((le_add_of_nonneg_right (by
          rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
          exact P.2.posSemidef.smul (not_le.mp ht0).le)).trans ht)
      have hle0 : alpha (a • 1) P X ≤ 0 := by
        by_cases hne : {t : ℝ | a • (1 : SymmetricMatrix n) + t • P.1 ≤ X}.Nonempty
        · exact csSup_le hne hsub
        · rw [alpha_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      linarith
    have hle1 : a • (1 : SymmetricMatrix n) + (1 - a) • P.1 ≤ X := by
      rw [← heq]; exact add_alpha_smul_le P haX
    have hq := symm_le_iff_dotProduct_ca.mp hle1 x.ofLp
    simp only [coe_add_symm, coe_smul_symm, coe_one_symm] at hq
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPxx,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx_dot,
      mul_one] at hq
    have hq1 := symm_le_iff_dotProduct_ca.mp hX1 x.ofLp
    rw [coe_one_symm, Matrix.one_mulVec, hx_dot] at hq1
    have hdot0 : x.ofLp ⬝ᵥ
        ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_dot]; linarith
    have hps : ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      simpa using symm_le_iff.mp hX1
    have hH := hps.isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let w : Fin n → ℝ := Uᵀ *ᵥ x.ofLp
    have hstar : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
      simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hsum : ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 = 0 := by
      have h1 : x.ofLp ⬝ᵥ
          ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp =
          ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 := by
        conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
        rw [hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose U x.ofLp]
        simp [w, dotProduct, Matrix.mulVec_diagonal, mul_left_comm, sq]
      linarith
    have hterm : ∀ i : Fin n, hH.eigenvalues i * w i = 0 := fun i ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hps.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
      rcases mul_eq_zero.mp h0 with h1 | h2
      · simp [h1]
      · simp [sq_eq_zero_iff.mp h2]
    have hmul0 : ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp =
        0 := by
      rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, hstar, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by ext i; simp [Matrix.mulVec_diagonal, hterm i]
      rw [hdiag, Matrix.mulVec_zero]
    exact hx_ne hmul0
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun P ↦ mem_closure_iff_seq_limit.mpr ?_
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  by_cases hx_ne : ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp ≠ 0
  · exact ⟨fun _ ↦ rankOneProjOfUnitVec x hx, fun _ ↦ hmem_of_mulVec_ne x hx hx_ne,
      tendsto_const_nhds⟩
  · push Not at hx_ne
    let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x + (1 / (k + 1 : ℝ)) • y
    have hw_mul : ∀ k : ℕ, ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (w k).ofLp ≠ 0 := fun k ↦ by
      have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (w k).ofLp =
          (1 / (k + 1 : ℝ)) • (((1 : Matrix (Fin n) (Fin n) ℝ) -
            (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y.ofLp) := by
        simp [w, Matrix.mulVec_add, Matrix.mulVec_smul, hx_ne]
      rw [h1]; exact smul_ne_zero (by positivity) hy
    have hw_norm_pos : ∀ k : ℕ, 0 < ‖w k‖ := fun k ↦ norm_pos_iff.mpr fun h0 ↦ hw_mul k (by
      have h0' : (w k).ofLp = 0 := congrArg WithLp.ofLp h0
      rw [h0', Matrix.mulVec_zero])
    let xseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖w k‖⁻¹ • w k
    have hxseq_norm : ∀ k : ℕ, ‖xseq k‖ = 1 := fun k ↦ by
      simp [xseq, norm_smul, inv_mul_cancel₀ (hw_norm_pos k).ne']
    let Qseq : ℕ → RankOneProj n := fun k ↦ rankOneProjOfUnitVec (xseq k) (hxseq_norm k)
    have hQ_mem : ∀ k : ℕ, Qseq k ∈ {P : RankOneProj n | alpha (a • 1) P X < 1 - a} := fun k ↦ by
      refine hmem_of_mulVec_ne (xseq k) (hxseq_norm k) ?_
      have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (xseq k).ofLp = ‖w k‖⁻¹ • (((1 : Matrix (Fin n) (Fin n) ℝ) -
            (X : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (w k).ofLp) := by simp [xseq, Matrix.mulVec_smul]
      rw [h1]; exact smul_ne_zero (inv_ne_zero (hw_norm_pos k).ne') (hw_mul k)
    have hw_tend : Filter.Tendsto w Filter.atTop (nhds x) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ)) • y) Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := y))
      simpa [w] using (tendsto_const_nhds (x := x)).add h1
    have hxseq_tend : Filter.Tendsto xseq Filter.atTop (nhds x) := by
      have hnorm : Filter.Tendsto (fun k ↦ ‖w k‖) Filter.atTop (nhds ‖x‖) :=
        (continuous_norm.tendsto x).comp hw_tend
      rw [hx] at hnorm
      simpa [xseq] using (hnorm.inv₀ one_ne_zero).smul hw_tend
    have hQ_tend : Filter.Tendsto Qseq Filter.atTop (nhds (rankOneProjOfUnitVec x hx)) := by
      rw [tendsto_subtype_rng, tendsto_subtype_rng]
      change Filter.Tendsto (fun k i j ↦ (xseq k).ofLp i * (xseq k).ofLp j)
        Filter.atTop (nhds (fun i j ↦ x.ofLp i * x.ofLp j))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      have hc : ∀ i₀ : Fin n, Filter.Tendsto (fun k ↦ (xseq k).ofLp i₀)
          Filter.atTop (nhds (x.ofLp i₀)) := fun i₀ ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).tendsto x).comp hxseq_tend
      exact (hc i).mul (hc j)
    exact ⟨Qseq, hQ_mem, hQ_tend⟩

private lemma add_smul_proj_mem_openMatrixInterval {n : ℕ} {a s : ℝ} (ha0 : 0 < a) (hs0 : 0 ≤ s)
    (hsa : s < 1 - a) (P : RankOneProj n) :
    a • (1 : SymmetricMatrix n) + s • P.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨?_, ?_⟩
  · rw [coe_zero_symm, sub_zero, coe_add_symm, coe_smul_symm, coe_one_symm, coe_smul_symm]
    exact (Matrix.PosDef.one.smul ha0).add_posSemidef (P.2.posSemidef.smul hs0)
  · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
        (a • (1 : SymmetricMatrix n) + s • P.1 : SymmetricMatrix n) =
        (1 - a - s) • 1 + s • ((1 : Matrix (Fin n) (Fin n) ℝ) - P.1) := by ext i j; simp; ring
    rw [hmat]; exact (Matrix.PosDef.one.smul (by linarith)).add_posSemidef
      ((symm_le_iff.mp P.2.le_one).smul hs0)

end ClosedIntervalAgreementHelpers

section ClosedIntervalAgreementTheorems

/-- If two order embeddings `f, g : [0, I] → S_n` (`n ≥ 2`) agree on `(0, I)` and `g` is
continuous on `[0, I]`, then `f(X) = g(X)` for every `X ∈ [0, I]` with `0 < X` and `X ≠ I`. -/
theorem eq_on_Icc_case1 {n : ℕ} (hn : 2 ≤ n)
    {f g : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hf : IsOrderEmbeddingOn (Set.Icc 0 1) f)
    (hg : IsOrderEmbeddingOn (Set.Icc 0 1) g)
    (hg_cont : Continuous g)
    (hagree : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → f Y = g Y)
    {X : Set.Icc (0 : SymmetricMatrix n) 1}
    (hX0 : StrictlyLoewnerLT 0 X.1) (hX1 : X.1 ≠ 1) :
    f X = g X := by
  have ha_ex : ∃ a ∈ Set.Ioo (0 : ℝ) 1, StrictlyLoewnerLT (a • 1) X.1 := by
    have hcont_t : Continuous (fun t : ℝ ↦ X.1 - t • (1 : SymmetricMatrix n)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hnhds := (hcont_t.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      ((isOpen_strictlyLoewnerLT_left 0).mem_nhds (by simpa using hX0))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let a : ℝ := min (ε / 2) (1 / 2)
    refine ⟨a, ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      ?_⟩
    have ha_ball : a ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (lt_min (by positivity) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    simpa [strictlyLoewnerLT_iff] using hball ha_ball
  obtain ⟨a, ⟨ha0, ha1⟩, haX⟩ := ha_ex
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have ha_Icc : a • (1 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
    openMatrixInterval_subset_Icc 0 1 (scalar_mem_openMatrixInterval_01_ca ha0 ha1)
  let τ : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 := fun Z ↦
    ⟨a • 1 + (1 - a) • Z.1, by
      refine ⟨add_nonneg ha_Icc.1 (by
        rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
        have hZ : ((Z.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
          simpa using symm_le_iff.mp Z.2.1
        exact hZ.smul h1a_pos.le), ?_⟩
      have hle : a • (1 : SymmetricMatrix n) + (1 - a) • Z.1 ≤ a • 1 + (1 - a) • 1 := by
        refine add_le_add_right ?_ _
        rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← smul_sub]
        exact (symm_le_iff.mp Z.2.2).smul h1a_pos.le
      have hsum1 : a • (1 : SymmetricMatrix n) + (1 - a) • 1 = 1 := by
        rw [← add_smul, add_sub_cancel, one_smul]
      exact hle.trans_eq hsum1⟩
  have hτ_cont : Continuous τ := Continuous.subtype_mk
    (continuous_const.add ((continuous_const : Continuous fun _ :
      Set.Icc (0 : SymmetricMatrix n) 1 ↦ 1 - a).smul continuous_subtype_val)) _
  have hτ_le_iff : ∀ Z₁ Z₂ : Set.Icc (0 : SymmetricMatrix n) 1,
      Z₁ ≤ Z₂ ↔ τ Z₁ ≤ τ Z₂ := fun Z₁ Z₂ ↦ by
    change Z₁.1 ≤ Z₂.1 ↔ a • 1 + (1 - a) • Z₁.1 ≤ a • 1 + (1 - a) • Z₂.1
    rw [add_le_add_iff_left, symm_le_iff, symm_le_iff, coe_smul_symm, coe_smul_symm, ← smul_sub]
    refine ⟨fun h ↦ h.smul h1a_pos.le, fun h ↦ ?_⟩
    have h' := h.smul (inv_pos.mpr h1a_pos).le
    rwa [smul_smul, inv_mul_cancel₀ h1a_pos.ne', one_smul] at h'
  let A_pt : Set.Icc (0 : SymmetricMatrix n) 1 := ⟨a • 1, ha_Icc⟩
  let g₀ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Z ↦ g (τ Z) - g A_pt
  have hg₀_emb : IsOrderEmbeddingOn (Set.Icc 0 1) g₀ := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    dsimp only [g₀]; rw [sub_le_sub_iff_right, ← isOrderEmbeddingOn_iff.mp hg]
    exact hτ_le_iff Z₁ Z₂
  have hg₀_0 : g₀ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
    have hτ0 : τ ⟨0, zero_mem_Icc_zero_one⟩ = A_pt := Subtype.ext (by simp [τ, A_pt])
    dsimp only [g₀]; rw [hτ0, sub_self]
  have hg₀_cont : Continuous g₀ := (hg_cont.comp hτ_cont).sub continuous_const
  let S : SymmetricMatrix n := g₀ ⟨1, one_mem_Icc_zero_one⟩
  have hS : StrictlyLoewnerLT 0 S :=
    strictlyLoewnerLT_zero_of_orderEmbedding_Icc hg₀_emb hg₀_0 hg₀_cont.continuousAt
      strictlyLoewnerLT_zero_one
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)
  have hC_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hS
  let gtilde : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun Z ↦ symmConj C⁻¹ (g₀ Z)
  have hgtilde_emb : IsOrderEmbeddingOn (Set.Icc 0 1) gtilde := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    exact (isOrderEmbeddingOn_iff.mp hg₀_emb Z₁ Z₂).trans
      (symmConj_le_iff_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hC_unit) _ _).symm
  have hgtilde_0 : gtilde ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [gtilde, hg₀_0]
  have hgtilde_cont : Continuous gtilde := (continuous_symmConj C⁻¹).comp hg₀_cont
  obtain ⟨M, hM⟩ := corollary_crev hn hgtilde_emb hgtilde_0 (symmConj_inv_cfcSqrt hS)
    hgtilde_cont.continuousAt hgtilde_cont.continuousAt
  let Mmat : Matrix (Fin n) (Fin n) ℝ := M
  let E : Matrix (Fin n) (Fin n) ℝ := C * Mmat
  have hE_unit : IsUnit E := hC_unit.mul M.isUnit
  let _ : Invertible E := hE_unit.invertible
  let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective E.mulVecLin
      ⟨fun v₁ v₂ hv ↦ by simpa [Matrix.mulVec_mulVec] using congr_arg (E⁻¹ *ᵥ ·) hv,
       fun w ↦ ⟨E⁻¹ *ᵥ w, by simp [Matrix.mulVec_mulVec]⟩⟩
  let hP_proj : RankOneProj n ≃ₜ RankOneProj n :=
    (rankOneProjHomeomorphProjectivization n).trans
      ((mapEquivHomeo eLin eLin.toLinearMap.continuous_of_finiteDimensional
        eLin.symm.toLinearMap.continuous_of_finiteDimensional).trans
        (rankOneProjHomeomorphProjectivization n).symm)
  have hray_rep : ∀ P : RankOneProj n,
      ∃ (c b : ℝ), 0 < c ∧ -1 < b ∧
        ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (1 - a))
          (hs_mem : a • 1 + s • P.1 ∈ Set.Icc (0 : SymmetricMatrix n) 1),
          g ⟨a • 1 + s • P.1, hs_mem⟩ =
            g A_pt + (c * (s / (1 - a)) / (b * (s / (1 - a)) + 1)) • (hP_proj P).1 := by
    intro P
    obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Mmat *ᵥ x.ofLp)
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (E *ᵥ x.ofLp)
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hx0 : x.ofLp = 0 := by
        simpa [v, Matrix.mulVec_mulVec] using congr_arg (E⁻¹ *ᵥ ·) (congrArg WithLp.ofLp hv0)
      have hx' : x = 0 := PiLp.ext fun i ↦ congr_fun hx0 i
      rw [hx', norm_zero] at hx; norm_num at hx
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
      have hx' : x = 0 := PiLp.ext fun i ↦ congr_fun h0 i
      rw [hx', norm_zero] at hx; norm_num at hx
    have hu0 : u.ofLp ≠ 0 := fun h0 ↦ by
      have hu' : u = 0 := PiLp.ext fun i ↦ congr_fun h0 i
      rw [hu', norm_zero] at hu; norm_num at hu
    have hP_proj_eq : hP_proj (rankOneProjOfUnitVec x hx) = rankOneProjOfUnitVec u hu := by
      have hEx0 : eLin x.ofLp ≠ 0 := by
        change E *ᵥ x.ofLp ≠ 0
        exact fun h0 ↦ hv_ne (PiLp.ext fun i ↦ congr_fun h0 i)
      have hmk_eq : Projectivization.mk ℝ (eLin x.ofLp) hEx0 =
          Projectivization.mk ℝ u.ofLp hu0 := by
        rw [Projectivization.mk_eq_mk_iff_mem_span]
        refine Submodule.mem_span_singleton.mpr ⟨‖v‖, ?_⟩
        change ‖v‖ • u.ofLp = E *ᵥ x.ofLp
        ext i
        simp only [u, v, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hv_pos.ne']
      change (rankOneProjHomeomorphProjectivization n).symm
        (Projectivization.mapEquiv eLin
          (rankOneProjHomeomorphProjectivization n (rankOneProjOfUnitVec x hx))) = _
      rw [rankOneProjHomeomorphProjectivization_apply,
        rankOneProjEquivProjectivization_rankOneProjOfUnitVec n x hx hx0,
        Projectivization.mapEquiv_mk, hmk_eq]
      exact rankOneProjEquivProjectivization_symm_mk n u hu hu0
    let a₀ : ℝ := ‖y‖ ^ 2
    let b₀ : ℝ := a₀ - 1
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy0 ↦ hv_ne (by
      have hmy : Mmat *ᵥ x.ofLp = 0 := funext fun i ↦ congr_fun (congrArg WithLp.ofLp hy0) i
      apply PiLp.ext; intro i
      have hv0 : v.ofLp = C *ᵥ (Mmat *ᵥ x.ofLp) := by
        dsimp only [v, E]; rw [Matrix.mulVec_mulVec]
      change v.ofLp i = 0
      rw [hv0, hmy, Matrix.mulVec_zero]; rfl)
    have ha₀ : 0 < a₀ := sq_pos_of_pos hy_pos
    refine ⟨‖v‖ ^ 2, b₀, sq_pos_of_pos hv_pos, by dsimp only [b₀]; linarith, fun s hs hs_mem ↦ ?_⟩
    let t : ℝ := s / (1 - a)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 h1a_pos.le, (div_le_one h1a_pos).mpr hs.2⟩
    have hτ_eq : τ ⟨t • (rankOneProjOfUnitVec x hx).1,
        smul_proj_mem_Icc_zero_one (rankOneProjOfUnitVec x hx) ht⟩ =
        ⟨a • 1 + s • (rankOneProjOfUnitVec x hx).1, hs_mem⟩ :=
      Subtype.ext (by
        dsimp only [τ]
        rw [smul_smul, mul_div_cancel₀ s h1a_pos.ne'])
    let AM : Matrix (Fin n) (Fin n) ℝ := Mmatᵀ * Mmat - 1
    let Kmat : Matrix (Fin n) (Fin n) ℝ :=
      (t • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ)) * AM + 1
    have hxx := unitVec_dotProduct_self_ca x hx
    have hyy : y.ofLp ⬝ᵥ y.ofLp = a₀ := by
      have h := real_inner_self_eq_norm_sq y
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h; simpa [a₀, dotProduct] using h
    have hxAx : x.ofLp ⬝ᵥ AM *ᵥ x.ofLp = b₀ := by
      have h1' : x.ofLp ⬝ᵥ (Mmatᵀ * Mmat) *ᵥ x.ofLp = y.ofLp ⬝ᵥ y.ofLp := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      dsimp only [AM, b₀]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1', hyy, hxx]
    have hKP : Kmat * ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) =
        (b₀ * t + 1) • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) := by
      dsimp only [Kmat]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
        coe_rankOneProjOfUnitVec, vecMulVec_mul_symm_vecMulVec_ca, hxAx, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hdenom_pos : 0 < b₀ * t + 1 := by
      have hbt : b₀ * t + 1 = a₀ * t + (1 - t) := by dsimp only [b₀]; ring
      rw [hbt]; rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · rw [← ht0]; linarith
      · linarith [mul_pos ha₀ ht0, sub_nonneg.mpr ht.2]
    have hK_unit : IsUnit Kmat := by
      have hW := domainU_subset_domainW _
        (Icc_zero_one_subset_domainU_gramSub M.isUnit
          (smul_proj_mem_Icc_zero_one (rankOneProjOfUnitVec x hx) ht))
      simpa [mem_domainW_iff, Kmat, AM, Mmat] using hW
    let _ : Invertible Kmat := hK_unit.invertible
    have hKinvP : Kmat⁻¹ * ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) =
        (b₀ * t + 1)⁻¹ • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc Kmat⁻¹ * ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ)
        _ = Kmat⁻¹ * ((b₀ * t + 1)⁻¹ • ((b₀ * t + 1) •
              ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ))) := by
            rw [smul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]
        _ = (b₀ * t + 1)⁻¹ • (Kmat⁻¹ * (Kmat * (rankOneProjOfUnitVec x hx).1)) := by
            rw [← hKP, Matrix.mul_smul]
        _ = (b₀ * t + 1)⁻¹ • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) := by
            rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hEP : E * ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) * Eᵀ =
        (‖v‖ ^ 2) • ((hP_proj (rankOneProjOfUnitVec x hx)).1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hP_proj_eq]
      rw [coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec, mul_vecMulVec_transpose_ca]
      have hv_eq : E *ᵥ x.ofLp = ‖v‖ • u.ofLp := by
        ext i; simp only [u, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
      rw [hv_eq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hconj := congrArg (symmConj C)
      (hM ⟨t • (rankOneProjOfUnitVec x hx).1,
        smul_proj_mem_Icc_zero_one (rankOneProjOfUnitVec x hx) ht⟩)
    dsimp only [gtilde, g₀] at hconj
    rw [symmConj_self_inv hC_unit, hτ_eq] at hconj
    have hrhs : symmConj C (phiGLSymm Mmat M.isUnit ⟨t • (rankOneProjOfUnitVec x hx).1,
          smul_proj_mem_Icc_zero_one (rankOneProjOfUnitVec x hx) ht⟩) =
        (‖v‖ ^ 2 * t / (b₀ * t + 1)) • (hP_proj (rankOneProjOfUnitVec x hx)).1 := by
      apply ext_symm; rw [coe_symmConj, coe_phiGLSymm, phiGLMat_def, mobiusMat_def, coe_smul_symm]
      change C * (Mmat * Kmat⁻¹ *
        (t • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ)) * Mmatᵀ) * Cᵀ = _
      calc C * (Mmat * Kmat⁻¹ *
            (t • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ)) * Mmatᵀ) * Cᵀ
        _ = t • (C * (Mmat * (Kmat⁻¹ *
              ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ)) * Mmatᵀ) * Cᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (t * (b₀ * t + 1)⁻¹) •
              (E * ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) * Eᵀ) := by
            rw [hKinvP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              smul_smul]
            dsimp only [E]
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (‖v‖ ^ 2 * t / (b₀ * t + 1)) •
              ((hP_proj (rankOneProjOfUnitVec x hx)).1 : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hEP, smul_smul]; congr 1; ring
    exact (eq_add_of_sub_eq (hconj.trans hrhs)).trans (add_comm _ _)
  have hX'_strict : ∃ X' : Set.Icc (0 : SymmetricMatrix n) 1,
      X'.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 ∧ StrictlyLoewnerLT (a • 1) X'.1 ∧
      X'.1 ≤ X.1 := by
    let X' : SymmetricMatrix n := (1 / 2 : ℝ) • (a • 1 + X.1)
    have haX' : StrictlyLoewnerLT (a • 1) X' := by
      have hmat : (X' : Matrix (Fin n) (Fin n) ℝ) - (a • (1 : SymmetricMatrix n) :
          SymmetricMatrix n) = (1 / 2 : ℝ) • ((X.1 : Matrix (Fin n) (Fin n) ℝ) - a • 1) := by
        ext i j; simp [X']; ring
      rw [strictlyLoewnerLT_iff, hmat]; exact (strictlyLoewnerLT_iff.mp haX).smul (by norm_num)
    have h0X' : StrictlyLoewnerLT 0 X' := by
      have h0a : StrictlyLoewnerLT (0 : SymmetricMatrix n) (a • 1) := by
        simpa [smul_zero] using (strictlyLoewnerLT_zero_one (n := n)).smul_pos ha0
      exact h0a.trans haX'
    have hX'1 : StrictlyLoewnerLT X' 1 := by
      have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X' =
          ((1 - a) / 2 : ℝ) • 1 + (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) - X.1) := by
        ext i j; simp [X']; ring
      rw [strictlyLoewnerLT_iff, hmat]
      exact (Matrix.PosDef.one.smul (by linarith)).add_posSemidef
        ((symm_le_iff.mp X.2.2).smul (by norm_num))
    have hX'X : X' ≤ X.1 := by
      rw [symm_le_iff]
      have hmat : (X.1 : Matrix (Fin n) (Fin n) ℝ) - X' =
          (1 / 2 : ℝ) • ((X.1 : Matrix (Fin n) (Fin n) ℝ) - a • 1) := by ext i j; simp [X']; ring
      rw [hmat]; exact (strictlyLoewnerLT_iff.mp haX).posSemidef.smul (by norm_num)
    exact ⟨⟨X', openMatrixInterval_subset_Icc 0 1 ⟨h0X', hX'1⟩⟩, ⟨h0X', hX'1⟩, haX', hX'X⟩
  obtain ⟨X', hX'_open, haX', hX'X⟩ := hX'_strict
  have hlt_g : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      StrictlyLoewnerLT (a • 1) Y.1 → StrictlyLoewnerLT (g A_pt) (g Y) := fun Y haY ↦ by
    let Z : Set.Icc (0 : SymmetricMatrix n) 1 :=
      ⟨(1 - a)⁻¹ • (Y.1 - a • 1), by
        refine ⟨?_, ?_⟩
        · rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
          have hpos :
              ((Y.1 - a • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
            simpa using symm_le_iff.mp (sub_nonneg.mpr haY.le)
          exact hpos.smul (inv_nonneg.mpr h1a_pos.le)
        · rw [symm_le_iff, coe_smul_symm, coe_one_symm]
          have h1 : (1 - a) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              ((Y.1 : Matrix (Fin n) (Fin n) ℝ) - a • 1) =
              (1 : Matrix (Fin n) (Fin n) ℝ) - Y.1 := by ext i j; simp; ring
          have hpos : ((1 - a)⁻¹ • ((1 - a) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              ((Y.1 : Matrix (Fin n) (Fin n) ℝ) - a • 1))).PosSemidef := by
            rw [h1]; exact (symm_le_iff.mp Y.2.2).smul (inv_nonneg.mpr h1a_pos.le)
          simpa [smul_sub, smul_smul, inv_mul_cancel₀ h1a_pos.ne', one_smul] using hpos⟩
    have h0Z : StrictlyLoewnerLT 0 Z.1 := by
      rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero]
      exact (strictlyLoewnerLT_iff.mp haY).smul (inv_pos.mpr h1a_pos)
    have hτZ : τ Z = Y := Subtype.ext (ext_symm (by
      rw [show τ Z = ⟨a • 1 + (1 - a) • ((1 - a)⁻¹ • (Y.1 - a • 1)), _⟩ from rfl]
      simp [smul_smul, mul_inv_cancel₀ h1a_pos.ne']))
    have hconj := (symmConj_strictlyLoewnerLT_iff_of_isUnit hC_unit 0 (gtilde Z)).mpr
      (strictlyLoewnerLT_zero_of_orderEmbedding_Icc hgtilde_emb hgtilde_0
        hgtilde_cont.continuousAt h0Z)
    dsimp only [gtilde, g₀] at hconj
    rw [symmConj_zero, symmConj_self_inv hC_unit, hτZ] at hconj
    simpa [strictlyLoewnerLT_iff] using hconj
  have hgX : StrictlyLoewnerLT (g A_pt) (g X) := hlt_g X haX
  have hfX : StrictlyLoewnerLT (g A_pt) (f X) := by
    have hgX' := hlt_g X' haX'; rw [← hagree X' hX'_open] at hgX'
    exact hgX'.trans_le ((isOrderEmbeddingOn_iff.mp hf X' X).mp hX'X)
  have halpha_eq_fn : ∀ (h : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n),
      IsOrderEmbeddingOn (Set.Icc 0 1) h →
      (∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
        Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → h Y = g Y) →
      StrictlyLoewnerLT (g A_pt) (h X) →
      ∀ P : RankOneProj n, alpha (a • 1) P X.1 < 1 - a →
        alpha (g A_pt) (hP_proj P) (h X) = alpha (g A_pt) (hP_proj P) (g X) := by
    intro h hh hh_ag hhX P hs₀_lt
    obtain ⟨c, b, hc, hb, hray⟩ := hray_rep P
    let rP : ℝ → ℝ := fun s ↦ c * (s / (1 - a)) / (b * (s / (1 - a)) + 1)
    have hdenom_pos : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) (1 - a) →
        0 < b * (s / (1 - a)) + 1 := fun {s} hs ↦ by
      have ht : s / (1 - a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 h1a_pos.le, (div_le_one h1a_pos).mpr hs.2⟩
      have hbt : b * (s / (1 - a)) + 1 = (b + 1) * (s / (1 - a)) + (1 - s / (1 - a)) := by ring
      rw [hbt]; rcases eq_or_lt_of_le ht.1 with h0 | ht0
      · rw [← h0]; norm_num
      · linarith [mul_pos (by linarith : 0 < b + 1) ht0, sub_nonneg.mpr ht.2]
    have hrP_eval : ∀ (h' : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n),
        IsOrderEmbeddingOn (Set.Icc 0 1) h' →
        (∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
          Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → h' Y = g Y) →
        StrictlyLoewnerLT (g A_pt) (h' X) →
        alpha (g A_pt) (hP_proj P) (h' X) = rP (alpha (a • 1) P X.1) := fun h' hh' hh'_ag hh'X ↦ by
      let s₀ := alpha (a • 1) P X.1
      have hs₀_nonneg : 0 ≤ s₀ := alpha_nonneg P haX.le
      have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) (1 - a) := ⟨hs₀_nonneg, hs₀_lt.le⟩
      have hs₀_open := add_smul_proj_mem_openMatrixInterval ha0 hs₀_nonneg hs₀_lt P
      have hlo : rP s₀ ≤ alpha (g A_pt) (hP_proj P) (h' X) := by
        rw [le_alpha_iff (hP_proj P) hh'X.le]
        let Y₀ : Set.Icc (0 : SymmetricMatrix n) 1 :=
          ⟨a • 1 + s₀ • P.1, openMatrixInterval_subset_Icc 0 1 hs₀_open⟩
        have hh'Y₀ : h' Y₀ = g A_pt + rP s₀ • (hP_proj P).1 := by
          rw [hh'_ag Y₀ hs₀_open]; exact hray s₀ hs₀_Icc _
        rw [← hh'Y₀]; exact (isOrderEmbeddingOn_iff.mp hh' Y₀ X).mp (add_alpha_smul_le P haX.le)
      refine le_antisymm ?_ hlo
      by_contra hlt; push Not at hlt
      have hrP_cont : ContinuousAt rP s₀ :=
        (continuousAt_const.mul (continuousAt_id.div_const (1 - a))).div
          ((continuousAt_const.mul (continuousAt_id.div_const (1 - a))).add continuousAt_const)
          (hdenom_pos hs₀_Icc).ne'
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hrP_cont
        (alpha (g A_pt) (hP_proj P) (h' X) - rP s₀) (sub_pos.mpr hlt)
      let s₁ : ℝ := s₀ + min (δ / 2) ((1 - a - s₀) / 2)
      have hs₁_gt : s₀ < s₁ := by
        dsimp only [s₁]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hs₀_lt))]
      have hs₁_lt : s₁ < 1 - a := by
        dsimp only [s₁]; linarith [min_le_right (δ / 2) ((1 - a - s₀) / 2)]
      have hs₁_dist : dist s₁ s₀ < δ := by
        rw [Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hs₀_lt)))]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hrP_s₁_lt : rP s₁ < alpha (g A_pt) (hP_proj P) (h' X) := by
        have hd := hδ hs₁_dist; rw [Real.dist_eq, abs_lt] at hd; linarith
      have hs₁_open :=
        add_smul_proj_mem_openMatrixInterval ha0 (hs₀_nonneg.trans hs₁_gt.le) hs₁_lt P
      let Y₁ : Set.Icc (0 : SymmetricMatrix n) 1 :=
        ⟨a • 1 + s₁ • P.1, openMatrixInterval_subset_Icc 0 1 hs₁_open⟩
      have hh'Y₁ : h' Y₁ = g A_pt + rP s₁ • (hP_proj P).1 := by
        rw [hh'_ag Y₁ hs₁_open]; exact hray s₁ ⟨hs₀_nonneg.trans hs₁_gt.le, hs₁_lt.le⟩ _
      have hh'Y₁_le : h' Y₁ ≤ h' X := by
        rw [hh'Y₁]
        have h1 : g A_pt + rP s₁ • (hP_proj P).1 ≤
            g A_pt + alpha (g A_pt) (hP_proj P) (h' X) • (hP_proj P).1 := by
          refine add_le_add_right ?_ _
          rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← sub_smul]
          exact (hP_proj P).2.posSemidef.smul (sub_nonneg.mpr hrP_s₁_lt.le)
        exact h1.trans (add_alpha_smul_le (hP_proj P) hh'X.le)
      have hs₁_le_s₀ : s₁ ≤ s₀ :=
        (le_alpha_iff P haX.le s₁).mpr ((isOrderEmbeddingOn_iff.mp hh' Y₁ X).mpr hh'Y₁_le)
      linarith
    exact (hrP_eval h hh hh_ag hhX).trans (hrP_eval g hg (fun _ _ ↦ rfl) hgX).symm
  have hdense_img :
      Dense (hP_proj '' {P : RankOneProj n | alpha (a • 1) P X.1 < 1 - a}) := by
    rw [hP_proj.image_eq_preimage_symm]
    exact (dense_alpha_lt_one_sub_a X.2.2 hX1 ha1).preimage hP_proj.symm.isOpenMap
  refine (corollary_equal hfX hgX hdense_img).mpr ?_
  rintro Q ⟨P, hP_mem, rfl⟩
  exact halpha_eq_fn f hf hagree hfX P hP_mem

/-- Dual boundary-agreement lemma on `[0, I]`: if `f, g : [0, I] → S_n` (`n ≥ 2`) are order
embeddings agreeing on `(0, I)` with `g` continuous on `[0, I]`, then `f(X) = g(X)` for every
`X ∈ [0, I]` with `0 < I - X` and `X ≠ 0`. -/
theorem eq_on_Icc_case2 {n : ℕ} (hn : 2 ≤ n)
    {f g : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hf : IsOrderEmbeddingOn (Set.Icc 0 1) f)
    (hg : IsOrderEmbeddingOn (Set.Icc 0 1) g)
    (hg_cont : Continuous g)
    (hagree : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → f Y = g Y)
    {X : Set.Icc (0 : SymmetricMatrix n) 1}
    (hX0 : StrictlyLoewnerLT 0 (1 - X.1)) (hXne0 : X.1 ≠ 0) :
    f X = g X := by
  let invMap : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
    fun Y ↦ ⟨1 - Y.1, one_sub_mem_Icc_zero_one_iff.mpr Y.2⟩
  let f' : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Y ↦ -f (invMap Y)
  let g' : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Y ↦ -g (invMap Y)
  have hf'_emb : IsOrderEmbeddingOn (Set.Icc 0 1) f' := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂; dsimp only [f', invMap]
    rw [neg_le_neg_iff, ← isOrderEmbeddingOn_iff.mp hf]
    change (Y₁ : SymmetricMatrix n) ≤ Y₂ ↔ 1 - (Y₂ : SymmetricMatrix n) ≤ 1 - Y₁
    rw [sub_le_sub_iff_left]
  have hg'_emb : IsOrderEmbeddingOn (Set.Icc 0 1) g' := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂; dsimp only [g', invMap]
    rw [neg_le_neg_iff, ← isOrderEmbeddingOn_iff.mp hg]
    change (Y₁ : SymmetricMatrix n) ≤ Y₂ ↔ 1 - (Y₂ : SymmetricMatrix n) ≤ 1 - Y₁
    rw [sub_le_sub_iff_left]
  have hg'_cont : Continuous g' :=
    (hg_cont.comp (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)).neg
  have hagree' : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → f' Y = g' Y := fun Y hY ↦ by
    have hinv_open : (invMap Y).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
      rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
      exact ⟨by simpa [invMap, strictlyLoewnerLT_iff] using hY.2,
        by simpa [invMap, strictlyLoewnerLT_iff] using hY.1⟩
    dsimp only [f', g']; rw [hagree (invMap Y) hinv_open]
  have hne1 : (invMap X).1 ≠ 1 := fun h1 ↦ hXne0 (by
    have h1' : 1 - X.1 = 1 := h1; rw [sub_eq_self] at h1'; exact h1')
  have hres := eq_on_Icc_case1 hn hf'_emb hg'_emb hg'_cont hagree' (X := invMap X) hX0 hne1
  have hinvX : invMap (invMap X) = X := Subtype.ext (sub_sub_cancel 1 X.1)
  dsimp only [f', g'] at hres; rw [hinvX] at hres; exact neg_inj.mp hres

end ClosedIntervalAgreementTheorems

end Papers.arxiv_2606_20126
