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

public import Papers.arxiv_2606_20126.UnitIntervalOrder

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Step-Map Continuity and Orthogonal Projection Identities on `[0, I]`

Formalization of the step-map continuity lemmas (`\ref{kdajboze}`, `\ref{kdajbize}`,
`\ref{kdajbuze}`), the midpoint and orthogonal rank-two projection identities (`\ref{servkia}`),
and the `S_2`-to-`S_n` rank-one step separation lemma (`\ref{mikmik}`) in Section 2 of Peter
Šemrl's paper, all proved under standard Lean axioms.

## Main declarations

* `symm_le_of_tendsto`, `smul_proj_le_one_iff`, `alpha_zero_one`, `alpha_zero_smul_one`,
  `eq_smul_rankOneProj_of_le`, `rank_eq_trace_of_idemp`, `rank_add_of_areOrthogonalProj`:
  reusable Loewner limit, scalar-projection `α`, rank-one dominated matrix, and orthogonal-sum
  rank utilities.
* `lemma_kdajboze`, `lemma_kdajbize`, `corollary_kdajbuze`: one-sided and two-sided sequential
  sandwich bounds yielding continuity of `f_P` at `t₀ = α(0, P; A)` and the evaluation formula
  `f_P(t₀) = α(0, varphi(P); φ(A))`.
* `corollary_servkia`: `φ((1/2) P) = (1/2) varphi(P)`, continuity of `f_P` at `1/2`, orthogonality
  preservation `P ⊥ Q → varphi(P) ⊥ varphi(Q)`, and `φ(P + Q) = varphi(P) + varphi(Q)` as well as
  `φ((1/2) P + Q) = (1/2) varphi(P) + varphi(Q)`.
* `lemma_mikmik`: for `2 ≤ n`, `R ∈ P_n^1`, and `1/2 < s < 1`, constructs orthogonal `P ⊥ Q`
  with `p R ≤ (1/2) P + Q ↔ p ≤ s`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 2):
* Lemma `\ref{kdajboze}` (lines 464–493): `lemma_kdajboze`.
* Lemma `\ref{kdajbize}` (lines 495–518): `lemma_kdajbize`.
* Corollary `\ref{kdajbuze}` (lines 522–533): `corollary_kdajbuze`.
* Corollary `\ref{servkia}` (lines 537–577): `corollary_servkia`.
* Lemma `\ref{mikmik}` (lines 582–587): `lemma_mikmik`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section UnitIntervalHelpers

private lemma symm_le_iff_dotProduct_h {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≤
        v ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [symm_le_iff]
  have hH : ((B : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  refine ⟨fun hP v ↦ ?_, fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  · have hq := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq
    linarith
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [hv v]

private lemma unitVec_dotProduct_self_h {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [dotProduct] using h1

private lemma dotProduct_rankOneProjOfUnitVec_h {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (v : Fin n → ℝ) :
    v ⬝ᵥ ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      (x.ofLp ⬝ᵥ v) ^ 2 := by
  have _ := hx
  simp only [coe_rankOneProjOfUnitVec, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
    Finset.mul_sum, Finset.sum_mul, sq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_sq_le_dotProduct {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1)
    (v : Fin n → ℝ) : (x.ofLp ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  have hcs := abs_real_inner_le_norm x (WithLp.toLp 2 v)
  have h1 : ⟪x, WithLp.toLp 2 v⟫_ℝ = x.ofLp ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  rw [hx, one_mul, h1] at hcs
  have hnv : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    have h2 : ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℝ = ‖WithLp.toLp 2 v‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [dotProduct] using h2.symm
  have hsq : |x.ofLp ⬝ᵥ v| ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_abs])
  rwa [sq_abs, hnv] at hsq

private lemma rankOneProjOfUnitVec_mulVec_self_h {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  ext i
  simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
      x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = x.ofLp i
  rw [unitVec_dotProduct_self_h x hx, mul_one]

/-- The Loewner order on `SymmetricMatrix n` passes to sequential limits. -/
theorem symm_le_of_tendsto {n : ℕ} {F G : ℕ → SymmetricMatrix n} {A B : SymmetricMatrix n}
    (hF : Filter.Tendsto F Filter.atTop (nhds A))
    (hG : Filter.Tendsto G Filter.atTop (nhds B))
    (hFG : ∀ k : ℕ, F k ≤ G k) : A ≤ B := by
  rw [symm_le_iff_dotProduct_h]; intro v
  have hcont : Continuous (fun X : SymmetricMatrix n ↦
      v ⬝ᵥ (X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
    have hsum : (fun X : SymmetricMatrix n ↦ v ⬝ᵥ (X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
        fun X : SymmetricMatrix n ↦
          ∑ i : Fin n, v i * ∑ j : Fin n, (X : Matrix (Fin n) (Fin n) ℝ) i j * v j :=
      funext fun _ ↦ rfl
    rw [hsum]
    have hcont_entry : ∀ i j : Fin n, Continuous fun X : SymmetricMatrix n ↦
        (X : Matrix (Fin n) (Fin n) ℝ) i j := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    have hcont_sum : ∀ (s : Finset (Fin n)) (g : Fin n → SymmetricMatrix n → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous fun X ↦ ∑ i ∈ s, g i X := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty =>
        simpa using (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ (0 : ℝ))
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        simpa [Pi.add_def] using (hg a (Finset.mem_cons_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
    have hterm : ∀ i j : Fin n, Continuous fun X : SymmetricMatrix n ↦
        (X : Matrix (Fin n) (Fin n) ℝ) i j * v j := fun i j ↦ by
      simpa [Pi.mul_def] using (hcont_entry i j).mul
        (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ v j)
    have hcont_j : ∀ i : Fin n, Continuous fun X : SymmetricMatrix n ↦
        ∑ j : Fin n, (X : Matrix (Fin n) (Fin n) ℝ) i j * v j := fun i ↦
      hcont_sum Finset.univ (fun j X ↦ (X : Matrix (Fin n) (Fin n) ℝ) i j * v j)
        fun j _ ↦ hterm i j
    exact hcont_sum Finset.univ
      (fun i X ↦ v i * ∑ j : Fin n, (X : Matrix (Fin n) (Fin n) ℝ) i j * v j)
      fun i _ ↦ by
        simpa [Pi.mul_def] using
          (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ v i).mul (hcont_j i)
  exact le_of_tendsto_of_tendsto ((hcont.tendsto A).comp hF) ((hcont.tendsto B).comp hG)
    (Filter.Eventually.of_forall fun k ↦ symm_le_iff_dotProduct_h.mp (hFG k) v)

/-- For a rank-one projection `P ∈ P_n^1` and `t : ℝ`, `t • P ≤ 1 ↔ t ≤ 1`. -/
theorem smul_proj_le_one_iff {n : ℕ} (P : RankOneProj n) (t : ℝ) :
    t • P.1 ≤ 1 ↔ t ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  refine ⟨fun hle ↦ ?_, fun ht ↦ ?_⟩
  · have hq := symm_le_iff_dotProduct_h.mp hle x.ofLp
    rw [coe_smul_symm, coe_one_symm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, rankOneProjOfUnitVec_mulVec_self_h, unitVec_dotProduct_self_h x hx,
      mul_one] at hq
    exact hq
  · rw [symm_le_iff_dotProduct_h]; intro v
    rw [coe_smul_symm, coe_one_symm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_rankOneProjOfUnitVec_h]
    have hsq := dotProduct_sq_le_dotProduct x hx v
    have h1 : t * (x.ofLp ⬝ᵥ v) ^ 2 ≤ 1 * (x.ofLp ⬝ᵥ v) ^ 2 :=
      mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    linarith

/-- For every rank-one projection `P ∈ P_n^1`, `α(0, P; 1) = 1`. -/
theorem alpha_zero_one {n : ℕ} (P : RankOneProj n) :
    alpha 0 P (1 : SymmetricMatrix n) = 1 := by
  rw [alpha_def]
  have hset : {t : ℝ | (0 : SymmetricMatrix n) + t • P.1 ≤ 1} = Set.Iic 1 := by
    ext t; simp only [Set.mem_ofPred_eq, zero_add, Set.mem_Iic, smul_proj_le_one_iff]
  rw [hset, csSup_Iic]

/-- For every rank-one projection `P ∈ P_n^1` and `c > 0`, `α(0, P; c • 1) = c`. -/
theorem alpha_zero_smul_one {n : ℕ} (P : RankOneProj n) {c : ℝ} (hc : 0 < c) :
    alpha 0 P (c • (1 : SymmetricMatrix n)) = c := by
  have hc1 : StrictlyLoewnerLT (0 : SymmetricMatrix n) (c • 1) := by
    rw [← smul_zero c]; exact strictlyLoewnerLT_zero_one.smul_pos hc
  obtain ⟨halpha, _⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT hc1 P
  have hinv : (((c • (1 : SymmetricMatrix n) : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ) -
      ((0 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.one_mul]
  rw [halpha, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    trace_rankOneProj P, mul_one, inv_inv]

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_h {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ M *ᵥ v = 0) : M *ᵥ v = 0 := by
  have hH := hM.isHermitian
  have hspec := hH.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let w : Fin n → ℝ := Uᵀ *ᵥ v
  have hstar : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsum : ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 = 0 := by
    have h1 : v ⬝ᵥ M *ᵥ v = ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 := by
      conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
      rw [hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose U v]
      simp [w, dotProduct, Matrix.mulVec_diagonal, mul_left_comm, sq]
    linarith
  have hterm : ∀ i : Fin n, hH.eigenvalues i * w i = 0 := fun i ↦ by
    have h0 : hH.eigenvalues i * w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with h1 | h2
    · simp [h1]
    · simp [sq_eq_zero_iff.mp h2]
  rw [hspec, Unitary.conjStarAlgAut_apply, hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
    ext i; simp [Matrix.mulVec_diagonal, hterm i]
  rw [hdiag, Matrix.mulVec_zero]

/-- If `0 ≤ M ≤ R` for a rank-one projection `R ∈ P_n^1`, then `M = t • R` for some
`t ∈ [0, 1]`. -/
theorem eq_smul_rankOneProj_of_le {n : ℕ} {R : RankOneProj n} {M : SymmetricMatrix n}
    (h0M : 0 ≤ M) (hMR : M ≤ R.1) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ M = t • R.1 := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec R
  let R₀ := rankOneProjOfUnitVec x hx
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := unitVec_dotProduct_self_h x hx
  have hRx : (R₀.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp :=
    rankOneProjOfUnitVec_mulVec_self_h x hx
  have hMx_mem : (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp ∈
      LinearMap.range (R₀.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
    (lemma_trvtrv h0M hMR).1 ⟨x.ofLp, rfl⟩
  rw [range_mulVecLin_rankOneProjOfUnitVec, Submodule.mem_span_singleton] at hMx_mem
  obtain ⟨t, ht⟩ := hMx_mem
  have ht_bounds : t ∈ Set.Icc (0 : ℝ) 1 := by
    have hq0 := symm_le_iff_dotProduct_h.mp h0M x.ofLp
    have hq1 := symm_le_iff_dotProduct_h.mp hMR x.ofLp
    rw [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero] at hq0
    rw [← ht, dotProduct_smul, smul_eq_mul, hx_dot, mul_one] at hq0 hq1
    rw [hRx, hx_dot] at hq1
    exact ⟨hq0, hq1⟩
  refine ⟨t, ht_bounds, ?_⟩
  apply ext_symm; rw [coe_smul_symm, coe_rankOneProjOfUnitVec]
  ext i j
  have hmul : ∀ v : Fin n → ℝ, (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      t • (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v) := fun v ↦ by
    let c : ℝ := x.ofLp ⬝ᵥ v
    let w : Fin n → ℝ := v - c • x.ofLp
    have hRw : (R₀.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
      ext k
      simp only [R₀, coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, w]
      have h1 : ∑ l : Fin n, x.ofLp k * x.ofLp l * (v - c • x.ofLp) l =
          ∑ l : Fin n, (x.ofLp k * x.ofLp l * v l - x.ofLp k * x.ofLp l * (c * x.ofLp l)) :=
        Finset.sum_congr rfl fun l _ ↦ by simp [mul_sub]
      rw [h1, Finset.sum_sub_distrib]
      have ha : ∑ l : Fin n, x.ofLp k * x.ofLp l * v l = x.ofLp k * c := by
        dsimp only [c, dotProduct]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hb : ∑ l : Fin n, x.ofLp k * x.ofLp l * (c * x.ofLp l) = x.ofLp k * c := by
        calc ∑ l : Fin n, x.ofLp k * x.ofLp l * (c * x.ofLp l)
          _ = x.ofLp k * c * ∑ l : Fin n, x.ofLp l * x.ofLp l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = x.ofLp k * c := by change x.ofLp k * c * (x.ofLp ⬝ᵥ x.ofLp) = _; rw [hx_dot, mul_one]
      rw [ha, hb, sub_self]; rfl
    have hw_dot : w ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
      have hq0 := symm_le_iff_dotProduct_h.mp h0M w
      have hq1 := symm_le_iff_dotProduct_h.mp hMR w
      rw [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero] at hq0
      rw [hRw, dotProduct_zero] at hq1
      linarith
    have hM_pd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
      simpa using symm_le_iff.mp h0M
    have hMw : (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 :=
      posSemidef_mulVec_eq_zero_of_dotProduct_h hM_pd hw_dot
    have hv : v = c • x.ofLp + w := by simp [w]
    have hvec : Matrix.vecMulVec x.ofLp x.ofLp = (R₀.1 : Matrix (Fin n) (Fin n) ℝ) :=
      (coe_rankOneProjOfUnitVec x hx).symm
    have hRxv : Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v = c • x.ofLp := by
      rw [hvec, hv, Matrix.mulVec_add, Matrix.mulVec_smul, hRx, hRw, add_zero]
    calc (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
      _ = (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ (c • x.ofLp + w) := by rw [hv]
      _ = c • ((M : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) +
            (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = c • (t • x.ofLp) + 0 := by rw [ht, hMw]
      _ = t • (c • x.ofLp) := by rw [add_zero, smul_comm]
      _ = t • (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v) := by rw [hRxv]
  simpa [Matrix.mulVec_single, Matrix.smul_mulVec] using congr_fun (hmul (Pi.single j 1)) i

/-- For a symmetric idempotent matrix `E ∈ S_n` (`E * E = E`), `((E : Matrix _ _ ℝ).rank : ℝ) =
(E : Matrix _ _ ℝ).trace`. -/
theorem rank_eq_trace_of_idemp {n : ℕ} {E : SymmetricMatrix n}
    (hE : (E : Matrix (Fin n) (Fin n) ℝ) * E = E) :
    ((E : Matrix (Fin n) (Fin n) ℝ).rank : ℝ) = (E : Matrix (Fin n) (Fin n) ℝ).trace := by
  classical
  let H := symm_isHermitian E
  have heig_id : ∀ i : Fin n, H.eigenvalues i = 0 ∨ H.eigenvalues i = 1 := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin n) := H.eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (H.eigenvectorBasis.orthonormal.ne_zero i)
    have hmul := H.mulVec_eigenvectorBasis i
    have hsq : ((E : Matrix (Fin n) (Fin n) ℝ) * (E : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp =
        (H.eigenvalues i * H.eigenvalues i) • v.ofLp := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul]
    rw [hE, hmul] at hsq
    have hsub : (H.eigenvalues i * H.eigenvalues i - H.eigenvalues i) • v.ofLp = 0 := by
      rw [sub_smul, hsq, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · have hf : H.eigenvalues i * (H.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hf with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · exact False.elim (hv_ne h0)
  have htr : (E : Matrix (Fin n) (Fin n) ℝ).trace = ∑ i : Fin n, H.eigenvalues i := by
    simpa using H.trace_eq_sum_eigenvalues
  have hrk : (E : Matrix (Fin n) (Fin n) ℝ).rank =
      (Finset.univ.filter fun i : Fin n ↦ H.eigenvalues i ≠ 0).card := by
    rw [H.rank_eq_rank_diagonal, Matrix.rank_diagonal, Fintype.card_subtype]
  rw [htr, hrk]
  have hsum : ∑ i : Fin n, H.eigenvalues i =
      ∑ i : Fin n, if H.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases heig_id i with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum, Finset.sum_boole]

/-- For orthogonal rank-one projections `P ⊥ Q`, `rank (P + Q) = 2`. -/
theorem rank_add_of_areOrthogonalProj {n : ℕ} {P Q : RankOneProj n}
    (hPQ : AreOrthogonalProj P Q) :
    ((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank = 2 := by
  have h1 : (P.1 : Matrix (Fin n) (Fin n) ℝ) * Q.1 = 0 := areOrthogonalProj_iff.mp hPQ
  have h2 : (Q.1 : Matrix (Fin n) (Fin n) ℝ) * P.1 = 0 := by
    have hT := congr_arg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm P.1).eq,
      (symm_isSymm Q.1).eq] at hT
  have hidem : ((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *
      ((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      ((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [coe_add_symm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, P.2.1, Q.2.1,
      h1, h2, add_zero, zero_add]
  have htr : ((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).trace = 2 := by
    rw [coe_add_symm, Matrix.trace_add, trace_rankOneProj P, trace_rankOneProj Q]; norm_num
  have hcast : (((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank : ℝ) = 2 := by
    rw [rank_eq_trace_of_idemp hidem, htr]
  exact Nat.cast_injective (by norm_cast at hcast)

private lemma eq_of_isProj_of_range_eq_h {n : ℕ} {R S : SymmetricMatrix n}
    (hR : (R : Matrix (Fin n) (Fin n) ℝ) * R = R)
    (hS : (S : Matrix (Fin n) (Fin n) ℝ) * S = S)
    (hrange : LinearMap.range (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
      LinearMap.range (S : Matrix (Fin n) (Fin n) ℝ).mulVecLin) : R = S := by
  apply ext_symm; ext i j
  have hmul : ∀ v : Fin n → ℝ,
      (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := fun v ↦ by
    let d : Fin n → ℝ := (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v - S *ᵥ v
    have hmem : ∀ u ∈ LinearMap.range (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin,
        (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u ∧ (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u := by
      rintro _ ⟨w, rfl⟩
      have huS : (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin w ∈
          LinearMap.range (S : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
        hrange ▸ ⟨w, rfl⟩
      rcases huS with ⟨z, hz⟩
      exact ⟨by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hR],
        by rw [← hz, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS]⟩
    have hd_mem : d ∈ LinearMap.range (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
      Submodule.sub_mem _ ⟨v, rfl⟩ (hrange ▸ ⟨v, rfl⟩)
    have hd_dot : d ⬝ᵥ d = 0 := by
      have hRd : (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ d = d := (hmem d hd_mem).1
      have hSd : (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ d = d := (hmem d hd_mem).2
      have hsymR : ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ d =
          v ⬝ᵥ ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        conv_lhs => rw [← (symm_isSymm R).eq]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      have hsymS : ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ d =
          v ⬝ᵥ ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        conv_lhs => rw [← (symm_isSymm S).eq]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      calc d ⬝ᵥ d
        _ = ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v - S *ᵥ v) ⬝ᵥ d := rfl
        _ = ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ d - (S *ᵥ v) ⬝ᵥ d := by rw [sub_dotProduct]
        _ = v ⬝ᵥ ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) -
              v ⬝ᵥ ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) := by rw [hsymR, hsymS]
        _ = 0 := by rw [hRd, hSd, sub_self]
    have hd0 : d = 0 := by
      ext k
      have hsum : ∑ m : Fin n, d m ^ 2 = 0 := by simpa [dotProduct, sq] using hd_dot
      have hle := Finset.single_le_sum (fun m _ ↦ sq_nonneg (d m)) (Finset.mem_univ k)
      rw [hsum] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (d k)))
    exact sub_eq_zero.mp hd0
  simpa [Matrix.mulVec_single] using congr_fun (hmul (Pi.single j 1)) i

private lemma smul_le_smul_left_symm {n : ℕ} {X : SymmetricMatrix n} (hX : 0 ≤ X)
    {a b : ℝ} (hab : a ≤ b) : a • X ≤ b • X := by
  rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← sub_smul]
  exact (by simpa using symm_le_iff.mp hX : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul
    (sub_nonneg.mpr hab)

private lemma smul_le_smul_right_symm {n : ℕ} {X Y : SymmetricMatrix n} (hXY : X ≤ Y)
    {t : ℝ} (ht : 0 ≤ t) : t • X ≤ t • Y := by
  rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← smul_sub]
  exact (symm_le_iff.mp hXY).smul ht

end UnitIntervalHelpers

section StepMapContinuity

private lemma alpha_mem_Ioo_of_openMatrixInterval {n : ℕ} (P : RankOneProj n)
    {A : SymmetricMatrix n} (hA : A ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1) :
    alpha 0 P A ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0A : StrictlyLoewnerLT 0 A := (mem_openMatrixInterval_iff.mp hA).1
  have hA1 : StrictlyLoewnerLT A 1 := (mem_openMatrixInterval_iff.mp hA).2
  exact ⟨(alpha_eq_inv_trace_of_strictlyLoewnerLT h0A P).2,
    by simpa [alpha_zero_one P] using corollary_trvdva h0A hA1 P⟩

/-- **Lemma `kdajboze`**: Upper sequential sandwich along `A < A_k` with `A_k → A` and
`φ(A_k) → φ(A)` yields a decreasing sequence `t_k ∈ (t₀, 1)` converging to `t₀ = α(0, P; A)` such
that `f_P(t_k)` converges to `L` with `f_P(t₀) ≤ L ≤ α(0, varphi(P); φ(A))`. -/
theorem lemma_kdajboze {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    {varphi : RankOneProj n → RankOneProj n} {f : RankOneProj n → ℝ → ℝ}
    (P : RankOneProj n)
    (hf_strict : StrictMonoOn (f P) (Set.Icc 0 1))
    (_hf_maps : Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1))
    (hf_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1)
    {A : Set.Icc (0 : SymmetricMatrix n) 1}
    (hA : A.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    {Aseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1}
    (hAseq_mem : ∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hA_lt : ∀ k : ℕ, StrictlyLoewnerLT A.1 (Aseq k).1)
    (hAseq_lim : Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds A.1))
    (hφ_lim : Filter.Tendsto (fun k ↦ φ (Aseq k)) Filter.atTop (nhds (φ A))) :
    let t₀ := alpha 0 P A.1
    ∃ tseq : ℕ → ℝ,
      (∀ k : ℕ, tseq k ∈ Set.Ioo t₀ 1) ∧
      Antitone tseq ∧
      Filter.Tendsto tseq Filter.atTop (nhds t₀) ∧
      ∃ L : ℝ, Filter.Tendsto (fun k ↦ f P (tseq k)) Filter.atTop (nhds L) ∧
        f P t₀ ≤ L ∧ L ≤ alpha 0 (varphi P) (φ A) := by
  intro t₀
  obtain ⟨ht₀_pos, ht₀_lt_one⟩ := alpha_mem_Ioo_of_openMatrixInterval P hA
  have h0A : StrictlyLoewnerLT 0 A.1 := (mem_openMatrixInterval_iff.mp hA).1
  let s : ℕ → ℝ := fun k ↦ (t₀ + alpha 0 P (Aseq k).1) / 2
  have hs_props : ∀ k : ℕ, t₀ < s k ∧ s k < alpha 0 P (Aseq k).1 ∧
      alpha 0 P (Aseq k).1 < 1 := fun k ↦ by
    have hlt1 : t₀ < alpha 0 P (Aseq k).1 := corollary_trvdva h0A (hA_lt k) P
    have hlt2 : alpha 0 P (Aseq k).1 < 1 :=
      (alpha_mem_Ioo_of_openMatrixInterval P (hAseq_mem k)).2
    dsimp only [s]; exact ⟨by linarith, by linarith, hlt2⟩
  let tseq : ℕ → ℝ := Nat.rec (s 0) fun k prev ↦ min prev (s (k + 1))
  have htseq_anti : Antitone tseq :=
    antitone_nat_of_succ_le fun k ↦ min_le_left _ _
  have htseq_gt : ∀ k : ℕ, t₀ < tseq k := fun k ↦ by
    induction k with
    | zero => exact (hs_props 0).1
    | succ k ih => exact lt_min ih (hs_props (k + 1)).1
  have htseq_le_s : ∀ k : ℕ, tseq k ≤ s k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have htseq_mem : ∀ k : ℕ, tseq k ∈ Set.Ioo t₀ 1 := fun k ↦
    ⟨htseq_gt k, (htseq_le_s k).trans_lt ((hs_props k).2.1.trans (hs_props k).2.2)⟩
  have halpha_lim : Filter.Tendsto (fun k ↦ alpha 0 P (Aseq k).1) Filter.atTop (nhds t₀) :=
    lemma_jztzb h0A hAseq_lim P
  have htseq_lim : Filter.Tendsto tseq Filter.atTop (nhds t₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds halpha_lim
      (fun k ↦ (htseq_gt k).le)
      (fun k ↦ (htseq_le_s k).trans (hs_props k).2.1.le)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, ht₀_lt_one.le⟩
  have htseq_Icc : ∀ k : ℕ, tseq k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨ht₀_pos.le.trans (htseq_mem k).1.le, (htseq_mem k).2.le⟩
  have hf_anti : Antitone (fun k ↦ f P (tseq k)) := fun k₁ k₂ hk ↦
    hf_strict.monotoneOn (htseq_Icc k₂) (htseq_Icc k₁) (htseq_anti hk)
  have hf_bdd : BddBelow (Set.range fun k ↦ f P (tseq k)) :=
    ⟨f P t₀, by rintro _ ⟨k, rfl⟩; exact hf_strict.monotoneOn ht₀_mem (htseq_Icc k) (htseq_gt k).le⟩
  let L : ℝ := ⨅ k : ℕ, f P (tseq k)
  have hf_lim : Filter.Tendsto (fun k ↦ f P (tseq k)) Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf hf_anti hf_bdd
  have hL_ge : f P t₀ ≤ L := le_ciInf fun k ↦
    hf_strict.monotoneOn ht₀_mem (htseq_Icc k) (htseq_gt k).le
  have hle_seq : ∀ k : ℕ, f P (tseq k) • (varphi P).1 ≤ φ (Aseq k) := fun k ↦ by
    have ht_le_Ak : (⟨tseq k • P.1, smul_proj_mem_Icc_zero_one P (htseq_Icc k)⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) ≤ Aseq k := by
      change tseq k • P.1 ≤ (Aseq k).1
      rw [← zero_add (tseq k • P.1),
        ← le_alpha_iff P (mem_openMatrixInterval_iff.mp (hAseq_mem k)).1.le]
      exact (htseq_le_s k).trans (hs_props k).2.1.le
    have hφ_le := (isOrderEmbeddingOn_iff.mp hφ _ _).mp ht_le_Ak
    rwa [hf_eq (tseq k) (htseq_Icc k)] at hφ_le
  have hL_le_mat : L • (varphi P).1 ≤ φ A :=
    symm_le_of_tendsto (hf_lim.smul tendsto_const_nhds) hφ_lim hle_seq
  have hL_le_alpha : L ≤ alpha 0 (varphi P) (φ A) := by
    refine le_csSup (bddAbove_alpha_set 0 (varphi P) (φ A)) ?_
    simpa only [Set.mem_ofPred_eq, zero_add] using hL_le_mat
  exact ⟨tseq, htseq_mem, htseq_anti, htseq_lim, L, hf_lim, hL_ge, hL_le_alpha⟩

/-- **Lemma `kdajbize`**: Lower sequential sandwich along `A_k < A` with `A_k → A` and
`φ(A_k) → φ(A)` yields an increasing sequence `t_k ∈ (0, t₀)` converging to `t₀ = α(0, P; A)` such
that `f_P(t_k)` converges to `L` with `α(0, varphi(P); φ(A)) ≤ L ≤ f_P(t₀)`. -/
theorem lemma_kdajbize {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    {varphi : RankOneProj n → RankOneProj n} {f : RankOneProj n → ℝ → ℝ}
    (P : RankOneProj n)
    (hf_strict : StrictMonoOn (f P) (Set.Icc 0 1))
    (_hf_maps : Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1))
    (hf_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1)
    {A : Set.Icc (0 : SymmetricMatrix n) 1}
    (hA : A.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    {Aseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1}
    (hAseq_mem : ∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hA_gt : ∀ k : ℕ, StrictlyLoewnerLT (Aseq k).1 A.1)
    (hAseq_lim : Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds A.1))
    (hφ_lim : Filter.Tendsto (fun k ↦ φ (Aseq k)) Filter.atTop (nhds (φ A))) :
    let t₀ := alpha 0 P A.1
    ∃ tseq : ℕ → ℝ,
      (∀ k : ℕ, tseq k ∈ Set.Ioo 0 t₀) ∧
      Monotone tseq ∧
      Filter.Tendsto tseq Filter.atTop (nhds t₀) ∧
      ∃ L : ℝ, Filter.Tendsto (fun k ↦ f P (tseq k)) Filter.atTop (nhds L) ∧
        alpha 0 (varphi P) (φ A) ≤ L ∧ L ≤ f P t₀ := by
  intro t₀
  obtain ⟨ht₀_pos, ht₀_lt_one⟩ := alpha_mem_Ioo_of_openMatrixInterval P hA
  have h0A : StrictlyLoewnerLT 0 A.1 := (mem_openMatrixInterval_iff.mp hA).1
  let s : ℕ → ℝ := fun k ↦ (alpha 0 P (Aseq k).1 + t₀) / 2
  have hs_props : ∀ k : ℕ, 0 < alpha 0 P (Aseq k).1 ∧ alpha 0 P (Aseq k).1 < s k ∧
      s k < t₀ := fun k ↦ by
    have h0Ak : StrictlyLoewnerLT 0 (Aseq k).1 := (mem_openMatrixInterval_iff.mp (hAseq_mem k)).1
    have hpos : 0 < alpha 0 P (Aseq k).1 := (alpha_eq_inv_trace_of_strictlyLoewnerLT h0Ak P).2
    have hlt : alpha 0 P (Aseq k).1 < t₀ := corollary_trvdva h0Ak (hA_gt k) P
    dsimp only [s]; exact ⟨hpos, by linarith, by linarith⟩
  let tseq : ℕ → ℝ := Nat.rec (s 0) fun k prev ↦ max prev (s (k + 1))
  have htseq_mono : Monotone tseq :=
    monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have htseq_lt : ∀ k : ℕ, tseq k < t₀ := fun k ↦ by
    induction k with
    | zero => exact (hs_props 0).2.2
    | succ k ih => exact max_lt ih (hs_props (k + 1)).2.2
  have hs_le_tseq : ∀ k : ℕ, s k ≤ tseq k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have htseq_mem : ∀ k : ℕ, tseq k ∈ Set.Ioo 0 t₀ := fun k ↦
    ⟨((hs_props k).1.trans (hs_props k).2.1).trans_le (hs_le_tseq k), htseq_lt k⟩
  have halpha_lim : Filter.Tendsto (fun k ↦ alpha 0 P (Aseq k).1) Filter.atTop (nhds t₀) :=
    lemma_jztzb h0A hAseq_lim P
  have htseq_lim : Filter.Tendsto tseq Filter.atTop (nhds t₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le halpha_lim tendsto_const_nhds
      (fun k ↦ ((hs_props k).2.1).le.trans (hs_le_tseq k))
      (fun k ↦ (htseq_lt k).le)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, ht₀_lt_one.le⟩
  have htseq_Icc : ∀ k : ℕ, tseq k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨(htseq_mem k).1.le, (htseq_mem k).2.le.trans ht₀_lt_one.le⟩
  have hf_mono : Monotone (fun k ↦ f P (tseq k)) := fun k₁ k₂ hk ↦
    hf_strict.monotoneOn (htseq_Icc k₁) (htseq_Icc k₂) (htseq_mono hk)
  have hf_bdd : BddAbove (Set.range fun k ↦ f P (tseq k)) :=
    ⟨f P t₀, by rintro _ ⟨k, rfl⟩; exact hf_strict.monotoneOn (htseq_Icc k) ht₀_mem (htseq_lt k).le⟩
  let L : ℝ := ⨆ k : ℕ, f P (tseq k)
  have hf_lim : Filter.Tendsto (fun k ↦ f P (tseq k)) Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hf_mono hf_bdd
  have hL_le : L ≤ f P t₀ := ciSup_le fun k ↦
    hf_strict.monotoneOn (htseq_Icc k) ht₀_mem (htseq_lt k).le
  have h0_φA : StrictlyLoewnerLT 0 (φ A) :=
    strictlyLoewnerLT_zero_of_orderEmbedding_Icc hφ h0 hcont0 h0A
  have halpha_φ_lt : ∀ k : ℕ, alpha 0 (varphi P) (φ (Aseq k)) < f P (tseq k) := fun k ↦ by
    have h0_φAk : StrictlyLoewnerLT 0 (φ (Aseq k)) :=
      strictlyLoewnerLT_zero_of_orderEmbedding_Icc hφ h0 hcont0
        (mem_openMatrixInterval_iff.mp (hAseq_mem k)).1
    by_contra hle; push Not at hle
    have hle_mat : f P (tseq k) • (varphi P).1 ≤ φ (Aseq k) := by
      simpa only [zero_add] using (le_alpha_iff (varphi P) h0_φAk.le (f P (tseq k))).mp hle
    rw [← hf_eq (tseq k) (htseq_Icc k)] at hle_mat
    have hback : tseq k • P.1 ≤ (Aseq k).1 := (isOrderEmbeddingOn_iff.mp hφ _ _).mpr hle_mat
    rw [← zero_add (tseq k • P.1)] at hback
    have hle_alpha : tseq k ≤ alpha 0 P (Aseq k).1 :=
      (le_alpha_iff P (mem_openMatrixInterval_iff.mp (hAseq_mem k)).1.le (tseq k)).mpr hback
    linarith [(hs_props k).2.1, hs_le_tseq k]
  have halpha_φ_lim :
      Filter.Tendsto (fun k ↦ alpha 0 (varphi P) (φ (Aseq k))) Filter.atTop
        (nhds (alpha 0 (varphi P) (φ A))) :=
    lemma_jztzb h0_φA hφ_lim (varphi P)
  have halpha_le_L : alpha 0 (varphi P) (φ A) ≤ L :=
    le_of_tendsto_of_tendsto halpha_φ_lim hf_lim
      (Filter.Eventually.of_forall fun k ↦ (halpha_φ_lt k).le)
  exact ⟨tseq, htseq_mem, htseq_mono, htseq_lim, L, hf_lim, halpha_le_L, hL_le⟩

private lemma continuousAt_of_monotoneOn_sandwiched {g : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hg : MonotoneOn g (Set.Icc 0 1))
    {tL tR : ℕ → ℝ}
    (htL_mem : ∀ k : ℕ, tL k ∈ Set.Ioo 0 t₀)
    (htR_mem : ∀ k : ℕ, tR k ∈ Set.Ioo t₀ 1)
    (hgL : Filter.Tendsto (fun k ↦ g (tL k)) Filter.atTop (nhds (g t₀)))
    (hgR : Filter.Tendsto (fun k ↦ g (tR k)) Filter.atTop (nhds (g t₀))) :
    ContinuousAt g t₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hgL) ε hε
  obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hgR) ε hε
  let k : ℕ := max k₁ k₂
  have hdk₁ : dist (g (tL k)) (g t₀) < ε := hk₁ k (le_max_left _ _)
  have hdk₂ : dist (g (tR k)) (g t₀) < ε := hk₂ k (le_max_right _ _)
  let δ : ℝ := min (t₀ - tL k) (tR k - t₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr (htL_mem k).2) (sub_pos.mpr (htR_mem k).1)
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hx hdk₁ hdk₂ ⊢
  have hxL : tL k ≤ x := by linarith [min_le_left (t₀ - tL k) (tR k - t₀)]
  have hxR : x ≤ tR k := by linarith [min_le_right (t₀ - tL k) (tR k - t₀)]
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(htL_mem k).1.le.trans hxL, hxR.trans (htR_mem k).2.le⟩
  have htL_Icc : tL k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(htL_mem k).1.le, (htL_mem k).2.le.trans ht₀.2.le⟩
  have htR_Icc : tR k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht₀.1.le.trans (htR_mem k).1.le, (htR_mem k).2.le⟩
  have hg_lo : g (tL k) ≤ g x := hg htL_Icc hx_mem hxL
  have hg_hi : g x ≤ g (tR k) := hg hx_mem htR_Icc hxR
  exact ⟨by linarith, by linarith⟩

/-- **Corollary `kdajbuze`**: Two-sided sequential sandwich along `A_k < A < B_k` converging to
`A ∈ (0, I)` with `φ(A_k), φ(B_k) → φ(A)` proves that `f_P` is continuous at `t₀ = α(0, P; A)`
and `f_P(t₀) = α(0, varphi(P); φ(A))`. -/
theorem corollary_kdajbuze {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    {varphi : RankOneProj n → RankOneProj n} {f : RankOneProj n → ℝ → ℝ}
    (P : RankOneProj n)
    (hf_strict : StrictMonoOn (f P) (Set.Icc 0 1))
    (hf_maps : Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1))
    (hf_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1)
    {A : Set.Icc (0 : SymmetricMatrix n) 1}
    (hA : A.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    {Aseq Bseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1}
    (hAseq_mem : ∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hBseq_mem : ∀ k : ℕ, (Bseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hA_lt : ∀ k : ℕ, StrictlyLoewnerLT (Aseq k).1 A.1)
    (hB_gt : ∀ k : ℕ, StrictlyLoewnerLT A.1 (Bseq k).1)
    (hAseq_lim : Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds A.1))
    (hBseq_lim : Filter.Tendsto (fun k ↦ (Bseq k).1) Filter.atTop (nhds A.1))
    (hφA_lim : Filter.Tendsto (fun k ↦ φ (Aseq k)) Filter.atTop (nhds (φ A)))
    (hφB_lim : Filter.Tendsto (fun k ↦ φ (Bseq k)) Filter.atTop (nhds (φ A))) :
    let t₀ := alpha 0 P A.1
    ContinuousAt (f P) t₀ ∧ f P t₀ = alpha 0 (varphi P) (φ A) := by
  intro t₀
  obtain ⟨ht₀_pos, ht₀_lt_one⟩ := alpha_mem_Ioo_of_openMatrixInterval P hA
  obtain ⟨tR, htR_mem, _, _, LR, hfR_lim, hfR_ge, hLR_le⟩ :=
    lemma_kdajboze hφ P hf_strict hf_maps hf_eq hA hBseq_mem hB_gt hBseq_lim hφB_lim
  obtain ⟨tL, htL_mem, _, _, LL, hfL_lim, hLL_ge, hfL_le⟩ :=
    lemma_kdajbize hφ h0 hcont0 P hf_strict hf_maps hf_eq hA hAseq_mem hA_lt hAseq_lim hφA_lim
  have hLR_eq : LR = f P t₀ := le_antisymm (hLR_le.trans (hLL_ge.trans hfL_le)) hfR_ge
  have hLL_eq : LL = f P t₀ := le_antisymm hfL_le ((hfR_ge.trans hLR_le).trans hLL_ge)
  have hval : f P t₀ = alpha 0 (varphi P) (φ A) :=
    le_antisymm (hfR_ge.trans hLR_le) (hLL_ge.trans hfL_le)
  rw [hLR_eq] at hfR_lim
  rw [hLL_eq] at hfL_lim
  refine ⟨continuousAt_of_monotoneOn_sandwiched ⟨ht₀_pos, ht₀_lt_one⟩ hf_strict.monotoneOn
    htL_mem htR_mem hfL_lim hfR_lim, hval⟩

end StepMapContinuity

section CorollaryServkia

private lemma scalar_mem_openMatrixInterval {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (c • (1 : SymmetricMatrix n)) ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨?_, ?_⟩
  · simpa [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm] using Matrix.PosDef.one.smul hc0
  · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
        (c • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (1 - c) • 1 := by
      ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr hc1)

private lemma scalar_strictlyLoewnerLT {n : ℕ} {a b : ℝ} (hab : a < b) :
    StrictlyLoewnerLT (a • (1 : SymmetricMatrix n)) (b • 1) := by
  rw [strictlyLoewnerLT_iff]
  have hmat : ((b • (1 : SymmetricMatrix n) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      (a • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (b - a) • 1 := by
    ext i j; simp; ring
  rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr hab)

private lemma symm_mulVec_eq_self_of_le_one {n : ℕ} {R : RankOneProj n} {M : SymmetricMatrix n}
    (hRM : R.1 ≤ M) (hM1 : M ≤ 1) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1)
    (hRx : R = rankOneProjOfUnitVec x hx) :
    (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := unitVec_dotProduct_self_h x hx
  have hRxv : (R.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
    rw [hRx]; exact rankOneProjOfUnitVec_mulVec_self_h x hx
  have h1 := symm_le_iff_dotProduct_h.mp hRM x.ofLp
  have h2 := symm_le_iff_dotProduct_h.mp hM1 x.ofLp
  rw [hRxv, hx_dot] at h1
  rw [coe_one_symm, Matrix.one_mulVec, hx_dot] at h2
  have hdot0 : x.ofLp ⬝ᵥ (((1 : SymmetricMatrix n) - M : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = 0 := by
    rw [coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_dot]
    linarith
  have hps : (((1 : SymmetricMatrix n) - M : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hM1
  have hsub0 := posSemidef_mulVec_eq_zero_of_dotProduct_h hps hdot0
  rw [coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec] at hsub0
  exact (sub_eq_zero.mp hsub0).symm

private lemma servkia_cauchyschwarz_step {n : ℕ}
    {R₁ Q' P' : RankOneProj n} {N : SymmetricMatrix n} {p : ℝ}
    (hp_ge : 1 / 2 ≤ p) (hp_lt : p < 1)
    (hR₁_ortho : AreOrthogonalProj R₁ Q') (hN_eq : N = p • R₁.1 + Q'.1)
    (hP'_le : P'.1 ≤ R₁.1 + Q'.1) (hRQ_le1 : R₁.1 + Q'.1 ≤ 1)
    {g : ℝ → ℝ} (hg_val : g (1 / 2) = 1 / 2) (hg_cont : ContinuousAt g (1 / 2))
    (hg_not : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, ¬ (g t • P'.1 ≤ N)) :
    p = 1 / 2 ∧ R₁ = P' := by
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_rankOneProjOfUnitVec R₁
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_rankOneProjOfUnitVec Q'
  obtain ⟨v, hv, hv_eq⟩ := exists_rankOneProjOfUnitVec P'
  have hu₁_dot : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := unitVec_dotProduct_self_h u₁ hu₁
  have hu₂_dot : u₂.ofLp ⬝ᵥ u₂.ofLp = 1 := unitVec_dotProduct_self_h u₂ hu₂
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := unitVec_dotProduct_self_h v hv
  have hu₁_u₂ : u₁.ofLp ⬝ᵥ u₂.ofLp = 0 := by
    have h0_mul := areOrthogonalProj_iff.mp hR₁_ortho
    rw [hu₁_eq, hu₂_eq] at h0_mul
    have htr := congr_arg Matrix.trace h0_mul
    rw [Matrix.trace_zero, trace_mul_rankOneProjOfUnitVec_pair] at htr
    exact sq_eq_zero_iff.mp htr
  have hu₂_u₁ : u₂.ofLp ⬝ᵥ u₁.ofLp = 0 := (dotProduct_comm _ _).trans hu₁_u₂
  have hp_pos : 0 < p := by linarith
  have hMv : ((R₁.1 + Q'.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = v.ofLp :=
    symm_mulVec_eq_self_of_le_one hP'_le hRQ_le1 v hv hv_eq
  let c₁ : ℝ := u₁.ofLp ⬝ᵥ v.ofLp
  let c₂ : ℝ := u₂.ofLp ⬝ᵥ v.ofLp
  have hv_decomp : v.ofLp = c₁ • u₁.ofLp + c₂ • u₂.ofLp := by
    have hR₁v : (R₁.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = c₁ • u₁.ofLp := by
      rw [hu₁_eq, coe_rankOneProjOfUnitVec]; ext i
      simp only [c₁, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hQv : (Q'.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = c₂ • u₂.ofLp := by
      rw [hu₂_eq, coe_rankOneProjOfUnitVec]; ext i
      simp only [c₂, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc v.ofLp = ((R₁.1 + Q'.1 : SymmetricMatrix n) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp := hMv.symm
      _ = (R₁.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp +
            (Q'.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp := by
          rw [coe_add_symm, Matrix.add_mulVec]
      _ = c₁ • u₁.ofLp + c₂ • u₂.ofLp := by rw [hR₁v, hQv]
  have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    have h := hv_dot
    conv_lhs at h => rw [hv_decomp]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hu₁_dot, hu₂_dot, hu₁_u₂, hu₂_u₁] at h
    simp only [smul_eq_mul] at h
    dsimp only [c₁, c₂] at h ⊢
    nlinarith
  have hdenom_ge : 1 ≤ c₁ ^ 2 / p + c₂ ^ 2 := by
    have h1 : c₁ ^ 2 ≤ c₁ ^ 2 / p := (le_div_iff₀ hp_pos).mpr (by nlinarith [sq_nonneg c₁])
    linarith
  have hdenom_pos : 0 < c₁ ^ 2 / p + c₂ ^ 2 := by linarith
  let s : ℝ := (c₁ ^ 2 / p + c₂ ^ 2)⁻¹
  have hs_le_N : s • P'.1 ≤ N := by
    rw [symm_le_iff_dotProduct_h]; intro w
    rw [coe_smul_symm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hv_eq,
      dotProduct_rankOneProjOfUnitVec_h, hN_eq, coe_add_symm, coe_smul_symm,
      Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hu₁_eq, hu₂_eq, dotProduct_rankOneProjOfUnitVec_h, dotProduct_rankOneProjOfUnitVec_h]
    have hvw : v.ofLp ⬝ᵥ w = c₁ * (u₁.ofLp ⬝ᵥ w) + c₂ * (u₂.ofLp ⬝ᵥ w) := by
      conv_lhs => rw [hv_decomp]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hvw]
    have hcs_w : (c₁ * (u₁.ofLp ⬝ᵥ w) + c₂ * (u₂.ofLp ⬝ᵥ w)) ^ 2 ≤
        (c₁ ^ 2 / p + c₂ ^ 2) * (p * (u₁.ofLp ⬝ᵥ w) ^ 2 + (u₂.ofLp ⬝ᵥ w) ^ 2) := by
      have hsq : 0 ≤ (c₁ * (u₂.ofLp ⬝ᵥ w) - c₂ * p * (u₁.ofLp ⬝ᵥ w)) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ p * ((c₁ ^ 2 / p + c₂ ^ 2) *
          (p * (u₁.ofLp ⬝ᵥ w) ^ 2 + (u₂.ofLp ⬝ᵥ w) ^ 2) -
          (c₁ * (u₁.ofLp ⬝ᵥ w) + c₂ * (u₂.ofLp ⬝ᵥ w)) ^ 2) := by
        have hid : p * ((c₁ ^ 2 / p + c₂ ^ 2) *
            (p * (u₁.ofLp ⬝ᵥ w) ^ 2 + (u₂.ofLp ⬝ᵥ w) ^ 2) -
            (c₁ * (u₁.ofLp ⬝ᵥ w) + c₂ * (u₂.ofLp ⬝ᵥ w)) ^ 2) =
            (c₁ * (u₂.ofLp ⬝ᵥ w) - c₂ * p * (u₁.ofLp ⬝ᵥ w)) ^ 2 := by
          field_simp [hp_pos.ne']; ring
        linarith
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp_pos).mp hmul)
    calc s * (c₁ * (u₁.ofLp ⬝ᵥ w) + c₂ * (u₂.ofLp ⬝ᵥ w)) ^ 2
      _ ≤ s * ((c₁ ^ 2 / p + c₂ ^ 2) * (p * (u₁.ofLp ⬝ᵥ w) ^ 2 + (u₂.ofLp ⬝ᵥ w) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_w (inv_pos.mpr hdenom_pos).le
      _ = p * (u₁.ofLp ⬝ᵥ w) ^ 2 + (u₂.ofLp ⬝ᵥ w) ^ 2 := by
          dsimp only [s]; rw [← mul_assoc, inv_mul_cancel₀ hdenom_pos.ne', one_mul]
  have hs_le_half : s ≤ 1 / 2 := by
    by_contra hs_gt; push Not at hs_gt
    rw [Metric.continuousAt_iff] at hg_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_cont (s - 1 / 2) (sub_pos.mpr hs_gt)
    let t : ℝ := min (3 / 4) (1 / 2 + δ / 2)
    have ht_gt : 1 / 2 < t := lt_min (by norm_num) (by linarith)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_dist : dist t (1 / 2) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
      linarith [min_le_right (3 / 4 : ℝ) (1 / 2 + δ / 2)]
    have hgt_lt : g t < s := by
      have hd := hδ ht_dist; rw [hg_val, Real.dist_eq, abs_lt] at hd; linarith
    exact hg_not t ⟨ht_gt, ht_lt_one⟩
      ((smul_le_smul_left_symm P'.2.nonneg hgt_lt.le).trans hs_le_N)
  have hdenom_ge_two : 2 ≤ c₁ ^ 2 / p + c₂ ^ 2 := by
    have := inv_anti₀ (inv_pos.mpr hdenom_pos) hs_le_half
    simpa [s] using this
  have hp_mul : 2 * p ≤ c₁ ^ 2 + p * c₂ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hdenom_ge_two hp_pos.le
    have hdiv : (c₁ ^ 2 / p + c₂ ^ 2) * p = c₁ ^ 2 + p * c₂ ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hp_pos.ne', mul_comm]
    linarith
  have hkey : 1 - (1 - p) * c₂ ^ 2 = c₁ ^ 2 + p * c₂ ^ 2 := by
    calc 1 - (1 - p) * c₂ ^ 2 = (c₁ ^ 2 + c₂ ^ 2) - (1 - p) * c₂ ^ 2 := by rw [hc_sq]
      _ = c₁ ^ 2 + p * c₂ ^ 2 := by ring
  have hp_eq_half : p = 1 / 2 := by nlinarith [sq_nonneg c₂, hp_ge, hp_lt]
  have hc₂_zero : c₂ = 0 := by
    have h0_prod : (1 - p) * c₂ ^ 2 = 0 := by nlinarith [sq_nonneg c₂]
    rcases mul_eq_zero.mp h0_prod with h1p | hc2sq
    · linarith
    · exact sq_eq_zero_iff.mp hc2sq
  have hc₁_sq : c₁ ^ 2 = 1 := by
    rw [hc₂_zero, zero_pow (by norm_num), add_zero] at hc_sq; exact hc_sq
  have hR₁_eq : R₁ = P' := by
    apply Subtype.ext; apply ext_symm
    rw [hu₁_eq, hv_eq, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
    have hv_eq_c1 : v.ofLp = c₁ • u₁.ofLp := by
      rw [hv_decomp, hc₂_zero, zero_smul, add_zero]
    ext i j
    simp only [Matrix.vecMulVec_apply, hv_eq_c1, Pi.smul_apply, smul_eq_mul]
    calc u₁.ofLp i * u₁.ofLp j = c₁ ^ 2 * (u₁.ofLp i * u₁.ofLp j) := by rw [hc₁_sq, one_mul]
      _ = c₁ * u₁.ofLp i * (c₁ * u₁.ofLp j) := by ring
  exact ⟨hp_eq_half, hR₁_eq⟩

/-- **Corollary `servkia`**: Assuming `φ` additionally fixes `(1/2) I` and is continuous at
`(1/2) I` (omitting unused continuity at `I` once `varphi` and `f_P` from `corollary_posl2` are
given), `f_P(1/2) = 1/2`, `f_P` is continuous at `1/2`, `φ((1/2) P) = (1/2) varphi(P)`,
`P ⊥ Q → varphi(P) ⊥ varphi(Q)`, `φ(P + Q) = varphi(P) + varphi(Q)`, and
`φ((1/2) P + Q) = (1/2) varphi(P) + varphi(Q)` for orthogonal `P, Q ∈ P_n^1`. -/
theorem corollary_servkia {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hhalf : φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hconthalf : ContinuousAt φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩)
    {varphi : RankOneProj n → RankOneProj n} {f : RankOneProj n → ℝ → ℝ}
    (hf : ∀ P : RankOneProj n,
      StrictMonoOn (f P) (Set.Icc 0 1) ∧
      Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      f P 0 = 0 ∧ f P 1 = 1 ∧
      φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = (varphi P).1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1) :
    (∀ P : RankOneProj n,
      f P (1 / 2) = 1 / 2 ∧
      ContinuousAt (f P) (1 / 2) ∧
      φ ⟨(1 / 2 : ℝ) • P.1, smul_proj_mem_Icc_zero_one P ⟨by norm_num, by norm_num⟩⟩ =
        (1 / 2 : ℝ) • (varphi P).1) ∧
    (∀ P Q : RankOneProj n, AreOrthogonalProj P Q → AreOrthogonalProj (varphi P) (varphi Q)) ∧
    (∀ (P Q : RankOneProj n) (hPQ : AreOrthogonalProj P Q),
      φ ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ = (varphi P).1 + (varphi Q).1) ∧
    (∀ (P Q : RankOneProj n) (hPQ : AreOrthogonalProj P Q),
      φ ⟨(1 / 2 : ℝ) • P.1 + Q.1, half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ =
        (1 / 2 : ℝ) • (varphi P).1 + (varphi Q).1) := by
  have hitem1 : ∀ P : RankOneProj n,
      f P (1 / 2) = 1 / 2 ∧
      ContinuousAt (f P) (1 / 2) ∧
      φ ⟨(1 / 2 : ℝ) • P.1, smul_proj_mem_Icc_zero_one P ⟨by norm_num, by norm_num⟩⟩ =
        (1 / 2 : ℝ) • (varphi P).1 := fun P ↦ by
    let A : Set.Icc (0 : SymmetricMatrix n) 1 := ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩
    have hA : A.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 :=
      scalar_mem_openMatrixInterval (by norm_num) (by norm_num)
    have hseq_bounds : ∀ k : ℕ, 0 < (1 / 2 : ℝ) - 1 / (k + 3 : ℝ) ∧
        (1 / 2 : ℝ) - 1 / (k + 3 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) < (1 / 2 : ℝ) + 1 / (k + 3 : ℝ) ∧
        (1 / 2 : ℝ) + 1 / (k + 3 : ℝ) < 1 := fun k ↦ by
      have hk3 : (3 : ℝ) ≤ k + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < 1 / (k + 3 : ℝ) := by positivity
      have hle : 1 / (k + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    let Aseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1 := fun k ↦
      ⟨((1 / 2 : ℝ) - 1 / (k + 3 : ℝ)) • 1,
        openMatrixInterval_subset_Icc 0 1
          (scalar_mem_openMatrixInterval (hseq_bounds k).1
            ((hseq_bounds k).2.1.trans (by norm_num)))⟩
    let Bseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1 := fun k ↦
      ⟨((1 / 2 : ℝ) + 1 / (k + 3 : ℝ)) • 1,
        openMatrixInterval_subset_Icc 0 1
          (scalar_mem_openMatrixInterval
            ((by norm_num : (0 : ℝ) < 1 / 2).trans (hseq_bounds k).2.2.1)
            (hseq_bounds k).2.2.2)⟩
    have hA_mem : ∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := fun k ↦
      scalar_mem_openMatrixInterval (hseq_bounds k).1 ((hseq_bounds k).2.1.trans (by norm_num))
    have hB_mem : ∀ k : ℕ, (Bseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := fun k ↦
      scalar_mem_openMatrixInterval ((by norm_num : (0 : ℝ) < 1 / 2).trans (hseq_bounds k).2.2.1)
        (hseq_bounds k).2.2.2
    have hinv_lim : Filter.Tendsto (fun k : ℕ ↦ 1 / (k + 3 : ℝ)) Filter.atTop (nhds 0) := by
      rw [show (fun k : ℕ ↦ 1 / (k + 3 : ℝ)) = fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) + 1) by
        ext k; push_cast; ring]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)
    have hAseq_lim_sub : Filter.Tendsto Aseq Filter.atTop (nhds A) := by
      rw [tendsto_subtype_rng]
      simpa [Aseq, A] using (tendsto_const_nhds.sub hinv_lim).smul tendsto_const_nhds
    have hBseq_lim_sub : Filter.Tendsto Bseq Filter.atTop (nhds A) := by
      rw [tendsto_subtype_rng]
      simpa [Bseq, A] using (tendsto_const_nhds.add hinv_lim).smul tendsto_const_nhds
    have hAseq_lim : Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds A.1) :=
      (continuous_subtype_val.tendsto A).comp hAseq_lim_sub
    have hBseq_lim : Filter.Tendsto (fun k ↦ (Bseq k).1) Filter.atTop (nhds A.1) :=
      (continuous_subtype_val.tendsto A).comp hBseq_lim_sub
    have hkd := corollary_kdajbuze hφ h0 hcont0 P (hf P).1 (hf P).2.1 (hf P).2.2.2.2.2
      hA hA_mem hB_mem (fun k ↦ scalar_strictlyLoewnerLT (hseq_bounds k).2.1)
      (fun k ↦ scalar_strictlyLoewnerLT (hseq_bounds k).2.2.1)
      hAseq_lim hBseq_lim (hconthalf.tendsto.comp hAseq_lim_sub)
      (hconthalf.tendsto.comp hBseq_lim_sub)
    have ht₀ : alpha 0 P A.1 = 1 / 2 := alpha_zero_smul_one P (by norm_num)
    have ht₀_phi : alpha 0 (varphi P) (φ A) = 1 / 2 := by
      change alpha 0 (varphi P) (φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩) = 1 / 2
      rw [hhalf]; exact alpha_zero_smul_one (varphi P) (by norm_num)
    rw [ht₀, ht₀_phi] at hkd
    exact ⟨hkd.2, hkd.1, by rw [(hf P).2.2.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩, hkd.2]⟩
  have hpair : ∀ (P Q : RankOneProj n) (hPQ : AreOrthogonalProj P Q),
      AreOrthogonalProj (varphi P) (varphi Q) ∧
      φ ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ = (varphi P).1 + (varphi Q).1 ∧
      φ ⟨(1 / 2 : ℝ) • P.1 + Q.1, half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ =
        (1 / 2 : ℝ) • (varphi P).1 + (varphi Q).1 := by
    intro P Q hPQ
    have hPQ_ne : P ≠ Q := fun heq ↦ by
      subst heq
      have h0P : (P.1 : Matrix (Fin n) (Fin n) ℝ) * P.1 = 0 := areOrthogonalProj_iff.mp hPQ
      rw [P.2.1] at h0P
      exact P.2.ne_zero (ext_symm h0P)
    have hnicce := lemma_nicce hφ h0 hcont0
    have hvarphi_ne : varphi P ≠ varphi Q := fun heq ↦ hPQ_ne (by
      have h1_eq : φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = φ ⟨Q.1, proj_mem_Icc_zero_one Q⟩ := by
        rw [(hf P).2.2.2.2.1, (hf Q).2.2.2.2.1, heq]
      exact Subtype.ext
        (congrArg (fun Z : Set.Icc (0 : SymmetricMatrix n) 1 ↦ Z.1) (hnicce.1 h1_eq)))
    let M : SymmetricMatrix n := φ ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩
    have hP_le_M : (varphi P).1 ≤ M := by
      rw [← (hf P).2.2.2.2.1]
      exact (isOrderEmbeddingOn_iff.mp hφ ⟨P.1, proj_mem_Icc_zero_one P⟩
        ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩).mp (le_add_of_nonneg_right Q.2.nonneg)
    have hQ_le_M : (varphi Q).1 ≤ M := by
      rw [← (hf Q).2.2.2.2.1]
      exact (isOrderEmbeddingOn_iff.mp hφ ⟨Q.1, proj_mem_Icc_zero_one Q⟩
        ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩).mp (le_add_of_nonneg_left P.2.nonneg)
    have hM_le_1 : M ≤ 1 := by
      rw [← h1]
      exact (isOrderEmbeddingOn_iff.mp hφ ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩
        ⟨1, one_mem_Icc_zero_one⟩).mp (add_proj_mem_Icc_zero_one_of_ortho hPQ).2
    have hM_rank : (M : Matrix (Fin n) (Fin n) ℝ).rank = 2 :=
      (hnicce.2 ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩).trans
        (rank_add_of_areOrthogonalProj hPQ)
    obtain ⟨hM_idem, hM_range⟩ :=
      isProj_of_le_one_of_rank_two hvarphi_ne hP_le_M hQ_le_M hM_le_1 hM_rank
    let H : SymmetricMatrix n :=
      φ ⟨(1 / 2 : ℝ) • (P.1 + Q.1), half_sum_proj_mem_Icc_zero_one_of_ortho hPQ⟩
    have h2H_eq : (2 : ℝ) • H = M := by
      have hP_le_2H : (varphi P).1 ≤ (2 : ℝ) • H := by
        have hhalfP : (⟨(1 / 2 : ℝ) • P.1,
            smul_proj_mem_Icc_zero_one P ⟨by norm_num, by norm_num⟩⟩ :
            Set.Icc (0 : SymmetricMatrix n) 1) ≤
            ⟨(1 / 2 : ℝ) • (P.1 + Q.1), half_sum_proj_mem_Icc_zero_one_of_ortho hPQ⟩ :=
          smul_le_smul_right_symm (le_add_of_nonneg_right Q.2.nonneg) (by norm_num)
        have hφ_le := (isOrderEmbeddingOn_iff.mp hφ _ _).mp hhalfP
        rw [(hitem1 P).2.2] at hφ_le
        have hsm := smul_le_smul_right_symm hφ_le (by norm_num : (0 : ℝ) ≤ 2)
        calc (varphi P).1 = (2 : ℝ) • ((1 / 2 : ℝ) • (varphi P).1) := by
              rw [smul_smul]; norm_num
          _ ≤ (2 : ℝ) • H := hsm
      have hQ_le_2H : (varphi Q).1 ≤ (2 : ℝ) • H := by
        have hhalfQ : (⟨(1 / 2 : ℝ) • Q.1,
            smul_proj_mem_Icc_zero_one Q ⟨by norm_num, by norm_num⟩⟩ :
            Set.Icc (0 : SymmetricMatrix n) 1) ≤
            ⟨(1 / 2 : ℝ) • (P.1 + Q.1), half_sum_proj_mem_Icc_zero_one_of_ortho hPQ⟩ :=
          smul_le_smul_right_symm (le_add_of_nonneg_left P.2.nonneg) (by norm_num)
        have hφ_le := (isOrderEmbeddingOn_iff.mp hφ _ _).mp hhalfQ
        rw [(hitem1 Q).2.2] at hφ_le
        have hsm := smul_le_smul_right_symm hφ_le (by norm_num : (0 : ℝ) ≤ 2)
        calc (varphi Q).1 = (2 : ℝ) • ((1 / 2 : ℝ) • (varphi Q).1) := by
              rw [smul_smul]; norm_num
          _ ≤ (2 : ℝ) • H := hsm
      have h2H_le_1 : (2 : ℝ) • H ≤ 1 := by
        have hH_le : H ≤ (1 / 2 : ℝ) • 1 := by
          rw [← hhalf]
          exact (isOrderEmbeddingOn_iff.mp hφ
            ⟨(1 / 2 : ℝ) • (P.1 + Q.1), half_sum_proj_mem_Icc_zero_one_of_ortho hPQ⟩
            ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩).mp
            (smul_le_smul_right_symm (add_proj_mem_Icc_zero_one_of_ortho hPQ).2 (by norm_num))
        have hsm := smul_le_smul_right_symm hH_le (by norm_num : (0 : ℝ) ≤ 2)
        calc (2 : ℝ) • H ≤ (2 : ℝ) • ((1 / 2 : ℝ) • (1 : SymmetricMatrix n)) := hsm
          _ = 1 := by rw [smul_smul]; norm_num
      have h2H_rank : ((2 : ℝ) • H : Matrix (Fin n) (Fin n) ℝ).rank = 2 := by
        have hr1 : ((2 : ℝ) • H : Matrix (Fin n) (Fin n) ℝ).rank =
            (H : Matrix (Fin n) (Fin n) ℝ).rank := by
          have hrg : LinearMap.range (((2 : ℝ) • H : SymmetricMatrix n) :
              Matrix (Fin n) (Fin n) ℝ).mulVecLin =
              LinearMap.range (H : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
            ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, coe_smul_symm,
              Matrix.smul_mulVec]
            exact ⟨fun ⟨v, hv⟩ ↦ ⟨(2 : ℝ) • v, by rw [Matrix.mulVec_smul, hv]⟩,
              fun ⟨v, hv⟩ ↦ ⟨(2 : ℝ)⁻¹ • v, by
                rw [Matrix.mulVec_smul, smul_smul]; norm_num; exact hv⟩⟩
          change Module.finrank ℝ (LinearMap.range (((2 : ℝ) • H : SymmetricMatrix n) :
            Matrix (Fin n) (Fin n) ℝ).mulVecLin) =
            Module.finrank ℝ (LinearMap.range (H : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
          rw [hrg]
        have hr2 : (H : Matrix (Fin n) (Fin n) ℝ).rank =
            (((1 / 2 : ℝ) • (P.1 + Q.1) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank :=
          hnicce.2 ⟨(1 / 2 : ℝ) • (P.1 + Q.1), half_sum_proj_mem_Icc_zero_one_of_ortho hPQ⟩
        have hr3 : (((1 / 2 : ℝ) • (P.1 + Q.1) : SymmetricMatrix n) :
            Matrix (Fin n) (Fin n) ℝ).rank =
            ((P.1 + Q.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank := by
          have hrg : LinearMap.range (((1 / 2 : ℝ) • (P.1 + Q.1) : SymmetricMatrix n) :
              Matrix (Fin n) (Fin n) ℝ).mulVecLin =
              LinearMap.range ((P.1 + Q.1 : SymmetricMatrix n) :
                Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
            ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, coe_smul_symm,
              Matrix.smul_mulVec]
            exact ⟨fun ⟨v, hv⟩ ↦ ⟨(1 / 2 : ℝ) • v, by rw [Matrix.mulVec_smul, hv]⟩,
              fun ⟨v, hv⟩ ↦ ⟨(2 : ℝ) • v, by
                rw [Matrix.mulVec_smul, smul_smul]; norm_num; exact hv⟩⟩
          change Module.finrank ℝ (LinearMap.range (((1 / 2 : ℝ) • (P.1 + Q.1) :
            SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).mulVecLin) =
            Module.finrank ℝ (LinearMap.range ((P.1 + Q.1 : SymmetricMatrix n) :
              Matrix (Fin n) (Fin n) ℝ).mulVecLin)
          rw [hrg]
        rw [hr1, hr2, hr3, rank_add_of_areOrthogonalProj hPQ]
      obtain ⟨h2H_idem, h2H_range⟩ :=
        isProj_of_le_one_of_rank_two hvarphi_ne hP_le_2H hQ_le_2H h2H_le_1 h2H_rank
      exact eq_of_isProj_of_range_eq_h h2H_idem hM_idem (h2H_range.trans hM_range.symm)
    have hH_eq : H = (1 / 2 : ℝ) • M := by
      calc H = (1 / 2 : ℝ) • ((2 : ℝ) • H) := by rw [smul_smul]; norm_num
        _ = (1 / 2 : ℝ) • M := by rw [h2H_eq]
    let N : SymmetricMatrix n :=
      φ ⟨(1 / 2 : ℝ) • P.1 + Q.1, half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩
    have hHM : (1 / 2 : ℝ) • M ≤ N := by
      rw [← hH_eq]
      refine (isOrderEmbeddingOn_iff.mp hφ _ _).mp ?_
      change (1 / 2 : ℝ) • (P.1 + Q.1) ≤ (1 / 2 : ℝ) • P.1 + Q.1
      rw [smul_add]
      exact add_le_add le_rfl
        ((smul_le_smul_left_symm Q.2.nonneg (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (one_smul ℝ Q.1))
    have hQN : (varphi Q).1 ≤ N := by
      rw [← (hf Q).2.2.2.2.1]
      refine (isOrderEmbeddingOn_iff.mp hφ ⟨Q.1, proj_mem_Icc_zero_one Q⟩
        ⟨(1 / 2 : ℝ) • P.1 + Q.1, half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩).mp ?_
      exact le_add_of_nonneg_left (smul_proj_mem_Icc_zero_one P ⟨by norm_num, by norm_num⟩).1
    have hNM : N ≤ M := by
      refine (isOrderEmbeddingOn_iff.mp hφ _ _).mp ?_
      change (1 / 2 : ℝ) • P.1 + Q.1 ≤ P.1 + Q.1
      exact add_le_add
        ((smul_le_smul_left_symm P.2.nonneg (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (one_smul ℝ P.1)) le_rfl
    have hNM_ne : N ≠ M := fun heq ↦ by
      have hsub : (⟨(1 / 2 : ℝ) • P.1 + Q.1,
          half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ : Set.Icc (0 : SymmetricMatrix n) 1) =
          ⟨P.1 + Q.1, add_proj_mem_Icc_zero_one_of_ortho hPQ⟩ := hnicce.1 heq
      have hP_half : (1 / 2 : ℝ) • P.1 = P.1 := by
        have := congrArg (fun Z : Set.Icc (0 : SymmetricMatrix n) 1 ↦ Z.1) hsub
        dsimp only at this; exact add_right_cancel this
      have hP0 : P.1 = 0 := by
        have hsub_id : (1 : ℝ) • P.1 - (1 / 2 : ℝ) • P.1 = (1 / 2 : ℝ) • P.1 := by
          rw [← sub_smul]; norm_num
        rw [one_smul, hP_half, sub_self] at hsub_id
        exact hsub_id.symm
      exact P.2.ne_zero hP0
    have hMQ : (M : Matrix (Fin n) (Fin n) ℝ) * (varphi Q).1 = (varphi Q).1 := by
      ext i j
      have hmul : ∀ w : Fin n → ℝ, (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          (((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) =
          ((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := fun w ↦ by
        have hmem : ((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin w ∈
            LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
          rw [hM_range]; exact Submodule.mem_sup_right ⟨w, rfl⟩
        rcases hmem with ⟨z, hz⟩
        change (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ z =
          ((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w at hz
        rw [← hz, Matrix.mulVec_mulVec, hM_idem]
      have hcol := congr_fun (hmul (Pi.single j 1)) i
      rw [Matrix.mulVec_mulVec] at hcol
      simpa [Matrix.mulVec_single] using hcol
    have hQM : ((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ) * M = (varphi Q).1 := by
      have hT := congr_arg Matrix.transpose hMQ
      rwa [Matrix.transpose_mul, (symm_isSymm M).eq, (symm_isSymm (varphi Q).1).eq] at hT
    have hR₁_idem : ((M - (varphi Q).1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *
        ((M - (varphi Q).1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
        ((M - (varphi Q).1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [coe_sub_symm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hM_idem, hMQ, hQM,
        (varphi Q).2.1]
      abel
    have hR₁_rank :
        ((M - (varphi Q).1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank = 1 := by
      have hM_tr : (M : Matrix (Fin n) (Fin n) ℝ).trace = 2 := by
        have htr := rank_eq_trace_of_idemp hM_idem
        rw [hM_rank] at htr; norm_num at htr; exact htr.symm
      have htr :
          ((M - (varphi Q).1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).trace = 1 := by
        rw [coe_sub_symm, Matrix.trace_sub, hM_tr, trace_rankOneProj (varphi Q)]; norm_num
      have hcast : (((M - (varphi Q).1 : SymmetricMatrix n) :
          Matrix (Fin n) (Fin n) ℝ).rank : ℝ) = 1 := by
        rw [rank_eq_trace_of_idemp hR₁_idem, htr]
      exact Nat.cast_injective (by norm_cast at hcast)
    let R₁ : RankOneProj n := ⟨M - (varphi Q).1, hR₁_idem, hR₁_rank⟩
    have hR₁_ortho : AreOrthogonalProj R₁ (varphi Q) := by
      rw [areOrthogonalProj_iff]
      change ((M : Matrix (Fin n) (Fin n) ℝ) - (varphi Q).1) * (varphi Q).1 = 0
      rw [Matrix.sub_mul, hMQ, (varphi Q).2.1, sub_self]
    have hM_split : M = R₁.1 + (varphi Q).1 := by
      change M = (M - (varphi Q).1) + (varphi Q).1; abel
    have hNQ_le : 0 ≤ N - (varphi Q).1 := sub_nonneg.mpr hQN
    have hNQ_le_R₁ : N - (varphi Q).1 ≤ R₁.1 := sub_le_sub_right hNM (varphi Q).1
    obtain ⟨p, hp_mem, hp_eq⟩ := eq_smul_rankOneProj_of_le hNQ_le hNQ_le_R₁
    have hN_eq : N = p • R₁.1 + (varphi Q).1 := by
      calc N = (N - (varphi Q).1) + (varphi Q).1 := (sub_add_cancel N (varphi Q).1).symm
        _ = p • R₁.1 + (varphi Q).1 := by rw [hp_eq]
    have hp_lt_one : p < 1 := lt_of_le_of_ne hp_mem.2 fun hp1 ↦
      hNM_ne (by rw [hN_eq, hp1, one_smul, hM_split])
    have hp_ge_half : 1 / 2 ≤ p := by
      obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_rankOneProjOfUnitVec R₁
      have hq := symm_le_iff_dotProduct_h.mp hHM u₁.ofLp
      have hRu : (R₁.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u₁.ofLp = u₁.ofLp := by
        rw [hu₁_eq]; exact rankOneProjOfUnitVec_mulVec_self_h u₁ hu₁
      have hQu : ((varphi Q).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u₁.ofLp = 0 := by
        have h0_mul := areOrthogonalProj_iff.mp hR₁_ortho
        have hT := congr_arg Matrix.transpose h0_mul
        rw [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm R₁.1).eq,
          (symm_isSymm (varphi Q).1).eq] at hT
        have hmul := congr_arg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A *ᵥ u₁.ofLp) hT
        rw [← Matrix.mulVec_mulVec, hRu, Matrix.zero_mulVec] at hmul
        exact hmul
      rw [hM_split, hN_eq] at hq
      simp only [coe_smul_symm, coe_add_symm, Matrix.smul_mulVec, Matrix.add_mulVec, hRu, hQu,
        add_zero, dotProduct_smul, smul_eq_mul, unitVec_dotProduct_self_h u₁ hu₁, mul_one] at hq
      exact hq
    have hf_not : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, ¬ (f P t • (varphi P).1 ≤ N) := by
      intro t ht hle_N
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
      rw [← (hf P).2.2.2.2.2 t ht_mem] at hle_N
      have hback : t • P.1 ≤ (1 / 2 : ℝ) • P.1 + Q.1 :=
        (isOrderEmbeddingOn_iff.mp hφ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht_mem⟩
          ⟨(1 / 2 : ℝ) • P.1 + Q.1, half_smul_add_proj_mem_Icc_zero_one_of_ortho hPQ⟩).mpr hle_N
      obtain ⟨x, hx, hx_eq⟩ := exists_rankOneProjOfUnitVec P
      have hPx : (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
        rw [hx_eq]; exact rankOneProjOfUnitVec_mulVec_self_h x hx
      have hQx : (Q.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = 0 := by
        have h0_mul := areOrthogonalProj_iff.mp hPQ
        have hT := congr_arg Matrix.transpose h0_mul
        rw [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm P.1).eq,
          (symm_isSymm Q.1).eq] at hT
        have hmul := congr_arg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A *ᵥ x.ofLp) hT
        rw [← Matrix.mulVec_mulVec, hPx, Matrix.zero_mulVec] at hmul
        exact hmul
      have hq := symm_le_iff_dotProduct_h.mp hback x.ofLp
      simp only [coe_smul_symm, coe_add_symm, Matrix.smul_mulVec, Matrix.add_mulVec, hPx, hQx,
        add_zero, dotProduct_smul, smul_eq_mul, unitVec_dotProduct_self_h x hx, mul_one] at hq
      linarith [ht.1]
    have hP'_le_RQ : (varphi P).1 ≤ R₁.1 + (varphi Q).1 := by rwa [← hM_split]
    have hRQ_le1 : R₁.1 + (varphi Q).1 ≤ 1 := by rwa [← hM_split]
    obtain ⟨hp_eq_half, hR₁_eq⟩ := servkia_cauchyschwarz_step hp_ge_half hp_lt_one hR₁_ortho
      hN_eq hP'_le_RQ hRQ_le1 (hitem1 P).1 (hitem1 P).2.1 hf_not
    have hortho' : AreOrthogonalProj (varphi P) (varphi Q) := hR₁_eq ▸ hR₁_ortho
    have hsum' : M = (varphi P).1 + (varphi Q).1 := by rw [hM_split, hR₁_eq]
    have hhalf_sum' : N = (1 / 2 : ℝ) • (varphi P).1 + (varphi Q).1 := by
      rw [hN_eq, hp_eq_half, hR₁_eq]
    exact ⟨hortho', hsum', hhalf_sum'⟩
  exact ⟨hitem1, fun P Q h ↦ (hpair P Q h).1, fun P Q h ↦ (hpair P Q h).2.1,
    fun P Q h ↦ (hpair P Q h).2.2⟩

end CorollaryServkia

section LemmaMikmik

private lemma ortho_unitVec_fin_two (y₀ : EuclideanSpace ℝ (Fin 2)) (hy₀ : ‖y₀‖ = 1) :
    ‖WithLp.toLp 2 ![-y₀.ofLp 1, y₀.ofLp 0]‖ = 1 ∧
      ⟪y₀, WithLp.toLp 2 ![-y₀.ofLp 1, y₀.ofLp 0]⟫_ℝ = 0 ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        z = ⟪y₀, z⟫_ℝ • y₀ +
          ⟪WithLp.toLp 2 ![-y₀.ofLp 1, y₀.ofLp 0], z⟫_ℝ •
            WithLp.toLp 2 ![-y₀.ofLp 1, y₀.ofLp 0] := by
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-y₀.ofLp 1, y₀.ofLp 0]
  have h0_dot : y₀.ofLp 0 * y₀.ofLp 0 + y₀.ofLp 1 * y₀.ofLp 1 = 1 := by
    have h := unitVec_dotProduct_self_h y₀ hy₀
    simp only [dotProduct, Fin.sum_univ_two] at h; exact h
  have hy₁ : ‖y₁‖ = 1 := by
    have hsq : ‖y₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [y₁, star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [h0_dot]
    nlinarith [norm_nonneg y₁]
  have horth : ⟪y₀, y₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [y₁, star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin 2), z = ⟪y₀, z⟫_ℝ • y₀ + ⟪y₁, z⟫_ℝ • y₁ := by
    intro z; apply PiLp.ext; intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [y₁, star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · have h0 : z.ofLp 0 = (z.ofLp 0 * y₀.ofLp 0 + z.ofLp 1 * y₀.ofLp 1) * y₀.ofLp 0 +
          (z.ofLp 0 * -y₀.ofLp 1 + z.ofLp 1 * y₀.ofLp 0) * -y₀.ofLp 1 := by
        linear_combination z.ofLp 0 * (-h0_dot)
      simpa using h0
    · have h1 : z.ofLp 1 = (z.ofLp 0 * y₀.ofLp 0 + z.ofLp 1 * y₀.ofLp 1) * y₀.ofLp 1 +
          (z.ofLp 0 * -y₀.ofLp 1 + z.ofLp 1 * y₀.ofLp 0) * y₀.ofLp 0 := by
        linear_combination z.ofLp 1 * (-h0_dot)
      simpa using h1
  exact ⟨hy₁, horth, hdecomp⟩

private lemma rankOneProj_perp_of_fin_two (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    (1 : SymmetricMatrix 2) - (rankOneProjOfUnitVec u₀ hu₀).1 =
      (rankOneProjOfUnitVec (WithLp.toLp 2 ![-u₀.ofLp 1, u₀.ofLp 0])
        (ortho_unitVec_fin_two u₀ hu₀).1).1 := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u₀.ofLp 1, u₀.ofLp 0]
  obtain ⟨hu₁, _, hdecomp⟩ := ortho_unitVec_fin_two u₀ hu₀
  apply ext_symm; rw [coe_sub_symm, coe_one_symm, coe_rankOneProjOfUnitVec,
    coe_rankOneProjOfUnitVec]
  apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro z
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec u₀.ofLp u₀.ofLp).toEuclideanLin z =
      z - ⟪u₀, z⟫_ℝ • u₀ := by
    apply PiLp.ext; intro i
    have hin : ⟪u₀, z⟫_ℝ = u₀.ofLp ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hin]
    change z.ofLp i - (Matrix.vecMulVec u₀.ofLp u₀.ofLp *ᵥ z.ofLp) i =
      z.ofLp i - (u₀.ofLp ⬝ᵥ z.ofLp) * u₀.ofLp i
    congr 1; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (Matrix.vecMulVec u₁.ofLp u₁.ofLp).toEuclideanLin z = ⟪u₁, z⟫_ℝ • u₁ := by
    apply PiLp.ext; intro i
    have hin : ⟪u₁, z⟫_ℝ = u₁.ofLp ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, hin, Matrix.mulVec,
      Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hdecomp z)

private lemma exists_ortho_unitVec {n : ℕ} (hn : 2 ≤ n) (x₁ : EuclideanSpace ℝ (Fin n)) :
    ∃ x₂ : EuclideanSpace ℝ (Fin n), ‖x₂‖ = 1 ∧ ⟪x₁, x₂⟫_ℝ = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {x₁}
  have hfin : Module.finrank ℝ S ≤ 1 := (finrank_span_le_card _).trans (by simp)
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ (Sᗮ) := by omega
  have hnt : Nontrivial (Sᗮ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : Sᗮ)
  have hwnorm : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hw)
  refine ⟨‖(w : EuclideanSpace ℝ (Fin n))‖⁻¹ • (w : EuclideanSpace ℝ (Fin n)),
    by simp [norm_smul, inv_mul_cancel₀ hwnorm], ?_⟩
  rw [inner_smul_right, w.2 x₁ (Submodule.mem_span_singleton_self x₁), mul_zero]

/-- **Lemma `mikmik`**: For `2 ≤ n`, `R ∈ P_n^1`, and `1/2 < s < 1`, there exist orthogonal
rank-one projections `P, Q ∈ P_n^1` (`P ⊥ Q`) such that `p • R ≤ (1/2) • P + Q ↔ p ≤ s`
for every `p : ℝ`. -/
theorem lemma_mikmik {n : ℕ} (hn : 2 ≤ n) (R : RankOneProj n) {s : ℝ}
    (hs : 1 / 2 < s ∧ s < 1) :
    ∃ P Q : RankOneProj n, AreOrthogonalProj P Q ∧
      ∀ p : ℝ, p • R.1 ≤ (1 / 2 : ℝ) • P.1 + Q.1 ↔ p ≤ s := by
  obtain ⟨P₀, Q₀, hs_eq⟩ := corollary_trvtriv s 1 (1 / 2) (by norm_num) hs.1 hs.2
  obtain ⟨y₀, hy₀, hQ₀⟩ := exists_rankOneProjOfUnitVec Q₀
  obtain ⟨u₀, hu₀, hP₀⟩ := exists_rankOneProjOfUnitVec P₀
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-y₀.ofLp 1, y₀.ofLp 0]
  obtain ⟨hy₁, hy_orth_raw, hy_decomp_raw⟩ := ortho_unitVec_fin_two y₀ hy₀
  have hy_orth : ⟪y₀, y₁⟫_ℝ = 0 := hy_orth_raw
  have hy_decomp : ∀ z : EuclideanSpace ℝ (Fin 2), z = ⟪y₀, z⟫_ℝ • y₀ + ⟪y₁, z⟫_ℝ • y₁ :=
    hy_decomp_raw
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u₀.ofLp 1, u₀.ofLp 0]
  obtain ⟨hu₁, hu_orth_raw, _⟩ := ortho_unitVec_fin_two u₀ hu₀
  have hu_orth : ⟪u₀, u₁⟫_ℝ = 0 := hu_orth_raw
  obtain ⟨x₁, hx₁, hR⟩ := exists_rankOneProjOfUnitVec R
  obtain ⟨x₂, hx₂, hx_orth⟩ := exists_ortho_unitVec hn x₁
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) := fun z ↦
    ⟪y₀, z⟫_ℝ • x₁ + ⟪y₁, z⟫_ℝ • x₂
  let Ladj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) := fun w ↦
    ⟪x₁, w⟫_ℝ • y₀ + ⟪x₂, w⟫_ℝ • y₁
  have hL_inner : ∀ v z : EuclideanSpace ℝ (Fin 2), ⟪L v, L z⟫_ℝ = ⟪v, z⟫_ℝ := fun v z ↦ by
    have hy_orth' : ⟪y₁, y₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy_orth
    have hx_orth' : ⟪x₂, x₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx_orth
    have hy₀_sq : ⟪y₀, y₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy₀, one_pow]
    have hy₁_sq : ⟪y₁, y₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy₁, one_pow]
    have hx₁_sq : ⟪x₁, x₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx₁, one_pow]
    have hx₂_sq : ⟪x₂, x₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx₂, one_pow]
    have h1 : ⟪L v, L z⟫_ℝ = ⟪y₀, v⟫_ℝ * ⟪y₀, z⟫_ℝ + ⟪y₁, v⟫_ℝ * ⟪y₁, z⟫_ℝ := by
      simp only [L, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hx₁_sq, hx₂_sq, hx_orth, hx_orth']
      ring
    have h2 : ⟪v, z⟫_ℝ = ⟪y₀, v⟫_ℝ * ⟪y₀, z⟫_ℝ + ⟪y₁, v⟫_ℝ * ⟪y₁, z⟫_ℝ := by
      conv_lhs => rw [hy_decomp v, hy_decomp z]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hy₀_sq, hy₁_sq, hy_orth, hy_orth']
      ring
    exact h1.trans h2.symm
  have hL_adj : ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin n)),
      ⟪L v, w⟫_ℝ = ⟪v, Ladj w⟫_ℝ := fun v w ↦ by
    have hy_orth' : ⟪y₁, y₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy_orth
    have hy₀_sq : ⟪y₀, y₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy₀, one_pow]
    have hy₁_sq : ⟪y₁, y₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy₁, one_pow]
    have h1 : ⟪L v, w⟫_ℝ = ⟪y₀, v⟫_ℝ * ⟪x₁, w⟫_ℝ + ⟪y₁, v⟫_ℝ * ⟪x₂, w⟫_ℝ := by
      simp only [L, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have h2 : ⟪v, Ladj w⟫_ℝ = ⟪y₀, v⟫_ℝ * ⟪x₁, w⟫_ℝ + ⟪y₁, v⟫_ℝ * ⟪x₂, w⟫_ℝ := by
      conv_lhs => lhs; rw [hy_decomp v]
      simp only [Ladj, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hy₀_sq, hy₁_sq, hy_orth, hy_orth']
      ring
    exact h1.trans h2.symm
  have hLy₀ : L y₀ = x₁ := by
    have hy₀_sq : ⟪y₀, y₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy₀, one_pow]
    have hy_orth' : ⟪y₁, y₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy_orth
    change ⟪y₀, y₀⟫_ℝ • x₁ + ⟪y₁, y₀⟫_ℝ • x₂ = x₁
    rw [hy₀_sq, hy_orth', one_smul, zero_smul, add_zero]
  have hLu₀_norm : ‖L u₀‖ = 1 := by
    have h := hL_inner u₀ u₀
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀, one_pow] at h
    nlinarith [norm_nonneg (L u₀)]
  have hLu₁_norm : ‖L u₁‖ = 1 := by
    have h := hL_inner u₁ u₁
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, one_pow] at h
    nlinarith [norm_nonneg (L u₁)]
  let P : RankOneProj n := rankOneProjOfUnitVec (L u₁) hLu₁_norm
  let Q : RankOneProj n := rankOneProjOfUnitVec (L u₀) hLu₀_norm
  have hPQ_ortho : AreOrthogonalProj P Q := by
    rw [areOrthogonalProj_iff, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
    have hdot : (L u₁).ofLp ⬝ᵥ (L u₀).ofLp = 0 := by
      have hu_orth' : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_orth
      have h := hL_inner u₁ u₀
      rw [hu_orth', EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct_comm] using h
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    calc ∑ k : Fin n, ((L u₁).ofLp i * (L u₁).ofLp k) * ((L u₀).ofLp k * (L u₀).ofLp j)
      _ = (L u₁).ofLp i * ((L u₁).ofLp ⬝ᵥ (L u₀).ofLp) * (L u₀).ofLp j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hdot, mul_zero, zero_mul]
  let M₀ : SymmetricMatrix 2 := (1 : ℝ) • P₀.1 + (1 / 2 : ℝ) • (1 - P₀.1)
  have hM₀_nonneg : 0 ≤ M₀ := by
    have h1P₀ : 0 ≤ (1 : SymmetricMatrix 2) - P₀.1 := sub_nonneg.mpr P₀.2.le_one
    exact add_nonneg (by simpa using P₀.2.nonneg)
      (smul_le_smul_left_symm h1P₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.trans' (by rw [zero_smul]))
  have hsub_u1 : (1 : SymmetricMatrix 2) - P₀.1 = (rankOneProjOfUnitVec u₁ hu₁).1 := by
    rw [hP₀]; exact rankOneProj_perp_of_fin_two u₀ hu₀
  have hM₀_quad : ∀ z : EuclideanSpace ℝ (Fin 2),
      z.ofLp ⬝ᵥ (M₀ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z.ofLp =
        (u₀.ofLp ⬝ᵥ z.ofLp) ^ 2 + (1 / 2 : ℝ) * (u₁.ofLp ⬝ᵥ z.ofLp) ^ 2 := fun z ↦ by
    dsimp only [M₀]
    rw [hsub_u1, hP₀]
    simp only [one_smul, coe_add_symm, coe_smul_symm, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_rankOneProjOfUnitVec_h]
  refine ⟨P, Q, hPQ_ortho, fun p ↦ ?_⟩
  have halpha_iff := le_alpha_iff Q₀ hM₀_nonneg p
  simp only [zero_add] at halpha_iff
  rw [← hs_eq] at halpha_iff
  rw [halpha_iff]
  rw [symm_le_iff_dotProduct_h, symm_le_iff_dotProduct_h]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (L (WithLp.toLp 2 v)).ofLp
    have h1 : x₁.ofLp ⬝ᵥ (L (WithLp.toLp 2 v)).ofLp = y₀.ofLp ⬝ᵥ v := by
      have heq : ⟪x₁, L (WithLp.toLp 2 v)⟫_ℝ = ⟪y₀, WithLp.toLp 2 v⟫_ℝ := by
        rw [← hLy₀, hL_inner]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at heq
      simp only [star_trivial] at heq
      rw [dotProduct_comm _ x₁.ofLp, dotProduct_comm _ y₀.ofLp] at heq
      simpa using heq
    have h2 : (L u₀).ofLp ⬝ᵥ (L (WithLp.toLp 2 v)).ofLp = u₀.ofLp ⬝ᵥ v := by
      have heq := hL_inner u₀ (WithLp.toLp 2 v)
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at heq
      simp only [star_trivial] at heq
      rw [dotProduct_comm _ (L u₀).ofLp, dotProduct_comm _ u₀.ofLp] at heq
      simpa using heq
    have h3 : (L u₁).ofLp ⬝ᵥ (L (WithLp.toLp 2 v)).ofLp = u₁.ofLp ⬝ᵥ v := by
      have heq := hL_inner u₁ (WithLp.toLp 2 v)
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at heq
      simp only [star_trivial] at heq
      rw [dotProduct_comm _ (L u₁).ofLp, dotProduct_comm _ u₁.ofLp] at heq
      simpa using heq
    rw [hR, coe_smul_symm, coe_add_symm, coe_smul_symm, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_rankOneProjOfUnitVec_h, dotProduct_rankOneProjOfUnitVec_h,
      dotProduct_rankOneProjOfUnitVec_h, h1, h2, h3] at hv
    rw [hQ₀, coe_smul_symm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_rankOneProjOfUnitVec_h, hM₀_quad (WithLp.toLp 2 v)]
    linarith
  · have hv := h (Ladj (WithLp.toLp 2 v)).ofLp
    have h1 : y₀.ofLp ⬝ᵥ (Ladj (WithLp.toLp 2 v)).ofLp = x₁.ofLp ⬝ᵥ v := by
      have heq : ⟪y₀, Ladj (WithLp.toLp 2 v)⟫_ℝ = ⟪x₁, WithLp.toLp 2 v⟫_ℝ := by
        rw [← hL_adj, hLy₀]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at heq
      simp only [star_trivial] at heq
      rw [dotProduct_comm _ y₀.ofLp, dotProduct_comm _ x₁.ofLp] at heq
      simpa using heq
    have h2 : u₀.ofLp ⬝ᵥ (Ladj (WithLp.toLp 2 v)).ofLp = (L u₀).ofLp ⬝ᵥ v := by
      have heq := (hL_adj u₀ (WithLp.toLp 2 v)).symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at heq
      simp only [star_trivial] at heq
      rw [dotProduct_comm _ u₀.ofLp, dotProduct_comm _ (L u₀).ofLp] at heq
      simpa using heq
    have h3 : u₁.ofLp ⬝ᵥ (Ladj (WithLp.toLp 2 v)).ofLp = (L u₁).ofLp ⬝ᵥ v := by
      have heq := (hL_adj u₁ (WithLp.toLp 2 v)).symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at heq
      simp only [star_trivial] at heq
      rw [dotProduct_comm _ u₁.ofLp, dotProduct_comm _ (L u₁).ofLp] at heq
      simpa using heq
    rw [hQ₀, coe_smul_symm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_rankOneProjOfUnitVec_h, hM₀_quad (Ladj (WithLp.toLp 2 v)),
      WithLp.toLp_ofLp, h1, h2, h3] at hv
    rw [hR, coe_smul_symm, coe_add_symm, coe_smul_symm, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_rankOneProjOfUnitVec_h, dotProduct_rankOneProjOfUnitVec_h,
      dotProduct_rankOneProjOfUnitVec_h]
    linarith

end LemmaMikmik

end Papers.arxiv_2606_20126
