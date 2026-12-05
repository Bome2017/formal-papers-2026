module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.StrongCospectrality

/-!
# Block Matrices and Fractional Revival Framework

Section 3 of Mohapatra and Pal (*Fractional revival in complementary prisms of graphs*,
`arXiv:2609.12725v1`): invariant block-vector subspaces and quotient matrix `M Q = Q H`
(Lemma `\label{6l1}`), fractional revival and PST equivalence under an isometric intertwiner
`M Q = Q H`, `Qᵀ Q = I` (Theorem `\label{6t1}`), block-matrix extension preserving fractional
revival and PST (Theorem `\label{6t4}`), and induced-subgraph attachment invariance for
`A`, `L`, and `Q` (Corollary `\label{6c2}`).

## Main declarations

- **Isometric intertwiner**: `intertwine_matrixWalk_mulVec`,
  `intertwine_hasFractionalRevivalAt_iff`, `intertwine_hasFractionalRevival_iff`,
  `intertwine_hasRealPSTAt_iff`, `intertwine_hasRealPST_iff`.
- **Lemma `\label{6l1}`**: `BlockSystem`, `blockLift`, `blockLiftMatrix`, `blockQuotient`,
  `BlockSystem.mulVec_blockLift`, `BlockSystem.invariant_span`, `BlockSystem.mul_blockLiftMatrix`,
  `BlockSystem.blockQuotient_isSymm`.
- **Theorem `\label{6t1}`**: `BlockSystem.hasFractionalRevival_iff`,
  `BlockSystem.hasFractionalRevivalAt_iff`, `BlockSystem.hasRealPST_iff`,
  `BlockSystem.hasRealPSTAt_iff`.
- **Theorem `\label{6t4}`**: `fromBlocks_ext_mul`, `fromBlocks_hasFractionalRevival_iff`,
  `fromBlocks_hasFractionalRevivalAt_iff`, `fromBlocks_hasRealPST_iff`,
  `fromBlocks_hasRealPSTAt_iff`, `BlockSystem.fromBlocks_hasFractionalRevival_iff`.
- **Corollary `\label{6c2}`**: `induced_ext_hasFractionalRevival_iff`,
  `induced_ext_hasFractionalRevivalAt_iff`, `induced_ext_hasRealPST_iff`,
  `induced_ext_hasRealPSTAt_iff`, `BlockSystem.induced_ext_hasFractionalRevival_iff`.

## Source correspondence

Corresponds to Section 3 (`\label{6s3}`, lines 243–362) of `ComplementaryPrism2026.tex`
(`arXiv:2609.12725v1`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_12725

/-! ### 1. General Isometric Intertwiner `M Q = Q H` with `Qᵀ Q = 1` -/

section Intertwiner

private lemma matrix_map_ofRealHom_mul {A B C : Type*} [Fintype B]
    (P : Matrix A B ℝ) (Q : Matrix B C ℝ) :
    (P * Q).map Complex.ofRealHom = P.map Complex.ofRealHom * Q.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma matrix_map_ofRealHom_one {A : Type*} [DecidableEq A] :
    (1 : Matrix A A ℝ).map Complex.ofRealHom = (1 : Matrix A A ℂ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

private lemma matrix_pow_mul_intertwine {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (n : ℕ) : M ^ n * Q = Q * H ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

private lemma matrixWalk_summable {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (t : ℝ) :
    Summable (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
      ((Complex.I * (t : ℂ)) • A.map Complex.ofRealHom) ^ k) := by
  have hsumm_entry (i j : W) : Summable
      (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • A.map Complex.ofRealHom) ^ k) i j) := by
    open scoped Matrix.Norms.Operator in
    have hsummA : Summable
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • A.map Complex.ofRealHom) ^ k) :=
      NormedSpace.expSeries_summable' (𝕂 := ℚ)
        ((Complex.I * (t : ℂ)) • A.map Complex.ofRealHom)
    let evalHom : Matrix W W ℂ →+ ℂ :=
      { toFun := fun B ↦ B i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hbound (B : Matrix W W ℂ) : ‖evalHom B‖ ≤ 1 * ‖B‖ := by
      rw [one_mul]
      change ‖B i j‖ ≤ ‖B‖
      have h1 : ‖B i j‖₊ ≤ ∑ k : W, ‖B i k‖₊ :=
        Finset.single_le_sum (f := fun k : W ↦ ‖B i k‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      have h2 : (∑ k : W, ‖B i k‖₊) ≤
          Finset.sup Finset.univ (fun r : W ↦ ∑ k : W, ‖B r k‖₊) :=
        Finset.le_sup (f := fun r : W ↦ ∑ k : W, ‖B r k‖₊) (Finset.mem_univ i)
      exact NNReal.coe_le_coe.mpr (h1.trans (h2.trans_eq (Matrix.linfty_opNNNorm_def B).symm))
    exact hsummA.map evalHom (AddMonoidHomClass.continuous_of_bound evalHom 1 hbound)
  exact Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_entry i j

private lemma matrix_complex_pow_eq_map' {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (k : ℕ) :
    (A.map Complex.ofRealHom) ^ k = (A ^ k).map Complex.ofRealHom := by
  induction k with
  | zero =>
    ext u v; by_cases h : u = v <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]

/-- If `M Q = Q H`, then `U_M(t) Q = Q U_H(t)` and `U_M(t) (Q v) = Q (U_H(t) v)` for all
`t : ℝ` and `v : K → ℝ`. -/
theorem intertwine_matrixWalk_mul {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (t : ℝ) :
    matrixWalk M t * Q.map Complex.ofRealHom = Q.map Complex.ofRealHom * matrixWalk H t := by
  have hhasM : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k)
      (matrixWalk M t) := by
    rw [matrixWalk_def, NormedSpace.exp_eq_tsum_rat]; exact (matrixWalk_summable M t).hasSum
  have hhasH : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • H.map Complex.ofRealHom) ^ k)
      (matrixWalk H t) := by
    rw [matrixWalk_def, NormedSpace.exp_eq_tsum_rat]; exact (matrixWalk_summable H t).hasSum
  ext i j
  have hL : HasSum
      (fun k : ℕ ↦ ∑ x : U,
        (((k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) i x) *
          ((Q x j : ℝ) : ℂ))
      ((matrixWalk M t * Q.map Complex.ofRealHom) i j) := by
    simpa [Matrix.mul_apply] using hasSum_sum fun x _ ↦
      (Pi.hasSum.mp (Pi.hasSum.mp hhasM i) x).mul_right ((Q x j : ℝ) : ℂ)
  have hR : HasSum
      (fun k : ℕ ↦ ∑ y : K, ((Q i y : ℝ) : ℂ) *
        (((k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • H.map Complex.ofRealHom) ^ k) y j))
      ((Q.map Complex.ofRealHom * matrixWalk H t) i j) := by
    simpa [Matrix.mul_apply] using hasSum_sum fun y _ ↦
      (Pi.hasSum.mp (Pi.hasSum.mp hhasH y) j).mul_left ((Q i y : ℝ) : ℂ)
  have hterm (k : ℕ) :
      (∑ x : U,
        (((k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) i x) *
          ((Q x j : ℝ) : ℂ)) =
      (∑ y : K, ((Q i y : ℝ) : ℂ) *
        (((k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • H.map Complex.ofRealHom) ^ k) y j)) := by
    have hpow := congrArg (fun A : Matrix U K ℝ ↦ (A.map Complex.ofRealHom) i j)
      (matrix_pow_mul_intertwine hMQ k)
    rw [matrix_map_ofRealHom_mul, matrix_map_ofRealHom_mul] at hpow
    have hpow' : (M.map Complex.ofRealHom ^ k * Q.map Complex.ofRealHom) i j =
        (Q.map Complex.ofRealHom * H.map Complex.ofRealHom ^ k) i j := by
      simpa [matrix_complex_pow_eq_map'] using hpow
    let c : ℂ := ((k.factorial : ℚ)⁻¹ : ℂ) * (Complex.I * (t : ℂ)) ^ k
    have hmul := congrArg (c * ·) hpow'
    have hcoe (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl
    simp only [Matrix.mul_apply, Finset.mul_sum] at hmul
    calc ∑ x : U, (((k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) i x) * ((Q x j : ℝ) : ℂ)
        = ∑ x : U, c * ((M.map Complex.ofRealHom ^ k) i x * Q.map Complex.ofRealHom x j) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [c, Matrix.smul_apply, smul_pow, Rat.smul_def, smul_eq_mul,
            Matrix.map_apply, hcoe]
          push_cast
          ring
      _ = ∑ y : K, c * (Q.map Complex.ofRealHom i y * (H.map Complex.ofRealHom ^ k) y j) := hmul
      _ = ∑ y : K, ((Q i y : ℝ) : ℂ) * (((k.factorial : ℚ)⁻¹ •
            ((Complex.I * (t : ℂ)) • H.map Complex.ofRealHom) ^ k) y j) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [c, Matrix.smul_apply, smul_pow, Rat.smul_def, smul_eq_mul,
            Matrix.map_apply, hcoe]
          push_cast
          ring
  simp_rw [hterm] at hL
  exact hL.unique hR

theorem intertwine_matrixWalk_mulVec {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (t : ℝ) (v : K → ℝ) :
    matrixWalk M t *ᵥ (Complex.ofReal ∘ (Q *ᵥ v)) =
      Q.map Complex.ofRealHom *ᵥ (matrixWalk H t *ᵥ (Complex.ofReal ∘ v)) := by
  have hmap : Complex.ofReal ∘ (Q *ᵥ v) = Q.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ v) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hmap, Matrix.mulVec_mulVec, intertwine_matrixWalk_mul hMQ t, ← Matrix.mulVec_mulVec]

omit [DecidableEq U] in
private lemma isRealPureState_mulVec_of_ortho {Q : Matrix U K ℝ} (hQ : Qᵀ * Q = 1) (j : K) :
    IsRealPureState (Q *ᵥ vertexState j) := by
  rw [isRealPureState_def]
  have h1 : (Q *ᵥ vertexState j) ⬝ᵥ (Q *ᵥ vertexState j) =
      vertexState j ⬝ᵥ ((Qᵀ * Q) *ᵥ vertexState j) := by
    calc (Q *ᵥ vertexState j) ⬝ᵥ (Q *ᵥ vertexState j)
        = ((Q *ᵥ vertexState j) ᵥ* Q) ⬝ᵥ vertexState j := Matrix.dotProduct_mulVec _ _ _
      _ = (Qᵀ *ᵥ (Q *ᵥ vertexState j)) ⬝ᵥ vertexState j := by rw [← Matrix.mulVec_transpose]
      _ = vertexState j ⬝ᵥ ((Qᵀ * Q) *ᵥ vertexState j) := by
          rw [dotProduct_comm, Matrix.mulVec_mulVec]
  rw [h1, hQ, Matrix.one_mulVec]
  exact (isRealPureState_def _).mp (isRealPureState_vertexState j)

omit [DecidableEq U] in
private lemma linearIndependent_mulVec_of_ortho {Q : Matrix U K ℝ} (hQ : Qᵀ * Q = 1)
    {a b : K} (hab : a ≠ b) :
    LinearIndependent ℝ ![Q *ᵥ vertexState a, Q *ᵥ vertexState b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : Q *ᵥ (c 0 • vertexState a + c 1 • vertexState b) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simpa [Fin.sum_univ_two] using hc
  have hq : c 0 • vertexState a + c 1 • vertexState b = 0 := by
    have hmul := congrArg (Qᵀ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have ha : c 0 = 0 := by simpa [vertexState_apply, hab] using congrFun hq a
  have hb : c 1 = 0 := by simpa [vertexState_apply, hab.symm] using congrFun hq b
  fin_cases i
  · exact ha
  · exact hb

/-- Fractional revival at time `τ` transfers across `M Q = Q H` with `Qᵀ Q = 1`
(Theorem `\label{6t1}`). -/
theorem intertwine_hasFractionalRevivalAt_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) {a b : K} (τ : ℝ) :
    HasFractionalRevivalAt H (vertexState a) (vertexState b) τ ↔
      HasFractionalRevivalAt M (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) τ := by
  rw [hasFractionalRevivalAt_def, hasFractionalRevivalAt_def]
  have hQ_C : (Qᵀ).map Complex.ofRealHom * Q.map Complex.ofRealHom = 1 := by
    rw [← matrix_map_ofRealHom_mul, hQ, matrix_map_ofRealHom_one]
  have hmap (z : K → ℝ) : Complex.ofReal ∘ (Q *ᵥ z) =
      Q.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ z) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨_, _, hli, hτ, α, β, hβ, hwalk⟩
    have hab : a ≠ b := fun h0 ↦ by
      subst h0
      have hc := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
        simp [Fin.sum_univ_two]) 0
      norm_num at hc
    refine ⟨isRealPureState_mulVec_of_ortho hQ a, isRealPureState_mulVec_of_ortho hQ b,
      linearIndependent_mulVec_of_ortho hQ hab, hτ, α, β, hβ, ?_⟩
    rw [intertwine_matrixWalk_mulVec hMQ τ (vertexState a), hwalk, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hmap, hmap]
  · rintro ⟨_, _, hli, hτ, α, β, hβ, hwalk⟩
    have hab : a ≠ b := fun h0 ↦ by
      subst h0
      have hc := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
        simp [Fin.sum_univ_two]) 0
      norm_num at hc
    have hli_H : LinearIndependent ℝ ![vertexState a, vertexState b] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : c 0 • (Q *ᵥ vertexState a) + c 1 • (Q *ᵥ vertexState b) = 0 := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
        have h0 : c 0 • vertexState a + c 1 • vertexState b = 0 := by
          simpa [Fin.sum_univ_two] using hc
        rw [h0, Matrix.mulVec_zero]
      exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hc') i
    refine ⟨isRealPureState_vertexState a, isRealPureState_vertexState b, hli_H, hτ, α, β, hβ, ?_⟩
    rw [intertwine_matrixWalk_mulVec hMQ τ (vertexState a), hmap, hmap,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add] at hwalk
    have hleft := congrArg ((Qᵀ).map Complex.ofRealHom *ᵥ ·) hwalk
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ_C, Matrix.one_mul,
      Matrix.one_mulVec] at hleft
    exact hleft

theorem intertwine_hasFractionalRevival_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) {a b : K} :
    HasFractionalRevival H (vertexState a) (vertexState b) ↔
      HasFractionalRevival M (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) := by
  simp only [hasFractionalRevival_def, intertwine_hasFractionalRevivalAt_iff hMQ hQ]

theorem intertwine_hasRealPSTAt_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) {a b : K} (τ : ℝ) :
    HasRealPSTAt H (vertexState a) (vertexState b) τ ↔
      HasRealPSTAt M (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) τ := by
  rw [hasRealPSTAt_def, hasRealPSTAt_def]
  have hQ_C : (Qᵀ).map Complex.ofRealHom * Q.map Complex.ofRealHom = 1 := by
    rw [← matrix_map_ofRealHom_mul, hQ, matrix_map_ofRealHom_one]
  have hmap (z : K → ℝ) : Complex.ofReal ∘ (Q *ᵥ z) =
      Q.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ z) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨_, _, hli, hτ, γ, hγ, hwalk⟩
    have hab : a ≠ b := fun h0 ↦ by
      subst h0
      have hc := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
        simp [Fin.sum_univ_two]) 0
      norm_num at hc
    refine ⟨isRealPureState_mulVec_of_ortho hQ a, isRealPureState_mulVec_of_ortho hQ b,
      linearIndependent_mulVec_of_ortho hQ hab, hτ, γ, hγ, ?_⟩
    rw [intertwine_matrixWalk_mulVec hMQ τ (vertexState a), hwalk, Matrix.mulVec_smul, hmap]
  · rintro ⟨_, _, hli, hτ, γ, hγ, hwalk⟩
    have hli_H : LinearIndependent ℝ ![vertexState a, vertexState b] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : c 0 • (Q *ᵥ vertexState a) + c 1 • (Q *ᵥ vertexState b) = 0 := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
        have h0 : c 0 • vertexState a + c 1 • vertexState b = 0 := by
          simpa [Fin.sum_univ_two] using hc
        rw [h0, Matrix.mulVec_zero]
      exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hc') i
    refine ⟨isRealPureState_vertexState a, isRealPureState_vertexState b, hli_H, hτ, γ, hγ, ?_⟩
    rw [intertwine_matrixWalk_mulVec hMQ τ (vertexState a), hmap, ← Matrix.mulVec_smul] at hwalk
    have hleft := congrArg ((Qᵀ).map Complex.ofRealHom *ᵥ ·) hwalk
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ_C, Matrix.one_mul,
      Matrix.one_mulVec] at hleft
    exact hleft

theorem intertwine_hasRealPST_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) {a b : K} :
    HasRealPST H (vertexState a) (vertexState b) ↔
      HasRealPST M (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) := by
  simp only [hasRealPST_def, intertwine_hasRealPSTAt_iff hMQ hQ]

end Intertwiner

/-!
### 2. Block-Matrix Invariant Subspace & Quotient Matrix
(Lemma `\label{6l1}`, Theorem `\label{6t1}`)
-/

section BlockMatrices

/-- A symmetric block-structured real matrix `M` over `k` blocks `B 0, …, B (k - 1)` together with
nonzero block vectors `w j : B j → ℝ` satisfying `M_j w_j = λ_j w_j`, `C_{ij} w_j = α_{ij} w_i`,
and `C_{ij}ᵀ w_i = β_{ij} w_j` for all `i < j` (Lemma `\label{6l1}`). -/
structure BlockSystem (k : ℕ) (B : Fin k → Type*) [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    where
  /-- The full real symmetric block matrix `M`. -/
  M : Matrix (Σ j : Fin k, B j) (Σ j : Fin k, B j) ℝ
  symm : M.IsSymm
  /-- The nonzero block eigenvector `w_j` on block `B j`. -/
  w : ∀ j : Fin k, B j → ℝ
  w_ne : ∀ j : Fin k, w j ≠ 0
  /-- The diagonal block eigenvalue `λ_j` (`M_j w_j = λ_j w_j`). -/
  ev : Fin k → ℝ
  /-- The upper off-diagonal coupling scalar `α_{ij}` (`C_{ij} w_j = α_{ij} w_i`). -/
  α : Fin k → Fin k → ℝ
  /-- The lower off-diagonal coupling scalar `β_{ij}` (`C_{ij}ᵀ w_i = β_{ij} w_j`). -/
  β : Fin k → Fin k → ℝ
  diag_eig : ∀ j : Fin k, (fun x y ↦ M ⟨j, x⟩ ⟨j, y⟩) *ᵥ w j = ev j • w j
  upper_eig : ∀ i j : Fin k, i < j → (fun x y ↦ M ⟨i, x⟩ ⟨j, y⟩) *ᵥ w j = α i j • w i
  lower_eig : ∀ i j : Fin k, i < j → (fun x y ↦ M ⟨i, x⟩ ⟨j, y⟩)ᵀ *ᵥ w i = β i j • w j

/-- Lift `w j : B j → ℝ` to the `j`-th block vector `u_j = [0, …, w_j, …, 0]^T`. -/
def blockLift {k : ℕ} {B : Fin k → Type*} (w : ∀ j : Fin k, B j → ℝ) (j : Fin k) :
    (Σ m : Fin k, B m) → ℝ :=
  fun ⟨m, x⟩ ↦ if h : m = j then w j (h ▸ x) else 0

@[simp, grind =]
theorem blockLift_apply_same {k : ℕ} {B : Fin k → Type*} (w : ∀ j : Fin k, B j → ℝ)
    (j : Fin k) (x : B j) : blockLift w j ⟨j, x⟩ = w j x := by
  simp [blockLift]

@[simp, grind =]
theorem blockLift_apply_ne {k : ℕ} {B : Fin k → Type*} (w : ∀ j : Fin k, B j → ℝ)
    {j m : Fin k} (hm : m ≠ j) (x : B m) : blockLift w j ⟨m, x⟩ = 0 := by
  simp [blockLift, hm]

/-- Matrix `𝒬 = [u_1 u_2 … u_k]` with columns `blockLift w j`. -/
def blockLiftMatrix {k : ℕ} {B : Fin k → Type*} (w : ∀ j : Fin k, B j → ℝ) :
    Matrix (Σ m : Fin k, B m) (Fin k) ℝ :=
  fun p j ↦ blockLift w j p

/-- Quotient matrix `H = (h_{ij})` from Lemma `\label{6l1}`(2). -/
def blockQuotient {k : ℕ} (ev : Fin k → ℝ) (α β : Fin k → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j ↦ if i < j then α i j else if i = j then ev j else β j i

theorem blockLiftMatrix_mulVec_vertexState {k : ℕ} {B : Fin k → Type*}
    (w : ∀ j : Fin k, B j → ℝ) (a : Fin k) :
    blockLiftMatrix w *ᵥ vertexState a = blockLift w a := by
  ext p
  simp [Matrix.mulVec, dotProduct, blockLiftMatrix, vertexState_apply]

section BlockSystemProps

variable {k : ℕ} {B : Fin k → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]

/-- **Lemma `\label{6l1}` (block action & quotient intertwining)**:
`M *ᵥ u_j = ∑ i, h_{ij} • u_i`, `span {u_1, …, u_k}` is `M`-invariant, and `M 𝒬 = 𝒬 H`. -/
theorem BlockSystem.mulVec_blockLift (S : BlockSystem k B) (j : Fin k) :
    S.M *ᵥ blockLift S.w j =
      ∑ i : Fin k, blockQuotient S.ev S.α S.β i j • blockLift S.w i := by
  ext ⟨i, x⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  have hleft : (∑ m : Fin k, ∑ y : B m, S.M ⟨i, x⟩ ⟨m, y⟩ * blockLift S.w j ⟨m, y⟩) =
      ∑ y : B j, S.M ⟨i, x⟩ ⟨j, y⟩ * S.w j y := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [blockLift_apply_same]
    · intro m _ hm; exact Finset.sum_eq_zero fun y _ ↦ by rw [blockLift_apply_ne _ hm, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ j) hc
  have hright : (∑ m : Fin k, blockQuotient S.ev S.α S.β m j * blockLift S.w m ⟨i, x⟩) =
      blockQuotient S.ev S.α S.β i j * S.w i x := by
    rw [Finset.sum_eq_single i]
    · rw [blockLift_apply_same]
    · intro m _ hm; rw [blockLift_apply_ne _ hm.symm, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ i) hc
  rw [hleft, hright]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hmul := congrFun (S.upper_eig i j hij) x
    simpa [blockQuotient, hij, Matrix.mulVec, dotProduct] using hmul
  · have hmul := congrFun (S.diag_eig i) x
    simpa [blockQuotient, Matrix.mulVec, dotProduct] using hmul
  · have hmul := congrFun (S.lower_eig j i hij) x
    have hnot : ¬ (i < j) := not_lt_of_gt hij
    have hne : i ≠ j := ne_of_gt hij
    have hsymm : ∀ y : B j, S.M ⟨j, y⟩ ⟨i, x⟩ = S.M ⟨i, x⟩ ⟨j, y⟩ := fun y ↦
      congrFun (congrFun S.symm.eq ⟨i, x⟩) ⟨j, y⟩
    have hmul' : (∑ y : B j, S.M ⟨i, x⟩ ⟨j, y⟩ * S.w j y) = S.β j i * S.w i x := by
      calc (∑ y : B j, S.M ⟨i, x⟩ ⟨j, y⟩ * S.w j y)
          = (∑ y : B j, S.M ⟨j, y⟩ ⟨i, x⟩ * S.w j y) :=
            Finset.sum_congr rfl fun y _ ↦ by rw [hsymm y]
        _ = ((fun x y ↦ S.M ⟨j, x⟩ ⟨i, y⟩)ᵀ *ᵥ S.w j) x := by
            simp [Matrix.mulVec, dotProduct, Matrix.transpose]
        _ = (S.β j i • S.w i) x := hmul
        _ = S.β j i * S.w i x := rfl
    simpa [blockQuotient, hnot, hne] using hmul'

theorem BlockSystem.invariant_span (S : BlockSystem k B) (j : Fin k) :
    S.M *ᵥ blockLift S.w j ∈ Submodule.span ℝ (Set.range (blockLift S.w)) := by
  rw [S.mulVec_blockLift]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem BlockSystem.mul_blockLiftMatrix (S : BlockSystem k B) :
    S.M * blockLiftMatrix S.w = blockLiftMatrix S.w * blockQuotient S.ev S.α S.β := by
  ext ⟨i, x⟩ j
  have hcol := congrFun (S.mulVec_blockLift j) ⟨i, x⟩
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, blockLiftMatrix, Fintype.sum_sigma,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcol ⊢
  simpa only [mul_comm (blockQuotient S.ev S.α S.β _ j) (blockLift S.w _ ⟨i, x⟩)] using hcol

/-- When all block vectors `w_j` are unit vectors, `α_{ij} = β_{ij}` and `H` is symmetric. -/
theorem BlockSystem.alpha_eq_beta_of_pure (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) {i j : Fin k} (hij : i < j) :
    S.α i j = S.β i j := by
  have hi : S.w i ⬝ᵥ S.w i = 1 := (isRealPureState_def _).mp (hpure i)
  have hj : S.w j ⬝ᵥ S.w j = 1 := (isRealPureState_def _).mp (hpure j)
  have h1 : S.w i ⬝ᵥ ((fun x y ↦ S.M ⟨i, x⟩ ⟨j, y⟩) *ᵥ S.w j) = S.α i j := by
    rw [S.upper_eig i j hij, dotProduct_smul, smul_eq_mul, hi, mul_one]
  have h2 : S.w i ⬝ᵥ ((fun x y ↦ S.M ⟨i, x⟩ ⟨j, y⟩) *ᵥ S.w j) = S.β i j := by
    let C : Matrix (B i) (B j) ℝ := fun x y ↦ S.M ⟨i, x⟩ ⟨j, y⟩
    change S.w i ⬝ᵥ (C *ᵥ S.w j) = S.β i j
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, S.lower_eig i j hij,
      smul_dotProduct, smul_eq_mul, hj, mul_one]
  exact h1.symm.trans h2

theorem BlockSystem.blockQuotient_isSymm (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) :
    (blockQuotient S.ev S.α S.β).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, blockQuotient]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hnot : ¬ j < i := not_lt_of_gt hij
    have hne : j ≠ i := ne_of_gt hij
    simp only [hij, ↓reduceIte, hnot, hne]
    exact (S.alpha_eq_beta_of_pure hpure hij).symm
  · simp
  · have hnot : ¬ i < j := not_lt_of_gt hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [hnot, ↓reduceIte, hne, hij]
    exact S.alpha_eq_beta_of_pure hpure hij

theorem BlockSystem.blockLiftMatrix_transpose_mul (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) :
    (blockLiftMatrix S.w)ᵀ * blockLiftMatrix S.w = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockLiftMatrix, Fintype.sum_sigma]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · simp only [blockLift_apply_same]
      exact (isRealPureState_def _).mp (hpure i)
    · intro m _ hm
      exact Finset.sum_eq_zero fun x _ ↦ by rw [blockLift_apply_ne _ hm, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ i) hc
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hm : m = i
    · subst hm; rw [blockLift_apply_ne _ hij, mul_zero]
    · rw [blockLift_apply_ne _ hm, zero_mul]

/-- **Theorem `\label{6t1}` (Fractional revival equivalence on block systems)**:
when each `w_j` is a unit vector, `H` exhibits fractional revival from `a` to `b` iff `M` exhibits
fractional revival from `u_a` to `u_b`. -/
theorem BlockSystem.hasFractionalRevivalAt_iff (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) {a b : Fin k} (τ : ℝ) :
    HasFractionalRevivalAt (blockQuotient S.ev S.α S.β) (vertexState a) (vertexState b) τ ↔
      HasFractionalRevivalAt S.M (blockLift S.w a) (blockLift S.w b) τ := by
  rw [← blockLiftMatrix_mulVec_vertexState S.w a, ← blockLiftMatrix_mulVec_vertexState S.w b]
  exact intertwine_hasFractionalRevivalAt_iff S.mul_blockLiftMatrix
    (S.blockLiftMatrix_transpose_mul hpure) τ

theorem BlockSystem.hasFractionalRevival_iff (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) {a b : Fin k} :
    HasFractionalRevival (blockQuotient S.ev S.α S.β) (vertexState a) (vertexState b) ↔
      HasFractionalRevival S.M (blockLift S.w a) (blockLift S.w b) := by
  simp only [hasFractionalRevival_def, S.hasFractionalRevivalAt_iff hpure]

theorem BlockSystem.hasRealPSTAt_iff (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) {a b : Fin k} (τ : ℝ) :
    HasRealPSTAt (blockQuotient S.ev S.α S.β) (vertexState a) (vertexState b) τ ↔
      HasRealPSTAt S.M (blockLift S.w a) (blockLift S.w b) τ := by
  rw [← blockLiftMatrix_mulVec_vertexState S.w a, ← blockLiftMatrix_mulVec_vertexState S.w b]
  exact intertwine_hasRealPSTAt_iff S.mul_blockLiftMatrix (S.blockLiftMatrix_transpose_mul hpure) τ

theorem BlockSystem.hasRealPST_iff (S : BlockSystem k B)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j)) {a b : Fin k} :
    HasRealPST (blockQuotient S.ev S.α S.β) (vertexState a) (vertexState b) ↔
      HasRealPST S.M (blockLift S.w a) (blockLift S.w b) := by
  simp only [hasRealPST_def, S.hasRealPSTAt_iff hpure]

end BlockSystemProps

end BlockMatrices

/-!
### 3. Block-Matrix Extension (Theorem `\label{6t4}`) and Induced Subgraphs
(Corollary `\label{6c2}`)
-/

section ExtensionsAndSubgraphs

/-- Zero-extended matrix `Q' = [Q; 0]` on `(U ⊕ E) × K`. -/
def extBlockLiftMatrix {U K E : Type*} (Q : Matrix U K ℝ) : Matrix (U ⊕ E) K ℝ :=
  fun p j ↦ Sum.elim (fun u ↦ Q u j) (fun _ ↦ 0) p

theorem extBlockLiftMatrix_mulVec {U K E : Type*} [Fintype K] (Q : Matrix U K ℝ) (v : K → ℝ) :
    extBlockLiftMatrix (E := E) Q *ᵥ v = Sum.elim (Q *ᵥ v) (0 : E → ℝ) := by
  ext (u | e) <;> simp [extBlockLiftMatrix, Matrix.mulVec, dotProduct]

theorem extBlockLiftMatrix_transpose_mul {U K E : Type*} [Fintype U] [Fintype E] [DecidableEq K]
    (Q : Matrix U K ℝ) (hQ : Qᵀ * Q = 1) :
    (extBlockLiftMatrix (E := E) Q)ᵀ * extBlockLiftMatrix (E := E) Q = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extBlockLiftMatrix, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  exact congrFun (congrFun hQ i) j

theorem fromBlocks_ext_mul {U K E : Type*} [Fintype U] [Fintype K] [Fintype E]
    {M : Matrix U U ℝ} {H : Matrix K K ℝ} {Q : Matrix U K ℝ}
    (B : Matrix U E ℝ) (F : Matrix E E ℝ) (hMQ : M * Q = Q * H) (hBQ : Bᵀ * Q = 0) :
    Matrix.fromBlocks M B Bᵀ F * extBlockLiftMatrix (E := E) Q =
      extBlockLiftMatrix (E := E) Q * H := by
  ext (u | e) j
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, extBlockLiftMatrix, Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact congrFun (congrFun hMQ u) j
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, extBlockLiftMatrix, Sum.elim_inr, Sum.elim_inl, mul_zero,
      Finset.sum_const_zero, add_zero, zero_mul]
    exact congrFun (congrFun hBQ e) j

section ExtAndInducedTheorems

variable {U K E : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
  [Fintype E] [DecidableEq E]

/-- **Theorem `\label{6t4}` (General isometric block-extension version)**:
if `M Q = Q H`, `Qᵀ Q = 1`, and `Bᵀ (Q e_j) = 0` for all `j`, then `H` admits fractional revival
from `a` to `b` iff `M' = [M, B; Bᵀ, F]` admits fractional revival from `[Q e_a, 0]^T` to
`[Q e_b, 0]^T`. -/
theorem fromBlocks_hasFractionalRevivalAt_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (B : Matrix U E ℝ) (F : Matrix E E ℝ)
    (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) (hBQ : ∀ j : K, Bᵀ *ᵥ (Q *ᵥ vertexState j) = 0)
    {a b : K} (τ : ℝ) :
    HasFractionalRevivalAt H (vertexState a) (vertexState b) τ ↔
      HasFractionalRevivalAt (Matrix.fromBlocks M B Bᵀ F)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) τ := by
  have hBQ_mat : Bᵀ * Q = 0 := by
    ext e j
    have h0 := congrFun (hBQ j) e
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vertexState_apply] using h0
  rw [← extBlockLiftMatrix_mulVec (E := E) Q (vertexState a),
    ← extBlockLiftMatrix_mulVec (E := E) Q (vertexState b)]
  exact intertwine_hasFractionalRevivalAt_iff (fromBlocks_ext_mul B F hMQ hBQ_mat)
    (extBlockLiftMatrix_transpose_mul (E := E) Q hQ) τ

theorem fromBlocks_hasFractionalRevival_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (B : Matrix U E ℝ) (F : Matrix E E ℝ)
    (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) (hBQ : ∀ j : K, Bᵀ *ᵥ (Q *ᵥ vertexState j) = 0)
    {a b : K} :
    HasFractionalRevival H (vertexState a) (vertexState b) ↔
      HasFractionalRevival (Matrix.fromBlocks M B Bᵀ F)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) := by
  simp only [hasFractionalRevival_def, fromBlocks_hasFractionalRevivalAt_iff B F hMQ hQ hBQ]

theorem fromBlocks_hasRealPSTAt_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (B : Matrix U E ℝ) (F : Matrix E E ℝ)
    (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) (hBQ : ∀ j : K, Bᵀ *ᵥ (Q *ᵥ vertexState j) = 0)
    {a b : K} (τ : ℝ) :
    HasRealPSTAt H (vertexState a) (vertexState b) τ ↔
      HasRealPSTAt (Matrix.fromBlocks M B Bᵀ F)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) τ := by
  have hBQ_mat : Bᵀ * Q = 0 := by
    ext e j
    have h0 := congrFun (hBQ j) e
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vertexState_apply] using h0
  rw [← extBlockLiftMatrix_mulVec (E := E) Q (vertexState a),
    ← extBlockLiftMatrix_mulVec (E := E) Q (vertexState b)]
  exact intertwine_hasRealPSTAt_iff (fromBlocks_ext_mul B F hMQ hBQ_mat)
    (extBlockLiftMatrix_transpose_mul (E := E) Q hQ) τ

theorem fromBlocks_hasRealPST_iff {M : Matrix U U ℝ} {H : Matrix K K ℝ}
    {Q : Matrix U K ℝ} (B : Matrix U E ℝ) (F : Matrix E E ℝ)
    (hMQ : M * Q = Q * H) (hQ : Qᵀ * Q = 1) (hBQ : ∀ j : K, Bᵀ *ᵥ (Q *ᵥ vertexState j) = 0)
    {a b : K} :
    HasRealPST H (vertexState a) (vertexState b) ↔
      HasRealPST (Matrix.fromBlocks M B Bᵀ F)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) := by
  simp only [hasRealPST_def, fromBlocks_hasRealPSTAt_iff B F hMQ hQ hBQ]

/-- **Theorem `\label{6t4}` (BlockSystem statement)**:
fractional revival on `H` equals fractional revival on `M' = [M, B; Bᵀ, F]` between
`[u_a, 0]^T` and `[u_b, 0]^T` when `Bᵀ u_j = 0` for all `j`. -/
theorem BlockSystem.fromBlocks_hasFractionalRevival_iff {k : ℕ} {B_blk : Fin k → Type*}
    [∀ j, Fintype (B_blk j)] [∀ j, DecidableEq (B_blk j)] (S : BlockSystem k B_blk)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j))
    (B : Matrix (Σ j : Fin k, B_blk j) E ℝ) (F : Matrix E E ℝ)
    (hB : ∀ j : Fin k, Bᵀ *ᵥ blockLift S.w j = 0) {a b : Fin k} :
    HasFractionalRevival (blockQuotient S.ev S.α S.β) (vertexState a) (vertexState b) ↔
      HasFractionalRevival (Matrix.fromBlocks S.M B Bᵀ F)
        (Sum.elim (blockLift S.w a) 0) (Sum.elim (blockLift S.w b) 0) := by
  have hQ := S.blockLiftMatrix_transpose_mul hpure
  have hB' : ∀ j : Fin k, Bᵀ *ᵥ (blockLiftMatrix S.w *ᵥ vertexState j) = 0 := fun j ↦ by
    rw [blockLiftMatrix_mulVec_vertexState]; exact hB j
  simpa [blockLiftMatrix_mulVec_vertexState] using
    Papers.arxiv_2609_12725.fromBlocks_hasFractionalRevival_iff
      B F S.mul_blockLiftMatrix hQ hB' (a := a) (b := b)

omit [Fintype K] [DecidableEq K] in
private lemma graphMatrix_fromBlocks_induced {G : SimpleGraph U} {X : SimpleGraph (U ⊕ E)}
    [DecidableRel G.Adj] [DecidableRel X.Adj]
    (hinduced : ∀ u v : U, X.Adj (.inl u) (.inl v) ↔ G.Adj u v) (kind : GraphMatrixKind) :
    ∃ (D' : Matrix U U ℝ) (B : Matrix U E ℝ) (F : Matrix E E ℝ),
      graphMatrix X kind = Matrix.fromBlocks (graphMatrix G kind + D') B Bᵀ F ∧
      (∀ u : U, (Q_u : U → ℝ) → ((∃ e : E, X.Adj (.inl u) (.inr e)) → Q_u u = 0) →
        D' u u * Q_u u = 0) ∧
      (∀ (u v : U), u ≠ v → D' u v = 0) ∧
      (∀ (u : U) (e : E), X.Adj (.inl u) (.inr e) ↔ B u e ≠ 0) ∧
      (∀ (u : U) (e : E), ¬ X.Adj (.inl u) (.inr e) → B u e = 0) := by
  let degDiff : U → ℝ := fun u ↦ ((X.degree (.inl u) : ℝ) - (G.degree u : ℝ))
  have hdeg_eq_if_no_nbr (u : U) (hno : ¬ ∃ e : E, X.Adj (.inl u) (.inr e)) :
      X.degree (.inl u) = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx ↦ match x with
      | .inl v => v
      | .inr e => False.elim (hno ⟨e, by simpa using hx⟩)) ?_ ?_ ?_
    · rintro (v | e) hv
      · simp only [SimpleGraph.mem_neighborFinset, hinduced] at hv ⊢; exact hv
      · exfalso; apply hno; refine ⟨e, ?_⟩; simpa using hv
    · rintro (v₁ | e₁) h1 (v₂ | e₂) h2 h
      · exact congrArg Sum.inl h
      · exfalso; apply hno; refine ⟨e₂, ?_⟩; simpa using h2
      · exfalso; apply hno; refine ⟨e₁, ?_⟩; simpa using h1
      · exfalso; apply hno; refine ⟨e₁, ?_⟩; simpa using h1
    · intro v hv
      refine ⟨.inl v, ?_, rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, hinduced] at hv ⊢; exact hv
  cases kind
  · refine ⟨0, fun u e ↦ if X.Adj (.inl u) (.inr e) then 1 else 0,
      fun e₁ e₂ ↦ if X.Adj (.inr e₁) (.inr e₂) then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [graphMatrix_adj, graphMatrix_adj, add_zero]
      ext p q
      rcases p with u | e <;> rcases q with v | f
      · simp [Matrix.fromBlocks, SimpleGraph.adjMatrix_apply, hinduced]
      · simp [Matrix.fromBlocks, SimpleGraph.adjMatrix_apply]
      · simp [Matrix.fromBlocks, Matrix.transpose, SimpleGraph.adjMatrix_apply, X.adj_comm]
      · simp [Matrix.fromBlocks, SimpleGraph.adjMatrix_apply]
    · intro u Q_u _; simp
    · intro u v _; simp
    · intro u e; by_cases h : X.Adj (.inl u) (.inr e) <;> simp [h]
    · intro u e h; simp [h]
  · refine ⟨Matrix.diagonal degDiff, fun u e ↦ if X.Adj (.inl u) (.inr e) then -1 else 0,
      fun e₁ e₂ ↦ (if e₁ = e₂ then (X.degree (.inr e₁) : ℝ) else 0) -
        (if X.Adj (.inr e₁) (.inr e₂) then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
    · rw [graphMatrix_lap, graphMatrix_lap]
      ext p q
      rcases p with u | e <;> rcases q with v | f
      · by_cases huv : u = v
        · subst huv
          simp [Matrix.fromBlocks, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, degDiff]
        · simp [Matrix.fromBlocks, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, huv, hinduced]
      · by_cases h : X.Adj (.inl u) (.inr f) <;>
          simp [Matrix.fromBlocks, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, h]
      · by_cases h : X.Adj (.inl v) (.inr e) <;>
          simp [Matrix.fromBlocks, Matrix.transpose, SimpleGraph.lapMatrix,
            SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, X.adj_comm, h]
      · by_cases hef : e = f
        · subst hef
          simp [Matrix.fromBlocks, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply]
        · simp [Matrix.fromBlocks, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, hef]
    · intro u Q_u hzero
      by_cases hnbr : ∃ e : E, X.Adj (.inl u) (.inr e)
      · rw [hzero hnbr, mul_zero]
      · simp [degDiff, hdeg_eq_if_no_nbr u hnbr]
    · intro u v huv; simp [Matrix.diagonal_apply_ne _ huv]
    · intro u e; by_cases h : X.Adj (.inl u) (.inr e) <;> simp [h]
    · intro u e h; simp [h]
  · refine ⟨Matrix.diagonal degDiff, fun u e ↦ if X.Adj (.inl u) (.inr e) then 1 else 0,
      fun e₁ e₂ ↦ (if e₁ = e₂ then (X.degree (.inr e₁) : ℝ) else 0) +
        (if X.Adj (.inr e₁) (.inr e₂) then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
    · rw [graphMatrix_signless, graphMatrix_signless]
      ext p q
      rcases p with u | e <;> rcases q with v | f
      · by_cases huv : u = v
        · subst huv
          simp [Matrix.fromBlocks, SimpleGraph.signlessLapMatrix_def,
            SimpleGraph.degMatrix, degDiff]
        · simp [Matrix.fromBlocks, SimpleGraph.signlessLapMatrix_def,
            SimpleGraph.degMatrix, huv, hinduced]
      · simp [Matrix.fromBlocks, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix]
      · simp [Matrix.fromBlocks, Matrix.transpose, SimpleGraph.signlessLapMatrix_def,
          SimpleGraph.degMatrix, X.adj_comm]
      · by_cases hef : e = f
        · subst hef
          simp [Matrix.fromBlocks, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix]
        · simp [Matrix.fromBlocks, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix, hef]
    · intro u Q_u hzero
      by_cases hnbr : ∃ e : E, X.Adj (.inl u) (.inr e)
      · rw [hzero hnbr, mul_zero]
      · simp [degDiff, hdeg_eq_if_no_nbr u hnbr]
    · intro u v huv; simp [Matrix.diagonal_apply_ne _ huv]
    · intro u e; by_cases h : X.Adj (.inl u) (.inr e) <;> simp [h]
    · intro u e h; simp [h]

/-- **Corollary `\label{6c2}` (General graph attachment invariance)**:
if `G` is an induced subgraph of `X` on `U ⊕ E`, `M(G) Q = Q H`, `Qᵀ Q = 1`, and every
vertex `u ∈ U` having a neighbor in `E` vanishes in all states `u_j = Q e_j`, then `G` admits
fractional revival from `u_a` to `u_b` iff `X` exhibits fractional revival from `[u_a, 0]^T` to
`[u_b, 0]^T` (for `M ∈ {A, L, Q}`). -/
theorem induced_ext_hasFractionalRevivalAt_iff {G : SimpleGraph U} {X : SimpleGraph (U ⊕ E)}
    [DecidableRel G.Adj] [DecidableRel X.Adj]
    (hinduced : ∀ u v : U, X.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (kind : GraphMatrixKind) {H : Matrix K K ℝ} {Q : Matrix U K ℝ}
    (hMQ : graphMatrix G kind * Q = Q * H) (hQ : Qᵀ * Q = 1)
    (hS : ∀ u : U, (∃ e : E, X.Adj (.inl u) (.inr e)) → ∀ j : K, (Q *ᵥ vertexState j) u = 0)
    {a b : K} (τ : ℝ) :
    HasFractionalRevivalAt (graphMatrix G kind) (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) τ ↔
      HasFractionalRevivalAt (graphMatrix X kind)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) τ := by
  obtain ⟨D', B, F, hX, hD_diag, hD_off, _, hB_zero⟩ :=
    graphMatrix_fromBlocks_induced (E := E) hinduced kind
  have hDQ : D' * Q = 0 := by
    ext u j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single u]
    · have hQu : Q u j = (Q *ᵥ vertexState j) u := by
        simp [Matrix.mulVec, dotProduct, vertexState_apply]
      rw [hQu]
      exact hD_diag u _ (fun hnbr ↦ hS u hnbr j)
    · intro v _ hv; rw [hD_off u v hv.symm, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ u) hc
  have hBQ : ∀ j : K, Bᵀ *ᵥ (Q *ᵥ vertexState j) = 0 := by
    intro j; ext e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases h : X.Adj (.inl u) (.inr e)
    · rw [show (∑ x, Q u x * vertexState j x) = (Q *ᵥ vertexState j) u from rfl,
        hS u ⟨e, h⟩ j, mul_zero]
    · rw [hB_zero u e h, zero_mul]
  have hM'_eq : (graphMatrix G kind + D') * Q = Q * H := by
    rw [Matrix.add_mul, hDQ, add_zero, hMQ]
  rw [← intertwine_hasFractionalRevivalAt_iff hMQ hQ τ, hX,
    fromBlocks_hasFractionalRevivalAt_iff B F hM'_eq hQ hBQ τ]

theorem induced_ext_hasFractionalRevival_iff {G : SimpleGraph U} {X : SimpleGraph (U ⊕ E)}
    [DecidableRel G.Adj] [DecidableRel X.Adj]
    (hinduced : ∀ u v : U, X.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (kind : GraphMatrixKind) {H : Matrix K K ℝ} {Q : Matrix U K ℝ}
    (hMQ : graphMatrix G kind * Q = Q * H) (hQ : Qᵀ * Q = 1)
    (hS : ∀ u : U, (∃ e : E, X.Adj (.inl u) (.inr e)) → ∀ j : K, (Q *ᵥ vertexState j) u = 0)
    {a b : K} :
    HasFractionalRevival (graphMatrix G kind) (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) ↔
      HasFractionalRevival (graphMatrix X kind)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) := by
  simp only [hasFractionalRevival_def,
    induced_ext_hasFractionalRevivalAt_iff hinduced kind hMQ hQ hS]

theorem induced_ext_hasRealPSTAt_iff {G : SimpleGraph U} {X : SimpleGraph (U ⊕ E)}
    [DecidableRel G.Adj] [DecidableRel X.Adj]
    (hinduced : ∀ u v : U, X.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (kind : GraphMatrixKind) {H : Matrix K K ℝ} {Q : Matrix U K ℝ}
    (hMQ : graphMatrix G kind * Q = Q * H) (hQ : Qᵀ * Q = 1)
    (hS : ∀ u : U, (∃ e : E, X.Adj (.inl u) (.inr e)) → ∀ j : K, (Q *ᵥ vertexState j) u = 0)
    {a b : K} (τ : ℝ) :
    HasRealPSTAt (graphMatrix G kind) (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) τ ↔
      HasRealPSTAt (graphMatrix X kind)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) τ := by
  obtain ⟨D', B, F, hX, hD_diag, hD_off, _, hB_zero⟩ :=
    graphMatrix_fromBlocks_induced (E := E) hinduced kind
  have hDQ : D' * Q = 0 := by
    ext u j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single u]
    · have hQu : Q u j = (Q *ᵥ vertexState j) u := by
        simp [Matrix.mulVec, dotProduct, vertexState_apply]
      rw [hQu]
      exact hD_diag u _ (fun hnbr ↦ hS u hnbr j)
    · intro v _ hv; rw [hD_off u v hv.symm, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ u) hc
  have hBQ : ∀ j : K, Bᵀ *ᵥ (Q *ᵥ vertexState j) = 0 := by
    intro j; ext e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases h : X.Adj (.inl u) (.inr e)
    · rw [show (∑ x, Q u x * vertexState j x) = (Q *ᵥ vertexState j) u from rfl,
        hS u ⟨e, h⟩ j, mul_zero]
    · rw [hB_zero u e h, zero_mul]
  have hM'_eq : (graphMatrix G kind + D') * Q = Q * H := by
    rw [Matrix.add_mul, hDQ, add_zero, hMQ]
  rw [← intertwine_hasRealPSTAt_iff hMQ hQ τ, hX,
    fromBlocks_hasRealPSTAt_iff B F hM'_eq hQ hBQ τ]

theorem induced_ext_hasRealPST_iff {G : SimpleGraph U} {X : SimpleGraph (U ⊕ E)}
    [DecidableRel G.Adj] [DecidableRel X.Adj]
    (hinduced : ∀ u v : U, X.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (kind : GraphMatrixKind) {H : Matrix K K ℝ} {Q : Matrix U K ℝ}
    (hMQ : graphMatrix G kind * Q = Q * H) (hQ : Qᵀ * Q = 1)
    (hS : ∀ u : U, (∃ e : E, X.Adj (.inl u) (.inr e)) → ∀ j : K, (Q *ᵥ vertexState j) u = 0)
    {a b : K} :
    HasRealPST (graphMatrix G kind) (Q *ᵥ vertexState a) (Q *ᵥ vertexState b) ↔
      HasRealPST (graphMatrix X kind)
        (Sum.elim (Q *ᵥ vertexState a) 0) (Sum.elim (Q *ᵥ vertexState b) 0) := by
  simp only [hasRealPST_def, induced_ext_hasRealPSTAt_iff hinduced kind hMQ hQ hS]

/-- **Corollary `\label{6c2}` (BlockSystem statement)**. -/
theorem BlockSystem.induced_ext_hasFractionalRevival_iff {k : ℕ} {B_blk : Fin k → Type*}
    [∀ j, Fintype (B_blk j)] [∀ j, DecidableEq (B_blk j)] (S : BlockSystem k B_blk)
    (hpure : ∀ j : Fin k, IsRealPureState (S.w j))
    {G : SimpleGraph (Σ j : Fin k, B_blk j)} {X : SimpleGraph ((Σ j : Fin k, B_blk j) ⊕ E)}
    [DecidableRel G.Adj] [DecidableRel X.Adj]
    (kind : GraphMatrixKind) (hM : S.M = graphMatrix G kind)
    (hinduced : ∀ u v : Σ j : Fin k, B_blk j, X.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (hS : ∀ u : Σ j : Fin k, B_blk j, (∃ e : E, X.Adj (.inl u) (.inr e)) →
      ∀ j : Fin k, blockLift S.w j u = 0)
    {a b : Fin k} :
    HasFractionalRevival (graphMatrix G kind) (blockLift S.w a) (blockLift S.w b) ↔
      HasFractionalRevival (graphMatrix X kind)
        (Sum.elim (blockLift S.w a) 0) (Sum.elim (blockLift S.w b) 0) := by
  have hQ := S.blockLiftMatrix_transpose_mul hpure
  have hMQ : graphMatrix G kind * blockLiftMatrix S.w =
      blockLiftMatrix S.w * blockQuotient S.ev S.α S.β := by
    rw [← hM]; exact S.mul_blockLiftMatrix
  have hS' : ∀ u, (∃ e : E, X.Adj (.inl u) (.inr e)) →
      ∀ j : Fin k, (blockLiftMatrix S.w *ᵥ vertexState j) u = 0 := fun u hu j ↦ by
    rw [blockLiftMatrix_mulVec_vertexState]; exact hS u hu j
  simpa [blockLiftMatrix_mulVec_vertexState] using
    Papers.arxiv_2609_12725.induced_ext_hasFractionalRevival_iff
      hinduced kind hMQ hQ hS' (a := a) (b := b)

end ExtAndInducedTheorems

end ExtensionsAndSubgraphs

end Papers.arxiv_2609_12725
