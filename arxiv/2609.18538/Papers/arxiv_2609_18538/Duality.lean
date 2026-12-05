module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18538.Preliminaries

/-!
# Projected Hessian Quantification Theorem, Three Proofs, and Extensions

Formalization of Sections 2.2--2.5 of Meiling Wang and Yong Xia's *The Projected Hessian
Quantification Theorem: An Exact Duality for Constrained Eigenvalues* (`arXiv:2609.18538`).

## Main declarations

- **Orthogonal-decomposition proof (`thm:main_duality`)**:
  `Papers.arxiv_2609_18538.thm_main_duality_via_orthogonal`.
- **Schur-complement proof (`thm:main_duality`, `cor:schur_representation`)**:
  `Papers.arxiv_2609_18538.thm_main_duality_via_schur`,
  `Papers.arxiv_2609_18538.schurAugPlus_complement`,
  `Papers.arxiv_2609_18538.schurAugMinus_complement`,
  `Papers.arxiv_2609_18538.cor_schur_representation`.
- **Semidefinite-programming duality proof (`thm:main_duality`)**:
  `Papers.arxiv_2609_18538.primalSDP_isSymm`, `Papers.arxiv_2609_18538.primalSDP_dualSlack`,
  `Papers.arxiv_2609_18538.primalSDP_dualObjective`,
  `Papers.arxiv_2609_18538.primalSDP_exact_value`,
  `Papers.arxiv_2609_18538.primalSDP_dualValue_eq`,
  `Papers.arxiv_2609_18538.thm_main_duality_via_sdp`,
  `Papers.arxiv_2609_18538.thm_main_duality`.
- **Monotonicity consequences (`rem:monotonicity_consequences`)**:
  `Papers.arxiv_2609_18538.rem_monotonicity_consequences`.
- **Maximum-eigenvalue and stacked-constraint extensions (`cor:max_dual`,
  `cor:stacked_constraints`)**:
  `Papers.arxiv_2609_18538.cor_max_dual`, `Papers.arxiv_2609_18538.stackedMatrix`,
  `Papers.arxiv_2609_18538.stackedMatrix_def`,
  `Papers.arxiv_2609_18538.ker_stackedMatrix_eq_iInf`,
  `Papers.arxiv_2609_18538.cor_stacked_constraints`,
  `Papers.arxiv_2609_18538.reduced_rank_replacement_of_hasRedundantRows`,
  `Papers.arxiv_2609_18538.minEigenvalue_eq_of_isOrthoBasis_eq`.

## Source correspondence

- `main5.tex`:
  - `thm:main_duality` (Sections 2, 2.2, 2.3, 2.4)
  - `cor:schur_representation` (Section 2.3)
  - `rem:monotonicity_consequences` (Section 2.4)
  - `cor:max_dual` (Section 2.5)
  - `cor:stacked_constraints` and the redundant-row remark (Section 2.5)

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Optimization Topology
open scoped Matrix

namespace Papers.arxiv_2609_18538

/-! ### Helper Algebra and Zero-Row Case -/

section Helpers

variable {m n : ℕ}

private lemma mulVec_dotProduct_mulVec' {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin r) ℝ)
    (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by
  calc
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z))
        = (M *ᵥ (C *ᵥ z)) ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ _
    _ = ((M *ᵥ (C *ᵥ z)) ᵥ* B) ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = y ⬝ᵥ (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]

private lemma mulVec_dotProduct_mulVec_one' {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ) (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (C *ᵥ z) = y ⬝ᵥ ((Bᵀ * C) *ᵥ z) := by
  simpa only [Matrix.mul_one, one_mulVec] using mulVec_dotProduct_mulVec' B 1 C y z

private lemma isSymm_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (c : ℝ) :
    (c • M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]

private lemma posSemidef_transpose_mul_self_real {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma minEigenvalue_eq_minEigenvalue_of_m_zero {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin 0) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - 0)) ℝ}
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Matrix.minEigenvalue (Zᵀ * H * Z) = Matrix.minEigenvalue H := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hpart5 := lem_orthogonal_interlacing_part5 hn hH hZ
  obtain ⟨hrr, _⟩ := rayleigh_ritz_min hH
  have hker : ∀ x : Fin n → ℝ, A *ᵥ x = 0 := fun x ↦ by
    ext i
    exact Fin.elim0 i
  have hset : {x : Fin n → ℝ | A *ᵥ x = 0 ∧ euclidNorm x = 1} =
      {x : Fin n → ℝ | euclidNorm x = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, hker x, true_and]
  rw [hset] at hpart5
  rw [(rayleigh_ritz_min hH).2]
  exact hpart5.unique hrr

private lemma bddAbove_penaltyPath (hmn : m < n) (H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    BddAbove (Set.range (penaltyPath H A)) :=
  ⟨Matrix.minEigenvalue (Zᵀ * H * Z), by
    rintro _ ⟨ρ, rfl⟩
    exact penaltyPath_le_minEigenvalue hmn H hZ ρ⟩

end Helpers

/-! ### 1. Proof via Orthogonal Decomposition (`subsec:orthogonal_proof`) -/

section OrthogonalProof

variable {m n : ℕ}

private lemma dotProduct_zero_tendsto_zero {d : ℕ} {y : ℕ → Fin d → ℝ}
    (hy : Tendsto (fun j ↦ y j ⬝ᵥ y j) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hsq : Tendsto (fun j ↦ y j i ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ sq_nonneg _) (fun j ↦ ?_) hy
    rw [sq]
    exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y j k)) (Finset.mem_univ i)
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun j ↦ ‖y j i‖) = fun j ↦ Real.sqrt (y j i ^ 2) := by
    ext j
    rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  simpa only [Real.sqrt_zero] using hsq.sqrt

/-- **Projected Hessian Quantification Theorem via Orthogonal Decomposition (`thm:main_duality`)**:
`λ_min(Zᵀ H Z) = sup_{ρ ∈ ℝ} λ_min(H + ρ Aᵀ A)`. -/
theorem thm_main_duality_via_orthogonal {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Matrix.minEigenvalue (Zᵀ * H * Z) = sSup (Set.range (penaltyPath H A)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  by_cases hm : m = 0
  · subst hm
    have hpen : Set.range (penaltyPath H A) = {Matrix.minEigenvalue H} := by
      ext r
      simp [penaltyPath_def, eq_comm]
    rw [hpen, csSup_singleton, minEigenvalue_eq_minEigenvalue_of_m_zero hmn hH hZ]
  · have : NeZero m := ⟨hm⟩
    obtain ⟨U, hU⟩ :=
      exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
    obtain ⟨_, _, _, _, hC⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
    have hpart5 := lem_orthogonal_interlacing_part5 hmn hH hZ
    let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
    have hbdd : BddAbove (Set.range (penaltyPath H A)) := bddAbove_penaltyPath hmn H hZ
    have hsup_le : sSup (Set.range (penaltyPath H A)) ≤ lamStar :=
      csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨ρ, rfl⟩
        exact penaltyPath_le_minEigenvalue hmn H hZ ρ)
    refine le_antisymm ?_ hsup_le
    by_contra hlt
    push Not at hlt
    let L := sSup (Set.range (penaltyPath H A))
    have hL_lt : L < lamStar := hlt
    let ρ : ℕ → ℝ := fun j ↦ (j : ℝ)
    have hx_ex : ∀ j : ℕ, ∃ x : Fin n → ℝ,
        x ⬝ᵥ x = 1 ∧ x ⬝ᵥ ((H + ρ j • (Aᵀ * A)) *ᵥ x) = penaltyPath H A (ρ j) :=
      fun j ↦ Matrix.exists_unit_dotProduct_eq_minEigenvalue (H + ρ j • (Aᵀ * A))
    choose x hx_unit hx_eq using hx_ex
    let y : ℕ → Fin m → ℝ := fun j ↦ Uᵀ *ᵥ x j
    let z : ℕ → Fin (n - m) → ℝ := fun j ↦ Zᵀ *ᵥ x j
    have hdecomp : ∀ j, x j = U *ᵥ y j + Z *ᵥ z j ∧
        A *ᵥ x j = blockSigma A U *ᵥ y j ∧
        euclidNorm (x j) ^ 2 = euclidNorm (y j) ^ 2 + euclidNorm (z j) ^ 2 := fun j ↦ by
      obtain ⟨_, h2, h3, h4⟩ := lem_orthogonal_interlacing_part2 hA hU hZ (x j)
      exact ⟨h2, h3, h4⟩
    let σ := Matrix.minEigenvalue ((blockSigma A U)ᵀ * blockSigma A U)
    have hσ_pos : 0 < σ :=
      (Matrix.minEigenvalue_pos_iff_posDef hC.isHermitian.isSymm).mpr hC
    have hy_sq_le : ∀ j : ℕ, (j : ℝ) * σ * (y j ⬝ᵥ y j) ≤ lamStar - Matrix.minEigenvalue H := by
      intro j
      have hquadA : (j : ℝ) * ((A *ᵥ x j) ⬝ᵥ (A *ᵥ x j)) =
          x j ⬝ᵥ ((ρ j • (Aᵀ * A)) *ᵥ x j) := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
          mulVec_dotProduct_mulVec_one' A A (x j) (x j)]
      have hquadC : σ * (y j ⬝ᵥ y j) ≤ (A *ᵥ x j) ⬝ᵥ (A *ᵥ x j) := by
        rw [(hdecomp j).2.1, mulVec_dotProduct_mulVec_one' (blockSigma A U) (blockSigma A U)
          (y j) (y j)]
        exact Matrix.minEigenvalue_mul_dotProduct_le ((blockSigma A U)ᵀ * blockSigma A U) (y j)
      have hH_le : Matrix.minEigenvalue H ≤ x j ⬝ᵥ (H *ᵥ x j) :=
        Matrix.minEigenvalue_le_dotProduct H (hx_unit j)
      have hpen_le : penaltyPath H A (ρ j) ≤ lamStar := penaltyPath_le_minEigenvalue hmn H hZ (ρ j)
      have hsum : x j ⬝ᵥ (H *ᵥ x j) + x j ⬝ᵥ ((ρ j • (Aᵀ * A)) *ᵥ x j) = penaltyPath H A (ρ j) := by
        rw [← hx_eq j, add_mulVec, dotProduct_add]
      have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have hy_dot_tendsto : Tendsto (fun j ↦ y j ⬝ᵥ y j) atTop (𝓝 0) := by
      have hbd : Tendsto (fun j : ℕ ↦ ((lamStar - Matrix.minEigenvalue H) / σ) / (j : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Eventually.of_forall fun j ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) ?_ hbd
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      have h1 := hy_sq_le j
      rw [le_div_iff₀ hj_pos, le_div_iff₀ hσ_pos]
      linarith
    have hy_tendsto : Tendsto y atTop (𝓝 0) := dotProduct_zero_tendsto_zero hy_dot_tendsto
    let box : Set (Fin (n - m) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
    have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hz_norm_sum : ∀ j, y j ⬝ᵥ y j + z j ⬝ᵥ z j = 1 := fun j ↦ by
      have h := (hdecomp j).2.2
      rwa [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq, hx_unit j, eq_comm] at h
    have hz_mem : ∀ j, z j ∈ box := fun j i _ ↦ by
      have hsq : z j i * z j i ≤ 1 := by
        have hy_nn : 0 ≤ y j ⬝ᵥ y j := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hz_le : z j ⬝ᵥ z j ≤ 1 := by linarith [hz_norm_sum j]
        calc z j i * z j i ≤ z j ⬝ᵥ z j :=
              Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
          _ ≤ 1 := hz_le
      exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hsq)
    obtain ⟨zStar, _, φ, hφ_mono, hφ_tend⟩ := hbox_compact.tendsto_subseq hz_mem
    have hzStar_unit : zStar ⬝ᵥ zStar = 1 := by
      have hdot_cont : Continuous (fun w : Fin (n - m) → ℝ ↦ w ⬝ᵥ w) := by
        simp only [dotProduct]
        fun_prop
      have hz_dot_tend : Tendsto (fun k ↦ z (φ k) ⬝ᵥ z (φ k)) atTop (𝓝 (zStar ⬝ᵥ zStar)) :=
        (hdot_cont.tendsto zStar).comp hφ_tend
      have hz_one_tend : Tendsto (fun k ↦ z (φ k) ⬝ᵥ z (φ k)) atTop (𝓝 1) := by
        have hsub : (fun k ↦ z (φ k) ⬝ᵥ z (φ k)) = fun k ↦ 1 - y (φ k) ⬝ᵥ y (φ k) := by
          ext k
          linarith [hz_norm_sum (φ k)]
        rw [hsub]
        simpa only [Function.comp_def, sub_zero] using
          tendsto_const_nhds.sub (hy_dot_tendsto.comp hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique hz_dot_tend hz_one_tend
    have hx_tend : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 (Z *ᵥ zStar)) := by
      have hfun : (fun k ↦ x (φ k)) = fun k ↦ U *ᵥ y (φ k) + Z *ᵥ z (φ k) :=
        funext fun k ↦ (hdecomp (φ k)).1
      rw [hfun]
      have hU_tend : Tendsto (fun k ↦ U *ᵥ y (φ k)) atTop (𝓝 0) := by
        have hcont : Continuous (fun v : Fin m → ℝ ↦ U *ᵥ v) := by
          rw [continuous_pi_iff]
          intro i
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
        simpa only [Function.comp_def, mulVec_zero] using
          (hcont.tendsto 0).comp (hy_tendsto.comp hφ_mono.tendsto_atTop)
      have hZ_tend : Tendsto (fun k ↦ Z *ᵥ z (φ k)) atTop (𝓝 (Z *ᵥ zStar)) := by
        have hcont : Continuous (fun v : Fin (n - m) → ℝ ↦ Z *ᵥ v) := by
          rw [continuous_pi_iff]
          intro i
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
        exact (hcont.tendsto zStar).comp hφ_tend
      simpa only [zero_add] using hU_tend.add hZ_tend
    have hquad_tend : Tendsto (fun k ↦ x (φ k) ⬝ᵥ (H *ᵥ x (φ k))) atTop
        (𝓝 ((Z *ᵥ zStar) ⬝ᵥ (H *ᵥ (Z *ᵥ zStar)))) := by
      have hcont : Continuous (fun v : Fin n → ℝ ↦ v ⬝ᵥ (H *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact (hcont.tendsto (Z *ᵥ zStar)).comp hx_tend
    have hlim_ge : lamStar ≤ (Z *ᵥ zStar) ⬝ᵥ (H *ᵥ (Z *ᵥ zStar)) := by
      have hZ_ker : A *ᵥ (Z *ᵥ zStar) = 0 := by
        have hmem : Z *ᵥ zStar ∈ LinearMap.range Z.mulVecLin := ⟨zStar, rfl⟩
        rwa [hZ.2] at hmem
      have hZ_norm : euclidNorm (Z *ᵥ zStar) = 1 := by
        rw [euclidNorm_eq_one_iff_dotProduct, mulVec_dotProduct_mulVec_one' Z Z zStar zStar,
          hZ.transpose_mul_self, one_mulVec, hzStar_unit]
      exact hpart5.2 ⟨Z *ᵥ zStar, ⟨hZ_ker, hZ_norm⟩, rfl⟩
    have hquad_le_L : ∀ k : ℕ, x (φ k) ⬝ᵥ (H *ᵥ x (φ k)) ≤ L := fun k ↦ by
      have hnn : 0 ≤ x (φ k) ⬝ᵥ ((ρ (φ k) • (Aᵀ * A)) *ᵥ x (φ k)) := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        rw [← mulVec_dotProduct_mulVec_one' A A (x (φ k)) (x (φ k))]
        exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hsum : x (φ k) ⬝ᵥ (H *ᵥ x (φ k)) + x (φ k) ⬝ᵥ ((ρ (φ k) • (Aᵀ * A)) *ᵥ x (φ k)) =
          penaltyPath H A (ρ (φ k)) := by
        rw [← hx_eq (φ k), add_mulVec, dotProduct_add]
      have hpenL : penaltyPath H A (ρ (φ k)) ≤ L := le_csSup hbdd ⟨ρ (φ k), rfl⟩
      linarith
    have hlim_le : (Z *ᵥ zStar) ⬝ᵥ (H *ᵥ (Z *ᵥ zStar)) ≤ L :=
      le_of_tendsto hquad_tend (Eventually.of_forall hquad_le_L)
    linarith

end OrthogonalProof

/-! ### 2. Proof via Schur Complement (`subsec:schur_proof`) -/

section SchurProof

variable {m n : ℕ}

private lemma blockBasis_conj_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (blockBasis U Z)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * blockBasis U Z =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
        (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
  rw [Matrix.mul_one, (lem_orthogonal_interlacing_part1 hA hU hZ).1, Matrix.fromBlocks_one]

/-- **Projected Hessian Quantification Theorem via Schur Complement (`thm:main_duality`)**:
`λ_min(Zᵀ H Z) = sup_{ρ ∈ ℝ} λ_min(H + ρ Aᵀ A)`. -/
theorem thm_main_duality_via_schur {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Matrix.minEigenvalue (Zᵀ * H * Z) = sSup (Set.range (penaltyPath H A)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
  have hsup_le : sSup (Set.range (penaltyPath H A)) ≤ lamStar :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨ρ, rfl⟩
      exact penaltyPath_le_minEigenvalue hmn H hZ ρ)
  refine le_antisymm ?_ hsup_le
  by_cases hm : m = 0
  · subst hm
    have hpen : Set.range (penaltyPath H A) = {Matrix.minEigenvalue H} := by
      ext r
      simp [penaltyPath_def, eq_comm]
    rw [hpen, csSup_singleton, minEigenvalue_eq_minEigenvalue_of_m_zero hmn hH hZ]
  · have : NeZero m := ⟨hm⟩
    obtain ⟨U, hU⟩ :=
      exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
    obtain ⟨_, _, _, _, hC⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
    have hbdd : BddAbove (Set.range (penaltyPath H A)) := bddAbove_penaltyPath hmn H hZ
    refine le_of_forall_lt_imp_le_of_dense fun γ hγ ↦ ?_
    let B := Uᵀ * H * U
    let E := Uᵀ * H * Z
    let D := Zᵀ * H * Z
    let C := (blockSigma A U)ᵀ * blockSigma A U
    have hD_symm : D.IsSymm := by
      simp only [D, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
        Matrix.mul_assoc]
    have hD_posdef : (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).PosDef := by
      have hsym : (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).IsSymm :=
        hD_symm.sub (isSymm_smul_real Matrix.isSymm_one γ)
      rw [← Matrix.minEigenvalue_pos_iff_posDef hsym, sub_eq_add_neg, ← neg_smul,
        Matrix.minEigenvalue_add_smul_one]
      exact sub_pos.mpr hγ
    let Kγ : Matrix (Fin m) (Fin m) ℝ :=
      B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) -
        E * (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))⁻¹ * Eᵀ
    have hKγ_symm : Kγ.IsSymm := by
      have hB_symm : B.IsSymm := by
        simp only [B, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
          Matrix.mul_assoc]
      have hDinv_symm : (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))⁻¹.IsSymm :=
        hD_posdef.inv.isHermitian.isSymm
      have hEt : (E * (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))⁻¹ * Eᵀ)ᵀ =
          E * (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))⁻¹ * Eᵀ := by
        rw [Matrix.transpose_mul (E * _) Eᵀ, Matrix.transpose_transpose, Matrix.transpose_mul E _,
          hDinv_symm.eq]
        simp only [E, Matrix.mul_assoc]
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, hB_symm.eq, hEt]
    have hC_symm : C.IsSymm := hC.isHermitian.isSymm
    have hC_min_pos : 0 < Matrix.minEigenvalue C :=
      (Matrix.minEigenvalue_pos_iff_posDef hC_symm).mpr hC
    let ρ : ℝ := max 0 ((-Matrix.minEigenvalue Kγ + 1) / Matrix.minEigenvalue C)
    have hρ_nonneg : 0 ≤ ρ := le_max_left _ _
    have hKC_psd : (Kγ + ρ • C).PosSemidef := by
      have hsym : (Kγ + ρ • C).IsSymm := hKγ_symm.add (isSymm_smul_real hC_symm ρ)
      rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym]
      have hK_Herm : Kγ.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hKγ_symm
      have hC_Herm : (ρ • C).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_real hC_symm ρ)
      have hweyl := hK_Herm.le_minEigenvalue_add hC_Herm
      rw [← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hK_Herm,
        ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hC_Herm,
        ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue (hK_Herm.add hC_Herm),
        Matrix.minEigenvalue_smul_of_nonneg C hρ_nonneg] at hweyl
      have hge : (-Matrix.minEigenvalue Kγ + 1) / Matrix.minEigenvalue C ≤ ρ := le_max_right _ _
      have hmul : -Matrix.minEigenvalue Kγ + 1 ≤ ρ * Matrix.minEigenvalue C := by
        calc -Matrix.minEigenvalue Kγ + 1
            = ((-Matrix.minEigenvalue Kγ + 1) / Matrix.minEigenvalue C) *
                Matrix.minEigenvalue C := by field_simp
          _ ≤ ρ * Matrix.minEigenvalue C := mul_le_mul_of_nonneg_right hge hC_min_pos.le
      linarith
    have hblk_psd : (Matrix.fromBlocks (B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) + ρ • C) E Eᵀ
        (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))).PosSemidef := by
      rw [lem_schur_psd_criterion hD_posdef]
      convert hKC_psd using 1
      simp only [Kγ]
      abel
    have hconj_eq : (blockBasis U Z)ᵀ * (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        blockBasis U Z =
        Matrix.fromBlocks (B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) + ρ • C) E Eᵀ
          (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        lem_orthogonal_interlacing_part4 hA hH hU hZ ρ, blockBasis_conj_one hA hU hZ,
        Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp only [B, E, D, C, smul_zero, neg_zero, add_zero]
      congr 1
      abel
    have hfull_psd : (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      rw [← posSemidef_conj_blockBasis_iff hA hU hZ, hconj_eq]
      exact hblk_psd
    have hfull_symm : (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.add (isSymm_smul_real (posSemidef_transpose_mul_self_real A).isHermitian.isSymm ρ)).sub
        (isSymm_smul_real Matrix.isSymm_one γ)
    have hmin_ge : γ ≤ penaltyPath H A ρ := by
      have h0 : 0 ≤ Matrix.minEigenvalue (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
        (Matrix.minEigenvalue_nonneg_iff_posSemidef hfull_symm).mpr hfull_psd
      rw [sub_eq_add_neg, ← neg_smul, Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def] at h0
      linarith
    exact hmin_ge.trans (le_csSup hbdd ⟨ρ, rfl⟩)

/-- **Schur Complement of `ℳ₊(ρ)` (`cor:schur_representation`)**:
for `ρ ≠ 0`, `H - Aᵀ * (-(1/ρ) • 1)⁻¹ * A = H + ρ • (Aᵀ * A)`. -/
theorem schurAugPlus_complement (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    H - Aᵀ * (-(1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * A = H + ρ • (Aᵀ * A) := by
  have hinv : (-(1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = (-ρ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · field_simp
    · ring
  rw [hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_smul, sub_neg_eq_add]

/-- **Schur Complement of `ℳ₋(ρ)` (`cor:schur_representation`)**:
for `ρ ≠ 0`, `H - (-Aᵀ) * ((1/ρ) • 1)⁻¹ * (-A) = H - ρ • (Aᵀ * A)`. -/
theorem schurAugMinus_complement (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    H - (-Aᵀ) * ((1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * (-A) = H - ρ • (Aᵀ * A) := by
  have hinv : ((1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = ρ • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · field_simp
    · ring
  rw [hinv, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **Schur-Complement Feasibility Representations (`cor:schur_representation`)**:
for `ρ ≠ 0`, the Schur complements of `schurAugPlus H A ρ` and `schurAugMinus H A ρ` are
`H + ρ Aᵀ A` and `H - ρ Aᵀ A`, respectively, and
`λ_min(Zᵀ H Z) = sup {γ ∈ ℝ | ∃ ρ > 0, H + ρ Aᵀ A - γ I ⪰ 0}` and
`λ_max(Zᵀ H Z) = inf {η ∈ ℝ | ∃ ρ > 0, η I - (H - ρ Aᵀ A) ⪰ 0}`. -/
theorem cor_schur_representation {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (∀ ρ : ℝ, ρ ≠ 0 →
      H - Aᵀ * (-(1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * A = H + ρ • (Aᵀ * A) ∧
      H - (-Aᵀ) * ((1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * (-A) = H - ρ • (Aᵀ * A)) ∧
    Matrix.minEigenvalue (Zᵀ * H * Z) =
      sSup {γ : ℝ | ∃ ρ : ℝ, 0 < ρ ∧
        (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef} ∧
    maxEigenvalue (Zᵀ * H * Z) =
      sInf {η : ℝ | ∃ ρ : ℝ, 0 < ρ ∧
        (η • (1 : Matrix (Fin n) (Fin n) ℝ) - (H - ρ • (Aᵀ * A))).PosSemidef} := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
  have hmin_iff : ∀ (γ ρ : ℝ),
      (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔
        γ ≤ penaltyPath H A ρ := fun γ ρ ↦ by
    have hsym : (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.add (isSymm_smul_real hAtA_symm ρ)).sub (isSymm_smul_real Matrix.isSymm_one γ)
    rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
      Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmax_iff : ∀ (η ρ : ℝ),
      (η • (1 : Matrix (Fin n) (Fin n) ℝ) - (H - ρ • (Aᵀ * A))).PosSemidef ↔
        maxPenaltyPath H A ρ ≤ η := fun η ρ ↦ by
    have heq : η • (1 : Matrix (Fin n) (Fin n) ℝ) - (H - ρ • (Aᵀ * A)) =
        -H + ρ • (Aᵀ * A) - (-η) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp; ring
    have hsym : (-H + ρ • (Aᵀ * A) - (-η) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.neg.add (isSymm_smul_real hAtA_symm ρ)).sub (isSymm_smul_real Matrix.isSymm_one (-η))
    rw [heq, ← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
      neg_neg, Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def,
      maxPenaltyPath_eq_neg_penaltyPath]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmin_duality := thm_main_duality_via_schur hH hA hmn hZ
  have hmin_neg_duality := thm_main_duality_via_schur hH.neg hA hmn hZ
  have hmin_eq : Matrix.minEigenvalue (Zᵀ * H * Z) =
      sSup {γ : ℝ | ∃ ρ : ℝ, 0 < ρ ∧
        (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef} := by
    let S := {γ : ℝ | ∃ ρ : ℝ, 0 < ρ ∧
      (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef}
    have hS_ne : S.Nonempty :=
      ⟨penaltyPath H A 1, 1, one_pos, (hmin_iff (penaltyPath H A 1) 1).mpr le_rfl⟩
    have hS_bdd : BddAbove S := ⟨Matrix.minEigenvalue (Zᵀ * H * Z), by
      rintro γ ⟨ρ, _, hpsd⟩
      exact ((hmin_iff γ ρ).mp hpsd).trans (penaltyPath_le_minEigenvalue hmn H hZ ρ)⟩
    refine le_antisymm ?_ (csSup_le hS_ne fun γ ⟨ρ, _, hpsd⟩ ↦
      ((hmin_iff γ ρ).mp hpsd).trans (penaltyPath_le_minEigenvalue hmn H hZ ρ))
    rw [hmin_duality]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ρ, rfl⟩
    let ρ' : ℝ := max ρ 1
    have hρ'_pos : 0 < ρ' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hle : penaltyPath H A ρ ≤ penaltyPath H A ρ' := penaltyPath_monotone H A (le_max_left _ _)
    exact hle.trans (le_csSup hS_bdd ⟨ρ', hρ'_pos, (hmin_iff (penaltyPath H A ρ') ρ').mpr le_rfl⟩)
  have hmax_eq : maxEigenvalue (Zᵀ * H * Z) =
      sInf {η : ℝ | ∃ ρ : ℝ, 0 < ρ ∧
        (η • (1 : Matrix (Fin n) (Fin n) ℝ) - (H - ρ • (Aᵀ * A))).PosSemidef} := by
    let T := {η : ℝ | ∃ ρ : ℝ, 0 < ρ ∧
      (η • (1 : Matrix (Fin n) (Fin n) ℝ) - (H - ρ • (Aᵀ * A))).PosSemidef}
    have hT_ne : T.Nonempty :=
      ⟨maxPenaltyPath H A 1, 1, one_pos, (hmax_iff (maxPenaltyPath H A 1) 1).mpr le_rfl⟩
    have hZt : Zᵀ * (-H) * Z = -(Zᵀ * H * Z) := by
      ext i j
      simp [Matrix.mul_apply]
    have hT_lb : ∀ η ∈ T, maxEigenvalue (Zᵀ * H * Z) ≤ η := by
      rintro η ⟨ρ, _, hpsd⟩
      have h1 : maxPenaltyPath H A ρ ≤ η := (hmax_iff η ρ).mp hpsd
      have h2 : maxEigenvalue (Zᵀ * H * Z) ≤ maxPenaltyPath H A ρ := by
        have hneg := penaltyPath_le_minEigenvalue hmn (-H) hZ ρ
        rw [maxPenaltyPath_eq_neg_penaltyPath, maxEigenvalue_def, ← hZt]
        linarith
      exact h2.trans h1
    have hT_bdd : BddBelow T := ⟨maxEigenvalue (Zᵀ * H * Z), hT_lb⟩
    refine le_antisymm (le_csInf hT_ne hT_lb) ?_
    rw [maxEigenvalue_def, ← hZt, hmin_neg_duality]
    have hle_neg : sInf T ≤ -sSup (Set.range (penaltyPath (-H) A)) := by
      rw [le_neg]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨ρ, rfl⟩
      let ρ' : ℝ := max ρ 1
      have hρ'_pos : 0 < ρ' := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hle : penaltyPath (-H) A ρ ≤ penaltyPath (-H) A ρ' :=
        penaltyPath_monotone (-H) A (le_max_left _ _)
      have hmem : maxPenaltyPath H A ρ' ∈ T :=
        ⟨ρ', hρ'_pos, (hmax_iff (maxPenaltyPath H A ρ') ρ').mpr le_rfl⟩
      have hinf_le : sInf T ≤ maxPenaltyPath H A ρ' := csInf_le hT_bdd hmem
      rw [maxPenaltyPath_eq_neg_penaltyPath] at hinf_le
      linarith
    exact hle_neg
  exact ⟨fun ρ hρ ↦ ⟨schurAugPlus_complement H A hρ, schurAugMinus_complement H A hρ⟩,
    hmin_eq, hmax_eq⟩

end SchurProof

/-! ### 3. Proof via Semidefinite Programming Duality (`subsec:optimization_proof`) -/

section SDPProof

variable {m n : ℕ}

/-- `primalSDP H A` is a symmetric SDP whenever `H` is symmetric. -/
lemma primalSDP_isSymm {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) : (primalSDP H A).IsSymm := by
  refine ⟨hH, fun l ↦ ?_⟩
  fin_cases l
  · exact (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
  · exact Matrix.isSymm_one

/-- Dual slack evaluation `(primalSDP H A).dualSlack ![-ρ, μ] = dualSlackMatrix H A μ ρ`. -/
@[simp, grind =]
lemma primalSDP_dualSlack (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ μ : ℝ) : (primalSDP H A).dualSlack ![-ρ, μ] = dualSlackMatrix H A μ ρ := by
  rw [SymmSDP.dualSlack_def, dualSlackMatrix_def, Fin.sum_univ_two]
  simp only [primalSDP_cost, primalSDP_constraint_zero, primalSDP_constraint_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
  abel

/-- Dual objective evaluation `(primalSDP H A).dualObjective ![-ρ, μ] = μ`. -/
@[simp, grind =]
lemma primalSDP_dualObjective (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ μ : ℝ) : (primalSDP H A).dualObjective ![-ρ, μ] = μ := by
  rw [SymmSDP.dualObjective_def, Fin.sum_univ_two]
  simp

private lemma fin_two_neg_neg (y : Fin 2 → ℝ) : ![-(-y 0), y 1] = y := by
  ext i
  fin_cases i <;> simp

/-- A rank-one feasible witness `X = (Z w)(Z w)ᵀ` in `primalSDP H A` for any unit `w`. -/
lemma primalSDP_isPrimalFeasible_vecMulVec (H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {w : Fin (n - m) → ℝ} (hw : w ⬝ᵥ w = 1) :
    (primalSDP H A).IsPrimalFeasible (Matrix.vecMulVec (Z *ᵥ w) (Z *ᵥ w)) ∧
      (primalSDP H A).primalObjective (Matrix.vecMulVec (Z *ᵥ w) (Z *ᵥ w)) =
        w ⬝ᵥ ((Zᵀ * H * Z) *ᵥ w) := by
  let x := Z *ᵥ w
  let X := Matrix.vecMulVec x x
  have hAx : A *ᵥ x = 0 := by
    have hmem : x ∈ LinearMap.range Z.mulVecLin := ⟨w, rfl⟩
    rw [hZ.2] at hmem
    exact hmem
  have hx_unit : x ⬝ᵥ x = 1 := by
    rw [show x = Z *ᵥ w from rfl, mulVec_dotProduct_mulVec_one' Z Z w w,
      hZ.transpose_mul_self, one_mulVec, hw]
  have htr : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Matrix.symmTraceInner M X = x ⬝ᵥ (M *ᵥ x) := fun M ↦ by
    rw [Matrix.symmTraceInner_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, X, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨⟨?_, fun l ↦ ?_⟩, ?_⟩
  · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  · fin_cases l
    · change ((primalSDP H A).constraint 0).symmTraceInner X = (primalSDP H A).rhs 0
      rw [primalSDP_constraint_zero, primalSDP_rhs_zero, htr (Aᵀ * A), ← mulVec_mulVec, hAx,
        mulVec_zero, dotProduct_zero]
    · change ((primalSDP H A).constraint 1).symmTraceInner X = (primalSDP H A).rhs 1
      rw [primalSDP_constraint_one, primalSDP_rhs_one, htr 1, one_mulVec, hx_unit]
  · rw [SymmSDP.primalObjective_def, primalSDP_cost, htr H,
      mulVec_dotProduct_mulVec' Z H Z w w]

/-- Exact SDP relaxation value `(primalSDP H A).primalValue = λ_min(Zᵀ H Z)`
(`eq:exact_sdp_value`). -/
theorem primalSDP_exact_value {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (primalSDP H A).primalValue = Matrix.minEigenvalue (Zᵀ * H * Z) := by
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  obtain ⟨U, hU⟩ := exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
  obtain ⟨_, hsum, _, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  have hZ_symm : (Zᵀ * H * Z).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Zᵀ * H * Z)
  obtain ⟨hX₀, hobj₀⟩ := primalSDP_isPrimalFeasible_vecMulVec H hZ hw₀
  have hlb : ∀ X : Matrix (Fin n) (Fin n) ℝ, (primalSDP H A).IsPrimalFeasible X →
      Matrix.minEigenvalue (Zᵀ * H * Z) ≤ (primalSDP H A).primalObjective X := by
    intro X hX
    have hX_psd : X.PosSemidef := hX.1
    have hX_symm : X.IsSymm := hX.isSymm
    have hAtAX_tr : Matrix.symmTraceInner (Aᵀ * A) X = 0 := hX.2 0
    have hAtAX_mul : (Aᵀ * A) * X = 0 :=
      ((posSemidef_transpose_mul_self_real A).symmTraceInner_eq_zero_iff_mul_eq_zero
        hX_psd).mp hAtAX_tr
    have hAX : A * X = 0 := by
      ext i j
      have hcol : (A * X) *ᵥ Pi.single j 1 = 0 := by
        let v := X *ᵥ Pi.single j (1 : ℝ)
        have hv : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
          calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
              = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := mulVec_dotProduct_mulVec_one' A A v v
            _ = v ⬝ᵥ (((Aᵀ * A) * X) *ᵥ Pi.single j 1) := by
                rw [mulVec_mulVec (Pi.single j 1) (Aᵀ * A) X]
            _ = 0 := by rw [hAtAX_mul, zero_mulVec, dotProduct_zero]
        have heq : A *ᵥ v = 0 := by
          ext k
          have hk : (A *ᵥ v) k * (A *ᵥ v) k = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg ((A *ᵥ v) r)).mp hv
              k (Finset.mem_univ k)
          exact mul_self_eq_zero.mp hk
        rwa [mulVec_mulVec] at heq
      have hcol_i := congrFun hcol i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol_i
    have hXAt : X * Aᵀ = 0 := by
      have h := congrArg Matrix.transpose hAX
      rwa [Matrix.transpose_mul, Matrix.transpose_zero, hX_symm.eq] at h
    have hXU : X * U = 0 := by
      ext i j
      have hUcol : U *ᵥ Pi.single j (1 : ℝ) ∈ LinearMap.range Aᵀ.mulVecLin := by
        rw [← hU.2]
        exact ⟨Pi.single j 1, rfl⟩
      obtain ⟨y, hy⟩ := hUcol
      have hzero : (X * U) *ᵥ Pi.single j (1 : ℝ) = 0 := by
        rw [mulVecLin_apply] at hy
        rw [← mulVec_mulVec, ← hy, mulVec_mulVec, hXAt, zero_mulVec]
      have hzero_i := congrFun hzero i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hzero_i
    have hUtX : Uᵀ * X = 0 := by
      have h := congrArg Matrix.transpose hXU
      rwa [Matrix.transpose_mul, Matrix.transpose_zero, hX_symm.eq] at h
    let Y := Zᵀ * X * Z
    have hX_eq : X = Z * Y * Zᵀ := by
      calc X = 1 * X * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U * Uᵀ + Z * Zᵀ) * X * (U * Uᵀ + Z * Zᵀ) := by rw [hsum]
        _ = ((U * Uᵀ) * X + (Z * Zᵀ) * X) * (U * Uᵀ + Z * Zᵀ) := by rw [Matrix.add_mul]
        _ = (U * (Uᵀ * X) + (Z * Zᵀ) * X) * (U * Uᵀ + Z * Zᵀ) := by rw [Matrix.mul_assoc U Uᵀ X]
        _ = ((Z * Zᵀ) * X) * (U * Uᵀ + Z * Zᵀ) := by rw [hUtX, Matrix.mul_zero, zero_add]
        _ = ((Z * Zᵀ) * X) * (U * Uᵀ) + ((Z * Zᵀ) * X) * (Z * Zᵀ) := by rw [Matrix.mul_add]
        _ = Z * Zᵀ * ((X * U) * Uᵀ) + Z * Y * Zᵀ := by simp only [Matrix.mul_assoc, Y]
        _ = Z * Y * Zᵀ := by rw [hXU, Matrix.zero_mul, Matrix.mul_zero, zero_add]
    have hY_psd : Y.PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hX_psd.conjTranspose_mul_mul_same Z
    have hY_tr : Y.trace = 1 := by
      have h1 : Matrix.symmTraceInner 1 X = 1 := hX.2 1
      rw [Matrix.symmTraceInner_def, Matrix.one_mul] at h1
      calc Y.trace = (Zᵀ * X * Z).trace := rfl
        _ = (Z * Zᵀ * X).trace := Matrix.trace_mul_cycle Zᵀ X Z
        _ = ((1 - U * Uᵀ) * X).trace := by rw [← eq_sub_of_add_eq' hsum]
        _ = X.trace - (U * (Uᵀ * X)).trace := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
        _ = 1 := by rw [hUtX, Matrix.mul_zero, Matrix.trace_zero, sub_zero, h1]
    have hobj_eq : (primalSDP H A).primalObjective X =
        Matrix.symmTraceInner (Zᵀ * H * Z) Y := by
      rw [SymmSDP.primalObjective_def, primalSDP_cost, Matrix.symmTraceInner_def,
        Matrix.symmTraceInner_def]
      conv_lhs => rw [hX_eq]
      calc (H * (Z * Y * Zᵀ)).trace
          = ((H * (Z * Y)) * Zᵀ).trace := by rw [Matrix.mul_assoc H (Z * Y) Zᵀ]
        _ = (Zᵀ * (H * (Z * Y))).trace := Matrix.trace_mul_comm _ _
        _ = ((Zᵀ * H * Z) * Y).trace := by simp only [Matrix.mul_assoc]
    have hslack_psd : (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
        (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).PosSemidef := by
      have hsym : (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
          (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).IsSymm :=
        hZ_symm.sub (isSymm_smul_real Matrix.isSymm_one _)
      rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
        Matrix.minEigenvalue_add_smul_one, add_neg_cancel]
    have hnonneg : 0 ≤ Matrix.symmTraceInner
        (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
          (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)) Y :=
      hslack_psd.symmTraceInner_nonneg hY_psd
    rw [Matrix.symmTraceInner_sub_left, Matrix.symmTraceInner_smul_left,
      Matrix.symmTraceInner_def (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) Y,
      Matrix.one_mul, hY_tr, mul_one, ← hobj_eq] at hnonneg
    linarith
  have hbdd : BddBelow (primalSDP H A).primalObjectiveSet :=
    ⟨Matrix.minEigenvalue (Zᵀ * H * Z), by rintro _ ⟨X, hX, rfl⟩; exact hlb X hX⟩
  refine le_antisymm ?_ ((SymmSDP.le_primalValue_iff hbdd hX₀).mpr hlb)
  exact (SymmSDP.primalValue_le_of_mem hbdd hX₀).trans_eq (hobj₀.trans hw₀_eq)

/-- Dual value of `primalSDP H A` equals `sSup (Set.range (penaltyPath H A))`
(`eq:simplified_dual`). -/
theorem primalSDP_dualValue_eq {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (primalSDP H A).dualValue = sSup (Set.range (penaltyPath H A)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
  obtain ⟨w₀, hw₀, _⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Zᵀ * H * Z)
  obtain ⟨hX₀, _⟩ := primalSDP_isPrimalFeasible_vecMulVec H hZ hw₀
  have hbdd_dual : BddAbove (primalSDP H A).dualObjectiveSet :=
    SymmSDP.bddAbove_dualObjectiveSet hX₀
  have hbdd_pen : BddAbove (Set.range (penaltyPath H A)) := bddAbove_penaltyPath hmn H hZ
  have hy₀ : (primalSDP H A).IsDualFeasible ![-0, penaltyPath H A 0] := by
    rw [SymmSDP.isDualFeasible_iff, primalSDP_dualSlack, dualSlackMatrix_def]
    have hsym : (H + (0 : ℝ) • (Aᵀ * A) - penaltyPath H A 0 •
        (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.add (isSymm_smul_real hAtA_symm 0)).sub (isSymm_smul_real Matrix.isSymm_one _)
    rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
      Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def, add_neg_cancel]
  refine le_antisymm ?_ ?_
  · refine (SymmSDP.dualValue_le_iff hbdd_dual hy₀).mpr fun y hy ↦ ?_
    rw [← fin_two_neg_neg y, primalSDP_dualObjective]
    rw [← fin_two_neg_neg y, SymmSDP.isDualFeasible_iff, primalSDP_dualSlack,
      dualSlackMatrix_def] at hy
    have hsym : (H + (-y 0) • (Aᵀ * A) - y 1 • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.add (isSymm_smul_real hAtA_symm _)).sub (isSymm_smul_real Matrix.isSymm_one _)
    have h0 := (Matrix.minEigenvalue_nonneg_iff_posSemidef hsym).mpr hy
    rw [sub_eq_add_neg, ← neg_smul, Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def] at h0
    have hle : y 1 ≤ penaltyPath H A (-y 0) := by linarith
    exact hle.trans (le_csSup hbdd_pen ⟨-y 0, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ρ, rfl⟩
    have hyρ : (primalSDP H A).IsDualFeasible ![-ρ, penaltyPath H A ρ] := by
      rw [SymmSDP.isDualFeasible_iff, primalSDP_dualSlack, dualSlackMatrix_def]
      have hsym : (H + ρ • (Aᵀ * A) - penaltyPath H A ρ •
          (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
        (hH.add (isSymm_smul_real hAtA_symm ρ)).sub (isSymm_smul_real Matrix.isSymm_one _)
      rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
        Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def, add_neg_cancel]
    have hle := SymmSDP.le_dualValue_of_mem hbdd_dual hyρ
    simpa only [primalSDP_dualObjective] using hle

/-- **Projected Hessian Quantification Theorem via SDP Duality (`thm:main_duality`)**:
`λ_min(Zᵀ H Z) = sup_{ρ ∈ ℝ} λ_min(H + ρ Aᵀ A)`, proved via
`SymmSDP.dualValue_eq_primalValue_of_slater`. -/
theorem thm_main_duality_via_sdp {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Matrix.minEigenvalue (Zᵀ * H * Z) = sSup (Set.range (penaltyPath H A)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  obtain ⟨w₀, hw₀, _⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Zᵀ * H * Z)
  obtain ⟨hX₀, _⟩ := primalSDP_isPrimalFeasible_vecMulVec H hZ hw₀
  have hSlater : (primalSDP H A).IsStrictlyDualFeasible ![-0, Matrix.minEigenvalue H - 1] := by
    rw [SymmSDP.isStrictlyDualFeasible_iff, primalSDP_dualSlack, dualSlackMatrix_def]
    have hsym : (H + (0 : ℝ) • (Aᵀ * A) - (Matrix.minEigenvalue H - 1) •
        (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.add (isSymm_smul_real (posSemidef_transpose_mul_self_real A).isHermitian.isSymm 0)).sub
        (isSymm_smul_real Matrix.isSymm_one _)
    rw [← Matrix.minEigenvalue_pos_iff_posDef hsym, zero_smul, add_zero, sub_eq_add_neg, ← neg_smul,
      Matrix.minEigenvalue_add_smul_one]
    linarith
  have hstrong := (SymmSDP.dualValue_eq_primalValue_of_slater (primalSDP_isSymm hH A) hX₀ hSlater).1
  rw [primalSDP_dualValue_eq hH hmn hZ, primalSDP_exact_value hH hA hmn hZ] at hstrong
  exact hstrong.symm

/-- **Projected Hessian Quantification Theorem (`thm:main_duality`)**:
`λ_min(Zᵀ H Z) = sup_{ρ ∈ ℝ} λ_min(H + ρ Aᵀ A)`. -/
theorem thm_main_duality {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Matrix.minEigenvalue (Zᵀ * H * Z) = sSup (Set.range (penaltyPath H A)) :=
  thm_main_duality_via_orthogonal hH hA hmn hZ

end SDPProof

/-! ### 4. Monotonicity Consequences (`rem:monotonicity_consequences`) -/

section MonotonicityConsequences

variable {m n : ℕ}

/-- **Monotonicity Consequences (`rem:monotonicity_consequences`)**:
`sup_{ρ ∈ ℝ} f(ρ) = sup_{ρ ≥ 0} f(ρ) = λ_*`, `lim_{ρ → +∞} f(ρ) = λ_*`, and if
`f(ρ^*) = λ_*` for a finite `ρ^*`, then `f(ρ) = λ_*` for all `ρ ≥ ρ^*`. -/
theorem rem_monotonicity_consequences {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    sSup (Set.range (penaltyPath H A)) = sSup ((penaltyPath H A) '' Set.Ici 0) ∧
    sSup ((penaltyPath H A) '' Set.Ici 0) = Matrix.minEigenvalue (Zᵀ * H * Z) ∧
    Tendsto (penaltyPath H A) atTop (𝓝 (Matrix.minEigenvalue (Zᵀ * H * Z))) ∧
    ∀ ρStar : ℝ, penaltyPath H A ρStar = Matrix.minEigenvalue (Zᵀ * H * Z) →
      ∀ ρ ≥ ρStar, penaltyPath H A ρ = Matrix.minEigenvalue (Zᵀ * H * Z) := by
  let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
  have hduality : lamStar = sSup (Set.range (penaltyPath H A)) := thm_main_duality hH hA hmn hZ
  have hmono : Monotone (penaltyPath H A) := penaltyPath_monotone H A
  have hle : ∀ ρ : ℝ, penaltyPath H A ρ ≤ lamStar := penaltyPath_le_minEigenvalue hmn H hZ
  have hbdd_range : BddAbove (Set.range (penaltyPath H A)) := bddAbove_penaltyPath hmn H hZ
  have hbdd_ici : BddAbove ((penaltyPath H A) '' Set.Ici 0) :=
    ⟨lamStar, by rintro _ ⟨ρ, _, rfl⟩; exact hle ρ⟩
  have hne_ici : ((penaltyPath H A) '' Set.Ici 0).Nonempty := ⟨penaltyPath H A 0, 0, le_rfl, rfl⟩
  have hsup_eq : sSup (Set.range (penaltyPath H A)) = sSup ((penaltyPath H A) '' Set.Ici 0) := by
    refine le_antisymm ?_ (csSup_le hne_ici ?_)
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨ρ, rfl⟩
      have h0 := hmono (le_max_left ρ 0)
      exact h0.trans (le_csSup hbdd_ici ⟨max ρ 0, le_max_right _ _, rfl⟩)
    · rintro _ ⟨ρ, _, rfl⟩
      exact le_csSup hbdd_range ⟨ρ, rfl⟩
  have hici_eq : sSup ((penaltyPath H A) '' Set.Ici 0) = lamStar := hsup_eq.symm.trans hduality.symm
  have htend : Tendsto (penaltyPath H A) atTop (𝓝 lamStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : lamStar - ε < sSup (Set.range (penaltyPath H A)) := by
      rw [← hduality]
      linarith
    obtain ⟨_, ⟨ρ₀, rfl⟩, hρ₀⟩ := (lt_csSup_iff hbdd_range (Set.range_nonempty _)).mp hlt
    refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle ρ))]
    have h1 := hmono hρ
    linarith
  have hpersist : ∀ ρStar : ℝ, penaltyPath H A ρStar = lamStar →
      ∀ ρ ≥ ρStar, penaltyPath H A ρ = lamStar := fun ρStar hStar ρ hρ ↦
    le_antisymm (hle ρ) (hStar ▸ hmono hρ)
  exact ⟨hsup_eq, hici_eq, htend, hpersist⟩

end MonotonicityConsequences

/-! ### 5. Maximum Eigenvalues and Stacked Constraints (`subsec:extensions_boundaries`) -/

section ExtensionsAndBoundaries

/-- **Maximum-Eigenvalue Projected Hessian Quantification (`cor:max_dual`)**:
`λ_max(Zᵀ H Z) = inf_{ρ ∈ ℝ} λ_max(H - ρ Aᵀ A)`. -/
theorem cor_max_dual {m n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    maxEigenvalue (Zᵀ * H * Z) = sInf (Set.range (maxPenaltyPath H A)) := by
  have hneg := thm_main_duality hH.neg hA hmn hZ
  have hZt : Zᵀ * (-H) * Z = -(Zᵀ * H * Z) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hZt, minEigenvalue_neg] at hneg
  have hpen_neg : Set.range (maxPenaltyPath H A) = Neg.neg '' Set.range (penaltyPath (-H) A) := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨penaltyPath (-H) A ρ, ⟨ρ, rfl⟩, (maxPenaltyPath_eq_neg_penaltyPath H A ρ).symm⟩
    · rintro ⟨s, ⟨ρ, rfl⟩, rfl⟩
      exact ⟨ρ, maxPenaltyPath_eq_neg_penaltyPath H A ρ⟩
  have hneg_csInf : sInf (Set.range (maxPenaltyPath H A)) =
      -sSup (Set.range (penaltyPath (-H) A)) := by
    rw [hpen_neg, Set.image_neg_eq_neg, Real.sInf_neg]
  rw [hneg_csInf, ← hneg, neg_neg]

/-- Vertical stacking `[A₁ᵀ, …, A_kᵀ]ᵀ` of a family of constraint matrices
`A i : Matrix (Fin (m i)) (Fin n) ℝ` into a single matrix on `Fin (∑ i, m i) × Fin n`. -/
def stackedMatrix {k n : ℕ} {m : Fin k → ℕ}
    (A : (i : Fin k) → Matrix (Fin (m i)) (Fin n) ℝ) :
    Matrix (Fin (∑ i : Fin k, m i)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ A (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 j

/-- Definitional formula for `Papers.arxiv_2609_18538.stackedMatrix`. -/
lemma stackedMatrix_def {k n : ℕ} {m : Fin k → ℕ}
    (A : (i : Fin k) → Matrix (Fin (m i)) (Fin n) ℝ) :
    stackedMatrix A =
      Matrix.of fun r j ↦ A (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_18538.stackedMatrix`. -/
@[simp, grind =]
lemma stackedMatrix_apply {k n : ℕ} {m : Fin k → ℕ}
    (A : (i : Fin k) → Matrix (Fin (m i)) (Fin n) ℝ) (r : Fin (∑ i : Fin k, m i)) (j : Fin n) :
    stackedMatrix A r j = A (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 j := rfl

/-- Gram identity `𝒜ᵀ * 𝒜 = ∑ i, A_iᵀ * A_i` for a stacked constraint family. -/
@[simp, grind =]
lemma stackedMatrix_transpose_mul_self {k n : ℕ} {m : Fin k → ℕ}
    (A : (i : Fin k) → Matrix (Fin (m i)) (Fin n) ℝ) :
    (stackedMatrix A)ᵀ * stackedMatrix A = ∑ i : Fin k, (A i)ᵀ * A i := by
  ext j l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedMatrix_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Kernel identity `ker 𝒜 = ⋂ i, ker A_i` for a stacked constraint family. -/
lemma ker_stackedMatrix_eq_iInf {k n : ℕ} {m : Fin k → ℕ}
    (A : (i : Fin k) → Matrix (Fin (m i)) (Fin n) ℝ) :
    LinearMap.ker (stackedMatrix A).mulVecLin = ⨅ i : Fin k, LinearMap.ker (A i).mulVecLin := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_iInf]
  constructor
  · intro hx i
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext p
    have hp := congrFun hx (finSigmaFinEquiv ⟨i, p⟩)
    simp only [Matrix.mulVec, dotProduct, stackedMatrix_apply, Pi.zero_apply] at hp ⊢
    rw [finSigmaFinEquiv.symm_apply_apply] at hp
    exact hp
  · intro hx
    ext r
    have hri := hx (finSigmaFinEquiv.symm r).1
    rw [LinearMap.mem_ker, mulVecLin_apply] at hri
    have hp := congrFun hri (finSigmaFinEquiv.symm r).2
    simpa only [Matrix.mulVec, dotProduct, stackedMatrix_apply, Pi.zero_apply] using hp

/-- **Stacked Linear Constraints (`cor:stacked_constraints`)**:
when `𝒜 = stackedMatrix A` has full row rank and total row count `∑ i, m i < n`, and `Z` is an
orthonormal basis of `⋂ i, ker A_i = ker 𝒜`, both minimum- and maximum-eigenvalue dualities hold
with penalty sum `∑ i, A_iᵀ * A_i`. -/
theorem cor_stacked_constraints {k n : ℕ} {m : Fin k → ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : (i : Fin k) → Matrix (Fin (m i)) (Fin n) ℝ}
    (hA : (stackedMatrix A).HasFullRowRank) (hmn : ∑ i : Fin k, m i < n)
    {Z : Matrix (Fin n) (Fin (n - ∑ i : Fin k, m i)) ℝ}
    (hZ : IsOrthoBasis Z (⨅ i : Fin k, LinearMap.ker (A i).mulVecLin)) :
    Matrix.minEigenvalue (Zᵀ * H * Z) =
      sSup (Set.range fun ρ : ℝ ↦
        Matrix.minEigenvalue (H + ρ • ∑ i : Fin k, (A i)ᵀ * A i)) ∧
    maxEigenvalue (Zᵀ * H * Z) =
      sInf (Set.range fun ρ : ℝ ↦
        maxEigenvalue (H - ρ • ∑ i : Fin k, (A i)ᵀ * A i)) := by
  have hZ' : IsOrthoBasis Z (LinearMap.ker (stackedMatrix A).mulVecLin) := by
    rwa [ker_stackedMatrix_eq_iInf]
  have hmin := thm_main_duality hH hA hmn hZ'
  have hmax := cor_max_dual hH hA hmn hZ'
  have hfun_min : penaltyPath H (stackedMatrix A) =
      fun ρ : ℝ ↦ Matrix.minEigenvalue (H + ρ • ∑ i : Fin k, (A i)ᵀ * A i) := funext fun ρ ↦ by
    rw [penaltyPath_def, stackedMatrix_transpose_mul_self]
  have hfun_max : maxPenaltyPath H (stackedMatrix A) =
      fun ρ : ℝ ↦ maxEigenvalue (H - ρ • ∑ i : Fin k, (A i)ᵀ * A i) := funext fun ρ ↦ by
    rw [maxPenaltyPath_def, stackedMatrix_transpose_mul_self]
  rw [hfun_min] at hmin
  rw [hfun_max] at hmax
  exact ⟨hmin, hmax⟩

/-- **Redundant-Row Replacement (`subsec:extensions_boundaries` Remark)**:
any matrix `A : Matrix (Fin m) (Fin n) ℝ` can be replaced by a full-row-rank matrix
`A' : Matrix (Fin A.rank) (Fin n) ℝ` sharing the exact same row space (`range A'ᵀ = range Aᵀ`)
and null space (`ker A' = ker A`); moreover, any two full-row-rank matrices with the same row space
have identical null spaces, and any two orthonormal bases of the same `q`-dimensional subspace give
identical compressed extremal eigenvalues. -/
theorem reduced_rank_replacement_of_hasRedundantRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ A' : Matrix (Fin A.rank) (Fin n) ℝ,
      A'.HasFullRowRank ∧
      LinearMap.range A'ᵀ.mulVecLin = LinearMap.range Aᵀ.mulVecLin ∧
      LinearMap.ker A'.mulVecLin = LinearMap.ker A.mulVecLin := by
  have hfin : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
    rw [← Matrix.rank, Matrix.rank_transpose]
  obtain ⟨U, hU⟩ := exists_isOrthoBasis_of_submodule hfin
  refine ⟨Uᵀ, ?_, ?_, ?_⟩
  · rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, Matrix.transpose_transpose]
    exact hU.isOrthonormalCols.mulVec_injective
  · rw [Matrix.transpose_transpose]
    exact hU.2
  · have hker_iff : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (x : Fin n → ℝ),
        M *ᵥ x = 0 ↔ ∀ y ∈ LinearMap.range Mᵀ.mulVecLin, y ⬝ᵥ x = 0 := fun M x ↦ by
      constructor
      · intro hMx y hy
        obtain ⟨z, hz⟩ := hy
        rw [← hz, mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm, hMx, dotProduct_zero]
      · intro horth
        ext i
        have hi := horth (Mᵀ *ᵥ Pi.single i 1) ⟨Pi.single i 1, rfl⟩
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
          Matrix.transpose_transpose] at hi
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, hker_iff Uᵀ x, hker_iff A x,
      Matrix.transpose_transpose, hU.2]

/-- **Basis Independence of Constrained Extremal Eigenvalues (`subsec:extensions_boundaries`
Remark)**: if `Z₁` and `Z₂` are orthonormal bases of the same subspace `S ≤ Fin n → ℝ` of nonzero
dimension `q`, then `λ_min(Z₁ᵀ H Z₁) = λ_min(Z₂ᵀ H Z₂)` and `λ_max(Z₁ᵀ H Z₁) = λ_max(Z₂ᵀ H Z₂)`. -/
theorem minEigenvalue_eq_of_isOrthoBasis_eq {n q : ℕ} [NeZero q]
    (H : Matrix (Fin n) (Fin n) ℝ) {S : Submodule ℝ (Fin n → ℝ)}
    {Z₁ Z₂ : Matrix (Fin n) (Fin q) ℝ} (hZ₁ : IsOrthoBasis Z₁ S) (hZ₂ : IsOrthoBasis Z₂ S) :
    Matrix.minEigenvalue (Z₁ᵀ * H * Z₁) = Matrix.minEigenvalue (Z₂ᵀ * H * Z₂) ∧
      maxEigenvalue (Z₁ᵀ * H * Z₁) = maxEigenvalue (Z₂ᵀ * H * Z₂) := by
  have hunit_map : ∀ {U₁ U₂ : Matrix (Fin n) (Fin q) ℝ},
      IsOrthoBasis U₁ S → IsOrthoBasis U₂ S →
      ∀ M : Matrix (Fin n) (Fin n) ℝ,
        Matrix.minEigenvalue (U₁ᵀ * M * U₁) ≤ Matrix.minEigenvalue (U₂ᵀ * M * U₂) := by
    intro U₁ U₂ h₁ h₂ M
    obtain ⟨w, hw, hw_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (U₂ᵀ * M * U₂)
    have hmem : U₂ *ᵥ w ∈ LinearMap.range U₁.mulVecLin := by
      rw [h₁.2, ← h₂.2]
      exact ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    rw [mulVecLin_apply] at hv
    have hv_unit : v ⬝ᵥ v = 1 := by
      calc v ⬝ᵥ v = (U₁ *ᵥ v) ⬝ᵥ (U₁ *ᵥ v) := by
            rw [mulVec_dotProduct_mulVec_one' U₁ U₁ v v, h₁.transpose_mul_self, one_mulVec]
        _ = (U₂ *ᵥ w) ⬝ᵥ (U₂ *ᵥ w) := by rw [hv]
        _ = w ⬝ᵥ w := by
            rw [mulVec_dotProduct_mulVec_one' U₂ U₂ w w, h₂.transpose_mul_self, one_mulVec]
        _ = 1 := hw
    have hle := Matrix.minEigenvalue_le_dotProduct (U₁ᵀ * M * U₁) hv_unit
    rw [← mulVec_dotProduct_mulVec' U₁ M U₁ v v, hv, mulVec_dotProduct_mulVec' U₂ M U₂ w w,
      hw_eq] at hle
    exact hle
  refine ⟨le_antisymm (hunit_map hZ₁ hZ₂ H) (hunit_map hZ₂ hZ₁ H), ?_⟩
  have hneg := le_antisymm (hunit_map hZ₁ hZ₂ (-H)) (hunit_map hZ₂ hZ₁ (-H))
  have heq1 : Z₁ᵀ * (-H) * Z₁ = -(Z₁ᵀ * H * Z₁) := by ext i j; simp [Matrix.mul_apply]
  have heq2 : Z₂ᵀ * (-H) * Z₂ = -(Z₂ᵀ * H * Z₂) := by ext i j; simp [Matrix.mul_apply]
  rw [heq1, heq2, minEigenvalue_neg, minEigenvalue_neg] at hneg
  linarith

end ExtensionsAndBoundaries

end Papers.arxiv_2609_18538
