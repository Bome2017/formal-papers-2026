module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Michael O'Neil,
   "Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree", arXiv:2608.11462,
   https://arxiv.org/abs/2608.11462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11462.MainTheorems

/-!
# Source-Errata Witnesses and Repaired Statements (`arXiv:2608.11462`)

This module provides compiling counterexamples on genuine canonical carriers for the mathematical
discrepancies in Section 1 of Geoga and O'Neil (2026), *Linear-cost Polyharmonic Spline
Interpolation of Arbitrary Degree* (`arXiv:2608.11462`), complementing the errata witnesses in
`ScaleAndQRReduction` and `HadamardFmmReduction`:

1. **Block-transpose typo in `\eqref{eq:phs_linsys}` for distinct unisolvent nodes (`n > S`)**:
   `erratum_eq_phs_linsys_unisolvent_full_col_rank_counterexample` exhibits 3 distinct unisolvent
   nodes in `EuclideanSpace ℝ (Fin 1)` (`S = 2`, `K = 1`) and non-polynomial data `f = ![0, 0, 1]`
   where the true symmetric saddle-point system `fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0`
   has a unique solution with nontrivial spline weights `w ≠ 0`, whereas the untransposed
   constraint `B *ᵥ w = 0` forces `w = 0` and fails interpolation.
2. **Positive eigenvalues of $\bm{Q}^\top \bm{M} \bm{Q}$ (`main.tex:178-179`)**:
   `erratum_q_transpose_M_q_pos_eigenvalue_counterexample` exhibits 7 distinct unisolvent nodes in
   `EuclideanSpace ℝ (Fin 2)` for bivariate polynomials up to degree `k = 2` (`S = 6`, `K = 1`)
   with thin-plate spline kernel `phsKernelMatrix 2 x` where `(Q_perpᵀ * M * Q_perp).PosDef`
   holds yet `Qᵀ * M * Q` has a strictly positive eigenvalue (disproving that the eigenvalues of
   `Qᵀ * M * Q` are negative).
3. **Negative definiteness of $\bm{Q}_\perp^\top \bm{M} \bm{Q}_\perp$ for quartic PHS (`k = 4`,
   `main.tex:179`)**: `erratum_phs_order_four_projected_neg_def_witness` proves on the same 7
   unisolvent nodes that for `ℓ = 4` (`φ(r) = r^4 log r`), `(-(Q_perpᵀ * M * Q_perp)).PosDef`
   holds while `¬ (Q_perpᵀ * M * Q_perp).PosDef`.

## Main declarations

* `erratum_eq_phs_linsys_unisolvent_full_col_rank_counterexample`,
  `erratum_q_transpose_M_q_pos_eigenvalue_counterexample`,
  `erratum_phs_order_four_projected_neg_def_witness`.

## Source correspondence

* Section 1: `\eqref{eq:phs_linsys}` and lines 176–181 (eigenvalue signs of
  $\bm{Q}^\top \bm{M} \bm{Q}$ and $\bm{Q}_\perp^\top \bm{M} \bm{Q}_\perp$).

## Formalization Notes

* **Erratum 1 (`\eqref{eq:phs_linsys}` block-transpose typo)**:
  `erratum_eq_phs_linsys_unisolvent_full_col_rank_counterexample`.
* **Erratum 2 (Eigenvalue signs of $\bm{Q}^\top \bm{M} \bm{Q}$ and
  $\bm{Q}_\perp^\top \bm{M} \bm{Q}_\perp$)**:
  `erratum_q_transpose_M_q_pos_eigenvalue_counterexample` and
  `erratum_phs_order_four_projected_neg_def_witness`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_11462

private lemma quadForm_mulVec_err {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin n → ℝ) :
    dotProduct (A *ᵥ v) (B *ᵥ (A *ᵥ v)) = dotProduct v ((Aᵀ * B * A) *ᵥ v) := by
  calc dotProduct (A *ᵥ v) (B *ᵥ (A *ᵥ v))
      = dotProduct (v ᵥ* Aᵀ) (B *ᵥ (A *ᵥ v)) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct v (Aᵀ *ᵥ (B *ᵥ (A *ᵥ v))) := (Matrix.dotProduct_mulVec v Aᵀ _).symm
    _ = dotProduct v ((Aᵀ * B * A) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private def principalLatticeFinTwoEquiv' :
    Fin 2 ≃ MvPolynomial.PrincipalLattice 1 1 where
  toFun := ![⟨fun _ ↦ 0, by simp⟩, ⟨![1], by simp⟩]
  invFun α := if α.1 0 = 1 then 1 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv α := by
    have hle : α.1 0 ≤ 1 := by simpa using α.2
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    dsimp only
    split_ifs with h0
    · simp [h0]
    · have h1 : α.1 0 = 0 := by omega
      simp [h1]

/-- **Erratum 1 unisolvent full-column-rank witness (`\eqref{eq:phs_linsys}`, `main.tex:271`)**: on
3 distinct unisolvent nodes `x = ![0, 1, 2]` in `EuclideanSpace ℝ (Fin 1)` (`S = 2`, `K = 1`) and
non-polynomial data `f = ![0, 0, 1]`:
1. `B : Matrix (Fin 3) (Fin 2) ℝ` has full column rank (`Function.Injective B.mulVec`),
2. the true symmetric saddle-point system `fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0`
   admits a unique solution `(w, β)` with nontrivial spline weights `w ≠ 0` (`Bᵀ *ᵥ w = 0`),
3. in contrast, setting `w = 0` has no interpolating solution `M *ᵥ 0 + B *ᵥ β = f`. -/
theorem erratum_eq_phs_linsys_unisolvent_full_col_rank_counterexample :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (e : Fin 2 ≃ MvPolynomial.PrincipalLattice 1 1)
      (f : Fin 3 → ℝ),
      let M := RadialBasis.phsKernelMatrix 2 x
      let B := (RadialBasis.polyEvalMatrix 1 1 x).submatrix id e
      Function.Injective x ∧
      RadialBasis.IsPolyUnisolventOn 1 1 x ∧
      Function.Injective B.mulVec ∧
      (∃! (wb : (Fin 3 → ℝ) × (Fin 2 → ℝ)),
        Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim wb.1 wb.2 = Sum.elim f 0) ∧
      (∃ (w : Fin 3 → ℝ) (β : Fin 2 → ℝ),
        w ≠ 0 ∧ Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0) ∧
      (∀ (β : Fin 2 → ℝ), M *ᵥ 0 + B *ᵥ β ≠ f) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
  let e := principalLatticeFinTwoEquiv'
  let f : Fin 3 → ℝ := ![0, 0, 1]
  let M := RadialBasis.phsKernelMatrix 2 x
  let B := (RadialBasis.polyEvalMatrix 1 1 x).submatrix id e
  have hx : Function.Injective x := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  have huni : RadialBasis.IsPolyUnisolventOn 1 1 x := by
    rw [RadialBasis.isPolyUnisolventOn_iff]
    intro p hp hvan
    let c : MvPolynomial.PrincipalLattice 1 1 → ℝ :=
      (RadialBasis.euclideanPolyBasis 1 1).repr ⟨p, hp⟩
    have hp_eq : ∀ z, p z =
        c (e 0) * RadialBasis.euclideanMonomial 1 (e 0).1 z +
        c (e 1) * RadialBasis.euclideanMonomial 1 (e 1).1 z := fun z ↦ by
      have h := congrFun
        (congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace 1 1))
          ((RadialBasis.euclideanPolyBasis 1 1).sum_repr ⟨p, hp⟩)) z
      rw [map_sum, Finset.sum_apply, Submodule.coe_subtype] at h
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        RadialBasis.coe_euclideanPolyBasis] at h
      rw [h.symm, ← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [e, principalLatticeFinTwoEquiv', Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hp_eq
    have h0 := hvan 0
    have h1 := hvan 1
    rw [hp_eq (x 0)] at h0
    rw [hp_eq (x 1)] at h1
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      RadialBasis.euclideanMonomial_def, Fin.prod_univ_one,
      pow_zero, pow_one, mul_one, mul_zero, add_zero] at h0 h1
    ext z
    rw [hp_eq z, h0, show c ⟨![1], by simp⟩ = 0 by linarith]
    simp
  have hB_row : ∀ (v : Fin 2 → ℝ) (i : Fin 3),
      (B *ᵥ v) i = v 0 + (i : ℝ) * v 1 := fun v i ↦ by
    have hx_coord : ∀ j : Fin 3, x j 0 = (j : ℝ) := fun j ↦ by
      fin_cases j <;> simp [x]
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e, principalLatticeFinTwoEquiv',
      RadialBasis.euclideanMonomial_def, hx_coord i]
  have hB_inj : Function.Injective B.mulVec := by
    intro v₁ v₂ hv
    have h0 := (hB_row v₁ 0).symm.trans ((congrFun hv 0).trans (hB_row v₂ 0))
    have h1 := (hB_row v₁ 1).symm.trans ((congrFun hv 1).trans (hB_row v₂ 1))
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero] at h0 h1
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h0 h1 ⊢ <;> linarith
  obtain ⟨Q, R, Q_perp, hqr⟩ := exists_isThinQRComplement_polyEvalMatrix e huni
  have hex_uniq : ∃! (wb : (Fin 3 → ℝ) × (Fin 2 → ℝ)),
      Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim wb.1 wb.2 = Sum.elim f 0 := by
    obtain ⟨wb, hseq, huniq⟩ :=
      existsUnique_sequentialQR (by decide : 0 < 2) le_rfl e hx hqr f
    refine ⟨wb, (saddleSystem_eq_sequential_iff hqr wb.1 wb.2 f).mpr hseq, fun wb' hwb' ↦ ?_⟩
    exact huniq wb' ((saddleSystem_eq_sequential_iff hqr wb'.1 wb'.2 f).mp hwb')
  let w := hex_uniq.choose.1
  let β := hex_uniq.choose.2
  have hsad : Matrix.fromBlocks M B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0 := hex_uniq.choose_spec.1
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hBw : B *ᵥ β = f := by
      ext i
      have hi := congrFun hsad (Sum.inl i)
      simpa [M, B, hw0, Matrix.fromBlocks_mulVec] using hi
    have h0 := (hB_row β 0).symm.trans (congrFun hBw 0)
    have h1 := (hB_row β 1).symm.trans (congrFun hBw 1)
    have h2 := (hB_row β 2).symm.trans (congrFun hBw 2)
    simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    linarith
  refine ⟨x, e, f, hx, huni, hB_inj, hex_uniq, ⟨w, β, hw_ne, hsad⟩, fun β' hMB ↦ ?_⟩
  rw [Matrix.mulVec_zero, zero_add] at hMB
  have h0 := (hB_row β' 0).symm.trans (congrFun hMB 0)
  have h1 := (hB_row β' 1).symm.trans (congrFun hMB 1)
  have h2 := (hB_row β' 2).symm.trans (congrFun hMB 2)
  simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  linarith

private noncomputable def unisolventNodes7 : Fin 7 → EuclideanSpace ℝ (Fin 2) := ![
  WithLp.toLp 2 ![0, 0],
  WithLp.toLp 2 ![2, 0],
  WithLp.toLp 2 ![4, 0],
  WithLp.toLp 2 ![0, 2],
  WithLp.toLp 2 ![2, 2],
  WithLp.toLp 2 ![0, 4],
  WithLp.toLp 2 ![4, 4]]

private lemma unisolventNodes7_injective : Function.Injective unisolventNodes7 := fun i j hij ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> simp [unisolventNodes7] at h0 h1 ⊢

private def principalLatticeFinSixEquiv :
    Fin 6 ≃ MvPolynomial.PrincipalLattice 2 2 where
  toFun := ![
    ⟨![0, 0], by simp⟩,
    ⟨![1, 0], by simp⟩,
    ⟨![0, 1], by simp⟩,
    ⟨![2, 0], by simp⟩,
    ⟨![1, 1], by simp⟩,
    ⟨![0, 2], by simp⟩]
  invFun α :=
    if α.1 0 = 2 then 3
    else if α.1 1 = 2 then 5
    else if α.1 0 = 1 then if α.1 1 = 1 then 4 else 1
    else if α.1 1 = 1 then 2
    else 0
  left_inv i := by fin_cases i <;> simp
  right_inv α := by
    have hle := α.2
    rw [Fin.sum_univ_two] at hle
    ext j
    dsimp only
    split_ifs with h20 h02 h10 h11 h01
    · have h01' : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h20, h01']
    · have h10' : α.1 0 = 0 := by omega
      fin_cases j <;> simp [h02, h10']
    · fin_cases j <;> simp [h10, h11]
    · have h01' : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h10, h01']
    · have h10' : α.1 0 = 0 := by omega
      fin_cases j <;> simp [h10', h01]
    · have h10' : α.1 0 = 0 := by omega
      have h01' : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h10', h01']

private lemma unisolventNodes7_unisolvent :
    RadialBasis.IsPolyUnisolventOn 2 2 unisolventNodes7 := by
  rw [RadialBasis.isPolyUnisolventOn_iff]
  intro p hp hvan
  let c : MvPolynomial.PrincipalLattice 2 2 → ℝ :=
    (RadialBasis.euclideanPolyBasis 2 2).repr ⟨p, hp⟩
  have hp_eq : ∀ z, p z = ∑ s : Fin 6,
      c (principalLatticeFinSixEquiv s) *
        RadialBasis.euclideanMonomial 2 (principalLatticeFinSixEquiv s).1 z := fun z ↦ by
    have h := congrFun
      (congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace 2 2))
        ((RadialBasis.euclideanPolyBasis 2 2).sum_repr ⟨p, hp⟩)) z
    rw [map_sum, Finset.sum_apply, Submodule.coe_subtype] at h
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      RadialBasis.coe_euclideanPolyBasis] at h
    rw [h.symm, ← Equiv.sum_comp principalLatticeFinSixEquiv]
  simp only [principalLatticeFinSixEquiv, Fin.isValue, Equiv.coe_fn_mk, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero,
    Matrix.cons_val_fin_one, Finset.sum_const, Finset.card_singleton, one_smul] at hp_eq
  have hv0 := hvan 0
  have hv1 := hvan 1
  have hv2 := hvan 2
  have hv3 := hvan 3
  have hv4 := hvan 4
  have hv5 := hvan 5
  simp only [hp_eq, unisolventNodes7, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two]
      at hv0 hv1 hv2 hv3 hv4 hv5
  norm_num at hv0 hv1 hv2 hv3 hv4 hv5
  have hc0 : c ⟨![0, 0], by simp⟩ = 0 := by linarith
  have hc1 : c ⟨![1, 0], by simp⟩ = 0 := by linarith
  have hc3 : c ⟨![2, 0], by simp⟩ = 0 := by linarith
  have hc2 : c ⟨![0, 1], by simp⟩ = 0 := by linarith
  have hc5 : c ⟨![0, 2], by simp⟩ = 0 := by linarith
  have hc4 : c ⟨![1, 1], by simp⟩ = 0 := by linarith
  ext z
  rw [hp_eq z, hc0, hc1, hc2, hc3, hc4, hc5]
  simp

/-- **Erratum 2 counterexample (`main.tex:178-179`, positive eigenvalue of `Qᵀ * M * Q`)**:
on 7 distinct unisolvent nodes in `EuclideanSpace ℝ (Fin 2)` for bivariate polynomials up to degree
`k = 2` (`S = 6`, `K = 1`) with thin-plate spline kernel `phsKernelMatrix 2 x`:
1. `Q_perpᵀ * M * Q_perp` is strictly positive definite, yet
2. `Qᵀ * M * Q` has a strictly positive eigenvalue (disproving that the eigenvalues of `Qᵀ * M * Q`
   are negative). -/
theorem erratum_q_transpose_M_q_pos_eigenvalue_counterexample :
    ∃ (x : Fin 7 → EuclideanSpace ℝ (Fin 2))
      (e : Fin 6 ≃ MvPolynomial.PrincipalLattice 2 2)
      (Q : Matrix (Fin 7) (Fin 6) ℝ) (R : Matrix (Fin 6) (Fin 6) ℝ)
      (Q_perp : Matrix (Fin 7) (Fin 1) ℝ),
      let M := RadialBasis.phsKernelMatrix 2 x
      Function.Injective x ∧
      RadialBasis.IsPolyUnisolventOn 2 2 x ∧
      IsThinQRComplement ((RadialBasis.polyEvalMatrix 2 2 x).submatrix id e) Q R Q_perp ∧
      (Q_perpᵀ * M * Q_perp).PosDef ∧
      ∃ (hHerm : (Qᵀ * M * Q).IsHermitian) (i₀ : Fin 6),
        0 < hHerm.eigenvalues i₀ := by
  let x := unisolventNodes7
  let e := principalLatticeFinSixEquiv
  obtain ⟨Q, R, Q_perp, hqr⟩ :=
    exists_isThinQRComplement_polyEvalMatrix e unisolventNodes7_unisolvent
  let M := RadialBasis.phsKernelMatrix 2 x
  have hM_perp : (Q_perpᵀ * M * Q_perp).PosDef :=
    posDef_projectedTpsMatrix (by decide : 1 ≤ 2) unisolventNodes7_injective
      hqr.hasFullRowRank_q_perp_transpose (q_perp_transpose_mul_polyEvalMatrix_eq_zero e hqr)
  have hA_herm : (Qᵀ * M * Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      (RadialBasis.isSymm_phsKernelMatrix 2 x).eq, Matrix.mul_assoc]
  refine ⟨x, e, Q, R, Q_perp, unisolventNodes7_injective, unisolventNodes7_unisolvent, hqr,
    hM_perp, hA_herm, ?_⟩
  let ones : Fin 7 → ℝ := fun _ ↦ 1
  have hones_col : ones = ((RadialBasis.polyEvalMatrix 2 2 x).submatrix id e) *ᵥ
      Pi.single (0 : Fin 6) (1 : ℝ) := by
    ext i
    simp [ones, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, principalLatticeFinSixEquiv,
      RadialBasis.euclideanMonomial_def]
  let u : Fin 6 → ℝ := Qᵀ *ᵥ ones
  have hQu : Q *ᵥ u = ones := by
    rcases hqr with ⟨hB, -, -, hQQ, -⟩
    calc Q *ᵥ u = (Q * Qᵀ) *ᵥ ones := by simp only [u, Matrix.mulVec_mulVec]
      _ = (Q * Qᵀ) *ᵥ ((Q * R) *ᵥ Pi.single 0 1) := by rw [hones_col, ← hB]
      _ = ((Q * Qᵀ * Q) * R) *ᵥ Pi.single 0 1 := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Q * R) *ᵥ Pi.single 0 1 := by rw [Matrix.mul_assoc Q, hQQ, Matrix.mul_one]
      _ = ones := by rw [← hB, ← hones_col]
  have hu_quad : dotProduct u ((Qᵀ * M * Q) *ᵥ u) = dotProduct ones (M *ᵥ ones) := by
    calc dotProduct u ((Qᵀ * M * Q) *ᵥ u)
        = dotProduct (Q *ᵥ u) (M *ᵥ (Q *ᵥ u)) := (quadForm_mulVec_err Q M u).symm
      _ = dotProduct ones (M *ᵥ ones) := by rw [hQu]
  have hones_pos : 0 < dotProduct ones (M *ᵥ ones) := by
    have hM_diag : ∀ i : Fin 7, M i i = 0 := fun i ↦ by
      simp [M, RadialBasis.polyharmonicKernel_self]
    have hM_pos : ∀ i j : Fin 7, i ≠ j → 0 < M i j := by
      intro i j hij
      have hsq_ge : (4 : ℝ) ≤ ‖x i - x j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        fin_cases i <;> fin_cases j <;> simp [x, unisolventNodes7] at hij ⊢ <;> norm_num
      have hnorm_gt : 1 < ‖x i - x j‖ := by nlinarith [norm_nonneg (x i - x j)]
      have hsq_pos : 0 < ‖x i - x j‖ ^ 2 := by linarith
      simp only [M, RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def,
        RadialBasis.polyharmonicProfile_of_even (by decide : Even 2)]
      exact mul_pos hsq_pos (Real.log_pos hnorm_gt)
    have hM_nonneg : ∀ i j : Fin 7, 0 ≤ M i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [hM_diag]
      · exact (hM_pos i j hij).le
    rw [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
    · simp only [ones, one_mul, Matrix.mulVec, dotProduct, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ hM_nonneg i j
    · simp only [ones, one_mul, Matrix.mulVec, dotProduct, mul_one]
      exact Finset.sum_pos' (fun j _ ↦ hM_nonneg 0 j)
        ⟨1, Finset.mem_univ 1, hM_pos 0 1 (by decide)⟩
  by_contra! hnonpos
  have hmax_le : hA_herm.isSymm.maxEigenvalue ≤ 0 := by
    rw [Matrix.IsSymm.maxEigenvalue_def]
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    exact hnonpos i
  have hle0 : dotProduct u ((Qᵀ * M * Q) *ᵥ u) ≤ 0 :=
    (hA_herm.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul u).trans
      (mul_nonpos_of_nonpos_of_nonneg hmax_le
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)))
  linarith

/-- **Erratum 2 companion witness for quartic PHS (`k = 4`, `main.tex:179`)**:
for quartic polyharmonic splines `φ(r) = r^4 log r` (`ℓ = 4`, `deg = 2`) on the 7 unisolvent nodes
`unisolventNodes7`, the projected matrix `Q_perpᵀ * M * Q_perp` is strictly negative definite
(`(-(Q_perpᵀ * M * Q_perp)).PosDef`) rather than positive definite
(`¬ (Q_perpᵀ * M * Q_perp).PosDef`). -/
theorem erratum_phs_order_four_projected_neg_def_witness :
    ∃ (x : Fin 7 → EuclideanSpace ℝ (Fin 2))
      (e : Fin 6 ≃ MvPolynomial.PrincipalLattice 2 2)
      (Q : Matrix (Fin 7) (Fin 6) ℝ) (R : Matrix (Fin 6) (Fin 6) ℝ)
      (Q_perp : Matrix (Fin 7) (Fin 1) ℝ),
      let M := RadialBasis.phsKernelMatrix 4 x
      Function.Injective x ∧
      RadialBasis.IsPolyUnisolventOn 2 2 x ∧
      IsThinQRComplement ((RadialBasis.polyEvalMatrix 2 2 x).submatrix id e) Q R Q_perp ∧
      (-(Q_perpᵀ * M * Q_perp)).PosDef ∧
      ¬ (Q_perpᵀ * M * Q_perp).PosDef := by
  let x := unisolventNodes7
  let e := principalLatticeFinSixEquiv
  obtain ⟨Q, R, Q_perp, hqr⟩ :=
    exists_isThinQRComplement_polyEvalMatrix e unisolventNodes7_unisolvent
  let M := RadialBasis.phsKernelMatrix 4 x
  have hneg : (-(Q_perpᵀ * M * Q_perp)).PosDef := by
    have hpd := posDef_projectedSignedPhsMatrix (by decide : 0 < 4) le_rfl
      unisolventNodes7_injective hqr.hasFullRowRank_q_perp_transpose
      (q_perp_transpose_mul_polyEvalMatrix_eq_zero e hqr)
    rwa [show (-1 : ℝ) ^ (4 / 2 + 1) = -1 by norm_num, neg_one_smul] at hpd
  refine ⟨x, e, Q, R, Q_perp, unisolventNodes7_injective, unisolventNodes7_unisolvent, hqr, hneg,
    fun hpos ↦ ?_⟩
  let u : Fin 1 → ℝ := ![1]
  have hu : u ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have h1 := hpos.dotProduct_mulVec_pos hu
  have h2 := hneg.dotProduct_mulVec_pos hu
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h2
  change 0 < dotProduct u ((Q_perpᵀ * M * Q_perp) *ᵥ u) at h1
  linarith

end Papers.arxiv_2608_11462
