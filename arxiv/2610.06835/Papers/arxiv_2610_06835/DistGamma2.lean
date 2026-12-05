module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.StateConversion
public import Papers.arxiv_2610_06835.Optimization

/-!
# Distributional Filtered $\gamma_2$ Norm

This module formalizes Section 4.1 (`def:dist-gamma2`, `prop:equiv-avg-gamma2`) of
arXiv:2610.06835:
- Definitions of `gamma2`, `filteredGamma2`, and the distributional filtered $\gamma_2$ norm
  `distGamma2` (`\bar{\gamma}_2^\mu`).
- Basic operator-norm, `gamma2`, and trace-norm duality helpers (`opNorm_matConj`,
  `opNorm_submatrix_le`, `opNorm_hadamard_le_of_vec_factor`, `gamma2_disagreeMat_le_one`,
  `traceNorm_eq_sSup_hsInner`).
- `equiv_avg_gamma2` (`prop:equiv-avg-gamma2`): equivalence of the Hermitian maximization form,
  the Hermitian trace-norm minimization form, and the vector-factorization minimization form,
  with attainment of both minima via SDP strong duality (`slater_dual`).
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Definitions and basic `matConj` helpers -/

section DistGamma2Defs

variable {Dom κ : Type*}

/-- Entrywise complex conjugate of a matrix. -/
@[expose] def matConj (A : Matrix Dom Dom ℂ) : Matrix Dom Dom ℂ :=
  A.map (starRingEnd ℂ)

/-- Real-valued predicate for a complex matrix. -/
@[expose] def IsRealMatrix (A : Matrix Dom Dom ℂ) : Prop :=
  ∀ x y : Dom, (A x y).im = 0

/-- Support-coverage hypothesis ensuring `distGamma2 μ B Z` is finite: every `(x, y)` in
`supp(μ) × supp(μ)` where `B x y ≠ 0` is covered by at least one nonzero filter entry `Z i x y`. -/
@[expose] def FiltersCoverSupport (μ : Dom → ℝ) (B : Matrix Dom Dom ℂ)
    (Z : κ → Matrix Dom Dom ℂ) : Prop :=
  ∀ x y : Dom, 0 < μ x → 0 < μ y → B x y ≠ 0 → ∃ i : κ, Z i x y ≠ 0

/-- Full coverage hypothesis ensuring `filteredGamma2 B Z` is finite. -/
@[expose] def FiltersCover (B : Matrix Dom Dom ℂ) (Z : κ → Matrix Dom Dom ℂ) : Prop :=
  ∀ x y : Dom, B x y ≠ 0 → ∃ i : κ, Z i x y ≠ 0

/-- Unfiltered `γ_2` norm defined via its spectral-norm Hadamard multiplier characterization:
`γ_2(B) = sup { ‖Γ ⊙ B‖ : ‖Γ‖ ≤ 1 }`. -/
@[expose] noncomputable def gamma2 [Fintype Dom] [DecidableEq Dom]
    (B : Matrix Dom Dom ℂ) : ℝ :=
  sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, opNorm Γ ≤ 1 ∧ v = opNorm (Γ ⊙ B)}

/-- Filtered `γ_2` norm `γ_2(B | {Z_i}) = sup { ‖Γ ⊙ B‖ : ∀ i, ‖Γ ⊙ Z_i‖ ≤ 1 }`. -/
@[expose] noncomputable def filteredGamma2 [Fintype Dom] [DecidableEq Dom]
    (B : Matrix Dom Dom ℂ) (Z : κ → Matrix Dom Dom ℂ) : ℝ :=
  sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = opNorm (Γ ⊙ B)}

/-- Filtered distributional `γ_2` norm (Definition 4.1):
`\bar{γ}_2^μ(B | {Z_i}) = sup { |⟨Γ, B ⊙ |μ⟩⟨μ|⟩| : ∀ i, ‖Γ ⊙ Z_i‖ ≤ 1 }`. -/
@[expose] noncomputable def distGamma2 [Fintype Dom] [DecidableEq Dom]
    (μ : Dom → ℝ) (B : Matrix Dom Dom ℂ) (Z : κ → Matrix Dom Dom ℂ) : ℝ :=
  sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
    (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = ‖hsInner Γ (B ⊙ distProj μ)‖}

lemma distGamma2_def [Fintype Dom] [DecidableEq Dom]
    (μ : Dom → ℝ) (B : Matrix Dom Dom ℂ) (Z : κ → Matrix Dom Dom ℂ) :
    distGamma2 μ B Z = sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
      (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = ‖hsInner Γ (B ⊙ distProj μ)‖} := rfl

lemma matConj_apply (A : Matrix Dom Dom ℂ) (x y : Dom) :
    matConj A x y = star (A x y) := rfl

lemma matConj_matConj (A : Matrix Dom Dom ℂ) : matConj (matConj A) = A := by
  ext x y; simp [matConj]

lemma matConj_isHermitian {A : Matrix Dom Dom ℂ} (hA : A.IsHermitian) :
    (matConj A).IsHermitian := by
  ext x y
  have h := congrFun (congrFun hA.eq x) y
  simp only [conjTranspose_apply, matConj, Matrix.map_apply, Complex.star_def] at h ⊢
  rw [← h, starRingEnd_self_apply]

lemma matConj_eq_self_of_isReal {A : Matrix Dom Dom ℂ} (hA : IsRealMatrix A) :
    matConj A = A := by
  ext x y
  simp only [matConj, Matrix.map_apply]
  exact Complex.conj_eq_iff_im.mpr (hA x y)

lemma matConj_hadamard (A B : Matrix Dom Dom ℂ) :
    matConj (A ⊙ B) = matConj A ⊙ matConj B := by
  ext x y; simp [matConj, Matrix.hadamard_apply]

lemma isReal_iff_matConj_eq (A : Matrix Dom Dom ℂ) :
    IsRealMatrix A ↔ matConj A = A := by
  constructor
  · exact matConj_eq_self_of_isReal
  · intro h x y
    have hxy := congrFun (congrFun h x) y
    exact Complex.conj_eq_iff_im.mp hxy

end DistGamma2Defs

/-! ### Helper lemmas for `opNorm`, `gamma2`, and `traceNorm` -/

section NormAndGamma2Helpers

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom]

lemma opNorm_matConj (A : Matrix Dom Dom ℂ) : opNorm (matConj A) = opNorm A := by
  have hle : ∀ M : Matrix Dom Dom ℂ, opNorm (matConj M) ≤ opNorm M := fun M => by
    rw [opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg M) fun v => ?_
    change ‖(Matrix.toEuclideanLin (matConj M)) v‖ ≤ opNorm M * ‖v‖
    let vc : EuclideanSpace ℂ Dom := (EuclideanSpace.equiv Dom ℂ).symm fun i => star (v.ofLp i)
    have hvc : ‖vc‖ = ‖v‖ := by
      have hsq : ‖vc‖ ^ 2 = ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, vc]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖star (v.ofLp i)‖ ^ 2 = ‖v.ofLp i‖ ^ 2
        rw [norm_star]
      nlinarith [norm_nonneg vc, norm_nonneg v]
    have hact : ‖(Matrix.toEuclideanLin (matConj M)) v‖ =
        ‖(Matrix.toEuclideanLin M) vc‖ := by
      have hsq : ‖(Matrix.toEuclideanLin (matConj M)) v‖ ^ 2 =
          ‖(Matrix.toEuclideanLin M) vc‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hentry : ((Matrix.toEuclideanLin (matConj M)) v).ofLp i =
            star (((Matrix.toEuclideanLin M) vc).ofLp i) := by
          change ∑ j, star (M i j) * v.ofLp j = star (∑ j, M i j * star (v.ofLp j))
          rw [star_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [star_mul']
        rw [hentry, norm_star]
      nlinarith [norm_nonneg ((Matrix.toEuclideanLin (matConj M)) v),
        norm_nonneg ((Matrix.toEuclideanLin M) vc)]
    rw [hact, ← hvc]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap vc
  exact le_antisymm (hle A) (by simpa [matConj_matConj] using hle (matConj A))

lemma opNorm_le_sum_abs (A : Matrix Dom Dom ℂ) :
    opNorm A ≤ ∑ x : Dom, ∑ y : Dom, ‖A x y‖ := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  change ‖(Matrix.toEuclideanLin A) v‖ ≤ (∑ x : Dom, ∑ y : Dom, ‖A x y‖) * ‖v‖
  have hcoord : ∀ x : Dom, ‖((Matrix.toEuclideanLin A) v).ofLp x‖ ≤
      (∑ y : Dom, ‖A x y‖) * ‖v‖ := fun x => by
    change ‖∑ y : Dom, A x y * v.ofLp y‖ ≤ _
    calc ‖∑ y : Dom, A x y * v.ofLp y‖
        ≤ ∑ y : Dom, ‖A x y * v.ofLp y‖ := norm_sum_le _ _
      _ = ∑ y : Dom, ‖A x y‖ * ‖v.ofLp y‖ := by simp_rw [norm_mul]
      _ ≤ ∑ y : Dom, ‖A x y‖ * ‖v‖ := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v y) (norm_nonneg _)
      _ = (∑ y : Dom, ‖A x y‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 ≤ ((∑ x : Dom, ∑ y : Dom, ‖A x y‖) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ x : Dom, ‖((Matrix.toEuclideanLin A) v).ofLp x‖ ^ 2
        ≤ ∑ x : Dom, ((∑ y : Dom, ‖A x y‖) * ‖v‖) ^ 2 := Finset.sum_le_sum fun x _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hcoord x) 2
      _ ≤ (∑ x : Dom, (∑ y : Dom, ‖A x y‖) * ‖v‖) ^ 2 := by
          have hnn : ∀ x : Dom, 0 ≤ (∑ y : Dom, ‖A x y‖) * ‖v‖ := fun x =>
            mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
          have hle : ∀ x : Dom, (∑ y : Dom, ‖A x y‖) * ‖v‖ ≤
              ∑ x' : Dom, (∑ y : Dom, ‖A x' y‖) * ‖v‖ := fun x =>
            Finset.single_le_sum (fun x' _ => hnn x') (Finset.mem_univ x)
          calc ∑ x : Dom, ((∑ y : Dom, ‖A x y‖) * ‖v‖) ^ 2
              = ∑ x : Dom, ((∑ y : Dom, ‖A x y‖) * ‖v‖) * ((∑ y : Dom, ‖A x y‖) * ‖v‖) := by
                simp_rw [sq]
            _ ≤ ∑ x : Dom, ((∑ y : Dom, ‖A x y‖) * ‖v‖) *
                  (∑ x' : Dom, (∑ y : Dom, ‖A x' y‖) * ‖v‖) :=
                Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hnn x)
            _ = (∑ x : Dom, (∑ y : Dom, ‖A x y‖) * ‖v‖) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ = ((∑ x : Dom, ∑ y : Dom, ‖A x y‖) * ‖v‖) ^ 2 := by rw [← Finset.sum_mul]
  have hSnn : 0 ≤ ∑ x : Dom, ∑ y : Dom, ‖A x y‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) v), mul_nonneg hSnn (norm_nonneg v)]

lemma opNorm_submatrix_le {S : Type*} [Fintype S] [DecidableEq S]
    (e : S ↪ Dom) (A : Matrix Dom Dom ℂ) :
    opNorm (A.submatrix e e) ≤ opNorm A := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg A) fun v => ?_
  change ‖(Matrix.toEuclideanLin (A.submatrix e e)) v‖ ≤ opNorm A * ‖v‖
  let vExt : EuclideanSpace ℂ Dom := (EuclideanSpace.equiv Dom ℂ).symm fun x =>
    if h : ∃ s : S, e s = x then v.ofLp h.choose else 0
  have hvExt_apply : ∀ s : S, vExt.ofLp (e s) = v.ofLp s := fun s => by
    change (if h : ∃ s' : S, e s' = e s then v.ofLp h.choose else 0) = v.ofLp s
    have h : ∃ s' : S, e s' = e s := ⟨s, rfl⟩
    simp only [h, ↓reduceDIte]
    exact congrArg v.ofLp (e.injective h.choose_spec)
  have hvExt_zero : ∀ x : Dom, (∀ s : S, e s ≠ x) → vExt.ofLp x = 0 := fun x hx => by
    change (if h : ∃ s' : S, e s' = x then v.ofLp h.choose else 0) = 0
    have h : ¬∃ s' : S, e s' = x := fun ⟨s, hs⟩ => hx s hs
    simp only [h, ↓reduceDIte]
  have hvExt_norm : ‖vExt‖ = ‖v‖ := by
    have hsq : ‖vExt‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ x : Dom, ‖vExt.ofLp x‖ ^ 2 = ∑ s : S, ‖vExt.ofLp (e s)‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun x => ‖vExt.ofLp x‖ ^ 2) (fun _ _ _ _ h => e.injective h)]
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        have hne : ∀ s : S, e s ≠ x := fun s hs =>
          hx (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
        rw [hvExt_zero x hne, norm_zero, zero_pow (by norm_num)]
      rw [hsum]
      refine Finset.sum_congr rfl fun s _ => by rw [hvExt_apply]
    nlinarith [norm_nonneg vExt, norm_nonneg v]
  have hact : ‖(Matrix.toEuclideanLin (A.submatrix e e)) v‖ ≤
      ‖(Matrix.toEuclideanLin A) vExt‖ := by
    have hsq : ‖(Matrix.toEuclideanLin (A.submatrix e e)) v‖ ^ 2 ≤
        ‖(Matrix.toEuclideanLin A) vExt‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hentry : ∀ s : S, ((Matrix.toEuclideanLin (A.submatrix e e)) v).ofLp s =
          ((Matrix.toEuclideanLin A) vExt).ofLp (e s) := fun s => by
        change ∑ t : S, A (e s) (e t) * v.ofLp t = ∑ y : Dom, A (e s) y * vExt.ofLp y
        have hsum : ∑ y : Dom, A (e s) y * vExt.ofLp y =
            ∑ t : S, A (e s) (e t) * vExt.ofLp (e t) := by
          rw [← Finset.sum_image (f := fun y => A (e s) y * vExt.ofLp y)
            (fun _ _ _ _ h => e.injective h)]
          refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
          have hne : ∀ t : S, e t ≠ y := fun t ht =>
            hy (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
          rw [hvExt_zero y hne, mul_zero]
        rw [hsum]
        refine Finset.sum_congr rfl fun t _ => by rw [hvExt_apply]
      calc ∑ s : S, ‖((Matrix.toEuclideanLin (A.submatrix e e)) v).ofLp s‖ ^ 2
          = ∑ s : S, ‖((Matrix.toEuclideanLin A) vExt).ofLp (e s)‖ ^ 2 :=
            Finset.sum_congr rfl fun s _ => by rw [hentry]
        _ = ∑ x ∈ Finset.univ.image e, ‖((Matrix.toEuclideanLin A) vExt).ofLp x‖ ^ 2 :=
            (Finset.sum_image (f := fun x => ‖((Matrix.toEuclideanLin A) vExt).ofLp x‖ ^ 2)
              (fun _ _ _ _ h => e.injective h)).symm
        _ ≤ ∑ x : Dom, ‖((Matrix.toEuclideanLin A) vExt).ofLp x‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (A.submatrix e e)) v),
      norm_nonneg ((Matrix.toEuclideanLin A) vExt)]
  calc ‖(Matrix.toEuclideanLin (A.submatrix e e)) v‖
      ≤ ‖(Matrix.toEuclideanLin A) vExt‖ := hact
    _ ≤ opNorm A * ‖vExt‖ := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin A).toContinuousLinearMap vExt
    _ = opNorm A * ‖v‖ := by rw [hvExt_norm]

lemma gamma2_bddAbove (B : Matrix Dom Dom ℂ) :
    BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, opNorm Γ ≤ 1 ∧ v = opNorm (Γ ⊙ B)} := by
  refine ⟨∑ x : Dom, ∑ y : Dom, ‖B x y‖, ?_⟩
  rintro v ⟨Γ, hΓ, rfl⟩
  calc opNorm (Γ ⊙ B)
      ≤ ∑ x : Dom, ∑ y : Dom, ‖(Γ ⊙ B) x y‖ := opNorm_le_sum_abs (Γ ⊙ B)
    _ ≤ ∑ x : Dom, ∑ y : Dom, ‖B x y‖ := Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => by
          rw [Matrix.hadamard_apply, norm_mul]
          calc ‖Γ x y‖ * ‖B x y‖ ≤ opNorm Γ * ‖B x y‖ :=
                mul_le_mul_of_nonneg_right (opNorm_entry_le Γ x y) (norm_nonneg _)
            _ ≤ 1 * ‖B x y‖ := mul_le_mul_of_nonneg_right hΓ (norm_nonneg _)
            _ = ‖B x y‖ := one_mul _

lemma gamma2_nonneg (B : Matrix Dom Dom ℂ) : 0 ≤ gamma2 B :=
  le_csSup_of_le (gamma2_bddAbove B) ⟨0, by simp, rfl⟩ (opNorm_nonneg _)

lemma opNorm_hadamard_le_gamma2_mul_opNorm (B Γ : Matrix Dom Dom ℂ) :
    opNorm (Γ ⊙ B) ≤ gamma2 B * opNorm Γ := by
  by_cases hΓ : opNorm Γ = 0
  · have h0 : Γ = 0 := (opNorm_eq_zero_iff Γ).mp hΓ
    subst h0
    simp
  · have hpos : 0 < opNorm Γ := lt_of_le_of_ne (opNorm_nonneg Γ) (Ne.symm hΓ)
    let c : ℝ := (opNorm Γ)⁻¹
    let Γ' : Matrix Dom Dom ℂ := (c : ℂ) • Γ
    have hΓ' : opNorm Γ' ≤ 1 := by
      rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hle : opNorm (Γ' ⊙ B) ≤ gamma2 B :=
      le_csSup (gamma2_bddAbove B) ⟨Γ', hΓ', rfl⟩
    have hsmul : Γ' ⊙ B = (c : ℂ) • (Γ ⊙ B) := by
      ext x y; simp [Γ', Matrix.hadamard_apply, mul_assoc]
    rw [hsmul, opNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))] at hle
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
    rwa [mul_comm c, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at this

lemma gamma2_matConj (B : Matrix Dom Dom ℂ) : gamma2 (matConj B) = gamma2 B := by
  have hle : ∀ M : Matrix Dom Dom ℂ, gamma2 (matConj M) ≤ gamma2 M := fun M => by
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    have h1 : opNorm (Γ ⊙ matConj M) = opNorm (matConj Γ ⊙ M) := by
      rw [← opNorm_matConj, matConj_hadamard, matConj_matConj]
    rw [h1]
    exact le_csSup (gamma2_bddAbove M) ⟨matConj Γ, by rwa [opNorm_matConj], rfl⟩
  exact le_antisymm (hle B) (by simpa [matConj_matConj] using hle (matConj B))

/-- Schur-multiplier upper bound: if `B x y = ⟨u x, v y⟩` with `‖u x‖ ≤ a` and `‖v y‖ ≤ b`,
then `‖Γ ⊙ B‖ ≤ a * b * ‖Γ‖` for every `Γ`, hence `γ_2(B) ≤ a * b`. -/
lemma opNorm_hadamard_le_of_vec_factor {d : Type*} [Fintype d]
    (B Γ : Matrix Dom Dom ℂ) (u v : Dom → EuclideanSpace ℂ d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, ‖u x‖ ≤ a) (hv : ∀ y, ‖v y‖ ≤ b)
    (hB : ∀ x y, B x y = inner ℂ (u x) (v y)) :
    opNorm (Γ ⊙ B) ≤ a * b * opNorm Γ := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg ha hb) (opNorm_nonneg Γ)) fun η => ?_
  change ‖(Matrix.toEuclideanLin (Γ ⊙ B)) η‖ ≤ a * b * opNorm Γ * ‖η‖
  by_cases hres : (Matrix.toEuclideanLin (Γ ⊙ B)) η = 0
  · rw [hres, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) (opNorm_nonneg Γ)) (norm_nonneg η)
  · let w := (Matrix.toEuclideanLin (Γ ⊙ B)) η
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hres
    let ξ : EuclideanSpace ℂ Dom := (‖w‖⁻¹ : ℝ) • w
    have hξ_norm : ‖ξ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        inv_mul_cancel₀ (ne_of_gt hw_pos)]
    have hw_eq : ‖w‖ = ‖inner ℂ ξ w‖ := by
      have h1 : inner ℂ ξ w = ((‖w‖ : ℝ) : ℂ) := by
        simp only [ξ, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sq]
        have hw0 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)
        rw [Complex.ofReal_inv]; field_simp [hw0]
        rfl
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]
    change ‖w‖ ≤ a * b * opNorm Γ * ‖η‖
    rw [hw_eq]
    -- Expand ⟨ξ, (Γ ⊙ B) η⟩ = ∑ k : d, ⟨ξ_k, Γ η_k⟩
    let ξk : d → EuclideanSpace ℂ Dom := fun k =>
      (EuclideanSpace.equiv Dom ℂ).symm fun x => ξ.ofLp x * (u x).ofLp k
    let ηk : d → EuclideanSpace ℂ Dom := fun k =>
      (EuclideanSpace.equiv Dom ℂ).symm fun y => (v y).ofLp k * η.ofLp y
    have hexpand : inner ℂ ξ w = ∑ k : d, inner ℂ (ξk k) ((Matrix.toEuclideanLin Γ) (ηk k)) := by
      rw [inner_eq_star_dotProduct_left]
      simp_rw [inner_eq_star_dotProduct_left]
      change ∑ x : Dom, star (ξ.ofLp x) * (∑ y : Dom, (Γ x y * B x y) * η.ofLp y) =
        ∑ k : d, ∑ x : Dom, star (ξ.ofLp x * (u x).ofLp k) *
          (∑ y : Dom, Γ x y * ((v y).ofLp k * η.ofLp y))
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hB x y, inner_eq_star_dotProduct_left, dotProduct, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply, star_mul']; ring
    have hnorm_ξk : ∑ k : d, ‖ξk k‖ ^ 2 ≤ a ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      calc ∑ x : Dom, ∑ k : d, ‖(ξk k).ofLp x‖ ^ 2
          = ∑ x : Dom, ‖ξ.ofLp x‖ ^ 2 * ‖u x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by
              rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by
                change ‖ξ.ofLp x * (u x).ofLp k‖ ^ 2 = _
                rw [norm_mul, mul_pow]
        _ ≤ ∑ x : Dom, ‖ξ.ofLp x‖ ^ 2 * a ^ 2 := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu x) 2) (sq_nonneg _)
        _ = (∑ x : Dom, ‖ξ.ofLp x‖ ^ 2) * a ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = a ^ 2 := by rw [← EuclideanSpace.norm_sq_eq, hξ_norm, one_pow, one_mul]
    have hnorm_ηk : ∑ k : d, ‖ηk k‖ ^ 2 ≤ b ^ 2 * ‖η‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      calc ∑ y : Dom, ∑ k : d, ‖(ηk k).ofLp y‖ ^ 2
          = ∑ y : Dom, ‖v y‖ ^ 2 * ‖η.ofLp y‖ ^ 2 := Finset.sum_congr rfl fun y _ => by
              rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by
                change ‖(v y).ofLp k * η.ofLp y‖ ^ 2 = _
                rw [norm_mul, mul_pow]
        _ ≤ ∑ y : Dom, b ^ 2 * ‖η.ofLp y‖ ^ 2 := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv y) 2) (sq_nonneg _)
        _ = b ^ 2 * ∑ y : Dom, ‖η.ofLp y‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have hcs : (∑ k : d, ‖ξk k‖ * ‖ηk k‖) ≤ a * b * ‖η‖ := by
      have hsq : (∑ k : d, ‖ξk k‖ * ‖ηk k‖) ^ 2 ≤ (a * b * ‖η‖) ^ 2 := by
        calc (∑ k : d, ‖ξk k‖ * ‖ηk k‖) ^ 2
            ≤ (∑ k : d, ‖ξk k‖ ^ 2) * (∑ k : d, ‖ηk k‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ ≤ a ^ 2 * (b ^ 2 * ‖η‖ ^ 2) :=
              mul_le_mul hnorm_ξk hnorm_ηk (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg a)
          _ = (a * b * ‖η‖) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
        mul_nonneg (norm_nonneg (ξk k)) (norm_nonneg (ηk k))),
        mul_nonneg (mul_nonneg ha hb) (norm_nonneg η)]
    rw [hexpand]
    calc ‖∑ k : d, inner ℂ (ξk k) ((Matrix.toEuclideanLin Γ) (ηk k))‖
        ≤ ∑ k : d, ‖inner ℂ (ξk k) ((Matrix.toEuclideanLin Γ) (ηk k))‖ := norm_sum_le _ _
      _ ≤ ∑ k : d, ‖ξk k‖ * ‖(Matrix.toEuclideanLin Γ) (ηk k)‖ :=
          Finset.sum_le_sum fun k _ => norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ∑ k : d, ‖ξk k‖ * (opNorm Γ * ‖ηk k‖) := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin Γ).toContinuousLinearMap (ηk k))
            (norm_nonneg _)
      _ = opNorm Γ * ∑ k : d, ‖ξk k‖ * ‖ηk k‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ opNorm Γ * (a * b * ‖η‖) := mul_le_mul_of_nonneg_left hcs (opNorm_nonneg Γ)
      _ = a * b * opNorm Γ * ‖η‖ := by ring

lemma gamma2_le_of_vec_factor {d : Type*} [Fintype d]
    (B : Matrix Dom Dom ℂ) (u v : Dom → EuclideanSpace ℂ d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, ‖u x‖ ≤ a) (hv : ∀ y, ‖v y‖ ≤ b)
    (hB : ∀ x y, B x y = inner ℂ (u x) (v y)) :
    gamma2 B ≤ a * b := by
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro val ⟨Γ, hΓ, rfl⟩
  calc opNorm (Γ ⊙ B)
      ≤ a * b * opNorm Γ := opNorm_hadamard_le_of_vec_factor B Γ u v ha hb hu hv hB
    _ ≤ a * b * 1 := mul_le_mul_of_nonneg_left hΓ (mul_nonneg ha hb)
    _ = a * b := mul_one _

/-- Every query filter `Δ_i` has `γ_2(Δ_i) ≤ 1`. -/
theorem gamma2_disagreeMat_le_one {ι : Type*} (inp : Dom → ι → Bool) (i : ι) :
    gamma2 (disagreeMat inp i) ≤ 1 := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let u : Dom → EuclideanSpace ℂ Bool := fun x =>
    (EuclideanSpace.equiv Bool ℂ).symm fun b =>
      match b with
      | false => c
      | true => if inp x i then -c else c
  let v : Dom → EuclideanSpace ℂ Bool := fun y =>
    (EuclideanSpace.equiv Bool ℂ).symm fun b =>
      match b with
      | false => c
      | true => if inp y i then c else -c
  have hc2 : c * c + c * c = 1 := by
    have h1 : c * c = (2 : ℂ)⁻¹ := by
      dsimp [c]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [h1]; norm_num
  have hnorm_c : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hu : ∀ x, ‖u x‖ ≤ 1 := fun x => by
    have hsq : ‖u x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      cases h : inp x i <;> simp [u, h, hnorm_c] <;> norm_num
    nlinarith [norm_nonneg (u x)]
  have hv : ∀ y, ‖v y‖ ≤ 1 := fun y => by
    have hsq : ‖v y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      cases h : inp y i <;> simp [v, h, hnorm_c] <;> norm_num
    nlinarith [norm_nonneg (v y)]
  have hfac : ∀ x y, disagreeMat inp i x y = inner ℂ (u x) (v y) := fun x y => by
    rw [inner_eq_star_dotProduct_left, dotProduct, Fintype.sum_bool]
    have hcs : star c = c := by simp [c]
    cases hx : inp x i <;> cases hy : inp y i <;>
      simp [disagreeMat_apply, u, v, hx, hy, hcs, hc2]
  simpa using gamma2_le_of_vec_factor (disagreeMat inp i) u v zero_le_one zero_le_one hu hv hfac

/-- Operator-norm / trace-norm duality: `sup { |⟨Γ, A⟩| : ‖Γ‖ ≤ 1 } = ‖A‖_tr`. -/
lemma traceNorm_eq_sSup_hsInner (A : Matrix Dom Dom ℂ) :
    A.traceNorm = sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, opNorm Γ ≤ 1 ∧ v = ‖hsInner Γ A‖} := by
  have hbdd : BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, opNorm Γ ≤ 1 ∧ v = ‖hsInner Γ A‖} := by
    refine ⟨A.traceNorm, ?_⟩
    rintro v ⟨Γ, hΓ, rfl⟩
    calc ‖hsInner Γ A‖ ≤ opNorm Γ * A.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm Γ A
      _ ≤ 1 * A.traceNorm := mul_le_mul_of_nonneg_right hΓ A.traceNorm_nonneg
      _ = A.traceNorm := one_mul _
  refine le_antisymm ?_ (csSup_le ⟨0, 0, by simp, by simp [hsInner_def]⟩ ?_)
  · by_cases hE : IsEmpty Dom
    · have hA0 : A = 0 := Subsingleton.elim A 0
      subst hA0
      simp only [Matrix.traceNorm_zero]
      exact le_csSup hbdd ⟨0, by simp, by simp [hsInner_def]⟩
    · have : Nonempty Dom := not_isEmpty_iff.mp hE
      obtain ⟨U, hU, htr, _⟩ := A.traceNorm_eq_max_re_trace
      have hU_op : opNorm U ≤ 1 := by
        have h1 : opNorm (U * 1) = opNorm (1 : Matrix Dom Dom ℂ) :=
          opNorm_unitary_mul_left hU 1
        rw [Matrix.mul_one, opNorm_one] at h1
        exact le_of_eq h1
      have hle : A.traceNorm ≤ ‖hsInner U A‖ := by
        rw [← htr]
        exact Complex.re_le_norm (hsInner U A)
      exact hle.trans (le_csSup hbdd ⟨U, hU_op, rfl⟩)
  · rintro v ⟨Γ, hΓ, rfl⟩
    calc ‖hsInner Γ A‖ ≤ opNorm Γ * A.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm Γ A
      _ ≤ 1 * A.traceNorm := mul_le_mul_of_nonneg_right hΓ A.traceNorm_nonneg
      _ = A.traceNorm := one_mul _

end NormAndGamma2Helpers

/-! ### Boundedness, Hermitian reduction, and SDP duality (`prop:equiv-avg-gamma2`) -/

section DistGamma2Basic

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom]

lemma distGamma2_bddAbove {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCoverSupport μ B Z) :
    BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
      (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = ‖hsInner Γ (B ⊙ distProj μ)‖} := by
  let M : ℝ := ∑ x : Dom, ∑ y : Dom,
    if h : 0 < μ x ∧ 0 < μ y ∧ B x y ≠ 0 then
      ‖(B ⊙ distProj μ) x y‖ / ‖Z (hcov x y h.1 h.2.1 h.2.2).choose x y‖
    else 0
  refine ⟨M, ?_⟩
  rintro v ⟨Γ, hΓ, rfl⟩
  rw [hsInner_eq_sum]
  calc ‖∑ x : Dom, ∑ y : Dom, star (Γ x y) * (B ⊙ distProj μ) x y‖
      ≤ ∑ x : Dom, ‖∑ y : Dom, star (Γ x y) * (B ⊙ distProj μ) x y‖ := norm_sum_le _ _
    _ ≤ ∑ x : Dom, ∑ y : Dom, ‖star (Γ x y) * (B ⊙ distProj μ) x y‖ :=
        Finset.sum_le_sum fun x _ => norm_sum_le _ _
    _ ≤ M := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
        split_ifs with h
        · let i := (hcov x y h.1 h.2.1 h.2.2).choose
          have hi : Z i x y ≠ 0 := (hcov x y h.1 h.2.1 h.2.2).choose_spec
          have hpos : 0 < ‖Z i x y‖ := norm_pos_iff.mpr hi
          have hΓ_entry : ‖Γ x y‖ * ‖Z i x y‖ ≤ 1 := by
            rw [← norm_mul, ← Matrix.hadamard_apply]
            exact (opNorm_entry_le (Γ ⊙ Z i) x y).trans (hΓ i)
          rw [norm_mul, norm_star, le_div_iff₀ hpos]
          calc ‖Γ x y‖ * ‖(B ⊙ distProj μ) x y‖ * ‖Z i x y‖
              = (‖Γ x y‖ * ‖Z i x y‖) * ‖(B ⊙ distProj μ) x y‖ := by ring
            _ ≤ 1 * ‖(B ⊙ distProj μ) x y‖ :=
                mul_le_mul_of_nonneg_right hΓ_entry (norm_nonneg _)
            _ = ‖(B ⊙ distProj μ) x y‖ := one_mul _
        · have hzero : (B ⊙ distProj μ) x y = 0 := by
            simp only [Matrix.hadamard_apply, distProj_apply]
            by_cases hx : 0 < μ x
            · by_cases hy : 0 < μ y
              · have hB : B x y = 0 := by
                  by_contra hne; exact h ⟨hx, hy, hne⟩
                simp [hB]
              · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
                simp [hy0]
            · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
              simp [hx0]
          rw [hzero, mul_zero, norm_zero]

lemma distGamma2_nonneg {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCoverSupport μ B Z) :
    0 ≤ distGamma2 μ B Z :=
  le_csSup_of_le (distGamma2_bddAbove hμ hcov) ⟨0, fun _ => by simp, rfl⟩ (norm_nonneg _)

/-- Hermitian reduction: for Hermitian `B` and Hermitian filters `Z_i`, the supremum defining
`distGamma2` can be restricted to Hermitian `Γ` without absolute value. -/
theorem distGamma2_eq_hermitian_sSup {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} (hB : B.IsHermitian)
    {Z : κ → Matrix Dom Dom ℂ} (hZ : ∀ i : κ, (Z i).IsHermitian)
    (hcov : FiltersCoverSupport μ B Z) :
    distGamma2 μ B Z =
      sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
        (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)} := by
  have hA_herm : (B ⊙ distProj μ).IsHermitian := by
    ext x y
    have hBxy := congrFun (congrFun hB.eq x) y
    have hDxy := congrFun (congrFun (distProj_isHermitian μ).eq x) y
    simp only [conjTranspose_apply, Matrix.hadamard_apply] at hBxy hDxy ⊢
    rw [star_mul', hBxy, hDxy]
  have hne_H : {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
      (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)}.Nonempty :=
    ⟨0, 0, isHermitian_zero, fun _ => by simp, by simp [hsInnerRe_def, hsInner_def]⟩
  have hbdd_H : BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
      (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)} := by
    obtain ⟨M, hM⟩ := distGamma2_bddAbove hμ hcov
    refine ⟨M, ?_⟩
    rintro v ⟨Γ, _, hΓ, rfl⟩
    exact (Complex.re_le_norm _).trans (hM ⟨Γ, hΓ, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    let z := hsInner Γ (B ⊙ distProj μ)
    let c : ℂ := if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp [c]
      split_ifs with hz
      · simp
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos),
          div_self (ne_of_gt hpos)]
    let Γ1 : Matrix Dom Dom ℂ := c • Γ
    let Γ' : Matrix Dom Dom ℂ := ((1 / 2 : ℝ) : ℂ) • (Γ1 + Γ1ᴴ)
    have hΓ'_herm : Γ'.IsHermitian := by
      ext x y
      simp only [Γ', conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        star_mul', star_add, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    have hΓ'_feas : ∀ i : κ, opNorm (Γ' ⊙ Z i) ≤ 1 := fun i => by
      have heq : Γ' ⊙ Z i = ((1 / 2 : ℝ) : ℂ) • ((Γ1 ⊙ Z i) + (Γ1 ⊙ Z i)ᴴ) := by
        ext x y
        have hZi := congrFun (congrFun (hZ i).eq x) y
        simp only [Γ', Matrix.hadamard_apply, Matrix.smul_apply, Matrix.add_apply,
          conjTranspose_apply, smul_eq_mul] at hZi ⊢
        rw [star_mul', hZi]; ring
      rw [heq, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri : opNorm ((Γ1 ⊙ Z i) + (Γ1 ⊙ Z i)ᴴ) ≤ 2 * opNorm (Γ1 ⊙ Z i) := by
        calc opNorm ((Γ1 ⊙ Z i) + (Γ1 ⊙ Z i)ᴴ)
            ≤ opNorm (Γ1 ⊙ Z i) + opNorm (Γ1 ⊙ Z i)ᴴ := opNorm_add_le _ _
          _ = 2 * opNorm (Γ1 ⊙ Z i) := by rw [opNorm_conjTranspose]; ring
      have hΓ1 : opNorm (Γ1 ⊙ Z i) = opNorm (Γ ⊙ Z i) := by
        have hsm : Γ1 ⊙ Z i = c • (Γ ⊙ Z i) := by
          ext x y; simp [Γ1, Matrix.hadamard_apply, mul_assoc]
        rw [hsm, opNorm_smul, hc_norm, one_mul]
      linarith [hΓ i]
    have hobj : hsInnerRe Γ' (B ⊙ distProj μ) = ‖z‖ := by
      have h1 : hsInner Γ1 (B ⊙ distProj μ) = ((‖z‖ : ℝ) : ℂ) := by
        rw [hsInner_smul_left]
        dsimp [c]
        split_ifs with hz
        · simp [z, hz]
        · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))]
      have h2 : hsInner Γ1ᴴ (B ⊙ distProj μ) = star (hsInner Γ1 (B ⊙ distProj μ)) := by
        rw [hsInner_eq_sum, hsInner_eq_sum, star_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hAxy := congrFun (congrFun hA_herm.eq x) y
        simp only [conjTranspose_apply, star_mul', star_star] at hAxy ⊢
        rw [← hAxy, star_star]
      simp only [hsInnerRe_def, Γ', hsInner_smul_left, hsInner_add_left, h2, h1]
      simp; ring
    rw [← hobj]
    exact le_csSup hbdd_H ⟨Γ', hΓ'_herm, hΓ'_feas, rfl⟩
  · refine csSup_le hne_H ?_
    rintro v ⟨Γ, _, hΓ, rfl⟩
    exact (Complex.re_le_norm _).trans
      (le_csSup (distGamma2_bddAbove hμ hcov) ⟨Γ, hΓ, rfl⟩)

end DistGamma2Basic

section EquivAvgGamma2

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype κ]

/-- Helper: SDP strong duality for `distGamma2` yielding PSD matrices `P_i, Q_i` with
`B ⊙ distProj μ = ∑ i, (P i - Q i) ⊙ Z i` and `∑ i, (P i + Q i).trace.re = distGamma2 μ B Z`. -/
lemma distGamma2_sdp_duality {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} (hB : B.IsHermitian)
    {Z : κ → Matrix Dom Dom ℂ} (hZ_herm : ∀ i : κ, (Z i).IsHermitian)
    (hZ_real : ∀ i : κ, IsRealMatrix (Z i))
    (hcov : FiltersCoverSupport μ B Z) :
    let psdSet : Set ℝ :=
      {v : ℝ | ∃ P Q : κ → Matrix Dom Dom ℂ, (∀ i, (P i).PosSemidef) ∧ (∀ i, (Q i).PosSemidef) ∧
        B ⊙ distProj μ = ∑ i : κ, (P i - Q i) ⊙ Z i ∧
        v = ∑ i : κ, ((P i + Q i).trace).re}
    sInf psdSet = distGamma2 μ B Z ∧
      ∃ P Q : κ → Matrix Dom Dom ℂ, (∀ i, (P i).PosSemidef) ∧ (∀ i, (Q i).PosSemidef) ∧
        B ⊙ distProj μ = ∑ i : κ, (P i - Q i) ⊙ Z i ∧
        ∑ i : κ, ((P i + Q i).trace).re = distGamma2 μ B Z := by
  intro psdSet
  classical
  let A_sdp : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ := 1
  let M : Matrix Dom Dom ℂ := B ⊙ distProj μ
  have hM_herm : M.IsHermitian := by
    ext x y
    have hBxy := congrFun (congrFun hB.eq x) y
    have hDxy := congrFun (congrFun (distProj_isHermitian μ).eq x) y
    simp only [M, conjTranspose_apply, Matrix.hadamard_apply] at hBxy hDxy ⊢
    rw [star_mul', hBxy, hDxy]
  let B_sdp : Matrix (Bool × Dom) (Bool × Dom) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then (if p.1 = false then M p.2 q.2 else -M p.2 q.2) else 0
  have hA_herm : A_sdp.IsHermitian := Matrix.isHermitian_one
  have hB_herm : B_sdp.IsHermitian := by
    ext ⟨bp, xp⟩ ⟨bq, xq⟩
    simp only [B_sdp, conjTranspose_apply, Matrix.of_apply]
    by_cases hb : bp = bq
    · subst hb
      have hMxy := congrFun (congrFun hM_herm.eq xp) xq
      simp only [conjTranspose_apply] at hMxy
      cases bp <;> simp [hMxy]
    · simp [hb, Ne.symm hb]
  -- Block extraction helpers
  let blkY : Matrix (Bool × Dom) (Bool × Dom) ℂ → Matrix Dom Dom ℂ := fun Y =>
    Matrix.of fun x y => Y (false, x) (false, y) - Y (true, x) (true, y)
  let blkX : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ → κ → Bool → Matrix Dom Dom ℂ :=
    fun X i b => Matrix.of fun x y => X ((i, b), x) ((i, b), y)
  let E_fun : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ →
      Matrix (Bool × Dom) (Bool × Dom) ℂ := fun X =>
    let S : Matrix Dom Dom ℂ := ∑ i : κ, (blkX X i false - blkX X i true) ⊙ Z i
    Matrix.of fun p q => if p.1 = q.1 then (if p.1 = false then S p.2 q.2 else -S p.2 q.2) else 0
  let E_adj_fun : Matrix (Bool × Dom) (Bool × Dom) ℂ →
      Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ := fun Y =>
    let Γ := blkY Y
    Matrix.of fun p q =>
      if p.1 = q.1 then
        let V := Γ ⊙ Z p.1.1
        if p.1.2 = false then V p.2 q.2 else -V p.2 q.2
      else 0
  let E : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ →ₗ[ℝ]
      Matrix (Bool × Dom) (Bool × Dom) ℂ := {
    toFun := E_fun
    map_add' := fun X₁ X₂ => by
      ext ⟨bp, xp⟩ ⟨bq, xq⟩
      simp only [E_fun, blkX, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.hadamard_apply, Matrix.sub_apply]
      by_cases hb : bp = bq
      · subst hb
        cases bp
        · simp only [↓reduceIte, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        · simp only [↓reduceIte, Bool.true_eq_false, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      · simp [hb]
    map_smul' := fun r X => by
      ext ⟨bp, xp⟩ ⟨bq, xq⟩
      simp only [E_fun, blkX, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.hadamard_apply, Matrix.sub_apply, RingHom.id_apply, Complex.real_smul]
      by_cases hb : bp = bq
      · subst hb
        cases bp
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        · simp only [↓reduceIte, Bool.true_eq_false, mul_neg, ← Finset.sum_neg_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      · simp [hb] }
  let E_adj : Matrix (Bool × Dom) (Bool × Dom) ℂ →ₗ[ℝ]
      Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ := {
    toFun := E_adj_fun
    map_add' := fun Y₁ Y₂ => by
      ext ⟨⟨ip, bp⟩, xp⟩ ⟨⟨iq, bq⟩, xq⟩
      simp only [E_adj_fun, blkY, Matrix.of_apply, Matrix.add_apply, Matrix.hadamard_apply]
      by_cases h : (ip, bp) = (iq, bq)
      · simp only [h, ↓reduceIte]
        cases bp <;> simp <;> ring
      · simp [h]
    map_smul' := fun r Y => by
      ext ⟨⟨ip, bp⟩, xp⟩ ⟨⟨iq, bq⟩, xq⟩
      simp only [E_adj_fun, blkY, Matrix.of_apply, Matrix.smul_apply, Matrix.hadamard_apply,
        RingHom.id_apply, Complex.real_smul]
      by_cases h : (ip, bp) = (iq, bq)
      · simp only [h, ↓reduceIte]
        cases bp <;> simp <;> ring
      · simp [h] }
  have hE_herm : ∀ X, X.IsHermitian → (E X).IsHermitian := fun X hX => by
    have hS : (∑ i : κ, (blkX X i false - blkX X i true) ⊙ Z i).IsHermitian := by
      ext x y
      simp only [conjTranspose_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.sub_apply,
        blkX, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hXf := congrFun (congrFun hX.eq ((i, false), x)) ((i, false), y)
      have hXt := congrFun (congrFun hX.eq ((i, true), x)) ((i, true), y)
      have hZi := congrFun (congrFun (hZ_herm i).eq x) y
      simp only [conjTranspose_apply] at hXf hXt hZi
      rw [star_mul', star_sub, hXf, hXt, hZi]
    ext ⟨bp, xp⟩ ⟨bq, xq⟩
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, E_fun, conjTranspose_apply, Matrix.of_apply]
    by_cases hb : bp = bq
    · subst hb
      have hSxy := congrFun (congrFun hS.eq xp) xq
      simp only [conjTranspose_apply] at hSxy
      cases bp
      · simpa using hSxy
      · simp only [↓reduceIte, Bool.true_eq_false, star_neg]
        exact congrArg Neg.neg hSxy
    · simp [hb, Ne.symm hb]
  have hE_adj_herm : ∀ Y, Y.IsHermitian → (E_adj Y).IsHermitian := fun Y hY => by
    ext ⟨⟨ip, bp⟩, xp⟩ ⟨⟨iq, bq⟩, xq⟩
    simp only [E_adj, LinearMap.coe_mk, AddHom.coe_mk, E_adj_fun, conjTranspose_apply,
      Matrix.of_apply]
    by_cases h : (ip, bp) = (iq, bq)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have hYf := congrFun (congrFun hY.eq (false, xp)) (false, xq)
      have hYt := congrFun (congrFun hY.eq (true, xp)) (true, xq)
      have hZi := congrFun (congrFun (hZ_herm ip).eq xp) xq
      simp only [conjTranspose_apply] at hYf hYt hZi
      cases bp <;> simp [blkY, Matrix.hadamard_apply, star_mul', star_sub, hYf, hYt, hZi]
    · simp [h, Ne.symm h]
  have hadj : ∀ X Y, hsInnerRe (E X) Y = hsInnerRe X (E_adj Y) := fun X Y => by
    suffices h : hsInner (E X) Y = hsInner X (E_adj Y) by simp only [hsInnerRe_def, h]
    rw [hsInner_eq_sum, hsInner_eq_sum]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : (∑ bp : Bool, ∑ xp : Dom, ∑ q : Bool × Dom,
        star (E X (bp, xp) q) * Y (bp, xp) q) =
        ∑ i : κ, ∑ xp : Dom, ∑ xq : Dom,
          star ((blkX X i false - blkX X i true) xp xq) *
            ((blkY Y xp xq) * Z i xp xq) := by
      let S : Matrix Dom Dom ℂ := ∑ i : κ, (blkX X i false - blkX X i true) ⊙ Z i
      change (∑ bp : Bool, ∑ xp : Dom, ∑ q : Bool × Dom,
        star (if bp = q.1 then (if bp = false then S xp q.2 else -S xp q.2) else 0) *
          Y (bp, xp) q) = _
      simp_rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        star_zero, zero_mul, zero_add, add_zero, star_neg, neg_mul,
        ← Finset.sum_add_distrib]
      calc ∑ xp : Dom, ∑ xq : Dom,
              (-(star (S xp xq) * Y (true, xp) (true, xq)) +
                star (S xp xq) * Y (false, xp) (false, xq))
          = ∑ xp : Dom, ∑ xq : Dom, ∑ i : κ,
              star ((blkX X i false - blkX X i true) xp xq) * (blkY Y xp xq * Z i xp xq) := by
            refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xq _ => ?_
            simp only [S, Matrix.sum_apply, Matrix.hadamard_apply, star_sum, star_mul',
              Finset.sum_mul, blkY, Matrix.of_apply]
            have hZr : ∀ i : κ, star (Z i xp xq) = Z i xp xq := fun i =>
              Complex.conj_eq_iff_im.mpr (hZ_real i xp xq)
            simp_rw [hZr]
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : κ, ∑ xp : Dom, ∑ xq : Dom,
              star ((blkX X i false - blkX X i true) xp xq) * (blkY Y xp xq * Z i xp xq) := by
            conv_lhs => arg 2; ext xp; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
    have hR : (∑ p1 : κ × Bool, ∑ xp : Dom, ∑ q : (κ × Bool) × Dom,
        star (X (p1, xp) q) * E_adj Y (p1, xp) q) =
        ∑ i : κ, ∑ xp : Dom, ∑ xq : Dom,
          star ((blkX X i false - blkX X i true) xp xq) *
            ((blkY Y xp xq) * Z i xp xq) := by
      have hcollapse : ∀ (p1 : κ × Bool) (xp : Dom),
          (∑ q : (κ × Bool) × Dom, star (X (p1, xp) q) * E_adj Y (p1, xp) q) =
          ∑ xq : Dom, star (X (p1, xp) (p1, xq)) *
            (if p1.2 = false then (blkY Y ⊙ Z p1.1) xp xq
              else -(blkY Y ⊙ Z p1.1) xp xq) := fun p1 xp => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p1]
        · refine Finset.sum_congr rfl fun xq _ => ?_
          simp [E_adj, E_adj_fun]
        · intro q1 _ hq1
          exact Finset.sum_eq_zero fun xq _ => by simp [E_adj, E_adj_fun, Ne.symm hq1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcollapse]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xq _ => ?_
      simp only [blkX, Matrix.sub_apply, Matrix.of_apply, Matrix.hadamard_apply, star_sub]
      ring
    rw [hL, hR]
  -- Slater point: Y₀ = 1 on Bool × Dom gives blkY Y₀ = 0, E_adj Y₀ = 0, A - E_adj Y₀ = 1 ≻ 0
  have hSlater : ∃ Y₀ : Matrix (Bool × Dom) (Bool × Dom) ℂ,
      Y₀.PosDef ∧ (A_sdp - E_adj Y₀).PosDef := by
    refine ⟨1, Matrix.PosDef.one, ?_⟩
    have h0 : E_adj 1 = 0 := by
      ext ⟨⟨ip, bp⟩, xp⟩ ⟨⟨iq, bq⟩, xq⟩
      have hblk : blkY (1 : Matrix (Bool × Dom) (Bool × Dom) ℂ) = 0 := by
        ext x y; simp [blkY, Matrix.one_apply]
      simp [E_adj, E_adj_fun, hblk]
    rw [h0, sub_zero]
    exact Matrix.PosDef.one
  -- Helper characterizing dual feasibility and objective in terms of Γ = blkY Y
  have hY_feas_iff : ∀ Y : Matrix (Bool × Dom) (Bool × Dom) ℂ, Y.IsHermitian →
      (E_adj Y ≤ A_sdp ↔ ∀ i : κ, opNorm (blkY Y ⊙ Z i) ≤ 1) := fun Y hY => by
    have hΓ_herm : (blkY Y).IsHermitian := by
      ext x y
      have hYf := congrFun (congrFun hY.eq (false, x)) (false, y)
      have hYt := congrFun (congrFun hY.eq (true, x)) (true, y)
      simp only [blkY, conjTranspose_apply, Matrix.of_apply, star_sub] at hYf hYt ⊢
      rw [hYf, hYt]
    have hVZ_herm : ∀ i : κ, (blkY Y ⊙ Z i).IsHermitian := fun i => by
      ext x y
      have h1 := congrFun (congrFun hΓ_herm.eq x) y
      have h2 := congrFun (congrFun (hZ_herm i).eq x) y
      simp only [conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
      rw [h1, h2]
    have hle_iff : E_adj Y ≤ A_sdp ↔
        ∀ i : κ, -(1 : Matrix Dom Dom ℂ) ≤ blkY Y ⊙ Z i ∧
          blkY Y ⊙ Z i ≤ (1 : Matrix Dom Dom ℂ) := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨_, hquad⟩ i
        have hblk : ∀ b : Bool, (1 - (if b =
          false then blkY Y ⊙ Z i else -(blkY Y ⊙ Z i))).PosSemidef := fun b => by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by
            cases b
            · simpa using (Matrix.isHermitian_one (α := ℂ)).sub (hVZ_herm i)
            · simpa using (Matrix.isHermitian_one (α := ℂ)).sub (hVZ_herm i).neg, fun v => ?_⟩
          let w : (κ × Bool) × Dom → ℂ := fun p => if p.1 = (i, b) then v p.2 else 0
          have hq := hquad w
          have heq : star w ⬝ᵥ ((A_sdp - E_adj Y) *ᵥ w) =
              star v ⬝ᵥ ((1 - (if b = false then blkY Y ⊙ Z i else -(blkY Y ⊙ Z i))) *ᵥ v) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, b)]
            · refine Finset.sum_congr rfl fun x _ => ?_
              simp only [↓reduceIte]
              congr 1
              rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, b)]
              · refine Finset.sum_congr rfl fun y _ => ?_
                simp only [↓reduceIte, A_sdp, E_adj, LinearMap.coe_mk, AddHom.coe_mk, E_adj_fun,
                  Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, true_and]
                cases b <;> simp
              · intro q _ hq; exact Finset.sum_eq_zero fun y _ => by simp [hq]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro p _ hp; exact Finset.sum_eq_zero fun x _ => by simp [hp]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rwa [← heq]
        constructor
        · have h1 := hblk true
          simp only [Bool.true_eq_false, ↓reduceIte, sub_neg_eq_add] at h1
          rw [Matrix.le_iff]
          simpa [sub_neg_eq_add, add_comm] using h1
        · have h0 := hblk false
          simp only [↓reduceIte] at h0
          exact Matrix.le_iff.mpr h0
      · intro hbounds
        refine ⟨hA_herm.sub (hE_adj_herm Y hY), fun w => ?_⟩
        have hexp : star w ⬝ᵥ ((A_sdp - E_adj Y) *ᵥ w) =
            ∑ i : κ, ∑ b : Bool,
              let v : Dom → ℂ := fun x => w ((i, b), x)
              star v ⬝ᵥ ((1 - (if b = false then blkY Y ⊙ Z i else -(blkY Y ⊙ Z i))) *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, b)]
          · refine Finset.sum_congr rfl fun y _ => ?_
            simp only [A_sdp, E_adj, LinearMap.coe_mk, AddHom.coe_mk, E_adj_fun,
              Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, true_and,
              ↓reduceIte]
            cases b <;> simp
          · intro q _ hq
            exact Finset.sum_eq_zero fun y _ => by
              simp [A_sdp, E_adj, E_adj_fun, Ne.symm hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hexp]
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => ?_
        have hpsd : (1 - (if b = false then blkY Y ⊙ Z i else -(blkY Y ⊙ Z i))).PosSemidef := by
          cases b
          · simpa using Matrix.le_iff.mp (hbounds i).2
          · simpa [sub_neg_eq_add, add_comm] using Matrix.le_iff.mp (hbounds i).1
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _
    rw [hle_iff]
    refine forall_congr' fun i => ?_
    simpa using (opNorm_le_iff_loewner (hVZ_herm i) zero_le_one).symm
  have hY_obj : ∀ Y : Matrix (Bool × Dom) (Bool × Dom) ℂ,
      hsInnerRe B_sdp Y = hsInnerRe (blkY Y) M := fun Y => by
    rw [hsInnerRe_symm]
    suffices h : hsInner Y B_sdp = hsInner (blkY Y) M by simp only [hsInnerRe_def, h]
    rw [hsInner_eq_sum, hsInner_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcollapse : ∀ b : Bool,
        (∑ x : Dom, ∑ q : Bool × Dom, star (Y (b, x) q) * B_sdp (b, x) q) =
        ∑ x : Dom, ∑ y : Dom,
          star (Y (b, x) (b, y)) * (if b = false then M x y else -M x y) := fun b => by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun y _ => by simp [B_sdp]
      · intro b' _ hb'; exact Finset.sum_eq_zero fun y _ => by simp [B_sdp, Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcollapse true, hcollapse false, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [blkY, Matrix.of_apply, star_sub, ↓reduceIte, Bool.true_eq_false]
    ring
  -- Match dualSet with the Hermitian sSup for distGamma2
  let dualSet : Set ℝ :=
    {v : ℝ | ∃ Y : Matrix (Bool × Dom) (Bool × Dom) ℂ, Y.PosSemidef ∧ E_adj Y ≤ A_sdp ∧
      v = hsInnerRe B_sdp Y}
  have hdual_eq_dist : sSup dualSet = distGamma2 μ B Z := by
    rw [distGamma2_eq_hermitian_sSup hμ hB hZ_herm hcov]
    congr 1
    ext v
    constructor
    · rintro ⟨Y, hY, hfeas, rfl⟩
      refine ⟨blkY Y, ?_, (hY_feas_iff Y hY.isHermitian).mp hfeas, hY_obj Y⟩
      ext x y
      have hYf := congrFun (congrFun hY.isHermitian.eq (false, x)) (false, y)
      have hYt := congrFun (congrFun hY.isHermitian.eq (true, x)) (true, y)
      simp only [blkY, conjTranspose_apply, Matrix.of_apply, star_sub] at hYf hYt ⊢
      rw [hYf, hYt]
    · rintro ⟨Γ, hΓ_herm, hΓ_feas, rfl⟩
      obtain ⟨P, Q, hP, hQ, hPQ, _⟩ := exists_jordan_decomposition hΓ_herm
      let Y : Matrix (Bool × Dom) (Bool × Dom) ℂ :=
        Matrix.of fun p q =>
          if p.1 = q.1 then (if p.1 = false then P p.2 q.2 else Q p.2 q.2) else 0
      have hY_psd : Y.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext ⟨bp, xp⟩ ⟨bq, xq⟩
          simp only [Y, conjTranspose_apply, Matrix.of_apply]
          by_cases hb : bp = bq
          · subst hb
            have hPxy := congrFun (congrFun hP.isHermitian.eq xp) xq
            have hQxy := congrFun (congrFun hQ.isHermitian.eq xp) xq
            simp only [conjTranspose_apply] at hPxy hQxy
            cases bp <;> simp [hPxy, hQxy]
          · simp [hb, Ne.symm hb], fun w => ?_⟩
        have hexp : star w ⬝ᵥ (Y *ᵥ w) =
            star (fun x => w (false, x)) ⬝ᵥ (P *ᵥ (fun x => w (false, x))) +
            star (fun x => w (true, x)) ⬝ᵥ (Q *ᵥ (fun x => w (true, x))) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
            Fintype.sum_bool, Y, Matrix.of_apply]
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_mul,
            Finset.sum_const_zero, zero_add, add_zero]
          ring
        rw [hexp]
        exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 _)
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 _)
      have hblkY : blkY Y = Γ := by
        ext x y; rw [hPQ]; simp [blkY, Y]
      refine ⟨Y, hY_psd, (hY_feas_iff Y hY_psd.isHermitian).mpr (by rwa [hblkY]), ?_⟩
      rw [hY_obj Y, hblkY]
  have hbdd_dual : BddAbove dualSet := by
    obtain ⟨U, hU⟩ := distGamma2_bddAbove hμ hcov
    refine ⟨U, ?_⟩
    rintro v ⟨Y, hY, hfeas, rfl⟩
    rw [hY_obj Y]
    exact (Complex.re_le_norm _).trans (hU ⟨blkY Y, (hY_feas_iff Y hY.isHermitian).mp hfeas, rfl⟩)
  -- Apply Slater strong duality!
  obtain ⟨hstrong, Xopt, hXopt_psd, hXopt_feas, hXopt_eq⟩ :=
    slater_dual hA_herm hB_herm E E_adj hE_herm hE_adj_herm hadj hSlater hbdd_dual
  -- Helper relating primal constraints to psdSet
  have hX_feas_iff : ∀ X : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ, X.IsHermitian →
      (B_sdp ≤ E X ↔ M = ∑ i : κ, (blkX X i false - blkX X i true) ⊙ Z i) := fun X hX => by
    let S : Matrix Dom Dom ℂ := ∑ i : κ, (blkX X i false - blkX X i true) ⊙ Z i
    have hS_herm : S.IsHermitian := by
      ext x y
      simp only [S, conjTranspose_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.sub_apply,
        blkX, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hXf := congrFun (congrFun hX.eq ((i, false), x)) ((i, false), y)
      have hXt := congrFun (congrFun hX.eq ((i, true), x)) ((i, true), y)
      have hZi := congrFun (congrFun (hZ_herm i).eq x) y
      simp only [conjTranspose_apply] at hXf hXt hZi
      rw [star_mul', star_sub, hXf, hXt, hZi]
    constructor
    · intro hle
      have hsub := Matrix.le_iff.mp hle
      have hSM : M ≤ S := by
        rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hS_herm.sub hM_herm, fun v => ?_⟩
        let w : Bool × Dom → ℂ := fun p => if p.1 = false then v p.2 else 0
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 w
        have heq : star w ⬝ᵥ ((E X - B_sdp) *ᵥ w) = star v ⬝ᵥ ((S - M) *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, Fintype.sum_prod_type,
            Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, star_zero,
            zero_mul, mul_zero, Finset.sum_const_zero, zero_add, E, LinearMap.coe_mk, AddHom.coe_mk,
            E_fun, B_sdp, Matrix.sub_apply, Matrix.of_apply, S]
        rwa [← heq]
      have hMS : S ≤ M := by
        rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hM_herm.sub hS_herm, fun v => ?_⟩
        let w : Bool × Dom → ℂ := fun p => if p.1 = true then v p.2 else 0
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 w
        have heq : star w ⬝ᵥ ((E X - B_sdp) *ᵥ w) = star v ⬝ᵥ ((M - S) *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, Fintype.sum_prod_type,
            Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_zero,
            zero_mul, mul_zero, Finset.sum_const_zero, add_zero, E, LinearMap.coe_mk, AddHom.coe_mk,
            E_fun, B_sdp, Matrix.sub_apply, Matrix.of_apply, S]
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
        rwa [← heq]
      exact le_antisymm hSM hMS
    · intro hEq
      have hdiff : E X - B_sdp = 0 := by
        ext ⟨bp, xp⟩ ⟨bq, xq⟩
        simp only [E, LinearMap.coe_mk, AddHom.coe_mk, E_fun, B_sdp, Matrix.sub_apply,
          Matrix.of_apply, Matrix.zero_apply, ← hEq]
        by_cases hb : bp = bq
        · subst hb; cases bp <;> simp
        · simp [hb]
      rw [Matrix.le_iff, hdiff]
      exact Matrix.PosSemidef.zero
  have hX_obj : ∀ X : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ,
      hsInnerRe A_sdp X = ∑ i : κ, ((blkX X i false + blkX X i true).trace).re := fun X => by
    simp only [hsInnerRe_def, hsInner_def, A_sdp, conjTranspose_one, Matrix.one_mul, Matrix.trace,
      Matrix.diag, Fintype.sum_prod_type, Fintype.sum_bool, Complex.re_sum, blkX, Matrix.add_apply,
      Matrix.of_apply, Complex.add_re]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_add_distrib, add_comm]
  have hX_blk_psd : ∀ (X : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ),
      X.PosSemidef → ∀ i b, (blkX X i b).PosSemidef := fun X hX i b => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      ext x y
      have h := congrFun (congrFun hX.isHermitian.eq ((i, b), x)) ((i, b), y)
      simpa [blkX, conjTranspose_apply] using h, fun v => ?_⟩
    let w : (κ × Bool) × Dom → ℂ := fun p => if p.1 = (i, b) then v p.2 else 0
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 w
    have heq : star w ⬝ᵥ (X *ᵥ w) = star v ⬝ᵥ (blkX X i b *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, b)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [↓reduceIte]; congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, b)]
        · refine Finset.sum_congr rfl fun y _ => by simp [blkX]
        · intro q _ hq; exact Finset.sum_eq_zero fun y _ => by simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hp; exact Finset.sum_eq_zero fun x _ => by simp [hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [← heq]
  -- Extract optimal P, Q from Xopt
  let Popt : κ → Matrix Dom Dom ℂ := fun i => blkX Xopt i false
  let Qopt : κ → Matrix Dom Dom ℂ := fun i => blkX Xopt i true
  have hPopt : ∀ i, (Popt i).PosSemidef := fun i => hX_blk_psd Xopt hXopt_psd i false
  have hQopt : ∀ i, (Qopt i).PosSemidef := fun i => hX_blk_psd Xopt hXopt_psd i true
  have hPQ_eq : M = ∑ i : κ, (Popt i - Qopt i) ⊙ Z i :=
    (hX_feas_iff Xopt hXopt_psd.isHermitian).mp hXopt_feas
  have hPQ_val : ∑ i : κ, ((Popt i + Qopt i).trace).re = distGamma2 μ B Z := by
    rw [← hdual_eq_dist, ← hXopt_eq, hX_obj Xopt]
  refine ⟨?_, Popt, Qopt, hPopt, hQopt, hPQ_eq, hPQ_val⟩
  -- Show sInf psdSet = distGamma2 μ B Z
  refine le_antisymm ?_ ?_
  · rw [← hPQ_val]
    exact csInf_le ⟨0, by
      rintro v ⟨P, Q, hP, hQ, _, rfl⟩
      refine Finset.sum_nonneg fun i _ => ?_
      rw [← PosSemidef.traceNorm_eq_trace_re ((hP i).add (hQ i))]
      exact Matrix.traceNorm_nonneg _⟩ ⟨Popt, Qopt, hPopt, hQopt, hPQ_eq, rfl⟩
  · refine le_csInf ⟨_, Popt, Qopt, hPopt, hQopt, hPQ_eq, rfl⟩ ?_
    rintro v ⟨P, Q, hP, hQ, hdecomp, rfl⟩
    let X : Matrix ((κ × Bool) × Dom) ((κ × Bool) × Dom) ℂ :=
      Matrix.of fun p q =>
        if p.1 = q.1 then (if p.1.2 = false then P p.1.1 p.2 q.2 else Q p.1.1 p.2 q.2) else 0
    have hX_psd : X.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        ext ⟨⟨ip, bp⟩, xp⟩ ⟨⟨iq, bq⟩, xq⟩
        simp only [X, conjTranspose_apply, Matrix.of_apply]
        by_cases h : (ip, bp) = (iq, bq)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          have hPxy := congrFun (congrFun (hP ip).isHermitian.eq xp) xq
          have hQxy := congrFun (congrFun (hQ ip).isHermitian.eq xp) xq
          simp only [conjTranspose_apply] at hPxy hQxy
          cases bp <;> simp [hPxy, hQxy]
        · simp [h, Ne.symm h], fun w => ?_⟩
      have hexp : star w ⬝ᵥ (X *ᵥ w) =
          ∑ i : κ,
            (star (fun x => w ((i, false), x)) ⬝ᵥ (P i *ᵥ (fun x => w ((i, false), x))) +
             star (fun x => w ((i, true), x)) ⬝ᵥ (Q i *ᵥ (fun x => w ((i, true), x)))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, false)]
          · refine Finset.sum_congr rfl fun y _ => by simp [X]
          · intro q _ hq; exact Finset.sum_eq_zero fun y _ => by simp [X, Ne.symm hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, true)]
          · refine Finset.sum_congr rfl fun y _ => by simp [X]
          · intro q _ hq; exact Finset.sum_eq_zero fun y _ => by simp [X, Ne.symm hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hexp]
      refine Finset.sum_nonneg fun i _ => add_nonneg
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hP i)).2 _)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hQ i)).2 _)
    have hblkX_f : ∀ i, blkX X i false = P i := fun i => by ext x y; simp [blkX, X]
    have hblkX_t : ∀ i, blkX X i true = Q i := fun i => by ext x y; simp [blkX, X]
    have hX_feas : B_sdp ≤ E X := (hX_feas_iff X hX_psd.isHermitian).mpr (by
      simpa [hblkX_f, hblkX_t] using hdecomp)
    have hobjX : hsInnerRe A_sdp X = ∑ i : κ, ((P i + Q i).trace).re := by
      rw [hX_obj X]; simp [hblkX_f, hblkX_t]
    rw [← hdual_eq_dist, ← hstrong, ← hobjX]
    exact csInf_le ⟨sSup dualSet, by
      rintro u ⟨X', hX', hfeas', rfl⟩
      rw [← hstrong]
      exact csInf_le (by
        refine ⟨0, ?_⟩
        rintro t ⟨X'', hX'', _, rfl⟩
        rw [hX_obj X'']
        refine Finset.sum_nonneg fun i _ => ?_
        rw [← PosSemidef.traceNorm_eq_trace_re
          ((hX_blk_psd X'' hX'' i false).add (hX_blk_psd X'' hX'' i true))]
        exact Matrix.traceNorm_nonneg _) ⟨X', hX', hfeas', rfl⟩⟩ ⟨X, hX_psd, hX_feas, rfl⟩

/-- Proposition 4.2 (`prop:equiv-avg-gamma2`): equivalent Hermitian maximization, Hermitian
trace-norm minimization, and vector-factorization minimization forms of `\bar{γ}_2^μ(B | {Z_i})`,
together with attainment of both minima. -/
theorem equiv_avg_gamma2 {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} (hB : B.IsHermitian)
    {Z : κ → Matrix Dom Dom ℂ} (hZ_herm : ∀ i : κ, (Z i).IsHermitian)
    (hZ_real : ∀ i : κ, IsRealMatrix (Z i))
    (hcov : FiltersCoverSupport μ B Z) :
    let hermMaxSet : Set ℝ :=
      {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
        (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)}
    let trMinSet : Set ℝ :=
      {v : ℝ | ∃ H : κ → Matrix Dom Dom ℂ, (∀ i, (H i).IsHermitian) ∧
        (∀ x y : Dom, 0 < μ x → 0 < μ y → B x y = ∑ i : κ, Z i x y * H i x y) ∧
        v = ∑ i : κ, (H i ⊙ distProj μ).traceNorm}
    let vecMinSet : Set ℝ :=
      {v : ℝ | ∃ (d : ℕ) (u w : κ → Dom → EuclideanSpace ℂ (Fin d)),
        (∀ x y : Dom, 0 < μ x → 0 < μ y →
          B x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (w i y)) ∧
        v = (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2)}
    distGamma2 μ B Z = sSup hermMaxSet ∧
      distGamma2 μ B Z = sInf trMinSet ∧
      distGamma2 μ B Z = sInf vecMinSet ∧
      (∃ H : κ → Matrix Dom Dom ℂ, (∀ i, (H i).IsHermitian) ∧
        (∀ x y : Dom, 0 < μ x → 0 < μ y → B x y = ∑ i : κ, Z i x y * H i x y) ∧
        ∑ i : κ, (H i ⊙ distProj μ).traceNorm = distGamma2 μ B Z) ∧
      (∃ (d : ℕ) (u w : κ → Dom → EuclideanSpace ℂ (Fin d)),
        (∀ x y : Dom, 0 < μ x → 0 < μ y →
          B x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (w i y)) ∧
        (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) =
          distGamma2 μ B Z) := by
  intro hermMaxSet trMinSet vecMinSet
  have h1 : distGamma2 μ B Z = sSup hermMaxSet :=
    distGamma2_eq_hermitian_sSup hμ hB hZ_herm hcov
  obtain ⟨_, Popt, Qopt, hPopt, hQopt, hPQ_eq, hPQ_val⟩ :=
    distGamma2_sdp_duality hμ hB hZ_herm hZ_real hcov
  -- Construct optimal Hermitian H_i by rescaling Popt - Qopt on supp(μ)
  let Hopt : κ → Matrix Dom Dom ℂ := fun i =>
    Matrix.of fun x y =>
      if 0 < μ x ∧ 0 < μ y then
        (Popt i x y - Qopt i x y) / (((Real.sqrt (μ x) * Real.sqrt (μ y) : ℝ) : ℂ))
      else 0
  have hHopt_herm : ∀ i, (Hopt i).IsHermitian := fun i => by
    ext x y
    simp only [Hopt, conjTranspose_apply, Matrix.of_apply]
    by_cases h : 0 < μ x ∧ 0 < μ y
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      have hPxy := congrFun (congrFun (hPopt i).isHermitian.eq x) y
      have hQxy := congrFun (congrFun (hQopt i).isHermitian.eq x) y
      simp only [conjTranspose_apply] at hPxy hQxy
      rw [star_div₀, star_sub, hPxy, hQxy, Complex.star_def, Complex.conj_ofReal, mul_comm]
    · have h' : ¬(0 < μ y ∧ 0 < μ x) := fun ⟨hy, hx⟩ => h ⟨hx, hy⟩
      simp [h, h']
  have hHopt_feas : ∀ x y : Dom, 0 < μ x → 0 < μ y →
      B x y = ∑ i : κ, Z i x y * Hopt i x y := fun x y hx hy => by
    have hxy := congrFun (congrFun hPQ_eq x) y
    simp only [Matrix.hadamard_apply, distProj_apply, Matrix.sum_apply, Matrix.sub_apply] at hxy
    have hden_ne : ((Real.sqrt (μ x) * Real.sqrt (μ y) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)))
    have hmul : B x y * ((Real.sqrt (μ x) * Real.sqrt (μ y) : ℝ) : ℂ) =
        (∑ i : κ, Z i x y * Hopt i x y) * ((Real.sqrt (μ x) * Real.sqrt (μ y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, hxy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Hopt, Matrix.of_apply, hx, hy, and_self, ↓reduceIte]
      rw [mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hden_ne, mul_comm]
    exact mul_right_cancel₀ hden_ne hmul
  have hHopt_had : ∀ i, Hopt i ⊙ distProj μ =
      (Popt i - Qopt i) ⊙ subIndicator {x : Dom | 0 < μ x} := fun i => by
    ext x y
    simp only [Hopt, Matrix.hadamard_apply, Matrix.of_apply, distProj_apply, Matrix.sub_apply,
      subIndicator_apply, Set.mem_ofPred_eq]
    by_cases h : 0 < μ x ∧ 0 < μ y
    · have hden_ne : ((Real.sqrt (μ x) * Real.sqrt (μ y) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (ne_of_gt (mul_pos (Real.sqrt_pos.mpr h.1) (Real.sqrt_pos.mpr h.2)))
      simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hden_ne, mul_one]
    · simp only [h, ↓reduceIte, zero_mul, mul_zero]
  have hHopt_le : ∑ i : κ, (Hopt i ⊙ distProj μ).traceNorm ≤ distGamma2 μ B Z := by
    rw [← hPQ_val]
    refine Finset.sum_le_sum fun i _ => ?_
    let S : Set Dom := {x : Dom | 0 < μ x}
    have hPiS : (Popt i ⊙ subIndicator S).PosSemidef :=
      (hPopt i).hadamard (subIndicator_posSemidef S)
    have hQiS : (Qopt i ⊙ subIndicator S).PosSemidef :=
      (hQopt i).hadamard (subIndicator_posSemidef S)
    have hdiff : Hopt i ⊙ distProj μ =
        Popt i ⊙ subIndicator S - Qopt i ⊙ subIndicator S := by
      rw [hHopt_had i]; ext x y; simp [S, Matrix.hadamard_apply, sub_mul]
    calc (Hopt i ⊙ distProj μ).traceNorm
        ≤ ((Popt i ⊙ subIndicator S + Qopt i ⊙ subIndicator S).trace).re :=
          traceNorm_le_trace_add_of_sub hPiS hQiS hdiff
      _ ≤ ((Popt i + Qopt i).trace).re := by
          simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.hadamard_apply,
            subIndicator_apply, Complex.re_sum, Complex.add_re]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : 0 < μ x
          · simp [S, hx]
          · simp only [S, Set.mem_ofPred_eq, hx, and_self, ↓reduceIte, mul_zero, Complex.zero_re,
              add_zero]
            have hp : 0 ≤ (Popt i x x).re :=
              (Complex.nonneg_iff.mp ((hPopt i).diag_nonneg)).1
            have hq : 0 ≤ (Qopt i x x).re :=
              (Complex.nonneg_iff.mp ((hQopt i).diag_nonneg)).1
            linarith
  -- Every feasible vector factorization gives a lower bound ≥ distGamma2 μ B Z
  have hvec_ge : ∀ (d : ℕ) (u w : κ → Dom → EuclideanSpace ℂ (Fin d)),
      (∀ x y : Dom, 0 < μ x → 0 < μ y → B x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (w i y)) →
      distGamma2 μ B Z ≤
        (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) := by
    intro d u w hfeas
    rw [h1]
    refine csSup_le ⟨0, 0, isHermitian_zero, fun _ => by simp,
      by simp [hsInnerRe_def, hsInner_def]⟩ ?_
    rintro v ⟨Γ, _, hΓ_feas, rfl⟩
    let Ai : κ → Matrix Dom Dom ℂ := fun i =>
      Matrix.of fun x y =>
        inner ℂ (((Real.sqrt (μ x) : ℝ) : ℂ) • u i x) (((Real.sqrt (μ y) : ℝ) : ℂ) • w i y)
    have hB_decomp : B ⊙ distProj μ = ∑ i : κ, Z i ⊙ Ai i := by
      ext x y
      simp only [Matrix.hadamard_apply, distProj_apply, Matrix.sum_apply, Ai, Matrix.of_apply,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      by_cases h : 0 < μ x ∧ 0 < μ y
      · rw [hfeas x y h.1 h.2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      · have hzero : ((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ y) : ℝ) : ℂ) = 0 := by
          by_cases hx : 0 < μ x
          · have hy0 : μ y = 0 := le_antisymm (not_lt.mp (fun hy => h ⟨hx, hy⟩)) (hμ.1 y)
            simp [hy0]
          · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
            simp [hx0]
        have hL : B x y * (((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ y) : ℝ) : ℂ)) = 0 := by
          rw [hzero, mul_zero]
        rw [hL]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        calc Z i x y * (((Real.sqrt (μ y) : ℝ) : ℂ) * (((Real.sqrt (μ x) : ℝ) : ℂ) *
                inner ℂ (u i x) (w i y)))
            = Z i x y * ((((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ y) : ℝ) : ℂ)) *
                inner ℂ (u i x) (w i y)) := by ring
          _ = 0 := by rw [hzero, zero_mul, mul_zero]
    have htr_le : ∀ i : κ, (Ai i).traceNorm ≤
        (1 / 2 : ℝ) * ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) := fun i => by
      have h := traceNorm_le_half_sum_norm_sq (Ai i)
        (fun x => ((Real.sqrt (μ x) : ℝ) : ℂ) • u i x)
        (fun y => ((Real.sqrt (μ y) : ℝ) : ℂ) • w i y) (fun _ _ => rfl)
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hμ.1 x)]
      ring
    calc hsInnerRe Γ (B ⊙ distProj μ)
        ≤ ‖hsInner Γ (B ⊙ distProj μ)‖ := Complex.re_le_norm _
      _ = ‖∑ i : κ, hsInner (Γ ⊙ Z i) (Ai i)‖ := by
          rw [hB_decomp, hsInner_eq_sum]
          have hrew : (∑ x : Dom, ∑ y : Dom, star (Γ x y) * (∑ i : κ, Z i ⊙ Ai i) x y) =
              ∑ i : κ, hsInner (Γ ⊙ Z i) (Ai i) := by
            simp_rw [hsInner_eq_sum, Matrix.sum_apply, Matrix.hadamard_apply, Finset.mul_sum]
            conv_lhs =>
              arg 2; ext x; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => ?_
            have hZr : star (Z i x y) = Z i x y := Complex.conj_eq_iff_im.mpr (hZ_real i x y)
            rw [star_mul', hZr]; ring
          rw [hrew]
      _ ≤ ∑ i : κ, ‖hsInner (Γ ⊙ Z i) (Ai i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : κ, opNorm (Γ ⊙ Z i) * (Ai i).traceNorm :=
          Finset.sum_le_sum fun i _ => norm_hsInner_le_opNorm_mul_traceNorm _ _
      _ ≤ ∑ i : κ, 1 * (Ai i).traceNorm := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hΓ_feas i) (Ai i).traceNorm_nonneg
      _ = ∑ i : κ, (Ai i).traceNorm := by simp
      _ ≤ ∑ i : κ, (1 / 2 : ℝ) * ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => htr_le i
      _ = (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
  -- Every feasible H family gives a vector factorization of cost ≤ its trace-norm cost
  have hH_to_vec : ∀ H : κ → Matrix Dom Dom ℂ,
      (∀ x y : Dom, 0 < μ x → 0 < μ y → B x y = ∑ i : κ, Z i x y * H i x y) →
      ∃ (d : ℕ) (u w : κ → Dom → EuclideanSpace ℂ (Fin d)),
        (∀ x y : Dom, 0 < μ x → 0 < μ y →
          B x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (w i y)) ∧
        (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) ≤
          ∑ i : κ, (H i ⊙ distProj μ).traceNorm := by
    intro H hHfeas
    choose a b hab htr using fun i => exists_vec_factor_eq_traceNorm (H i ⊙ distProj μ)
    let d : ℕ := Fintype.card Dom
    let eD : Dom ≃ Fin d := Fintype.equivFin Dom
    let u : κ → Dom → EuclideanSpace ℂ (Fin d) := fun i x =>
      if 0 < μ x then
        (((Real.sqrt (μ x))⁻¹ : ℝ) : ℂ) •
          ((EuclideanSpace.equiv (Fin d) ℂ).symm fun k => (a i x).ofLp (eD.symm k))
      else 0
    let w : κ → Dom → EuclideanSpace ℂ (Fin d) := fun i y =>
      if 0 < μ y then
        (((Real.sqrt (μ y))⁻¹ : ℝ) : ℂ) •
          ((EuclideanSpace.equiv (Fin d) ℂ).symm fun k => (b i y).ofLp (eD.symm k))
      else 0
    have hinner_eD : ∀ (f g : EuclideanSpace ℂ Dom),
        inner ℂ ((EuclideanSpace.equiv (Fin d) ℂ).symm fun k => f.ofLp (eD.symm k))
          ((EuclideanSpace.equiv (Fin d) ℂ).symm fun k => g.ofLp (eD.symm k)) =
          inner ℂ f g := fun f g => by
      rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
      exact Equiv.sum_comp eD.symm (fun k => star (f.ofLp k) * g.ofLp k)
    have hnorm_eD : ∀ (f : EuclideanSpace ℂ Dom),
        ‖(EuclideanSpace.equiv (Fin d) ℂ).symm fun k => f.ofLp (eD.symm k)‖ ^ 2 = ‖f‖ ^ 2 :=
      fun f => by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp eD.symm (fun k => ‖f.ofLp k‖ ^ 2)
    refine ⟨d, u, w, ?_, ?_⟩
    · intro x y hx hy
      rw [hHfeas x y hx hy]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hfac := hab i x y
      simp only [Matrix.hadamard_apply, distProj_apply] at hfac
      simp only [u, w, hx, hy, ↓reduceIte, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hinner_eD, ← hfac]
      have hx0 : ((Real.sqrt (μ x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx))
      have hy0 : ((Real.sqrt (μ y) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hy))
      push_cast
      field_simp [hx0, hy0]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← htr i]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
      by_cases hx : 0 < μ x
      · simp only [u, w, hx, ↓reduceIte, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
          Real.sq_sqrt (hμ.1 x), hnorm_eD]
        have hx0 : μ x ≠ 0 := ne_of_gt hx
        exact le_of_eq (by field_simp [hx0])
      · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
        simp only [hx0, zero_mul]
        positivity
  obtain ⟨dopt, uopt, wopt, huw_feas, huw_le⟩ := hH_to_vec Hopt hHopt_feas
  have huw_ge : distGamma2 μ B Z ≤
      (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖uopt i x‖ ^ 2 + ‖wopt i x‖ ^ 2) :=
    hvec_ge dopt uopt wopt huw_feas
  have hHopt_eq : ∑ i : κ, (Hopt i ⊙ distProj μ).traceNorm = distGamma2 μ B Z :=
    le_antisymm hHopt_le (huw_ge.trans huw_le)
  have huw_eq : (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖uopt i x‖ ^ 2 + ‖wopt i x‖ ^ 2) =
      distGamma2 μ B Z :=
    le_antisymm (huw_le.trans hHopt_le) huw_ge
  have htr_ge : ∀ v ∈ trMinSet, distGamma2 μ B Z ≤ v := by
    rintro v ⟨H, _, hHfeas, rfl⟩
    obtain ⟨d, u, w, hfeas, hle⟩ := hH_to_vec H hHfeas
    exact (hvec_ge d u w hfeas).trans hle
  have hvec_ge_set : ∀ v ∈ vecMinSet, distGamma2 μ B Z ≤ v := by
    rintro v ⟨d, u, w, hfeas, rfl⟩
    exact hvec_ge d u w hfeas
  have h2 : distGamma2 μ B Z = sInf trMinSet := by
    refine le_antisymm (le_csInf ⟨_, Hopt, hHopt_herm, hHopt_feas, rfl⟩ htr_ge) ?_
    rw [← hHopt_eq]
    exact csInf_le ⟨distGamma2 μ B Z, htr_ge⟩ ⟨Hopt, hHopt_herm, hHopt_feas, rfl⟩
  have h3 : distGamma2 μ B Z = sInf vecMinSet := by
    refine le_antisymm (le_csInf ⟨_, dopt, uopt, wopt, huw_feas, rfl⟩ hvec_ge_set) ?_
    rw [← huw_eq]
    exact csInf_le ⟨distGamma2 μ B Z, hvec_ge_set⟩ ⟨dopt, uopt, wopt, huw_feas, rfl⟩
  exact ⟨h1, h2, h3, ⟨Hopt, hHopt_herm, hHopt_feas, hHopt_eq⟩,
    ⟨dopt, uopt, wopt, huw_feas, huw_eq⟩⟩

end EquivAvgGamma2

end Papers.arxiv_2610_06835
