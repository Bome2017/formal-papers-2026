module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.Defs

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Permanent Identities and Zero-Rotation Pushforward

Formalizes the algebraic permanent identities and root-rotation properties used in the proof of
the rotated semicircle law for Gaussian permanental roots:

* Principal-submatrix expansion of `permCharPoly A = Per(z I_N - A)` and its monicity and degree;
* Reality of coefficients of `permCharPoly A` for Hermitian `A`, and the modulus-squared identity
  `|R_N(x)|^2 = P_A(i x) P_A(-i x)` on the real axis;
* Exact `2 × 2` permanent identities for `Per(diag(i x, -i x) - q)` under coordinate reflection
  for both GUE and GOE auxiliary variables;
* Degree preservation, root rotation `roots P = (roots R_N).map rotI`, pushforward of normalized
  zero counting measures `ν_P = (m_i)_# ν_{R_N}`, and weak convergence transfer from `R_N` to `P`.

## Main declarations

* `Papers.«arxiv-2608.26038».permCharPoly_eq_sum_powerset`: principal-submatrix expansion of
  `permCharPoly A`.
* `Papers.«arxiv-2608.26038».monic_permCharPoly`,
  `Papers.«arxiv-2608.26038».natDegree_permCharPoly`,
  `Papers.«arxiv-2608.26038».permCharPoly_ne_zero`: monicity, degree `N`, and non-vanishing of
  `permCharPoly A`.
* `Papers.«arxiv-2608.26038».im_coeff_permCharPoly_eq_zero_of_isHermitian`,
  `Papers.«arxiv-2608.26038».exists_real_poly_permCharPoly_of_isHermitian`,
  `Papers.«arxiv-2608.26038».normSq_eval_rotatedPoly_ofReal`: real coefficients of `permCharPoly A`
  for Hermitian `A` and the rotated-polynomial identity on `ℝ`.
* `Papers.«arxiv-2608.26038».permanent_fin_two`,
  `Papers.«arxiv-2608.26038».per_diag_sub_herm2OfCoords`,
  `Papers.«arxiv-2608.26038».per_diag_ix_sub_reflected_gue`,
  `Papers.«arxiv-2608.26038».per_diag_ix_sub_reflected_goe`,
  `Papers.«arxiv-2608.26038».trace_reflected_herm2OfCoords_sq`: `2 × 2` permanent and trace
  identities for the GUE and GOE auxiliary coordinates.
* `Papers.«arxiv-2608.26038».monic_rotatedPoly`, `Papers.«arxiv-2608.26038».natDegree_rotatedPoly`,
  `Papers.«arxiv-2608.26038».roots_eq_map_rotI_of_rotatedPoly`,
  `Papers.«arxiv-2608.26038».coe_normZeroCountingMeasure_eq_map_rotI`,
  `Papers.«arxiv-2608.26038».tendsto_normZeroCountingMeasure_of_rotatedPoly`: root rotation and
  weak convergence pushforward under multiplication by `i`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 2 (`\label{eq:principal-expansion}`): `permCharPoly_eq_sum_powerset`,
  `monic_permCharPoly`, `natDegree_permCharPoly`, `permCharPoly_ne_zero`.
* Section 2 (`\label{lem:real-coefficients}`): `im_coeff_permCharPoly_eq_zero_of_isHermitian`,
  `exists_real_poly_permCharPoly_of_isHermitian`, `normSq_eval_rotatedPoly_ofReal`.
* Section 3 (unlabelled display identities on lines 518–542 and 596–600): `permanent_fin_two`,
  `per_diag_sub_herm2OfCoords`, `per_diag_ix_sub_reflected_gue`, `per_diag_ix_sub_reflected_goe`,
  `trace_reflected_herm2OfCoords_sq`.
* Section 5 (unlabelled display equations on lines 1174–1187): `monic_rotatedPoly`,
  `natDegree_rotatedPoly`, `roots_eq_map_rotI_of_rotatedPoly`,
  `coe_normZeroCountingMeasure_eq_map_rotI`, `tendsto_normZeroCountingMeasure_of_rotatedPoly`.

-/

public section

noncomputable section

open Complex Matrix MeasureTheory Polynomial Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2608_26038

/-! ### Principal-submatrix expansion of `permCharPoly` -/

private lemma prod_ite_X_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    (∏ i ∈ Finset.univ \ S, (if σ i = i then (Polynomial.X : Polynomial ℂ) else 0)) =
      if ∀ i ∉ S, σ i = i then Polynomial.X ^ (N - S.card) else 0 := by
  classical
  split_ifs with hfix
  · have hcongr :
        (∏ i ∈ Finset.univ \ S, (if σ i = i then (Polynomial.X : Polynomial ℂ) else 0)) =
          ∏ _i ∈ Finset.univ \ S, (Polynomial.X : Polynomial ℂ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      simp [hfix i hi]
    rw [hcongr, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  · push Not at hfix
    obtain ⟨i₀, hi₀S, hi₀σ⟩ := hfix
    refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀S⟩) ?_
    simp [hi₀σ]

private lemma sum_perm_fix_outside_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) :
    (∑ σ : Equiv.Perm (Fin N),
      (if ∀ i ∉ S, σ i = i then (∏ i ∈ S, A (σ i) i) else 0)) =
      Matrix.permanent (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) := by
  classical
  rw [← Finset.sum_filter, Matrix.permanent]
  refine (Finset.sum_bij
    (fun (τ : Equiv.Perm S) _ ↦ Equiv.Perm.ofSubtype τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i hi ↦ Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩)
    ?_ ?_ ?_).symm
  · intro τ₁ _ τ₂ _ h
    apply Equiv.Perm.ext
    rintro ⟨i, hi⟩
    exact Subtype.ext
      (by simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hi] using DFunLike.congr_fun h i)
  · intro σ hσ
    have hfix : ∀ i ∉ S, σ i = i := (Finset.mem_filter.mp hσ).2
    have hmem : ∀ x : S, σ x.1 ∈ S := by
      intro x
      by_contra hxS
      have h1 : σ (σ x.1) = σ x.1 := hfix (σ x.1) hxS
      rw [σ.injective h1] at hxS
      exact hxS x.2
    let τ : Equiv.Perm S :=
      { toFun := fun x ↦ ⟨σ x.1, hmem x⟩
        invFun := fun x ↦ ⟨σ.symm x.1, by
          by_contra hxS
          have h1 := hfix (σ.symm x.1) hxS
          rw [Equiv.apply_symm_apply] at h1
          exact hxS (h1 ▸ x.2)⟩
        left_inv := fun x ↦ Subtype.ext (Equiv.symm_apply_apply σ x.1)
        right_inv := fun x ↦ Subtype.ext (Equiv.apply_symm_apply σ x.1) }
    refine ⟨τ, Finset.mem_univ τ, ?_⟩
    ext i
    by_cases hi : i ∈ S
    · simp [τ, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hfix i hi]
  · intro τ _
    rw [← Finset.prod_coe_sort S (fun i ↦ A (Equiv.Perm.ofSubtype τ i) i)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp [Equiv.Perm.ofSubtype_apply_of_mem τ x.2]

/-- Principal-submatrix expansion of the permanental characteristic polynomial:
`Per(z I_N - A) = ∑_{S ⊆ Fin N} (-1)^{|S|} Per(A[S]) z^{N - |S|}`. -/
theorem permCharPoly_eq_sum_powerset {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    permCharPoly A = ∑ S : Finset (Fin N),
      Polynomial.C ((-1 : ℂ) ^ S.card *
        Matrix.permanent (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))) *
      Polynomial.X ^ (N - S.card) := by
  classical
  rw [permCharPoly_def, Matrix.permanent]
  have hswap :
      (∑ σ : Equiv.Perm (Fin N), ∑ S : Finset (Fin N),
        (if ∀ i ∉ S, σ i = i then
          Polynomial.C ((-1 : ℂ) ^ S.card * ∏ i ∈ S, A (σ i) i) *
            Polynomial.X ^ (N - S.card)
        else 0)) =
      ∑ S : Finset (Fin N),
        Polynomial.C ((-1 : ℂ) ^ S.card *
          Matrix.permanent (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))) *
        Polynomial.X ^ (N - S.card) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        (if ∀ i ∉ S, σ i = i then
          Polynomial.C ((-1 : ℂ) ^ S.card * ∏ i ∈ S, A (σ i) i) * Polynomial.X ^ (N - S.card)
        else 0) =
        Polynomial.C ((-1 : ℂ) ^ S.card *
          (if ∀ i ∉ S, σ i = i then ∏ i ∈ S, A (σ i) i else 0)) *
          Polynomial.X ^ (N - S.card) := by
      intro σ
      split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← sum_perm_fix_outside_eq A S]
  rw [← hswap]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  trans (∏ i : Fin N, (Polynomial.C (-A (σ i) i) + (if σ i = i then Polynomial.X else 0)))
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : σ i = i <;> simp [Matrix.scalar_apply, hi, sub_eq_add_neg, add_comm]
  rw [Finset.prod_add, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_ite_X_eq]
  have hprodC : (∏ i ∈ S, Polynomial.C (-A (σ i) i)) =
      Polynomial.C ((-1 : ℂ) ^ S.card * ∏ i ∈ S, A (σ i) i) := by
    rw [← map_prod]
    congr 1
    clear ‹S ∈ Finset.univ.powerset›
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', ih]
      ring
  rw [hprodC]
  split_ifs <;> ring

private lemma permCharPoly_eq_X_pow_add_rem {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∃ R : Polynomial ℂ, permCharPoly A = Polynomial.X ^ N + R ∧ R.degree < (N : WithBot ℕ) := by
  classical
  refine ⟨∑ S ∈ Finset.univ.erase (∅ : Finset (Fin N)),
      Polynomial.C ((-1 : ℂ) ^ S.card *
        Matrix.permanent (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))) *
      Polynomial.X ^ (N - S.card), ?_, ?_⟩
  · rw [permCharPoly_eq_sum_powerset,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin N)))]
    simp [Matrix.permanent_isEmpty]
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun S hS ↦ ?_
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    have hle : S.card ≤ N := by simpa using S.card_le_univ
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos)

/-- `permCharPoly A` is monic for every `N × N` complex matrix `A`. -/
theorem monic_permCharPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (permCharPoly A).Monic := by
  obtain ⟨R, hR_eq, hR_deg⟩ := permCharPoly_eq_X_pow_add_rem A
  rw [hR_eq]
  refine (Polynomial.monic_X_pow N).add_of_left ?_
  rwa [Polynomial.degree_X_pow]

/-- `permCharPoly A` has natural degree `N`. -/
theorem natDegree_permCharPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (permCharPoly A).natDegree = N := by
  obtain ⟨R, hR_eq, hR_deg⟩ := permCharPoly_eq_X_pow_add_rem A
  rw [hR_eq, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

/-- `permCharPoly A` is nonzero for every `N × N` complex matrix `A`. -/
theorem permCharPoly_ne_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    permCharPoly A ≠ 0 :=
  (monic_permCharPoly A).ne_zero

/-! ### Real coefficients for Hermitian matrices and rotated-polynomial identity -/

private lemma im_permanent_eq_zero_of_isHermitian {n : Type*} [DecidableEq n] [Fintype n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    (Matrix.permanent B).im = 0 := by
  have hconj : star (Matrix.permanent B) = Matrix.permanent B := by
    calc
      star (Matrix.permanent B)
        = ∑ σ : Equiv.Perm n, ∏ i : n, star (B (σ i) i) := by simp [Matrix.permanent]
      _ = Matrix.permanent (Bᴴ)ᵀ := by simp [Matrix.permanent, Matrix.conjTranspose_apply]
      _ = Matrix.permanent Bᵀ := by rw [hB]
      _ = Matrix.permanent B := Matrix.permanent_transpose B
  exact Complex.conj_eq_iff_im.mp hconj

/-- If `A` is Hermitian, then every coefficient of `permCharPoly A` has zero imaginary part. -/
theorem im_coeff_permCharPoly_eq_zero_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (k : ℕ) :
    ((permCharPoly A).coeff k).im = 0 := by
  rw [permCharPoly_eq_sum_powerset, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Complex.im_sum, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  split_ifs with hk
  · have hsub : (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)).IsHermitian :=
      hA.submatrix (fun i : S ↦ i.1)
    have him : (Matrix.permanent (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))).im = 0 :=
      im_permanent_eq_zero_of_isHermitian hsub
    have hsign : ((-1 : ℂ) ^ S.card).im = 0 := by
      have hcast : (((-1 : ℝ) ^ S.card : ℝ) : ℂ) = (-1 : ℂ) ^ S.card := by push_cast; rfl
      rw [← hcast, Complex.ofReal_im]
    simp [Complex.mul_im, him, hsign]
  · simp

/-- If `A` is Hermitian, `permCharPoly A` is the image of a real polynomial `Q : ℝ[X]`. -/
theorem exists_real_poly_permCharPoly_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    ∃ Q : ℝ[X], Q.map (algebraMap ℝ ℂ) = permCharPoly A := by
  let Q : ℝ[X] := ∑ k ∈ Finset.range ((permCharPoly A).natDegree + 1),
    Polynomial.monomial k ((permCharPoly A).coeff k).re
  refine ⟨Q, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Complex.coe_algebraMap]
  by_cases hk : k < (permCharPoly A).natDegree + 1
  · have hQ : Q.coeff k = ((permCharPoly A).coeff k).re := by
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single k
        (fun b _ hb ↦ by
          rw [Finsupp.single_apply]
          split_ifs with h
          · exact absurd h hb
          · rfl)
        (fun hmem ↦ (hmem (Finset.mem_range.mpr hk)).elim)]
      simp
    rw [hQ]
    exact Complex.ext rfl (im_coeff_permCharPoly_eq_zero_of_isHermitian hA k).symm
  · have hQ : Q.coeff k = 0 := by
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finsupp.single_apply]
      split_ifs with h
      · exact (hk (Finset.mem_range.mp (by subst h; exact hb))).elim
      · rfl
    rw [hQ, Complex.ofReal_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp hk)]

/-- For Hermitian `A` and `x : ℝ`, `‖R_N(x)‖^2 = P_A(i x) P_A(-i x)`. -/
theorem normSq_eval_rotatedPoly_ofReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) :
    (‖(rotatedPoly N (permCharPoly A)).eval (x : ℂ)‖ ^ 2 : ℂ) =
      (permCharPoly A).eval (Complex.I * x) * (permCharPoly A).eval (-Complex.I * x) := by
  obtain ⟨Q, hQ⟩ := exists_real_poly_permCharPoly_of_isHermitian hA
  have hnorm : (‖(rotatedPoly N (permCharPoly A)).eval (x : ℂ)‖ ^ 2 : ℂ) =
      (rotatedPoly N (permCharPoly A)).eval (x : ℂ) *
        star ((rotatedPoly N (permCharPoly A)).eval (x : ℂ)) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, ← Complex.mul_conj]
  have hconjP :
      star ((permCharPoly A).eval (Complex.I * (x : ℂ))) =
        (permCharPoly A).eval (-Complex.I * (x : ℂ)) := by
    rw [← hQ, Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap,
      Complex.star_def, ← Polynomial.aeval_conj]
    congr 1
    simp [mul_comm]
  have hconjI : Complex.I ^ (-(N : ℤ)) * star (Complex.I ^ (-(N : ℤ))) = 1 := by
    have hstarI : star (Complex.I ^ (-(N : ℤ))) = Complex.I ^ (N : ℤ) := by
      rw [star_zpow₀, Complex.star_def, Complex.conj_I, ← Complex.inv_I, _root_.inv_zpow,
        ← _root_.zpow_neg, neg_neg]
    rw [hstarI, ← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]
  rw [hnorm, eval_rotatedPoly, star_mul, hconjP]
  calc
    (Complex.I ^ (-(N : ℤ)) * (permCharPoly A).eval (Complex.I * (x : ℂ))) *
        ((permCharPoly A).eval (-Complex.I * (x : ℂ)) * star (Complex.I ^ (-(N : ℤ))))
      = (Complex.I ^ (-(N : ℤ)) * star (Complex.I ^ (-(N : ℤ)))) *
          ((permCharPoly A).eval (Complex.I * (x : ℂ)) *
            (permCharPoly A).eval (-Complex.I * (x : ℂ))) := by ring
    _ = (permCharPoly A).eval (Complex.I * (x : ℂ)) *
          (permCharPoly A).eval (-Complex.I * (x : ℂ)) := by rw [hconjI, one_mul]

/-! ### `2 × 2` permanent identities -/

/-- Explicit `2 × 2` permanent formula `Per M = M_{0,0} M_{1,1} + M_{0,1} M_{1,0}`. -/
theorem permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.permanent M = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨σ 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, σ 1 = b := ⟨σ 1, rfl⟩
    fin_cases a <;> fin_cases b
    · exfalso; exact zero_ne_one (σ.injective (ha.trans hb.symm))
    · left; ext i; fin_cases i <;> simp [ha, hb]
    · right; ext i; fin_cases i <;> simp [ha, hb]
    · exfalso; exact zero_ne_one (σ.injective (ha.trans hb.symm))
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  rw [Matrix.permanent, huniv, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Expansion of `Per(diag(μ₁, μ₂) - herm2OfCoords p)`. -/
theorem per_diag_sub_herm2OfCoords (μ₁ μ₂ : ℂ) (p : ℝ × ℝ × ℝ × ℝ) :
    Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - herm2OfCoords p) =
      (μ₁ - p.1) * (μ₂ - p.2.1) + ((p.2.2.1 ^ 2 + p.2.2.2 ^ 2 : ℝ) : ℂ) := by
  rw [permanent_fin_two]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ zero_ne_one,
    Matrix.diagonal_apply_ne _ one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    herm2OfCoords_zero_zero, herm2OfCoords_one_one, herm2OfCoords_zero_one,
    herm2OfCoords_one_zero]
  push_cast
  calc
    (μ₁ - (p.1 : ℂ)) * (μ₂ - (p.2.1 : ℂ)) +
        (0 - ((p.2.2.1 : ℂ) + Complex.I * (p.2.2.2 : ℂ))) *
          (0 - ((p.2.2.1 : ℂ) - Complex.I * (p.2.2.2 : ℂ)))
      = (μ₁ - (p.1 : ℂ)) * (μ₂ - (p.2.1 : ℂ)) +
          ((p.2.2.1 : ℂ) ^ 2 - Complex.I ^ 2 * (p.2.2.2 : ℂ) ^ 2) := by ring
    _ = (μ₁ - (p.1 : ℂ)) * (μ₂ - (p.2.1 : ℂ)) +
          ((p.2.2.1 : ℂ) ^ 2 + (p.2.2.2 : ℂ) ^ 2) := by rw [Complex.I_sq]; ring

/-- GUE `2 × 2` reflected permanent factorization
`Per(diag(i x, -i x) - herm2OfCoords (-q₁₁, q₂₂, u, ω)) = (x - i(s + r))(x - i(s - r))`. -/
theorem per_diag_ix_sub_reflected_gue (x : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    let s := (p.1 + p.2.1) / 2
    let v := (p.1 - p.2.1) / 2
    let r := Real.sqrt (v ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2)
    Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
      herm2OfCoords (-p.1, p.2.1, p.2.2.1, p.2.2.2)) =
      ((x : ℂ) - Complex.I * (s + r)) * ((x : ℂ) - Complex.I * (s - r)) := by
  intro s v r
  rw [per_diag_sub_herm2OfCoords]
  have hr2 : (r : ℂ) ^ 2 =
      (((p.1 : ℂ) - (p.2.1 : ℂ)) / 2) ^ 2 + (p.2.2.1 : ℂ) ^ 2 + (p.2.2.2 : ℂ) ^ 2 := by
    have hreal : r ^ 2 = ((p.1 - p.2.1) / 2) ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    exact_mod_cast hreal
  dsimp only [s]
  push_cast
  calc
    (Complex.I * (x : ℂ) - -(p.1 : ℂ)) * (-Complex.I * (x : ℂ) - (p.2.1 : ℂ)) +
        ((p.2.2.1 : ℂ) ^ 2 + (p.2.2.2 : ℂ) ^ 2)
      = (x : ℂ) ^ 2 - Complex.I * (x : ℂ) * ((p.1 : ℂ) + (p.2.1 : ℂ)) +
          Complex.I ^ 2 * ((((p.1 : ℂ) + (p.2.1 : ℂ)) / 2) ^ 2 - (r : ℂ) ^ 2) := by
        rw [hr2]; ring_nf; rw [Complex.I_sq]; ring
    _ = ((x : ℂ) - Complex.I * (((p.1 : ℂ) + (p.2.1 : ℂ)) / 2 + (r : ℂ))) *
          ((x : ℂ) - Complex.I * (((p.1 : ℂ) + (p.2.1 : ℂ)) / 2 - (r : ℂ))) := by ring

/-- GOE `2 × 2` reflected permanent factorization
`Per(diag(i x, -i x) - herm2OfCoords (-q₁₁, q₂₂, u, ω)) + |η|^2 = (x - i(s + r))(x - i(s - r))`. -/
theorem per_diag_ix_sub_reflected_goe (x : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (η : ℂ) :
    let s := (p.1 + p.2.1) / 2
    let v := (p.1 - p.2.1) / 2
    let r := Real.sqrt (v ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 + η.re ^ 2 + η.im ^ 2)
    Matrix.permanent (Matrix.diagonal ![Complex.I * x, -Complex.I * x] -
      herm2OfCoords (-p.1, p.2.1, p.2.2.1, p.2.2.2)) + (Complex.normSq η : ℂ) =
      ((x : ℂ) - Complex.I * (s + r)) * ((x : ℂ) - Complex.I * (s - r)) := by
  intro s v r
  rw [per_diag_sub_herm2OfCoords, Complex.normSq_apply]
  have hr2 : (r : ℂ) ^ 2 =
      (((p.1 : ℂ) - (p.2.1 : ℂ)) / 2) ^ 2 + (p.2.2.1 : ℂ) ^ 2 + (p.2.2.2 : ℂ) ^ 2 +
        (η.re : ℂ) ^ 2 + (η.im : ℂ) ^ 2 := by
    have hreal : r ^ 2 =
        ((p.1 - p.2.1) / 2) ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 + η.re ^ 2 + η.im ^ 2 :=
      Real.sq_sqrt (by positivity)
    exact_mod_cast hreal
  dsimp only [s]
  push_cast
  calc
    (Complex.I * (x : ℂ) - -(p.1 : ℂ)) * (-Complex.I * (x : ℂ) - (p.2.1 : ℂ)) +
        ((p.2.2.1 : ℂ) ^ 2 + (p.2.2.2 : ℂ) ^ 2) +
        ((η.re : ℂ) * (η.re : ℂ) + (η.im : ℂ) * (η.im : ℂ))
      = (x : ℂ) ^ 2 - Complex.I * (x : ℂ) * ((p.1 : ℂ) + (p.2.1 : ℂ)) +
          Complex.I ^ 2 * ((((p.1 : ℂ) + (p.2.1 : ℂ)) / 2) ^ 2 - (r : ℂ) ^ 2) := by
        rw [hr2]; ring_nf; rw [Complex.I_sq]; ring
    _ = ((x : ℂ) - Complex.I * (((p.1 : ℂ) + (p.2.1 : ℂ)) / 2 + (r : ℂ))) *
          ((x : ℂ) - Complex.I * (((p.1 : ℂ) + (p.2.1 : ℂ)) / 2 - (r : ℂ))) := by ring

/-- Trace of the square of the reflected `2 × 2` Hermitian matrix `q`: `Tr(q^2) = 2(s^2 + r^2)`. -/
theorem trace_reflected_herm2OfCoords_sq (p : ℝ × ℝ × ℝ × ℝ) :
    let s := (p.1 + p.2.1) / 2
    let v := (p.1 - p.2.1) / 2
    let r := Real.sqrt (v ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2)
    let q := herm2OfCoords (-p.1, p.2.1, p.2.2.1, p.2.2.2)
    Matrix.trace (q * q) = ((2 * (s ^ 2 + r ^ 2) : ℝ) : ℂ) := by
  intro s v r q
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [q, herm2OfCoords_zero_zero, herm2OfCoords_one_one, herm2OfCoords_zero_one,
    herm2OfCoords_one_zero]
  have hr2 : r ^ 2 = v ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [hr2]
  dsimp only [s, v]
  push_cast
  calc
    (-(p.1 : ℂ) * -(p.1 : ℂ) +
        ((p.2.2.1 : ℂ) + Complex.I * (p.2.2.2 : ℂ)) *
          ((p.2.2.1 : ℂ) - Complex.I * (p.2.2.2 : ℂ))) +
      (((p.2.2.1 : ℂ) - Complex.I * (p.2.2.2 : ℂ)) *
          ((p.2.2.1 : ℂ) + Complex.I * (p.2.2.2 : ℂ)) +
        (p.2.1 : ℂ) * (p.2.1 : ℂ))
      = (p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2 + 2 * (p.2.2.1 : ℂ) ^ 2 -
          2 * Complex.I ^ 2 * (p.2.2.2 : ℂ) ^ 2 := by ring
    _ = 2 * ((((p.1 : ℂ) + (p.2.1 : ℂ)) / 2) ^ 2 +
          ((((p.1 : ℂ) - (p.2.1 : ℂ)) / 2) ^ 2 + (p.2.2.1 : ℂ) ^ 2 + (p.2.2.2 : ℂ) ^ 2)) := by
        rw [Complex.I_sq]; ring

/-! ### Degree, roots, and zero-counting pushforward of `rotatedPoly` -/

private lemma rotatedPoly_eq_C_mul_comp (N : ℕ) (P : Polynomial ℂ) :
    rotatedPoly N P =
      Polynomial.C (Complex.I ^ (-(N : ℤ))) * P.comp (Polynomial.C Complex.I * Polynomial.X) :=
  Polynomial.funext fun z ↦ by simp [eval_rotatedPoly]

private lemma natDegree_C_I_mul_X : (Polynomial.C Complex.I * Polynomial.X).natDegree = 1 := by
  rw [Polynomial.natDegree_C_mul Complex.I_ne_zero, Polynomial.natDegree_X]

private lemma leadingCoeff_C_I_mul_X :
    (Polynomial.C Complex.I * Polynomial.X).leadingCoeff = Complex.I := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]

/-- If `P` is monic of degree `N`, then `rotatedPoly N P` is monic. -/
theorem monic_rotatedPoly {N : ℕ} {P : Polynomial ℂ} (hP : P.Monic) (hdeg : P.natDegree = N) :
    (rotatedPoly N P).Monic := by
  rw [Polynomial.Monic, rotatedPoly_eq_C_mul_comp, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_comp (by rw [natDegree_C_I_mul_X]; exact one_ne_zero),
    hP.leadingCoeff, one_mul, leadingCoeff_C_I_mul_X, hdeg, ← zpow_natCast,
    ← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]

/-- If `P` has natural degree `N`, then `rotatedPoly N P` has natural degree `N`. -/
theorem natDegree_rotatedPoly {N : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree = N) :
    (rotatedPoly N P).natDegree = N := by
  rw [rotatedPoly_eq_C_mul_comp, Polynomial.natDegree_C_mul (zpow_ne_zero _ Complex.I_ne_zero),
    Polynomial.natDegree_comp, hdeg, natDegree_C_I_mul_X, mul_one]

private lemma multiset_prod_neg_I_sub (z : ℂ) (s : Multiset ℂ) :
    (s.map fun a ↦ -Complex.I * z - a).prod =
      (-Complex.I) ^ s.card * (s.map fun a ↦ z - Complex.I * a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
    have hlin : -Complex.I * z - a = -Complex.I * (z - Complex.I * a) := by
      calc
        -Complex.I * z - a = -Complex.I * z + Complex.I * Complex.I * a := by
          rw [Complex.I_mul_I]; ring
        _ = -Complex.I * (z - Complex.I * a) := by ring
    rw [hlin]
    ring

/-- The multiset of roots of `P` is the image under `rotI` of the roots of `rotatedPoly N P`. -/
theorem roots_eq_map_rotI_of_rotatedPoly {N : ℕ} {P : Polynomial ℂ}
    (hdeg : P.natDegree = N) (hP : P ≠ 0) :
    P.roots = (rotatedPoly N P).roots.map rotI := by
  have hcard : (rotatedPoly N P).roots.card = N :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (rotatedPoly N P))).trans
      (natDegree_rotatedPoly hdeg)
  have hR_ne : rotatedPoly N P ≠ 0 := by
    rw [rotatedPoly_eq_C_mul_comp]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr (zpow_ne_zero _ Complex.I_ne_zero)) ?_
    intro hcomp
    rcases Polynomial.comp_eq_zero_iff.mp hcomp with rfl | ⟨_, hq0⟩
    · exact hP rfl
    · have hdeg1 := natDegree_C_I_mul_X
      rw [hq0, Polynomial.natDegree_C] at hdeg1
      exact zero_ne_one hdeg1
  have hprodR : rotatedPoly N P =
      Polynomial.C (rotatedPoly N P).leadingCoeff *
        ((rotatedPoly N P).roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits (rotatedPoly N P)).eq_prod_roots
  have hP_eq : P =
      Polynomial.C (Complex.I ^ (N : ℤ) * (rotatedPoly N P).leadingCoeff * (-Complex.I) ^ N) *
      (((rotatedPoly N P).roots.map rotI).map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
    apply Polynomial.funext
    intro z
    have hevalR := congrArg (fun Q : Polynomial ℂ ↦ Q.eval (-Complex.I * z)) hprodR
    simp only [eval_rotatedPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, rotI_apply] at hevalR ⊢
    have hmulI : Complex.I * (-Complex.I * z) = z := by
      calc
        Complex.I * (-Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
        _ = z := by rw [Complex.I_mul_I]; ring
    rw [hmulI] at hevalR
    calc
      P.eval z
        = Complex.I ^ (N : ℤ) * (Complex.I ^ (-(N : ℤ)) * P.eval z) := by
            rw [← mul_assoc, ← zpow_add₀ Complex.I_ne_zero, add_neg_cancel, zpow_zero, one_mul]
      _ = Complex.I ^ (N : ℤ) * ((rotatedPoly N P).leadingCoeff *
            ((rotatedPoly N P).roots.map fun a ↦ -Complex.I * z - a).prod) := by rw [hevalR]
      _ = Complex.I ^ (N : ℤ) * (rotatedPoly N P).leadingCoeff * (-Complex.I) ^ N *
            ((rotatedPoly N P).roots.map fun a ↦ z - Complex.I * a).prod := by
            rw [multiset_prod_neg_I_sub, hcard]; ring
  have hc_ne : Complex.I ^ (N : ℤ) * (rotatedPoly N P).leadingCoeff * (-Complex.I) ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero)
      (Polynomial.leadingCoeff_ne_zero.mpr hR_ne))
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
  conv_lhs => rw [hP_eq]
  rw [Polynomial.roots_C_mul _ hc_ne, Polynomial.roots_multiset_prod_X_sub_C]

/-- The normalized zero counting measure of `P` is the pushforward along `rotI` of that of
`rotatedPoly N P`. -/
theorem coe_normZeroCountingMeasure_eq_map_rotI {N : ℕ} {P : Polynomial ℂ}
    (hdegN : P.natDegree = N) (hdeg : 0 < P.natDegree) (hdegR : 0 < (rotatedPoly N P).natDegree) :
    (normZeroCountingMeasure P hdeg : Measure ℂ) =
      (normZeroCountingMeasure (rotatedPoly N P) hdegR : Measure ℂ).map rotI := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hzero : zeroCountingMeasure P = (zeroCountingMeasure (rotatedPoly N P)).map rotI := by
    rw [zeroCountingMeasure_def, zeroCountingMeasure_def,
      roots_eq_map_rotI_of_rotatedPoly hdegN hP_ne]
    induction (rotatedPoly N P).roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Measure.map_add _ _ measurable_rotI,
        Measure.map_dirac a, ih]
  rw [coe_normZeroCountingMeasure, coe_normZeroCountingMeasure, hzero,
    natDegree_rotatedPoly hdegN, hdegN, Measure.map_smul]
  exact measurable_rotI.aemeasurable

/-- Weak convergence of `normZeroCountingMeasure (rotatedPoly (N + 1) (P (N + 1)))` to the
real-embedded semicircle law implies weak convergence of `normZeroCountingMeasure (P (N + 1))`
to `rotatedSemicircle`. -/
theorem tendsto_normZeroCountingMeasure_of_rotatedPoly
    {P : ℕ → Polynomial ℂ}
    (hdeg : ∀ N : ℕ, (P (N + 1)).natDegree = N + 1)
    (htendsto : Filter.Tendsto
      (fun N : ℕ ↦ normZeroCountingMeasure (rotatedPoly (N + 1) (P (N + 1)))
        (by rw [natDegree_rotatedPoly (hdeg N)]; exact Nat.succ_pos N))
      Filter.atTop
      (nhds ⟨(stdSemicircle : Measure ℝ).map Complex.ofReal, inferInstance⟩)) :
    Filter.Tendsto
      (fun N : ℕ ↦ normZeroCountingMeasure (P (N + 1))
        (by rw [hdeg N]; exact Nat.succ_pos N))
      Filter.atTop (nhds rotatedSemicircle) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htendsto continuous_rotI
  have hseq :
      (fun N : ℕ ↦
        (normZeroCountingMeasure (rotatedPoly (N + 1) (P (N + 1)))
          (by rw [natDegree_rotatedPoly (hdeg N)]; exact Nat.succ_pos N)).map rotI) =
      (fun N : ℕ ↦ normZeroCountingMeasure (P (N + 1))
        (by rw [hdeg N]; exact Nat.succ_pos N)) := by
    ext N : 1
    apply ProbabilityMeasure.toMeasure_injective
    exact (coe_normZeroCountingMeasure_eq_map_rotI (hdeg N)
      (by rw [hdeg N]; exact Nat.succ_pos N)
      (by rw [natDegree_rotatedPoly (hdeg N)]; exact Nat.succ_pos N)).symm
  let μ₀ : ProbabilityMeasure ℂ := ⟨(stdSemicircle : Measure ℝ).map Complex.ofReal, inferInstance⟩
  have hlim : ProbabilityMeasure.map μ₀ rotI = rotatedSemicircle := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk, coe_rotatedSemicircle,
      Measure.map_map measurable_rotI Complex.continuous_ofReal.measurable]
    rfl
  rwa [hseq, hlim] at hmap

end Papers.arxiv_2608_26038
