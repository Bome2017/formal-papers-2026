module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omatharv Bharat Vaidya, Ashwin Vinod,
   Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho, "ExpertMuon-Compass:
   Alignment-Guided Step Sizes for Mixture-of-Experts Training", arXiv:2610.04140 (v1),
   https://arxiv.org/abs/2610.04140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04140.ScalarFactors

/-!
# Perturbation Bounds for the Radial Map, Compass Updates, and Cosines

This module establishes the Lipschitz and norm-contraction estimates for the scalar radius map,
proves the main step perturbation bound (`thm:cth-stability`) for ExpertMuon-Compass updates, and
bounds alignment score discrepancies in terms of direction and gradient perturbations.

## Main declarations

* `frobenius_norm_diagonal_mul_le`, `radiusMap_norm_le`, `lem_cth_radial`: row-weighted Frobenius
  bound, non-expansiveness, and Lipschitz continuity of the radial map (`lem:cth-radial`).
* `compassUpdate_eq_smul_radiusMap`, `compassUpdate_mean_sub_le`, `thm_cth_stability`,
  `thm_cth_stability_shapeFactor`: main update perturbation theorem (`thm:cth-stability`).
* `abs_smoothedCosine_sub_le`, `abs_posPart_smoothedCosine_sub_le`, `lem_cth_cosine`,
  `abs_expertScore_sub_le`, `abs_rowScore_sub_le`: cosine and alignment score perturbation bounds
  (`lem:cth-cosine` and gradient-to-score bounds).

## Source correspondence

Formalizes `arXiv:2610.04140v1`:
* `theory_main.tex`: Theorem `thm:cth-stability` (`eq:cth-stability`).
* `theory_supplement.tex`: Lemma `lem:cth-radial` (`eq:cth-phi-norm`, `eq:cth-phi-lip`,
  `eq:cth-rows`), Proof of Theorem `thm:cth-stability` (`eq:cth-thm-split`), and Lemma
  `lem:cth-cosine` (`eq:cth-cosine-lip`) with matrix/row score perturbation consequences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04140

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Radial Map Contraction and Lipschitz Continuity (`lem:cth-radial`) -/

section RadialMap

private noncomputable def normalizedDir {m n : ℕ} (τ : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  if X = 0 then 0 else (1 / max ‖X‖ τ) • X

private lemma radiusMap_eq_smul_normalizedDir {m n : ℕ} (τ : ℝ) (h : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    radiusMap τ h X = ‖Matrix.diagonal h * X‖ • normalizedDir τ X := by
  rw [radiusMap_def, normalizedDir]
  by_cases hX : X = 0
  · simp [hX]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ (hX h').elim),
      ite_eq_right_iff.mpr (fun h' ↦ (hX h').elim), smul_smul, one_div, div_eq_mul_inv]

private lemma norm_normalizedDir_le_one {m n : ℕ} (τ : ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : ‖normalizedDir τ X‖ ≤ 1 := by
  rw [normalizedDir]
  split_ifs with hX
  · simp
  · have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hd : 0 < max ‖X‖ τ := lt_max_of_lt_left hXpos
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le), one_div_mul_eq_div,
      div_le_one hd]
    exact le_max_left _ _

/-- Row-weighted Frobenius norm bound `‖diag(k) X‖_F ≤ ‖k‖_∞ ‖X‖_F` (`eq:cth-rows`). -/
theorem frobenius_norm_diagonal_mul_le {m n : ℕ} (k : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.diagonal k * X‖ ≤ ‖k‖ * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg k) (norm_nonneg X))).mp ?_
  rw [frobenius_norm_diagonal_mul, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow,
    ← sum_norm_sq_rowVec_eq_frobenius_sq X, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hk : |k r| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k r
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hk 2

/-- Norm contraction `‖Φ_{τ,h}(X)‖_F ≤ ‖X‖_F` for `h ∈ [0, 1]^m` (`eq:cth-phi-norm`). -/
theorem radiusMap_norm_le {m n : ℕ} (τ : ℝ) {h : Fin m → ℝ}
    (hh : ∀ r, h r ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖radiusMap τ h X‖ ≤ ‖X‖ := by
  have hhnorm : ‖h‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ by
    simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [(hh r).1], (hh r).2⟩
  rw [radiusMap_eq_smul_normalizedDir, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖Matrix.diagonal h * X‖ * ‖normalizedDir τ X‖
      ≤ ‖Matrix.diagonal h * X‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_normalizedDir_le_one τ X) (norm_nonneg _)
    _ = ‖Matrix.diagonal h * X‖ := mul_one _
    _ ≤ ‖h‖ * ‖X‖ := frobenius_norm_diagonal_mul_le h X
    _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right hhnorm (norm_nonneg X)
    _ = ‖X‖ := one_mul _

private lemma radiusMap_sub_same_X_le {m n : ℕ} (τ : ℝ)
    (h h' : Fin m → ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    ‖radiusMap τ h Y - radiusMap τ h' Y‖ ≤ ‖Y‖ * ‖h - h'‖ := by
  rw [radiusMap_eq_smul_normalizedDir, radiusMap_eq_smul_normalizedDir, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have hdiff : Matrix.diagonal h * Y - Matrix.diagonal h' * Y = Matrix.diagonal (h - h') * Y := by
    ext i j; simp [Matrix.diagonal_mul, sub_mul]
  have hu : |‖Matrix.diagonal h * Y‖ - ‖Matrix.diagonal h' * Y‖| ≤ ‖h - h'‖ * ‖Y‖ :=
    (abs_norm_sub_norm_le _ _).trans (hdiff ▸ frobenius_norm_diagonal_mul_le (h - h') Y)
  calc |‖Matrix.diagonal h * Y‖ - ‖Matrix.diagonal h' * Y‖| * ‖normalizedDir τ Y‖
      ≤ (‖h - h'‖ * ‖Y‖) * 1 :=
        mul_le_mul hu (norm_normalizedDir_le_one τ Y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖Y‖ * ‖h - h'‖ := by ring

private lemma radiusMap_sub_same_h_le_of_le {m n : ℕ} (τ : ℝ) {h : Fin m → ℝ}
    (hh : ∀ r, h r ∈ Set.Icc (0 : ℝ) 1) {X Y : Matrix (Fin m) (Fin n) ℝ} (hXY : ‖Y‖ ≤ ‖X‖) :
    ‖radiusMap τ h X - radiusMap τ h Y‖ ≤ 3 * ‖X - Y‖ := by
  by_cases hY : Y = 0
  · subst hY
    simpa [radiusMap_def] using (radiusMap_norm_le τ hh X).trans (by linarith [norm_nonneg X])
  · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hXpos : 0 < ‖X‖ := hYpos.trans_le hXY
    have hX : X ≠ 0 := norm_pos_iff.mp hXpos
    let d : ℝ := max ‖X‖ τ
    let d' : ℝ := max ‖Y‖ τ
    have hdpos : 0 < d := lt_max_of_lt_left hXpos
    have hd'pos : 0 < d' := lt_max_of_lt_left hYpos
    have hd'le : d' ≤ d := max_le_max hXY le_rfl
    have hdd' : d - d' ≤ ‖X - Y‖ := by
      have hmax : d - d' ≤ ‖X‖ - ‖Y‖ := by
        rcases le_total ‖X‖ τ with hXτ | hXτ
        · have hYτ : ‖Y‖ ≤ τ := hXY.trans hXτ
          simp only [d, d', max_eq_right hXτ, max_eq_right hYτ, sub_self]; linarith
        · rcases le_total ‖Y‖ τ with hYτ | hYτ
          · simp only [d, d', max_eq_left hXτ, max_eq_right hYτ]; linarith
          · simp only [d, d', max_eq_left hXτ, max_eq_left hYτ, le_refl]
      exact hmax.trans ((le_abs_self _).trans (abs_norm_sub_norm_le X Y))
    have hJdiff_eq : normalizedDir τ X - normalizedDir τ Y =
        (1 / d) • (X - Y) - ((d - d') / (d * d')) • Y := by
      rw [normalizedDir, normalizedDir, ite_eq_right_iff.mpr (fun h' ↦ (hX h').elim),
        ite_eq_right_iff.mpr (fun h' ↦ (hY h').elim)]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hdpos.ne', hd'pos.ne']; ring
    have hJdiff : ‖normalizedDir τ X - normalizedDir τ Y‖ ≤ 2 * ‖X - Y‖ / d := by
      rw [hJdiff_eq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hdpos.le), one_div_mul_eq_div,
        norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hd'le)
          (mul_pos hdpos hd'pos).le)]
      have ht2 : (d - d') / (d * d') * ‖Y‖ ≤ ‖X - Y‖ / d := by
        rw [show (d - d') / (d * d') * ‖Y‖ = (‖Y‖ / d') * ((d - d') / d) by
          field_simp [hdpos.ne', hd'pos.ne']]
        exact (mul_le_mul ((div_le_one hd'pos).mpr (le_max_left _ _))
          (div_le_div_of_nonneg_right hdd' hdpos.le)
          (div_nonneg (sub_nonneg.mpr hd'le) hdpos.le) zero_le_one).trans_eq (one_mul _)
      exact (add_le_add le_rfl ht2).trans_eq (by ring)
    have hsplit : radiusMap τ h X - radiusMap τ h Y =
        (‖Matrix.diagonal h * X‖ - ‖Matrix.diagonal h * Y‖) • normalizedDir τ X +
          ‖Matrix.diagonal h * Y‖ • (normalizedDir τ X - normalizedDir τ Y) := by
      rw [radiusMap_eq_smul_normalizedDir, radiusMap_eq_smul_normalizedDir, sub_smul, smul_sub]
      abel
    have hhnorm : ‖h‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ by
      simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [(hh r).1], (hh r).2⟩
    have hu_diff : |‖Matrix.diagonal h * X‖ - ‖Matrix.diagonal h * Y‖| ≤ ‖X - Y‖ := by
      have hmul : Matrix.diagonal h * X - Matrix.diagonal h * Y = Matrix.diagonal h * (X - Y) := by
        rw [Matrix.mul_sub]
      calc |‖Matrix.diagonal h * X‖ - ‖Matrix.diagonal h * Y‖|
          ≤ ‖Matrix.diagonal h * (X - Y)‖ := hmul ▸ abs_norm_sub_norm_le _ _
        _ ≤ ‖h‖ * ‖X - Y‖ := frobenius_norm_diagonal_mul_le h (X - Y)
        _ ≤ 1 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hhnorm (norm_nonneg _)
        _ = ‖X - Y‖ := one_mul _
    have huY : ‖Matrix.diagonal h * Y‖ ≤ d := by
      calc ‖Matrix.diagonal h * Y‖
          ≤ ‖h‖ * ‖Y‖ := frobenius_norm_diagonal_mul_le h Y
        _ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right hhnorm (norm_nonneg Y)
        _ = ‖Y‖ := one_mul _
        _ ≤ d' := le_max_left _ _
        _ ≤ d := hd'le
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    have ht1 : |‖Matrix.diagonal h * X‖ - ‖Matrix.diagonal h * Y‖| * ‖normalizedDir τ X‖ ≤
        ‖X - Y‖ :=
      (mul_le_mul_of_nonneg_left (norm_normalizedDir_le_one τ X) (abs_nonneg _)).trans
        (by linarith)
    have ht2 : ‖Matrix.diagonal h * Y‖ * ‖normalizedDir τ X - normalizedDir τ Y‖ ≤
        2 * ‖X - Y‖ :=
      (mul_le_mul huY hJdiff (norm_nonneg _) hdpos.le).trans_eq (by
        field_simp [hdpos.ne'])
    linarith

/-- Combined radial map and scalar-radius bounds (`lem:cth-radial`, `eq:cth-phi-norm`,
`eq:cth-phi-lip`). -/
theorem lem_cth_radial {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {h h' : Fin m → ℝ}
    (hh : ∀ r, h r ∈ Set.Icc (0 : ℝ) 1) (hh' : ∀ r, h' r ∈ Set.Icc (0 : ℝ) 1)
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    ‖radiusMap τ h X‖ ≤ ‖X‖ ∧
    ‖radiusMap τ h' Y‖ ≤ ‖Y‖ ∧
    ‖radiusMap τ h X - radiusMap τ h' Y‖ ≤ 3 * ‖X - Y‖ + ‖Y‖ * ‖h - h'‖ ∧
    ‖scalarRadius τ h X • X - scalarRadius τ h' Y • Y‖ ≤ 3 * ‖X - Y‖ + ‖Y‖ * ‖h - h'‖ := by
  have hsame : ‖radiusMap τ h X - radiusMap τ h Y‖ ≤ 3 * ‖X - Y‖ := by
    rcases le_total ‖Y‖ ‖X‖ with hle | hle
    · exact radiusMap_sub_same_h_le_of_le τ hh hle
    · rw [norm_sub_rev (radiusMap τ h X), norm_sub_rev X Y]
      exact radiusMap_sub_same_h_le_of_le τ hh hle
  have hlip : ‖radiusMap τ h X - radiusMap τ h' Y‖ ≤ 3 * ‖X - Y‖ + ‖Y‖ * ‖h - h'‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (radiusMap τ h Y) _).trans
      (add_le_add hsame (radiusMap_sub_same_X_le τ h h' Y))
  refine ⟨radiusMap_norm_le τ hh X, radiusMap_norm_le τ hh' Y, hlip, ?_⟩
  rwa [scalarRadius_smul_eq_radiusMap hτ h X, scalarRadius_smul_eq_radiusMap hτ h' Y]

end RadialMap

/-! ### 2. Perturbation Bound for the Compass Update (`thm:cth-stability`) -/

section Stability

/-- Expresses `compassUpdate` via `radiusMap` for `τ ≥ 0`. -/
theorem compassUpdate_eq_smul_radiusMap {ι : Type*} [Fintype ι] {m n : ℕ}
    {εCos εScore τ lam s : ℝ} (hτ : 0 ≤ τ) (O G : ι → Matrix (Fin m) (Fin n) ℝ) (e : ι) :
    compassUpdate εCos εScore τ lam s O G e =
      (s * familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e) •
        radiusMap τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e) := by
  rw [compassUpdate_def, ← scalarRadius_smul_eq_radiusMap hτ, smul_smul]

private lemma v_sub_split {m n : ℕ} (s c c' : ℝ) (F F' : Matrix (Fin m) (Fin n) ℝ) :
    (s * c) • F - (s * c') • F' = (s * c) • (F - F') + (s * (c - c')) • F' := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma add_mul_two_lam_eq (δO R lam δb B : ℝ) :
    3 * δO + R * (2 * lam * δb / B) = 3 * δO + 2 * lam * R * δb / B := by
  ring

private lemma mul_comm_mid_eq (s c X : ℝ) : s * c * X = s * X * c := by
  ring

private lemma stability_rhs_ring (s δO lam R δb B δa A : ℝ) :
    s * (3 * δO + 2 * lam * R * δb / B) + (s * R) * (2 * δa / A) =
      s * (3 * δO + 2 * R * δa / A + 2 * lam * R * δb / B) := by
  ring

private lemma stability_core {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {εScore τ lam s δO δa δb R A B : ℝ} (hεScore : 0 < εScore)
    (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs : 0 ≤ s) (O O' : Fin E → Matrix (Fin m) (Fin n) ℝ)
    (a a' : Fin E → ℝ) (b b' : Fin E → Fin m → ℝ)
    (ha : ∀ e, εScore ≤ a e) (ha' : ∀ e, εScore ≤ a' e)
    (hb : ∀ e r, εScore ≤ b e r) (hb' : ∀ e r, εScore ≤ b' e r)
    (hδO : ∀ e, ‖O e - O' e‖ ≤ δO)
    (hδa : ∀ e, |a e - a' e| ≤ δa)
    (hδb : ∀ e r, |b e r - b' e r| ≤ δb)
    (hR : ∀ e, ‖O' e‖ ≤ R)
    (hA_le : A ≤ min (cappedFamilyMean a) (cappedFamilyMean a'))
    (hA_pos : 0 < A)
    (hB_le : ∀ e, B ≤ min (rowMean (b e)) (rowMean (b' e)))
    (hB_pos : 0 < B) :
    familyMean (fun e ↦
      ‖(s * familyFactor εScore a e) • radiusMap τ (rowFactor lam (b e)) (O e) -
        (s * familyFactor εScore a' e) • radiusMap τ (rowFactor lam (b' e)) (O' e)‖) ≤
      s * (3 * δO + 2 * R * δa / A + 2 * lam * R * δb / B) := by
  have : Nonempty (Fin E) := Fin.pos_iff_nonempty.mp hEpos
  have hE' : (Fintype.card (Fin E) : ℝ) * εScore ≤ 1 := by simpa using hE
  have haP (e) : 0 < a e := hεScore.trans_le (ha e)
  have haP' (e) : 0 < a' e := hεScore.trans_le (ha' e)
  have hbP (e r) : 0 < b e r := hεScore.trans_le (hb e r)
  have hbP' (e r) : 0 < b' e r := hεScore.trans_le (hb' e r)
  have hcmean : familyMean (familyFactor εScore a) = 1 :=
    familyMean_familyFactor_eq_one hεScore hE' ha
  have hcpos (e) : 0 < familyFactor εScore a e := familyFactor_pos hεScore haP e
  have hδa_nn : 0 ≤ δa := (abs_nonneg _).trans (hδa ⟨0, hEpos⟩)
  have hδb_nn : 0 ≤ δb := (abs_nonneg _).trans (hδb ⟨0, hEpos⟩ ⟨0, hm⟩)
  have hRnn : 0 ≤ R := (norm_nonneg _).trans (hR ⟨0, hEpos⟩)
  have hcpert : familyMean (fun e ↦ |familyFactor εScore a e - familyFactor εScore a' e|) ≤
      2 * δa / A := by
    have hlit : (fun e ↦ |familyFactor εScore a e - familyFactor εScore a' e|) =
        (fun e ↦ |familyFactorLiteral a e - familyFactorLiteral a' e|) :=
      funext fun e ↦ by
        rw [familyFactor_eq_literal hεScore hE' ha e, familyFactor_eq_literal hεScore hE' ha' e]
    rw [hlit]
    exact (familyMean_abs_familyFactorLiteral_sub_le haP haP' hδa).trans
      (div_le_div_of_nonneg_left (mul_nonneg two_pos.le hδa_nn) hA_pos hA_le)
  have hhpert (e) : ‖rowFactor lam (b e) - rowFactor lam (b' e)‖ ≤ 2 * lam * δb / B :=
    (norm_rowFactor_sub_le hm hlam0 (hbP e) (hbP' e) (hδb e)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg two_pos.le hlam0) hδb_nn) hB_pos
        (hB_le e))
  have hpoint : ∀ e : Fin E,
      ‖(s * familyFactor εScore a e) • radiusMap τ (rowFactor lam (b e)) (O e) -
        (s * familyFactor εScore a' e) • radiusMap τ (rowFactor lam (b' e)) (O' e)‖ ≤
      s * (3 * δO + 2 * lam * R * δb / B) * familyFactor εScore a e +
        (s * R) * |familyFactor εScore a e - familyFactor εScore a' e| := fun e ↦ by
    let F := radiusMap τ (rowFactor lam (b e)) (O e)
    let F' := radiusMap τ (rowFactor lam (b' e)) (O' e)
    have hrad := lem_cth_radial hτ
      (fun r ↦ ⟨(rowFactor_pos hm hlam1 (hbP e) r).le, rowFactor_le_one hlam0 (b e) r⟩)
      (fun r ↦ ⟨(rowFactor_pos hm hlam1 (hbP' e) r).le, rowFactor_le_one hlam0 (b' e) r⟩)
      (O e) (O' e)
    have hFe : ‖F - F'‖ ≤ 3 * δO + 2 * lam * R * δb / B :=
      (hrad.2.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left (hδO e) (by norm_num))
        (mul_le_mul (hR e) (hhpert e) (norm_nonneg _) hRnn))).trans_eq
          (add_mul_two_lam_eq δO R lam δb B)
    have hF'e : ‖F'‖ ≤ R := hrad.2.1.trans (hR e)
    have hsc : 0 ≤ s * familyFactor εScore a e := mul_nonneg hs (hcpos e).le
    rw [v_sub_split s (familyFactor εScore a e) (familyFactor εScore a' e) F F']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hsc, norm_smul, norm_mul, Real.norm_of_nonneg hs,
      Real.norm_eq_abs]
    have ht1 : s * familyFactor εScore a e * ‖F - F'‖ ≤
        s * (3 * δO + 2 * lam * R * δb / B) * familyFactor εScore a e :=
      (mul_comm_mid_eq s (familyFactor εScore a e) ‖F - F'‖).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFe hs) (hcpos e).le)
    have ht2 : s * |familyFactor εScore a e - familyFactor εScore a' e| * ‖F'‖ ≤
        (s * R) * |familyFactor εScore a e - familyFactor εScore a' e| :=
      (mul_le_mul_of_nonneg_left hF'e (mul_nonneg hs (abs_nonneg _))).trans_eq
        (mul_comm_mid_eq s |familyFactor εScore a e - familyFactor εScore a' e| R)
    exact add_le_add ht1 ht2
  have hcard : (0 : ℝ) < E := Nat.cast_pos.mpr hEpos
  have hmean_le : familyMean (fun e ↦
      ‖(s * familyFactor εScore a e) • radiusMap τ (rowFactor lam (b e)) (O e) -
        (s * familyFactor εScore a' e) • radiusMap τ (rowFactor lam (b' e)) (O' e)‖) ≤
      s * (3 * δO + 2 * lam * R * δb / B) * familyMean (familyFactor εScore a) +
        (s * R) * familyMean (fun e ↦ |familyFactor εScore a e - familyFactor εScore a' e|) := by
    simp only [familyMean_def, Fintype.card_fin]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ ↦ hpoint e) hcard.le).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hcmean, mul_one] at hmean_le
  have hcpert' : (s * R) *
      familyMean (fun e ↦ |familyFactor εScore a e - familyFactor εScore a' e|) ≤
      (s * R) * (2 * δa / A) :=
    mul_le_mul_of_nonneg_left hcpert (mul_nonneg hs hRnn)
  exact (hmean_le.trans (add_le_add le_rfl hcpert')).trans_eq
    (stability_rhs_ring s δO lam R δb B δa A)

/-- Upper-bound form of Theorem `thm:cth-stability` (`eq:cth-stability`) with zero nested `let`
binders in the conclusion, bounding the mean Frobenius discrepancy of `compassUpdate` for any
pointwise upper bounds `δO, δa, δb, R`. -/
theorem compassUpdate_mean_sub_le {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {εCos εScore τ lam s : ℝ} (δO δa δb R : ℝ) (hεCos : 0 < εCos) (hεScore : 0 < εScore)
    (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs : 0 ≤ s) (O G O' G' : Fin E → Matrix (Fin m) (Fin n) ℝ)
    (hδO : ∀ e, ‖O e - O' e‖ ≤ δO)
    (hδa : ∀ e, |expertScore εCos εScore (O e) (G e) -
      expertScore εCos εScore (O' e) (G' e)| ≤ δa)
    (hδb : ∀ e r, |rowScore εCos εScore (O e) (G e) r -
      rowScore εCos εScore (O' e) (G' e) r| ≤ δb)
    (hR : ∀ e, ‖O' e‖ ≤ R) :
    0 < min (cappedFamilyMean (fun e ↦ expertScore εCos εScore (O e) (G e)))
          (cappedFamilyMean (fun e ↦ expertScore εCos εScore (O' e) (G' e))) ∧
    0 < (Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
          min (rowMean (rowScore εCos εScore (O e) (G e)))
            (rowMean (rowScore εCos εScore (O' e) (G' e)))) ∧
    (∀ e, expertScore εCos εScore (O e) (G e) < 1 + εScore) ∧
    familyMean (fun e ↦
      ‖compassUpdate εCos εScore τ lam s O G e -
        compassUpdate εCos εScore τ lam s O' G' e‖) ≤
      s * (3 * δO +
        2 * R * δa /
          min (cappedFamilyMean (fun e ↦ expertScore εCos εScore (O e) (G e)))
            (cappedFamilyMean (fun e ↦ expertScore εCos εScore (O' e) (G' e))) +
        2 * lam * R * δb /
          (Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
            min (rowMean (rowScore εCos εScore (O e) (G e)))
              (rowMean (rowScore εCos εScore (O' e) (G' e))))) := by
  have : Nonempty (Fin E) := Fin.pos_iff_nonempty.mp hEpos
  have hA : εScore ≤ min (cappedFamilyMean (fun e ↦ expertScore εCos εScore (O e) (G e)))
      (cappedFamilyMean (fun e ↦ expertScore εCos εScore (O' e) (G' e))) :=
    le_min (epsScore_le_cappedFamilyMean fun e ↦ epsScore_le_expertScore _ _ _ _)
      (epsScore_le_cappedFamilyMean fun e ↦ epsScore_le_expertScore _ _ _ _)
  have hB : εScore ≤ Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      min (rowMean (rowScore εCos εScore (O e) (G e)))
        (rowMean (rowScore εCos εScore (O' e) (G' e))) :=
    Finset.le_inf' _ _ fun e _ ↦
      le_min (le_rowMean hm fun r ↦ epsScore_le_rowScore _ _ _ _ r)
        (le_rowMean hm fun r ↦ epsScore_le_rowScore _ _ _ _ r)
  have hA_pos := hεScore.trans_le hA
  have hB_pos := hεScore.trans_le hB
  refine ⟨hA_pos, hB_pos, fun e ↦ expertScore_lt_one_add hεCos _ _ _, ?_⟩
  have hfn : (fun e ↦ ‖compassUpdate εCos εScore τ lam s O G e -
        compassUpdate εCos εScore τ lam s O' G' e‖) =
      (fun e ↦ ‖(s * familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e) •
          radiusMap τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e) -
        (s * familyFactor εScore (fun j ↦ expertScore εCos εScore (O' j) (G' j)) e) •
          radiusMap τ (rowFactor lam (rowScore εCos εScore (O' e) (G' e))) (O' e)‖) :=
    funext fun e ↦ by
      rw [compassUpdate_eq_smul_radiusMap hτ O G e, compassUpdate_eq_smul_radiusMap hτ O' G' e]
  rw [hfn]
  exact stability_core hEpos hm hεScore hE hτ hlam0 hlam1 hs O O'
    (fun e ↦ expertScore εCos εScore (O e) (G e))
    (fun e ↦ expertScore εCos εScore (O' e) (G' e))
    (fun e r ↦ rowScore εCos εScore (O e) (G e) r)
    (fun e r ↦ rowScore εCos εScore (O' e) (G' e) r)
    (fun _ ↦ epsScore_le_expertScore _ _ _ _)
    (fun _ ↦ epsScore_le_expertScore _ _ _ _)
    (fun _ r ↦ epsScore_le_rowScore _ _ _ _ r)
    (fun _ r ↦ epsScore_le_rowScore _ _ _ _ r)
    hδO hδa hδb hR le_rfl hA_pos
    (fun e ↦ Finset.inf'_le (f := fun j ↦
      min (rowMean (rowScore εCos εScore (O j) (G j)))
        (rowMean (rowScore εCos εScore (O' j) (G' j)))) (Finset.mem_univ e))
    hB_pos

/-- Main step perturbation bound (`thm:cth-stability`, `eq:cth-stability`). -/
theorem thm_cth_stability {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {εCos εScore τ lam s : ℝ} (hεCos : 0 < εCos) (hεScore : 0 < εScore)
    (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs : 0 ≤ s) (O G O' G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let V : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O G
    let V' : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O' G'
    let a : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O' e) (G' e)
    let b : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O e) (G e) r
    let b' : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O' e) (G' e) r
    let δO : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O e - O' e‖
    let δa : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ |a e - a' e|
    let δb : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r ↦ |b e r - b' e r|
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
    let A : ℝ := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B : ℝ := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩
      fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    0 < A ∧ 0 < B ∧
    familyMean (fun e ↦ ‖V e - V' e‖) ≤
      s * (3 * δO + 2 * R * δa / A + 2 * lam * R * δb / B) := by
  intro V V' a a' b b' δO δa δb R A B
  have h := compassUpdate_mean_sub_le hEpos hm δO δa δb R hεCos hεScore hE hτ hlam0 hlam1 hs
    O G O' G'
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O j - O' j‖) (Finset.mem_univ e))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ |a j - a' j|) (Finset.mem_univ e))
    (fun e r ↦ (Finset.le_sup' (f := fun r' ↦ |b e r' - b' e r'|) (Finset.mem_univ r)).trans
      (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun r' ↦ |b j r' - b' j r'|) (Finset.mem_univ e)))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Specialization of `thm_cth_stability` to the default shape factor `s = shapeFactor m n`. -/
theorem thm_cth_stability_shapeFactor {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {εCos εScore τ lam : ℝ} (hεCos : 0 < εCos) (hεScore : 0 < εScore)
    (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (O G O' G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let s := shapeFactor m n
    let V : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O G
    let V' : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O' G'
    let a : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O' e) (G' e)
    let b : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O e) (G e) r
    let b' : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O' e) (G' e) r
    let δO : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O e - O' e‖
    let δa : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ |a e - a' e|
    let δb : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r ↦ |b e r - b' e r|
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
    let A : ℝ := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B : ℝ := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩
      fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    0 < A ∧ 0 < B ∧ 0 < s ∧
    familyMean (fun e ↦ ‖V e - V' e‖) ≤
      s * (3 * δO + 2 * R * δa / A + 2 * lam * R * δb / B) := by
  intro s V V' a a' b b' δO δa δb R A B
  have hs : 0 < s := shapeFactor_pos (m := m) (n := n) (Or.inl hm)
  have h := compassUpdate_mean_sub_le hEpos hm δO δa δb R hεCos hεScore hE hτ hlam0 hlam1 hs.le
    O G O' G'
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O j - O' j‖) (Finset.mem_univ e))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ |a j - a' j|) (Finset.mem_univ e))
    (fun e r ↦ (Finset.le_sup' (f := fun r' ↦ |b e r' - b' e r'|) (Finset.mem_univ r)).trans
      (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun r' ↦ |b j r' - b' j r'|) (Finset.mem_univ e)))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
  exact ⟨h.1, h.2.1, hs, h.2.2.2⟩

end Stability

/-! ### 3. Smoothed Cosine and Alignment Score Perturbation (`lem:cth-cosine`) -/

section CosinePerturbation

/-- Perturbation bound for the stabilized cosine (`eq:cth-cosine-lip`). -/
theorem abs_smoothedCosine_sub_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {ε : ℝ} (hε : 0 < ε) (x y x' y' : E') :
    |smoothedCosine ε x y - smoothedCosine ε x' y'| ≤
      2 * (‖y‖ * ‖x - x'‖ + ‖x'‖ * ‖y - y'‖) / (‖x‖ * ‖y‖ + ε) := by
  let N : ℝ := ⟪x, y⟫_ℝ
  let P : ℝ := ‖x‖ * ‖y‖
  let N' : ℝ := ⟪x', y'⟫_ℝ
  let P' : ℝ := ‖x'‖ * ‖y'‖
  let Δ : ℝ := ‖y‖ * ‖x - x'‖ + ‖x'‖ * ‖y - y'‖
  have hPε : 0 < P + ε := by positivity
  have hP'ε : 0 < P' + ε := by positivity
  have hN : |N - N'| ≤ Δ := by
    have hid : N - N' = ⟪x - x', y⟫_ℝ + ⟪x', y - y'⟫_ℝ := by
      simp only [N, N', inner_sub_left, inner_sub_right]; ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm (x - x') y).trans_eq (mul_comm _ _))
      (abs_real_inner_le_norm x' (y - y')))
  have hP : |P - P'| ≤ Δ := by
    have hid : P - P' = (‖x‖ - ‖x'‖) * ‖y‖ + ‖x'‖ * (‖y‖ - ‖y'‖) := by simp only [P, P']; ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg (norm_nonneg y), mul_comm]
          exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x x') (norm_nonneg y))
      (by rw [abs_mul, abs_of_nonneg (norm_nonneg x')]
          exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y y') (norm_nonneg x')))
  have hratio : |N' / (P' + ε)| ≤ 1 := by
    rw [abs_div, abs_of_pos hP'ε, div_le_one hP'ε]
    exact (abs_real_inner_le_norm x' y').trans (by linarith)
  have hdiff : smoothedCosine ε x y - smoothedCosine ε x' y' =
      (N - N') / (P + ε) + (N' / (P' + ε)) * ((P' - P) / (P + ε)) := by
    simp only [smoothedCosine_def, N, P, N', P']; field_simp [hPε.ne', hP'ε.ne']; ring
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  have ht1 : |(N - N') / (P + ε)| ≤ Δ / (P + ε) := by
    rw [abs_div, abs_of_pos hPε]; exact div_le_div_of_nonneg_right hN hPε.le
  have ht2 : |(N' / (P' + ε)) * ((P' - P) / (P + ε))| ≤ Δ / (P + ε) := by
    rw [abs_mul, abs_div (P' - P), abs_of_pos hPε, abs_sub_comm]
    calc |N' / (P' + ε)| * (|P - P'| / (P + ε))
        ≤ 1 * (Δ / (P + ε)) := mul_le_mul hratio (div_le_div_of_nonneg_right hP hPε.le)
          (div_nonneg (abs_nonneg _) hPε.le) zero_le_one
      _ = Δ / (P + ε) := one_mul _
  exact (add_le_add ht1 ht2).trans_eq (by dsimp only [Δ, P]; ring)

/-- Taking positive parts and adding `ε_score` to two cosines does not increase their
absolute difference (`lem:cth-cosine`). -/
theorem abs_posPart_smoothedCosine_sub_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (ε εScore : ℝ) (x y x' y' : E') :
    |(max (smoothedCosine ε x y) 0 + εScore) - (max (smoothedCosine ε x' y') 0 + εScore)| ≤
      |smoothedCosine ε x y - smoothedCosine ε x' y'| := by
  rw [show (max (smoothedCosine ε x y) 0 + εScore) - (max (smoothedCosine ε x' y') 0 + εScore) =
    max (smoothedCosine ε x y) 0 - max (smoothedCosine ε x' y') 0 by ring]
  exact abs_max_sub_max_le le_rfl (by simpa only [sub_self, abs_zero] using abs_nonneg _)

/-- Perturbation bound for positive-part offset cosines (`lem:cth-cosine`). -/
theorem lem_cth_cosine {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {ε : ℝ} (hε : 0 < ε) (εScore : ℝ) (x y x' y' : E') :
    |(max (smoothedCosine ε x y) 0 + εScore) - (max (smoothedCosine ε x' y') 0 + εScore)| ≤
      2 * (‖y‖ * ‖x - x'‖ + ‖x'‖ * ‖y - y'‖) / (‖x‖ * ‖y‖ + ε) :=
  (abs_posPart_smoothedCosine_sub_le ε εScore x y x' y').trans
    (abs_smoothedCosine_sub_le hε x y x' y')

/-- Expert alignment score perturbation bound (`theory_supplement.tex:221-224`). -/
theorem abs_expertScore_sub_le {m n : ℕ} {εCos : ℝ} (hε : 0 < εCos) (εScore : ℝ)
    (O G O' G' : Matrix (Fin m) (Fin n) ℝ) :
    |expertScore εCos εScore O G - expertScore εCos εScore O' G'| ≤
      2 * (‖G‖ * ‖O - O'‖ + ‖O'‖ * ‖G - G'‖) / (‖O‖ * ‖G‖ + εCos) := by
  simpa only [expertScore_def] using lem_cth_cosine hε εScore O G O' G'

/-- Row alignment score perturbation bound (`theory_supplement.tex:225-229`). -/
theorem abs_rowScore_sub_le {m n : ℕ} {εCos : ℝ} (hε : 0 < εCos) (εScore : ℝ)
    (O G O' G' : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    |rowScore εCos εScore O G r - rowScore εCos εScore O' G' r| ≤
      2 * (‖rowVec G r‖ * ‖O - O'‖ + ‖rowVec O' r‖ * ‖G - G'‖) /
        (‖rowVec O r‖ * ‖rowVec G r‖ + εCos) := by
  rw [rowScore_def, rowScore_def]
  have hcos := lem_cth_cosine hε εScore (rowVec O r) (rowVec G r) (rowVec O' r) (rowVec G' r)
  have hO : ‖rowVec O r - rowVec O' r‖ ≤ ‖O - O'‖ := by
    rw [← rowVec_sub]; exact norm_rowVec_le_frobenius (O - O') r
  have hG : ‖rowVec G r - rowVec G' r‖ ≤ ‖G - G'‖ := by
    rw [← rowVec_sub]; exact norm_rowVec_le_frobenius (G - G') r
  have hnum : ‖rowVec G r‖ * ‖rowVec O r - rowVec O' r‖ +
        ‖rowVec O' r‖ * ‖rowVec G r - rowVec G' r‖ ≤
      ‖rowVec G r‖ * ‖O - O'‖ + ‖rowVec O' r‖ * ‖G - G'‖ :=
    add_le_add (mul_le_mul_of_nonneg_left hO (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
  have hden : 0 < ‖rowVec O r‖ * ‖rowVec G r‖ + εCos := by positivity
  exact hcos.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum two_pos.le) hden.le)

end CosinePerturbation

end Papers.arxiv_2610_04140
