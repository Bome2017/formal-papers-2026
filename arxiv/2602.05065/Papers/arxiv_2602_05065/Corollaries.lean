module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05065.SpectralHelpers

/-!
# Spectral Corollaries 1 and 2 for Deep Linear Network Sharpness

Building on `Papers.arxiv-2602.05065.SpectralHelpers`, this module formalizes Corollaries 1 and 2
(`cor1` and `cor2` of Xu, Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness?
An Exactly Solvable Model*, `arXiv:2602.05065v1`), together with their sharp repairs and
counterexamples to the literal unguarded claims, under standard Lean axioms. (Corollary 3,
`cor4`, is formalized in `Papers.arxiv-2602.05065.EigenvalueCorollaries`.)

## Main declarations

- **Corollary 1 (`cor1`, Erratum 3)**: `cor1_literal_false_constant_dep`,
  `cor1_literal_false_rank_deficient_lower`, `cor1_upper_bound`, `cor1_lower_bound`,
  `cor1_repaired`, `cor1_eq_359`, `cor1_eq_362_min_sharpness_eye`, `cor1_eq_362_literal_false`,
  `cor1_eq_365`.
- **Corollary 2 (`cor2`, Erratum 4)**: `cor2_eq_1020`, `cor2_literal_false_scalar`,
  `cor2_literal_false_degenerate`, `cor2_repaired`.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  Corollary 1 (`348-373`, proof `964-1012`), Corollary 2 (`379-383`, proof `1014-1022`).

## Formalization Notes

- **Erratum 3(i)** (`cor1_literal_false_constant_dep`): `c₁, c₂` in Corollary 1 cannot depend
  solely on `V * CFC.sqrt Sx`, `d_x`, and `d_y`, because `Sx = diag(α^2)` and `V = diag(α⁻¹)`
  give `V * CFC.sqrt Sx = 1` and `κ(Seps) = 1` while `sgdSharpnessFormula = 2 * α` varies over
  `(0, ∞)`.
- **Erratum 3(ii)** (`cor1_literal_false_rank_deficient_lower`): when `d_x < d_y`, full column
  rank of `V * CFC.sqrt Sx` does not suffice for the `√κ(Seps)` lower bound; row-surjectivity
  `(V * Sx * Vᵀ).PosDef` is required.
- **Eq. (362)** (`cor1_eq_362_literal_false`): `minSharpnessFormula D 1 1 = D * d^2`, whereas
  `main.tex:362` writes `D * d^((D+2)/D)`.
- **Erratum 4** (`cor2_literal_false_scalar`, `cor2_literal_false_degenerate`): minimal sharpness
  is attained whenever `Seps = c • 1` (`c > 0`), and also for non-scalar `Seps` when
  `V * Sx * Vᵀ` is rank-deficient; under `(V * Sx * Vᵀ).PosDef`, equality holds iff `Seps = c • 1`
  for some `c > 0`.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped MatrixOrder

/-! ### Corollary 1 (`cor1`, `main.tex:348-373`, `964-1012`) and Erratum 3 -/

/-- Erratum 3(i): in Corollary 1 (`cor1`), positive constants `c₁, c₂` cannot depend solely on
`V * CFC.sqrt Sx`, `d_x`, and `d_y`. Taking `D = 2`, `d_x = d_y = 1`, `Seps = 1`,
`Sx α = diag(α^2)`, and `V α = diag(α⁻¹)` (`0 < α`) keeps `V α * CFC.sqrt (Sx α) = 1` and
`κ(Seps) = 1` fixed while `sgdSharpnessFormula 2 (V α) (Sx α) 1 = 2 * α` ranges over `(0, ∞)`.
-/
theorem cor1_literal_false_constant_dep :
    let D : ℕ := 2
    let Seps : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sx : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun α ↦ Matrix.diagonal ![α ^ 2]
    let V : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun α ↦ Matrix.diagonal ![α⁻¹]
    ∃ hSeps : Seps.PosDef,
      condNum hSeps.isHermitian = 1 ∧
      (∀ α : ℝ, 0 < α →
        (Sx α).PosDef ∧ (V α * Sx α * (V α)ᵀ).PosDef ∧ V α * CFC.sqrt (Sx α) = 1 ∧
        (V α * CFC.sqrt (Sx α)).rank = 1 ∧ sgdSharpnessFormula D (V α) (Sx α) Seps = 2 * α) ∧
      (¬ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ α : ℝ, 0 < α →
        c₁ * (D : ℝ) * Real.sqrt (condNum hSeps.isHermitian) ≤
          sgdSharpnessFormula D (V α) (Sx α) Seps) ∧
      (¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ α : ℝ, 0 < α →
        sgdSharpnessFormula D (V α) (Sx α) Seps ≤
          c₂ * (D : ℝ) * condNum hSeps.isHermitian) := by
  intro D Seps Sx V
  have hSeps : Seps.PosDef := Matrix.PosDef.one
  have hcond : condNum hSeps.isHermitian = 1 := by
    have hH : (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).IsHermitian :=
      Matrix.isHermitian_diagonal _
    have hmax : maxEig hSeps.isHermitian = 1 := by
      rw [show maxEig hSeps.isHermitian = maxEig hH by congr 1, maxEig_diagonal]; simp
    have hmin : minEig hSeps.isHermitian = 1 := by
      rw [show minEig hSeps.isHermitian = minEig hH by congr 1, minEig_diagonal]; simp
    rw [condNum_def, hmax, hmin, div_one]
  have hmain : ∀ α : ℝ, 0 < α →
      (Sx α).PosDef ∧ (V α * Sx α * (V α)ᵀ).PosDef ∧ V α * CFC.sqrt (Sx α) = 1 ∧
      (V α * CFC.sqrt (Sx α)).rank = 1 ∧ sgdSharpnessFormula D (V α) (Sx α) Seps = 2 * α := by
    intro α hα
    have hSx_pos : (Sx α).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i; exact sq_pos_of_pos hα
    have hsqrtSx : CFC.sqrt (Sx α) = Matrix.diagonal ![α] := by
      rw [show Sx α = Matrix.diagonal ![α ^ 2] from rfl,
        cfc_sqrt_diagonal (fun i ↦ by fin_cases i; exact sq_nonneg α)]
      congr 1; funext i; fin_cases i; simp [Real.sqrt_sq hα.le]
    have hprod : V α * CFC.sqrt (Sx α) = 1 := by
      rw [hsqrtSx]; ext i j; fin_cases i; fin_cases j; simp [V, inv_mul_cancel₀ hα.ne']
    have hM : V α * Sx α * (V α)ᵀ = 1 := by
      calc V α * Sx α * (V α)ᵀ
          = V α * (CFC.sqrt (Sx α) * (CFC.sqrt (Sx α))ᵀ) * (V α)ᵀ := by
            rw [hSx_pos.posSemidef.sqrt_mul_transpose_sqrt]
        _ = (V α * CFC.sqrt (Sx α)) * (V α * CFC.sqrt (Sx α))ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hprod, Matrix.transpose_one, Matrix.mul_one]
    have hrank : (V α * CFC.sqrt (Sx α)).rank = 1 := by
      rw [hprod, Matrix.rank_one, Fintype.card_fin]
    have hT : sgdSharpnessFormula D (V α) (Sx α) Seps = 2 * α := by
      have hV' : effectiveTeacher (V α) (Sx α) Seps = 1 := by
        rw [effectiveTeacher_def, show Seps = 1 from rfl, CFC.sqrt_one, Matrix.one_mul, hprod]
      have hnn : Matrix.nuclearNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
        simpa using Matrix.nuclearNorm_diagonal (fun _ : Fin 1 ↦ (1 : ℝ))
      rw [sgdSharpnessFormula_def]; dsimp only
      rw [hV', hnn, show (Sx α).trace = α ^ 2 by simp [Sx], show Seps.trace = 1 by simp [Seps],
        show CFC.sqrt ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ) = 1 by simp]
      simp only [D, Seps, inv_one, Matrix.mul_one]
      norm_num; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hα.le]; ring
    exact ⟨hSx_pos, hM ▸ Matrix.PosDef.one, hprod, hrank, hT⟩
  refine ⟨hSeps, hcond, hmain, ?_, ?_⟩
  · rintro ⟨c₁, hc₁, hbd⟩
    have h0 := hbd (c₁ / 2) (by linarith)
    rw [hcond, Real.sqrt_one, mul_one, (hmain (c₁ / 2) (by linarith)).2.2.2.2] at h0
    dsimp only [D] at h0; norm_num at h0; linarith
  · rintro ⟨c₂, _, hbd⟩
    have h0 := hbd (c₂ + 1) (by linarith)
    rw [hcond, mul_one, (hmain (c₂ + 1) (by linarith)).2.2.2.2] at h0
    dsimp only [D] at h0; norm_num at h0; linarith

/-- Erratum 3(ii): when `d_x < d_y`, full column rank of `V * CFC.sqrt Sx` does not guarantee
the `√κ(Seps)` lower bound in Corollary 1 (`cor1`). On `d_x = 1`, `d_y = 2`,
`V = ![![1], ![0]]`, `Sx = 1`, and `Seps σ = diag(σ^2, 1)` (`1 ≤ σ`), `V * CFC.sqrt Sx` has full
column rank `1`, `√κ(Seps) = σ`, yet `sgdSharpnessFormula D V 1 (Seps σ) ≤ 2 * D` for all
`D ≥ 2`. -/
theorem cor1_literal_false_rank_deficient_lower :
    let V : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let Sx : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Seps : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ↦ Matrix.diagonal ![σ ^ 2, 1]
    Sx.PosDef ∧ (V * CFC.sqrt Sx).rank = 1 ∧
      (∀ σ : ℝ, 1 ≤ σ → ∃ hSeps : (Seps σ).PosDef,
        Real.sqrt (condNum hSeps.isHermitian) = σ ∧
        ∀ D : ℕ, 2 ≤ D → sgdSharpnessFormula D V Sx (Seps σ) ≤ 2 * (D : ℝ)) ∧
      (¬ ∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ (D : ℕ) (_hD : 2 ≤ D) (σ : ℝ) (_hσ : 1 ≤ σ) (hSeps : (Seps σ).PosDef),
          c₁ * (D : ℝ) * Real.sqrt (condNum hSeps.isHermitian) ≤
            sgdSharpnessFormula D V Sx (Seps σ)) := by
  intro V Sx Seps
  obtain ⟨hSx, hrank, _, _, hσ_main⟩ := rank_deficient_example_props
  refine ⟨hSx, hrank, hσ_main, fun ⟨c₁, hc₁, hbd⟩ ↦ ?_⟩
  obtain ⟨hSeps, hcond, hle⟩ := hσ_main (max 1 (3 / c₁)) (le_max_left _ _)
  have h1 := hbd 2 le_rfl (max 1 (3 / c₁)) (le_max_left _ _) hSeps
  have h2 := hle 2 le_rfl
  rw [hcond] at h1
  have h3 : 3 ≤ max 1 (3 / c₁) * c₁ := (div_le_iff₀ hc₁).mp (le_max_right _ _)
  norm_num at h1 h2; linarith

/-- Corollary 1 (upper bound, `cor1`, `main.tex:348-355`, `994-1012`): for any `Sx.PosDef` and
any teacher `V`, there exists a uniform constant `c₂ > 0` (independent of `D ≥ 2` and `Seps`)
such that `sgdSharpnessFormula D V Sx Seps ≤ c₂ * D * κ(Seps)`. -/
theorem cor1_upper_bound {d_x d_y : ℕ} [NeZero d_x] [NeZero d_y]
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    (hSx : Sx.PosDef) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (D : ℕ), 2 ≤ D →
      ∀ {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hSeps : Seps.PosDef),
        sgdSharpnessFormula D V Sx Seps ≤ c₂ * (D : ℝ) * condNum hSeps.isHermitian := by
  let M_X : ℝ := max Sx.trace 1
  let M_A : ℝ := max (Matrix.nuclearNorm (V * CFC.sqrt Sx)) 1
  have hdy : (0 : ℝ) < (d_y : ℝ) := Nat.cast_pos.mpr (NeZero.pos d_y)
  have hdy1 : (1 : ℝ) ≤ (d_y : ℝ) := by exact_mod_cast NeZero.pos d_y
  have hMX1 : 1 ≤ M_X := le_max_right _ _
  have hMA1 : 1 ≤ M_A := le_max_right _ _
  have hMA0 : 0 ≤ M_A := zero_le_one.trans hMA1
  have hMX0 : 0 ≤ M_X := zero_le_one.trans hMX1
  refine ⟨2 * (d_y : ℝ) * M_X * M_A ^ 2, by positivity, fun D hD Seps hSeps ↦ ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hκ1 : 1 ≤ condNum hSeps.isHermitian := one_le_condNum_of_posDef hSeps
  have hκ0 : 0 ≤ condNum hSeps.isHermitian := zero_le_one.trans hκ1
  set V' := effectiveTeacher V Sx Seps; set s := Matrix.nuclearNorm V'
  by_cases hs0 : s = 0
  · have hV'0 : effectiveTeacher V Sx Seps = 0 := Matrix.nuclearNorm_eq_zero_iff.mp hs0
    have hs0' : (effectiveTeacher V Sx Seps).nuclearNorm = 0 := hs0
    have hexp_ne : 2 * ((D : ℝ) - 1) / (D : ℝ) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (by linarith)) hDpos.ne'
    rw [sgdSharpnessFormula_def]; dsimp only
    rw [hs0', hV'0, Matrix.zero_mul, CFC.sqrt_zero, Matrix.mul_zero, Matrix.trace_zero,
      Real.zero_rpow hexp_ne]
    simp only [mul_zero, zero_mul, add_zero]; exact mul_nonneg (by positivity) hκ0
  · have hs : 0 < s := lt_of_le_of_ne (Matrix.nuclearNorm_nonneg _) (Ne.symm hs0)
    set lmax := maxEig hSeps.isHermitian; set lmin := minEig hSeps.isHermitian
    have hlmin : 0 < lmin := minEig_pos_of_posDef hSeps
    have hlmax : 0 < lmax := maxEig_pos_of_posDef hSeps
    have htrX : 0 < Sx.trace := posDef_trace_pos (NeZero.pos d_x) hSx
    have htrEps : 0 < Seps.trace := posDef_trace_pos (NeZero.pos d_y) hSeps
    obtain ⟨hmin_tr, _, htr_max⟩ := trace_posDef_bounds hSeps
    have hs_le1 : s ≤ Real.sqrt lmax * Matrix.nuclearNorm (V * CFC.sqrt Sx) := by
      dsimp only [s, V', lmax]
      rw [effectiveTeacher_def, Matrix.mul_assoc]
      exact nuclearNorm_sqrt_mul_le hSeps (V * CFC.sqrt Sx)
    have hs_le : s ≤ Real.sqrt lmax * M_A :=
      hs_le1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _))
    have hpsd : (CFC.sqrt (V' * V'ᵀ)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hq_le : (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace ≤ lmin⁻¹ * (Real.sqrt lmax * M_A) :=
      (trace_mul_bounds_of_posSemidef hSeps.inv.isHermitian hpsd).2.trans (by
        rw [maxEig_inv_eq_inv_minEig hSeps, cfc_sqrt_trace_mul_transpose_eq_nuclearNorm V']
        exact mul_le_mul_of_nonneg_left hs_le (inv_nonneg.mpr hlmin.le))
    have hq_nn : 0 ≤ (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace :=
      le_trans (mul_nonneg (minEig_pos_of_posDef hSeps.inv).le (posSemidef_trace_nonneg hpsd))
        (trace_mul_bounds_of_posSemidef hSeps.inv.isHermitian hpsd).1
    have he10 : 0 ≤ ((D : ℝ) - 2) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    have he11 : ((D : ℝ) - 2) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hDpos.le
    have he20 : 0 ≤ (1 : ℝ) / (D : ℝ) := div_nonneg zero_le_one hDpos.le
    have he21 : (1 : ℝ) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ hD1 hDpos.le
    have he40 : 0 ≤ ((D : ℝ) - 1) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    have he41 : ((D : ℝ) - 1) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hDpos.le
    have hl1_nn : 0 ≤ lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) := Real.rpow_nonneg hlmax.le _
    have hl2_nn : 0 ≤ lmax ^ ((1 : ℝ) / (D : ℝ)) := Real.rpow_nonneg hlmax.le _
    have hs_e1 : s ^ (((D : ℝ) - 2) / (D : ℝ)) ≤
        lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * M_A :=
      (Real.rpow_le_rpow hs.le hs_le he10).trans <|
        (rpow_sqrt_mul hlmax.le hMA0).symm ▸ mul_le_mul_of_nonneg_left
          ((rpow_le_max hMA0 he10 he11).trans_eq (max_eq_left hMA1)) hl1_nn
    have htr_e2 : (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) ≤
        (d_y : ℝ) * M_X * lmax ^ ((1 : ℝ) / (D : ℝ)) :=
      (Real.rpow_le_rpow (mul_nonneg htrEps.le htrX.le)
        ((mul_le_mul htr_max (le_max_left _ _) htrX.le (mul_nonneg hdy.le hlmax.le)).trans_eq
          (by ring)) he20).trans <|
        (Real.mul_rpow (mul_nonneg hdy.le hMX0) hlmax.le).symm ▸
        mul_le_mul_of_nonneg_right ((rpow_le_max (mul_nonneg hdy.le hMX0) he20 he21).trans_eq
          (max_eq_left (one_le_mul_of_one_le_of_one_le hdy1 hMX1))) hl2_nn
    have hlmax_pow : lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) *
        lmax ^ ((1 : ℝ) / (D : ℝ)) * Real.sqrt lmax = lmax := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlmax, ← Real.rpow_add hlmax,
        show (((D : ℝ) - 2) / (D : ℝ)) / 2 + (1 : ℝ) / (D : ℝ) + (1 / 2 : ℝ) = 1 by
          field_simp [hDpos.ne']; ring, Real.rpow_one]
    have ht1_inner : s ^ (((D : ℝ) - 2) / (D : ℝ)) *
        (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) * (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace ≤
        (d_y : ℝ) * M_X * M_A ^ 2 * condNum hSeps.isHermitian := by
      calc _ ≤ (lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * M_A) *
              ((d_y : ℝ) * M_X * lmax ^ ((1 : ℝ) / (D : ℝ))) *
              (lmin⁻¹ * (Real.sqrt lmax * M_A)) :=
            mul_le_mul (mul_le_mul hs_e1 htr_e2 (Real.rpow_nonneg (mul_nonneg htrEps.le htrX.le) _)
              (mul_nonneg hl1_nn hMA0)) hq_le hq_nn
              (mul_nonneg (mul_nonneg hl1_nn hMA0) (mul_nonneg (mul_nonneg hdy.le hMX0) hl2_nn))
        _ = (d_y : ℝ) * M_X * M_A ^ 2 * (lmin⁻¹ * (lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) *
              lmax ^ ((1 : ℝ) / (D : ℝ)) * Real.sqrt lmax)) := by ring
        _ = _ := by rw [hlmax_pow, condNum_def, div_eq_inv_mul]
    have ht1 : ((D : ℝ) - 1) * s ^ (((D : ℝ) - 2) / (D : ℝ)) *
        (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) * (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace ≤
        (d_y : ℝ) * M_X * M_A ^ 2 * (D : ℝ) * condNum hSeps.isHermitian := by
      have hnn1 : 0 ≤ s ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) *
          (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
          (Real.rpow_nonneg (mul_nonneg htrEps.le htrX.le) _)) hq_nn
      calc _ = ((D : ℝ) - 1) * (s ^ (((D : ℝ) - 2) / (D : ℝ)) *
              (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) *
              (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace) := by ring
        _ ≤ (D : ℝ) * ((d_y : ℝ) * M_X * M_A ^ 2 * condNum hSeps.isHermitian) :=
            mul_le_mul (by linarith) ht1_inner hnn1 hDpos.le
        _ = _ := by ring
    have hs_e3 : s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) ≤
        lmax ^ (((D : ℝ) - 1) / (D : ℝ)) * M_A ^ 2 := by
      have he30 : 0 ≤ 2 * ((D : ℝ) - 1) / (D : ℝ) := by positivity
      have he32 : 2 * ((D : ℝ) - 1) / (D : ℝ) ≤ 2 := by rw [div_le_iff₀ hDpos]; linarith
      have hexp : (2 * ((D : ℝ) - 1) / (D : ℝ)) / 2 = ((D : ℝ) - 1) / (D : ℝ) := by ring
      exact (Real.rpow_le_rpow hs.le hs_le he30).trans <|
        (rpow_sqrt_mul hlmax.le hMA0).symm ▸ mul_le_mul
          (le_of_eq (congrArg (lmax ^ ·) hexp))
          ((Real.rpow_le_rpow_of_exponent_le hMA1 he32).trans_eq (by norm_num))
          (Real.rpow_nonneg hMA0 _) (Real.rpow_nonneg hlmax.le _)
    have hκ_pow : lmax ^ (((D : ℝ) - 1) / (D : ℝ)) / lmin ^ (((D : ℝ) - 1) / (D : ℝ)) ≤
        condNum hSeps.isHermitian := by
      rw [← Real.div_rpow hlmax.le hlmin.le, ← condNum_def]
      exact (rpow_le_max hκ0 he40 he41).trans_eq (max_eq_left hκ1)
    have ht2 : (d_y : ℝ) * s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        (Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ))) ≤
        (d_y : ℝ) * M_X * M_A ^ 2 * (D : ℝ) * condNum hSeps.isHermitian := by
      have hdiv_nn : 0 ≤ Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ)) :=
        div_nonneg (Real.rpow_nonneg htrX.le _) (Real.rpow_nonneg htrEps.le _)
      calc _ ≤ (d_y : ℝ) * (lmax ^ (((D : ℝ) - 1) / (D : ℝ)) * M_A ^ 2) *
              (M_X / lmin ^ (((D : ℝ) - 1) / (D : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_e3 hdy.le)
              (div_le_div₀ hMX0 (rpow_le_max htrX.le he20 he21)
                (Real.rpow_pos_of_pos hlmin _) (Real.rpow_le_rpow hlmin.le hmin_tr he40))
              hdiv_nn (mul_nonneg hdy.le (mul_nonneg (Real.rpow_nonneg hlmax.le _) (sq_nonneg M_A)))
        _ = (d_y : ℝ) * M_X * M_A ^ 2 *
              (lmax ^ (((D : ℝ) - 1) / (D : ℝ)) / lmin ^ (((D : ℝ) - 1) / (D : ℝ))) := by ring
        _ ≤ (d_y : ℝ) * M_X * M_A ^ 2 * ((D : ℝ) * condNum hSeps.isHermitian) :=
            mul_le_mul_of_nonneg_left (hκ_pow.trans (le_mul_of_one_le_left hκ0 hD1))
              (mul_nonneg (mul_nonneg hdy.le hMX0) (sq_nonneg M_A))
        _ = _ := by ring
    rw [sgdSharpnessFormula_def]; dsimp only; linarith

/-- Corollary 1 (lower bound, `cor1`, `main.tex:348-355`, `982-992`): under row-surjectivity
`(V * Sx * Vᵀ).PosDef`, there exists a uniform constant `c₁ > 0` (independent of `D ≥ 2` and `Seps`)
such that `c₁ * D * √κ(Seps) ≤ sgdSharpnessFormula D V Sx Seps`. -/
theorem cor1_lower_bound {d_x d_y : ℕ} [NeZero d_x] [NeZero d_y]
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    (hSx : Sx.PosDef) (hM : (V * Sx * Vᵀ).PosDef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (D : ℕ), 2 ≤ D →
      ∀ {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hSeps : Seps.PosDef),
        c₁ * (D : ℝ) * Real.sqrt (condNum hSeps.isHermitian) ≤
          sgdSharpnessFormula D V Sx Seps := by
  let M := V * Sx * Vᵀ; let μ := minEig hM.isHermitian
  have hμ : 0 < μ := minEig_pos_of_posDef hM
  have htrX : 0 < Sx.trace := posDef_trace_pos (NeZero.pos d_x) hSx
  refine ⟨(1 / 2 : ℝ) * min (Real.sqrt μ) 1 * min Sx.trace 1 * Real.sqrt μ, by positivity,
    fun D hD Seps hSeps ↦ ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  set V' := effectiveTeacher V Sx Seps; set s := Matrix.nuclearNorm V'
  set lmax := maxEig hSeps.isHermitian; set lmin := minEig hSeps.isHermitian
  have hlmin : 0 < lmin := minEig_pos_of_posDef hSeps
  have hlmax : 0 < lmax := maxEig_pos_of_posDef hSeps
  have hconj : μ • Seps ≤ V' * V'ᵀ := by
    have hdiff := Matrix.le_iff.mp (smul_one_le_of_isHermitian hM.isHermitian)
    have hEq : CFC.sqrt Seps * (M - μ • (1 : Matrix (Fin d_y) (Fin d_y) ℝ)) *
        (CFC.sqrt Seps)ᴴ = V' * V'ᵀ - μ • Seps := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfc_sqrt_transpose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        effectiveTeacher_mul_transpose V hSx.posSemidef hSeps.posSemidef,
        CFC.sqrt_mul_sqrt_self Seps hSeps.posSemidef.nonneg]
    exact Matrix.le_iff.mpr (hEq ▸ hdiff.mul_mul_conjTranspose_same (CFC.sqrt Seps))
  have hsqrt_le : Real.sqrt μ • CFC.sqrt Seps ≤ CFC.sqrt (V' * V'ᵀ) :=
    cfc_sqrt_smul hμ.le hSeps.posSemidef ▸
      sqrt_le_sqrt_of_posSemidef (hSeps.posSemidef.smul hμ.le) hconj
  have hs_ge : Real.sqrt μ * Real.sqrt lmax ≤ s := by
    have htr := trace_le_of_le hsqrt_le
    rw [Matrix.trace_smul, smul_eq_mul, cfc_sqrt_trace_mul_transpose_eq_nuclearNorm V'] at htr
    exact (mul_le_mul_of_nonneg_left (sqrt_maxEig_le_trace_sqrt hSeps)
      (Real.sqrt_nonneg _)).trans htr
  have hq_ge : Real.sqrt μ * (Real.sqrt lmin)⁻¹ ≤ (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace := by
    have htr := trace_mul_le_trace_mul_of_le hsqrt_le hSeps.inv.posSemidef
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
    exact (mul_le_mul_of_nonneg_left (inv_sqrt_minEig_le_trace_inv_mul_sqrt hSeps)
      (Real.sqrt_nonneg _)).trans htr
  have he10 : 0 ≤ ((D : ℝ) - 2) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
  have he11 : ((D : ℝ) - 2) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hDpos.le
  have he20 : 0 ≤ (1 : ℝ) / (D : ℝ) := div_nonneg zero_le_one hDpos.le
  have he21 : (1 : ℝ) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hDpos.le
  have hs_e1 : min (Real.sqrt μ) 1 * lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) ≤
      s ^ (((D : ℝ) - 2) / (D : ℝ)) := by
    calc min (Real.sqrt μ) 1 * lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2)
        ≤ (Real.sqrt μ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_right (min_le_rpow (Real.sqrt_pos.mpr hμ) he10 he11)
            (Real.rpow_nonneg hlmax.le _)
      _ = (Real.sqrt μ * Real.sqrt lmax) ^ (((D : ℝ) - 2) / (D : ℝ)) := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow lmax,
            ← Real.rpow_mul hlmax.le]
          congr 2; ring
      _ ≤ s ^ (((D : ℝ) - 2) / (D : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hs_ge he10
  have htr_e2 : lmax ^ ((1 : ℝ) / (D : ℝ)) * min Sx.trace 1 ≤
      (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) :=
    (mul_le_mul_of_nonneg_left (min_le_rpow htrX he20 he21) (Real.rpow_nonneg hlmax.le _)).trans <|
      (Real.mul_rpow hlmax.le htrX.le).symm ▸ Real.rpow_le_rpow (mul_nonneg hlmax.le htrX.le)
        (mul_le_mul_of_nonneg_right (trace_posDef_bounds hSeps).2.1 htrX.le) he20
  have hl_comb : lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * lmax ^ ((1 : ℝ) / (D : ℝ)) *
      (Real.sqrt lmin)⁻¹ = Real.sqrt (condNum hSeps.isHermitian) := by
    rw [← Real.rpow_add hlmax,
      show (((D : ℝ) - 2) / (D : ℝ)) / 2 + (1 : ℝ) / (D : ℝ) = (1 / 2 : ℝ) by
        field_simp [hDpos.ne']; ring,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div hlmax.le, condNum_def]
  have htrEps_pos : 0 < Seps.trace := posDef_trace_pos (NeZero.pos d_y) hSeps
  have hmin1_nn : 0 ≤ min (Real.sqrt μ) 1 * lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) :=
    mul_nonneg (le_min (Real.sqrt_nonneg _) zero_le_one) (Real.rpow_nonneg hlmax.le _)
  have hmin2_nn : 0 ≤ lmax ^ ((1 : ℝ) / (D : ℝ)) * min Sx.trace 1 :=
    mul_nonneg (Real.rpow_nonneg hlmax.le _) (le_min htrX.le zero_le_one)
  have hs1_nn : 0 ≤ s ^ (((D : ℝ) - 2) / (D : ℝ)) :=
    Real.rpow_nonneg (Matrix.nuclearNorm_nonneg _) _
  have htr_e2_nn : 0 ≤ (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg htrEps_pos.le htrX.le) _
  have hq_nn : 0 ≤ Real.sqrt μ * (Real.sqrt lmin)⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hterm2_nn : 0 ≤ (d_y : ℝ) * s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
      (Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Matrix.nuclearNorm_nonneg _) _))
      (div_nonneg (Real.rpow_nonneg htrX.le _) (Real.rpow_nonneg htrEps_pos.le _))
  rw [sgdSharpnessFormula_def]; dsimp only
  calc _ = ((D : ℝ) / 2) * (min (Real.sqrt μ) 1 * lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2)) *
          (lmax ^ ((1 : ℝ) / (D : ℝ)) * min Sx.trace 1) * (Real.sqrt μ * (Real.sqrt lmin)⁻¹) := by
          rw [← hl_comb]; ring
    _ ≤ ((D : ℝ) - 1) * s ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) * (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace :=
        mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hs_e1 hmin1_nn (by linarith))
          htr_e2 hmin2_nn (mul_nonneg (by linarith) hs1_nn))
          hq_ge hq_nn (mul_nonneg (mul_nonneg (by linarith) hs1_nn) htr_e2_nn)
    _ ≤ _ := le_add_of_nonneg_right hterm2_nn

/-- Corollary 1 (repaired, `cor1`, `main.tex:348-355`): under `Sx.PosDef` and row-surjectivity
`(V * Sx * Vᵀ).PosDef`, there exist uniform constants `c₁, c₂ > 0` depending only on `V`, `Sx`,
`d_x`, and `d_y` such that `c₁ * D * √κ(Seps) ≤ sgdSharpnessFormula D V Sx Seps ≤ c₂ * D * κ(Seps)`
for all `D ≥ 2` and `Seps.PosDef`. -/
theorem cor1_repaired {d_x d_y : ℕ} [NeZero d_x] [NeZero d_y]
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    (hSx : Sx.PosDef) (hM : (V * Sx * Vᵀ).PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (D : ℕ), 2 ≤ D →
      ∀ {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hSeps : Seps.PosDef),
        c₁ * (D : ℝ) * Real.sqrt (condNum hSeps.isHermitian) ≤
          sgdSharpnessFormula D V Sx Seps ∧
        sgdSharpnessFormula D V Sx Seps ≤ c₂ * (D : ℝ) * condNum hSeps.isHermitian := by
  obtain ⟨c₁, hc₁, hlo⟩ := cor1_lower_bound V hSx hM
  obtain ⟨c₂, hc₂, hhi⟩ := cor1_upper_bound V hSx
  exact ⟨c₁, c₂, hc₁, hc₂, fun D hD Seps hSeps ↦ ⟨hlo D hD hSeps, hhi D hD hSeps⟩⟩

/-- Corollary 1 specialization (eq. 359 of `main.tex`): when `Sx = I`, `V = I` (`d_x = d_y = d`),
`sgdSharpnessFormula D 1 1 Seps` simplifies to traces of `Seps^{1/2}`, `Seps`, and `Seps^{-1/2}`. -/
theorem cor1_eq_359 {D d : ℕ} (hD : 2 ≤ D) [NeZero d]
    {Seps : Matrix (Fin d) (Fin d) ℝ} (hSeps : Seps.PosDef) :
    sgdSharpnessFormula D (1 : Matrix (Fin d) (Fin d) ℝ) 1 Seps =
      ((D : ℝ) - 1) * (CFC.sqrt Seps).trace ^ (((D : ℝ) - 2) / (D : ℝ)) *
          ((d : ℝ) * Seps.trace) ^ ((1 : ℝ) / (D : ℝ)) * (CFC.sqrt Seps⁻¹).trace +
        (d : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) *
          (CFC.sqrt Seps).trace ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          Seps.trace ^ (-((D : ℝ) - 1) / (D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have htrEps : 0 < Seps.trace := posDef_trace_pos (NeZero.pos d) hSeps
  have hV' : effectiveTeacher (1 : Matrix (Fin d) (Fin d) ℝ) 1 Seps = CFC.sqrt Seps := by
    rw [effectiveTeacher_def, CFC.sqrt_one, Matrix.mul_one, Matrix.mul_one]
  have hLSLt : CFC.sqrt (CFC.sqrt Seps * (CFC.sqrt Seps)ᵀ) = CFC.sqrt Seps := by
    rw [cfc_sqrt_transpose, CFC.sqrt_mul_sqrt_self Seps hSeps.posSemidef.nonneg]
  have hnn : Matrix.nuclearNorm (CFC.sqrt Seps) = (CFC.sqrt Seps).trace := by
    rw [← cfc_sqrt_trace_mul_transpose_eq_nuclearNorm, hLSLt]
  have hd_pow : (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (D : ℝ)) = (d : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]; congr 1; field_simp [hDpos.ne']
  rw [sgdSharpnessFormula_def]; dsimp only
  rw [hV', hnn, hLSLt, ← sqrt_inv_eq_inv_mul_sqrt hSeps, Matrix.trace_one, Fintype.card_fin,
    mul_comm Seps.trace (d : ℝ),
    show (d : ℝ) ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ)) =
      (d : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * Seps.trace ^ (-((D : ℝ) - 1) / (D : ℝ)) by
        rw [neg_div, Real.rpow_neg htrEps.le, div_eq_mul_inv]]
  rw [← hd_pow]; ring

/-- Exact minimal sharpness for `V = I_d` and `Sx = I_d`: `minSharpnessFormula D 1 1 = D * d^2`. -/
theorem cor1_eq_362_min_sharpness_eye {D d : ℕ} (hD : 2 ≤ D) :
    minSharpnessFormula D (1 : Matrix (Fin d) (Fin d) ℝ) 1 = (D : ℝ) * (d : ℝ) ^ 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hnn : Matrix.nuclearNorm ((1 : Matrix (Fin d) (Fin d) ℝ) * CFC.sqrt 1) = (d : ℝ) := by
    rw [CFC.sqrt_one, Matrix.mul_one, ← Matrix.diagonal_one]
    simpa using Matrix.nuclearNorm_diagonal (fun _ : Fin d ↦ (1 : ℝ))
  rw [minSharpnessFormula_def, hnn, Matrix.trace_one, Fintype.card_fin]
  by_cases hd0 : d = 0
  · subst hd0
    have hexp1 : 2 * ((D : ℝ) - 1) / (D : ℝ) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (by linarith)) hDpos.ne'
    have hexp2 : (D : ℝ)⁻¹ ≠ 0 := inv_ne_zero hDpos.ne'
    simp [Real.zero_rpow hexp1, Real.zero_rpow hexp2]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    rw [show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ (2 : ℝ) by rw [← sq, Real.rpow_two],
      ← Real.rpow_mul hd_pos.le, mul_assoc (D : ℝ), ← Real.rpow_add hd_pos,
      show 2 * ((D : ℝ) - 1) / (D : ℝ) + 2 * ((1 : ℝ) / (D : ℝ)) = 2 by
        field_simp [hDpos.ne']; ring, Real.rpow_two]

/-- Erratum to eq. (362) (`main.tex:362`): `minSharpnessFormula D 1 1 = D * d^2`, whereas the
paper literally writes `D * d^((D + 2) / D)`, which differs already at `D = 3, d = 2`. -/
theorem cor1_eq_362_literal_false :
    minSharpnessFormula 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 12 ∧
      minSharpnessFormula 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ≠
        (3 : ℝ) * (2 : ℝ) ^ (((3 : ℝ) + 2) / (3 : ℝ)) := by
  have hval : minSharpnessFormula 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 12 := by
    rw [cor1_eq_362_min_sharpness_eye (D := 3) (d := 2) (by decide)]; norm_num
  refine ⟨hval, ?_⟩
  have hlt : (2 : ℝ) ^ (((3 : ℝ) + 2) / (3 : ℝ)) < (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [hval]; norm_num at hlt; linarith

/-- Corollary 1 specialization (eq. 365 of `main.tex`) and uniqueness of minimum: for `d = 2`,
`V = 1`, `Sx = 1`, `Seps = diag(1, σ^2)` (`0 < σ`), `sgdSharpnessFormula` equals eq. (365),
is invariant under `σ ↔ σ⁻¹`, attains `4 * D` at `σ = 1`, and satisfies `4 * D < T` for `σ ≠ 1`. -/
theorem cor1_eq_365 {D : ℕ} (hD : 2 ≤ D) {σ : ℝ} (hσ : 0 < σ) :
    let Seps : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1, t ^ 2]
    sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps σ) =
        ((D : ℝ) - 1) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
            (1 + σ) ^ (((D : ℝ) - 2) / (D : ℝ)) * (1 + σ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) *
            (1 + 1 / σ) +
          (2 : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) *
            (1 + σ) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
            (1 + σ ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) ∧
      sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps σ⁻¹) =
        sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps σ) ∧
      sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps 1) = 4 * (D : ℝ) ∧
      (σ ≠ 1 → 4 * (D : ℝ) < sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps σ)) := by
  intro Seps
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hformula : ∀ {t : ℝ}, 0 < t →
      sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps t) =
        ((D : ℝ) - 1) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
            (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) * (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) *
            (1 + 1 / t) +
          (2 : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) *
            (1 + t) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
            (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) := by
    intro t ht
    have hSeps : (Seps t).PosDef := Matrix.PosDef.diagonal fun i ↦ by
      fin_cases i <;> [exact zero_lt_one; exact sq_pos_of_pos ht]
    have hsqrt : (CFC.sqrt (Seps t)).trace = 1 + t := by
      rw [show Seps t = Matrix.diagonal ![1, t ^ 2] from rfl,
        cfc_sqrt_diag2 zero_le_one (sq_nonneg t), Real.sqrt_one, Real.sqrt_sq ht.le,
        Matrix.trace_diagonal, Fin.sum_univ_two]; simp
    have hsqrt_inv : (CFC.sqrt (Seps t)⁻¹).trace = 1 + 1 / t := by
      have hinv : (Seps t)⁻¹ = Matrix.diagonal ![1, (t ^ 2)⁻¹] := by
        rw [show Seps t = Matrix.diagonal ![1, t ^ 2] from rfl,
          inv_diagonal_ne_zero (fun i ↦ by fin_cases i <;>
            [exact one_ne_zero; exact (sq_pos_of_pos ht).ne'])]
        congr 1; funext i; fin_cases i <;> simp
      rw [hinv, cfc_sqrt_diag2 zero_le_one (inv_nonneg.mpr (sq_nonneg t)), Real.sqrt_one,
        Real.sqrt_inv, Real.sqrt_sq ht.le, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp [one_div]
    rw [cor1_eq_359 hD hSeps, hsqrt, hsqrt_inv,
      show (Seps t).trace = 1 + t ^ 2 by simp [Seps, Fin.sum_univ_two], Nat.cast_ofNat,
      Real.mul_rpow zero_le_two (by positivity)]; ring
  have hr_form : ∀ {t : ℝ}, 0 < t → let r : ℝ := (t + t⁻¹) / 2
      sgdSharpnessFormula D (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Seps t) =
        4 * (((D : ℝ) - 1) * r + 1) * ((r + 1) / (2 * r)) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
    intro t ht r
    have hr_pos : 0 < r := by positivity
    have h1t2 : 1 + t ^ 2 = 2 * t * r := by dsimp only [r]; field_simp [ht.ne']; ring
    have h1t_sq : (1 + t) ^ 2 = 2 * t * (r + 1) := by dsimp only [r]; field_simp [ht.ne']; ring
    have hpow1 : (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) * (1 + 1 / t) =
        ((1 + t) ^ 2) ^ (((D : ℝ) - 1) / (D : ℝ)) / t := by
      rw [show (1 : ℝ) + 1 / t = (1 + t) / t by field_simp [ht.ne']; ring, mul_div_assoc']
      congr 1; conv_lhs => rhs; rw [← Real.rpow_one (1 + t)]
      rw [← Real.rpow_add (by positivity),
        show (((D : ℝ) - 2) / (D : ℝ)) + 1 = 2 * (((D : ℝ) - 1) / (D : ℝ)) by
          field_simp [hDpos.ne']; ring, Real.rpow_mul (by positivity), Real.rpow_two]
    have hpow2 : (1 + t) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) =
        ((1 + t) ^ 2) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      rw [show 2 * ((D : ℝ) - 1) / (D : ℝ) = 2 * (((D : ℝ) - 1) / (D : ℝ)) by ring,
        Real.rpow_mul (by positivity), Real.rpow_two]
    have h2t1 : (2 * t) ^ (((D : ℝ) - 1) / (D : ℝ)) * (2 * t) ^ ((1 : ℝ) / (D : ℝ)) / t = 2 := by
      rw [← Real.rpow_add (by positivity),
        show (((D : ℝ) - 1) / (D : ℝ)) + (1 : ℝ) / (D : ℝ) = 1 by field_simp [hDpos.ne']; ring,
        Real.rpow_one]; field_simp [ht.ne']
    have h2t2 : (2 * t) ^ (((D : ℝ) - 1) / (D : ℝ)) *
        (2 * t) ^ (-((D : ℝ) - 1) / (D : ℝ)) = 1 := rpow_cancel_two (by positivity) (by ring)
    have h2r1 : (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * 2 * r ^ ((1 : ℝ) / (D : ℝ)) =
        4 * r * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ)) := by
      rw [show (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * 2 * r ^ ((1 : ℝ) / (D : ℝ)) =
            2 * (2 * r) ^ ((1 : ℝ) / (D : ℝ)) by rw [Real.mul_rpow zero_le_two hr_pos.le]; ring,
          show 4 * r * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ)) =
            2 * ((2 * r) ^ (1 : ℝ) * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ))) by
              rw [Real.rpow_one]; ring, ← Real.rpow_add (by positivity)]
      congr 2; field_simp [hDpos.ne']; ring
    have h2r2 : (2 : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) * r ^ (-((D : ℝ) - 1) / (D : ℝ)) =
        4 * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hr_pos.le, neg_div, ← mul_assoc]; congr 1
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
      congr 1; field_simp [hDpos.ne']; ring
    have hrr : (r + 1) ^ (((D : ℝ) - 1) / (D : ℝ)) * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ)) =
        ((r + 1) / (2 * r)) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        Real.div_rpow (by positivity) (by positivity)]
    rw [hformula ht]
    have hA : ((D : ℝ) - 1) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
          (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) * (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * (1 + 1 / t) =
        ((D : ℝ) - 1) * (4 * r * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ))) *
          (r + 1) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      calc _ = ((D : ℝ) - 1) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
              (((1 + t) ^ 2) ^ (((D : ℝ) - 1) / (D : ℝ)) / t) *
              (2 * t * r) ^ ((1 : ℝ) / (D : ℝ)) := by rw [← hpow1, h1t2]; ring
        _ = ((D : ℝ) - 1) * ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
              ((2 * t) ^ (((D : ℝ) - 1) / (D : ℝ)) * (2 * t) ^ ((1 : ℝ) / (D : ℝ)) / t) *
              r ^ ((1 : ℝ) / (D : ℝ))) * (r + 1) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
            rw [h1t_sq, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hr_pos.le]; ring
        _ = _ := by rw [h2t1, h2r1]
    have hB : (2 : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) * (1 + t) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) =
        4 * (2 * r) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (r + 1) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      calc _ = (2 : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) * ((1 + t) ^ 2) ^ (((D : ℝ) - 1) / (D : ℝ)) *
              (2 * t * r) ^ (-((D : ℝ) - 1) / (D : ℝ)) := by rw [hpow2, h1t2]
        _ = ((2 : ℝ) ^ (((D : ℝ) + 1) / (D : ℝ)) * r ^ (-((D : ℝ) - 1) / (D : ℝ))) *
              ((2 * t) ^ (((D : ℝ) - 1) / (D : ℝ)) * (2 * t) ^ (-((D : ℝ) - 1) / (D : ℝ))) *
              (r + 1) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
            rw [h1t_sq, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hr_pos.le]; ring
        _ = _ := by rw [h2t2, mul_one, h2r2]
    rw [hA, hB, ← hrr]; ring
  refine ⟨hformula hσ, ?_, ?_, ?_⟩
  · rw [hr_form (inv_pos.mpr hσ), hr_form hσ]; simp only [inv_inv, add_comm]
  · rw [hr_form zero_lt_one]; norm_num [Real.one_rpow]
  · intro hne; rw [hr_form hσ]; set r : ℝ := (σ + σ⁻¹) / 2
    have hr1 : 1 < r := by
      have hsq : 0 < (σ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have h2 : 2 < σ + σ⁻¹ := by
        rw [← sub_pos, show σ + σ⁻¹ - 2 = (σ - 1) ^ 2 / σ by field_simp [hσ.ne']; ring]
        positivity
      dsimp only [r]; linarith
    have hw1 : 0 ≤ ((D : ℝ) - 1) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    have hw2 : 0 ≤ (1 : ℝ) / (D : ℝ) := div_nonneg zero_le_one hDpos.le
    have hw : ((D : ℝ) - 1) / (D : ℝ) + (1 : ℝ) / (D : ℝ) = 1 := by field_simp [hDpos.ne']; ring
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (by positivity : 0 ≤ (2 * r) / (r + 1)) zero_le_one hw
    rw [Real.one_rpow, mul_one] at hgm
    have hgm' : ((2 * r) / (r + 1)) ^ (((D : ℝ) - 1) / (D : ℝ)) ≤
        ((2 * (D : ℝ) - 1) * r + 1) / ((D : ℝ) * (r + 1)) :=
      hgm.trans_eq (by field_simp [hDpos.ne', (by linarith : r + 1 ≠ 0)]; ring)
    have hstrict : ((2 * (D : ℝ) - 1) * r + 1) / ((D : ℝ) * (r + 1)) <
        (((D : ℝ) - 1) * r + 1) / (D : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hDpos]
      have hgap : 0 < ((D : ℝ) - 1) * (D : ℝ) * r * (r - 1) :=
        mul_pos (mul_pos (mul_pos (by linarith) hDpos) (by positivity)) (by linarith)
      linarith
    have hinv_pow : ((2 * r) / (r + 1)) ^ (((D : ℝ) - 1) / (D : ℝ)) *
        ((r + 1) / (2 * r)) ^ (((D : ℝ) - 1) / (D : ℝ)) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ (by positivity),
        div_self (by positivity), Real.one_rpow]
    have h1lt := mul_lt_mul_of_pos_right (lt_of_le_of_lt hgm' hstrict)
      (Real.rpow_pos_of_pos (show 0 < (r + 1) / (2 * r) by positivity) (((D : ℝ) - 1) / (D : ℝ)))
    rw [hinv_pow] at h1lt
    have hDlt := mul_lt_mul_of_pos_left h1lt (show (0 : ℝ) < 4 * (D : ℝ) by positivity)
    have hrw : 4 * (D : ℝ) * ((((D : ℝ) - 1) * r + 1) / (D : ℝ) *
        ((r + 1) / (2 * r)) ^ (((D : ℝ) - 1) / (D : ℝ))) =
        4 * (((D : ℝ) - 1) * r + 1) * ((r + 1) / (2 * r)) ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      field_simp [hDpos.ne']
    linarith

/-! ### Corollary 2 (`cor2`, `main.tex:379-383`, `1014-1022`) and Erratum 4 -/

/-- Corollary 2 (sufficiency, eq. 1020 of `main.tex`): whenever `Seps = c • 1` (`c > 0`), the
SGD sharpness coincides with the minimal sharpness `minSharpnessFormula D V Sx`. -/
theorem cor2_eq_1020 {D d_x d_y : ℕ} (hD : 2 ≤ D) [NeZero d_y]
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    (hSx : Sx.PosSemidef) {c : ℝ} (hc : 0 < c) :
    sgdSharpnessFormula D V Sx (c • 1) = minSharpnessFormula D V Sx := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hdy : (0 : ℝ) < (d_y : ℝ) := Nat.cast_pos.mpr (NeZero.pos d_y)
  have htrX_nn : 0 ≤ Sx.trace := posSemidef_trace_nonneg hSx
  set A := V * CFC.sqrt Sx; set s₀ := A.nuclearNorm
  have hSeps_inv : (c • (1 : Matrix (Fin d_y) (Fin d_y) ℝ))⁻¹ = c⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [hc.ne'])
  have hsqrt_Seps : CFC.sqrt (c • (1 : Matrix (Fin d_y) (Fin d_y) ℝ)) = Real.sqrt c • 1 := by
    rw [cfc_sqrt_smul hc.le Matrix.PosSemidef.one, CFC.sqrt_one]
  have hV' : effectiveTeacher V Sx (c • 1) = Real.sqrt c • A := by
    rw [effectiveTeacher_def, hsqrt_Seps, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  have hSeps_tr : (c • (1 : Matrix (Fin d_y) (Fin d_y) ℝ)).trace = c * (d_y : ℝ) := by
    simp [Matrix.trace_smul, smul_eq_mul]
  by_cases hs₀ : s₀ = 0
  · have hA0 : A = 0 := Matrix.nuclearNorm_eq_zero_iff.mp hs₀
    have hV'0 : effectiveTeacher V Sx (c • 1) = 0 := by rw [hV', hA0, smul_zero]
    have hs'0 : (effectiveTeacher V Sx (c • 1)).nuclearNorm = 0 := by
      rw [hV'0, Matrix.nuclearNorm_zero]
    have hs₀' : (V * CFC.sqrt Sx).nuclearNorm = 0 := hs₀
    rw [sgdSharpnessFormula_def, minSharpnessFormula_def]; dsimp only
    rw [hs'0, hV'0, Matrix.zero_mul, CFC.sqrt_zero, Matrix.mul_zero, Matrix.trace_zero, hs₀',
      Real.zero_rpow (div_ne_zero (mul_ne_zero two_ne_zero (by linarith)) hDpos.ne')]; simp
  · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne (Matrix.nuclearNorm_nonneg _) (Ne.symm hs₀)
    by_cases htrX : Sx.trace = 0
    · have hexp2 : (D : ℝ)⁻¹ ≠ 0 := inv_ne_zero hDpos.ne'
      rw [sgdSharpnessFormula_def, minSharpnessFormula_def]; dsimp only
      rw [htrX, mul_zero, Real.zero_rpow (div_ne_zero one_ne_zero hDpos.ne')]
      simp [Real.zero_rpow hexp2]
    · have htrX_pos : 0 < Sx.trace := lt_of_le_of_ne htrX_nn (Ne.symm htrX)
      have hLSLt : CFC.sqrt (effectiveTeacher V Sx (c • 1) *
          (effectiveTeacher V Sx (c • 1))ᵀ) = Real.sqrt c • CFC.sqrt (A * Aᵀ) := by
        rw [hV', Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Real.mul_self_sqrt hc.le, cfc_sqrt_smul hc.le (posSemidef_mul_transpose' A)]
      have htr_inv : ((c • (1 : Matrix (Fin d_y) (Fin d_y) ℝ))⁻¹ *
          CFC.sqrt (effectiveTeacher V Sx (c • 1) *
            (effectiveTeacher V Sx (c • 1))ᵀ)).trace = (Real.sqrt c)⁻¹ * s₀ := by
        rw [hSeps_inv, hLSLt, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
          smul_eq_mul, cfc_sqrt_trace_mul_transpose_eq_nuclearNorm A, inv_mul_sqrt_eq_inv_sqrt hc]
      have hs : (effectiveTeacher V Sx (c • 1)).nuclearNorm = Real.sqrt c * s₀ := by
        rw [hV', Matrix.nuclearNorm_smul, abs_of_nonneg (Real.sqrt_nonneg c)]
      have hc1 := rpow_cancel_three hc
        (show (((D : ℝ) - 2) / (D : ℝ)) / 2 + (1 : ℝ) / (D : ℝ) + -(1 / 2 : ℝ) = 0 by
          field_simp [hDpos.ne']; ring)
      have hc2 := rpow_cancel_two hc
        (show (2 * ((D : ℝ) - 1) / (D : ℝ)) / 2 + -(((D : ℝ) - 1) / (D : ℝ)) = 0 by
          field_simp [hDpos.ne']; ring)
      have hs1 : s₀ ^ (((D : ℝ) - 2) / (D : ℝ)) * s₀ = s₀ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one s₀]
        rw [← Real.rpow_add hs₀_pos]; congr 1; field_simp [hDpos.ne']; ring
      have hd2 : (d_y : ℝ) * (d_y : ℝ) ^ (-(((D : ℝ) - 1) / (D : ℝ))) =
          (d_y : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (d_y : ℝ)]
        rw [← Real.rpow_add hdy]; congr 1; field_simp [hDpos.ne']; ring
      have hterm1 : ((D : ℝ) - 1) * (Real.sqrt c * s₀) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (c * (d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) * ((Real.sqrt c)⁻¹ * s₀) =
          ((D : ℝ) - 1) * s₀ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
            ((d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by
        rw [show (Real.sqrt c)⁻¹ = c ^ (-(1 / 2 : ℝ)) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le],
          rpow_sqrt_mul hc.le hs₀_pos.le, mul_assoc c (d_y : ℝ),
          Real.mul_rpow hc.le (mul_nonneg hdy.le htrX_pos.le)]
        calc _ = ((D : ℝ) - 1) * (c ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) *
                c ^ ((1 : ℝ) / (D : ℝ)) * c ^ (-(1 / 2 : ℝ))) *
                (s₀ ^ (((D : ℝ) - 2) / (D : ℝ)) * s₀) *
                ((d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by ring
          _ = _ := by rw [hc1, hs1, mul_one]
      have hterm2 : (d_y : ℝ) * (Real.sqrt c * s₀) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / (c * (d_y : ℝ)) ^ (((D : ℝ) - 1) / (D : ℝ))) =
          s₀ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
            ((d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by
        have hden : Sx.trace ^ ((1 : ℝ) / (D : ℝ)) /
            (c * (d_y : ℝ)) ^ (((D : ℝ) - 1) / (D : ℝ)) =
            c ^ (-(((D : ℝ) - 1) / (D : ℝ))) * (d_y : ℝ) ^ (-(((D : ℝ) - 1) / (D : ℝ))) *
              Sx.trace ^ ((1 : ℝ) / (D : ℝ)) := by
          rw [Real.mul_rpow hc.le hdy.le, div_eq_mul_inv, _root_.mul_inv_rev,
            ← Real.rpow_neg hc.le, ← Real.rpow_neg hdy.le]; ring
        rw [rpow_sqrt_mul hc.le hs₀_pos.le, hden, Real.mul_rpow hdy.le htrX_pos.le]
        calc _ = (c ^ ((2 * ((D : ℝ) - 1) / (D : ℝ)) / 2) * c ^ (-(((D : ℝ) - 1) / (D : ℝ)))) *
                ((d_y : ℝ) * (d_y : ℝ) ^ (-(((D : ℝ) - 1) / (D : ℝ)))) *
                s₀ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * Sx.trace ^ ((1 : ℝ) / (D : ℝ)) := by ring
          _ = _ := by rw [hc2, hd2, one_mul]; ring
      rw [sgdSharpnessFormula_def, minSharpnessFormula_def]; dsimp only
      rw [hs, hSeps_tr, htr_inv, hterm1, hterm2]
      change _ = (D : ℝ) * s₀ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        ((d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)); ring

/-- Erratum 4(i): minimal sharpness holds for any positive scalar multiple `Seps = 2 • 1 ≠ 1`,
refuting the literal `Seps = I` necessity claim in Corollary 2 (`cor2`). -/
theorem cor2_literal_false_scalar {D d_x d_y : ℕ} (hD : 2 ≤ D) [NeZero d_y]
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    (hSx : Sx.PosSemidef) :
    ((2 : ℝ) • (1 : Matrix (Fin d_y) (Fin d_y) ℝ)).PosDef ∧
      (2 : ℝ) • (1 : Matrix (Fin d_y) (Fin d_y) ℝ) ≠ 1 ∧
      sgdSharpnessFormula D V Sx ((2 : ℝ) • 1) = minSharpnessFormula D V Sx := by
  refine ⟨Matrix.PosDef.one.smul zero_lt_two, fun h ↦ ?_, cor2_eq_1020 hD V hSx zero_lt_two⟩
  have h00 := congrArg (fun M : Matrix (Fin d_y) (Fin d_y) ℝ ↦ M 0 0) h
  simp at h00

/-- Erratum 4(ii): when `V * Sx * Vᵀ` is rank-deficient, minimal sharpness can hold even for
non-scalar `Seps`. On `d_x = 1`, `d_y = 3`, `V = ![![1], ![0], ![0]]`, `Sx = 1`, and
`Seps = diag(2, 3, 1)`, `sgdSharpnessFormula D V 1 Seps = D * 3^(1/D) = minSharpnessFormula D V 1`.
-/
theorem cor2_literal_false_degenerate :
    let V : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
    let Sx : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Seps : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 1]
    Sx.PosDef ∧ Seps.PosDef ∧ (¬ ∃ c : ℝ, Seps = c • 1) ∧
      ∀ D : ℕ, 2 ≤ D →
        sgdSharpnessFormula D V Sx Seps = (D : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) ∧
        sgdSharpnessFormula D V Sx Seps = minSharpnessFormula D V Sx := by
  intro V Sx Seps
  have hSeps : Seps.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnot : ¬ ∃ c : ℝ, Seps = c • 1 := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hc
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hc
    simp [Seps] at h0 h1; linarith
  refine ⟨Matrix.PosDef.one, hSeps, hnot, fun D hD ↦ ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hA : V * CFC.sqrt Sx = Matrix.vecMulVec ![1, 0, 0] ![1] := by
    rw [show Sx = 1 from rfl, CFC.sqrt_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have h2_1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := norm_toLp_e1 zero_le_one (by simp)
  have hnnA : (V * CFC.sqrt Sx).nuclearNorm = 1 := by
    rw [hA, Matrix.nuclearNorm_vecMulVec, h2_1, mul_one]
    exact norm_toLp_e1 zero_le_one (by simp [Fin.sum_univ_three])
  have hmin : minSharpnessFormula D V Sx = (D : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
    rw [minSharpnessFormula_def, hnnA, Real.one_rpow, mul_one,
      show Sx.trace = 1 by simp [Sx], mul_one, Nat.cast_ofNat]
  have hsqrtSeps : CFC.sqrt Seps = Matrix.diagonal ![Real.sqrt 2, Real.sqrt 3, 1] := by
    rw [show Seps = Matrix.diagonal ![2, 3, (1 : ℝ)] from rfl,
      cfc_sqrt_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; funext i; fin_cases i <;> simp
  have hV' : effectiveTeacher V Sx Seps = Matrix.vecMulVec ![Real.sqrt 2, 0, 0] ![1] := by
    rw [effectiveTeacher_def, hsqrtSeps, show Sx = 1 from rfl, CFC.sqrt_one, Matrix.mul_one]
    ext i j; rw [Matrix.diagonal_mul]; fin_cases i <;> fin_cases j <;> simp [V]
  have hs : (effectiveTeacher V Sx Seps).nuclearNorm = Real.sqrt 2 := by
    rw [hV', Matrix.nuclearNorm_vecMulVec, h2_1, mul_one]
    exact norm_toLp_e1 (Real.sqrt_nonneg 2) (by simp [Fin.sum_univ_three])
  have hLSLt : CFC.sqrt (effectiveTeacher V Sx Seps *
      (effectiveTeacher V Sx Seps)ᵀ) = Matrix.diagonal ![Real.sqrt 2, 0, 0] := by
    have hmul : effectiveTeacher V Sx Seps * (effectiveTeacher V Sx Seps)ᵀ =
        Matrix.diagonal ![2, 0, 0] := by
      rw [hV']; ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> simp
    rw [hmul, cfc_sqrt_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; funext i; fin_cases i <;> simp
  have hSeps_inv : Seps⁻¹ = Matrix.diagonal ![2⁻¹, 3⁻¹, 1] := by
    rw [show Seps = Matrix.diagonal ![2, 3, (1 : ℝ)] from rfl,
      inv_diagonal_ne_zero (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; funext i; fin_cases i <;> simp
  have htr_inv : (Seps⁻¹ * CFC.sqrt (effectiveTeacher V Sx Seps *
      (effectiveTeacher V Sx Seps)ᵀ)).trace = (Real.sqrt 2)⁻¹ := by
    rw [hSeps_inv, hLSLt, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp [inv_mul_sqrt_eq_inv_sqrt zero_lt_two]
  have h2_c1 := rpow_cancel_three zero_lt_two
    (show (1 / 2 : ℝ) * (((D : ℝ) - 2) / (D : ℝ)) + (1 : ℝ) / (D : ℝ) + -(1 / 2 : ℝ) = 0 by
      field_simp [hDpos.ne']; ring)
  have h2_c2 := rpow_cancel_two zero_lt_two
    (show (1 / 2 : ℝ) * (2 * ((D : ℝ) - 1) / (D : ℝ)) + -((D : ℝ) - 1) / (D : ℝ) = 0 by
      field_simp [hDpos.ne']; ring)
  have ht1 : ((D : ℝ) - 1) * (Real.sqrt 2) ^ (((D : ℝ) - 2) / (D : ℝ)) *
      (6 * 1) ^ ((1 : ℝ) / (D : ℝ)) * (Real.sqrt 2)⁻¹ =
      ((D : ℝ) - 1) * (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, mul_one,
      show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow zero_le_two (by norm_num)]
    calc _ = ((D : ℝ) - 1) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (((D : ℝ) - 2) / (D : ℝ))) *
            (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
            (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by ring
      _ = _ := by rw [h2_c1, mul_one]
  have ht2 : (3 : ℝ) * (Real.sqrt 2) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
      ((1 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) / (6 : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ))) =
      (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
    rw [Real.one_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
      show (1 : ℝ) / (6 : ℝ) ^ (((D : ℝ) - 1) / (D : ℝ)) =
        (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (3 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow zero_le_two (by norm_num),
            one_div, _root_.mul_inv_rev, mul_comm, neg_div, Real.rpow_neg zero_le_two,
            Real.rpow_neg (by norm_num)]]
    calc _ = ((2 : ℝ) ^ ((1 / 2 : ℝ) * (2 * ((D : ℝ) - 1) / (D : ℝ))) *
            (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ))) *
            ((3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
          rw [h2_c2, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1; field_simp [hDpos.ne']; ring
  have hsgd : sgdSharpnessFormula D V Sx Seps = (D : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
    rw [sgdSharpnessFormula_def]; dsimp only
    rw [hs, show Seps.trace = 6 by simp [Seps, Fin.sum_univ_three]; norm_num,
      show Sx.trace = 1 by simp [Sx], htr_inv]
    norm_num at ht1 ht2 ⊢; rw [ht1, ht2]; ring
  exact ⟨hsgd, hsgd.trans hmin.symm⟩

/-- Corollary 2 (repaired, `cor2`, `main.tex:379-383`): under `Sx.PosDef`, `Seps.PosDef`, and
row-surjectivity `(V * Sx * Vᵀ).PosDef`, SGD sharpness equals minimal sharpness if and only if
`Seps = c • 1` for some `c > 0`. -/
theorem cor2_repaired {D d_x d_y : ℕ} (hD : 2 ≤ D) [NeZero d_x] [NeZero d_y]
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hSx : Sx.PosDef) (hSeps : Seps.PosDef)
    (hM : (V * Sx * Vᵀ).PosDef) :
    sgdSharpnessFormula D V Sx Seps = minSharpnessFormula D V Sx ↔
      ∃ c : ℝ, 0 < c ∧ Seps = c • 1 := by
  refine ⟨fun hEq ↦ ?_, fun ⟨c, hc, hSeps_eq⟩ ↦ hSeps_eq ▸ cor2_eq_1020 hD V hSx.posSemidef hc⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hD' : 2 ≤ n + 2 := by omega
  set E := CFC.sqrt Seps; set M := V * Sx * Vᵀ
  set A := V * CFC.sqrt Sx; set V' := effectiveTeacher V Sx Seps
  have hM_ne : M ≠ 0 := fun h ↦ by
    have htr := posDef_trace_pos (NeZero.pos d_y) hM; rw [h, Matrix.trace_zero] at htr; linarith
  have hAAt : A * Aᵀ = M := by
    dsimp only [A, M]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt Sx),
      hSx.posSemidef.sqrt_mul_transpose_sqrt, Matrix.mul_assoc]
  have hA_ne : A ≠ 0 := fun h ↦ hM_ne (by rw [← hAAt, h, Matrix.zero_mul])
  have hV'V't : V' * V'ᵀ = E * M * E :=
    effectiveTeacher_mul_transpose V hSx.posSemidef hSeps.posSemidef
  have hV'_ne : V' ≠ 0 := fun h ↦ hM_ne (by
    have h0 : E * M * E = 0 := by rw [← hV'V't, h, Matrix.zero_mul]
    calc M = (E⁻¹ * E) * M * (E * E⁻¹) := by
          rw [posDef_sqrt_inv_mul hSeps, posDef_sqrt_mul_inv hSeps, Matrix.one_mul, Matrix.mul_one]
      _ = E⁻¹ * (E * M * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul])
  obtain ⟨L, R', σ, hL, hR', hσ, hSVD⟩ := Matrix.exists_compactSVD_pos V'
  have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
  have : Nonempty (Fin V'.rank) := Fin.pos_iff_nonempty.mp (rank_pos_of_ne_zero' hV'_ne)
  obtain ⟨L₀, R₀', σ₀, hL₀, hR₀', hσ₀, hSVD₀⟩ := Matrix.exists_compactSVD_pos A
  have hR₀ : R₀'ᵀ * (R₀'ᵀ)ᵀ = 1 := by simpa using hR₀'
  have : Nonempty (Fin A.rank) := Fin.pos_iff_nonempty.mp (rank_pos_of_ne_zero' hA_ne)
  let dims : ℕ → ℕ | 0 => d_x | _ + 1 => d_y
  have hU_ortho : ∀ m, 1 ≤ m → m < n + 2 →
      (stdFrame' (dims m) V'.rank)ᵀ * stdFrame' (dims m) V'.rank = 1 := fun m hm1 _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    exact stdFrame'_transpose_mul_self (by simpa [dims] using V'.rank_le_card_height)
  have hwidth : ∀ m, 1 ≤ m → m < n + 2 → V'.rank ≤ dims m := fun m hm1 _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simpa [dims] using V'.rank_le_card_height
  let W := sgdSolutionWeights hD' Sx Seps L σ R'ᵀ (fun k ↦ stdFrame' (dims k) V'.rank)
  obtain ⟨hW_net, hW_fluc⟩ := lemma_deep_linear_achieved hD' hSx hSeps hL hR hσ hSVD hU_ortho
  have hW_min : ∀ W' : WeightTuple (n + 2) dims, networkMap W' = V →
      linearNetFluctuation W Sx Seps ≤ linearNetFluctuation W' Sx Seps := fun W' hW' ↦
    hW_fluc ▸ lemma_deep_linear_fluctuation_ge hD' hSx.posSemidef hSeps.posSemidef
      (posDef_trace_pos (NeZero.pos d_x) hSx) (posDef_trace_pos (NeZero.pos d_y) hSeps) hW'
  have hW_sharp_min := (theorem_main_sharpness hD' hSx hSeps hV'_ne hwidth hW_net hW_min).trans hEq
  obtain ⟨U₁, hU₁, hsuf₁, _⟩ := lemma_deep_linear_characterization hD' hSx hSeps hL hR hσ hSVD
    hwidth hW_net hW_min 1 le_rfl (by omega)
  obtain ⟨U₀, hU₀, hsuf₀, _⟩ :=
    (lemma_min_sharpness_eq_iff hD' hSx hL₀ hR₀ hσ₀ hSVD₀ hW_net).mp hW_sharp_min
      1 le_rfl (by omega)
  set c₁ := balancedScale (n + 2) (∑ i, σ i) Seps.trace Sx.trace 1
  set c₀ := balancedScale (n + 2) (∑ i, σ₀ i) (↑d_y) Sx.trace 1
  have hc₁ : 0 < c₁ := balancedScale_pos (n + 2) (Finset.sum_pos (fun i _ ↦ hσ i)
    Finset.univ_nonempty) (posDef_trace_pos (NeZero.pos d_y) hSeps)
    (posDef_trace_pos (NeZero.pos d_x) hSx) 1
  have hc₀ : 0 < c₀ := balancedScale_pos (n + 2) (Finset.sum_pos (fun i _ ↦ hσ₀ i)
    Finset.univ_nonempty) (Nat.cast_pos.mpr (NeZero.pos d_y))
    (posDef_trace_pos (NeZero.pos d_x) hSx) 1
  set P := suffixProdAux W 1 (by omega)
  have hPP₁ : P * Pᵀ = (c₁ ^ (-(1 / 2 : ℝ))) ^ 2 • (E⁻¹ * CFC.sqrt (E * M * E) * E⁻¹) := by
    have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) = Matrix.diagonal σ := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hσ i).le
    rw [hsuf₁, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
    calc (E⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * U₁ᵀ) *
          (E⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * U₁ᵀ)ᵀ
        = E⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U₁ᵀ * U₁) *
            Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Lᵀ * E⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]; dsimp only [E]; rw [sqrt_inv_transpose]
      _ = E⁻¹ * (L * (Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (σ i))) * Lᵀ) * E⁻¹ := by
          rw [hU₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdiag, ← sqrt_mul_transpose_of_svd hL hR (fun i ↦ (hσ i).le) hSVD, hV'V't]
  have hPP₀ : P * Pᵀ = (c₀ ^ (-(1 / 2 : ℝ))) ^ 2 • CFC.sqrt M := by
    have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (σ₀ i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (σ₀ i)) = Matrix.diagonal σ₀ := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hσ₀ i).le
    rw [hsuf₀, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
    calc (L₀ * Matrix.diagonal (fun i ↦ Real.sqrt (σ₀ i)) * U₀ᵀ) *
          (L₀ * Matrix.diagonal (fun i ↦ Real.sqrt (σ₀ i)) * U₀ᵀ)ᵀ
        = L₀ * (Matrix.diagonal (fun i ↦ Real.sqrt (σ₀ i)) * (U₀ᵀ * U₀) *
            Matrix.diagonal (fun i ↦ Real.sqrt (σ₀ i))) * L₀ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = _ := by
          rw [hU₀, Matrix.mul_one, hdiag,
            ← sqrt_mul_transpose_of_svd hL₀ hR₀ (fun i ↦ (hσ₀ i).le) hSVD₀, hAAt]
  set a₁ := (c₁ ^ (-(1 / 2 : ℝ))) ^ 2; set a₀ := (c₀ ^ (-(1 / 2 : ℝ))) ^ 2
  have ha₁ : 0 < a₁ := sq_pos_of_pos (Real.rpow_pos_of_pos hc₁ _)
  have ha₀ : 0 < a₀ := sq_pos_of_pos (Real.rpow_pos_of_pos hc₀ _)
  set t := a₀ / a₁; have ht : 0 < t := div_pos ha₀ ha₁
  have hstep1 : E⁻¹ * CFC.sqrt (E * M * E) * E⁻¹ = t • CFC.sqrt M := by
    have h1 : a₁ • (E⁻¹ * CFC.sqrt (E * M * E) * E⁻¹) = a₀ • CFC.sqrt M := hPP₁.symm.trans hPP₀
    calc E⁻¹ * CFC.sqrt (E * M * E) * E⁻¹
        = a₁⁻¹ • (a₁ • (E⁻¹ * CFC.sqrt (E * M * E) * E⁻¹)) := by
          rw [smul_smul, inv_mul_cancel₀ ha₁.ne', one_smul]
      _ = _ := by rw [h1, smul_smul]; dsimp only [t]; rw [div_eq_inv_mul]
  have hstep2 : CFC.sqrt (E * M * E) = t • (E * CFC.sqrt M * E) := by
    calc CFC.sqrt (E * M * E)
        = (E * E⁻¹) * CFC.sqrt (E * M * E) * (E⁻¹ * E) := by
          rw [posDef_sqrt_mul_inv hSeps, posDef_sqrt_inv_mul hSeps, Matrix.one_mul, Matrix.mul_one]
      _ = E * (E⁻¹ * CFC.sqrt (E * M * E) * E⁻¹) * E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hstep1, Matrix.mul_smul, Matrix.smul_mul]
  have hEME_psd : (E * M * E).PosSemidef := hV'V't ▸ posSemidef_mul_transpose' V'
  have hstep3 : E * M * E = (t * t) • (E * CFC.sqrt M * Seps * CFC.sqrt M * E) := by
    have hsq := congrArg (fun X ↦ X * X) hstep2
    rw [CFC.sqrt_mul_sqrt_self (E * M * E) hEME_psd.nonneg] at hsq
    calc E * M * E = (t • (E * CFC.sqrt M * E)) * (t • (E * CFC.sqrt M * E)) := hsq
      _ = (t * t) • (E * CFC.sqrt M * (E * E) * CFC.sqrt M * E) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self Seps hSeps.posSemidef.nonneg]
  have hstep4 : M = (t * t) • (CFC.sqrt M * Seps * CFC.sqrt M) := by
    calc M = (E⁻¹ * E) * M * (E * E⁻¹) := by
          rw [posDef_sqrt_inv_mul hSeps, posDef_sqrt_mul_inv hSeps, Matrix.one_mul, Matrix.mul_one]
      _ = E⁻¹ * (E * M * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (t * t) • ((E⁻¹ * E) * CFC.sqrt M * Seps * CFC.sqrt M * (E * E⁻¹)) := by
          rw [hstep3, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [posDef_sqrt_inv_mul hSeps, posDef_sqrt_mul_inv hSeps, Matrix.one_mul, Matrix.mul_one]
  have hstep5 : (1 : Matrix (Fin d_y) (Fin d_y) ℝ) = (t * t) • Seps := by
    have hconj := congrArg (fun X ↦ (CFC.sqrt M)⁻¹ * X * (CFC.sqrt M)⁻¹) hstep4
    have hL_id : (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1 := by
      calc (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹
          = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * CFC.sqrt M) * (CFC.sqrt M)⁻¹ := by
            conv_lhs => lhs; rhs; rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
        _ = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [posDef_sqrt_inv_mul hM, posDef_sqrt_mul_inv hM, Matrix.one_mul]
    have hR_id : (CFC.sqrt M)⁻¹ * ((t * t) • (CFC.sqrt M * Seps * CFC.sqrt M)) * (CFC.sqrt M)⁻¹ =
        (t * t) • Seps := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      rw [posDef_sqrt_mul_inv hM, Matrix.mul_one, ← Matrix.mul_assoc (CFC.sqrt M)⁻¹ (CFC.sqrt M),
        posDef_sqrt_inv_mul hM, Matrix.one_mul]
    rw [hL_id, hR_id] at hconj; exact hconj
  refine ⟨(t * t)⁻¹, inv_pos.mpr (mul_pos ht ht), ?_⟩
  calc Seps = (t * t)⁻¹ • ((t * t) • Seps) := by
        rw [smul_smul, inv_mul_cancel₀ (mul_pos ht ht).ne', one_smul]
    _ = (t * t)⁻¹ • 1 := by rw [← hstep5]

end Papers.arxiv_2602_05065

end
