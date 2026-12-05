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
# Hessian Eigenvalue Bounds and Exact Examples for Deep Linear Networks

Building on `Papers.arxiv-2602.05065.SpectralHelpers`, this module formalizes Corollary 3 (`cor4`
of Xu, Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable
Model*, `arXiv:2602.05065v1`), including its sharp two-sided condition-number scaling repair, a
rank-deficient counterexample showing row-surjectivity is necessary for the `√κ(Seps)` lower bound,
and the exact `d = 2` diagonal specialization, under standard Lean axioms.

## Main declarations

- **Corollary 3 (`cor4`)**: `cor4_repaired`, `cor4_rank_deficient_false`, `cor4_eq_413`.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  Corollary 3 (`cor4`, `401-420`, proof `1056-1126`, eq. 413).

## Formalization Notes

- **Corollary 3 rank deficiency** (`cor4_rank_deficient_false`): commuting `V * Vᵀ` with `Seps`
  and `Vᵀ * V` with `Sx` does not yield the `√κ(Seps)` lower bound on `λ_max(H)` without
  row-surjectivity; on `d_x = 1`, `d_y = 2`, `V = ![![1], ![0]]`, `Sx = 1`,
  `Seps σ = diag(σ^2, 1)` (`1 ≤ σ`), `λ_max(H(W, Sx)) ≤ 2 * D` for all global minima `W`.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped MatrixOrder

/-! ### Corollary 3 (`cor4`, `main.tex:401-420`, `1056-1126`) -/

/-- Corollary 3 (repaired, `cor4`, `main.tex:401-408`, `1056-1126`): under the simultaneous
eigenbasis setup `Sx = Rᵀ Λ_x R`, `Seps = L Λ_ε Lᵀ`, and `V √Sx = L Ŝ R` with strictly positive
`lamX`, `lamEps`, and `σhat`, there exist uniform constants `c₁, c₂ > 0` (depending only on
`lamX`, `σhat`, and `d`, independent of `D ≥ 2`, `L`, `R`, `lamEps`, and `U`) such that
`c₁ * D * √κ(Seps) ≤ λ_max(H(W, Sx)) ≤ c₂ * D * κ(Seps)`. -/
theorem cor4_repaired {d : ℕ} [NeZero d] (lamX σhat : Fin d → ℝ)
    (hlamX : ∀ j, 0 < lamX j) (hσhat : ∀ i, 0 < σhat i) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ} [NeZero (dims D)]
        [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
        (V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ)
        (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
        (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
        (L : Matrix (Fin (dims D)) (Fin d) ℝ)
        (R : Matrix (Fin d) (Fin (dims 0)) ℝ)
        (lamEps : Fin d → ℝ)
        (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ),
        Rᵀ * R = 1 → R * Rᵀ = 1 → Lᵀ * L = 1 → L * Lᵀ = 1 →
        (∀ i, 0 < lamEps i) →
        Sx = Rᵀ * Matrix.diagonal lamX * R →
        Seps = L * Matrix.diagonal lamEps * Lᵀ →
        V * CFC.sqrt Sx = L * Matrix.diagonal σhat * R →
        (∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1) →
        ∃ hSeps : Seps.PosDef,
          let W := sgdSolutionWeights hD Sx Seps L
            (fun i ↦ Real.sqrt (lamEps i) * σhat i) R U
          networkMap W = V ∧
            c₁ * (D : ℝ) * Real.sqrt (condNum hSeps.isHermitian) ≤
              maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian ∧
            maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian ≤
              c₂ * (D : ℝ) * condNum hSeps.isHermitian := by
  set trXVal := ∑ j : Fin d, lamX j
  set lamXMin := Finset.univ.inf' Finset.univ_nonempty lamX
  set lamXMax := Finset.univ.sup' Finset.univ_nonempty lamX
  set σhatMin := Finset.univ.inf' Finset.univ_nonempty σhat
  set σhatMax := Finset.univ.sup' Finset.univ_nonempty σhat
  set sHat := ∑ i : Fin d, σhat i
  obtain ⟨j₀⟩ := Finset.univ_nonempty (α := Fin d)
  have htrXVal : 0 < trXVal := Finset.sum_pos (fun j _ ↦ hlamX j) Finset.univ_nonempty
  have hlamXMin : 0 < lamXMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hlamX j
  have hlamXMax : 0 < lamXMax := (hlamX j₀).trans_le (Finset.le_sup' lamX (Finset.mem_univ j₀))
  have hσhatMin : 0 < σhatMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσhat i
  have hσhatMax : 0 < σhatMax := (hσhat j₀).trans_le (Finset.le_sup' σhat (Finset.mem_univ j₀))
  have hsHat : 0 < sHat := Finset.sum_pos (fun i _ ↦ hσhat i) Finset.univ_nonempty
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast NeZero.pos d
  let c₁ := min ((1 / 3 : ℝ) * min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2)
    ((1 / 2 : ℝ) * lamXMin * σhatMin * (Real.sqrt trXVal)⁻¹)
  let c₂ := max σhatMin⁻¹ 1 * max ((d : ℝ) * trXVal) 1 * σhatMax ^ 2 +
    max sHat 1 * max trXVal 1 * σhatMax +
    max sHat 1 * (d : ℝ) * max trXVal⁻¹ 1 * σhatMax * lamXMax
  refine ⟨c₁, c₂, ?_, ?_, fun {D} hD {dims} _ _ _ V Sx Seps L R lamEps U hRtR hRRt hLtL hLLt
      hlamEps hSx hSeps_eq hV hU ↦ ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · positivity
  · have hSeps : Seps.PosDef := hSeps_eq ▸ posDef_conj_diagonal' L hLLt lamEps hlamEps
    set σ := fun i : Fin d ↦ Real.sqrt (lamEps i) * σhat i
    have hσ : ∀ i, 0 < σ i := fun i ↦ mul_pos (Real.sqrt_pos.mpr (hlamEps i)) (hσhat i)
    have hV_mul : CFC.sqrt Seps * V * CFC.sqrt Sx = L * Matrix.diagonal σ * R := by
      have hsq : CFC.sqrt Seps = L * Matrix.diagonal (fun i ↦ Real.sqrt (lamEps i)) * Lᵀ := by
        rw [hSeps_eq]; exact sqrt_conj_diagonal' L hLtL lamEps fun i ↦ (hlamEps i).le
      calc CFC.sqrt Seps * V * CFC.sqrt Sx
          = CFC.sqrt Seps * (V * CFC.sqrt Sx) := by simp only [Matrix.mul_assoc]
        _ = (L * Matrix.diagonal (fun i ↦ Real.sqrt (lamEps i)) * (Lᵀ * L)) *
              Matrix.diagonal σhat * R := by rw [hsq, hV]; simp only [Matrix.mul_assoc]
        _ = L * (Matrix.diagonal (fun i ↦ Real.sqrt (lamEps i)) * Matrix.diagonal σhat) * R := by
            rw [hLtL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    have hexact := theorem_max_eig_sgd_exact hD V Sx Seps L R lamX lamEps σ U
      hRtR hRRt hLtL hLLt hlamX hlamEps hσ hSx hSeps_eq hV_mul hU
    dsimp only at hexact; refine ⟨hSeps, hexact.1, ?_⟩
    set s := ∑ i : Fin d, σ i
    set maxRatio := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ σ i / lamEps i)
    set trEps := Seps.trace; set trX := Sx.trace
    set lmax := Finset.univ.sup' Finset.univ_nonempty lamEps
    set lmin := Finset.univ.inf' Finset.univ_nonempty lamEps
    have hlmax_eq : maxEig hSeps.isHermitian = lmax :=
      maxEig_conj_diagonal hSeps.isHermitian L hLtL hLLt lamEps hSeps_eq
    have hlmin_eq : minEig hSeps.isHermitian = lmin :=
      minEig_conj_diagonal hSeps.isHermitian L hLtL hLLt lamEps hSeps_eq
    have hlmin : 0 < lmin := hlmin_eq ▸ minEig_pos_of_posDef hSeps
    have hlmax : 0 < lmax := hlmax_eq ▸ maxEig_pos_of_posDef hSeps
    have hκ_eq : condNum hSeps.isHermitian = lmax / lmin := by
      rw [condNum_def, hlmax_eq, hlmin_eq]
    have hκ1 : 1 ≤ lmax / lmin := hκ_eq ▸ one_le_condNum_of_posDef hSeps
    have hκ0 : 0 ≤ lmax / lmin := zero_le_one.trans hκ1
    have hsqrtκ_le : Real.sqrt (lmax / lmin) ≤ lmax / lmin := by
      rw [Real.sqrt_le_iff]; exact ⟨hκ0, by nlinarith⟩
    have htrX_eq : trX = trXVal := by
      dsimp only [trX]; rw [hSx]
      simpa [Matrix.transpose_transpose] using trace_conj_diagonal' Rᵀ (by simpa using hRRt) lamX
    have htrEps_eq : trEps = ∑ i : Fin d, lamEps i := by
      dsimp only [trEps]; rw [hSeps_eq]; exact trace_conj_diagonal' L hLtL lamEps
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lamEps
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lamEps
    have htrEps_lo : lmax ≤ trEps := by
      rw [htrEps_eq, show lmax = lamEps iMax from hiMax]
      exact Finset.single_le_sum (fun i _ ↦ (hlamEps i).le) (Finset.mem_univ iMax)
    have htrEps_hi : trEps ≤ (d : ℝ) * lmax := by
      rw [htrEps_eq]
      calc ∑ i : Fin d, lamEps i ≤ ∑ _i : Fin d, lmax :=
            Finset.sum_le_sum fun i _ ↦ Finset.le_sup' lamEps (Finset.mem_univ i)
        _ = (d : ℝ) * lmax := by simp
    have hlmin_le_tr : lmin ≤ trEps :=
      (Finset.inf'_le lamEps (Finset.mem_univ iMax)).trans (hiMax.symm ▸ htrEps_lo)
    have hs_lo : Real.sqrt lmax * σhatMin ≤ s := by
      calc Real.sqrt lmax * σhatMin ≤ Real.sqrt (lamEps iMax) * σhat iMax := by
            rw [show lmax = lamEps iMax from hiMax]
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le σhat (Finset.mem_univ iMax))
              (Real.sqrt_nonneg _)
        _ ≤ s := Finset.single_le_sum (fun i _ ↦ (hσ i).le) (Finset.mem_univ iMax)
    have hs_hi : s ≤ Real.sqrt lmax * sHat := by
      calc s = ∑ i : Fin d, Real.sqrt (lamEps i) * σhat i := rfl
        _ ≤ ∑ i : Fin d, Real.sqrt lmax * σhat i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (Finset.le_sup' lamEps (Finset.mem_univ i))) (hσhat i).le
        _ = Real.sqrt lmax * sHat := (Finset.mul_sum _ _ _).symm
    have hratio_eq : ∀ i : Fin d, σ i / lamEps i = σhat i * (Real.sqrt (lamEps i))⁻¹ := fun i ↦ by
      dsimp only [σ]; rw [div_eq_mul_inv, mul_comm (Real.sqrt _), mul_assoc,
        mul_comm (Real.sqrt _), inv_mul_sqrt_eq_inv_sqrt (hlamEps i)]
    have hratio_hi : maxRatio ≤ σhatMax * (Real.sqrt lmin)⁻¹ :=
      Finset.sup'_le _ _ fun i _ ↦ by
        rw [hratio_eq]
        exact mul_le_mul (Finset.le_sup' σhat (Finset.mem_univ i))
          ((inv_le_inv₀ (Real.sqrt_pos.mpr (hlamEps i)) (Real.sqrt_pos.mpr hlmin)).mpr
            (Real.sqrt_le_sqrt (Finset.inf'_le lamEps (Finset.mem_univ i)))) (by positivity)
          hσhatMax.le
    have hratio_lo : σhatMin * (Real.sqrt lmin)⁻¹ ≤ maxRatio := by
      have h1 : σhatMin * (Real.sqrt lmin)⁻¹ ≤ σ iMin / lamEps iMin := by
        rw [hratio_eq, show lmin = lamEps iMin from hiMin]
        exact mul_le_mul_of_nonneg_right
          (Finset.inf'_le σhat (Finset.mem_univ iMin)) (by positivity)
      exact h1.trans (Finset.le_sup' (fun i : Fin d ↦ σ i / lamEps i) (Finset.mem_univ iMin))
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have he10 : 0 ≤ ((D : ℝ) - 2) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    have he11 : ((D : ℝ) - 2) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hDpos.le
    have he20 : 0 ≤ (1 : ℝ) / (D : ℝ) := div_nonneg zero_le_one hDpos.le
    have he21 : (1 : ℝ) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ hD1 hDpos.le
    have he30 : 0 ≤ (2 : ℝ) / (D : ℝ) := div_nonneg zero_le_two hDpos.le
    have he31 : (2 : ℝ) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ hD2 hDpos.le
    have he40 : 0 ≤ ((D : ℝ) - 1) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    have he41 : ((D : ℝ) - 1) / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hDpos.le
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
    have htrEps_pos : 0 < trEps := lt_of_lt_of_le hlmax htrEps_lo
    have htrX_pos : 0 < trX := htrX_eq ▸ htrXVal
    have hmaxRatio_pos : 0 < maxRatio := lt_of_lt_of_le (by positivity) hratio_lo
    have hD2_nn : 0 ≤ (D : ℝ) - 2 := by linarith
    rw [hexact.2, hκ_eq]
    constructor
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ iMax))
      have hT1_nn : 0 ≤ ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) *
          (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) * maxRatio * σ iMax :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD2_nn (Real.rpow_nonneg hs_pos.le _))
          (Real.rpow_nonneg (mul_nonneg htrEps_pos.le htrX_pos.le) _)) hmaxRatio_pos.le)
          (hσ iMax).le
      have hT2_nn : 0 ≤ s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ (-((D : ℝ) - 1) / (D : ℝ)) *
          trX ^ ((1 : ℝ) / (D : ℝ)) * σ iMax :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
          (Real.rpow_nonneg htrEps_pos.le _)) (Real.rpow_nonneg htrX_pos.le _)) (hσ iMax).le
      have hT3_nn : 0 ≤ s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
          trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamX iMax :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
          (Real.rpow_nonneg htrEps_pos.le _)) (Real.rpow_nonneg htrX_pos.le _))
          hmaxRatio_pos.le) (hlamX iMax).le
      by_cases hDeq2 : D = 2
      · have hD_r : (D : ℝ) = 2 := by exact_mod_cast hDeq2
        have hT3 : c₁ * (D : ℝ) * Real.sqrt (lmax / lmin) ≤
            s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
              trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamX iMax := by
          have hc₁_le : c₁ * (D : ℝ) ≤ lamXMin * σhatMin * (Real.sqrt trXVal)⁻¹ := by
            calc c₁ * (D : ℝ) ≤ ((1 / 2 : ℝ) * lamXMin * σhatMin * (Real.sqrt trXVal)⁻¹) * 2 :=
                  mul_le_mul (min_le_right _ _) hD_r.le hDpos.le (by positivity)
              _ = _ := by ring
          calc c₁ * (D : ℝ) * Real.sqrt (lmax / lmin)
              ≤ (lamXMin * σhatMin * (Real.sqrt trXVal)⁻¹) * Real.sqrt (lmax / lmin) :=
                mul_le_mul_of_nonneg_right hc₁_le (Real.sqrt_nonneg _)
            _ = 1 * Real.sqrt lmax * (Real.sqrt trXVal)⁻¹ * (σhatMin * (Real.sqrt lmin)⁻¹) *
                  lamXMin := by rw [Real.sqrt_div hlmax.le, div_eq_mul_inv]; ring
            _ ≤ s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
                  trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamX iMax := by
                have hs0' : s ^ (((D : ℝ) - 2) / (D : ℝ)) = 1 := by
                  rw [hD_r]; norm_num
                have htr1 : Real.sqrt lmax ≤ trEps ^ ((1 : ℝ) / (D : ℝ)) := by
                  rw [hD_r, Real.sqrt_eq_rpow]
                  exact Real.rpow_le_rpow hlmax.le htrEps_lo (by norm_num)
                have htr2 : (Real.sqrt trXVal)⁻¹ = trX ^ (-((D : ℝ) - 1) / (D : ℝ)) := by
                  rw [hD_r, htrX_eq, Real.sqrt_eq_rpow, ← Real.rpow_neg htrXVal.le]; norm_num
                rw [hs0', htr2]
                exact mul_le_mul (mul_le_mul (mul_le_mul
                  (mul_le_mul_of_nonneg_left htr1 zero_le_one)
                  le_rfl (by positivity) (by positivity)) hratio_lo (by positivity) (by positivity))
                  (Finset.inf'_le lamX (Finset.mem_univ iMax)) hlamXMin.le (by positivity)
        have hsum := add_le_add (add_le_add hT1_nn hT2_nn) hT3
        linarith
      · have hD3 : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 3 ≤ D)
        have hc₁_le : c₁ * (D : ℝ) ≤
            ((D : ℝ) - 2) * (min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2) := by
          calc c₁ * (D : ℝ) ≤ ((1 / 3 : ℝ) * min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2) * (D : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hDpos.le
            _ = ((D : ℝ) / 3) * (min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2) := by ring
            _ ≤ ((D : ℝ) - 2) * (min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hs_pow : lmax ^ (-(1 : ℝ) / (D : ℝ)) * min sHat⁻¹ 1 ≤ s ^ (-(2 : ℝ) / (D : ℝ)) := by
          have hexp1 : (1 / 2 : ℝ) * (-(2 : ℝ) / (D : ℝ)) = -(1 : ℝ) / (D : ℝ) := by ring
          have hexp2 : -((2 : ℝ) / (D : ℝ)) = -(2 : ℝ) / (D : ℝ) := (neg_div _ _).symm
          calc lmax ^ (-(1 : ℝ) / (D : ℝ)) * min sHat⁻¹ 1
              ≤ lmax ^ (-(1 : ℝ) / (D : ℝ)) * sHat ^ (-((2 : ℝ) / (D : ℝ))) :=
                mul_le_mul_of_nonneg_left (min_inv_le_rpow_neg hsHat he30 he31) (by positivity)
            _ = (Real.sqrt lmax * sHat) ^ (-(2 : ℝ) / (D : ℝ)) := by
                rw [Real.mul_rpow (Real.sqrt_nonneg _) hsHat.le, Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hlmax.le, hexp1, hexp2]
            _ ≤ s ^ (-(2 : ℝ) / (D : ℝ)) := Real.rpow_le_rpow_of_nonpos hs_pos hs_hi
                (div_nonpos_of_nonpos_of_nonneg (by norm_num) hDpos.le)
        have htr_pow : lmax ^ ((1 : ℝ) / (D : ℝ)) * min trXVal 1 ≤
            (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) := by
          calc lmax ^ ((1 : ℝ) / (D : ℝ)) * min trXVal 1
              ≤ lmax ^ ((1 : ℝ) / (D : ℝ)) * trXVal ^ ((1 : ℝ) / (D : ℝ)) :=
                mul_le_mul_of_nonneg_left (min_le_rpow htrXVal he20 he21) (by positivity)
            _ = (lmax * trX) ^ ((1 : ℝ) / (D : ℝ)) := by
                rw [htrX_eq, Real.mul_rpow hlmax.le htrXVal.le]
            _ ≤ (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) := Real.rpow_le_rpow (by positivity)
                (mul_le_mul_of_nonneg_right htrEps_lo (htrX_eq ▸ htrXVal.le)) he20
        have hσ_iMax : Real.sqrt lmax * σhatMin ≤ σ iMax := by
          dsimp only [σ]; rw [show lmax = lamEps iMax from hiMax]
          exact mul_le_mul_of_nonneg_left
            (Finset.inf'_le σhat (Finset.mem_univ iMax)) (by positivity)
        have hl_zero :=
          rpow_cancel_two hlmax (show -(1 : ℝ) / (D : ℝ) + (1 : ℝ) / (D : ℝ) = 0 by ring)
        have hT1 : c₁ * (D : ℝ) * Real.sqrt (lmax / lmin) ≤
            ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) *
              maxRatio * σ iMax := by
          calc c₁ * (D : ℝ) * Real.sqrt (lmax / lmin)
              ≤ ((D : ℝ) - 2) * (min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2) *
                  Real.sqrt (lmax / lmin) := mul_le_mul_of_nonneg_right hc₁_le (Real.sqrt_nonneg _)
            _ = ((D : ℝ) - 2) * (lmax ^ (-(1 : ℝ) / (D : ℝ)) * min sHat⁻¹ 1) *
                  (lmax ^ ((1 : ℝ) / (D : ℝ)) * min trXVal 1) *
                  (σhatMin * (Real.sqrt lmin)⁻¹) * (Real.sqrt lmax * σhatMin) := by
                rw [Real.sqrt_div hlmax.le, div_eq_mul_inv]
                have hmul1 : lmax ^ (-(1 : ℝ) / (D : ℝ)) * lmax ^ ((1 : ℝ) / (D : ℝ)) *
                    (Real.sqrt lmax * (Real.sqrt lmin)⁻¹) =
                    Real.sqrt lmax * (Real.sqrt lmin)⁻¹ := by
                  rw [hl_zero, one_mul]
                calc _ = ((D : ℝ) - 2) * (min sHat⁻¹ 1 * min trXVal 1 * σhatMin ^ 2) *
                        (Real.sqrt lmax * (Real.sqrt lmin)⁻¹) := by ring
                  _ = _ := by rw [← hmul1]; ring
            _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul
                  (mul_le_mul_of_nonneg_left hs_pow (by linarith))
                  htr_pow (by positivity) (by positivity))
                  hratio_lo (by positivity) (by positivity))
                  hσ_iMax (by positivity) (by positivity)
        linarith
    · rw [Finset.sup'_le_iff]; intro j _
      have hσ_j : σ j ≤ Real.sqrt lmax * σhatMax :=
        mul_le_mul (Real.sqrt_le_sqrt (Finset.le_sup' lamEps (Finset.mem_univ j)))
          (Finset.le_sup' σhat (Finset.mem_univ j)) (hσhat j).le (Real.sqrt_nonneg _)
      have hlamX_j : lamX j ≤ lamXMax := Finset.le_sup' lamX (Finset.mem_univ j)
      have hs_neg : s ^ (-(2 : ℝ) / (D : ℝ)) ≤ lmax ^ (-(1 : ℝ) / (D : ℝ)) * max σhatMin⁻¹ 1 := by
        calc s ^ (-(2 : ℝ) / (D : ℝ)) ≤ (Real.sqrt lmax * σhatMin) ^ (-(2 : ℝ) / (D : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hs_lo
                (div_nonpos_of_nonpos_of_nonneg (by norm_num) hDpos.le)
          _ = lmax ^ (-(1 : ℝ) / (D : ℝ)) * σhatMin ^ (-((2 : ℝ) / (D : ℝ))) := by
              rw [neg_div, Real.mul_rpow (Real.sqrt_nonneg _) hσhatMin.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hlmax.le]; congr 2; ring
          _ ≤ lmax ^ (-(1 : ℝ) / (D : ℝ)) * max σhatMin⁻¹ 1 :=
              mul_le_mul_of_nonneg_left (rpow_neg_le_max_inv hσhatMin he30 he31) (by positivity)
      have htr_pos : (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) ≤
          max ((d : ℝ) * trXVal) 1 * lmax ^ ((1 : ℝ) / (D : ℝ)) := by
        calc (trEps * trX) ^ ((1 : ℝ) / (D : ℝ))
            ≤ (((d : ℝ) * trXVal) * lmax) ^ ((1 : ℝ) / (D : ℝ)) :=
              Real.rpow_le_rpow (mul_nonneg htrEps_pos.le htrX_pos.le)
                (by rw [htrX_eq]; nlinarith [htrEps_hi]) he20
          _ = ((d : ℝ) * trXVal) ^ ((1 : ℝ) / (D : ℝ)) * lmax ^ ((1 : ℝ) / (D : ℝ)) :=
              Real.mul_rpow (by positivity) hlmax.le
          _ ≤ max ((d : ℝ) * trXVal) 1 * lmax ^ ((1 : ℝ) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right (rpow_le_max (by positivity) he20 he21) (by positivity)
      have hs_pos' : s ^ (((D : ℝ) - 2) / (D : ℝ)) ≤
          lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * max sHat 1 := by
        calc s ^ (((D : ℝ) - 2) / (D : ℝ)) ≤ (Real.sqrt lmax * sHat) ^ (((D : ℝ) - 2) / (D : ℝ)) :=
              Real.rpow_le_rpow hs_pos.le hs_hi he10
          _ = lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * sHat ^ (((D : ℝ) - 2) / (D : ℝ)) := by
              rw [Real.mul_rpow (Real.sqrt_nonneg _) hsHat.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hlmax.le]; ring_nf
          _ ≤ lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * max sHat 1 :=
              mul_le_mul_of_nonneg_left (rpow_le_max hsHat.le he10 he11) (by positivity)
      have hT1_hi : ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) *
          (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) * maxRatio * σ j ≤
          (max σhatMin⁻¹ 1 * max ((d : ℝ) * trXVal) 1 * σhatMax ^ 2) * (D : ℝ) * (lmax / lmin) := by
        have hl0 := rpow_cancel_two hlmax (show -(1 : ℝ) / (D : ℝ) + (1 : ℝ) / (D : ℝ) = 0 by ring)
        calc _ ≤ (D : ℝ) * (lmax ^ (-(1 : ℝ) / (D : ℝ)) * max σhatMin⁻¹ 1) *
                (max ((d : ℝ) * trXVal) 1 * lmax ^ ((1 : ℝ) / (D : ℝ))) *
                (σhatMax * (Real.sqrt lmin)⁻¹) * (Real.sqrt lmax * σhatMax) :=
              mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hs_neg
                (Real.rpow_nonneg hs_pos.le _) hDpos.le) htr_pos
                (Real.rpow_nonneg (mul_nonneg htrEps_pos.le htrX_pos.le) _) (by positivity))
                hratio_hi hmaxRatio_pos.le (by positivity)) hσ_j (hσ j).le (by positivity)
          _ = (max σhatMin⁻¹ 1 * max ((d : ℝ) * trXVal) 1 * σhatMax ^ 2) * (D : ℝ) *
                ((lmax ^ (-(1 : ℝ) / (D : ℝ)) * lmax ^ ((1 : ℝ) / (D : ℝ))) *
                  Real.sqrt (lmax / lmin)) := by
              rw [Real.sqrt_div hlmax.le, div_eq_mul_inv]; ring
          _ ≤ _ := by
              rw [hl0, one_mul]
              exact mul_le_mul_of_nonneg_left hsqrtκ_le (by positivity)
      have hT2_hi : s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ (-((D : ℝ) - 1) / (D : ℝ)) *
          trX ^ ((1 : ℝ) / (D : ℝ)) * σ j ≤
          (max sHat 1 * max trXVal 1 * σhatMax) * (D : ℝ) * (lmax / lmin) := by
        have hκ_p : lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * Real.sqrt lmax *
            lmin ^ (-((D : ℝ) - 1) / (D : ℝ)) ≤ lmax / lmin := by
          have hl : lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * Real.sqrt lmax =
              lmax ^ (((D : ℝ) - 1) / (D : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlmax]
            congr 1; field_simp [hDpos.ne']; ring
          rw [hl, neg_div, Real.rpow_neg hlmin.le, ← div_eq_mul_inv,
            ← Real.div_rpow hlmax.le hlmin.le]
          exact (rpow_le_max hκ0 he40 he41).trans_eq (max_eq_left hκ1)
        calc _ ≤ (lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * max sHat 1) *
                lmin ^ (-((D : ℝ) - 1) / (D : ℝ)) * max trXVal 1 * (Real.sqrt lmax * σhatMax) :=
              mul_le_mul (mul_le_mul (mul_le_mul hs_pos'
                (Real.rpow_le_rpow_of_nonpos hlmin hlmin_le_tr (by rw [neg_div]; linarith [he40]))
                (Real.rpow_nonneg htrEps_pos.le _) (by positivity))
                (by rw [htrX_eq]; exact rpow_le_max htrXVal.le he20 he21)
                (Real.rpow_nonneg htrX_pos.le _) (by positivity)) hσ_j (hσ j).le (by positivity)
          _ = (max sHat 1 * max trXVal 1 * σhatMax) *
                (lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * Real.sqrt lmax *
                  lmin ^ (-((D : ℝ) - 1) / (D : ℝ))) := by ring
          _ ≤ (max sHat 1 * max trXVal 1 * σhatMax) * (1 * (lmax / lmin)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hκ_p (by positivity)
          _ ≤ _ := (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hD1 hκ0) (by positivity)).trans_eq (by ring)
      have hT3_hi : s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
          trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamX j ≤
          (max sHat 1 * (d : ℝ) * max trXVal⁻¹ 1 * σhatMax * lamXMax) *
            (D : ℝ) * (lmax / lmin) := by
        have htrEps_p : trEps ^ ((1 : ℝ) / (D : ℝ)) ≤ (d : ℝ) * lmax ^ ((1 : ℝ) / (D : ℝ)) := by
          calc trEps ^ ((1 : ℝ) / (D : ℝ)) ≤ ((d : ℝ) * lmax) ^ ((1 : ℝ) / (D : ℝ)) :=
                Real.rpow_le_rpow (by linarith [hlmax]) htrEps_hi he20
            _ = (d : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * lmax ^ ((1 : ℝ) / (D : ℝ)) :=
                Real.mul_rpow hd_pos.le hlmax.le
            _ ≤ (d : ℝ) * lmax ^ ((1 : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_right
                ((rpow_le_max hd_pos.le he20 he21).trans_eq (max_eq_left hd1)) (by positivity)
        have hκ_p : lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * lmax ^ ((1 : ℝ) / (D : ℝ)) *
            (Real.sqrt lmin)⁻¹ ≤ lmax / lmin := by
          rw [← Real.rpow_add hlmax, show (((D : ℝ) - 2) / (D : ℝ)) / 2 + (1 : ℝ) / (D : ℝ) =
            (1 / 2 : ℝ) by field_simp [hDpos.ne']; ring,
            ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div hlmax.le]
          exact hsqrtκ_le
        calc _ ≤ (lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * max sHat 1) *
                ((d : ℝ) * lmax ^ ((1 : ℝ) / (D : ℝ))) * max trXVal⁻¹ 1 *
                (σhatMax * (Real.sqrt lmin)⁻¹) * lamXMax :=
              mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hs_pos' htrEps_p
                (Real.rpow_nonneg htrEps_pos.le _) (by positivity))
                (by rw [htrX_eq, neg_div]; exact rpow_neg_le_max_inv htrXVal he40 he41)
                (Real.rpow_nonneg htrX_pos.le _) (by positivity))
                hratio_hi hmaxRatio_pos.le (by positivity))
                hlamX_j (hlamX j).le (by positivity)
          _ = (max sHat 1 * (d : ℝ) * max trXVal⁻¹ 1 * σhatMax * lamXMax) *
                (lmax ^ ((((D : ℝ) - 2) / (D : ℝ)) / 2) * lmax ^ ((1 : ℝ) / (D : ℝ)) *
                  (Real.sqrt lmin)⁻¹) := by ring
          _ ≤ (max sHat 1 * (d : ℝ) * max trXVal⁻¹ 1 * σhatMax * lamXMax) *
                (1 * (lmax / lmin)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hκ_p (by positivity)
          _ ≤ _ := (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hD1 hκ0) (by positivity)).trans_eq (by ring)
      calc _ = ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) *
              maxRatio * σ j +
              s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ (-((D : ℝ) - 1) / (D : ℝ)) *
                trX ^ ((1 : ℝ) / (D : ℝ)) * σ j +
              s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
                trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamX j := by ring
        _ ≤ _ := (add_le_add (add_le_add hT1_hi hT2_hi) hT3_hi).trans_eq (by
              dsimp only [c₂]; ring)

/-- Erratum to Corollary 3 (`cor4`): when `V * Sx * Vᵀ` is rank-deficient, the commutation
hypotheses `(V * Vᵀ) * Seps = Seps * (V * Vᵀ)` and `(Vᵀ * V) * Sx = Sx * (Vᵀ * V)` hold on
`d_x = 1, d_y = 2, V = ![![1], ![0]], Sx = 1, Seps σ = diag(σ^2, 1)` (`1 ≤ σ`), yet
`λ_max(H(W, Sx)) ≤ 2 * D` for every global minimum `W` of `linearNetFluctuation`, refuting the
`c₁ * D * √κ(Seps)` lower bound without row-surjectivity. -/
theorem cor4_rank_deficient_false :
    let V : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let Sx : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Seps : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ↦ Matrix.diagonal ![σ ^ 2, 1]
    let dims : ℕ → ℕ := fun k ↦ Nat.casesOn k 0 (fun _ ↦ 1) + 1
    Sx.PosDef ∧
      (∀ σ : ℝ, (V * Vᵀ) * Seps σ = Seps σ * (V * Vᵀ)) ∧
      (Vᵀ * V) * Sx = Sx * (Vᵀ * V) ∧
      (∀ (n : ℕ) (σ : ℝ), 1 ≤ σ →
        ∃ hSeps : (Seps σ).PosDef,
          Real.sqrt (condNum hSeps.isHermitian) = σ ∧
          (∃ W : WeightTuple (n + 2) dims, networkMap W = V ∧
            ∀ W' : WeightTuple (n + 2) dims, networkMap W' = V →
              linearNetFluctuation W Sx (Seps σ) ≤ linearNetFluctuation W' Sx (Seps σ)) ∧
          ∀ W : WeightTuple (n + 2) dims, networkMap W = V →
            (∀ W' : WeightTuple (n + 2) dims, networkMap W' = V →
              linearNetFluctuation W Sx (Seps σ) ≤ linearNetFluctuation W' Sx (Seps σ)) →
            maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian ≤ 2 * ((n + 2 : ℕ) : ℝ)) ∧
      (¬ ∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ (n : ℕ) (σ : ℝ) (_hσ : 1 ≤ σ) (hSeps : (Seps σ).PosDef)
          (W : WeightTuple (n + 2) dims), networkMap W = V →
          (∀ W' : WeightTuple (n + 2) dims, networkMap W' = V →
            linearNetFluctuation W Sx (Seps σ) ≤ linearNetFluctuation W' Sx (Seps σ)) →
          c₁ * ((n + 2 : ℕ) : ℝ) * Real.sqrt (condNum hSeps.isHermitian) ≤
            maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian) := by
  intro V Sx Seps dims
  obtain ⟨hSx, _, hcomm1, hcomm2, hσ_main⟩ := rank_deficient_example_props
  have hmain : ∀ (n : ℕ) (σ : ℝ), 1 ≤ σ →
      ∃ hSeps : (Seps σ).PosDef, Real.sqrt (condNum hSeps.isHermitian) = σ ∧
        (∃ W : WeightTuple (n + 2) dims, networkMap W = V ∧
          ∀ W' : WeightTuple (n + 2) dims, networkMap W' = V →
            linearNetFluctuation W Sx (Seps σ) ≤ linearNetFluctuation W' Sx (Seps σ)) ∧
        ∀ W : WeightTuple (n + 2) dims, networkMap W = V →
          (∀ W' : WeightTuple (n + 2) dims, networkMap W' = V →
            linearNetFluctuation W Sx (Seps σ) ≤ linearNetFluctuation W' Sx (Seps σ)) →
          maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian ≤
            2 * ((n + 2 : ℕ) : ℝ) := by
    intro n σ hσ
    have hσ_pos : 0 < σ := by linarith
    obtain ⟨hSeps, hcond, hsgd_le⟩ := hσ_main σ hσ
    have hD' : 2 ≤ n + 2 := by omega
    have hsqrtSeps : CFC.sqrt (Seps σ) = Matrix.diagonal ![σ, 1] := by
      rw [show Seps σ = Matrix.diagonal ![σ ^ 2, (1 : ℝ)] from rfl,
        cfc_sqrt_diagonal (fun i ↦ by fin_cases i <;> [exact sq_nonneg σ; exact zero_le_one])]
      congr 1; funext i; fin_cases i <;> simp [Real.sqrt_sq hσ_pos.le]
    have hV' : effectiveTeacher V Sx (Seps σ) =
        V * Matrix.diagonal (fun _ : Fin 1 ↦ σ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [effectiveTeacher_def, hsqrtSeps, show Sx = 1 from rfl, CFC.sqrt_one, Matrix.mul_one,
        Matrix.mul_one]
      ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [V]
    have hV'_ne : effectiveTeacher V Sx (Seps σ) ≠ 0 := fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h
      rw [hV', Matrix.mul_one, Matrix.mul_diagonal] at h00
      simp [V] at h00; linarith
    have hVtV : Vᵀ * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      fin_cases i; fin_cases j; simp [V]
    have hU : ∀ m, 1 ≤ m → m < n + 2 →
        (stdFrame' (dims m) 1)ᵀ * stdFrame' (dims m) 1 = 1 := fun m hm1 _ ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      exact stdFrame'_transpose_mul_self (by simp [dims])
    let W₀ := sgdSolutionWeights hD' Sx (Seps σ) V (fun _ ↦ σ) 1
      (fun k ↦ stdFrame' (dims k) 1)
    obtain ⟨hW₀_net, hW₀_fluc⟩ := lemma_deep_linear_achieved hD' hSx hSeps hVtV
      (by rw [Matrix.transpose_one, Matrix.mul_one]) (fun _ ↦ hσ_pos) hV' hU
    refine ⟨hSeps, hcond, ⟨W₀, hW₀_net, fun W' hW' ↦ hW₀_fluc ▸
      lemma_deep_linear_fluctuation_ge hD' hSx.posSemidef hSeps.posSemidef
        (posDef_trace_pos zero_lt_one hSx) (posDef_trace_pos (by decide) hSeps) hW'⟩,
      fun W hW hmin ↦ ?_⟩
    have hwidth : ∀ m, 1 ≤ m → m < n + 2 →
        (effectiveTeacher V Sx (Seps σ)).rank ≤ dims m := fun m hm1 _ ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      exact le_trans (effectiveTeacher V Sx (Seps σ)).rank_le_card_width (by simp [dims])
    calc maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian
        ≤ (linearNetHessian W Sx).trace := maxEigOn_le_trace (linearNetHessian_posSemidef W Sx)
      _ = linearNetSharpness W Sx := linearNetHessian_trace W hSx.posSemidef
      _ = sgdSharpnessFormula (n + 2) V Sx (Seps σ) :=
          theorem_main_sharpness hD' hSx hSeps hV'_ne hwidth hW hmin
      _ ≤ 2 * ((n + 2 : ℕ) : ℝ) := hsgd_le (n + 2) hD'
  refine ⟨hSx, hcomm1, hcomm2, hmain, ?_⟩
  rintro ⟨c₁, hc₁, hbd⟩
  obtain ⟨hSeps, hcond, ⟨W, hW_net, hW_min⟩, hle⟩ := hmain 0 (max 1 (3 / c₁)) (le_max_left _ _)
  have h1 := hbd 0 (max 1 (3 / c₁)) (le_max_left _ _) hSeps W hW_net hW_min
  have h2 := hle W hW_net hW_min
  rw [hcond] at h1
  have h3 : 3 ≤ max 1 (3 / c₁) * c₁ := (div_le_iff₀ hc₁).mp (le_max_right _ _)
  norm_num at h1 h2; linarith

/-- Corollary 3 illustrative example (eq. 413 of `main.tex`): for `d = 2`, `V = I`, `Sx = I`,
and `Seps σ = diag(1, σ^2)` (`0 < σ`), the exact largest Hessian eigenvalue at the SGD solution
satisfies eq. (413), is invariant under `σ ↔ σ⁻¹`, attains `D` at `σ = 1`, and strictly exceeds `D`
for `σ ≠ 1`. -/
theorem cor4_eq_413 {D : ℕ} [NeZero D] (hD : 2 ≤ D) {σ : ℝ} (hσ : 0 < σ) :
    let dims : ℕ → ℕ := fun _ ↦ 2
    let Seps : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1, t ^ 2]
    let W : ℝ → WeightTuple D dims := fun t ↦
      sgdSolutionWeights hD 1 (Seps t) 1 ![1, t] 1 (fun _ ↦ 1)
    networkMap (W σ) = 1 ∧
      maxEigOn (linearNetHessian_posSemidef (W σ) 1).isHermitian =
        ((D : ℝ) - 2) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
            (1 + σ) ^ (-(2 : ℝ) / (D : ℝ)) * (1 + σ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) *
            max 1 σ⁻¹ * max 1 σ +
          (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (1 + σ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (1 + σ ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * max 1 σ +
          (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (1 + σ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (1 + σ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * max 1 σ⁻¹ ∧
      maxEigOn (linearNetHessian_posSemidef (W σ⁻¹) 1).isHermitian =
        maxEigOn (linearNetHessian_posSemidef (W σ) 1).isHermitian ∧
      maxEigOn (linearNetHessian_posSemidef (W 1) 1).isHermitian = (D : ℝ) ∧
      (σ ≠ 1 → (D : ℝ) < maxEigOn (linearNetHessian_posSemidef (W σ) 1).isHermitian) := by
  intro dims Seps W
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hhu : Finset.univ = ({0, 1} : Finset (Fin 2)) := by decide
  have hexact : ∀ {t : ℝ}, 0 < t →
      networkMap (W t) = 1 ∧
      maxEigOn (linearNetHessian_posSemidef (W t) 1).isHermitian =
        ((D : ℝ) - 2) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
            (1 + t) ^ (-(2 : ℝ) / (D : ℝ)) * (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) *
            max 1 t⁻¹ * max 1 t +
          (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * max 1 t +
          (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * max 1 t⁻¹ := by
    intro t ht
    have hlamEps : ∀ i : Fin 2, 0 < (![1, t ^ 2] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> [exact zero_lt_one; exact sq_pos_of_pos ht]
    have hσv : ∀ i : Fin 2, 0 < (![1, t] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> [exact zero_lt_one; exact ht]
    have hsqrtSeps : CFC.sqrt (Seps t) = Matrix.diagonal ![1, t] := by
      rw [show Seps t = Matrix.diagonal ![1, t ^ 2] from rfl,
        cfc_sqrt_diagonal (fun i ↦ by fin_cases i <;> [exact zero_le_one; exact sq_nonneg t])]
      congr 1; funext i; fin_cases i <;> simp [Real.sqrt_sq ht.le]
    have hV : CFC.sqrt (Seps t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * CFC.sqrt 1 =
        1 * Matrix.diagonal ![1, t] * 1 := by
      rw [hsqrtSeps, CFC.sqrt_one, Matrix.mul_one, Matrix.one_mul]
    have haligned : ∃ j₀ : Fin 2, (![1, t] : Fin 2 → ℝ) j₀ =
          Finset.univ.sup' Finset.univ_nonempty ![1, t] ∧
        (fun _ : Fin 2 ↦ (1 : ℝ)) j₀ =
          Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      by_cases ht1 : t ≤ 1
      · refine ⟨0, ?_, by simp⟩; simp [hhu, ht1]
      · push Not at ht1; refine ⟨1, ?_, by simp⟩; simp [hhu, ht1.le]
    have hnet := (theorem_max_eig_sgd_exact (dims := dims) hD (1 : Matrix (Fin 2) (Fin 2) ℝ)
      1 (Seps t) 1 1 (fun _ ↦ 1) ![1, t ^ 2] ![1, t] (fun _ ↦ 1)
      (by simp) (by simp) (by simp) (by simp) (fun _ ↦ zero_lt_one) hlamEps hσv
      (by simp) (by simp [Seps]) hV (fun _ _ _ ↦ by simp)).1
    have hme := theorem_max_eig_sgd_aligned_max (dims := dims) hD (1 : Matrix (Fin 2) (Fin 2) ℝ)
      1 (Seps t) 1 1 (fun _ ↦ 1) ![1, t ^ 2] ![1, t] (fun _ ↦ 1)
      (by simp) (by simp) (by simp) (by simp) (fun _ ↦ zero_lt_one) hlamEps hσv
      (by simp) (by simp [Seps]) hV (fun _ _ _ ↦ by simp) haligned
    have hs_eq : (∑ i : Fin 2, (![1, t] : Fin 2 → ℝ) i) = 1 + t := by simp [Fin.sum_univ_two]
    have htrEps : (Seps t).trace = 1 + t ^ 2 := by simp [Seps, Fin.sum_univ_two]
    have htrX : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp
    have hmaxR : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 2 ↦ (![1, t] : Fin 2 → ℝ) i / (![1, t ^ 2] : Fin 2 → ℝ) i) = max 1 t⁻¹ := by
      simp [hhu, div_eq_mul_inv, sq]; field_simp [ht.ne']
    have hσM : Finset.univ.sup' Finset.univ_nonempty (![1, t] : Fin 2 → ℝ) = max 1 t := by
      simp [hhu]
    have hlX : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by simp
    dsimp only at hnet hme
    rw [hs_eq, htrEps, htrX, hmaxR, hσM, hlX] at hme
    rw [Real.mul_rpow (by positivity) zero_le_two] at hme
    refine ⟨hnet, ?_⟩; rw [hme]; ring
  have hsymm : ∀ {t : ℝ}, 0 < t →
      maxEigOn (linearNetHessian_posSemidef (W t⁻¹) 1).isHermitian =
        maxEigOn (linearNetHessian_posSemidef (W t) 1).isHermitian := by
    intro t ht
    rw [(hexact (inv_pos.mpr ht)).2, (hexact ht).2]
    have ht1 : max 1 (t⁻¹)⁻¹ * max 1 t⁻¹ = max 1 t⁻¹ * max 1 t := by rw [inv_inv, mul_comm]
    have ht2 : t * max 1 t⁻¹ = max 1 t := by
      rw [mul_max_of_nonneg _ _ ht.le, mul_one, mul_inv_cancel₀ ht.ne', max_comm]
    have ht3 : t⁻¹ * max 1 t = max 1 t⁻¹ := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le), mul_one, inv_mul_cancel₀ ht.ne', max_comm]
    have hA : (1 + t⁻¹) ^ (-(2 : ℝ) / (D : ℝ)) * (1 + (t⁻¹) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) =
        (1 + t) ^ (-(2 : ℝ) / (D : ℝ)) * (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) := by
      rw [inv_one_add_inv_pow ht,
        show -(-(2 : ℝ) / (D : ℝ)) - 2 * ((1 : ℝ) / (D : ℝ)) = 0 by ring,
        Real.rpow_zero, mul_one]
    have hB : (1 + t⁻¹) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (1 + (t⁻¹) ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * max 1 t⁻¹ =
        (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * max 1 t := by
      have hexp : -(((D : ℝ) - 2) / (D : ℝ)) - 2 * (-((D : ℝ) - 1) / (D : ℝ)) = 1 := by
        field_simp [hDpos.ne']; ring
      rw [inv_one_add_inv_pow ht, hexp, Real.rpow_one, mul_assoc, ht2]
    have hC : (1 + t⁻¹) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (1 + (t⁻¹) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * max 1 (t⁻¹)⁻¹ =
        (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * max 1 t⁻¹ := by
      have hexp : -(((D : ℝ) - 2) / (D : ℝ)) - 2 * ((1 : ℝ) / (D : ℝ)) = -1 := by
        field_simp [hDpos.ne']; ring
      rw [inv_inv, inv_one_add_inv_pow ht, hexp, Real.rpow_neg_one, mul_assoc, ht3]
    calc _ = ((D : ℝ) - 2) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
            ((1 + t⁻¹) ^ (-(2 : ℝ) / (D : ℝ)) * (1 + (t⁻¹) ^ 2) ^ ((1 : ℝ) / (D : ℝ))) *
            (max 1 (t⁻¹)⁻¹ * max 1 t⁻¹) +
          (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((1 + t⁻¹) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (1 + (t⁻¹) ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * max 1 t⁻¹) +
          (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * ((1 + t⁻¹) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (1 + (t⁻¹) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * max 1 (t⁻¹)⁻¹) := by ring
      _ = _ := by rw [hA, ht1, hB, hC]; ring
  have hgt_one : ∀ {t : ℝ}, 1 < t →
      (D : ℝ) < maxEigOn (linearNetHessian_posSemidef (W t) 1).isHermitian := by
    intro t ht1
    have ht : 0 < t := by linarith
    rw [(hexact ht).2]
    have hmax1 : max 1 t = t := max_eq_right ht1.le
    have hmax2 : max 1 t⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ ht1.le)
    rw [hmax1, hmax2]
    have ht1_nn : 0 ≤ ((D : ℝ) - 2) := by linarith
    have he10 : 0 ≤ (1 : ℝ) / (D : ℝ) := div_nonneg zero_le_one hDpos.le
    have he1_pos : 0 < (1 : ℝ) / (D : ℝ) := div_pos zero_lt_one hDpos
    have he20 : 0 ≤ ((D : ℝ) - 2) / (D : ℝ) := div_nonneg ht1_nn hDpos.le
    have hT1 : (D : ℝ) - 2 ≤ ((D : ℝ) - 2) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
        (1 + t) ^ (-(2 : ℝ) / (D : ℝ)) * (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * 1 * t := by
      have hbase : 1 < 2 * (1 + t ^ 2) / (1 + t) ^ 2 := by
        rw [one_lt_div (by positivity)]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne')]
      have hpow : 1 ≤ (2 * (1 + t ^ 2) / (1 + t) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) :=
        Real.one_le_rpow hbase.le he10
      have hrew : (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (1 + t) ^ (-(2 : ℝ) / (D : ℝ)) *
          (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * 1 * t =
          (2 * (1 + t ^ 2) / (1 + t) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * t := by
        have hden : ((1 + t) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) = (1 + t) ^ ((2 : ℝ) / (D : ℝ)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
        rw [mul_one, neg_div, Real.rpow_neg (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two (by positivity), hden]
        ring
      calc (D : ℝ) - 2 = ((D : ℝ) - 2) * (1 * 1) := by ring
        _ ≤ ((D : ℝ) - 2) * ((2 * (1 + t ^ 2) / (1 + t) ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpow ht1.le zero_le_one (by positivity)) ht1_nn
        _ = _ := by rw [← hrew]; ring
    have hT2 : 1 < (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
        (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * t := by
      have hb1 : 1 < 2 * t ^ 2 / (1 + t ^ 2) := by
        rw [one_lt_div (by positivity)]; nlinarith
      have hb2 : 1 ≤ t * (1 + t) / (1 + t ^ 2) := by
        rw [one_le_div (by positivity)]; linarith
      have hp1 : 1 < (2 * t ^ 2 / (1 + t ^ 2)) ^ ((1 : ℝ) / (D : ℝ)) :=
        Real.one_lt_rpow hb1 he1_pos
      have hp2 : 1 ≤ (t * (1 + t) / (1 + t ^ 2)) ^ (((D : ℝ) - 2) / (D : ℝ)) :=
        Real.one_le_rpow hb2 he20
      have hrew : (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) * t =
          (2 * t ^ 2 / (1 + t ^ 2)) ^ ((1 : ℝ) / (D : ℝ)) *
            (t * (1 + t) / (1 + t ^ 2)) ^ (((D : ℝ) - 2) / (D : ℝ)) := by
        have ht_spl : t = (t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * t ^ (((D : ℝ) - 2) / (D : ℝ)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
          conv_lhs => rw [← Real.rpow_one t]
          congr 1; field_simp [hDpos.ne']; ring
        have hden_spl : (1 + t ^ 2) ^ (-((D : ℝ) - 1) / (D : ℝ)) =
            ((1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)))⁻¹ *
              ((1 + t ^ 2) ^ (((D : ℝ) - 2) / (D : ℝ)))⁻¹ := by
          rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
            ← Real.rpow_add (by positivity)]
          congr 1; ring
        conv_lhs => rhs; rw [ht_spl]
        rw [hden_spl, Real.div_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two (sq_nonneg t),
          Real.mul_rpow ht.le (by positivity)]
        ring
      rw [hrew]; exact one_lt_mul_of_lt_of_le hp1 hp2
    have hT3 : 1 < (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
        (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * 1 := by
      have hp1 : 1 < ((1 + t ^ 2) / 2) ^ ((1 : ℝ) / (D : ℝ)) :=
        Real.one_lt_rpow (by rw [one_lt_div zero_lt_two]; nlinarith) he1_pos
      have hp2 : 1 ≤ ((1 + t) / 2) ^ (((D : ℝ) - 2) / (D : ℝ)) :=
        Real.one_le_rpow (by rw [one_le_div zero_lt_two]; linarith) he20
      have hrew : (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (1 + t) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (1 + t ^ 2) ^ ((1 : ℝ) / (D : ℝ)) * 1 =
          ((1 + t ^ 2) / 2) ^ ((1 : ℝ) / (D : ℝ)) * ((1 + t) / 2) ^ (((D : ℝ) - 2) / (D : ℝ)) := by
        have h2spl : (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) =
            ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)))⁻¹ * ((2 : ℝ) ^ (((D : ℝ) - 2) / (D : ℝ)))⁻¹ := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_add zero_lt_two]; congr 1; ring
        rw [h2spl, Real.div_rpow (by positivity) zero_le_two,
          Real.div_rpow (by positivity) zero_le_two]; ring
      rw [hrew]; exact one_lt_mul_of_lt_of_le hp1 hp2
    linarith
  refine ⟨(hexact hσ).1, (hexact hσ).2, hsymm hσ, ?_, ?_⟩
  · rw [(hexact zero_lt_one).2]
    have h2a := rpow_cancel_three zero_lt_two
      (show (1 : ℝ) / (D : ℝ) + -(2 : ℝ) / (D : ℝ) + (1 : ℝ) / (D : ℝ) = 0 by
        field_simp [hDpos.ne']; ring)
    have h2b := rpow_cancel_three zero_lt_two
      (show (1 : ℝ) / (D : ℝ) + ((D : ℝ) - 2) / (D : ℝ) + -((D : ℝ) - 1) / (D : ℝ) = 0 by
        field_simp [hDpos.ne']; ring)
    have h2c := rpow_cancel_three zero_lt_two
      (show -((D : ℝ) - 1) / (D : ℝ) + ((D : ℝ) - 2) / (D : ℝ) + (1 : ℝ) / (D : ℝ) = 0 by
        field_simp [hDpos.ne']; ring)
    simp only [one_pow, one_add_one_eq_two, inv_one, max_self, mul_one]
    calc ((D : ℝ) - 2) * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ) / (D : ℝ)) *
            (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) +
          (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) +
          (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (2 : ℝ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))
        = ((D : ℝ) - 2) * ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ) / (D : ℝ)) *
            (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) +
          ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ))) +
          ((2 : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) * (2 : ℝ) ^ (((D : ℝ) - 2) / (D : ℝ)) *
            (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) := by ring
      _ = (D : ℝ) := by rw [h2a, h2b, h2c]; ring
      _ = _ := by ring
  · intro hne
    rcases lt_trichotomy σ 1 with hlt | heq | hgt
    · rw [← hsymm hσ]; exact hgt_one ((one_lt_inv₀ hσ).mpr hlt)
    · exact absurd heq hne
    · exact hgt_one hgt

end Papers.arxiv_2602_05065

end
