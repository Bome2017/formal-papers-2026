module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.BernsteinSzego
public import Papers.arxiv_2606_06661.LpConvergence

/-!
# OPUC–NLFT Bridge, Sparse OPUC Almost-Everywhere Convergence, and Uniform $L^p$ Density Bounds

Exact algebraic correspondence between orthogonal polynomials on the unit circle (Wall
polynomials, monic and orthonormal reversed OPUC, and Verblunsky coefficients) and the
$\mathrm{SU}(1,1)$ nonlinear Fourier transform, together with Corollary `\label{c1}`
(almost-everywhere convergence of $\phi_n^*(z,\sigma)$ and $\Phi_n^*(z,\sigma)$ for sparse $\ell^2$
Verblunsky coefficients) and uniform $L^p(\mathbb{T}, m)$ bounds on Bernstein–Szegő densities from
Sergey A. Denisov, *Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`,
`NLFT-sparse-corrected.tex`).

## Main declarations

* `gammaToNlftSeq`, `unnormAStar_gammaToNlftSeq_eq_opucWallB`,
  `unnormB_gammaToNlftSeq_eq_X_mul_opucWallA`, `opucWallB_eval_eq_unnormAStar`,
  `opucWallA_eval_eq_unnormB`.
* `opucPhiStar_succ_eval_eq`, `su11NormProd_sparseSeq_eq_inv_sqrt_opucNormSq`,
  `opucOrthonormalStar_succ_eval_eq`.
* `opuc_star_ae_tendsto_circle`, `opuc_star_ae_tendsto_circle_of_pos` (Corollary `\label{c1}`).
* `bernsteinSzegoDensity_memLp`, `bddAbove_eLpNorm_bernsteinSzegoDensity`.

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - OPUC definitions, Szegő recursion, and Verblunsky parameters (`lines 299–311`):
    `gammaToNlftSeq`, `opucPhiStar_succ_eval_eq`, `opucOrthonormalStar_succ_eval_eq`.
  - Corollary `\label{c1}` (`lines 314–316`): `opuc_star_ae_tendsto_circle`,
    `opuc_star_ae_tendsto_circle_of_pos`.
  - Uniform $L^p(\mathbb{T}, m)$ bounds on Bernstein–Szegő densities (`lines 453–462`):
    `bernsteinSzegoDensity_memLp`, `bddAbove_eLpNorm_bernsteinSzegoDensity`.
-/

public section

namespace Papers.arxiv_2606_06661

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

variable {n : ℕ → ℕ} {q : ℝ}

/-! ### Section 1: Exact Wall Polynomial and Unnormalized NLFT Correspondence -/

section WallBridge

/-- Embed a Verblunsky sequence `γ : ℕ → ℂ` into a one-sided `ℤ → ℂ` NLFT sequence supported
on positive integers via `k ↦ γ (k - 1)` for `k ≥ 1` and `0` for `k ≤ 0`. -/
def gammaToNlftSeq (γ : ℕ → ℂ) (k : ℤ) : ℂ :=
  if 0 < k then γ (k.toNat - 1) else 0

/-- Definitional equation for `gammaToNlftSeq`. -/
theorem gammaToNlftSeq_def (γ : ℕ → ℂ) (k : ℤ) :
    gammaToNlftSeq γ k = if 0 < k then γ (k.toNat - 1) else 0 := by
  unfold gammaToNlftSeq; rfl

@[simp]
theorem gammaToNlftSeq_of_nonpos {γ : ℕ → ℂ} {k : ℤ} (hk : k ≤ 0) :
    gammaToNlftSeq γ k = 0 := by
  simp [gammaToNlftSeq_def, not_lt.mpr hk]

@[simp]
theorem gammaToNlftSeq_natCast_succ (γ : ℕ → ℂ) (r : ℕ) :
    gammaToNlftSeq γ ((r : ℤ) + 1) = γ r := by
  have hpos : (0 : ℤ) < (r : ℤ) + 1 := by omega
  simp [gammaToNlftSeq_def, hpos]

private theorem unnorm_gammaToNlftSeq_eq_wall_aux (γ : ℕ → ℂ) (z : Circle) :
    ∀ k : ℕ,
      unnormAStar 1 (gammaToNlftSeq γ) (k + 1) (z : ℂ) = (opucWallB γ k).eval (z : ℂ) ∧
      unnormB 1 (gammaToNlftSeq γ) (k + 1) (z : ℂ) = (X * opucWallA γ k).eval (z : ℂ)
  | 0 => by
    have hA0 : unnormAStar 1 (gammaToNlftSeq γ) 0 (z : ℂ) = 1 := by
      rw [unnormAStar_circle, show unnormA 1 (gammaToNlftSeq γ) 0 (z : ℂ) = 1 from
        congr_fun (congr_fun (unnormTransfer_le_zero 1 (gammaToNlftSeq γ) le_rfl (z : ℂ)) 0) 0,
        map_one]
    have hB0 : unnormB 1 (gammaToNlftSeq γ) 0 (z : ℂ) = 0 :=
      congr_fun (congr_fun (unnormTransfer_le_zero 1 (gammaToNlftSeq γ) le_rfl (z : ℂ)) 1) 0
    refine ⟨?_, ?_⟩
    · have hrec := unnormAStar_rec (ε := (1 : ℝ)) (by norm_num) (gammaToNlftSeq γ) le_rfl z
      simp only [Complex.ofReal_one] at hrec
      rw [show ((0 : ℕ) : ℤ) + 1 = (1 : ℤ) by rfl, hrec]
      simp [hA0, hB0]
    · rw [show ((0 : ℕ) : ℤ) + 1 = (1 : ℤ) by rfl,
        unnormB_rec 1 (gammaToNlftSeq γ) le_rfl z,
        show (1 : ℤ) - 1 = 0 by rfl, hA0, hB0]
      simp only [zpow_one, map_one, mul_one, zero_add, opucWallA_zero, X_mul_C, eval_mul, eval_C,
        eval_X, mul_eq_mul_right_iff, Circle.coe_ne_zero, or_false]
      exact gammaToNlftSeq_natCast_succ γ 0
  | k + 1 => by
    obtain ⟨ihA, ihB⟩ := unnorm_gammaToNlftSeq_eq_wall_aux γ z k
    have hz_conj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    have h1 : (1 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by omega
    have hsub : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    have hF : gammaToNlftSeq γ ((k + 2 : ℕ) : ℤ) = γ (k + 1) :=
      gammaToNlftSeq_natCast_succ γ (k + 1)
    have hpow_z : (z : ℂ) ^ ((k + 2 : ℕ) : ℤ) = (z : ℂ) * (z : ℂ) ^ (k + 1) := by
      rw [zpow_natCast, pow_succ']
    have hpow_cancel : (z : ℂ) ^ (k + 1) * (z : ℂ)⁻¹ = (z : ℂ) ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ z.coe_ne_zero, mul_one]
    have hcast_succ : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have ihA' : unnormAStar 1 (gammaToNlftSeq γ) ((k + 1 : ℕ) : ℤ) (z : ℂ) =
        (opucWallB γ k).eval (z : ℂ) := by
      simpa only [Nat.cast_add_one] using ihA
    have ihB' : unnormB 1 (gammaToNlftSeq γ) ((k + 1 : ℕ) : ℤ) (z : ℂ) =
        (X * opucWallA γ k).eval (z : ℂ) := by
      simpa only [Nat.cast_add_one] using ihB
    refine ⟨?_, ?_⟩
    · have hrec := unnormAStar_rec (ε := (1 : ℝ)) (by norm_num) (gammaToNlftSeq γ) h1 z
      simp only [Complex.ofReal_one] at hrec
      rw [hcast_succ, hrec, hsub, ihA', ihB', hF, opucWallB_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X, map_mul, hz_conj]
      rw [eval_circleStar_circle k (degree_opucWallA_le γ k) z, hpow_z]
      calc (opucWallB γ k).eval (z : ℂ) +
              (1 : ℂ) * γ (k + 1) * ((z : ℂ) * (z : ℂ) ^ (k + 1)) *
                ((z : ℂ)⁻¹ * starRingEnd ℂ ((opucWallA γ k).eval (z : ℂ)))
          = (opucWallB γ k).eval (z : ℂ) +
              γ (k + 1) * (z : ℂ) * (((z : ℂ) ^ (k + 1) * (z : ℂ)⁻¹) *
                starRingEnd ℂ ((opucWallA γ k).eval (z : ℂ))) := by ring
        _ = (opucWallB γ k).eval (z : ℂ) +
              γ (k + 1) * (z : ℂ) *
                ((z : ℂ) ^ k * starRingEnd ℂ ((opucWallA γ k).eval (z : ℂ))) := by
            rw [hpow_cancel]
    · rw [hcast_succ,
        unnormB_rec 1 (gammaToNlftSeq γ) h1 z,
        hsub, ihA', ihB', hF, opucWallA_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [eval_circleStar_circle k (degree_opucWallB_le γ k) z, hpow_z]
      ring

/-- On `Circle`, the `(k + 1)`-st unnormalized entry `unnormAStar 1 (gammaToNlftSeq γ) (k + 1)`
equals the `k`-th Wall polynomial `opucWallB γ k`. -/
theorem unnormAStar_gammaToNlftSeq_eq_opucWallB (γ : ℕ → ℂ) (k : ℕ) (z : Circle) :
    unnormAStar 1 (gammaToNlftSeq γ) (k + 1) (z : ℂ) = (opucWallB γ k).eval (z : ℂ) :=
  (unnorm_gammaToNlftSeq_eq_wall_aux γ z k).1

/-- On `Circle`, the `(k + 1)`-st unnormalized entry `unnormB 1 (gammaToNlftSeq γ) (k + 1)`
equals `z * (opucWallA γ k).eval z`. -/
theorem unnormB_gammaToNlftSeq_eq_X_mul_opucWallA (γ : ℕ → ℂ) (k : ℕ) (z : Circle) :
    unnormB 1 (gammaToNlftSeq γ) (k + 1) (z : ℂ) = (X * opucWallA γ k).eval (z : ℂ) :=
  (unnorm_gammaToNlftSeq_eq_wall_aux γ z k).2

private theorem unnorm_shift_zero_aux {G : ℤ → ℂ} (hG0 : G 0 = 0) (z : Circle) :
    ∀ m : ℕ,
      unnormAStar 1 (fun k : ℤ ↦ if 0 < k then G (k - 1) else 0) (m + 1) (z : ℂ) =
        unnormAStar 1 G m (z : ℂ) ∧
      unnormB 1 (fun k : ℤ ↦ if 0 < k then G (k - 1) else 0) (m + 1) (z : ℂ) =
        (z : ℂ) * unnormB 1 G m (z : ℂ)
  | 0 => by
    let F : ℤ → ℂ := fun k ↦ if 0 < k then G (k - 1) else 0
    have hAF0 : unnormAStar 1 F 0 (z : ℂ) = 1 := by
      rw [unnormAStar_circle, show unnormA 1 F 0 (z : ℂ) = 1 from
        congr_fun (congr_fun (unnormTransfer_le_zero 1 F le_rfl (z : ℂ)) 0) 0, map_one]
    have hBF0 : unnormB 1 F 0 (z : ℂ) = 0 :=
      congr_fun (congr_fun (unnormTransfer_le_zero 1 F le_rfl (z : ℂ)) 1) 0
    have hAG0 : unnormAStar 1 G 0 (z : ℂ) = 1 := by
      rw [unnormAStar_circle, show unnormA 1 G 0 (z : ℂ) = 1 from
        congr_fun (congr_fun (unnormTransfer_le_zero 1 G le_rfl (z : ℂ)) 0) 0, map_one]
    have hBG0 : unnormB 1 G 0 (z : ℂ) = 0 :=
      congr_fun (congr_fun (unnormTransfer_le_zero 1 G le_rfl (z : ℂ)) 1) 0
    have hF1 : F 1 = 0 := by simp [F, hG0]
    refine ⟨?_, ?_⟩
    · have hrec := unnormAStar_rec (ε := (1 : ℝ)) (by norm_num) F le_rfl z
      simp only [Complex.ofReal_one] at hrec
      change unnormAStar 1 F 1 (z : ℂ) = unnormAStar 1 G 0 (z : ℂ)
      rw [hrec]
      simp [hAF0, hBF0, hAG0, hF1]
    · change unnormB 1 F 1 (z : ℂ) = (z : ℂ) * unnormB 1 G 0 (z : ℂ)
      rw [unnormB_rec 1 F le_rfl z, show (1 : ℤ) - 1 = 0 by rfl, hAF0, hBF0, hBG0, hF1]
      simp [mul_comm]
  | m + 1 => by
    let F : ℤ → ℂ := fun k ↦ if 0 < k then G (k - 1) else 0
    obtain ⟨ihA, ihB⟩ := unnorm_shift_zero_aux hG0 z m
    have ihA' : unnormAStar 1 F ((m + 1 : ℕ) : ℤ) (z : ℂ) = unnormAStar 1 G (m : ℤ) (z : ℂ) := by
      simpa only [Nat.cast_add_one] using ihA
    have ihB' : unnormB 1 F ((m + 1 : ℕ) : ℤ) (z : ℂ) =
        (z : ℂ) * unnormB 1 G (m : ℤ) (z : ℂ) := by
      simpa only [Nat.cast_add_one] using ihB
    have hz_conj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    have h1F : (1 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by omega
    have h1G : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
    have hsubF : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
    have hsubG : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hF : F ((m + 2 : ℕ) : ℤ) = G ((m + 1 : ℕ) : ℤ) := by
      have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by omega
      simp only [F, hpos, ↓reduceIte, hsubF]
    have hpow_z : (z : ℂ) ^ ((m + 2 : ℕ) : ℤ) = (z : ℂ) * (z : ℂ) ^ ((m + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast, zpow_natCast, pow_succ']
    refine ⟨?_, ?_⟩
    · have hrecF := unnormAStar_rec (ε := (1 : ℝ)) (by norm_num) F h1F z
      have hrecG := unnormAStar_rec (ε := (1 : ℝ)) (by norm_num) G h1G z
      simp only [Complex.ofReal_one] at hrecF hrecG
      change unnormAStar 1 F ((m + 2 : ℕ) : ℤ) (z : ℂ) =
        unnormAStar 1 G ((m + 1 : ℕ) : ℤ) (z : ℂ)
      rw [hrecF, hrecG, hsubF, hsubG, ihA', ihB', hF, map_mul, hz_conj, hpow_z]
      calc unnormAStar 1 G m (z : ℂ) +
              (1 : ℂ) * G ((m + 1 : ℕ) : ℤ) * ((z : ℂ) * (z : ℂ) ^ ((m + 1 : ℕ) : ℤ)) *
                ((z : ℂ)⁻¹ * starRingEnd ℂ (unnormB 1 G m (z : ℂ)))
          = unnormAStar 1 G m (z : ℂ) +
              (1 : ℂ) * G ((m + 1 : ℕ) : ℤ) * ((z : ℂ) * (z : ℂ)⁻¹) *
                (z : ℂ) ^ ((m + 1 : ℕ) : ℤ) * starRingEnd ℂ (unnormB 1 G m (z : ℂ)) := by ring
        _ = unnormAStar 1 G m (z : ℂ) +
              (1 : ℂ) * G ((m + 1 : ℕ) : ℤ) * (z : ℂ) ^ ((m + 1 : ℕ) : ℤ) *
                starRingEnd ℂ (unnormB 1 G m (z : ℂ)) := by
            rw [mul_inv_cancel₀ z.coe_ne_zero, mul_one]
    · change unnormB 1 F ((m + 2 : ℕ) : ℤ) (z : ℂ) =
        (z : ℂ) * unnormB 1 G ((m + 1 : ℕ) : ℤ) (z : ℂ)
      rw [unnormB_rec 1 F h1F z, unnormB_rec 1 G h1G z,
        hsubF, hsubG, ihA', ihB', hF, hpow_z]
      ring

/-- When `γ 0 = 0` and `G : ℤ → ℂ` satisfies `G 0 = 0` and `∀ k : ℕ, G k = γ k`, the `k`-th
Wall polynomial `opucWallB γ k` evaluates on `Circle` to `unnormAStar 1 G k z`. -/
theorem opucWallB_eval_eq_unnormAStar {γ : ℕ → ℂ} {G : ℤ → ℂ} (hG0 : G 0 = 0)
    (hG_nat : ∀ r : ℕ, G r = γ r) (k : ℕ) (z : Circle) :
    (opucWallB γ k).eval (z : ℂ) = unnormAStar 1 G k (z : ℂ) := by
  have hseq : gammaToNlftSeq γ = fun m : ℤ ↦ if 0 < m then G (m - 1) else 0 := by
    ext m
    by_cases hm : 0 < m
    · have hm1 : (m - 1).toNat = m.toNat - 1 := by omega
      have hcast : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := by omega
      simp only [gammaToNlftSeq_def, hm, ↓reduceIte]
      rw [← hm1, ← hG_nat (m - 1).toNat, hcast]
    · simp [gammaToNlftSeq_def, hm]
  rw [← unnormAStar_gammaToNlftSeq_eq_opucWallB γ k z, hseq]
  exact (unnorm_shift_zero_aux hG0 z k).1

/-- When `γ 0 = 0` and `G : ℤ → ℂ` satisfies `G 0 = 0` and `∀ k : ℕ, G k = γ k`, the `k`-th
Wall polynomial `opucWallA γ k` evaluates on `Circle` to `unnormB 1 G k z`. -/
theorem opucWallA_eval_eq_unnormB {γ : ℕ → ℂ} {G : ℤ → ℂ} (hG0 : G 0 = 0)
    (hG_nat : ∀ r : ℕ, G r = γ r) (k : ℕ) (z : Circle) :
    (opucWallA γ k).eval (z : ℂ) = unnormB 1 G k (z : ℂ) := by
  have hseq : gammaToNlftSeq γ = fun m : ℤ ↦ if 0 < m then G (m - 1) else 0 := by
    ext m
    by_cases hm : 0 < m
    · have hm1 : (m - 1).toNat = m.toNat - 1 := by omega
      have hcast : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := by omega
      simp only [gammaToNlftSeq_def, hm, ↓reduceIte]
      rw [← hm1, ← hG_nat (m - 1).toNat, hcast]
    · simp [gammaToNlftSeq_def, hm]
  have hmul := unnormB_gammaToNlftSeq_eq_X_mul_opucWallA γ k z
  rw [hseq, (unnorm_shift_zero_aux hG0 z k).2] at hmul
  simp only [eval_mul, eval_X] at hmul
  exact mul_left_cancel₀ z.coe_ne_zero hmul.symm

end WallBridge

/-! ### Section 2: Sparse OPUC–NLFT Identities and Corollary `\label{c1}` -/

section SparseOpuc

private lemma gamma_zero_and_eq_sparseSeq (hn : IsLacunarySeq n q) (δ : ℕ → ℂ)
    {σ : Measure Circle} (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0) :
    opucGamma σ 0 = 0 ∧ ∀ r : ℕ, sparseSeq n δ r = opucGamma σ r := by
  have h0_off : ∀ j : ℕ, n j ≠ 0 := fun j ↦ (hn.pos j).ne'
  refine ⟨hγ_off 0 h0_off, fun r ↦ ?_⟩
  by_cases hr : ∃ j : ℕ, n j = r
  · obtain ⟨j, rfl⟩ := hr
    rw [sparseSeq_apply hn.injective δ j, hγ_on j]
  · push Not at hr
    rw [sparseSeq_other n δ (fun j h ↦ hr j (by exact_mod_cast h)), hγ_off r hr]

/-- Exact representation of `(opucPhiStar σ (k + 1)).eval z` in terms of `unnormAStar` and
`unnormB` for a measure `σ` with sparse Verblunsky coefficients. -/
theorem opucPhiStar_succ_eval_eq (hn : IsLacunarySeq n q) (δ : ℕ → ℂ)
    {σ : Measure Circle} [IsFiniteMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0)
    (k : ℕ) (z : Circle) :
    (opucPhiStar σ (k + 1)).eval (z : ℂ) =
      unnormAStar 1 (sparseSeq n δ) k (z : ℂ) -
        (z : ℂ) * unnormB 1 (sparseSeq n δ) k (z : ℂ) := by
  obtain ⟨hγ0, hsp⟩ := gamma_zero_and_eq_sparseSeq hn δ hγ_on hγ_off
  have hG0 : sparseSeq n δ 0 = 0 := sparseSeq_nonpos n hn.pos δ le_rfl
  rw [← opucWallB_sub_X_mul_opucWallA hsupp k]
  simp only [eval_sub, eval_mul, eval_X]
  rw [opucWallB_eval_eq_unnormAStar hG0 hsp k z, opucWallA_eval_eq_unnormB hG0 hsp k z]

/-- Exact identity between `su11NormProd (sparseSeq n δ) k` and
`(Real.sqrt (opucNormSq σ (k + 1)))⁻¹` when `σ` is a Borel probability measure with sparse
Verblunsky coefficients. -/
theorem su11NormProd_sparseSeq_eq_inv_sqrt_opucNormSq (hn : IsLacunarySeq n q) (δ : ℕ → ℂ)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0)
    (k : ℕ) :
    su11NormProd (sparseSeq n δ) k = (Real.sqrt (opucNormSq σ (k + 1)))⁻¹ := by
  obtain ⟨_, hsp⟩ := gamma_zero_and_eq_sparseSeq hn δ hγ_on hγ_off
  have h0 : opucNormSq σ 0 = 1 := by rw [opucNormSq_zero, probReal_univ]
  have hns : opucNormSq σ (k + 1) =
      ∏ r ∈ Finset.range (k + 1), (1 - ‖sparseSeq n δ r‖ ^ 2) := by
    rw [opucNormSq_eq_mul_prod hsupp (k + 1), h0, one_mul]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [hsp r]
  have hprod_eq :
      (∏ m ∈ Finset.Icc (0 : ℤ) (k : ℤ), (Real.sqrt (1 - ‖sparseSeq n δ m‖ ^ 2))⁻¹) =
        ∏ r ∈ Finset.range (k + 1), (Real.sqrt (1 - ‖sparseSeq n δ r‖ ^ 2))⁻¹ := by
    let emb : ℕ ↪ ℤ := ⟨Nat.cast, fun _ _ h ↦ Nat.cast_injective h⟩
    have hemb (r : ℕ) : emb r = (r : ℤ) := rfl
    have hmap : (Finset.range (k + 1)).map emb = Finset.Icc (0 : ℤ) (k : ℤ) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc, hemb]
      constructor
      · rintro ⟨r, hr, rfl⟩; omega
      · intro hm; exact ⟨m.toNat, by omega, by omega⟩
    rw [← hmap, Finset.prod_map]
    rfl
  rw [su11NormProd_def, hprod_eq, hns, Real.sqrt_prod _ (fun r _ ↦ by
    have hlt : ‖opucGamma σ r‖ < 1 := norm_opucGamma_lt_one hsupp r
    rw [← hsp r] at hlt
    have : ‖sparseSeq n δ r‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    linarith), Finset.prod_inv_distrib]

/-- Exact representation of `(opucOrthonormalStar σ (k + 1)).eval z` in terms of
`su11NormProd`, `unnormAStar`, and `unnormB`. -/
theorem opucOrthonormalStar_succ_eval_eq (hn : IsLacunarySeq n q) (δ : ℕ → ℂ)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0)
    (k : ℕ) (z : Circle) :
    (opucOrthonormalStar σ (k + 1)).eval (z : ℂ) =
      (su11NormProd (sparseSeq n δ) k : ℂ) *
        (unnormAStar 1 (sparseSeq n δ) k (z : ℂ) -
          (z : ℂ) * unnormB 1 (sparseSeq n δ) k (z : ℂ)) := by
  rw [opucOrthonormalStar_def, eval_mul, eval_C,
    su11NormProd_sparseSeq_eq_inv_sqrt_opucNormSq hn δ hsupp hγ_on hγ_off k,
    opucPhiStar_succ_eval_eq hn δ hsupp hγ_on hγ_off k z]

/-- **Corollary `\label{c1}` (`lines 314–316`)**: for a Borel probability measure `σ` on `Circle`
with infinite support whose Verblunsky coefficients `opucGamma σ` are supported on `{ n j | j : ℕ }`
with values `δ ∈ ℓ²` (`‖δ j‖ < 1`), both `(opucOrthonormalStar σ k).eval z` and
`(opucPhiStar σ k).eval z` converge as `k → ∞` for `circleHaar`-almost every `z : Circle`. -/
theorem opuc_star_ae_tendsto_circle (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0) :
    (∃ phiStarLim : Circle → ℂ,
      ∀ᵐ z : Circle ∂circleHaar,
        Tendsto (fun k : ℕ ↦ (opucOrthonormalStar σ k).eval (z : ℂ))
          atTop (𝓝 (phiStarLim z))) ∧
    (∃ monicStarLim : Circle → ℂ,
      ∀ᵐ z : Circle ∂circleHaar,
        Tendsto (fun k : ℕ ↦ (opucPhiStar σ k).eval (z : ℂ))
          atTop (𝓝 (monicStarLim z))) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  obtain ⟨C, _, hC⟩ := tendsto_su11NormProd hn hδ_l2 hδ_lt
  have hC_complex : Tendsto (fun k : ℕ ↦ (su11NormProd (sparseSeq n δ) k : ℂ)) atTop (𝓝 (C : ℂ)) :=
    (Complex.continuous_ofReal.tendsto C).comp hC
  have hae_u := ae_tendsto_unnormAStar_unnormB_sparseSeq (ε := 1) (by norm_num) hn hδ_l2
  simp only [Complex.ofReal_one] at hae_u
  have hae_c : ∀ᵐ z : Circle ∂circleHaar,
      Tendsto (fun k : ℕ ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ))
        atTop (𝓝 (limFunA 1 n δ (e.symm z))) ∧
      Tendsto (fun k : ℕ ↦ unnormB 1 (sparseSeq n δ) k (z : ℂ))
        atTop (𝓝 (limFunB 1 n δ (e.symm z))) := by
    rw [ae_circleHaar_iff_ae_unitAddCircle]
    refine hae_u.mono fun x hx ↦ ?_
    have hsymm : e.symm (AddCircle.toCircle x) = x := by
      simpa [e, AddCircle.homeomorphCircle_apply] using e.symm_apply_apply x
    simpa [hsymm] using hx
  refine ⟨⟨fun z ↦ (C : ℂ) * (limFunA 1 n δ (e.symm z) - (z : ℂ) * limFunB 1 n δ (e.symm z)), ?_⟩,
    ⟨fun z ↦ limFunA 1 n δ (e.symm z) - (z : ℂ) * limFunB 1 n δ (e.symm z), ?_⟩⟩
  · filter_upwards [hae_c] with z ⟨hxA, hxB⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsub := hxA.sub ((tendsto_const_nhds (x := (z : ℂ))).mul hxB)
    exact (hC_complex.mul hsub).congr fun k ↦
      (opucOrthonormalStar_succ_eval_eq hn δ hsupp hγ_on hγ_off k z).symm
  · filter_upwards [hae_c] with z ⟨hxA, hxB⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    exact (hxA.sub ((tendsto_const_nhds (x := (z : ℂ))).mul hxB)).congr fun k ↦
      (opucPhiStar_succ_eval_eq hn δ hsupp hγ_on hγ_off k z).symm

/-- **Corollary `\label{c1}` (indexed over `j ≥ 1`)**: the same almost-everywhere convergence
when `opucGamma σ (n j) = δ j` is prescribed for `j ≥ 1` and `opucGamma σ k = 0` otherwise. -/
theorem opuc_star_ae_tendsto_circle_of_pos (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, 1 ≤ j → opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → n j ≠ k) → opucGamma σ k = 0) :
    (∃ phiStarLim : Circle → ℂ,
      ∀ᵐ z : Circle ∂circleHaar,
        Tendsto (fun k : ℕ ↦ (opucOrthonormalStar σ k).eval (z : ℂ))
          atTop (𝓝 (phiStarLim z))) ∧
    (∃ monicStarLim : Circle → ℂ,
      ∀ᵐ z : Circle ∂circleHaar,
        Tendsto (fun k : ℕ ↦ (opucPhiStar σ k).eval (z : ℂ))
          atTop (𝓝 (monicStarLim z))) := by
  let δ' : ℕ → ℂ := fun j ↦ if j = 0 then 0 else δ j
  have hδ'_l2 : Summable (fun j ↦ ‖δ' j‖ ^ 2) :=
    hδ_l2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ by
      dsimp [δ']; split_ifs <;> simp
  have hδ'_lt : ∀ j, ‖δ' j‖ < 1 := fun j ↦ by
    dsimp [δ']; split_ifs
    · simp
    · exact hδ_lt j
  have hγ_on' : ∀ j : ℕ, opucGamma σ (n j) = δ' j := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [δ', hγ_off (n 0) (fun r hr h0 ↦ (by omega : r ≠ 0) (hn.injective h0))]
    · simp [δ', hj.ne', hγ_on j hj]
  have hγ_off' : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0 := fun k hk ↦
    hγ_off k (fun j _ ↦ hk j)
  exact opuc_star_ae_tendsto_circle hn hδ'_l2 hδ'_lt hsupp hγ_on' hγ_off'

end SparseOpuc

/-! ### Section 3: Uniform $L^p(\mathbb{T}, m)$ Bounds on Bernstein–Szegő Densities -/

section BernsteinSzegoLp

/-- For any finite Borel measure `σ` with infinite support, the Bernstein–Szegő density
`z ↦ bernsteinSzegoDensity σ k z` is continuous on `Circle`, hence belongs to `Lp ℝ p circleHaar`
for every `p : ℝ≥0∞`. -/
theorem bernsteinSzegoDensity_memLp {σ : Measure Circle} [IsFiniteMeasure σ]
    (hsupp : σ.support.Infinite) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun z : Circle ↦ bernsteinSzegoDensity σ k (z : ℂ)) p circleHaar := by
  have hcont : Continuous (fun z : Circle ↦ bernsteinSzegoDensity σ k (z : ℂ)) := by
    simp only [bernsteinSzegoDensity_def]
    refine (((opucOrthonormal σ k).continuous.comp continuous_subtype_val).norm.pow 2).inv₀
      fun z ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (opucOrthonormal_eval_ne_zero_of_one_le_norm hsupp k (Circle.norm_coe z).ge))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ hC z (Set.mem_univ z))

/-- **Uniform $L^p(\mathbb{T}, m)$ bound on Bernstein–Szegő densities (`lines 457–462`)**:
under the sparse $\ell^2$ Verblunsky hypothesis, for every finite `p ∈ [1, ∞)` the densities
`z ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ)` are uniformly bounded in `L^p(circleHaar)`. -/
theorem bddAbove_eLpNorm_bernsteinSzegoDensity (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0)
    {p : ℝ} (hp1 : 1 ≤ p) :
    ∃ M : ℝ≥0, ∀ k : ℕ,
      eLpNorm (fun z : Circle ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ))
        (ENNReal.ofReal p) circleHaar ≤ M := by
  obtain ⟨_, hsp⟩ := gamma_zero_and_eq_sparseSeq hn δ hγ_on hγ_off
  have hG0 : sparseSeq n δ 0 = 0 := sparseSeq_nonpos n hn.pos δ le_rfl
  obtain ⟨C_norm, hC_norm_pos, hC_norm_tendsto⟩ := tendsto_su11NormProd hn hδ_l2 hδ_lt
  have hC_norm_le : ∀ k : ℕ, su11NormProd (sparseSeq n δ) k ≤ C_norm := by
    intro k
    have hmono : Monotone (su11NormProd (sparseSeq n δ)) := by
      intro a b hab
      rw [su11NormProd_eq_prod_range, su11NormProd_eq_prod_range]
      have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) :=
        Finset.range_mono (Nat.succ_le_succ hab)
      have hge1 : ∀ j ∈ Finset.range (b + 1) \ Finset.range (a + 1),
          (1 : ℝ) ≤ (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹ := by
        intro j _
        have hlt : ‖sparseSeq n δ (j : ℤ)‖ < 1 := by
          by_cases hj : ∃ r : ℕ, (n r : ℤ) = (j : ℤ)
          · obtain ⟨r, hr⟩ := hj
            rw [← hr, sparseSeq_apply hn.injective]
            exact hδ_lt r
          · push Not at hj
            rw [sparseSeq_other n δ hj, norm_zero]
            exact zero_lt_one
        have h1 : 0 < 1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2 := by
          have : ‖sparseSeq n δ (j : ℤ)‖ ^ 2 < 1 ^ 2 :=
            pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
          linarith
        exact (one_le_inv₀ (Real.sqrt_pos.mpr h1)).mpr
          (Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖sparseSeq n δ (j : ℤ)‖]))
      rw [← Finset.prod_sdiff hsub]
      have hprod1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range (b + 1) \ Finset.range (a + 1),
          (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹ := by
        generalize hs : Finset.range (b + 1) \ Finset.range (a + 1) = s
        rw [hs] at hge1
        clear hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj]
          have hj1 := hge1 j (Finset.mem_insert_self j s)
          have ih' := ih fun x hx ↦ hge1 x (Finset.mem_insert_of_mem hx)
          nlinarith
      have hprod2 : (0 : ℝ) ≤ ∏ j ∈ Finset.range (a + 1),
          (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹ :=
        Finset.prod_nonneg fun j _ ↦ by positivity
      calc (∏ j ∈ Finset.range (a + 1), (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹)
          = 1 * ∏ j ∈ Finset.range (a + 1), (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹ :=
            (one_mul _).symm
        _ ≤ (∏ j ∈ Finset.range (b + 1) \ Finset.range (a + 1),
              (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹) *
              ∏ j ∈ Finset.range (a + 1), (Real.sqrt (1 - ‖sparseSeq n δ (j : ℤ)‖ ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hprod1 hprod2
    exact hmono.ge_of_tendsto hC_norm_tendsto k
  have hinv_normSq_le : ∀ k : ℕ, (opucNormSq σ (k + 1))⁻¹ ≤ C_norm ^ 2 := by
    intro k
    have hprod := su11NormProd_sparseSeq_eq_inv_sqrt_opucNormSq hn δ hsupp hγ_on hγ_off k
    have hpos := opucNormSq_pos hsupp (k + 1)
    have hnonneg : 0 ≤ su11NormProd (sparseSeq n δ) k := by
      rw [hprod]; positivity
    have hsq : su11NormProd (sparseSeq n δ) k ^ 2 = (opucNormSq σ (k + 1))⁻¹ := by
      rw [hprod, inv_pow, Real.sq_sqrt hpos.le]
    rw [← hsq]
    exact pow_le_pow_left₀ hnonneg (hC_norm_le k) 2
  let ℓ : ℕ := Nat.ceil p + 1
  have hℓ : 1 ≤ ℓ := by omega
  have hp_le_2ℓ : p ≤ (2 * ℓ : ℕ) := by
    have hceil : p ≤ (Nat.ceil p : ℝ) := Nat.le_ceil p
    have : (Nat.ceil p : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Nat.le_succ _)
    push_cast; linarith
  have hδ_le_one : ∀ j : ℕ, ‖δ j‖ ≤ 1 := fun j ↦ (hδ_lt j).le
  obtain ⟨B_4ℓ, hB_4ℓ_pos, hB_4ℓ⟩ :=
    sup_integral_norm_pow_alphaPoly_betaPoly_le hn (ε := 1) (by norm_num) hδ_l2 hδ_le_one
      (by omega : 1 ≤ 2 * ℓ)
  let C_dens : ℝ := 4 * C_norm ^ 2
  have hC_dens_nn : 0 ≤ C_dens := by positivity
  let B_lp : ℝ := C_dens ^ (2 * ℓ) * (B_4ℓ + 1)
  have hB_lp_nn : 0 ≤ B_lp := by positivity
  refine ⟨⟨B_lp ^ ((1 : ℝ) / (2 * ℓ : ℕ)), Real.rpow_nonneg hB_lp_nn _⟩, fun k ↦ ?_⟩
  have hpt_le (z : Circle) :
      bernsteinSzegoDensity σ (k + 1) (z : ℂ) ≤
        C_dens * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2 := by
    have hkh := inv_norm_sq_opucOrthonormal_le hsupp k z
    simp only [bernsteinSzegoDensity_def] at hkh ⊢
    rw [opucWallB_eval_eq_unnormAStar hG0 hsp k z] at hkh
    have h1 := hinv_normSq_le k
    have hnn : 0 ≤ 4 * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2 := by positivity
    calc (‖(opucOrthonormal σ (k + 1)).eval (z : ℂ)‖ ^ 2)⁻¹
        ≤ 4 * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2 / opucNormSq σ (k + 1) := hkh
      _ = (4 * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2) * (opucNormSq σ (k + 1))⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ (4 * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2) * C_norm ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = C_dens * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2 := by dsimp [C_dens]; ring
  have h_unnorm_cont :
      Continuous (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ)) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hconst : (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) ((0 : ℕ) : ℤ) (z : ℂ)) =
          fun _ ↦ (1 : ℂ) := by
        ext z
        rw [Nat.cast_zero, unnormAStar_circle, unnormA_def, unnormTransfer_le_zero _ _ le_rfl]
        simp
      rw [hconst]
      exact continuous_const
    · let j := lacunaryIdx n k
      have heq : (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ)) =
          fun z : Circle ↦ (alphaPoly 1 n δ j).eval (z : ℂ) := by
        ext z
        have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn (1 : ℂ) δ
          (Nat.pos_of_ne_zero hk0) (z : ℂ)
        have hA : unnormAStar 1 (sparseSeq n δ) (k : ℤ) (z : ℂ) =
            unnormAStar 1 (sparseSeq n δ) (n j) (z : ℂ) := by
          rw [unnormAStar_circle, unnormAStar_circle, unnormA_def, unnormA_def, htr]
        have heval := eval_alphaPoly_circle (ε := (1 : ℝ)) (by norm_num) hn δ j z
        simp only [Complex.ofReal_one] at heval
        rw [hA, heval]
      rw [heq]
      exact (alphaPoly 1 n δ j).continuous.comp continuous_subtype_val
  have h_int_circle_le :
      (∫ z : Circle, ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ) ∂circleHaar) ≤
        B_4ℓ + 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hconst :
          (fun z : Circle ↦ ‖unnormAStar 1 (sparseSeq n δ) ((0 : ℕ) : ℤ) (z : ℂ)‖ ^ (4 * ℓ)) =
            fun _ ↦ (1 : ℝ) := by
        ext z
        rw [Nat.cast_zero, unnormAStar_circle, unnormA_def, unnormTransfer_le_zero _ _ le_rfl]
        simp
      rw [hconst, integral_const, probReal_univ, one_smul]
      linarith
    · let j := lacunaryIdx n k
      have heq_int :
          (∫ z : Circle, ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ) ∂circleHaar) =
            ∫ x : UnitAddCircle, ‖polyOnCircle (alphaPoly 1 n δ j) x‖ ^ (2 * (2 * ℓ))
              ∂AddCircle.haarAddCircle := by
        let e : UnitAddCircle ≃ᵐ Circle :=
          (AddCircle.homeomorphCircle one_ne_zero).toMeasurableEquiv
        have hmp : MeasurePreserving (⇑e) AddCircle.haarAddCircle circleHaar :=
          measurePreserving_toCircle_circleHaar.congr e.measurable
            (Filter.Eventually.of_forall fun x ↦
              (AddCircle.homeomorphCircle_apply one_ne_zero x).symm)
        rw [← hmp.integral_comp'
          (fun z : Circle ↦ ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have he_x : e x = AddCircle.toCircle x := AddCircle.homeomorphCircle_apply one_ne_zero x
        dsimp only [Function.comp_apply]
        rw [he_x]
        have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn (1 : ℂ) δ
          (Nat.pos_of_ne_zero hk0) (AddCircle.toCircle x : ℂ)
        have hA : unnormAStar 1 (sparseSeq n δ) (k : ℤ) (AddCircle.toCircle x : ℂ) =
            unnormAStar 1 (sparseSeq n δ) (n j) (AddCircle.toCircle x : ℂ) := by
          rw [unnormAStar_circle, unnormAStar_circle, unnormA_def, unnormA_def, htr]
        have heval := eval_alphaPoly_circle (ε := (1 : ℝ)) (by norm_num) hn δ j
          (AddCircle.toCircle x)
        simp only [Complex.ofReal_one] at heval
        rw [polyOnCircle_def, heval, ← hA, show 2 * (2 * ℓ) = 4 * ℓ by ring]
      rw [heq_int]
      linarith [(hB_4ℓ j).1]
  have hint_2ℓ :
      (∫ z : Circle, ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ ^ (2 * ℓ) ∂circleHaar) ≤ B_lp := by
    have hpt_pow (z : Circle) :
        ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ ^ (2 * ℓ) ≤
          C_dens ^ (2 * ℓ) * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ) := by
      have hnn : 0 ≤ bernsteinSzegoDensity σ (k + 1) (z : ℂ) := by
        simp only [bernsteinSzegoDensity_def]; positivity
      rw [Real.norm_of_nonneg hnn]
      calc (bernsteinSzegoDensity σ (k + 1) (z : ℂ)) ^ (2 * ℓ)
          ≤ (C_dens * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ 2) ^ (2 * ℓ) :=
            pow_le_pow_left₀ hnn (hpt_le z) _
        _ = C_dens ^ (2 * ℓ) * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ) := by
            rw [mul_pow, ← pow_mul, show 2 * (2 * ℓ) = 4 * ℓ by ring]
    have hint_lhs : Integrable
        (fun z : Circle ↦ ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ ^ (2 * ℓ)) circleHaar :=
      (bernsteinSzegoDensity_memLp hsupp (k + 1) ((2 * ℓ : ℕ) : ℝ≥0∞)).integrable_norm_pow
        (by omega : 2 * ℓ ≠ 0)
    have hint_rhs : Integrable
        (fun z : Circle ↦ C_dens ^ (2 * ℓ) * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ))
        circleHaar :=
      (continuous_const.mul (h_unnorm_cont.norm.pow (4 * ℓ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc (∫ z : Circle, ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ ^ (2 * ℓ) ∂circleHaar)
        ≤ ∫ z : Circle, C_dens ^ (2 * ℓ) * ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ)
            ∂circleHaar := integral_mono hint_lhs hint_rhs hpt_pow
      _ = C_dens ^ (2 * ℓ) *
            ∫ z : Circle, ‖unnormAStar 1 (sparseSeq n δ) k (z : ℂ)‖ ^ (4 * ℓ) ∂circleHaar :=
          integral_const_mul _ _
      _ ≤ C_dens ^ (2 * ℓ) * (B_4ℓ + 1) :=
          mul_le_mul_of_nonneg_left h_int_circle_le (by positivity)
      _ = B_lp := rfl
  have hp_pos : (2 * ℓ : ℕ) ≠ 0 := by omega
  have hp_toReal : (((2 * ℓ : ℕ) : ℝ≥0∞)).toReal = (2 * ℓ : ℕ) := ENNReal.toReal_natCast _
  have hq_nn : (0 : ℝ) ≤ (1 : ℝ) / (2 * ℓ : ℕ) := by positivity
  have help_2ℓ :
      eLpNorm (fun z : Circle ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ))
        ((2 * ℓ : ℕ) : ℝ≥0∞) circleHaar ≤ ENNReal.ofReal (B_lp ^ ((1 : ℝ) / (2 * ℓ : ℕ))) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr hp_pos)
      (ENNReal.natCast_ne_top _)
      (bernsteinSzegoDensity_memLp hsupp (k + 1) ((2 * ℓ : ℕ) : ℝ≥0∞)).aestronglyMeasurable,
      hp_toReal]
    simp_rw [ENNReal.rpow_natCast]
    have hlint :
        (∫⁻ z : Circle, ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ₑ ^ (2 * ℓ) ∂circleHaar) ≤
          ENNReal.ofReal B_lp := by
      have hofReal :
          (fun z : Circle ↦ ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ₑ ^ (2 * ℓ)) =
            fun z : Circle ↦
              ENNReal.ofReal (‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ ^ (2 * ℓ)) := by
        ext z
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hint_2ℓ_real : Integrable
          (fun z : Circle ↦ ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ ^ (2 * ℓ)) circleHaar :=
        (bernsteinSzegoDensity_memLp hsupp (k + 1) ((2 * ℓ : ℕ) : ℝ≥0∞)).integrable_norm_pow
          (by omega : 2 * ℓ ≠ 0)
      rw [hofReal, ← ofReal_integral_eq_lintegral_ofReal hint_2ℓ_real
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal hint_2ℓ
    calc (∫⁻ z : Circle, ‖bernsteinSzegoDensity σ (k + 1) (z : ℂ)‖ₑ ^ (2 * ℓ) ∂circleHaar) ^
          ((1 : ℝ) / (2 * ℓ : ℕ))
        ≤ (ENNReal.ofReal B_lp) ^ ((1 : ℝ) / (2 * ℓ : ℕ)) :=
          ENNReal.rpow_le_rpow hlint hq_nn
      _ = ENNReal.ofReal (B_lp ^ ((1 : ℝ) / (2 * ℓ : ℕ))) :=
          ENNReal.ofReal_rpow_of_nonneg hB_lp_nn hq_nn
  have hexp_le : ENNReal.ofReal p ≤ ((2 * ℓ : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hp_le_2ℓ
  exact (eLpNorm_le_eLpNorm_of_exponent_le hexp_le).trans
    (help_2ℓ.trans_eq
      (ENNReal.coe_nnreal_eq ⟨B_lp ^ ((1 : ℝ) / (2 * ℓ : ℕ)), Real.rpow_nonneg hB_lp_nn _⟩).symm)

end BernsteinSzegoLp

end Papers.arxiv_2606_06661
