module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.DiscreteGrid

/-!
# Conservative Periodic Upwind Advection Operator

This module formalizes the 1D1V conservative periodic first-order upwind advection operator
`upwindAdvection1D1V`, its spatial mass conservation, and its K-step velocity-projection
separability from Sections 2–3 (, line 235) of Zhang and Hu (2026)
(`arXiv:2601.11900v2`, `revised.tex`).

## Main declarations

* `upwindAdvection1D1V`, `sum_x_upwindAdvection1D1V_eq_zero`,
  `upwindAdvection1D1V_velProj_K_step`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix Papers.arxiv_2601_11900

section UpwindAdvection

/-- Conservative periodic 1D1V first-order upwind advection operator approximating `-v ∂_x f`:
`[𝒜_h(f)]_{p,q} = -(v_q⁺ / Δx)(f_{p,q} - f_{p-1,q}) + (v_q⁻ / Δx)(f_{p+1,q} - f_{p,q})`. -/
noncomputable def upwindAdvection1D1V (G : PhaseGrid1D1V)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Matrix (Fin G.Nx) (Fin G.Nv) ℝ :=
  Matrix.of fun p q ↦
    let v := gridV G q
    let vPos := max v 0
    let vNeg := max (-v) 0
    (-(vPos * (f p q - f (periodicPrev G.Nx p) q)) +
      vNeg * (f (periodicNext G.Nx p) q - f p q)) / gridStepX G

theorem upwindAdvection1D1V_def (G : PhaseGrid1D1V)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    upwindAdvection1D1V G f = Matrix.of fun p q ↦
      (-(max (gridV G q) 0 * (f p q - f (periodicPrev G.Nx p) q)) +
        max (-(gridV G q)) 0 * (f (periodicNext G.Nx p) q - f p q)) / gridStepX G := by
  rw [upwindAdvection1D1V]

@[simp, grind =]
theorem upwindAdvection1D1V_apply (G : PhaseGrid1D1V)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) (q : Fin G.Nv) :
    upwindAdvection1D1V G f p q =
      (-(max (gridV G q) 0 * (f p q - f (periodicPrev G.Nx p) q)) +
        max (-(gridV G q)) 0 * (f (periodicNext G.Nx p) q - f p q)) / gridStepX G := by
  rw [upwindAdvection1D1V]; rfl

/-- **Spatial mass conservation of periodic upwind advection**: for every velocity index `q`,
`∑ p, [𝒜_h(f)]_{p, q} = 0`. -/
theorem sum_x_upwindAdvection1D1V_eq_zero (G : PhaseGrid1D1V)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (q : Fin G.Nv) :
    ∑ p : Fin G.Nx, upwindAdvection1D1V G f p q = 0 := by
  simp_rw [upwindAdvection1D1V_apply, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hprev : ∑ p : Fin G.Nx, (f p q - f (periodicPrev G.Nx p) q) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ p : Fin G.Nx, f (periodicPrev G.Nx p) q = ∑ p : Fin G.Nx, f p q := by
      simpa [periodicNextEquiv_symm_apply] using
        Equiv.sum_comp (periodicNextEquiv G.Nx).symm (fun p ↦ f p q)
    rw [hshift, sub_self]
  have hnext : ∑ p : Fin G.Nx, (f (periodicNext G.Nx p) q - f p q) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ p : Fin G.Nx, f (periodicNext G.Nx p) q = ∑ p : Fin G.Nx, f p q := by
      simpa [periodicNextEquiv_apply] using
        Equiv.sum_comp (periodicNextEquiv G.Nx) (fun p ↦ f p q)
    rw [hshift, sub_self]
  rw [hprev, hnext]
  simp

/-- **K-step separability of upwind advection** (, line 235):
projecting `𝒜_h(K * Vᵀ)` onto `V_j` decouples into products of precomputed `r × r` velocity
moments `⟨v⁺ V_ℓ, V_j⟩_v^h`, `⟨v⁻ V_ℓ, V_j⟩_v^h` and spatial backward/forward differences of `K`. -/
theorem upwindAdvection1D1V_velProj_K_step {r : ℕ} (G : PhaseGrid1D1V)
    (K : Matrix (Fin G.Nx) (Fin r) ℝ) (V : Matrix (Fin G.Nv) (Fin r) ℝ)
    (p : Fin G.Nx) (j : Fin r) :
    velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (K * Vᵀ)) (fun q ↦ V q j) p =
      ∑ ℓ : Fin r,
        ((-(K p ℓ - K (periodicPrev G.Nx p) ℓ) / gridStepX G) *
            innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * V q ℓ) (fun q ↦ V q j) +
          ((K (periodicNext G.Nx p) ℓ - K p ℓ) / gridStepX G) *
            innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * V q ℓ) (fun q ↦ V q j)) := by
  rw [velInnerMatrix_apply]
  have hKV (p' : Fin G.Nx) (q : Fin G.Nv) :
      (K * Vᵀ) p' q = ∑ ℓ : Fin r, K p' ℓ * V q ℓ := by
    rw [Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  have hterm (q : Fin G.Nv) :
      upwindAdvection1D1V G (K * Vᵀ) p q * V q j * gridStepV G =
        ∑ ℓ : Fin r,
          ((-(K p ℓ - K (periodicPrev G.Nx p) ℓ) / gridStepX G) *
              (max (gridV G q) 0 * V q ℓ * V q j * gridStepV G) +
            ((K (periodicNext G.Nx p) ℓ - K p ℓ) / gridStepX G) *
              (max (-(gridV G q)) 0 * V q ℓ * V q j * gridStepV G)) := by
    have hdiff1 : (K * Vᵀ) p q - (K * Vᵀ) (periodicPrev G.Nx p) q =
        ∑ ℓ : Fin r, (K p ℓ - K (periodicPrev G.Nx p) ℓ) * V q ℓ := by
      rw [hKV, hKV, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    have hdiff2 : (K * Vᵀ) (periodicNext G.Nx p) q - (K * Vᵀ) p q =
        ∑ ℓ : Fin r, (K (periodicNext G.Nx p) ℓ - K p ℓ) * V q ℓ := by
      rw [hKV, hKV, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    rw [upwindAdvection1D1V_apply, hdiff1, hdiff2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_add_distrib, innerV_apply, innerV_apply, Finset.mul_sum, Finset.mul_sum]

end UpwindAdvection

end Papers.arxiv_2601_11900
