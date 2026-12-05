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
# Discrete Maxwellian, Separable Fokker–Planck Stencil, and Low-Rank Projections

This module formalizes the discrete local Maxwellian, separable AP weight factorization,
conservative zero-flux 3-point Fokker–Planck stencil, exact kernel characterization, separable
factorization via `velAlphaOp`/`velInvAlphaOp`, and K/S/L low-rank projection formulas from
Section 3 of Zhang and Hu (2026)
(`arXiv:2601.11900v2`, `revised.tex`).

## Main declarations

* `discreteMaxwellian`, `halfMaxwellian`, `alphaWeight`, `betaWeight`,
  `innerV_discreteMaxwellian_one`, `sqrt_discreteMaxwellian_div_eq_alphaWeight_mul_betaWeight`.
* `fpFlux`, `fpOpOfProfile`, `fpOp`, `fpOpOfProfile_eq_stencil`,
  `fpOpOfProfile_zero_flux_conserv`, `fpOpOfProfile_eq_zero_of_mul_eq`, `fpOpOfProfile_eq_zero_iff`,
  `velAlphaOp`, `velInvAlphaOp`, `fpOp_eq_separable`, `fpOp_velProj_K_step`,
  `fpOp_tensorProj_S_step`, `fpOp_spaceProj_L_step`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix Papers.arxiv_2601_11900

/-! ### 1. Discrete Maxwellian and AP Weight Factorization -/

section DiscreteMaxwellian

/-- Normalized discrete local Maxwellian `M_{p,q} = W_{p,q} / ⟨W_p, 1⟩_v^h` with
`W_{p,q} = exp(-(v_q - E_p)² / 2)`. -/
noncomputable def discreteMaxwellian (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (p : Fin G.Nx) (q : Fin G.Nv) : ℝ :=
  Real.exp (-((gridV G q - E p) ^ 2) / 2) /
    ∑ q' : Fin G.Nv, Real.exp (-((gridV G q' - E p) ^ 2) / 2) * gridStepV G

theorem discreteMaxwellian_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (p : Fin G.Nx) (q : Fin G.Nv) :
    discreteMaxwellian G E p q =
      Real.exp (-((gridV G q - E p) ^ 2) / 2) /
        ∑ q' : Fin G.Nv, Real.exp (-((gridV G q' - E p) ^ 2) / 2) * gridStepV G := by
  rw [discreteMaxwellian]

private lemma discreteMaxwellian_denom_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    0 < ∑ q' : Fin G.Nv, Real.exp (-((gridV G q' - E p) ^ 2) / 2) * gridStepV G := by
  have hdv := dv_pos G
  exact Finset.sum_pos (fun q' _ ↦ mul_pos (Real.exp_pos _) hdv) Finset.univ_nonempty

/-- Strict positivity `0 < discreteMaxwellian G E p q` at every phase-space grid node. -/
theorem discreteMaxwellian_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (p : Fin G.Nx) (q : Fin G.Nv) : 0 < discreteMaxwellian G E p q := by
  rw [discreteMaxwellian_def]
  exact div_pos (Real.exp_pos _) (discreteMaxwellian_denom_pos G E p)

/-- Exact discrete velocity normalization `⟨M_p, 1⟩_v^h = 1` for every spatial node `p`. -/
theorem innerV_discreteMaxwellian_one (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    innerV (gridStepV G) (discreteMaxwellian G E p) (fun _ ↦ 1) = 1 := by
  rw [innerV_apply]
  have hden : ∑ q' : Fin G.Nv, Real.exp (-((gridV G q' - E p) ^ 2) / 2) * gridStepV G ≠ 0 :=
    (discreteMaxwellian_denom_pos G E p).ne'
  simp_rw [discreteMaxwellian_def, mul_one, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_self hden

/-- Geometric-mean half-grid Maxwellian `M_{p, q+1/2} = √(M_{p, q} M_{p, q+1})`. -/
noncomputable def halfMaxwellian {Nx Nv : ℕ} (M : Fin Nx → Fin Nv → ℝ)
    (p : Fin Nx) (q : Fin (Nv - 1)) : ℝ :=
  Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩)

theorem halfMaxwellian_def {Nx Nv : ℕ} (M : Fin Nx → Fin Nv → ℝ)
    (p : Fin Nx) (q : Fin (Nv - 1)) :
    halfMaxwellian M p q = Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) := by
  rw [halfMaxwellian]

/-- Strict positivity of `halfMaxwellian M` when `M` is strictly positive. -/
theorem halfMaxwellian_pos {Nx Nv : ℕ} {M : Fin Nx → Fin Nv → ℝ}
    (hM : ∀ p q, 0 < M p q) (p : Fin Nx) (q : Fin (Nv - 1)) :
    0 < halfMaxwellian M p q := by
  rw [halfMaxwellian_def]
  exact Real.sqrt_pos.mpr (mul_pos (hM p _) (hM p _))

/-- Velocity-only AP weight `α_{q+1/2} = exp(Δv / 4 * (v_q + v_{q+1}))`. -/
noncomputable def alphaWeight (G : PhaseGrid1D1V) (q : Fin (G.Nv - 1)) : ℝ :=
  Real.exp (gridStepV G / 4 * (gridV G ⟨q.1, by omega⟩ + gridV G ⟨q.1 + 1, by omega⟩))

theorem alphaWeight_def (G : PhaseGrid1D1V) (q : Fin (G.Nv - 1)) :
    alphaWeight G q =
      Real.exp (gridStepV G / 4 * (gridV G ⟨q.1, by omega⟩ + gridV G ⟨q.1 + 1, by omega⟩)) := by
  rw [alphaWeight]

/-- Strict positivity of `alphaWeight G q`. -/
theorem alphaWeight_pos (G : PhaseGrid1D1V) (q : Fin (G.Nv - 1)) : 0 < alphaWeight G q := by
  rw [alphaWeight_def]
  exact Real.exp_pos _

/-- Space-only AP weight `β_p = exp(-Δv / 2 * E_p)`. -/
noncomputable def betaWeight (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) : ℝ :=
  Real.exp (-(gridStepV G / 2 * E p))

theorem betaWeight_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    betaWeight G E p = Real.exp (-(gridStepV G / 2 * E p)) := by rw [betaWeight]

/-- Strict positivity of `betaWeight G E p`. -/
theorem betaWeight_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    0 < betaWeight G E p := by
  rw [betaWeight_def]
  exact Real.exp_pos _

/-- **Exact separable ratio identity**:
`√(M_{p,q} / M_{p,q+1}) = α_{q+1/2} * β_p`. -/
theorem sqrt_discreteMaxwellian_div_eq_alphaWeight_mul_betaWeight
    (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) (q : Fin (G.Nv - 1)) :
    Real.sqrt (discreteMaxwellian G E p ⟨q.1, by omega⟩ /
        discreteMaxwellian G E p ⟨q.1 + 1, by omega⟩) =
      alphaWeight G q * betaWeight G E p := by
  have hden : ∑ q' : Fin G.Nv, Real.exp (-((gridV G q' - E p) ^ 2) / 2) * gridStepV G ≠ 0 :=
    (discreteMaxwellian_denom_pos G E p).ne'
  rw [discreteMaxwellian_def, discreteMaxwellian_def, div_div_div_cancel_right₀ hden,
    ← Real.exp_sub, Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le
      (mul_pos (alphaWeight_pos G q) (betaWeight_pos G E p)).le]
  rw [alphaWeight_def, betaWeight_def, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  have hstep : gridV G ⟨q.1 + 1, by omega⟩ - gridV G ⟨q.1, by omega⟩ = gridStepV G :=
    gridV_succ_sub G q
  have hdiff : ((gridV G ⟨q.1 + 1, by omega⟩ - E p) ^ 2 -
      (gridV G ⟨q.1, by omega⟩ - E p) ^ 2) =
      gridStepV G * (gridV G ⟨q.1, by omega⟩ + gridV G ⟨q.1 + 1, by omega⟩ - 2 * E p) := by
    calc ((gridV G ⟨q.1 + 1, by omega⟩ - E p) ^ 2 - (gridV G ⟨q.1, by omega⟩ - E p) ^ 2)
        = (gridV G ⟨q.1 + 1, by omega⟩ - gridV G ⟨q.1, by omega⟩) *
            (gridV G ⟨q.1, by omega⟩ + gridV G ⟨q.1 + 1, by omega⟩ - 2 * E p) := by ring
      _ = gridStepV G * (gridV G ⟨q.1, by omega⟩ + gridV G ⟨q.1 + 1, by omega⟩ - 2 * E p) := by
            rw [hstep]
  nlinarith [hdiff]

end DiscreteMaxwellian

/-! ### 2. Discrete Fokker–Planck Flux, 3-Point Stencil, Separability, and Projections -/

section DiscreteFokkerPlanck

section ProfileOps

variable {Nx Nv : ℕ}

/-- Half-grid Fokker–Planck flux `𝓙_{p, q+1/2} = M_{p, q+1/2} ((f/M)_{p, q+1} - (f/M)_{p, q}) /
Δv`. -/
noncomputable def fpFlux (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) (q : Fin (Nv - 1)) : ℝ :=
  halfMaxwellian M p q *
    (f p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩ -
      f p ⟨q.1, by omega⟩ / M p ⟨q.1, by omega⟩) / dv

theorem fpFlux_def (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) (q : Fin (Nv - 1)) :
    fpFlux dv M f p q =
      halfMaxwellian M p q *
        (f p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩ -
          f p ⟨q.1, by omega⟩ / M p ⟨q.1, by omega⟩) / dv := by rw [fpFlux]

/-- Conservative zero-flux discrete Fokker–Planck operator `[ℒ_h(f)]_{p,q}` associated with an
arbitrary velocity profile `M`. -/
noncomputable def fpOpOfProfile (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) : Matrix (Fin Nx) (Fin Nv) ℝ :=
  Matrix.of fun p q ↦
    ((if h1 : q.1 + 1 < Nv then fpFlux dv M f p ⟨q.1, by omega⟩ else 0) -
      (if h0 : 0 < q.1 then fpFlux dv M f p ⟨q.1 - 1, by omega⟩ else 0)) / dv

theorem fpOpOfProfile_def (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) :
    fpOpOfProfile dv M f = Matrix.of fun p q ↦
      ((if h1 : q.1 + 1 < Nv then fpFlux dv M f p ⟨q.1, by omega⟩ else 0) -
        (if h0 : 0 < q.1 then fpFlux dv M f p ⟨q.1 - 1, by omega⟩ else 0)) / dv := by
  rw [fpOpOfProfile]

@[simp, grind =]
theorem fpOpOfProfile_apply (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) (q : Fin Nv) :
    fpOpOfProfile dv M f p q =
      ((if h1 : q.1 + 1 < Nv then fpFlux dv M f p ⟨q.1, by omega⟩ else 0) -
        (if h0 : 0 < q.1 then fpFlux dv M f p ⟨q.1 - 1, by omega⟩ else 0)) / dv := by
  rw [fpOpOfProfile]
  rfl

private lemma fpFlux_eq_sqrt_ratios {M : Fin Nx → Fin Nv → ℝ} (hM : ∀ p q, 0 < M p q)
    (dv : ℝ) (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) (q : Fin (Nv - 1)) :
    fpFlux dv M f p q =
      (Real.sqrt (M p ⟨q.1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩) * f p ⟨q.1 + 1, by omega⟩ -
        Real.sqrt (M p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1, by omega⟩) * f p ⟨q.1, by omega⟩) / dv := by
  rw [fpFlux_def, halfMaxwellian_def]
  have ha : 0 < M p ⟨q.1, by omega⟩ := hM p _
  have hb : 0 < M p ⟨q.1 + 1, by omega⟩ := hM p _
  have h1 : Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) / M p ⟨q.1 + 1, by omega⟩ =
      Real.sqrt (M p ⟨q.1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩) := by
    calc Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) / M p ⟨q.1 + 1, by omega⟩
        = Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) /
            Real.sqrt (M p ⟨q.1 + 1, by omega⟩ ^ 2) := by rw [Real.sqrt_sq hb.le]
      _ = Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩ /
            M p ⟨q.1 + 1, by omega⟩ ^ 2) := by rw [← Real.sqrt_div (mul_nonneg ha.le hb.le)]
      _ = Real.sqrt (M p ⟨q.1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩) := by
          rw [sq, mul_div_mul_right _ _ hb.ne']
  have h2 : Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) / M p ⟨q.1, by omega⟩ =
      Real.sqrt (M p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1, by omega⟩) := by
    calc Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) / M p ⟨q.1, by omega⟩
        = Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) /
            Real.sqrt (M p ⟨q.1, by omega⟩ ^ 2) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩ /
            M p ⟨q.1, by omega⟩ ^ 2) := by rw [← Real.sqrt_div (mul_nonneg ha.le hb.le)]
      _ = Real.sqrt (M p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1, by omega⟩) := by
          rw [sq, mul_comm (M p ⟨q.1, by omega⟩) (M p ⟨q.1 + 1, by omega⟩),
            mul_div_mul_right _ _ ha.ne']
  congr 1
  calc Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) *
        (f p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩ -
          f p ⟨q.1, by omega⟩ / M p ⟨q.1, by omega⟩)
      = (Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) / M p ⟨q.1 + 1, by omega⟩) *
          f p ⟨q.1 + 1, by omega⟩ -
        (Real.sqrt (M p ⟨q.1, by omega⟩ * M p ⟨q.1 + 1, by omega⟩) / M p ⟨q.1, by omega⟩) *
          f p ⟨q.1, by omega⟩ := by ring
    _ = Real.sqrt (M p ⟨q.1, by omega⟩ / M p ⟨q.1 + 1, by omega⟩) * f p ⟨q.1 + 1, by omega⟩ -
        Real.sqrt (M p ⟨q.1 + 1, by omega⟩ / M p ⟨q.1, by omega⟩) * f p ⟨q.1, by omega⟩ := by
      rw [h1, h2]

/-- **Conservative three-point stencil form** of `fpOpOfProfile`
for any strictly positive profile `M`. -/
theorem fpOpOfProfile_eq_stencil {M : Fin Nx → Fin Nv → ℝ} (hM : ∀ p q, 0 < M p q)
    (dv : ℝ) (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) (q : Fin Nv) :
    fpOpOfProfile dv M f p q =
      ((if h1 : q.1 + 1 < Nv then
          Real.sqrt (M p q / M p ⟨q.1 + 1, h1⟩) * f p ⟨q.1 + 1, h1⟩ -
            Real.sqrt (M p ⟨q.1 + 1, h1⟩ / M p q) * f p q
        else 0) -
       (if h0 : 0 < q.1 then
          Real.sqrt (M p ⟨q.1 - 1, by omega⟩ / M p q) * f p q -
            Real.sqrt (M p q / M p ⟨q.1 - 1, by omega⟩) * f p ⟨q.1 - 1, by omega⟩
        else 0)) / dv ^ 2 := by
  rw [fpOpOfProfile_apply]
  have h1_eq : (if h1 : q.1 + 1 < Nv then fpFlux dv M f p ⟨q.1, by omega⟩ else 0) =
      (if h1 : q.1 + 1 < Nv then
        Real.sqrt (M p q / M p ⟨q.1 + 1, h1⟩) * f p ⟨q.1 + 1, h1⟩ -
          Real.sqrt (M p ⟨q.1 + 1, h1⟩ / M p q) * f p q
      else 0) / dv := by
    split_ifs with h1
    · exact fpFlux_eq_sqrt_ratios hM dv f p ⟨q.1, by omega⟩
    · simp
  have h0_eq : (if h0 : 0 < q.1 then fpFlux dv M f p ⟨q.1 - 1, by omega⟩ else 0) =
      (if h0 : 0 < q.1 then
        Real.sqrt (M p ⟨q.1 - 1, by omega⟩ / M p q) * f p q -
          Real.sqrt (M p q / M p ⟨q.1 - 1, by omega⟩) * f p ⟨q.1 - 1, by omega⟩
      else 0) / dv := by
    split_ifs with h0
    · rw [fpFlux_eq_sqrt_ratios hM]
      have hidx : (⟨(q.1 - 1) + 1, by omega⟩ : Fin Nv) = q := Fin.ext (by dsimp; omega)
      rw [hidx]
    · simp
  rw [h1_eq, h0_eq, ← sub_div, div_div, ← sq]

private lemma sum_fin_flux_right (Nv : ℕ) (g : Fin (Nv - 1) → ℝ) :
    (∑ q : Fin Nv, if h : q.1 + 1 < Nv then g ⟨q.1, by omega⟩ else 0) =
      ∑ k : Fin (Nv - 1), g k := by
  cases Nv with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last m).1 + 1 < m + 1) := by simp
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 + 1 < m + 1 := by simp [k.isLt]
    split_ifs
    rfl

private lemma sum_fin_flux_left (Nv : ℕ) (g : Fin (Nv - 1) → ℝ) :
    (∑ q : Fin Nv, if h : 0 < q.1 then g ⟨q.1 - 1, by omega⟩ else 0) =
      ∑ k : Fin (Nv - 1), g k := by
  cases Nv with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    rfl

/-- **Discrete summation-by-parts identity** for `fpOpOfProfile`:
`∑ q, [ℒ_h(f)]_{p,q} u_q = - (∑ k, 𝓙_{p, k+1/2} (u_{k+1} - u_k)) / Δv`. -/
theorem sum_fpOpOfProfile_mul (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) (u : Fin Nv → ℝ) :
    ∑ q : Fin Nv, fpOpOfProfile dv M f p q * u q =
      -(∑ k : Fin (Nv - 1),
          fpFlux dv M f p k * (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩)) / dv := by
  simp_rw [fpOpOfProfile_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hr : (∑ q : Fin Nv, (if h1 : q.1 + 1 < Nv then fpFlux dv M f p ⟨q.1, by omega⟩ else 0) *
      u q) = ∑ k : Fin (Nv - 1), fpFlux dv M f p k * u ⟨k.1, by omega⟩ := by
    have hsum := sum_fin_flux_right Nv (fun k ↦ fpFlux dv M f p k * u ⟨k.1, by omega⟩)
    rw [← hsum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  have hl : (∑ q : Fin Nv, (if h0 : 0 < q.1 then fpFlux dv M f p ⟨q.1 - 1, by omega⟩ else 0) *
      u q) = ∑ k : Fin (Nv - 1), fpFlux dv M f p k * u ⟨k.1 + 1, by omega⟩ := by
    have hsum := sum_fin_flux_left Nv (fun k ↦ fpFlux dv M f p k * u ⟨k.1 + 1, by omega⟩)
    rw [← hsum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h0
    · have hq : (⟨(q.1 - 1) + 1, by omega⟩ : Fin Nv) = q := Fin.ext (by dsimp; omega)
      rw [hq]
    · simp
  rw [hr, hl, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Local zero-flux mass conservation**: `∑ q, [ℒ_h(f)]_{p, q} = 0` for every spatial cell `p`. -/
theorem fpOpOfProfile_zero_flux_conserv (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) :
    ∑ q : Fin Nv, fpOpOfProfile dv M f p q = 0 := by
  have h := sum_fpOpOfProfile_mul dv M f p (fun _ ↦ 1)
  simpa using h

/-- Velocity-moment conservation `densityVec dv (fpOpOfProfile dv M f) = 0`. -/
@[simp]
theorem densityVec_fpOpOfProfile (dv : ℝ) (M : Fin Nx → Fin Nv → ℝ)
    (f : Matrix (Fin Nx) (Fin Nv) ℝ) :
    densityVec dv (fpOpOfProfile dv M f) = 0 := by
  ext p
  rw [densityVec_apply, Pi.zero_apply, ← Finset.sum_mul, fpOpOfProfile_zero_flux_conserv, zero_mul]

/-- Local equilibria `f_{p,q} = ρ_p M_{p,q}` lie in the kernel of `fpOpOfProfile`. -/
theorem fpOpOfProfile_eq_zero_of_mul_eq (dv : ℝ) {M : Fin Nx → Fin Nv → ℝ}
    (hM : ∀ p q, M p q ≠ 0) {f : Matrix (Fin Nx) (Fin Nv) ℝ} {ρ : Fin Nx → ℝ}
    (hf : ∀ p q, f p q = ρ p * M p q) : fpOpOfProfile dv M f = 0 := by
  have hflux : ∀ p q, fpFlux dv M f p q = 0 := fun p q ↦ by
    rw [fpFlux_def, hf, hf, mul_div_cancel_right₀ _ (hM p _),
      mul_div_cancel_right₀ _ (hM p _), sub_self, mul_zero, zero_div]
  ext p q
  rw [fpOpOfProfile_apply, Matrix.zero_apply]
  simp [hflux]

/-- **Exact kernel characterization of `fpOpOfProfile`**: for `0 < dv` and `0 < M`,
`fpOpOfProfile dv M f = 0 ↔ ∃ ρ, ∀ p q, f p q = ρ p * M p q`. -/
theorem fpOpOfProfile_eq_zero_iff {dv : ℝ} (hdv : 0 < dv) {M : Fin Nx → Fin Nv → ℝ}
    (hM : ∀ p q, 0 < M p q) (f : Matrix (Fin Nx) (Fin Nv) ℝ) :
    fpOpOfProfile dv M f = 0 ↔ ∃ ρ : Fin Nx → ℝ, ∀ p q, f p q = ρ p * M p q := by
  constructor
  · intro hzero
    cases Nv with
    | zero => exact ⟨fun _ ↦ 0, fun p q ↦ q.elim0⟩
    | succ m =>
      refine ⟨fun p ↦ f p 0 / M p 0, fun p q ↦ ?_⟩
      let u : Fin (m + 1) → ℝ := fun q' ↦ f p q' / M p q'
      have hsbp := sum_fpOpOfProfile_mul dv M f p u
      have hlhs : ∑ q' : Fin (m + 1), fpOpOfProfile dv M f p q' * u q' = 0 := by
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        have hq0 : fpOpOfProfile dv M f p q' = 0 := congrFun (congrFun hzero p) q'
        rw [hq0, zero_mul]
      rw [hlhs] at hsbp
      have hsum_flux : ∑ k : Fin m,
          fpFlux dv M f p k * (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) = 0 := by
        have hdiv0 := hsbp.symm
        rw [div_eq_zero_iff] at hdiv0
        exact neg_eq_zero.mp (hdiv0.resolve_right hdv.ne')
      have hsum0 : ∑ k : Fin m,
          halfMaxwellian M p k * (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) ^ 2 / dv = 0 := by
        rw [← hsum_flux]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hflux_k : fpFlux dv M f p k =
            halfMaxwellian M p k * (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) / dv := by
          rw [fpFlux_def]
        rw [hflux_k]
        ring
      have hterm0 : ∀ k : Fin m,
          halfMaxwellian M p k * (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) ^ 2 / dv = 0 := by
        intro k
        refine (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ ?_).mp hsum0 k (Finset.mem_univ k)
        exact div_nonneg (mul_nonneg (halfMaxwellian_pos hM p k').le (sq_nonneg _)) hdv.le
      have hstep : ∀ k : Fin m, u ⟨k.1 + 1, by omega⟩ = u ⟨k.1, by omega⟩ := fun k ↦ by
        have hk := hterm0 k
        have hpos : 0 < halfMaxwellian M p k / dv := div_pos (halfMaxwellian_pos hM p k) hdv
        have hmul : (halfMaxwellian M p k / dv) *
            (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) ^ 2 = 0 := by
          rw [div_mul_eq_mul_div]
          exact hk
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne'))
      have hu_const : ∀ j : ℕ, (hj : j < m + 1) → u ⟨j, hj⟩ = u 0 := fun j ↦ by
        induction j with
        | zero => intro _; rfl
        | succ j ih => intro hj; exact (hstep ⟨j, by omega⟩).trans (ih (by omega))
      have hq : f p q / M p q = f p 0 / M p 0 := by simpa [u] using hu_const q.1 q.isLt
      calc f p q = (f p q / M p q) * M p q := (div_mul_cancel₀ _ (hM p q).ne').symm
        _ = (f p 0 / M p 0) * M p q := by rw [hq]
  · rintro ⟨ρ, hρ⟩
    exact fpOpOfProfile_eq_zero_of_mul_eq dv (fun p q ↦ (hM p q).ne') hρ

end ProfileOps

/-- Discrete Fokker–Planck operator `ℒ_h[E]` on a grid `G` with electric field `E`. -/
noncomputable def fpOp (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Matrix (Fin G.Nx) (Fin G.Nv) ℝ :=
  fpOpOfProfile (gridStepV G) (discreteMaxwellian G E) f

theorem fpOp_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    fpOp G E f = fpOpOfProfile (gridStepV G) (discreteMaxwellian G E) f := by rw [fpOp]

/-- Velocity difference operator `𝓣^{(α)}` appearing in `\eqref{eq:fp_discrete_separable}`. -/
noncomputable def velAlphaOp (G : PhaseGrid1D1V) : Matrix (Fin G.Nv) (Fin G.Nv) ℝ :=
  Matrix.of fun q q' ↦
    ((if h1 : q.1 + 1 < G.Nv then
        if q'.1 = q.1 + 1 then alphaWeight G ⟨q.1, by omega⟩ else 0
      else 0) -
     (if h0 : 0 < q.1 then
        if q' = q then alphaWeight G ⟨q.1 - 1, by omega⟩ else 0
      else 0)) / gridStepV G ^ 2

theorem velAlphaOp_def (G : PhaseGrid1D1V) :
    velAlphaOp G = Matrix.of fun q q' ↦
      ((if h1 : q.1 + 1 < G.Nv then
          if q'.1 = q.1 + 1 then alphaWeight G ⟨q.1, by omega⟩ else 0
        else 0) -
       (if h0 : 0 < q.1 then
          if q' = q then alphaWeight G ⟨q.1 - 1, by omega⟩ else 0
        else 0)) / gridStepV G ^ 2 := by rw [velAlphaOp]

/-- Matrix-vector action of `velAlphaOp G`:
`[𝓣^{(α)} w]_q = (α_{q+1/2} w_{q+1} - α_{q-1/2} w_q) / Δv²` (with zero-flux ends). -/
theorem velAlphaOp_mulVec (G : PhaseGrid1D1V) (w : Fin G.Nv → ℝ) (q : Fin G.Nv) :
    (velAlphaOp G *ᵥ w) q =
      ((if h1 : q.1 + 1 < G.Nv then alphaWeight G ⟨q.1, by omega⟩ * w ⟨q.1 + 1, h1⟩ else 0) -
       (if h0 : 0 < q.1 then alphaWeight G ⟨q.1 - 1, by omega⟩ * w q else 0)) /
        gridStepV G ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, velAlphaOp_def, Matrix.of_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · split_ifs with h1
    · have heq : ∀ q' : Fin G.Nv,
          (if q'.1 = q.1 + 1 then alphaWeight G ⟨q.1, by omega⟩ else 0) * w q' =
            if q' = ⟨q.1 + 1, h1⟩ then alphaWeight G ⟨q.1, by omega⟩ * w q' else 0 := fun q' ↦ by
        by_cases hq : q' = ⟨q.1 + 1, h1⟩
        · subst hq; simp
        · have hne : q'.1 ≠ q.1 + 1 := fun h ↦ hq (Fin.ext h)
          simp [hq, hne]
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp
  · split_ifs with h0
    · simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp

/-- Velocity difference operator `𝓣^{(1/α)}` appearing in `\eqref{eq:fp_discrete_separable}`. -/
noncomputable def velInvAlphaOp (G : PhaseGrid1D1V) : Matrix (Fin G.Nv) (Fin G.Nv) ℝ :=
  Matrix.of fun q q' ↦
    ((if h0 : 0 < q.1 then
        if q'.1 = q.1 - 1 then (alphaWeight G ⟨q.1 - 1, by omega⟩)⁻¹ else 0
      else 0) -
     (if h1 : q.1 + 1 < G.Nv then
        if q' = q then (alphaWeight G ⟨q.1, by omega⟩)⁻¹ else 0
      else 0)) / gridStepV G ^ 2

theorem velInvAlphaOp_def (G : PhaseGrid1D1V) :
    velInvAlphaOp G = Matrix.of fun q q' ↦
      ((if h0 : 0 < q.1 then
          if q'.1 = q.1 - 1 then (alphaWeight G ⟨q.1 - 1, by omega⟩)⁻¹ else 0
        else 0) -
       (if h1 : q.1 + 1 < G.Nv then
          if q' = q then (alphaWeight G ⟨q.1, by omega⟩)⁻¹ else 0
        else 0)) / gridStepV G ^ 2 := by rw [velInvAlphaOp]

/-- Matrix-vector action of `velInvAlphaOp G`:
`[𝓣^{(1/α)} w]_q = (w_{q-1} / α_{q-1/2} - w_q / α_{q+1/2}) / Δv²` (with zero-flux ends). -/
theorem velInvAlphaOp_mulVec (G : PhaseGrid1D1V) (w : Fin G.Nv → ℝ) (q : Fin G.Nv) :
    (velInvAlphaOp G *ᵥ w) q =
      ((if h0 : 0 < q.1 then w ⟨q.1 - 1, by omega⟩ / alphaWeight G ⟨q.1 - 1, by omega⟩ else 0) -
       (if h1 : q.1 + 1 < G.Nv then w q / alphaWeight G ⟨q.1, by omega⟩ else 0)) /
        gridStepV G ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, velInvAlphaOp_def, Matrix.of_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · split_ifs with h0
    · have heq : ∀ q' : Fin G.Nv,
          (if q'.1 = q.1 - 1 then (alphaWeight G ⟨q.1 - 1, by omega⟩)⁻¹ else 0) * w q' =
            if q' = ⟨q.1 - 1, by omega⟩ then
              w q' / alphaWeight G ⟨q.1 - 1, by omega⟩ else 0 := fun q' ↦ by
        by_cases hq : q' = ⟨q.1 - 1, by omega⟩
        · subst hq; simp [div_eq_inv_mul]
        · have hne : q'.1 ≠ q.1 - 1 := fun h ↦ hq (Fin.ext h)
          simp [hq, hne]
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp
  · split_ifs with h1
    · simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        inv_mul_eq_div]
    · simp

private lemma diagonal_mul_mul_transpose_apply {m n : ℕ} (d : Fin m → ℝ)
    (f : Matrix (Fin m) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (p : Fin m) (q : Fin n) :
    (Matrix.diagonal d * f * Tᵀ) p q = d p * (T *ᵥ f p) q := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

/-- **Exact separable decomposition of the discrete Fokker–Planck operator**:
`ℒ_h[E](f) = diag(β) f (𝓣^{(α)})ᵀ + diag(β⁻¹) f (𝓣^{(1/α)})ᵀ`. -/
theorem fpOp_eq_separable (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    fpOp G E f =
      Matrix.diagonal (betaWeight G E) * f * (velAlphaOp G)ᵀ +
      Matrix.diagonal (fun p ↦ (betaWeight G E p)⁻¹) * f * (velInvAlphaOp G)ᵀ := by
  ext p q
  rw [Matrix.add_apply, diagonal_mul_mul_transpose_apply, diagonal_mul_mul_transpose_apply,
    velAlphaOp_mulVec, velInvAlphaOp_mulVec, fpOp_def,
    fpOpOfProfile_eq_stencil (discreteMaxwellian_pos G E)]
  have hplus : ∀ h1 : q.1 + 1 < G.Nv,
      Real.sqrt (discreteMaxwellian G E p q / discreteMaxwellian G E p ⟨q.1 + 1, h1⟩) =
        alphaWeight G ⟨q.1, by omega⟩ * betaWeight G E p := fun _ ↦
    sqrt_discreteMaxwellian_div_eq_alphaWeight_mul_betaWeight G E p ⟨q.1, by omega⟩
  have hplus_inv : ∀ h1 : q.1 + 1 < G.Nv,
      Real.sqrt (discreteMaxwellian G E p ⟨q.1 + 1, h1⟩ / discreteMaxwellian G E p q) =
        (alphaWeight G ⟨q.1, by omega⟩ * betaWeight G E p)⁻¹ := fun h1 ↦ by
    rw [← hplus h1, ← Real.sqrt_inv, inv_div]
  have hminus : ∀ h0 : 0 < q.1,
      Real.sqrt (discreteMaxwellian G E p ⟨q.1 - 1, by omega⟩ / discreteMaxwellian G E p q) =
        alphaWeight G ⟨q.1 - 1, by omega⟩ * betaWeight G E p := fun h0 ↦ by
    have h := sqrt_discreteMaxwellian_div_eq_alphaWeight_mul_betaWeight G E p ⟨q.1 - 1, by omega⟩
    have hidx : (⟨(q.1 - 1) + 1, by omega⟩ : Fin G.Nv) = q := Fin.ext (by dsimp; omega)
    simpa only [hidx] using h
  have hminus_inv : ∀ h0 : 0 < q.1,
      Real.sqrt (discreteMaxwellian G E p q / discreteMaxwellian G E p ⟨q.1 - 1, by omega⟩) =
        (alphaWeight G ⟨q.1 - 1, by omega⟩ * betaWeight G E p)⁻¹ := fun h0 ↦ by
    rw [← hminus h0, ← Real.sqrt_inv, inv_div]
  by_cases h1 : q.1 + 1 < G.Nv <;> by_cases h0 : 0 < q.1
  · simp only [h1, h0, ↓reduceDIte]
    rw [hplus h1, hplus_inv h1, hminus h0, hminus_inv h0]
    simp only [mul_inv_rev, div_eq_inv_mul]
    ring
  · simp only [h1, h0, ↓reduceDIte]
    rw [hplus h1, hplus_inv h1]
    simp only [mul_inv_rev, div_eq_inv_mul]
    ring
  · simp only [h1, h0, ↓reduceDIte]
    rw [hminus h0, hminus_inv h0]
    simp only [mul_inv_rev, div_eq_inv_mul]
    ring
  · simp [h1, h0]

/-- **K-step low-rank projection formula** (, line 328):
for `f = K * Vᵀ`, projecting `ℒ_h[E](f)` onto velocity basis vector `V_j` decouples into
`β_p` and `β_p⁻¹` weighted combinations of precomputed `r × r` velocity matrices. -/
theorem fpOp_velProj_K_step {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (K : Matrix (Fin G.Nx) (Fin r) ℝ) (V : Matrix (Fin G.Nv) (Fin r) ℝ)
    (p : Fin G.Nx) (j : Fin r) :
    velInnerMatrix (gridStepV G) (fpOp G E (K * Vᵀ)) (fun q ↦ V q j) p =
      ∑ ℓ : Fin r, K p ℓ *
        (betaWeight G E p *
            innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j) +
          (betaWeight G E p)⁻¹ *
            innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j)) := by
  rw [velInnerMatrix_apply, fpOp_eq_separable]
  simp only [Matrix.add_apply, diagonal_mul_mul_transpose_apply, add_mul, Finset.sum_add_distrib]
  have hlin (T : Matrix (Fin G.Nv) (Fin G.Nv) ℝ) (b : Fin G.Nx → ℝ) :
      (∑ q : Fin G.Nv, b p * (T *ᵥ (K * Vᵀ) p) q * V q j * gridStepV G) =
        ∑ ℓ : Fin r, K p ℓ *
          (b p * innerV (gridStepV G) (T *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j)) := by
    have hrow : (K * Vᵀ) p = ∑ ℓ : Fin r, K p ℓ • (fun q ↦ V q ℓ) := by
      ext q
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hrow, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [innerV_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hlin (velAlphaOp G) (betaWeight G E), hlin (velInvAlphaOp G) (fun p' ↦ (betaWeight G E p')⁻¹),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- **S-step low-rank projection formula** (, line 341):
for `f = X * S * Vᵀ`, projecting `ℒ_h[E](f)` onto `X_i V_j` decouples into products of spatial
`β`-weighted Gram matrices and velocity `α`-weighted matrices. -/
theorem fpOp_tensorProj_S_step {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin G.Nv) (Fin r) ℝ) (i j : Fin r) :
    innerXV (gridStepX G) (gridStepV G) (fpOp G E (lowRankAnsatz X S V))
        (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)) =
      ∑ k : Fin r, ∑ ℓ : Fin r, S k ℓ *
        (innerX (gridStepX G) (fun p ↦ betaWeight G E p * X p k) (fun p ↦ X p i) *
            innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j) +
          innerX (gridStepX G) (fun p ↦ (betaWeight G E p)⁻¹ * X p k) (fun p ↦ X p i) *
            innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j)) := by
  rw [innerXV_eq_innerX_velInner, innerX_apply, lowRankAnsatz_def]
  simp_rw [fpOp_velProj_K_step G E (X * S) V _ j]
  have hp (p : Fin G.Nx) :
      (∑ ℓ : Fin r, (X * S) p ℓ *
        (betaWeight G E p *
            innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j) +
          (betaWeight G E p)⁻¹ *
            innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j))) *
        X p i * gridStepX G =
      ∑ k : Fin r, ∑ ℓ : Fin r, S k ℓ *
        ((betaWeight G E p * X p k * X p i * gridStepX G) *
            innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j) +
          ((betaWeight G E p)⁻¹ * X p k * X p i * gridStepX G) *
            innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j)) := by
    have hXS (ℓ : Fin r) : (X * S) p ℓ = ∑ k : Fin r, X p k * S k ℓ := Matrix.mul_apply
    have hterm (ℓ : Fin r) :
        (X * S) p ℓ *
          (betaWeight G E p *
              innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j) +
            (betaWeight G E p)⁻¹ *
              innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j)) =
        ∑ k : Fin r, S k ℓ *
          ((betaWeight G E p * X p k) *
              innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j) +
            ((betaWeight G E p)⁻¹ * X p k) *
              innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ V q ℓ)) (fun q ↦ V q j)) := by
      rw [hXS ℓ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  simp_rw [hp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [innerX_apply, Finset.sum_add_distrib, Finset.sum_mul]

/-- **L-step low-rank projection formula** (, line 354):
for `f = X * Lᵀ`, projecting `ℒ_h[E](f)` onto spatial basis vector `X_i` decouples into a sum of
`β`-weighted spatial matrices times tridiagonal velocity operators on `L_k`. -/
theorem fpOp_spaceProj_L_step {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (L : Matrix (Fin G.Nv) (Fin r) ℝ)
    (i : Fin r) (q : Fin G.Nv) :
    spaceInnerMatrix (gridStepX G) (fpOp G E (X * Lᵀ)) (fun p ↦ X p i) q =
      ∑ k : Fin r,
        (innerX (gridStepX G) (fun p ↦ betaWeight G E p * X p k) (fun p ↦ X p i) *
            (velAlphaOp G *ᵥ (fun q' ↦ L q' k)) q +
          innerX (gridStepX G) (fun p ↦ (betaWeight G E p)⁻¹ * X p k) (fun p ↦ X p i) *
            (velInvAlphaOp G *ᵥ (fun q' ↦ L q' k)) q) := by
  rw [spaceInnerMatrix_apply, fpOp_eq_separable]
  simp only [Matrix.add_apply, diagonal_mul_mul_transpose_apply, add_mul, Finset.sum_add_distrib]
  have hlin (T : Matrix (Fin G.Nv) (Fin G.Nv) ℝ) (b : Fin G.Nx → ℝ) :
      (∑ p : Fin G.Nx, b p * (T *ᵥ (X * Lᵀ) p) q * X p i * gridStepX G) =
        ∑ k : Fin r,
          innerX (gridStepX G) (fun p ↦ b p * X p k) (fun p ↦ X p i) *
            (T *ᵥ (fun q' ↦ L q' k)) q := by
    have hrow (p : Fin G.Nx) : (X * Lᵀ) p = ∑ k : Fin r, X p k • (fun q' ↦ L q' k) := by
      ext q'
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hmul (p : Fin G.Nx) : (T *ᵥ (X * Lᵀ) p) q =
        ∑ k : Fin r, X p k * (T *ᵥ (fun q' ↦ L q' k)) q := by
      rw [hrow p, Matrix.mulVec_sum]
      simp [Matrix.mulVec_smul]
    simp_rw [hmul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [innerX_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hlin (velAlphaOp G) (betaWeight G E), hlin (velInvAlphaOp G) (fun p ↦ (betaWeight G E p)⁻¹),
    ← Finset.sum_add_distrib]

end DiscreteFokkerPlanck

end Papers.arxiv_2601_11900
