module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_15881.BCHModifiedHamiltonian
public import Papers.arxiv_2605_15881.TorusFourier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Modified-Hamiltonian Long-Time Stability of Symplectic Neural Operators

This module formalizes exact Hilbert Hamiltonian ODE conservation, backward-error rollout
stability for Symplectic Neural Operators (SNOs) on strong symplectic real Hilbert phase spaces,
and an infinite-dimensional non-commuting torus phase-space witness, under standard Lean axioms:

1. **Exact Hilbert Hamiltonian flow conservation and rollout stability**: ODE-level flows
   `IsHilbertHamiltonianFlowOn`, exact trajectory energy conservation, Lie-derivative Fundamental
   Theorem of Calculus formula, and drift bounds `|H(u_n) - H(u_0)| ≤ C ε + C n ε^{m+1}` (`≤ C ε`
   for `n ≤ c ε^{-m}`).
2. **Infinite-dimensional non-commuting torus witness**: instantiation on
   `CanonicalPhaseSpace (TorusL2Real 1 1)` exhibiting `{H, K₁} ≠ 0`, `H(S_ε(0)) ≠ H(0)`, and
   rollout confinement and `O(ε)` energy stability over the `O(ε⁻¹)` horizon.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2605_15881`:
* `IsHilbertHamiltonianFlowOn`, `apply_eq_of_isHilbertHamiltonianFlowOn`,
  `hilbertHamiltonianFlow_sub_eq_integral_lieDeriv`, `sno_modified_hamiltonian_stability`.
* `TorusPhaseSpace1D`, `torusOscHamiltonian`, `torusShearPert`, `torusLearnedMap`,
  `poissonBracket_torusOsc_torusShear_ne_zero`, `torus_sno_modified_hamiltonian_nonvacuity`.

## Source correspondence

* `arXiv:2605.15881v1`, Section 4.5 (`template.tex` lines 864–910) and Appendix A.7
  (`template.tex` lines 1492–1673), `\label{thm:sno_modified_hamiltonian}`:
  `apply_eq_of_isHilbertHamiltonianFlowOn`, `sno_modified_hamiltonian_stability`,
  `torus_sno_modified_hamiltonian_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_15881

open TauCeti SymplecticGeometry MeasureTheory Filter
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Exact Hilbert Hamiltonian Flow Conservation and SNO Long-Time Stability -/

section HamiltonianFlowAndStability

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Exact Hilbert Hamiltonian flow `Φ : ℝ → P → P` for `F : P → ℝ` on `U ⊆ P` over `[0, T]`,
solving `d/dt Φ_t(z) = X_F(Φ_t(z))` within `[0, T]` with `Φ_0 = id` and `Φ_t(U) ⊆ U`. -/
def IsHilbertHamiltonianFlowOn (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (F : P → ℝ) (Φ : ℝ → P → P) (T : ℝ) (U : Set P) : Prop :=
  (∀ z ∈ U, Φ 0 z = z) ∧ (∀ t ∈ Set.Icc 0 T, ∀ z ∈ U, Φ t z ∈ U ∧
    HasDerivWithinAt (fun s ↦ Φ s z) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ t z)
      ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField F (Φ t z))) (Set.Icc 0 T) t)

theorem hasDerivWithinAt_comp_hilbertHamiltonianFlowOn (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {F A : P → ℝ} {Φ : ℝ → P → P} {T : ℝ} {U : Set P}
    (hΦ : IsHilbertHamiltonianFlowOn J hJ F Φ T U) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {z : P} (hz : z ∈ U) (hA : DifferentiableAt ℝ A (Φ t z)) :
    HasDerivWithinAt (fun s ↦ A (Φ s z)) (hilbertLieDeriv J hJ F A (Φ t z)) (Set.Icc 0 T) t := by
  have hc := hA.hasFDerivAt.comp_hasDerivWithinAt t (hΦ.2 t ht z hz).2
  rwa [← hilbertLieDeriv_eq_fderiv_hamiltonianVectorField J hJ hJ_inv F A (Φ t z)] at hc

/-- **Exact energy conservation along a Hilbert Hamiltonian flow** on an open domain `U ⊆ P`. -/
theorem apply_eq_of_isHilbertHamiltonianFlowOn (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {F : P → ℝ} {Φ : ℝ → P → P} {T : ℝ} {U : Set P} (hU : IsOpen U) (hF : DifferentiableOn ℝ F U)
    (hΦ : IsHilbertHamiltonianFlowOn J hJ F Φ T U)
    {z : P} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : F (Φ t z) = F z := by
  by_cases ht0 : t = 0
  · rw [ht0, hΦ.1 z hz]
  · have h0T : 0 < T := lt_of_lt_of_le (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2
    let g : ℝ → ℝ := fun s ↦ F (Φ s z)
    have hg_d : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g 0 (Set.Icc 0 T) s := fun s hs ↦ by
      have hd := hasDerivWithinAt_comp_hilbertHamiltonianFlowOn J hJ hJ_inv hΦ hs hz
        (hF.differentiableAt (hU.mem_nhds (hΦ.2 s hs z hz).1))
      rwa [hilbertLieDeriv_apply, SmoothTwoForm.hamiltonianLieDeriv_self] at hd
    have hg_fd : ∀ s ∈ Set.Icc 0 T, fderivWithin ℝ g (Set.Icc 0 T) s = 0 := fun s hs ↦ by
      rw [(hg_d s hs).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc h0T) s hs)]; ext; simp
    simpa [g, hΦ.1 z hz] using (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_d s hs).differentiableWithinAt) hg_fd ht ⟨le_rfl, h0T.le⟩

/-- **Lie-derivative Fundamental Theorem of Calculus formula** along a Hilbert Hamiltonian
flow. -/
theorem hilbertHamiltonianFlow_sub_eq_integral_lieDeriv (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {F A : P → ℝ} {Φ : ℝ → P → P} {T : ℝ} {U : Set P} (hT : 0 ≤ T) (hU : IsOpen U)
    (hA : DifferentiableOn ℝ A U) (hΦ : IsHilbertHamiltonianFlowOn J hJ F Φ T U)
    {z : P} (hz : z ∈ U)
    (hcont : ContinuousOn (fun s ↦ hilbertLieDeriv J hJ F A (Φ s z)) (Set.Icc 0 T)) :
    A (Φ T z) - A z = ∫ s in (0 : ℝ)..T, hilbertLieDeriv J hJ F A (Φ s z) := by
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun r ↦ A (Φ r z))
      (hilbertLieDeriv J hJ F A (Φ s z)) (Set.Icc 0 T) s :=
    fun s hs ↦ hasDerivWithinAt_comp_hilbertHamiltonianFlowOn J hJ hJ_inv hΦ hs hz
      (hA.differentiableAt (hU.mem_nhds (hΦ.2 s hs z hz).1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hcont.intervalIntegrable_of_Icc hT), hΦ.1 z hz]

/-- Telescoping one-step drift bound along an `N`-step rollout `u_{k+1} = S(u_k)` in `K_reg`. -/
theorem rollout_drift_le_of_step_bound {Q : Type*} {S : Q → Q} {K_reg : Set Q} {G : Q → ℝ}
    {δ : ℝ} (hstep : ∀ z ∈ K_reg, |G (S z) - G z| ≤ δ) {N : ℕ} {u : ℕ → Q}
    (hu_step : ∀ k < N, u (k + 1) = S (u k)) (hu_mem : ∀ k ≤ N, u k ∈ K_reg) :
    ∀ n ≤ N, |G (u n) - G (u 0)| ≤ (n : ℝ) * δ := by
  intro n hn; induction n with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hn
    have htri := abs_add_le (G (u (k + 1)) - G (u k)) (G (u k) - G (u 0))
    rw [sub_add_sub_cancel, hu_step k hkN] at htri; rw [hu_step k hkN]
    exact (htri.trans (add_le_add (hstep _ (hu_mem k hkN.le)) (ih hkN.le))).trans_eq
      (by push_cast; ring)

/-- **Modified-Hamiltonian long-time stability of Symplectic Neural Operators**: constructs the
BCH modified Hamiltonian `H̃_{ε, m} = H + ∑_{j=1}^m ε^j H_j` from `bchTerms`, proves exact
conservation of `H̃_{ε, m}` along its modified Hamiltonian flow, and derives uniform
`O(ε + n ε^{m+1})` Hamiltonian drift and `O(ε)` energy conservation over `0 ≤ n ≤ c ε^{-m}`. -/
theorem sno_modified_hamiltonian_stability {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {U K_reg : Set P} (hU : IsOpen U) (hKU : K_reg ⊆ U) {τ ε₀ : ℝ} (hτ : 0 < τ) (hε₀ : 0 < ε₀)
    (H : P → ℝ) (hH_reg : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) H U)
    (Φ_H : ℝ → P → P) (hΦ_H : IsHilbertHamiltonianFlowOn J hJ H Φ_H τ U) (K_coeff : Fin m → P → ℝ)
    (hK_coeff_reg : ∀ j : Fin m,
      ContDiffOn ℝ ((m + 2 - (j.1 + 1) : ℕ) : WithTop ℕ∞) (K_coeff j) U)
    (K_pert : ℝ → P → ℝ) (Φ_K : ℝ → ℝ → P → P) (S : ℝ → P → P)
    (hK_pert_exp : ∃ C_K ≥ 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (fun z ↦ K_pert ε z - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z) U ∧
      (∀ z ∈ U, |K_pert ε z - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z| ≤ C_K * ε ^ (m + 1)) ∧
      (∀ z ∈ U,
        ‖fderiv ℝ (fun w ↦ K_pert ε w - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j w) z‖ ≤
          C_K * ε ^ (m + 1)))
    (hΦ_K : ∀ ε ∈ Set.Ioc 0 ε₀, IsHilbertHamiltonianFlowOn J hJ (K_pert ε) (Φ_K ε) 1 U)
    (hS_rep : ∀ ε ∈ Set.Ioc 0 ε₀, ∀ z ∈ K_reg, S ε z = Φ_K ε 1 (Φ_H τ z))
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m))))
    (hgen_wt : ∀ r : Fin m, ∀ p ∈ bchTerms r,
      (∀ i ∈ p.2.gens, i = none → p.2.weight + 1 ≤ m + 2) ∧
      (∀ j : Fin m, some j ∈ p.2.gens → p.2.weight + 1 ≤ m + 2 - (j.1 + 1)))
    (hbdd : ∀ (r : Fin m) (p : ℝ × LieCommExpr (Option (Fin m))), p ∈ bchTerms r →
      ∃ M_p ≥ 0, ∀ z ∈ K_reg, |p.2.evalHamiltonian J hJ (bchGenEval τ H K_coeff) z| ≤ M_p)
    (hBCH :
      (∃ C_B ≥ 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ A : P → ℝ, ∀ z ∈ U, DifferentiableAt ℝ A z →
        |hilbertLieDeriv J hJ (K_pert ε) A z -
            ∑ j : Fin m, ε ^ (j.1 + 1) * hilbertLieDeriv J hJ (K_coeff j) A z| ≤
          C_B * ‖fderiv ℝ A z‖ * ε ^ (m + 1)) →
      ∀ G : ℝ → P → ℝ,
        (∀ ε ∈ Set.Ioc 0 ε₀, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (G ε) U) →
        (∀ ε ∈ Set.Ioc 0 ε₀, ∀ A : P → ℝ,
          (∀ r : Fin m, ∀ p ∈ bchTerms r,
            ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A U) →
          ∀ u ∈ U,
            τ * hilbertLieDeriv J hJ (G ε) A u =
              τ * hilbertLieDeriv J hJ H A u +
                ∑ r : Fin m, ε ^ (r.1 + 1) *
                  evalLieLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) A u) →
        ∃ (Φ_mod : ℝ → ℝ → P → P) (C_rem : ℝ), 0 ≤ C_rem ∧
          (∀ ε ∈ Set.Ioc 0 ε₀, IsHilbertHamiltonianFlowOn J hJ (G ε) (Φ_mod ε) τ U) ∧
          (∀ ε ∈ Set.Ioc 0 ε₀, ∀ z ∈ K_reg,
            |G ε (Φ_K ε 1 (Φ_H τ z)) - G ε (Φ_mod ε τ z)| ≤ C_rem * ε ^ (m + 1))) :
    (∀ z ∈ U, H (Φ_H τ z) = H z) ∧ ∃ (H_coeff : Fin m → P → ℝ) (C c : ℝ),
      H_coeff = bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms ∧
      0 ≤ C ∧ 0 < c ∧ 0 < min ε₀ 1 ∧
      (∀ r : Fin m, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (H_coeff r) U) ∧
      ∀ ε ∈ Set.Ioc 0 (min ε₀ 1),
        let H_tilde : P → ℝ := fun z ↦ H z + ∑ r : Fin m, ε ^ (r.1 + 1) * H_coeff r z
        (∀ z ∈ U, K_pert ε (Φ_K ε 1 z) = K_pert ε z) ∧
        (∀ z ∈ U, |(∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j (Φ_K ε 1 z)) -
          ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z| ≤ C * ε ^ (m + 1)) ∧
        (∀ z ∈ K_reg, |H_tilde z - H z| ≤ (C / 4) * ε) ∧
        (∀ z ∈ K_reg, |H_tilde z - H z| ≤ C * ε) ∧
        (∀ (N : ℕ) (u : ℕ → P), (∀ k < N, u (k + 1) = S ε (u k)) → (∀ k ≤ N, u k ∈ K_reg) →
          ∀ n ≤ N,
            |H_tilde (u n) - H_tilde (u 0)| ≤ C * (n : ℝ) * ε ^ (m + 1) ∧
            |H (u n) - H (u 0)| ≤ C * ε + C * (n : ℝ) * ε ^ (m + 1) ∧
            ((n : ℝ) ≤ c * (ε ^ m)⁻¹ → |H (u n) - H (u 0)| ≤ C * ε) ∧
            (∀ c' > 0, (n : ℝ) ≤ c' * (ε ^ m)⁻¹ → |H (u n) - H (u 0)| ≤ (1 + c') * C * ε)) := by
  obtain ⟨C_K, hCK0, hK_pert⟩ := hK_pert_exp
  have hH_c1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) H U :=
    hH_reg.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
  have hKc_c1 : ∀ j : Fin m, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (K_coeff j) U :=
    fun j ↦ (hK_coeff_reg j).of_le (by exact_mod_cast (by omega : 1 ≤ m + 2 - (j.1 + 1)))
  refine ⟨fun z hz ↦ apply_eq_of_isHilbertHamiltonianFlowOn J hJ hJ_inv hU
    (hH_c1.differentiableOn one_ne_zero) hΦ_H hz ⟨hτ.le, le_rfl⟩, ?_⟩
  have hgen_sm : ∀ r : Fin m, ∀ p ∈ bchTerms r, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) (bchGenEval τ H K_coeff i) U := by
    intro r p hp i hi; cases i with
    | none =>
      exact contDiffOn_const.smul (hH_reg.of_le (by exact_mod_cast (hgen_wt r p hp).1 none hi rfl))
    | some j => exact (hK_coeff_reg j).of_le (by exact_mod_cast (hgen_wt r p hp).2 j hi)
  obtain ⟨H_coeff, C₀, hHeq, hC₀0, hHc1, h_op, h_prox⟩ :=
    exists_modifiedHamiltonian_of_bch J hJ hJ_inv hτ hU H K_coeff bchTerms hH_c1 hgen_sm hbdd
  have hB_exp : ∃ C_B ≥ 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ A : P → ℝ, ∀ z ∈ U, DifferentiableAt ℝ A z →
      |hilbertLieDeriv J hJ (K_pert ε) A z -
          ∑ j : Fin m, ε ^ (j.1 + 1) * hilbertLieDeriv J hJ (K_coeff j) A z| ≤
        C_B * ‖fderiv ℝ A z‖ * ε ^ (m + 1) :=
    ⟨C_K * ‖J.inverse‖, mul_nonneg hCK0 (norm_nonneg _), fun ε hε A z hz hA ↦
      (abs_hilbertLieDeriv_pert_sub_sum_le J hJ hJ_inv
        (fun j ↦ ((hKc_c1 j).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
        ((((hK_pert ε hε).1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))).contDiffAt
          (hU.mem_nhds hz)).differentiableAt one_ne_zero)
        ((hK_pert ε hε).2.2 z hz) hA).trans_eq (by ring)⟩
  let G : ℝ → P → ℝ := fun ε y ↦ H y + ∑ r : Fin m, ε ^ (r.1 + 1) * H_coeff r y
  have hG_c1 : ∀ ε ∈ Set.Ioc 0 ε₀, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (G ε) U :=
    fun _ _ ↦ hH_c1.add (ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul (hHc1 r))
  obtain ⟨Φ_mod, C_rem, hBCH_res⟩ := hBCH hB_exp G hG_c1 (fun ε _ ↦ h_op ε)
  let C : ℝ := max (max (4 * C₀) (2 * C_rem)) (2 * C_K)
  have hC0 : 0 ≤ C := le_max_of_le_left (le_max_of_le_left (by linarith [hC₀0, hBCH_res.1]))
  have hC₀_le : 4 * C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCrem_le : 2 * C_rem ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCK_le : 2 * C_K ≤ C := le_max_right _ _
  refine ⟨H_coeff, C, 1 / 2, hHeq, hC0, by norm_num, lt_min hε₀ zero_lt_one, hHc1, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε_Ioc : ε ∈ Set.Ioc 0 ε₀ := ⟨hε0, hε.2.trans (min_le_left _ _)⟩
  have hε_Icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε.2.trans (min_le_right _ _)⟩
  have hK_diff : DifferentiableOn ℝ (K_pert ε) U := by
    have hr : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) _ U :=
      (hK_pert ε hε_Ioc).1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))
    have hs : DifferentiableOn ℝ (fun z ↦ ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z) U :=
      DifferentiableOn.fun_sum fun j _ ↦ ((hKc_c1 j).differentiableOn one_ne_zero).const_mul _
    exact ((hr.differentiableOn one_ne_zero).add hs).congr fun z _ ↦ by simp
  have hK_cons : ∀ z ∈ U, K_pert ε (Φ_K ε 1 z) = K_pert ε z := fun z hz ↦
    apply_eq_of_isHilbertHamiltonianFlowOn J hJ hJ_inv hU hK_diff
      (hΦ_K ε hε_Ioc) hz ⟨zero_le_one, le_rfl⟩
  have hK_poly_cons : ∀ z ∈ U, |(∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j (Φ_K ε 1 z)) -
      ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z| ≤ C * ε ^ (m + 1) := fun z hz ↦ by
    have hyU : Φ_K ε 1 z ∈ U := ((hΦ_K ε hε_Ioc).2 1 ⟨zero_le_one, le_rfl⟩ z hz).1
    have hsub : (∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j (Φ_K ε 1 z)) -
        ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z =
        (K_pert ε z - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j z) -
          (K_pert ε (Φ_K ε 1 z) - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j (Φ_K ε 1 z)) := by
      linarith [hK_cons z hz]
    rw [hsub]; refine (abs_sub _ _).trans ?_
    nlinarith [(hK_pert ε hε_Ioc).2.1 z hz, (hK_pert ε hε_Ioc).2.1 (Φ_K ε 1 z) hyU,
      pow_nonneg hε0.le (m + 1), hCK_le]
  let H_tilde : P → ℝ := G ε
  have hHt_diff : DifferentiableOn ℝ H_tilde U := (hG_c1 ε hε_Ioc).differentiableOn one_ne_zero
  have h_q : ∀ z ∈ K_reg, |H_tilde z - H z| ≤ (C / 4) * ε := fun z hz ↦ by
    have hp := h_prox ε hε_Icc z hz; rw [abs_of_pos hε0] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hε0.le)
  have h_step : ∀ z ∈ K_reg, |H_tilde (S ε z) - H_tilde z| ≤ (C / 2) * ε ^ (m + 1) :=
    fun z hz ↦ by
      rw [hS_rep ε hε_Ioc z hz, ← apply_eq_of_isHilbertHamiltonianFlowOn J hJ hJ_inv hU hHt_diff
        (hBCH_res.2.1 ε hε_Ioc) (hKU hz) ⟨hτ.le, le_rfl⟩]
      exact (hBCH_res.2.2 ε hε_Ioc z hz).trans
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε0.le _))
  refine ⟨hK_cons, hK_poly_cons, h_q,
    fun z hz ↦ (h_q z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hε0.le), ?_⟩
  intro N u hu_step hu_mem n hn
  have h_dh := rollout_drift_le_of_step_bound h_step hu_step hu_mem n hn
  have hpos_ne : 0 ≤ (n : ℝ) * ε ^ (m + 1) := by positivity
  have h_un : |H (u n) - H_tilde (u n)| ≤ (C / 4) * ε := by
    rw [abs_sub_comm]; exact h_q _ (hu_mem n hn)
  have h_u0 := h_q _ (hu_mem 0 (Nat.zero_le N))
  have htri : |H (u n) - H (u 0)| ≤ |H (u n) - H_tilde (u n)| +
      |H_tilde (u n) - H_tilde (u 0)| + |H_tilde (u 0) - H (u 0)| := by
    have hsub : H (u n) - H (u 0) = (H (u n) - H_tilde (u n) + (H_tilde (u n) - H_tilde (u 0))) +
        (H_tilde (u 0) - H (u 0)) := by ring
    exact hsub ▸ (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hpow_ne : ε ^ m ≠ 0 := pow_ne_zero m hε0.ne'
  have hhor_aux : ∀ d : ℝ, (n : ℝ) ≤ d * (ε ^ m)⁻¹ → (n : ℝ) * ε ^ (m + 1) ≤ d * ε := fun d hd ↦
    calc (n : ℝ) * ε ^ (m + 1) = ((n : ℝ) * ε ^ m) * ε := by rw [pow_succ]; ring
      _ ≤ (d * (ε ^ m)⁻¹ * ε ^ m) * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (pow_nonneg hε0.le m)) hε0.le
      _ = d * ε := by field_simp [hpow_ne]
  exact ⟨by nlinarith, by nlinarith, fun hh ↦ by have := hhor_aux (1 / 2) hh; nlinarith,
    fun c' _ hh ↦ by have := hhor_aux c' hh; nlinarith⟩

end HamiltonianFlowAndStability

/-! ### 2. Infinite-Dimensional Non-Commuting Torus Phase-Space Witness -/

section TorusModifiedHamiltonianWitness

/-- Canonical infinite-dimensional torus phase space `P₀ = L²(𝕋¹; ℝ¹) ⊕₂ L²(𝕋¹; ℝ¹)`. -/
abbrev TorusPhaseSpace1D := CanonicalPhaseSpace (TorusL2Real 1 1)

/-- Canonical bounded skew-adjoint complex structure `J(q, p) = (-p, q)` on
`TorusPhaseSpace1D`. -/
def torusPhaseJ : TorusPhaseSpace1D →L[ℝ] TorusPhaseSpace1D :=
  (canonicalPhaseJ (TorusL2Real 1 1)).toContinuousLinearEquiv.toContinuousLinearMap

theorem adjoint_torusPhaseJ : ContinuousLinearMap.adjoint torusPhaseJ = -torusPhaseJ :=
  adjoint_canonicalPhaseJ (TorusL2Real 1 1)

theorem isInvertible_torusPhaseJ : torusPhaseJ.IsInvertible :=
  ContinuousLinearMap.isInvertible_equiv

/-- Constant unit-norm spatial mode `b = 1` in `TorusL2Real 1 1`. -/
def torusUnitMode : TorusL2Real 1 1 :=
  Lp.const 2 (volume : Measure (UnitAddTorus (Fin 1))) (EuclideanSpace.single 0 1)

theorem norm_torusUnitMode : ‖torusUnitMode‖ = 1 :=
  (Lp.norm_const' (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin 1))))
    (c := (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
    (by norm_num) (by simp)).trans (by simp)

/-- Infinite-dimensional harmonic-oscillator Hamiltonian `H(z) = (1 / 2) * ‖z‖²`. -/
def torusOscHamiltonian (z : TorusPhaseSpace1D) : ℝ := (1 / 2) * ‖z‖ ^ 2

/-- Exact phase-space rotation flow `Φ_H^t(z) = cos t • z - sin t • J(z)`. -/
def torusOscFlow (t : ℝ) (z : TorusPhaseSpace1D) : TorusPhaseSpace1D :=
  Real.cos t • z - Real.sin t • canonicalPhaseJ (TorusL2Real 1 1) z

/-- Linear position-mode generator `K₁(q, p) = ⟪(b, 0), (q, p)⟫_ℝ = ⟪b, q⟫_ℝ`. -/
def torusShearCoeff (z : TorusPhaseSpace1D) : ℝ :=
  ⟪WithLp.toLp 2 (torusUnitMode, (0 : TorusL2Real 1 1)), z⟫_ℝ

/-- Nonlinearly perturbed symplectic-shear Hamiltonian `K_ε(q, p) = ε ⟪b, q⟫ + ε² sin ⟪b, q⟫`. -/
def torusShearPert (ε : ℝ) (z : TorusPhaseSpace1D) : ℝ :=
  ε * torusShearCoeff z + ε ^ 2 * Real.sin (torusShearCoeff z)

/-- Exact lower-shear Hamiltonian flow `Φ_{K_ε}^t` of `torusShearPert ε`. -/
def torusShearFlow (ε t : ℝ) (z : TorusPhaseSpace1D) : TorusPhaseSpace1D :=
  z - (t * (ε + ε ^ 2 * Real.cos (torusShearCoeff z))) •
    WithLp.toLp 2 ((0 : TorusL2Real 1 1), torusUnitMode)

/-- Learned quarter-period perturbed symplectic map `S_ε = Φ_{K_ε}^1 ∘ Φ_H^{π/2}`. -/
def torusLearnedMap (ε : ℝ) (z : TorusPhaseSpace1D) : TorusPhaseSpace1D :=
  torusShearFlow ε 1 (torusOscFlow (Real.pi / 2) z)

/-- Explicit formal BCH commutator expansion at order `m = 1` for time step `τ = π / 2`. -/
def torusBCHTerms : Fin 1 → List (ℝ × LieCommExpr (Option (Fin 1))) :=
  fun _ ↦ [(Real.pi / 4, .gen (some 0)), (-1 / 2, .comm (.gen (some 0)) (.gen none))]

/-- Equilibrium shift `c_ε = (-ε / 2) • (b, b)` of the modified harmonic oscillator. -/
def torusModCenter (ε : ℝ) : TorusPhaseSpace1D :=
  (-ε / 2) • WithLp.toLp 2 (torusUnitMode, torusUnitMode)

/-- Exact shifted-rotation Hamiltonian flow `Φ_{H̃_ε}^t` of the BCH modified Hamiltonian. -/
def torusModFlow (ε t : ℝ) (z : TorusPhaseSpace1D) : TorusPhaseSpace1D :=
  torusModCenter ε + torusOscFlow t (z - torusModCenter ε)

private lemma torusPhaseJ_inverse_apply (v : TorusPhaseSpace1D) :
    torusPhaseJ.inverse v = -canonicalPhaseJ (TorusL2Real 1 1) v := by
  have heq : torusPhaseJ.inverse =
      (canonicalPhaseJ (TorusL2Real 1 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv _
  rw [heq]; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

private lemma hasGradientAt_torusOscHamiltonian (z : TorusPhaseSpace1D) :
    HasGradientAt torusOscHamiltonian z z := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 z
  have heq : (fun y : TorusPhaseSpace1D ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = torusOscHamiltonian := by
    ext y; simp [torusOscHamiltonian]
  rwa [heq, one_smul] at h

private lemma hasGradientAt_inner_const_left (w z : TorusPhaseSpace1D) :
    HasGradientAt (fun x : TorusPhaseSpace1D ↦ ⟪w, x⟫_ℝ) w z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ TorusPhaseSpace1D w).hasFDerivAt

private lemma contDiff_torusOscHamiltonian {n : WithTop ℕ∞} : ContDiff ℝ n torusOscHamiltonian :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private abbrev torusShearVec : TorusPhaseSpace1D :=
  WithLp.toLp 2 (torusUnitMode, (0 : TorusL2Real 1 1))

private abbrev torusModH (ε : ℝ) : TorusPhaseSpace1D → ℝ :=
  bchModifiedHamiltonian torusPhaseJ adjoint_torusPhaseJ (Real.pi / 2)
    torusOscHamiltonian (fun _ ↦ torusShearCoeff) torusBCHTerms ε

private lemma contDiff_torusShearCoeff {n : WithTop ℕ∞} : ContDiff ℝ n torusShearCoeff :=
  (InnerProductSpace.toDual ℝ TorusPhaseSpace1D torusShearVec).contDiff

/-- Poisson bracket `{H, K₁}(q, p) = -⟪b, p⟫_ℝ` on `TorusPhaseSpace1D`. -/
theorem poissonBracket_torusOsc_torusShear (z : TorusPhaseSpace1D) :
    (canonicalPhaseSmoothTwoForm (TorusL2Real 1 1)).poissonBracket
        torusOscHamiltonian torusShearCoeff z = -⟪torusUnitMode, z.ofLp.2⟫_ℝ := by
  have hgH := hasGradientAt_torusOscHamiltonian z
  have hgK : HasGradientAt torusShearCoeff torusShearVec z :=
    hasGradientAt_inner_const_left torusShearVec z
  rw [canonicalPhaseSmoothTwoForm_def]
  change (hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ).poissonBracket
    torusOscHamiltonian torusShearCoeff z = _
  rw [poissonBracket_hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ isInvertible_torusPhaseJ
    hgH.differentiableAt hgK.differentiableAt, hgH.gradient, hgK.gradient,
    torusPhaseJ_inverse_apply, canonicalPhaseJ_apply, WithLp.prod_inner_apply]
  change ⟪z.ofLp.1, -(-(0 : TorusL2Real 1 1))⟫_ℝ + ⟪z.ofLp.2, -torusUnitMode⟫_ℝ = _
  rw [neg_neg, inner_zero_right, zero_add, inner_neg_right, real_inner_comm]

/-- Non-commutativity `{H, K₁} ≠ 0` on `TorusPhaseSpace1D`. -/
theorem poissonBracket_torusOsc_torusShear_ne_zero :
    (canonicalPhaseSmoothTwoForm (TorusL2Real 1 1)).poissonBracket
      torusOscHamiltonian torusShearCoeff ≠ 0 := by
  intro hzero; have hz := congr_fun hzero (WithLp.toLp 2 (0, torusUnitMode))
  rw [poissonBracket_torusOsc_torusShear, Pi.zero_apply] at hz
  change -⟪torusUnitMode, torusUnitMode⟫_ℝ = 0 at hz
  rw [real_inner_self_eq_norm_sq, norm_torusUnitMode] at hz; norm_num at hz

/-- Explicit evaluation `H₁(z) = (1 / 2) ⟪(b, b), z⟫_ℝ` of the BCH coefficient. -/
theorem bchModifiedHamiltonianCoeff_torus (z : TorusPhaseSpace1D) :
    bchModifiedHamiltonianCoeff torusPhaseJ adjoint_torusPhaseJ (Real.pi / 2)
        torusOscHamiltonian (fun _ ↦ torusShearCoeff) torusBCHTerms 0 z =
      (1 / 2) * ⟪WithLp.toLp 2 (torusUnitMode, torusUnitMode), z⟫_ℝ := by
  have hform : hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ =
      canonicalPhaseSmoothTwoForm (TorusL2Real 1 1) := rfl
  have hpb : (hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ).poissonBracket
      ((Real.pi / 2) • torusOscHamiltonian) torusShearCoeff z =
      -(Real.pi / 2) * ⟪torusUnitMode, z.ofLp.2⟫_ℝ := by
    rw [SmoothTwoForm.poissonBracket_const_smul_left, smul_eq_mul, hform,
      poissonBracket_torusOsc_torusShear]; ring
  rw [bchModifiedHamiltonianCoeff_apply, torusBCHTerms, evalHamiltonianLinearComb_cons,
    evalHamiltonianLinearComb_cons, evalHamiltonianLinearComb_nil]
  simp only [LieCommExpr.evalHamiltonian_gen, LieCommExpr.evalHamiltonian_comm,
    bchGenEval_some, bchGenEval_none]; rw [hpb, torusShearCoeff, WithLp.prod_inner_apply]
  change (Real.pi / 2)⁻¹ * ((Real.pi / 4) * (⟪torusUnitMode, z.ofLp.1⟫_ℝ +
      ⟪(0 : TorusL2Real 1 1), z.ofLp.2⟫_ℝ) +
      ((-1 / 2) * (-(Real.pi / 2) * ⟪torusUnitMode, z.ofLp.2⟫_ℝ) + 0)) =
    (1 / 2) * (⟪torusUnitMode, z.ofLp.1⟫_ℝ + ⟪torusUnitMode, z.ofLp.2⟫_ℝ)
  rw [inner_zero_left]; field_simp [Real.pi_ne_zero]; ring

/-- Explicit formula for the BCH modified Hamiltonian `H̃_ε` on `TorusPhaseSpace1D`. -/
theorem bchModifiedHamiltonian_torus (ε : ℝ) (z : TorusPhaseSpace1D) :
    bchModifiedHamiltonian torusPhaseJ adjoint_torusPhaseJ (Real.pi / 2)
        torusOscHamiltonian (fun _ ↦ torusShearCoeff) torusBCHTerms ε z =
      torusOscHamiltonian z + (ε / 2) * ⟪WithLp.toLp 2 (torusUnitMode, torusUnitMode), z⟫_ℝ := by
  rw [bchModifiedHamiltonian_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one]; rw [bchModifiedHamiltonianCoeff_torus]; ring

private lemma norm_ofLp_le (z : TorusPhaseSpace1D) : ‖z.ofLp.1‖ ≤ ‖z‖ ∧ ‖z.ofLp.2‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
  exact ⟨by nlinarith [sq_nonneg ‖z.ofLp.2‖, norm_nonneg z, norm_nonneg z.ofLp.1],
    by nlinarith [sq_nonneg ‖z.ofLp.1‖, norm_nonneg z, norm_nonneg z.ofLp.2]⟩
private lemma norm_torusShearVec_le : ‖torusShearVec‖ ≤ 1 := by
  have hsq : ‖torusShearVec‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖torusUnitMode‖ ^ 2 + ‖(0 : TorusL2Real 1 1)‖ ^ 2 = 1
    rw [norm_torusUnitMode, norm_zero]; norm_num
  nlinarith [norm_nonneg torusShearVec]
private lemma hasFDerivAt_sin_torusShearCoeff (z : TorusPhaseSpace1D) :
    HasFDerivAt (fun x ↦ Real.sin (torusShearCoeff x))
      (Real.cos (torusShearCoeff z) • InnerProductSpace.toDual ℝ TorusPhaseSpace1D torusShearVec)
      z := ((Real.hasDerivAt_sin (torusShearCoeff z)).comp_hasFDerivAt z
    (InnerProductSpace.toDual ℝ TorusPhaseSpace1D torusShearVec).hasFDerivAt).congr_fderiv
    (by ext v; simp)
private lemma hasDerivAt_torusOscFlow (t : ℝ) (w : TorusPhaseSpace1D) :
    HasDerivAt (fun s ↦ torusOscFlow s w)
      (-canonicalPhaseJ (TorusL2Real 1 1) (torusOscFlow t w)) t := by
  have hd : HasDerivAt (fun s ↦ torusOscFlow s w)
      ((-Real.sin t) • w - Real.cos t • canonicalPhaseJ (TorusL2Real 1 1) w) t :=
    ((Real.hasDerivAt_cos t).smul_const w).sub
      ((Real.hasDerivAt_sin t).smul_const (canonicalPhaseJ (TorusL2Real 1 1) w))
  have hJ2 : canonicalPhaseJ (TorusL2Real 1 1) (canonicalPhaseJ (TorusL2Real 1 1) w) = -w :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  exact hd.congr_deriv (by simp only [torusOscFlow, map_sub, map_smul, hJ2, smul_neg]; module)
private lemma isHilbertHamiltonianFlowOn_torusOscFlow (T : ℝ) :
    IsHilbertHamiltonianFlowOn torusPhaseJ adjoint_torusPhaseJ
      torusOscHamiltonian torusOscFlow T Set.univ := by
  refine ⟨fun z _ ↦ by simp [torusOscFlow], fun t _ z _ ↦ ⟨trivial, ?_⟩⟩
  rw [hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt adjoint_torusPhaseJ
    isInvertible_torusPhaseJ (hasGradientAt_torusOscHamiltonian (torusOscFlow t z)),
    torusPhaseJ_inverse_apply]; exact (hasDerivAt_torusOscFlow t z).hasDerivWithinAt

private lemma isHilbertHamiltonianFlowOn_torusShearFlow (ε T : ℝ) :
    IsHilbertHamiltonianFlowOn torusPhaseJ adjoint_torusPhaseJ
      (torusShearPert ε) (torusShearFlow ε) T Set.univ := by
  refine ⟨fun z _ ↦ by simp [torusShearFlow], fun t _ z _ ↦ ⟨trivial, ?_⟩⟩
  let y : TorusPhaseSpace1D := torusShearFlow ε t z
  let α : ℝ := ε + ε ^ 2 * Real.cos (torusShearCoeff z)
  have hy_c : torusShearCoeff y = torusShearCoeff z := by
    simp [y, torusShearCoeff, torusShearFlow, WithLp.prod_inner_apply]
  have hgrad : HasGradientAt (torusShearPert ε) (α • torusShearVec) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((InnerProductSpace.toDual ℝ TorusPhaseSpace1D torusShearVec).hasFDerivAt.const_mul
      ε).add ((hasFDerivAt_sin_torusShearCoeff y).const_mul (ε ^ 2))).congr_fderiv
      (by ext v; simp [α, hy_c, add_mul, mul_assoc])
  rw [hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt adjoint_torusPhaseJ
      isInvertible_torusPhaseJ hgrad, torusPhaseJ_inverse_apply,
    show -canonicalPhaseJ (TorusL2Real 1 1) (α • torusShearVec) =
      -α • WithLp.toLp 2 ((0 : TorusL2Real 1 1), torusUnitMode) from
      WithLp.ofLp_injective 2 (Prod.ext (by simp [torusShearVec]) (by simp [torusShearVec]))]
  have hd := (hasDerivAt_const t z).sub (((hasDerivAt_id t).mul_const α).smul_const
    (WithLp.toLp 2 ((0 : TorusL2Real 1 1), torusUnitMode)))
  rw [one_mul, zero_sub, ← neg_smul] at hd; exact hd.hasDerivWithinAt

private lemma isHilbertHamiltonianFlowOn_torusModFlow (ε T : ℝ) :
    IsHilbertHamiltonianFlowOn torusPhaseJ adjoint_torusPhaseJ
      (torusModH ε) (torusModFlow ε) T Set.univ := by
  refine ⟨fun z _ ↦ by simp [torusModFlow, torusOscFlow], fun t _ z _ ↦ ⟨trivial, ?_⟩⟩
  let u11 : TorusPhaseSpace1D := WithLp.toLp 2 (torusUnitMode, torusUnitMode)
  let y : TorusPhaseSpace1D := torusModFlow ε t z
  have hgrad : HasGradientAt (torusModH ε) (y - torusModCenter ε) y := by
    rw [show torusModH ε = fun x ↦ torusOscHamiltonian x + ⟪(ε / 2) • u11, x⟫_ℝ by
      ext x; rw [torusModH, bchModifiedHamiltonian_torus, real_inner_smul_left],
      hasGradientAt_iff_hasFDerivAt]
    exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_torusOscHamiltonian y)).add
      ((InnerProductSpace.toDual ℝ TorusPhaseSpace1D ((ε / 2) • u11)).hasFDerivAt)).congr_fderiv
      (by ext v; simp [torusModCenter, u11, neg_div, sub_eq_add_neg])
  rw [hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt adjoint_torusPhaseJ
    isInvertible_torusPhaseJ hgrad, torusPhaseJ_inverse_apply,
    show y - torusModCenter ε = torusOscFlow t (z - torusModCenter ε) by simp [y, torusModFlow]]
  have hd := (hasDerivAt_const t (torusModCenter ε)).add
    (hasDerivAt_torusOscFlow t (z - torusModCenter ε))
  rw [zero_add] at hd; exact hd.hasDerivWithinAt

private lemma torusOscFlow_pi_div_two (w : TorusPhaseSpace1D) :
    torusOscFlow (Real.pi / 2) w = WithLp.toLp 2 (w.ofLp.2, -w.ofLp.1) :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [torusOscFlow, Real.cos_pi_div_two, Real.sin_pi_div_two])
    (by simp [torusOscFlow, Real.cos_pi_div_two, Real.sin_pi_div_two])

/-- Formula `S_ε(q, p) = (p, -q - (ε + ε² cos ⟪b, p⟫_ℝ) b)` for `torusLearnedMap`. -/
theorem torusLearnedMap_apply (ε : ℝ) (z : TorusPhaseSpace1D) :
    torusLearnedMap ε z = WithLp.toLp 2 (z.ofLp.2,
      -z.ofLp.1 - (ε + ε ^ 2 * Real.cos ⟪torusUnitMode, z.ofLp.2⟫_ℝ) • torusUnitMode) := by
  have hc : torusShearCoeff (torusOscFlow (Real.pi / 2) z) = ⟪torusUnitMode, z.ofLp.2⟫_ℝ := by
    rw [torusOscFlow_pi_div_two]; simp [torusShearCoeff, WithLp.prod_inner_apply]
  rw [torusLearnedMap, torusShearFlow, hc, torusOscFlow_pi_div_two, one_mul]
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- Quarter-period formula `Φ_{H̃_ε}^{π/2}(q, p) = (p, -q - ε b)` for `torusModFlow`. -/
theorem torusModFlow_pi_div_two_apply (ε : ℝ) (z : TorusPhaseSpace1D) :
    torusModFlow ε (Real.pi / 2) z =
      WithLp.toLp 2 (z.ofLp.2, -z.ofLp.1 - ε • torusUnitMode) := by
  rw [torusModFlow, torusOscFlow_pi_div_two]; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · change ((-ε / 2) • torusUnitMode) + (z.ofLp.2 - (-ε / 2) • torusUnitMode) = z.ofLp.2; module
  · change ((-ε / 2) • torusUnitMode) + -(z.ofLp.1 - (-ε / 2) • torusUnitMode) =
      -z.ofLp.1 - ε • torusUnitMode; module

/-- `torusLearnedMap ε` does not conserve `torusOscHamiltonian` for any `ε > 0`. -/
theorem torusOscHamiltonian_torusLearnedMap_zero_ne (ε : ℝ) (hε : 0 < ε) :
    torusOscHamiltonian (torusLearnedMap ε 0) ≠ torusOscHamiltonian 0 := by
  have hS0 : torusLearnedMap ε 0 = WithLp.toLp 2 (0, -((ε + ε ^ 2) • torusUnitMode)) := by
    rw [torusLearnedMap_apply]; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  have hnorm : ‖torusLearnedMap ε 0‖ ^ 2 = (ε + ε ^ 2) ^ 2 := by
    rw [hS0, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : TorusL2Real 1 1)‖ ^ 2 + ‖-((ε + ε ^ 2) • torusUnitMode)‖ ^ 2 = _
    rw [norm_zero, norm_neg, norm_smul, Real.norm_eq_abs, norm_torusUnitMode, mul_one,
      abs_of_pos (by positivity : 0 < ε + ε ^ 2)]; ring
  rw [torusOscHamiltonian, torusOscHamiltonian, hnorm, norm_zero]
  have : 0 < ε + ε ^ 2 := by positivity
  have : 0 < (1 / 2) * (ε + ε ^ 2) ^ 2 := by positivity
  linarith

/-- Spatially non-constant cosine mode `z_⊥(x) = cos(2π x)` in `TorusPhaseSpace1D`. -/
def torusNonzeroCosState : TorusPhaseSpace1D :=
  WithLp.toLp 2 (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ
    (realCosModeSynthCLM (fun _ : Fin 1 ↦ (1 : ℤ)) (EuclideanSpace.single 0 1)), 0)

theorem inner_torusUnitMode_cosMode : ⟪torusUnitMode, torusNonzeroCosState.ofLp.1⟫_ℝ = 0 := by
  rw [real_inner_comm]; change ⟪ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ
      (realCosModeSynthCLM (fun _ : Fin 1 ↦ (1 : ℤ)) (EuclideanSpace.single 0 1)),
    torusUnitMode⟫_ℝ = 0
  rw [inner_toLp_realCosModeSynthCLM_left, torusUnitMode, realCosModeCoeffCLM_const]
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by simpa using congr_fun h 0
  simp [hne]

theorem norm_torusNonzeroCosState_le : ‖torusNonzeroCosState‖ ≤ 1 := by
  let f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 1)) :=
    realCosModeSynthCLM (fun _ : Fin 1 ↦ (1 : ℤ)) (EuclideanSpace.single 0 1)
  let fLp : TorusL2Real 1 1 := ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ f
  have hf_pt : ∀ x : UnitAddTorus (Fin 1), ‖f x‖ ≤ 1 := fun x ↦ by
    rw [realCosModeSynthCLM_apply, norm_smul, Real.norm_eq_abs,
      show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp, mul_one]
    exact (Complex.abs_re_le_norm _).trans
      (by simp [UnitAddTorus.mFourier] : ‖UnitAddTorus.mFourier _ x‖ = 1).le
  have hfLp_sq : ‖fLp‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
        (volume : Measure (UnitAddTorus (Fin 1))) f).mono fun x hx ↦ by
        change ⟪fLp x, fLp x⟫_ℝ = ‖f x‖ ^ 2; rw [hx, real_inner_self_eq_norm_sq])]
    have hle : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 1))), ‖(‖f x‖ ^ 2 : ℝ)‖ ≤ 1 :=
      Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hf_pt x, norm_nonneg (f x)]
    have hint := MeasureTheory.norm_integral_le_of_norm_le_const hle
    rw [Real.norm_eq_abs, show (volume : Measure (UnitAddTorus (Fin 1))).real Set.univ = 1 by simp,
      mul_one] at hint; exact (le_abs_self _).trans hint
  have hsq : ‖torusNonzeroCosState‖ ^ 2 ≤ 1 ^ 2 := by
    rw [torusNonzeroCosState, WithLp.prod_norm_sq_eq_of_L2]
    change ‖fLp‖ ^ 2 + ‖(0 : TorusL2Real 1 1)‖ ^ 2 ≤ 1 ^ 2; rw [norm_zero]; linarith
  nlinarith [norm_nonneg torusNonzeroCosState]

private lemma norm_torusOscFlow (t : ℝ) (z : TorusPhaseSpace1D) : ‖torusOscFlow t z‖ = ‖z‖ := by
  have horth : ⟪z, canonicalPhaseJ (TorusL2Real 1 1) z⟫_ℝ = 0 := by
    rw [canonicalPhaseJ_apply, WithLp.prod_inner_apply]
    change ⟪z.ofLp.1, -z.ofLp.2⟫_ℝ + ⟪z.ofLp.2, z.ofLp.1⟫_ℝ = 0
    rw [inner_neg_right, real_inner_comm z.ofLp.2 z.ofLp.1]; ring
  have horth' : ⟪canonicalPhaseJ (TorusL2Real 1 1) z, z⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [torusOscFlow, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth', mul_zero, sub_zero, zero_sub]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  exact (by ring : _ = (Real.cos t ^ 2 + Real.sin t ^ 2) * ‖z‖ ^ 2).trans
    (by rw [Real.cos_sq_add_sin_sq, one_mul])

/-- One-step shifted-radius estimate `‖S_ε(z) - c_ε‖ ≤ ‖z - c_ε‖ + ε²` around
`torusModCenter ε`. -/
theorem norm_torusLearnedMap_sub_modCenter_le (ε : ℝ) (z : TorusPhaseSpace1D) :
    ‖torusLearnedMap ε z - torusModCenter ε‖ ≤ ‖z - torusModCenter ε‖ + ε ^ 2 := by
  let α : ℝ := Real.cos ⟪torusUnitMode, z.ofLp.2⟫_ℝ
  have hdiff : torusLearnedMap ε z - torusModFlow ε (Real.pi / 2) z =
      WithLp.toLp 2 (0, -((ε ^ 2 * α) • torusUnitMode)) := by
    rw [torusLearnedMap_apply, torusModFlow_pi_div_two_apply]
    refine WithLp.ofLp_injective 2 <| Prod.ext (by simp) ?_
    change (-z.ofLp.1 - (ε + ε ^ 2 * α) • torusUnitMode) - (-z.ofLp.1 - ε • torusUnitMode) =
      -((ε ^ 2 * α) • torusUnitMode); module
  have hnd : ‖torusLearnedMap ε z - torusModFlow ε (Real.pi / 2) z‖ ≤ ε ^ 2 := by
    have hsq : ‖torusLearnedMap ε z - torusModFlow ε (Real.pi / 2) z‖ ^ 2 ≤ (ε ^ 2) ^ 2 := by
      rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : TorusL2Real 1 1)‖ ^ 2 + ‖-((ε ^ 2 * α) • torusUnitMode)‖ ^ 2 ≤ (ε ^ 2) ^ 2
      rw [norm_zero, norm_neg, norm_smul, Real.norm_eq_abs, norm_torusUnitMode, mul_one]
      have habs : |ε ^ 2 * α| ≤ ε ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_of_le_one_right (sq_nonneg ε) (Real.abs_cos_le_one _)
      nlinarith [abs_nonneg (ε ^ 2 * α), sq_nonneg ε]
    nlinarith [norm_nonneg (torusLearnedMap ε z - torusModFlow ε (Real.pi / 2) z), sq_nonneg ε]
  have hrot : ‖torusModFlow ε (Real.pi / 2) z - torusModCenter ε‖ = ‖z - torusModCenter ε‖ := by
    simp [torusModFlow, norm_torusOscFlow]
  have htri := norm_add_le (torusLearnedMap ε z - torusModFlow ε (Real.pi / 2) z)
    (torusModFlow ε (Real.pi / 2) z - torusModCenter ε)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma norm_torusUnitPair_le :
    ‖(WithLp.toLp 2 (torusUnitMode, torusUnitMode) : TorusPhaseSpace1D)‖ ≤ 2 := by
  let u11 : TorusPhaseSpace1D := WithLp.toLp 2 (torusUnitMode, torusUnitMode)
  have hsq : ‖u11‖ ^ 2 ≤ 2 ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖torusUnitMode‖ ^ 2 + ‖torusUnitMode‖ ^ 2 ≤ 2 ^ 2; rw [norm_torusUnitMode]; norm_num
  nlinarith [norm_nonneg u11]

/-- Long-time rollout confinement over the full stability horizon `n ≤ (1 / 2) * ε⁻¹`. -/
theorem torusLearnedMap_iterate_mem_closedBall_of_horizon {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2))
    {u₀ : TorusPhaseSpace1D} (hu₀ : u₀ ∈ Metric.closedBall (0 : TorusPhaseSpace1D) (1 / 2))
    {n : ℕ} (hn : (n : ℝ) ≤ (1 / 2) * ε⁻¹) :
    (torusLearnedMap ε)^[n] u₀ ∈ Metric.closedBall (0 : TorusPhaseSpace1D) 2 := by
  have hc_norm : ‖torusModCenter ε‖ ≤ 1 / 2 := by
    rw [torusModCenter, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos hε.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hε.2, norm_torusUnitPair_le,
      norm_nonneg (WithLp.toLp 2 (torusUnitMode, torusUnitMode) : TorusPhaseSpace1D)]
  have hiter : ∀ k : ℕ, ‖(torusLearnedMap ε)^[k] u₀ - torusModCenter ε‖ ≤
      ‖u₀ - torusModCenter ε‖ + (k : ℝ) * ε ^ 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply']
                   exact (norm_torusLearnedMap_sub_modCenter_le ε _).trans (by push_cast; linarith)
  have hne : (n : ℝ) * ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hn hε.1.le).trans_eq (by field_simp [hε.1.ne'])
  have hne2 : (n : ℝ) * ε ^ 2 ≤ 1 / 4 := by nlinarith [hε.1, hε.2]
  rw [Metric.mem_closedBall, dist_zero_right] at hu₀ ⊢
  have h1 := norm_add_le ((torusLearnedMap ε)^[n] u₀ - torusModCenter ε) (torusModCenter ε)
  rw [sub_add_cancel] at h1; linarith [hiter n, norm_sub_le u₀ (torusModCenter ε)]

private lemma torusBCH_pullback_bound : ∃ C_rem ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
    ∀ z ∈ Metric.closedBall (0 : TorusPhaseSpace1D) 2,
      |torusModH ε (torusShearFlow ε 1 (torusOscFlow (Real.pi / 2) z)) -
        torusModH ε (torusModFlow ε (Real.pi / 2) z)| ≤ C_rem * ε ^ 2 := by
  refine ⟨4, by norm_num, fun ε hε z hz ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hzp : ‖z.ofLp.1‖ ≤ 2 := (norm_ofLp_le z).1.trans hz
  let α : ℝ := Real.cos ⟪torusUnitMode, z.ofLp.2⟫_ℝ; have hα : |α| ≤ 1 := Real.abs_cos_le_one _
  change |torusModH ε (torusLearnedMap ε z) - torusModH ε (torusModFlow ε (Real.pi / 2) z)| ≤ _
  rw [torusModH, bchModifiedHamiltonian_torus, bchModifiedHamiltonian_torus,
    torusLearnedMap_apply, torusModFlow_pi_div_two_apply]
  simp only [torusOscHamiltonian, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  let q := z.ofLp.1; let p := z.ofLp.2; let b := torusUnitMode
  change |((1 / 2) * (‖p‖ ^ 2 + ‖-q - (ε + ε ^ 2 * α) • b‖ ^ 2) +
      (ε / 2) * (⟪b, p⟫_ℝ + ⟪b, -q - (ε + ε ^ 2 * α) • b⟫_ℝ)) -
    ((1 / 2) * (‖p‖ ^ 2 + ‖-q - ε • b‖ ^ 2) + (ε / 2) * (⟪b, p⟫_ℝ + ⟪b, -q - ε • b⟫_ℝ))| ≤ _
  have hnd : ‖-q - (ε + ε ^ 2 * α) • b‖ ^ 2 - ‖-q - ε • b‖ ^ 2 =
      2 * (ε ^ 2 * α) * ⟪q, b⟫_ℝ + (2 * ε ^ 3 * α + ε ^ 4 * α ^ 2) := by
    rw [show -q - (ε + ε ^ 2 * α) • b = -(q + (ε + ε ^ 2 * α) • b) by module,
      show -q - ε • b = -(q + ε • b) by module, norm_neg, norm_neg,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm b q, real_inner_self_eq_norm_sq b, norm_torusUnitMode]; ring
  have hid : (⟪b, p⟫_ℝ + ⟪b, -q - (ε + ε ^ 2 * α) • b⟫_ℝ) -
      (⟪b, p⟫_ℝ + ⟪b, -q - ε • b⟫_ℝ) = -(ε ^ 2 * α) := by
    simp only [b, sub_eq_add_neg, inner_add_right, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_torusUnitMode]; ring
  rw [show ((1 / 2) * (‖p‖ ^ 2 + ‖-q - (ε + ε ^ 2 * α) • b‖ ^ 2) +
        (ε / 2) * (⟪b, p⟫_ℝ + ⟪b, -q - (ε + ε ^ 2 * α) • b⟫_ℝ)) -
      ((1 / 2) * (‖p‖ ^ 2 + ‖-q - ε • b‖ ^ 2) + (ε / 2) * (⟪b, p⟫_ℝ + ⟪b, -q - ε • b⟫_ℝ)) =
      ε ^ 2 * (α * ⟪q, b⟫_ℝ + (1 / 2) * ε * α + (1 / 2) * ε ^ 2 * α ^ 2) by
    linear_combination (1 / 2) * hnd + (ε / 2) * hid, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have hiz : |⟪z.ofLp.1, torusUnitMode⟫_ℝ| ≤ 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_torusUnitMode, mul_one]; exact hzp)
  have ht1 : |α * ⟪z.ofLp.1, torusUnitMode⟫_ℝ| ≤ 2 :=
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) hα).trans hiz)
  have ht2 : |(1 / 2) * ε * α| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hε.1]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) hε.1.le) hα).trans (by linarith [hε.2])
  have ht3 : |(1 / 2) * ε ^ 2 * α ^ 2| ≤ 1 / 8 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε)) (sq_nonneg α))]
    nlinarith [mul_le_of_le_one_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ε))
      (by nlinarith [abs_le.mp hα] : α ^ 2 ≤ 1), hε.1, hε.2]
  have htri := (abs_add_le (α * ⟪z.ofLp.1, torusUnitMode⟫_ℝ + (1 / 2) * ε * α)
    ((1 / 2) * ε ^ 2 * α ^ 2)).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [sq_nonneg ε]

private lemma torusK_pert_exp : ∃ C_K ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
    ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞)
      (fun z ↦ torusShearPert ε z - ∑ j : Fin 1, ε ^ (j.1 + 1) * torusShearCoeff z) Set.univ ∧
    (∀ z ∈ (Set.univ : Set TorusPhaseSpace1D),
      |torusShearPert ε z - ∑ j : Fin 1, ε ^ (j.1 + 1) * torusShearCoeff z| ≤ C_K * ε ^ 2) ∧
    (∀ z ∈ (Set.univ : Set TorusPhaseSpace1D),
      ‖fderiv ℝ (fun w ↦ torusShearPert ε w - ∑ j : Fin 1, ε ^ (j.1 + 1) * torusShearCoeff w) z‖ ≤
        C_K * ε ^ 2) := by
  refine ⟨1, zero_le_one, fun ε _ ↦ ?_⟩
  have heq : (fun z ↦ torusShearPert ε z - ∑ j : Fin 1, ε ^ (j.1 + 1) * torusShearCoeff z) =
      fun z ↦ ε ^ 2 * Real.sin (torusShearCoeff z) := by
    ext z; rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, torusShearPert]; ring
  refine ⟨heq ▸ (contDiff_const.mul (Real.contDiff_sin.comp contDiff_torusShearCoeff)).contDiffOn,
    fun z _ ↦ ?_, fun z _ ↦ ?_⟩
  · rw [congr_fun heq z, abs_mul, abs_of_nonneg (sq_nonneg ε), one_mul]
    exact mul_le_of_le_one_right (sq_nonneg ε) (Real.abs_sin_le_one _)
  · rw [heq, ((hasFDerivAt_sin_torusShearCoeff z).const_mul (ε ^ 2)).fderiv, smul_smul,
      norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, abs_mul,
      abs_of_nonneg (sq_nonneg ε), one_mul]
    exact (mul_assoc _ _ _).trans_le (mul_le_of_le_one_right (sq_nonneg ε)
      (by nlinarith [Real.abs_cos_le_one (torusShearCoeff z), norm_nonneg torusShearVec,
        norm_torusShearVec_le]))

private lemma torusBCH_hypothesis :
    (∃ C_B ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ A : TorusPhaseSpace1D → ℝ,
      ∀ z ∈ (Set.univ : Set TorusPhaseSpace1D), DifferentiableAt ℝ A z →
        |hilbertLieDeriv torusPhaseJ adjoint_torusPhaseJ (torusShearPert ε) A z -
            ∑ j : Fin 1, ε ^ (j.1 + 1) *
              hilbertLieDeriv torusPhaseJ adjoint_torusPhaseJ torusShearCoeff A z| ≤
          C_B * ‖fderiv ℝ A z‖ * ε ^ 2) →
    ∀ G : ℝ → TorusPhaseSpace1D → ℝ,
      (∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (G ε) Set.univ) →
      (∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ A : TorusPhaseSpace1D → ℝ,
        (∀ r : Fin 1, ∀ p ∈ torusBCHTerms r,
          ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A Set.univ) →
        ∀ u ∈ (Set.univ : Set TorusPhaseSpace1D),
          (Real.pi / 2) * hilbertLieDeriv torusPhaseJ adjoint_torusPhaseJ (G ε) A u =
            (Real.pi / 2) * hilbertLieDeriv torusPhaseJ adjoint_torusPhaseJ
                torusOscHamiltonian A u + ∑ r : Fin 1, ε ^ (r.1 + 1) *
                  evalLieLinearComb torusPhaseJ adjoint_torusPhaseJ
                    (bchGenEval (Real.pi / 2) torusOscHamiltonian (fun _ ↦ torusShearCoeff))
                    (torusBCHTerms r) A u) →
      ∃ (Φ_mod : ℝ → ℝ → TorusPhaseSpace1D → TorusPhaseSpace1D) (C_rem : ℝ), 0 ≤ C_rem ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
          IsHilbertHamiltonianFlowOn torusPhaseJ adjoint_torusPhaseJ (G ε)
            (Φ_mod ε) (Real.pi / 2) Set.univ) ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ z ∈ Metric.closedBall (0 : TorusPhaseSpace1D) 2,
          |G ε (torusShearFlow ε 1 (torusOscFlow (Real.pi / 2) z)) -
            G ε (Φ_mod ε (Real.pi / 2) z)| ≤ C_rem * ε ^ 2) := by
  intro _ G hG_c1 hG_op; obtain ⟨C_rem, hCrem0, h_pb⟩ := torusBCH_pullback_bound
  have hgen_sm : ∀ r : Fin 1, ∀ p ∈ torusBCHTerms r, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞)
        (bchGenEval (Real.pi / 2) torusOscHamiltonian (fun _ ↦ torusShearCoeff) i) Set.univ := by
    intro _ _ _ i _; cases i with
    | none => exact contDiffOn_const.smul contDiff_torusOscHamiltonian.contDiffOn
    | some _ => exact contDiff_torusShearCoeff.contDiffOn
  have h_eq : ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ u : TorusPhaseSpace1D,
      (DifferentiableAt ℝ (G ε) u ∧ DifferentiableAt ℝ (torusModH ε) u) ∧
      ((hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ).hamiltonianVectorField (G ε) u =
          (hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ).hamiltonianVectorField
            (torusModH ε) u ∧ fderiv ℝ (G ε) u = fderiv ℝ (torusModH ε) u) := fun ε hε u ↦ by
    have hHt_d : DifferentiableAt ℝ (torusModH ε) u := by
      rw [show torusModH ε = fun z ↦ torusOscHamiltonian z +
          (ε / 2) * ⟪WithLp.toLp 2 (torusUnitMode, torusUnitMode), z⟫_ℝ from
        funext (bchModifiedHamiltonian_torus ε)]
      exact (contDiff_torusOscHamiltonian.differentiable one_ne_zero u).add
        (((InnerProductSpace.toDual ℝ TorusPhaseSpace1D _).differentiable u).const_mul _)
    have hG_d : DifferentiableAt ℝ (G ε) u :=
      ((hG_c1 ε hε).contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt one_ne_zero
    refine ⟨⟨hG_d, hHt_d⟩, hamiltonianVectorField_and_fderiv_eq_of_hilbertLieDeriv_eq torusPhaseJ
      adjoint_torusPhaseJ isInvertible_torusPhaseJ hG_d hHt_d fun w ↦ ?_⟩
    let A_w : TorusPhaseSpace1D → ℝ := InnerProductSpace.toDual ℝ TorusPhaseSpace1D w
    have hAw : ∀ r : Fin 1, ∀ p ∈ torusBCHTerms r,
        ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A_w Set.univ :=
      fun _ _ _ ↦ (InnerProductSpace.toDual ℝ TorusPhaseSpace1D w).contDiff.contDiffOn
    exact mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) ((hG_op ε hε A_w hAw u trivial).trans
      (tau_mul_hilbertLieDeriv_bchModifiedHamiltonian torusPhaseJ adjoint_torusPhaseJ
        isInvertible_torusPhaseJ (by positivity) isOpen_univ torusOscHamiltonian
        (fun _ ↦ torusShearCoeff) torusBCHTerms contDiff_torusOscHamiltonian.contDiffOn
        hgen_sm ε hAw (Set.mem_univ u)).symm)
  refine ⟨torusModFlow, C_rem, hCrem0, fun ε hε ↦ ?_, fun ε hε z hz ↦ ?_⟩
  · have hflow := isHilbertHamiltonianFlowOn_torusModFlow ε (Real.pi / 2)
    exact ⟨hflow.1, fun t ht z hz ↦ ⟨trivial, (h_eq ε hε (torusModFlow ε t z)).2.1 ▸
      (hflow.2 t ht z hz).2⟩⟩
  · have hconst : (G ε - torusModH ε) (torusShearFlow ε 1 (torusOscFlow (Real.pi / 2) z)) =
        (G ε - torusModH ε) (torusModFlow ε (Real.pi / 2) z) :=
      is_const_of_fderiv_eq_zero (fun u ↦ (h_eq ε hε u).1.1.sub (h_eq ε hε u).1.2) (fun u ↦ by
        rw [((h_eq ε hε u).1.1.hasFDerivAt.sub (h_eq ε hε u).1.2.hasFDerivAt).fderiv,
          (h_eq ε hε u).2.2, sub_self]) _ _
    simp only [Pi.sub_apply] at hconst
    rw [show G ε (torusShearFlow ε 1 (torusOscFlow (Real.pi / 2) z)) -
        G ε (torusModFlow ε (Real.pi / 2) z) =
      torusModH ε (torusShearFlow ε 1 (torusOscFlow (Real.pi / 2) z)) -
        torusModH ε (torusModFlow ε (Real.pi / 2) z) by linarith]
    exact h_pb ε hε z hz

/-- **Joint infinite-dimensional non-vacuity and long-time rollout stability** on
`CanonicalPhaseSpace (TorusL2Real 1 1)`: simultaneously verifies `{H, K₁} ≠ 0`,
`H(S_ε(0)) ≠ H(0)`, membership of `(1 / 2) • torusNonzeroCosState`, and all hypotheses and
rollout conclusions of `sno_modified_hamiltonian_stability`. -/
theorem torus_sno_modified_hamiltonian_nonvacuity :
    ((canonicalPhaseSmoothTwoForm (TorusL2Real 1 1)).poissonBracket
      torusOscHamiltonian torusShearCoeff ≠ 0) ∧
    (∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      torusOscHamiltonian (torusLearnedMap ε 0) ≠ torusOscHamiltonian 0) ∧
    ((1 / 2 : ℝ) • torusNonzeroCosState ∈ Metric.closedBall (0 : TorusPhaseSpace1D) (1 / 2)) ∧
    ∃ (H_coeff : Fin 1 → TorusPhaseSpace1D → ℝ) (C c : ℝ),
      H_coeff = bchModifiedHamiltonianCoeff torusPhaseJ adjoint_torusPhaseJ (Real.pi / 2)
        torusOscHamiltonian (fun _ ↦ torusShearCoeff) torusBCHTerms ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        let H_tilde : TorusPhaseSpace1D → ℝ :=
          fun z ↦ torusOscHamiltonian z + ∑ r : Fin 1, ε ^ (r.1 + 1) * H_coeff r z
        (∀ z ∈ Metric.closedBall (0 : TorusPhaseSpace1D) 2,
          |H_tilde z - torusOscHamiltonian z| ≤ C * ε) ∧
        (∀ u₀ ∈ Metric.closedBall (0 : TorusPhaseSpace1D) (1 / 2), ∀ n : ℕ, (n : ℝ) ≤ c * ε⁻¹ →
          (torusLearnedMap ε)^[n] u₀ ∈ Metric.closedBall (0 : TorusPhaseSpace1D) 2 ∧
          |H_tilde ((torusLearnedMap ε)^[n] u₀) - H_tilde u₀| ≤ C * (n : ℝ) * ε ^ 2 ∧
          |torusOscHamiltonian ((torusLearnedMap ε)^[n] u₀) - torusOscHamiltonian u₀| ≤
            C * ε) := by
  have hcos : (1 / 2 : ℝ) • torusNonzeroCosState ∈
      Metric.closedBall (0 : TorusPhaseSpace1D) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; nlinarith [norm_torusNonzeroCosState_le]
  refine ⟨poissonBracket_torusOsc_torusShear_ne_zero,
    fun ε hε ↦ torusOscHamiltonian_torusLearnedMap_zero_ne ε hε.1, hcos, ?_⟩
  let K_reg : Set TorusPhaseSpace1D := Metric.closedBall 0 2
  have hgen_wt : ∀ r : Fin 1, ∀ p ∈ torusBCHTerms r,
      (∀ i ∈ p.2.gens, i = none → p.2.weight + 1 ≤ 1 + 2) ∧
      (∀ j : Fin 1, some j ∈ p.2.gens → p.2.weight + 1 ≤ 1 + 2 - (j.1 + 1)) := fun r ↦ by
    fin_cases r; decide
  have hbdd : ∀ (r : Fin 1) (p : ℝ × LieCommExpr (Option (Fin 1))), p ∈ torusBCHTerms r →
      ∃ M_p ≥ 0, ∀ z ∈ K_reg,
        |p.2.evalHamiltonian torusPhaseJ adjoint_torusPhaseJ
          (bchGenEval (Real.pi / 2) torusOscHamiltonian (fun _ ↦ torusShearCoeff)) z| ≤ M_p := by
    intro _ p hp; simp only [torusBCHTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨2, by norm_num, fun z hz ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right] at hz
      simp only [LieCommExpr.evalHamiltonian_gen, bchGenEval_some, torusShearCoeff]
      exact (abs_real_inner_le_norm torusShearVec z).trans
        (by nlinarith [norm_torusShearVec_le, norm_nonneg torusShearVec, norm_nonneg z])
    · refine ⟨Real.pi, Real.pi_pos.le, fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      simp only [LieCommExpr.evalHamiltonian_comm, LieCommExpr.evalHamiltonian_gen,
        bchGenEval_none, bchGenEval_some]
      have hform : hilbertSmoothTwoForm torusPhaseJ adjoint_torusPhaseJ =
          canonicalPhaseSmoothTwoForm (TorusL2Real 1 1) := rfl
      rw [SmoothTwoForm.poissonBracket_const_smul_left, smul_eq_mul, hform,
        poissonBracket_torusOsc_torusShear, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have hi : |⟪torusUnitMode, z.ofLp.2⟫_ℝ| ≤ 2 := (abs_real_inner_le_norm _ _).trans
        (by rw [norm_torusUnitMode, one_mul]; exact (norm_ofLp_le z).2.trans hz)
      nlinarith [Real.pi_pos, hi]
  obtain ⟨_, H_coeff, C, c, hHeq, hC0, hc0, _, _, h_main⟩ :=
    sno_modified_hamiltonian_stability (m := 1) torusPhaseJ adjoint_torusPhaseJ
      isInvertible_torusPhaseJ isOpen_univ (Set.subset_univ K_reg) (by positivity) (by norm_num)
      torusOscHamiltonian contDiff_torusOscHamiltonian.contDiffOn
      torusOscFlow (isHilbertHamiltonianFlowOn_torusOscFlow (Real.pi / 2))
      (fun _ ↦ torusShearCoeff) (fun _ ↦ contDiff_torusShearCoeff.contDiffOn)
      torusShearPert torusShearFlow torusLearnedMap torusK_pert_exp
      (fun ε _ ↦ isHilbertHamiltonianFlowOn_torusShearFlow ε 1)
      (fun _ _ _ _ ↦ rfl) torusBCHTerms hgen_wt hbdd torusBCH_hypothesis
  refine ⟨H_coeff, C, min c (1 / 2), hHeq, hC0, lt_min hc0 (by norm_num), fun ε hε ↦ ?_⟩
  obtain ⟨_, _, _, h_prox, h_roll⟩ := h_main ε (by rwa [show min (1 / 2 : ℝ) 1 = 1 / 2 by norm_num])
  refine ⟨h_prox, fun u₀ hu₀ n hn ↦ ?_⟩
  have hn_half : (n : ℝ) ≤ (1 / 2) * ε⁻¹ :=
    hn.trans (mul_le_mul_of_nonneg_right (min_le_right c (1 / 2)) (inv_nonneg.mpr hε.1.le))
  have hn_c : (n : ℝ) ≤ c * (ε ^ 1)⁻¹ := (pow_one ε).symm ▸
    hn.trans (mul_le_mul_of_nonneg_right (min_le_left c (1 / 2)) (inv_nonneg.mpr hε.1.le))
  have hmem : ∀ k ≤ n, (torusLearnedMap ε)^[k] u₀ ∈ K_reg := fun k hk ↦
    torusLearnedMap_iterate_mem_closedBall_of_horizon hε hu₀ ((Nat.cast_le.mpr hk).trans hn_half)
  obtain ⟨hdrift_t, _, hstab_H, _⟩ := h_roll n (fun k ↦ (torusLearnedMap ε)^[k] u₀)
    (fun k _ ↦ Function.iterate_succ_apply' (torusLearnedMap ε) k u₀) hmem n le_rfl
  exact ⟨hmem n le_rfl, by simpa using hdrift_t, by simpa using hstab_H hn_c⟩

end TorusModifiedHamiltonianWitness

end Papers.arxiv_2605_15881
