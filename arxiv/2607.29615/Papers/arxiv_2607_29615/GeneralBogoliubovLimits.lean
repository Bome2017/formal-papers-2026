module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.PhaseDiagramAndAppendices
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# General-Parameter Bogoliubov Ground States, Finite-Chain Correlators, and Riemann Limits

Formalizes the finite-chain Bogoliubov ground-state existence, variational optimality, discrete
Fourier inversion, finite-$N$ Majorana/spin/superconductivity correlator formulas, and continuous
$2\pi$-periodic Riemann-sum convergence for `arXiv:2607.29615v1`, proved under standard Lean
axioms:
1. Unconditional construction of normalized Bogoliubov ground states `exists_bogoliubovGroundState`
   for any $N \ge 1$, modulo-$2\pi$ odd/periodic phase $\vartheta$, and occupation sign $\sigma$.
2. Dispersion-driven ground-state optimality `exists_bogoliubovGroundState_of_dispersion`
   (`\eqref{abk}` with $2\Theta(-E(k)) - 1$) and periodic $XY$ ground-state realization
   `exists_xyBogoliubovGroundState` giving `\eqref{Gk}` without free parameters.
3. Discrete Fourier inversion `majoranaAOp_eq_fourier_sum`, `majoranaBOp_eq_fourier_sum`, exact
   finite-$N$ Majorana bilinear `\eqref{GnF}`, induced magnetization `\eqref{mzUni}`, and
   superconductivity `\eqref{OscUni}` averages on `QubitSpace N`.
4. Uniform Riemann-sum convergence `tendsto_periodic_riemannSum` for $2\pi$-periodic continuous
   functions.

## Source correspondence

- `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`), Appendix A:
  `\label{BTab}`,
  `\label{OscUni}`.
-/

public section

namespace Papers.arxiv_2607_29615

open scoped InnerProductSpace
open QuantumInformation

section PrivateHelpers

private lemma int_periodic_shift_gbl {α : Type*} (f : ℤ → α) {N : ℕ}
    (hper : ∀ m, f (m + N) = f m) (k x : ℤ) : f (x + k * (N : ℤ)) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show x + ((k + 1 : ℤ) * (N : ℤ)) = (x + k * (N : ℤ)) + N by ring, hper, ih]
  | pred k ih =>
    have hs := hper (x + (-(k : ℤ) - 1) * (N : ℤ))
    rw [show (x + (-(k : ℤ) - 1) * (N : ℤ)) + N = x + (-(k : ℤ)) * (N : ℤ) by ring] at hs
    rw [← hs, ih]

private lemma adjoint_bogoliubovDiracCreateOp_gbl {N : ℕ} {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ))) (m : ℤ) :
    LinearMap.adjoint (bogoliubovDiracCreateOp N ϑ m) = bogoliubovDiracAnnihilateOp N ϑ (-m) := by
  refine ((LinearMap.eq_adjoint_iff (bogoliubovDiracAnnihilateOp N ϑ (-m))
    (bogoliubovDiracCreateOp N ϑ m)).mpr fun ψ φ ↦ ?_).symm
  rw [bogoliubovDiracAnnihilateOp_apply, bogoliubovDiracCreateOp_apply, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
    ← adjoint_fourierMajoranaAOp, LinearMap.adjoint_inner_left,
    ← adjoint_bogoliubovMajoranaBOp N hϑ_odd, LinearMap.adjoint_inner_left]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I, neg_mul, sub_neg_eq_add]

private lemma anticommutatorOp_bogoliubovDirac_self_gbl {N : ℕ} (hN : 1 ≤ N) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ))) (m : ℤ) :
    bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) +
      bogoliubovDiracAnnihilateOp N ϑ (-m) ∘ₗ bogoliubovDiracCreateOp N ϑ m = LinearMap.id := by
  have hcar := bogoliubov_preserves_conj_and_CAR hN hϑ_odd hϑ_per
  have hAA := anticommutatorOp_fourierMajoranaAOp hN m (-m)
  have hBB := hcar.2.1 m (-m)
  have hAB1 := hcar.2.2 m (-m)
  have hAB2 := hcar.2.2 (-m) m
  simp only [add_neg_cancel, Int.zero_emod, ↓reduceIte] at hAA hBB
  ext ψ x
  have hAA_ψ := congr_fun (congr_arg WithLp.ofLp (DFunLike.congr_fun hAA ψ)) x
  have hBB_ψ := congr_fun (congr_arg WithLp.ofLp (DFunLike.congr_fun hBB ψ)) x
  have hAB1_ψ := congr_fun (congr_arg WithLp.ofLp (DFunLike.congr_fun hAB1 ψ)) x
  have hAB2_ψ := congr_fun (congr_arg WithLp.ofLp (DFunLike.congr_fun hAB2 ψ)) x
  simp only [anticommutatorOp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    at hAA_ψ hBB_ψ hAB1_ψ hAB2_ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, bogoliubovDiracCreateOp_apply,
    bogoliubovDiracAnnihilateOp_apply, LinearMap.map_smul, map_add, map_sub, LinearMap.id_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (1 / 4 : ℂ) * hAA_ψ + (1 / 4 : ℂ) * hBB_ψ +
    (-Complex.I / 4 : ℂ) * hAB1_ψ + (Complex.I / 4 : ℂ) * hAB2_ψ -
    ((1 / 4 : ℂ) *
      ((bogoliubovMajoranaBOp N ϑ m (bogoliubovMajoranaBOp N ϑ (-m) ψ)).ofLp x +
        (bogoliubovMajoranaBOp N ϑ (-m) (bogoliubovMajoranaBOp N ϑ m ψ)).ofLp x)) * Complex.I_sq

private lemma rootOfUnity_sum_gbl {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    (∑ n : Fin N, Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) / (N : ℝ) * (n.1 : ℝ)))) =
      if k % (N : ℤ) = 0 then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ω : ℂ := Complex.exp (2 * Real.pi * (k : ℂ) / (N : ℂ) * Complex.I)
  have hterm : ∀ n : Fin N,
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) / (N : ℝ) * (n.1 : ℝ))) = ω ^ n.1 := by
    intro n; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hmod
  · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hmod
    have hω : ω = 1 := by
      have harg : 2 * (Real.pi : ℂ) * ((N : ℤ) * t : ℤ) / (N : ℂ) * Complex.I =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNc]
      rw [show ω = Complex.exp (2 * Real.pi * ((N : ℤ) * t : ℤ) / (N : ℂ) * Complex.I) from rfl,
        harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω]
  · have hω_ne : ω ≠ 1 := by
      intro hω1; rw [Complex.exp_eq_one_iff] at hω1; obtain ⟨t, ht⟩ := hω1
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk_eq : (k : ℂ) = ((N : ℤ) * t : ℤ) := by
        push_cast
        calc (k : ℂ) = (2 * Real.pi * (k : ℂ) / (N : ℂ) * Complex.I) * (N : ℂ) /
              (2 * Real.pi * Complex.I) := by field_simp [hNc, hpi, hI]
          _ = ((t : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) /
              (2 * Real.pi * Complex.I) := by rw [ht]
          _ = (N : ℂ) * (t : ℂ) := by field_simp [hpi, hI]
      exact hmod (Int.emod_eq_zero_of_dvd ⟨t, Int.cast_injective hk_eq⟩)
    have hω_pow : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * (k : ℂ) / (N : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ω N
    rw [hω_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

end PrivateHelpers

section BogoliubovGroundStates

/-- **Unconditional Existence of a Normalized Bogoliubov Mode Vacuum** (`\eqref{BTab}`,
`\eqref{HBog}`, `\eqref{abk}`): for any chain length $N \ge 1$, any modulo-$2\pi$ odd and
$N$-periodic angle $\vartheta : \mathbb{Z} \to \mathbb{R}$, and any even $N$-periodic sign function
$\sigma : \mathbb{Z} \to \{\pm 1\}$, there exists a normalized state
$\Omega \in \mathrm{QubitSpace}\,N$ annihilating every Bogoliubov mode
$a(m) + i\sigma(m)\tilde b(m)$. -/
theorem exists_bogoliubovGroundState {N : ℕ} (hN : 1 ≤ N) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_per : ∀ m, σ (m + N) = σ m)
    (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1) :
    ∃ Ω : QubitSpace N, IsNormalizedState Ω ∧
      ∀ m : ℤ, (fourierMajoranaAOp N m +
        (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0 := by
  let L : ℤ → QubitSpace N →ₗ[ℂ] QubitSpace N := fun m ↦
    (1 / 2 : ℂ) • (fourierMajoranaAOp N m + (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m)
  have hcar := bogoliubov_preserves_conj_and_CAR hN hϑ_odd hϑ_per
  have hL_anti : ∀ m q : ℤ, L m ∘ₗ L q = -(L q ∘ₗ L m) := fun m q ↦ by
    refine eq_neg_of_add_eq_zero_left ?_
    ext ψ
    have hAA := DFunLike.congr_fun (anticommutatorOp_fourierMajoranaAOp hN m q) ψ
    have hBB := DFunLike.congr_fun (hcar.2.1 m q) ψ
    have hAB1 := DFunLike.congr_fun (hcar.2.2 m q) ψ
    have hAB2 := DFunLike.congr_fun (hcar.2.2 q m) ψ
    simp only [anticommutatorOp_apply, LinearMap.zero_apply] at hAA hBB hAB1 hAB2
    have hlin : L m (L q ψ) + L q (L m ψ) =
        (1 / 4 : ℂ) • (fourierMajoranaAOp N m (fourierMajoranaAOp N q ψ) +
            fourierMajoranaAOp N q (fourierMajoranaAOp N m ψ)) +
          (((σ m : ℂ) * Complex.I) * ((σ q : ℂ) * Complex.I) / 4) •
            (bogoliubovMajoranaBOp N ϑ m (bogoliubovMajoranaBOp N ϑ q ψ) +
              bogoliubovMajoranaBOp N ϑ q (bogoliubovMajoranaBOp N ϑ m ψ)) +
          (((σ q : ℂ) * Complex.I) / 4) •
            (fourierMajoranaAOp N m (bogoliubovMajoranaBOp N ϑ q ψ) +
              bogoliubovMajoranaBOp N ϑ q (fourierMajoranaAOp N m ψ)) +
          (((σ m : ℂ) * Complex.I) / 4) •
            (bogoliubovMajoranaBOp N ϑ m (fourierMajoranaAOp N q ψ) +
              fourierMajoranaAOp N q (bogoliubovMajoranaBOp N ϑ m ψ)) := by
      simp only [L, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.map_smul, map_add]
      module
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [hlin, hAA, hBB, hAB1, add_comm (bogoliubovMajoranaBOp N ϑ m _) _, hAB2, smul_zero,
      smul_zero, add_zero, add_zero]
    split_ifs with hmod
    · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
      have hsq : σ q = σ m := by
        rw [show q = -m + t * (N : ℤ) by linarith,
          int_periodic_shift_gbl σ hσ_per t (-m), hσ_even]
      have hσ2 : (σ m : ℂ) * (σ m : ℂ) = 1 := by
        rcases hσ_sign m with hm | hm <;> simp [hm]
      have hc : (1 / 4 : ℂ) * 2 + (((σ m : ℂ) * Complex.I) * ((σ q : ℂ) * Complex.I) / 4) * 2 =
          0 := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        rw [hsq, show ((σ m : ℂ) * Complex.I) * ((σ m : ℂ) * Complex.I) =
            ((σ m : ℂ) * (σ m : ℂ)) * (Complex.I * Complex.I) by ring, hσ2, hI2]
        norm_num
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← add_smul]
      have hc' : (1 / 4 : ℂ) * 2 + (((σ m : ℂ) * Complex.I) * ((σ q : ℂ) * Complex.I) / 4) * 2 =
          0 := hc
      rw [hc', zero_smul]
    · simp
  have hL_sq : ∀ m : ℤ, L m ∘ₗ L m = 0 := fun m ↦ by
    have h2 : (2 : ℂ) • (L m ∘ₗ L m) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hL_anti m m)
    exact smul_right_injective _ two_ne_zero (h2.trans (smul_zero 2).symm)
  have hL_per : ∀ m : ℤ, L (m + N) = L m := fun m ↦ by
    dsimp only [L]
    rw [fourierMajoranaAOp_add_nat hN, hσ_per, bogoliubovMajoranaBOp_def,
      bogoliubovMajoranaBOp_def, hϑ_per, fourierMajoranaBOp_add_nat hN]
  have hstep : ∀ k : ℕ, ∃ ψ : QubitSpace N, ψ ≠ 0 ∧ ∀ m : ℕ, m < k → L (m : ℤ) ψ = 0 := by
    intro k; induction k with
    | zero =>
      refine ⟨fockVacuumState N, ?_, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
      intro h0
      have h1 : ‖fockVacuumState N‖ = 1 := by
        rw [fockVacuumState_def]; exact isNormalizedState_ket _
      rw [h0, norm_zero] at h1; norm_num at h1
    | @succ k ih =>
      obtain ⟨ψ, hψ_ne, hψ_ann⟩ := ih
      by_cases hk : L (k : ℤ) ψ = 0
      · exact ⟨ψ, hψ_ne, fun m hm ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hψ_ann m hlt
          · exact hk⟩
      · refine ⟨L (k : ℤ) ψ, hk, fun m hm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [← LinearMap.comp_apply, hL_anti (m : ℤ) (k : ℤ), LinearMap.neg_apply,
            LinearMap.comp_apply, hψ_ann m hlt, LinearMap.map_zero, neg_zero]
        · rw [← LinearMap.comp_apply, hL_sq, LinearMap.zero_apply]
  obtain ⟨ψ, hψ_ne, hψ_ann⟩ := hstep N
  have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
  let Ω : QubitSpace N := ((1 / ‖ψ‖ : ℝ) : ℂ) • ψ
  refine ⟨Ω, ?_, fun m ↦ ?_⟩
  · rw [isNormalizedState_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (one_div_nonneg.mpr hnorm_pos.le), one_div_mul_cancel hnorm_pos.ne']
  · have hm_int : L m ψ = 0 := by
      have hmod_ge : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
      have hmod_lt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m (by omega)
      have hm_nat : (m % (N : ℤ)).toNat < N := by omega
      have hm_eq : ((m % (N : ℤ)).toNat : ℤ) = m % (N : ℤ) := by omega
      have hper_m : L m = L (m % (N : ℤ)) := by
        have hx : m = m % (N : ℤ) + (m / (N : ℤ)) * (N : ℤ) := by
          linarith [Int.emod_add_mul_ediv m (N : ℤ)]
        conv_lhs => rw [hx]
        exact int_periodic_shift_gbl L hL_per (m / (N : ℤ)) (m % (N : ℤ))
      rw [hper_m, ← hm_eq]; exact hψ_ann _ hm_nat
    have hLΩ : L m Ω = 0 := by dsimp only [Ω]; rw [LinearMap.map_smul, hm_int, smul_zero]
    have h2 : (2 : ℂ) • L m Ω = 0 := by rw [hLΩ, smul_zero]
    dsimp only [L] at h2
    rwa [LinearMap.smul_apply, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
      one_smul] at h2

/-- Full `(m, q)` form of the Bogoliubov Majorana Green's function (`\eqref{Gk}`):
$\langle \Omega | i b(m) a(q) | \Omega \rangle =
\sigma(m) e^{-i\vartheta(m)} \delta_{m + q \equiv 0 \pmod N}$. -/
theorem inner_I_smul_fourierMajoranaBOp_comp_fourierMajoranaAOp_bogoliubov_pair {N : ℕ}
    (hN : 1 ≤ N) {Ω : QubitSpace N} (hΩ : IsNormalizedState Ω) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_per : ∀ m, σ (m + N) = σ m)
    (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1) (hmode : ∀ m,
      (fourierMajoranaAOp N m + (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0)
    (m q : ℤ) :
    ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
      if (m + q) % (N : ℤ) = 0 then (σ m : ℂ) * Complex.exp (-Complex.I * (ϑ m : ℂ)) else 0 := by
  have hsub : fourierMajoranaBOp N m =
      Complex.exp (-Complex.I * (ϑ m : ℂ)) • bogoliubovMajoranaBOp N ϑ m := by
    rw [bogoliubovMajoranaBOp_def, smul_smul, ← Complex.exp_add]; simp
  rw [hsub, LinearMap.smul_comp, smul_comm Complex.I, LinearMap.smul_apply, inner_smul_right,
    inner_I_smul_bogoliubovMajoranaBOp_comp_fourierMajoranaAOp hN hΩ hϑ_odd hϑ_per hσ_even hσ_per
      hσ_sign hmode m q]
  split_ifs <;> simp [mul_comm]

/-- **Dispersion-Driven Bogoliubov Ground State & Variational Lower Bound (`\eqref{abk}`)**:
for any $N \ge 1$, any modulo-$2\pi$ odd/periodic angle $\vartheta$, and any real even $N$-periodic
dispersion $E : \mathbb{Z} \to \mathbb{R}$, choosing $\sigma(m) = 2\Theta(-E(m)) - 1$ yields a
normalized ground state $\Omega$ of the diagonalized Bogoliubov Hamiltonian
$$H_E = \sum_{m=0}^{N-1} E(m)\Bigl(\eta^\dagger(m)\eta(m) - \frac{1}{2}\Bigr)$$
achieving minimum energy $-\frac{1}{2}\sum_{m=0}^{N-1} |E(m)|$ and satisfying `\eqref{abk}`. -/
theorem exists_bogoliubovGroundState_of_dispersion {N : ℕ} (hN : 1 ≤ N) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    (E : ℤ → ℝ) (hE_even : ∀ m, E (-m) = E m) (hE_per : ∀ m, E (m + N) = E m) :
    let σ : ℤ → ℝ := fun m ↦ if E m < 0 then 1 else -1
    let H_E : QubitSpace N →ₗ[ℂ] QubitSpace N := ∑ m : Fin N,
      (E m : ℂ) • (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
        (1 / 2 : ℂ) • LinearMap.id)
    let E0 : ℝ := -(1 / 2 : ℝ) * ∑ m : Fin N, |E m|
    ∃ Ω : QubitSpace N, IsNormalizedState Ω ∧
      H_E Ω = (E0 : ℂ) • Ω ∧
      (∀ φ : QubitSpace N, E0 * ‖φ‖ ^ 2 ≤ (⟪φ, H_E φ⟫_ℂ).re) ∧
      (∀ m q : ℤ, ⟪Ω, (Complex.I • (bogoliubovMajoranaBOp N ϑ m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then (σ m : ℂ) else 0) := by
  intro σ H_E E0
  have hσ_even : ∀ m, σ (-m) = σ m := fun m ↦ by dsimp only [σ]; rw [hE_even m]
  have hσ_per : ∀ m, σ (m + N) = σ m := fun m ↦ by dsimp only [σ]; rw [hE_per m]
  have hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1 := fun m ↦ by dsimp only [σ]; split_ifs <;> simp
  obtain ⟨Ω, hΩ_norm, hmode⟩ :=
    exists_bogoliubovGroundState hN hϑ_odd hϑ_per hσ_even hσ_per hσ_sign
  have hE_term : ∀ m : Fin N,
      ((E m : ℂ) • (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
        (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) Ω =
      ((-(1 / 2 : ℝ) * |E (m : ℤ)| : ℝ) : ℂ) • Ω := by
    intro m
    have hcar := anticommutatorOp_bogoliubovDirac_self_gbl hN hϑ_odd hϑ_per m
    by_cases hneg : E m < 0
    · have hσm : σ m = 1 := by simp only [σ, hneg, ↓reduceIte]
      have hC : bogoliubovDiracCreateOp N ϑ m Ω = 0 := by
        have hm := hmode m
        simp only [hσm, Complex.ofReal_one, one_mul, LinearMap.add_apply,
          LinearMap.smul_apply] at hm
        rw [bogoliubovDiracCreateOp_apply, hm, smul_zero]
      have hCA : (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m)) Ω = Ω := by
        have h0 := DFunLike.congr_fun hcar Ω
        rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hC,
          LinearMap.map_zero, add_zero, LinearMap.id_apply] at h0
        exact h0
      have hhalfΩ : Ω - (1 / 2 : ℂ) • Ω = (1 / 2 : ℂ) • Ω := by module
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hCA,
        hhalfΩ, smul_smul, abs_of_neg hneg]
      congr 1; push_cast; ring
    · have hσm : σ m = -1 := by simp only [σ, hneg, ↓reduceIte]
      have hσ_neg : σ (-m) = -1 := by rw [hσ_even, hσm]
      have hA : bogoliubovDiracAnnihilateOp N ϑ (-m) Ω = 0 := by
        have hm := hmode (-m)
        rw [LinearMap.add_apply, LinearMap.smul_apply, hσ_neg, Complex.ofReal_neg,
          Complex.ofReal_one, neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] at hm
        rw [bogoliubovDiracAnnihilateOp_apply, hm, smul_zero]
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hA,
        LinearMap.map_zero, zero_sub, LinearMap.smul_apply, LinearMap.id_apply, smul_neg,
        smul_smul, ← neg_smul, abs_of_nonneg (not_lt.mp hneg)]
      congr 1; push_cast; ring
  have hE_eig : H_E Ω = (E0 : ℂ) • Ω := by
    dsimp only [H_E, E0]
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun m _ ↦ hE_term m, ← Finset.sum_smul]
    congr 1; push_cast; rw [← Finset.mul_sum]
  have hvar : ∀ φ : QubitSpace N, E0 * ‖φ‖ ^ 2 ≤ (⟪φ, H_E φ⟫_ℂ).re := fun φ ↦ by
    have hterm_le : ∀ m : Fin N, (-(1 / 2 : ℝ) * |E (m : ℤ)|) * ‖φ‖ ^ 2 ≤
        (⟪φ, ((E m : ℂ) • (bogoliubovDiracCreateOp N ϑ m ∘ₗ
          bogoliubovDiracAnnihilateOp N ϑ (-m) -
            (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) φ⟫_ℂ).re := by
      intro m
      have hadj := adjoint_bogoliubovDiracCreateOp_gbl (N := N) hϑ_odd m
      have hcar := anticommutatorOp_bogoliubovDirac_self_gbl hN hϑ_odd hϑ_per m
      have hCA_norm : ⟪φ, (bogoliubovDiracCreateOp N ϑ m ∘ₗ
          bogoliubovDiracAnnihilateOp N ϑ (-m)) φ⟫_ℂ =
          ((‖bogoliubovDiracAnnihilateOp N ϑ (-m) φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left (bogoliubovDiracCreateOp N ϑ m),
          hadj, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      have hCA_sub : ⟪φ, (bogoliubovDiracCreateOp N ϑ m ∘ₗ
          bogoliubovDiracAnnihilateOp N ϑ (-m)) φ⟫_ℂ =
          ((‖φ‖ ^ 2 : ℝ) : ℂ) - ((‖bogoliubovDiracCreateOp N ϑ m φ‖ ^ 2 : ℝ) : ℂ) := by
        have h2 : ⟪φ, (bogoliubovDiracAnnihilateOp N ϑ (-m) ∘ₗ
            bogoliubovDiracCreateOp N ϑ m) φ⟫_ℂ =
            ((‖bogoliubovDiracCreateOp N ϑ m φ‖ ^ 2 : ℝ) : ℂ) := by
          rw [LinearMap.comp_apply, ← hadj, LinearMap.adjoint_inner_right,
            inner_self_eq_norm_sq_to_K]
          push_cast; rfl
        have hid := congr_arg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦ ⟪φ, T φ⟫_ℂ) hcar
        rw [LinearMap.add_apply, inner_add_right, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
          h2] at hid
        push_cast at hid ⊢; exact eq_sub_of_add_eq hid
      have hφ_self : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      by_cases hneg : E m < 0
      · have hval :
            ⟪φ, ((E m : ℂ) • (bogoliubovDiracCreateOp N ϑ m ∘ₗ
              bogoliubovDiracAnnihilateOp N ϑ (-m) -
                (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) φ⟫_ℂ =
            ((E m * ((1 / 2 : ℝ) * ‖φ‖ ^ 2 -
              ‖bogoliubovDiracCreateOp N ϑ m φ‖ ^ 2) : ℝ) : ℂ) := by
          rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, inner_smul_right, inner_sub_right, inner_smul_right,
            hφ_self, hCA_sub]
          push_cast; ring
        rw [hval, Complex.ofReal_re, abs_of_neg hneg]
        nlinarith [sq_nonneg ‖bogoliubovDiracCreateOp N ϑ m φ‖]
      · have hval :
            ⟪φ, ((E m : ℂ) • (bogoliubovDiracCreateOp N ϑ m ∘ₗ
              bogoliubovDiracAnnihilateOp N ϑ (-m) -
                (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) φ⟫_ℂ =
            ((E m * (‖bogoliubovDiracAnnihilateOp N ϑ (-m) φ‖ ^ 2 -
              (1 / 2 : ℝ) * ‖φ‖ ^ 2) : ℝ) : ℂ) := by
          rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, inner_smul_right, inner_sub_right, inner_smul_right,
            hφ_self, hCA_norm]
          push_cast; ring
        rw [hval, Complex.ofReal_re, abs_of_nonneg (not_lt.mp hneg)]
        nlinarith [sq_nonneg ‖bogoliubovDiracAnnihilateOp N ϑ (-m) φ‖, not_lt.mp hneg]
    dsimp only [H_E, E0]
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ hterm_le m
  refine ⟨Ω, hΩ_norm, hE_eig, hvar, fun m q ↦ ?_⟩
  exact inner_I_smul_bogoliubovMajoranaBOp_comp_fourierMajoranaAOp hN hΩ_norm hϑ_odd hϑ_per
    hσ_even hσ_per hσ_sign hmode m q

/-- **Gapped Periodic $XY$ Bogoliubov Ground State (`\eqref{HBog}`, `\eqref{Gk}` without free
parameters)**: for every $N \ge 1$ and gapped $(\gamma, h)$ on the momentum lattice
($\forall m \in \mathrm{Fin}\,N,\, D_{\gamma, h}(k_m) \ne 0$), there exists a normalized state
$\Omega \in \mathrm{QubitSpace}\,N$ that is an exact ground eigenstate of
`xyMajoranaHamiltonianPeriodic γ h` with global variational minimum energy
$-\frac{1}{2}\sum_{m=0}^{N-1} |D_{\gamma, h}(k_m)|$ and satisfies `\eqref{Gk}`:
$$\langle \Omega | i b(m) a(q) | \Omega \rangle =
\delta_{m+q \equiv 0 \pmod N} \frac{h + \cos k_m - i\gamma\sin k_m}{|D_{\gamma, h}(k_m)|}.$$ -/
theorem exists_xyBogoliubovGroundState {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ)
    (hgap : ∀ m : Fin N, xyDispersionSymbol γ h (waveNumber N m) ≠ 0) :
    let E0 : ℝ := -(1 / 2 : ℝ) *
      ∑ m : Fin N, Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m)))
    ∃ (ϑ : ℤ → ℝ) (Ω : QubitSpace N),
      (∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) = Complex.exp (-Complex.I * (ϑ m : ℂ))) ∧
      (∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) = Complex.exp (Complex.I * (ϑ m : ℂ))) ∧
      (∀ m : Fin N, xyDispersionSymbol γ h (waveNumber N m) =
        (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ) *
          Complex.exp (Complex.I * (ϑ m : ℂ))) ∧
      IsNormalizedState Ω ∧
      (∀ m : ℤ, (fourierMajoranaAOp N m + ((1 : ℝ) * Complex.I : ℂ) •
        bogoliubovMajoranaBOp N ϑ m) Ω = 0) ∧
      xyMajoranaHamiltonianPeriodic (N := N) γ h Ω = (E0 : ℂ) • Ω ∧
      (∀ φ : QubitSpace N, E0 * ‖φ‖ ^ 2 ≤
        (⟪φ, xyMajoranaHamiltonianPeriodic (N := N) γ h φ⟫_ℂ).re) ∧
      (∀ m q : ℤ,
        ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
          if (m + q) % (N : ℤ) = 0 then
            xyDispersionSymbol γ h (-waveNumber N m) /
              (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ)
          else 0) := by
  intro E0
  obtain ⟨ϑ, hϑ_odd, hϑ_per, hD⟩ := exists_bogoliubovPhase hN γ h
  let σ : ℤ → ℝ := fun _ ↦ 1
  obtain ⟨Ω, hΩ_norm, hmode⟩ :=
    exists_bogoliubovGroundState hN hϑ_odd hϑ_per (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl)
  let H_E : QubitSpace N →ₗ[ℂ] QubitSpace N := ∑ m : Fin N,
    (-(Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ)) •
      (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
        (1 / 2 : ℂ) • LinearMap.id)
  have hH_eq : xyMajoranaHamiltonianPeriodic (N := N) γ h = H_E := by
    rw [xyMajoranaHamiltonianPeriodic_eq_bogoliubov hN γ h hϑ_odd hϑ_per hD]
    simp only [H_E, neg_smul, Finset.sum_neg_distrib]
  have hE_neg : ∀ m : Fin N,
      -Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) < 0 := fun m ↦
    neg_lt_zero.mpr (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr (hgap m)))
  have hE_abs : ∀ m : Fin N,
      |-Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m)))| =
        Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) := fun m ↦ by
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hterm_eq : ∀ m : Fin N,
      ((-(Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ)) •
        (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
          (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) Ω =
      ((-(1 / 2 : ℝ) *
        Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ) • Ω := by
    intro m
    have hC : bogoliubovDiracCreateOp N ϑ m Ω = 0 := by
      have hm := hmode m
      simp only [Complex.ofReal_one, one_mul, LinearMap.add_apply, LinearMap.smul_apply] at hm
      rw [bogoliubovDiracCreateOp_apply, hm, smul_zero]
    have hcar := anticommutatorOp_bogoliubovDirac_self_gbl hN hϑ_odd hϑ_per m
    have hCA : (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m)) Ω = Ω := by
      have h0 := DFunLike.congr_fun hcar Ω
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hC,
        LinearMap.map_zero, add_zero, LinearMap.id_apply] at h0
      exact h0
    have hhalfΩ : Ω - (1 / 2 : ℂ) • Ω = (1 / 2 : ℂ) • Ω := by module
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hCA,
      hhalfΩ, smul_smul]
    congr 1; push_cast; ring
  have heig : xyMajoranaHamiltonianPeriodic (N := N) γ h Ω = (E0 : ℂ) • Ω := by
    rw [hH_eq]; dsimp only [H_E, E0]
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun m _ ↦ hterm_eq m, ← Finset.sum_smul]
    congr 1; push_cast; rw [← Finset.mul_sum]
  have hvar : ∀ φ : QubitSpace N, E0 * ‖φ‖ ^ 2 ≤
      (⟪φ, xyMajoranaHamiltonianPeriodic (N := N) γ h φ⟫_ℂ).re := fun φ ↦ by
    rw [hH_eq]
    have hterm_le : ∀ m : Fin N,
        (-(1 / 2 : ℝ) * Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m)))) *
          ‖φ‖ ^ 2 ≤
        (⟪φ, ((-(Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ)) •
          (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
            (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) φ⟫_ℂ).re := by
      intro m
      have hadj := adjoint_bogoliubovDiracCreateOp_gbl (N := N) hϑ_odd m
      have hcar := anticommutatorOp_bogoliubovDirac_self_gbl hN hϑ_odd hϑ_per m
      have hCA_sub : ⟪φ, (bogoliubovDiracCreateOp N ϑ m ∘ₗ
          bogoliubovDiracAnnihilateOp N ϑ (-m)) φ⟫_ℂ =
          ((‖φ‖ ^ 2 : ℝ) : ℂ) - ((‖bogoliubovDiracCreateOp N ϑ m φ‖ ^ 2 : ℝ) : ℂ) := by
        have h2 : ⟪φ, (bogoliubovDiracAnnihilateOp N ϑ (-m) ∘ₗ
            bogoliubovDiracCreateOp N ϑ m) φ⟫_ℂ =
            ((‖bogoliubovDiracCreateOp N ϑ m φ‖ ^ 2 : ℝ) : ℂ) := by
          rw [LinearMap.comp_apply, ← hadj, LinearMap.adjoint_inner_right,
            inner_self_eq_norm_sq_to_K]
          push_cast; rfl
        have hid := congr_arg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦ ⟪φ, T φ⟫_ℂ) hcar
        rw [LinearMap.add_apply, inner_add_right, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
          h2] at hid
        push_cast at hid ⊢; exact eq_sub_of_add_eq hid
      have hφ_self : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have hval :
          ⟪φ, ((-(Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ)) •
            (bogoliubovDiracCreateOp N ϑ m ∘ₗ bogoliubovDiracAnnihilateOp N ϑ (-m) -
              (1 / 2 : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N))) φ⟫_ℂ =
          ((-Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) *
            ((1 / 2 : ℝ) * ‖φ‖ ^ 2 - ‖bogoliubovDiracCreateOp N ϑ m φ‖ ^ 2) : ℝ) : ℂ) := by
        rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_smul_right, inner_sub_right, inner_smul_right, hφ_self, hCA_sub]
        push_cast; ring
      rw [hval, Complex.ofReal_re]
      nlinarith [Real.sqrt_nonneg (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))),
        sq_nonneg ‖bogoliubovDiracCreateOp N ϑ m φ‖]
    dsimp only [H_E, E0]
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ hterm_le m
  refine ⟨ϑ, Ω, hϑ_odd, hϑ_per, hD, hΩ_norm, hmode, heig, hvar, fun m q ↦ ?_⟩
  rw [inner_I_smul_fourierMajoranaBOp_comp_fourierMajoranaAOp_bogoliubov_pair hN hΩ_norm hϑ_odd
    hϑ_per (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) hmode m q]
  split_ifs with hmod
  · simp only [Complex.ofReal_one, one_mul]
    have hmod_ge : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
    have hmod_lt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m (by omega)
    have hm_mod : (m % (N : ℤ)).toNat < N := by omega
    let mf : Fin N := ⟨(m % (N : ℤ)).toNat, hm_mod⟩
    have hm_int : m = (mf.1 : ℤ) + (m / (N : ℤ)) * (N : ℤ) := by
      dsimp [mf]; linarith [Int.emod_add_mul_ediv m (N : ℤ), show ((m % (N : ℤ)).toNat : ℤ) =
        m % (N : ℤ) by omega]
    have hper_k : waveNumber N m =
        waveNumber N mf + ((m / (N : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_r : (m : ℝ) = ((mf : ℤ) : ℝ) + ((m / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
        exact_mod_cast hm_int
      rw [waveNumber_def, waveNumber_def, hm_r]; field_simp [hN_ne]
    have hexp_ϑ : Complex.exp (-Complex.I * (ϑ m : ℂ)) =
        Complex.exp (-Complex.I * (ϑ mf : ℂ)) := by
      have h1 : Complex.exp (Complex.I * (ϑ m : ℂ)) = Complex.exp (Complex.I * (ϑ mf : ℂ)) := by
        conv_lhs => rw [hm_int]
        exact int_periodic_shift_gbl (fun r ↦ Complex.exp (Complex.I * (ϑ r : ℂ)))
          hϑ_per (m / (N : ℤ)) (mf.1 : ℤ)
      have hinv := congr_arg Inv.inv h1
      simpa only [← Complex.exp_neg, neg_mul] using hinv
    have hcos_eq : Real.cos (waveNumber N m) = Real.cos (waveNumber N mf) := by
      rw [hper_k, Real.cos_add_int_mul_two_pi]
    have hsin_eq : Real.sin (waveNumber N m) = Real.sin (waveNumber N mf) := by
      rw [hper_k, Real.sin_add_int_mul_two_pi]
    have hD_eq : xyDispersionSymbol γ h (waveNumber N m) =
        xyDispersionSymbol γ h (waveNumber N mf) := by
      simp only [xyDispersionSymbol_def, hcos_eq, hsin_eq]
    have hD_neg : xyDispersionSymbol γ h (-waveNumber N m) =
        xyDispersionSymbol γ h (-waveNumber N mf) := by
      simp only [xyDispersionSymbol_def, Real.cos_neg, Real.sin_neg, hcos_eq, hsin_eq]
    rw [hexp_ϑ, hD_eq, hD_neg]
    exact cexp_neg_bogoliubovAngle_eq γ h (waveNumber N mf) (ϑ mf)
      (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr (hgap mf))) (hD mf)
  · rfl

end BogoliubovGroundStates

section FiniteChainAndRiemannLimits

/-- Complex momentum-space Majorana Green's symbol (`\eqref{Gk}`):
$$G_{\gamma, h}(k) = \frac{h + \cos k - i\gamma\sin k}{|D_{\gamma, h}(k)|} =
\frac{D_{\gamma, h}(-k)}{|D_{\gamma, h}(k)|}.$$ -/
noncomputable def xyMajoranaGreenSymbol (γ h k : ℝ) : ℂ :=
  xyDispersionSymbol γ h (-k) /
    (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ)

/-- Definitional expansion of `xyMajoranaGreenSymbol`. -/
lemma xyMajoranaGreenSymbol_def (γ h k : ℝ) :
    xyMajoranaGreenSymbol γ h k =
      xyDispersionSymbol γ h (-k) /
        (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) := by
  dsimp only [xyMajoranaGreenSymbol]

private lemma inv_sqrt_mul_inv_sqrt_gbl {N : ℕ} (hN : 1 ≤ N) :
    ((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) = ((1 / (N : ℝ) : ℝ) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact_mod_cast (show (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hN_pos.le])

private lemma fourier_inv_coef_sum_gbl {N : ℕ} (hN : 1 ≤ N) (l n : Fin N) :
    (∑ m : Fin N, ((1 / Real.sqrt N : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (waveNumber N m * (l.1 : ℝ))) *
        (((1 / Real.sqrt N : ℝ) : ℂ) *
          Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ)))))) =
      if n = l then 1 else 0 := by
  have hsq := inv_sqrt_mul_inv_sqrt_gbl hN
  have hfact : ∀ m : Fin N,
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (waveNumber N m * (l.1 : ℝ))) *
          (((1 / Real.sqrt N : ℝ) : ℂ) *
            Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))))) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * (((n.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) /
          (N : ℝ) * (m.1 : ℝ))) := fun m ↦ by
    rw [show ((1 / Real.sqrt N : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (waveNumber N m * (l.1 : ℝ))) *
            (((1 / Real.sqrt N : ℝ) : ℂ) *
              Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ))))) =
        (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (waveNumber N m * (l.1 : ℝ))) *
            Complex.exp (Complex.I * (waveNumber N m * (n.1 : ℝ)))) by ring,
      hsq, ← Complex.exp_add]
    congr 2; rw [waveNumber_def]; push_cast; ring
  simp_rw [hfact, ← Finset.mul_sum, rootOfUnity_sum_gbl hN ((n.1 : ℤ) - (l.1 : ℤ))]
  have hmod_iff : ((n.1 : ℤ) - (l.1 : ℤ)) % (N : ℤ) = 0 ↔ n = l := by
    refine ⟨fun h0 ↦ Fin.ext ?_, fun h ↦ by subst h; simp⟩
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h0
    have hn : n.1 < N := n.isLt
    have hl : l.1 < N := l.isLt
    have ht0 : t = 0 := by nlinarith
    subst ht0; omega
  simp only [hmod_iff]; split_ifs
  · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hN_ne]
  · simp

/-- Discrete inverse Fourier transform for $a_l$ on `QubitSpace N` ($N \ge 1$):
$$a_l = \frac{1}{\sqrt{N}} \sum_{m=0}^{N-1} e^{-i k_m l}\, a(m).$$ -/
theorem majoranaAOp_eq_fourier_sum {N : ℕ} (hN : 1 ≤ N) (l : Fin N) :
    majoranaAOp l =
      ((1 / Real.sqrt N : ℝ) : ℂ) •
        ∑ m : Fin N, Complex.exp (-Complex.I * (waveNumber N m * (l.1 : ℝ))) •
          fourierMajoranaAOp N m := by
  simp_rw [fourierMajoranaAOp_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; symm
  refine (Finset.sum_eq_single l (fun n _ hnl ↦ ?_)
    (fun hl ↦ (hl (Finset.mem_univ l)).elim)).trans ?_
  · rw [← Finset.sum_smul, fourier_inv_coef_sum_gbl hN l n]; simp only [hnl, ↓reduceIte, zero_smul]
  · rw [← Finset.sum_smul, fourier_inv_coef_sum_gbl hN l l]; simp only [↓reduceIte, one_smul]

/-- Discrete inverse Fourier transform for $b_l$ on `QubitSpace N` ($N \ge 1$):
$$b_l = \frac{1}{\sqrt{N}} \sum_{m=0}^{N-1} e^{-i k_m l}\, b(m).$$ -/
theorem majoranaBOp_eq_fourier_sum {N : ℕ} (hN : 1 ≤ N) (l : Fin N) :
    majoranaBOp l =
      ((1 / Real.sqrt N : ℝ) : ℂ) •
        ∑ m : Fin N, Complex.exp (-Complex.I * (waveNumber N m * (l.1 : ℝ))) •
          fourierMajoranaBOp N m := by
  simp_rw [fourierMajoranaBOp_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; symm
  refine (Finset.sum_eq_single l (fun n _ hnl ↦ ?_)
    (fun hl ↦ (hl (Finset.mem_univ l)).elim)).trans ?_
  · rw [← Finset.sum_smul, fourier_inv_coef_sum_gbl hN l n]; simp only [hnl, ↓reduceIte, zero_smul]
  · rw [← Finset.sum_smul, fourier_inv_coef_sum_gbl hN l l]; simp only [↓reduceIte, one_smul]

/-- **Finite-$N$ Bogoliubov Majorana Bilinear Sum (`\eqref{GnF}`)**: for any $N \ge 1$ and state
$\Omega$ satisfying $\langle \Omega | i b(m) a(q) | \Omega \rangle = \delta_{m+q \equiv 0 \pmod N}
f(k_m)$,
$$\langle \Omega | i b_i a_j | \Omega \rangle =
\frac{1}{N} \sum_{m=0}^{N-1} e^{i k_m (j - i)}\, f(k_m).$$ -/
theorem inner_I_smul_majoranaBOp_comp_majoranaAOp_of_bogoliubov {N : ℕ} (hN : 1 ≤ N)
    {Ω : QubitSpace N} {f : ℝ → ℂ}
    (hf : ∀ m q : ℤ,
      ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then f (waveNumber N m) else 0)
    (i j : Fin N) :
    ⟪Ω, (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) Ω⟫_ℂ =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin N, Complex.exp (Complex.I * (waveNumber N m * ((j.1 : ℤ) - (i.1 : ℤ) : ℝ))) *
          f (waveNumber N m) := by
  have hsq := inv_sqrt_mul_inv_sqrt_gbl hN
  rw [majoranaBOp_eq_fourier_sum hN i, majoranaAOp_eq_fourier_sum hN j, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, smul_smul, mul_assoc, hsq, LinearMap.smul_apply,
    inner_smul_right, mul_assoc, mul_left_comm Complex.I ((1 / (N : ℝ) : ℝ) : ℂ),
    ← inner_smul_right, LinearMap.comp_apply, LinearMap.sum_apply, Finset.smul_sum, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.sum_apply, map_sum, Finset.smul_sum, Finset.smul_sum,
    inner_sum]
  have hterm : ∀ q : Fin N,
      ⟪Ω, Complex.I • (Complex.exp (-Complex.I * (waveNumber N m * (i.1 : ℝ))) •
        fourierMajoranaBOp N m
          ((Complex.exp (-Complex.I * (waveNumber N q * (j.1 : ℝ))) •
            fourierMajoranaAOp N q) Ω))⟫_ℂ =
      Complex.exp (-Complex.I * (waveNumber N m * (i.1 : ℝ))) *
        Complex.exp (-Complex.I * (waveNumber N q * (j.1 : ℝ))) *
          ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ := fun q ↦ by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.map_smul, inner_smul_right]
    ring
  simp_rw [hterm, hf]
  let q0 : Fin N := ⟨(N - m.1) % N, Nat.mod_lt _ (by omega)⟩
  have hq0 : ∀ q : Fin N, ((m.1 : ℤ) + (q.1 : ℤ)) % (N : ℤ) = 0 ↔ q = q0 := fun q ↦ by
    refine ⟨fun hmod ↦ Fin.ext ?_, fun heq ↦ ?_⟩
    · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
      have hm_lt : m.1 < N := m.isLt
      have hq_lt : q.1 < N := q.isLt
      have ht_ge : 0 ≤ t := by nlinarith
      have ht_le : t ≤ 1 := by nlinarith
      have ht0 : t = 0 ∨ t = 1 := by omega
      dsimp [q0]
      rcases ht0 with rfl | rfl
      · have hm0 : m.1 = 0 := by omega
        have hq0' : q.1 = 0 := by omega
        simp [hm0, hq0']
      · have hm0 : m.1 ≠ 0 := by omega
        have hmod : (N - m.1) % N = N - m.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    · subst heq
      by_cases hm0 : m.1 = 0
      · simp [q0, hm0]
      · have hm_lt : m.1 < N := m.isLt
        have hval : q0.1 = N - m.1 := by dsimp [q0]; exact Nat.mod_eq_of_lt (by omega)
        rw [hval, Nat.cast_sub hm_lt.le, add_sub_cancel, Int.emod_self]
  rw [Finset.sum_eq_single q0]
  · simp only [(hq0 q0).mpr rfl, ↓reduceIte]
    have hq_exp : Complex.exp (-Complex.I * (waveNumber N q0 * (j.1 : ℝ))) =
        Complex.exp (Complex.I * (waveNumber N m * (j.1 : ℝ))) := by
      have hm_q : (q0.1 : ℤ) = -(m.1 : ℤ) + (if m.1 = 0 then (0 : ℤ) else 1) * (N : ℤ) := by
        by_cases hm0 : m.1 = 0
        · simp [q0, hm0]
        · have hm_lt : m.1 < N := m.isLt
          have hval : q0.1 = N - m.1 := by dsimp [q0]; exact Nat.mod_eq_of_lt (by omega)
          rw [hval, Nat.cast_sub hm_lt.le]; simp only [hm0, ↓reduceIte]; ring
      have harg : -Complex.I * (waveNumber N q0 * (j.1 : ℝ)) =
          Complex.I * (waveNumber N m * (j.1 : ℝ)) +
            (-(if m.1 = 0 then (0 : ℤ) else 1) * (j.1 : ℤ) : ℤ) *
              (2 * Real.pi * Complex.I) := by
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [waveNumber_def, waveNumber_def, hm_q]
        by_cases hm0 : m.1 = 0 <;>
          · simp only [hm0, ↓reduceIte]; push_cast; field_simp [hN_ne]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hq_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · intro q _ hne
    have hmod_ne : ((m.1 : ℤ) + (q.1 : ℤ)) % (N : ℤ) ≠ 0 := fun h ↦ hne ((hq0 q).mp h)
    simp only [hmod_ne, ↓reduceIte, mul_zero]
  · intro hq; exact (hq (Finset.mem_univ q0)).elim

/-- **Finite-$N$ Induced Magnetization Sum (`\eqref{mzUni}`)**: on the gapped Bogoliubov ground
state $\Omega$ from `exists_xyBogoliubovGroundState`,
$$\langle \Omega | \sigma_l^z | \Omega \rangle =
\frac{1}{N} \sum_{m=0}^{N-1} \frac{h + \cos k_m}{\sqrt{(h + \cos k_m)^2 + \gamma^2 \sin^2 k_m}}$$
for every site $l \in \mathrm{Fin}\,N$, and the same formula holds for the chain average
$m_z = \frac{1}{N} \langle \Omega | \sum_{l} \sigma_l^z | \Omega \rangle$. -/
theorem inner_pauliZOp_of_xyBogoliubov {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ) {Ω : QubitSpace N}
    (hf : ∀ m q : ℤ,
      ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then xyMajoranaGreenSymbol γ h (waveNumber N m) else 0)
    (l : Fin N) :
    ⟪Ω, pauliZOp l Ω⟫_ℂ =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin N,
          (((h + Real.cos (waveNumber N m)) /
            Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ) := by
  rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp l,
    inner_I_smul_majoranaBOp_comp_majoranaAOp_of_bogoliubov hN hf l l]
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    xyMajoranaGreenSymbol_def, xyDispersionSymbol_def, Real.cos_neg, Real.sin_neg]
  congr 1
  have him_zero :
      (∑ m : Fin N, Complex.I *
        ((γ * (-Real.sin (waveNumber N m)) /
          Real.sqrt (Complex.normSq (↑(h + Real.cos (waveNumber N m)) +
            Complex.I * ↑(γ * Real.sin (waveNumber N m)))) : ℝ) : ℂ)) = 0 := by
    let g : Fin N → ℂ := fun m ↦ Complex.I *
      ((γ * (-Real.sin (waveNumber N m)) /
        Real.sqrt (Complex.normSq (↑(h + Real.cos (waveNumber N m)) +
          Complex.I * ↑(γ * Real.sin (waveNumber N m)))) : ℝ) : ℂ)
    let invM : Fin N → Fin N := fun m ↦ ⟨(N - m.1) % N, Nat.mod_lt _ (by omega)⟩
    have hinv_inv : ∀ m : Fin N, invM (invM m) = m := fun m ↦ Fin.ext <| by
      dsimp [invM]; by_cases hm0 : m.1 = 0
      · simp [hm0]
      · have hmod1 : (N - m.1) % N = N - m.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1, show N - (N - m.1) = m.1 by omega, Nat.mod_eq_of_lt m.isLt]
    have hg_neg : ∀ m : Fin N, g (invM m) = -g m := fun m ↦ by
      have hm_per : waveNumber N (invM m) =
          -waveNumber N m + (if m.1 = 0 then (0 : ℝ) else 2 * Real.pi) := by
        by_cases hm0 : m.1 = 0
        · simp [invM, hm0, waveNumber_def]
        · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmod1 : (N - m.1) % N = N - m.1 := Nat.mod_eq_of_lt (by omega)
          simp only [invM, hm0, ↓reduceIte, hmod1, waveNumber_def]
          push_cast; field_simp [hN_ne]; rw [Nat.cast_sub m.isLt.le]; ring
      have hcos : Real.cos (waveNumber N (invM m)) = Real.cos (waveNumber N m) := by
        rw [hm_per]; by_cases hm0 : m.1 = 0 <;> simp [hm0]
      have hsin : Real.sin (waveNumber N (invM m)) = -Real.sin (waveNumber N m) := by
        rw [hm_per]; by_cases hm0 : m.1 = 0 <;> simp [hm0]
      have hnsq : Complex.normSq (↑(h + Real.cos (waveNumber N (invM m))) +
            Complex.I * ↑(γ * Real.sin (waveNumber N (invM m)))) =
          Complex.normSq (↑(h + Real.cos (waveNumber N m)) +
            Complex.I * ↑(γ * Real.sin (waveNumber N m))) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          hcos, hsin]
        ring
      dsimp only [g]; rw [hnsq, hsin]; push_cast; ring
    have hsum_inv : ∑ m : Fin N, g m = ∑ m : Fin N, g (invM m) :=
      (Equiv.sum_comp (Equiv.ofBijective invM ⟨fun a b h ↦ by
        have := congr_arg invM h; rwa [hinv_inv, hinv_inv] at this,
        fun b ↦ ⟨invM b, hinv_inv b⟩⟩) g).symm
    have hsum_neg : ∑ m : Fin N, g m = -∑ m : Fin N, g m := by
      conv_lhs => rw [hsum_inv]
      simp_rw [hg_neg, Finset.sum_neg_distrib]
    exact smul_right_injective _ (two_ne_zero (α := ℂ))
      (by linear_combination hsum_neg : (2 : ℂ) • ∑ m : Fin N, g m = (2 : ℂ) • 0)
  have hsplit : (∑ m : Fin N, (↑(h + Real.cos (waveNumber N m)) +
        Complex.I * ↑(γ * -Real.sin (waveNumber N m))) /
      ↑√(Complex.normSq (↑(h + Real.cos (waveNumber N m)) +
        Complex.I * ↑(γ * Real.sin (waveNumber N m))))) =
      (∑ m : Fin N, (((h + Real.cos (waveNumber N m)) /
        Real.sqrt (Complex.normSq (↑(h + Real.cos (waveNumber N m)) +
          Complex.I * ↑(γ * Real.sin (waveNumber N m)))) : ℝ) : ℂ)) +
      (∑ m : Fin N, Complex.I *
        ((γ * (-Real.sin (waveNumber N m)) /
          Real.sqrt (Complex.normSq (↑(h + Real.cos (waveNumber N m)) +
            Complex.I * ↑(γ * Real.sin (waveNumber N m)))) : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring
  rw [hsplit, him_zero, add_zero]

/-- **Finite-$N$ Chain-Averaged Induced Magnetization (`\eqref{mzUni}`)**:
$\frac{1}{N} \langle \Omega | \sum_{l=0}^{N-1} \sigma_l^z | \Omega \rangle =
\frac{1}{N} \sum_{m=0}^{N-1} \frac{h + \cos k_m}{|D_{\gamma, h}(k_m)|}$. -/
theorem inner_sum_pauliZOp_div_of_xyBogoliubov {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ) {Ω : QubitSpace N}
    (hf : ∀ m q : ℤ,
      ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then xyMajoranaGreenSymbol γ h (waveNumber N m) else 0) :
    ⟪Ω, (∑ l : Fin N, pauliZOp l) Ω⟫_ℂ / (N : ℂ) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin N,
          (((h + Real.cos (waveNumber N m)) /
            Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [LinearMap.sum_apply, inner_sum]
  simp_rw [inner_pauliZOp_of_xyBogoliubov hN γ h hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv,
    mul_assoc, mul_left_comm, mul_inv_cancel₀ hNc, mul_one]

/-- **Finite-$N$ Superconductivity Parameter (`\eqref{OscUni}`)**: for nearest neighbors
$l, l+1 \in \mathrm{Fin}\,N$ on the gapped Bogoliubov ground state $\Omega$,
$$\langle \Omega | (c_l^\dagger c_{l+1}^\dagger + \mathrm{h.c.}) | \Omega \rangle =
\frac{\gamma}{N} \sum_{m=0}^{N-1} \frac{\sin^2 k_m}{|D_{\gamma, h}(k_m)|}.$$ -/
theorem inner_diracSuperconductivityOp_of_xyBogoliubov {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ)
    {Ω : QubitSpace N} (hf : ∀ m q : ℤ,
      ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then xyMajoranaGreenSymbol γ h (waveNumber N m) else 0)
    (l : Fin N) (hl : l.1 + 1 < N) :
    let l1 : Fin N := ⟨l.1 + 1, hl⟩
    ⟪Ω, diracSuperconductivityOp l l1 Ω⟫_ℂ =
      ((γ / (N : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin N,
          ((Real.sin (waveNumber N m) ^ 2 /
            Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ) := by
  intro l1
  have hne : l ≠ l1 := Fin.ne_of_val_ne (by dsimp [l1]; omega)
  have hrewrite : diracSuperconductivityOp l l1 =
      (1 / 2 : ℂ) • (Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l1) -
        Complex.I • (majoranaBOp l1 ∘ₗ majoranaAOp l)) := by
    rw [diracSuperconductivityOp_eq_majorana hne, majoranaAOp_comp_majoranaBOp l l1]
    ext ψ x
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.neg_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  rw [hrewrite, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right,
    inner_I_smul_majoranaBOp_comp_majoranaAOp_of_bogoliubov hN hf l l1,
    inner_I_smul_majoranaBOp_comp_majoranaAOp_of_bogoliubov hN hf l1 l]
  have heq_sub : ((l1.1 : ℤ) - (l.1 : ℤ) : ℝ) = 1 := by dsimp [l1]; push_cast; ring
  have heq_sub' : ((l.1 : ℤ) - (l1.1 : ℤ) : ℝ) = -1 := by dsimp [l1]; push_cast; ring
  simp_rw [heq_sub, heq_sub', Complex.ofReal_neg, Complex.ofReal_one]
  have hcombine :
      (1 / 2 : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
          ∑ m : Fin N, Complex.exp (Complex.I * (waveNumber N m * 1)) *
            xyMajoranaGreenSymbol γ h (waveNumber N m) -
        ((1 / (N : ℝ) : ℝ) : ℂ) *
          ∑ m : Fin N, Complex.exp (Complex.I * (waveNumber N m * -1)) *
            xyMajoranaGreenSymbol γ h (waveNumber N m)) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin N, Complex.I * (Real.sin (waveNumber N m) : ℂ) *
          xyMajoranaGreenSymbol γ h (waveNumber N m) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm (1 / 2 : ℂ)]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp_diff :
        Complex.exp (Complex.I * (waveNumber N m * 1)) -
          Complex.exp (Complex.I * (waveNumber N m * -1)) =
        2 * Complex.I * Real.sin (waveNumber N m) := by
      have h1 : Complex.I * ((waveNumber N m : ℂ) * 1) =
          (waveNumber N m : ℂ) * Complex.I := by ring
      have h2 : Complex.I * ((waveNumber N m : ℂ) * -1) =
          (-(waveNumber N m : ℂ)) * Complex.I := by ring
      push_cast
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [← sub_mul, hexp_diff]; ring
  rw [hcombine]
  have hsplit :
      (∑ m : Fin N, Complex.I * (Real.sin (waveNumber N m) : ℂ) *
        xyMajoranaGreenSymbol γ h (waveNumber N m)) =
      (∑ m : Fin N, Complex.I *
        ((Real.sin (waveNumber N m) * (h + Real.cos (waveNumber N m)) /
          Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ)) +
      (∑ m : Fin N, (γ : ℂ) *
        ((Real.sin (waveNumber N m) ^ 2 /
          Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [xyMajoranaGreenSymbol_def]
    nth_rw 1 [xyDispersionSymbol_def]
    rw [Real.cos_neg, Real.sin_neg]
    set s : ℝ := Real.sin (waveNumber N m)
    set c : ℝ := Real.cos (waveNumber N m)
    set r : ℝ := Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m)))
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_neg]
    linear_combination -((s : ℂ) ^ 2 * (γ : ℂ) / (r : ℂ)) * Complex.I_sq
  have hodd_zero :
      (∑ m : Fin N, Complex.I *
        ((Real.sin (waveNumber N m) * (h + Real.cos (waveNumber N m)) /
          Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ)) = 0 := by
    let g : Fin N → ℂ := fun m ↦ Complex.I *
      ((Real.sin (waveNumber N m) * (h + Real.cos (waveNumber N m)) /
        Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℝ) : ℂ)
    let invM : Fin N → Fin N := fun m ↦ ⟨(N - m.1) % N, Nat.mod_lt _ (by omega)⟩
    have hinv_inv : ∀ m : Fin N, invM (invM m) = m := fun m ↦ Fin.ext <| by
      dsimp [invM]; by_cases hm0 : m.1 = 0
      · simp [hm0]
      · have hmod1 : (N - m.1) % N = N - m.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1, show N - (N - m.1) = m.1 by omega, Nat.mod_eq_of_lt m.isLt]
    have hg_neg : ∀ m : Fin N, g (invM m) = -g m := fun m ↦ by
      have hm_per : waveNumber N (invM m) =
          -waveNumber N m + (if m.1 = 0 then (0 : ℝ) else 2 * Real.pi) := by
        by_cases hm0 : m.1 = 0
        · simp [invM, hm0, waveNumber_def]
        · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmod1 : (N - m.1) % N = N - m.1 := Nat.mod_eq_of_lt (by omega)
          simp only [invM, hm0, ↓reduceIte, hmod1, waveNumber_def]
          push_cast; field_simp [hN_ne]; rw [Nat.cast_sub m.isLt.le]; ring
      have hcos : Real.cos (waveNumber N (invM m)) = Real.cos (waveNumber N m) := by
        rw [hm_per]; by_cases hm0 : m.1 = 0 <;> simp [hm0]
      have hsin : Real.sin (waveNumber N (invM m)) = -Real.sin (waveNumber N m) := by
        rw [hm_per]; by_cases hm0 : m.1 = 0 <;> simp [hm0]
      have hnsq : Complex.normSq (xyDispersionSymbol γ h (waveNumber N (invM m))) =
          Complex.normSq (xyDispersionSymbol γ h (waveNumber N m)) := by
        simp only [normSq_xyDispersionSymbol, hcos, hsin]; ring
      dsimp only [g]; rw [hnsq, hsin, hcos]; push_cast; ring
    have hsum_inv : ∑ m : Fin N, g m = ∑ m : Fin N, g (invM m) :=
      (Equiv.sum_comp (Equiv.ofBijective invM ⟨fun a b h ↦ by
        have := congr_arg invM h; rwa [hinv_inv, hinv_inv] at this,
        fun b ↦ ⟨invM b, hinv_inv b⟩⟩) g).symm
    have hsum_neg : ∑ m : Fin N, g m = -∑ m : Fin N, g m := by
      conv_lhs => rw [hsum_inv]
      simp_rw [hg_neg, Finset.sum_neg_distrib]
    exact smul_right_injective _ (two_ne_zero (α := ℂ))
      (by linear_combination hsum_neg : (2 : ℂ) • ∑ m : Fin N, g m = (2 : ℂ) • 0)
  rw [hsplit, hodd_zero, zero_add, ← Finset.mul_sum]
  push_cast; ring

/-- **Periodic Riemann-Sum Convergence Theorem**: for any continuous $2\pi$-periodic symbol
$f : \mathbb{R} \to \mathbb{C}$, the discrete Brillouin-zone average converges to the continuum
Fourier integral:
$$\lim_{N \to \infty} \frac{1}{N} \sum_{m=0}^{N-1} f\Bigl(\frac{2\pi m}{N}\Bigr) =
\frac{1}{2\pi} \int_{-\pi}^{\pi} f(k)\,dk.$$ -/
theorem tendsto_periodic_riemannSum {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Filter.Tendsto (fun N : ℕ ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, f (waveNumber N m))
      Filter.atTop (nhds (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi, f k)) := by
  have hint_shift : ∫ k in (-Real.pi)..Real.pi, f k = ∫ k in (0 : ℝ)..2 * Real.pi, f k := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hf_per.intervalIntegral_add_eq 0 (-Real.pi)).symm
  rw [hint_shift, Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hN₀_pos : 1 ≤ N₀ := by
    by_contra h0; push Not at h0
    have hN₀_zero : N₀ = 0 := by omega
    subst hN₀_zero
    have : 0 < 2 * Real.pi / δ := div_pos (by positivity) hδ_pos
    linarith
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_pos.trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hstep_lt : 2 * Real.pi / (N : ℝ) < δ := by
    have hlt : 2 * Real.pi / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    exact (div_lt_iff₀ hN_pos).mpr (mul_comm (N : ℝ) δ ▸ (div_lt_iff₀ hδ_pos).mp hlt)
  let a : ℕ → ℝ := fun m ↦ 2 * Real.pi * (m : ℝ) / (N : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 2 * Real.pi := by dsimp [a]; field_simp [hN_ne]
  have ha_mono : ∀ m : ℕ, a m ≤ a (m + 1) := fun m ↦ by
    dsimp [a]; refine div_le_div_of_nonneg_right ?_ hN_pos.le
    push_cast; nlinarith [Real.pi_pos]
  have hsum_int : ∫ k in (0 : ℝ)..2 * Real.pi, f k =
      ∑ m ∈ Finset.range N, ∫ k in (a m)..(a (m + 1)), f k := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals (fun m _ ↦
      hf_cont.intervalIntegrable _ _)).symm
  have hriem_int :
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, f (waveNumber N m) =
        ∑ m ∈ Finset.range N, ∫ k in (a m)..(a (m + 1)), f (a m) := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ f (waveNumber N m)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have hdiff : a (m + 1) - a m = 2 * Real.pi / (N : ℝ) := by
      dsimp [a]; push_cast; field_simp [hN_ne]; ring
    have hwn : waveNumber N (m : ℤ) = a m := by simp [waveNumber_def, a]
    rw [hdiff, hwn]
  have hdiff_eq :
      ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, f (waveNumber N m) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (0 : ℝ)..2 * Real.pi, f k =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range N, ∫ k in (a m)..(a (m + 1)), (f (a m) - f k) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hscale : ((1 / (N : ℝ) : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hpi_ne]
    rw [hscale, mul_assoc, hriem_int, hsum_int, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _)]
  rw [dist_eq_norm, hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_norm :
      ‖∑ m ∈ Finset.range N, ∫ k in (a m)..(a (m + 1)), (f (a m) - f k)‖ ≤
        (ε / 2) * (2 * Real.pi) := by
    calc ‖∑ m ∈ Finset.range N, ∫ k in (a m)..(a (m + 1)), (f (a m) - f k)‖
        ≤ ∑ m ∈ Finset.range N, ‖∫ k in (a m)..(a (m + 1)), (f (a m) - f k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range N, (ε / 2) * |a (m + 1) - a m| := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmN : m < N := Finset.mem_range.mp hm
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun k hk ↦ ?_
          rw [Set.uIoc_of_le (ha_mono m)] at hk
          have ha_mem : a m ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by positivity, by
            dsimp [a]; rw [div_le_iff₀ hN_pos]
            nlinarith [Real.pi_pos, show (m : ℝ) ≤ N by exact_mod_cast hmN.le]⟩
          have hk_mem : k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            have ha0m : 0 ≤ a m := by dsimp [a]; positivity
            have ham1 : a (m + 1) ≤ 2 * Real.pi := by
              dsimp [a]; rw [div_le_iff₀ hN_pos]
              nlinarith [Real.pi_pos, show ((m + 1 : ℕ) : ℝ) ≤ N by exact_mod_cast hmN]
            exact ⟨ha0m.trans hk.1.le, hk.2.trans ham1⟩
          have hdist : dist (a m) k < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk.1.le), neg_sub]
            have hdiff : a (m + 1) - a m = 2 * Real.pi / (N : ℝ) := by
              dsimp [a]; push_cast; field_simp [hN_ne]; ring
            linarith [hk.2]
          rw [← dist_eq_norm]; exact le_of_lt (hδ (a m) ha_mem k hk_mem hdist)
      _ = (ε / 2) * (2 * Real.pi) := by
          have hterm : ∀ m : ℕ, (ε / 2) * |a (m + 1) - a m| =
              (ε / 2) * (2 * Real.pi / (N : ℝ)) := fun m ↦ by
            have hdiff : a (m + 1) - a m = 2 * Real.pi / (N : ℝ) := by
              dsimp [a]; push_cast; field_simp [hN_ne]; ring
            rw [hdiff, abs_of_pos (div_pos (by positivity) hN_pos)]
          simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_ne]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc (1 / (2 * Real.pi)) * ‖∑ m ∈ Finset.range N, ∫ k in (a m)..(a (m + 1)), (f (a m) - f k)‖
      ≤ (1 / (2 * Real.pi)) * ((ε / 2) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = ε / 2 := by field_simp [hpi_pos.ne']
    _ < ε := half_lt_self hε

end FiniteChainAndRiemannLimits

end Papers.arxiv_2607_29615
