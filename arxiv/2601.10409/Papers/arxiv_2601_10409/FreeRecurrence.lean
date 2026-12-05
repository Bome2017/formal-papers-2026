module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2601_10409.UnitaryRecurrence
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Recurrence Bounds for Non-Interacting Multiparticle Quantum Systems

This module formalizes the multiparticle free-evolution recurrence bounds from the "Symmetric
Hamiltonians" paragraph of the main text (`PRL_main.tex:465-473`) and Section III of the
Supplemental Material ("Upper bound on recurrence for non-interactive dynamics",
`PRL_supplement.tex:135-159`) of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on
recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`), under standard Lean axioms:

1. **Eigenbasis multiparticle dynamics, canonical diamond-norm bounds, and reachable torus**:
   basis indexing `multiParticleEquiv d n : (Fin n → Fin d) ≃ Fin (d ^ n)`, non-interacting
   eigenvalues `nonInteractingEigenvalues` (`∑_{j=1}^n λ_{k_j}`), tensor-power phase action
   `tensorPowerPhase`, reachable state torus `freeStateTorus`, canonical Kitaev–Watrous
   `channelDiamondNorm` and `QuantumChannelSpace` tensor-power bounds
   (`pureTraceDist_tensorPowerPhase_le_half_tensorPower_channelDiamondNorm`,
   `channelDiamondNorm_tensorPower_le`, `dist_unitaryChannelOfMatrix_tensorPower_le`,
   `pureTraceDist_tensorPowerPhase_le_half_mul_channelDiamondNorm`) bridged to the variational
   formulas (`pureTraceDist_tensorPowerPhase_le_half_tensorPower_diamondDist`,
   `unitaryDiamondDist_tensorPowerPhase_le`,
   `pureTraceDist_tensorPowerPhase_le_half_mul_unitaryDiamondDist`,
   `pureTraceDist_tensorPowerPhase_le_mul_unitaryProjDist`), packing-number bounds
   (`packingNumber_freeStateTorus_le_ceil`, `packingNumber_freeStateTorus_le`), and the eigenbasis
   free recurrence bound `free_recTime_le`.
2. **Genuine tensor-sum non-interacting Hamiltonian matrix and multipartite bridges**: the
   `n`-qudit matrix sum `nonInteractingHamiltonian H n`
   (`H_n = ∑_{j=1}^n I^{⊗ j} ⊗ H ⊗ I^{⊗ (n - 1 - j)}`, )
   bridged to `Matrix.multiKroneckerSum` via
   `nonInteractingHamiltonian_eq_reindex_multiKroneckerSum`, Hermiticity
   `isHermitian_nonInteractingHamiltonian`, `n`-fold tensor-power matrices `tensorPowerMatrix`
   (`U^{⊗ n}`) bridged to `Matrix.kroneckerPower` and `Matrix.piKronecker` via
   `tensorPowerMatrix_eq_reindex_kroneckerPower` and `tensorPowerMatrix_eq_reindex_piKronecker`
   with functoriality (`tensorPowerMatrix_mul`, `tensorPowerMatrix_one`,
   `tensorPowerMatrix_conjTranspose`), spectral diagonalization
   `star_tensorPowerMatrix_mul_nonInteractingHamiltonian_mul`, unitary conjugacy of
   `evolvePureState (nonInteractingHamiltonian H n)` to `eigenEvolvePureState`, tensor-power
   propagator factorization `evolveVec_nonInteractingHamiltonian_eq_tensorPower`
   (`e^{-it H_n} = (e^{-it H})^{⊗ n}`), and the general-`H` bound `free_state_recTime_le`.

## Source correspondence

*  (`PRL_main.tex:467`): `nonInteractingHamiltonian`,
  `nonInteractingHamiltonian_eq_reindex_multiKroneckerSum`,
  `isHermitian_nonInteractingHamiltonian`, `nonInteractingEigenvalues`,
  `star_tensorPowerMatrix_mul_nonInteractingHamiltonian_mul`
* `PRL_supplement.tex:139` (`\exp(-it H_n) = \exp(-it H)^{\otimes n}`):
  `tensorPowerMatrix`, `tensorPowerMatrix_eq_reindex_kroneckerPower`,
  `tensorPowerMatrix_eq_reindex_piKronecker`, `evolveVec_nonInteractingHamiltonian_eq_tensorPower`
* `PRL_supplement.tex:146-159` (`\mathbb{T}_{\psi_0}^{free}`, tensor-power diamond bounds):
  `freeStateTorus`, `pureTraceDist_tensorPowerPhase_le_half_tensorPower_channelDiamondNorm`,
  `channelDiamondNorm_tensorPower_le`, `dist_unitaryChannelOfMatrix_tensorPower_le`,
  `pureTraceDist_tensorPowerPhase_le_half_mul_channelDiamondNorm`,
  `pureTraceDist_tensorPowerPhase_le_half_tensorPower_diamondDist`,
  `unitaryDiamondDist_tensorPowerPhase_le`,
  `pureTraceDist_tensorPowerPhase_le_half_mul_unitaryDiamondDist`,
  `pureTraceDist_tensorPowerPhase_le_mul_unitaryProjDist`
*  and  (`PRL_main.tex:471`,
  `PRL_supplement.tex:142, 158`): `packingNumber_freeStateTorus_le_ceil`,
  `packingNumber_freeStateTorus_le`, `free_recTime_le`, `free_state_recTime_le`

## Formalization notes

* The tensor-power diamond-norm bounds are stated directly on canonical CPTP unitary channels
  `unitaryChannelOfMatrix` using `channelDiamondNorm` (and `dist` in `QuantumChannelSpace`) via
  `channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist`, while retaining the variational
  `unitaryDiamondDist` statements.
* `nonInteractingHamiltonian H n` and `tensorPowerMatrix U n` are explicitly bridged via
  `multiParticleEquiv d n` reindexing to the canonical multipartite operators
  `Matrix.multiKroneckerSum` (`PaperLib.InformationTheory.QuantumEntropy.Multipartite`),
  `Matrix.kroneckerPower` (`TauCeti.LinearAlgebra.Matrix.Kronecker.Power`), and
  `Matrix.piKronecker` (`PaperLib.InformationTheory.QuantumEntropy.Multipartite`).
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

/-! ### 1. Eigenbasis Non-Interacting Multiparticle Evolution and Free State Torus -/

section EigenbasisFreeRecurrence

/-- Explicit bijection between `n`-particle computational basis indices `Fin n → Fin d` and
`Fin (d ^ n)`. -/
noncomputable def multiParticleEquiv (d n : ℕ) : (Fin n → Fin d) ≃ Fin (d ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Eigenvalues `∑_{j=1}^n λ_{k_j}` of the non-interacting `n`-particle Hamiltonian `H_n`
(, `PRL_main.tex:467`) in the tensor-product eigenbasis. -/
noncomputable def nonInteractingEigenvalues {d n : ℕ} (lam : Fin d → ℝ) (K : Fin (d ^ n)) : ℝ :=
  ∑ j : Fin n, lam (((multiParticleEquiv d n).symm K) j)

theorem nonInteractingEigenvalues_def {d n : ℕ} (lam : Fin d → ℝ) (K : Fin (d ^ n)) :
    nonInteractingEigenvalues lam K = ∑ j : Fin n, lam (((multiParticleEquiv d n).symm K) j) := by
  rfl

/-- Tensor-power phase `∑_{j=1}^n u_{k_j}` on `Fin (d ^ n)` induced by a single-particle phase
vector `u : Fin d → ℝ` representing `U^{⊗ n}`. -/
noncomputable def tensorPowerPhase {d n : ℕ} (u : Fin d → ℝ) (K : Fin (d ^ n)) : ℝ :=
  ∑ j : Fin n, u (((multiParticleEquiv d n).symm K) j)

theorem tensorPowerPhase_def {d n : ℕ} (u : Fin d → ℝ) (K : Fin (d ^ n)) :
    tensorPowerPhase u K = ∑ j : Fin n, u (((multiParticleEquiv d n).symm K) j) := by rfl

@[simp]
theorem tensorPowerPhase_zero (d n : ℕ) (K : Fin (d ^ n)) :
    tensorPowerPhase (0 : Fin d → ℝ) K = 0 := by simp [tensorPowerPhase]

private lemma toLp_mul_exp_tensorPowerPhase_eq {d n : ℕ} (u : Fin d → ℝ)
    (Ψ : EuclideanSpace ℂ (Fin (d ^ n))) :
    (WithLp.toLp 2 fun K ↦ Ψ K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))) =
      unitaryPhaseAct (tensorPowerPhase u) Ψ := by
  ext K; simp [unitaryPhaseAct_apply, mul_comm]

private lemma exp_I_mul_star_exp_I' (a b : ℝ) :
    Complex.exp (Complex.I * (b : ℂ)) * star (Complex.exp (Complex.I * (a : ℂ))) =
      Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1; simp; ring

/-- The reachable torus `𝕋_{Ψ₀}^{free}` of `n`-particle pure states obtainable from `Ψ₀` by
applying diagonal tensor-power unitaries `U^{⊗ n}` (`PRL_supplement.tex:146-148`). -/
def freeStateTorus {d n : ℕ} (Ψ₀ : PureState (d ^ n)) : Set (PureState (d ^ n)) :=
  { Ψ : PureState (d ^ n) | ∃ u : Fin d → ℝ,
    Ψ.1 = WithLp.toLp 2
      (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))) }

theorem freeStateTorus_def {d n : ℕ} (Ψ₀ : PureState (d ^ n)) :
    freeStateTorus Ψ₀ = { Ψ : PureState (d ^ n) | ∃ u : Fin d → ℝ,
      Ψ.1 = WithLp.toLp 2
        (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))) } := by rfl

@[simp, grind =]
theorem mem_freeStateTorus {d n : ℕ} {Ψ₀ Ψ : PureState (d ^ n)} :
    Ψ ∈ freeStateTorus Ψ₀ ↔ ∃ u : Fin d → ℝ,
      Ψ.1 = WithLp.toLp 2
        (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))) := by rfl

/-- The initial state `Ψ₀` always belongs to `freeStateTorus Ψ₀`. -/
theorem self_mem_freeStateTorus {d n : ℕ} (Ψ₀ : PureState (d ^ n)) :
    Ψ₀ ∈ freeStateTorus Ψ₀ := by
  rw [mem_freeStateTorus]; refine ⟨0, ?_⟩; ext K; simp

/-- Eigenbasis time evolution under `nonInteractingEigenvalues lam` keeps `Ψ₀` inside
`freeStateTorus Ψ₀` for all `t : ℝ`. -/
theorem eigenEvolvePureState_nonInteracting_mem_freeStateTorus {d n : ℕ} (lam : Fin d → ℝ)
    (t : ℝ) (Ψ₀ : PureState (d ^ n)) :
    eigenEvolvePureState (nonInteractingEigenvalues lam) t Ψ₀ ∈ freeStateTorus Ψ₀ := by
  rw [mem_freeStateTorus]; refine ⟨fun k ↦ -lam k * t, ?_⟩
  ext K
  simp only [eigenEvolvePureState_coe, eigenEvolveVec_apply, nonInteractingEigenvalues,
    tensorPowerPhase, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  congr 2; push_cast; ring

private lemma pos_of_pureState_pow {d n : ℕ} (hn : 0 < n) (Ψ₀ : PureState (d ^ n)) : 0 < d := by
  by_contra! hd0
  have hpow0 : d ^ n = 0 := by rw [show d = 0 by omega, Nat.zero_pow hn]
  have h1 := Ψ₀.2.norm_eq_one
  have h0 : Ψ₀.1 = 0 := by
    ext K; exact False.elim (Nat.not_lt_zero K.1 (by simpa [hpow0] using K.2))
  rw [h0, norm_zero] at h1; linarith

/-- First inequality of the tensor-power diamond-norm bound (`PRL_supplement.tex:155-157`): the
pure-state trace distance between `U^{⊗ n} |Ψ₀⟩` and `V^{⊗ n} |Ψ₀⟩` is at most
`(1 / 2) * ‖𝐔^{⊗ n} - 𝐕^{⊗ n}‖_⋄`. -/
theorem pureTraceDist_tensorPowerPhase_le_half_tensorPower_diamondDist {d n : ℕ}
    (u v : Fin d → ℝ) (Ψ₀ : PureState (d ^ n)) :
    pureTraceDist
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))))
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase v K : ℂ)))) ≤
      (1 / 2 : ℝ) * unitaryDiamondDist (tensorPowerPhase (n := n) u)
        (tensorPowerPhase (n := n) v) := by
  rw [toLp_mul_exp_tensorPowerPhase_eq, toLp_mul_exp_tensorPowerPhase_eq]
  have h := unitaryDiamondDist_le (tensorPowerPhase (n := n) u) (tensorPowerPhase (n := n) v) Ψ₀
  linarith

/-- Subadditivity of the diamond-norm distance under tensor powers (`PRL_supplement.tex:155-158`):
`‖𝐔^{⊗ n} - 𝐕^{⊗ n}‖_⋄ ≤ n * ‖𝐔 - 𝐕‖_⋄`. -/
theorem unitaryDiamondDist_tensorPowerPhase_le {d n : ℕ} (u v : Fin d → ℝ) :
    unitaryDiamondDist (tensorPowerPhase (n := n) u) (tensorPowerPhase (n := n) v) ≤
      (n : ℝ) * unitaryDiamondDist u v := by
  rw [unitaryDiamondDist_def]
  by_cases hne : Nonempty (PureState (d ^ n))
  · refine ciSup_le fun Ψ₀ ↦ ?_
    let phaseAt (r : ℕ) : Fin (d ^ n) → ℝ := fun K ↦
      ∑ i : Fin n, if i.1 < r then v ((multiParticleEquiv d n).symm K i)
        else u ((multiParticleEquiv d n).symm K i)
    have hphase0 : phaseAt 0 = tensorPowerPhase u := by
      ext K; simp [phaseAt, tensorPowerPhase_def]
    have hphasen : phaseAt n = tensorPowerPhase v := by
      ext K; simp [phaseAt, tensorPowerPhase_def, Fin.is_lt]
    have hstep : ∀ r < n,
        2 * pureTraceDist (unitaryPhaseAct (phaseAt r) Ψ₀.1)
          (unitaryPhaseAct (phaseAt (r + 1)) Ψ₀.1) ≤ unitaryDiamondDist u v := by
      intro r hr
      let j₀ : Fin n := ⟨r, hr⟩
      let coord (K : Fin (d ^ n)) : Fin d := (multiParticleEquiv d n).symm K j₀
      have hdiff : ∀ K : Fin (d ^ n),
          phaseAt (r + 1) K - phaseAt r K = v (coord K) - u (coord K) := fun K ↦ by
        dsimp only [phaseAt, coord]
        rw [← Finset.sum_sub_distrib]
        refine (Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_)
          (fun hj ↦ False.elim (hj (Finset.mem_univ j₀)))).trans (by simp [j₀])
        have hne_i : i.1 ≠ r := fun h ↦ hij (Fin.ext h)
        have hiff : (i.1 < r + 1) ↔ (i.1 < r) := by omega
        simp [hiff]
      let ψ_marg : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k ↦
        ((Real.sqrt (∑ K : Fin (d ^ n), if coord K = k then ‖Ψ₀.1 K‖ ^ 2 else 0) : ℝ) : ℂ)
      have hmarg_sq : ∀ k : Fin d,
          ‖ψ_marg k‖ ^ 2 = ∑ K : Fin (d ^ n), if coord K = k then ‖Ψ₀.1 K‖ ^ 2 else 0 :=
        fun k ↦ by
          change ‖((Real.sqrt _ : ℝ) : ℂ)‖ ^ 2 = _
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
      have hmarg_pure : IsPureStateVec ψ_marg := by
        rw [isPureStateVec_iff_sum_norm_sq]; simp_rw [hmarg_sq]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact isPureStateVec_iff_sum_norm_sq.mp Ψ₀.2
      have hinner :
          ⟪unitaryPhaseAct (phaseAt r) Ψ₀.1, unitaryPhaseAct (phaseAt (r + 1)) Ψ₀.1⟫_ℂ =
            ⟪unitaryPhaseAct u ψ_marg, unitaryPhaseAct v ψ_marg⟫_ℂ := by
        simp only [PiLp.inner_apply, unitaryPhaseAct_apply, RCLike.inner_apply, map_mul,
          ← RCLike.star_def]
        have lhs_eq : ∀ K : Fin (d ^ n),
            Complex.exp (Complex.I * (phaseAt (r + 1) K : ℂ)) * Ψ₀.1 K *
              (star (Complex.exp (Complex.I * (phaseAt r K : ℂ))) * star (Ψ₀.1 K)) =
              Complex.exp (Complex.I * ((v (coord K) - u (coord K) : ℝ) : ℂ)) *
                ((‖Ψ₀.1 K‖ ^ 2 : ℝ) : ℂ) := fun K ↦ by
          rw [show Complex.exp (Complex.I * (phaseAt (r + 1) K : ℂ)) * Ψ₀.1 K *
              (star (Complex.exp (Complex.I * (phaseAt r K : ℂ))) * star (Ψ₀.1 K)) =
              (Complex.exp (Complex.I * (phaseAt (r + 1) K : ℂ)) *
                star (Complex.exp (Complex.I * (phaseAt r K : ℂ)))) *
                (Ψ₀.1 K * star (Ψ₀.1 K)) by ring,
            exp_I_mul_star_exp_I', hdiff K, RCLike.star_def, Complex.mul_conj',
            ← Complex.ofReal_pow]
        have rhs_eq : ∀ k : Fin d,
            Complex.exp (Complex.I * (v k : ℂ)) * ψ_marg k *
              (star (Complex.exp (Complex.I * (u k : ℂ))) * star (ψ_marg k)) =
              ∑ K : Fin (d ^ n), if coord K = k then
                Complex.exp (Complex.I * ((v (coord K) - u (coord K) : ℝ) : ℂ)) *
                  ((‖Ψ₀.1 K‖ ^ 2 : ℝ) : ℂ)
              else 0 := fun k ↦ by
          rw [show Complex.exp (Complex.I * (v k : ℂ)) * ψ_marg k *
              (star (Complex.exp (Complex.I * (u k : ℂ))) * star (ψ_marg k)) =
              (Complex.exp (Complex.I * (v k : ℂ)) * star (Complex.exp (Complex.I * (u k : ℂ)))) *
                (ψ_marg k * star (ψ_marg k)) by ring,
            exp_I_mul_star_exp_I', RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
            hmarg_sq k, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          split_ifs with hK
          · rw [hK]
          · simp
        simp_rw [lhs_eq, rhs_eq]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [show pureTraceDist (unitaryPhaseAct (phaseAt r) Ψ₀.1)
          (unitaryPhaseAct (phaseAt (r + 1)) Ψ₀.1) =
          pureTraceDist (unitaryPhaseAct u ψ_marg) (unitaryPhaseAct v ψ_marg) by
        simp only [pureTraceDist_def, pureFidelity_def, hinner]]
      exact unitaryDiamondDist_le u v ⟨ψ_marg, hmarg_pure⟩
    have hrec : ∀ r ≤ n,
        2 * pureTraceDist (unitaryPhaseAct (phaseAt 0) Ψ₀.1)
          (unitaryPhaseAct (phaseAt r) Ψ₀.1) ≤ (r : ℝ) * unitaryDiamondDist u v := by
      intro r hr
      induction r with
      | zero =>
        rw [pureTraceDist_self (isPureStateVec_unitaryPhaseAct Ψ₀.2), mul_zero, Nat.cast_zero,
          zero_mul]
      | succ r ih =>
        have htri := pureTraceDist_triangle
          (isPureStateVec_unitaryPhaseAct (u := phaseAt 0) Ψ₀.2)
          (isPureStateVec_unitaryPhaseAct (u := phaseAt r) Ψ₀.2)
          (isPureStateVec_unitaryPhaseAct (u := phaseAt (r + 1)) Ψ₀.2)
        have h1 := ih (Nat.le_of_succ_le hr)
        have h2 := hstep r hr
        push_cast; linarith
    simpa only [hphase0, hphasen] using hrec n le_rfl
  · rw [not_nonempty_iff] at hne
    simpa using mul_nonneg (Nat.cast_nonneg n) (unitaryDiamondDist_nonneg u v)

/-- Sharp tensor-power trace-distance bound in terms of the single-particle diamond distance
(`PRL_supplement.tex:152, 156`):
`pureTraceDist (U^{⊗ n} Ψ₀) (V^{⊗ n} Ψ₀) ≤ (n / 2) * ‖𝐔 - 𝐕‖_⋄`. -/
theorem pureTraceDist_tensorPowerPhase_le_half_mul_unitaryDiamondDist {d n : ℕ}
    (u v : Fin d → ℝ) (Ψ₀ : PureState (d ^ n)) :
    pureTraceDist
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))))
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase v K : ℂ)))) ≤
      ((n : ℝ) / 2) * unitaryDiamondDist u v := by
  calc
    _ ≤ (1 / 2 : ℝ) * unitaryDiamondDist (tensorPowerPhase (n := n) u)
          (tensorPowerPhase (n := n) v) :=
        pureTraceDist_tensorPowerPhase_le_half_tensorPower_diamondDist u v Ψ₀
    _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * unitaryDiamondDist u v) :=
        mul_le_mul_of_nonneg_left (unitaryDiamondDist_tensorPowerPhase_le u v) (by positivity)
    _ = ((n : ℝ) / 2) * unitaryDiamondDist u v := by ring

/-- Pure-state trace distance between diagonal tensor-power actions `U^{⊗ n} |Ψ₀⟩` and
`V^{⊗ n} |Ψ₀⟩` is bounded by half the canonical Kitaev–Watrous diamond norm `channelDiamondNorm`
of the tensor-power unitary channel difference (`PRL_supplement.tex:155-157`). -/
theorem pureTraceDist_tensorPowerPhase_le_half_tensorPower_channelDiamondNorm {d n : ℕ}
    (u v : Fin d → ℝ) (Ψ₀ : PureState (d ^ n)) :
    pureTraceDist
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))))
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase v K : ℂ)))) ≤
      (1 / 2 : ℝ) * channelDiamondNorm
        ((unitaryChannelOfMatrix (diagonalUnitaryGroup (tensorPowerPhase (n := n) u))).1 -
          (unitaryChannelOfMatrix (diagonalUnitaryGroup (tensorPowerPhase (n := n) v))).1) := by
  rw [unitaryChannelOfMatrix_coe, unitaryChannelOfMatrix_coe, diagonalUnitaryGroup_coe,
    diagonalUnitaryGroup_coe, channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist]
  exact pureTraceDist_tensorPowerPhase_le_half_tensorPower_diamondDist u v Ψ₀

/-- Tensor-power subadditivity of the canonical Kitaev–Watrous diamond norm `channelDiamondNorm` on
diagonal unitary channels (`PRL_supplement.tex:155-158`):
`‖𝐔^{⊗ n} - 𝐕^{⊗ n}‖_⋄ ≤ n * ‖𝐔 - 𝐕‖_⋄`. -/
theorem channelDiamondNorm_tensorPower_le {d n : ℕ} (u v : Fin d → ℝ) :
    channelDiamondNorm
        ((unitaryChannelOfMatrix (diagonalUnitaryGroup (tensorPowerPhase (n := n) u))).1 -
          (unitaryChannelOfMatrix (diagonalUnitaryGroup (tensorPowerPhase (n := n) v))).1) ≤
      (n : ℝ) * channelDiamondNorm
        ((unitaryChannelOfMatrix (diagonalUnitaryGroup u)).1 -
          (unitaryChannelOfMatrix (diagonalUnitaryGroup v)).1) := by
  rw [unitaryChannelOfMatrix_coe, unitaryChannelOfMatrix_coe, unitaryChannelOfMatrix_coe,
    unitaryChannelOfMatrix_coe, diagonalUnitaryGroup_coe, diagonalUnitaryGroup_coe,
    diagonalUnitaryGroup_coe, diagonalUnitaryGroup_coe,
    channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist,
    channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist]
  exact unitaryDiamondDist_tensorPowerPhase_le u v

/-- Tensor-power subadditivity of the `QuantumChannelSpace` diamond-norm metric distance on
diagonal unitary channels (`PRL_supplement.tex:155-158`). -/
theorem dist_unitaryChannelOfMatrix_tensorPower_le {d n : ℕ} (u v : Fin d → ℝ) :
    dist (unitaryChannelOfMatrix (diagonalUnitaryGroup (tensorPowerPhase (n := n) u)))
        (unitaryChannelOfMatrix (diagonalUnitaryGroup (tensorPowerPhase (n := n) v))) ≤
      (n : ℝ) * dist (unitaryChannelOfMatrix (diagonalUnitaryGroup u))
        (unitaryChannelOfMatrix (diagonalUnitaryGroup v)) := by
  simp only [dist_unitaryChannelOfMatrix_diagonalUnitaryGroup]
  exact unitaryDiamondDist_tensorPowerPhase_le u v

/-- Sharp tensor-power pure-state trace-distance bound in terms of the canonical single-particle
`channelDiamondNorm` (`PRL_supplement.tex:152, 156`):
`pureTraceDist (U^{⊗ n} Ψ₀) (V^{⊗ n} Ψ₀) ≤ (n / 2) * ‖𝐔 - 𝐕‖_⋄`. -/
theorem pureTraceDist_tensorPowerPhase_le_half_mul_channelDiamondNorm {d n : ℕ}
    (u v : Fin d → ℝ) (Ψ₀ : PureState (d ^ n)) :
    pureTraceDist
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))))
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase v K : ℂ)))) ≤
      ((n : ℝ) / 2) * channelDiamondNorm
        ((unitaryChannelOfMatrix (diagonalUnitaryGroup u)).1 -
          (unitaryChannelOfMatrix (diagonalUnitaryGroup v)).1) := by
  rw [unitaryChannelOfMatrix_coe, unitaryChannelOfMatrix_coe, diagonalUnitaryGroup_coe,
    diagonalUnitaryGroup_coe, channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist]
  exact pureTraceDist_tensorPowerPhase_le_half_mul_unitaryDiamondDist u v Ψ₀

/-- Tensor-power trace-distance bound in terms of the single-particle projective distance
(`PRL_supplement.tex:43-45, 152, 156`):
`pureTraceDist (U^{⊗ n} Ψ₀) (V^{⊗ n} Ψ₀) ≤ n * D(𝐔, 𝐕)`. -/
theorem pureTraceDist_tensorPowerPhase_le_mul_unitaryProjDist {d n : ℕ}
    (u v : Fin d → ℝ) (Ψ₀ : PureState (d ^ n)) :
    pureTraceDist
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u K : ℂ))))
        (WithLp.toLp 2
          (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase v K : ℂ)))) ≤
      (n : ℝ) * unitaryProjDist u v := by
  calc
    _ ≤ ((n : ℝ) / 2) * unitaryDiamondDist u v :=
        pureTraceDist_tensorPowerPhase_le_half_mul_unitaryDiamondDist u v Ψ₀
    _ ≤ ((n : ℝ) / 2) * (2 * unitaryProjDist u v) :=
        mul_le_mul_of_nonneg_left (unitaryDiamondDist_le_two_mul_unitaryProjDist u v)
          (by positivity)
    _ = (n : ℝ) * unitaryProjDist u v := by ring

private lemma freeStateTorus_dist_lt_of_phaseBinMap_eq {d n : ℕ} (Ψ₀ : PureState (d ^ n))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) {Ψ₁ Ψ₂ : PureState (d ^ n)} {u₁ u₂ : Fin d → ℝ}
    (hΨ₁ : Ψ₁.1 = WithLp.toLp 2
      (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u₁ K : ℂ))))
    (hΨ₂ : Ψ₂.1 = WithLp.toLp 2
      (fun K ↦ Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase u₂ K : ℂ))))
    (hbin :
      phaseBinMap d ⌈2 * Real.pi * (n : ℝ) / ε⌉₊ (Nat.ceil_pos.mpr (by positivity)) u₁ =
        phaseBinMap d ⌈2 * Real.pi * (n : ℝ) / ε⌉₊ (Nat.ceil_pos.mpr (by positivity)) u₂) :
    dist Ψ₁ Ψ₂ < ε := by
  let m : ℕ := ⌈2 * Real.pi * (n : ℝ) / ε⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hproj := unitaryProjDist_lt_of_phaseBinMap_eq hm (pos_of_pureState_pow (by omega) Ψ₀) hbin
  have hm_ge : 2 * Real.pi * (n : ℝ) / ε ≤ (m : ℝ) := Nat.le_ceil _
  have hn2pi_le : (n : ℝ) * (2 * Real.pi / (m : ℝ)) ≤ ε := by
    have hmul : 2 * Real.pi * (n : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
    calc
      (n : ℝ) * (2 * Real.pi / (m : ℝ)) = (2 * Real.pi * (n : ℝ)) / (m : ℝ) := by ring
      _ ≤ ((m : ℝ) * ε) / (m : ℝ) := div_le_div_of_nonneg_right hmul hm_pos.le
      _ = ε := by field_simp [hm_pos.ne']
  rw [PureState.dist_eq, hΨ₁, hΨ₂]
  exact (pureTraceDist_tensorPowerPhase_le_mul_unitaryProjDist u₁ u₂ Ψ₀).trans_lt
    ((mul_lt_mul_of_pos_left hproj hn_pos).trans_le hn2pi_le)

private noncomputable def freeStatePhase {d n : ℕ} (Ψ₀ : PureState (d ^ n))
    (Ψ : PureState (d ^ n)) : Fin d → ℝ :=
  @dite (Fin d → ℝ) (Ψ ∈ freeStateTorus Ψ₀) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma freeStatePhase_spec {d n : ℕ} (Ψ₀ : PureState (d ^ n))
    {Ψ : PureState (d ^ n)} (hΨ : Ψ ∈ freeStateTorus Ψ₀) :
    Ψ.1 = WithLp.toLp 2 (fun K ↦
      Ψ₀.1 K * Complex.exp (Complex.I * (tensorPowerPhase (freeStatePhase Ψ₀ Ψ) K : ℂ))) := by
  have hphase : freeStatePhase Ψ₀ Ψ = Classical.choose hΨ := by
    rw [freeStatePhase, dite_eq_left_of_eq_true (eq_true hΨ)]
  rw [hphase]; exact Classical.choose_spec hΨ

/-- Packing-number finiteness for `freeStateTorus Ψ₀` (`PRL_supplement.tex:149, 158`). -/
theorem bddAbove_packingCardSet_freeStateTorus {d n : ℕ} (Ψ₀ : PureState (d ^ n))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    BddAbove (packingCardSet (freeStateTorus Ψ₀) ε) :=
  bddAbove_packingCardSet_of_partition
    (f := fun Ψ : PureState (d ^ n) ↦
      phaseBinMap d ⌈2 * Real.pi * (n : ℝ) / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
        (freeStatePhase Ψ₀ Ψ))
    fun _ hΨ₁ _ hΨ₂ hbin ↦ freeStateTorus_dist_lt_of_phaseBinMap_eq Ψ₀ hn hε
      (freeStatePhase_spec Ψ₀ hΨ₁) (freeStatePhase_spec Ψ₀ hΨ₂) hbin

/-- Ceiling packing-number bound on `freeStateTorus Ψ₀` (`PRL_supplement.tex:158`): for `1 ≤ n`
and `0 < ε`, `packingNumber (freeStateTorus Ψ₀) ε ≤ ⌈2 * π * n / ε⌉₊ ^ (d - 1)`. -/
theorem packingNumber_freeStateTorus_le_ceil {d n : ℕ} (Ψ₀ : PureState (d ^ n))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    packingNumber (freeStateTorus Ψ₀) ε ≤ ⌈2 * Real.pi * (n : ℝ) / ε⌉₊ ^ (d - 1) := by
  have hle := packingNumber_le_of_partition (S := freeStateTorus Ψ₀) (ε := ε)
    (f := fun Ψ : PureState (d ^ n) ↦
      phaseBinMap d ⌈2 * Real.pi * (n : ℝ) / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
        (freeStatePhase Ψ₀ Ψ))
    fun _ hΨ₁ _ hΨ₂ hbin ↦ freeStateTorus_dist_lt_of_phaseBinMap_eq Ψ₀ hn hε
      (freeStatePhase_spec Ψ₀ hΨ₁) (freeStatePhase_spec Ψ₀ hΨ₂) hbin
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- Real-valued packing-number bound on `freeStateTorus Ψ₀` (`PRL_supplement.tex:158`): for
`1 ≤ n` and `0 < ε ≤ 2 * π * n`,
`(packingNumber (freeStateTorus Ψ₀) ε : ℝ) ≤ (4 * π * n / ε) ^ (d - 1)`. -/
theorem packingNumber_freeStateTorus_le {d n : ℕ} (Ψ₀ : PureState (d ^ n))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ 2 * Real.pi * (n : ℝ)) :
    (packingNumber (freeStateTorus Ψ₀) ε : ℝ) ≤ (4 * Real.pi * (n : ℝ) / ε) ^ (d - 1) := by
  have hceil_le : (⌈2 * Real.pi * (n : ℝ) / ε⌉₊ : ℝ) ≤ 4 * Real.pi * (n : ℝ) / ε := by
    have h1 : 1 ≤ 2 * Real.pi * (n : ℝ) / ε := (one_le_div hε).mpr hε_hi
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * Real.pi * (n : ℝ) / ε)
    have hmul : 2 * (2 * Real.pi * (n : ℝ) / ε) = 4 * Real.pi * (n : ℝ) / ε := by ring
    linarith
  have hnat : (packingNumber (freeStateTorus Ψ₀) ε : ℝ) ≤
      (⌈2 * Real.pi * (n : ℝ) / ε⌉₊ : ℝ) ^ (d - 1) := by
    exact_mod_cast packingNumber_freeStateTorus_le_ceil Ψ₀ hn hε
  exact hnat.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le (d - 1))

private lemma isIsometricFlow_eigenEvolvePureState {m : ℕ} (E : Fin m → ℝ) :
    IsIsometricFlow (eigenEvolvePureState E) where
  map_zero ψ := Subtype.ext (eigenEvolveVec_zero E ψ.1)
  map_add s t ψ := Subtype.ext (eigenEvolveVec_add E s t ψ.1)
  isometry t ψ φ := by simp [PureState.dist_eq, pureTraceDist_eigenEvolveVec]

/-- Free-evolution recurrence bound in the eigenbasis ( at
`PRL_main.tex:471`,  at `PRL_supplement.tex:142`, `PRL_supplement.tex:158`):
for any `1 ≤ n`, single-particle eigenvalues `lam : Fin d → ℝ`, `Ψ₀ : PureState (d ^ n)`, and
`0 < ε`, `recTime ≤ exitTime * (4 * π * n / ε) ^ (d - 1)`. -/
theorem free_recTime_le {d n : ℕ} (hn : 1 ≤ n) (lam : Fin d → ℝ) (Ψ₀ : PureState (d ^ n))
    {ε : ℝ} (hε : 0 < ε) :
    recTime (fun t ↦ eigenEvolvePureState (nonInteractingEigenvalues lam) t Ψ₀) Ψ₀ ε ≤
      exitTime (fun t ↦ eigenEvolvePureState (nonInteractingEigenvalues lam) t Ψ₀) Ψ₀ ε *
        (4 * Real.pi * (n : ℝ) / ε) ^ (d - 1) := by
  by_cases hε_hi : ε ≤ 2 * Real.pi * (n : ℝ)
  · exact (recTime_le_exitTime_mul_packingNumber
      (isIsometricFlow_eigenEvolvePureState (nonInteractingEigenvalues lam))
      (fun t ↦ eigenEvolvePureState_nonInteracting_mem_freeStateTorus lam t Ψ₀)
      (continuous_eigenEvolvePureState (nonInteractingEigenvalues lam) Ψ₀)
      hε (bddAbove_packingCardSet_freeStateTorus Ψ₀ hn hε)).trans
      (mul_le_mul_of_nonneg_left (packingNumber_freeStateTorus_le Ψ₀ hn hε hε_hi)
        (exitTime_nonneg _ _ _))
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε1 : 1 < ε := by
      have h1_lt : (1 : ℝ) < 2 * Real.pi * (n : ℝ) := by nlinarith [Real.two_le_pi]
      exact h1_lt.trans (not_le.mp hε_hi)
    have hnot : ¬ HasFiniteExitTime
        (fun t ↦ eigenEvolvePureState (nonInteractingEigenvalues lam) t Ψ₀) Ψ₀ ε := by
      rintro ⟨t, _, htd⟩
      rw [PureState.dist_eq] at htd
      exact hε1.not_ge (htd.trans (pureTraceDist_le_one _ _))
    rw [recTime_eq_zero_of_not_hasFiniteExitTime hnot,
      exitTime_eq_zero_of_not_hasFiniteExitTime hnot, zero_mul]

end EigenbasisFreeRecurrence

/-! ### 2. Genuine Tensor-Sum Non-Interacting Hamiltonian Matrix and General Free Recurrence -/

section NonInteractingHamiltonianMatrix

/-- The non-interacting `n`-particle Hamiltonian matrix
`H_n = ∑_{j=1}^n I^{⊗ j} ⊗ H ⊗ I^{⊗ (n - 1 - j)}` on `(ℂ^d)^{⊗ n} ≃ ℂ^{d^n}`
(, `PRL_main.tex:467`), indexed via
`multiParticleEquiv d n : (Fin n → Fin d) ≃ Fin (d ^ n)`. -/
noncomputable def nonInteractingHamiltonian {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ :=
  ∑ j : Fin n, Matrix.of fun K L ↦
    let κ := (multiParticleEquiv d n).symm K
    let μ := (multiParticleEquiv d n).symm L
    if ∀ i : Fin n, i ≠ j → κ i = μ i then H (κ j) (μ j) else 0

theorem nonInteractingHamiltonian_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    nonInteractingHamiltonian H n = ∑ j : Fin n, Matrix.of fun K L ↦
      let κ := (multiParticleEquiv d n).symm K
      let μ := (multiParticleEquiv d n).symm L
      if ∀ i : Fin n, i ≠ j → κ i = μ i then H (κ j) (μ j) else 0 := by rfl

@[simp, grind =]
theorem nonInteractingHamiltonian_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (K L : Fin (d ^ n)) :
    nonInteractingHamiltonian H n K L = ∑ j : Fin n,
      if ∀ i : Fin n, i ≠ j →
          (multiParticleEquiv d n).symm K i = (multiParticleEquiv d n).symm L i then
        H ((multiParticleEquiv d n).symm K j) ((multiParticleEquiv d n).symm L j)
      else 0 := by
  simp [nonInteractingHamiltonian_def, Matrix.sum_apply]

/-- Bridge identifying `nonInteractingHamiltonian H n` with the reindexed canonical multipartite
Kronecker sum `Matrix.multiKroneckerSum (fun _ : Fin n ↦ H)`. -/
theorem nonInteractingHamiltonian_eq_reindex_multiKroneckerSum {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    nonInteractingHamiltonian H n =
      (Matrix.multiKroneckerSum (fun _ : Fin n ↦ H)).reindex
        (multiParticleEquiv d n) (multiParticleEquiv d n) := by
  ext K L
  simp only [nonInteractingHamiltonian_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.multiKroneckerSum_def, Matrix.sum_apply, Matrix.subsystemLift_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- If the single-particle Hamiltonian `H` is Hermitian, then the `n`-particle non-interacting
Hamiltonian `nonInteractingHamiltonian H n` is Hermitian. -/
theorem isHermitian_nonInteractingHamiltonian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (n : ℕ) :
    (nonInteractingHamiltonian H n).IsHermitian := by
  ext K L
  simp only [Matrix.conjTranspose_apply, nonInteractingHamiltonian_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (∀ i : Fin n, i ≠ j →
      (multiParticleEquiv d n).symm L i = (multiParticleEquiv d n).symm K i) ↔
      (∀ i : Fin n, i ≠ j →
        (multiParticleEquiv d n).symm K i = (multiParticleEquiv d n).symm L i) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  simp only [hiff]
  split_ifs with h1
  · exact congrFun (congrFun hH.eq
      ((multiParticleEquiv d n).symm K j)) ((multiParticleEquiv d n).symm L j)
  · exact star_zero _

private noncomputable def indexedTensorMatrix {d n : ℕ}
    (F : Fin n → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ :=
  Matrix.of fun K L ↦
    ∏ i : Fin n, F i ((multiParticleEquiv d n).symm K i) ((multiParticleEquiv d n).symm L i)

private lemma indexedTensorMatrix_mul {d n : ℕ}
    (F G : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    indexedTensorMatrix F * indexedTensorMatrix G =
      indexedTensorMatrix (fun i ↦ F i * G i) := by
  ext K L
  let κ := (multiParticleEquiv d n).symm K
  let μ := (multiParticleEquiv d n).symm L
  simp only [Matrix.mul_apply, indexedTensorMatrix, Matrix.of_apply]
  rw [← (multiParticleEquiv d n).sum_comp]
  simp only [Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i m ↦ F i (κ i) m * G i m (μ i)).symm

private lemma singleSite_eq_indexedTensorMatrix {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin n) :
    (Matrix.of fun K L : Fin (d ^ n) ↦
      let κ := (multiParticleEquiv d n).symm K
      let μ := (multiParticleEquiv d n).symm L
      if ∀ i : Fin n, i ≠ j → κ i = μ i then A (κ j) (μ j) else 0) =
      indexedTensorMatrix (fun i ↦ if i = j then A else 1) := by
  ext K L
  let κ := (multiParticleEquiv d n).symm K
  let μ := (multiParticleEquiv d n).symm L
  simp only [Matrix.of_apply, indexedTensorMatrix]
  change (if ∀ i : Fin n, i ≠ j → κ i = μ i then A (κ j) (μ j) else 0) =
    ∏ i : Fin n, (if i = j then A else 1) (κ i) (μ i)
  split_ifs with h
  · symm
    refine (Finset.prod_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ False.elim (hj
      (Finset.mem_univ j)))).trans (by simp)
    simp [hij, Matrix.one_apply, h i hij]
  · push Not at h
    rcases h with ⟨i₀, hi₀_ne, hi₀_diff⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [hi₀_ne, ↓reduceIte, Matrix.one_apply_ne hi₀_diff]

/-- The `n`-fold tensor-power matrix `U^{⊗ n} : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ` with
`(K, L)`-entry `∏_{j=1}^n U_{κ_j, μ_j}` (`PRL_supplement.tex:139`). -/
noncomputable def tensorPowerMatrix {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ :=
  Matrix.of fun K L ↦
    ∏ j : Fin n, U ((multiParticleEquiv d n).symm K j) ((multiParticleEquiv d n).symm L j)

theorem tensorPowerMatrix_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMatrix U n = Matrix.of fun K L ↦
      ∏ j : Fin n, U ((multiParticleEquiv d n).symm K j) ((multiParticleEquiv d n).symm L j) := by
  rfl

@[simp, grind =]
theorem tensorPowerMatrix_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (K L : Fin (d ^ n)) :
    tensorPowerMatrix U n K L =
      ∏ j : Fin n, U ((multiParticleEquiv d n).symm K j) ((multiParticleEquiv d n).symm L j) := by
  rfl

/-- Bridge identifying `tensorPowerMatrix U n` with the reindexed canonical Kronecker power
`U.kroneckerPower (Fin n)`. -/
theorem tensorPowerMatrix_eq_reindex_kroneckerPower {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMatrix U n =
      (U.kroneckerPower (Fin n)).reindex (multiParticleEquiv d n) (multiParticleEquiv d n) := by
  ext K L
  simp only [tensorPowerMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerPower_apply]

/-- Bridge identifying `tensorPowerMatrix U n` with the reindexed canonical multipartite Kronecker
product `Matrix.piKronecker (fun _ : Fin n ↦ U)`. -/
theorem tensorPowerMatrix_eq_reindex_piKronecker {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMatrix U n =
      (Matrix.piKronecker (fun _ : Fin n ↦ U)).reindex
        (multiParticleEquiv d n) (multiParticleEquiv d n) := by
  ext K L
  simp only [tensorPowerMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.piKronecker_apply]

private lemma tensorPowerMatrix_eq_indexed {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMatrix U n = indexedTensorMatrix (fun _ ↦ U) := rfl

/-- Multiplicativity `(A ⊗ ⋯ ⊗ A) * (B ⊗ ⋯ ⊗ B) = (A * B) ⊗ ⋯ ⊗ (A * B)` of
`tensorPowerMatrix`. -/
theorem tensorPowerMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMatrix A n * tensorPowerMatrix B n = tensorPowerMatrix (A * B) n :=
  indexedTensorMatrix_mul (fun _ ↦ A) (fun _ ↦ B)

/-- `tensorPowerMatrix 1 n` is the `(d ^ n) × (d ^ n)` identity matrix. -/
@[simp]
theorem tensorPowerMatrix_one (d n : ℕ) :
    tensorPowerMatrix (1 : Matrix (Fin d) (Fin d) ℂ) n = 1 := by
  ext K L
  simp only [tensorPowerMatrix_apply]
  by_cases hKL : K = L
  · subst hKL; simp [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hKL]
    have hne : (multiParticleEquiv d n).symm K ≠ (multiParticleEquiv d n).symm L :=
      fun h ↦ hKL ((multiParticleEquiv d n).symm.injective h)
    rcases Function.ne_iff.mp hne with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

/-- Conjugate-transpose compatibility `(U^{⊗ n})ᴴ = (Uᴴ)^{⊗ n}` of `tensorPowerMatrix`. -/
@[simp]
theorem tensorPowerMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (tensorPowerMatrix A n)ᴴ = tensorPowerMatrix Aᴴ n := by
  ext K L
  simp [tensorPowerMatrix_apply, Matrix.conjTranspose_apply, star_prod]

@[simp]
theorem tensorPowerMatrix_star {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    star (tensorPowerMatrix A n) = tensorPowerMatrix (star A) n :=
  tensorPowerMatrix_conjTranspose A n

/-- If `U` is a unitary `d × d` matrix, then `tensorPowerMatrix U n` is a unitary `(d^n) × (d^n)`
matrix. -/
theorem tensorPowerMatrix_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) :
    tensorPowerMatrix U n ∈ Matrix.unitaryGroup (Fin (d ^ n)) ℂ := by
  rw [Unitary.mem_iff] at hU ⊢
  refine ⟨?_, ?_⟩
  · rw [tensorPowerMatrix_star, tensorPowerMatrix_mul, hU.1, tensorPowerMatrix_one]
  · rw [tensorPowerMatrix_star, tensorPowerMatrix_mul, hU.2, tensorPowerMatrix_one]

/-- On a diagonal single-particle Hamiltonian `diagonalHamiltonian lam`, `nonInteractingHamiltonian`
equals `diagonalHamiltonian (nonInteractingEigenvalues lam)`. -/
@[simp]
theorem nonInteractingHamiltonian_diagonalHamiltonian {d : ℕ} (lam : Fin d → ℝ) (n : ℕ) :
    nonInteractingHamiltonian (diagonalHamiltonian lam) n =
      diagonalHamiltonian (nonInteractingEigenvalues lam) := by
  ext K L
  by_cases hKL : K = L
  · subst hKL
    simp [nonInteractingHamiltonian_apply, diagonalHamiltonian_def, nonInteractingEigenvalues_def]
  · simp only [nonInteractingHamiltonian_apply, diagonalHamiltonian_def,
      Matrix.diagonal_apply_ne _ hKL]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (multiParticleEquiv d n).symm K ≠ (multiParticleEquiv d n).symm L :=
      fun h ↦ hKL ((multiParticleEquiv d n).symm.injective h)
    rcases Function.ne_iff.mp hne with ⟨i₀, hi₀⟩
    by_cases hji₀ : i₀ = j
    · subst hji₀; split_ifs with hcond
      · exact Matrix.diagonal_apply_ne _ hi₀
      · rfl
    · have hf : ¬ ∀ i : Fin n, i ≠ j →
          (multiParticleEquiv d n).symm K i = (multiParticleEquiv d n).symm L i :=
        fun hcond ↦ hi₀ (hcond i₀ hji₀)
      simp only [hf, ↓reduceIte]

/-- Spectral diagonalization of `nonInteractingHamiltonian H n` by the `n`-fold tensor power of
`hH.eigenvectorUnitary` (, `PRL_main.tex:467`,
`PRL_supplement.tex:139-148`). -/
theorem star_tensorPowerMatrix_mul_nonInteractingHamiltonian_mul {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (n : ℕ) :
    star (tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n) *
        nonInteractingHamiltonian H n *
        tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n =
      diagonalHamiltonian (nonInteractingEigenvalues hH.eigenvalues) := by
  have hUU : star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      diagonalHamiltonian hH.eigenvalues *
      star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, diagonalHamiltonian_def, Function.comp_def] using
      hH.spectral_theorem
  have hUHU : star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * H *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) =
      diagonalHamiltonian hH.eigenvalues := by
    calc
      star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * H *
          (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
        = star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            ((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
              diagonalHamiltonian hH.eigenvalues *
              star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
            (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) :=
          congrArg (fun M ↦ star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * M *
            (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) hspec
      _ = (star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
            diagonalHamiltonian hH.eigenvalues *
            (star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
              (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) := by
          simp only [mul_assoc]
      _ = diagonalHamiltonian hH.eigenvalues := by rw [hUU, one_mul, mul_one]
  rw [← nonInteractingHamiltonian_diagonalHamiltonian hH.eigenvalues n,
    nonInteractingHamiltonian_def, nonInteractingHamiltonian_def, tensorPowerMatrix_star,
    tensorPowerMatrix_eq_indexed, tensorPowerMatrix_eq_indexed, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [singleSite_eq_indexedTensorMatrix H j,
    singleSite_eq_indexedTensorMatrix (diagonalHamiltonian hH.eigenvalues) j,
    indexedTensorMatrix_mul, indexedTensorMatrix_mul]
  congr 1; ext i : 1
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, hUHU]
  · simp only [hij, ↓reduceIte, mul_one, hUU]

private lemma inner_unitary_toEuclideanLin {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin M) ℂ) (Ψ Φ : EuclideanSpace ℂ (Fin M)) :
    ⟪W.toEuclideanLin Ψ, W.toEuclideanLin Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  have hadj : LinearMap.adjoint W.toEuclideanLin = (star W).toEuclideanLin := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint W).symm
  rw [← LinearMap.adjoint_inner_right, hadj, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Unitary.star_mul_self_of_mem hW, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma norm_unitary_toEuclideanLin {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin M) ℂ) (Ψ : EuclideanSpace ℂ (Fin M)) :
    ‖W.toEuclideanLin Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (W.toEuclideanLin Ψ), norm_eq_sqrt_re_inner (𝕜 := ℂ) Ψ,
    inner_unitary_toEuclideanLin hW]

/-- General spectral evolution identity: if a unitary matrix `W` diagonalizes a Hermitian matrix
`A` via `star W * A * W = diagonalHamiltonian E`, then `evolveVec A hA t Ψ` equals
`W.toEuclideanLin (eigenEvolveVec E t ((star W).toEuclideanLin Ψ))`. -/
theorem evolveVec_eq_of_unitary_diagonalization {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin M) ℂ) {E : Fin M → ℝ}
    (hdiag : star W * A * W = diagonalHamiltonian E) (t : ℝ) (Ψ : EuclideanSpace ℂ (Fin M)) :
    evolveVec A hA t Ψ = W.toEuclideanLin (eigenEvolveVec E t ((star W).toEuclideanLin Ψ)) := by
  let e : Fin M → EuclideanSpace ℂ (Fin M) := fun J ↦ EuclideanSpace.single J 1
  let v : Fin M → EuclideanSpace ℂ (Fin M) := fun J ↦ W.toEuclideanLin (e J)
  let w : Fin M → EuclideanSpace ℂ (Fin M) := fun K ↦ fromEigenbasis A hA (e K)
  have he_inner : ∀ (J : Fin M) (u : EuclideanSpace ℂ (Fin M)), ⟪e J, u⟫_ℂ = u J := fun J u ↦ by
    simp [e, EuclideanSpace.inner_single_left]
  have hcoord : ∀ (K : Fin M) (u : EuclideanSpace ℂ (Fin M)),
      (toEigenbasis A hA u) K = ⟪w K, u⟫_ℂ := fun K u ↦ by
    rw [← he_inner K (toEigenbasis A hA u),
      show e K = toEigenbasis A hA (w K) from (toEigenbasis_fromEigenbasis A hA (e K)).symm,
      inner_toEigenbasis]
  have hAW : A * W = W * diagonalHamiltonian E := by
    calc
      A * W = (W * star W) * A * W := by rw [Unitary.mul_star_self_of_mem hW, one_mul]
      _ = W * (star W * A * W) := by simp only [mul_assoc]
      _ = W * diagonalHamiltonian E := by rw [hdiag]
  have hAv : ∀ J : Fin M, A.toEuclideanLin (v J) = (E J : ℂ) • v J := fun J ↦ by
    have hDe : (diagonalHamiltonian E).toEuclideanLin (e J) = (E J : ℂ) • e J := by
      ext I; simp [e, diagonalHamiltonian_def, Matrix.toLpLin_apply, PiLp.single_apply, eq_comm]
    calc
      A.toEuclideanLin (W.toEuclideanLin (e J))
        = (A * W).toEuclideanLin (e J) := by
          rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = W.toEuclideanLin ((diagonalHamiltonian E).toEuclideanLin (e J)) := by
          rw [hAW, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = (E J : ℂ) • v J := by rw [hDe, map_smul]
  have hsymm_eig : (diagonalHamiltonian hA.eigenvalues).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonalHamiltonian hA.eigenvalues)
  have heig_e : ∀ K : Fin M, (diagonalHamiltonian hA.eigenvalues).toEuclideanLin (e K) =
      (hA.eigenvalues K : ℂ) • e K := fun K ↦ by
    ext I; simp [diagonalHamiltonian_def, e, Matrix.toLpLin_apply, PiLp.single_apply, eq_comm]
  have hlam_eq : ∀ J K : Fin M, ⟪w K, v J⟫_ℂ ≠ 0 → E J = hA.eigenvalues K := by
    intro J K hne
    have h1 : (hA.eigenvalues K : ℂ) * ⟪w K, v J⟫_ℂ = (E J : ℂ) * ⟪w K, v J⟫_ℂ := by
      calc
        (hA.eigenvalues K : ℂ) * ⟪w K, v J⟫_ℂ
          = ⟪(diagonalHamiltonian hA.eigenvalues).toEuclideanLin (e K),
              toEigenbasis A hA (v J)⟫_ℂ := by
            rw [heig_e K, inner_smul_left, Complex.conj_ofReal, he_inner K, hcoord K]
        _ = ⟪e K, (diagonalHamiltonian hA.eigenvalues).toEuclideanLin
              (toEigenbasis A hA (v J))⟫_ℂ := hsymm_eig (e K) _
        _ = ⟪w K, A.toEuclideanLin (v J)⟫_ℂ := by
            rw [← toEigenbasis_toEuclideanLin A hA (v J), he_inner K, hcoord K]
        _ = (E J : ℂ) * ⟪w K, v J⟫_ℂ := by rw [hAv J, inner_smul_right]
    exact Complex.ofReal_injective (mul_right_cancel₀ hne h1.symm)
  have hexp_eq : ∀ J K : Fin M,
      Complex.exp (-Complex.I * (E J : ℂ) * (t : ℂ)) * ⟪w K, v J⟫_ℂ =
        Complex.exp (-Complex.I * (hA.eigenvalues K : ℂ) * (t : ℂ)) * ⟪w K, v J⟫_ℂ := by
    intro J K
    by_cases h0 : ⟪w K, v J⟫_ℂ = 0
    · simp [h0]
    · rw [hlam_eq J K h0]
  have hsum_basis : ∀ x : EuclideanSpace ℂ (Fin M), x = ∑ J : Fin M, x J • e J := fun x ↦ by
    ext I
    rw [← he_inner I x, ← he_inner I (∑ J : Fin M, x J • e J), inner_sum]
    simp [he_inner, e, PiLp.single_apply]
  have hW_expand : ∀ (K : Fin M) (x : EuclideanSpace ℂ (Fin M)),
      ⟪w K, W.toEuclideanLin x⟫_ℂ = ∑ J : Fin M, x J * ⟪w K, v J⟫_ℂ := fun K x ↦ by
    conv_lhs => rw [hsum_basis x, map_sum]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [map_smul, inner_smul_right]
  let Φ : EuclideanSpace ℂ (Fin M) := (star W).toEuclideanLin Ψ
  have hWΦ : W.toEuclideanLin Φ = Ψ := by
    change W.toEuclideanLin ((star W).toEuclideanLin Ψ) = Ψ
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Unitary.mul_star_self_of_mem hW, Matrix.toLpLin_one, LinearMap.id_apply]
  have hto_eq : toEigenbasis A hA (evolveVec A hA t Ψ) =
      toEigenbasis A hA (W.toEuclideanLin (eigenEvolveVec E t Φ)) := by
    rw [toEigenbasis_evolveVec]; ext K
    rw [eigenEvolveVec_apply, hcoord K Ψ, ← hWΦ, hW_expand K Φ, hcoord K, hW_expand K,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [eigenEvolveVec_apply]
    calc
      Φ J * ⟪w K, v J⟫_ℂ * Complex.exp (-Complex.I * (hA.eigenvalues K : ℂ) * (t : ℂ))
        = Φ J * (Complex.exp (-Complex.I * (hA.eigenvalues K : ℂ) * (t : ℂ)) * ⟪w K, v J⟫_ℂ) := by
          ring
      _ = Φ J * (Complex.exp (-Complex.I * (E J : ℂ) * (t : ℂ)) * ⟪w K, v J⟫_ℂ) := by
          rw [hexp_eq J K]
      _ = Φ J * Complex.exp (-Complex.I * (E J : ℂ) * (t : ℂ)) * ⟪w K, v J⟫_ℂ := by ring
  have hfrom := congrArg (fromEigenbasis A hA) hto_eq
  rwa [fromEigenbasis_toEigenbasis, fromEigenbasis_toEigenbasis] at hfrom

/-- Unitary basis-change map `(U*)^{\otimes n}` sending an `n`-particle `PureState (d ^ n)` into
the product eigenbasis of a Hermitian single-particle Hamiltonian `H`. -/
noncomputable def toTensorEigenbasis {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (n : ℕ) (Ψ : PureState (d ^ n)) : PureState (d ^ n) :=
  ⟨(star (tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n)).toEuclideanLin
      Ψ.1, by
    have hUn := Unitary.star_mem
      (tensorPowerMatrix_mem_unitaryGroup hH.eigenvectorUnitary.2 n)
    rw [isPureStateVec_iff, norm_unitary_toEuclideanLin hUn, Ψ.2.norm_eq_one]⟩

/-- Inverse unitary basis-change map `U^{\otimes n}` from the product eigenbasis of `H` back to the
computational `n`-particle basis on `PureState (d ^ n)`. -/
noncomputable def fromTensorEigenbasis {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (n : ℕ) (Ψ : PureState (d ^ n)) : PureState (d ^ n) :=
  ⟨(tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n).toEuclideanLin Ψ.1, by
    have hUn := tensorPowerMatrix_mem_unitaryGroup hH.eigenvectorUnitary.2 n
    rw [isPureStateVec_iff, norm_unitary_toEuclideanLin hUn, Ψ.2.norm_eq_one]⟩

@[simp, grind =]
theorem toTensorEigenbasis_coe {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (n : ℕ) (Ψ : PureState (d ^ n)) :
    (toTensorEigenbasis H hH n Ψ).1 =
      (star (tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n)).toEuclideanLin
        Ψ.1 := by rfl

@[simp, grind =]
theorem fromTensorEigenbasis_coe {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (n : ℕ) (Ψ : PureState (d ^ n)) :
    (fromTensorEigenbasis H hH n Ψ).1 =
      (tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n).toEuclideanLin
        Ψ.1 := by rfl

theorem dist_fromTensorEigenbasis {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (n : ℕ) (Ψ Φ : PureState (d ^ n)) :
    dist (fromTensorEigenbasis H hH n Ψ) (fromTensorEigenbasis H hH n Φ) = dist Ψ Φ := by
  have hUn := tensorPowerMatrix_mem_unitaryGroup hH.eigenvectorUnitary.2 n
  simp [PureState.dist_eq, pureTraceDist_def, pureFidelity_def,
    inner_unitary_toEuclideanLin hUn]

/-- Vector-level unitary conjugacy between Schrödinger evolution under `nonInteractingHamiltonian`
and `eigenEvolveVec (nonInteractingEigenvalues hH.eigenvalues)`. -/
theorem evolveVec_nonInteractingHamiltonian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (n : ℕ) (t : ℝ) (Ψ : EuclideanSpace ℂ (Fin (d ^ n))) :
    evolveVec (nonInteractingHamiltonian H n) (isHermitian_nonInteractingHamiltonian hH n) t Ψ =
      (tensorPowerMatrix (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n).toEuclideanLin
        (eigenEvolveVec (nonInteractingEigenvalues hH.eigenvalues) t
          ((star (tensorPowerMatrix
            (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) n)).toEuclideanLin Ψ)) :=
  evolveVec_eq_of_unitary_diagonalization (isHermitian_nonInteractingHamiltonian hH n)
    (tensorPowerMatrix_mem_unitaryGroup hH.eigenvectorUnitary.2 n)
    (star_tensorPowerMatrix_mul_nonInteractingHamiltonian_mul hH n) t Ψ

/-- Tensor-power propagator factorization (`PRL_supplement.tex:139`): Schrödinger evolution
`e^{-it H_n} |Ψ⟩` under `nonInteractingHamiltonian H n` coincides with the `n`-fold
tensor-power unitary propagator `(e^{-it H})^{⊗ n} |Ψ⟩`. -/
theorem evolveVec_nonInteractingHamiltonian_eq_tensorPower {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (n : ℕ) (t : ℝ)
    (Ψ : EuclideanSpace ℂ (Fin (d ^ n))) :
    evolveVec (nonInteractingHamiltonian H n) (isHermitian_nonInteractingHamiltonian hH n) t Ψ =
      (tensorPowerMatrix ((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonalUnitaryMatrix (fun k ↦ -hH.eigenvalues k * t) *
        star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) n).toEuclideanLin Ψ := by
  rw [evolveVec_nonInteractingHamiltonian hH n t Ψ, ← tensorPowerMatrix_mul,
    ← tensorPowerMatrix_mul, ← tensorPowerMatrix_star]
  have hdiag_act : ∀ Φ : EuclideanSpace ℂ (Fin (d ^ n)),
      (tensorPowerMatrix (diagonalUnitaryMatrix (fun k ↦ -hH.eigenvalues k * t)) n).toEuclideanLin
        Φ = eigenEvolveVec (nonInteractingEigenvalues hH.eigenvalues) t Φ := fun Φ ↦ by
    ext K
    have hdiag_mat : tensorPowerMatrix
        (diagonalUnitaryMatrix (fun k ↦ -hH.eigenvalues k * t)) n =
        Matrix.diagonal fun L ↦ Complex.exp
          (-Complex.I * (nonInteractingEigenvalues hH.eigenvalues L : ℂ) * (t : ℂ)) := by
      ext I J
      by_cases hIJ : I = J
      · subst hIJ
        simp only [tensorPowerMatrix_apply, diagonalUnitaryMatrix_def, Matrix.diagonal_apply_eq,
          ← Complex.exp_sum, nonInteractingEigenvalues_def]
        congr 1
        rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      · rw [Matrix.diagonal_apply_ne _ hIJ, tensorPowerMatrix_apply]
        have hne : (multiParticleEquiv d n).symm I ≠ (multiParticleEquiv d n).symm J :=
          fun h ↦ hIJ ((multiParticleEquiv d n).symm.injective h)
        rcases Function.ne_iff.mp hne with ⟨j, hj⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [diagonalUnitaryMatrix_def, Matrix.diagonal_apply_ne _ hj]
    rw [hdiag_mat]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, eigenEvolveVec_apply, mul_comm]
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    hdiag_act]

/-- `PureState`-level unitary conjugacy between `evolvePureState (nonInteractingHamiltonian H n)`
and `eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues)`. -/
theorem evolvePureState_nonInteractingHamiltonian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (n : ℕ) (t : ℝ) (Ψ₀ : PureState (d ^ n)) :
    evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀ =
      fromTensorEigenbasis H hH n
        (eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) t
          (toTensorEigenbasis H hH n Ψ₀)) :=
  Subtype.ext (evolveVec_nonInteractingHamiltonian hH n t Ψ₀.1)

/-- Distance invariance between `evolvePureState (nonInteractingHamiltonian H n)` and its
eigenbasis counterpart. -/
theorem dist_evolvePureState_nonInteractingHamiltonian_eq {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (n : ℕ) (s t : ℝ)
    (Ψ₀ : PureState (d ^ n)) :
    dist (evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) s Ψ₀)
      (evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀) =
      dist (eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) s
          (toTensorEigenbasis H hH n Ψ₀))
        (eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) t
          (toTensorEigenbasis H hH n Ψ₀)) := by
  rw [evolvePureState_nonInteractingHamiltonian, evolvePureState_nonInteractingHamiltonian,
    dist_fromTensorEigenbasis]

private lemma dist_zero_evolvePureState_nonInteractingHamiltonian {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (n : ℕ) (t : ℝ)
    (Ψ₀ : PureState (d ^ n)) :
    dist Ψ₀ (evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀) =
      dist (toTensorEigenbasis H hH n Ψ₀)
        (eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) t
          (toTensorEigenbasis H hH n Ψ₀)) := by
  have h01 : evolvePureState (nonInteractingHamiltonian H n)
      (isHermitian_nonInteractingHamiltonian hH n) 0 Ψ₀ = Ψ₀ :=
    Subtype.ext (evolveVec_zero _ _ Ψ₀.1)
  have h02 : eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) 0
      (toTensorEigenbasis H hH n Ψ₀) = toTensorEigenbasis H hH n Ψ₀ :=
    Subtype.ext (eigenEvolveVec_zero _ _)
  have h := dist_evolvePureState_nonInteractingHamiltonian_eq hH n 0 t Ψ₀
  rwa [h01, h02] at h

/-- Exit-time equality between `evolvePureState (nonInteractingHamiltonian H n)` and its product
eigenbasis trajectory. -/
theorem exitTime_nonInteractingHamiltonian_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (n : ℕ) (Ψ₀ : PureState (d ^ n)) (ε : ℝ) :
    exitTime (fun t ↦ evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀) Ψ₀ ε =
      exitTime (fun t ↦ eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) t
        (toTensorEigenbasis H hH n Ψ₀)) (toTensorEigenbasis H hH n Ψ₀) ε := by
  simp only [exitTime_def, exitTimeSet_def,
    dist_zero_evolvePureState_nonInteractingHamiltonian hH n _ Ψ₀]

/-- Recurrence-time equality between `evolvePureState (nonInteractingHamiltonian H n)` and its
product eigenbasis trajectory. -/
theorem recTime_nonInteractingHamiltonian_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (n : ℕ) (Ψ₀ : PureState (d ^ n)) (ε : ℝ) :
    recTime (fun t ↦ evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀) Ψ₀ ε =
      recTime (fun t ↦ eigenEvolvePureState (nonInteractingEigenvalues hH.eigenvalues) t
        (toTensorEigenbasis H hH n Ψ₀)) (toTensorEigenbasis H hH n Ψ₀) ε := by
  simp only [recTime_def, recTimeSet_def, exitTime_nonInteractingHamiltonian_eq hH n Ψ₀ ε,
    dist_zero_evolvePureState_nonInteractingHamiltonian hH n _ Ψ₀]

/-- Free-evolution recurrence bound for arbitrary Hermitian single-particle Hamiltonians
( at `PRL_main.tex:471`, `PRL_main.tex:465-473`,
 at `PRL_supplement.tex:142`, `PRL_supplement.tex:137-159`): for any
`1 ≤ n`, Hermitian `H : Matrix (Fin d) (Fin d) ℂ`, initial `n`-particle state
`Ψ₀ : PureState (d ^ n)`, and `0 < ε`, the first recurrence time under
`nonInteractingHamiltonian H n` satisfies
`recTime ≤ exitTime * (4 * π * n / ε) ^ (d - 1)`. -/
theorem free_state_recTime_le {d n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (Ψ₀ : PureState (d ^ n)) {ε : ℝ} (hε : 0 < ε) :
    recTime (fun t ↦ evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀) Ψ₀ ε ≤
      exitTime (fun t ↦ evolvePureState (nonInteractingHamiltonian H n)
        (isHermitian_nonInteractingHamiltonian hH n) t Ψ₀) Ψ₀ ε *
        (4 * Real.pi * (n : ℝ) / ε) ^ (d - 1) := by
  rw [recTime_nonInteractingHamiltonian_eq, exitTime_nonInteractingHamiltonian_eq]
  exact free_recTime_le hn hH.eigenvalues (toTensorEigenbasis H hH n Ψ₀) hε

end NonInteractingHamiltonianMatrix

end Papers.arxiv_2601_10409

end
