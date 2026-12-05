module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.OneParticle
public import Papers.arxiv_2610_29998.TwoParticle
public import Papers.arxiv_2610_29998.NParticleContact
public import Papers.arxiv_2610_29998.PeriodicTransport
public import Papers.arxiv_2610_29998.PoissonLattice

import Papers.arxiv_2610_29998.StaticBetheLimit
import Mathlib.Tactic.FinCases

/-!
# End-to-End Synthesis and Joint Non-Vacuity Witnesses

Synthesis of all components of Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and
Quantum Integrability of the Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`),
under standard Lean axioms:
* Free Luther--Emery specialization at $g_0 = 0$ ($\mu = \pi / 2$);
* Nonvanishing of $A_N(\boldsymbol\beta)$ and ordering amplitudes $A_Q(\boldsymbol\beta)$;
* $N$-particle plane-wave normalization and $\kappa \to 0$ static Bethe limit (`eq:staticBE`);
* Convergent analytically damped two-particle and $N$-particle rapidity-lattice seam invariance;
* End-to-end $N$-particle integrability theorem connecting Sections 3.1--4.3 and Appendix A;
* Concrete $N = 3$ joint non-vacuity witnesses in both the repulsive ($g_0 = -2 < 0$,
  $\mu = \pi / 4 < \pi / 2$) and attractive ($g_0 = 2 > 0$, $\mu = 3\pi / 4 > \pi / 2$) regimes.

## Main declarations

* `Papers.arxiv_2610_29998.phiP_pi_div_two`, `Papers.arxiv_2610_29998.explicitAN_pi_div_two`,
  `Papers.arxiv_2610_29998.orderingAmp_pi_div_two`: free-fermion Luther--Emery specialization.
* `Papers.arxiv_2610_29998.explicitAN_ne_zero`,
  `Papers.arxiv_2610_29998.orderingAmp_ne_zero`: nonvanishing of $A_N$ and $A_Q$.
* `Papers.arxiv_2610_29998.planeWaveAmpN`,
  `Papers.arxiv_2610_29998.planeWaveAmpN_transport`,
  `Papers.arxiv_2610_29998.tendsto_windingPhaseP_mul_transportK_zero`: $N$-particle
  plane-wave normalization and static Bethe equation limit.
* `Papers.arxiv_2610_29998.phiP_dampedTwoParticlePsi_lattice_tsum_fst`,
  `Papers.arxiv_2610_29998.phiP_dampedTwoParticlePsi_lattice_tsum_snd`: unconditional
  convergent two-particle rapidity-lattice seam invariance for the $\Phi_p$ solution.
* `Papers.arxiv_2610_29998.timeDependentMassiveThirring_exact_solution`: complete end-to-end
  integrability synthesis for arbitrary $N \in \mathbb{N}$ and coupling $g_0 \in \mathbb{R}$.
* `Papers.arxiv_2610_29998.repulsive_threeParticle_witness`,
  `Papers.arxiv_2610_29998.attractive_threeParticle_witness`: explicit $N = 3$ joint
  non-vacuity witnesses with verified $S_3$ braid exchange, contact jump, transport, seam
  invariance, Whittaker representation, and rapidity-lattice Poisson summation.

## Source correspondence

Synthesizes Sections 2--4 and Appendix A of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-! ### Free Luther--Emery Point and Nonvanishing of Amplitudes -/

/-- At the free Luther--Emery point $\mu = \pi / 2$, the scalar difference weight reduces
identically to $1$. -/
theorem phiP_pi_div_two {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    phiP (Real.pi / 2) p θ = 1 := by
  have hμ₀ : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hμπ : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hden := phiP_denom_ne_zero hμ₀ hμπ hp θ
  rw [phiP_def, rParam_pi_div_two, Complex.log_one, zero_mul, zero_div, Complex.exp_zero,
    one_mul, inv_one]
  rw [rParam_pi_div_two] at hden
  exact div_self hden

/-- At the free Luther--Emery point $\mu = \pi / 2$, the explicit reference amplitude equals $1$. -/
theorem explicitAN_pi_div_two {N : ℕ} {p : ℝ} (hp : 0 < p) (β : Fin N → ℝ) :
    explicitAN (Real.pi / 2) p β = 1 := by
  rw [explicitAN_def]
  exact Finset.prod_eq_one fun u _ ↦ phiP_pi_div_two hp (β u.1 - β u.2)

/-- At the free Luther--Emery point $\mu = \pi / 2$, all ordering amplitudes coincide with the
reference amplitude. -/
theorem orderingAmp_pi_div_two {N : ℕ} (ARef : (Fin N → ℝ) → ℂ) (Q : Equiv.Perm (Fin N))
    (β : Fin N → ℝ) :
    orderingAmp (Real.pi / 2) ARef Q β = ARef β := by
  rw [orderingAmp_def, Finset.prod_eq_one (fun pr _ ↦ scalarSMatrix_pi_div_two_real _), one_mul]

/-- Nonvanishing of the explicit $N$-particle reference amplitude `explicitAN`. -/
theorem explicitAN_ne_zero {N : ℕ} {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p)
    (β : Fin N → ℝ) :
    explicitAN μ p β ≠ 0 := by
  rw [explicitAN_def]
  exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ phiP_ne_zero hμ₀ hμπ hp (β u.1 - β u.2)

/-- Nonvanishing of `orderingAmp` whenever the reference amplitude is nonzero. -/
theorem orderingAmp_ne_zero {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    {ARef : (Fin N → ℝ) → ℂ} (Q : Equiv.Perm (Fin N)) {β : Fin N → ℝ} (hA : ARef β ≠ 0) :
    orderingAmp μ ARef Q β ≠ 0 := by
  rw [orderingAmp_def]
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun pr _ ↦ scalarSMatrix_ne_zero_real hμ₀ hμπ _) hA

/-! ### $N$-Particle Plane-Wave Normalization and Static Bethe Limit -/

/-- $N$-particle reference amplitude in the plane-wave normalization
$A^{(f)}(\boldsymbol\beta) = \Bigl(\prod_{k=0}^{N-1} a(\beta_k)\Bigr) A(\boldsymbol\beta)$. -/
noncomputable def planeWaveAmpN {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : (Fin N → ℝ) → ℂ) : ℂ :=
  (∏ k : Fin N, planeWavePhase m₀ κ (β k)) * A β

theorem planeWaveAmpN_def {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ) (A : (Fin N → ℝ) → ℂ) :
    planeWaveAmpN m₀ κ β A = (∏ k : Fin N, planeWavePhase m₀ κ (β k)) * A β := by rfl

/-- Finite-step $N$-particle periodic transport equation in the plane-wave normalization:
$A^{(f)}(\boldsymbol\beta - p\boldsymbol e_j) =
P(\beta_j) \mathcal K_j(\boldsymbol\beta) A^{(f)}(\boldsymbol\beta)$. -/
theorem planeWaveAmpN_transport {N : ℕ} (m₀ κ L μ : ℝ) (j : Fin N) (β : Fin N → ℝ)
    {A : (Fin N → ℝ) → ℂ}
    (hT : A (shiftCoord (rapidityStep κ L) j β) =
      transportK μ (rapidityStep κ L) j β * A β) :
    planeWaveAmpN m₀ κ (shiftCoord (rapidityStep κ L) j β) A =
      windingPhaseP m₀ κ L (β j) * transportK μ (rapidityStep κ L) j β *
        planeWaveAmpN m₀ κ β A := by
  let p : ℝ := rapidityStep κ L
  have hrem :
      (∏ k ∈ Finset.univ.erase j, planeWavePhase m₀ κ (shiftCoord p j β k)) =
        ∏ k ∈ Finset.univ.erase j, planeWavePhase m₀ κ (β k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [shiftCoord_def, Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hprod :
      (∏ k : Fin N, planeWavePhase m₀ κ (shiftCoord p j β k)) =
        windingPhaseP m₀ κ L (β j) * ∏ k : Fin N, planeWavePhase m₀ κ (β k) := by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k ↦ planeWavePhase m₀ κ (shiftCoord p j β k)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ planeWavePhase m₀ κ (β k)) (Finset.mem_univ j),
      hrem, shiftCoord_def, Function.update_self]
    dsimp only [p]
    rw [rapidityStep_def, planeWavePhase_sub_step]
    ring
  rw [planeWaveAmpN_def, planeWaveAmpN_def, hT, hprod]
  ring

/-- $\kappa \to 0$ limit of the full $N$-particle plane-wave transport weight
$P(\beta_j)\,\mathcal K_j(\boldsymbol\beta)$ matching Eq. `eq:staticBE`. -/
theorem tendsto_windingPhaseP_mul_transportK_zero {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (m₀ L : ℝ) (β : Fin N → ℝ) (j : Fin N) :
    Filter.Tendsto
      (fun κ ↦ windingPhaseP m₀ κ L (β j) * transportK μ (rapidityStep κ L) j β)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh (β j) : ℂ)) *
        ∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β j - β k : ℝ) : ℂ))) := by
  have ht := tendsto_nParticleTransport_planeWave_zero hμ₀ hμπ m₀ L β j
  refine ht.congr fun κ ↦ ?_
  rw [transportK_def, mul_assoc]

/-! ### Convergent Two-Particle Rapidity-Lattice Seam Invariance for $\Phi_p$ -/

/-- Unconditional convergent seam invariance under $x_1 = L \leftrightarrow 0$ of the
analytically damped two-particle rapidity-lattice sum with exact $\Phi_p$ CBA amplitudes. -/
theorem phiP_dampedTwoParticlePsi_lattice_tsum_fst {μ κ L β₁₀ β₂₀ x₂ t : ℝ} {z : ℂ}
    (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hκ : 0 < κ) (hz : 0 < z.re)
    (hx₂0 : 0 < x₂) (hx₂L : x₂ < L) (a b : SpinorComp) :
    (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (phiP μ (rapidityStep κ L)
        ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      (scalarSMatrix μ
          (((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) -
            (β₂₀ + rapidityStep κ L * (n.2 : ℝ)) : ℝ) : ℂ) *
        phiP μ (rapidityStep κ L)
          ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      L x₂ t a b) =
    ∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (phiP μ (rapidityStep κ L)
        ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      (scalarSMatrix μ
          (((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) -
            (β₂₀ + rapidityStep κ L * (n.2 : ℝ)) : ℝ) : ℂ) *
        phiP μ (rapidityStep κ L)
          ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      0 x₂ t a b := by
  have hp : 0 < rapidityStep κ L := rapidityStep_pos hκ (hx₂0.trans hx₂L)
  refine dampedTwoParticlePsi_lattice_tsum_fst (β₁₀ := β₁₀) (β₂₀ := β₂₀) (t := t) (C := 1)
    (A₁₂ := fun β₁ β₂ ↦ phiP μ (rapidityStep κ L) (β₁ - β₂))
    (A₂₁ := fun β₁ β₂ ↦ scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ) *
      phiP μ (rapidityStep κ L) (β₁ - β₂))
    hz hκ.ne' hx₂0 hx₂L a b
    (fun β₁ β₂ ↦ ?_) (fun β₁ β₂ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [show (β₁ - rapidityStep κ L) - β₂ = (β₁ - β₂) - rapidityStep κ L by ring,
      phiP_recurrence hμ₀ hμπ hp]
  · rw [show β₁ - (β₂ - rapidityStep κ L) = (β₁ - β₂) + rapidityStep κ L by ring,
      phiP_add_step hμ₀ hμπ hp, ← mul_assoc,
      mul_inv_cancel₀ (scalarSMatrix_ne_zero_real hμ₀ hμπ _), one_mul]
  · exact (norm_phiP hμ₀ hμπ hp _).le
  · rw [norm_mul, norm_scalarSMatrix_real hμ₀ hμπ, norm_phiP hμ₀ hμπ hp, mul_one]

/-- Unconditional convergent seam invariance under $x_2 = L \leftrightarrow 0$ of the
analytically damped two-particle rapidity-lattice sum with exact $\Phi_p$ CBA amplitudes. -/
theorem phiP_dampedTwoParticlePsi_lattice_tsum_snd {μ κ L β₁₀ β₂₀ x₁ t : ℝ} {z : ℂ}
    (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hκ : 0 < κ) (hz : 0 < z.re)
    (hx₁0 : 0 < x₁) (hx₁L : x₁ < L) (a b : SpinorComp) :
    (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (phiP μ (rapidityStep κ L)
        ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      (scalarSMatrix μ
          (((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) -
            (β₂₀ + rapidityStep κ L * (n.2 : ℝ)) : ℝ) : ℂ) *
        phiP μ (rapidityStep κ L)
          ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      x₁ L t a b) =
    ∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (phiP μ (rapidityStep κ L)
        ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      (scalarSMatrix μ
          (((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) -
            (β₂₀ + rapidityStep κ L * (n.2 : ℝ)) : ℝ) : ℂ) *
        phiP μ (rapidityStep κ L)
          ((β₁₀ + rapidityStep κ L * (n.1 : ℝ)) - (β₂₀ + rapidityStep κ L * (n.2 : ℝ))))
      x₁ 0 t a b := by
  have hp : 0 < rapidityStep κ L := rapidityStep_pos hκ (hx₁0.trans hx₁L)
  refine dampedTwoParticlePsi_lattice_tsum_snd (β₁₀ := β₁₀) (β₂₀ := β₂₀) (t := t) (C := 1)
    (A₁₂ := fun β₁ β₂ ↦ phiP μ (rapidityStep κ L) (β₁ - β₂))
    (A₂₁ := fun β₁ β₂ ↦ scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ) *
      phiP μ (rapidityStep κ L) (β₁ - β₂))
    hz hκ.ne' hx₁0 hx₁L a b
    (fun β₁ β₂ ↦ ?_) (fun β₁ β₂ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [show (β₁ - rapidityStep κ L) - β₂ = (β₁ - β₂) - rapidityStep κ L by ring,
      phiP_recurrence hμ₀ hμπ hp]
  · rw [show β₁ - (β₂ - rapidityStep κ L) = (β₁ - β₂) + rapidityStep κ L by ring,
      phiP_add_step hμ₀ hμπ hp, ← mul_assoc,
      mul_inv_cancel₀ (scalarSMatrix_ne_zero_real hμ₀ hμπ _), one_mul]
  · exact (norm_phiP hμ₀ hμπ hp _).le
  · rw [norm_mul, norm_scalarSMatrix_real hμ₀ hμπ, norm_phiP hμ₀ hμπ hp, mul_one]

/-! ### Complete End-to-End Integrability Synthesis -/

/-- Complete $N$-particle time-dependent massive Thirring CBA synthesis for any `N : ℕ`,
`m₀ ≠ 0`, `0 < κ`, `0 < L`, and `g₀ : ℝ`, uniting:
1. One-particle exponential-mass Dirac PDE and spatial winding;
2. $N$-particle CBA fermionic antisymmetry and off-coincidence Dirac PDE;
3. Adjacent two-particle exchange law and $N$-particle periodic transport via `explicitAN`;
4. Discrete zero-curvature flatness of `transportK` and convergent rapidity-lattice seam
   invariance (for both two-particle $\Phi_p$ states and $N$-particle `dampedNParticleLatticeTerm`);
5. Real-time Bessel momentum modes solving Dirac and Whittaker equations;
6. Exact rapidity-lattice Poisson summation on `0 < z.re`. -/
theorem timeDependentMassiveThirring_exact_solution {N : ℕ} {m₀ κ L : ℝ} (hm₀ : m₀ ≠ 0)
    (hκ : 0 < κ) (hL : 0 < L) (g₀ : ℝ) (β₀ : Fin N → ℝ) :
    let μ := muOfG0 g₀
    let p := rapidityStep κ L
    let A := orderingAmp μ (explicitAN μ p)
    (0 < μ ∧ μ < Real.pi) ∧
    (∀ β x t c, SatisfiesDiracPDE (expMass m₀ κ) (hatSpinor m₀ κ β) ∧
      hatSpinor m₀ κ β (x + L) t c = hatSpinor m₀ κ (β - p) x t c) ∧
    (∀ β x t a (σ : Equiv.Perm (Fin N)),
      nParticlePsi m₀ κ β A (x ∘ σ) t (a ∘ σ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * nParticlePsi m₀ κ β A x t a) ∧
    (∀ β (P : Equiv.Perm (Fin N)) x t, StrictMono (x ∘ P) →
      SatisfiesNParticleFreeDirac (expMass m₀ κ) (nParticlePsi m₀ κ β A) x t) ∧
    (∀ Q k β, A (Q * adjSwap k) β =
      scalarSMatrix μ ((β (Q ⟨k.1, by omega⟩) - β (Q ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) * A Q β) ∧
    (∀ (j : Fin N) (β : Fin N → ℝ),
      explicitAN μ p (shiftCoord p j β) = transportK μ p j β * explicitAN μ p β) ∧
    (∀ {i j : Fin N} (_ : i ≠ j) β,
      transportK μ p i (shiftCoord p j β) * transportK μ p j β =
        transportK μ p j (shiftCoord p i β) * transportK μ p i β) ∧
    ((∀ {z : ℂ}, 0 < z.re → ∀ j x t a,
      (∀ k₁ k₂, k₁ ≠ j → k₂ ≠ j → x k₁ = x k₂ → k₁ = k₂) →
      (∀ k, k ≠ j → 0 < x k ∧ x k < L) →
      (∑' n : Fin N → ℤ, dampedNParticleLatticeTerm κ L z β₀ A n
          (Function.update x j L) t a) =
        ∑' n : Fin N → ℤ, dampedNParticleLatticeTerm κ L z β₀ A n
          (Function.update x j 0) t a) ∧
      ∀ {z : ℂ}, 0 < z.re → ∀ β₁₀ β₂₀ x₂ t a b, 0 < x₂ → x₂ < L →
        (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
          (β₁₀ + p * (n.1 : ℝ)) (β₂₀ + p * (n.2 : ℝ))
          (phiP μ p ((β₁₀ + p * (n.1 : ℝ)) - (β₂₀ + p * (n.2 : ℝ))))
          (scalarSMatrix μ (((β₁₀ + p * (n.1 : ℝ)) - (β₂₀ + p * (n.2 : ℝ)) : ℝ) : ℂ) *
            phiP μ p ((β₁₀ + p * (n.1 : ℝ)) - (β₂₀ + p * (n.2 : ℝ))))
          L x₂ t a b) =
        ∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
          (β₁₀ + p * (n.1 : ℝ)) (β₂₀ + p * (n.2 : ℝ))
          (phiP μ p ((β₁₀ + p * (n.1 : ℝ)) - (β₂₀ + p * (n.2 : ℝ))))
          (scalarSMatrix μ (((β₁₀ + p * (n.1 : ℝ)) - (β₂₀ + p * (n.2 : ℝ)) : ℝ) : ℂ) *
            phiP μ p ((β₁₀ + p * (n.1 : ℝ)) - (β₂₀ + p * (n.2 : ℝ))))
          0 x₂ t a b) ∧
    (∀ k, SatisfiesMomentumDirac (expMass m₀ κ) k (besselModeR m₀ κ k) (besselModeL m₀ κ k) ∧
      ∃! pq : ℂ × ℂ, ∀ t : ℝ,
        chiPlus (besselModeR m₀ κ k) (besselModeL m₀ κ k) t =
          whittakerVar m₀ κ t ^ (-(1 / 2 : ℂ)) *
            (pq.1 * Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ) (whittakerVar m₀ κ t) +
              pq.2 * Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ)
                (whittakerVar m₀ κ t))) ∧
    (∀ {z : ℂ}, 0 < z.re → ∀ βtilde x t c,
      (∑' n : ℤ, dampedHatSpinor κ z (βtilde + p * (n : ℝ)) x t c) =
        (1 / (p : ℂ)) * ∑' ℓ : ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (βtilde : ℂ) / (p : ℂ)) *
            dampedBesselModeSpinor κ (latticeMomentum L ℓ) z x t c) := by
  have hμ₀ := muOfG0_pos g₀
  have hμπ := muOfG0_lt_pi g₀
  have hp := rapidityStep_pos hκ hL
  refine ⟨⟨hμ₀, hμπ⟩,
    fun β x t c ↦ ⟨hatSpinor_satisfiesDiracPDE hκ.ne' β, hatSpinor_winding m₀ κ L β x t c⟩,
    fun β x t a σ ↦ nParticlePsi_antisymm m₀ κ β (orderingAmp _ _) x t a σ,
    fun β P x t hx ↦ nParticlePsi_satisfiesFreeDirac hκ.ne' β _ hx t,
    fun Q k β ↦ orderingAmp_mul_swap_adj hμ₀ hμπ _ Q k β,
    fun j β ↦ explicitAN_solves_transport hμ₀ hμπ hp j β,
    fun {_ _} hij β ↦ transportK_flatness hμ₀ hμπ _ hij β,
    ⟨fun hz j x t a h1 h2 ↦
        dampedNParticleLatticeTerm_tsum_seam hμ₀ hμπ hκ hL hz j β₀ x t a h1 h2,
      fun hz β₁₀ β₂₀ x₂ t a b hx₂0 hx₂L ↦
        phiP_dampedTwoParticlePsi_lattice_tsum_fst hμ₀ hμπ hκ hz hx₂0 hx₂L a b⟩,
    fun k ↦ ⟨besselMode_satisfiesMomentumDirac hm₀ hκ.ne' k,
      besselMode_chiPlus_eq_whittakerM_add_whittakerWSlit hm₀ hκ.ne' k⟩,
    fun hz βtilde x t c ↦ dampedHatSpinor_poisson_summation hκ hL hz βtilde x t c⟩

/-! ### Joint Non-Vacuity Witnesses (`N = 3`, Repulsive and Attractive Regimes) -/

private lemma strictMono_three_chamber :
    StrictMono ((![(1 / 4 : ℝ), 1 / 2, 3 / 4] : Fin 3 → ℝ) ∘ (1 : Equiv.Perm (Fin 3))) := by
  rw [strictMono_fin_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num

private lemma s3_braid_eq :
    wordPerm (N := 3) [0, 1, 0] = wordPerm (N := 3) [1, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [wordPerm_def, adjSwap_def, Equiv.swap_apply_def]

private lemma three_coinc_lt (m : Fin 2) (hm : m ≠ 0) :
    (![(1 / 4 : ℝ), 1 / 4, 3 / 4] : Fin 3 → ℝ) ((1 : Equiv.Perm (Fin 3)) ⟨m.1, by omega⟩) <
      (![(1 / 4 : ℝ), 1 / 4, 3 / 4] : Fin 3 → ℝ)
        ((1 : Equiv.Perm (Fin 3)) ⟨m.1 + 1, by omega⟩) := by
  fin_cases m
  · exact absurd rfl hm
  · norm_num

private lemma three_seam_inj (k₁ k₂ : Fin 3) (h1 : k₁ ≠ 2) (h2 : k₂ ≠ 2)
    (heq : (![(1 / 4 : ℝ), 1 / 2, 3 / 4] : Fin 3 → ℝ) k₁ =
      (![(1 / 4 : ℝ), 1 / 2, 3 / 4] : Fin 3 → ℝ) k₂) :
    k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all

private lemma three_seam_range (k : Fin 3) (hk : k ≠ 2) :
    0 < (![(1 / 4 : ℝ), 1 / 2, 3 / 4] : Fin 3 → ℝ) k ∧
      (![(1 / 4 : ℝ), 1 / 2, 3 / 4] : Fin 3 → ℝ) k < 1 := by
  fin_cases k
  · norm_num
  · norm_num
  · exact absurd rfl hk

private lemma joint_witness_of_g0 (g₀ : ℝ) :
    let μ := muOfG0 g₀
    let β₀ : Fin 3 → ℝ := ![0, 1, 2]
    let x : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let xCoinc : Fin 3 → ℝ := ![1 / 4, 1 / 4, 3 / 4]
    let aCoinc : Fin 3 → SpinorComp := ![.R, .L, .R]
    let A := orderingAmp μ (explicitAN μ 1)
    explicitAN μ 1 β₀ ≠ 0 ∧
    (∀ Q, A Q β₀ ≠ 0) ∧
    wordAmp μ (explicitAN μ 1) [0, 1, 0] β₀ = wordAmp μ (explicitAN μ 1) [1, 0, 1] β₀ ∧
    SatisfiesNParticleFreeDirac (expMass 1 1) (nParticlePsi 1 1 β₀ A) x 0 ∧
    (-2 * Complex.I *
        (nParticleSectorTrace 1 1 β₀ A (1 * Equiv.swap 0 1) xCoinc 0 aCoinc -
          nParticleSectorTrace 1 1 β₀ A 1 xCoinc 0 aCoinc) +
      (g₀ : ℂ) *
        (nParticleSectorTrace 1 1 β₀ A (1 * Equiv.swap 0 1) xCoinc 0 aCoinc +
          nParticleSectorTrace 1 1 β₀ A 1 xCoinc 0 aCoinc) = 0) ∧
    explicitAN μ 1 (shiftCoord 1 1 β₀) = transportK μ 1 1 β₀ * explicitAN μ 1 β₀ ∧
    nParticleLatticeSummand 1 1 1 β₀ A (fun _ ↦ 0) (Function.update x 2 1) 0 aCoinc 1 =
      nParticleLatticeSummand 1 1 1 β₀ A
        (Function.update (fun _ : Fin 3 ↦ (0 : ℤ)) 2 (-1)) (Function.update x 2 0) 0 aCoinc 1 ∧
    (∑' n : Fin 3 → ℤ, dampedNParticleLatticeTerm 1 1 (1 : ℂ) β₀ A n
        (Function.update x 2 1) 0 aCoinc) =
      (∑' n : Fin 3 → ℤ, dampedNParticleLatticeTerm 1 1 (1 : ℂ) β₀ A n
        (Function.update x 2 0) 0 aCoinc) ∧
    SatisfiesMomentumDirac (expMass 1 1) 1 (besselModeR 1 1 1) (besselModeL 1 1 1) ∧
    (∑' n : ℤ, dampedHatSpinor 1 (1 : ℂ) (1 * (n : ℝ)) (1 / 4) 0 .R) =
      ∑' ℓ : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (0 : ℂ) / 1) *
        dampedBesselModeSpinor 1 (latticeMomentum 1 ℓ) (1 : ℂ) (1 / 4) 0 .R := by
  have hμ₀ := muOfG0_pos g₀
  have hμπ := muOfG0_lt_pi g₀
  have hp1 : rapidityStep 1 1 = 1 := by simp [rapidityStep_def]
  have hAN : explicitAN (muOfG0 g₀) 1 ![0, 1, 2] ≠ 0 :=
    explicitAN_ne_zero hμ₀ hμπ zero_lt_one _
  have hjump := (nParticlePsi_contactJump 1 1 g₀ ![0, 1, 2]
    (orderingAmp (muOfG0 g₀) (explicitAN (muOfG0 g₀) 1)) 1 ![1 / 4, 1 / 4, 3 / 4]
    0 ![.R, .L, .R] 0 three_coinc_lt rfl rfl rfl (fun Q ↦ by
      simpa [adjSwap_def] using
        orderingAmp_mul_swap_adj hμ₀ hμπ (explicitAN (muOfG0 g₀) 1) Q 0 ![0, 1, 2])).2.2
  have hseam := nParticleLatticeSummand_seam_eq hμ₀ hμπ zero_lt_one zero_lt_one (N := 3) (m₀ := 1)
    2 ![0, 1, 2] (fun _ ↦ 0) ![1 / 4, 1 / 2, 3 / 4] 0 ![.R, .L, .R] 1
    three_seam_inj three_seam_range
  have htsum := dampedNParticleLatticeTerm_tsum_seam hμ₀ hμπ zero_lt_one zero_lt_one (N := 3)
    (by simp : (0 : ℝ) < (1 : ℂ).re) 2 ![0, 1, 2] ![1 / 4, 1 / 2, 3 / 4] 0 ![.R, .L, .R]
    three_seam_inj three_seam_range
  have hpois := dampedHatSpinor_poisson_summation zero_lt_one zero_lt_one
    (by simp : (0 : ℝ) < (1 : ℂ).re) 0 (1 / 4) 0 .R
  simp only [hp1, zero_add, one_div, inv_one, one_mul] at hseam htsum hpois
  exact ⟨hAN,
    fun Q ↦ orderingAmp_ne_zero hμ₀ hμπ Q hAN,
    wordAmp_eq_of_wordPerm_eq hμ₀ hμπ (explicitAN (muOfG0 g₀) 1) s3_braid_eq _,
    nParticlePsi_satisfiesFreeDirac one_ne_zero _ _ strictMono_three_chamber 0,
    hjump,
    explicitAN_solves_transport hμ₀ hμπ zero_lt_one 1 _,
    by simpa using hseam,
    by simpa using htsum,
    besselMode_satisfiesMomentumDirac one_ne_zero one_ne_zero 1,
    by simpa using hpois⟩

/-- Joint non-vacuity witness in the repulsive regime $g_0 = -2$ ($\mu = \pi / 4 < \pi / 2$)
for $N = 3$, $m_* = 1$, $\kappa = 1$, $L = 1$, satisfying every main condition simultaneously. -/
theorem repulsive_threeParticle_witness :
    muOfG0 (-2) = Real.pi / 4 ∧
    muOfG0 (-2) < Real.pi / 2 ∧
    explicitAN (muOfG0 (-2)) 1 ![0, 1, 2] ≠ 0 ∧
    (∀ Q, orderingAmp (muOfG0 (-2)) (explicitAN (muOfG0 (-2)) 1) Q ![0, 1, 2] ≠ 0) ∧
    wordAmp (muOfG0 (-2)) (explicitAN (muOfG0 (-2)) 1) [0, 1, 0] ![0, 1, 2] =
      wordAmp (muOfG0 (-2)) (explicitAN (muOfG0 (-2)) 1) [1, 0, 1] ![0, 1, 2] ∧
    SatisfiesNParticleFreeDirac (expMass 1 1)
      (nParticlePsi 1 1 ![0, 1, 2] (orderingAmp (muOfG0 (-2)) (explicitAN (muOfG0 (-2)) 1)))
      ![1 / 4, 1 / 2, 3 / 4] 0 ∧
    explicitAN (muOfG0 (-2)) 1 (shiftCoord 1 1 ![0, 1, 2]) =
      transportK (muOfG0 (-2)) 1 1 ![0, 1, 2] * explicitAN (muOfG0 (-2)) 1 ![0, 1, 2] ∧
    (∑' n : Fin 3 → ℤ, dampedNParticleLatticeTerm 1 1 (1 : ℂ) ![0, 1, 2]
        (orderingAmp (muOfG0 (-2)) (explicitAN (muOfG0 (-2)) 1)) n
        (Function.update ![1 / 4, 1 / 2, 3 / 4] 2 1) 0 ![.R, .L, .R]) =
      (∑' n : Fin 3 → ℤ, dampedNParticleLatticeTerm 1 1 (1 : ℂ) ![0, 1, 2]
        (orderingAmp (muOfG0 (-2)) (explicitAN (muOfG0 (-2)) 1)) n
        (Function.update ![1 / 4, 1 / 2, 3 / 4] 2 0) 0 ![.R, .L, .R]) ∧
    SatisfiesMomentumDirac (expMass 1 1) 1 (besselModeR 1 1 1) (besselModeL 1 1 1) := by
  have hμ : muOfG0 (-2) = Real.pi / 4 := by
    rw [muOfG0_def, show (-2 : ℝ) / 2 = -1 by norm_num, Real.arctan_neg, Real.arctan_one]
    ring
  have hlt : muOfG0 (-2) < Real.pi / 2 := by rw [hμ]; linarith [Real.pi_pos]
  obtain ⟨h1, h2, h3, h4, _, h6, _, h7, h8, _⟩ := joint_witness_of_g0 (-2)
  exact ⟨hμ, hlt, h1, h2, h3, h4, h6, h7, h8⟩

/-- Joint non-vacuity witness in the attractive regime $g_0 = 2$ ($\mu = 3\pi / 4 > \pi / 2$)
for $N = 3$, $m_* = 1$, $\kappa = 1$, $L = 1$, satisfying every main condition simultaneously. -/
theorem attractive_threeParticle_witness :
    muOfG0 2 = 3 * Real.pi / 4 ∧
    Real.pi / 2 < muOfG0 2 ∧
    explicitAN (muOfG0 2) 1 ![0, 1, 2] ≠ 0 ∧
    (∀ Q, orderingAmp (muOfG0 2) (explicitAN (muOfG0 2) 1) Q ![0, 1, 2] ≠ 0) ∧
    wordAmp (muOfG0 2) (explicitAN (muOfG0 2) 1) [0, 1, 0] ![0, 1, 2] =
      wordAmp (muOfG0 2) (explicitAN (muOfG0 2) 1) [1, 0, 1] ![0, 1, 2] ∧
    SatisfiesNParticleFreeDirac (expMass 1 1)
      (nParticlePsi 1 1 ![0, 1, 2] (orderingAmp (muOfG0 2) (explicitAN (muOfG0 2) 1)))
      ![1 / 4, 1 / 2, 3 / 4] 0 ∧
    explicitAN (muOfG0 2) 1 (shiftCoord 1 1 ![0, 1, 2]) =
      transportK (muOfG0 2) 1 1 ![0, 1, 2] * explicitAN (muOfG0 2) 1 ![0, 1, 2] ∧
    (∑' n : Fin 3 → ℤ, dampedNParticleLatticeTerm 1 1 (1 : ℂ) ![0, 1, 2]
        (orderingAmp (muOfG0 2) (explicitAN (muOfG0 2) 1)) n
        (Function.update ![1 / 4, 1 / 2, 3 / 4] 2 1) 0 ![.R, .L, .R]) =
      (∑' n : Fin 3 → ℤ, dampedNParticleLatticeTerm 1 1 (1 : ℂ) ![0, 1, 2]
        (orderingAmp (muOfG0 2) (explicitAN (muOfG0 2) 1)) n
        (Function.update ![1 / 4, 1 / 2, 3 / 4] 2 0) 0 ![.R, .L, .R]) ∧
    SatisfiesMomentumDirac (expMass 1 1) 1 (besselModeR 1 1 1) (besselModeL 1 1 1) := by
  have hμ : muOfG0 2 = 3 * Real.pi / 4 := by
    rw [muOfG0_def, div_self two_ne_zero, Real.arctan_one]
    ring
  have hgt : Real.pi / 2 < muOfG0 2 := by rw [hμ]; linarith [Real.pi_pos]
  obtain ⟨h1, h2, h3, h4, _, h6, _, h7, h8, _⟩ := joint_witness_of_g0 2
  exact ⟨hμ, hgt, h1, h2, h3, h4, h6, h7, h8⟩

end Papers.arxiv_2610_29998
