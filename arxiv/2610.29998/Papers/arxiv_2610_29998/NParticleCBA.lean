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

public import Papers.arxiv_2610_29998.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# N-Particle Coordinate Bethe Wavefunction and Off-Coincidence Dirac PDE

Formalization of the $N$-particle coordinate Bethe ansatz wavefunction construction in Section 4.2
of Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the
Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`), under standard Lean axioms:
ordering-sector indicators $\Theta_Q(\boldsymbol{x})$, the totally antisymmetric $N$-particle
wavefunction $\Psi_{\boldsymbol{\beta}}$, open-chamber sector reduction, and the off-coincidence
$N$-particle free Dirac Schr\"odinger PDE.

## Main declarations

* `Papers.arxiv_2610_29998.orderingIndicator`: configuration-space chamber indicator $\Theta_Q$.
* `Papers.arxiv_2610_29998.strictMono_perm_eq`: uniqueness of the ordering permutation on a
  strictly ordered configuration.
* `Papers.arxiv_2610_29998.nParticlePsi`, `Papers.arxiv_2610_29998.nParticlePsi_antisymm`,
  `Papers.arxiv_2610_29998.nParticleSectorTrace`,
  `Papers.arxiv_2610_29998.nParticlePsi_eq_sector`: $N$-particle CBA wavefunction, total
  fermionic antisymmetry, and open-chamber evaluation.
* `Papers.arxiv_2610_29998.SatisfiesNParticleFreeDirac`,
  `Papers.arxiv_2610_29998.nParticlePsi_satisfiesFreeDirac`: off-coincidence $N$-particle
  free Dirac Schr\"odinger equation on every strict chamber.

## Source correspondence

Formalizes lines 1051--1073 of `NewversionMT_JHEP.tex`
(`arXiv:2610.29998v1`): `\label{sec:N}`, `orderingIndicator`,
`nParticlePsi`, `nParticlePsi_antisymm`, `nParticleSectorTrace`, `nParticlePsi_eq_sector`,
`SatisfiesNParticleFreeDirac`, `nParticlePsi_satisfiesFreeDirac`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-- Configuration-space ordering indicator
$\Theta_Q(\boldsymbol{x}) = \prod_{i=0}^{N-2} \theta(x_{Q(i+1)} - x_{Q(i)})$ selecting the
strict chamber $x_{Q(0)} < x_{Q(1)} < \cdots < x_{Q(N-1)}$. -/
noncomputable def orderingIndicator {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : ℂ :=
  ∏ i : Fin (N - 1), heaviside (x (Q ⟨i.1 + 1, by omega⟩) - x (Q ⟨i.1, by omega⟩))

theorem orderingIndicator_def {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    orderingIndicator Q x =
      ∏ i : Fin (N - 1), heaviside (x (Q ⟨i.1 + 1, by omega⟩) - x (Q ⟨i.1, by omega⟩)) := by
  rfl

/-- Characterization of `StrictMono` on `Fin N → ℝ` via adjacent steps. -/
theorem strictMono_fin_iff_lt_succ {N : ℕ} (f : Fin N → ℝ) :
    StrictMono f ↔
      ∀ i : Fin (N - 1), f ⟨i.1, by omega⟩ < f ⟨i.1 + 1, by omega⟩ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ i ↦ Fin.elim0 i, fun _ a _ hab ↦ absurd hab (Fin.elim0 a)⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Fin.strictMono_iff_lt_succ]
    rfl

/-- Uniqueness of a permutation making `x ∘ P` strictly monotone. -/
theorem strictMono_perm_eq {N : ℕ} {x : Fin N → ℝ} {P Q : Equiv.Perm (Fin N)}
    (hP : StrictMono (x ∘ P)) (hQ : StrictMono (x ∘ Q)) : Q = P := by
  ext i
  let j := P.symm (Q i)
  have hj : P j = Q i := P.apply_symm_apply (Q i)
  have him : (Finset.Iio i).image (x ∘ Q) = (Finset.Iio j).image (x ∘ P) := by
    ext y; simp only [Finset.mem_image, Finset.mem_Iio, Function.comp_apply]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hklt : (x ∘ P) (P.symm (Q k)) < (x ∘ P) j := by
        simp only [Function.comp_apply, P.apply_symm_apply, hj]
        exact hQ hk
      exact ⟨P.symm (Q k), hP.lt_iff_lt.mp hklt, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      have hklt : (x ∘ Q) (Q.symm (P k)) < (x ∘ Q) i := by
        simp only [Function.comp_apply, Q.apply_symm_apply, ← hj]
        exact hP hk
      exact ⟨Q.symm (P k), hQ.lt_iff_lt.mp hklt, by simp⟩
  have hc := congrArg Finset.card him
  rw [Finset.card_image_of_injective _ hQ.injective,
    Finset.card_image_of_injective _ hP.injective, Fin.card_Iio, Fin.card_Iio] at hc
  have hQeq : Q i = P i := hj.symm.trans (congrArg P (Fin.ext hc.symm))
  exact congrArg Fin.val hQeq

/-- Characterization of when `orderingIndicator Q x` equals `1`. -/
@[simp]
theorem orderingIndicator_eq_one_iff {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    orderingIndicator Q x = 1 ↔ StrictMono (x ∘ Q) := by
  rw [orderingIndicator_def, strictMono_fin_iff_lt_succ]
  constructor
  · intro h i
    by_contra hle; push Not at hle
    have hprod :
        ∏ j : Fin (N - 1), heaviside (x (Q ⟨j.1 + 1, by omega⟩) - x (Q ⟨j.1, by omega⟩)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (heaviside_of_nonpos (sub_nonpos.mpr hle))
    rw [hprod] at h; exact zero_ne_one h
  · exact fun h ↦ Finset.prod_eq_one fun i _ ↦ heaviside_of_pos (sub_pos.mpr (h i))

/-- Characterization of when `orderingIndicator Q x` equals `0`. -/
theorem orderingIndicator_eq_zero_iff {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    orderingIndicator Q x = 0 ↔ ¬ StrictMono (x ∘ Q) := by
  constructor
  · intro h hsm
    rw [(orderingIndicator_eq_one_iff Q x).mpr hsm] at h
    exact one_ne_zero h
  · intro hnsm
    rw [strictMono_fin_iff_lt_succ] at hnsm; push Not at hnsm
    obtain ⟨i, hi⟩ := hnsm
    rw [orderingIndicator_def]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (heaviside_of_nonpos (sub_nonpos.mpr hi))

theorem orderingIndicator_eq_zero_or_one {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    orderingIndicator Q x = 0 ∨ orderingIndicator Q x = 1 := by
  by_cases h : StrictMono (x ∘ Q)
  · exact Or.inr ((orderingIndicator_eq_one_iff Q x).mpr h)
  · exact Or.inl ((orderingIndicator_eq_zero_iff Q x).mpr h)

/-- Uniqueness of the active ordering sector: if $x_{P(0)} < \cdots < x_{P(N-1)}$, then
$\Theta_Q(\boldsymbol{x}) = \delta_{Q, P}$. -/
theorem orderingIndicator_unique {N : ℕ} {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    (hP : StrictMono (x ∘ P)) (Q : Equiv.Perm (Fin N)) :
    orderingIndicator Q x = if Q = P then 1 else 0 := by
  split_ifs with hQP
  · subst hQP; exact (orderingIndicator_eq_one_iff Q x).mpr hP
  · exact (orderingIndicator_eq_zero_iff Q x).mpr fun hQ ↦ hQP (strictMono_perm_eq hP hQ)

/-- $N$-particle coordinate Bethe-ansatz wavefunction
$\Psi_{\boldsymbol{\beta}}^{a_0 \cdots a_{N-1}}(\boldsymbol{x}, t) =
\mathcal{A}\!\left[\prod_j \widehat f_{\beta_j}^{a_j}(x_j, t)
\sum_{Q \in S_N} A_Q(\boldsymbol{\beta}) \Theta_Q(\boldsymbol{x})\right]$. -/
noncomputable def nParticlePsi {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) (t : ℝ)
    (a : Fin N → SpinorComp) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j))) *
    (∑ Q : Equiv.Perm (Fin N), A Q β * orderingIndicator Q (x ∘ σ))

theorem nParticlePsi_def {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) (t : ℝ)
    (a : Fin N → SpinorComp) :
    nParticlePsi m₀ κ β A x t a =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j))) *
        (∑ Q : Equiv.Perm (Fin N), A Q β * orderingIndicator Q (x ∘ σ)) := by rfl

/-- Total fermionic antisymmetry $\Psi(\boldsymbol{x} \circ \tau, t, \boldsymbol{a} \circ \tau)
= \mathrm{sgn}(\tau)\,\Psi(\boldsymbol{x}, t, \boldsymbol{a})$ for every
$\tau \in S_N$. -/
theorem nParticlePsi_antisymm {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) (t : ℝ)
    (a : Fin N → SpinorComp) (τ : Equiv.Perm (Fin N)) :
    nParticlePsi m₀ κ β A (x ∘ τ) t (a ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * nParticlePsi m₀ κ β A x t a := by
  rw [nParticlePsi_def, nParticlePsi_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) := by
    have h2 : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, ← Int.cast_mul, h2, Int.cast_one,
      one_mul]
  have hm : (Equiv.mulLeft τ) σ = τ * σ := rfl
  have hcomp : ((x ∘ τ) ∘ σ) = x ∘ (τ * σ) := rfl
  have hprod :
      (∏ j : Fin N, hatSpinor m₀ κ (β j) ((x ∘ τ) (σ j)) t ((a ∘ τ) (σ j))) =
        ∏ j : Fin N, hatSpinor m₀ κ (β j) (x ((τ * σ) j)) t (a ((τ * σ) j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ rfl
  rw [hsign, hcomp, hprod, hm]
  ring

/-- Sector reduction of `nParticlePsi` on the strict chamber $x_{P(0)} < \cdots < x_{P(N-1)}$. -/
noncomputable def nParticleSectorTrace {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * A (σ⁻¹ * P) β *
    ∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j))

theorem nParticleSectorTrace_def {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) :
    nParticleSectorTrace m₀ κ β A P x t a =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * A (σ⁻¹ * P) β *
        ∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)) := by rfl

/-- Reduction of the ordering sum inside `nParticlePsi` when $x_{P(0)} < \cdots < x_{P(N-1)}$. -/
theorem sum_orderingIndicator_eq {N : ℕ} (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ)
    (β : Fin N → ℝ) {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ} (hP : StrictMono (x ∘ P))
    (σ : Equiv.Perm (Fin N)) :
    ∑ Q : Equiv.Perm (Fin N), A Q β * orderingIndicator Q (x ∘ σ) = A (σ⁻¹ * P) β := by
  have hsm : StrictMono ((x ∘ σ) ∘ (σ⁻¹ * P)) := by
    have hcomp : ((x ∘ σ) ∘ (σ⁻¹ * P)) = x ∘ P := by ext i; simp
    rwa [hcomp]
  have hcongr : ∑ Q : Equiv.Perm (Fin N), A Q β * orderingIndicator Q (x ∘ σ) =
      ∑ Q : Equiv.Perm (Fin N), (if Q = σ⁻¹ * P then A Q β else 0) := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [orderingIndicator_unique hsm Q]; split_ifs <;> simp
  rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]

/-- Explicit chamber reduction of `nParticlePsi` whenever $x_{P(0)} < \cdots < x_{P(N-1)}$. -/
theorem nParticlePsi_eq_sector {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    (hP : StrictMono (x ∘ P)) (t : ℝ) (a : Fin N → SpinorComp) :
    nParticlePsi m₀ κ β A x t a =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * A (σ⁻¹ * P) β *
        ∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)) := by
  rw [nParticlePsi_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [sum_orderingIndicator_eq A β hP σ]; ring

/-- Off-coincidence $N$-particle free Dirac Schr\"odinger equation
$\mathrm{i}\partial_t \Psi = \sum_{k=0}^{N-1} h_k \Psi$ at configuration $(\boldsymbol{x}, t)$. -/
def SatisfiesNParticleFreeDirac {N : ℕ} (mb : ℝ → ℝ)
    (Ψ : (Fin N → ℝ) → ℝ → (Fin N → SpinorComp) → ℂ) (x : Fin N → ℝ) (t : ℝ) : Prop :=
  ∀ a : Fin N → SpinorComp,
    DifferentiableAt ℝ (fun s ↦ Ψ x s a) t ∧
    (∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ Ψ (Function.update x k y) t a) (x k)) ∧
    Complex.I * deriv (fun s ↦ Ψ x s a) t =
      ∑ k : Fin N, match a k with
        | .R =>
          -Complex.I *
              deriv (fun y ↦ Ψ (Function.update x k y) t (Function.update a k .R)) (x k) +
            Complex.I * (mb t : ℂ) * Ψ x t (Function.update a k .L)
        | .L =>
          Complex.I *
              deriv (fun y ↦ Ψ (Function.update x k y) t (Function.update a k .L)) (x k) -
            Complex.I * (mb t : ℂ) * Ψ x t (Function.update a k .R)

theorem SatisfiesNParticleFreeDirac_def {N : ℕ} (mb : ℝ → ℝ)
    (Ψ : (Fin N → ℝ) → ℝ → (Fin N → SpinorComp) → ℂ) (x : Fin N → ℝ) (t : ℝ) :
    SatisfiesNParticleFreeDirac mb Ψ x t ↔
      ∀ a : Fin N → SpinorComp,
        DifferentiableAt ℝ (fun s ↦ Ψ x s a) t ∧
        (∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ Ψ (Function.update x k y) t a) (x k)) ∧
        Complex.I * deriv (fun s ↦ Ψ x s a) t =
          ∑ k : Fin N, match a k with
            | .R =>
              -Complex.I *
                  deriv (fun y ↦ Ψ (Function.update x k y) t (Function.update a k .R)) (x k) +
                Complex.I * (mb t : ℂ) * Ψ x t (Function.update a k .L)
            | .L =>
              Complex.I *
                  deriv (fun y ↦ Ψ (Function.update x k y) t (Function.update a k .L)) (x k) -
                Complex.I * (mb t : ℂ) * Ψ x t (Function.update a k .R) := by rfl

private lemma hasDerivAt_hatSpinor_phase_x {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * y) : ℂ)))
      (Complex.I * (expMass m₀ κ t : ℂ) * (Real.sinh (β - κ * x) : ℂ) *
        Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
          (Real.cosh (β - κ * x) : ℂ))) x := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hu : HasDerivAt (fun y : ℝ ↦ β - κ * y) (-κ) x := by
    simpa using (hasDerivAt_const x β).fun_sub ((hasDerivAt_id x).const_mul κ)
  convert (hu.cosh.ofReal_comp.const_mul _).cexp using 1
  push_cast; field_simp [hκC]

private lemma hasDerivAt_hatSpinor_x {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) (c : SpinorComp) :
    HasDerivAt (fun y ↦ hatSpinor m₀ κ β y t c)
      ((match c with
        | .R => -(κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
            (Real.sinh (β - κ * x) : ℂ)
        | .L => (κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
            (Real.sinh (β - κ * x) : ℂ)) * hatSpinor m₀ κ β x t c) x := by
  have hQ := hasDerivAt_hatSpinor_phase_x (m₀ := m₀) hκ β x t
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hu : HasDerivAt (fun y : ℝ ↦ (β : ℂ) - (κ : ℂ) * (y : ℂ)) (-(κ : ℂ)) x := by
    simpa using (hasDerivAt_const x (β : ℂ)).fun_sub (h1.const_mul (κ : ℂ))
  cases c
  · simp only [hatSpinor_apply_R]
    convert ((hu.div_const 2).cexp.const_mul (Complex.exp ((κ : ℂ) * (t : ℂ) / 2))).mul
      hQ using 1; ring
  · simp only [hatSpinor_apply_L]
    have huNeg : HasDerivAt (fun y : ℝ ↦ -((β : ℂ) - (κ : ℂ) * (y : ℂ)) / 2) ((κ : ℂ) / 2) x := by
      simpa using hu.fun_neg.div_const 2
    convert (huNeg.cexp.const_mul (-Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2))).mul
      hQ using 1; ring

private lemma hasDerivAt_hatSpinor_t {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) (c : SpinorComp) :
    HasDerivAt (fun s ↦ hatSpinor m₀ κ β x s c)
      (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ)) *
        hatSpinor m₀ κ β x t c) t := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hEt : HasDerivAt (fun s : ℝ ↦ Complex.exp ((κ : ℂ) * (s : ℂ) / 2))
      (((κ : ℂ) / 2) * Complex.exp ((κ : ℂ) * (t : ℂ) / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (((h1.const_mul (κ : ℂ)).div_const (2 : ℂ)).cexp) using 1; ring
  have hmb : HasDerivAt (fun s : ℝ ↦ expMass m₀ κ s) (κ * expMass m₀ κ t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    convert (hlin.exp.const_mul m₀) using 1
    · ext s; rw [expMass_def]
    · rw [expMass_def]; ring
  have hQarg : HasDerivAt
      (fun s : ℝ ↦ -(Complex.I / (κ : ℂ)) * (expMass m₀ κ s : ℂ) *
        (Real.cosh (β - κ * x) : ℂ))
      (-(Complex.I / (κ : ℂ)) * ((κ * expMass m₀ κ t : ℝ) : ℂ) *
        (Real.cosh (β - κ * x) : ℂ)) t :=
    (hmb.ofReal_comp.const_mul _).mul_const _
  cases c
  · simp only [hatSpinor_apply_R]
    convert (hEt.mul_const _).mul hQarg.cexp using 1; push_cast; field_simp [hκC]; ring
  · simp only [hatSpinor_apply_L]
    convert ((hEt.const_mul (-Complex.I)).mul_const _).mul hQarg.cexp using 1
    push_cast; field_simp [hκC]; ring

private lemma hatSpinor_dirac_R (m₀ κ β x t : ℝ) :
    Complex.I * (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * x) : ℂ)) * hatSpinor m₀ κ β x t .R) =
      -Complex.I * ((-(κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
          (Real.sinh (β - κ * x) : ℂ)) * hatSpinor m₀ κ β x t .R) +
        Complex.I * (expMass m₀ κ t : ℂ) * hatSpinor m₀ κ β x t .L := by
  have hsc : (Real.cosh (β - κ * x) : ℂ) - (Real.sinh (β - κ * x) : ℂ) =
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ))) := by
    rw [← Complex.ofReal_sub, Real.cosh_sub_sinh, Complex.ofReal_exp]; push_cast; ring
  have hexp : Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ))) *
      Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hatSpinor_apply_R, hatSpinor_apply_L]
  set E := Complex.exp ((κ : ℂ) * (t : ℂ) / 2) * Complex.exp (-(Complex.I / (κ : ℂ)) *
    (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ)) * (expMass m₀ κ t : ℂ)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  apply sub_eq_zero.mp
  linear_combination E * Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) * hsc +
    E * (-((Real.cosh (β - κ * x) : ℂ) - (Real.sinh (β - κ * x) : ℂ)) *
      Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) +
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)) * hI2 + E * hexp

private lemma hatSpinor_dirac_L (m₀ κ β x t : ℝ) :
    Complex.I * (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * x) : ℂ)) * hatSpinor m₀ κ β x t .L) =
      Complex.I * (((κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
          (Real.sinh (β - κ * x) : ℂ)) * hatSpinor m₀ κ β x t .L) -
        Complex.I * (expMass m₀ κ t : ℂ) * hatSpinor m₀ κ β x t .R := by
  have hsc : (Real.cosh (β - κ * x) : ℂ) + (Real.sinh (β - κ * x) : ℂ) =
      Complex.exp ((β : ℂ) - (κ : ℂ) * (x : ℂ)) := by
    rw [← Complex.ofReal_add, Real.cosh_add_sinh, Complex.ofReal_exp]; push_cast; ring
  have hexp : Complex.exp ((β : ℂ) - (κ : ℂ) * (x : ℂ)) *
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
      Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hatSpinor_apply_R, hatSpinor_apply_L]
  set E := Complex.exp ((κ : ℂ) * (t : ℂ) / 2) * Complex.exp (-(Complex.I / (κ : ℂ)) *
    (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ)) * (expMass m₀ κ t : ℂ) * Complex.I
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  apply sub_eq_zero.mp
  linear_combination -E * Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) * hsc +
    E * (((Real.cosh (β - κ * x) : ℂ) + (Real.sinh (β - κ * x) : ℂ)) *
      Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)) * hI2 - E * hexp

private lemma strictMono_update_eventually {N : ℕ} {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    (hx : StrictMono (x ∘ P)) (k : Fin N) :
    ∀ᶠ y in nhds (x k), StrictMono ((Function.update x k y) ∘ P) := by
  simp_rw [strictMono_fin_iff_lt_succ, Filter.eventually_all]
  intro i
  let a := P ⟨i.1, by omega⟩; let b := P ⟨i.1 + 1, by omega⟩
  have hlt : x a < x b := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  have hab : a ≠ b := P.injective.ne (Fin.ext_iff.not.mpr (by dsimp; omega))
  by_cases ha : a = k
  · subst ha; filter_upwards [Iio_mem_nhds hlt] with y hy; simpa [a, b, hab.symm] using hy
  · by_cases hb : b = k
    · subst hb; filter_upwards [Ioi_mem_nhds hlt] with y hy; simpa [a, b, hab] using hy
    · exact Filter.Eventually.of_forall fun y ↦ by simpa [a, b, ha, hb] using hlt

private lemma hasDerivAt_hatSpinor_prod_x {N : ℕ} {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp) (k : Fin N) :
    HasDerivAt
      (fun y ↦ ∏ j : Fin N, hatSpinor m₀ κ (β j) (Function.update x k y (σ j)) t (a (σ j)))
      ((match a k with
        | .R => -(κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
            (Real.sinh (β (σ.symm k) - κ * x k) : ℂ)
        | .L => (κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
            (Real.sinh (β (σ.symm k) - κ * x k) : ℂ)) *
        (∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j))))
      (x k) := by
  let j₀ : Fin N := σ.symm k
  have hj₀ : σ j₀ = k := σ.apply_symm_apply k
  have heq :
      (fun y : ℝ ↦
        ∏ j : Fin N, hatSpinor m₀ κ (β j) (Function.update x k y (σ j)) t (a (σ j))) =
        fun y : ℝ ↦ hatSpinor m₀ κ (β j₀) y t (a k) *
          ∏ j ∈ Finset.univ.erase j₀, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)) := by
    ext y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hj₀, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective (h.trans hj₀.symm))]
  rw [heq]
  have hd := (hasDerivAt_hatSpinor_x (m₀ := m₀) hκ (β j₀) (x k) t (a k)).mul_const
    (∏ j ∈ Finset.univ.erase j₀, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)))
  convert hd using 1
  have hprod :
      hatSpinor m₀ κ (β j₀) (x k) t (a k) *
          ∏ j ∈ Finset.univ.erase j₀, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)) =
        ∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)) := by
    rw [← hj₀]
    exact Finset.mul_prod_erase Finset.univ
      (fun j ↦ hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j))) (Finset.mem_univ j₀)
  rw [← hprod]; ring

private lemma sectorTrace_satisfiesFreeDirac {N : ℕ} {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) (t : ℝ) :
    SatisfiesNParticleFreeDirac (expMass m₀ κ)
      (fun y s b ↦ nParticleSectorTrace m₀ κ β A P y s b) x t := by
  rw [SatisfiesNParticleFreeDirac_def]
  intro a
  let C : Equiv.Perm (Fin N) → ℂ := fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * A (σ⁻¹ * P) β
  let dtTerm : Equiv.Perm (Fin N) → ℂ := fun σ ↦
    C σ * ∑ j : Fin N,
      (∏ i ∈ Finset.univ.erase j, hatSpinor m₀ κ (β i) (x (σ i)) t (a (σ i))) *
      (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β j - κ * x (σ j)) : ℂ)) * hatSpinor m₀ κ (β j) (x (σ j)) t (a (σ j)))
  have hdt : HasDerivAt (fun s ↦ nParticleSectorTrace m₀ κ β A P x s a)
      (∑ σ : Equiv.Perm (Fin N), dtTerm σ) t := by
    have heq : (fun s ↦ nParticleSectorTrace m₀ κ β A P x s a) = fun s ↦
        ∑ σ : Equiv.Perm (Fin N), C σ *
          ∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) s (a (σ j)) := by
      ext s; rw [nParticleSectorTrace_def]
    rw [heq]
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    have hfp := (HasDerivAt.finsetProd (u := Finset.univ) fun j _ ↦
      hasDerivAt_hatSpinor_t (m₀ := m₀) hκ (β j) (x (σ j)) t (a (σ j))).const_mul (C σ)
    convert hfp using 1
    simp
  let dxTerm : Fin N → (Fin N → SpinorComp) → Equiv.Perm (Fin N) → ℂ := fun k b σ ↦
    C σ * ((match b k with
      | .R => -(κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
          (Real.sinh (β (σ.symm k) - κ * x k) : ℂ)
      | .L => (κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
          (Real.sinh (β (σ.symm k) - κ * x k) : ℂ)) *
      (∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (b (σ j))))
  have hdx : ∀ k (b : Fin N → SpinorComp),
      HasDerivAt (fun y ↦ nParticleSectorTrace m₀ κ β A P (Function.update x k y) t b)
        (∑ σ : Equiv.Perm (Fin N), dxTerm k b σ) (x k) := by
    intro k b
    have heq : (fun y ↦ nParticleSectorTrace m₀ κ β A P (Function.update x k y) t b) =
        fun y ↦ ∑ σ : Equiv.Perm (Fin N), C σ *
          ∏ j : Fin N, hatSpinor m₀ κ (β j) (Function.update x k y (σ j)) t (b (σ j)) := by
      ext y; rw [nParticleSectorTrace_def]
    rw [heq]
    exact HasDerivAt.fun_sum fun σ _ ↦
      (hasDerivAt_hatSpinor_prod_x (m₀ := m₀) hκ β σ x t b k).const_mul (C σ)
  refine ⟨hdt.differentiableAt, fun k ↦ (hdx k a).differentiableAt, ?_⟩
  rw [hdt.deriv, Finset.mul_sum]
  calc
    ∑ σ : Equiv.Perm (Fin N), Complex.I * dtTerm σ =
        ∑ σ : Equiv.Perm (Fin N), ∑ k : Fin N,
          C σ * (∏ i ∈ Finset.univ.erase (σ.symm k),
            hatSpinor m₀ κ (β i) (x (σ i)) t (a (σ i))) *
          (Complex.I * (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
              (Real.cosh (β (σ.symm k) - κ * x k) : ℂ)) *
            hatSpinor m₀ κ (β (σ.symm k)) (x k) t (a k))) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [dtTerm]; rw [Finset.mul_sum, Finset.mul_sum]
      refine (Fintype.sum_equiv σ.symm _ _ fun k ↦ ?_).symm
      simp only [Equiv.apply_symm_apply]; ring
    _ = ∑ k : Fin N, ∑ σ : Equiv.Perm (Fin N),
          C σ * (∏ i ∈ Finset.univ.erase (σ.symm k),
            hatSpinor m₀ κ (β i) (x (σ i)) t (a (σ i))) *
          (Complex.I * (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
              (Real.cosh (β (σ.symm k) - κ * x k) : ℂ)) *
            hatSpinor m₀ κ (β (σ.symm k)) (x k) t (a k))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsplitProd : ∀ (σ : Equiv.Perm (Fin N)) (c : SpinorComp),
          (∏ j : Fin N, hatSpinor m₀ κ (β j) (x (σ j)) t (Function.update a k c (σ j))) =
            hatSpinor m₀ κ (β (σ.symm k)) (x k) t c *
              ∏ i ∈ Finset.univ.erase (σ.symm k),
                hatSpinor m₀ κ (β i) (x (σ i)) t (a (σ i)) := by
        intro σ c
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k)),
          σ.apply_symm_apply, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne fun h ↦
          (Finset.mem_erase.mp hi).1 (σ.injective (h.trans (σ.apply_symm_apply k).symm))]
      rcases hcomp : a k with _ | _ <;> dsimp only
      · rw [(hdx k (Function.update a k .R)).deriv, nParticleSectorTrace_def, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        dsimp only [dxTerm]; rw [Function.update_self, hsplitProd σ .R, hsplitProd σ .L]
        linear_combination C σ * (∏ i ∈ Finset.univ.erase (σ.symm k),
          hatSpinor m₀ κ (β i) (x (σ i)) t (a (σ i))) *
          hatSpinor_dirac_R m₀ κ (β (σ.symm k)) (x k) t
      · rw [(hdx k (Function.update a k .L)).deriv, nParticleSectorTrace_def, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        dsimp only [dxTerm]; rw [Function.update_self, hsplitProd σ .L, hsplitProd σ .R]
        linear_combination C σ * (∏ i ∈ Finset.univ.erase (σ.symm k),
          hatSpinor m₀ κ (β i) (x (σ i)) t (a (σ i))) *
          hatSpinor_dirac_L m₀ κ (β (σ.symm k)) (x k) t

/-- Away from the coincidence hyperplanes, `nParticlePsi` solves the $N$-particle free Dirac
Schr\"odinger equation on every open chamber $x_{P(0)} < \cdots < x_{P(N-1)}$ for $\kappa \ne 0$. -/
theorem nParticlePsi_satisfiesFreeDirac {N : ℕ} {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    (hx : StrictMono (x ∘ P)) (t : ℝ) :
    SatisfiesNParticleFreeDirac (expMass m₀ κ) (nParticlePsi m₀ κ β A) x t := by
  have hsec := sectorTrace_satisfiesFreeDirac (m₀ := m₀) hκ β A P x t
  rw [SatisfiesNParticleFreeDirac_def] at hsec ⊢
  intro a
  obtain ⟨hdt, hdx, hpde⟩ := hsec a
  have ht_eq : (fun s ↦ nParticlePsi m₀ κ β A x s a) =
      fun s ↦ nParticleSectorTrace m₀ κ β A P x s a := by
    ext s; exact nParticlePsi_eq_sector m₀ κ β A hx s a
  have hx_eq : ∀ (k : Fin N) (b : Fin N → SpinorComp),
      (fun y ↦ nParticlePsi m₀ κ β A (Function.update x k y) t b) =ᶠ[nhds (x k)]
        fun y ↦ nParticleSectorTrace m₀ κ β A P (Function.update x k y) t b := by
    intro k b
    filter_upwards [strictMono_update_eventually hx k] with y hy
    exact nParticlePsi_eq_sector m₀ κ β A hy t b
  refine ⟨by rwa [ht_eq], fun k ↦ (hx_eq k a).differentiableAt_iff.mpr (hdx k), ?_⟩
  rw [ht_eq, hpde]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hval : ∀ b, nParticlePsi m₀ κ β A x t b = nParticleSectorTrace m₀ κ β A P x t b :=
    fun b ↦ nParticlePsi_eq_sector m₀ κ β A hx t b
  rcases a k with _ | _
  · rw [(hx_eq k (Function.update a k .R)).deriv_eq, hval (Function.update a k .L)]
  · rw [(hx_eq k (Function.update a k .L)).deriv_eq, hval (Function.update a k .R)]

end Papers.arxiv_2610_29998
