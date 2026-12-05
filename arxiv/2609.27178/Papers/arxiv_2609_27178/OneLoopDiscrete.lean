module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2609_27178.BoundStates
public import Papers.arxiv_2609_27178.ZeroMode

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CCR Bogoliubov Diagonalization, Trace Reduction, and DST-I Discretization

Algebraic frequency cancellation, Fock-space canonical commutation relations and Bogoliubov
diagonalization of the quadratic kink Hamiltonian on `MvPolynomial (Fin N) ℂ`, mode-sum to
trace reductions, and the finite-difference DST-I lattice discretization of the vacuum
counterterm, all under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  Section 5.2, Section 5.3,
  Section 5.4.1, Appendix B,
  and Appendix C (`\label{app:numerics}`, Eqs. C.1–C.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open scoped Matrix

/-! ### 1. Frequency Cancellation, CCR Bogoliubov Diagonalization, and Trace Reduction -/

/-- Exact frequency-cancellation identity. -/
theorem frequency_cancellation_identity {ω_p ω : ℝ} (hωp : ω_p ≠ 0) (hω : ω ≠ 0) :
    (ω_p - ω) ^ 2 / ω + (ω_p ^ 2 - ω ^ 2) / ω_p - (ω_p ^ 2 - ω ^ 2) / ω =
      -((ω_p - ω) ^ 2 / ω_p) := by field_simp [hωp, hω]; ring

/-- Bosonic Fock space of `N` modes realized concretely as `MvPolynomial (Fin N) ℂ`. -/
abbrev FockSpace (N : ℕ) := MvPolynomial (Fin N) ℂ

/-- Bosonic annihilation operator `a_p = ∂ / ∂X_p` on `FockSpace N`. -/
noncomputable def fockAnnih (N : ℕ) (p : Fin N) : Module.End ℂ (FockSpace N) :=
  (MvPolynomial.pderiv p).toLinearMap
theorem fockAnnih_def (N : ℕ) (p : Fin N) :
    fockAnnih N p = (MvPolynomial.pderiv p).toLinearMap := by rfl
@[simp] theorem fockAnnih_apply (N : ℕ) (p : Fin N) (P : FockSpace N) :
    fockAnnih N p P = MvPolynomial.pderiv p P := by rfl

/-- Bosonic creation operator `a_p† = X_p ·` on `FockSpace N`. -/
noncomputable def fockCreate (N : ℕ) (p : Fin N) : Module.End ℂ (FockSpace N) :=
  LinearMap.mul ℂ (FockSpace N) (MvPolynomial.X p)
theorem fockCreate_def (N : ℕ) (p : Fin N) :
    fockCreate N p = LinearMap.mul ℂ (FockSpace N) (MvPolynomial.X p) := by rfl
@[simp] theorem fockCreate_apply (N : ℕ) (p : Fin N) (P : FockSpace N) :
    fockCreate N p P = MvPolynomial.X p * P := by rfl

/-- Canonical bosonic commutator `[a_p, a_q†] = δ_{pq} • 1` on `FockSpace N`. -/
theorem fockAnnih_fockCreate_comm (N : ℕ) (p q : Fin N) :
    fockAnnih N p ∘ₗ fockCreate N q - fockCreate N q ∘ₗ fockAnnih N p =
      if p = q then (1 : Module.End ℂ (FockSpace N)) else 0 := by
  refine LinearMap.ext fun P ↦ ?_; simp only [LinearMap.sub_apply, LinearMap.comp_apply,
    fockAnnih_apply, fockCreate_apply, MvPolynomial.pderiv_mul]
  by_cases hpq : p = q <;> [ (subst hpq; simp);
    simp [hpq, MvPolynomial.pderiv_X_of_ne (Ne.symm hpq)] ]

/-- Bosonic annihilation operators commute: `[a_p, a_q] = 0`. -/
theorem fockAnnih_comm (N : ℕ) (p q : Fin N) :
    fockAnnih N p ∘ₗ fockAnnih N q - fockAnnih N q ∘ₗ fockAnnih N p = 0 :=
  LinearMap.ext fun P ↦ by simp [MvPolynomial.pderiv_comm p q P]

/-- Bosonic creation operators commute: `[a_p†, a_q†] = 0`. -/
theorem fockCreate_comm (N : ℕ) (p q : Fin N) :
    fockCreate N p ∘ₗ fockCreate N q - fockCreate N q ∘ₗ fockCreate N p = 0 :=
  LinearMap.ext fun P ↦ by simp [mul_left_comm]

/-- Vacuum field mode operator `φ_p = (a_p† + a_p) / √(2 ω_p)`. -/
noncomputable def vacFieldMode (N : ℕ) (ωP : Fin N → ℝ) (p : Fin N) :
    Module.End ℂ (FockSpace N) :=
  ((Real.sqrt (2 * ωP p))⁻¹ : ℂ) • (fockCreate N p + fockAnnih N p)
theorem vacFieldMode_def (N : ℕ) (ωP : Fin N → ℝ) (p : Fin N) : vacFieldMode N ωP p =
    ((Real.sqrt (2 * ωP p))⁻¹ : ℂ) • (fockCreate N p + fockAnnih N p) := by rfl

/-- Vacuum momentum mode operator `π_p = i √(ω_p / 2) (a_p† - a_p)`. -/
noncomputable def vacMomMode (N : ℕ) (ωP : Fin N → ℝ) (p : Fin N) :
    Module.End ℂ (FockSpace N) :=
  (Complex.I * (Real.sqrt (ωP p / 2) : ℂ)) • (fockCreate N p - fockAnnih N p)
theorem vacMomMode_def (N : ℕ) (ωP : Fin N → ℝ) (p : Fin N) : vacMomMode N ωP p =
    (Complex.I * (Real.sqrt (ωP p / 2) : ℂ)) • (fockCreate N p - fockAnnih N p) := by rfl

private lemma linComb_comm {N : ℕ} {X₁ Y₁ X₂ Y₂ C : Module.End ℂ (FockSpace N)}
    (hXX : X₁ ∘ₗ X₂ - X₂ ∘ₗ X₁ = 0) (hYY : Y₁ ∘ₗ Y₂ - Y₂ ∘ₗ Y₁ = 0)
    (hXY : X₁ ∘ₗ Y₂ - Y₂ ∘ₗ X₁ = C) (hYX : X₂ ∘ₗ Y₁ - Y₁ ∘ₗ X₂ = C) (α β γ δ : ℂ) :
    (α • X₁ + β • Y₁) ∘ₗ (γ • X₂ + δ • Y₂) -
      (γ • X₂ + δ • Y₂) ∘ₗ (α • X₁ + β • Y₁) = (α * δ - β * γ) • C := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_add, smul_smul, (sub_eq_zero.mp hXX).symm, (sub_eq_zero.mp hYY).symm,
    eq_add_of_sub_eq' hXY, eq_add_of_sub_eq' hYX, mul_comm]; module

private lemma lin_sub_eq {N : ℕ} (X Y : Module.End ℂ (FockSpace N)) (b : ℂ) :
    X - b • Y = X + (-b) • Y := by rw [sub_eq_add_neg, neg_smul]

private lemma sqrt_div_mul_inv_sqrt {ω : ℝ} (hω : 0 < ω) :
    Real.sqrt (ω / 2) * (Real.sqrt (2 * ω))⁻¹ = 1 / 2 := by
  rw [Real.sqrt_div hω.le, Real.sqrt_mul two_pos.le, div_eq_mul_inv, mul_inv]
  field_simp [(Real.sqrt_pos.mpr hω).ne', (Real.sqrt_pos.mpr two_pos).ne']
  rw [Real.sq_sqrt two_pos.le]

private lemma fockCreate_annih_comm (N : ℕ) (p q : Fin N) :
    fockCreate N p ∘ₗ fockAnnih N q - fockAnnih N q ∘ₗ fockCreate N p =
      -(if p = q then (1 : Module.End ℂ (FockSpace N)) else 0) := by
  have h := fockAnnih_fockCreate_comm N q p; simp only [eq_comm (a := q)] at h; rw [← h]; abel

/-- Vacuum field modes commute: `[φ_p, φ_q] = 0`. -/
theorem vacFieldMode_comm (N : ℕ) (ωP : Fin N → ℝ) (p q : Fin N) :
    vacFieldMode N ωP p ∘ₗ vacFieldMode N ωP q -
      vacFieldMode N ωP q ∘ₗ vacFieldMode N ωP p = 0 := by
  rw [vacFieldMode_def, vacFieldMode_def, smul_add, smul_add,
    linComb_comm (fockCreate_comm N p q) (fockAnnih_comm N p q) (fockCreate_annih_comm N p q)
      (by simpa only [eq_comm (a := q)] using fockCreate_annih_comm N q p),
    sub_self, zero_smul]

/-- Vacuum momentum modes commute: `[π_p, π_q] = 0`. -/
theorem vacMomMode_comm (N : ℕ) (ωP : Fin N → ℝ) (p q : Fin N) :
    vacMomMode N ωP p ∘ₗ vacMomMode N ωP q -
      vacMomMode N ωP q ∘ₗ vacMomMode N ωP p = 0 := by
  rw [vacMomMode_def, vacMomMode_def, smul_sub, smul_sub]; simp_rw [lin_sub_eq]
  rw [linComb_comm (fockCreate_comm N p q) (fockAnnih_comm N p q) (fockCreate_annih_comm N p q)
    (by simpa only [eq_comm (a := q)] using fockCreate_annih_comm N q p),
    mul_neg, neg_mul, sub_self, zero_smul]

/-- Canonical field-momentum commutator `[φ_p, π_q] = i δ_{pq} • 1`. -/
theorem vacFieldMode_vacMomMode_comm (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (p q : Fin N) : vacFieldMode N ωP p ∘ₗ vacMomMode N ωP q -
      vacMomMode N ωP q ∘ₗ vacFieldMode N ωP p =
      if p = q then Complex.I • (1 : Module.End ℂ (FockSpace N)) else 0 := by
  rw [vacFieldMode_def, vacMomMode_def, smul_add, smul_sub, lin_sub_eq,
    linComb_comm (fockCreate_comm N p q) (fockAnnih_comm N p q) (fockCreate_annih_comm N p q)
      (by simpa only [eq_comm (a := q)] using fockCreate_annih_comm N q p)]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, smul_neg, ← neg_smul]; congr 1
    have hc := congrArg Complex.ofReal (sqrt_div_mul_inv_sqrt (hωP p)); push_cast at hc
    linear_combination 2 * Complex.I * hc
  · simp [hpq]

/-- Kink-basis field mode operator `Φ_n = ∑_p U_{pn} φ_p`. -/
noncomputable def kinkFieldMode (N : ℕ) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n : Fin N) : Module.End ℂ (FockSpace N) :=
  ∑ p : Fin N, ((U : Matrix (Fin N) (Fin N) ℝ) p n : ℂ) • vacFieldMode N ωP p
theorem kinkFieldMode_def (N : ℕ) (ωP : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (n : Fin N) : kinkFieldMode N ωP U n =
      ∑ p : Fin N, ((U : Matrix (Fin N) (Fin N) ℝ) p n : ℂ) • vacFieldMode N ωP p := by rfl

/-- Kink-basis momentum mode operator `Π_n = ∑_p U_{pn} π_p`. -/
noncomputable def kinkMomMode (N : ℕ) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n : Fin N) : Module.End ℂ (FockSpace N) :=
  ∑ p : Fin N, ((U : Matrix (Fin N) (Fin N) ℝ) p n : ℂ) • vacMomMode N ωP p
theorem kinkMomMode_def (N : ℕ) (ωP : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (n : Fin N) : kinkMomMode N ωP U n =
      ∑ p : Fin N, ((U : Matrix (Fin N) (Fin N) ℝ) p n : ℂ) • vacMomMode N ωP p := by rfl

private lemma sum_comp_sum {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ℂ) (b : ι₂ → ℂ) (f : ι₁ → Module.End ℂ (FockSpace N))
    (g : ι₂ → Module.End ℂ (FockSpace N)) :
    (∑ i : ι₁, a i • f i) ∘ₗ (∑ j : ι₂, b j • g j) =
      ∑ i : ι₁, ∑ j : ι₂, (a i * b j) • (f i ∘ₗ g j) := by
  change (∑ i, a i • f i) * (∑ j, b j • g j) = _; simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (a i • f i) ∘ₗ (b j • g j) = _
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]

private lemma orth_transpose_mul_self (N : ℕ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (n m : Fin N) : (∑ p : Fin N, U.1 p n * U.1 p m) = if n = m then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp U.prop) n) m

private lemma orth_mul_transpose_self (N : ℕ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (p q : Fin N) : (∑ n : Fin N, U.1 p n * U.1 q n) = if p = q then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp U.prop) p) q

private lemma sum_orth_basis {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (f : Fin N → Module.End ℂ (FockSpace N)) (p : Fin N) :
    ∑ n : Fin N, (U.1 p n : ℂ) • ∑ q : Fin N, (U.1 q n : ℂ) • f q = f p := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have ho (q : Fin N) : (∑ n, (U.1 p n : ℂ) * (U.1 q n : ℂ)) = if p = q then 1 else 0 := by
    simpa [apply_ite] using congrArg Complex.ofReal (orth_mul_transpose_self N U p q)
  simp_rw [← Finset.sum_smul, ho, ite_smul, one_smul, zero_smul]; simp

private lemma sum_orth_diag_bilinear {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (f g : Fin N → Module.End ℂ (FockSpace N)) :
    (∑ p : Fin N, (∑ n : Fin N, (U.1 p n : ℂ) • f n) ∘ₗ
      (∑ m : Fin N, (U.1 p m : ℂ) • g m)) = ∑ n : Fin N, f n ∘ₗ g n := by
  simp_rw [sum_comp_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_comm]
  have ho (m : Fin N) : (∑ p, (U.1 p n : ℂ) * (U.1 p m : ℂ)) = if n = m then 1 else 0 := by
    simpa [apply_ite] using congrArg Complex.ofReal (orth_transpose_mul_self N U n m)
  simp_rw [← Finset.sum_smul, ho, ite_smul, one_smul, zero_smul]; simp

private lemma sum_orth_comm {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ)
    {f : Fin N → Module.End ℂ (FockSpace N)} (hcomm : ∀ p q, f p ∘ₗ f q - f q ∘ₗ f p = 0)
    (n m : Fin N) :
    (∑ p : Fin N, (U.1 p n : ℂ) • f p) ∘ₗ (∑ p : Fin N, (U.1 p m : ℂ) • f p) -
      (∑ p : Fin N, (U.1 p m : ℂ) • f p) ∘ₗ (∑ p : Fin N, (U.1 p n : ℂ) • f p) = 0 := by
  rw [sum_comp_sum, sum_comp_sum, Finset.sum_comm (f := fun p q ↦
    ((U.1 p m : ℂ) * (U.1 q n : ℂ)) • (f p ∘ₗ f q)), ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [mul_comm (U.1 q m : ℂ) (U.1 p n : ℂ), ← smul_sub, hcomm, smul_zero]

/-- Kink-basis field modes commute: `[Φ_n, Φ_m] = 0`. -/
theorem kinkFieldMode_comm (N : ℕ) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n m : Fin N) :
    kinkFieldMode N ωP U n ∘ₗ kinkFieldMode N ωP U m -
      kinkFieldMode N ωP U m ∘ₗ kinkFieldMode N ωP U n = 0 :=
  sum_orth_comm U (vacFieldMode_comm N ωP) n m

/-- Kink-basis momentum modes commute: `[Π_n, Π_m] = 0`. -/
theorem kinkMomMode_comm (N : ℕ) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n m : Fin N) :
    kinkMomMode N ωP U n ∘ₗ kinkMomMode N ωP U m -
      kinkMomMode N ωP U m ∘ₗ kinkMomMode N ωP U n = 0 :=
  sum_orth_comm U (vacMomMode_comm N ωP) n m

/-- Kink-basis canonical commutator `[Φ_n, Π_m] = i δ_{nm} • 1`. -/
theorem kinkFieldMode_kinkMomMode_comm (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n m : Fin N) :
    kinkFieldMode N ωP U n ∘ₗ kinkMomMode N ωP U m -
      kinkMomMode N ωP U m ∘ₗ kinkFieldMode N ωP U n =
      if n = m then Complex.I • (1 : Module.End ℂ (FockSpace N)) else 0 := by
  rw [kinkFieldMode_def, kinkMomMode_def, sum_comp_sum, sum_comp_sum, Finset.sum_comm (f :=
    fun q p ↦ ((U.1 q m : ℂ) * (U.1 p n : ℂ)) • (vacMomMode N ωP q ∘ₗ vacFieldMode N ωP p)),
    ← Finset.sum_sub_distrib]
  have hterm (p : Fin N) : (∑ q, ((U.1 p n : ℂ) * (U.1 q m : ℂ)) •
        (vacFieldMode N ωP p ∘ₗ vacMomMode N ωP q)) - (∑ q, ((U.1 q m : ℂ) * (U.1 p n : ℂ)) •
      (vacMomMode N ωP q ∘ₗ vacFieldMode N ωP p)) = ((U.1 p n : ℂ) * (U.1 p m : ℂ)) •
      (Complex.I • (1 : Module.End ℂ (FockSpace N))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p (fun q _ hqp ↦ by
      rw [mul_comm (U.1 q m : ℂ), ← smul_sub, vacFieldMode_vacMomMode_comm N hωP p q]
      simp [hqp.symm]) (fun h ↦ (h (Finset.mem_univ p)).elim),
      mul_comm (U.1 p m : ℂ), ← smul_sub, vacFieldMode_vacMomMode_comm N hωP p p]; simp
  simp_rw [hterm, ← Finset.sum_smul, show (∑ p, (U.1 p n : ℂ) * (U.1 p m : ℂ)) =
    if n = m then 1 else 0 from by
      simpa [apply_ite] using congrArg Complex.ofReal (orth_transpose_mul_self N U n m)]
  split_ifs <;> simp

/-- Collective translational coordinate operator `φ₀ = Φ_0` (`n = 0`). -/
noncomputable def collPhi0 (N : ℕ) (hN : 0 < N) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) : Module.End ℂ (FockSpace N) :=
  kinkFieldMode N ωP U ⟨0, hN⟩
theorem collPhi0_def (N : ℕ) (hN : 0 < N) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) :
    collPhi0 N hN ωP U = kinkFieldMode N ωP U ⟨0, hN⟩ := by rfl

/-- Collective translational momentum operator `π₀ = Π_0` (`n = 0`). -/
noncomputable def collPi0 (N : ℕ) (hN : 0 < N) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) : Module.End ℂ (FockSpace N) :=
  kinkMomMode N ωP U ⟨0, hN⟩
theorem collPi0_def (N : ℕ) (hN : 0 < N) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) :
    collPi0 N hN ωP U = kinkMomMode N ωP U ⟨0, hN⟩ := by rfl

/-- Canonical commutator `[φ₀, π₀] = i • 1`. -/
theorem collPhi0_collPi0_comm (N : ℕ) (hN : 0 < N) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) :
    collPhi0 N hN ωP U ∘ₗ collPi0 N hN ωP U - collPi0 N hN ωP U ∘ₗ collPhi0 N hN ωP U =
      Complex.I • (1 : Module.End ℂ (FockSpace N)) := by
  simpa [collPhi0_def, collPi0_def] using kinkFieldMode_kinkMomMode_comm N hωP U ⟨0, hN⟩ ⟨0, hN⟩

/-- Kink-mode annihilation operator `b_n = √(ω_n / 2) Φ_n + i / √(2 ω_n) Π_n`. -/
noncomputable def kinkAnnih (N : ℕ) (ωP ωK : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n : Fin N) : Module.End ℂ (FockSpace N) :=
  ((Real.sqrt (ωK n / 2) : ℝ) : ℂ) • kinkFieldMode N ωP U n +
    (Complex.I * ((Real.sqrt (2 * ωK n))⁻¹ : ℂ)) • kinkMomMode N ωP U n
theorem kinkAnnih_def (N : ℕ) (ωP ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (n : Fin N) : kinkAnnih N ωP ωK U n =
      ((Real.sqrt (ωK n / 2) : ℝ) : ℂ) • kinkFieldMode N ωP U n +
        (Complex.I * ((Real.sqrt (2 * ωK n))⁻¹ : ℂ)) • kinkMomMode N ωP U n := by rfl

/-- Kink-mode creation operator `b_n† = √(ω_n / 2) Φ_n - i / √(2 ω_n) Π_n`. -/
noncomputable def kinkCreate (N : ℕ) (ωP ωK : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n : Fin N) : Module.End ℂ (FockSpace N) :=
  ((Real.sqrt (ωK n / 2) : ℝ) : ℂ) • kinkFieldMode N ωP U n -
    (Complex.I * ((Real.sqrt (2 * ωK n))⁻¹ : ℂ)) • kinkMomMode N ωP U n
theorem kinkCreate_def (N : ℕ) (ωP ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (n : Fin N) : kinkCreate N ωP ωK U n =
      ((Real.sqrt (ωK n / 2) : ℝ) : ℂ) • kinkFieldMode N ωP U n -
        (Complex.I * ((Real.sqrt (2 * ωK n))⁻¹ : ℂ)) • kinkMomMode N ωP U n := by rfl

private lemma kink_comb_comm (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n m : Fin N) (α β γ δ : ℂ) :
    (α • kinkFieldMode N ωP U n + β • kinkMomMode N ωP U n) ∘ₗ
        (γ • kinkFieldMode N ωP U m + δ • kinkMomMode N ωP U m) -
      (γ • kinkFieldMode N ωP U m + δ • kinkMomMode N ωP U m) ∘ₗ
        (α • kinkFieldMode N ωP U n + β • kinkMomMode N ωP U n) =
      (α * δ - β * γ) • (if n = m then Complex.I • (1 : Module.End ℂ (FockSpace N)) else 0) :=
  linComb_comm (kinkFieldMode_comm N ωP U n m) (kinkMomMode_comm N ωP U n m)
    (kinkFieldMode_kinkMomMode_comm N hωP U n m)
    (by simpa only [eq_comm (a := m)] using kinkFieldMode_kinkMomMode_comm N hωP U m n) α β γ δ

/-- Canonical kink-mode commutator `[b_n, b_m†] = δ_{nm} • 1`. -/
theorem kinkAnnih_kinkCreate_comm (N : ℕ) {ωP ωK : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) {n m : Fin N} (hn : 0 < ωK n) :
    kinkAnnih N ωP ωK U n ∘ₗ kinkCreate N ωP ωK U m -
      kinkCreate N ωP ωK U m ∘ₗ kinkAnnih N ωP ωK U n =
      if n = m then (1 : Module.End ℂ (FockSpace N)) else 0 := by
  rw [kinkAnnih_def, kinkCreate_def, lin_sub_eq, kink_comb_comm N hωP U n m]
  by_cases hnm : n = m
  · subst hnm; simp only [↓reduceIte, smul_smul]
    have hc := congrArg Complex.ofReal (sqrt_div_mul_inv_sqrt hn); push_cast at hc
    set a := (Real.sqrt (ωK n / 2) : ℂ); set b := ((Real.sqrt (2 * ωK n))⁻¹ : ℂ)
    rw [show ((a * -(Complex.I * b) - (Complex.I * b) * a) * Complex.I) = (1 : ℂ) by
      linear_combination -2 * a * b * Complex.I_mul_I + 2 * hc, one_smul]
  · simp [hnm]

/-- Kink-mode annihilation operators commute: `[b_n, b_m] = 0`. -/
theorem kinkAnnih_comm (N : ℕ) {ωP ωK : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n m : Fin N) :
    kinkAnnih N ωP ωK U n ∘ₗ kinkAnnih N ωP ωK U m -
      kinkAnnih N ωP ωK U m ∘ₗ kinkAnnih N ωP ωK U n = 0 := by
  rw [kinkAnnih_def, kinkAnnih_def, kink_comb_comm N hωP U n m]
  by_cases hnm : n = m <;> simp [hnm, mul_comm]

/-- Kink-mode creation operators commute: `[b_n†, b_m†] = 0`. -/
theorem kinkCreate_comm (N : ℕ) {ωP ωK : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (n m : Fin N) :
    kinkCreate N ωP ωK U n ∘ₗ kinkCreate N ωP ωK U m -
      kinkCreate N ωP ωK U m ∘ₗ kinkCreate N ωP ωK U n = 0 := by
  rw [kinkCreate_def, kinkCreate_def]; simp_rw [lin_sub_eq]; rw [kink_comb_comm N hωP U n m]
  by_cases hnm : n = m <;> simp [hnm, mul_comm]

private lemma kink_coll_comm (N : ℕ) (hN : 0 < N) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) {n : Fin N} (hn : n.1 ≠ 0) (α β γ δ : ℂ) :
    (α • kinkFieldMode N ωP U n + β • kinkMomMode N ωP U n) ∘ₗ
        (γ • kinkFieldMode N ωP U ⟨0, hN⟩ + δ • kinkMomMode N ωP U ⟨0, hN⟩) -
      (γ • kinkFieldMode N ωP U ⟨0, hN⟩ + δ • kinkMomMode N ωP U ⟨0, hN⟩) ∘ₗ
        (α • kinkFieldMode N ωP U n + β • kinkMomMode N ωP U n) = 0 := by
  rw [kink_comb_comm N hωP U n ⟨0, hN⟩]; simp [Fin.ext_iff, hn]

/-- Kink-mode annihilation operators commute with `φ₀` (`n.1 ≠ 0`). -/
theorem kinkAnnih_collPhi0_comm (N : ℕ) (hN : 0 < N) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ) {n : Fin N} (hn : n.1 ≠ 0) :
    kinkAnnih N ωP ωK U n ∘ₗ collPhi0 N hN ωP U -
      collPhi0 N hN ωP U ∘ₗ kinkAnnih N ωP ωK U n = 0 := by
  simpa only [kinkAnnih_def, collPhi0_def, one_smul, zero_smul, add_zero] using
    kink_coll_comm N hN hωP U hn _ _ 1 0

/-- Kink-mode annihilation operators commute with `π₀` (`n.1 ≠ 0`). -/
theorem kinkAnnih_collPi0_comm (N : ℕ) (hN : 0 < N) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ) {n : Fin N} (hn : n.1 ≠ 0) :
    kinkAnnih N ωP ωK U n ∘ₗ collPi0 N hN ωP U -
      collPi0 N hN ωP U ∘ₗ kinkAnnih N ωP ωK U n = 0 := by
  simpa only [kinkAnnih_def, collPi0_def, one_smul, zero_smul, zero_add] using
    kink_coll_comm N hN hωP U hn _ _ 0 1

/-- Kink-mode creation operators commute with `φ₀` (`n.1 ≠ 0`). -/
theorem kinkCreate_collPhi0_comm (N : ℕ) (hN : 0 < N) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ) {n : Fin N} (hn : n.1 ≠ 0) :
    kinkCreate N ωP ωK U n ∘ₗ collPhi0 N hN ωP U -
      collPhi0 N hN ωP U ∘ₗ kinkCreate N ωP ωK U n = 0 := by
  rw [kinkCreate_def, collPhi0_def, lin_sub_eq]; simpa only [one_smul, zero_smul, add_zero] using
    kink_coll_comm N hN hωP U hn ((Real.sqrt (ωK n / 2) : ℝ) : ℂ)
      (-(Complex.I * ((Real.sqrt (2 * ωK n))⁻¹ : ℂ))) 1 0

/-- Kink-mode creation operators commute with `π₀` (`n.1 ≠ 0`). -/
theorem kinkCreate_collPi0_comm (N : ℕ) (hN : 0 < N) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ) {n : Fin N} (hn : n.1 ≠ 0) :
    kinkCreate N ωP ωK U n ∘ₗ collPi0 N hN ωP U -
      collPi0 N hN ωP U ∘ₗ kinkCreate N ωP ωK U n = 0 := by
  rw [kinkCreate_def, collPi0_def, lin_sub_eq]; simpa only [one_smul, zero_smul, zero_add] using
    kink_coll_comm N hN hωP U hn ((Real.sqrt (ωK n / 2) : ℝ) : ℂ)
      (-(Complex.I * ((Real.sqrt (2 * ωK n))⁻¹ : ℂ))) 0 1

private lemma vacFieldMode_eq_sum_kink (N : ℕ) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (p : Fin N) :
    vacFieldMode N ωP p = ∑ n, (U.1 p n : ℂ) • kinkFieldMode N ωP U n := by
  simp_rw [kinkFieldMode_def]; exact (sum_orth_basis U (vacFieldMode N ωP) p).symm

private lemma vacMomMode_eq_sum_kink (N : ℕ) (ωP : Fin N → ℝ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (p : Fin N) :
    vacMomMode N ωP p = ∑ n, (U.1 p n : ℂ) • kinkMomMode N ωP U n := by
  simp_rw [kinkMomMode_def]; exact (sum_orth_basis U (vacMomMode N ωP) p).symm

private lemma vacCreate_eq_field_mom {N : ℕ} {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p) (p : Fin N) :
    fockCreate N p = ((Real.sqrt (ωP p / 2) : ℝ) : ℂ) • vacFieldMode N ωP p -
      (Complex.I * ((Real.sqrt (2 * ωP p))⁻¹ : ℂ)) • vacMomMode N ωP p := by
  rw [vacFieldMode_def, vacMomMode_def, smul_smul, smul_smul]
  have hc := congrArg Complex.ofReal (sqrt_div_mul_inv_sqrt (hωP p)); push_cast at hc
  rw [hc, show (Complex.I * ((Real.sqrt (2 * ωP p))⁻¹ : ℂ)) * (Complex.I * (Real.sqrt (ωP p / 2) :
      ℂ)) = -(1 / 2 : ℂ) by linear_combination (Real.sqrt (ωP p / 2) : ℂ) *
        ((Real.sqrt (2 * ωP p))⁻¹ : ℂ) * Complex.I_mul_I - hc]; module

private lemma kink_field_mom_of_osc {N : ℕ} {ωP ωK : Fin N → ℝ}
    (U : Matrix.orthogonalGroup (Fin N) ℝ) {n : Fin N} (hn : 0 < ωK n) :
    kinkFieldMode N ωP U n = ((Real.sqrt (2 * ωK n))⁻¹ : ℂ) •
        (kinkCreate N ωP ωK U n + kinkAnnih N ωP ωK U n) ∧
      kinkMomMode N ωP U n = (Complex.I * (Real.sqrt (ωK n / 2) : ℂ)) •
        (kinkCreate N ωP ωK U n - kinkAnnih N ωP ωK U n) := by
  rw [kinkCreate_def, kinkAnnih_def]
  have hc := congrArg Complex.ofReal (sqrt_div_mul_inv_sqrt hn); push_cast at hc
  set a := (Real.sqrt (ωK n / 2) : ℂ); set b := ((Real.sqrt (2 * ωK n))⁻¹ : ℂ)
  set F := kinkFieldMode N ωP U n; set P := kinkMomMode N ωP U n
  exact ⟨by rw [show (a • F - (Complex.I * b) • P) + (a • F + (Complex.I * b) • P) =
      (2 * a) • F by module, smul_smul, show b * (2 * a) = 1 by linear_combination 2 * hc,
      one_smul],
    by rw [show (a • F - (Complex.I * b) • P) - (a • F + (Complex.I * b) • P) =
      -(2 * (Complex.I * b)) • P by module, smul_smul, show (Complex.I * a) *
      -(2 * (Complex.I * b)) = 1 by linear_combination -2 * a * b * Complex.I_mul_I + 2 * hc,
      one_smul]⟩

private lemma mul_inv_sqrt_cross {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / 2) * (Real.sqrt (2 * b))⁻¹ = a / (2 * Real.sqrt (a * b)) := by
  rw [Real.sqrt_div ha.le, Real.sqrt_mul two_pos.le, Real.sqrt_mul ha.le, div_eq_mul_inv, mul_inv]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne',
    (Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt ha.le, Real.sq_sqrt two_pos.le]; ring

private lemma bogoliubov_coeff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℂ) (s : ℝ) :
    ((Real.sqrt (a / 2) : ℂ) * u) * ((Real.sqrt (2 * b))⁻¹ : ℂ) +
      (s : ℂ) * (((Complex.I * ((Real.sqrt (2 * a))⁻¹ : ℂ)) * u) *
        (Complex.I * (Real.sqrt (b / 2) : ℂ))) =
    ((u / 2) * (((a - s * b) / Real.sqrt (a * b) : ℝ) : ℂ)) := by
  have hc1 := congrArg Complex.ofReal (mul_inv_sqrt_cross ha hb)
  have hc2 := congrArg Complex.ofReal (mul_inv_sqrt_cross hb ha)
  rw [mul_comm (Real.sqrt (b / 2)), mul_comm b a] at hc2; push_cast at hc1 hc2 ⊢
  linear_combination u * hc1 + (s : ℂ) * u * (Complex.I * Complex.I) * hc2 +
    (s : ℂ) * u * ((b : ℂ) / (2 * (Real.sqrt (a * b) : ℂ))) * Complex.I_mul_I

private lemma sum_fin_split_zero {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 0 < N)
    (f : Fin N → M) : (∑ n : Fin N, f n) =
      f ⟨0, hN⟩ + ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 ≠ 0), f n := by
  simpa only [show Finset.univ.erase ⟨0, hN⟩ = Finset.univ.filter (fun n : Fin N ↦ n.1 ≠ 0) by
    ext n; simp [Fin.ext_iff]] using
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hN⟩)).symm

/-- **CCR Bogoliubov expansion**:
expresses `a_p†` in terms of `b_n, b_n†` (`n ≠ 0`) and `(φ₀, π₀)`. -/
theorem fockCreate_eq_bogoliubov (N : ℕ) (hN : 0 < N) {ωP ωK : Fin N → ℝ}
    (hωP : ∀ p, 0 < ωP p) (hωK : ∀ n, n.1 ≠ 0 → 0 < ωK n)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) (p : Fin N) :
    fockCreate N p =
      ((U.1 p ⟨0, hN⟩ : ℝ) : ℂ) •
        (((Real.sqrt (ωP p / 2) : ℝ) : ℂ) • collPhi0 N hN ωP U -
          (Complex.I * ((Real.sqrt (2 * ωP p))⁻¹ : ℂ)) • collPi0 N hN ωP U) +
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 ≠ 0),
        ((U.1 p n / 2 : ℝ) : ℂ) •
          ((((ωP p + ωK n) / Real.sqrt (ωP p * ωK n) : ℝ) : ℂ) • kinkCreate N ωP ωK U n +
            (((ωP p - ωK n) / Real.sqrt (ωP p * ωK n) : ℝ) : ℂ) • kinkAnnih N ωP ωK U n) := by
  rw [vacCreate_eq_field_mom hωP p, vacFieldMode_eq_sum_kink N ωP U,
    vacMomMode_eq_sum_kink N ωP U, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp_rw [smul_smul]; rw [sum_fin_split_zero hN, collPhi0_def, collPi0_def]; congr 1
  · simp only [smul_sub, smul_smul, mul_comm ((U.1 p ⟨0, hN⟩ : ℝ) : ℂ)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hKn := hωK n (Finset.mem_filter.mp hn).2
    obtain ⟨hPhi, hPi⟩ := kink_field_mom_of_osc (ωP := ωP) U hKn
    have hc1 := bogoliubov_coeff (hωP p) hKn (U.1 p n : ℂ) (-1)
    have hc2 := bogoliubov_coeff (hωP p) hKn (U.1 p n : ℂ) 1
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul, sub_neg_eq_add,
      ← sub_eq_add_neg] at hc1 hc2
    rw [hPhi, hPi, show ∀ (x y a1 b1 : ℂ) (B A : Module.End ℂ (FockSpace N)),
      x • (a1 • (B + A)) - y • (b1 • (B - A)) = (x * a1 - y * b1) • B + (x * a1 + y * b1) • A
      from fun _ _ _ _ _ _ ↦ by simp only [smul_add, smul_sub, smul_smul]; module, hc1, hc2]
    push_cast; simp only [smul_add, smul_smul]

/-- Normal-ordered quadratic field product `:φ_p φ_q:_a`. -/
noncomputable def fockNormalOrderedFieldProd (N : ℕ) (ωP : Fin N → ℝ) (p q : Fin N) :
    Module.End ℂ (FockSpace N) :=
  ((Real.sqrt (2 * ωP p) * Real.sqrt (2 * ωP q))⁻¹ : ℂ) •
    (fockCreate N p ∘ₗ fockCreate N q + fockCreate N p ∘ₗ fockAnnih N q +
      fockCreate N q ∘ₗ fockAnnih N p + fockAnnih N p ∘ₗ fockAnnih N q)
theorem fockNormalOrderedFieldProd_def (N : ℕ) (ωP : Fin N → ℝ) (p q : Fin N) :
    fockNormalOrderedFieldProd N ωP p q =
      ((Real.sqrt (2 * ωP p) * Real.sqrt (2 * ωP q))⁻¹ : ℂ) •
        (fockCreate N p ∘ₗ fockCreate N q + fockCreate N p ∘ₗ fockAnnih N q +
          fockCreate N q ∘ₗ fockAnnih N p + fockAnnih N p ∘ₗ fockAnnih N q) := by rfl

/-- Exact contraction relation `:φ_p φ_q:_a = φ_p φ_q - δ_{pq} / (2 ω_p) • 1`. -/
theorem fockNormalOrderedFieldProd_eq (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (p q : Fin N) :
    fockNormalOrderedFieldProd N ωP p q =
      vacFieldMode N ωP p ∘ₗ vacFieldMode N ωP q -
        if p = q then ((2 * ωP p)⁻¹ : ℂ) • (1 : Module.End ℂ (FockSpace N)) else 0 := by
  rw [fockNormalOrderedFieldProd_def, vacFieldMode_def, vacFieldMode_def]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add,
    smul_add, smul_smul, show ((Real.sqrt (2 * ωP q))⁻¹ : ℂ) * ((Real.sqrt (2 * ωP p))⁻¹ : ℂ) =
      ((Real.sqrt (2 * ωP p) * Real.sqrt (2 * ωP q))⁻¹ : ℂ) by rw [← mul_inv, mul_comm],
    eq_add_of_sub_eq' (fockAnnih_fockCreate_comm N p q)]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]; have hsq := congrArg (fun x : ℝ ↦ (x⁻¹ : ℂ))
      (Real.mul_self_sqrt (mul_pos two_pos (hωP p)).le); push_cast at hsq ⊢; rw [hsq]; abel
  · simp only [hpq, ↓reduceIte, smul_zero, add_zero, sub_zero]; abel

/-- Free normal-ordered vacuum Hamiltonian `H_0 = ∑_p ω_p a_p† a_p` on `FockSpace N`. -/
noncomputable def fockFreeHam (N : ℕ) (ωP : Fin N → ℝ) : Module.End ℂ (FockSpace N) :=
  ∑ p : Fin N, (ωP p : ℂ) • (fockCreate N p ∘ₗ fockAnnih N p)
theorem fockFreeHam_def (N : ℕ) (ωP : Fin N → ℝ) :
    fockFreeHam N ωP = ∑ p : Fin N, (ωP p : ℂ) • (fockCreate N p ∘ₗ fockAnnih N p) := by rfl

private lemma single_mode_osc_energy {N : ℕ} {A B : Module.End ℂ (FockSpace N)} {ω0 : ℝ}
    (hω : 0 < ω0) (hcomm : A ∘ₗ B - B ∘ₗ A = (1 : Module.End ℂ (FockSpace N))) :
    (1 / 2 : ℂ) • ((((Complex.I * (Real.sqrt (ω0 / 2) : ℂ)) • (B - A)) ∘ₗ
          ((Complex.I * (Real.sqrt (ω0 / 2) : ℂ)) • (B - A))) +
        ((ω0 ^ 2 : ℝ) : ℂ) • ((((Real.sqrt (2 * ω0))⁻¹ : ℂ) • (B + A)) ∘ₗ
          (((Real.sqrt (2 * ω0))⁻¹ : ℂ) • (B + A)))) =
      (ω0 : ℂ) • (B ∘ₗ A) + ((ω0 / 2 : ℝ) : ℂ) • (1 : Module.End ℂ (FockSpace N)) := by
  have hc : (Real.sqrt (ω0 / 2) : ℂ) ^ 2 = (ω0 : ℂ) / 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ ω0 / 2)
  have hr : ((Real.sqrt (2 * ω0))⁻¹ : ℂ) ^ 2 = (2 * (ω0 : ℂ))⁻¹ := by
    rw [inv_pow]; exact_mod_cast congrArg Inv.inv (Real.sq_sqrt (mul_pos two_pos hω).le)
  have h1 : (Complex.I * (Real.sqrt (ω0 / 2) : ℂ)) * (Complex.I * (Real.sqrt (ω0 / 2) : ℂ)) =
      -((ω0 : ℂ) / 2) := by linear_combination (Real.sqrt (ω0 / 2) : ℂ) ^ 2 * Complex.I_sq - hc
  have h2 : ((ω0 ^ 2 : ℝ) : ℂ) * ((Real.sqrt (2 * ω0))⁻¹ : ℂ) * ((Real.sqrt (2 * ω0))⁻¹ : ℂ) =
      (ω0 : ℂ) / 2 := by
    rw [mul_assoc, ← sq, hr]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hω.ne']
  have hsub : (B - A) ∘ₗ (B - A) = B ∘ₗ B + A ∘ₗ A - (2 : ℂ) • (B ∘ₗ A) - 1 := by
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, eq_add_of_sub_eq' hcomm]; module
  have hadd : (B + A) ∘ₗ (B + A) = B ∘ₗ B + A ∘ₗ A + (2 : ℂ) • (B ∘ₗ A) + 1 := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, eq_add_of_sub_eq' hcomm]; module
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, h1, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, smul_smul, h2, hsub, hadd]; push_cast; module

/-- Free vacuum Hamiltonian: `H_0 = (1/2) ∑_p (π_p² + ω_p² φ_p²) - (1/2) (∑_p ω_p) • 1`. -/
theorem fockFreeHam_eq (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p) :
    fockFreeHam N ωP =
      (1 / 2 : ℂ) • (∑ p : Fin N, vacMomMode N ωP p ∘ₗ vacMomMode N ωP p +
        ∑ p : Fin N, ((ωP p ^ 2 : ℝ) : ℂ) • (vacFieldMode N ωP p ∘ₗ vacFieldMode N ωP p)) -
      (((1 / 2 : ℝ) * ∑ p : Fin N, ωP p : ℝ) : ℂ) • (1 : Module.End ℂ (FockSpace N)) := by
  have hm (p : Fin N) : (1 / 2 : ℂ) • (vacMomMode N ωP p ∘ₗ vacMomMode N ωP p +
        ((ωP p ^ 2 : ℝ) : ℂ) • (vacFieldMode N ωP p ∘ₗ vacFieldMode N ωP p)) -
      ((ωP p / 2 : ℝ) : ℂ) • (1 : Module.End ℂ (FockSpace N)) =
      (ωP p : ℂ) • (fockCreate N p ∘ₗ fockAnnih N p) := by
    have hc := fockAnnih_fockCreate_comm N p p; simp only [↓reduceIte] at hc
    exact sub_eq_of_eq_add (single_mode_osc_energy (hωP p) hc)
  rw [fockFreeHam_def]; simp_rw [← hm, Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.sum_smul]
  congr 2; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Normal-ordered quadratic kink Hamiltonian `H_K = H_0 - (1/2) ∑_{p,q} (u_ε)_{pq} :φ_p φ_q:_a`. -/
noncomputable def fockQuadraticHam (N : ℕ) (ωP : Fin N → ℝ) (u_eps : Matrix (Fin N) (Fin N) ℝ) :
    Module.End ℂ (FockSpace N) :=
  fockFreeHam N ωP -
    (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, (u_eps p q : ℂ) • fockNormalOrderedFieldProd N ωP p q
theorem fockQuadraticHam_def (N : ℕ) (ωP : Fin N → ℝ) (u_eps : Matrix (Fin N) (Fin N) ℝ) :
    fockQuadraticHam N ωP u_eps = fockFreeHam N ωP - (1 / 2 : ℂ) • ∑ p : Fin N,
      ∑ q : Fin N, (u_eps p q : ℂ) • fockNormalOrderedFieldProd N ωP p q := by rfl

/-- Discrete one-loop energy constant `F_discrete` (Eq. C.1). -/
noncomputable def discreteOneLoopConst (N : ℕ) (ωP ωK : Fin N → ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∑ n : Fin N, ∑ p : Fin N, (ωP p - 2 * (if n.1 = 0 then 0 else ωK n) +
    (if n.1 = 0 then 0 else ωK n) ^ 2 / ωP p) * (U p n) ^ 2
theorem discreteOneLoopConst_def (N : ℕ) (ωP ωK : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℝ) :
    discreteOneLoopConst N ωP ωK U = -(1 / 4 : ℝ) * ∑ n : Fin N, ∑ p : Fin N,
      (ωP p - 2 * (if n.1 = 0 then 0 else ωK n) +
        (if n.1 = 0 then 0 else ωK n) ^ 2 / ωP p) * (U p n) ^ 2 := by rfl

private lemma discreteOneLoopConst_eq_simple (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    {K_eps u_eps : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : (U.1)ᵀ * K_eps * U.1 = Matrix.diagonal (fun n ↦ if n.1 = 0 then 0 else ωK n ^ 2))
    (hu : u_eps = Matrix.diagonal (fun p ↦ ωP p ^ 2) - K_eps) :
    discreteOneLoopConst N ωP ωK U.1 =
      (1 / 2 : ℝ) * (∑ n : Fin N, (if n.1 = 0 then 0 else ωK n)) -
        (1 / 2 : ℝ) * (∑ p : Fin N, ωP p) + (1 / 4 : ℝ) * (∑ p : Fin N, u_eps p p / ωP p) := by
  have hupp (p : Fin N) : u_eps p p =
      ωP p ^ 2 - ∑ n : Fin N, (if n.1 = 0 then 0 else ωK n) ^ 2 * (U.1 p n) ^ 2 := by
    have hU := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp U.prop
    rw [hu, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      show K_eps = U.1 * ((U.1)ᵀ * K_eps * U.1) * (U.1)ᵀ from by
        simp only [← Matrix.mul_assoc]; rw [hU, Matrix.one_mul, Matrix.mul_assoc, hU,
          Matrix.mul_one], hdiag, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]; congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n.1 = 0 <;> simp [hn]; ring
  have hs1 : (∑ n, ∑ p, ωP p * (U.1 p n) ^ 2) = ∑ p, ωP p := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by
      simpa [sq, ← Finset.mul_sum] using congrArg (ωP p * ·) (orth_mul_transpose_self N U p p)
  have hs2 : (∑ n, ∑ p, (if n.1 = 0 then 0 else ωK n) * (U.1 p n) ^ 2) =
      ∑ n, (if n.1 = 0 then 0 else ωK n) := Finset.sum_congr rfl fun n _ ↦ by
    simpa [sq, ← Finset.mul_sum] using
      congrArg ((if n.1 = 0 then 0 else ωK n) * ·) (orth_transpose_mul_self N U n n)
  have hs3 : (∑ p, u_eps p p / ωP p) = (∑ p, ωP p) -
      (∑ n, ∑ p, (if n.1 = 0 then 0 else ωK n) ^ 2 / ωP p * (U.1 p n) ^ 2) := by
    simp_rw [hupp, sub_div, Finset.sum_sub_distrib, Finset.sum_div]; congr 1
    · exact Finset.sum_congr rfl fun p _ ↦ by field_simp [(hωP p).ne']
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [discreteOneLoopConst_def]; simp_rw [add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc]; rw [hs1, hs3,
    show (∑ n, ∑ p, 2 * ((if n.1 = 0 then 0 else ωK n) * U.1 p n ^ 2)) =
      2 * ∑ n, (if n.1 = 0 then 0 else ωK n) by
      rw [← hs2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]]
  ring

private lemma sum_bilinear_orth_conj {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (K D : Matrix (Fin N) (Fin N) ℝ) (hdiag : (U.1)ᵀ * K * U.1 = D)
    (f : Fin N → Module.End ℂ (FockSpace N)) :
    (∑ p : Fin N, ∑ q : Fin N, (K p q : ℂ) •
        ((∑ n : Fin N, (U.1 p n : ℂ) • f n) ∘ₗ (∑ m : Fin N, (U.1 q m : ℂ) • f m))) =
      ∑ n : Fin N, ∑ m : Fin N, (D n m : ℂ) • (f n ∘ₗ f m) := by
  simp_rw [sum_comp_sum, Finset.smul_sum, smul_smul]
  have hswap (q : Fin N) : (∑ p : Fin N, ∑ n : Fin N, ∑ m : Fin N,
      ((K p q : ℂ) * ((U.1 p n : ℂ) * (U.1 q m : ℂ))) • (f n ∘ₗ f m)) =
      ∑ n : Fin N, ∑ m : Fin N, ∑ p : Fin N,
        ((K p q : ℂ) * ((U.1 p n : ℂ) * (U.1 q m : ℂ))) • (f n ∘ₗ f m) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]; simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [← Finset.sum_smul]; congr 1
    rw [← hdiag, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact CCR operator diagonalization of the quadratic kink Hamiltonian**: `H_K = ∑_{n ≠ 0}
ω_n b_n† b_n + (1/2) π₀² + F_discrete • 1`. -/
theorem fockQuadraticHam_eq_diagonal (N : ℕ) (hN : 0 < N) {ωP ωK : Fin N → ℝ}
    (hωP : ∀ p, 0 < ωP p) (hωK : ∀ n, n.1 ≠ 0 → 0 < ωK n)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) {K_eps u_eps : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : (U.1)ᵀ * K_eps * U.1 = Matrix.diagonal (fun n ↦ if n.1 = 0 then 0 else ωK n ^ 2))
    (hu : u_eps = Matrix.diagonal (fun p ↦ ωP p ^ 2) - K_eps) :
    fockQuadraticHam N ωP u_eps =
      (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 ≠ 0),
        (ωK n : ℂ) • (kinkCreate N ωP ωK U n ∘ₗ kinkAnnih N ωP ωK U n)) +
      (1 / 2 : ℂ) • (collPi0 N hN ωP U ∘ₗ collPi0 N hN ωP U) +
      (discreteOneLoopConst N ωP ωK U.1 : ℂ) • (1 : Module.End ℂ (FockSpace N)) := by
  rw [fockQuadraticHam_def, fockFreeHam_eq N hωP]
  set nz := Finset.univ.filter (fun n : Fin N ↦ n.1 ≠ 0); set Id : Module.End ℂ (FockSpace N) := 1
  set φ := vacFieldMode N ωP; set Φ := kinkFieldMode N ωP U; set Pm := kinkMomMode N ωP U
  have hnorm : (∑ p, ∑ q, (u_eps p q : ℂ) • fockNormalOrderedFieldProd N ωP p q) =
      (∑ p, ∑ q, (u_eps p q : ℂ) • (φ p ∘ₗ φ q)) -
      ((1 / 2 * ∑ p, u_eps p p / ωP p : ℝ) : ℂ) • Id := by
    simp_rw [fockNormalOrderedFieldProd_eq N hωP, smul_sub, Finset.sum_sub_distrib]; congr 1
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      smul_smul, ← Finset.sum_smul]
    congr 1; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hds (w : Fin N → ℝ) (g : Fin N → Fin N → Module.End ℂ (FockSpace N)) (i : Fin N) :
      (w i : ℂ) • g i i = ∑ j : Fin N, ((Matrix.diagonal w i j : ℝ) : ℂ) • g i j := by
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm]) (by simp),
      Matrix.diagonal_apply_eq]
  have hK_quad : (∑ p, ((ωP p ^ 2 : ℝ) : ℂ) • (φ p ∘ₗ φ p)) -
      (∑ p, ∑ q, (u_eps p q : ℂ) • (φ p ∘ₗ φ q)) =
      ∑ n, ((if n.1 = 0 then 0 else ωK n ^ 2 : ℝ) : ℂ) • (Φ n ∘ₗ Φ n) := by
    simp only [hds (fun r ↦ ωP r ^ 2) (fun p q ↦ φ p ∘ₗ φ q)]
    rw [← Finset.sum_sub_distrib, show (∑ p, ((∑ q, ((Matrix.diagonal (fun r ↦ ωP r ^ 2)
          p q : ℝ) : ℂ) • (φ p ∘ₗ φ q)) - ∑ q, (u_eps p q : ℂ) • (φ p ∘ₗ φ q))) =
        ∑ p, ∑ q, (K_eps p q : ℂ) • ((∑ n, (U.1 p n : ℂ) • Φ n) ∘ₗ
          (∑ m, (U.1 q m : ℂ) • Φ m)) from Finset.sum_congr rfl fun p _ ↦ by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have he := congrFun (congrFun hu p) q; rw [Matrix.sub_apply] at he
      rw [← sub_smul, show ((Matrix.diagonal (fun r ↦ ωP r ^ 2) p q : ℝ) : ℂ) -
          (u_eps p q : ℂ) = (K_eps p q : ℂ) by exact_mod_cast (by linarith :
          Matrix.diagonal (fun r ↦ ωP r ^ 2) p q - u_eps p q = K_eps p q),
        show φ p = _ from vacFieldMode_eq_sum_kink N ωP U p,
        show φ q = _ from vacFieldMode_eq_sum_kink N ωP U q],
      sum_bilinear_orth_conj U K_eps _ hdiag Φ]
    exact Finset.sum_congr rfl fun n _ ↦ (hds _ (fun i j ↦ Φ i ∘ₗ Φ j) n).symm
  rw [hnorm, show ∀ (M0 F0 U0 : Module.End ℂ (FockSpace N)) (a b : ℝ),
      ((1 / 2 : ℂ) • (M0 + F0) - (a : ℂ) • Id) - (1 / 2 : ℂ) • (U0 - (b : ℂ) • Id) =
      (1 / 2 : ℂ) • (M0 + (F0 - U0)) + ((-a + b / 2 : ℝ) : ℂ) • Id from fun _ _ _ _ _ ↦ by
    simp only [smul_add, smul_sub, smul_smul]; push_cast; module,
    show (∑ p, vacMomMode N ωP p ∘ₗ vacMomMode N ωP p) = ∑ n, Pm n ∘ₗ Pm n from by
      simp_rw [vacMomMode_eq_sum_kink N ωP U]; exact sum_orth_diag_bilinear U _ _,
    hK_quad, ← Finset.sum_add_distrib]
  have hsplit : (∑ n, (Pm n ∘ₗ Pm n + ((if n.1 = 0 then 0 else ωK n ^ 2 : ℝ) : ℂ) •
      (Φ n ∘ₗ Φ n))) = collPi0 N hN ωP U ∘ₗ collPi0 N hN ωP U +
      ∑ n ∈ nz, (Pm n ∘ₗ Pm n + ((ωK n ^ 2 : ℝ) : ℂ) • (Φ n ∘ₗ Φ n)) := by
    rw [sum_fin_split_zero hN, collPi0_def]; simp only [↓reduceIte, Complex.ofReal_zero,
      zero_smul, add_zero]
    exact congrArg _ (Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_filter.mp hn).2])
  have hk (n : Fin N) (hn : n ∈ nz) : (1 / 2 : ℂ) • (Pm n ∘ₗ Pm n + ((ωK n ^ 2 : ℝ) : ℂ) •
      (Φ n ∘ₗ Φ n)) = (ωK n : ℂ) • (kinkCreate N ωP ωK U n ∘ₗ kinkAnnih N ωP ωK U n) +
      ((ωK n / 2 : ℝ) : ℂ) • Id := by
    have hKn := hωK n (Finset.mem_filter.mp hn).2
    obtain ⟨hPhi, hPi⟩ := kink_field_mom_of_osc (ωP := ωP) U hKn
    have hc := kinkAnnih_kinkCreate_comm N hωP U (m := n) hKn; simp only [↓reduceIte] at hc
    simpa only [← hPhi, ← hPi] using single_mode_osc_energy hKn hc
  rw [hsplit, smul_add, Finset.smul_sum, Finset.sum_congr rfl hk, Finset.sum_add_distrib,
    ← Finset.sum_smul, discreteOneLoopConst_eq_simple N hωP ωK U hdiag hu,
    show (∑ n ∈ nz, ((ωK n / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) * ∑ n : Fin N,
        (if n.1 = 0 then 0 else ωK n) : ℂ) by
      push_cast; rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n.1 = 0 <;> simp [hn]; ring]
  conv_lhs => rw [← add_assoc, add_comm ((1 / 2 : ℂ) • _), add_assoc, ← add_smul]
  congr 2; push_cast; ring

private lemma diagonal_inv_of_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ p, 0 < w p) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun p ↦ (w p)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, (hw _).ne']

private lemma diagonal_sq_mul_inv {N : ℕ} {w : Fin N → ℝ} (hw : ∀ p, 0 < w p) :
    Matrix.diagonal (fun p ↦ w p ^ 2) * (Matrix.diagonal w)⁻¹ = Matrix.diagonal w := by
  rw [diagonal_inv_of_pos hw]; ext i j
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]; field_simp [(hw _).ne']

/-- **Mode-sum to trace identity (Eq. C.2)**:
`F_discrete = -(1/4) Tr(Ω₀) + (1/2) Tr(Ω_ε) - (1/4) Tr(K_ε Ω₀⁻¹)`. -/
theorem discreteOneLoopConst_eq_trace (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    {K_eps : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : (U.1)ᵀ * K_eps * U.1 = Matrix.diagonal (fun n ↦ if n.1 = 0 then 0 else ωK n ^ 2)) :
    let Om0 := Matrix.diagonal ωP
    let OmK := U.1 * Matrix.diagonal (fun n ↦ if n.1 = 0 then 0 else ωK n) * (U.1)ᵀ
    discreteOneLoopConst N ωP ωK U.1 =
      -(1 / 4 : ℝ) * Matrix.trace Om0 + (1 / 2 : ℝ) * Matrix.trace OmK -
        (1 / 4 : ℝ) * Matrix.trace (K_eps * Om0⁻¹) := by
  intro Om0 OmK; let u_eps := Matrix.diagonal (fun p ↦ ωP p ^ 2) - K_eps
  have htr_OmK : Matrix.trace OmK = ∑ n : Fin N, (if n.1 = 0 then 0 else ωK n) := by
    rw [Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp U.prop,
      Matrix.one_mul, Matrix.trace_diagonal]
  have htr_u : Matrix.trace (u_eps * Om0⁻¹) = ∑ p : Fin N, u_eps p p / ωP p := by
    rw [diagonal_inv_of_pos hωP, Matrix.trace]; exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_diagonal, div_eq_mul_inv]
  rw [discreteOneLoopConst_eq_simple N hωP ωK U hdiag rfl, ← htr_OmK, ← Matrix.trace_diagonal ωP,
    ← htr_u, show u_eps * Om0⁻¹ = Om0 - K_eps * Om0⁻¹ from by
      dsimp [u_eps]; rw [Matrix.sub_mul, diagonal_sq_mul_inv hωP], Matrix.trace_sub]; ring

/-- **Renormalized trace representation**:
`-(1/4) Tr(Ω₀) + (1/2) Tr(Ω_ε) - (1/4) Tr(K_ε Ω₀⁻¹) = (1/2) Tr(Ω_ε - Ω₀) + (1/4) Tr(u_ε Ω₀⁻¹)`. -/
theorem discreteOneLoopConst_eq_trace_sub (N : ℕ) {ωP : Fin N → ℝ} (hωP : ∀ p, 0 < ωP p)
    (ωK : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    {K_eps u_eps : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : (U.1)ᵀ * K_eps * U.1 = Matrix.diagonal (fun n ↦ if n.1 = 0 then 0 else ωK n ^ 2))
    (hu : u_eps = Matrix.diagonal (fun p ↦ ωP p ^ 2) - K_eps) :
    let Om0 := Matrix.diagonal ωP
    let OmK := U.1 * Matrix.diagonal (fun n ↦ if n.1 = 0 then 0 else ωK n) * (U.1)ᵀ
    discreteOneLoopConst N ωP ωK U.1 =
      (1 / 2 : ℝ) * Matrix.trace (OmK - Om0) + (1 / 4 : ℝ) * Matrix.trace (u_eps * Om0⁻¹) := by
  intro Om0 OmK; have htr := discreteOneLoopConst_eq_trace N hωP ωK U hdiag; dsimp only at htr
  rw [htr, Matrix.trace_sub, show Matrix.trace (u_eps * Om0⁻¹) =
      Matrix.trace Om0 - Matrix.trace (K_eps * Om0⁻¹) from by
    rw [hu, Matrix.sub_mul, diagonal_sq_mul_inv hωP, Matrix.trace_sub]]; ring

/-! ### 2. Lattice Discretization and DST-I Counterterm (`\label{app:numerics}`, Eqs. C.2–C.3) -/

/-- Interior Dirichlet grid point `X_i = -L + (i + 1) h` with `h = 2 L / (N + 1)`. -/
noncomputable def fdGridPoint (L : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  -L + ((i.1 + 1 : ℝ) * (2 * L / (N + 1)))
theorem fdGridPoint_def (L : ℝ) (N : ℕ) :
    fdGridPoint L N = fun i ↦ -L + ((i.1 + 1 : ℝ) * (2 * L / (N + 1))) := by rfl
@[simp] theorem fdGridPoint_apply (L : ℝ) (N : ℕ) (i : Fin N) :
    fdGridPoint L N i = -L + ((i.1 + 1 : ℝ) * (2 * L / (N + 1))) := by rfl

/-- Centered second-difference vacuum fluctuation matrix `K₀ = I + L_{N,h}`. -/
noncomputable def fdVacMatrix (L : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + Matrix.dirichletLaplacian1D N (2 * L / (N + 1))
theorem fdVacMatrix_def (L : ℝ) (N : ℕ) :
    fdVacMatrix L N = 1 + Matrix.dirichletLaplacian1D N (2 * L / (N + 1)) := by rfl

/-- Centered second-difference kink matrix `K_ε = I + L_{N,h} - diag(u_ε(X_i))` (Eq. C.2). -/
noncomputable def fdKinkMatrix (eps L : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + Matrix.dirichletLaplacian1D N (2 * L / (N + 1)) -
    Matrix.diagonal (fun i ↦ localizedWell eps (fdGridPoint L N i))
theorem fdKinkMatrix_def (eps L : ℝ) (N : ℕ) : fdKinkMatrix eps L N =
    1 + Matrix.dirichletLaplacian1D N (2 * L / (N + 1)) -
      Matrix.diagonal (fun i ↦ localizedWell eps (fdGridPoint L N i)) := by rfl

/-- Entry formula for `fdKinkMatrix` matching Eq. C.2 directly. -/
theorem fdKinkMatrix_apply (eps L : ℝ) (N : ℕ) (i j : Fin N) :
    fdKinkMatrix eps L N i j =
      (if i = j then 2 / (2 * L / (N + 1)) ^ 2 + 1 - localizedWell eps (fdGridPoint L N i)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -(1 / (2 * L / (N + 1)) ^ 2) else 0) := by
  rw [fdKinkMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> [ (subst hij; simp; ring); simp [hij, Fin.val_ne_of_ne hij] ]

/-- Symmetry of `fdVacMatrix L N`. -/
theorem isSymm_fdVacMatrix (L : ℝ) (N : ℕ) : (fdVacMatrix L N).IsSymm := by
  rw [fdVacMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one,
    (Matrix.isSymm_dirichletLaplacian1D N _).eq]

/-- Symmetry of `fdKinkMatrix eps L N`. -/
theorem isSymm_fdKinkMatrix (eps L : ℝ) (N : ℕ) : (fdKinkMatrix eps L N).IsSymm := by
  rw [fdKinkMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_one, (Matrix.isSymm_dirichletLaplacian1D N _).eq, Matrix.diagonal_transpose]

/-- Positive definiteness of `fdVacMatrix L N`. -/
theorem fdVacMatrix_posDef (L : ℝ) (N : ℕ) : (fdVacMatrix L N).PosDef := by
  rw [fdVacMatrix_def]; refine Matrix.PosDef.one.add_posSemidef ?_
  by_cases hL : L = 0
  · subst hL; rw [show Matrix.dirichletLaplacian1D N (2 * 0 / ((N : ℝ) + 1)) = 0 from by
      ext i j; simp [Matrix.dirichletLaplacian1D_apply]]; exact Matrix.PosSemidef.zero
  · exact (Matrix.posDef_dirichletLaplacian1D N
      (div_ne_zero (mul_ne_zero two_ne_zero hL) (by positivity))).posSemidef

/-- Exact eigenvalues `λ_j^(0) = 1 + (4 / h²) sin²((j + 1) π / (2 (N + 1)))` of `fdVacMatrix`. -/
noncomputable def fdVacEig (L : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  1 + 4 / (2 * L / (N + 1)) ^ 2 *
    Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2
theorem fdVacEig_def (L : ℝ) (N : ℕ) : fdVacEig L N = fun j ↦
    1 + 4 / (2 * L / (N + 1)) ^ 2 *
      Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 := by rfl
@[simp] theorem fdVacEig_apply (L : ℝ) (N : ℕ) (j : Fin N) : fdVacEig L N j =
    1 + 4 / (2 * L / (N + 1)) ^ 2 *
      Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 := by rfl

/-- Lower bound `1 ≤ fdVacEig L N j`. -/
theorem one_le_fdVacEig (L : ℝ) (N : ℕ) (j : Fin N) : 1 ≤ fdVacEig L N j := by
  rw [fdVacEig_apply]; linarith [show 0 ≤ 4 / (2 * L / (N + 1)) ^ 2 *
    Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 by positivity]

/-- Strict positivity `0 < fdVacEig L N j`. -/
theorem fdVacEig_pos (L : ℝ) (N : ℕ) (j : Fin N) : 0 < fdVacEig L N j :=
  lt_of_lt_of_le zero_lt_one (one_le_fdVacEig L N j)

/-- Exact DST-I spectral diagonalization `K₀ = Q_N * diagonal (fdVacEig L N) * Q_N`. -/
theorem fdVacMatrix_eq_dstOne (L : ℝ) (N : ℕ) :
    fdVacMatrix L N =
      Matrix.dstOneMatrix N * Matrix.diagonal (fdVacEig L N) * Matrix.dstOneMatrix N := by
  rw [fdVacMatrix_def, Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal,
    show (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.dstOneMatrix N * 1 * Matrix.dstOneMatrix N by
      rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self],
    ← Matrix.diagonal_one, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j <;> [ (subst hij; simp [Matrix.poissonTridiagEig_def]; ring); simp [hij] ]

/-- DST-I inverse square root `Ω₀⁻¹ = Q_N * diagonal (λ_j^(0))^{-1/2} * Q_N`. -/
noncomputable def fdVacInvSqrt (L : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.dstOneMatrix N * Matrix.diagonal (fun j ↦ (Real.sqrt (fdVacEig L N j))⁻¹) *
    Matrix.dstOneMatrix N
theorem fdVacInvSqrt_def (L : ℝ) (N : ℕ) : fdVacInvSqrt L N =
    Matrix.dstOneMatrix N * Matrix.diagonal (fun j ↦ (Real.sqrt (fdVacEig L N j))⁻¹) *
      Matrix.dstOneMatrix N := by rfl

/-- Exact diagonal entry formula for the DST-I counterterm (Eq. C.3). -/
theorem fdVacInvSqrt_diag (L : ℝ) (N : ℕ) (i : Fin N) :
    fdVacInvSqrt L N i i = 2 / ((N : ℝ) + 1) * ∑ j : Fin N,
      Real.sin (((i.1 + 1) * (j.1 + 1) : ℕ) * Real.pi / ((N : ℝ) + 1)) ^ 2 /
        Real.sqrt (fdVacEig L N j) := by
  rw [fdVacInvSqrt_def, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal,
    Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * ((N : ℝ) + 1)⁻¹)
  rw [mul_comm (j.1 + 1) (i.1 + 1), div_eq_mul_inv]; linear_combination
    (Real.sin (((i.1 + 1) * (j.1 + 1) : ℕ) * Real.pi / ((N : ℝ) + 1)) ^ 2 *
      (Real.sqrt (fdVacEig L N j))⁻¹) * hsq

/-- Exact operator square-root inverse identity `(Ω₀⁻¹)² * K₀ = I`. -/
theorem fdVacInvSqrt_mul_self_mul_fdVacMatrix (L : ℝ) (N : ℕ) :
    fdVacInvSqrt L N * fdVacInvSqrt L N * fdVacMatrix L N = 1 := by
  rw [fdVacInvSqrt_def, fdVacMatrix_eq_dstOne]; set Q := Matrix.dstOneMatrix N
  set D1 := Matrix.diagonal (fun j ↦ (Real.sqrt (fdVacEig L N j))⁻¹)
  have hD : D1 * D1 * Matrix.diagonal (fdVacEig L N) = 1 := by
    simp only [D1, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    rw [← mul_inv, Real.mul_self_sqrt (fdVacEig_pos L N i).le,
      inv_mul_cancel₀ (fdVacEig_pos L N i).ne']
  rw [show Q * D1 * Q * (Q * D1 * Q) * (Q * Matrix.diagonal (fdVacEig L N) * Q) =
      Q * (D1 * (Q * Q) * D1 * (Q * Q) * Matrix.diagonal (fdVacEig L N)) * Q by
        simp only [Matrix.mul_assoc], show Q * Q = 1 from Matrix.dstOneMatrix_mul_self N]
  simp only [Matrix.mul_one, hD]; exact Matrix.dstOneMatrix_mul_self N

end Papers.arxiv_2609_27178
