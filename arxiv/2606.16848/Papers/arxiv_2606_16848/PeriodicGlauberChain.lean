module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, "Exact solution of the
   Glauber-Ising model on the finite-length semi-open chain", arXiv:2606.16848 (v2),
   https://arxiv.org/abs/2606.16848, DOI: https://doi.org/10.3390/e28070771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingGlauber
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Discrete 1D Glauber–Ising Ring and Master Equation

Formalization of the discrete 1D Glauber–Ising ring equations (1.2)–(1.4) of Malte Henkel's
*Exact solution of the Glauber-Ising model on the finite-length semi-open chain*
(`arXiv:2606.16848v2`), under standard Lean axioms:

1. **Nearest-neighbor Hamiltonian (Equation (1.2))**: nearest-neighbor coupling matrix
   `isingRingCoupling` on `ZMod N`, identification of `ProbabilityTheory.isingHamiltonian` with
   $-\sum_{n} \sigma_n \sigma_{n+1}$, and single-site spin-flip energy difference.
2. **Glauber heat-bath flip rate (Equation (1.3))**: derivation of the heat-bath flip rate
   $\frac{1}{2}(1 - \sigma_n \tanh((\sigma_{n-1}+\sigma_{n+1})/T))$ from
   `ProbabilityTheory.isingGlauberFlipRate`, plus Glauber spin-sum linearization and the $T \to 0^+$
   limit.
3. **Master equation for the two-point correlator (Equation (1.4))**: exact differential
   equation $\partial_t C_n = -2 C_n + \gamma (C_{n-1} + C_{n+1})$ for $n \ne 0$ and
   $C_0(t) = 1$ with $\gamma = \tanh(2 / T)$ from a shift-invariant initial distribution $p_0$ at
   $T > 0$, together with the $T \to 0^+$ ($\gamma \to 1$) limit.

## Source correspondence

* Equation (1.2), line 237 (`Glauber-semiouvert.tex`): `isingHamiltonian_ring`.
* Equation (1.3), line 245 (`Glauber-semiouvert.tex`): `isingGlauberFlipRate_ring`,
  `tendsto_isingGlauberFlipRate_ring_nhdsGT_zero`.
* Equation (1.4), line 255 (`Glauber-semiouvert.tex`): `IsDiscreteGlauberCorrelator`,
  `hasDerivAt_ringTwoPointCorrelator`, `tendsto_ringTwoPointCorrelator_nhdsGT_zero`,
  `tendsto_ringTwoPointCorrelator_deriv_nhdsGT_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators Matrix Real

namespace Papers.arxiv_2606_16848

/-! ### 1. Discrete 1D Glauber–Ising Model on a Periodic Ring (Equations (1.2)–(1.4)) -/

section DiscreteGlauberRing

/-- Unit nearest-neighbor exchange coupling matrix $J_{i,j} = \delta_{j, i+1} + \delta_{j, i-1}$
on the periodic ring `ZMod N`. -/
@[expose] noncomputable def isingRingCoupling (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ (if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0)

/-- Definitional unfolding of `isingRingCoupling`. -/
lemma isingRingCoupling_def (N : ℕ) :
    isingRingCoupling N = Matrix.of fun i j : ZMod N ↦
      (if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0) := rfl

/-- Entry evaluation of `isingRingCoupling`. -/
@[simp]
lemma isingRingCoupling_apply (N : ℕ) (i j : ZMod N) :
    isingRingCoupling N i j =
      (if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0) := rfl

/-- `isingRingCoupling` is symmetric. -/
theorem isingRingCoupling_symm (N : ℕ) : (isingRingCoupling N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, isingRingCoupling_apply]
  have h1 : (i = j + 1) ↔ (j = i - 1) := by
    constructor <;> intro h <;> subst h <;> ring
  have h2 : (i = j - 1) ↔ (j = i + 1) := by
    constructor <;> intro h <;> subst h <;> ring
  simp only [h1, h2, add_comm]

/-- `isingRingCoupling` is ferromagnetic ($J_{i,j} \ge 0$ for $i \ne j$). -/
theorem isFerromagnetic_isingRingCoupling (N : ℕ) : IsFerromagnetic (isingRingCoupling N) := by
  intro i j _
  simp only [isingRingCoupling_apply]
  positivity

/-- **Equation (1.2)**: On the periodic ring `ZMod N` ($N \ge 1$), the zero-field Ising
Hamiltonian with `isingRingCoupling N` equals $\mathcal{H} = -\sum_{n} \sigma_n \sigma_{n+1}$. -/
theorem isingHamiltonian_ring (N : ℕ) [NeZero N] (ω : ZMod N → Bool) :
    isingHamiltonian (isingRingCoupling N) 0 ω =
      -∑ n : ZMod N, isingSpin (ω n) * isingSpin (ω (n + 1)) := by
  rw [isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, isingRingCoupling_apply]
  have hinner : ∀ i : ZMod N,
      (∑ j : ZMod N,
        ((if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0)) *
          isingSpin (ω i) * isingSpin (ω j)) =
        isingSpin (ω i) * isingSpin (ω (i + 1)) + isingSpin (ω i) * isingSpin (ω (i - 1)) := by
    intro i
    have hs1 : (∑ j : ZMod N,
        (if j = i + 1 then (1 : ℝ) else 0) * isingSpin (ω i) * isingSpin (ω j)) =
        isingSpin (ω i) * isingSpin (ω (i + 1)) := by
      rw [Finset.sum_eq_single (i + 1)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ j : ZMod N,
        (if j = i - 1 then (1 : ℝ) else 0) * isingSpin (ω i) * isingSpin (ω j)) =
        isingSpin (ω i) * isingSpin (ω (i - 1)) := by
      rw [Finset.sum_eq_single (i - 1)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hs1, hs2]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hshift : (∑ i : ZMod N, isingSpin (ω i) * isingSpin (ω (i - 1))) =
      ∑ i : ZMod N, isingSpin (ω i) * isingSpin (ω (i + 1)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, mul_comm]
  rw [hshift]
  ring

private lemma isingHamiltonian_ring_flip_sub (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0)
    (ω : ZMod N → Bool) (n : ZMod N) :
    isingHamiltonian (isingRingCoupling N) 0 (isingFlipSite ω n) -
      isingHamiltonian (isingRingCoupling N) 0 ω =
        2 * isingSpin (ω n) * (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) := by
  rw [isingHamiltonian_ring, isingHamiltonian_ring]
  have hnn1 : n ≠ n - 1 := by
    intro h
    apply h1
    calc (1 : ZMod N) = n - (n - 1) := by ring
      _ = n - n := by rw [← h]
      _ = 0 := sub_self n
  have hterm : ∀ m : ZMod N,
      isingSpin (isingFlipSite ω n m) * isingSpin (isingFlipSite ω n (m + 1)) -
        isingSpin (ω m) * isingSpin (ω (m + 1)) =
      if m = n then -2 * isingSpin (ω n) * isingSpin (ω (n + 1))
      else if m = n - 1 then -2 * isingSpin (ω (n - 1)) * isingSpin (ω n)
      else 0 := by
    intro m
    by_cases hmn : m = n
    · subst hmn
      have hne : m + 1 ≠ m := by
        intro h
        apply h1
        calc (1 : ZMod N) = (m + 1) - m := by ring
          _ = m - m := by rw [h]
          _ = 0 := sub_self m
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        isingFlipSite_same, isingFlipSite_ne _ hne, isingSpin_not]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
      by_cases hmn1 : m = n - 1
      · subst hmn1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_add_cancel,
          isingFlipSite_same, isingFlipSite_ne _ hmn, isingSpin_not]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn1)]
        have hm1n : m + 1 ≠ n := fun h ↦ hmn1 (eq_sub_of_add_eq h)
        rw [isingFlipSite_ne _ hmn, isingFlipSite_ne _ hm1n, sub_self]
  have hsum :
      (∑ m : ZMod N, isingSpin (isingFlipSite ω n m) * isingSpin (isingFlipSite ω n (m + 1))) -
        (∑ m : ZMod N, isingSpin (ω m) * isingSpin (ω (m + 1))) =
      -2 * isingSpin (ω n) * (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    have hsplit : ∀ x : ZMod N,
        (if x = n then -2 * isingSpin (ω n) * isingSpin (ω (n + 1))
         else if x = n - 1 then -2 * isingSpin (ω (n - 1)) * isingSpin (ω n) else 0) =
        (if x = n then -2 * isingSpin (ω n) * isingSpin (ω (n + 1)) else 0) +
        (if x = n - 1 then -2 * isingSpin (ω (n - 1)) * isingSpin (ω n) else 0) := by
      intro x
      by_cases hxn : x = n
      · subst hxn
        simp [hnn1]
      · simp [hxn]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp; ring
  linarith

/-- **Equation (1.3)**: At temperature $T$ ($\beta = 1 / T$), the single-site heat-bath Glauber
flip rate for `isingRingCoupling N` ($N \ge 2$) equals
$\frac{1}{2}\bigl(1 - \sigma_n \tanh((\sigma_{n-1} + \sigma_{n+1}) / T)\bigr)$. -/
theorem isingGlauberFlipRate_ring (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0) (T : ℝ)
    (ω : ZMod N → Bool) (n : ZMod N) :
    isingGlauberFlipRate (1 / T) (isingRingCoupling N) 0 ω n =
      (1 / 2) * (1 - isingSpin (ω n) *
        Real.tanh ((isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / T)) := by
  rw [isingGlauberFlipRate_def, isingBoltzmannWeight_def, isingBoltzmannWeight_def]
  set H₀ := isingHamiltonian (isingRingCoupling N) 0 ω
  set H₁ := isingHamiltonian (isingRingCoupling N) 0 (isingFlipSite ω n)
  set u := (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / T
  have hdiff : -(1 / T) * H₁ = -(1 / T) * H₀ - 2 * isingSpin (ω n) * u := by
    have hd := isingHamiltonian_ring_flip_sub N h1 ω n
    dsimp only [H₀, H₁, u] at hd ⊢
    calc -(1 / T) * H₁ = -(1 / T) * H₀ - (1 / T) * (H₁ - H₀) := by ring
      _ = -(1 / T) * H₀ - (1 / T) * (2 * isingSpin (ω n) *
            (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1)))) := by rw [hd]
      _ = -(1 / T) * H₀ - 2 * isingSpin (ω n) *
            ((isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / T) := by ring
  rw [hdiff, sub_eq_add_neg, Real.exp_add]
  have hw0 : Real.exp (-(1 / T) * H₀) ≠ 0 := Real.exp_ne_zero _
  rw [← mul_one_add (Real.exp (-(1 / T) * H₀)), mul_div_mul_left _ _ hw0, Real.tanh_eq]
  cases hω : ω n
  · simp only [isingSpin_false, mul_neg, mul_one]
    have hpos : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    have hpos2 : 1 + Real.exp (2 * u) ≠ 0 := by positivity
    have hexp : Real.exp (-(-2 * u)) = Real.exp u / Real.exp (-u) := by
      have h2u : -(-2 * u) = u - -u := by ring
      rw [h2u, Real.exp_sub]
    rw [hexp]
    field_simp [hpos, Real.exp_ne_zero (-u)]
    ring
  · simp only [isingSpin_true, mul_one]
    have hpos : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    have hpos2 : 1 + Real.exp (-(2 * u)) ≠ 0 := by positivity
    have hexp : Real.exp (-(2 * u)) = Real.exp (-u) / Real.exp u := by
      have h2u : -(2 * u) = -u - u := by ring
      rw [h2u, Real.exp_sub]
    rw [hexp]
    field_simp [hpos, Real.exp_ne_zero u]
    ring

/-- Glauber linearization identity: for any two Ising spins
$\sigma_{n-1}, \sigma_{n+1} \in \{\pm 1\}$,
$\tanh((\sigma_{n-1} + \sigma_{n+1}) / T) = \frac{1}{2}\tanh(2 / T)(\sigma_{n-1} + \sigma_{n+1})$.
-/
theorem glauber_tanh_spin_sum (a b : Bool) (T : ℝ) :
    Real.tanh ((isingSpin a + isingSpin b) / T) =
      (1 / 2) * Real.tanh (2 / T) * (isingSpin a + isingSpin b) := by
  cases a <;> cases b
  · simp only [isingSpin_false]
    have harg : (-1 + -1) / T = -(2 / T) := by ring
    rw [harg, Real.tanh_neg]
    ring
  · simp [Real.tanh_zero]
  · simp [Real.tanh_zero]
  · simp only [isingSpin_true]
    have harg : (1 + 1) / T = 2 / T := by ring
    rw [harg]
    ring

/-- **Equation (1.4)**: Discrete Glauber two-point correlation equation
$\partial_t C_n(t) = -2 C_n(t) + \gamma (C_{n-1}(t) + C_{n+1}(t))$ for $n \ne 0$,
with $C_0(t) = 1$. -/
@[expose] def IsDiscreteGlauberCorrelator (γ : ℝ) (C : ℝ → ℤ → ℝ) : Prop :=
  (∀ t > 0, ∀ n : ℤ, n ≠ 0 →
    HasDerivAt (fun s ↦ C s n) (-2 * C t n + γ * (C t (n - 1) + C t (n + 1))) t) ∧
    (∀ t > 0, C t 0 = 1)

/-- Definitional unfolding of `IsDiscreteGlauberCorrelator`. -/
lemma isDiscreteGlauberCorrelator_def (γ : ℝ) (C : ℝ → ℤ → ℝ) :
    IsDiscreteGlauberCorrelator γ C =
      ((∀ t > 0, ∀ n : ℤ, n ≠ 0 →
        HasDerivAt (fun s ↦ C s n) (-2 * C t n + γ * (C t (n - 1) + C t (n + 1))) t) ∧
        (∀ t > 0, C t 0 = 1)) := rfl

/-- Characterization of `IsDiscreteGlauberCorrelator`. -/
lemma isDiscreteGlauberCorrelator_iff {γ : ℝ} {C : ℝ → ℤ → ℝ} :
    IsDiscreteGlauberCorrelator γ C ↔
      (∀ t > 0, ∀ n : ℤ, n ≠ 0 →
        HasDerivAt (fun s ↦ C s n) (-2 * C t n + γ * (C t (n - 1) + C t (n + 1))) t) ∧
        (∀ t > 0, C t 0 = 1) := Iff.rfl

/-- At $T = 0$ ($\gamma = 1$), the ordered state $C_n(t) = 1$ solves Equation (1.4). -/
theorem isDiscreteGlauberCorrelator_one_const :
    IsDiscreteGlauberCorrelator 1 (fun _ _ ↦ 1) := by
  refine ⟨fun t _ n _ ↦ ?_, fun _ _ ↦ rfl⟩
  have h0 : (-2 : ℝ) * 1 + 1 * (1 + 1) = 0 := by ring
  rw [h0]
  exact hasDerivAt_const t (1 : ℝ)

/-- Two-point spin correlation $C_n(t) = \langle \sigma_n(t) \sigma_0(t) \rangle$ on the periodic
ring `ZMod N` evolved under `ProbabilityTheory.isingGlauberGenerator`. -/
@[expose] noncomputable def ringTwoPointCorrelator (N : ℕ) [NeZero N] (T : ℝ)
    (p₀ : (ZMod N → Bool) → ℝ) (t : ℝ) (n : ZMod N) : ℝ :=
  ∑ ω : ZMod N → Bool,
    (p₀ ᵥ* NormedSpace.exp (t • isingGlauberGenerator (1 / T) (isingRingCoupling N) 0)) ω *
      (isingSpin (ω n) * isingSpin (ω 0))

/-- Definitional unfolding of `ringTwoPointCorrelator`. -/
lemma ringTwoPointCorrelator_def (N : ℕ) [NeZero N] (T : ℝ)
    (p₀ : (ZMod N → Bool) → ℝ) (t : ℝ) (n : ZMod N) :
    ringTwoPointCorrelator N T p₀ t n =
      ∑ ω : ZMod N → Bool,
        (p₀ ᵥ* NormedSpace.exp (t • isingGlauberGenerator (1 / T) (isingRingCoupling N) 0)) ω *
          (isingSpin (ω n) * isingSpin (ω 0)) := rfl

/-- Normalization constraint $C_0(t) = 1$ for any probability distribution $p_0$. -/
theorem ringTwoPointCorrelator_zero_site (N : ℕ) [NeZero N] (T : ℝ)
    {p₀ : (ZMod N → Bool) → ℝ} (hp₀ : ∑ ω, p₀ ω = 1) (t : ℝ) :
    ringTwoPointCorrelator N T p₀ t 0 = 1 := by
  rw [ringTwoPointCorrelator_def]
  have hsq : ∀ ω : ZMod N → Bool, isingSpin (ω 0) * isingSpin (ω 0) = 1 := fun ω ↦ by
    rw [← sq, isingSpin_sq]
  simp_rw [hsq, mul_one]
  let Q : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ :=
    isingGlauberGenerator (1 / T) (isingRingCoupling N) 0
  have hrow : ∀ σ : ZMod N → Bool, ∑ τ : ZMod N → Bool, Q σ τ = 0 := fun σ ↦ by
    dsimp only [Q]
    rw [isingGlauberGenerator_def]
    simp_rw [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ ↦ sum_isingSingleSiteGenerator_row (1 / T) _ 0 v σ
  have hexp_row : ∀ σ : ZMod N → Bool, ∑ τ : ZMod N → Bool, NormedSpace.exp (t • Q) σ τ = 1 :=
    fun σ ↦ Matrix.sum_exp_smul_row_eq_one hrow t σ
  have hvec : ∀ ω : ZMod N → Bool,
      (p₀ ᵥ* NormedSpace.exp (t • Q)) ω = ∑ σ : ZMod N → Bool, p₀ σ * NormedSpace.exp (t • Q) σ ω :=
    fun _ ↦ rfl
  change ∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (t • Q)) ω = 1
  simp_rw [hvec]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hexp_row, mul_one]
  exact hp₀

private def ringShift {N : ℕ} (ω : ZMod N → Bool) : ZMod N → Bool := fun i ↦ ω (i + 1)

private def ringShiftEquiv (N : ℕ) : (ZMod N → Bool) ≃ (ZMod N → Bool) where
  toFun := ringShift
  invFun ω i := ω (i - 1)
  left_inv ω := by ext i; simp [ringShift]
  right_inv ω := by ext i; simp [ringShift]

private lemma ringShift_injective (N : ℕ) : Function.Injective (ringShift (N := N)) :=
  (ringShiftEquiv N).injective

private lemma isingRingCoupling_shift (N : ℕ) (i j : ZMod N) :
    isingRingCoupling N (i + 1) (j + 1) = isingRingCoupling N i j := by
  simp only [isingRingCoupling_apply]
  have h1 : (j + 1 = i + 1 + 1) ↔ (j = i + 1) := add_right_cancel_iff
  have h2 : (j + 1 = i + 1 - 1) ↔ (j = i - 1) := by
    constructor <;> intro h
    · calc j = (j + 1) - 1 := by ring
        _ = (i + 1 - 1) - 1 := by rw [h]
        _ = i - 1 := by ring
    · calc j + 1 = (i - 1) + 1 := by rw [h]
        _ = i + 1 - 1 := by ring
  simp only [h1, h2]

private lemma isingFlipSite_ringShift (N : ℕ) (ω : ZMod N → Bool) (v : ZMod N) :
    isingFlipSite (ringShift ω) v = ringShift (isingFlipSite ω (v + 1)) := by
  ext i
  by_cases hiv : i = v
  · subst hiv
    simp [ringShift]
  · have hiv1 : i + 1 ≠ v + 1 := fun h ↦ hiv (add_right_cancel h)
    simp [ringShift, hiv, hiv1]

private lemma isingHamiltonian_ring_shift (N : ℕ) [NeZero N] (ω : ZMod N → Bool) :
    isingHamiltonian (isingRingCoupling N) 0 (ringShift ω) =
      isingHamiltonian (isingRingCoupling N) 0 ω := by
  rw [isingHamiltonian_def, isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun i ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j ↦ ?_
  change isingRingCoupling N i j * isingSpin (ω (i + 1)) * isingSpin (ω (j + 1)) =
    isingRingCoupling N (i + 1) (j + 1) * isingSpin (ω (i + 1)) * isingSpin (ω (j + 1))
  rw [isingRingCoupling_shift]

private lemma isingGlauberFlipRate_ring_shift (N : ℕ) [NeZero N] (β : ℝ) (ω : ZMod N → Bool)
    (v : ZMod N) :
    isingGlauberFlipRate β (isingRingCoupling N) 0 (ringShift ω) v =
      isingGlauberFlipRate β (isingRingCoupling N) 0 ω (v + 1) := by
  simp only [isingGlauberFlipRate_def, isingBoltzmannWeight_def, isingFlipSite_ringShift,
    isingHamiltonian_ring_shift]

private lemma isingSingleSiteGenerator_ring_shift (N : ℕ) [NeZero N] (β : ℝ) (v : ZMod N)
    (σ τ : ZMod N → Bool) :
    isingSingleSiteGenerator β (isingRingCoupling N) 0 v (ringShift σ) (ringShift τ) =
      isingSingleSiteGenerator β (isingRingCoupling N) 0 (v + 1) σ τ := by
  simp only [isingSingleSiteGenerator_apply, isingFlipSite_ringShift,
    (ringShift_injective N).eq_iff, isingGlauberFlipRate_ring_shift]

private lemma isingGlauberGenerator_ring_shift (N : ℕ) [NeZero N] (β : ℝ)
    (σ τ : ZMod N → Bool) :
    isingGlauberGenerator β (isingRingCoupling N) 0 (ringShift σ) (ringShift τ) =
      isingGlauberGenerator β (isingRingCoupling N) 0 σ τ := by
  simp only [isingGlauberGenerator_apply, isingSingleSiteGenerator_ring_shift]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ rfl

private lemma matrix_mul_ringShift {N : ℕ} [NeZero N]
    {A B : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ}
    (hA : ∀ σ τ, A (ringShift σ) (ringShift τ) = A σ τ)
    (hB : ∀ σ τ, B (ringShift σ) (ringShift τ) = B σ τ)
    (σ τ : ZMod N → Bool) :
    (A * B) (ringShift σ) (ringShift τ) = (A * B) σ τ := by
  simp only [Matrix.mul_apply]
  refine Fintype.sum_equiv (ringShiftEquiv N).symm _ _ fun η ↦ ?_
  have hη : ringShift ((ringShiftEquiv N).symm η) = η := (ringShiftEquiv N).apply_symm_apply η
  calc A (ringShift σ) η * B η (ringShift τ)
      = A (ringShift σ) (ringShift ((ringShiftEquiv N).symm η)) *
          B (ringShift ((ringShiftEquiv N).symm η)) (ringShift τ) := by rw [hη]
    _ = A σ ((ringShiftEquiv N).symm η) * B ((ringShiftEquiv N).symm η) τ := by rw [hA, hB]

private lemma matrix_pow_smul_ringShift {N : ℕ} [NeZero N]
    {Q : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ}
    (hQ : ∀ σ τ, Q (ringShift σ) (ringShift τ) = Q σ τ) (t : ℝ) :
    ∀ k : ℕ, ∀ σ τ : ZMod N → Bool,
      ((t • Q) ^ k) (ringShift σ) (ringShift τ) = ((t • Q) ^ k) σ τ
  | 0, σ, τ => by
      simp only [pow_zero, Matrix.one_apply, (ringShift_injective N).eq_iff]
  | k + 1, σ, τ => by
      rw [pow_succ]
      exact matrix_mul_ringShift (matrix_pow_smul_ringShift hQ t k)
        (fun a b ↦ by simp only [Matrix.smul_apply, smul_eq_mul, hQ]) σ τ

private lemma matrix_exp_smul_ringShift {N : ℕ} [NeZero N]
    {Q : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ}
    (hQ : ∀ σ τ, Q (ringShift σ) (ringShift τ) = Q σ τ) (t : ℝ) (σ τ : ZMod N → Bool) :
    NormedSpace.exp (t • Q) (ringShift σ) (ringShift τ) = NormedSpace.exp (t • Q) σ τ := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M (ringShift σ) (ringShift τ) - M σ τ
      map_add' := fun A B ↦ by simp only [Matrix.add_apply]; ring
      map_smul' := fun c A ↦ by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Lc : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ →L[ℝ] ℝ :=
    ⟨L, L.continuous_of_finiteDimensional⟩
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • Q) ^ k) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).summable
  have h0 : Lc (NormedSpace.exp (t • Q)) = 0 := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ)]
    rw [Lc.map_tsum hsum]
    have hterm : ∀ k : ℕ, Lc (((k.factorial : ℝ)⁻¹) • (t • Q) ^ k) = 0 := fun k ↦ by
      change ((k.factorial : ℝ)⁻¹ * ((t • Q) ^ k) (ringShift σ) (ringShift τ)) -
          ((k.factorial : ℝ)⁻¹ * ((t • Q) ^ k) σ τ) = 0
      rw [matrix_pow_smul_ringShift hQ t k σ τ, sub_self]
    simp [hterm]
  exact sub_eq_zero.mp h0

private lemma vecMul_exp_smul_ringShift {N : ℕ} [NeZero N]
    {Q : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ}
    (hQ : ∀ σ τ, Q (ringShift σ) (ringShift τ) = Q σ τ)
    {p₀ : (ZMod N → Bool) → ℝ} (hp₀ : ∀ ω : ZMod N → Bool, p₀ (ringShift ω) = p₀ ω)
    (t : ℝ) (ω : ZMod N → Bool) :
    (p₀ ᵥ* NormedSpace.exp (t • Q)) (ringShift ω) = (p₀ ᵥ* NormedSpace.exp (t • Q)) ω := by
  simp only [Matrix.vecMul, dotProduct]
  refine (Fintype.sum_equiv (ringShiftEquiv N) _ _ fun σ ↦ ?_).symm
  change p₀ σ * NormedSpace.exp (t • Q) σ ω =
    p₀ (ringShift σ) * NormedSpace.exp (t • Q) (ringShift σ) (ringShift ω)
  rw [hp₀ σ, matrix_exp_smul_ringShift hQ t σ ω]

private lemma ring_twoSpin_shift {N : ℕ} [NeZero N] {μ : (ZMod N → Bool) → ℝ}
    (hμ : ∀ ω : ZMod N → Bool, μ (ringShift ω) = μ ω) (m k : ZMod N) :
    ∑ ω : ZMod N → Bool, μ ω * (isingSpin (ω (m + 1)) * isingSpin (ω (k + 1))) =
      ∑ ω : ZMod N → Bool, μ ω * (isingSpin (ω m) * isingSpin (ω k)) := by
  refine Fintype.sum_equiv (ringShiftEquiv N) _ _ fun ω ↦ ?_
  change μ ω * (isingSpin (ω (m + 1)) * isingSpin (ω (k + 1))) =
    μ (ringShift ω) * (isingSpin (ringShift ω m) * isingSpin (ringShift ω k))
  rw [hμ ω]
  rfl

private lemma isingGlauberGenerator_ring_mulVec_twoSpin (N : ℕ) [NeZero N]
    (h1 : (1 : ZMod N) ≠ 0) (T : ℝ) {n : ZMod N} (hn : n ≠ 0) (ω : ZMod N → Bool) :
    (isingGlauberGenerator (1 / T) (isingRingCoupling N) 0 *ᵥ
      fun η : ZMod N → Bool ↦ isingSpin (η n) * isingSpin (η 0)) ω =
      -2 * (isingSpin (ω n) * isingSpin (ω 0)) +
        (Real.tanh (2 / T) / 2) *
          (isingSpin (ω (n - 1)) * isingSpin (ω 0) +
            isingSpin (ω (n + 1)) * isingSpin (ω 0) +
            isingSpin (ω n) * isingSpin (ω (-1)) +
            isingSpin (ω n) * isingSpin (ω 1)) := by
  rw [isingGlauberGenerator_def, Matrix.sum_mulVec, Finset.sum_apply]
  have hsingle : ∀ v : ZMod N,
      (isingSingleSiteGenerator (1 / T) (isingRingCoupling N) 0 v *ᵥ
        fun η : ZMod N → Bool ↦ isingSpin (η n) * isingSpin (η 0)) ω =
      isingGlauberFlipRate (1 / T) (isingRingCoupling N) 0 ω v *
        (isingSpin (isingFlipSite ω v n) * isingSpin (isingFlipSite ω v 0) -
          isingSpin (ω n) * isingSpin (ω 0)) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, isingSingleSiteGenerator_apply]
    have hne : isingFlipSite ω v ≠ ω := isingFlipSite_ne_self ω v
    rw [← Finset.sum_subset (Finset.subset_univ ({isingFlipSite ω v, ω} : Finset _))
      (fun τ _ hτ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
        simp [hτ.1, hτ.2]),
      Finset.sum_pair hne]
    simp [hne.symm]
    ring
  simp_rw [hsingle]
  have hzero : ∀ v ∈ (Finset.univ : Finset (ZMod N)), v ∉ ({n, 0} : Finset (ZMod N)) →
      isingGlauberFlipRate (1 / T) (isingRingCoupling N) 0 ω v *
        (isingSpin (isingFlipSite ω v n) * isingSpin (isingFlipSite ω v 0) -
          isingSpin (ω n) * isingSpin (ω 0)) = 0 := by
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [isingFlipSite_ne _ (Ne.symm hv.1), isingFlipSite_ne _ (Ne.symm hv.2), sub_self, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({n, 0} : Finset (ZMod N))) hzero,
    Finset.sum_pair hn]
  rw [isingFlipSite_same, isingFlipSite_ne _ (Ne.symm hn),
    isingFlipSite_ne _ hn, isingFlipSite_same, isingSpin_not, isingSpin_not]
  rw [isingGlauberFlipRate_ring N h1 T ω n, isingGlauberFlipRate_ring N h1 T ω 0,
    glauber_tanh_spin_sum, glauber_tanh_spin_sum]
  have hsqn : isingSpin (ω n) * isingSpin (ω n) = 1 := by rw [← sq, isingSpin_sq]
  have hsq0 : isingSpin (ω 0) * isingSpin (ω 0) = 1 := by rw [← sq, isingSpin_sq]
  calc (1 / 2) * (1 - isingSpin (ω n) *
          ((1 / 2) * Real.tanh (2 / T) * (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))))) *
        (-isingSpin (ω n) * isingSpin (ω 0) - isingSpin (ω n) * isingSpin (ω 0)) +
      (1 / 2) * (1 - isingSpin (ω 0) *
          ((1 / 2) * Real.tanh (2 / T) * (isingSpin (ω (0 - 1)) + isingSpin (ω (0 + 1))))) *
        (isingSpin (ω n) * -isingSpin (ω 0) - isingSpin (ω n) * isingSpin (ω 0))
    _ = -2 * (isingSpin (ω n) * isingSpin (ω 0)) +
          (Real.tanh (2 / T) / 2) *
            ((isingSpin (ω n) * isingSpin (ω n)) *
              (isingSpin (ω (n - 1)) * isingSpin (ω 0) +
                isingSpin (ω (n + 1)) * isingSpin (ω 0)) +
              (isingSpin (ω 0) * isingSpin (ω 0)) *
                (isingSpin (ω n) * isingSpin (ω (-1)) +
                  isingSpin (ω n) * isingSpin (ω 1))) := by
        rw [zero_sub, zero_add]
        ring
    _ = _ := by rw [hsqn, hsq0]; ring

private lemma hasDerivAt_twoPointCorrelator_of_mulVec {N : ℕ} [NeZero N]
    (Q : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ)
    (hQ : ∀ σ τ, Q (ringShift σ) (ringShift τ) = Q σ τ)
    (p₀ : (ZMod N → Bool) → ℝ)
    (hp₀ : ∀ ω : ZMod N → Bool, p₀ (ringShift ω) = p₀ ω)
    (γ : ℝ) (t : ℝ) (n : ZMod N)
    (hmulVec : ∀ ω : ZMod N → Bool,
      (Q *ᵥ fun η : ZMod N → Bool ↦ isingSpin (η n) * isingSpin (η 0)) ω =
        -2 * (isingSpin (ω n) * isingSpin (ω 0)) +
          (γ / 2) *
            (isingSpin (ω (n - 1)) * isingSpin (ω 0) +
              isingSpin (ω (n + 1)) * isingSpin (ω 0) +
              isingSpin (ω n) * isingSpin (ω (-1)) +
              isingSpin (ω n) * isingSpin (ω 1))) :
    HasDerivAt
      (fun s ↦ ∑ ω : ZMod N → Bool,
        (p₀ ᵥ* NormedSpace.exp (s • Q)) ω * (isingSpin (ω n) * isingSpin (ω 0)))
      (-2 * (∑ ω : ZMod N → Bool,
          (p₀ ᵥ* NormedSpace.exp (t • Q)) ω * (isingSpin (ω n) * isingSpin (ω 0))) +
        γ *
          ((∑ ω : ZMod N → Bool,
              (p₀ ᵥ* NormedSpace.exp (t • Q)) ω * (isingSpin (ω (n - 1)) * isingSpin (ω 0))) +
           (∑ ω : ZMod N → Bool,
              (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
                (isingSpin (ω (n + 1)) * isingSpin (ω 0))))) t := by
  let f : (ZMod N → Bool) → ℝ := fun ω ↦ isingSpin (ω n) * isingSpin (ω 0)
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q))
      (NormedSpace.exp (t • Q) * Q) t :=
    Matrix.hasDerivAt_exp_smul Q t
  have hderiv_entry : ∀ ω : ZMod N → Bool,
      HasDerivAt (fun s ↦ (p₀ ᵥ* NormedSpace.exp (s • Q)) ω * f ω)
        ((p₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) ω * f ω) t := by
    intro ω
    have hvec : HasDerivAt (fun s : ℝ ↦ (p₀ ᵥ* NormedSpace.exp (s • Q)) ω)
        ((p₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) ω) t := by
      have hvec_eq : ∀ s : ℝ, (p₀ ᵥ* NormedSpace.exp (s • Q)) ω =
          ∑ η : ZMod N → Bool, p₀ η * NormedSpace.exp (s • Q) η ω := fun _ ↦ rfl
      simp_rw [hvec_eq]
      refine HasDerivAt.fun_sum fun η _ ↦ ?_
      have hentry : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q) η ω)
          ((NormedSpace.exp (t • Q) * Q) η ω) t :=
        ((hasDerivAt_pi).mp ((hasDerivAt_pi).mp hexp η)) ω
      exact hentry.const_mul (p₀ η)
    exact hvec.mul_const (f ω)
  have hsum_deriv :
      HasDerivAt (fun s ↦ ∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (s • Q)) ω * f ω)
        (∑ ω : ZMod N → Bool, (p₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) ω * f ω) t :=
    HasDerivAt.fun_sum fun ω _ ↦ hderiv_entry ω
  refine hsum_deriv.congr_deriv ?_
  have hdot : (∑ ω : ZMod N → Bool, (p₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) ω * f ω) =
      ∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (t • Q)) ω * (Q *ᵥ f) ω := by
    rw [← Matrix.vecMul_vecMul]
    exact (Matrix.dotProduct_mulVec (p₀ ᵥ* NormedSpace.exp (t • Q)) Q f).symm
  rw [hdot]
  have hmul : ∀ ω : ZMod N → Bool,
      (p₀ ᵥ* NormedSpace.exp (t • Q)) ω * (Q *ᵥ f) ω =
      -2 * ((p₀ ᵥ* NormedSpace.exp (t • Q)) ω * f ω) +
        (γ *
          ((p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
              (isingSpin (ω (n - 1)) * isingSpin (ω 0)) +
            (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
              (isingSpin (ω (n + 1)) * isingSpin (ω 0)) +
            (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
              (isingSpin (ω n) * isingSpin (ω (-1))) +
            (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
              (isingSpin (ω n) * isingSpin (ω 1)))) / 2 := by
    intro ω
    dsimp only [f]
    rw [hmulVec ω]
    ring
  simp only [hmul, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hμ : ∀ ω : ZMod N → Bool,
      (p₀ ᵥ* NormedSpace.exp (t • Q)) (ringShift ω) = (p₀ ᵥ* NormedSpace.exp (t • Q)) ω :=
    vecMul_exp_smul_ringShift hQ hp₀ t
  have hs1 : (∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
      (isingSpin (ω n) * isingSpin (ω (-1)))) =
      ∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
        (isingSpin (ω (n + 1)) * isingSpin (ω 0)) := by
    simpa only [neg_add_cancel] using (ring_twoSpin_shift hμ n (-1)).symm
  have hs2 : (∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
      (isingSpin (ω n) * isingSpin (ω 1))) =
      ∑ ω : ZMod N → Bool, (p₀ ᵥ* NormedSpace.exp (t • Q)) ω *
        (isingSpin (ω (n - 1)) * isingSpin (ω 0)) := by
    simpa only [sub_add_cancel, zero_add] using ring_twoSpin_shift hμ (n - 1) 0
  rw [hs1, hs2]
  ring

/-- **Equation (1.4) from `IsingGlauber`**: For any shift-invariant initial distribution $p_0$
on `ZMod N` ($N \ge 2$) and temperature $T > 0$, `ringTwoPointCorrelator N T p₀` satisfies
$\partial_t C_n(t) = -2 C_n(t) + \gamma (C_{n-1}(t) + C_{n+1}(t))$ for $n \ne 0$ with
$\gamma = \tanh(2 / T)$. -/
theorem hasDerivAt_ringTwoPointCorrelator (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0) (T : ℝ)
    (_hT : 0 < T) (p₀ : (ZMod N → Bool) → ℝ)
    (hp₀ : ∀ ω : ZMod N → Bool, p₀ (fun i ↦ ω (i + 1)) = p₀ ω)
    (t : ℝ) {n : ZMod N} (hn : n ≠ 0) :
    HasDerivAt (fun s ↦ ringTwoPointCorrelator N T p₀ s n)
      (-2 * ringTwoPointCorrelator N T p₀ t n +
        Real.tanh (2 / T) *
          (ringTwoPointCorrelator N T p₀ t (n - 1) +
            ringTwoPointCorrelator N T p₀ t (n + 1))) t := by
  exact hasDerivAt_twoPointCorrelator_of_mulVec
    (isingGlauberGenerator (1 / T) (isingRingCoupling N) 0)
    (isingGlauberGenerator_ring_shift N (1 / T))
    p₀ hp₀ (Real.tanh (2 / T)) t n
    (isingGlauberGenerator_ring_mulVec_twoSpin N h1 T hn)

/-- Zero-temperature ($T \to 0^+$) single-site Glauber flip rate on the periodic ring `ZMod N`:
$\frac{1}{2}\bigl(1 - \sigma_n (\sigma_{n-1} + \sigma_{n+1}) / 2\bigr)$. -/
@[expose] noncomputable def isingRingZeroTempFlipRate (N : ℕ) (ω : ZMod N → Bool)
    (n : ZMod N) : ℝ :=
  (1 / 2) * (1 - isingSpin (ω n) * ((isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / 2))

/-- Definitional unfolding of `isingRingZeroTempFlipRate`. -/
lemma isingRingZeroTempFlipRate_def (N : ℕ) (ω : ZMod N → Bool) (n : ZMod N) :
    isingRingZeroTempFlipRate N ω n =
      (1 / 2) * (1 - isingSpin (ω n) * ((isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / 2)) :=
  rfl

/-- Zero-temperature ($T \to 0^+$) single-site Glauber generator at vertex `v` on `ZMod N`. -/
@[expose] noncomputable def isingRingZeroTempSingleSiteGenerator (N : ℕ) [NeZero N]
    (v : ZMod N) : Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ :=
  Matrix.of fun σ τ ↦
    if τ = isingFlipSite σ v then isingRingZeroTempFlipRate N σ v
    else if τ = σ then -isingRingZeroTempFlipRate N σ v
    else 0

/-- Entrywise evaluation of `isingRingZeroTempSingleSiteGenerator`. -/
lemma isingRingZeroTempSingleSiteGenerator_apply (N : ℕ) [NeZero N] (v : ZMod N)
    (σ τ : ZMod N → Bool) :
    isingRingZeroTempSingleSiteGenerator N v σ τ =
      if τ = isingFlipSite σ v then isingRingZeroTempFlipRate N σ v
      else if τ = σ then -isingRingZeroTempFlipRate N σ v
      else 0 := rfl

/-- Zero-temperature ($T \to 0^+$) continuous-time Glauber generator on the periodic ring
`ZMod N`. -/
@[expose] noncomputable def isingRingZeroTempGenerator (N : ℕ) [NeZero N] :
    Matrix (ZMod N → Bool) (ZMod N → Bool) ℝ :=
  ∑ v : ZMod N, isingRingZeroTempSingleSiteGenerator N v

/-- Entrywise evaluation of `isingRingZeroTempGenerator`. -/
lemma isingRingZeroTempGenerator_apply (N : ℕ) [NeZero N] (σ τ : ZMod N → Bool) :
    isingRingZeroTempGenerator N σ τ =
      ∑ v : ZMod N, isingRingZeroTempSingleSiteGenerator N v σ τ := by
  simp [isingRingZeroTempGenerator]

/-- Zero-temperature ($T \to 0^+$) two-point spin correlation
$C_n^{(0)}(t) = \langle \sigma_n(t) \sigma_0(t) \rangle$ on `ZMod N`. -/
@[expose] noncomputable def ringTwoPointCorrelatorZeroTemp (N : ℕ) [NeZero N]
    (p₀ : (ZMod N → Bool) → ℝ) (t : ℝ) (n : ZMod N) : ℝ :=
  ∑ ω : ZMod N → Bool,
    (p₀ ᵥ* NormedSpace.exp (t • isingRingZeroTempGenerator N)) ω *
      (isingSpin (ω n) * isingSpin (ω 0))

/-- Definitional unfolding of `ringTwoPointCorrelatorZeroTemp`. -/
lemma ringTwoPointCorrelatorZeroTemp_def (N : ℕ) [NeZero N]
    (p₀ : (ZMod N → Bool) → ℝ) (t : ℝ) (n : ZMod N) :
    ringTwoPointCorrelatorZeroTemp N p₀ t n =
      ∑ ω : ZMod N → Bool,
        (p₀ ᵥ* NormedSpace.exp (t • isingRingZeroTempGenerator N)) ω *
          (isingSpin (ω n) * isingSpin (ω 0)) := rfl

private lemma isingRingZeroTempFlipRate_shift (N : ℕ) (ω : ZMod N → Bool) (v : ZMod N) :
    isingRingZeroTempFlipRate N (ringShift ω) v = isingRingZeroTempFlipRate N ω (v + 1) := by
  simp only [isingRingZeroTempFlipRate_def, ringShift]
  have hsub : v - 1 + 1 = v + 1 - 1 := by ring
  rw [hsub]

private lemma isingRingZeroTempGenerator_shift (N : ℕ) [NeZero N] (σ τ : ZMod N → Bool) :
    isingRingZeroTempGenerator N (ringShift σ) (ringShift τ) =
      isingRingZeroTempGenerator N σ τ := by
  simp only [isingRingZeroTempGenerator_apply, isingRingZeroTempSingleSiteGenerator_apply,
    isingFlipSite_ringShift, (ringShift_injective N).eq_iff, isingRingZeroTempFlipRate_shift]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ rfl

private lemma isingRingZeroTempGenerator_mulVec_twoSpin (N : ℕ) [NeZero N] {n : ZMod N}
    (hn : n ≠ 0) (ω : ZMod N → Bool) :
    (isingRingZeroTempGenerator N *ᵥ
      fun η : ZMod N → Bool ↦ isingSpin (η n) * isingSpin (η 0)) ω =
      -2 * (isingSpin (ω n) * isingSpin (ω 0)) +
        (1 / 2) *
          (isingSpin (ω (n - 1)) * isingSpin (ω 0) +
            isingSpin (ω (n + 1)) * isingSpin (ω 0) +
            isingSpin (ω n) * isingSpin (ω (-1)) +
            isingSpin (ω n) * isingSpin (ω 1)) := by
  rw [isingRingZeroTempGenerator, Matrix.sum_mulVec, Finset.sum_apply]
  have hsingle : ∀ v : ZMod N,
      (isingRingZeroTempSingleSiteGenerator N v *ᵥ
        fun η : ZMod N → Bool ↦ isingSpin (η n) * isingSpin (η 0)) ω =
      isingRingZeroTempFlipRate N ω v *
        (isingSpin (isingFlipSite ω v n) * isingSpin (isingFlipSite ω v 0) -
          isingSpin (ω n) * isingSpin (ω 0)) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, isingRingZeroTempSingleSiteGenerator_apply]
    have hne : isingFlipSite ω v ≠ ω := isingFlipSite_ne_self ω v
    rw [← Finset.sum_subset (Finset.subset_univ ({isingFlipSite ω v, ω} : Finset _))
      (fun τ _ hτ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
        simp [hτ.1, hτ.2]),
      Finset.sum_pair hne]
    simp [hne.symm]
    ring
  simp_rw [hsingle]
  have hzero : ∀ v ∈ (Finset.univ : Finset (ZMod N)), v ∉ ({n, 0} : Finset (ZMod N)) →
      isingRingZeroTempFlipRate N ω v *
        (isingSpin (isingFlipSite ω v n) * isingSpin (isingFlipSite ω v 0) -
          isingSpin (ω n) * isingSpin (ω 0)) = 0 := by
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [isingFlipSite_ne _ (Ne.symm hv.1), isingFlipSite_ne _ (Ne.symm hv.2), sub_self, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({n, 0} : Finset (ZMod N))) hzero,
    Finset.sum_pair hn]
  rw [isingFlipSite_same, isingFlipSite_ne _ (Ne.symm hn),
    isingFlipSite_ne _ hn, isingFlipSite_same, isingSpin_not, isingSpin_not]
  rw [isingRingZeroTempFlipRate_def, isingRingZeroTempFlipRate_def]
  have hsqn : isingSpin (ω n) * isingSpin (ω n) = 1 := by rw [← sq, isingSpin_sq]
  have hsq0 : isingSpin (ω 0) * isingSpin (ω 0) = 1 := by rw [← sq, isingSpin_sq]
  calc (1 / 2) * (1 - isingSpin (ω n) * ((isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / 2)) *
        (-isingSpin (ω n) * isingSpin (ω 0) - isingSpin (ω n) * isingSpin (ω 0)) +
      (1 / 2) * (1 - isingSpin (ω 0) * ((isingSpin (ω (0 - 1)) + isingSpin (ω (0 + 1))) / 2)) *
        (isingSpin (ω n) * -isingSpin (ω 0) - isingSpin (ω n) * isingSpin (ω 0))
    _ = -2 * (isingSpin (ω n) * isingSpin (ω 0)) +
          (1 / 2) *
            ((isingSpin (ω n) * isingSpin (ω n)) *
              (isingSpin (ω (n - 1)) * isingSpin (ω 0) +
                isingSpin (ω (n + 1)) * isingSpin (ω 0)) +
              (isingSpin (ω 0) * isingSpin (ω 0)) *
                (isingSpin (ω n) * isingSpin (ω (-1)) +
                  isingSpin (ω n) * isingSpin (ω 1))) := by
        rw [zero_sub, zero_add]
        ring
    _ = _ := by rw [hsqn, hsq0]; ring

/-- At $T = 0$ ($\gamma = 1$), `ringTwoPointCorrelatorZeroTemp N p₀` satisfies Equation (1.4) for
any shift-invariant initial distribution $p_0$ on `ZMod N` ($N \ge 2$). -/
theorem hasDerivAt_ringTwoPointCorrelatorZeroTemp (N : ℕ) [NeZero N]
    (p₀ : (ZMod N → Bool) → ℝ)
    (hp₀ : ∀ ω : ZMod N → Bool, p₀ (fun i ↦ ω (i + 1)) = p₀ ω)
    (t : ℝ) {n : ZMod N} (hn : n ≠ 0) :
    HasDerivAt (fun s ↦ ringTwoPointCorrelatorZeroTemp N p₀ s n)
      (-2 * ringTwoPointCorrelatorZeroTemp N p₀ t n +
        1 * (ringTwoPointCorrelatorZeroTemp N p₀ t (n - 1) +
          ringTwoPointCorrelatorZeroTemp N p₀ t (n + 1))) t := by
  simp_rw [ringTwoPointCorrelatorZeroTemp_def]
  rw [one_mul]
  simpa only [one_mul] using
    hasDerivAt_twoPointCorrelator_of_mulVec
      (isingRingZeroTempGenerator N) (isingRingZeroTempGenerator_shift N)
      p₀ hp₀ 1 t n (isingRingZeroTempGenerator_mulVec_twoSpin N hn)

/-- As $T \to 0^+$, $\tanh(2 / T) \to 1$. -/
theorem tendsto_tanh_two_div_nhdsGT_zero :
    Filter.Tendsto (fun T : ℝ ↦ Real.tanh (2 / T)) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [div_eq_mul_inv]
  exact Real.tendsto_tanh_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop zero_lt_two)

/-- As $T \to 0^+$, the periodic-ring Glauber heat-bath flip rate converges to the
zero-temperature flip rate $\frac{1}{2}(1 - \sigma_n (\sigma_{n-1} + \sigma_{n+1}) / 2)$. -/
theorem tendsto_isingGlauberFlipRate_ring_nhdsGT_zero (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0)
    (ω : ZMod N → Bool) (n : ZMod N) :
    Filter.Tendsto (fun T : ℝ ↦ isingGlauberFlipRate (1 / T) (isingRingCoupling N) 0 ω n)
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * (1 - isingSpin (ω n) *
        ((isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))) / 2)))) := by
  have hEq : (fun T : ℝ ↦ isingGlauberFlipRate (1 / T) (isingRingCoupling N) 0 ω n) =
      fun T : ℝ ↦ (1 / 2) * (1 - isingSpin (ω n) *
        ((1 / 2) * Real.tanh (2 / T) * (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))))) := by
    ext T
    rw [isingGlauberFlipRate_ring N h1 T ω n, glauber_tanh_spin_sum]
  rw [hEq]
  have hlim : Filter.Tendsto (fun T : ℝ ↦ (1 / 2) * (1 - isingSpin (ω n) *
      ((1 / 2) * Real.tanh (2 / T) * (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))))))
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * (1 - isingSpin (ω n) *
        ((1 / 2) * 1 * (isingSpin (ω (n - 1)) + isingSpin (ω (n + 1))))))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.sub
        (tendsto_const_nhds.mul
          ((tendsto_const_nhds.mul tendsto_tanh_two_div_nhdsGT_zero).mul tendsto_const_nhds)))
  convert hlim using 2
  ring

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma matrix_exp_continuous {S : Type*} [Fintype S] [DecidableEq S] :
    Continuous (NormedSpace.exp : Matrix S S ℝ → Matrix S S ℝ) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous

/-- As $T \to 0^+$, the finite-temperature two-point spin correlator `ringTwoPointCorrelator`
converges to the zero-temperature Glauber correlator `ringTwoPointCorrelatorZeroTemp`. -/
theorem tendsto_ringTwoPointCorrelator_nhdsGT_zero (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0)
    (p₀ : (ZMod N → Bool) → ℝ) (t : ℝ) (n : ZMod N) :
    Filter.Tendsto (fun T : ℝ ↦ ringTwoPointCorrelator N T p₀ t n) (𝓝[>] 0)
      (𝓝 (ringTwoPointCorrelatorZeroTemp N p₀ t n)) := by
  have hgen_entry : ∀ σ τ : ZMod N → Bool,
      Filter.Tendsto
        (fun T : ℝ ↦ isingGlauberGenerator (1 / T) (isingRingCoupling N) 0 σ τ)
        (𝓝[>] 0) (𝓝 (isingRingZeroTempGenerator N σ τ)) := by
    intro σ τ
    simp_rw [isingGlauberGenerator_apply, isingSingleSiteGenerator_apply]
    rw [isingRingZeroTempGenerator_apply]
    refine tendsto_finset_sum' Finset.univ fun v _ ↦ ?_
    rw [isingRingZeroTempSingleSiteGenerator_apply]
    by_cases hflip : τ = isingFlipSite σ v
    · simp only [hflip, ↓reduceIte]
      exact tendsto_isingGlauberFlipRate_ring_nhdsGT_zero N h1 σ v
    · by_cases hself : τ = σ
      · subst hself
        simp only [(isingFlipSite_ne_self τ v).symm, ↓reduceIte]
        exact (tendsto_isingGlauberFlipRate_ring_nhdsGT_zero N h1 τ v).neg
      · simp only [hflip, hself, ↓reduceIte]
        exact tendsto_const_nhds
  have hgen_mat :
      Filter.Tendsto (fun T : ℝ ↦ isingGlauberGenerator (1 / T) (isingRingCoupling N) 0)
        (𝓝[>] 0) (𝓝 (isingRingZeroTempGenerator N)) :=
    tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun τ ↦ hgen_entry σ τ
  have hexp_mat :
      Filter.Tendsto
        (fun T : ℝ ↦ NormedSpace.exp (t • isingGlauberGenerator (1 / T) (isingRingCoupling N) 0))
        (𝓝[>] 0) (𝓝 (NormedSpace.exp (t • isingRingZeroTempGenerator N))) :=
    (matrix_exp_continuous.tendsto _).comp (tendsto_const_nhds.smul hgen_mat)
  have hexp_entry : ∀ σ τ : ZMod N → Bool,
      Filter.Tendsto
        (fun T : ℝ ↦
          NormedSpace.exp (t • isingGlauberGenerator (1 / T) (isingRingCoupling N) 0) σ τ)
        (𝓝[>] 0) (𝓝 (NormedSpace.exp (t • isingRingZeroTempGenerator N) σ τ)) :=
    fun σ τ ↦ (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hexp_mat) σ)) τ
  simp_rw [ringTwoPointCorrelator_def, ringTwoPointCorrelatorZeroTemp_def]
  refine tendsto_finset_sum' Finset.univ fun ω _ ↦ Filter.Tendsto.mul ?_ tendsto_const_nhds
  simp only [Matrix.vecMul, dotProduct]
  exact tendsto_finset_sum' Finset.univ fun σ _ ↦ tendsto_const_nhds.mul (hexp_entry σ ω)

/-- As $T \to 0^+$, the finite-temperature Equation (1.4) right-hand side converges to the
$\gamma = 1$ zero-temperature Equation (1.4) right-hand side. -/
theorem tendsto_ringTwoPointCorrelator_deriv_nhdsGT_zero (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0)
    (p₀ : (ZMod N → Bool) → ℝ) (t : ℝ) (n : ZMod N) :
    Filter.Tendsto
      (fun T : ℝ ↦ -2 * ringTwoPointCorrelator N T p₀ t n +
        Real.tanh (2 / T) *
          (ringTwoPointCorrelator N T p₀ t (n - 1) +
            ringTwoPointCorrelator N T p₀ t (n + 1)))
      (𝓝[>] 0)
      (𝓝 (-2 * ringTwoPointCorrelatorZeroTemp N p₀ t n +
        1 * (ringTwoPointCorrelatorZeroTemp N p₀ t (n - 1) +
          ringTwoPointCorrelatorZeroTemp N p₀ t (n + 1)))) :=
  (tendsto_const_nhds.mul (tendsto_ringTwoPointCorrelator_nhdsGT_zero N h1 p₀ t n)).add
    (tendsto_tanh_two_div_nhdsGT_zero.mul
      ((tendsto_ringTwoPointCorrelator_nhdsGT_zero N h1 p₀ t (n - 1)).add
        (tendsto_ringTwoPointCorrelator_nhdsGT_zero N h1 p₀ t (n + 1))))

/-- As $T \to 0^+$, the time derivative $\partial_t C_n(t)$ converges to the time derivative of
the zero-temperature Glauber correlator `ringTwoPointCorrelatorZeroTemp`. -/
theorem tendsto_deriv_ringTwoPointCorrelator_nhdsGT_zero (N : ℕ) [NeZero N] (h1 : (1 : ZMod N) ≠ 0)
    (p₀ : (ZMod N → Bool) → ℝ)
    (hp₀ : ∀ ω : ZMod N → Bool, p₀ (fun i ↦ ω (i + 1)) = p₀ ω)
    (t : ℝ) {n : ZMod N} (hn : n ≠ 0) :
    Filter.Tendsto (fun T : ℝ ↦ deriv (fun s ↦ ringTwoPointCorrelator N T p₀ s n) t)
      (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ ringTwoPointCorrelatorZeroTemp N p₀ s n) t)) := by
  have hlim := tendsto_ringTwoPointCorrelator_deriv_nhdsGT_zero N h1 p₀ t n
  rw [(hasDerivAt_ringTwoPointCorrelatorZeroTemp N p₀ hp₀ t hn).deriv]
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with T hT
  exact (hasDerivAt_ringTwoPointCorrelator N h1 T hT p₀ hp₀ t hn).deriv.symm

end DiscreteGlauberRing

end Papers.arxiv_2606_16848
