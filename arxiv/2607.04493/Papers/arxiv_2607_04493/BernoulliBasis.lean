module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Papers.arxiv_2607_04493.ConjugacyKoopman
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.CylinderApproximation

/-!
# Spectral Decomposition and Unitary Equivalence of Bernoulli Shifts

This module formalizes Appendix B.1 (`\label{app:bernoulli_spectral}`) of Godara, Tay, and
Mattar, *"Beyond DSA: Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`),
constructing the discrete Fourier orthonormal product basis $\psi_\alpha^{(k)}$ of
$L^2(X_k, \mu_k)$ for $X_k = \{0, \dots, k - 1\}^{\mathbb{Z}}$, computing the action of the
Koopman operator $\mathcal{K}_{\sigma_k}$ as translation of finite pattern indices, and
constructing an explicit unitary intertwiner $W : L^2(X_2, \mu_2) \simeq_{\mathrm{uni}}
L^2(X_3, \mu_3)$ satisfying $W \mathcal{K}_{\sigma_2} = \mathcal{K}_{\sigma_3} W$ under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.04493».uniformFin`, `Papers.«arxiv-2607.04493».bernoulliMeasure`,
  `Papers.«arxiv-2607.04493».bernoulliShiftMap`, `Papers.«arxiv-2607.04493».bernoulliInvShiftMap`,
  `Papers.«arxiv-2607.04493».bernoulliShiftEquivFullShift`: canonical alphabet measure,
  Bernoulli product measure $\mu_k$, two-sided shifts $\sigma_k, \sigma_k^{-1}$, and conjugacy
  with `SymbolicDynamics.FullShift.shift (1 : ℤ)`.
* `Papers.«arxiv-2607.04493».discreteFourierChar`,
  `Papers.«arxiv-2607.04493».discreteFourierChar_sum_orth`,
  `Papers.«arxiv-2607.04493».discreteFourierChar_fourier_expansion`: discrete Fourier characters on
  `Fin k`, finite-sum and $L^2(p_k)$ orthonormality, and Fourier inversion.
* `Papers.«arxiv-2607.04493».bernoulliBasisFun`, `Papers.«arxiv-2607.04493».bernoulliBasisVec`,
  `Papers.«arxiv-2607.04493».bernoulliHilbertBasis`: orthonormal basis $\psi_\alpha^{(k)}$ of
  `Lp ℂ 2 (bernoulliMeasure k)` indexed by `α : ℤ →₀ Fin k`.
* `Papers.«arxiv-2607.04493».shiftPattern`,
  `Papers.«arxiv-2607.04493».koopmanL2CLM_bernoulliBasisVec`,
  `Papers.«arxiv-2607.04493».equivBernoulliPattern`,
  `Papers.«arxiv-2607.04493».bernoulliKoopmanIntertwiner`,
  `Papers.«arxiv-2607.04493».bernoulliKoopmanIntertwiner_comp_koopmanL2CLM`: shift translation
  on pattern indices, shift-equivariant bijection `(ℤ →₀ Fin 2) ≃ (ℤ →₀ Fin 3)`, and the
  unitary intertwiner $W \mathcal{K}_{\sigma_2} = \mathcal{K}_{\sigma_3} W$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace lp symmDiff

namespace Papers.arxiv_2607_04493

/-! ### 1. Canonical Bernoulli Shift Space and Uniform Alphabet Measure -/

section BernoulliSpace

/-- The uniform measure $p_k$ on the finite alphabet `Fin k` (a probability measure when
`k ≠ 0`). -/
noncomputable def uniformFin (k : ℕ) : Measure (Fin k) :=
  Measure.uniformOfFinset Finset.univ

/-- Definitional unfolding of `uniformFin`. -/
theorem uniformFin_def (k : ℕ) :
    uniformFin k = Measure.uniformOfFinset Finset.univ := by
  rfl

/-- `uniformFin k` agrees with `uniformOn Set.univ` on `Fin k`. -/
theorem uniformFin_eq_uniformOn (k : ℕ) :
    uniformFin k = uniformOn (Set.univ : Set (Fin k)) := by
  rw [uniformFin_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]

/-- `uniformFin k` is a probability measure when `k ≠ 0`. -/
instance instIsProbabilityMeasureUniformFin (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (uniformFin k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin k))))

/-- Integration against `uniformFin k` is the normalized average over `Fin k`. -/
theorem integral_uniformFin {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Fin k → E) :
    ∫ a, f a ∂uniformFin k = (k : ℝ)⁻¹ • ∑ a : Fin k, f a := by
  rw [uniformFin_eq_uniformOn, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin]

/-- The two-sided Bernoulli product measure $\mu_k = p_k^{\otimes \mathbb{Z}}$ on
`MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)` (a probability measure when `k ≠ 0`). -/
noncomputable def bernoulliMeasure (k : ℕ) :
    Measure (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :=
  MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k)

/-- Definitional unfolding of `bernoulliMeasure`. -/
theorem bernoulliMeasure_def (k : ℕ) :
    bernoulliMeasure k = MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k) := by
  rfl

/-- `bernoulliMeasure k` is a probability measure when `k ≠ 0`. -/
instance instIsProbabilityMeasureBernoulliMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (bernoulliMeasure k) :=
  inferInstanceAs (IsProbabilityMeasure
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k)))

/-- The two-sided left Bernoulli shift $\sigma_k$ on `BernoulliShift (Multiplicative ℤ) (Fin k)`,
acting by $(\sigma_k x)_n = x_{n+1}$. -/
def bernoulliShiftMap (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) :=
  Multiplicative.ofAdd (-1 : ℤ) • ω

/-- Definitional unfolding of `bernoulliShiftMap`. -/
theorem bernoulliShiftMap_def (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliShiftMap k ω = Multiplicative.ofAdd (-1 : ℤ) • ω := by
  rfl

/-- The two-sided inverse Bernoulli shift $\sigma_k^{-1}$, acting by
$(\sigma_k^{-1} x)_n = x_{n-1}$. -/
def bernoulliInvShiftMap (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) :=
  Multiplicative.ofAdd (1 : ℤ) • ω

/-- Definitional unfolding of `bernoulliInvShiftMap`. -/
theorem bernoulliInvShiftMap_def (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliInvShiftMap k ω = Multiplicative.ofAdd (1 : ℤ) • ω := by
  rfl

/-- Coordinate formula $(\sigma_k \omega)_n = \omega_{n+1}$. -/
@[simp, grind =]
theorem bernoulliShiftMap_coord (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) (n : ℤ) :
    bernoulliShiftMap k ω (Multiplicative.ofAdd n) = ω (Multiplicative.ofAdd (n + 1)) := by
  rw [bernoulliShiftMap_def, MulAction.BernoulliShift.smul_apply, ← ofAdd_neg, neg_neg,
    ← ofAdd_add, add_comm 1 n]

/-- Coordinate formula $(\sigma_k^{-1} \omega)_n = \omega_{n-1}$. -/
@[simp, grind =]
theorem bernoulliInvShiftMap_coord (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) (n : ℤ) :
    bernoulliInvShiftMap k ω (Multiplicative.ofAdd n) = ω (Multiplicative.ofAdd (n - 1)) := by
  rw [bernoulliInvShiftMap_def, MulAction.BernoulliShift.smul_apply, ← ofAdd_neg, ← ofAdd_add,
    add_comm (-1 : ℤ) n, sub_eq_add_neg]

/-- `bernoulliInvShiftMap k` is left inverse to `bernoulliShiftMap k`. -/
theorem bernoulliShiftMap_leftInverse (k : ℕ) :
    Function.LeftInverse (bernoulliInvShiftMap k) (bernoulliShiftMap k) := by
  intro ω
  rw [bernoulliInvShiftMap_def, bernoulliShiftMap_def, smul_smul, ← ofAdd_add]
  simp

/-- `bernoulliInvShiftMap k` is right inverse to `bernoulliShiftMap k`. -/
theorem bernoulliShiftMap_rightInverse (k : ℕ) :
    Function.RightInverse (bernoulliInvShiftMap k) (bernoulliShiftMap k) := by
  intro ω
  rw [bernoulliShiftMap_def, bernoulliInvShiftMap_def, smul_smul, ← ofAdd_add]
  simp

/-- Pointwise composition `bernoulliShiftMap k ∘ bernoulliInvShiftMap k = id`. -/
theorem bernoulliShiftMap_comp_inv (k : ℕ) :
    bernoulliShiftMap k ∘ bernoulliInvShiftMap k = id :=
  funext (bernoulliShiftMap_rightInverse k)

/-- Pointwise composition `bernoulliInvShiftMap k ∘ bernoulliShiftMap k = id`. -/
theorem bernoulliInvShiftMap_comp (k : ℕ) :
    bernoulliInvShiftMap k ∘ bernoulliShiftMap k = id :=
  funext (bernoulliShiftMap_leftInverse k)

/-- Almost-everywhere composition `bernoulliShiftMap k ∘ bernoulliInvShiftMap k =ᵐ id`. -/
theorem bernoulliShiftMap_comp_inv_ae (k : ℕ) :
    bernoulliShiftMap k ∘ bernoulliInvShiftMap k =ᵐ[bernoulliMeasure k] id :=
  Filter.Eventually.of_forall (bernoulliShiftMap_rightInverse k)

/-- Almost-everywhere composition `bernoulliInvShiftMap k ∘ bernoulliShiftMap k =ᵐ id`. -/
theorem bernoulliInvShiftMap_comp_ae (k : ℕ) :
    bernoulliInvShiftMap k ∘ bernoulliShiftMap k =ᵐ[bernoulliMeasure k] id :=
  Filter.Eventually.of_forall (bernoulliShiftMap_leftInverse k)

/-- The forward shift `bernoulliShiftMap k` preserves `bernoulliMeasure k`. -/
theorem measurePreserving_bernoulliShiftMap (k : ℕ) [NeZero k] :
    MeasurePreserving (bernoulliShiftMap k) (bernoulliMeasure k) (bernoulliMeasure k) := by
  rw [bernoulliMeasure_def]
  change MeasurePreserving (fun ω ↦ Multiplicative.ofAdd (-1 : ℤ) • ω)
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k))
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k))
  exact MeasureTheory.measurePreserving_smul (Multiplicative.ofAdd (-1 : ℤ)) _

/-- The inverse shift `bernoulliInvShiftMap k` preserves `bernoulliMeasure k`. -/
theorem measurePreserving_bernoulliInvShiftMap (k : ℕ) [NeZero k] :
    MeasurePreserving (bernoulliInvShiftMap k) (bernoulliMeasure k) (bernoulliMeasure k) := by
  rw [bernoulliMeasure_def]
  change MeasurePreserving (fun ω ↦ Multiplicative.ofAdd (1 : ℤ) • ω)
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k))
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) (uniformFin k))
  exact MeasureTheory.measurePreserving_smul (Multiplicative.ofAdd (1 : ℤ)) _

/-- Canonical equivalence identifying `BernoulliShift (Multiplicative ℤ) (Fin k)` with
`ℤ → Fin k` via `Multiplicative.ofAdd` and `Multiplicative.toAdd`. -/
def bernoulliShiftEquivFullShift (k : ℕ) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) ≃ (ℤ → Fin k) where
  toFun ω n := ω (Multiplicative.ofAdd n)
  invFun x := MulAction.BernoulliShift.ofFn fun g ↦ x (Multiplicative.toAdd g)
  left_inv ω := by
    ext g
    simp
  right_inv x := by
    ext n
    simp

/-- Evaluation of `bernoulliShiftEquivFullShift`. -/
@[simp, grind =]
theorem bernoulliShiftEquivFullShift_apply (k : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) (n : ℤ) :
    bernoulliShiftEquivFullShift k ω n = ω (Multiplicative.ofAdd n) := by
  rfl

/-- Evaluation of `(bernoulliShiftEquivFullShift k).symm`. -/
@[simp, grind =]
theorem bernoulliShiftEquivFullShift_symm_apply (k : ℕ) (x : ℤ → Fin k) (g : Multiplicative ℤ) :
    (bernoulliShiftEquivFullShift k).symm x g = x (Multiplicative.toAdd g) := by
  rfl

/-- `bernoulliShiftEquivFullShift k` conjugates `bernoulliShiftMap k` to
`SymbolicDynamics.FullShift.shift (1 : ℤ)`. -/
theorem bernoulliShiftEquivFullShift_semiconj (k : ℕ) :
    Function.Semiconj (bernoulliShiftEquivFullShift k) (bernoulliShiftMap k)
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) := by
  intro ω
  ext n
  simp [SymbolicDynamics.FullShift.shift_apply, add_comm 1 n]

/-- `bernoulliShiftMap k` and `SymbolicDynamics.FullShift.shift (1 : ℤ)` are state-space
conjugate. -/
theorem isConjugate_bernoulliShiftMap_fullShift (k : ℕ) :
    IsConjugate (bernoulliShiftMap k) (SymbolicDynamics.FullShift.shift (A := Fin k) (1 : ℤ)) := by
  rw [isConjugate_iff]
  exact ⟨bernoulliShiftEquivFullShift k, bernoulliShiftEquivFullShift_semiconj k⟩

end BernoulliSpace

/-! ### 2. Discrete Fourier Basis on `Fin k` -/

section DiscreteFourier

/-- Discrete Fourier character $e_c^{(k)}(a) = \exp(2\pi i c a / k)$ on `Fin k`. -/
noncomputable def discreteFourierChar (k : ℕ) (c a : Fin k) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((c.1 : ℂ) * (a.1 : ℂ)) / (k : ℂ))

/-- Definitional unfolding of `discreteFourierChar`. -/
theorem discreteFourierChar_def (k : ℕ) (c a : Fin k) :
    discreteFourierChar k c a =
      Complex.exp (2 * Real.pi * Complex.I * ((c.1 : ℂ) * (a.1 : ℂ)) / (k : ℂ)) := by
  rfl

/-- The zeroth Fourier character is identically `1`. -/
@[simp]
theorem discreteFourierChar_zero_left (k : ℕ) [NeZero k] (a : Fin k) :
    discreteFourierChar k 0 a = 1 := by
  simp [discreteFourierChar_def]

/-- The Fourier character matrix is symmetric: $e_c^{(k)}(a) = e_a^{(k)}(c)$. -/
theorem discreteFourierChar_comm (k : ℕ) (c a : Fin k) :
    discreteFourierChar k c a = discreteFourierChar k a c := by
  simp only [discreteFourierChar_def, mul_comm (c.1 : ℂ) (a.1 : ℂ)]

/-- Every discrete Fourier character value lies on the unit circle. -/
@[simp]
theorem norm_discreteFourierChar (k : ℕ) (c a : Fin k) :
    ‖discreteFourierChar k c a‖ = 1 := by
  rw [discreteFourierChar_def, show 2 * Real.pi * Complex.I * ((c.1 : ℂ) * (a.1 : ℂ)) / (k : ℂ) =
      ↑(2 * Real.pi * (c.1 : ℝ) * (a.1 : ℝ) / (k : ℝ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_mul_discreteFourierChar_eq_pow (k : ℕ) (c₁ c₂ a : Fin k) :
    star (discreteFourierChar k c₁ a) * discreteFourierChar k c₂ a =
      (Complex.exp (2 * Real.pi * Complex.I * ((c₂.1 : ℂ) - (c₁.1 : ℂ)) / (k : ℂ))) ^ a.1 := by
  rw [discreteFourierChar_def, discreteFourierChar_def, RCLike.star_def, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  have hc1 : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * (↑c₁.1 * ↑a.1) / ↑k) =
      -(2 * ↑Real.pi * Complex.I * (↑c₁.1 * ↑a.1) / ↑k) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  rw [hc1]
  ring

/-- Finite-sum orthonormality of the discrete Fourier characters on `Fin k` for `0 < k`. -/
theorem discreteFourierChar_sum_orth {k : ℕ} (hk : 0 < k) (c₁ c₂ : Fin k) :
    (k : ℂ)⁻¹ * ∑ a : Fin k, star (discreteFourierChar k c₁ a) * discreteFourierChar k c₂ a =
      if c₁ = c₂ then 1 else 0 := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp_rw [star_mul_discreteFourierChar_eq_pow]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((c₂.1 : ℂ) - (c₁.1 : ℂ)) / (k : ℂ))
  split_ifs with hcc
  · subst hcc
    have hζ : ζ = 1 := by simp [ζ]
    simp only [hζ, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ hk_ne
  · have hζk : ζ ^ k = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (k : ℂ) * (2 * Real.pi * Complex.I * ((c₂.1 : ℂ) - (c₁.1 : ℂ)) / (k : ℂ)) =
          (((c₂.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hk_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 * Real.pi * Complex.I * ((c₂.1 : ℂ) - (c₁.1 : ℂ)) / (k : ℂ)) * (k : ℂ) =
          ((n : ℂ) * (2 * Real.pi * Complex.I)) * (k : ℂ) := congrArg (· * (k : ℂ)) hn
      rw [div_mul_cancel₀ _ hk_ne] at hmul
      have hcast : (((c₂.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
          ((n * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
        calc
          ((c₂.1 : ℂ) - (c₁.1 : ℂ)) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * ((c₂.1 : ℂ) - (c₁.1 : ℂ)) := by ring
          _ = ((n : ℂ) * (2 * Real.pi * Complex.I)) * (k : ℂ) := hmul
          _ = ((n : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      have hdiff : (((c₂.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℂ) = ((n * (k : ℤ) : ℤ) : ℂ) :=
        mul_right_cancel₀ h2piI hcast
      have hz : (c₂.1 : ℤ) - (c₁.1 : ℤ) = n * (k : ℤ) := Int.cast_inj.mp hdiff
      have hkpos : (0 : ℤ) < k := Int.natCast_pos.mpr hk
      have hbounds : -(k : ℤ) < (c₂.1 : ℤ) - (c₁.1 : ℤ) ∧ (c₂.1 : ℤ) - (c₁.1 : ℤ) < (k : ℤ) := by
        have hc1 := c₁.isLt
        have hc2 := c₂.isLt
        omega
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
        · have : n * (k : ℤ) ≤ -1 * (k : ℤ) := by nlinarith
          linarith
        · rfl
        · have : 1 * (k : ℤ) ≤ n * (k : ℤ) := by nlinarith
          linarith
      rw [hn0, zero_mul] at hz
      exact hcc (Fin.ext (by omega))
    have hsum : ∑ a : Fin k, ζ ^ a.1 = ∑ i ∈ Finset.range k, ζ ^ i := by
      refine Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_range.mpr a.2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩,
          Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum, geom_sum_eq hζ_ne, hζk, sub_self, zero_div, mul_zero]

/-- $L^2(\mathrm{Fin}\,k, p_k)$ orthonormality of the discrete Fourier characters. -/
theorem integral_star_mul_discreteFourierChar (k : ℕ) [NeZero k] (c₁ c₂ : Fin k) :
    ∫ a, star (discreteFourierChar k c₁ a) * discreteFourierChar k c₂ a ∂uniformFin k =
      if c₁ = c₂ then 1 else 0 := by
  rw [integral_uniformFin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact discreteFourierChar_sum_orth (NeZero.pos k) c₁ c₂

/-- Integral of a single discrete Fourier character against `uniformFin k`. -/
theorem integral_discreteFourierChar (k : ℕ) [NeZero k] (c : Fin k) :
    ∫ a, discreteFourierChar k c a ∂uniformFin k = if c = 0 then 1 else 0 := by
  have h := integral_star_mul_discreteFourierChar k 0 c
  simp only [discreteFourierChar_zero_left, star_one, one_mul] at h
  rw [h]
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hc,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc]

/-- Explicit Fourier inversion formula for any function `g : Fin k → ℂ` (`0 < k`). -/
theorem discreteFourierChar_fourier_expansion {k : ℕ} (hk : 0 < k) (g : Fin k → ℂ) (a : Fin k) :
    g a = ∑ c : Fin k,
      ((k : ℂ)⁻¹ * ∑ b : Fin k, star (discreteFourierChar k c b) * g b) *
        discreteFourierChar k c a := by
  symm
  calc
    ∑ c : Fin k,
        ((k : ℂ)⁻¹ * ∑ b : Fin k, star (discreteFourierChar k c b) * g b) *
          discreteFourierChar k c a
      = ∑ c : Fin k, ∑ b : Fin k,
          g b * ((k : ℂ)⁻¹ *
            (star (discreteFourierChar k b c) * discreteFourierChar k a c)) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [discreteFourierChar_comm k c b, discreteFourierChar_comm k c a]
        ring
    _ = ∑ b : Fin k, g b * ((k : ℂ)⁻¹ *
          ∑ c : Fin k, star (discreteFourierChar k b c) * discreteFourierChar k a c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ∑ b : Fin k, g b * (if b = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [discreteFourierChar_sum_orth hk b a]
    _ = g a := by
        simp

/-- Any function `g : Fin k → ℂ` (`0 < k`) is a `ℂ`-linear combination of `discreteFourierChar k`.
-/
theorem mem_span_discreteFourierChar {k : ℕ} (hk : 0 < k) (g : Fin k → ℂ) :
    g ∈ Submodule.span ℂ (Set.range (discreteFourierChar k)) := by
  have hg : g = ∑ c : Fin k,
      ((k : ℂ)⁻¹ * ∑ b : Fin k, star (discreteFourierChar k c b) * g b) •
        discreteFourierChar k c := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact discreteFourierChar_fourier_expansion hk g a
  rw [hg]
  exact Submodule.sum_mem _ fun c _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- The discrete Fourier characters span `Fin k → ℂ` for `0 < k`. -/
theorem span_discreteFourierChar_eq_top {k : ℕ} (hk : 0 < k) :
    Submodule.span ℂ (Set.range (discreteFourierChar k)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ mem_span_discreteFourierChar hk g

/-- The discrete Fourier characters are linearly independent in `Fin k → ℂ` for `0 < k`. -/
theorem linearIndependent_discreteFourierChar {k : ℕ} (hk : 0 < k) :
    LinearIndependent ℂ (discreteFourierChar k) := by
  rw [Fintype.linearIndependent_iff]
  intro coeffs hsum c
  have hdot : (k : ℂ)⁻¹ * ∑ a : Fin k,
      star (discreteFourierChar k c a) * (∑ d : Fin k, coeffs d • discreteFourierChar k d) a =
      0 := by
    rw [hsum]
    simp
  have hsum_eq : (k : ℂ)⁻¹ * ∑ a : Fin k,
      star (discreteFourierChar k c a) * (∑ d : Fin k, coeffs d • discreteFourierChar k d) a =
      coeffs c := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (k : ℂ)⁻¹ * ∑ a : Fin k,
          star (discreteFourierChar k c a) * ∑ d : Fin k, coeffs d * discreteFourierChar k d a
        = ∑ d : Fin k, coeffs d * ((k : ℂ)⁻¹ *
            ∑ a : Fin k, star (discreteFourierChar k c a) * discreteFourierChar k d a) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = ∑ d : Fin k, coeffs d * (if c = d then 1 else 0) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [discreteFourierChar_sum_orth hk c d]
      _ = coeffs c := by simp
  exact hsum_eq.symm.trans hdot

end DiscreteFourier

/-! ### 3. Orthonormal Basis $\psi_\alpha^{(k)}$ of $L^2(X_k, \mu_k)$ -/

section BernoulliBasis

/-- Product Fourier character observable
$\psi_\alpha^{(k)}(\omega) = \prod_{n \in \mathrm{supp}\,\alpha} e_{\alpha(n)}^{(k)}(\omega_n)$
for a finitely supported multi-index `α : ℤ →₀ Fin k`. -/
noncomputable def bernoulliBasisFun (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) : ℂ :=
  ∏ n ∈ α.support, discreteFourierChar k (α n) (ω (Multiplicative.ofAdd n))

/-- Definitional unfolding of `bernoulliBasisFun`. -/
theorem bernoulliBasisFun_def (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliBasisFun k α ω =
      ∏ n ∈ α.support, discreteFourierChar k (α n) (ω (Multiplicative.ofAdd n)) := by
  rfl

/-- For `α = 0`, `bernoulliBasisFun k 0` is the constant function `1`. -/
@[simp]
theorem bernoulliBasisFun_zero (k : ℕ) [NeZero k]
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliBasisFun k 0 ω = 1 := by
  simp [bernoulliBasisFun_def]

/-- Every basis observable `bernoulliBasisFun k α` has pointwise modulus `1`. -/
@[simp]
theorem norm_bernoulliBasisFun (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    ‖bernoulliBasisFun k α ω‖ = 1 := by
  rw [bernoulliBasisFun_def, norm_prod]
  exact Finset.prod_eq_one fun n _ ↦ norm_discreteFourierChar k (α n) _

/-- `bernoulliBasisFun k α` is measurable on `BernoulliShift (Multiplicative ℤ) (Fin k)`. -/
@[fun_prop]
theorem measurable_bernoulliBasisFun (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    Measurable (bernoulliBasisFun k α) := by
  refine Finset.measurable_prod _ fun n _ ↦ ?_
  exact (Measurable.of_discrete (f := discreteFourierChar k (α n))).comp
    (MulAction.BernoulliShift.measurable_eval (Multiplicative.ofAdd n))

/-- Every `bernoulliBasisFun k α` belongs to $L^2(\mu_k)$. -/
theorem memLp_bernoulliBasisFun (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    MemLp (bernoulliBasisFun k α) 2 (bernoulliMeasure k) :=
  MemLp.of_bound (measurable_bernoulliBasisFun k α).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ (norm_bernoulliBasisFun k α ω).le)

/-- The $L^2(\mu_k)$ basis vector $\psi_\alpha^{(k)} \in L^2(X_k, \mu_k)$ associated with
`α : ℤ →₀ Fin k`. -/
noncomputable def bernoulliBasisVec (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    Lp ℂ 2 (bernoulliMeasure k) :=
  (memLp_bernoulliBasisFun k α).toLp (bernoulliBasisFun k α)

/-- Definitional unfolding of `bernoulliBasisVec`. -/
theorem bernoulliBasisVec_def (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    bernoulliBasisVec k α = (memLp_bernoulliBasisFun k α).toLp (bernoulliBasisFun k α) := by
  rfl

/-- Almost-everywhere evaluation of `bernoulliBasisVec k α`. -/
theorem coeFn_bernoulliBasisVec (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    ⇑(bernoulliBasisVec k α) =ᵐ[bernoulliMeasure k] bernoulliBasisFun k α :=
  MemLp.coeFn_toLp (memLp_bernoulliBasisFun k α)

private lemma bernoulliBasisFun_eq_prod_of_support_subset {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k)
    {S : Finset ℤ} (hS : α.support ⊆ S)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliBasisFun k α ω =
      ∏ n ∈ S, discreteFourierChar k (α n) (ω (Multiplicative.ofAdd n)) := by
  rw [bernoulliBasisFun_def]
  refine Finset.prod_subset hS fun n _ hnα ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnα, discreteFourierChar_zero_left]

/-- **Orthonormality**: `⟪bernoulliBasisVec k α, bernoulliBasisVec k β⟫_ℂ = if α = β then 1 else 0`.
-/
theorem inner_bernoulliBasisVec (k : ℕ) [NeZero k] (α β : ℤ →₀ Fin k) :
    ⟪bernoulliBasisVec k α, bernoulliBasisVec k β⟫_ℂ = if α = β then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae :
      (fun ω ↦ ⟪(bernoulliBasisVec k α) ω, (bernoulliBasisVec k β) ω⟫_ℂ) =ᵐ[bernoulliMeasure k]
        fun ω ↦ star (bernoulliBasisFun k α ω) * bernoulliBasisFun k β ω := by
    filter_upwards [coeFn_bernoulliBasisVec k α, coeFn_bernoulliBasisVec k β] with ω hα hβ
    rw [hα, hβ, RCLike.inner_apply']
    rfl
  rw [integral_congr_ae hae]
  let S : Finset ℤ := α.support ∪ β.support
  have hprod : ∀ ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k),
      star (bernoulliBasisFun k α ω) * bernoulliBasisFun k β ω =
        ∏ n ∈ S, star (discreteFourierChar k (α n) (ω (Multiplicative.ofAdd n))) *
          discreteFourierChar k (β n) (ω (Multiplicative.ofAdd n)) := by
    intro ω
    rw [bernoulliBasisFun_eq_prod_of_support_subset α Finset.subset_union_left ω,
      bernoulliBasisFun_eq_prod_of_support_subset β Finset.subset_union_right ω,
      star_prod, Finset.prod_mul_distrib]
  simp_rw [hprod]
  let I : Finset (Multiplicative ℤ) := S.map Multiplicative.ofAdd.toEmbedding
  let π : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) → (I → Fin k) :=
    I.restrict ∘ (MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k))
  let g : I → Fin k → ℂ := fun i a ↦
    star (discreteFourierChar k (α (Multiplicative.toAdd i.1)) a) *
      discreteFourierChar k (β (Multiplicative.toAdd i.1)) a
  let F : (I → Fin k) → ℂ := fun x ↦ ∏ i : I, g i (x i)
  have hcomp : ∀ ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k),
      (∏ n ∈ S, star (discreteFourierChar k (α n) (ω (Multiplicative.ofAdd n))) *
        discreteFourierChar k (β n) (ω (Multiplicative.ofAdd n))) = F (π ω) := by
    intro ω
    change (∏ n ∈ S, star (discreteFourierChar k (α n) (ω (Multiplicative.ofAdd n))) *
      discreteFourierChar k (β n) (ω (Multiplicative.ofAdd n))) =
      ∏ i : I, g i (π ω i)
    refine Finset.prod_bij (fun n hn ↦ (⟨Multiplicative.ofAdd n,
        Finset.mem_map.mpr ⟨n, hn, rfl⟩⟩ : I))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective (congrArg Subtype.val h))
      (fun i _ ↦ by
        obtain ⟨n, hn, hni⟩ := Finset.mem_map.mp i.2
        exact ⟨n, hn, Subtype.ext hni⟩)
      (fun n hn ↦ by
        have hπ : π ω ⟨Multiplicative.ofAdd n, Finset.mem_map.mpr ⟨n, hn, rfl⟩⟩ =
            ω (Multiplicative.ofAdd n) := rfl
        dsimp only [g]
        rw [toAdd_ofAdd, hπ])
  simp_rw [hcomp]
  have hmap : Measure.map π (bernoulliMeasure k) = Measure.pi fun _ : I ↦ uniformFin k := by
    dsimp only [π]
    rw [← Measure.map_map (Finset.measurable_restrict I)
      (MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k)).measurable,
      bernoulliMeasure_def,
      (MulAction.BernoulliShift.measurePreserving_measurableEquivPi (Multiplicative ℤ)
        (uniformFin k)).map_eq,
      Measure.infinitePi_map_restrict]
  have hπ_meas : Measurable π := (Finset.measurable_restrict I).comp
    (MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k)).measurable
  rw [← integral_map hπ_meas.aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable,
    hmap]
  change (∫ y : I → Fin k, ∏ i : I, g i (y i) ∂Measure.pi fun _ : I ↦ uniformFin k) =
    if α = β then 1 else 0
  rw [MeasureTheory.integral_fintype_prod_eq_prod g]
  have hint : ∀ i : I,
      (∫ a : Fin k, g i a ∂uniformFin k) =
        if α (Multiplicative.toAdd i.1) = β (Multiplicative.toAdd i.1) then 1 else 0 :=
    fun i ↦ integral_star_mul_discreteFourierChar k _ _
  simp_rw [hint]
  have hprod_eq : (∏ i : I, if α (Multiplicative.toAdd i.1) = β (Multiplicative.toAdd i.1)
      then (1 : ℂ) else 0) =
      ∏ n ∈ S, if α n = β n then (1 : ℂ) else 0 := by
    refine (Finset.prod_bij (fun n hn ↦ (⟨Multiplicative.ofAdd n,
          Finset.mem_map.mpr ⟨n, hn, rfl⟩⟩ : I))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective (congrArg Subtype.val h))
        (fun i _ ↦ by
          obtain ⟨n, hn, hni⟩ := Finset.mem_map.mp i.2
          exact ⟨n, hn, Subtype.ext hni⟩)
        (fun n _ ↦ by
          dsimp only
          rw [toAdd_ofAdd])).symm
  rw [hprod_eq]
  split_ifs with hαβ
  · subst hαβ
    exact Finset.prod_eq_one fun n _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · obtain ⟨n, hn⟩ := Finsupp.ne_iff.mp hαβ
    have hnS : n ∈ S := by
      by_cases hαn : α n = 0
      · have hβn : β n ≠ 0 := by
          intro h0
          exact hn (hαn.trans h0.symm)
        exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hβn)
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hαn)
    exact Finset.prod_eq_zero hnS (ite_eq_right_iff.mpr fun h ↦ absurd h hn)

/-- The family `bernoulliBasisVec k` is orthonormal in `Lp ℂ 2 (bernoulliMeasure k)`. -/
theorem orthonormal_bernoulliBasisVec (k : ℕ) [NeZero k] :
    Orthonormal ℂ (bernoulliBasisVec k) := by
  rw [orthonormal_iff_ite]
  exact inner_bernoulliBasisVec k

private noncomputable def patternOfFun {k : ℕ} [NeZero k] (F : Finset (Multiplicative ℤ))
    (c : F → Fin k) : ℤ →₀ Fin k :=
  Finsupp.onFinset (F.image Multiplicative.toAdd)
    (fun n ↦ if hn : Multiplicative.ofAdd n ∈ F then c ⟨Multiplicative.ofAdd n, hn⟩ else 0)
    (by
      intro n hn
      have hnF : Multiplicative.ofAdd n ∈ F := by
        by_contra hnot
        exact hn (dite_eq_right_iff.mpr fun h ↦ absurd h hnot)
      exact Finset.mem_image.mpr ⟨Multiplicative.ofAdd n, hnF, toAdd_ofAdd n⟩)

private lemma bernoulliBasisFun_patternOfFun {k : ℕ} [NeZero k] (F : Finset (Multiplicative ℤ))
    (c : F → Fin k) (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliBasisFun k (patternOfFun F c) ω = ∏ i : F, discreteFourierChar k (c i) (ω i.1) := by
  rw [bernoulliBasisFun_eq_prod_of_support_subset _
    (by dsimp only [patternOfFun]; exact Finsupp.support_onFinset_subset) ω]
  refine Finset.prod_bij (fun n hn ↦ (⟨Multiplicative.ofAdd n, by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      rwa [ofAdd_toAdd]⟩ : F))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective (congrArg Subtype.val h))
    (fun m _ ↦ ⟨Multiplicative.toAdd m.1, Finset.mem_image.mpr ⟨m.1, m.2, rfl⟩,
      Subtype.ext (ofAdd_toAdd m.1)⟩)
    (fun n hn ↦ ?_)
  have hnF : Multiplicative.ofAdd n ∈ F := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    rwa [ofAdd_toAdd]
  simp only [patternOfFun, Finsupp.onFinset_apply]
  split_ifs
  rfl

private lemma coeFn_sum_lp {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*}
    (s : Finset ι) (g : ι → Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, g i) : X → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hx1, Pi.add_apply, hx2]

private lemma indicatorConstLp_cylinder_mem_span {k : ℕ} [NeZero k]
    (F : Finset (Multiplicative ℤ)) (S : Set (F → Fin k))
    (hC : MeasurableSet
      ((MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k)) ⁻¹'
        MeasureTheory.cylinder F S)) :
    indicatorConstLp 2 hC (measure_ne_top (bernoulliMeasure k) _) (1 : ℂ) ∈
      Submodule.span ℂ (Set.range (bernoulliBasisVec k)) := by
  classical
  let C : Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :=
    (MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k)) ⁻¹'
      MeasureTheory.cylinder F S
  let coeff : (F → Fin k) → (F → Fin k) → ℂ := fun u c ↦
    (if u ∈ S then (1 : ℂ) else 0) *
      ∏ i : F, (k : ℂ)⁻¹ * star (discreteFourierChar k (c i) (u i))
  let rhs : Lp ℂ 2 (bernoulliMeasure k) :=
    ∑ u : F → Fin k, ∑ c : F → Fin k, coeff u c • bernoulliBasisVec k (patternOfFun F c)
  have hrhs_mem : rhs ∈ Submodule.span ℂ (Set.range (bernoulliBasisVec k)) := by
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun c _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨patternOfFun F c, rfl⟩)
  have heq : indicatorConstLp 2 hC (measure_ne_top (bernoulliMeasure k) C) (1 : ℂ) = rhs := by
    refine Lp.ext ?_
    have hcoeff_ae : ∀ u c : F → Fin k,
        ⇑(coeff u c • bernoulliBasisVec k (patternOfFun F c)) =ᵐ[bernoulliMeasure k]
          fun ω ↦ coeff u c * bernoulliBasisFun k (patternOfFun F c) ω := by
      intro u c
      filter_upwards [Lp.coeFn_smul (coeff u c) (bernoulliBasisVec k (patternOfFun F c)),
        coeFn_bernoulliBasisVec k (patternOfFun F c)] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hrhs_ae : ⇑rhs =ᵐ[bernoulliMeasure k] fun ω ↦
        ∑ u : F → Fin k, ∑ c : F → Fin k,
          coeff u c * bernoulliBasisFun k (patternOfFun F c) ω := by
      have hsum_u := coeFn_sum_lp Finset.univ
        (fun u : F → Fin k ↦
          ∑ c : F → Fin k, coeff u c • bernoulliBasisVec k (patternOfFun F c))
      have hsum_c : ∀ u : F → Fin k,
          ⇑(∑ c : F → Fin k, coeff u c • bernoulliBasisVec k (patternOfFun F c))
            =ᵐ[bernoulliMeasure k]
            fun ω ↦ ∑ c : F → Fin k, coeff u c * bernoulliBasisFun k (patternOfFun F c) ω := by
        intro u
        have h1 := coeFn_sum_lp Finset.univ
          (fun c : F → Fin k ↦ coeff u c • bernoulliBasisVec k (patternOfFun F c))
        have h2 : ∀ᵐ ω ∂bernoulliMeasure k, ∀ c : F → Fin k,
            (coeff u c • bernoulliBasisVec k (patternOfFun F c)) ω =
              coeff u c * bernoulliBasisFun k (patternOfFun F c) ω :=
          ae_all_iff.mpr fun c ↦ hcoeff_ae u c
        filter_upwards [h1, h2] with ω hω1 hω2
        rw [hω1]
        exact Finset.sum_congr rfl fun c _ ↦ hω2 c
      have hsum_all : ∀ᵐ ω ∂bernoulliMeasure k, ∀ u : F → Fin k,
          (∑ c : F → Fin k, coeff u c • bernoulliBasisVec k (patternOfFun F c)) ω =
            ∑ c : F → Fin k, coeff u c * bernoulliBasisFun k (patternOfFun F c) ω :=
        ae_all_iff.mpr hsum_c
      filter_upwards [hsum_u, hsum_all] with ω hω1 hω2
      rw [hω1]
      exact Finset.sum_congr rfl fun u _ ↦ hω2 u
    have hind_ae :
        ⇑(indicatorConstLp 2 hC (measure_ne_top (bernoulliMeasure k) C) (1 : ℂ))
          =ᵐ[bernoulliMeasure k] C.indicator fun _ ↦ (1 : ℂ) :=
      indicatorConstLp_coeFn
    filter_upwards [hind_ae, hrhs_ae] with ω hω1 hω2
    rw [hω1, hω2]
    have hind_eq : C.indicator (fun _ ↦ (1 : ℂ)) ω =
        ∑ u : F → Fin k, (if u ∈ S then (1 : ℂ) else 0) *
          ∏ i : F, (if ω i.1 = u i then (1 : ℂ) else 0) := by
      let v : F → Fin k := fun i ↦ ω i.1
      have hterm : ∀ u : F → Fin k,
          (if u ∈ S then (1 : ℂ) else 0) * ∏ i : F, (if ω i.1 = u i then (1 : ℂ) else 0) =
            if u = v then (if v ∈ S then 1 else 0) else 0 := by
        intro u
        by_cases huv : u = v
        · subst huv
          have hprod1 : ∏ i : F, (if ω i.1 = v i then (1 : ℂ) else 0) = 1 :=
            Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hprod1, mul_one]
        · have hne : ∃ i : F, ω i.1 ≠ u i := by
            by_contra hall
            push Not at hall
            exact huv (funext fun i ↦ (hall i).symm)
          obtain ⟨i₀, hi₀⟩ := hne
          have hprod0 : ∏ i : F, (if ω i.1 = u i then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, hprod0, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hmemC : ω ∈ C ↔ v ∈ S := by
        simp only [C, Set.mem_preimage, MeasureTheory.mem_cylinder]
        rfl
      by_cases hv : v ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, Set.indicator_of_mem (hmemC.mpr hv)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, Set.indicator_of_notMem (mt hmemC.mp hv)]
    rw [hind_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcoord : ∀ i : F,
        (if ω i.1 = u i then (1 : ℂ) else 0) =
          ∑ c : Fin k, ((k : ℂ)⁻¹ * star (discreteFourierChar k c (u i))) *
            discreteFourierChar k c (ω i.1) := by
      intro i
      have hexp := discreteFourierChar_fourier_expansion (NeZero.pos k)
        (fun a : Fin k ↦ if a = u i then (1 : ℂ) else 0) (ω i.1)
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using hexp
    have hprod_sum : (∏ i : F, (if ω i.1 = u i then (1 : ℂ) else 0)) =
        ∑ c : F → Fin k,
          (∏ i : F, (k : ℂ)⁻¹ * star (discreteFourierChar k (c i) (u i))) *
            ∏ i : F, discreteFourierChar k (c i) (ω i.1) := by
      simp_rw [hcoord, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [bernoulliBasisFun_patternOfFun F c ω]
    dsimp only [coeff]
    ring
  rwa [heq]

/-- The span of `bernoulliBasisVec k` has trivial orthogonal complement in
`Lp ℂ 2 (bernoulliMeasure k)`. -/
theorem orthogonal_span_bernoulliBasisVec_eq_bot (k : ℕ) [NeZero k] :
    (Submodule.span ℂ (Set.range (bernoulliBasisVec k)))ᗮ = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  let μ : Measure (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) := bernoulliMeasure k
  have hcyl_zero : ∀ (F : Finset (Multiplicative ℤ)) (S : Set (F → Fin k))
      (hC : MeasurableSet
        ((MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k)) ⁻¹'
          MeasureTheory.cylinder F S)),
      ⟪indicatorConstLp 2 hC (measure_ne_top μ _) (1 : ℂ), φ⟫_ℂ = 0 := fun F S hC ↦
    Submodule.inner_right_of_mem_orthogonal (indicatorConstLp_cylinder_mem_span F S hC) hφ
  have hind_zero : ∀ (A : Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)))
      (hA : MeasurableSet A),
      ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ), φ⟫_ℂ = 0 := by
    intro A hA
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    let e := MulAction.BernoulliShift.measurableEquivPi (Multiplicative ℤ) (Fin k)
    let A' : Set (Multiplicative ℤ → Fin k) := e.symm ⁻¹' A
    have hA' : MeasurableSet A' := hA.preimage e.symm.measurable
    let ρ : Measure (Multiplicative ℤ → Fin k) := Measure.infinitePi fun _ ↦ uniformFin k
    let δ : ℝ := if ‖φ‖ = 0 then 1 else (ε / ‖φ‖) ^ 2
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hφ0
      · exact zero_lt_one
      · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
        exact sq_pos_of_pos (div_pos hε hpos)
    obtain ⟨F, S, hS, hlt⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (ρ := ρ) hA'.nullMeasurableSet (ENNReal.ofReal_pos.mpr hδ)
    let C : Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :=
      e ⁻¹' MeasureTheory.cylinder F S
    have hC : MeasurableSet C := hS.cylinder.preimage e.measurable
    have he_mp : MeasurePreserving e μ ρ :=
      MulAction.BernoulliShift.measurePreserving_measurableEquivPi (Multiplicative ℤ) (uniformFin k)
    have hμCA : μ (C ∆ A) < ENNReal.ofReal δ := by
      have hpre : e ⁻¹' (MeasureTheory.cylinder F S ∆ A') = C ∆ A := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_symmDiff, A', C, e.symm_apply_apply]
      rw [← hpre, he_mp.measure_preimage (hS.cylinder.symmDiff hA').nullMeasurableSet]
      exact hlt
    have hμCA_real : μ.real (C ∆ A) < δ :=
      ENNReal.toReal_lt_of_lt_ofReal hμCA
    have hdist : ‖indicatorConstLp 2 hC (measure_ne_top μ C) (1 : ℂ) -
        indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)‖ =
        Real.sqrt (μ.real (C ∆ A)) := by
      rw [← dist_eq_norm, dist_indicatorConstLp_eq_norm,
        norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
        ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    have hinner_eq : ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ), φ⟫_ℂ =
        ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ) -
          indicatorConstLp 2 hC (measure_ne_top μ C) (1 : ℂ), φ⟫_ℂ := by
      rw [inner_sub_left, hcyl_zero F S hC, sub_zero]
    rw [hinner_eq]
    calc
      ‖⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ) -
          indicatorConstLp 2 hC (measure_ne_top μ C) (1 : ℂ), φ⟫_ℂ‖
        ≤ ‖indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ) -
            indicatorConstLp 2 hC (measure_ne_top μ C) (1 : ℂ)‖ * ‖φ‖ :=
          norm_inner_le_norm _ _
      _ = Real.sqrt (μ.real (C ∆ A)) * ‖φ‖ := by rw [norm_sub_rev, hdist]
      _ ≤ ε := by
        by_cases hφ0 : ‖φ‖ = 0
        · rw [hφ0, mul_zero]
          exact hε.le
        · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
          have hsqrt : Real.sqrt (μ.real (C ∆ A)) ≤ ε / ‖φ‖ := by
            have hle : μ.real (C ∆ A) ≤ (ε / ‖φ‖) ^ 2 := by
              have hδ_eq : δ = (ε / ‖φ‖) ^ 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hφ0
              exact hδ_eq ▸ hμCA_real.le
            exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (div_pos hε hpos).le)
          exact (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg φ)).trans_eq
            (div_mul_cancel₀ ε hφ0)
  have hsimple : ∀ f : Lp.simpleFunc ℂ 2 μ, ⟪(f : Lp ℂ 2 μ), φ⟫_ℂ = 0 := by
    intro f
    induction f using Lp.simpleFunc.induction (hp_pos := two_ne_zero)
      (hp_ne_top := ENNReal.ofNat_ne_top) with
    | indicatorConst c hs hμs =>
      have hsmul : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp ℂ 2 μ) =
          c • indicatorConstLp 2 hs hμs.ne (1 : ℂ) := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        refine Lp.ext ?_
        have h1 := indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)
        have h2 := Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℂ))
        have h3 := indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))
        filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
        rw [hω1, hω2, Pi.smul_apply, hω3]
        simp only [Set.indicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [hsmul, inner_smul_left, hind_zero _ hs, mul_zero]
    | add hf hg _ ihf ihg =>
      rw [AddSubgroup.coe_add, inner_add_left, ihf, ihg, add_zero]
  have hdense : Dense (Lp.simpleFunc ℂ 2 μ : Set (Lp ℂ 2 μ)) :=
    Lp.simpleFunc.dense ENNReal.ofNat_ne_top
  have heqOn : Set.EqOn (fun ψ : Lp ℂ 2 μ ↦ ⟪ψ, φ⟫_ℂ) (fun _ ↦ (0 : ℂ))
      (Lp.simpleFunc ℂ 2 μ : Set (Lp ℂ 2 μ)) := fun ψ hψ ↦ hsimple ⟨ψ, hψ⟩
  have hcont : Continuous (fun ψ : Lp ℂ 2 μ ↦ ⟪ψ, φ⟫_ℂ) :=
    Continuous.inner continuous_id continuous_const
  have hall : ∀ ψ : Lp ℂ 2 μ, ⟪ψ, φ⟫_ℂ = 0 := fun ψ ↦
    heqOn.closure hcont continuous_const (hdense.closure_eq.symm ▸ Set.mem_univ ψ)
  exact inner_self_eq_zero.mp (hall φ)

/-- The orthonormal Hilbert basis
$\{\psi_\alpha^{(k)} : \alpha : \mathbb{Z} \to_0 \mathrm{Fin}\,k\}$ of $L^2(X_k, \mu_k)$. -/
noncomputable def bernoulliHilbertBasis (k : ℕ) [NeZero k] :
    HilbertBasis (ℤ →₀ Fin k) ℂ (Lp ℂ 2 (bernoulliMeasure k)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_bernoulliBasisVec k)
    (orthogonal_span_bernoulliBasisVec_eq_bot k)

/-- Definitional unfolding of `bernoulliHilbertBasis`. -/
theorem bernoulliHilbertBasis_def (k : ℕ) [NeZero k] :
    bernoulliHilbertBasis k = HilbertBasis.mkOfOrthogonalEqBot (orthonormal_bernoulliBasisVec k)
      (orthogonal_span_bernoulliBasisVec_eq_bot k) := by
  rfl

/-- Coercion of `bernoulliHilbertBasis k` to functions equals `bernoulliBasisVec k`. -/
@[simp]
theorem coe_bernoulliHilbertBasis (k : ℕ) [NeZero k] :
    ⇑(bernoulliHilbertBasis k) = bernoulliBasisVec k :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_bernoulliBasisVec k)
    (orthogonal_span_bernoulliBasisVec_eq_bot k)

/-- Evaluating `bernoulliHilbertBasis k` at `α` yields `bernoulliBasisVec k α`. -/
@[simp, grind =]
theorem bernoulliHilbertBasis_apply (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    bernoulliHilbertBasis k α = bernoulliBasisVec k α :=
  congrFun (coe_bernoulliHilbertBasis k) α

end BernoulliBasis

/-! ### 4. Shift Action and Shift-Equivariant Bijection (`k = 2` vs `k = 3`) -/

section ShiftEquivariance

/-- Integer translation of a finite pattern `α : ℤ →₀ Fin k` by `m : ℤ`:
`(translatePattern m α) n = α (n - m)`. -/
def translatePattern {k : ℕ} [NeZero k] (m : ℤ) (α : ℤ →₀ Fin k) : ℤ →₀ Fin k :=
  Finsupp.equivMapDomain (Equiv.addRight m) α

/-- Definitional unfolding of `translatePattern`. -/
theorem translatePattern_def {k : ℕ} [NeZero k] (m : ℤ) (α : ℤ →₀ Fin k) :
    translatePattern m α = Finsupp.equivMapDomain (Equiv.addRight m) α := by
  rfl

/-- Pointwise evaluation of `translatePattern`. -/
@[simp, grind =]
theorem translatePattern_apply {k : ℕ} [NeZero k] (m : ℤ) (α : ℤ →₀ Fin k) (n : ℤ) :
    translatePattern m α n = α (n - m) := by
  rw [translatePattern_def, Finsupp.equivMapDomain_apply]
  rfl

/-- Support of `translatePattern m α`. -/
theorem translatePattern_support {k : ℕ} [NeZero k] (m : ℤ) (α : ℤ →₀ Fin k) :
    (translatePattern m α).support = α.support.map (Equiv.addRight m).toEmbedding := by
  rfl

/-- Translating by `0` is the identity. -/
@[simp]
theorem translatePattern_zero_left {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    translatePattern 0 α = α := by
  ext n
  simp

/-- Translating the zero pattern yields zero. -/
@[simp]
theorem translatePattern_zero_right {k : ℕ} [NeZero k] (m : ℤ) :
    translatePattern (k := k) m 0 = 0 := by
  ext n
  simp

/-- Composition law for pattern translations. -/
theorem translatePattern_add {k : ℕ} [NeZero k] (m₁ m₂ : ℤ) (α : ℤ →₀ Fin k) :
    translatePattern m₁ (translatePattern m₂ α) = translatePattern (m₂ + m₁) α := by
  ext n
  simp [sub_sub, add_comm m₁ m₂]

/-- Translation `J + 1` of a finite pattern `α : ℤ →₀ Fin k` under the forward shift $\sigma_k$. -/
def shiftPattern {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) : ℤ →₀ Fin k :=
  Finsupp.equivMapDomain (Equiv.addRight (1 : ℤ)) α

/-- Definitional unfolding of `shiftPattern`. -/
theorem shiftPattern_def {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    shiftPattern α = Finsupp.equivMapDomain (Equiv.addRight (1 : ℤ)) α := by
  rfl

/-- Pointwise evaluation `(shiftPattern α) n = α (n - 1)`. -/
@[simp, grind =]
theorem shiftPattern_apply {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) (n : ℤ) :
    shiftPattern α n = α (n - 1) := by
  rw [shiftPattern_def, Finsupp.equivMapDomain_apply]
  rfl

/-- Support formula `(shiftPattern α).support = α.support.map (Equiv.addRight 1).toEmbedding`
($J + 1$). -/
theorem shiftPattern_support {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    (shiftPattern α).support = α.support.map (Equiv.addRight (1 : ℤ)).toEmbedding := by
  rfl

/-- `shiftPattern` fixes `0`. -/
@[simp]
theorem shiftPattern_zero {k : ℕ} [NeZero k] :
    shiftPattern (k := k) 0 = 0 := by
  ext n
  simp

/-- Inverse translation `J - 1` of a finite pattern `α : ℤ →₀ Fin k`. -/
def invShiftPattern {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) : ℤ →₀ Fin k :=
  Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) α

/-- Definitional unfolding of `invShiftPattern`. -/
theorem invShiftPattern_def {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    invShiftPattern α = Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) α := by
  rfl

/-- Pointwise evaluation `(invShiftPattern α) n = α (n + 1)`. -/
@[simp, grind =]
theorem invShiftPattern_apply {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) (n : ℤ) :
    invShiftPattern α n = α (n + 1) := by
  rw [invShiftPattern_def, Finsupp.equivMapDomain_apply]
  change α (n + -(-1)) = α (n + 1)
  rw [neg_neg]

/-- `invShiftPattern` is left inverse to `shiftPattern`. -/
@[simp]
theorem invShiftPattern_shiftPattern {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    invShiftPattern (shiftPattern α) = α := by
  ext n
  simp

/-- `invShiftPattern` is right inverse to `shiftPattern`. -/
@[simp]
theorem shiftPattern_invShiftPattern {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    shiftPattern (invShiftPattern α) = α := by
  ext n
  simp

/-- Pointwise Koopman shift formula
$\psi_\alpha^{(k)}(\sigma_k \omega) = \psi_{J+1,\alpha}^{(k)}(\omega)$. -/
theorem bernoulliBasisFun_comp_bernoulliShiftMap (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliBasisFun k α (bernoulliShiftMap k ω) = bernoulliBasisFun k (shiftPattern α) ω := by
  rw [bernoulliBasisFun_def, bernoulliBasisFun_def, shiftPattern_support, Finset.prod_map]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hadd : (Equiv.addRight (1 : ℤ)).toEmbedding n = n + 1 := rfl
  rw [hadd, shiftPattern_apply, add_sub_cancel_right, bernoulliShiftMap_coord]

/-- Pointwise inverse Koopman shift formula
$\psi_\alpha^{(k)}(\sigma_k^{-1} \omega) = \psi_{J-1,\alpha}^{(k)}(\omega)$. -/
theorem bernoulliBasisFun_comp_bernoulliInvShiftMap (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    bernoulliBasisFun k α (bernoulliInvShiftMap k ω) =
      bernoulliBasisFun k (invShiftPattern α) ω := by
  rw [bernoulliBasisFun_def, bernoulliBasisFun_def]
  have hsupp : (invShiftPattern α).support =
      α.support.map (Equiv.addRight (-1 : ℤ)).toEmbedding := rfl
  rw [hsupp, Finset.prod_map]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hadd : (Equiv.addRight (-1 : ℤ)).toEmbedding n = n - 1 := sub_eq_add_neg n 1 |>.symm
  rw [hadd, invShiftPattern_apply, sub_add_cancel, bernoulliInvShiftMap_coord]

/-- $L^2$ Koopman operator action on the Bernoulli basis:
$\mathcal{K}_{\sigma_k}\psi_\alpha^{(k)} = \psi_{\mathrm{shiftPattern}(\alpha)}^{(k)}$. -/
theorem koopmanL2CLM_bernoulliBasisVec (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    MeasureTheory.koopmanL2CLM (bernoulliShiftMap k) (measurePreserving_bernoulliShiftMap k)
      (bernoulliBasisVec k α) = bernoulliBasisVec k (shiftPattern α) := by
  refine Lp.ext ?_
  have h1 := MeasureTheory.coeFn_koopmanL2 (bernoulliShiftMap k)
    (measurePreserving_bernoulliShiftMap k) (bernoulliBasisVec k α)
  have h2 := (coeFn_bernoulliBasisVec k α).comp_tendsto
    (measurePreserving_bernoulliShiftMap k).quasiMeasurePreserving.tendsto_ae
  have h3 := coeFn_bernoulliBasisVec k (shiftPattern α)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  rw [MeasureTheory.koopmanL2CLM_apply]
  exact hω1.trans (hω2.trans ((bernoulliBasisFun_comp_bernoulliShiftMap k α ω).trans hω3.symm))

/-- Inverse $L^2$ Koopman operator action on the Bernoulli basis:
$\mathcal{K}_{\sigma_k^{-1}}\psi_\alpha^{(k)} = \psi_{\mathrm{invShiftPattern}(\alpha)}^{(k)}$. -/
theorem koopmanL2CLM_bernoulliInvBasisVec (k : ℕ) [NeZero k] (α : ℤ →₀ Fin k) :
    MeasureTheory.koopmanL2CLM (bernoulliInvShiftMap k)
      (measurePreserving_bernoulliInvShiftMap k) (bernoulliBasisVec k α) =
      bernoulliBasisVec k (invShiftPattern α) := by
  refine Lp.ext ?_
  have h1 := MeasureTheory.coeFn_koopmanL2 (bernoulliInvShiftMap k)
    (measurePreserving_bernoulliInvShiftMap k) (bernoulliBasisVec k α)
  have h2 := (coeFn_bernoulliBasisVec k α).comp_tendsto
    (measurePreserving_bernoulliInvShiftMap k).quasiMeasurePreserving.tendsto_ae
  have h3 := coeFn_bernoulliBasisVec k (invShiftPattern α)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  rw [MeasureTheory.koopmanL2CLM_apply]
  exact hω1.trans (hω2.trans ((bernoulliBasisFun_comp_bernoulliInvShiftMap k α ω).trans hω3.symm))

/-- Predicate picking out the canonical representative of each nonzero $\mathbb{Z}$-translation
orbit in `ℤ →₀ Fin k`, namely the unique translate whose minimum support index is `0`. -/
def IsCanonicalPattern {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) : Prop :=
  0 ∈ α.support ∧ ∀ n ∈ α.support, 0 ≤ n

/-- Definitional unfolding of `IsCanonicalPattern`. -/
theorem isCanonicalPattern_def {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    IsCanonicalPattern α = (0 ∈ α.support ∧ ∀ n ∈ α.support, 0 ≤ n) := by
  rfl

/-- Characterization of `IsCanonicalPattern`. -/
@[simp, grind =]
theorem isCanonicalPattern_iff {k : ℕ} [NeZero k] (α : ℤ →₀ Fin k) :
    IsCanonicalPattern α ↔ 0 ∈ α.support ∧ ∀ n ∈ α.support, 0 ≤ n := by
  exact Iff.rfl

/-- Every nonzero pattern decomposes uniquely as a pair `(m, α₀)` where `m : ℤ` is its minimum
support index and `α₀` satisfies `IsCanonicalPattern`. -/
def equivNonzeroPattern (k : ℕ) [NeZero k] :
    {α : ℤ →₀ Fin k // α ≠ 0} ≃ ℤ × {α₀ : ℤ →₀ Fin k // IsCanonicalPattern α₀} where
  toFun α :=
    let hsupp : α.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr α.2
    let m : ℤ := α.1.support.min' hsupp
    ⟨m, ⟨translatePattern (-m) α.1, by
      refine ⟨?_, fun n hn ↦ ?_⟩
      · rw [translatePattern_support, Finset.mem_map]
        exact ⟨m, Finset.min'_mem _ hsupp, add_neg_cancel m⟩
      · rw [translatePattern_support, Finset.mem_map] at hn
        obtain ⟨j, hj, rfl⟩ := hn
        have hle : m ≤ j := Finset.min'_le _ j hj
        have hadd : (Equiv.addRight (-m)).toEmbedding j = j - m := sub_eq_add_neg j m |>.symm
        rw [hadd]
        omega⟩⟩
  invFun p :=
    ⟨translatePattern p.1 p.2.1, Finsupp.support_nonempty_iff.mp <| by
      rw [translatePattern_support]
      exact ⟨p.1, Finset.mem_map.mpr ⟨0, p.2.2.1, zero_add p.1⟩⟩⟩
  left_inv α := by
    apply Subtype.ext
    dsimp only
    rw [translatePattern_add]
    simp
  right_inv p := by
    rcases p with ⟨t, ⟨α₀, h₀⟩⟩
    have hsupp : (translatePattern t α₀).support.Nonempty := by
      rw [translatePattern_support]
      exact ⟨t, Finset.mem_map.mpr ⟨0, h₀.1, zero_add t⟩⟩
    have ht_mem : t ∈ (translatePattern t α₀).support := by
      rw [translatePattern_support, Finset.mem_map]
      exact ⟨0, h₀.1, zero_add t⟩
    have hmin : (translatePattern t α₀).support.min' hsupp = t := by
      refine le_antisymm (Finset.min'_le _ t ht_mem) (Finset.le_min' _ _ _ fun n hn ↦ ?_)
      rw [translatePattern_support, Finset.mem_map] at hn
      obtain ⟨j, hj, rfl⟩ := hn
      have hj0 : 0 ≤ j := h₀.2 j hj
      have hadd : (Equiv.addRight t).toEmbedding j = j + t := rfl
      rw [hadd]
      omega
    refine Prod.ext hmin (Subtype.ext ?_)
    dsimp only
    rw [hmin, translatePattern_add]
    simp

private lemma equivNonzeroPattern_shift {k : ℕ} [NeZero k] (α : {α : ℤ →₀ Fin k // α ≠ 0}) :
    let hne : shiftPattern α.1 ≠ 0 := by
      intro h0
      apply α.2
      rw [← invShiftPattern_shiftPattern α.1, h0]
      ext n
      simp
    equivNonzeroPattern k ⟨shiftPattern α.1, hne⟩ =
      ((equivNonzeroPattern k α).1 + 1, (equivNonzeroPattern k α).2) := by
  intro hne
  have hshift_eq : shiftPattern α.1 =
      ((equivNonzeroPattern k).symm
        ((equivNonzeroPattern k α).1 + 1, (equivNonzeroPattern k α).2)).1 := by
    have hrec := congrArg Subtype.val ((equivNonzeroPattern k).left_inv α)
    change translatePattern (equivNonzeroPattern k α).1 (equivNonzeroPattern k α).2.1 = α.1 at hrec
    change shiftPattern α.1 =
      translatePattern ((equivNonzeroPattern k α).1 + 1) (equivNonzeroPattern k α).2.1
    calc
      shiftPattern α.1 = translatePattern 1 α.1 := rfl
      _ = translatePattern 1
          (translatePattern (equivNonzeroPattern k α).1 (equivNonzeroPattern k α).2.1) := by
          rw [hrec]
      _ = translatePattern ((equivNonzeroPattern k α).1 + 1) (equivNonzeroPattern k α).2.1 :=
          translatePattern_add 1 _ _
  have hsub : (⟨shiftPattern α.1, hne⟩ : {β : ℤ →₀ Fin k // β ≠ 0}) =
      (equivNonzeroPattern k).symm
        ((equivNonzeroPattern k α).1 + 1, (equivNonzeroPattern k α).2) :=
    Subtype.ext hshift_eq
  rw [hsub, Equiv.apply_symm_apply]

private lemma equivNonzeroPattern_symm_add_one {k : ℕ} [NeZero k] (t : ℤ)
    (α₀ : {α₀ : ℤ →₀ Fin k // IsCanonicalPattern α₀}) :
    shiftPattern ((equivNonzeroPattern k).symm (t, α₀)).1 =
      ((equivNonzeroPattern k).symm (t + 1, α₀)).1 := by
  change translatePattern 1 (translatePattern t α₀.1) = translatePattern (t + 1) α₀.1
  exact translatePattern_add 1 t α₀.1

private lemma infinite_canonicalPattern {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    Infinite {α₀ : ℤ →₀ Fin k // IsCanonicalPattern α₀} := by
  let oneFin : Fin k := ⟨1, by omega⟩
  have hone : oneFin ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    simp [oneFin] at hval
  let f : ℕ → {α₀ : ℤ →₀ Fin k // IsCanonicalPattern α₀} := fun n ↦
    ⟨(Finsupp.single (0 : ℤ) oneFin).update ((n + 1 : ℕ) : ℤ) oneFin, by
      have h0n : (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ) := by omega
      refine ⟨?_, fun m hm ↦ ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.update_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h h0n, Finsupp.single_eq_same]
        exact hone
      · rw [Finsupp.mem_support_iff, Finsupp.update_apply] at hm
        split_ifs at hm with hmn
        · rw [hmn]
          omega
        · by_cases hm0 : m = 0
          · omega
          · exfalso
            exact hm (Finsupp.single_eq_of_ne hm0)⟩
  refine Infinite.of_injective f fun n₁ n₂ h ↦ ?_
  have hval := congrArg (fun x ↦ x.1 ((n₁ + 1 : ℕ) : ℤ)) h
  have h1 : ((Finsupp.single (0 : ℤ) oneFin).update ((n₁ + 1 : ℕ) : ℤ) oneFin)
      ((n₁ + 1 : ℕ) : ℤ) = oneFin := by
    rw [Finsupp.update_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [h1, Finsupp.update_apply] at hval
  split_ifs at hval with h12
  · omega
  · have h0n : ((n₁ + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [Finsupp.single_eq_of_ne h0n] at hval
    exact absurd hval hone

private def equivOptionZeroNe (α : Type*) [Zero α] [DecidableEq α] :
    α ≃ Option {x : α // x ≠ 0} where
  toFun x := if hx : x = 0 then none else some ⟨x, hx⟩
  invFun
    | none => 0
    | some y => y.1
  left_inv x := by
    by_cases hx : x = 0 <;> simp [hx]
  right_inv y := by
    cases y with
    | none => simp
    | some z => simp [z.2]

private noncomputable def canonicalOrbitEquivTwoThree :
    {α₀ : ℤ →₀ Fin 2 // IsCanonicalPattern α₀} ≃
      {α₀ : ℤ →₀ Fin 3 // IsCanonicalPattern α₀} := by
  let _ : Infinite {α₀ : ℤ →₀ Fin 2 // IsCanonicalPattern α₀} :=
    infinite_canonicalPattern (by decide)
  let _ : Infinite {α₀ : ℤ →₀ Fin 3 // IsCanonicalPattern α₀} :=
    infinite_canonicalPattern (by decide)
  exact (Classical.choice (nonempty_equiv_of_countable (α := ℕ)
    (β := {α₀ : ℤ →₀ Fin 2 // IsCanonicalPattern α₀}))).symm.trans
    (Classical.choice (nonempty_equiv_of_countable (α := ℕ)
      (β := {α₀ : ℤ →₀ Fin 3 // IsCanonicalPattern α₀})))

/-- Explicit shift-equivariant bijection `(ℤ →₀ Fin 2) ≃ (ℤ →₀ Fin 3)` mapping `0` to `0` and
intertwining `shiftPattern` on `Fin 2` with `shiftPattern` on `Fin 3`. -/
noncomputable def equivBernoulliPattern : (ℤ →₀ Fin 2) ≃ (ℤ →₀ Fin 3) :=
  (equivOptionZeroNe (ℤ →₀ Fin 2)).trans
    ((Equiv.optionCongr
      ((equivNonzeroPattern 2).trans
        ((Equiv.prodCongr (Equiv.refl ℤ) canonicalOrbitEquivTwoThree).trans
          (equivNonzeroPattern 3).symm))).trans
      (equivOptionZeroNe (ℤ →₀ Fin 3)).symm)

/-- `equivBernoulliPattern` sends the zero pattern `0` to `0`. -/
@[simp]
theorem equivBernoulliPattern_zero : equivBernoulliPattern 0 = 0 := by
  rfl

/-- `equivBernoulliPattern` is shift-equivariant:
`equivBernoulliPattern (shiftPattern α) = shiftPattern (equivBernoulliPattern α)`. -/
theorem equivBernoulliPattern_shiftPattern (α : ℤ →₀ Fin 2) :
    equivBernoulliPattern (shiftPattern α) = shiftPattern (equivBernoulliPattern α) := by
  by_cases hα : α = 0
  · subst hα
    simp
  · have hshift_ne : shiftPattern α ≠ 0 := by
      intro h0
      apply hα
      rw [← invShiftPattern_shiftPattern α, h0]
      ext n
      simp
    have hL : equivOptionZeroNe (ℤ →₀ Fin 2) (shiftPattern α) =
        some ⟨shiftPattern α, hshift_ne⟩ := by
      simp [equivOptionZeroNe, hshift_ne]
    have hR : equivOptionZeroNe (ℤ →₀ Fin 2) α = some ⟨α, hα⟩ := by
      simp [equivOptionZeroNe, hα]
    dsimp only [equivBernoulliPattern, Equiv.trans_apply]
    rw [hL, hR]
    dsimp only [Equiv.optionCongr_apply, Option.map, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, equivOptionZeroNe]
    change ((equivNonzeroPattern 3).symm
        ((equivNonzeroPattern 2 ⟨shiftPattern α, hshift_ne⟩).1,
          canonicalOrbitEquivTwoThree
            (equivNonzeroPattern 2 ⟨shiftPattern α, hshift_ne⟩).2)).1 =
      shiftPattern ((equivNonzeroPattern 3).symm
        ((equivNonzeroPattern 2 ⟨α, hα⟩).1,
          canonicalOrbitEquivTwoThree (equivNonzeroPattern 2 ⟨α, hα⟩).2)).1
    rw [equivNonzeroPattern_shift ⟨α, hα⟩]
    exact (equivNonzeroPattern_symm_add_one _ _).symm

end ShiftEquivariance

/-! ### 5. Unitary Intertwiner Between $\mathcal{K}_{\sigma_2}$ and $\mathcal{K}_{\sigma_3}$ -/

section Intertwiner

private lemma memℓp_lpCongr {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ ℂ) 2) :
    Memℓp (fun b : β ↦ f (e.symm b)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  exact (e.symm.summable_iff (f := fun a : α ↦ ‖f a‖ ^ (2 : ℝ))).mpr hf

private noncomputable def lpCongrEquiv {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun f := ⟨fun b ↦ f (e.symm b), memℓp_lpCongr e f⟩
  invFun g := ⟨fun a ↦ g (e a), memℓp_lpCongr e.symm g⟩
  left_inv f := Subtype.ext (funext fun a ↦ by simp)
  right_inv g := Subtype.ext (funext fun b ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let g : lp (fun _ : β ↦ ℂ) 2 := ⟨fun b ↦ f (e.symm b), memℓp_lpCongr e f⟩
    change ‖g‖ = ‖f‖
    have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    rw [h2] at hg_sum hf_sum
    have htsum : ∑' b : β, ‖g b‖ ^ (2 : ℝ) = ∑' a : α, ‖f a‖ ^ (2 : ℝ) :=
      e.symm.tsum_eq (fun a : α ↦ ‖f a‖ ^ (2 : ℝ))
    have hsq : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_two, hg_sum, htsum, ← hf_sum, Real.rpow_two]
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq

private lemma lpCongrEquiv_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a : α) (c : ℂ) :
    lpCongrEquiv e (lp.single 2 a c) = lp.single 2 (e a) c := by
  ext b
  change (lp.single (E := fun _ : α ↦ ℂ) 2 a c) (e.symm b) =
    (lp.single (E := fun _ : β ↦ ℂ) 2 (e a) c) b
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hb : b = e a
  · have ha : e.symm b = a := e.symm_apply_eq.mpr hb
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  · have ha : e.symm b ≠ a := fun h ↦ hb (e.symm_apply_eq.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb]

/-- Unitary intertwiner $W : L^2(X_2, \mu_2) \simeq_{\mathrm{uni}} L^2(X_3, \mu_3)$ induced by
the shift-equivariant bijection `equivBernoulliPattern` between `bernoulliHilbertBasis 2` and
`bernoulliHilbertBasis 3`. -/
noncomputable def bernoulliKoopmanIntertwiner :
    Lp ℂ 2 (bernoulliMeasure 2) ≃ₗᵢ[ℂ] Lp ℂ 2 (bernoulliMeasure 3) :=
  ((bernoulliHilbertBasis 2).repr.trans (lpCongrEquiv equivBernoulliPattern)).trans
    (bernoulliHilbertBasis 3).repr.symm

/-- `bernoulliKoopmanIntertwiner` sends each basis vector $\psi_\alpha^{(2)}$ to
$\psi_{\mathrm{equivBernoulliPattern}(\alpha)}^{(3)}$. -/
@[simp]
theorem bernoulliKoopmanIntertwiner_bernoulliBasisVec (α : ℤ →₀ Fin 2) :
    bernoulliKoopmanIntertwiner (bernoulliBasisVec 2 α) =
      bernoulliBasisVec 3 (equivBernoulliPattern α) := by
  rw [bernoulliKoopmanIntertwiner, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  rw [← bernoulliHilbertBasis_apply 2 α, (bernoulliHilbertBasis 2).repr_self,
    lpCongrEquiv_single, (bernoulliHilbertBasis 3).repr_symm_single,
    bernoulliHilbertBasis_apply 3]

/-- **Spectral isomorphism of Bernoulli shifts (`\label{app:bernoulli_spectral}`)**: the unitary
intertwiner $W = \mathrm{bernoulliKoopmanIntertwiner}$ satisfies
$W \circ \mathcal{K}_{\sigma_2} = \mathcal{K}_{\sigma_3} \circ W$ as bounded linear operators. -/
theorem bernoulliKoopmanIntertwiner_comp_koopmanL2CLM :
    bernoulliKoopmanIntertwiner.toLinearIsometry.toContinuousLinearMap.comp
        (MeasureTheory.koopmanL2CLM (bernoulliShiftMap 2) (measurePreserving_bernoulliShiftMap 2)) =
      (MeasureTheory.koopmanL2CLM (bernoulliShiftMap 3)
        (measurePreserving_bernoulliShiftMap 3)).comp
        bernoulliKoopmanIntertwiner.toLinearIsometry.toContinuousLinearMap := by
  have hdense : Dense
      ((Submodule.span ℂ (Set.range (bernoulliBasisVec 2)) : Submodule ℂ _) :
        Set (Lp ℂ 2 (bernoulliMeasure 2))) := by
    rw [← coe_bernoulliHilbertBasis 2]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (bernoulliHilbertBasis 2).dense_span
  refine ContinuousLinearMap.ext_on hdense ?_
  rintro _ ⟨α, rfl⟩
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [koopmanL2CLM_bernoulliBasisVec 2 α, bernoulliKoopmanIntertwiner_bernoulliBasisVec,
    bernoulliKoopmanIntertwiner_bernoulliBasisVec, equivBernoulliPattern_shiftPattern,
    ← koopmanL2CLM_bernoulliBasisVec 3 (equivBernoulliPattern α)]

/-- Pointwise unitary intertwining $W(\mathcal{K}_{\sigma_2} \varphi) =
\mathcal{K}_{\sigma_3}(W \varphi)$ for all $\varphi \in L^2(X_2, \mu_2)$. -/
theorem bernoulliKoopmanIntertwiner_koopmanL2CLM_apply (φ : Lp ℂ 2 (bernoulliMeasure 2)) :
    bernoulliKoopmanIntertwiner
        (MeasureTheory.koopmanL2CLM (bernoulliShiftMap 2)
          (measurePreserving_bernoulliShiftMap 2) φ) =
      MeasureTheory.koopmanL2CLM (bernoulliShiftMap 3)
        (measurePreserving_bernoulliShiftMap 3) (bernoulliKoopmanIntertwiner φ) :=
  DFunLike.congr_fun bernoulliKoopmanIntertwiner_comp_koopmanL2CLM φ

end Intertwiner

end Papers.arxiv_2607_04493
