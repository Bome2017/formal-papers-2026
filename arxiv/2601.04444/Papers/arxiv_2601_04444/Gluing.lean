module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04444.FrobeniusEstimation
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Tree State Decomposition, Optimal Gluing, and Algorithmic Gluing

Formalizes Section 3.1 of `arXiv:2601.04444`:
- Binary-tree prefix decomposition of an `n`-qubit pure state `|ψ⟩` into prefix probabilities
  `p_x`, normalized conditional pure states `|ψ_x⟩`, and the exact conditional factorization of
  computational-prefix Pauli product basis measurements.
- Lemma `lem:optimal coeffs` (`exists_optimal_gluing_coeffs`): existence of normalized gluing
  coefficients `ᾱ₀, ᾱ₁` achieving `d_F(ᾱ₀ |0⟩⊗|ψ̂₀⟩ + ᾱ₁ |1⟩⊗|ψ̂₁⟩, |ψ_x⟩) ≤ √(w₀ a₀ + w₁ a₁)`.
- Explicit deterministic Bloch-sphere `η`-net `coeffNetType`/`netCoeff` of cardinality `O(1 / η²)`.
- Lemma `lem:find coeffs` (`findCoeffs_correct`): nonadaptive algorithmic gluing via classical-`σ`
  reuse of `frobenius_distance_estimation`.

## Main definitions
- `prefixSplitEquiv`, `prefixConcat`, `prefixProb`, `condPureState`, `glueState`, `nodeEps`.
- `prefixZBasis`: Pauli product basis measuring the first `ℓ` qubits in `Z` and the last `n - ℓ`
  qubits in `B'`.
- `coeffNetType`, `netCoeff`: explicit Bloch-sphere `η`-net of normalized pairs `(β₀, β₁) ∈ ℂ²`.
- `findCoeffsSelect`: argmin net selection from classical-`σ` Frobenius estimates.

## Main results
- `pauliBasisPOVM_prefixZ_densityProb`: exact conditional factorization of `prefixZBasis` outcomes.
- `exists_optimal_gluing_coeffs`: Lemma `lem:optimal coeffs`.
- `netCoeff_covers`: explicit `η`-net covering property in `pureFrobDist`.
- `findCoeffs_correct`: Lemma `lem:find coeffs`.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius

section TreeDecomposition

/-- Index splitting equivalence `Fin n ≃ Fin ℓ ⊕ Fin (n - ℓ)` for `ℓ ≤ n`. -/
def prefixIndexEquiv {n ℓ : ℕ} (hℓ : ℓ ≤ n) : Fin n ≃ Fin ℓ ⊕ Fin (n - ℓ) :=
  (finCongr (Nat.add_sub_of_le hℓ).symm).trans finSumFinEquiv.symm

/-- Bit-string splitting equivalence `(Fin n → Bool) ≃ (Fin ℓ → Bool) × (Fin (n - ℓ) → Bool)`. -/
def prefixSplitEquiv {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    (Fin n → Bool) ≃ (Fin ℓ → Bool) × (Fin (n - ℓ) → Bool) :=
  (Equiv.arrowCongr (prefixIndexEquiv hℓ) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin ℓ) (Fin (n - ℓ)) Bool)

/-- Concatenate a prefix `x : Fin ℓ → Bool` and suffix `y : Fin (n - ℓ) → Bool` into a bit string
of length `n`. -/
@[expose] def prefixConcat {n ℓ : ℕ} (hℓ : ℓ ≤ n) (x : Fin ℓ → Bool) (y : Fin (n - ℓ) → Bool) :
    Fin n → Bool :=
  (prefixSplitEquiv hℓ).symm (x, y)

theorem prefixSplitEquiv_eq_iff_prefixConcat {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    (x : Fin ℓ → Bool) (y : Fin (n - ℓ) → Bool) (s : Fin n → Bool) :
    ((x, y) = prefixSplitEquiv hℓ s) ↔ s = prefixConcat hℓ x y := by
  unfold prefixConcat
  constructor
  · intro h; rw [h, Equiv.symm_apply_apply]
  · intro h; rw [h, Equiv.apply_symm_apply]

private lemma prefixConcat_apply {n ℓ : ℕ} (hℓ : ℓ ≤ n) (x : Fin ℓ → Bool)
    (y : Fin (n - ℓ) → Bool) (i : Fin n) :
    prefixConcat hℓ x y i =
      Sum.elim x y (finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hℓ).symm i)) := rfl

/-- Reindex a `k`-qubit state along a dimension equality `a = b`. -/
@[expose] noncomputable def castQubitState {a b : ℕ} (h : a = b) (φ : QubitState a) :
    QubitState b :=
  WithLp.toLp 2 (fun s : Fin b → Bool ↦ φ.ofLp (fun i : Fin a ↦ s (finCongr h i)))

theorem castQubitState_rfl {a : ℕ} (φ : QubitState a) : castQubitState rfl φ = φ := by
  rfl

theorem castQubitState_castQubitState {a b c : ℕ} (h1 : a = b) (h2 : b = c) (φ : QubitState a) :
    castQubitState h2 (castQubitState h1 φ) = castQubitState (h1.trans h2) φ := by
  subst h1; subst h2; rfl

theorem norm_castQubitState {a b : ℕ} (h : a = b) (φ : QubitState a) :
    ‖castQubitState h φ‖ = ‖φ‖ := by
  subst h
  rfl

theorem pureFrobDist_castQubitState {a b : ℕ} (h : a = b) (φ ψ : QubitState a) :
    pureFrobDist (castQubitState h φ) (castQubitState h ψ) = pureFrobDist φ ψ := by
  subst h
  rfl

/-- Canonical computational basis state `|0...0⟩` on `k` qubits (unit norm for all `k : ℕ`). -/
noncomputable def defaultKet (k : ℕ) : QubitState k :=
  WithLp.toLp 2 (fun s : Fin k → Bool ↦ if s = (fun _ ↦ false) then (1 : ℂ) else 0)

theorem norm_defaultKet (k : ℕ) : ‖defaultKet k‖ = 1 := by
  have hsq : ‖defaultKet k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [defaultKet, apply_ite norm]
  nlinarith [norm_nonneg (defaultKet k)]

/-- Glue two `k`-qubit states `φ₀, φ₁` into a `(k + 1)`-qubit state
`α₀ |0⟩ ⊗ |φ₀⟩ + α₁ |1⟩ ⊗ |φ₁⟩` where qubit `0` is the branching qubit. -/
noncomputable def glueState {k : ℕ} (α₀ α₁ : ℂ) (φ₀ φ₁ : QubitState k) : QubitState (k + 1) :=
  WithLp.toLp 2 (fun s : Fin (k + 1) → Bool ↦
    if s 0 then α₁ * φ₁.ofLp (Fin.tail s) else α₀ * φ₀.ofLp (Fin.tail s))

private def bitConsEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun s := (s 0, Fin.tail s)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]
  right_inv p := by
    rcases p with ⟨b, t⟩
    ext
    · simp
    · simp [Fin.tail]

theorem norm_glueState_sq {k : ℕ} (α₀ α₁ : ℂ) (φ₀ φ₁ : QubitState k) :
    ‖glueState α₀ α₁ φ₀ φ₁‖ ^ 2 = ‖α₀‖ ^ 2 * ‖φ₀‖ ^ 2 + ‖α₁‖ ^ 2 * ‖φ₁‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (Fintype.sum_equiv (bitConsEquiv k) _
    (fun p : Bool × (Fin k → Bool) ↦
      if p.1 then ‖α₁ * φ₁.ofLp p.2‖ ^ 2 else ‖α₀ * φ₀.ofLp p.2‖ ^ 2)
    (fun s ↦ by
      dsimp only [glueState, bitConsEquiv]
      cases hs : s 0 <;> simp [hs])).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

theorem norm_glueState {k : ℕ} {α₀ α₁ : ℂ} {φ₀ φ₁ : QubitState k}
    (hα : ‖α₀‖ ^ 2 + ‖α₁‖ ^ 2 = 1) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    ‖glueState α₀ α₁ φ₀ φ₁‖ = 1 := by
  have hsq : ‖glueState α₀ α₁ φ₀ φ₁‖ ^ 2 = 1 := by
    rw [norm_glueState_sq, hφ₀, hφ₁]
    nlinarith
  nlinarith [norm_nonneg (glueState α₀ α₁ φ₀ φ₁)]

theorem inner_glueState {k : ℕ} (α₀ α₁ β₀ β₁ : ℂ) (ψ₀ ψ₁ φ₀ φ₁ : QubitState k) :
    inner ℂ (glueState α₀ α₁ ψ₀ ψ₁) (glueState β₀ β₁ φ₀ φ₁) =
      star α₀ * β₀ * inner ℂ ψ₀ φ₀ + star α₁ * β₁ * inner ℂ ψ₁ φ₁ := by
  have h_in : ∀ {m : ℕ} (u v : QubitState m),
      inner ℂ u v = ∑ s : Fin m → Bool, star (u.ofLp s) * v.ofLp s := by
    intro m u v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [h_in, h_in, h_in]
  refine (Fintype.sum_equiv (bitConsEquiv k) _
    (fun p : Bool × (Fin k → Bool) ↦
      if p.1 then star (α₁ * ψ₁.ofLp p.2) * (β₁ * φ₁.ofLp p.2)
      else star (α₀ * ψ₀.ofLp p.2) * (β₀ * φ₀.ofLp p.2))
    (fun s ↦ by
      dsimp only [glueState, bitConsEquiv]
      cases hs : s 0 <;> simp [hs])).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, star_mul', Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl (fun t _ ↦ by ring)

theorem glueState_smul {k : ℕ} (ζ α₀ α₁ : ℂ) (φ₀ φ₁ : QubitState k) :
    ζ • glueState α₀ α₁ φ₀ φ₁ = glueState (ζ * α₀) (ζ * α₁) φ₀ φ₁ := by
  ext s
  change ζ * (if s 0 then α₁ * φ₁.ofLp (Fin.tail s) else α₀ * φ₀.ofLp (Fin.tail s)) =
    if s 0 then (ζ * α₁) * φ₁.ofLp (Fin.tail s) else (ζ * α₀) * φ₀.ofLp (Fin.tail s)
  split_ifs <;> ring

theorem glueState_sub_norm_sq {k : ℕ} (α₀ α₁ β₀ β₁ : ℂ) {φ₀ φ₁ : QubitState k}
    (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    ‖glueState α₀ α₁ φ₀ φ₁ - glueState β₀ β₁ φ₀ φ₁‖ ^ 2 =
      ‖α₀ - β₀‖ ^ 2 + ‖α₁ - β₁‖ ^ 2 := by
  have hsub : glueState α₀ α₁ φ₀ φ₁ - glueState β₀ β₁ φ₀ φ₁ =
      glueState (α₀ - β₀) (α₁ - β₁) φ₀ φ₁ := by
    ext s
    change (if s 0 then α₁ * φ₁.ofLp (Fin.tail s) else α₀ * φ₀.ofLp (Fin.tail s)) -
      (if s 0 then β₁ * φ₁.ofLp (Fin.tail s) else β₀ * φ₀.ofLp (Fin.tail s)) =
      if s 0 then (α₁ - β₁) * φ₁.ofLp (Fin.tail s) else (α₀ - β₀) * φ₀.ofLp (Fin.tail s)
    split_ifs <;> ring
  rw [hsub, norm_glueState_sq, hφ₀, hφ₁]
  ring

/-- Probability `p_x` of obtaining computational-basis prefix `x : Fin ℓ → Bool` when measuring
the first `ℓ` qubits of `|ψ⟩`. -/
noncomputable def prefixProb {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n) (x : Fin ℓ → Bool) : ℝ :=
  ∑ y : Fin (n - ℓ) → Bool, ‖ψ.ofLp (prefixConcat hℓ x y)‖ ^ 2

theorem prefixProb_nonneg {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n) (x : Fin ℓ → Bool) :
    0 ≤ prefixProb ψ hℓ x :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem sum_prefixProb_eq_one {n ℓ : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (hℓ : ℓ ≤ n) :
    ∑ x : Fin ℓ → Bool, prefixProb ψ hℓ x = 1 := by
  have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  rw [← hsq]
  unfold prefixProb
  rw [← Fintype.sum_prod_type (fun p : (Fin ℓ → Bool) × (Fin (n - ℓ) → Bool) ↦
    ‖ψ.ofLp (prefixConcat hℓ p.1 p.2)‖ ^ 2)]
  exact (Fintype.sum_equiv (prefixSplitEquiv hℓ) _
    (fun p ↦ ‖ψ.ofLp ((prefixSplitEquiv hℓ).symm p)‖ ^ 2)
    (fun s ↦ by simp)).symm

theorem prefixProb_le_one {n ℓ : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (hℓ : ℓ ≤ n)
    (x : Fin ℓ → Bool) : prefixProb ψ hℓ x ≤ 1 := by
  rw [← sum_prefixProb_eq_one hψ hℓ]
  exact Finset.single_le_sum (fun x' _ ↦ prefixProb_nonneg ψ hℓ x') (Finset.mem_univ x)

theorem prefixProb_zero_eq_one {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (x : Fin 0 → Bool) :
    prefixProb ψ (Nat.zero_le n) x = 1 := by
  have hsum := sum_prefixProb_eq_one hψ (Nat.zero_le n)
  have huniq : ∀ x' : Fin 0 → Bool, x' = x := fun x' ↦ funext (fun i ↦ Fin.elim0 i)
  have h1 : ∑ x' : Fin 0 → Bool, prefixProb ψ (Nat.zero_le n) x' =
      prefixProb ψ (Nat.zero_le n) x := by
    rw [Finset.sum_eq_single x]
    · intro b _ hbx; exact False.elim (hbx (huniq b))
    · intro h; exact False.elim (h (Finset.mem_univ x))
  linarith

/-- Normalized conditional pure state `|ψ_x⟩` on the last `n - ℓ` qubits given prefix `x`
(falling back to `|0...0⟩` when `p_x = 0`). -/
noncomputable def condPureState {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n)
    (x : Fin ℓ → Bool) : QubitState (n - ℓ) :=
  if 0 < prefixProb ψ hℓ x then
    WithLp.toLp 2 (fun y : Fin (n - ℓ) → Bool ↦
      ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ)⁻¹ * ψ.ofLp (prefixConcat hℓ x y))
  else
    defaultKet (n - ℓ)

theorem norm_condPureState {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n) (x : Fin ℓ → Bool) :
    ‖condPureState ψ hℓ x‖ = 1 := by
  unfold condPureState
  split_ifs with hp
  · have hsq : ‖WithLp.toLp 2 (fun y : Fin (n - ℓ) → Bool ↦
        ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ)⁻¹ * ψ.ofLp (prefixConcat hℓ x y))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hp.le, ← Finset.mul_sum]
      change (prefixProb ψ hℓ x)⁻¹ * prefixProb ψ hℓ x = 1
      exact inv_mul_cancel₀ hp.ne'
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun y : Fin (n - ℓ) → Bool ↦
      ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ)⁻¹ * ψ.ofLp (prefixConcat hℓ x y)))]
  · exact norm_defaultKet (n - ℓ)

theorem psi_prefixConcat_eq_sqrt_mul_condPureState {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n)
    (x : Fin ℓ → Bool) (y : Fin (n - ℓ) → Bool) :
    ψ.ofLp (prefixConcat hℓ x y) =
      ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ) * (condPureState ψ hℓ x).ofLp y := by
  unfold condPureState
  split_ifs with hp
  · have hne : ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    change ψ.ofLp (prefixConcat hℓ x y) =
      ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ) *
        (((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ)⁻¹ * ψ.ofLp (prefixConcat hℓ x y))
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · have hp0 : prefixProb ψ hℓ x = 0 := le_antisymm (not_lt.mp hp) (prefixProb_nonneg ψ hℓ x)
    have hnorm0 : ‖ψ.ofLp (prefixConcat hℓ x y)‖ ^ 2 = 0 := by
      have hle : ‖ψ.ofLp (prefixConcat hℓ x y)‖ ^ 2 ≤ prefixProb ψ hℓ x := by
        unfold prefixProb
        exact Finset.single_le_sum (fun y' _ ↦ sq_nonneg ‖ψ.ofLp (prefixConcat hℓ x y')‖)
          (Finset.mem_univ y)
      nlinarith [sq_nonneg ‖ψ.ofLp (prefixConcat hℓ x y)‖]
    have h0 : ψ.ofLp (prefixConcat hℓ x y) = 0 := by
      have : ‖ψ.ofLp (prefixConcat hℓ x y)‖ = 0 := by
        nlinarith [norm_nonneg (ψ.ofLp (prefixConcat hℓ x y))]
      exact norm_eq_zero.mp this
    rw [h0, hp0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

/-- Exact child-concatenation compatibility: extending prefix `x : Fin ℓ → Bool` by bit `b` matches
prepending `b` to the suffix `y : Fin (n - (ℓ + 1)) → Bool`. -/
theorem prefixConcat_snoc_eq_cons {n ℓ : ℕ} (hℓ1 : ℓ + 1 ≤ n)
    (x : Fin ℓ → Bool) (b : Bool) (y : Fin (n - (ℓ + 1)) → Bool) :
    prefixConcat hℓ1 (Fin.snoc x b) y =
      prefixConcat (Nat.le_of_succ_le hℓ1) x
        (fun j : Fin (n - ℓ) ↦
          Fin.cons (α := fun _ ↦ Bool) b y (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) j)) := by
  ext i
  rw [prefixConcat_apply, prefixConcat_apply]
  by_cases hi : i.val < ℓ
  · have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hℓ1).symm i) =
        Sum.inl ⟨i.val, by omega⟩ := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left, Fin.ext_iff]
    have h2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hℓ1)).symm i) =
        Sum.inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left, Fin.ext_iff]
    rw [h1, h2]
    simp [Fin.snoc, hi]
  · by_cases hieq : i.val = ℓ
    · have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hℓ1).symm i) =
          Sum.inl ⟨ℓ, by omega⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left, Fin.ext_iff, hieq]
      have h2 : finSumFinEquiv.symm
            (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hℓ1)).symm i) =
          Sum.inr ⟨0, by omega⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right, Fin.ext_iff, hieq]
      rw [h1, h2]
      simp [Fin.snoc]
    · have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hℓ1).symm i) =
          Sum.inr ⟨i.val - (ℓ + 1), by omega⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right, Fin.ext_iff]
        omega
      have h2 : finSumFinEquiv.symm
            (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hℓ1)).symm i) =
          Sum.inr ⟨i.val - ℓ, by omega⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right, Fin.ext_iff]
        omega
      rw [h1, h2]
      simp only [Sum.elim_inr]
      have hcast : finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) ⟨i.val - ℓ, by omega⟩ =
          Fin.succ ⟨i.val - (ℓ + 1), by omega⟩ := by
        ext; simp; omega
      rw [hcast, Fin.cons_succ]

/-- Child probability sum: `p_x = p_{x0} + p_{x1}`. -/
theorem prefixProb_child_sum {n ℓ : ℕ} (ψ : QubitState n) (hℓ1 : ℓ + 1 ≤ n)
    (x : Fin ℓ → Bool) :
    prefixProb ψ (Nat.le_of_succ_le hℓ1) x =
      prefixProb ψ hℓ1 (Fin.snoc x false) + prefixProb ψ hℓ1 (Fin.snoc x true) := by
  unfold prefixProb
  let e : (Fin (n - ℓ) → Bool) ≃ Bool × (Fin (n - (ℓ + 1)) → Bool) :=
    (Equiv.arrowCongr (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1)) (Equiv.refl Bool)).trans
      (bitConsEquiv (n - (ℓ + 1)))
  refine (Fintype.sum_equiv e _
    (fun p : Bool × (Fin (n - (ℓ + 1)) → Bool) ↦
      ‖ψ.ofLp (prefixConcat hℓ1 (Fin.snoc x p.1) p.2)‖ ^ 2)
    (fun y ↦ ?_)).trans ?_
  · refine congrArg (fun z ↦ ‖ψ.ofLp z‖ ^ 2) ?_
    rw [prefixConcat_snoc_eq_cons]
    congr 1
    ext j
    dsimp only [e, bitConsEquiv]
    have hinv := (bitConsEquiv (n - (ℓ + 1))).left_inv
      ((Equiv.arrowCongr (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1)) (Equiv.refl Bool)) y)
    have hj := congrFun hinv (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) j)
    simpa [bitConsEquiv, Equiv.arrowCongr_apply] using hj.symm
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Exact binary-tree state decomposition at any node `x` with `p_x > 0`:
`|ψ_x⟩ = √(p_{x0} / p_x) |0⟩ ⊗ |ψ_{x0}⟩ + √(p_{x1} / p_x) |1⟩ ⊗ |ψ_{x1}⟩`. -/
theorem condPureState_decomp {n ℓ : ℕ} (ψ : QubitState n) (hℓ1 : ℓ + 1 ≤ n)
    (x : Fin ℓ → Bool) (hp : 0 < prefixProb ψ (Nat.le_of_succ_le hℓ1) x) :
    condPureState ψ (Nat.le_of_succ_le hℓ1) x =
      castQubitState (by omega : n - (ℓ + 1) + 1 = n - ℓ)
        (glueState
          ((Real.sqrt (prefixProb ψ hℓ1 (Fin.snoc x false) /
            prefixProb ψ (Nat.le_of_succ_le hℓ1) x) : ℝ) : ℂ)
          ((Real.sqrt (prefixProb ψ hℓ1 (Fin.snoc x true) /
            prefixProb ψ (Nat.le_of_succ_le hℓ1) x) : ℝ) : ℂ)
          (condPureState ψ hℓ1 (Fin.snoc x false))
          (condPureState ψ hℓ1 (Fin.snoc x true))) := by
  have hsq_pos : 0 < Real.sqrt (prefixProb ψ (Nat.le_of_succ_le hℓ1) x) := Real.sqrt_pos.mpr hp
  have hsq_ne : ((Real.sqrt (prefixProb ψ (Nat.le_of_succ_le hℓ1) x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsq_pos.ne'
  ext y
  apply mul_left_cancel₀ hsq_ne
  rw [← psi_prefixConcat_eq_sqrt_mul_condPureState]
  set y' : Fin (n - (ℓ + 1) + 1) → Bool :=
    fun i ↦ y (finCongr (by omega : n - (ℓ + 1) + 1 = n - ℓ) i)
  have hy_eq : y = fun j ↦ Fin.cons (α := fun _ ↦ Bool) (y' 0) (Fin.tail y')
      (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) j) := by
    ext j
    have hinv := (bitConsEquiv (n - (ℓ + 1))).left_inv y'
    have hj := congrFun hinv (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) j)
    simpa [bitConsEquiv, y'] using hj.symm
  rw [hy_eq, ← prefixConcat_snoc_eq_cons hℓ1 x (y' 0) (Fin.tail y'),
    psi_prefixConcat_eq_sqrt_mul_condPureState]
  change ((Real.sqrt (prefixProb ψ hℓ1 (Fin.snoc x (y' 0))) : ℝ) : ℂ) *
      (condPureState ψ hℓ1 (Fin.snoc x (y' 0))).ofLp (Fin.tail y') =
    ((Real.sqrt (prefixProb ψ (Nat.le_of_succ_le hℓ1) x) : ℝ) : ℂ) *
      (if y' 0 then
        ((Real.sqrt (prefixProb ψ hℓ1 (Fin.snoc x true) /
          prefixProb ψ (Nat.le_of_succ_le hℓ1) x) : ℝ) : ℂ) *
          (condPureState ψ hℓ1 (Fin.snoc x true)).ofLp (Fin.tail y')
      else
        ((Real.sqrt (prefixProb ψ hℓ1 (Fin.snoc x false) /
          prefixProb ψ (Nat.le_of_succ_le hℓ1) x) : ℝ) : ℂ) *
          (condPureState ψ hℓ1 (Fin.snoc x false)).ofLp (Fin.tail y'))
  cases hb : y' 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [Real.sqrt_div (prefixProb_nonneg ψ hℓ1 _), Complex.ofReal_div, ← mul_assoc,
      mul_div_cancel₀ _ hsq_ne]
  · rw [Real.sqrt_div (prefixProb_nonneg ψ hℓ1 _), Complex.ofReal_div, ← mul_assoc,
      mul_div_cancel₀ _ hsq_ne]

/-- At depth `ℓ = 0`, `condPureState ψ (Nat.zero_le n) Fin.elim0` matches `ψ` up to `castQubitState`
(zero Frobenius distance). -/
theorem pureFrobDist_condPureState_zero {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    pureFrobDist (castQubitState (Nat.sub_zero n) (condPureState ψ (Nat.zero_le n) Fin.elim0)) ψ =
      0 := by
  have heq : castQubitState (Nat.sub_zero n) (condPureState ψ (Nat.zero_le n) Fin.elim0) = ψ := by
    ext s
    have h1 := psi_prefixConcat_eq_sqrt_mul_condPureState ψ (Nat.zero_le n) Fin.elim0
      (fun i : Fin (n - 0) ↦ s (finCongr (Nat.sub_zero n) i))
    rw [prefixProb_zero_eq_one hψ, Real.sqrt_one, Complex.ofReal_one, one_mul] at h1
    change (condPureState ψ (Nat.zero_le n) Fin.elim0).ofLp
      (fun i : Fin (n - 0) ↦ s (finCongr (Nat.sub_zero n) i)) = ψ.ofLp s
    rw [← h1]
    refine congrArg ψ.ofLp ?_
    ext i
    rw [prefixConcat_apply]
    have h2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le (Nat.zero_le n)).symm i) =
        Sum.inr (finCongr (Nat.sub_zero n).symm i) := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_right]
    rw [h2]
    simp
  rw [heq, pureFrobDist_self]

/-- Any two normalized 0-qubit states have zero Frobenius distance (base case `ℓ = n`). -/
theorem pureFrobDist_zero_qubits {φ ψ : QubitState 0} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    pureFrobDist φ ψ = 0 := by
  have hsq : pureFrobDist φ ψ ^ 2 = 0 := by
    rw [pureFrobDist_sq hφ hψ]
    have hnorm : ‖inner ℂ φ ψ‖ = 1 := by
      have h1 : inner ℂ φ ψ = star (φ.ofLp Fin.elim0) * ψ.ofLp Fin.elim0 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single Fin.elim0]
        · exact mul_comm _ _
        · intro b _ hb; exact False.elim (hb (funext (fun i ↦ Fin.elim0 i)))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hφ0 : ‖φ.ofLp Fin.elim0‖ = 1 := by
        have hsqφ : ‖φ‖ ^ 2 = 1 := by rw [hφ]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hsqφ
        rw [Finset.sum_eq_single Fin.elim0] at hsqφ
        · nlinarith [norm_nonneg (φ.ofLp Fin.elim0)]
        · intro b _ hb; exact False.elim (hb (funext (fun i ↦ Fin.elim0 i)))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hψ0 : ‖ψ.ofLp Fin.elim0‖ = 1 := by
        have hsqψ : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hsqψ
        rw [Finset.sum_eq_single Fin.elim0] at hsqψ
        · nlinarith [norm_nonneg (ψ.ofLp Fin.elim0)]
        · intro b _ hb; exact False.elim (hb (funext (fun i ↦ Fin.elim0 i)))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [h1, norm_mul, norm_star, hφ0, hψ0, mul_one]
    rw [hnorm]; norm_num
  nlinarith [pureFrobDist_nonneg φ ψ]

/-- Node accuracy parameter `ε_x = ε / (2^ℓ * p_x)` (Section 3.1 of `arXiv:2601.04444`; totalized
to `0` when `p_x = 0`). -/
@[expose] noncomputable def nodeEps (ε : ℝ) {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n)
    (x : Fin ℓ → Bool) : ℝ :=
  ε / ((2 ^ ℓ : ℝ) * prefixProb ψ hℓ x)

theorem nodeEps_eq (ε : ℝ) {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n) (x : Fin ℓ → Bool) :
    nodeEps ε ψ hℓ x = ε / ((2 ^ ℓ : ℝ) * prefixProb ψ hℓ x) := by
  rfl

theorem nodeEps_nonneg {ε : ℝ} (hε : 0 ≤ ε) {n ℓ : ℕ} (ψ : QubitState n) (hℓ : ℓ ≤ n)
    (x : Fin ℓ → Bool) : 0 ≤ nodeEps ε ψ hℓ x := by
  unfold nodeEps
  have := prefixProb_nonneg ψ hℓ x
  positivity

/-- Pauli product basis measuring the first `ℓ` qubits in `Z` and the last `n - ℓ` qubits in
`B'`. -/
def prefixZBasis {n ℓ : ℕ} (hℓ : ℓ ≤ n) (B' : PauliBasis (n - ℓ)) : PauliBasis n :=
  fun i ↦ match prefixIndexEquiv hℓ i with
    | Sum.inl _ => .Z
    | Sum.inr j => B' j

private lemma pauliBasisUnitary_prefixZ_apply {n ℓ : ℕ} (hℓ : ℓ ≤ n) (B' : PauliBasis (n - ℓ))
    (x x' : Fin ℓ → Bool) (y y' : Fin (n - ℓ) → Bool) :
    pauliBasisUnitary (prefixZBasis hℓ B') (prefixConcat hℓ x y) (prefixConcat hℓ x' y') =
      (if x = x' then (1 : ℂ) else 0) * pauliBasisUnitary B' y y' := by
  rw [pauliBasisUnitary_apply, pauliBasisUnitary_apply]
  have hprod := (Fintype.prod_equiv (prefixIndexEquiv hℓ)
    (fun i : Fin n ↦ singleBasisUnitary (prefixZBasis hℓ B' i)
      (prefixConcat hℓ x y i) (prefixConcat hℓ x' y' i))
    (fun u : Fin ℓ ⊕ Fin (n - ℓ) ↦ match u with
      | Sum.inl a => singleBasisUnitary .Z (x a) (x' a)
      | Sum.inr b => singleBasisUnitary (B' b) (y b) (y' b))
    (fun i ↦ by
      unfold prefixZBasis prefixConcat prefixSplitEquiv
      simp only [Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
        Equiv.refl_symm]
      dsimp only [Equiv.sumArrowEquivProdArrow]
      cases h : prefixIndexEquiv hℓ i <;> simp [h]))
  rw [hprod, Fintype.prod_sum_type]
  congr 1
  have hZ : ∀ a : Fin ℓ, singleBasisUnitary .Z (x a) (x' a) = if x a = x' a then 1 else 0 := by
    intro a; rw [singleBasisUnitary_Z]; simp [Matrix.one_apply]
  simp_rw [hZ]
  by_cases hxx : x = x'
  · subst hxx; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxx h))]
    obtain ⟨a, ha⟩ : ∃ a : Fin ℓ, x a ≠ x' a := Function.ne_iff.mp hxx
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

private lemma pauliBasisPOVM_densityProb_pureState {k : ℕ} (B : PauliBasis k) (φ : QubitState k)
    (s : Fin k → Bool) :
    (pauliBasisPOVM B).densityProb (pureState φ) s =
      ‖∑ t : Fin k → Bool, pauliBasisUnitary B s t * φ.ofLp t‖ ^ 2 := by
  rw [pauliBasisPOVM_densityProb_eq]
  set U := pauliBasisUnitary B
  have h_entry : (U * pureState φ * Uᴴ) s s =
      (∑ t : Fin k → Bool, U s t * φ.ofLp t) * star (∑ t : Fin k → Bool, U s t * φ.ofLp t) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, star_sum, star_mul']
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t' _ ↦ by ring)
  rw [h_entry, Complex.star_def, Complex.mul_conj']
  norm_cast

/-- Exact conditional factorization of computational-prefix Pauli product basis measurements:
measuring `prefixZBasis hℓ B'` on `|ψ⟩` yields `(x, y)` with probability
`p_x * Pr[(pauliBasisPOVM B') on |ψ_x⟩ outputs y]`. -/
theorem pauliBasisPOVM_prefixZ_densityProb {n ℓ : ℕ} (hℓ : ℓ ≤ n) (B' : PauliBasis (n - ℓ))
    (ψ : QubitState n) (x : Fin ℓ → Bool) (y : Fin (n - ℓ) → Bool) :
    (pauliBasisPOVM (prefixZBasis hℓ B')).densityProb (pureState ψ) (prefixConcat hℓ x y) =
      prefixProb ψ hℓ x * (pauliBasisPOVM B').densityProb (pureState (condPureState ψ hℓ x)) y := by
  rw [pauliBasisPOVM_densityProb_pureState, pauliBasisPOVM_densityProb_pureState]
  have hsum_eq :
      ∑ t : Fin n → Bool, pauliBasisUnitary (prefixZBasis hℓ B') (prefixConcat hℓ x y) t *
        ψ.ofLp t =
      ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ) *
        ∑ y' : Fin (n - ℓ) → Bool, pauliBasisUnitary B' y y' * (condPureState ψ hℓ x).ofLp y' := by
    refine (Fintype.sum_equiv (prefixSplitEquiv hℓ) _
      (fun p : (Fin ℓ → Bool) × (Fin (n - ℓ) → Bool) ↦
        pauliBasisUnitary (prefixZBasis hℓ B') (prefixConcat hℓ x y) (prefixConcat hℓ p.1 p.2) *
          ψ.ofLp (prefixConcat hℓ p.1 p.2))
      (fun t ↦ by simp [prefixConcat])).trans ?_
    rw [Fintype.sum_prod_type]
    have h_inner : ∀ x' : Fin ℓ → Bool,
        ∑ y' : Fin (n - ℓ) → Bool,
          pauliBasisUnitary (prefixZBasis hℓ B') (prefixConcat hℓ x y) (prefixConcat hℓ x' y') *
            ψ.ofLp (prefixConcat hℓ x' y') =
        if x = x' then
          ((Real.sqrt (prefixProb ψ hℓ x) : ℝ) : ℂ) *
            ∑ y' : Fin (n - ℓ) → Bool,
              pauliBasisUnitary B' y y' * (condPureState ψ hℓ x).ofLp y'
        else 0 := by
      intro x'
      simp_rw [pauliBasisUnitary_prefixZ_apply]
      by_cases hxx : x = x'
      · subst hxx
        simp only [↓reduceIte, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y' _ ↦ ?_)
        rw [psi_prefixConcat_eq_sqrt_mul_condPureState]
        ring
      · simp [hxx]
    simp_rw [h_inner]
    simp
  rw [hsum_eq, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (prefixProb_nonneg ψ hℓ x)]

end TreeDecomposition

section OptimalGluing

/-- Lemma `lem:optimal coeffs` (Section 3.1 of `arXiv:2601.04444`):
If `|ψ⟩ = √w₀ |0⟩⊗|ψ₀⟩ + √w₁ |1⟩⊗|ψ₁⟩` with `w₀, w₁ ≥ 0`, `w₀ + w₁ = 1`, and child estimates
satisfy `d_F(|φ₀⟩, |ψ₀⟩)² ≤ a₀`, `d_F(|φ₁⟩, |ψ₁⟩)² ≤ a₁`, then there exist normalized gluing
coefficients `α₀, α₁ ∈ ℂ` (`|α₀|² + |α₁|² = 1`) such that
`d_F(α₀ |0⟩⊗|φ₀⟩ + α₁ |1⟩⊗|φ₁⟩, |ψ⟩) ≤ √(w₀ a₀ + w₁ a₁)`. -/
theorem exists_optimal_gluing_coeffs {k : ℕ} {ψ₀ ψ₁ φ₀ φ₁ : QubitState k}
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {w₀ w₁ a₀ a₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1)
    (ha₀ : pureFrobDist φ₀ ψ₀ ^ 2 ≤ a₀) (ha₁ : pureFrobDist φ₁ ψ₁ ^ 2 ≤ a₁) :
    ∃ α₀ α₁ : ℂ, ‖α₀‖ ^ 2 + ‖α₁‖ ^ 2 = 1 ∧
      pureFrobDist (glueState α₀ α₁ φ₀ φ₁)
        (glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁) ≤
        Real.sqrt (w₀ * a₀ + w₁ * a₁) := by
  set ψ := glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁
  have hψ_norm : ‖ψ‖ = 1 := by
    refine norm_glueState ?_ hψ₀ hψ₁
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hw₀, Real.sq_sqrt hw₁, hw_sum]
  set c₀ : ℂ := inner ℂ ψ₀ φ₀
  set c₁ : ℂ := inner ℂ ψ₁ φ₁
  set s : ℝ := w₀ * ‖c₀‖ ^ 2 + w₁ * ‖c₁‖ ^ 2
  have hs_nn : 0 ≤ s := by positivity
  have hwa_ge : 2 * (1 - s) ≤ w₀ * a₀ + w₁ * a₁ := by
    have h0 : 2 * (1 - ‖c₀‖ ^ 2) ≤ a₀ := by
      rw [pureFrobDist_symm, pureFrobDist_sq hψ₀ hφ₀] at ha₀; exact ha₀
    have h1 : 2 * (1 - ‖c₁‖ ^ 2) ≤ a₁ := by
      rw [pureFrobDist_symm, pureFrobDist_sq hψ₁ hφ₁] at ha₁; exact ha₁
    have hcomb : w₀ * (2 * (1 - ‖c₀‖ ^ 2)) + w₁ * (2 * (1 - ‖c₁‖ ^ 2)) = 2 * (1 - s) := by
      dsimp only [s]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h0 hw₀, mul_le_mul_of_nonneg_left h1 hw₁]
  by_cases hs0 : s = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    have hφ_norm : ‖glueState 1 0 φ₀ φ₁‖ = 1 := norm_glueState (by norm_num) hφ₀ hφ₁
    have h2_le : 2 ≤ w₀ * a₀ + w₁ * a₁ := by linarith
    exact (pureFrobDist_le_sqrt_two hφ_norm hψ_norm).trans (Real.sqrt_le_sqrt h2_le)
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    set α₀ : ℂ := ((Real.sqrt w₀ / Real.sqrt s : ℝ) : ℂ) * star c₀
    set α₁ : ℂ := ((Real.sqrt w₁ / Real.sqrt s : ℝ) : ℂ) * star c₁
    have hα_norm : ‖α₀‖ ^ 2 + ‖α₁‖ ^ 2 = 1 := by
      dsimp only [α₀, α₁]
      simp only [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt w₀ / Real.sqrt s),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt w₁ / Real.sqrt s),
        norm_star, mul_pow, div_pow, Real.sq_sqrt hw₀, Real.sq_sqrt hw₁, Real.sq_sqrt hs_pos.le]
      field_simp [hs_pos.ne']
      rfl
    have hφ_norm : ‖glueState α₀ α₁ φ₀ φ₁‖ = 1 := norm_glueState hα_norm hφ₀ hφ₁
    have hinner : inner ℂ ψ (glueState α₀ α₁ φ₀ φ₁) = ((Real.sqrt s : ℝ) : ℂ) := by
      dsimp only [ψ]
      rw [inner_glueState]
      have hstar0 : star ((Real.sqrt w₀ : ℝ) : ℂ) = ((Real.sqrt w₀ : ℝ) : ℂ) := by simp
      have hstar1 : star ((Real.sqrt w₁ : ℝ) : ℂ) = ((Real.sqrt w₁ : ℝ) : ℂ) := by simp
      rw [hstar0, hstar1]
      dsimp only [α₀, α₁, c₀, c₁]
      have hc0 : star (inner ℂ ψ₀ φ₀) * inner ℂ ψ₀ φ₀ = ((‖inner ℂ ψ₀ φ₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      have hc1 : star (inner ℂ ψ₁ φ₁) * inner ℂ ψ₁ φ₁ = ((‖inner ℂ ψ₁ φ₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      have hrew :
          ((Real.sqrt w₀ : ℝ) : ℂ) * (((Real.sqrt w₀ / Real.sqrt s : ℝ) : ℂ) *
            star (inner ℂ ψ₀ φ₀)) * inner ℂ ψ₀ φ₀ +
          ((Real.sqrt w₁ : ℝ) : ℂ) * (((Real.sqrt w₁ / Real.sqrt s : ℝ) : ℂ) *
            star (inner ℂ ψ₁ φ₁)) * inner ℂ ψ₁ φ₁ =
          ((Real.sqrt w₀ : ℝ) : ℂ) * ((Real.sqrt w₀ / Real.sqrt s : ℝ) : ℂ) *
            (star (inner ℂ ψ₀ φ₀) * inner ℂ ψ₀ φ₀) +
          ((Real.sqrt w₁ : ℝ) : ℂ) * ((Real.sqrt w₁ / Real.sqrt s : ℝ) : ℂ) *
            (star (inner ℂ ψ₁ φ₁) * inner ℂ ψ₁ φ₁) := by ring
      rw [hrew, hc0, hc1]
      norm_cast
      have hsqrt_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have h0 : Real.sqrt w₀ * (Real.sqrt w₀ / Real.sqrt s) = w₀ / Real.sqrt s := by
        rw [mul_div_assoc', Real.mul_self_sqrt hw₀]
      have h1 : Real.sqrt w₁ * (Real.sqrt w₁ / Real.sqrt s) = w₁ / Real.sqrt s := by
        rw [mul_div_assoc', Real.mul_self_sqrt hw₁]
      rw [h0, h1]
      have hsum : w₀ / Real.sqrt s * ‖inner ℂ ψ₀ φ₀‖ ^ 2 + w₁ / Real.sqrt s * ‖inner ℂ ψ₁ φ₁‖ ^ 2 =
          s / Real.sqrt s := by
        dsimp only [s, c₀, c₁]; ring
      rw [hsum, div_eq_iff hsqrt_s.ne', Real.mul_self_sqrt hs_pos.le]
    refine ⟨α₀, α₁, hα_norm, ?_⟩
    rw [← Real.sqrt_sq (pureFrobDist_nonneg _ _), pureFrobDist_symm,
      pureFrobDist_sq hψ_norm hφ_norm, hinner, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs_pos.le]
    exact Real.sqrt_le_sqrt hwa_ge

end OptimalGluing

section BlochNet

/-- Grid resolution `K(η) = max 1 ⌈10 / η⌉` for the explicit Bloch-sphere `η`-net. -/
noncomputable def netGridN (η : ℝ) : ℕ := max 1 (Nat.ceil (10 / η))

/-- Explicit finite index type `Fin (K + 1) × Fin (4 K + 1)` of the Bloch-sphere `η`-net. -/
abbrev CoeffNetType (η : ℝ) := Fin (netGridN η + 1) × Fin (4 * netGridN η + 1)

theorem netGridN_ge_one (η : ℝ) : 1 ≤ netGridN η := le_max_left _ _

theorem netGridN_ge_ten_div (η : ℝ) : 10 / η ≤ (netGridN η : ℝ) := by
  unfold netGridN
  have h1 : 10 / η ≤ (Nat.ceil (10 / η) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (10 / η) : ℝ) ≤ ((max 1 (Nat.ceil (10 / η)) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 (Nat.ceil (10 / η))
  exact h1.trans h2

theorem card_coeffNetType_pos (η : ℝ) : 1 ≤ Fintype.card (CoeffNetType η) := by
  simp only [CoeffNetType, Fintype.card_prod, Fintype.card_fin]
  have := netGridN_ge_one η
  nlinarith

theorem card_coeffNetType_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Fintype.card (CoeffNetType η) : ℝ) ≤ 1500 / η ^ 2 := by
  simp only [CoeffNetType, Fintype.card_prod, Fintype.card_fin]
  set K := netGridN η
  have hK_le : (K : ℝ) ≤ 11 / η := by
    unfold K netGridN
    have h1 : (1 : ℝ) ≤ 11 / η := by rw [le_div_iff₀ hη0]; linarith
    have h2 : (Nat.ceil (10 / η) : ℝ) ≤ 11 / η := by
      have hlt : (Nat.ceil (10 / η) : ℝ) < 10 / η + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1le : (1 : ℝ) ≤ 1 / η := by rw [one_le_div hη0]; exact hη1
      have hsum : 10 / η + 1 / η = 11 / η := by ring
      linarith
    exact_mod_cast max_le h1 h2
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast netGridN_ge_one η
  push_cast
  calc ((K : ℝ) + 1) * (4 * (K : ℝ) + 1)
      ≤ (2 * (K : ℝ)) * (5 * (K : ℝ)) := by nlinarith
    _ = 10 * (K : ℝ) ^ 2 := by ring
    _ ≤ 10 * (11 / η) ^ 2 := by gcongr
    _ = 1210 / η ^ 2 := by ring
    _ ≤ 1500 / η ^ 2 := by gcongr; norm_num

/-- Normalized coefficient pair `(cos θ_j, sin θ_j * exp(i φ_m))` associated with net index
`(j, m) : CoeffNetType η`. -/
noncomputable def netCoeff (η : ℝ) (u : CoeffNetType η) : ℂ × ℂ :=
  let K : ℝ := (netGridN η : ℝ)
  let θ : ℝ := ((u.1 : ℕ) : ℝ) / K * (Real.pi / 2)
  let φ : ℝ := -Real.pi + ((u.2 : ℕ) : ℝ) / (4 * K) * (2 * Real.pi)
  ((Real.cos θ : ℂ), (Real.sin θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))

theorem netCoeff_norm_sq (η : ℝ) (u : CoeffNetType η) :
    ‖(netCoeff η u).1‖ ^ 2 + ‖(netCoeff η u).2‖ ^ 2 = 1 := by
  unfold netCoeff
  dsimp only
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq _

/-- Explicit `η`-net covering property (Section 3.1 of `arXiv:2601.04444`):
for every normalized `(α₀, α₁) ∈ ℂ²` and every pair of unit states `φ₀, φ₁ : QubitState k`,
there exists `u : CoeffNetType η` with
`d_F(glueState (netCoeff η u) φ₀ φ₁, glueState α₀ α₁ φ₀ φ₁) ≤ η`. -/
theorem netCoeff_covers {k : ℕ} {η : ℝ} (hη : 0 < η) {α₀ α₁ : ℂ}
    (hα : ‖α₀‖ ^ 2 + ‖α₁‖ ^ 2 = 1) {φ₀ φ₁ : QubitState k}
    (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    ∃ u : CoeffNetType η,
      pureFrobDist (glueState (netCoeff η u).1 (netCoeff η u).2 φ₀ φ₁)
        (glueState α₀ α₁ φ₀ φ₁) ≤ η := by
  set K : ℕ := netGridN η
  have hK1 : 1 ≤ K := netGridN_ge_one η
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge : 10 / η ≤ (K : ℝ) := netGridN_ge_ten_div η
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_le4 : Real.pi ≤ 4 := Real.pi_le_four
  set r₀ : ℝ := ‖α₀‖
  set r₁ : ℝ := ‖α₁‖
  have hr₀_nn : 0 ≤ r₀ := norm_nonneg _
  have hr₁_nn : 0 ≤ r₁ := norm_nonneg _
  have hr₀_le1 : r₀ ≤ 1 := by nlinarith [sq_nonneg r₁]
  set θ : ℝ := Real.arccos r₀
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg r₀
  have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr₀_nn
  have hcos_θ : Real.cos θ = r₀ := Real.cos_arccos (by linarith) hr₀_le1
  have hsin_θ : Real.sin θ = r₁ := by
    rw [Real.sin_arccos]
    have h1 : 1 - r₀ ^ 2 = r₁ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hr₁_nn]
  -- Choose global unit phase `ζ` making `ζ * α₀ = r₀`
  let ζ : ℂ := if α₀ = 0 then 1 else star α₀ / (r₀ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    split_ifs with h0
    · simp
    · have hr0_pos : 0 < r₀ := norm_pos_iff.mpr h0
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le]
      exact div_self hr0_pos.ne'
  have hζ_α₀ : ζ * α₀ = (r₀ : ℂ) := by
    dsimp only [ζ]
    split_ifs with h0
    · simp [h0, r₀]
    · have hr0_pos : 0 < r₀ := norm_pos_iff.mpr h0
      have hr0_c : (r₀ : ℂ) ≠ 0 := by exact_mod_cast hr0_pos.ne'
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      change ((r₀ : ℂ) ^ 2) / (r₀ : ℂ) = (r₀ : ℂ)
      field_simp [hr0_c]
  set w₁ : ℂ := ζ * α₁
  have hw₁_norm : ‖w₁‖ = r₁ := by rw [norm_mul, hζ_norm, one_mul]
  set φ : ℝ := Complex.arg w₁
  have hφ_lb : -Real.pi ≤ φ := (Complex.neg_pi_lt_arg w₁).le
  have hφ_ub : φ ≤ Real.pi := Complex.arg_le_pi w₁
  have hw₁_polar : w₁ = (r₁ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← hw₁_norm]
    exact (Complex.norm_mul_exp_arg_mul_I w₁).symm
  -- Quantize `θ ∈ [0, π/2]` to `j : Fin (K + 1)`
  set jNat : ℕ := Nat.floor (θ / (Real.pi / 2) * (K : ℝ))
  have hj_le : jNat ≤ K := by
    have hfrac : θ / (Real.pi / 2) ≤ 1 := (div_le_one (by positivity)).mpr hθ_le
    have hprod : θ / (Real.pi / 2) * (K : ℝ) ≤ (K : ℝ) := by nlinarith
    exact Nat.floor_le_of_le hprod
  let j : Fin (K + 1) := ⟨jNat, Nat.lt_succ_of_le hj_le⟩
  set θ_j : ℝ := (jNat : ℝ) / (K : ℝ) * (Real.pi / 2)
  have hθ_diff : |θ_j - θ| ≤ 2 / (K : ℝ) := by
    have hprod_nn : 0 ≤ θ / (Real.pi / 2) * (K : ℝ) := by positivity
    have hfl1 : (jNat : ℝ) ≤ θ / (Real.pi / 2) * (K : ℝ) := Nat.floor_le hprod_nn
    have hfl2 : θ / (Real.pi / 2) * (K : ℝ) < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : θ_j ≤ θ := by
      have hmul := mul_le_mul_of_nonneg_right hfl1 (by positivity : 0 ≤ (Real.pi / 2) / (K : ℝ))
      have hl : (jNat : ℝ) * ((Real.pi / 2) / (K : ℝ)) = θ_j := by dsimp only [θ_j]; ring
      have hr : θ / (Real.pi / 2) * (K : ℝ) * ((Real.pi / 2) / (K : ℝ)) = θ := by
        field_simp [hK_pos.ne', hpi_pos.ne']
      linarith
    have h2 : θ - θ_j ≤ (Real.pi / 2) / (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hfl2.le (by positivity : 0 ≤ (Real.pi / 2) / (K : ℝ))
      have hl : θ / (Real.pi / 2) * (K : ℝ) * ((Real.pi / 2) / (K : ℝ)) = θ := by
        field_simp [hK_pos.ne', hpi_pos.ne']
      have hr : ((jNat : ℝ) + 1) * ((Real.pi / 2) / (K : ℝ)) = θ_j + (Real.pi / 2) / (K : ℝ) := by
        dsimp only [θ_j]; ring
      linarith
    have hpi2 : (Real.pi / 2) / (K : ℝ) ≤ 2 / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hK_pos.le
    rw [abs_le]
    constructor <;> linarith
  -- Quantize `φ ∈ [-π, π]` to `m : Fin (4 * K + 1)`
  set mNat : ℕ := Nat.floor ((φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)))
  have hm_le : mNat ≤ 4 * K := by
    have hfrac : (φ + Real.pi) / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hprod : (φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)) ≤ ((4 * K : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact Nat.floor_le_of_le hprod
  let m : Fin (4 * K + 1) := ⟨mNat, Nat.lt_succ_of_le hm_le⟩
  set φ_m : ℝ := -Real.pi + (mNat : ℝ) / (4 * (K : ℝ)) * (2 * Real.pi)
  have hφ_diff : |φ_m - φ| ≤ 2 / (K : ℝ) := by
    have hprod_nn : 0 ≤ (φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)) := by
      have : 0 ≤ φ + Real.pi := by linarith
      positivity
    have hfl1 : (mNat : ℝ) ≤ (φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)) := Nat.floor_le hprod_nn
    have hfl2 : (φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)) < (mNat : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hstep_pos : 0 ≤ (2 * Real.pi) / (4 * (K : ℝ)) := by positivity
    have h1 : φ_m ≤ φ := by
      have hmul := mul_le_mul_of_nonneg_right hfl1 hstep_pos
      have hl : (mNat : ℝ) * ((2 * Real.pi) / (4 * (K : ℝ))) = φ_m + Real.pi := by
        dsimp only [φ_m]; ring
      have hr : (φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)) *
          ((2 * Real.pi) / (4 * (K : ℝ))) = φ + Real.pi := by
        field_simp [hK_pos.ne', hpi_pos.ne']
      linarith
    have h2 : φ - φ_m ≤ (2 * Real.pi) / (4 * (K : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hfl2.le hstep_pos
      have hl : (φ + Real.pi) / (2 * Real.pi) * (4 * (K : ℝ)) *
          ((2 * Real.pi) / (4 * (K : ℝ))) = φ + Real.pi := by
        field_simp [hK_pos.ne', hpi_pos.ne']
      have hr : ((mNat : ℝ) + 1) * ((2 * Real.pi) / (4 * (K : ℝ))) =
          φ_m + Real.pi + (2 * Real.pi) / (4 * (K : ℝ)) := by
        dsimp only [φ_m]; ring
      linarith
    have hpi2 : (2 * Real.pi) / (4 * (K : ℝ)) ≤ 2 / (K : ℝ) := by
      have heq : (2 * Real.pi) / (4 * (K : ℝ)) = (Real.pi / 2) / (K : ℝ) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
    rw [abs_le]
    constructor <;> linarith
  -- Bound the coordinate distances
  refine ⟨(j, m), ?_⟩
  have h_cos_err : ‖(netCoeff η (j, m)).1 - ζ * α₀‖ ≤ 2 / (K : ℝ) := by
    rw [hζ_α₀, ← hcos_θ]
    change ‖((Real.cos θ_j : ℝ) : ℂ) - ((Real.cos θ : ℝ) : ℂ)‖ ≤ 2 / (K : ℝ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_cos_sub_cos_le θ_j θ).trans hθ_diff
  have h_sin_err : ‖(netCoeff η (j, m)).2 - ζ * α₁‖ ≤ 6 / (K : ℝ) := by
    change ‖(Real.sin θ_j : ℂ) * Complex.exp ((φ_m : ℂ) * Complex.I) - w₁‖ ≤ 6 / (K : ℝ)
    rw [hw₁_polar, ← hsin_θ]
    have h_split :
        (Real.sin θ_j : ℂ) * Complex.exp ((φ_m : ℂ) * Complex.I) -
          (Real.sin θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
        ((Real.sin θ_j : ℂ) - (Real.sin θ : ℂ)) * Complex.exp ((φ_m : ℂ) * Complex.I) +
          (Real.sin θ : ℂ) * (Complex.exp ((φ_m : ℂ) * Complex.I) -
            Complex.exp ((φ : ℂ) * Complex.I)) := by ring
    rw [h_split]
    have h_t1 : ‖((Real.sin θ_j : ℂ) - (Real.sin θ : ℂ)) *
        Complex.exp ((φ_m : ℂ) * Complex.I)‖ ≤ 2 / (K : ℝ) := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact (Real.abs_sin_sub_sin_le θ_j θ).trans hθ_diff
    have h_exp : ‖Complex.exp ((φ_m : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
        4 / (K : ℝ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      have hre : ((Complex.cos (φ_m : ℂ) + Complex.sin (φ_m : ℂ) * Complex.I) -
          (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I)) =
          ((Real.cos φ_m - Real.cos φ : ℝ) : ℂ) +
            ((Real.sin φ_m - Real.sin φ : ℝ) : ℂ) * Complex.I := by
        simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [hre]
      calc ‖((Real.cos φ_m - Real.cos φ : ℝ) : ℂ) +
              ((Real.sin φ_m - Real.sin φ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((Real.cos φ_m - Real.cos φ : ℝ) : ℂ)‖ +
              ‖((Real.sin φ_m - Real.sin φ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |Real.cos φ_m - Real.cos φ| + |Real.sin φ_m - Real.sin φ| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |φ_m - φ| + |φ_m - φ| :=
              add_le_add (Real.abs_cos_sub_cos_le φ_m φ) (Real.abs_sin_sub_sin_le φ_m φ)
        _ ≤ 2 / (K : ℝ) + 2 / (K : ℝ) := add_le_add hφ_diff hφ_diff
        _ = 4 / (K : ℝ) := by ring
    have h_t2 : ‖(Real.sin θ : ℂ) * (Complex.exp ((φ_m : ℂ) * Complex.I) -
        Complex.exp ((φ : ℂ) * Complex.I))‖ ≤ 4 / (K : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |Real.sin θ| * ‖Complex.exp ((φ_m : ℂ) * Complex.I) -
              Complex.exp ((φ : ℂ) * Complex.I)‖
          ≤ 1 * (4 / (K : ℝ)) :=
            mul_le_mul (Real.abs_sin_le_one θ) h_exp (norm_nonneg _) zero_le_one
        _ = 4 / (K : ℝ) := one_mul _
    calc ‖((Real.sin θ_j : ℂ) - (Real.sin θ : ℂ)) * Complex.exp ((φ_m : ℂ) * Complex.I) +
            (Real.sin θ : ℂ) * (Complex.exp ((φ_m : ℂ) * Complex.I) -
              Complex.exp ((φ : ℂ) * Complex.I))‖
        ≤ 2 / (K : ℝ) + 4 / (K : ℝ) := (norm_add_le _ _).trans (add_le_add h_t1 h_t2)
      _ = 6 / (K : ℝ) := by ring
  -- Convert state difference to `pureFrobDist` via global phase invariance
  have hnorm_net : ‖glueState (netCoeff η (j, m)).1 (netCoeff η (j, m)).2 φ₀ φ₁‖ = 1 :=
    norm_glueState (netCoeff_norm_sq η (j, m)) hφ₀ hφ₁
  have hnorm_orig : ‖glueState α₀ α₁ φ₀ φ₁‖ = 1 := norm_glueState hα hφ₀ hφ₁
  have hnorm_rot : ‖ζ • glueState α₀ α₁ φ₀ φ₁‖ = 1 := by
    rw [norm_smul, hζ_norm, hnorm_orig, one_mul]
  have hphase : pureFrobDist (glueState (netCoeff η (j, m)).1 (netCoeff η (j, m)).2 φ₀ φ₁)
      (glueState α₀ α₁ φ₀ φ₁) =
      pureFrobDist (glueState (netCoeff η (j, m)).1 (netCoeff η (j, m)).2 φ₀ φ₁)
        (ζ • glueState α₀ α₁ φ₀ φ₁) :=
    (pureFrobDist_smul_right hζ_norm _ _).symm
  rw [hphase]
  refine (pureFrobDist_le_sqrt_two_mul_norm_sub hnorm_net hnorm_rot).trans ?_
  have hdiff_sq :
      ‖glueState (netCoeff η (j, m)).1 (netCoeff η (j, m)).2 φ₀ φ₁ -
        ζ • glueState α₀ α₁ φ₀ φ₁‖ ^ 2 ≤ η ^ 2 / 2 := by
    rw [glueState_smul, glueState_sub_norm_sq _ _ _ _ hφ₀ hφ₁]
    have hsq1 : ‖(netCoeff η (j, m)).1 - ζ * α₀‖ ^ 2 ≤ (2 / (K : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h_cos_err 2
    have hsq2 : ‖(netCoeff η (j, m)).2 - ζ * α₁‖ ^ 2 ≤ (6 / (K : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h_sin_err 2
    have hK_inv : 1 / (K : ℝ) ≤ η / 10 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num)]
      have := (div_le_iff₀ hη).mp hK_ge
      linarith
    have h40 : (2 / (K : ℝ)) ^ 2 + (6 / (K : ℝ)) ^ 2 = 40 * (1 / (K : ℝ)) ^ 2 := by ring
    have hsqK : (1 / (K : ℝ)) ^ 2 ≤ (η / 10) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hK_inv 2
    nlinarith [sq_nonneg η]
  have hnorm_le :
      ‖glueState (netCoeff η (j, m)).1 (netCoeff η (j, m)).2 φ₀ φ₁ -
        ζ • glueState α₀ α₁ φ₀ φ₁‖ ≤ Real.sqrt (η ^ 2 / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hdiff_sq
  calc Real.sqrt 2 * ‖glueState (netCoeff η (j, m)).1 (netCoeff η (j, m)).2 φ₀ φ₁ -
          ζ • glueState α₀ α₁ φ₀ φ₁‖
      ≤ Real.sqrt 2 * Real.sqrt (η ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * (η ^ 2 / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (η ^ 2) := by ring_nf
    _ = η := Real.sqrt_sq hη.le

end BlochNet

section FindCoeffs

/-- Deterministic argmin selection over a nonempty finite index type `ι` minimizing
`score : ι → ℝ`. -/
noncomputable def argminFin {ι : Type*} [Fintype ι] [Nonempty ι] (score : ι → ℝ) : ι :=
  Classical.choose (Finset.exists_min_image Finset.univ score Finset.univ_nonempty)

theorem argminFin_le {ι : Type*} [Fintype ι] [Nonempty ι] (score : ι → ℝ) (u : ι) :
    score (argminFin score) ≤ score u :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ score Finset.univ_nonempty)).2 u (Finset.mem_univ u)

/-- Classical post-processing of `Find-Coeffs` (Lemma `lem:find coeffs`):
given `(seed, Ps, xs)` from nonadaptive Pauli measurements on `|ψ_x⟩` and classically simulated
outcomes `ys u` for each net candidate `u : CoeffNetType (√epsStar / 3)`, pick the net point
minimizing the Frobenius distance estimate `S.estimate seed Ps xs (ys u)`. -/
@[expose] noncomputable def findCoeffsSelect {k M : ℕ} (epsStar : ℝ)
    (S : TwoStateNonadaptivePauliScheme (k + 1) M)
    (seed : S.Seed) (Ps : Fin M → PauliObs (k + 1)) (xs : Fin M → Bool)
    (ys : CoeffNetType (Real.sqrt epsStar / 3) → (Fin M → Bool)) : ℂ × ℂ :=
  let _ : Nonempty (CoeffNetType (Real.sqrt epsStar / 3)) :=
    ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
  netCoeff (Real.sqrt epsStar / 3)
    (argminFin (fun u : CoeffNetType (Real.sqrt epsStar / 3) ↦ S.estimate seed Ps xs (ys u)))

theorem findCoeffsSelect_eq_netCoeff {k M : ℕ} (epsStar : ℝ)
    (S : TwoStateNonadaptivePauliScheme (k + 1) M)
    (seed : S.Seed) (Ps : Fin M → PauliObs (k + 1)) (xs : Fin M → Bool)
    (ys : CoeffNetType (Real.sqrt epsStar / 3) → (Fin M → Bool)) :
    findCoeffsSelect epsStar S seed Ps xs ys =
      let _ : Nonempty (CoeffNetType (Real.sqrt epsStar / 3)) :=
        ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
      netCoeff (Real.sqrt epsStar / 3)
        (argminFin (fun u : CoeffNetType (Real.sqrt epsStar / 3) ↦
          S.estimate seed Ps xs (ys u))) := by
  rfl

theorem findCoeffsSelect_norm_sq {k M : ℕ} (epsStar : ℝ)
    (S : TwoStateNonadaptivePauliScheme (k + 1) M)
    (seed : S.Seed) (Ps : Fin M → PauliObs (k + 1)) (xs : Fin M → Bool)
    (ys : CoeffNetType (Real.sqrt epsStar / 3) → (Fin M → Bool)) :
    ‖(findCoeffsSelect epsStar S seed Ps xs ys).1‖ ^ 2 +
      ‖(findCoeffsSelect epsStar S seed Ps xs ys).2‖ ^ 2 = 1 :=
  netCoeff_norm_sq _ _

/-- Candidate density matrix family `u ↦ |φ(u)⟩⟨φ(u)|` over the Bloch-sphere net for child
estimates `φ₀, φ₁ : QubitState k`. -/
noncomputable def gluingCandidates {k : ℕ} (epsStar : ℝ) (φ₀ φ₁ : QubitState k) :
    CoeffNetType (Real.sqrt epsStar / 3) → QubitMatrix (k + 1) :=
  fun u ↦ pureState (glueState (netCoeff (Real.sqrt epsStar / 3) u).1
    (netCoeff (Real.sqrt epsStar / 3) u).2 φ₀ φ₁)

theorem gluingCandidates_isDensityMatrix {k : ℕ} (epsStar : ℝ) {φ₀ φ₁ : QubitState k}
    (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (u : CoeffNetType (Real.sqrt epsStar / 3)) :
    IsDensityMatrix (gluingCandidates epsStar φ₀ φ₁ u) :=
  isDensityMatrix_pureState (norm_glueState (netCoeff_norm_sq _ u) hφ₀ hφ₁)

/-- Core deterministic accuracy guarantee for `findCoeffsSelect`:
if all net Frobenius estimates are simultaneously within `√epsStar / 3`, `epsStar ≤ 0.1 * eps_x`,
and child estimates satisfy `d_F(|φ_b⟩, |ψ_b⟩) ≤ (k + 1) √eps_{xb}`, then the selected coefficients
achieve `d_F(glueState α̂₀ α̂₁ φ₀ φ₁, |ψ⟩) ≤ (k + 2) √eps_x`. -/
theorem findCoeffsSelect_accurate {k M : ℕ} {epsStar epsX eps0 eps1 w₀ w₁ : ℝ}
    (hepsStar : 0 < epsStar) (heps0 : 0 ≤ eps0) (heps1 : 0 ≤ eps1)
    (hle : epsStar ≤ (1 / 10 : ℝ) * epsX)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1)
    (hweighted : w₀ * eps0 + w₁ * eps1 ≤ epsX)
    {ψ₀ ψ₁ φ₀ φ₁ : QubitState k}
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (hdist0 : pureFrobDist φ₀ ψ₀ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt eps0)
    (hdist1 : pureFrobDist φ₁ ψ₁ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt eps1)
    (S : TwoStateNonadaptivePauliScheme (k + 1) M)
    (seed : S.Seed) (Ps : Fin M → PauliObs (k + 1)) (xs : Fin M → Bool)
    (ys : CoeffNetType (Real.sqrt epsStar / 3) → (Fin M → Bool))
    (hgood : ∀ u : CoeffNetType (Real.sqrt epsStar / 3),
      |S.estimate seed Ps xs (ys u) -
        ‖pureState (glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁) -
          gluingCandidates epsStar φ₀ φ₁ u‖| ≤ Real.sqrt epsStar / 3) :
    pureFrobDist
      (glueState (findCoeffsSelect epsStar S seed Ps xs ys).1
        (findCoeffsSelect epsStar S seed Ps xs ys).2 φ₀ φ₁)
      (glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁) ≤
      ((k + 2 : ℕ) : ℝ) * Real.sqrt epsX := by
  set ψ := glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁
  let η : ℝ := Real.sqrt epsStar / 3
  have hη_pos : 0 < η := by positivity
  have hepsX : 0 ≤ epsX := by linarith
  have ha0 : pureFrobDist φ₀ ψ₀ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * eps0 := by
    have h1 : pureFrobDist φ₀ ψ₀ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * Real.sqrt eps0) ^ 2 :=
      pow_le_pow_left₀ (pureFrobDist_nonneg _ _) hdist0 2
    rw [mul_pow, Real.sq_sqrt heps0] at h1
    exact h1
  have ha1 : pureFrobDist φ₁ ψ₁ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * eps1 := by
    have h1 : pureFrobDist φ₁ ψ₁ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * Real.sqrt eps1) ^ 2 :=
      pow_le_pow_left₀ (pureFrobDist_nonneg _ _) hdist1 2
    rw [mul_pow, Real.sq_sqrt heps1] at h1
    exact h1
  rcases exists_optimal_gluing_coeffs hψ₀ hψ₁ hφ₀ hφ₁ hw₀ hw₁ hw_sum ha0 ha1 with
    ⟨α₀, α₁, hα, hopt⟩
  have hopt_le : pureFrobDist (glueState α₀ α₁ φ₀ φ₁) ψ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt epsX := by
    refine hopt.trans ?_
    have hsum_le :
        w₀ * (((k + 1 : ℕ) : ℝ) ^ 2 * eps0) + w₁ * (((k + 1 : ℕ) : ℝ) ^ 2 * eps1) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 * epsX := by
      have hfac :
          w₀ * (((k + 1 : ℕ) : ℝ) ^ 2 * eps0) + w₁ * (((k + 1 : ℕ) : ℝ) ^ 2 * eps1) =
            ((k + 1 : ℕ) : ℝ) ^ 2 * (w₀ * eps0 + w₁ * eps1) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hweighted (sq_nonneg _)
    calc Real.sqrt (w₀ * (((k + 1 : ℕ) : ℝ) ^ 2 * eps0) +
            w₁ * (((k + 1 : ℕ) : ℝ) ^ 2 * eps1))
        ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 * epsX) := Real.sqrt_le_sqrt hsum_le
      _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt epsX := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rcases netCoeff_covers hη_pos hα hφ₀ hφ₁ with ⟨uBar, huBar⟩
  have h_dist_eq : ∀ u : CoeffNetType η,
      ‖pureState ψ - gluingCandidates epsStar φ₀ φ₁ u‖ =
        pureFrobDist (glueState (netCoeff η u).1 (netCoeff η u).2 φ₀ φ₁) ψ := by
    intro u
    unfold gluingCandidates
    rw [norm_pureState_sub_pureState, pureFrobDist_symm]
  have huBar_dist :
      pureFrobDist (glueState (netCoeff η uBar).1 (netCoeff η uBar).2 φ₀ φ₁) ψ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt epsX + η := by
    have htri := pureFrobDist_triangle
      (glueState (netCoeff η uBar).1 (netCoeff η uBar).2 φ₀ φ₁) (glueState α₀ α₁ φ₀ φ₁) ψ
    linarith
  have _ : Nonempty (CoeffNetType η) := ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
  set uHat : CoeffNetType η :=
    argminFin (fun u : CoeffNetType η ↦ S.estimate seed Ps xs (ys u))
  have hmin : S.estimate seed Ps xs (ys uHat) ≤ S.estimate seed Ps xs (ys uBar) := by
    dsimp only [uHat]
    exact argminFin_le (fun u : CoeffNetType η ↦ S.estimate seed Ps xs (ys u)) uBar
  have h_err_hat := abs_le.mp (hgood uHat)
  have h_err_bar := abs_le.mp (hgood uBar)
  rw [h_dist_eq uHat] at h_err_hat
  rw [h_dist_eq uBar] at h_err_bar
  have hsqrt_le : Real.sqrt epsStar ≤ Real.sqrt epsX := Real.sqrt_le_sqrt (by linarith)
  have hfinal :
      pureFrobDist (glueState (netCoeff η uHat).1 (netCoeff η uHat).2 φ₀ φ₁) ψ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt epsX + 3 * η := by
    dsimp only [η] at huBar_dist ⊢
    linarith
  have h3η : 3 * η = Real.sqrt epsStar := by dsimp only [η]; ring
  have hk_cast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hk_cast]
  change pureFrobDist (glueState (netCoeff η uHat).1 (netCoeff η uHat).2 φ₀ φ₁) ψ ≤ _
  linarith

/-- Nonadaptive Pauli scheme construction for `Find-Coeffs` (Lemma `lem:find coeffs`):
given `k : ℕ`, `epsStar ∈ (0, 1]`, and `δ ∈ (0, 1]`, returns a fixed two-state nonadaptive Pauli
scheme `S` on `k + 1` qubits (independent of the unknown state and child estimates) with query
count `Õ(2^{k+1} log(1/δ) / epsStar)` and per-net-point failure bound `≤ δ / |CoeffNetType η|`. -/
theorem exists_findCoeffsScheme :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (epsStar δ : ℝ), 0 < epsStar → epsStar ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ (M : ℕ) (S : TwoStateNonadaptivePauliScheme (k + 1) M),
          (M : ℝ) ≤ C * (2 ^ (k + 1) : ℝ) *
            (Real.log (2 + 12 * (2 ^ (k + 1) : ℝ) / epsStar)) ^ 8 *
            Real.log (2 / δ) / epsStar ∧
          S.EstimatesFrobenius (Real.sqrt epsStar / 3)
            (δ / (Fintype.card (CoeffNetType (Real.sqrt epsStar / 3)) : ℝ)) := by
  rcases frobenius_distance_estimation with ⟨C₀, hC₀, hFrob⟩
  refine ⟨1000 * C₀, by positivity, fun k epsStar δ heps0 heps1 hδ0 hδ1 ↦ ?_⟩
  set d : ℝ := (2 ^ (k + 1) : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ d := by
    dsimp only [d]; exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)
  have hd_pos : 0 < d := by positivity
  set η : ℝ := Real.sqrt epsStar / 3
  have hη0 : 0 < η := by positivity
  have hη_le_third : η ≤ 1 / 3 := by
    have hsq1 : Real.sqrt epsStar ≤ 1 := by
      calc Real.sqrt epsStar ≤ Real.sqrt 1 := Real.sqrt_le_sqrt heps1
        _ = 1 := Real.sqrt_one
    dsimp only [η]; linarith
  have hη1 : η ≤ 1 := by linarith
  set cardN : ℕ := Fintype.card (CoeffNetType η)
  have hcard_ge1 : (1 : ℝ) ≤ (cardN : ℝ) := by exact_mod_cast card_coeffNetType_pos η
  have hcard_pos : (0 : ℝ) < (cardN : ℝ) := by linarith
  have hcard_le : (cardN : ℝ) ≤ 13500 / epsStar := by
    have h1 := card_coeffNetType_le hη0 hη1
    have hη_sq : η ^ 2 = epsStar / 9 := by
      dsimp only [η]; rw [div_pow, Real.sq_sqrt heps0.le]; norm_num
    rw [hη_sq] at h1
    calc (cardN : ℝ) ≤ 1500 / (epsStar / 9) := h1
      _ = 13500 / epsStar := by field_simp [heps0.ne']; ring
  set δ' : ℝ := δ / (cardN : ℝ)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := (div_le_one hcard_pos).mpr (hδ1.trans hcard_ge1)
  rcases hFrob (k + 1) η δ' hη0 hδ'0 hδ'1 with ⟨M, S, hM_le, hS_est⟩
  refine ⟨M, S, ?_, ?_⟩
  · set Lbig : ℝ := Real.log (2 + 12 * d / epsStar)
    set Lδ : ℝ := Real.log (2 / δ)
    have hLbig_ge : (1 / 2 : ℝ) ≤ Lbig := by
      have h2 : (2 : ℝ) ≤ 2 + 12 * d / epsStar := by
        linarith [show (0 : ℝ) < 12 * d / epsStar by positivity]
      have hlog2 := Real.log_le_log (by norm_num) h2
      linarith [Real.log_two_gt_d9]
    have hLδ_ge : (1 / 2 : ℝ) ≤ Lδ := by
      have h2 : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have hlog2 := Real.log_le_log (by norm_num) h2
      linarith [Real.log_two_gt_d9]
    have hlog1 : Real.log (2 + 4 * d / η) ≤ Lbig := by
      apply Real.log_le_log (by positivity)
      have hsqrt_ge : epsStar ≤ Real.sqrt epsStar := by
        have h1 : epsStar ^ 2 ≤ epsStar := by nlinarith
        calc epsStar = Real.sqrt (epsStar ^ 2) := (Real.sqrt_sq heps0.le).symm
          _ ≤ Real.sqrt epsStar := Real.sqrt_le_sqrt h1
      have hdiv : 4 * d / η ≤ 12 * d / epsStar := by
        dsimp only [η]
        have heq : 4 * d / (Real.sqrt epsStar / 3) = 12 * d / Real.sqrt epsStar := by
          field_simp [heps0.ne']; ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) heps0 hsqrt_ge
      linarith
    have hlog1_nn : 0 ≤ Real.log (2 + 4 * d / η) := by
      apply Real.log_nonneg
      linarith [show (0 : ℝ) < 4 * d / η by positivity]
    have hlog2 : Real.log (2 / δ') ≤ 100 * Lbig * Lδ := by
      have hrew : 2 / δ' = (cardN : ℝ) * (2 / δ) := by
        dsimp only [δ']; field_simp [hδ0.ne', hcard_pos.ne']
      rw [hrew, Real.log_mul hcard_pos.ne' (by positivity)]
      have hlog_card : Real.log (cardN : ℝ) ≤ 15 * Lbig := by
        have h1 : Real.log (cardN : ℝ) ≤ Real.log (13500 / epsStar) :=
          Real.log_le_log hcard_pos hcard_le
        have h2 : 13500 / epsStar = 13500 * (1 / epsStar) := by ring
        rw [h2, Real.log_mul (by norm_num) (by positivity)] at h1
        have hlog13500 : Real.log (13500 : ℝ) ≤ 14 * Lbig := by
          have hpow : (13500 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
          have h3 := Real.log_le_log (by norm_num) hpow
          rw [Real.log_pow] at h3
          push_cast at h3
          have hlog2_le : Real.log 2 ≤ Lbig := by
            apply Real.log_le_log (by norm_num)
            linarith [show (0 : ℝ) < 12 * d / epsStar by positivity]
          nlinarith
        have hlog_inv : Real.log (1 / epsStar) ≤ Lbig := by
          apply Real.log_le_log (by positivity)
          have h12 : 1 / epsStar ≤ 12 * d / epsStar := by
            apply div_le_div_of_nonneg_right _ heps0.le
            linarith
          linarith
        linarith
      nlinarith
    have hη_sq : η ^ 2 = epsStar / 9 := by
      dsimp only [η]; rw [div_pow, Real.sq_sqrt heps0.le]; norm_num
    have hlogδ'_nn : 0 ≤ Real.log (2 / δ') :=
      Real.log_nonneg (by rw [one_le_div hδ'0]; linarith)
    have hstep1 : (M : ℝ) ≤ C₀ * d * Lbig ^ 7 * (100 * Lbig * Lδ) / (epsStar / 9) := by
      refine hM_le.trans ?_
      rw [hη_sq]
      gcongr
    have heq_rhs : C₀ * d * Lbig ^ 7 * (100 * Lbig * Lδ) / (epsStar / 9) =
        900 * C₀ * d * Lbig ^ 8 * Lδ / epsStar := by
      field_simp [heps0.ne']
      ring
    rw [heq_rhs] at hstep1
    have hLbig_nn : 0 ≤ Lbig := by linarith
    have hLδ_nn : 0 ≤ Lδ := by linarith
    calc (M : ℝ) ≤ 900 * C₀ * d * Lbig ^ 8 * Lδ / epsStar := hstep1
      _ ≤ 1000 * C₀ * d * Lbig ^ 8 * Lδ / epsStar := by gcongr; norm_num
  · intro ρ σ hρ hσ
    have hfail := hS_est ρ σ hρ hσ
    refine hfail.trans ?_
    have hratio : η / d ≤ 1 := (div_le_one hd_pos).mpr (hη1.trans hd_ge1)
    have hpow10 : (η / d) ^ 10 ≤ 1 := by
      calc (η / d) ^ 10 ≤ (1 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) hratio 10
        _ = 1 := one_pow 10
    have hmul : (η / d) ^ 10 * δ' ≤ 1 * δ' := mul_le_mul_of_nonneg_right hpow10 hδ'0.le
    simpa [δ'] using hmul

/-- Lemma `lem:find coeffs` (Algorithmic Gluing, Section 3.1 of `arXiv:2601.04444`):
For every `k : ℕ`, `epsStar ∈ (0, 1]`, and `δ ∈ (0, 1]`, there exists a fixed nonadaptive Pauli
observable scheme `S` on `k + 1` qubits making `Õ(2^{k+1} log(1/δ) / epsStar)` measurements
(independent of the target state and child estimates) such that for any state
`|ψ⟩ = √w₀ |0⟩⊗|ψ₀⟩ + √w₁ |1⟩⊗|ψ₁⟩` and child estimates `|φ₀⟩, |φ₁⟩` satisfying
`d_F(|φ_b⟩, |ψ_b⟩) ≤ (k + 1) √eps_b` with `w₀ eps₀ + w₁ eps₁ ≤ eps_x` and `epsStar ≤ 0.1 * eps_x`,
measuring `|ψ⟩` ONCE with `S` and classically simulating the Bloch-sphere net outputs normalized
coefficients `(α̂₀, α̂₁)` satisfying `d_F(α̂₀ |0⟩⊗|φ₀⟩ + α̂₁ |1⟩⊗|φ₁⟩, |ψ⟩) ≤ (k + 2) √eps_x` with
failure probability at most `δ`. -/
theorem findCoeffs_correct :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (epsStar δ : ℝ), 0 < epsStar → epsStar ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ (M : ℕ) (S : TwoStateNonadaptivePauliScheme (k + 1) M),
          (M : ℝ) ≤ C * (2 ^ (k + 1) : ℝ) *
            (Real.log (2 + 12 * (2 ^ (k + 1) : ℝ) / epsStar)) ^ 8 *
            Real.log (2 / δ) / epsStar ∧
          ∀ {epsX eps0 eps1 w₀ w₁ : ℝ},
            0 ≤ eps0 → 0 ≤ eps1 → epsStar ≤ (1 / 10 : ℝ) * epsX →
            (hw₀ : 0 ≤ w₀) → (hw₁ : 0 ≤ w₁) → (hw_sum : w₀ + w₁ = 1) →
            w₀ * eps0 + w₁ * eps1 ≤ epsX →
            ∀ {ψ₀ ψ₁ φ₀ φ₁ : QubitState k}
              (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1),
              pureFrobDist φ₀ ψ₀ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt eps0 →
              pureFrobDist φ₁ ψ₁ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt eps1 →
              let ψ := glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁
              have hψ : ‖ψ‖ = 1 := norm_glueState (by
                simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                  Real.sq_sqrt hw₀, Real.sq_sqrt hw₁, hw_sum]) hψ₀ hψ₁
              ((S.classicalMultiOutcomeDist (pureState ψ) (isDensityMatrix_pureState hψ)
                (gluingCandidates epsStar φ₀ φ₁)
                (gluingCandidates_isDensityMatrix epsStar hφ₀ hφ₁)).toOuterMeasure
                {w | ((k + 2 : ℕ) : ℝ) * Real.sqrt epsX <
                  pureFrobDist
                    (glueState (findCoeffsSelect epsStar S w.1.1.1 w.1.1.2 w.1.2 w.2).1
                      (findCoeffsSelect epsStar S w.1.1.1 w.1.1.2 w.1.2 w.2).2 φ₀ φ₁)
                    ψ}).toReal ≤ δ := by
  rcases exists_findCoeffsScheme with ⟨C, hC, hSch⟩
  refine ⟨C, hC, fun k epsStar δ heps0 heps1 hδ0 hδ1 ↦ ?_⟩
  rcases hSch k epsStar δ heps0 heps1 hδ0 hδ1 with ⟨M, S, hM_le, hS_est⟩
  refine ⟨M, S, hM_le, ?_⟩
  intro epsX eps0 eps1 w₀ w₁ heps0_nn heps1_nn hle hw₀ hw₁ hw_sum hweighted
    ψ₀ ψ₁ φ₀ φ₁ hψ₀ hψ₁ hφ₀ hφ₁ hdist0 hdist1
  dsimp only
  set ψ := glueState ((Real.sqrt w₀ : ℝ) : ℂ) ((Real.sqrt w₁ : ℝ) : ℂ) ψ₀ ψ₁
  have hψ : ‖ψ‖ = 1 := norm_glueState (by
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hw₀, Real.sq_sqrt hw₁, hw_sum]) hψ₀ hψ₁
  set p := S.classicalMultiOutcomeDist (pureState ψ) (isDensityMatrix_pureState hψ)
    (gluingCandidates epsStar φ₀ φ₁) (gluingCandidates_isDensityMatrix epsStar hφ₀ hφ₁)
  have hsub :
      {w : (((S.Seed × (Fin M → PauliObs (k + 1))) × (Fin M → Bool)) ×
            (CoeffNetType (Real.sqrt epsStar / 3) → (Fin M → Bool))) |
        ((k + 2 : ℕ) : ℝ) * Real.sqrt epsX <
        pureFrobDist
          (glueState (findCoeffsSelect epsStar S w.1.1.1 w.1.1.2 w.1.2 w.2).1
            (findCoeffsSelect epsStar S w.1.1.1 w.1.1.2 w.1.2 w.2).2 φ₀ φ₁) ψ} ⊆
      {w : (((S.Seed × (Fin M → PauliObs (k + 1))) × (Fin M → Bool)) ×
            (CoeffNetType (Real.sqrt epsStar / 3) → (Fin M → Bool))) |
        ∃ u : CoeffNetType (Real.sqrt epsStar / 3),
        Real.sqrt epsStar / 3 <
          |S.estimate w.1.1.1 w.1.1.2 w.1.2 (w.2 u) -
            ‖pureState ψ - gluingCandidates epsStar φ₀ φ₁ u‖|} := by
    intro w hw
    by_contra hnot
    rw [Set.mem_ofPred_eq] at hnot
    push Not at hnot
    simp only [Set.mem_ofPred_eq] at hw
    have hacc := findCoeffsSelect_accurate heps0 heps0_nn heps1_nn hle hw₀ hw₁ hw_sum
      hweighted hψ₀ hψ₁ hφ₀ hφ₁ hdist0 hdist1 S w.1.1.1 w.1.1.2 w.1.2 w.2 hnot
    linarith
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top p _)
    (toOuterMeasure_ne_top p _)).mpr (p.toOuterMeasure.mono hsub)
  have hsim := frobenius_classical_sigma_simultaneous S hS_est
    (pureState ψ) (isDensityMatrix_pureState hψ)
    (gluingCandidates epsStar φ₀ φ₁) (gluingCandidates_isDensityMatrix epsStar hφ₀ hφ₁)
  have hcard_pos : (0 : ℝ) < (Fintype.card (CoeffNetType (Real.sqrt epsStar / 3)) : ℝ) := by
    exact_mod_cast (by have := card_coeffNetType_pos (Real.sqrt epsStar / 3); omega :
      0 < Fintype.card (CoeffNetType (Real.sqrt epsStar / 3)))
  have hcancel :
      (Fintype.card (CoeffNetType (Real.sqrt epsStar / 3)) : ℝ) *
        (δ / (Fintype.card (CoeffNetType (Real.sqrt epsStar / 3)) : ℝ)) = δ :=
    mul_div_cancel₀ δ hcard_pos.ne'
  rw [hcancel] at hsim
  exact hmono.trans hsim

end FindCoeffs

end Papers.arxiv_2601_04444

