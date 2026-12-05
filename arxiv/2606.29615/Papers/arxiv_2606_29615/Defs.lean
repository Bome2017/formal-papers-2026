module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia de la Cerda, "A Characterization of
   the Cumulants as Continuous Moment-Based Statistics", arXiv:2606.29615,
   https://arxiv.org/abs/2606.29615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogarithmicBell
public import PaperLib.Probability.Moments.TruncatedHamburger
public import Mathlib.Probability.Moments.Basic

/-!
# Shared Definitions and Basic API for Continuous Moment-Based Statistics

This module defines the shared objects used across the formalization of Sofia de la Cerda's
characterization of the cumulants (`arXiv:2606.29615`) on canonical `Mathlib` and `PaperLib`
carriers (`ProbabilityTheory.moment`, `MeasureTheory.MemLp`, `Combinatorics.logarithmicBellPoly`,
`Combinatorics.hurwitzProd`, and `PowerSeries.binomialProdSeries`):

## Main declarations

- `Papers.arxiv_2606_29615.extendSeq`: zero-padded `1`-indexed extension `ℕ → ℝ` of a tuple
  `Fin n → ℝ`.
- `Papers.arxiv_2606_29615.momentTuple`: the truncated raw moment vector
  $(\mathbb{E}[X], \dots, \mathbb{E}[X^n]) \in \mathbb{R}^n$.
- `Papers.arxiv_2606_29615.momentSet`: the set $\Omega_n \subseteq \mathbb{R}^n$ of moment
  vectors of $L^n$ random variables on `(Ω, P)`.
- `Papers.arxiv_2606_29615.factorialTuple`: the factorial moment vector $(1!, \dots, n!)$.
- `Papers.arxiv_2606_29615.bellCumulant`: the $k$-th moment-based cumulant
  $\kappa_k(X) = \overline{B}_k(\mathbb{E}[X], \dots, \mathbb{E}[X^k])$ defined on all of $L^k$.
- `Papers.arxiv_2606_29615.hurwitzMul`: the Hurwitz binomial-convolution product on `Fin n → ℝ`.
- `Papers.arxiv_2606_29615.phi`: the linearizing coordinate map $\varphi : \mathbb{R}^n \to
  \mathbb{R}^n$ extracted from $\prod_{k=1}^n (1 + z^k)^{x_k}$.

## Source correspondence

- `main.tex` (`arXiv:2606.29615`, Sections 1, 3, 4, 5).
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_29615

section SequenceExtension

/-- Zero-padded `1`-indexed extension of a vector `u : Fin n → ℝ` to a sequence `ℕ → ℝ`, taking
value `u ⟨k - 1, _⟩` for `1 ≤ k ≤ n` and `0` elsewhere. -/
def extendSeq {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then u ⟨k - 1, by omega⟩ else 0

/-- Definitional unfolding of `extendSeq`. -/
theorem extendSeq_def {n : ℕ} (u : Fin n → ℝ) (k : ℕ) :
    extendSeq u k = if h : 1 ≤ k ∧ k ≤ n then u ⟨k - 1, by omega⟩ else 0 := by
  rfl

/-- Positive in-range evaluation `extendSeq u (i.1 + 1) = u i`. -/
@[simp, grind =]
theorem extendSeq_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    extendSeq u (i.1 + 1) = u i := by
  have h : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨Nat.succ_pos _, i.isLt⟩
  rw [extendSeq_def, dite_eq_left h]
  rfl

/-- Evaluation of `extendSeq` at index `0` equals `0`. -/
@[simp, grind =]
theorem extendSeq_zero {n : ℕ} (u : Fin n → ℝ) : extendSeq u 0 = 0 := by
  rw [extendSeq_def, dite_eq_right (by omega)]

/-- Explicit in-range evaluation of `extendSeq` for `1 ≤ k ≤ n`. -/
theorem extendSeq_eq_of_le {n : ℕ} (u : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    extendSeq u k = u ⟨k - 1, by omega⟩ := by
  rw [extendSeq_def, dite_eq_left ⟨hk1, hkn⟩]

/-- Evaluation of `extendSeq` above index `n` vanishes. -/
theorem extendSeq_eq_zero_of_gt {n : ℕ} (u : Fin n → ℝ) {k : ℕ} (hk : n < k) :
    extendSeq u k = 0 := by
  rw [extendSeq_def, dite_eq_right (by omega)]

/-- Extending the zero vector gives the identically zero sequence. -/
@[simp]
theorem extendSeq_zero_vec {n : ℕ} (k : ℕ) : extendSeq (0 : Fin n → ℝ) k = 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [extendSeq_def, dite_eq_left h, Pi.zero_apply]
  · rw [extendSeq_def, dite_eq_right h]

/-- `extendSeq` preserves vector addition pointwise. -/
theorem extendSeq_add {n : ℕ} (u v : Fin n → ℝ) (k : ℕ) :
    extendSeq (u + v) k = extendSeq u k + extendSeq v k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simp [extendSeq_def, h]
  · simp [extendSeq_def, h]

/-- `extendSeq` preserves scalar multiplication pointwise. -/
theorem extendSeq_smul {n : ℕ} (r : ℝ) (u : Fin n → ℝ) (k : ℕ) :
    extendSeq (r • u) k = r * extendSeq u k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simp [extendSeq_def, h]
  · simp [extendSeq_def, h]

/-- `extendSeq` preserves negation pointwise. -/
theorem extendSeq_neg {n : ℕ} (u : Fin n → ℝ) (k : ℕ) :
    extendSeq (-u) k = -extendSeq u k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simp [extendSeq_def, h]
  · simp [extendSeq_def, h]

/-- `extendSeq` preserves subtraction pointwise. -/
theorem extendSeq_sub {n : ℕ} (u v : Fin n → ℝ) (k : ℕ) :
    extendSeq (u - v) k = extendSeq u k - extendSeq v k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simp [extendSeq_def, h]
  · simp [extendSeq_def, h]

/-- `extendSeq` is injective on `Fin n → ℝ`. -/
theorem extendSeq_injective (n : ℕ) : Function.Injective (extendSeq (n := n)) := by
  intro u v huv
  ext i
  have hi := congrFun huv (i.1 + 1)
  simpa using hi

/-- Every coordinate functional `u ↦ extendSeq u k` is continuous on `Fin n → ℝ`. -/
theorem continuous_extendSeq_eval (n k : ℕ) :
    Continuous (fun u : Fin n → ℝ ↦ extendSeq u k) := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · have heq : (fun u : Fin n → ℝ ↦ extendSeq u k) =
        fun u ↦ u ⟨k - 1, by omega⟩ := funext fun u ↦ extendSeq_eq_of_le u h.1 h.2
    rw [heq]
    exact continuous_apply _
  · have heq : (fun u : Fin n → ℝ ↦ extendSeq u k) = fun _ ↦ (0 : ℝ) :=
      funext fun u ↦ by rw [extendSeq_def, dite_eq_right h]
    rw [heq]
    exact continuous_const

end SequenceExtension

section MomentObjects

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The truncated moment vector $(\mathbb{E}[X], \dots, \mathbb{E}[X^n]) \in \mathbb{R}^n$ of a
random variable `X : Ω → ℝ` with respect to `P`. -/
noncomputable def momentTuple (P : Measure Ω) (n : ℕ) (X : Ω → ℝ) : Fin n → ℝ :=
  fun i ↦ moment X (i.1 + 1) P

/-- Definitional unfolding of `momentTuple`. -/
theorem momentTuple_def (P : Measure Ω) (n : ℕ) (X : Ω → ℝ) :
    momentTuple P n X = fun i ↦ moment X (i.1 + 1) P := by
  rfl

/-- Coordinate evaluation of `momentTuple`. -/
@[simp, grind =]
theorem momentTuple_apply (P : Measure Ω) (n : ℕ) (X : Ω → ℝ) (i : Fin n) :
    momentTuple P n X i = moment X (i.1 + 1) P := by
  rfl

/-- Almost-everywhere equal random variables share the same raw moment of every order. -/
theorem moment_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (k : ℕ) :
    moment X k P = moment Y k P := by
  rw [moment_def, moment_def]
  exact integral_congr_ae (hXY.fun_comp (· ^ k))

/-- Almost-everywhere equal random variables have equal truncated moment tuples. -/
theorem momentTuple_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (n : ℕ) :
    momentTuple P n X = momentTuple P n Y := by
  ext i
  exact moment_congr_ae hXY (i.1 + 1)

/-- The `k`-th moment of an almost-everywhere measurable variable `X` equals the `k`-th moment of
`id` under the pushforward measure `P.map X`. -/
theorem moment_id_map {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) (k : ℕ) :
    moment id k (P.map X) = moment X k P := by
  rw [moment_def, moment_def]
  change ∫ t : ℝ, t ^ k ∂(P.map X) = ∫ ω, X ω ^ k ∂P
  exact integral_map hX (continuous_id.pow k).aestronglyMeasurable

/-- The truncated moment tuple of `X` under `P` agrees with that of `id` under `P.map X`. -/
theorem momentTuple_id_map {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) (n : ℕ) :
    momentTuple (P.map X) n id = momentTuple P n X := by
  ext i
  exact moment_id_map hX (i.1 + 1)

/-- Identically distributed random variables have equal raw moments of every order. -/
theorem moment_congr_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y P Q) (k : ℕ) : moment X k P = moment Y k Q := by
  rw [← moment_id_map hXY.aemeasurable_fst k, ← moment_id_map hXY.aemeasurable_snd k,
    hXY.map_eq]

/-- Identically distributed random variables have equal truncated moment tuples. -/
theorem momentTuple_congr_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ}
    {Y : Ω' → ℝ} (hXY : IdentDistrib X Y P Q) (n : ℕ) :
    momentTuple P n X = momentTuple Q n Y := by
  ext i
  exact moment_congr_identDistrib hXY (i.1 + 1)

/-- `extendSeq` on `momentTuple P n X` recovers `moment X k P` for `1 ≤ k ≤ n`. -/
theorem extendSeq_momentTuple {P : Measure Ω} {n k : ℕ} (X : Ω → ℝ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    extendSeq (momentTuple P n X) k = moment X k P := by
  rw [extendSeq_eq_of_le _ hk1 hkn, momentTuple_apply]
  have hidx : (⟨k - 1, by omega⟩ : Fin n).1 + 1 = k := by dsimp; omega
  rw [hidx]

/-- The set $\Omega_n = \{(\mathbb{E}[X], \dots, \mathbb{E}[X^n]) : X \in L^n(P)\}$ of
truncated moment tuples realized on `(Ω, P)`. -/
def momentSet (P : Measure Ω) (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∃ X : Ω → ℝ, MemLp X n P ∧ momentTuple P n X = u}

/-- Definitional unfolding of `momentSet`. -/
theorem momentSet_def (P : Measure Ω) (n : ℕ) :
    momentSet P n = {u | ∃ X : Ω → ℝ, MemLp X n P ∧ momentTuple P n X = u} := by
  rfl

/-- Membership characterization for `momentSet`. -/
@[simp, grind =]
theorem mem_momentSet_iff {P : Measure Ω} {n : ℕ} {u : Fin n → ℝ} :
    u ∈ momentSet P n ↔ ∃ X : Ω → ℝ, MemLp X n P ∧ momentTuple P n X = u := by
  rw [momentSet_def]
  rfl

/-- Every `X ∈ L^n(P)` has its moment tuple in `momentSet P n`. -/
theorem mem_momentSet_momentTuple {P : Measure Ω} {n : ℕ} {X : Ω → ℝ} (hX : MemLp X n P) :
    momentTuple P n X ∈ momentSet P n :=
  ⟨X, hX, rfl⟩

/-- The zero tuple `0 : Fin n → ℝ` lies in `momentSet P n` for any measure `P`. -/
theorem zero_mem_momentSet (P : Measure Ω) (n : ℕ) :
    (0 : Fin n → ℝ) ∈ momentSet P n := by
  refine ⟨0, MemLp.zero, ?_⟩
  ext i
  simp [moment_zero (Nat.succ_ne_zero i.1)]

/-- For `n = 0`, `momentSet P 0` is all of `Fin 0 → ℝ`. -/
theorem momentSet_zero (P : Measure Ω) : momentSet P 0 = Set.univ := by
  ext u
  simp only [mem_momentSet_iff, Set.mem_univ, iff_true]
  exact ⟨0, MemLp.zero, Subsingleton.elim _ _⟩

/-- The factorial moment tuple $(1!, 2!, \dots, n!) \in \mathbb{R}^n$ (the moments of a standard
exponential distribution). -/
def factorialTuple (n : ℕ) : Fin n → ℝ :=
  fun i ↦ ((i.1 + 1).factorial : ℝ)

/-- Definitional unfolding of `factorialTuple`. -/
theorem factorialTuple_def (n : ℕ) :
    factorialTuple n = fun i : Fin n ↦ ((i.1 + 1).factorial : ℝ) := by
  rfl

/-- Coordinate evaluation of `factorialTuple`. -/
@[simp, grind =]
theorem factorialTuple_apply (n : ℕ) (i : Fin n) :
    factorialTuple n i = ((i.1 + 1).factorial : ℝ) := by
  rfl

/-- Every coordinate of `factorialTuple n` is strictly positive. -/
theorem factorialTuple_pos (n : ℕ) (i : Fin n) : 0 < factorialTuple n i := by
  rw [factorialTuple_apply]
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- `extendSeq` on `factorialTuple n` recovers `k!` for `1 ≤ k ≤ n`. -/
theorem extendSeq_factorialTuple {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    extendSeq (factorialTuple n) k = (k.factorial : ℝ) := by
  rw [extendSeq_eq_of_le _ hk1 hkn, factorialTuple_apply]
  have hidx : (⟨k - 1, by omega⟩ : Fin n).1 + 1 = k := by dsimp; omega
  rw [hidx]

end MomentObjects

section CumulantDef

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The $k$-th moment-based cumulant $\kappa_k(X) = \overline{B}_k(\mathbb{E}[X], \dots,
\mathbb{E}[X^k])$, defined for every random variable `X ∈ L^k(P)` via logarithmic Bell
polynomials. -/
noncomputable def bellCumulant (P : Measure Ω) (k : ℕ) (X : Ω → ℝ) : ℝ :=
  Combinatorics.logarithmicBellPoly k (fun m ↦ moment X m P)

/-- Definitional unfolding of `bellCumulant`. -/
theorem bellCumulant_def (P : Measure Ω) (k : ℕ) (X : Ω → ℝ) :
    bellCumulant P k X = Combinatorics.logarithmicBellPoly k (fun m ↦ moment X m P) := by
  rfl

/-- The zeroth moment-based cumulant vanishes identically. -/
@[simp, grind =]
theorem bellCumulant_zero (P : Measure Ω) (X : Ω → ℝ) : bellCumulant P 0 X = 0 := by
  simp [bellCumulant_def]

/-- First cumulant formula $\kappa_1(X) = \mathbb{E}[X]$. -/
theorem bellCumulant_one (P : Measure Ω) (X : Ω → ℝ) :
    bellCumulant P 1 X = moment X 1 P := by
  rw [bellCumulant_def, Combinatorics.logarithmicBellPoly_one]

/-- Second cumulant formula $\kappa_2(X) = \mathbb{E}[X^2] - \mathbb{E}[X]^2$. -/
theorem bellCumulant_two (P : Measure Ω) (X : Ω → ℝ) :
    bellCumulant P 2 X = moment X 2 P - moment X 1 P ^ 2 := by
  rw [bellCumulant_def, Combinatorics.logarithmicBellPoly_two]

/-- Third cumulant formula $\kappa_3(X) = \mathbb{E}[X^3] - 3 \mathbb{E}[X^2]\mathbb{E}[X] +
2\mathbb{E}[X]^3$. -/
theorem bellCumulant_three (P : Measure Ω) (X : Ω → ℝ) :
    bellCumulant P 3 X =
      moment X 3 P - 3 * moment X 1 P * moment X 2 P + 2 * moment X 1 P ^ 3 := by
  rw [bellCumulant_def, Combinatorics.logarithmicBellPoly_three]

/-- Fourth cumulant formula $\kappa_4(X) = \mathbb{E}[X^4] - 4\mathbb{E}[X^3]\mathbb{E}[X] -
3\mathbb{E}[X^2]^2 + 12\mathbb{E}[X^2]\mathbb{E}[X]^2 - 6\mathbb{E}[X]^4$. -/
theorem bellCumulant_four (P : Measure Ω) (X : Ω → ℝ) :
    bellCumulant P 4 X =
      moment X 4 P - 4 * moment X 3 P * moment X 1 P - 3 * moment X 2 P ^ 2 +
        12 * moment X 2 P * moment X 1 P ^ 2 - 6 * moment X 1 P ^ 4 := by
  rw [bellCumulant_def, Combinatorics.logarithmicBellPoly_four]

/-- Expressing `bellCumulant P k X` via the truncated moment tuple `momentTuple P n X` for
`1 ≤ k ≤ n`. -/
theorem bellCumulant_eq_logarithmicBellPoly_momentTuple (P : Measure Ω) {n k : ℕ} (hk : k ≤ n)
    (X : Ω → ℝ) :
    bellCumulant P k X =
      Combinatorics.logarithmicBellPoly k (extendSeq (momentTuple P n X)) := by
  rw [bellCumulant_def]
  refine Combinatorics.logarithmicBellPoly_congr fun m hm1 hmk ↦ ?_
  exact (extendSeq_momentTuple X hm1 (hmk.trans hk)).symm

/-- Almost-everywhere equal random variables have identical `bellCumulant` of every order. -/
theorem bellCumulant_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (k : ℕ) :
    bellCumulant P k X = bellCumulant P k Y := by
  rw [bellCumulant_def, bellCumulant_def]
  exact Combinatorics.logarithmicBellPoly_congr fun m _ _ ↦ moment_congr_ae hXY m

/-- `bellCumulant` agrees with that of `id` under the pushforward law `P.map X`. -/
theorem bellCumulant_id_map {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) (k : ℕ) :
    bellCumulant (P.map X) k id = bellCumulant P k X := by
  rw [bellCumulant_def, bellCumulant_def]
  exact Combinatorics.logarithmicBellPoly_congr fun m _ _ ↦ moment_id_map hX m

/-- Identically distributed random variables have equal `bellCumulant` of every order. -/
theorem bellCumulant_congr_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ}
    {Y : Ω' → ℝ} (hXY : IdentDistrib X Y P Q) (k : ℕ) :
    bellCumulant P k X = bellCumulant Q k Y := by
  rw [bellCumulant_def, bellCumulant_def]
  exact Combinatorics.logarithmicBellPoly_congr fun m _ _ ↦ moment_congr_identDistrib hXY m

end CumulantDef

section HurwitzAndPhi

/-- The Hurwitz binomial-convolution product on `Fin n → ℝ`, extending each vector with `x₀ = 1`
and restricting `Combinatorics.hurwitzProd` back to coordinates `1, ..., n`. -/
def hurwitzMul {n : ℕ} (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Combinatorics.hurwitzProd (extendSeq u) (extendSeq v) (i.1 + 1)

/-- Definitional unfolding of `hurwitzMul`. -/
theorem hurwitzMul_def {n : ℕ} (u v : Fin n → ℝ) :
    hurwitzMul u v =
      fun i : Fin n ↦ Combinatorics.hurwitzProd (extendSeq u) (extendSeq v) (i.1 + 1) := by
  rfl

/-- Coordinate evaluation of `hurwitzMul`. -/
@[simp, grind =]
theorem hurwitzMul_apply {n : ℕ} (u v : Fin n → ℝ) (i : Fin n) :
    hurwitzMul u v i = Combinatorics.hurwitzProd (extendSeq u) (extendSeq v) (i.1 + 1) := by
  rfl

/-- `extendSeq` of `hurwitzMul u v` agrees with `Combinatorics.hurwitzProd` for `1 ≤ k ≤ n`. -/
theorem extendSeq_hurwitzMul {n k : ℕ} (u v : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    extendSeq (hurwitzMul u v) k =
      Combinatorics.hurwitzProd (extendSeq u) (extendSeq v) k := by
  rw [extendSeq_eq_of_le _ hk1 hkn, hurwitzMul_apply]
  have hidx : (⟨k - 1, by omega⟩ : Fin n).1 + 1 = k := by dsimp; omega
  rw [hidx]

/-- The linearizing map $\varphi : \mathbb{R}^n \to \mathbb{R}^n$ defined by extracting
factorial-rescaled coefficients $\varphi(x)_\ell = \ell!\, [X^\ell] \prod_{k=1}^n (1 + X^k)^{x_k}$.
-/
noncomputable def phi (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ((i.1 + 1).factorial : ℝ) *
    PowerSeries.coeff (i.1 + 1) (PowerSeries.binomialProdSeries n (extendSeq x))

/-- Definitional unfolding of `phi`. -/
theorem phi_def (n : ℕ) (x : Fin n → ℝ) :
    phi n x = fun i : Fin n ↦ ((i.1 + 1).factorial : ℝ) *
      PowerSeries.coeff (i.1 + 1) (PowerSeries.binomialProdSeries n (extendSeq x)) := by
  rfl

/-- Coordinate evaluation of `phi`. -/
@[simp, grind =]
theorem phi_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    phi n x i = ((i.1 + 1).factorial : ℝ) *
      PowerSeries.coeff (i.1 + 1) (PowerSeries.binomialProdSeries n (extendSeq x)) := by
  rfl

/-- `extendSeq` of `phi n x` agrees with the factorial-rescaled binomial product series
coefficients for all `1 ≤ k ≤ n`. -/
theorem extendSeq_phi {n k : ℕ} (x : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    extendSeq (phi n x) k =
      (k.factorial : ℝ) * PowerSeries.coeff k (PowerSeries.binomialProdSeries n (extendSeq x)) := by
  rw [extendSeq_eq_of_le _ hk1 hkn, phi_apply]
  have hidx : (⟨k - 1, by omega⟩ : Fin n).1 + 1 = k := by dsimp; omega
  rw [hidx]

end HurwitzAndPhi

end Papers.arxiv_2606_29615
