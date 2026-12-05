module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for $\mathrm{SU}(N)$ Verlinde Sums

This module defines the fundamental Vandermonde, alcove, root-of-unity, trigonometric, generating
function, and Binet-formula objects studied in Jorgenson, Karlsson, and Smajlović, *Resultants,
Recursive Formulas and Binet Formulas for $\mathrm{SU}(N)$ Verlinde Sums* (`arXiv:2609.36088`,
`v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».vandermondeProd`: ordered difference product
  $\Delta(u) = \prod_{0 \le a < b \le N-1} (u_a - u_b)$.
* `Papers.«arxiv-2609.36088».alcove`: the alcove $\mathcal{A}(m, N)$ of strictly increasing integer
  tuples $0 < x_1 < \dots < x_{N-1} < m$.
* `Papers.«arxiv-2609.36088».alcoveCard`: $M_N(m) = \binom{m-1}{N-1}$.
* `Papers.«arxiv-2609.36088».verlindeScale`: $c_{N, m} = N m^{N-1}$.
* `Papers.«arxiv-2609.36088».circleRoot`, `alcoveTupleC`, `alcoveSubTupleC`, `alcoveRoot`:
  roots of unity $e^{2\pi i k / m}$, alcove circle tuples $u(x)$, and trigonometric products
  $r_x = \prod_{0 \le a < b \le N-1} 4 \sin^2(\pi (x_b - x_a) / m)$.
* `Papers.«arxiv-2609.36088».verlindeSum`: the $\mathrm{SU}(N)$ Verlinde sum $V_n(N, m)$.
* `Papers.«arxiv-2609.36088».verlindePoly`, `verlindeDenomPoly`, `verlindeNumerPoly`:
  characteristic polynomial $D_N(w) = \prod_{x \in \mathcal{A}(m, N)} (w - r_x)$ and rescaled
  rational generating function numerator $P_N(\tau)$ and denominator $Q_N(\tau)$.
* `Papers.«arxiv-2609.36088».distinctRoots`, `rootMult`, `kMin`, `binetBase`: distinct values $a$
  of $r_x$, multiplicities $\mu(a)$, count $K_{\min}(N, m)$, and rescaled reciprocals
  $y_a = c_{N, m} / a$.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Equations `eq:VSum`, `eq. Delta`, `eq:alcove`, `eq. DN`,
  `eq:r_definition`, `eq:defn`, and Sections 2.2–2.3 (`arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Ordered difference product $\Delta(u)$ -/

section Vandermonde

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The ordered difference product $\Delta(u) = \prod_{0 \le a < b \le N-1} (u_a - u_b)$ of an
$N$-tuple in a commutative ring. -/
def vandermondeProd (u : Fin N → R) : R :=
  ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (u a - u b)

theorem vandermondeProd_def (u : Fin N → R) :
    vandermondeProd u = ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (u a - u b) := by
  rfl

@[simp]
theorem vandermondeProd_zero (u : Fin 0 → R) : vandermondeProd u = 1 := by
  simp [vandermondeProd]

@[simp]
theorem vandermondeProd_one (u : Fin 1 → R) : vandermondeProd u = 1 := by
  simp [vandermondeProd]

/-- Mapping a ring homomorphism commutes with `vandermondeProd`. -/
theorem map_vandermondeProd {S : Type*} [CommRing S] (φ : R →+* S) (u : Fin N → R) :
    φ (vandermondeProd u) = vandermondeProd (fun a ↦ φ (u a)) := by
  simp [vandermondeProd]

private lemma sum_card_Ioi_fin (n : ℕ) :
    (∑ a : Fin n, (Finset.Ioi a).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ a : Fin n, (Finset.Ioi a.castSucc).card = (Finset.Ioi a).card + 1 := by
      intro a
      simp only [Fin.card_Ioi, Fin.val_castSucc]
      omega
    have hlast : (Finset.Ioi (Fin.last n)).card = 0 := by simp [Fin.card_Ioi]
    simp only [hcast, hlast, add_zero]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.choose_succ_succ, add_comm]

/-- Relation between `vandermondeProd` and `Matrix.vandermonde.det`:
$\Delta(u) = (-1)^{\binom{N}{2}} \det V(u)$. -/
theorem vandermondeProd_eq_sign_mul_det (u : Fin N → R) :
    vandermondeProd u = (-1 : R) ^ N.choose 2 * (Matrix.vandermonde u).det := by
  rw [Matrix.det_vandermonde, vandermondeProd]
  have hterm : ∀ a : Fin N, ∏ b ∈ Finset.Ioi a, (u a - u b) =
      (-1 : R) ^ (Finset.Ioi a).card * ∏ b ∈ Finset.Ioi a, (u b - u a) := by
    intro a
    calc
      ∏ b ∈ Finset.Ioi a, (u a - u b)
          = ∏ b ∈ Finset.Ioi a, ((-1 : R) * (u b - u a)) := by
            refine Finset.prod_congr rfl fun b _ ↦ ?_
            ring
      _ = (-1 : R) ^ (Finset.Ioi a).card * ∏ b ∈ Finset.Ioi a, (u b - u a) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

/-- The square $\Delta(u)^2$ equals the square of the Vandermonde determinant. -/
theorem vandermondeProd_sq_eq_det_sq (u : Fin N → R) :
    vandermondeProd u ^ 2 = (Matrix.vandermonde u).det ^ 2 := by
  rw [vandermondeProd_eq_sign_mul_det, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  simp

/-- Permuting the entries of $u$ multiplies $\Delta(u)$ by the sign of the permutation. -/
theorem vandermondeProd_comp_perm (u : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    vandermondeProd (u ∘ σ) = ↑(Equiv.Perm.sign σ) * vandermondeProd u := by
  rw [vandermondeProd_eq_sign_mul_det, vandermondeProd_eq_sign_mul_det]
  have hsub : Matrix.vandermonde (u ∘ σ) = (Matrix.vandermonde u).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute]
  ring

/-- The squared difference product $\Delta(u)^2$ is invariant under arbitrary permutations of the
entries of $u$. -/
theorem vandermondeProd_sq_comp_perm (u : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    vandermondeProd (u ∘ σ) ^ 2 = vandermondeProd u ^ 2 := by
  rw [vandermondeProd_comp_perm, mul_pow]
  have hsign : (↑(Equiv.Perm.sign σ) : R) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- Over an integral domain, $\Delta(u) \ne 0$ if and only if $u$ is injective. -/
theorem vandermondeProd_ne_zero_iff [IsDomain R] {u : Fin N → R} :
    vandermondeProd u ≠ 0 ↔ Function.Injective u := by
  rw [vandermondeProd_eq_sign_mul_det, mul_ne_zero_iff]
  have hsign : (-1 : R) ^ N.choose 2 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp [hsign, Matrix.det_vandermonde_ne_zero_iff]

/-- Over a commutative ring, if two distinct indices have equal entries then $\Delta(u) = 0$. -/
theorem vandermondeProd_eq_zero_of_not_injective {u : Fin N → R} (h : ¬ Function.Injective u) :
    vandermondeProd u = 0 := by
  classical
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [vandermondeProd]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
    exact sub_eq_zero.mpr hij
  · exact (hne rfl).elim
  · rw [vandermondeProd]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
    exact sub_eq_zero.mpr hij.symm

end Vandermonde

/-- Complex squared modulus of `vandermondeProd` is invariant under arbitrary permutations. -/
theorem normSq_vandermondeProd_comp_perm {N : ℕ} (u : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    Complex.normSq (vandermondeProd (u ∘ σ)) = Complex.normSq (vandermondeProd u) := by
  rw [vandermondeProd_comp_perm, map_mul]
  have hsign : Complex.normSq (↑(Equiv.Perm.sign σ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-! ### The alcove $\mathcal{A}(m, N)$ and its cardinality -/

private def setToAlcoveTuple {N : ℕ} (S : Finset ℤ) (hS : S.card = N - 1) : Fin (N - 1) → ℤ :=
  fun i ↦ S.orderEmbOfFin hS i

/-- The alcove $\mathcal{A}(m, N) = \{x \in \mathbb{Z}^{N-1} : 0 < x_1 < \dots < x_{N-1} < m\}$
realized as a finite set of integer $(N-1)$-tuples. -/
def alcove (m N : ℕ) : Finset (Fin (N - 1) → ℤ) :=
  ((Finset.Ioo (0 : ℤ) (m : ℤ)).powersetCard (N - 1)).attach.image
    fun S ↦ setToAlcoveTuple S.1 (Finset.mem_powersetCard.mp S.2).2

/-- The combinatorial alcove count $M_N(m) = \binom{m-1}{N-1}$. -/
def alcoveCard (N m : ℕ) : ℕ :=
  (m - 1).choose (N - 1)

theorem alcoveCard_def (N m : ℕ) : alcoveCard N m = (m - 1).choose (N - 1) := by
  rfl

/-- The scaling constant $c_{N, m} = N m^{N-1}$ in the $\mathrm{SU}(N)$ Verlinde sum. -/
def verlindeScale (N m : ℕ) : ℕ :=
  N * m ^ (N - 1)

theorem verlindeScale_def (N m : ℕ) : verlindeScale N m = N * m ^ (N - 1) := by
  rfl

/-- Positivity of `verlindeScale` for $N > 0$ and $m > 0$. -/
theorem verlindeScale_pos {N m : ℕ} (hN : 0 < N) (hm : 0 < m) : 0 < verlindeScale N m :=
  Nat.mul_pos hN (pow_pos hm _)

/-- Extending an alcove tuple $x = (x_1, \dots, x_{N-1})$ by $x_0 = 0$ on the left. -/
def extTuple {N : ℕ} (x : Fin (N - 1) → ℤ) : Fin (N - 1 + 1) → ℤ :=
  Fin.cons 0 x

theorem extTuple_def {N : ℕ} (x : Fin (N - 1) → ℤ) : extTuple x = Fin.cons 0 x := by
  rfl

@[simp]
theorem extTuple_zero {N : ℕ} (x : Fin (N - 1) → ℤ) : extTuple x 0 = 0 := by
  rfl

@[simp]
theorem extTuple_succ {N : ℕ} (x : Fin (N - 1) → ℤ) (i : Fin (N - 1)) :
    extTuple x i.succ = x i := by
  rfl

/-- Characterization of membership in `alcove m N`: strictly increasing integer tuples with entries
strictly between $0$ and $m$. -/
@[simp]
theorem mem_alcove_iff {m N : ℕ} {x : Fin (N - 1) → ℤ} :
    x ∈ alcove m N ↔ StrictMono x ∧ ∀ i : Fin (N - 1), 0 < x i ∧ x i < (m : ℤ) := by
  simp only [alcove, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    refine ⟨(S.orderEmbOfFin hcard).strictMono, fun i ↦ ?_⟩
    have hmem := hsub (S.orderEmbOfFin_mem hcard i)
    simpa [setToAlcoveTuple, Finset.mem_Ioo] using hmem
  · rintro ⟨hmono, hbds⟩
    let S : Finset ℤ := Finset.univ.image x
    have hsub : S ⊆ Finset.Ioo (0 : ℤ) (m : ℤ) := by
      intro z hz
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      exact Finset.mem_Ioo.mpr (hbds i)
    have hcard : S.card = N - 1 := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    have heq := Finset.range_orderEmbOfFin S hcard
    have hx_range : Set.range x = (S : Set ℤ) := by
      ext z
      simp [S]
    have hrel :=
      StrictMono.range_inj_of_wellFoundedLT (S.orderEmbOfFin hcard).strictMono hmono
    funext i
    exact congrFun (hrel.mp (heq.trans hx_range.symm)) i

/-- The cardinality of $\mathcal{A}(m, N)$ equals $M_N(m) = \binom{m-1}{N-1}$ whenever $m \ge 1$. -/
theorem card_alcove {m N : ℕ} (hm : 1 ≤ m) : (alcove m N).card = alcoveCard N m := by
  rw [alcove, Finset.card_image_of_injOn]
  · rw [Finset.card_attach, Finset.card_powersetCard, Int.card_Ioo, sub_zero]
    have hlen : ((m : ℤ) - 1).toNat = m - 1 := by omega
    rw [hlen, alcoveCard]
  · rintro ⟨S₁, hS₁⟩ _ ⟨S₂, hS₂⟩ _ heq
    ext z
    obtain ⟨_, hc₁⟩ := Finset.mem_powersetCard.mp hS₁
    obtain ⟨_, hc₂⟩ := Finset.mem_powersetCard.mp hS₂
    have hr₁ := Finset.range_orderEmbOfFin S₁ hc₁
    have hr₂ := Finset.range_orderEmbOfFin S₂ hc₂
    have hfun : (fun i ↦ S₁.orderEmbOfFin hc₁ i) = (fun i ↦ S₂.orderEmbOfFin hc₂ i) := heq
    have hset : (S₁ : Set ℤ) = (S₂ : Set ℤ) := by
      rw [← hr₁, ← hr₂]
      exact congrArg Set.range hfun
    exact Set.ext_iff.mp hset z

/-- For $1 \le N$ and $N \le m$, the alcove $\mathcal{A}(m, N)$ is nonempty. -/
theorem alcove_nonempty {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) : (alcove m N).Nonempty := by
  rw [← Finset.card_pos, card_alcove (by omega), alcoveCard]
  exact Nat.choose_pos (by omega)

/-- Extending $x \in \mathcal{A}(m, N)$ to `Fin N → ℤ` via $(0, x_1, \dots, x_{N-1})$. -/
def alcoveExtFin {N : ℕ} (x : Fin (N - 1) → ℤ) : Fin N → ℤ :=
  if hN : 1 ≤ N then (extTuple x) ∘ Fin.cast (Nat.sub_add_cancel hN).symm else fun _ ↦ 0

theorem alcoveExtFin_def {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveExtFin x =
      if hN : 1 ≤ N then (extTuple x) ∘ Fin.cast (Nat.sub_add_cancel hN).symm else fun _ ↦ 0 := by
  rfl

@[simp]
theorem alcoveExtFin_zero {N : ℕ} (hN : 1 ≤ N) (x : Fin (N - 1) → ℤ) :
    alcoveExtFin x ⟨0, hN⟩ = 0 := by
  simp only [alcoveExtFin, hN, ↓reduceDIte, Function.comp_apply]
  rfl

@[simp]
theorem alcoveExtFin_succ {N : ℕ} (hN : 1 ≤ N) (x : Fin (N - 1) → ℤ) (i : Fin (N - 1)) :
    alcoveExtFin x ⟨i.1 + 1, by omega⟩ = x i := by
  simp only [alcoveExtFin, hN, ↓reduceDIte, Function.comp_apply]
  have hcast : Fin.cast (Nat.sub_add_cancel hN).symm ⟨i.1 + 1, by omega⟩ = i.succ := by
    ext
    simp
  rw [hcast, extTuple_succ]

/-- For $x \in \mathcal{A}(m, N)$ with $1 \le N$, the extended tuple `alcoveExtFin x` is strictly
increasing. -/
theorem strictMono_alcoveExtFin {m N : ℕ} (hN : 1 ≤ N) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) : StrictMono (alcoveExtFin x) := by
  obtain ⟨hmono, hbds⟩ := mem_alcove_iff.mp hx
  intro a b hab
  simp only [alcoveExtFin, hN, ↓reduceDIte, Function.comp_apply]
  have hab' : Fin.cast (Nat.sub_add_cancel hN).symm a <
      Fin.cast (Nat.sub_add_cancel hN).symm b := hab
  generalize Fin.cast (Nat.sub_add_cancel hN).symm a = a' at hab' ⊢
  generalize Fin.cast (Nat.sub_add_cancel hN).symm b = b' at hab' ⊢
  cases a' using Fin.cases with
  | zero =>
    cases b' using Fin.cases with
    | zero => exact (lt_irrefl _ hab').elim
    | succ j => exact (hbds j).1
  | succ i =>
    cases b' using Fin.cases with
    | zero => exact (Nat.not_lt_zero _ hab').elim
    | succ j => exact hmono (Fin.succ_lt_succ_iff.mp hab')

/-- Bounds $0 \le x_a < m$ for entries of `alcoveExtFin x` when $1 \le N$, $1 \le m$, and
$x \in \mathcal{A}(m, N)$. -/
theorem alcoveExtFin_bounds {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) (a : Fin N) :
    0 ≤ alcoveExtFin x a ∧ alcoveExtFin x a < (m : ℤ) := by
  obtain ⟨_, hbds⟩ := mem_alcove_iff.mp hx
  by_cases ha : a.1 = 0
  · have ha' : a = ⟨0, hN⟩ := Fin.ext ha
    rw [ha', alcoveExtFin_zero hN]
    exact ⟨le_rfl, by omega⟩
  · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
    have ha' : a = ⟨i.1 + 1, by omega⟩ := by
      ext
      simp [i]
      omega
    rw [ha', alcoveExtFin_succ hN]
    exact ⟨le_of_lt (hbds i).1, (hbds i).2⟩

/-! ### Roots of unity, trigonometric alcove roots $r_x$, and Verlinde sums $V_n(N, m)$ -/

/-- The complex root of unity $e^{2 \pi i z / m}$. -/
noncomputable def circleRoot (m : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (m : ℂ))

theorem circleRoot_def (m : ℕ) (z : ℤ) :
    circleRoot m z = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (m : ℂ)) := by
  rfl

@[simp]
theorem circleRoot_zero (m : ℕ) : circleRoot m 0 = 1 := by
  simp [circleRoot]

/-- Every `circleRoot m z` lies on the unit circle in $\mathbb{C}$. -/
@[simp]
theorem norm_circleRoot (m : ℕ) (z : ℤ) : ‖circleRoot m z‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (m : ℂ) =
      (((2 * Real.pi * (z : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [circleRoot, h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Complex squared modulus of `circleRoot m z` equals $1$. -/
@[simp]
theorem normSq_circleRoot (m : ℕ) (z : ℤ) : Complex.normSq (circleRoot m z) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_circleRoot, one_pow]

/-- Addition in the exponent corresponds to multiplication of `circleRoot`. -/
theorem circleRoot_add (m : ℕ) (z₁ z₂ : ℤ) :
    circleRoot m (z₁ + z₂) = circleRoot m z₁ * circleRoot m z₂ := by
  simp only [circleRoot, Int.cast_add]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Complex conjugation negates the integer exponent of `circleRoot`. -/
theorem star_circleRoot (m : ℕ) (z : ℤ) :
    (starRingEnd ℂ) (circleRoot m z) = circleRoot m (-z) := by
  let θ : ℝ := 2 * Real.pi * (z : ℝ) / (m : ℝ)
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (m : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-z : ℤ) : ℂ) / (m : ℂ) =
      -((θ : ℂ) * Complex.I) := by
    simp only [θ]
    push_cast
    ring
  rw [circleRoot, circleRoot, h1, h2, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- Raising `circleRoot m z` to the $m$-th power yields $1$ whenever $m \ne 0$. -/
theorem circleRoot_pow_eq_one {m : ℕ} (hm : m ≠ 0) (z : ℤ) : circleRoot m z ^ m = 1 := by
  rw [circleRoot, ← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hexp : (m : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (m : ℂ)) =
      (z : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hmC]
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I z

/-- Squared modulus of the difference of two `circleRoot` points equals
$4 \sin^2(\pi (z_2 - z_1) / m)$. -/
theorem normSq_circleRoot_sub (m : ℕ) (z₁ z₂ : ℤ) :
    Complex.normSq (circleRoot m z₁ - circleRoot m z₂) =
      4 * Real.sin (Real.pi * ((z₂ - z₁ : ℤ) : ℝ) / (m : ℝ)) ^ 2 := by
  let θ : ℝ := Real.pi * ((z₂ - z₁ : ℤ) : ℝ) / (m : ℝ)
  let φ : ℝ := Real.pi * ((z₁ + z₂ : ℤ) : ℝ) / (m : ℝ)
  have heq1 : 2 * (Real.pi : ℂ) * Complex.I * (z₁ : ℂ) / (m : ℂ) =
      (φ : ℂ) * Complex.I + (-(θ : ℂ) * Complex.I) := by
    simp only [θ, φ]
    push_cast
    ring
  have heq2 : 2 * (Real.pi : ℂ) * Complex.I * (z₂ : ℂ) / (m : ℂ) =
      (φ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
    simp only [θ, φ]
    push_cast
    ring
  have hdiff : circleRoot m z₁ - circleRoot m z₂ =
      Complex.exp ((φ : ℂ) * Complex.I) * (-2 * Complex.I * Real.sin θ) := by
    rw [circleRoot, circleRoot, heq1, heq2, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hdiff, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  simp only [map_mul, Complex.normSq_I, Complex.normSq_ofReal, Complex.normSq_neg]
  have hn2 : Complex.normSq (2 : ℂ) = 4 := by norm_num
  rw [hn2]
  dsimp only [θ]
  ring

/-- The $N$-tuple $u(x) = (1, e^{2\pi i x_1/m}, \dots, e^{2\pi i x_{N-1}/m})$ on the unit circle. -/
noncomputable def alcoveTupleC (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) : Fin N → ℂ :=
  fun a ↦ circleRoot m (alcoveExtFin x a)

theorem alcoveTupleC_def (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveTupleC m x = fun a ↦ circleRoot m (alcoveExtFin x a) := by
  rfl

@[simp]
theorem alcoveTupleC_apply (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) (a : Fin N) :
    alcoveTupleC m x a = circleRoot m (alcoveExtFin x a) := by
  rfl

/-- The $(N-1)$-tuple $(e^{2\pi i x_1/m}, \dots, e^{2\pi i x_{N-1}/m}) \in \mu_m^{N-1}$. -/
noncomputable def alcoveSubTupleC (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) : Fin (N - 1) → ℂ :=
  fun i ↦ circleRoot m (x i)

theorem alcoveSubTupleC_def (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveSubTupleC m x = fun i ↦ circleRoot m (x i) := by
  rfl

@[simp]
theorem alcoveSubTupleC_apply (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) (i : Fin (N - 1)) :
    alcoveSubTupleC m x i = circleRoot m (x i) := by
  rfl

/-- Extending an $(N-1)$-tuple $u$ on the left by $u_0 = 1$, indexed by `Fin N`. -/
def oneConsFin {N : ℕ} {R : Type*} [One R] (u : Fin (N - 1) → R) : Fin N → R :=
  fun a ↦ if ha : a.1 = 0 then 1 else u ⟨a.1 - 1, by omega⟩

theorem oneConsFin_def {N : ℕ} {R : Type*} [One R] (u : Fin (N - 1) → R) :
    oneConsFin u = fun a ↦ if ha : a.1 = 0 then 1 else u ⟨a.1 - 1, by omega⟩ := by
  rfl

@[simp]
theorem oneConsFin_zero {N : ℕ} {R : Type*} [One R] (hN : 1 ≤ N) (u : Fin (N - 1) → R) :
    oneConsFin u ⟨0, hN⟩ = 1 := by
  simp [oneConsFin]

@[simp]
theorem oneConsFin_succ {N : ℕ} {R : Type*} [One R] (hN : 1 ≤ N) (u : Fin (N - 1) → R)
    (i : Fin (N - 1)) : oneConsFin u ⟨i.1 + 1, by omega⟩ = u i := by
  simp [oneConsFin]

/-- For $1 \le N$, `oneConsFin (alcoveSubTupleC m x)` coincides with `alcoveTupleC m x`. -/
theorem oneConsFin_alcoveSubTupleC {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (x : Fin (N - 1) → ℤ) :
    oneConsFin (alcoveSubTupleC m x) = alcoveTupleC m x := by
  funext a
  by_cases ha : a.1 = 0
  · have ha' : a = ⟨0, hN⟩ := Fin.ext ha
    rw [ha', oneConsFin_zero hN, alcoveTupleC_apply, alcoveExtFin_zero hN, circleRoot_zero]
  · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
    have ha' : a = ⟨i.1 + 1, by omega⟩ := by
      ext
      simp [i]
      omega
    rw [ha', oneConsFin_succ hN, alcoveTupleC_apply, alcoveExtFin_succ hN, alcoveSubTupleC_apply]

/-- The alcove trigonometric product
$r_x = \prod_{0 \le a < b \le N-1} 4 \sin^2(\pi (x_b - x_a) / m)$. -/
noncomputable def alcoveRoot (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) : ℝ :=
  ∏ a : Fin N, ∏ b ∈ Finset.Ioi a,
    4 * Real.sin (Real.pi * ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) / (m : ℝ)) ^ 2

theorem alcoveRoot_def (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveRoot m x =
      ∏ a : Fin N, ∏ b ∈ Finset.Ioi a,
        4 * Real.sin (Real.pi * ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) / (m : ℝ)) ^ 2 := by
  rfl

/-- Equivalence $r_x = |\Delta(u(x))|^2$ between the trigonometric definition of `alcoveRoot` and
the squared Vandermonde modulus on the unit circle. -/
theorem alcoveRoot_eq_normSq_vandermondeProd (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveRoot m x = Complex.normSq (vandermondeProd (alcoveTupleC m x)) := by
  simp only [alcoveRoot, vandermondeProd, alcoveTupleC, map_prod, normSq_circleRoot_sub]

/-- The $\mathrm{SU}(N)$ Verlinde sum $V_n(N, m)$, equal to $2 M_N(m)$ for $n = 0$ and
$2 (N m^{N-1})^n \sum_{x \in \mathcal{A}(m, N)} r_x^{-n}$ for $n \ge 1$. -/
noncomputable def verlindeSum (n N m : ℕ) : ℝ :=
  if n = 0 then 2 * (alcoveCard N m : ℝ)
  else 2 * (verlindeScale N m : ℝ) ^ n * ∑ x ∈ alcove m N, (alcoveRoot m x ^ n)⁻¹

theorem verlindeSum_def (n N m : ℕ) :
    verlindeSum n N m =
      if n = 0 then 2 * (alcoveCard N m : ℝ)
      else 2 * (verlindeScale N m : ℝ) ^ n * ∑ x ∈ alcove m N, (alcoveRoot m x ^ n)⁻¹ := by
  rfl

@[simp]
theorem verlindeSum_zero (N m : ℕ) : verlindeSum 0 N m = 2 * (alcoveCard N m : ℝ) := by
  rfl

theorem verlindeSum_of_ne_zero {n : ℕ} (hn : n ≠ 0) (N m : ℕ) :
    verlindeSum n N m =
      2 * (verlindeScale N m : ℝ) ^ n * ∑ x ∈ alcove m N, (alcoveRoot m x ^ n)⁻¹ := by
  simp [verlindeSum, hn]

/-- Uniform summation formula $V_n(N, m) = 2 c_{N, m}^n \sum_{x \in \mathcal{A}(m, N)} r_x^{-n}$
valid for all $n \ge 0$ whenever $m \ge 1$. -/
theorem verlindeSum_eq_sum {m : ℕ} (hm : 1 ≤ m) (n N : ℕ) :
    verlindeSum n N m =
      2 * (verlindeScale N m : ℝ) ^ n * ∑ x ∈ alcove m N, (alcoveRoot m x ^ n)⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    simp [card_alcove hm]
  · exact verlindeSum_of_ne_zero hn N m

/-- Equivalence of `verlindeSum` for $n \ge 1$ with the defining trigonometric product sum
$2 (N m^{N-1})^n \sum_{x \in \mathcal{A}(m, N)} \prod_{a < b} (2 \sin(\pi(x_b - x_a)/m))^{-2n}$. -/
theorem verlindeSum_eq_trig_prod {n : ℕ} (hn : 1 ≤ n) (N m : ℕ) :
    verlindeSum n N m =
      2 * ((N * m ^ (N - 1) : ℕ) : ℝ) ^ n *
        ∑ x ∈ alcove m N, ∏ a : Fin N, ∏ b ∈ Finset.Ioi a,
          ((2 * Real.sin (Real.pi * ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) /
            (m : ℝ))) ^ (2 * n))⁻¹ := by
  rw [verlindeSum_of_ne_zero (by omega), verlindeScale_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [alcoveRoot_def, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  congr 1
  have hsq : (4 : ℝ) * Real.sin (Real.pi * ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) /
      (m : ℝ)) ^ 2 =
      (2 * Real.sin (Real.pi * ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) / (m : ℝ))) ^ 2 := by
    ring
  rw [hsq, ← pow_mul]

/-! ### Characteristic polynomial $D_N(w)$, generating-function polynomials, and Binet data -/

/-- The characteristic root polynomial $D_N(w) = \prod_{x \in \mathcal{A}(m, N)} (w - r_x)$. -/
noncomputable def verlindePoly (m N : ℕ) : ℝ[X] :=
  ∏ x ∈ alcove m N, (X - C (alcoveRoot m x))

theorem verlindePoly_def (m N : ℕ) :
    verlindePoly m N = ∏ x ∈ alcove m N, (X - C (alcoveRoot m x)) := by
  rfl

/-- `verlindePoly m N` is always monic. -/
theorem monic_verlindePoly (m N : ℕ) : (verlindePoly m N).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- For $m \ge 1$, the degree of `verlindePoly m N` equals $M_N(m) = \binom{m-1}{N-1}$. -/
theorem natDegree_verlindePoly {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (verlindePoly m N).natDegree = alcoveCard N m := by
  rw [verlindePoly, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp [card_alcove hm]

/-- The rescaled denominator polynomial $Q_N(\tau) = D_N(c_{N, m} \tau)$. -/
noncomputable def verlindeDenomPoly (m N : ℕ) : ℝ[X] :=
  (verlindePoly m N).comp (C (verlindeScale N m : ℝ) * X)

theorem verlindeDenomPoly_def (m N : ℕ) :
    verlindeDenomPoly m N = (verlindePoly m N).comp (C (verlindeScale N m : ℝ) * X) := by
  rfl

/-- The rescaled numerator polynomial
$P_N(\tau) = 2 (M_N(m) D_N(c_{N, m} \tau) - c_{N, m} \tau D_N'(c_{N, m} \tau))$. -/
noncomputable def verlindeNumerPoly (m N : ℕ) : ℝ[X] :=
  C 2 * (C (alcoveCard N m : ℝ) * verlindeDenomPoly m N -
    C (verlindeScale N m : ℝ) * X *
      (verlindePoly m N).derivative.comp (C (verlindeScale N m : ℝ) * X))

theorem verlindeNumerPoly_def (m N : ℕ) :
    verlindeNumerPoly m N =
      C 2 * (C (alcoveCard N m : ℝ) * verlindeDenomPoly m N -
        C (verlindeScale N m : ℝ) * X *
          (verlindePoly m N).derivative.comp (C (verlindeScale N m : ℝ) * X)) := by
  rfl

/-- The finite set of distinct values among $\{r_x\}_{x \in \mathcal{A}(m, N)}$. -/
noncomputable def distinctRoots (m N : ℕ) : Finset ℝ :=
  (alcove m N).image (alcoveRoot m)

theorem distinctRoots_def (m N : ℕ) : distinctRoots m N = (alcove m N).image (alcoveRoot m) := by
  rfl

@[simp]
theorem mem_distinctRoots_iff {m N : ℕ} {a : ℝ} :
    a ∈ distinctRoots m N ↔ ∃ x ∈ alcove m N, alcoveRoot m x = a := by
  exact Finset.mem_image

/-- The multiplicity $\mu(a) = |\{x \in \mathcal{A}(m, N) : r_x = a\}|$ of a root value $a$. -/
noncomputable def rootMult (m N : ℕ) (a : ℝ) : ℕ :=
  ((alcove m N).filter fun x ↦ alcoveRoot m x = a).card

theorem rootMult_def (m N : ℕ) (a : ℝ) :
    rootMult m N a = ((alcove m N).filter fun x ↦ alcoveRoot m x = a).card := by
  rfl

/-- The number $K_{\min}(N, m)$ of distinct values among $\{r_x\}_{x \in \mathcal{A}(m, N)}$. -/
noncomputable def kMin (N m : ℕ) : ℕ :=
  (distinctRoots m N).card

theorem kMin_def (N m : ℕ) : kMin N m = (distinctRoots m N).card := by
  rfl

/-- The rescaled reciprocal $y_a = c_{N, m} / a$ appearing in the Binet formula. -/
noncomputable def binetBase (m N : ℕ) (a : ℝ) : ℝ :=
  (verlindeScale N m : ℝ) / a

theorem binetBase_def (m N : ℕ) (a : ℝ) : binetBase m N a = (verlindeScale N m : ℝ) / a := by
  rfl

end Papers.arxiv_2609_36088
