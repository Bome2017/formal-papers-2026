module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.ArithModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Matrix-Polynomial Multiplication in Characteristic ≠ 2 (Schönhage–Strassen)

This module formalizes radix-2 Schönhage–Strassen negacyclic matrix-polynomial multiplication in
`FreeM (FieldOpQuery F)` over any field `F` with `(2 : F) ≠ 0`, parameterized by
`HasMatMulBound F ω c` (`ω ≥ 2`, `c ≥ 1`):

- `negConv`: exact negacyclic convolution in `M_s(F)[Y] / (Y^{2^b} + 1)`.
- `mulYShift`, `mulYShiftM`: zero-multiplication cyclic monomial shift `A(Y) ↦ Y^t A(Y)` modulo
  `Y^{2^b} + 1` in at most `2^b * s^2` field negations.
- `dft2`, `fft2M`: radix-2 Cooley–Tukey FFT over `M_s(F)[Y] / (Y^{2^{d'}} + 1)` in
  `O(k * 2^k * 2^{d'} * s^2)` field operations, with exact orthogonality and convolution theorems.
- `negConvFastM`: recursive Schönhage–Strassen negacyclic matrix-polynomial multiplication in
  `O(2^b * (b + 1)^3 * c * s^ω)` field operations.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Negacyclic sign-shift algebra on `Fin (2^b) → Matrix (Fin s) (Fin s) F` -/

/-- Monomial reduction of `X * Y^e` modulo `Y^N + 1` evaluated at degree `k < N`. -/
@[expose] def negSignTerm {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (X : R) : R :=
  if e % (2 * N) = k.1 then X
  else if e % (2 * N) = k.1 + N then -X
  else 0

/-- `negSignTerm` vanishes on `0`. -/
theorem negSignTerm_zero_val {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) :
    negSignTerm e k (0 : R) = 0 := by simp [negSignTerm]

/-- For `e < N`, `negSignTerm e k X` reduces to `if e = k then X else 0`. -/
theorem negSignTerm_of_lt {R : Type*} [Ring R] {N : ℕ} {e : ℕ} (he : e < N) (k : Fin N) (X : R) :
    negSignTerm e k X = if e = k.1 then X else 0 := by
  simp only [negSignTerm, Nat.mod_eq_of_lt (show e < 2 * N by omega),
    ite_eq_right (show e ≠ k.1 + N by omega)]

private theorem negSignTerm_apply {α R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (f : α → R)
    (x : α) : negSignTerm e k f x = negSignTerm e k (f x) := by
  unfold negSignTerm; split_ifs <;> rfl

private theorem add_mul_mod_zero (a b c m : ℕ) (hb : b % m = 0) : (a + b * c) % m = a % m := by
  rw [Nat.add_mod, Nat.mul_mod, hb, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]

private theorem negSignTerm_add_val {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (X Y : R) :
    negSignTerm e k (X + Y) = negSignTerm e k X + negSignTerm e k Y := by
  simp only [negSignTerm]; split_ifs <;> abel

private theorem negSignTerm_neg_val {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (X : R) :
    negSignTerm e k (-X) = -negSignTerm e k X := by simp only [negSignTerm]; split_ifs <;> simp

private theorem negSignTerm_sum_val {R : Type*} [Ring R] {ι : Type*} {N : ℕ}
    (s : Finset ι) (e : ℕ) (k : Fin N) (f : ι → R) :
    negSignTerm e k (∑ i ∈ s, f i) = ∑ i ∈ s, negSignTerm e k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negSignTerm_zero_val]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, negSignTerm_add_val, ih]

private theorem negSignTerm_mul_left {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (A B : R) :
    negSignTerm e k (A * B) = A * negSignTerm e k B := by unfold negSignTerm; split_ifs <;> simp

private theorem negSignTerm_mul_right {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (A B : R) :
    negSignTerm e k (A * B) = negSignTerm e k A * B := by unfold negSignTerm; split_ifs <;> simp

private theorem negSignTerm_add_N {R : Type*} [Ring R] {N : ℕ} (e : ℕ) (k : Fin N) (X : R) :
    negSignTerm (e + N) k X = -negSignTerm e k X := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k)
  have hlt : e % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  have hmod : (e + N) % (2 * N) =
      if e % (2 * N) < N then e % (2 * N) + N else e % (2 * N) - N := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show N < 2 * N by omega)]
    by_cases h : e % (2 * N) < N
    · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h,
        show e % (2 * N) + N = (e % (2 * N) - N) + 2 * N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [negSignTerm, hmod]
  have hk : k.1 < N := k.2
  by_cases h : e % (2 * N) < N
  · rw [ite_eq_left h]
    by_cases h1 : e % (2 * N) = k.1
    · simp only [ite_eq_left h1, ite_eq_right (show ¬ e % (2 * N) + N = k.1 by omega),
        ite_eq_left (show e % (2 * N) + N = k.1 + N by omega)]
    · simp only [ite_eq_right h1, ite_eq_right (show ¬ e % (2 * N) + N = k.1 by omega),
        ite_eq_right (show ¬ e % (2 * N) + N = k.1 + N by omega),
        ite_eq_right (show ¬ e % (2 * N) = k.1 + N by omega), neg_zero]
  · rw [ite_eq_right h]
    by_cases h2 : e % (2 * N) = k.1 + N
    · simp only [ite_eq_left h2, ite_eq_left (show e % (2 * N) - N = k.1 by omega),
        ite_eq_right (show ¬ e % (2 * N) = k.1 by omega), neg_neg]
    · simp only [ite_eq_right h2, ite_eq_right (show ¬ e % (2 * N) - N = k.1 by omega),
        ite_eq_right (show ¬ e % (2 * N) - N = k.1 + N by omega),
        ite_eq_right (show ¬ e % (2 * N) = k.1 by omega), neg_zero]

private theorem negSignTerm_comp {R : Type*} [Ring R] {N : ℕ} (e₁ e₂ : ℕ) (k : Fin N) (X : R) :
    (∑ w : Fin N, negSignTerm (w.1 + e₂) k (negSignTerm e₁ w X)) =
      negSignTerm (e₁ + e₂) k X := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k)
  set u := e₁ % (2 * N)
  have hu : u < 2 * N := Nat.mod_lt _ (by omega)
  have heq_mod : (u + e₂) % (2 * N) = (e₁ + e₂) % (2 * N) := by
    simp [u, Nat.add_mod]
  by_cases hlt : u < N
  · rw [Finset.sum_eq_single ⟨u, hlt⟩]
    · have ht : negSignTerm e₁ ⟨u, hlt⟩ X = X := by
        simp only [negSignTerm, show e₁ % (2 * N) = u from rfl, ite_true]
      rw [ht]
      simp only [negSignTerm, heq_mod]
    · intro w _ hw
      have h1 : u ≠ w.1 := fun h => hw (Fin.ext h.symm)
      have h2 : u ≠ w.1 + N := by omega
      have ht : negSignTerm e₁ w X = 0 := by
        simp only [negSignTerm, show e₁ % (2 * N) = u from rfl, ite_eq_right h1, ite_eq_right h2]
      rw [ht, negSignTerm_zero_val]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hge : u - N < N := by omega
    rw [Finset.sum_eq_single ⟨u - N, hge⟩]
    · have h1 : u ≠ u - N := by omega
      have h2 : u = u - N + N := by omega
      have ht : negSignTerm e₁ ⟨u - N, hge⟩ X = -X := by
        simp only [negSignTerm, show e₁ % (2 * N) = u from rfl, ite_eq_right h1, ite_eq_left h2]
      rw [ht, negSignTerm_neg_val]
      have hadd : (u - N + e₂) + N = u + e₂ := by omega
      have hstep := negSignTerm_add_N (u - N + e₂) k X
      rw [hadd] at hstep
      have hstep2 : -negSignTerm (u - N + e₂) k X = negSignTerm (u + e₂) k X := hstep.symm
      rw [hstep2]
      simp only [negSignTerm, heq_mod]
    · intro w _ hw
      have h1 : u ≠ w.1 := by have := w.2; omega
      have h2 : u ≠ w.1 + N := fun h => hw (Fin.ext (by dsimp only; omega))
      have ht : negSignTerm e₁ w X = 0 := by
        simp only [negSignTerm, show e₁ % (2 * N) = u from rfl, ite_eq_right h1, ite_eq_right h2]
      rw [ht, negSignTerm_zero_val]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Negacyclic convolution in `M_s(F)[Y] / (Y^{2^b} + 1)`. -/
@[expose] def negConv {R : Type*} [Ring R] (b : ℕ) (A B : Fin (2 ^ b) → R) : Fin (2 ^ b) → R :=
  fun k => ∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (i.1 + j.1) k (A i * B j)

/-- Coefficient formula for `negConv`. -/
theorem negConv_apply {R : Type*} [Ring R] (b : ℕ) (A B : Fin (2 ^ b) → R) (k : Fin (2 ^ b)) :
    negConv b A B k = ∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (i.1 + j.1) k (A i * B j) :=
  rfl

/-- Monomial shift `A(Y) ↦ Y^t * A(Y)` in `M_s(F)[Y] / (Y^{2^b} + 1)`. -/
def mulYShift {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 ^ b) → R) : Fin (2 ^ b) → R :=
  fun k =>
    let N := 2 ^ b
    let u := (k.1 + (2 * N - t % (2 * N))) % (2 * N)
    if h : u < N then A ⟨u, h⟩
    else -A ⟨u - N, by
      have : u < 2 * N := Nat.mod_lt _ (by positivity)
      omega⟩

/-- Sum characterization: `(mulYShift b t A) k = ∑ i, negSignTerm (i + t) k (A i)`. -/
theorem mulYShift_eq_sum {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 ^ b) → R) (k : Fin (2 ^ b)) :
    mulYShift b t A k = ∑ i : Fin (2 ^ b), negSignTerm (i.1 + t) k (A i) := by
  let N := 2 ^ b
  have hN : 0 < N := pow_pos (by norm_num) b
  let u := (k.1 + (2 * N - t % (2 * N))) % (2 * N)
  have hu : u < 2 * N := Nat.mod_lt _ (by omega)
  have ht : t % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  have hk : k.1 < N := k.2
  have hmod_iff : ∀ x : ℕ, x < 2 * N → ((x + t) % (2 * N) = k.1 ↔ x = u) := by
    intro x hx
    constructor
    · intro h
      have h1 : (x + t % (2 * N)) % (2 * N) = k.1 := by simpa [Nat.add_mod] using h
      have h2 : (x + t % (2 * N) + (2 * N - t % (2 * N))) % (2 * N) = u := by
        rw [Nat.add_mod, h1, Nat.add_mod_mod]
      have h3 : x + t % (2 * N) + (2 * N - t % (2 * N)) = x + 2 * N := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hx] at h2
      exact h2
    · intro h
      subst h
      have h1 : (u + t) % (2 * N) = (u + t % (2 * N)) % (2 * N) := by simp [Nat.add_mod]
      rw [h1]
      have h2 : (u + t % (2 * N)) % (2 * N) =
          (k.1 + (2 * N - t % (2 * N)) + t % (2 * N)) % (2 * N) := by
        simp [u, Nat.add_mod]
      rw [h2]
      have h3 : k.1 + (2 * N - t % (2 * N)) + t % (2 * N) = k.1 + 2 * N := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod_iff_N : ∀ x : ℕ, x < 2 * N → ((x + t) % (2 * N) = k.1 + N ↔ (x + N) % (2 * N) = u) := by
    intro x hx
    have h := hmod_iff ((x + N) % (2 * N)) (Nat.mod_lt _ (by omega))
    have hlhs : ((x + N) % (2 * N) + t) % (2 * N) = ((x + t) % (2 * N) + N) % (2 * N) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((x + t) % (2 * N)), Nat.mod_mod,
        ← Nat.add_mod]
      congr 1; omega
    rw [← h, hlhs]
    have hm : (x + t) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
    constructor
    · intro h'
      rw [h']
      have hsub : k.1 + N + N = k.1 + 2 * N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · intro h'
      by_cases hlt : (x + t) % (2 * N) < N
      · rw [Nat.mod_eq_of_lt (by omega)] at h'; omega
      · have hsub : (x + t) % (2 * N) + N = ((x + t) % (2 * N) - N) + 2 * N := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h'; omega
  simp only [mulYShift]
  change (if h : u < N then A ⟨u, h⟩ else -A ⟨u - N, by omega⟩) = _
  by_cases hlt : u < N
  · rw [dite_eq_left hlt, Finset.sum_eq_single ⟨u, hlt⟩]
    · have h1 : (u + t) % (2 * 2 ^ b) = k.1 := (hmod_iff u (by omega)).mpr rfl
      simp [negSignTerm, h1]
    · intro i _ hi
      have h1 : (i.1 + t) % (2 * 2 ^ b) ≠ k.1 := fun h =>
        hi (Fin.ext ((hmod_iff i.1 (by omega)).mp h))
      have h2 : (i.1 + t) % (2 * 2 ^ b) ≠ k.1 + 2 ^ b := fun h => by
        have h' := (hmod_iff_N i.1 (by omega)).mp h
        rw [Nat.mod_eq_of_lt (by omega)] at h'; omega
      simp [negSignTerm, h1, h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hlt]
    have hge : u - N < N := by omega
    rw [Finset.sum_eq_single ⟨u - N, hge⟩]
    · have h1 : (u - N + t) % (2 * 2 ^ b) ≠ k.1 := fun h => by
        have := (hmod_iff (u - N) (by omega)).mp h; omega
      have h2 : (u - N + t) % (2 * 2 ^ b) = k.1 + 2 ^ b := by
        apply (hmod_iff_N (u - N) (by omega)).mpr
        have heq : u - N + N = u := by omega
        rw [heq, Nat.mod_eq_of_lt hu]
      simp [negSignTerm, h2]
    · intro i _ hi
      have h1 : (i.1 + t) % (2 * 2 ^ b) ≠ k.1 := fun h => by
        have := (hmod_iff i.1 (by omega)).mp h; omega
      have h2 : (i.1 + t) % (2 * 2 ^ b) ≠ k.1 + 2 ^ b := fun h => by
        have h' := (hmod_iff_N i.1 (by omega)).mp h
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        exact hi (Fin.ext (by dsimp only; omega))
      simp [negSignTerm, h1, h2]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem mulYShift_zero {R : Type*} [Ring R] (b : ℕ) (A : Fin (2 ^ b) → R) :
    mulYShift b 0 A = A := by
  funext k
  rw [mulYShift_eq_sum, Finset.sum_eq_single k]
  · simp [negSignTerm, Nat.mod_eq_of_lt (by have := k.2; omega : k.1 < 2 * 2 ^ b)]
  · intro i _ hi
    have h1 : i.1 % (2 * 2 ^ b) = i.1 := Nat.mod_eq_of_lt (by have := i.2; omega)
    have hne1 : i.1 ≠ k.1 := fun h => hi (Fin.ext h)
    have hne2 : i.1 ≠ k.1 + 2 ^ b := by have := i.2; omega
    simp [negSignTerm, h1, hne1, hne2]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mulYShift_comp {R : Type*} [Ring R] (b t₁ t₂ : ℕ) (A : Fin (2 ^ b) → R) :
    mulYShift b t₁ (mulYShift b t₂ A) = mulYShift b (t₁ + t₂) A := by
  funext k
  simp only [mulYShift_eq_sum, negSignTerm_sum_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negSignTerm_comp, add_assoc, add_comm t₂ t₁]

theorem mulYShift_pow {R : Type*} [Ring R] (b : ℕ) (A : Fin (2 ^ b) → R) :
    mulYShift b (2 ^ b) A = -A := by
  funext k
  rw [mulYShift_eq_sum, Pi.neg_apply]
  have h1 := congrFun (mulYShift_zero b A) k
  rw [mulYShift_eq_sum] at h1
  rw [← h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using negSignTerm_add_N i.1 k (A i)

theorem mulYShift_add {R : Type*} [Ring R] (b t : ℕ) (A B : Fin (2 ^ b) → R) :
    mulYShift b t (A + B) = mulYShift b t A + mulYShift b t B := by
  funext k
  simp [mulYShift_eq_sum, negSignTerm_add_val, Finset.sum_add_distrib]

theorem mulYShift_neg {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 ^ b) → R) :
    mulYShift b t (-A) = -mulYShift b t A := by
  funext k
  simp [mulYShift_eq_sum, negSignTerm_neg_val, Finset.sum_neg_distrib]

theorem mulYShift_smul {F : Type*} [Field F] {s : ℕ} (b t : ℕ) (c : F)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    mulYShift b t (fun i => c • A i) = fun i => c • mulYShift b t A i := by
  funext k
  simp only [mulYShift]
  split_ifs <;> simp

theorem mulYShift_sum {R : Type*} [Ring R] {ι : Type*} (S : Finset ι) (b t : ℕ)
    (f : ι → Fin (2 ^ b) → R) :
    mulYShift b t (∑ i ∈ S, f i) = ∑ i ∈ S, mulYShift b t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      funext k; simp [mulYShift_eq_sum, negSignTerm_zero_val]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mulYShift_add, ih]

theorem mulYShift_mod {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 ^ b) → R) :
    mulYShift b (t % (2 * 2 ^ b)) A = mulYShift b t A := by
  funext k
  simp only [mulYShift, Nat.mod_mod]

theorem negConv_add_left {R : Type*} [Ring R] (b : ℕ) (A₁ A₂ B : Fin (2 ^ b) → R) :
    negConv b (A₁ + A₂) B = negConv b A₁ B + negConv b A₂ B := by
  funext k
  simp [negConv, add_mul, negSignTerm_add_val, Finset.sum_add_distrib]

theorem negConv_add_right {R : Type*} [Ring R] (b : ℕ) (A B₁ B₂ : Fin (2 ^ b) → R) :
    negConv b A (B₁ + B₂) = negConv b A B₁ + negConv b A B₂ := by
  funext k
  simp [negConv, mul_add, negSignTerm_add_val, Finset.sum_add_distrib]

theorem negConv_sum_left {R : Type*} [Ring R] {ι : Type*} (S : Finset ι) (b : ℕ)
    (f : ι → Fin (2 ^ b) → R) (B : Fin (2 ^ b) → R) :
    negConv b (∑ i ∈ S, f i) B = ∑ i ∈ S, negConv b (f i) B := by
  classical
  induction S using Finset.induction_on with
  | empty => funext k; simp [negConv, negSignTerm_zero_val]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, negConv_add_left, ih]

theorem negConv_sum_right {R : Type*} [Ring R] {ι : Type*} (S : Finset ι) (b : ℕ)
    (A : Fin (2 ^ b) → R) (f : ι → Fin (2 ^ b) → R) :
    negConv b A (∑ i ∈ S, f i) = ∑ i ∈ S, negConv b A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext k; simp [negConv, negSignTerm_zero_val]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, negConv_add_right, ih]

theorem negConv_mulYShift_left {R : Type*} [Ring R] (b t : ℕ) (A B : Fin (2 ^ b) → R) :
    negConv b (mulYShift b t A) B = mulYShift b t (negConv b A B) := by
  funext k
  simp only [negConv, mulYShift_eq_sum]
  have h1 : (∑ w : Fin (2 ^ b), ∑ j : Fin (2 ^ b),
      negSignTerm (w.1 + j.1) k ((∑ i : Fin (2 ^ b), negSignTerm (i.1 + t) w (A i)) * B j)) =
      ∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (i.1 + t + j.1) k (A i * B j) := by
    simp only [Finset.sum_mul, negSignTerm_sum_val, ← negSignTerm_mul_right]
    rw [Finset.sum_comm]
    have hsw : ∀ j : Fin (2 ^ b),
        (∑ w : Fin (2 ^ b), ∑ i : Fin (2 ^ b),
          negSignTerm (w.1 + j.1) k (negSignTerm (i.1 + t) w (A i * B j))) =
        ∑ i : Fin (2 ^ b), negSignTerm (i.1 + t + j.1) k (A i * B j) := fun j => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => negSignTerm_comp (i.1 + t) j.1 k (A i * B j)
    simp only [hsw]
    exact Finset.sum_comm
  have h2 : (∑ w : Fin (2 ^ b), negSignTerm (w.1 + t) k
      (∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (i.1 + j.1) w (A i * B j))) =
      ∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (i.1 + t + j.1) k (A i * B j) := by
    simp only [negSignTerm_sum_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [negSignTerm_comp, add_assoc, add_comm j.1 t, ← add_assoc]
  rw [h1, h2]

theorem negConv_mulYShift_right {R : Type*} [Ring R] (b t : ℕ) (A B : Fin (2 ^ b) → R) :
    negConv b A (mulYShift b t B) = mulYShift b t (negConv b A B) := by
  funext k
  simp only [negConv, mulYShift_eq_sum]
  have h1 : (∑ i : Fin (2 ^ b), ∑ w : Fin (2 ^ b),
      negSignTerm (i.1 + w.1) k (A i * ∑ j : Fin (2 ^ b), negSignTerm (j.1 + t) w (B j))) =
      ∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (j.1 + t + i.1) k (A i * B j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, negSignTerm_sum_val, ← negSignTerm_mul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [add_comm i.1] using negSignTerm_comp (j.1 + t) i.1 k (A i * B j)
  have h2 : (∑ w : Fin (2 ^ b), negSignTerm (w.1 + t) k
      (∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (i.1 + j.1) w (A i * B j))) =
      ∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b), negSignTerm (j.1 + t + i.1) k (A i * B j) := by
    simp only [negSignTerm_sum_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [negSignTerm_comp]
    have heq : i.1 + j.1 + t = j.1 + t + i.1 := by omega
    rw [heq]
  rw [h1, h2]

/-! ### Monadic vector-of-matrices helpers in `FreeM (FieldOpQuery F)` -/

/-- Add two negacyclic matrix-polynomials of length `2^b` in `2^b * s^2` field operations. -/
def negPolyAddM {F : Type} {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun k => matAddM (A k) (B k)

theorem eval_negPolyAddM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negPolyAddM A B).eval fieldOpOracle = A + B := by
  funext k; simp [negPolyAddM, eval_seqFinM, eval_matAddM]

theorem countQueries_negPolyAddM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negPolyAddM A B).countQueries fieldOpOracle = 2 ^ b * (s * s) := by
  simp [negPolyAddM, countQueries_seqFinM, countQueries_matAddM]

/-- Subtract two negacyclic matrix-polynomials of length `2^b` in `2^b * s^2` field operations. -/
def negPolySubM {F : Type} {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun k => matSubM (A k) (B k)

theorem eval_negPolySubM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negPolySubM A B).eval fieldOpOracle = A - B := by
  funext k; simp [negPolySubM, eval_seqFinM, eval_matSubM]

theorem countQueries_negPolySubM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negPolySubM A B).countQueries fieldOpOracle = 2 ^ b * (s * s) := by
  simp [negPolySubM, countQueries_seqFinM, countQueries_matSubM]

/-- Scale a negacyclic matrix-polynomial of length `2^b` by a scalar `c : F` in `2^b * s^2` ops. -/
def negPolyScaleM {F : Type} {b s : ℕ} (c : F)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun k => matScaleM c (A k)

theorem eval_negPolyScaleM {F : Type} [Field F] [DecidableEq F] {b s : ℕ} (c : F)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negPolyScaleM c A).eval fieldOpOracle = fun k => c • A k := by
  funext k; simp [negPolyScaleM, eval_seqFinM, eval_matScaleM]

theorem countQueries_negPolyScaleM {F : Type} [Field F] [DecidableEq F] {b s : ℕ} (c : F)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negPolyScaleM c A).countQueries fieldOpOracle = 2 ^ b * (s * s) := by
  simp [negPolyScaleM, countQueries_seqFinM, countQueries_matScaleM]

/-- Apply monomial shift `mulYShift b t` in `FreeM (FieldOpQuery F)` using at most `2^b * s^2`
field negations. -/
def mulYShiftM {F : Type} {b s : ℕ} (t : ℕ)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun k =>
    let N := 2 ^ b
    let u := (k.1 + (2 * N - t % (2 * N))) % (2 * N)
    if h : u < N then pure (A ⟨u, h⟩)
    else matNegM (A ⟨u - N, by
      have : u < 2 * N := Nat.mod_lt _ (by positivity)
      omega⟩)

theorem eval_mulYShiftM {F : Type} [Field F] [DecidableEq F] {b s : ℕ} (t : ℕ)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (mulYShiftM t A).eval fieldOpOracle = mulYShift b t A := by
  funext k
  simp only [mulYShiftM, eval_seqFinM, mulYShift]
  split_ifs <;> simp [eval_matNegM]

theorem countQueries_mulYShiftM_le {F : Type} [Field F] [DecidableEq F] {b s : ℕ} (t : ℕ)
    (A : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (mulYShiftM t A).countQueries fieldOpOracle ≤ 2 ^ b * (s * s) := by
  simp only [mulYShiftM, countQueries_seqFinM]
  calc ∑ k : Fin (2 ^ b), _ ≤ ∑ _k : Fin (2 ^ b), (s * s) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · simp [countQueries_eq_cost_one]
        · exact le_of_eq (countQueries_matNegM _)
    _ = 2 ^ b * (s * s) := by simp

/-! ### Radix-2 Cooley–Tukey FFT over `M_s(F)[Y] / (Y^{2^{d'}} + 1)` -/

/-- Exact radix-2 DFT of length `2^k` over `M_s(F)[Y] / (Y^{2^{d'}} + 1)` with shift step `step`. -/
def dft2 {R : Type*} [Ring R] (d' k step : ℕ)
    (X : Fin (2 ^ k) → Fin (2 ^ d') → R) : Fin (2 ^ k) → Fin (2 ^ d') → R :=
  fun r => ∑ j : Fin (2 ^ k), mulYShift d' (step * r.1 * j.1) (X j)

/-- Cyclic convolution of length `2^k` with coefficients in `M_s(F)[Y] / (Y^{2^{d'}} + 1)`. -/
def cycConvNeg {R : Type*} [Ring R] (d' k : ℕ)
    (X Y : Fin (2 ^ k) → Fin (2 ^ d') → R) : Fin (2 ^ k) → Fin (2 ^ d') → R :=
  fun r => ∑ j : Fin (2 ^ k),
    negConv d' (X j) (Y ⟨(r.1 + (2 ^ k - j.1)) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩)

/-- Fast radix-2 Cooley–Tukey FFT in `FreeM (FieldOpQuery F)`. -/
def fft2M {F : Type} {d' s : ℕ} :
    (k : ℕ) → (step : ℕ) → (Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F) →
    FreeM (FieldOpQuery F) (Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F)
  | 0, _, X => pure X
  | k + 1, step, X => do
      let Xe : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨2 * j.1, by rw [pow_succ']; omega⟩
      let Xo : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩
      let E ← fft2M k (2 * step) Xe
      let O ← fft2M k (2 * step) Xo
      let T ← seqFinM fun r : Fin (2 ^ k) => mulYShiftM (step * r.1) (O r)
      let hi ← seqFinM fun r : Fin (2 ^ k) => negPolyAddM (E r) (T r)
      let lo ← seqFinM fun r : Fin (2 ^ k) => negPolySubM (E r) (T r)
      pure fun r =>
        if h : r.1 < 2 ^ k then hi ⟨r.1, h⟩
        else lo ⟨r.1 - 2 ^ k, by rw [pow_succ'] at r; omega⟩

/-- `fft2M` evaluates to `dft2` whenever `step * 2 ^ (k - 1) ≡ 2 ^ d' (mod 2 * 2 ^ d')`. -/
theorem eval_fft2M {F : Type} [Field F] [DecidableEq F] {d' s : ℕ} :
    ∀ (k step : ℕ), (1 ≤ k → step * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d') →
      ∀ (X : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
        (fft2M k step X).eval fieldOpOracle = dft2 d' k step X
  | 0, _, _, X => by
      funext r
      fin_cases r
      simp [fft2M, dft2, mulYShift_zero]
  | k + 1, step, hstep, X => by
      have hstep_k : step * 2 ^ k % (2 * 2 ^ d') = 2 ^ d' := by simpa using hstep (Nat.succ_pos k)
      have hstep_sub : 1 ≤ k → (2 * step) * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d' := fun hk => by
        have heq : (2 * step) * 2 ^ (k - 1) = step * 2 ^ k := by
          cases k with
          | zero => omega
          | succ k' => simp [pow_succ]; ring
        rw [heq, hstep_k]
      have ihE := eval_fft2M k (2 * step) hstep_sub
        (fun j : Fin (2 ^ k) => X ⟨2 * j.1, by rw [pow_succ']; omega⟩)
      have ihO := eval_fft2M k (2 * step) hstep_sub
        (fun j : Fin (2 ^ k) => X ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)
      simp only [fft2M, eval_bind, ihE, ihO, eval_seqFinM, eval_mulYShiftM, eval_negPolyAddM,
        eval_negPolySubM, eval_pure]
      funext r
      have hsplit : ∀ (f : Fin (2 ^ (k + 1)) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
          (∑ j : Fin (2 ^ (k + 1)), f j) =
            (∑ j : Fin (2 ^ k), f ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
            (∑ j : Fin (2 ^ k), f ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) := by
        intro f
        let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
          { toFun := Sum.elim (fun j => ⟨2 * j.1, by rw [pow_succ']; omega⟩)
              (fun j => ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)
            invFun := fun i => if h : i.1 % 2 = 0 then
              Sum.inl ⟨i.1 / 2, by rw [pow_succ'] at i; omega⟩
              else Sum.inr ⟨i.1 / 2, by rw [pow_succ'] at i; omega⟩
            left_inv := fun x => by
              rcases x with j | j
              · dsimp only [Sum.elim_inl]
                rw [dite_eq_left (show (2 * j.1) % 2 = 0 by omega)]
                exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
              · dsimp only [Sum.elim_inr]
                rw [dite_eq_right (show ¬ (2 * j.1 + 1) % 2 = 0 by omega)]
                exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
            right_inv := fun i => by
              by_cases h : i.1 % 2 = 0
              · dsimp only; rw [dite_eq_left h]; exact Fin.ext (by simp only [Sum.elim_inl]; omega)
              · dsimp only; rw [dite_eq_right h]
                exact Fin.ext (by simp only [Sum.elim_inr]; omega) }
        rw [← e.sum_comp f, Fintype.sum_sum_type]
        rfl
      have h2step : 2 * (step * 2 ^ k) % (2 * 2 ^ d') = 0 := by
        rw [Nat.mul_mod, hstep_k, Nat.mod_mul_mod, Nat.mod_self]
      rw [dft2, hsplit]
      by_cases hr : r.1 < 2 ^ k
      · simp only [dite_eq_left hr, dft2, mulYShift_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have heq : 2 * step * r.1 * j.1 = step * r.1 * (2 * j.1) := by ring
          rw [heq]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mulYShift_comp]
          have heq : step * r.1 + 2 * step * r.1 * j.1 = step * r.1 * (2 * j.1 + 1) := by ring
          rw [heq]
      · simp only [dite_eq_right hr, dft2, mulYShift_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : step * r.1 * (2 * j.1) =
              2 * step * (r.1 - 2 ^ k) * j.1 + 2 * (step * 2 ^ k) * j.1 := by
            have : r.1 = (r.1 - 2 ^ k) + 2 ^ k := by omega
            conv_lhs => rw [this]
            ring
          rw [h1]
          conv_rhs => rw [← mulYShift_mod, add_mul_mod_zero _ _ _ _ h2step, mulYShift_mod]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mulYShift_comp, ← mulYShift_pow d', mulYShift_comp]
          have h1 : step * r.1 * (2 * j.1 + 1) =
              step * (r.1 - 2 ^ k) * (2 * j.1 + 1) + (step * 2 ^ k) * (2 * j.1 + 1) := by
            have : r.1 = (r.1 - 2 ^ k) + 2 ^ k := by omega
            conv_lhs => rw [this]
            ring
          have h2 : step * (r.1 - 2 ^ k) + 2 * step * (r.1 - 2 ^ k) * j.1 =
              step * (r.1 - 2 ^ k) * (2 * j.1 + 1) := by ring
          have hodd : (step * 2 ^ k * (2 * j.1 + 1)) % (2 * 2 ^ d') = 2 ^ d' := by
            rw [Nat.mul_mod, hstep_k, Nat.mul_mod_mod]
            have : 2 ^ d' * (2 * j.1 + 1) = 2 ^ d' + (2 * 2 ^ d') * j.1 := by ring
            have hpos : 0 < 2 ^ d' := by positivity
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [h2, h1, ← mulYShift_mod d' (2 ^ d' + _), ← mulYShift_mod d' (_ + _)]
          congr 1
          rw [Nat.add_mod (step * (r.1 - 2 ^ k) * (2 * j.1 + 1)), hodd, Nat.mod_add_mod, add_comm]

/-- Cost of `fft2M`: at most `3 * k * 2^k * 2^{d'} * (s * s)` field operations. -/
theorem countQueries_fft2M_le {F : Type} [Field F] [DecidableEq F] {d' s : ℕ} :
    ∀ (k step : ℕ) (X : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
      (fft2M k step X).countQueries fieldOpOracle ≤ 3 * k * 2 ^ k * 2 ^ d' * (s * s)
  | 0, _, _ => by simp [fft2M, countQueries]
  | k + 1, step, X => by
      simp only [fft2M, countQueries, cost_bind, cost_seqFinM, cost_pure, add_zero]
      set Xe : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨2 * j.1, by rw [pow_succ']; omega⟩
      set Xo : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩
      have hE : (fft2M k (2 * step) Xe).cost fieldOpOracle (fun _ => (1 : ℕ)) ≤
          3 * k * 2 ^ k * 2 ^ d' * (s * s) := countQueries_fft2M_le k (2 * step) Xe
      have hO : (fft2M k (2 * step) Xo).cost fieldOpOracle (fun _ => (1 : ℕ)) ≤
          3 * k * 2 ^ k * 2 ^ d' * (s * s) := countQueries_fft2M_le k (2 * step) Xo
      set E := (fft2M k (2 * step) Xe).eval fieldOpOracle
      set O := (fft2M k (2 * step) Xo).eval fieldOpOracle
      set T := (seqFinM fun r : Fin (2 ^ k) => mulYShiftM (step * r.1) (O r)).eval fieldOpOracle
      have hT : (∑ r : Fin (2 ^ k),
          (mulYShiftM (step * r.1) (O r)).cost fieldOpOracle (fun _ => (1 : ℕ))) ≤
          2 ^ k * (2 ^ d' * (s * s)) := by
        calc _ ≤ ∑ _r : Fin (2 ^ k), (2 ^ d' * (s * s)) :=
              Finset.sum_le_sum fun r _ => countQueries_mulYShiftM_le (step * r.1) (O r)
          _ = 2 ^ k * (2 ^ d' * (s * s)) := by simp
      have hhi : (∑ r : Fin (2 ^ k),
          (negPolyAddM (E r) (T r)).cost fieldOpOracle (fun _ => (1 : ℕ))) =
          2 ^ k * (2 ^ d' * (s * s)) := by
        simp only [show ∀ r, (negPolyAddM (E r) (T r)).cost fieldOpOracle (fun _ => (1 : ℕ)) =
          2 ^ d' * (s * s) from fun r => countQueries_negPolyAddM _ _]; simp
      have hlo : (∑ r : Fin (2 ^ k),
          (negPolySubM (E r) (T r)).cost fieldOpOracle (fun _ => (1 : ℕ))) =
          2 ^ k * (2 ^ d' * (s * s)) := by
        simp only [show ∀ r, (negPolySubM (E r) (T r)).cost fieldOpOracle (fun _ => (1 : ℕ)) =
          2 ^ d' * (s * s) from fun r => countQueries_negPolySubM _ _]; simp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [hpow]
      have hring : 3 * (k + 1) * (2 * 2 ^ k) * 2 ^ d' * (s * s) =
          3 * k * 2 ^ k * 2 ^ d' * (s * s) + 3 * k * 2 ^ k * 2 ^ d' * (s * s) +
          6 * (2 ^ k * (2 ^ d' * (s * s))) := by ring
      omega

/-- Orthogonality of powers of `Y^step` over `Fin (2^k)`: for `0 < m < 2^k`, the sum vanishes. -/
theorem dft2_ortho {R : Type*} [Ring R] (d' : ℕ) :
    ∀ (k step m : ℕ), (1 ≤ k → step * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d') →
      0 < m → m < 2 ^ k →
      ∀ (A : Fin (2 ^ d') → R),
        (∑ r : Fin (2 ^ k), mulYShift d' (step * r.1 * m) A) = 0
  | 0, _, m, _, hm0, hm1, _ => by omega
  | k + 1, step, m, hstep, hm0, hm1, A => by
      have hstep_k : step * 2 ^ k % (2 * 2 ^ d') = 2 ^ d' := by simpa using hstep (Nat.succ_pos k)
      have h2step : 2 * (step * 2 ^ k) % (2 * 2 ^ d') = 0 := by
        rw [Nat.mul_mod, hstep_k, Nat.mod_mul_mod, Nat.mod_self]
      have hsplit : ∀ (f : Fin (2 ^ (k + 1)) → Fin (2 ^ d') → R),
          (∑ r : Fin (2 ^ (k + 1)), f r) =
            (∑ r : Fin (2 ^ k), f ⟨r.1, by rw [pow_succ']; omega⟩) +
            (∑ r : Fin (2 ^ k), f ⟨r.1 + 2 ^ k, by rw [pow_succ']; omega⟩) := by
        intro f
        let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
          finSumFinEquiv.trans (finCongr (by rw [pow_succ']; omega : 2 ^ k + 2 ^ k = 2 ^ (k + 1)))
        rw [← e.sum_comp f, Fintype.sum_sum_type]
        congr 1
        exact Finset.sum_congr rfl fun r _ => congrArg f (Fin.ext (by simp [e]))
      rw [hsplit]
      by_cases hodd : m % 2 = 1
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r _ => ?_
        have h1 : step * (r.1 + 2 ^ k) * m = step * r.1 * m + (step * 2 ^ k) * m := by ring
        have hodd' : (step * 2 ^ k * m) % (2 * 2 ^ d') = 2 ^ d' := by
          rw [Nat.mul_mod, hstep_k, Nat.mul_mod_mod]
          have hm2 : m = 2 * (m / 2) + 1 := by omega
          have : 2 ^ d' * m = 2 ^ d' + (2 * 2 ^ d') * (m / 2) := by
            conv_lhs => rw [hm2]
            ring
          have hpos : 0 < 2 ^ d' := by positivity
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, ← mulYShift_mod d' (step * r.1 * m + _)]
        have hm' : (step * r.1 * m + (step * 2 ^ k) * m) % (2 * 2 ^ d') =
            (2 ^ d' + step * r.1 * m) % (2 * 2 ^ d') := by
          rw [Nat.add_mod, hodd', Nat.mod_add_mod, add_comm]
        rw [hm', mulYShift_mod, ← mulYShift_comp, mulYShift_pow, add_neg_cancel]
      · set q := m / 2
        have heven : m = 2 * q := by omega
        have hm0' : 0 < q := by omega
        have hm1' : q < 2 ^ k := by rw [pow_succ'] at hm1; omega
        have hstep_sub : 1 ≤ k → (2 * step) * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d' := fun hk => by
          have heq : (2 * step) * 2 ^ (k - 1) = step * 2 ^ k := by
            cases k with
            | zero => omega
            | succ k' => simp [pow_succ]; ring
          rw [heq, hstep_k]
        have hlow : (∑ r : Fin (2 ^ k), mulYShift d' (step * r.1 * m) A) = 0 := by
          have heq : ∀ r : Fin (2 ^ k), step * r.1 * m = (2 * step) * r.1 * q := fun r => by
            rw [heven]; ring
          simpa only [heq] using dft2_ortho d' k (2 * step) q hstep_sub hm0' hm1' A
        have hhi : (∑ r : Fin (2 ^ k), mulYShift d' (step * (r.1 + 2 ^ k) * m) A) =
            ∑ r : Fin (2 ^ k), mulYShift d' (step * r.1 * m) A := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have h1 : step * (r.1 + 2 ^ k) * m = step * r.1 * m + 2 * (step * 2 ^ k) * q := by
            rw [heven]; ring
          rw [h1, ← mulYShift_mod d' (step * r.1 * m + _), add_mul_mod_zero _ _ _ _ h2step,
            mulYShift_mod]
        rw [hhi, hlow, add_zero]

/-- Convolution theorem for `dft2`. -/
theorem dft2_cycConvNeg {R : Type*} [Ring R] (d' k step : ℕ)
    (hstep : step * 2 ^ k % (2 * 2 ^ d') = 0)
    (X Y : Fin (2 ^ k) → Fin (2 ^ d') → R) (r : Fin (2 ^ k)) :
    dft2 d' k step (cycConvNeg d' k X Y) r =
      negConv d' (dft2 d' k step X r) (dft2 d' k step Y r) := by
  simp only [dft2, cycConvNeg, mulYShift_sum]
  simp only [negConv_sum_left]
  simp only [negConv_sum_right, negConv_mulYShift_left, negConv_mulYShift_right, mulYShift_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let e : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
    { toFun := fun i => ⟨(i.1 + (2 ^ k - j.1)) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      invFun := fun t => ⟨(t.1 + j.1) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h : i.1 + (2 ^ k - j.1) + j.1 = i.1 + 2 ^ k := by have := j.2; omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun t => by
        apply Fin.ext
        dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h : t.1 + j.1 + (2 ^ k - j.1) = t.1 + 2 ^ k := by have := j.2; omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt t.2] }
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : (e.symm t).1 = (t.1 + j.1) % 2 ^ k := rfl
  have h3 : (⟨((e.symm t).1 + (2 ^ k - j.1)) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ :
      Fin (2 ^ k)) = t := e.apply_symm_apply t
  rw [h3, h1, ← mulYShift_mod d' (step * r.1 * _), ← mulYShift_mod d' (step * r.1 * t.1 + _)]
  congr 1
  have hsum : step * r.1 * t.1 + step * r.1 * j.1 = step * r.1 * (t.1 + j.1) := by ring
  rw [hsum]
  have hdiv : t.1 + j.1 = (t.1 + j.1) % 2 ^ k + 2 ^ k * ((t.1 + j.1) / 2 ^ k) :=
    (Nat.mod_add_div (t.1 + j.1) (2 ^ k)).symm
  have hmul : step * r.1 * (t.1 + j.1) =
      step * r.1 * ((t.1 + j.1) % 2 ^ k) + (step * 2 ^ k) * (r.1 * ((t.1 + j.1) / 2 ^ k)) := by
    conv_lhs => rw [hdiv]
    ring
  rw [hmul, add_mul_mod_zero _ _ _ _ hstep]

/-- Inverse DFT identity: applying `dft2` with opposite step `2 * 2^{d'} - step` scales by `2^k`. -/
theorem dft2_inv {F : Type} [Field F] {d' k s step : ℕ}
    (hstep_le : step ≤ 2 * 2 ^ d')
    (hstep : 1 ≤ k → step * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d')
    (X : Fin (2 ^ k) → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F) (j : Fin (2 ^ k)) :
    dft2 d' k (2 * 2 ^ d' - step) (dft2 d' k step X) j =
      fun idx => ((2 : F) ^ k) • X j idx := by
  have hinv_step : 1 ≤ k → (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d' := fun hk => by
    have h1 := hstep hk
    have hsum : (2 * 2 ^ d' - step) * 2 ^ (k - 1) + step * 2 ^ (k - 1) =
        2 * 2 ^ d' * 2 ^ (k - 1) := by
      rw [← add_mul, Nat.sub_add_cancel hstep_le]
    have hmod0 : ((2 * 2 ^ d' - step) * 2 ^ (k - 1) + step * 2 ^ (k - 1)) % (2 * 2 ^ d') = 0 := by
      rw [hsum, Nat.mul_mod_right]
    rw [Nat.add_mod, h1] at hmod0
    have hlt : (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') < 2 * 2 ^ d' :=
      Nat.mod_lt _ (by positivity)
    by_cases h0 : (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') + 2 ^ d' < 2 * 2 ^ d'
    · rw [Nat.mod_eq_of_lt h0] at hmod0; omega
    · have hsub : (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') + 2 ^ d' =
          ((2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') - 2 ^ d') + 2 * 2 ^ d' := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
  simp only [dft2, mulYShift_sum, mulYShift_comp]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · have hterm : ∀ r : Fin (2 ^ k),
        mulYShift d' ((2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * j.1) (X j) = X j := by
      intro r
      have hsum : (2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * j.1 =
          2 * 2 ^ d' * (j.1 * r.1) := by
        have : (2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * j.1 =
            ((2 * 2 ^ d' - step) + step) * (j.1 * r.1) := by ring
        rw [this, Nat.sub_add_cancel hstep_le]
      rw [hsum, ← mulYShift_mod, Nat.mul_mod_right, mulYShift_zero]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    funext idx
    ext u v
    simp [nsmul_eq_mul]
  · intro i _ hij
    by_cases hlt : j.1 < i.1
    · have hterm : ∀ r : Fin (2 ^ k),
          mulYShift d' ((2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * i.1) (X i) =
            mulYShift d' (step * r.1 * (i.1 - j.1)) (X i) := by
        intro r
        rw [← mulYShift_mod d' (_ + _), ← mulYShift_mod d' (step * r.1 * _)]
        congr 1
        have h1 : (2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * i.1 =
            step * r.1 * (i.1 - j.1) + 2 * 2 ^ d' * (j.1 * r.1) := by
          have hi : i.1 = (i.1 - j.1) + j.1 := by omega
          have hsub : (2 * 2 ^ d' - step) * (j.1 * r.1) + step * (j.1 * r.1) =
              2 * 2 ^ d' * (j.1 * r.1) := by
            rw [← add_mul, Nat.sub_add_cancel hstep_le]
          calc (2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * i.1
              = (2 * 2 ^ d' - step) * (j.1 * r.1) + step * r.1 * ((i.1 - j.1) + j.1) := by
                conv_lhs => rw [hi]
                ring
            _ = step * r.1 * (i.1 - j.1) + ((2 * 2 ^ d' - step) * (j.1 * r.1) +
                  step * (j.1 * r.1)) := by ring
            _ = step * r.1 * (i.1 - j.1) + 2 * 2 ^ d' * (j.1 * r.1) := by rw [hsub]
        rw [h1, Nat.add_mul_mod_self_left]
      simp only [hterm]
      exact dft2_ortho d' k step (i.1 - j.1) hstep (by omega) (by have := i.2; omega) (X i)
    · have hgt : i.1 < j.1 := by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
      have hterm : ∀ r : Fin (2 ^ k),
          mulYShift d' ((2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * i.1) (X i) =
            mulYShift d' ((2 * 2 ^ d' - step) * r.1 * (j.1 - i.1)) (X i) := by
        intro r
        rw [← mulYShift_mod d' (_ + _), ← mulYShift_mod d' ((2 * 2 ^ d' - step) * r.1 * _)]
        congr 1
        have h1 : (2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * i.1 =
            (2 * 2 ^ d' - step) * r.1 * (j.1 - i.1) + 2 * 2 ^ d' * (i.1 * r.1) := by
          have hj : j.1 = (j.1 - i.1) + i.1 := by omega
          have hsub : (2 * 2 ^ d' - step) * (i.1 * r.1) + step * (i.1 * r.1) =
              2 * 2 ^ d' * (i.1 * r.1) := by
            rw [← add_mul, Nat.sub_add_cancel hstep_le]
          calc (2 * 2 ^ d' - step) * j.1 * r.1 + step * r.1 * i.1
              = (2 * 2 ^ d' - step) * ((j.1 - i.1) + i.1) * r.1 + step * (i.1 * r.1) := by
                conv_lhs => rw [hj]
                ring
            _ = (2 * 2 ^ d' - step) * r.1 * (j.1 - i.1) + ((2 * 2 ^ d' - step) * (i.1 * r.1) +
                  step * (i.1 * r.1)) := by ring
            _ = (2 * 2 ^ d' - step) * r.1 * (j.1 - i.1) + 2 * 2 ^ d' * (i.1 * r.1) := by rw [hsub]
        rw [h1, Nat.add_mul_mod_self_left]
      simp only [hterm]
      exact dft2_ortho d' k (2 * 2 ^ d' - step) (j.1 - i.1) hinv_step (by omega)
        (by have := j.2; omega) (X i)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Recursive Schönhage–Strassen negacyclic matrix-polynomial multiplication -/

/-- Sum `m` matrices of size `s × s` sequentially in `m * s^2` field additions. -/
def matSumFinM {F : Type} [Zero F] {s : ℕ} :
    {m : ℕ} → (Fin m → Matrix (Fin s) (Fin s) F) →
    FreeM (FieldOpQuery F) (Matrix (Fin s) (Fin s) F)
  | 0, _ => pure 0
  | _ + 1, f => do
      let tail ← matSumFinM fun i => f i.succ
      matAddM (f 0) tail

theorem eval_matSumFinM {F : Type} [Field F] [DecidableEq F] {s : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Matrix (Fin s) (Fin s) F),
      (matSumFinM f).eval fieldOpOracle = ∑ i : Fin m, f i
  | 0, _ => by simp [matSumFinM]
  | _ + 1, f => by
      simp [matSumFinM, eval_matAddM, eval_matSumFinM, Fin.sum_univ_succ]

theorem countQueries_matSumFinM {F : Type} [Field F] [DecidableEq F] {s : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Matrix (Fin s) (Fin s) F),
      (matSumFinM f).countQueries fieldOpOracle = m * (s * s)
  | 0, _ => by simp [matSumFinM, countQueries]
  | m + 1, f => by
      have ih := countQueries_matSumFinM (fun i : Fin m => f i.succ)
      have hadd := countQueries_matAddM (f 0) ((matSumFinM fun i => f i.succ).eval fieldOpOracle)
      simp only [matSumFinM, countQueries_eq_cost_one, cost_bind] at ih hadd ⊢
      rw [ih, hadd]
      ring

/-- Schoolbook negacyclic matrix-polynomial multiplication (used at base sizes `b ≤ 3`). -/
noncomputable def negConvSchoolbookM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) := do
  let prods ← seqFinM fun i : Fin (2 ^ b) =>
    seqFinM fun j : Fin (2 ^ b) => matMulFastM hmm (A i) (B j)
  seqFinM fun k : Fin (2 ^ b) => do
    let terms ← seqFinM fun i : Fin (2 ^ b) =>
      let idx : Fin (2 ^ b) := ⟨(k.1 + 2 ^ b - i.1) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
      if i.1 ≤ k.1 then pure (prods i idx) else matNegM (prods i idx)
    matSumFinM terms

theorem eval_negConvSchoolbookM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {b s : ℕ}
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    (negConvSchoolbookM hmm A B).eval fieldOpOracle = negConv b A B := by
  funext k
  simp only [negConvSchoolbookM, eval_bind, eval_seqFinM, eval_matMulFastM, eval_matSumFinM,
    negConv]
  refine Finset.sum_congr rfl fun i _ => ?_
  let N := 2 ^ b
  have hN : 0 < N := pow_pos (by norm_num) b
  by_cases hik : i.1 ≤ k.1
  · simp only [ite_eq_left hik, eval_pure]
    have hidx : (k.1 + N - i.1) % N = k.1 - i.1 := by
      have : k.1 + N - i.1 = (k.1 - i.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := k.2; omega)]
    rw [Finset.sum_eq_single ⟨k.1 - i.1, by have := k.2; omega⟩]
    · have heq : (i.1 + (k.1 - i.1)) % (2 * 2 ^ b) = k.1 := by
        have : i.1 + (k.1 - i.1) = k.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by have := k.2; omega)]
      simp only [negSignTerm, ite_eq_left heq]
      congr 2; apply Fin.ext; simpa [N] using hidx
    · intro j _ hj
      have hne1 : (i.1 + j.1) % (2 * 2 ^ b) ≠ k.1 := by
        rw [Nat.mod_eq_of_lt (by have := i.2; have := j.2; omega)]
        intro h; exact hj (Fin.ext (by dsimp only; omega))
      have hne2 : (i.1 + j.1) % (2 * 2 ^ b) ≠ k.1 + 2 ^ b := by
        rw [Nat.mod_eq_of_lt (by have := i.2; have := j.2; omega)]
        have := j.2; omega
      simp only [negSignTerm, ite_eq_right hne1, ite_eq_right hne2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [ite_eq_right hik, eval_matNegM]
    have hidx : (k.1 + N - i.1) % N = k.1 + N - i.1 :=
      Nat.mod_eq_of_lt (by have := k.2; omega)
    rw [Finset.sum_eq_single ⟨k.1 + N - i.1, by have := k.2; omega⟩]
    · have hlt : i.1 + (k.1 + N - i.1) < 2 * N := by have := k.2; omega
      have heq1 : (i.1 + (k.1 + N - i.1)) % (2 * 2 ^ b) ≠ k.1 := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      have heq2 : (i.1 + (k.1 + N - i.1)) % (2 * 2 ^ b) = k.1 + 2 ^ b := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      simp only [negSignTerm, ite_eq_right heq1, ite_eq_left heq2]
      congr 3; apply Fin.ext; simpa [N] using hidx
    · intro j _ hj
      have hlt : i.1 + j.1 < 2 * N := by have := i.2; have := j.2; omega
      have hne1 : (i.1 + j.1) % (2 * 2 ^ b) ≠ k.1 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hne2 : (i.1 + j.1) % (2 * 2 ^ b) ≠ k.1 + 2 ^ b := by
        rw [Nat.mod_eq_of_lt hlt]; intro h; exact hj (Fin.ext (by dsimp only; omega))
      simp only [negSignTerm, ite_eq_right hne1, ite_eq_right hne2]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem countQueries_negConvSchoolbookM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {b s : ℕ} (hs : 1 ≤ s)
    (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    ((negConvSchoolbookM hmm A B).countQueries fieldOpOracle : ℝ) ≤
      3 * ((2 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  simp only [negConvSchoolbookM, countQueries_eq_cost_one, cost_bind, cost_seqFinM]
  have hprods : (((∑ i : Fin (2 ^ b), ∑ j : Fin (2 ^ b),
      (matMulFastM hmm (A i) (B j)).cost fieldOpOracle (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
      ((2 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _i : Fin (2 ^ b), ∑ _j : Fin (2 ^ b), (c * (s : ℝ) ^ ω) :=
          Finset.sum_le_sum fun i _ => by
            rw [Nat.cast_sum]
            exact Finset.sum_le_sum fun j _ => countQueries_matMulFastM_le hmm hs (A i) (B j)
      _ = ((2 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  set prods := (seqFinM fun i : Fin (2 ^ b) =>
    seqFinM fun j : Fin (2 ^ b) => matMulFastM hmm (A i) (B j)).eval fieldOpOracle
  let termP (k i : Fin (2 ^ b)) :=
    let idx : Fin (2 ^ b) := ⟨(k.1 + 2 ^ b - i.1) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
    if i.1 ≤ k.1 then pure (prods i idx) else matNegM (prods i idx)
  have hrest_nat : (∑ k : Fin (2 ^ b),
      ((∑ i : Fin (2 ^ b), (termP k i).cost fieldOpOracle (fun _ => (1 : ℕ))) +
      (matSumFinM ((seqFinM fun i => termP k i).eval fieldOpOracle)).cost
        fieldOpOracle (fun _ => (1 : ℕ)))) ≤ 2 * (2 ^ b) ^ 2 * (s * s) := by
    calc _ ≤ ∑ _k : Fin (2 ^ b), (2 * 2 ^ b * (s * s)) := Finset.sum_le_sum fun k _ => by
          have h1 : (∑ i : Fin (2 ^ b), (termP k i).cost fieldOpOracle (fun _ => (1 : ℕ))) ≤
              2 ^ b * (s * s) := by
            calc _ ≤ ∑ _i : Fin (2 ^ b), (s * s) := Finset.sum_le_sum fun i _ => by
                  dsimp only [termP]; split_ifs
                  · simp
                  · exact le_of_eq (countQueries_matNegM _)
              _ = 2 ^ b * (s * s) := by simp
          calc _ ≤ 2 ^ b * (s * s) + 2 ^ b * (s * s) :=
                Nat.add_le_add h1 (le_of_eq (countQueries_matSumFinM _))
            _ = 2 * 2 ^ b * (s * s) := by ring
      _ = 2 * (2 ^ b) ^ 2 * (s * s) := by simp; ring
  have hrest : (((∑ k : Fin (2 ^ b),
      ((∑ i : Fin (2 ^ b), (termP k i).cost fieldOpOracle (fun _ => (1 : ℕ))) +
      (matSumFinM ((seqFinM fun i => termP k i).eval fieldOpOracle)).cost
        fieldOpOracle (fun _ => (1 : ℕ)))) : ℕ) : ℝ) ≤
      2 * ((2 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
    have hc' := (Nat.cast_le (α := ℝ)).mpr hrest_nat
    push_cast at hc' hsq ⊢
    nlinarith [sq_nonneg ((2 : ℝ) ^ b)]
  rw [Nat.cast_add]
  linarith

private def negConvRecompM {F : Type} {b k d s : ℕ} (hKD : 2 ^ k * 2 ^ d = 2 ^ b)
    (C : Fin (2 ^ k) → Fin (2 ^ (d + 1)) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun idx : Fin (2 ^ b) =>
    let K := 2 ^ k
    let D := 2 ^ d
    let r := idx.1 / D
    let t := idx.1 % D
    have hDpos : 0 < D := pow_pos (by norm_num) d
    have hKpos : 0 < K := pow_pos (by norm_num) k
    have hr : r < K := Nat.div_lt_of_lt_mul (by rw [mul_comm, hKD]; exact idx.2)
    have ht : t < D := Nat.mod_lt _ hDpos
    have ht_lo : t < 2 ^ (d + 1) := by rw [pow_succ']; omega
    have ht_hi : D + t < 2 ^ (d + 1) := by rw [pow_succ']; omega
    if hr0 : r = 0 then
      matSubM (C ⟨0, hKpos⟩ ⟨t, ht_lo⟩) (C ⟨K - 1, Nat.sub_lt hKpos (by norm_num)⟩ ⟨D + t, ht_hi⟩)
    else
      matAddM (C ⟨r, hr⟩ ⟨t, ht_lo⟩) (C ⟨r - 1, by omega⟩ ⟨D + t, ht_hi⟩)

private theorem countQueries_negConvRecompM {F : Type} [Field F] [DecidableEq F]
    {b k d s : ℕ} (hKD : 2 ^ k * 2 ^ d = 2 ^ b)
    (C : Fin (2 ^ k) → Fin (2 ^ (d + 1)) → Matrix (Fin s) (Fin s) F) :
    (negConvRecompM hKD C).countQueries fieldOpOracle = 2 ^ b * (s * s) := by
  simp only [negConvRecompM, countQueries_seqFinM]
  calc _ = ∑ _idx : Fin (2 ^ b), (s * s) := Finset.sum_congr rfl fun idx _ => by
        split_ifs
        · exact countQueries_matSubM _ _
        · exact countQueries_matAddM _ _
    _ = 2 ^ b * (s * s) := by simp

private def negSplitChunks {F : Type} [Zero F] {b k d s : ℕ} (hKD : 2 ^ k * 2 ^ d = 2 ^ b)
    (P : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) :
    Fin (2 ^ k) → Fin (2 ^ (d + 1)) → Matrix (Fin s) (Fin s) F :=
  fun r t =>
    if ht : t.1 < 2 ^ d then
      P ⟨r.1 * 2 ^ d + t.1, by
        have h1 : (r.1 + 1) * 2 ^ d ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_right _ r.2
        have h2 : r.1 * 2 ^ d + 2 ^ d = (r.1 + 1) * 2 ^ d := by ring
        omega⟩
    else 0

/-- Fast recursive Schönhage–Strassen negacyclic matrix-polynomial multiplication in
`M_s(F)[Y] / (Y^{2^b} + 1)` over any field `F` with `(2 : F) ≠ 0`. -/
noncomputable def negConvFastM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} :
    (b : ℕ) → (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) →
    (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F) →
    FreeM (FieldOpQuery F) (Fin (2 ^ b) → Matrix (Fin s) (Fin s) F)
  | b, A, B =>
      if hb : b ≤ 3 then
        negConvSchoolbookM hmm A B
      else do
        let k := b / 2; let d := b - k; let d' := d + 1
        let K := 2 ^ k; let D := 2 ^ d; let ψ := 2 ^ (d' - k); let step := 2 * ψ
        have hKD : K * D = 2 ^ b := by simp only [K, D, ← pow_add]; congr 1; omega
        let At ← seqFinM fun r : Fin K => mulYShiftM (ψ * r.1) (negSplitChunks hKD A r)
        let Bt ← seqFinM fun r : Fin K => mulYShiftM (ψ * r.1) (negSplitChunks hKD B r)
        let Af ← fft2M k step At
        let Bf ← fft2M k step Bt
        let Cf ← seqFinM fun r : Fin K => negConvFastM hmm d' (Af r) (Bf r)
        let Cinv ← fft2M k (2 * 2 ^ d' - step) Cf
        let invK ← invM ((2 : F) ^ k)
        let Csc ← seqFinM fun r : Fin K => negPolyScaleM invK (Cinv r)
        let C ← seqFinM fun r : Fin K =>
          mulYShiftM (2 * 2 ^ d' - (ψ * r.1) % (2 * 2 ^ d')) (Csc r)
        negConvRecompM hKD C
termination_by b => b
decreasing_by
  omega

private theorem negConvFast_cubic_slack {b : ℕ} (hb : 4 ≤ b) :
    2 * (b - b / 2 - 1) ^ 3 + b ≤ (b - 2) ^ 3 := by
  rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : 2 ≤ m := by omega
    rw [show b - b / 2 - 1 = m - 1 by omega, show b - 2 = 2 * (m - 1) by omega]
    zify [show 1 ≤ m by omega]
    have h3 : ((m : ℤ) - 1) ^ 2 ≥ 1 := by nlinarith
    nlinarith
  · have hm2 : 2 ≤ m := by omega
    rw [show b - b / 2 - 1 = m by omega, show b - 2 = 2 * m - 1 by omega]
    zify [show 1 ≤ 2 * m by omega]
    have h3 : (m : ℤ) ^ 2 * ((m : ℤ) - 2) ≥ 0 := by nlinarith
    nlinarith

/-- Exactness of `negConvFastM`: computes `negConv b A B` over every field with `(2 : F) ≠ 0`. -/
theorem eval_negConvFastM {F : Type} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} :
    ∀ (b : ℕ) (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F),
      (negConvFastM hmm b A B).eval fieldOpOracle = negConv b A B := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro A B
      by_cases hb : b ≤ 3
      · rw [negConvFastM, dite_eq_left hb]; exact eval_negConvSchoolbookM hmm A B
      · rw [negConvFastM, dite_eq_right hb]; dsimp only
        set k := b / 2; set d := b - k; set d' := d + 1
        set K := 2 ^ k; set D := 2 ^ d; set ψ := 2 ^ (d' - k); set step := 2 * ψ
        have hk2 : 2 ≤ k := by omega
        have hk_le_d' : k ≤ d' := by omega
        have hd'_lt : d' < b := by omega
        have hKD : K * D = 2 ^ b := by simp only [K, D, ← pow_add]; congr 1; omega
        have hDpos : 0 < D := pow_pos (by norm_num) d
        have hKpos : 0 < K := pow_pos (by norm_num) k
        have h2d'_pos : 0 < 2 ^ d' := pow_pos (by norm_num) d'
        have hψK : ψ * K = 2 ^ d' := by simp only [ψ, K, ← pow_add]; congr 1; omega
        have hstep_pow : step * 2 ^ (k - 1) = 2 ^ d' := by
          simp only [step, ψ]
          have : 2 * 2 ^ (d' - k) * 2 ^ (k - 1) = 2 ^ (1 + (d' - k) + (k - 1)) := by
            rw [pow_add, pow_add, pow_one]
          rw [this]; congr 1; omega
        have hstep_le : step ≤ 2 * 2 ^ d' := by
          have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num); nlinarith
        have hstep_half : 1 ≤ k → step * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d' := fun _ => by
          rw [hstep_pow, Nat.mod_eq_of_lt (by omega)]
        have hstep_inv : 1 ≤ k → (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') = 2 ^ d' := by
          intro hk1; have h1 := hstep_half hk1
          have hsum : (2 * 2 ^ d' - step) * 2 ^ (k - 1) + step * 2 ^ (k - 1) =
              2 * 2 ^ d' * 2 ^ (k - 1) := by rw [← add_mul, Nat.sub_add_cancel hstep_le]
          have hmod0 : ((2 * 2 ^ d' - step) * 2 ^ (k - 1) + step * 2 ^ (k - 1)) %
              (2 * 2 ^ d') = 0 := by rw [hsum, Nat.mul_mod_right]
          rw [Nat.add_mod, h1] at hmod0
          have hlt := Nat.mod_lt ((2 * 2 ^ d' - step) * 2 ^ (k - 1)) (show 0 < 2 * 2 ^ d' by omega)
          by_cases h0 : (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') + 2 ^ d' < 2 * 2 ^ d'
          · rw [Nat.mod_eq_of_lt h0] at hmod0; omega
          · have hsub : (2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') + 2 ^ d' =
                ((2 * 2 ^ d' - step) * 2 ^ (k - 1) % (2 * 2 ^ d') - 2 ^ d') + 2 * 2 ^ d' := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
        have hstep_full : step * 2 ^ k % (2 * 2 ^ d') = 0 := by
          have : step * 2 ^ k = 2 * 2 ^ d' := by simp only [step]; rw [mul_assoc, hψK]
          rw [this, Nat.mod_self]
        set Ac := negSplitChunks hKD A; set Bc := negSplitChunks hKD B
        set At : Fin K → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F :=
          fun r => mulYShift d' (ψ * r.1) (Ac r)
        set Bt : Fin K → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F :=
          fun r => mulYShift d' (ψ * r.1) (Bc r)
        have hrec : ∀ r : Fin K,
            (negConvFastM hmm d' (dft2 d' k step At r) (dft2 d' k step Bt r)).eval fieldOpOracle =
              dft2 d' k step (cycConvNeg d' k At Bt) r := fun r => by
          rw [ih d' hd'_lt, ← dft2_cycConvNeg d' k step hstep_full At Bt r]
        have hinv_scale : ∀ r : Fin K,
            (fun t => ((2 : F) ^ k)⁻¹ •
              dft2 d' k (2 * 2 ^ d' - step) (dft2 d' k step (cycConvNeg d' k At Bt)) r t) =
              cycConvNeg d' k At Bt r := fun r => by
          funext t
          rw [dft2_inv hstep_le hstep_half, smul_smul, inv_mul_cancel₀ (pow_ne_zero k h2), one_smul]
        have hzero_mod : ∀ a : ℕ, (2 * 2 ^ d' - a % (2 * 2 ^ d') + a) % (2 * 2 ^ d') = 0 := by
          intro a; have hlt := Nat.mod_lt a (show 0 < 2 * 2 ^ d' by omega); rw [Nat.add_mod]
          by_cases hz : a % (2 * 2 ^ d') = 0
          · simp [hz]
          · rw [Nat.mod_eq_of_lt (by omega : 2 * 2 ^ d' - a % (2 * 2 ^ d') < 2 * 2 ^ d')]
            have : 2 * 2 ^ d' - a % (2 * 2 ^ d') + a % (2 * 2 ^ d') = 2 * 2 ^ d' := by omega
            rw [this, Nat.mod_self]
        have huntwist : ∀ r : Fin K,
            mulYShift d' (2 * 2 ^ d' - (ψ * r.1) % (2 * 2 ^ d')) (cycConvNeg d' k At Bt r) =
              ∑ i : Fin K, ∑ j : Fin K,
                negSignTerm (N := K) (i.1 + j.1) r (negConv d' (Ac i) (Bc j)) := by
          intro r
          simp only [cycConvNeg, At, Bt, negConv_mulYShift_left, negConv_mulYShift_right,
            mulYShift_sum, mulYShift_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          set j0 : Fin K := ⟨(r.1 + (K - i.1)) % K, Nat.mod_lt _ hKpos⟩
          have hval : (r.1 + (2 ^ k - i.1)) % 2 ^ k = j0.1 := rfl
          by_cases hir : i.1 ≤ r.1
          · have hj0 : j0.1 = r.1 - i.1 := by
              change (r.1 + (K - i.1)) % K = r.1 - i.1
              have h1 : r.1 + (K - i.1) = (r.1 - i.1) + K := by have := i.2; omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r.2; omega)]
            have hsum : ψ * j0.1 + ψ * i.1 = ψ * r.1 := by
              rw [hj0, ← mul_add, Nat.sub_add_cancel hir]
            rw [hval, hsum, ← mulYShift_mod, hzero_mod, mulYShift_zero, Finset.sum_eq_single j0]
            · have heq : (i.1 + j0.1) % (2 * K) = r.1 := by
                rw [hj0, Nat.add_sub_of_le hir, Nat.mod_eq_of_lt (by have := r.2; omega)]
              simp [negSignTerm, heq]
            · intro j _ hj
              have hlt : i.1 + j.1 < 2 * K := by have := i.2; have := j.2; omega
              have h1 : (i.1 + j.1) % (2 * K) ≠ r.1 := by
                rw [Nat.mod_eq_of_lt hlt]; intro h; exact hj (Fin.ext (by omega))
              have h2' : (i.1 + j.1) % (2 * K) ≠ r.1 + K := by
                rw [Nat.mod_eq_of_lt hlt]; have := j.2; omega
              simp only [negSignTerm, ite_eq_right h1, ite_eq_right h2']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hj0 : j0.1 = r.1 + K - i.1 := by
              change (r.1 + (K - i.1)) % K = r.1 + K - i.1
              have h1 : r.1 + (K - i.1) = r.1 + K - i.1 := by have := i.2; omega
              rw [h1, Nat.mod_eq_of_lt (by have := r.2; omega)]
            have hsum : ψ * j0.1 + ψ * i.1 = ψ * r.1 + 2 ^ d' := by
              rw [hj0, ← mul_add]
              have : (r.1 + K - i.1) + i.1 = r.1 + K := by have := i.2; omega
              rw [this, mul_add, hψK]
            have hshiftN : (2 * 2 ^ d' - (ψ * r.1) % (2 * 2 ^ d') + (ψ * r.1 + 2 ^ d')) %
                (2 * 2 ^ d') = 2 ^ d' := by
              rw [← add_assoc, Nat.add_mod, hzero_mod, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt (by omega)]
            rw [hval, hsum, ← mulYShift_mod, hshiftN, mulYShift_pow, Finset.sum_eq_single j0]
            · have hlt : i.1 + j0.1 < 2 * K := by have := r.2; omega
              have h1 : (i.1 + j0.1) % (2 * K) ≠ r.1 := by rw [Nat.mod_eq_of_lt hlt]; omega
              have h2' : (i.1 + j0.1) % (2 * K) = r.1 + K := by rw [Nat.mod_eq_of_lt hlt]; omega
              simp only [negSignTerm, ite_eq_right h1, ite_eq_left h2']
            · intro j _ hj
              have hlt : i.1 + j.1 < 2 * K := by have := i.2; have := j.2; omega
              have h1 : (i.1 + j.1) % (2 * K) ≠ r.1 := by rw [Nat.mod_eq_of_lt hlt]; omega
              have h2' : (i.1 + j.1) % (2 * K) ≠ r.1 + K := by
                rw [Nat.mod_eq_of_lt hlt]; intro h; exact hj (Fin.ext (by omega))
              simp only [negSignTerm, ite_eq_right h1, ite_eq_right h2']
            · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [eval_bind, eval_seqFinM, eval_mulYShiftM, eval_invM, eval_negPolyScaleM]
        have hAf : (fft2M k step At).eval fieldOpOracle = dft2 d' k step At :=
          eval_fft2M k step hstep_half At
        have hBf : (fft2M k step Bt).eval fieldOpOracle = dft2 d' k step Bt :=
          eval_fft2M k step hstep_half Bt
        have hCinv : (fft2M k (2 * 2 ^ d' - step) (dft2 d' k step (cycConvNeg d' k At Bt))).eval
            fieldOpOracle =
            dft2 d' k (2 * 2 ^ d' - step) (dft2 d' k step (cycConvNeg d' k At Bt)) :=
          eval_fft2M k (2 * 2 ^ d' - step) hstep_inv _
        change (negConvRecompM hKD (fun r => mulYShift d' (2 * 2 ^ d' - (ψ * r.1) % (2 * 2 ^ d'))
          (fun t => ((2 : F) ^ k)⁻¹ •
            (fft2M k (2 * 2 ^ d' - step) (fun r' =>
              (negConvFastM hmm d' ((fft2M k step At).eval fieldOpOracle r')
                ((fft2M k step Bt).eval fieldOpOracle r')).eval fieldOpOracle)).eval
              fieldOpOracle r t))).eval fieldOpOracle = negConv b A B
        rw [hAf, hBf]
        simp only [hrec, hCinv, hinv_scale]
        rw [show (fun r : Fin K => mulYShift d' (2 * 2 ^ d' - (ψ * r.1) % (2 * 2 ^ d'))
            (cycConvNeg d' k At Bt r)) =
            (fun r : Fin K => ∑ i : Fin K, ∑ j : Fin K,
              negSignTerm (N := K) (i.1 + j.1) r (negConv d' (Ac i) (Bc j))) from
          funext huntwist]
        simp only [negConvRecompM, eval_seqFinM]
        funext idx
        set r := idx.1 / D; set t := idx.1 % D
        have hr : r < K := Nat.div_lt_of_lt_mul (by rw [mul_comm, hKD]; exact idx.2)
        have ht : t < D := Nat.mod_lt _ hDpos
        have hidx_eq : idx.1 = r * D + t := by
          have := (Nat.div_add_mod idx.1 D).symm; simpa [r, t, mul_comm] using this
        let eKD : Fin K × Fin D ≃ Fin (2 ^ b) :=
          { toFun := fun p => ⟨p.1.1 * D + p.2.1, by
              have h1 : (p.1.1 + 1) * D ≤ K * D := Nat.mul_le_mul_right D p.1.2
              have h2 : p.1.1 * D + D = (p.1.1 + 1) * D := by ring
              omega⟩
            invFun := fun x => (⟨x.1 / D, Nat.div_lt_of_lt_mul (by rw [mul_comm, hKD]; exact x.2)⟩,
              ⟨x.1 % D, Nat.mod_lt _ hDpos⟩)
            left_inv := fun p => by
              apply Prod.ext <;> apply Fin.ext <;> dsimp only
              · rw [Nat.mul_comm p.1.1 D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt p.2.2, add_zero]
              · rw [Nat.mul_comm p.1.1 D, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
            right_inv := fun x => by apply Fin.ext; dsimp only; rw [mul_comm, Nat.div_add_mod] }
        have hchunk_conv : ∀ (i j : Fin K) (w : Fin (2 ^ d')),
            negConv d' (Ac i) (Bc j) w =
              ∑ u : Fin D, ∑ v : Fin D,
                if u.1 + v.1 = w.1 then A (eKD (i, u)) * B (eKD (j, v)) else 0 := by
          intro i j w
          have hD_le : D ≤ 2 ^ d' := by simp only [d', D, pow_succ']; omega
          rw [negConv, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            fun u : Fin D => (⟨u.1, lt_of_lt_of_le u.2 hD_le⟩ : Fin (2 ^ d'))))]
          · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
              fun v : Fin D => (⟨v.1, lt_of_lt_of_le v.2 hD_le⟩ : Fin (2 ^ d'))))]
            · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hlt : u.1 + v.1 < 2 ^ d' := by
                simp only [d', D, pow_succ']; have := u.2; have := v.2; omega
              have hmod : (u.1 + v.1) % (2 * 2 ^ d') = u.1 + v.1 := Nat.mod_eq_of_lt (by omega)
              have hne2 : u.1 + v.1 ≠ w.1 + 2 ^ d' := by omega
              simp only [negSignTerm, hmod, ite_eq_right hne2, Ac, Bc, negSplitChunks,
                dite_eq_left (show u.1 < 2 ^ d from u.2),
                dite_eq_left (show v.1 < 2 ^ d from v.2)]; rfl
            · intro v _ hvn
              have hvge : ¬ v.1 < 2 ^ d := fun hlt =>
                hvn (Finset.mem_image.mpr ⟨⟨v.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp [Bc, negSplitChunks, hvge, negSignTerm_zero_val]
          · intro u _ hun
            have huge : ¬ u.1 < 2 ^ d := fun hlt =>
              hun (Finset.mem_image.mpr ⟨⟨u.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            exact Finset.sum_eq_zero fun v _ => by
              simp [Ac, negSplitChunks, huge, negSignTerm_zero_val]
        have hrhs : negConv b A B idx =
            ∑ i : Fin K, ∑ j : Fin K, ∑ u : Fin D, ∑ v : Fin D,
              negSignTerm (N := 2 ^ b) ((i.1 * D + u.1) + (j.1 * D + v.1)) idx
                (A (eKD (i, u)) * B (eKD (j, v))) := by
          rw [negConv, ← eKD.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hin : ∀ u : Fin D,
              (∑ x : Fin (2 ^ b), negSignTerm ((eKD (i, u)).1 + x.1) idx
                (A (eKD (i, u)) * B x)) =
              ∑ j : Fin K, ∑ v : Fin D,
                negSignTerm ((i.1 * D + u.1) + (j.1 * D + v.1)) idx
                  (A (eKD (i, u)) * B (eKD (j, v))) := fun u => by
            rw [← eKD.sum_comp, Fintype.sum_prod_type]; rfl
          simp only [hin]; exact Finset.sum_comm
        have hdiv_uniq : ∀ (a b' c d' : ℕ), c < D → d' < D →
            (a * D + c = b' * D + d' ↔ a = b' ∧ c = d') := fun a b' c d' hc hd' => by
          constructor
          · intro h
            have hq := congrArg (· / D) h; have hr' := congrArg (· % D) h
            rw [Nat.mul_comm a D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hc, add_zero,
              Nat.mul_comm b' D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hd', add_zero] at hq
            rw [Nat.mul_comm a D, Nat.mul_add_mod, Nat.mod_eq_of_lt hc,
              Nat.mul_comm b' D, Nat.mul_add_mod, Nat.mod_eq_of_lt hd'] at hr'
            exact ⟨hq, hr'⟩
          · rintro ⟨rfl, rfl⟩; rfl
        have hterm_eq : ∀ (i j : Fin K) (u v : Fin D),
            (if hr0 : r = 0 then
              negSignTerm (N := K) (i.1 + j.1) ⟨0, hKpos⟩
                (if u.1 + v.1 = t then A (eKD (i, u)) * B (eKD (j, v)) else 0) -
              negSignTerm (N := K) (i.1 + j.1) ⟨K - 1, Nat.sub_lt hKpos (by norm_num)⟩
                (if u.1 + v.1 = D + t then A (eKD (i, u)) * B (eKD (j, v)) else 0)
            else
              negSignTerm (N := K) (i.1 + j.1) ⟨r, hr⟩
                (if u.1 + v.1 = t then A (eKD (i, u)) * B (eKD (j, v)) else 0) +
              negSignTerm (N := K) (i.1 + j.1) ⟨r - 1, by omega⟩
                (if u.1 + v.1 = D + t then A (eKD (i, u)) * B (eKD (j, v)) else 0)) =
              negSignTerm (N := 2 ^ b) ((i.1 * D + u.1) + (j.1 * D + v.1)) idx
                (A (eKD (i, u)) * B (eKD (j, v))) := by
          intro i j u v
          set X := A (eKD (i, u)) * B (eKD (j, v))
          rw [show (i.1 * D + u.1) + (j.1 * D + v.1) = (i.1 + j.1) * D + (u.1 + v.1) by ring]
          have hij_lt : i.1 + j.1 < 2 * K := by have := i.2; have := j.2; omega
          have huv_lt : u.1 + v.1 < 2 * D := by have := u.2; have := v.2; omega
          have htot_lt : (i.1 + j.1) * D + (u.1 + v.1) < 2 * 2 ^ b := by
            have hij2 : i.1 + j.1 ≤ 2 * K - 2 := by have := i.2; have := j.2; omega
            have h4 : (i.1 + j.1) * D ≤ (2 * K - 2) * D := Nat.mul_le_mul_right D hij2
            have h5 : (2 * K - 2) * D + 2 * D = 2 * 2 ^ b := by
              rw [← add_mul, Nat.sub_add_cancel (by omega), mul_assoc, hKD]
            omega
          have hmod_tot : ((i.1 + j.1) * D + (u.1 + v.1)) % (2 * 2 ^ b) =
              (i.1 + j.1) * D + (u.1 + v.1) := Nat.mod_eq_of_lt htot_lt
          have hmod_ij : (i.1 + j.1) % (2 * K) = i.1 + j.1 := Nat.mod_eq_of_lt hij_lt
          by_cases huv_lo : u.1 + v.1 < D
          · have hne_hi : u.1 + v.1 ≠ D + t := by omega
            have heq1 : (i.1 + j.1) * D + (u.1 + v.1) = idx.1 ↔ i.1 + j.1 = r ∧ u.1 + v.1 = t := by
              rw [hidx_eq]; exact hdiv_uniq (i.1 + j.1) r (u.1 + v.1) t huv_lo ht
            have heq2 : (i.1 + j.1) * D + (u.1 + v.1) = idx.1 + 2 ^ b ↔
                i.1 + j.1 = r + K ∧ u.1 + v.1 = t := by
              have hrK : idx.1 + 2 ^ b = (r + K) * D + t := by rw [hidx_eq, ← hKD]; ring
              rw [hrK]; exact hdiv_uniq (i.1 + j.1) (r + K) (u.1 + v.1) t huv_lo ht
            by_cases huvt : u.1 + v.1 = t
            · by_cases hr0 : r = 0
              · rw [dite_eq_left hr0, ite_eq_left huvt, ite_eq_right hne_hi, negSignTerm_zero_val,
                  sub_zero]
                simp only [negSignTerm, hmod_ij, hmod_tot, heq1, heq2]
                simp only [huvt, and_true, hr0, zero_add]
              · rw [dite_eq_right hr0, ite_eq_left huvt, ite_eq_right hne_hi, negSignTerm_zero_val,
                  add_zero]
                simp only [negSignTerm, hmod_ij, hmod_tot, heq1, heq2]
                simp only [huvt, and_true]
            · by_cases hr0 : r = 0 <;>
                simp [hr0, huvt, hne_hi, negSignTerm, hmod_tot, heq1, heq2]
          · have hne_lo : u.1 + v.1 ≠ t := by omega
            have hrem : u.1 + v.1 - D < D := by omega
            have hrew : (i.1 + j.1) * D + (u.1 + v.1) = (i.1 + j.1 + 1) * D + (u.1 + v.1 - D) := by
              have : (i.1 + j.1 + 1) * D = (i.1 + j.1) * D + D := by ring
              omega
            have heq1 : (i.1 + j.1) * D + (u.1 + v.1) = idx.1 ↔
                i.1 + j.1 + 1 = r ∧ u.1 + v.1 = D + t := by
              rw [hrew, hidx_eq, hdiv_uniq (i.1 + j.1 + 1) r (u.1 + v.1 - D) t hrem ht]
              constructor <;> rintro ⟨h1, h2'⟩ <;> exact ⟨h1, by omega⟩
            have heq2 : (i.1 + j.1) * D + (u.1 + v.1) = idx.1 + 2 ^ b ↔
                i.1 + j.1 + 1 = r + K ∧ u.1 + v.1 = D + t := by
              have hrK : idx.1 + 2 ^ b = (r + K) * D + t := by rw [hidx_eq, ← hKD]; ring
              rw [hrew, hrK, hdiv_uniq (i.1 + j.1 + 1) (r + K) (u.1 + v.1 - D) t hrem ht]
              constructor <;> rintro ⟨h1, h2'⟩ <;> exact ⟨h1, by omega⟩
            by_cases huvt : u.1 + v.1 = D + t
            · by_cases hr0 : r = 0
              · have hne1 : i.1 + j.1 + 1 ≠ r := by omega
                have hneK2 : i.1 + j.1 ≠ K - 1 + K := by omega
                have hiffK : i.1 + j.1 = K - 1 ↔ i.1 + j.1 + 1 = r + K := by omega
                rw [dite_eq_left hr0, ite_eq_right hne_lo, ite_eq_left huvt, negSignTerm_zero_val,
                  zero_sub]
                simp only [negSignTerm, hmod_ij, hmod_tot, heq1, heq2]
                simp only [huvt, and_true, ite_eq_right hne1, ite_eq_right hneK2, hiffK]
                by_cases hK : i.1 + j.1 + 1 = r + K <;> simp [hK]
              · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
                have hiff1 : i.1 + j.1 = r - 1 ↔ i.1 + j.1 + 1 = r := by
                  constructor <;> intro h <;> omega
                have hiff2 : i.1 + j.1 = r - 1 + K ↔ i.1 + j.1 + 1 = r + K := by
                  constructor <;> intro h <;> omega
                rw [dite_eq_right hr0, ite_eq_right hne_lo, ite_eq_left huvt, negSignTerm_zero_val,
                  zero_add]
                simp only [negSignTerm, hmod_ij, hmod_tot, heq1, heq2]
                simp only [huvt, and_true, hiff1, hiff2]
            · by_cases hr0 : r = 0 <;>
                simp [hr0, huvt, hne_lo, negSignTerm, hmod_tot, heq1, heq2]
        rw [hrhs]
        by_cases hr0 : r = 0
        · rw [dite_eq_left (show idx.1 / 2 ^ d = 0 from hr0)]
          simp only [eval_matSubM, Finset.sum_apply, negSignTerm_apply, hchunk_conv,
            negSignTerm_sum_val, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simpa only [dite_eq_left hr0] using hterm_eq i j u v
        · rw [dite_eq_right (show ¬ idx.1 / 2 ^ d = 0 from hr0)]
          simp only [eval_matAddM, Finset.sum_apply, negSignTerm_apply, hchunk_conv,
            negSignTerm_sum_val, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simpa only [dite_eq_right hr0] using hterm_eq i j u v

/-- Worst-case field-operation cost of `negConvFastM`: at most
`24 * 2^b * (max 1 (b - 2))^3 * c * s^ω` for every `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_negConvFastM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {s : ℕ} (hs : 1 ≤ s) :
    ∀ (b : ℕ) (A B : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F),
      ((negConvFastM hmm b A B).countQueries fieldOpOracle : ℝ) ≤
        24 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
  intro b
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  have h1_le_cs : (1 : ℝ) ≤ c * (s : ℝ) ^ ω :=
    (show (1 : ℝ) ≤ ((s * s : ℕ) : ℝ) by exact_mod_cast Nat.mul_pos hs hs).trans hsq
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro A B
      by_cases hb : b ≤ 3
      · rw [negConvFastM, dite_eq_left hb]
        have hsch := countQueries_negConvSchoolbookM_le hmm hω hc hs A B
        have h2b : ((2 ^ b : ℕ) : ℝ) ≤ 8 := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hb
        have hmax1 : (1 : ℝ) ≤ ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 :=
          one_le_pow₀ (by exact_mod_cast le_max_left 1 (b - 2))
        have hnn : 0 ≤ ((2 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by positivity
        nlinarith
      · rw [negConvFastM, dite_eq_right hb]; dsimp only
        set k := b / 2; set d := b - k; set d' := d + 1; set K := 2 ^ k; set D := 2 ^ d
        have hd'_lt : d' < b := by omega
        have hKd' : K * 2 ^ d' = 2 * 2 ^ b := by
          simp only [K, d', pow_succ']; rw [← mul_assoc, mul_comm (2 ^ k) 2, mul_assoc, ← pow_add]
          have hkd : k + d = b := by omega
          rw [hkd]
        have hKd'_R : ((K : ℕ) : ℝ) * ((2 ^ d' : ℕ) : ℝ) = 2 * ((2 ^ b : ℕ) : ℝ) := by
          exact_mod_cast hKd'
        simp only [countQueries_eq_cost_one, cost_bind, cost_seqFinM]
        have hc_shift : ∀ (f : Fin K → ℕ) (X : Fin K → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
            (∑ r : Fin K, (mulYShiftM (f r) (X r)).cost fieldOpOracle (fun _ => (1 : ℕ))) ≤
              2 * 2 ^ b * (s * s) := fun f X => by
          calc _ ≤ ∑ _r : Fin K, (2 ^ d' * (s * s)) :=
                Finset.sum_le_sum fun r _ => countQueries_mulYShiftM_le (f r) (X r)
            _ = K * 2 ^ d' * (s * s) := by simp [mul_assoc]
            _ = 2 * 2 ^ b * (s * s) := by rw [hKd']
        have hc_fft : ∀ (step' : ℕ) (X : Fin K → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
            (fft2M k step' X).cost fieldOpOracle (fun _ => (1 : ℕ)) ≤ 3 * b * 2 ^ b * (s * s) := by
          intro step' X
          have h1 := countQueries_fft2M_le k step' X
          have hk2b : 2 * k ≤ b := by omega
          calc (fft2M k step' X).cost fieldOpOracle (fun _ => (1 : ℕ))
              ≤ 3 * k * (K * 2 ^ d') * (s * s) := by
                simpa [countQueries_eq_cost_one, K, mul_assoc] using h1
            _ = 3 * (2 * k) * 2 ^ b * (s * s) := by rw [hKd']; ring
            _ ≤ 3 * b * 2 ^ b * (s * s) := by
                have := Nat.mul_le_mul_right (2 ^ b * (s * s)) (Nat.mul_le_mul_left 3 hk2b)
                simpa [mul_assoc] using this
        have hc_scale : ∀ (invK : F) (X : Fin K → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
            (∑ r : Fin K, (negPolyScaleM invK (X r)).cost fieldOpOracle (fun _ => (1 : ℕ))) =
              2 * 2 ^ b * (s * s) := fun invK X => by
          simp only [show ∀ r, (negPolyScaleM invK (X r)).cost fieldOpOracle (fun _ => (1 : ℕ)) =
            2 ^ d' * (s * s) from fun r => countQueries_negPolyScaleM invK (X r),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [← mul_assoc, hKd']
        have hc_rec : ∀ (Af Bf : Fin K → Fin (2 ^ d') → Matrix (Fin s) (Fin s) F),
            (((∑ r : Fin K, (negConvFastM hmm d' (Af r) (Bf r)).cost fieldOpOracle
                (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
              48 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (d' - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
          intro Af Bf; rw [Nat.cast_sum]
          calc _ ≤ ∑ _r : Fin K,
                24 * ((2 ^ d' : ℕ) : ℝ) * ((max 1 (d' - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) :=
                Finset.sum_le_sum fun r _ => ih d' hd'_lt (Af r) (Bf r)
            _ = 24 * (((K : ℕ) : ℝ) * ((2 ^ d' : ℕ) : ℝ)) *
                  ((max 1 (d' - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by simp; ring
            _ = 48 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (d' - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
                rw [hKd'_R]; ring
        have hover_R : ((9 * b + 9 : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((s * s : ℕ) : ℝ) + 1 ≤
            24 * (b : ℝ) * ((2 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by
          have hb4 : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 4 ≤ b)
          have h2b1 : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow b 2 (by norm_num)
          have h1 : ((9 * b + 9 : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((s * s : ℕ) : ℝ) ≤
              ((9 * b + 9 : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          have h2' : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by nlinarith
          push_cast at h1 h2' ⊢; nlinarith
        have hslack_R : 2 * ((max 1 (d' - 2) : ℕ) : ℝ) ^ 3 + (b : ℝ) ≤
            ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 := by
          have hnat : 2 * (max 1 (d' - 2)) ^ 3 + b ≤ (max 1 (b - 2)) ^ 3 := by
            rw [show max 1 (d' - 2) = b - b / 2 - 1 by omega, show max 1 (b - 2) = b - 2 by omega]
            exact negConvFast_cubic_slack (by omega)
          exact_mod_cast hnat
        have hstep : ∀ {a1 a2 a3 a4 r a5 a6 a7 a8 a9 : ℕ},
            a1 ≤ 2 * 2 ^ b * (s * s) → a2 ≤ 2 * 2 ^ b * (s * s) →
            a3 ≤ 3 * b * 2 ^ b * (s * s) → a4 ≤ 3 * b * 2 ^ b * (s * s) →
            (r : ℝ) ≤ 48 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (d' - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) →
            a5 ≤ 3 * b * 2 ^ b * (s * s) → a6 = 1 → a7 = 2 * 2 ^ b * (s * s) →
            a8 ≤ 2 * 2 ^ b * (s * s) → a9 = 2 ^ b * (s * s) →
            (((a1 + (a2 + (a3 + (a4 + (r + (a5 + (a6 + (a7 + (a8 + a9))))))))) : ℕ) : ℝ) ≤
              24 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
          intro a1 a2 a3 a4 r a5 a6 a7 a8 a9 h1 h2 h3 h4 hr h5 h6 h7 h8 h9
          have hnat : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤
              (9 * b + 9) * 2 ^ b * (s * s) + 1 := by linarith
          have hover : ((a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 : ℕ) : ℝ) ≤
              24 * (b : ℝ) * ((2 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) :=
            (by exact_mod_cast hnat : _ ≤ _).trans hover_R
          have hmul := mul_le_mul_of_nonneg_left hslack_R
            (show 0 ≤ 24 * ((2 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) by positivity)
          rw [show (((a1 + (a2 + (a3 + (a4 + (r + (a5 + (a6 + (a7 + (a8 + a9))))))))) : ℕ) : ℝ) =
              ((a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 : ℕ) : ℝ) + (r : ℝ) by push_cast; ring]
          linarith
        exact hstep (hc_shift _ _) (hc_shift _ _) (hc_fft _ _) (hc_fft _ _) (hc_rec _ _)
          (hc_fft _ _) (countQueries_invM _) (hc_scale _ _)
          (hc_shift _ _) (countQueries_negConvRecompM _ _)

end Papers.arxiv_2607_05800
