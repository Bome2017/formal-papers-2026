module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07380.HardyBoxes

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifted Multipartite GMNL Witness `I_K` and Biseparable Bound

Formalization of the lifted multipartite Clauser–Horne / Hardy witness `I_K` (`Section 4`) and
the proof that `I_K(P) ≤ 0` for
every biseparable non-signalling `K`-partite behaviour `P ∈ 𝒩²_K` (`Appendix B`) in Bora Ulu,
Mirjam Weilenmann, and Nicolas Brunner, *Multi-copy and
Catalytic Superactivation of Genuine Multipartite Nonlocality* (`arXiv:2609.07380v1`):

1. **Lifted `K`-partite alphabets (`LiftedAlphabet`) and tuple helpers**: Party `0` (`A_1`) has
   binary bit-string alphabet `Fin (K - 1) → Fin 2`, and each remaining party `k + 1` (`A_{k+2}`)
   has binary alphabet `Fin 2`, equipped with diamond-free `Fintype`, `DecidableEq`, `Nonempty`,
   and `CommMonoid` instances plus `liftedZero`, `liftedOne`, `liftedTupleEquiv`,
   `liftedInputTuple`, and `liftedOutputTuple`.
2. **Lifted bipartite marginals `Q^P_k` (`liftedBipartite`) and witness `I_K` (`liftedWitness`)**:
   Marginalizations `Q^P_k(u, v | p, q)` between `A_1` and `A_{k+2}` with linearity and
   nonnegativity, and the `K`-partite witness
   `I_K(P) = ∑ k, I(Q^P_k) + P(0 | 0) - ∑ k, Q^P_k(0, 0 | 0, 0)`.
3. **Biseparable bound (`liftedWitness_bipartitionProd_le_zero`,
   `liftedWitness_le_zero_of_isBiseparableNS`)**: For `2 ≤ K`, every non-signalling bipartition
   product satisfies `I_K(P₁ · P₂) ≤ 0` via the `Q^k = R_k · S_k` factorization, non-signalling
   normalization (handling degenerate `c = 0` marginals explicitly), and `I(Q_tilde) ≤ 0`. By
   linearity, `I_K(P) ≤ 0` for all `P ∈ 𝒩²_K`, so `I_K(P) > 0` certifies `IsGMNL P`.

## Main declarations

- `Papers.arxiv_2609_07380.LiftedAlphabet`, `Papers.arxiv_2609_07380.liftedZero`,
  `Papers.arxiv_2609_07380.liftedOne`, `Papers.arxiv_2609_07380.liftedTupleEquiv`,
  `Papers.arxiv_2609_07380.liftedOutputTuple`, `Papers.arxiv_2609_07380.liftedInputTuple`.
- `Papers.arxiv_2609_07380.liftedBipartite`,
  `Papers.arxiv_2609_07380.liftedBipartite_linear`,
  `Papers.arxiv_2609_07380.liftedBipartite_nonneg`.
- `Papers.arxiv_2609_07380.liftedWitness`,
  `Papers.arxiv_2609_07380.liftedWitness_linear`,
  `Papers.arxiv_2609_07380.liftedWitness_convexComb`,
  `Papers.arxiv_2609_07380.liftedWitness_bipartitionProd_le_zero`,
  `Papers.arxiv_2609_07380.liftedWitness_le_zero_of_isBiseparableNS`,
  `Papers.arxiv_2609_07380.isGMNL_of_liftedWitness_pos`.

## Source correspondence

- `paper__.tex`, Section 4 (lines 291–318, Eq. `\label{marginals}`) and Appendix B
  (`\label{app:lifting}`, lines 467–602).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07380

/-! ### 1. Lifted `K`-partite input/output alphabet `LiftedAlphabet` -/

section LiftedAlphabet

/-- Local input and output alphabet of party `i : Fin K` in the lifted `K`-partite Bell scenario:
party `0` (`A_1`) uses `(K - 1)`-bit strings `Fin (K - 1) → Fin 2`, and each remaining party
`k + 1` uses binary values `Fin 2`. -/
@[expose] def LiftedAlphabet (K : ℕ) (i : Fin K) : Type :=
  match i.1 with
  | 0 => Fin (K - 1) → Fin 2
  | _ + 1 => Fin 2

instance instFintypeLiftedAlphabet (K : ℕ) (i : Fin K) :
    Fintype (LiftedAlphabet K i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin (K - 1) → Fin 2))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype (Fin 2))

instance instDecidableEqLiftedAlphabet (K : ℕ) (i : Fin K) :
    DecidableEq (LiftedAlphabet K i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin (K - 1) → Fin 2))
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))

instance instNonemptyLiftedAlphabet (K : ℕ) (i : Fin K) :
    Nonempty (LiftedAlphabet K i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (Fin (K - 1) → Fin 2))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Nonempty (Fin 2))

instance instCommMonoidLiftedAlphabet (K : ℕ) (i : Fin K) :
    CommMonoid (LiftedAlphabet K i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (CommMonoid (Fin (K - 1) → Fin 2))
  | ⟨_ + 1, _⟩ => inferInstanceAs (CommMonoid (Fin 2))

/-- All-zeros tuple `(0^{K-1}, 0, ..., 0)` in `∀ i : Fin K, LiftedAlphabet K i`. -/
def liftedZero (K : ℕ) (i : Fin K) : LiftedAlphabet K i :=
  match i with
  | ⟨0, _⟩ => fun _ ↦ 0
  | ⟨_ + 1, _⟩ => (0 : Fin 2)

/-- Definitional unfolding of `liftedZero`. -/
theorem liftedZero_def (K : ℕ) :
    liftedZero K = fun i : Fin K ↦ match i with
      | ⟨0, _⟩ => fun _ ↦ 0
      | ⟨_ + 1, _⟩ => (0 : Fin 2) := by rfl

/-- Value of `liftedZero` at party `0`. -/
@[simp] theorem liftedZero_zero (K : ℕ) (h : 0 < K) : liftedZero K ⟨0, h⟩ = fun _ ↦ 0 := by rfl

/-- Value of `liftedZero` at party `k + 1`. -/
@[simp] theorem liftedZero_succ (K k : ℕ) (h : k + 1 < K) :
    liftedZero K ⟨k + 1, h⟩ = (0 : Fin 2) := by rfl

/-- All-ones tuple `(1^{K-1}, 1, ..., 1)` in `∀ i : Fin K, LiftedAlphabet K i`. -/
def liftedOne (K : ℕ) (i : Fin K) : LiftedAlphabet K i :=
  match i with
  | ⟨0, _⟩ => fun _ ↦ 1
  | ⟨_ + 1, _⟩ => (1 : Fin 2)

/-- Definitional unfolding of `liftedOne`. -/
theorem liftedOne_def (K : ℕ) :
    liftedOne K = fun i : Fin K ↦ match i with
      | ⟨0, _⟩ => fun _ ↦ 1
      | ⟨_ + 1, _⟩ => (1 : Fin 2) := by rfl

/-- Value of `liftedOne` at party `0`. -/
@[simp] theorem liftedOne_zero (K : ℕ) (h : 0 < K) : liftedOne K ⟨0, h⟩ = fun _ ↦ 1 := by rfl

/-- Value of `liftedOne` at party `k + 1`. -/
@[simp] theorem liftedOne_succ (K k : ℕ) (h : k + 1 < K) :
    liftedOne K ⟨k + 1, h⟩ = (1 : Fin 2) := by rfl

/-- `liftedOne K i` equals the multiplicative identity `1 : LiftedAlphabet K i`. -/
theorem liftedOne_eq_one (K : ℕ) (i : Fin K) : liftedOne K i = 1 := by
  rcases i with ⟨_ | m, hm⟩ <;> rfl

/-- Equivalence decomposing `∀ i : Fin K, LiftedAlphabet K i` (`0 < K`) into party `0`'s
bit string and the tuple of binary values for parties `1, ..., K - 1`. -/
def liftedTupleEquiv (K : ℕ) (hK : 0 < K) :
    (∀ i : Fin K, LiftedAlphabet K i) ≃ (Fin (K - 1) → Fin 2) × (Fin (K - 1) → Fin 2) where
  toFun t := (t ⟨0, hK⟩, fun k ↦ t ⟨k.1 + 1, by omega⟩)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨m + 1, hm⟩ => p.2 ⟨m, by omega⟩
  left_inv t := funext fun i ↦ by rcases i with ⟨_ | m, hm⟩ <;> rfl
  right_inv p := by ext <;> rfl

/-- Forward evaluation of `liftedTupleEquiv`. -/
@[simp] theorem liftedTupleEquiv_apply (K : ℕ) (hK : 0 < K)
    (t : ∀ i : Fin K, LiftedAlphabet K i) :
    liftedTupleEquiv K hK t = (t ⟨0, hK⟩, fun k ↦ t ⟨k.1 + 1, by omega⟩) := by rfl

/-- Inverse evaluation of `liftedTupleEquiv` at party `0`. -/
@[simp] theorem liftedTupleEquiv_symm_zero (K : ℕ) (hK : 0 < K)
    (p : (Fin (K - 1) → Fin 2) × (Fin (K - 1) → Fin 2)) :
    (liftedTupleEquiv K hK).symm p ⟨0, hK⟩ = p.1 := by rfl

/-- Inverse evaluation of `liftedTupleEquiv` at party `k + 1`. -/
@[simp] theorem liftedTupleEquiv_symm_succ (K : ℕ) (hK : 0 < K)
    (p : (Fin (K - 1) → Fin 2) × (Fin (K - 1) → Fin 2)) (m : ℕ) (hm : m + 1 < K) :
    (liftedTupleEquiv K hK).symm p ⟨m + 1, hm⟩ = p.2 ⟨m, by omega⟩ := by rfl

/-- Lifted output configuration `(a_1, a_{k+1} = v, a_{\not k} = 0)` for `k : Fin (K - 1)`. -/
def liftedOutputTuple (K : ℕ) (k : Fin (K - 1))
    (a₁ : Fin (K - 1) → Fin 2) (v : Fin 2) (i : Fin K) : LiftedAlphabet K i :=
  match i with
  | ⟨0, _⟩ => a₁
  | ⟨m + 1, _⟩ => if m = k.1 then v else (0 : Fin 2)

/-- Definitional unfolding of `liftedOutputTuple`. -/
theorem liftedOutputTuple_def (K : ℕ) (k : Fin (K - 1))
    (a₁ : Fin (K - 1) → Fin 2) (v : Fin 2) :
    liftedOutputTuple K k a₁ v = fun i : Fin K ↦ match i with
      | ⟨0, _⟩ => a₁
      | ⟨m + 1, _⟩ => if m = k.1 then v else (0 : Fin 2) := by rfl

/-- Value of `liftedOutputTuple` at party `0`. -/
@[simp] theorem liftedOutputTuple_zero (K : ℕ) (k : Fin (K - 1))
    (a₁ : Fin (K - 1) → Fin 2) (v : Fin 2) (h : 0 < K) :
    liftedOutputTuple K k a₁ v ⟨0, h⟩ = a₁ := by rfl

/-- Value of `liftedOutputTuple` at party `m + 1`. -/
@[simp] theorem liftedOutputTuple_succ (K : ℕ) (k : Fin (K - 1))
    (a₁ : Fin (K - 1) → Fin 2) (v : Fin 2) (m : ℕ) (hm : m + 1 < K) :
    liftedOutputTuple K k a₁ v ⟨m + 1, hm⟩ = if m = k.1 then v else 0 := by rfl

/-- Evaluating `liftedOutputTuple` at zero arguments yields `liftedZero`. -/
@[simp] theorem liftedOutputTuple_zero_zero (K : ℕ) (k : Fin (K - 1)) :
    liftedOutputTuple K k (fun _ ↦ 0) 0 = liftedZero K := by
  ext i; rcases i with ⟨_ | m, hm⟩
  · rfl
  · simp [liftedOutputTuple_succ]; rfl

/-- `liftedOutputTuple` does not depend on `a₁` at any party `i` with `i.1 ≠ 0`. -/
theorem liftedOutputTuple_eq_of_ne_zero (K : ℕ) (k : Fin (K - 1))
    (a₁ a₁' : Fin (K - 1) → Fin 2) (v : Fin 2) {i : Fin K} (hi : i.1 ≠ 0) :
    liftedOutputTuple K k a₁ v i = liftedOutputTuple K k a₁' v i := by
  rcases i with ⟨_ | m, hm⟩
  · exact absurd rfl hi
  · rfl

/-- `liftedOutputTuple` does not depend on `v` at any party `i` with `i.1 ≠ k.1 + 1`. -/
theorem liftedOutputTuple_eq_of_ne_succ (K : ℕ) (k : Fin (K - 1))
    (a₁ : Fin (K - 1) → Fin 2) (v v' : Fin 2) {i : Fin K} (hi : i.1 ≠ k.1 + 1) :
    liftedOutputTuple K k a₁ v i = liftedOutputTuple K k a₁ v' i := by
  rcases i with ⟨_ | m, hm⟩
  · rfl
  · have hne : m ≠ k.1 := fun h ↦ hi (by simp [h])
    simp [liftedOutputTuple_succ, hne]; rfl

/-- Lifted input configuration `(x_1 = p e_k, x_{k+1} = q, x_{\not k} = 0)` for
`k : Fin (K - 1)`. -/
def liftedInputTuple (K : ℕ) (k : Fin (K - 1)) (p q : Fin 2) (i : Fin K) :
    LiftedAlphabet K i :=
  liftedOutputTuple K k (fun j ↦ if j = k then p else 0) q i

/-- Definitional unfolding of `liftedInputTuple`. -/
theorem liftedInputTuple_def (K : ℕ) (k : Fin (K - 1)) (p q : Fin 2) :
    liftedInputTuple K k p q =
      liftedOutputTuple K k (fun j ↦ if j = k then p else 0) q := by rfl

/-- Value of `liftedInputTuple` at party `0`. -/
@[simp] theorem liftedInputTuple_zero (K : ℕ) (k : Fin (K - 1)) (p q : Fin 2) (h : 0 < K) :
    liftedInputTuple K k p q ⟨0, h⟩ = fun j ↦ if j = k then p else 0 := by rfl

/-- Value of `liftedInputTuple` at party `m + 1`. -/
@[simp] theorem liftedInputTuple_succ (K : ℕ) (k : Fin (K - 1)) (p q : Fin 2)
    (m : ℕ) (hm : m + 1 < K) :
    liftedInputTuple K k p q ⟨m + 1, hm⟩ = if m = k.1 then q else 0 := by rfl

/-- Evaluating `liftedInputTuple` at zero arguments yields `liftedZero`. -/
@[simp] theorem liftedInputTuple_zero_zero (K : ℕ) (k : Fin (K - 1)) :
    liftedInputTuple K k 0 0 = liftedZero K := by
  ext i; rcases i with ⟨_ | m, hm⟩
  · simp [liftedInputTuple_zero]; rfl
  · simp [liftedInputTuple_succ]; rfl

/-- `liftedInputTuple` does not depend on `p` at any party `i` with `i.1 ≠ 0`. -/
theorem liftedInputTuple_eq_of_ne_zero (K : ℕ) (k : Fin (K - 1))
    (p p' q : Fin 2) {i : Fin K} (hi : i.1 ≠ 0) :
    liftedInputTuple K k p q i = liftedInputTuple K k p' q i :=
  liftedOutputTuple_eq_of_ne_zero K k _ _ q hi

/-- `liftedInputTuple` does not depend on `q` at any party `i` with `i.1 ≠ k.1 + 1`. -/
theorem liftedInputTuple_eq_of_ne_succ (K : ℕ) (k : Fin (K - 1))
    (p q q' : Fin 2) {i : Fin K} (hi : i.1 ≠ k.1 + 1) :
    liftedInputTuple K k p q i = liftedInputTuple K k p q' i :=
  liftedOutputTuple_eq_of_ne_succ K k _ q q' hi

end LiftedAlphabet

/-! ### 2. Lifted bipartite quantities `Q^P_k` and `K`-partite witness `I_K` -/

section LiftedWitness

/-- Bipartite marginal quantity `Q^P_k(u, v | p, q)` between party `0` (`A_1`) and party
`k.1 + 1` (`A_{k+2}`), obtained by fixing all remaining inputs and outputs to `0` and summing
over `a_1 : Fin (K - 1) → Fin 2` with `a_1 k = u`. -/
def liftedBipartite (K : ℕ) (_hK : 0 < K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) (k : Fin (K - 1)) :
    Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
  fun out inp ↦ ∑ a₁ : Fin (K - 1) → Fin 2,
    if a₁ k = out 0 then
      P (liftedOutputTuple K k a₁ (out 1)) (liftedInputTuple K k (inp 0) (inp 1))
    else 0

/-- Definitional unfolding of `liftedBipartite`. -/
theorem liftedBipartite_def (K : ℕ) (hK : 0 < K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) (k : Fin (K - 1)) :
    liftedBipartite K hK P k = fun out inp ↦ ∑ a₁ : Fin (K - 1) → Fin 2,
      if a₁ k = out 0 then
        P (liftedOutputTuple K k a₁ (out 1)) (liftedInputTuple K k (inp 0) (inp 1))
      else 0 := by rfl

/-- Pointwise evaluation of `liftedBipartite`. -/
@[simp] theorem liftedBipartite_apply (K : ℕ) (hK : 0 < K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) (k : Fin (K - 1))
    (out inp : Fin 2 → Fin 2) :
    liftedBipartite K hK P k out inp = ∑ a₁ : Fin (K - 1) → Fin 2,
      if a₁ k = out 0 then
        P (liftedOutputTuple K k a₁ (out 1)) (liftedInputTuple K k (inp 0) (inp 1))
      else 0 := by rfl

/-- Explicit evaluation of `liftedBipartite` on binary arguments `![u, v]` and `![p, q]`. -/
theorem liftedBipartite_eval (K : ℕ) (hK : 0 < K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) (k : Fin (K - 1))
    (u v p q : Fin 2) :
    liftedBipartite K hK P k ![u, v] ![p, q] = ∑ a₁ : Fin (K - 1) → Fin 2,
      if a₁ k = u then P (liftedOutputTuple K k a₁ v) (liftedInputTuple K k p q) else 0 := by
  simp

/-- Linearity of `liftedBipartite` under finite linear combinations of behaviours. -/
theorem liftedBipartite_linear {K m : ℕ} (hK : 0 < K) (q : Fin m → ℝ)
    (P : Fin m → Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) (k : Fin (K - 1)) :
    liftedBipartite K hK (fun a x ↦ ∑ l, q l * P l a x) k =
      fun out inp ↦ ∑ l, q l * liftedBipartite K hK (P l) k out inp := by
  ext out inp
  simp only [liftedBipartite_apply]
  have hterm : ∀ a₁ : Fin (K - 1) → Fin 2,
      (if a₁ k = out 0 then
        ∑ l, q l * P l (liftedOutputTuple K k a₁ (out 1))
          (liftedInputTuple K k (inp 0) (inp 1))
      else 0) =
      ∑ l, q l * (if a₁ k = out 0 then
        P l (liftedOutputTuple K k a₁ (out 1)) (liftedInputTuple K k (inp 0) (inp 1))
      else 0) := fun a₁ ↦ by
    by_cases ha : a₁ k = out 0
    · simp only [ha, ↓reduceIte]
    · simp only [ha, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Nonnegativity of `liftedBipartite` whenever `P` is pointwise nonnegative. -/
theorem liftedBipartite_nonneg {K : ℕ} (hK : 0 < K)
    {P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)} (hP : ∀ a x, 0 ≤ P a x)
    (k : Fin (K - 1)) (out inp : Fin 2 → Fin 2) :
    0 ≤ liftedBipartite K hK P k out inp := by
  rw [liftedBipartite_apply]
  refine Finset.sum_nonneg fun a₁ _ ↦ ?_
  split_ifs
  · exact hP _ _
  · exact le_rfl

/-- For any pointwise nonnegative `P`, `P(0 | 0) ≤ Q^P_k(0, 0 | 0, 0)`. -/
theorem le_liftedBipartite_zero_zero {K : ℕ} (hK : 0 < K)
    {P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)} (hP : ∀ a x, 0 ≤ P a x)
    (k : Fin (K - 1)) :
    P (liftedZero K) (liftedZero K) ≤ liftedBipartite K hK P k ![0, 0] ![0, 0] := by
  rw [liftedBipartite_eval]
  have hle := Finset.single_le_sum (f := fun a₁ : Fin (K - 1) → Fin 2 ↦
    if a₁ k = 0 then P (liftedOutputTuple K k a₁ 0) (liftedInputTuple K k 0 0) else 0)
    (fun a₁ _ ↦ by
      split_ifs
      · exact hP _ _
      · exact le_rfl) (Finset.mem_univ (fun _ : Fin (K - 1) ↦ (0 : Fin 2)))
  simpa using hle

/-- Rearrangement `I(Q) - Q(00 | 00) = -Q(01 | 01) - Q(10 | 10) - Q(00 | 11)` for the
bipartite Clauser–Horne / Hardy functional. -/
theorem hardyFunctional_sub_zero_zero
    (Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) :
    hardyFunctional Q - Q ![0, 0] ![0, 0] =
      -Q ![0, 1] ![0, 1] - Q ![1, 0] ![1, 0] - Q ![0, 0] ![1, 1] := by
  rw [hardyFunctional_def]
  ring

/-- Lifted `K`-partite GMNL witness `I_K(P)`:
`I_K(P) = ∑ k, I(Q^P_k) + P(0^{K-1}, 0, ..., 0 | 0^{K-1}, 0, ..., 0)` minus
`∑ k, Q^P_k(0, 0 | 0, 0)`. -/
def liftedWitness (K : ℕ) (hK : 0 < K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) : ℝ :=
  (∑ k : Fin (K - 1), hardyFunctional (liftedBipartite K hK P k)) +
    P (liftedZero K) (liftedZero K) -
    ∑ k : Fin (K - 1), liftedBipartite K hK P k ![0, 0] ![0, 0]

/-- Definitional unfolding of `liftedWitness`. -/
theorem liftedWitness_def (K : ℕ) (hK : 0 < K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) :
    liftedWitness K hK P =
      (∑ k : Fin (K - 1), hardyFunctional (liftedBipartite K hK P k)) +
        P (liftedZero K) (liftedZero K) -
        ∑ k : Fin (K - 1), liftedBipartite K hK P k ![0, 0] ![0, 0] := by rfl

/-- Linearity of `liftedWitness` under finite linear combinations of behaviours. -/
theorem liftedWitness_linear {K m : ℕ} (hK : 0 < K) (q : Fin m → ℝ)
    (P : Fin m → Behaviour (LiftedAlphabet K) (LiftedAlphabet K)) :
    liftedWitness K hK (fun a x ↦ ∑ l, q l * P l a x) =
      ∑ l, q l * liftedWitness K hK (P l) := by
  have hch : ∀ k : Fin (K - 1),
      hardyFunctional (liftedBipartite K hK (fun a x ↦ ∑ l, q l * P l a x) k) =
        ∑ l, q l * hardyFunctional (liftedBipartite K hK (P l) k) := fun k ↦ by
    rw [liftedBipartite_linear]
    simp only [hardyFunctional_def, mul_sub, Finset.sum_sub_distrib]
  have h00 : ∀ k : Fin (K - 1),
      liftedBipartite K hK (fun a x ↦ ∑ l, q l * P l a x) k ![0, 0] ![0, 0] =
        ∑ l, q l * liftedBipartite K hK (P l) k ![0, 0] ![0, 0] := fun k ↦ by
    rw [liftedBipartite_linear]
  simp only [liftedWitness_def, hch, h00]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l ↦ q l * hardyFunctional (liftedBipartite K hK (P l) k))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l ↦ q l * liftedBipartite K hK (P l) k ![0, 0] ![0, 0])]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Convex combinations of behaviours bounded by `0` under `liftedWitness` remain bounded
by `0`. -/
theorem liftedWitness_convexComb {K m : ℕ} (hK : 0 < K) (q : Fin m → ℝ)
    (P : Fin m → Behaviour (LiftedAlphabet K) (LiftedAlphabet K))
    (hq : ∀ l, 0 ≤ q l) (hP : ∀ l, liftedWitness K hK (P l) ≤ 0) :
    liftedWitness K hK (fun a x ↦ ∑ l, q l * P l a x) ≤ 0 := by
  rw [liftedWitness_linear]
  exact Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hq l) (hP l)

end LiftedWitness

/-! ### 3. Soundness of `I_K(P) ≤ 0` on biseparable non-signalling boxes `𝒩²_K` -/

section BiseparableBound

private lemma isNonSignalling_subtype_equiv {K : ℕ} {X A : Fin K → Type*}
    {p q : Fin K → Prop} {instFp : Fintype {i // p i}} {instDp : DecidableEq {i // p i}}
    {instFq : Fintype {i // q i}} {instDq : DecidableEq {i // q i}}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (hpq : ∀ i, p i ↔ q i)
    {P : Behaviour (fun i : {i // p i} ↦ X i.1) (fun i : {i // p i} ↦ A i.1)}
    (hP : IsNonSignalling P) :
    IsNonSignalling (fun (a : ∀ i : {i // q i}, A i.1) (x : ∀ i : {i // q i}, X i.1) ↦
      P (fun i ↦ a ⟨i.1, (hpq i.1).mp i.2⟩) (fun i ↦ x ⟨i.1, (hpq i.1).mp i.2⟩)) := by
  let eA : (∀ j : {i // q i}, A j.1) ≃ (∀ i : {i // p i}, A i.1) :=
    { toFun := fun a i ↦ a ⟨i.1, (hpq i.1).mp i.2⟩
      invFun := fun b j ↦ b ⟨j.1, (hpq j.1).mpr j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun a x ↦ hP.isBehaviour.nonneg _ _, fun x ↦ ?_⟩, fun S a₀ x x' hx ↦ ?_⟩
  · rw [← Equiv.sum_comp eA.symm]
    exact hP.isBehaviour.sum_eq_one _
  · let S' : Finset {i // p i} := Finset.univ.filter fun i ↦ ⟨i.1, (hpq i.1).mp i.2⟩ ∈ S
    have hcond : ∀ a : ∀ j : {i // q i}, A j.1,
        (∀ j ∉ S, a j = a₀ j) ↔ (∀ i ∉ S', eA a i = eA a₀ i) := by
      intro a
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, eA, Equiv.coe_fn_mk]
      refine ⟨fun h i hi ↦ h ⟨i.1, (hpq i.1).mp i.2⟩ hi, fun h j hj ↦ ?_⟩
      exact h ⟨j.1, (hpq j.1).mpr j.2⟩ hj
    have hsum : ∀ y : ∀ j : {i // q i}, X j.1,
        marginalSum S a₀
            (fun a x ↦ P (fun i ↦ a ⟨i.1, (hpq i.1).mp i.2⟩)
              (fun i ↦ x ⟨i.1, (hpq i.1).mp i.2⟩)) y =
          marginalSum S' (eA a₀) P (fun i ↦ y ⟨i.1, (hpq i.1).mp i.2⟩) := by
      intro y
      rw [marginalSum_def, marginalSum_def]
      simp_rw [hcond]
      rw [← Equiv.sum_comp eA.symm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (if ∀ i ∉ S', eA (eA.symm b) i = eA a₀ i then
          P (eA (eA.symm b)) (fun i ↦ y ⟨i.1, (hpq i.1).mp i.2⟩) else 0) =
        if ∀ i ∉ S', b i = eA a₀ i then P b (fun i ↦ y ⟨i.1, (hpq i.1).mp i.2⟩) else 0
      rw [eA.apply_symm_apply b]
    rw [hsum x, hsum x']
    exact hP.marginal_eq S' (eA a₀) fun i hi ↦
      hx ⟨i.1, (hpq i.1).mp i.2⟩ (by simpa [S'] using hi)

private lemma hardyFunctional_liftedBipartite_out_le_zero
    {K : ℕ} (hK : 2 ≤ K) (α : Finset (Fin K))
    (h0 : (⟨0, by omega⟩ : Fin K) ∈ α)
    (P₁ : Behaviour (fun i : α ↦ LiftedAlphabet K i.1) (fun i : α ↦ LiftedAlphabet K i.1))
    (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ LiftedAlphabet K i.1)
                    (fun i : {i // i ∉ α} ↦ LiftedAlphabet K i.1))
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂)
    (k : Fin (K - 1)) (hk : (⟨k.1 + 1, by omega⟩ : Fin K) ∉ α) :
    hardyFunctional (liftedBipartite K (by omega) (bipartitionProd α P₁ P₂) k) ≤ 0 := by
  let i₀ : α := ⟨⟨0, by omega⟩, h0⟩
  let k₀ : {i // i ∉ α} := ⟨⟨k.1 + 1, by omega⟩, hk⟩
  let R : Fin 2 → Fin 2 → ℝ := fun u p ↦
    ∑ a₁ : Fin (K - 1) → Fin 2,
      if a₁ k = u then
        P₁ (fun i ↦ liftedOutputTuple K k a₁ 0 i.1) (fun i ↦ liftedInputTuple K k p 0 i.1)
      else 0
  let S : Fin 2 → Fin 2 → ℝ := fun v q ↦
    P₂ (fun i ↦ liftedOutputTuple K k (fun _ ↦ 0) v i.1)
       (fun i ↦ liftedInputTuple K k 0 q i.1)
  have hR_nonneg : ∀ u p, 0 ≤ R u p := fun u p ↦ Finset.sum_nonneg fun a₁ _ ↦ by
    split_ifs
    · exact hP₁.isBehaviour.nonneg _ _
    · exact le_rfl
  have hS_nonneg : ∀ v q, 0 ≤ S v q := fun v q ↦ hP₂.isBehaviour.nonneg _ _
  have hfac : ∀ u v p q : Fin 2,
      liftedBipartite K (by omega) (bipartitionProd α P₁ P₂) k ![u, v] ![p, q] =
        R u p * S v q := by
    intro u v p q
    rw [liftedBipartite_eval]
    simp only [bipartitionProd_def]
    have hprod : ∀ a₁ : Fin (K - 1) → Fin 2,
        (if a₁ k = u then
          P₁ (fun i ↦ liftedOutputTuple K k a₁ v i.1) (fun i ↦ liftedInputTuple K k p q i.1) *
            P₂ (fun i ↦ liftedOutputTuple K k a₁ v i.1) (fun i ↦ liftedInputTuple K k p q i.1)
        else 0) =
        (if a₁ k = u then
          P₁ (fun i ↦ liftedOutputTuple K k a₁ 0 i.1) (fun i ↦ liftedInputTuple K k p 0 i.1)
        else 0) * S v q := fun a₁ ↦ by
      have ho₁ : (fun i : α ↦ liftedOutputTuple K k a₁ v i.1) =
          fun i : α ↦ liftedOutputTuple K k a₁ 0 i.1 := funext fun i ↦
        liftedOutputTuple_eq_of_ne_succ K k a₁ v 0 fun h ↦
          hk ((Fin.ext h : i.1 = ⟨k.1 + 1, by omega⟩) ▸ i.2)
      have hi₁ : (fun i : α ↦ liftedInputTuple K k p q i.1) =
          fun i : α ↦ liftedInputTuple K k p 0 i.1 := funext fun i ↦
        liftedInputTuple_eq_of_ne_succ K k p q 0 fun h ↦
          hk ((Fin.ext h : i.1 = ⟨k.1 + 1, by omega⟩) ▸ i.2)
      have ho₂ : (fun i : {i // i ∉ α} ↦ liftedOutputTuple K k a₁ v i.1) =
          fun i : {i // i ∉ α} ↦ liftedOutputTuple K k (fun _ ↦ 0) v i.1 := funext fun i ↦
        liftedOutputTuple_eq_of_ne_zero K k a₁ (fun _ ↦ 0) v fun h ↦
          i.2 ((Fin.ext h.symm : (⟨0, by omega⟩ : Fin K) = i.1) ▸ h0)
      have hi₂ : (fun i : {i // i ∉ α} ↦ liftedInputTuple K k p q i.1) =
          fun i : {i // i ∉ α} ↦ liftedInputTuple K k 0 q i.1 := funext fun i ↦
        liftedInputTuple_eq_of_ne_zero K k p 0 q fun h ↦
          i.2 ((Fin.ext h.symm : (⟨0, by omega⟩ : Fin K) = i.1) ▸ h0)
      rw [ho₁, hi₁, ho₂, hi₂]
      split_ifs <;> simp [S]
    simp_rw [hprod, ← Finset.sum_mul]; rfl
  have hsumR_marg : ∀ p : Fin 2, (∑ u : Fin 2, R u p) =
      marginalSum {i₀} (fun i ↦ liftedZero K i.1) P₁
        (fun i ↦ liftedInputTuple K k p 0 i.1) := by
    intro p
    have hL : (∑ u : Fin 2, R u p) = ∑ a₁ : Fin (K - 1) → Fin 2,
        P₁ (fun i ↦ liftedOutputTuple K k a₁ 0 i.1) (fun i ↦ liftedInputTuple K k p 0 i.1) := by
      dsimp only [R]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      have hite : (∑ u : Fin 2, if a₁ k = u then
          P₁ (fun i ↦ liftedOutputTuple K k a₁ 0 i.1) (fun i ↦ liftedInputTuple K k p 0 i.1)
        else 0) = ∑ u : Fin 2, if u = a₁ k then
          P₁ (fun i ↦ liftedOutputTuple K k a₁ 0 i.1) (fun i ↦ liftedInputTuple K k p 0 i.1)
        else 0 := Finset.sum_congr rfl fun u _ ↦ by simp [eq_comm]
      rw [hite, Finset.sum_ite_eq']; simp
    rw [hL, marginalSum_def, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a₁ _ i ↦ liftedOutputTuple K k a₁ 0 i.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a₁ _
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro i hi
      rcases i with ⟨⟨_ | m, hm⟩, hiα⟩
      · exact absurd (Subtype.ext (Fin.ext rfl)) hi
      · have hmk : m ≠ k.1 := fun h ↦ hk ((Fin.ext (by simp [h]) :
          (⟨m + 1, hm⟩ : Fin K) = ⟨k.1 + 1, by omega⟩) ▸ hiα)
        simp [liftedOutputTuple_succ, hmk]; rfl
    · exact fun _ _ _ _ h ↦ congrFun h i₀
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hb
      let a₀ : Fin (K - 1) → Fin 2 := b i₀
      refine ⟨a₀, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; exact liftedOutputTuple_zero K k a₀ 0 (by omega)
      · rw [hb i hi]
        rcases i with ⟨⟨_ | m, hm⟩, hiα⟩
        · exact absurd (Subtype.ext (Fin.ext rfl)) hi
        · have hmk : m ≠ k.1 := fun h ↦ hk ((Fin.ext (by simp [h]) :
            (⟨m + 1, hm⟩ : Fin K) = ⟨k.1 + 1, by omega⟩) ▸ hiα)
          simp [liftedOutputTuple_succ, hmk]; rfl
  have hsumR_const : ∀ p : Fin 2, ∑ u : Fin 2, R u p = ∑ u : Fin 2, R u 0 := fun p ↦ by
    rw [hsumR_marg p, hsumR_marg 0]
    exact hP₁.marginal_eq {i₀} (fun i ↦ liftedZero K i.1) fun i hi ↦
      liftedInputTuple_eq_of_ne_zero K k p 0 0 fun h ↦
        hi (Finset.mem_singleton.mpr (Subtype.ext (Fin.ext h)))
  have hsumS_marg : ∀ q : Fin 2, (∑ v : Fin 2, S v q) =
      marginalSum {k₀} (fun i ↦ liftedZero K i.1) P₂
        (fun i ↦ liftedInputTuple K k 0 q i.1) := by
    intro q
    rw [marginalSum_def, ← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ i ↦ liftedOutputTuple K k (fun _ ↦ 0) v i.1)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro v _
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      intro i hi
      rcases i with ⟨⟨_ | m, hm⟩, hiα⟩
      · exact absurd h0 hiα
      · have hmk : m ≠ k.1 := fun h ↦ hi (Subtype.ext (Fin.ext (by simp [k₀, h])))
        simp [liftedOutputTuple_succ, hmk]; rfl
    · intro v _ v' _ h
      have hk0 : liftedOutputTuple K k (fun _ ↦ 0) v ⟨k.1 + 1, by omega⟩ =
          liftedOutputTuple K k (fun _ ↦ 0) v' ⟨k.1 + 1, by omega⟩ := congrFun h k₀
      change (if k.1 = k.1 then v else (0 : Fin 2)) =
        if k.1 = k.1 then v' else (0 : Fin 2) at hk0
      simpa using hk0
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hb
      let v₀ : Fin 2 := b k₀
      refine ⟨v₀, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i = k₀
      · subst hi
        change liftedOutputTuple K k (fun _ ↦ 0) v₀ ⟨k.1 + 1, by omega⟩ = v₀
        simp; rfl
      · rw [hb i hi]
        rcases i with ⟨⟨_ | m, hm⟩, hiα⟩
        · exact absurd h0 hiα
        · have hmk : m ≠ k.1 := fun h ↦ hi (Subtype.ext (Fin.ext (by simp [k₀, h])))
          simp [liftedOutputTuple_succ, hmk]; rfl
  have hsumS_const : ∀ q : Fin 2, ∑ v : Fin 2, S v q = ∑ v : Fin 2, S v 0 := fun q ↦ by
    rw [hsumS_marg q, hsumS_marg 0]
    exact hP₂.marginal_eq {k₀} (fun i ↦ liftedZero K i.1) fun i hi ↦
      liftedInputTuple_eq_of_ne_succ K k 0 q 0 fun h ↦
        hi (Finset.mem_singleton.mpr (Subtype.ext (Fin.ext h)))
  let c₁ : ℝ := ∑ u : Fin 2, R u 0
  let c₂ : ℝ := ∑ v : Fin 2, S v 0
  have hc₁_nonneg : 0 ≤ c₁ := Finset.sum_nonneg fun u _ ↦ hR_nonneg u 0
  have hc₂_nonneg : 0 ≤ c₂ := Finset.sum_nonneg fun v _ ↦ hS_nonneg v 0
  by_cases hc : c₁ = 0 ∨ c₂ = 0
  · have hQ_zero : ∀ u v p q : Fin 2,
        liftedBipartite K (by omega) (bipartitionProd α P₁ P₂) k ![u, v] ![p, q] = 0 := by
      intro u v p q; rw [hfac u v p q]
      rcases hc with hc₁ | hc₂
      · have hRu : R u p = 0 := le_antisymm
          ((Finset.single_le_sum (fun u' _ ↦ hR_nonneg u' p) (Finset.mem_univ u)).trans
            ((hsumR_const p).trans hc₁).le) (hR_nonneg u p)
        rw [hRu, zero_mul]
      · have hSv : S v q = 0 := le_antisymm
          ((Finset.single_le_sum (fun v' _ ↦ hS_nonneg v' q) (Finset.mem_univ v)).trans
            ((hsumS_const q).trans hc₂).le) (hS_nonneg v q)
        rw [hSv, mul_zero]
    rw [hardyFunctional_def, hQ_zero, hQ_zero, hQ_zero, hQ_zero]; norm_num
  · push Not at hc
    have hc₁ : 0 < c₁ := lt_of_le_of_ne hc₁_nonneg (Ne.symm hc.1)
    have hc₂ : 0 < c₂ := lt_of_le_of_ne hc₂_nonneg (Ne.symm hc.2)
    let pLoc : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ :=
      fun i a x ↦ if i = 0 then R a x / c₁ else S a x / c₂
    let Qtilde : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
      fun out inp ↦ ∏ i : Fin 2, pLoc i (out i) (inp i)
    have hpLoc_nonneg : ∀ i a x, 0 ≤ pLoc i a x := fun i a x ↦ by
      fin_cases i
      · exact div_nonneg (hR_nonneg a x) hc₁_nonneg
      · exact div_nonneg (hS_nonneg a x) hc₂_nonneg
    have hpLoc_sum : ∀ i x, ∑ a : Fin 2, pLoc i a x = 1 := fun i x ↦ by
      fin_cases i
      · change ∑ a : Fin 2, R a x / c₁ = 1
        rw [← Finset.sum_div, hsumR_const x, div_self hc₁.ne']
      · change ∑ a : Fin 2, S a x / c₂ = 1
        rw [← Finset.sum_div, hsumS_const x, div_self hc₂.ne']
    have hQtilde_le : hardyFunctional Qtilde ≤ 0 :=
      hardyFunctional_le_zero_of_isLocal (isLocal_of_singlePartyProd pLoc hpLoc_nonneg hpLoc_sum)
    have hscale : ∀ u v p q : Fin 2,
        liftedBipartite K (by omega) (bipartitionProd α P₁ P₂) k ![u, v] ![p, q] =
          (c₁ * c₂) * Qtilde ![u, v] ![p, q] := fun u v p q ↦ by
      rw [hfac u v p q]
      simp only [Qtilde, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pLoc, Fin.isValue, ↓reduceIte, one_ne_zero]
      field_simp [hc₁.ne', hc₂.ne']
    have hI_scale :
        hardyFunctional (liftedBipartite K (by omega) (bipartitionProd α P₁ P₂) k) =
          (c₁ * c₂) * hardyFunctional Qtilde := by
      simp only [hardyFunctional_def, hscale]; ring
    rw [hI_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁_nonneg hc₂_nonneg) hQtilde_le

private lemma liftedWitness_bipartitionProd_le_zero_of_zero_mem
    {K : ℕ} (hK : 2 ≤ K) (α : Finset (Fin K)) (hα_univ : α ≠ Finset.univ)
    (h0 : (⟨0, by omega⟩ : Fin K) ∈ α)
    (P₁ : Behaviour (fun i : α ↦ LiftedAlphabet K i.1) (fun i : α ↦ LiftedAlphabet K i.1))
    (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ LiftedAlphabet K i.1)
                    (fun i : {i // i ∉ α} ↦ LiftedAlphabet K i.1))
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    liftedWitness K (by omega) (bipartitionProd α P₁ P₂) ≤ 0 := by
  let P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K) := bipartitionProd α P₁ P₂
  have hP_nonneg : ∀ a x, 0 ≤ P a x := fun a x ↦ by
    dsimp only [P]
    rw [bipartitionProd_def]
    exact mul_nonneg (hP₁.isBehaviour.nonneg _ _) (hP₂.isBehaviour.nonneg _ _)
  have hex_out : ∃ j₀ : Fin K, j₀ ∉ α := by
    by_contra hall
    push Not at hall
    exact hα_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hex_out
  have hj₀_pos : 0 < j₀.1 := by
    by_contra hle
    have hz : j₀ = ⟨0, by omega⟩ := Fin.ext (show j₀.1 = 0 by omega)
    exact hj₀ (hz ▸ h0)
  let j : Fin (K - 1) := ⟨j₀.1 - 1, by omega⟩
  have hj_out : (⟨j.1 + 1, by omega⟩ : Fin K) ∉ α := by
    have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin K) = j₀ := Fin.ext (by dsimp [j]; omega)
    intro hmem
    rw [hj_eq] at hmem
    exact hj₀ hmem
  let f : Fin (K - 1) → ℝ := fun k ↦
    hardyFunctional (liftedBipartite K (by omega) P k) -
      liftedBipartite K (by omega) P k ![0, 0] ![0, 0]
  let S_out : Finset (Fin (K - 1)) :=
    Finset.univ.filter fun k : Fin (K - 1) ↦ k ≠ j ∧ (⟨k.1 + 1, by omega⟩ : Fin K) ∉ α
  let S_in : Finset (Fin (K - 1)) :=
    Finset.univ.filter fun k : Fin (K - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin K) ∈ α
  have hsplit_sum : (∑ k : Fin (K - 1), f k) = f j + ∑ k ∈ S_out, f k + ∑ k ∈ S_in, f k := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
    have herase : Finset.univ.erase j = S_out ∪ S_in := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        S_out, S_in, Finset.mem_filter, true_and]
      by_cases hkj : k = j
      · subst hkj
        simp [hj_out]
      · by_cases hkα : (⟨k.1 + 1, by omega⟩ : Fin K) ∈ α <;> simp [hkj, hkα]
    have hdisj : Disjoint S_out S_in := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S_out, S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hk1.2 hk2
    rw [herase, Finset.sum_union hdisj, add_assoc]
  have hIw_eq : liftedWitness K (by omega) P =
      hardyFunctional (liftedBipartite K (by omega) P j) +
      (P (liftedZero K) (liftedZero K) - liftedBipartite K (by omega) P j ![0, 0] ![0, 0]) +
      (∑ k ∈ S_out, f k) + (∑ k ∈ S_in, f k) := by
    have hsum_diff : liftedWitness K (by omega) P =
        (∑ k : Fin (K - 1), f k) + P (liftedZero K) (liftedZero K) := by
      simp only [liftedWitness_def, f, Finset.sum_sub_distrib]
      ring
    rw [hsum_diff, hsplit_sum]
    dsimp only [f]
    ring
  have hterm1 : hardyFunctional (liftedBipartite K (by omega) P j) ≤ 0 :=
    hardyFunctional_liftedBipartite_out_le_zero hK α h0 P₁ P₂ hP₁ hP₂ j hj_out
  have hterm2 : P (liftedZero K) (liftedZero K) -
      liftedBipartite K (by omega) P j ![0, 0] ![0, 0] ≤ 0 :=
    sub_nonpos.mpr (le_liftedBipartite_zero_zero (by omega) hP_nonneg j)
  have hterm3 : ∑ k ∈ S_out, f k ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hIk := hardyFunctional_liftedBipartite_out_le_zero hK α h0 P₁ P₂ hP₁ hP₂ k hk.2
    have hQ0 := liftedBipartite_nonneg (by omega) hP_nonneg k ![0, 0] ![0, 0]
    dsimp only [f]
    linarith
  have hterm4 : ∑ k ∈ S_in, f k ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    dsimp only [f]
    rw [hardyFunctional_sub_zero_zero]
    have h01 := liftedBipartite_nonneg (by omega) hP_nonneg k ![0, 1] ![0, 1]
    have h10 := liftedBipartite_nonneg (by omega) hP_nonneg k ![1, 0] ![1, 0]
    have h00 := liftedBipartite_nonneg (by omega) hP_nonneg k ![0, 0] ![1, 1]
    linarith
  linarith

/-- For `2 ≤ K`, every non-signalling bipartition product `bipartitionProd α P₁ P₂` satisfies
`I_K(P₁ · P₂) ≤ 0`. -/
theorem liftedWitness_bipartitionProd_le_zero {K : ℕ} (hK : 2 ≤ K)
    (α : Finset (Fin K)) (hα_ne : α.Nonempty) (hα_univ : α ≠ Finset.univ)
    (P₁ : Behaviour (fun i : α ↦ LiftedAlphabet K i.1) (fun i : α ↦ LiftedAlphabet K i.1))
    (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ LiftedAlphabet K i.1)
                    (fun i : {i // i ∉ α} ↦ LiftedAlphabet K i.1))
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    liftedWitness K (by omega) (bipartitionProd α P₁ P₂) ≤ 0 := by
  by_cases h0 : (⟨0, by omega⟩ : Fin K) ∈ α
  · exact liftedWitness_bipartitionProd_le_zero_of_zero_mem hK α hα_univ h0 P₁ P₂ hP₁ hP₂
  · rw [← bipartitionProd_compl α P₁ P₂]
    have h0' : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ \ α :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
    have hcomp_univ : Finset.univ \ α ≠ Finset.univ := by
      intro huniv
      obtain ⟨x, hx⟩ := hα_ne
      have hx' : x ∈ Finset.univ \ α := by rw [huniv]; exact Finset.mem_univ x
      exact (Finset.mem_sdiff.mp hx').2 hx
    have hP₂' : IsNonSignalling
        (fun (a' : ∀ i : ↥(Finset.univ \ α), LiftedAlphabet K i.1)
             (x' : ∀ i : ↥(Finset.univ \ α), LiftedAlphabet K i.1) ↦
          P₂ (fun i ↦ a' ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩)
             (fun i ↦ x' ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩)) :=
      isNonSignalling_subtype_equiv
        (p := fun i ↦ i ∉ α) (q := fun i ↦ i ∈ Finset.univ \ α) (fun i ↦ by simp) hP₂
    have hP₁' : IsNonSignalling
        (fun (a'' : ∀ i : {i // i ∉ Finset.univ \ α}, LiftedAlphabet K i.1)
             (x'' : ∀ i : {i // i ∉ Finset.univ \ α}, LiftedAlphabet K i.1) ↦
          P₁ (fun i ↦ a'' ⟨i.1, by simp [i.2]⟩)
             (fun i ↦ x'' ⟨i.1, by simp [i.2]⟩)) :=
      isNonSignalling_subtype_equiv
        (p := fun i ↦ i ∈ α) (q := fun i ↦ i ∉ Finset.univ \ α) (fun i ↦ by simp) hP₁
    exact liftedWitness_bipartitionProd_le_zero_of_zero_mem hK (Finset.univ \ α)
      hcomp_univ h0' _ _ hP₂' hP₁'

/-- Every `K`-partite biseparable non-signalling behaviour `P ∈ 𝒩²_K` (`2 ≤ K`) satisfies
`I_K(P) ≤ 0`. -/
theorem liftedWitness_le_zero_of_isBiseparableNS {K : ℕ} (hK : 2 ≤ K)
    {P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)} (hP : IsBiseparableNS P) :
    liftedWitness K (by omega) P ≤ 0 := by
  obtain ⟨m, q, α, P₁, P₂, hq, _, hα, hNS, rfl⟩ := (isBiseparableNS_iff P).mp hP
  exact liftedWitness_convexComb (by omega) q _ hq fun l ↦
    liftedWitness_bipartitionProd_le_zero hK (α l) (hα l).1 (hα l).2
      (P₁ l) (P₂ l) (hNS l).1 (hNS l).2

/-- Witness certification: for `2 ≤ K`, any non-signalling behaviour `P` satisfying
`I_K(P) > 0` is genuinely multipartite nonlocal (`IsGMNL P`). -/
theorem isGMNL_of_liftedWitness_pos {K : ℕ} (hK : 2 ≤ K)
    {P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)}
    (hP_ns : IsNonSignalling P) (hP_pos : 0 < liftedWitness K (by omega) P) :
    IsGMNL P :=
  isGMNL_of_bipartition_bound (liftedWitness K (by omega))
    (fun _ q Q _ _ ↦ liftedWitness_linear (by omega) q Q)
    (fun α hα_ne hα_univ P₁ P₂ hP₁ hP₂ ↦
      liftedWitness_bipartitionProd_le_zero hK α hα_ne hα_univ P₁ P₂ hP₁ hP₂)
    hP_ns hP_pos

end BiseparableBound

end Papers.arxiv_2609_07380
