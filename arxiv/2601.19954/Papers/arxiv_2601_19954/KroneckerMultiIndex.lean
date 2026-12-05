module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Shilton, "A General Multiplication
   Theorem for Multivariate Hermite Polynomials", arXiv:2601.19954 (v1),
   https://arxiv.org/abs/2601.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Kronecker Products and Multi-Index Calculus

This module formalizes the multi-index operations, vector Kronecker powers, columnwise matrix
Kronecker powers, vectorized matrix Kronecker powers, and Kronecker tensor products of vectors
used in Section 1.1 and Section 2 of Alistair Shilton, *A General Multiplication Theorem for
Multivariate Hermite Polynomials* (`arXiv:2601.19954v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` carriers (`Matrix`, `Matrix.kronecker`, `Matrix.vec`,
`Finset`).
-/

public section

namespace Papers.arxiv_2601_19954

open scoped Matrix BigOperators

/-! ### 1. Multi-Index Operations -/

/-- Total degree `|k| = ∑ i, k i` of a multi-index `k : Fin n → ℕ`. -/
def multiIndexAbs {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ∑ i, k i

/-- Definitional equation for `multiIndexAbs`. -/
theorem multiIndexAbs_def {n : ℕ} (k : Fin n → ℕ) :
    multiIndexAbs k = ∑ i, k i := by
  delta multiIndexAbs
  rfl

/-- The total degree of the zero multi-index is `0`. -/
@[simp]
theorem multiIndexAbs_zero {n : ℕ} :
    multiIndexAbs (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexAbs]

/-- Multi-index factorial `k! = ∏ i, (k i)!`. -/
def multiIndexFactorial {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ∏ i, (k i).factorial

/-- Definitional equation for `multiIndexFactorial`. -/
theorem multiIndexFactorial_def {n : ℕ} (k : Fin n → ℕ) :
    multiIndexFactorial k = ∏ i, (k i).factorial := by
  delta multiIndexFactorial
  rfl

/-- The factorial of the zero multi-index is `1`. -/
@[simp]
theorem multiIndexFactorial_zero {n : ℕ} :
    multiIndexFactorial (0 : Fin n → ℕ) = 1 := by
  simp [multiIndexFactorial]

/-- Every multi-index factorial is strictly positive. -/
theorem multiIndexFactorial_pos {n : ℕ} (k : Fin n → ℕ) :
    0 < multiIndexFactorial k := by
  rw [multiIndexFactorial_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (Nat.factorial_pos (k a)) ih

/-- Multi-index monomial `x ^ k = ∏ i, x i ^ k i`. -/
def multiIndexPow {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∏ i, x i ^ k i

/-- Definitional equation for `multiIndexPow`. -/
theorem multiIndexPow_def {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ) :
    multiIndexPow x k = ∏ i, x i ^ k i := by
  delta multiIndexPow
  rfl

/-- Raising any vector to the zero multi-index gives `1`. -/
@[simp]
theorem multiIndexPow_zero {n : ℕ} (x : Fin n → ℝ) :
    multiIndexPow x 0 = 1 := by
  simp [multiIndexPow]

/-- Raising the all-ones vector to any multi-index gives `1`. -/
@[simp]
theorem multiIndexPow_one {n : ℕ} (k : Fin n → ℕ) :
    multiIndexPow (1 : Fin n → ℝ) k = 1 := by
  simp [multiIndexPow]

/-- The finite set `{k ∈ ℕ^n | |k| = d}` of multi-indices of total degree `d`. -/
noncomputable def multiIndexFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  {k ∈ (Finset.univ : Finset (Fin n → Fin (d + 1))).image (fun f i ↦ (f i : ℕ)) |
    multiIndexAbs k = d}

/-- Definitional equation for `multiIndexFinset`. -/
theorem multiIndexFinset_def (n d : ℕ) :
    multiIndexFinset n d =
      {k ∈ (Finset.univ : Finset (Fin n → Fin (d + 1))).image (fun f i ↦ (f i : ℕ)) |
        multiIndexAbs k = d} := by
  delta multiIndexFinset
  rfl

/-- Membership characterization for `multiIndexFinset`. -/
@[simp]
theorem mem_multiIndexFinset {n d : ℕ} {k : Fin n → ℕ} :
    k ∈ multiIndexFinset n d ↔ multiIndexAbs k = d := by
  classical
  simp only [multiIndexFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hk
  refine ⟨fun i ↦ ⟨k i, Nat.lt_succ_of_le ?_⟩, funext fun _ ↦ rfl⟩
  calc
    k i ≤ ∑ j, k j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = d := hk

/-- The finite set `{q ∈ ℕ^m | |q| ≤ d ∧ Even (d - |q|)}` appearing in the multiplication sum. -/
noncomputable def multSumIndexFinset (m d : ℕ) : Finset (Fin m → ℕ) :=
  {q ∈ (Finset.univ : Finset (Fin m → Fin (d + 1))).image (fun f i ↦ (f i : ℕ)) |
    multiIndexAbs q ≤ d ∧ Even (d - multiIndexAbs q)}

/-- Definitional equation for `multSumIndexFinset`. -/
theorem multSumIndexFinset_def (m d : ℕ) :
    multSumIndexFinset m d =
      {q ∈ (Finset.univ : Finset (Fin m → Fin (d + 1))).image (fun f i ↦ (f i : ℕ)) |
        multiIndexAbs q ≤ d ∧ Even (d - multiIndexAbs q)} := by
  delta multSumIndexFinset
  rfl

/-- Membership characterization for `multSumIndexFinset`. -/
@[simp]
theorem mem_multSumIndexFinset {m d : ℕ} {q : Fin m → ℕ} :
    q ∈ multSumIndexFinset m d ↔ multiIndexAbs q ≤ d ∧ Even (d - multiIndexAbs q) := by
  classical
  simp only [multSumIndexFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  rintro ⟨hq, _⟩
  refine ⟨fun i ↦ ⟨q i, Nat.lt_succ_of_le ?_⟩, funext fun _ ↦ rfl⟩
  calc
    q i ≤ ∑ j, q j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ d := hq

/-! ### 2. Vector Kronecker Power -/

/-- The `k`-fold Kronecker power `b^{\otimes k}` of a vector `b : ι → ℝ`, indexed by
`α : Fin k → ι`. -/
def vecKronPow {ι : Type*} (b : ι → ℝ) (k : ℕ) (α : Fin k → ι) : ℝ :=
  ∏ r, b (α r)

/-- Definitional equation for `vecKronPow`. -/
theorem vecKronPow_def {ι : Type*} (b : ι → ℝ) (k : ℕ) :
    vecKronPow b k = fun α ↦ ∏ r, b (α r) := by
  delta vecKronPow
  rfl

/-- Convention `b^{\otimes 0} = [1]`. -/
theorem vecKronPow_zero {ι : Type*} (b : ι → ℝ) (α : Fin 0 → ι) :
    vecKronPow b 0 α = 1 := by
  simp [vecKronPow]

/-- Pointwise evaluation of `vecKronPow`. -/
@[simp]
theorem vecKronPow_apply {ι : Type*} (b : ι → ℝ) (k : ℕ) (α : Fin k → ι) :
    vecKronPow b k α = ∏ r, b (α r) := by
  delta vecKronPow
  rfl

/-- Inner product identity `(u^{\otimes k})ᵀ v^{\otimes k} = (u ⬝ᵥ v)^k`. -/
theorem vecKronPow_dotProduct_vecKronPow {n : ℕ} (u v : Fin n → ℝ) (k : ℕ) :
    (∑ α : Fin k → Fin n, vecKronPow u k α * vecKronPow v k α) = (u ⬝ᵥ v) ^ k := by
  calc
    (∑ α : Fin k → Fin n, vecKronPow u k α * vecKronPow v k α)
      = ∑ α : Fin k → Fin n, ∏ r : Fin k, u (α r) * v (α r) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp [vecKronPow, Finset.prod_mul_distrib]
    _ = ∏ _r : Fin k, ∑ i : Fin n, u i * v i :=
          (Fintype.prod_sum fun (_ : Fin k) (i : Fin n) ↦ u i * v i).symm
    _ = (u ⬝ᵥ v) ^ k := by
          simp [dotProduct]

/-- Splitting a vector Kronecker power across `Fin.append`. -/
theorem vecKronPow_append {n : ℕ} (b : Fin n → ℝ) (a c : ℕ)
    (α : Fin a → Fin n) (β : Fin c → Fin n) :
    vecKronPow b a α * vecKronPow b c β = vecKronPow b (a + c) (Fin.append α β) := by
  simp only [vecKronPow_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Flat `Fin (n ^ k)`-indexed presentation of `vecKronPow` via `finFunctionFinEquiv`. -/
noncomputable def vecKronPowFin {n : ℕ} (b : Fin n → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  vecKronPow b k ∘ finFunctionFinEquiv.symm

/-- Definitional equation for `vecKronPowFin`. -/
theorem vecKronPowFin_def {n : ℕ} (b : Fin n → ℝ) (k : ℕ) :
    vecKronPowFin b k = vecKronPow b k ∘ finFunctionFinEquiv.symm := by
  delta vecKronPowFin
  rfl

/-- Pointwise evaluation of `vecKronPowFin`. -/
@[simp]
theorem vecKronPowFin_apply {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (idx : Fin (n ^ k)) :
    vecKronPowFin b k idx = vecKronPow b k (finFunctionFinEquiv.symm idx) := by
  delta vecKronPowFin
  rfl

/-! ### 3. Columnwise Matrix Kronecker Power -/

/-- Recursive equivalence flattening dependent multi-index tuples
`(∀ j : Fin m, Fin (k j) → α)` to `(Fin (multiIndexAbs k) → α)`. -/
def multiIndexTupleEquiv :
    {m : ℕ} → (k : Fin m → ℕ) → {α : Type*} →
      (∀ j : Fin m, Fin (k j) → α) ≃ (Fin (multiIndexAbs k) → α)
  | 0, k, _ =>
    let h0 : multiIndexAbs k = 0 := by simp [multiIndexAbs]
    { toFun := fun _ ↦ finZeroElim ∘ finCongr h0
      invFun := fun _ j ↦ Fin.elim0 j
      left_inv := fun _ ↦ funext fun j ↦ Fin.elim0 j
      right_inv := fun _ ↦ funext fun r ↦ Fin.elim0 (finCongr h0 r) }
  | m + 1, k, α =>
    let h : multiIndexAbs k = multiIndexAbs (k ∘ Fin.castSucc) + k (Fin.last m) := by
      rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]
      rfl
    let ih := multiIndexTupleEquiv (k ∘ Fin.castSucc) (α := α)
    { toFun := fun f ↦
        (Fin.append (ih (fun j ↦ f (Fin.castSucc j))) (f (Fin.last m))) ∘ finCongr h
      invFun := fun g ↦
        let g' : Fin (multiIndexAbs (k ∘ Fin.castSucc) + k (Fin.last m)) → α :=
          g ∘ finCongr h.symm
        Fin.snoc (α := fun j ↦ Fin (k j) → α)
          (ih.symm fun r ↦ g' (Fin.castAdd (k (Fin.last m)) r))
          (fun s ↦ g' (Fin.natAdd (multiIndexAbs (k ∘ Fin.castSucc)) s))
      left_inv := fun f ↦ by
        let fInit : ∀ j : Fin m, Fin ((k ∘ Fin.castSucc) j) → α := fun j ↦ f (Fin.castSucc j)
        have hsub :
            (fun r ↦
              ((Fin.append (ih fInit) (f (Fin.last m))) ∘
                finCongr h ∘ finCongr h.symm) (Fin.castAdd (k (Fin.last m)) r)) =
            ih fInit := by
          funext r
          simp [Fin.append_left]
        have hL :
            (ih.symm fun r ↦
              ((Fin.append (ih fInit) (f (Fin.last m))) ∘
                finCongr h ∘ finCongr h.symm) (Fin.castAdd (k (Fin.last m)) r)) =
            fInit := by
          rw [hsub]
          exact Equiv.symm_apply_apply ih fInit
        have hR :
            (fun s ↦
              ((Fin.append (ih fInit) (f (Fin.last m))) ∘
                finCongr h ∘ finCongr h.symm)
                (Fin.natAdd (multiIndexAbs (k ∘ Fin.castSucc)) s)) =
            f (Fin.last m) := by
          funext s
          simp [Fin.append_right]
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · dsimp only
          rw [Fin.snoc_last]
          funext s
          exact congrFun hR s
        · dsimp only
          rw [Fin.snoc_castSucc]
          exact congrFun hL i
      right_inv := fun g ↦ by
        funext r
        dsimp only
        generalize hx : finCongr h r = x
        have hr : r = (finCongr h).symm x := (Equiv.eq_symm_apply (finCongr h)).mpr hx
        subst hr
        simp only [Function.comp_apply, hx]
        refine Fin.addCases (m := multiIndexAbs (k ∘ Fin.castSucc)) (n := k (Fin.last m))
          (fun a ↦ ?_) (fun b ↦ ?_) x
        · rw [Fin.append_left]
          simp only [Fin.snoc_castSucc, Equiv.apply_symm_apply]
          rfl
        · rw [Fin.append_right, Fin.snoc_last]
          simp }

/-- Evaluation of `multiIndexTupleEquiv` at `m = 0`. -/
@[simp]
theorem multiIndexTupleEquiv_zero {k : Fin 0 → ℕ} {α : Type*}
    (f : ∀ j : Fin 0, Fin (k j) → α) :
    multiIndexTupleEquiv k f =
      finZeroElim ∘ finCongr (by simp [multiIndexAbs] : multiIndexAbs k = 0) := by
  simp only [multiIndexTupleEquiv, Equiv.coe_fn_mk]

/-- Recursive unfolding of `multiIndexTupleEquiv` at `m + 1`. -/
theorem multiIndexTupleEquiv_succ_apply {m : ℕ} (k : Fin (m + 1) → ℕ) {α : Type*}
    (f : ∀ j : Fin (m + 1), Fin (k j) → α) (r : Fin (multiIndexAbs k)) :
    multiIndexTupleEquiv k f r =
      Fin.append (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ f (Fin.castSucc j)))
        (f (Fin.last m))
        (finCongr
          (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl) r) := by
  simp only [multiIndexTupleEquiv, Equiv.coe_fn_mk, Function.comp_apply]

private theorem multiIndexTupleEquiv_map {α β : Type*} (φ : α → β) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (f : ∀ j : Fin m, Fin (k j) → α) (r : Fin (multiIndexAbs k)),
      multiIndexTupleEquiv k (fun j s ↦ φ (f j s)) r = φ (multiIndexTupleEquiv k f r)
  | 0, k, _, r => Fin.elim0 (finCongr (by simp [multiIndexAbs] : multiIndexAbs k = 0) r)
  | m + 1, k, f, r => by
    simp only [multiIndexTupleEquiv_succ_apply]
    refine Fin.addCases
      (fun a ↦ by
        simp only [Fin.append_left]
        exact multiIndexTupleEquiv_map φ (k ∘ Fin.castSucc) (fun j ↦ f (Fin.castSucc j)) a)
      (fun b ↦ by simp only [Fin.append_right])
      (finCongr (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl) r)

private theorem vecKronPow_multiIndexTupleEquiv {n : ℕ} (b : Fin n → ℝ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (β : ∀ j : Fin m, Fin (k j) → Fin n),
      vecKronPow b (multiIndexAbs k) (multiIndexTupleEquiv k β) =
        ∏ j : Fin m, vecKronPow b (k j) (β j)
  | 0, k, β => by
    have h0 : multiIndexAbs k = 0 := by simp [multiIndexAbs]
    simp only [vecKronPow_apply, Finset.univ_eq_empty, Finset.prod_empty]
    exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 (finCongr h0 r)
  | m + 1, k, β => by
    let h : multiIndexAbs k = multiIndexAbs (k ∘ Fin.castSucc) + k (Fin.last m) := by
      rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]
      rfl
    have hstep :
        vecKronPow b (multiIndexAbs k) (multiIndexTupleEquiv k β) =
          ∏ r : Fin (multiIndexAbs k),
            b (Fin.append (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j)))
              (β (Fin.last m)) (finCongr h r)) := by
      simp only [vecKronPow_apply, multiIndexTupleEquiv_succ_apply]
    calc
      vecKronPow b (multiIndexAbs k) (multiIndexTupleEquiv k β)
        = ∏ r : Fin (multiIndexAbs k),
            b (Fin.append (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j)))
              (β (Fin.last m)) (finCongr h r)) := hstep
      _ = ∏ r : Fin (multiIndexAbs (k ∘ Fin.castSucc) + k (Fin.last m)),
            b (Fin.append (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j)))
              (β (Fin.last m)) r) := by
          rw [← Fin.prod_congr' (fun r ↦
            b (Fin.append (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j)))
              (β (Fin.last m)) r)) h]
          rfl
      _ = vecKronPow b (multiIndexAbs (k ∘ Fin.castSucc))
            (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j))) *
          vecKronPow b (k (Fin.last m)) (β (Fin.last m)) :=
          (vecKronPow_append b (multiIndexAbs (k ∘ Fin.castSucc)) (k (Fin.last m))
            (multiIndexTupleEquiv (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j)))
            (β (Fin.last m))).symm
      _ = (∏ j : Fin m, vecKronPow b ((k ∘ Fin.castSucc) j) (β (Fin.castSucc j))) *
          vecKronPow b (k (Fin.last m)) (β (Fin.last m)) := by
          rw [vecKronPow_multiIndexTupleEquiv b (k ∘ Fin.castSucc) (fun j ↦ β (Fin.castSucc j))]
      _ = ∏ j : Fin (m + 1), vecKronPow b (k j) (β j) :=
          (Fin.prod_univ_castSucc fun j ↦ vecKronPow b (k j) (β j)).symm

/-- Columnwise matrix Kronecker power `A^{\mkron k} = \bigotimes_j (A_{:, j})^{\otimes k_j}`. -/
noncomputable def colKronPow {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin m → ℕ) (α : Fin (multiIndexAbs k) → Fin n) : ℝ :=
  ∏ j : Fin m, vecKronPow (fun r ↦ A r j) (k j) ((multiIndexTupleEquiv k).symm α j)

/-- Definitional equation for `colKronPow`. -/
theorem colKronPow_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : Fin m → ℕ) :
    colKronPow A k = fun α ↦
      ∏ j : Fin m, vecKronPow (fun r ↦ A r j) (k j) ((multiIndexTupleEquiv k).symm α j) := by
  delta colKronPow
  rfl

/-- Pointwise evaluation of `colKronPow`. -/
@[simp]
theorem colKronPow_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin m → ℕ) (α : Fin (multiIndexAbs k) → Fin n) :
    colKronPow A k α =
      ∏ j : Fin m, vecKronPow (fun r ↦ A r j) (k j) ((multiIndexTupleEquiv k).symm α j) := by
  delta colKronPow
  rfl

/-- Eq. `(4)`: `(A^{\mkron k})ᵀ b^{\otimes |k|} = (Aᵀ b)^k`. -/
theorem colKronPow_dotProduct_vecKronPow {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (k : Fin m → ℕ) :
    (∑ α : Fin (multiIndexAbs k) → Fin n,
      colKronPow A k α * vecKronPow b (multiIndexAbs k) α) =
      multiIndexPow (Aᵀ *ᵥ b) k := by
  rw [← Equiv.sum_comp (multiIndexTupleEquiv k)]
  calc
    (∑ β : ∀ j : Fin m, Fin (k j) → Fin n,
      colKronPow A k (multiIndexTupleEquiv k β) *
        vecKronPow b (multiIndexAbs k) (multiIndexTupleEquiv k β))
      = ∑ β : ∀ j : Fin m, Fin (k j) → Fin n,
          ∏ j : Fin m, vecKronPow (fun r ↦ A r j) (k j) (β j) * vecKronPow b (k j) (β j) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [colKronPow_apply, Equiv.symm_apply_apply,
            vecKronPow_multiIndexTupleEquiv b k β, Finset.prod_mul_distrib]
    _ = ∏ j : Fin m,
          ∑ γ : Fin (k j) → Fin n,
            vecKronPow (fun r ↦ A r j) (k j) γ * vecKronPow b (k j) γ :=
          (Fintype.prod_sum fun (j : Fin m) (γ : Fin (k j) → Fin n) ↦
            vecKronPow (fun r ↦ A r j) (k j) γ * vecKronPow b (k j) γ).symm
    _ = ∏ j : Fin m, ((fun r ↦ A r j) ⬝ᵥ b) ^ k j := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact vecKronPow_dotProduct_vecKronPow (fun r ↦ A r j) b (k j)
    _ = multiIndexPow (Aᵀ *ᵥ b) k := by
          rw [multiIndexPow_def]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1

/-- For a single-column matrix (`m = 1`), `colKronPow` reduces to `vecKronPow`. -/
theorem colKronPow_finOne {n : ℕ} (A : Matrix (Fin n) (Fin 1) ℝ) (k : ℕ)
    (α : Fin (multiIndexAbs (fun _ : Fin 1 ↦ k)) → Fin n) :
    colKronPow A (fun _ ↦ k) α =
      vecKronPow (fun r ↦ A r 0) k (α ∘ finCongr (by simp [multiIndexAbs])) := by
  simp only [colKronPow_apply, Fin.prod_univ_one]
  congr 1
  funext s
  have hsymm :
      (multiIndexTupleEquiv (fun _ : Fin 1 ↦ k)).symm α 0 s =
        α (finCongr
          (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
            multiIndexAbs (fun _ : Fin 1 ↦ k) =
              multiIndexAbs ((fun _ : Fin 1 ↦ k) ∘ Fin.castSucc) + k).symm
          (Fin.natAdd (multiIndexAbs ((fun _ : Fin 1 ↦ k) ∘ Fin.castSucc)) s)) := by
    simp only [multiIndexTupleEquiv, Equiv.coe_fn_symm_mk]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rfl
  rw [hsymm]
  have hval :
      finCongr
          (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
            multiIndexAbs (fun _ : Fin 1 ↦ k) =
              multiIndexAbs ((fun _ : Fin 1 ↦ k) ∘ Fin.castSucc) + k).symm
          (Fin.natAdd (multiIndexAbs ((fun _ : Fin 1 ↦ k) ∘ Fin.castSucc)) s) =
        finCongr (by simp [multiIndexAbs]) s := by
    apply Fin.ext
    change (multiIndexAbs ((fun _ : Fin 1 ↦ k) ∘ Fin.castSucc) + s.1) = s.1
    rw [multiIndexAbs_def, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  exact congrArg α hval

/-! ### 4. Identity Columnwise Kronecker Power and Orthonormality -/

/-- The canonical non-decreasing multi-index tuple associated to `k : Fin n → ℕ`, placing `k j`
copies of `j` in block `j`. -/
def canonicalMultiIndexTuple {n : ℕ} (k : Fin n → ℕ) : Fin (multiIndexAbs k) → Fin n :=
  multiIndexTupleEquiv k (fun j _ ↦ j)

/-- Definitional equation for `canonicalMultiIndexTuple`. -/
theorem canonicalMultiIndexTuple_def {n : ℕ} (k : Fin n → ℕ) :
    canonicalMultiIndexTuple k = multiIndexTupleEquiv k (fun j _ ↦ j) := by
  delta canonicalMultiIndexTuple
  rfl

private theorem sum_ite_canonicalMultiIndexTuple :
    ∀ {n : ℕ} (k : Fin n → ℕ) (j : Fin n),
      (∑ r : Fin (multiIndexAbs k),
        if canonicalMultiIndexTuple k r = j then (1 : ℕ) else 0) = k j
  | 0, _, j => Fin.elim0 j
  | n + 1, k, j => by
    let h : multiIndexAbs k = multiIndexAbs (k ∘ Fin.castSucc) + k (Fin.last n) := by
      rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]
      rfl
    rw [← Equiv.sum_comp (finCongr h).symm]
    have hsplit :
        (∑ r : Fin (multiIndexAbs (k ∘ Fin.castSucc) + k (Fin.last n)),
          if canonicalMultiIndexTuple k ((finCongr h).symm r) = j then (1 : ℕ) else 0) =
        (∑ a : Fin (multiIndexAbs (k ∘ Fin.castSucc)),
          if Fin.castSucc (canonicalMultiIndexTuple (k ∘ Fin.castSucc) a) = j
          then (1 : ℕ) else 0) +
        (∑ _b : Fin (k (Fin.last n)),
          if Fin.last n = j then (1 : ℕ) else 0) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hmap :=
          multiIndexTupleEquiv_map (fun i : Fin n ↦ i.castSucc) (k ∘ Fin.castSucc)
            (fun j _ ↦ j) a
        simp only [canonicalMultiIndexTuple_def, multiIndexTupleEquiv_succ_apply,
          Equiv.apply_symm_apply, Fin.append_left]
        exact congrArg (fun x ↦ if x = j then (1 : ℕ) else 0) hmap
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [canonicalMultiIndexTuple_def, multiIndexTupleEquiv_succ_apply,
          Equiv.apply_symm_apply, Fin.append_right]
    rw [hsplit]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hleft :
          (∑ a : Fin (multiIndexAbs (k ∘ Fin.castSucc)),
            if Fin.castSucc (canonicalMultiIndexTuple (k ∘ Fin.castSucc) a) = Fin.last n
            then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        exact ite_eq_right_iff.mpr fun hne ↦ False.elim (Fin.castSucc_ne_last _ hne)
      rw [hleft, zero_add]
      simp
    · have hright :
          (∑ _b : Fin (k (Fin.last n)),
            if Fin.last n = Fin.castSucc j' then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        exact ite_eq_right_iff.mpr fun hne ↦ False.elim ((Fin.castSucc_ne_last _).symm hne)
      have hleft :
          (∑ a : Fin (multiIndexAbs (k ∘ Fin.castSucc)),
            if Fin.castSucc (canonicalMultiIndexTuple (k ∘ Fin.castSucc) a) = Fin.castSucc j'
            then (1 : ℕ) else 0) = (k ∘ Fin.castSucc) j' := by
        have hcongr :
            (∑ a : Fin (multiIndexAbs (k ∘ Fin.castSucc)),
              if Fin.castSucc (canonicalMultiIndexTuple (k ∘ Fin.castSucc) a) = Fin.castSucc j'
              then (1 : ℕ) else 0) =
            ∑ a : Fin (multiIndexAbs (k ∘ Fin.castSucc)),
              if canonicalMultiIndexTuple (k ∘ Fin.castSucc) a = j' then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Fin.castSucc_inj]
        rw [hcongr, sum_ite_canonicalMultiIndexTuple (k ∘ Fin.castSucc) j']
      rw [hleft, hright, add_zero]
      rfl

/-- Indicator characterization of `I_n^{\mkron k}`: its `α`-entry is `1` iff
`α = canonicalMultiIndexTuple k`, and `0` otherwise. -/
theorem colKronPow_one_apply {n : ℕ} [DecidableEq (Fin n)] (k : Fin n → ℕ)
    (α : Fin (multiIndexAbs k) → Fin n) :
    colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k α =
      if α = canonicalMultiIndexTuple k then 1 else 0 := by
  classical
  by_cases hα : α = canonicalMultiIndexTuple k
  · subst hα
    simp [colKronPow_apply, canonicalMultiIndexTuple_def]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hα h))]
    have hne : (multiIndexTupleEquiv k).symm α ≠ fun j _ ↦ j := by
      intro heq
      apply hα
      rw [canonicalMultiIndexTuple_def]
      exact (Equiv.symm_apply_eq (multiIndexTupleEquiv k)).mp heq
    have hex : ∃ j : Fin n, ∃ s : Fin (k j), (multiIndexTupleEquiv k).symm α j s ≠ j := by
      by_contra hall
      push Not at hall
      apply hne
      funext j s
      exact hall j s
    rcases hex with ⟨j₀, s₀, hjs⟩
    simp only [colKronPow_apply, vecKronPow_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    simp [hjs]

/-- Orthonormality of the columns `[I_n^{\mkron k}]_{: |k| = d}` (`paper.tex:823–826`). -/
theorem colKronPow_one_orthonormal {n d : ℕ} {k k' : Fin n → ℕ}
    (hk : multiIndexAbs k = d) (hk' : multiIndexAbs k' = d) :
    (∑ α : Fin d → Fin n,
      colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k (α ∘ finCongr hk) *
        colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k' (α ∘ finCongr hk')) =
      if k = k' then 1 else 0 := by
  classical
  let α₀ : Fin d → Fin n := canonicalMultiIndexTuple k ∘ finCongr hk.symm
  let α₁ : Fin d → Fin n := canonicalMultiIndexTuple k' ∘ finCongr hk'.symm
  have h0 : ∀ α : Fin d → Fin n,
      (α ∘ finCongr hk = canonicalMultiIndexTuple k) ↔ α = α₀ := by
    intro α
    constructor
    · intro h
      funext r
      have hr := congrFun h (finCongr hk.symm r)
      simpa [α₀] using hr
    · intro h
      subst h
      funext r
      simp [α₀]
  have h1 : ∀ α : Fin d → Fin n,
      (α ∘ finCongr hk' = canonicalMultiIndexTuple k') ↔ α = α₁ := by
    intro α
    constructor
    · intro h
      funext r
      have hr := congrFun h (finCongr hk'.symm r)
      simpa [α₁] using hr
    · intro h
      subst h
      funext r
      simp [α₁]
  have hsum :
      (∑ α : Fin d → Fin n,
        colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k (α ∘ finCongr hk) *
          colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k' (α ∘ finCongr hk')) =
      ∑ α : Fin d → Fin n, if α = α₀ then (if α₀ = α₁ then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [colKronPow_one_apply, h0 α, h1 α]
    by_cases ha0 : α = α₀
    · subst ha0
      simp
    · simp [ha0]
  rw [hsum, Finset.sum_ite_eq' Finset.univ α₀]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hkk' : (α₀ = α₁) ↔ k = k' := by
    constructor
    · intro h
      funext j
      have hc0 :
          (∑ r : Fin d, if α₀ r = j then (1 : ℕ) else 0) = k j := by
        calc
          (∑ r : Fin d, if α₀ r = j then (1 : ℕ) else 0)
            = ∑ r : Fin (multiIndexAbs k),
                if canonicalMultiIndexTuple k r = j then (1 : ℕ) else 0 :=
              Equiv.sum_comp (finCongr hk.symm)
                (fun r ↦ if canonicalMultiIndexTuple k r = j then (1 : ℕ) else 0)
          _ = k j := sum_ite_canonicalMultiIndexTuple k j
      have hc1 :
          (∑ r : Fin d, if α₁ r = j then (1 : ℕ) else 0) = k' j := by
        calc
          (∑ r : Fin d, if α₁ r = j then (1 : ℕ) else 0)
            = ∑ r : Fin (multiIndexAbs k'),
                if canonicalMultiIndexTuple k' r = j then (1 : ℕ) else 0 :=
              Equiv.sum_comp (finCongr hk'.symm)
                (fun r ↦ if canonicalMultiIndexTuple k' r = j then (1 : ℕ) else 0)
          _ = k' j := sum_ite_canonicalMultiIndexTuple k' j
      rw [← hc0, ← hc1, h]
    · intro h
      subst h
      rfl
  by_cases h : k = k'
  · simp [h, hkk'.mpr h]
  · simp [h, mt hkk'.mp h]

/-- Taking the inner product with `I_n^{\mkron k}` extracts the `canonicalMultiIndexTuple k`
coordinate. -/
theorem colKronPow_one_dotProduct {n : ℕ} (k : Fin n → ℕ)
    (w : (Fin (multiIndexAbs k) → Fin n) → ℝ) :
    (∑ α : Fin (multiIndexAbs k) → Fin n,
      colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k α * w α) =
      w (canonicalMultiIndexTuple k) := by
  classical
  have hsum :
      (∑ α : Fin (multiIndexAbs k) → Fin n,
        colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k α * w α) =
      ∑ α : Fin (multiIndexAbs k) → Fin n,
        if α = canonicalMultiIndexTuple k then w α else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [colKronPow_one_apply]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ (canonicalMultiIndexTuple k)]
  simp

/-- Projecting `t^{\otimes d}` onto `I_n^{\mkron k}` for `|k| = d` yields the monomial `t^k`. -/
theorem sum_multiIndexFinset_colKronPow_one_mul_vecKronPow {n d : ℕ} (t : Fin n → ℝ)
    (k : Fin n → ℕ) (hk : multiIndexAbs k = d) :
    (∑ α : Fin d → Fin n,
      vecKronPow t d α *
        colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k (α ∘ finCongr hk)) =
      multiIndexPow t k := by
  let e : (Fin (multiIndexAbs k) → Fin n) ≃ (Fin d → Fin n) :=
    Equiv.arrowCongr (finCongr hk) (Equiv.refl (Fin n))
  rw [← Equiv.sum_comp e]
  have hsum :
      (∑ β : Fin (multiIndexAbs k) → Fin n,
        vecKronPow t d (e β) *
          colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k ((e β) ∘ finCongr hk)) =
      ∑ β : Fin (multiIndexAbs k) → Fin n,
        colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k β * vecKronPow t (multiIndexAbs k) β := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have heβ : (e β) ∘ finCongr hk = β := by
      funext r
      simp [e]
    have hvec : vecKronPow t d (e β) = vecKronPow t (multiIndexAbs k) β := by
      simp only [vecKronPow_apply, e, Equiv.arrowCongr_apply]
      exact Fin.prod_congr' (fun r ↦ t (β r)) hk.symm
    rw [heβ, hvec, mul_comm]
  rw [hsum, colKronPow_one_dotProduct]
  calc
    vecKronPow t (multiIndexAbs k) (canonicalMultiIndexTuple k)
      = ∏ j : Fin n, vecKronPow t (k j) (fun _ ↦ j) :=
        vecKronPow_multiIndexTupleEquiv t k (fun j _ ↦ j)
    _ = multiIndexPow t k := by
        simp [multiIndexPow, vecKronPow]

/-! ### 5. Matrix Vectorization Kronecker Power -/

/-- Equivalence pairing consecutive coordinates `(Fin i → α × α) ≃ (Fin (2 * i) → α)`. -/
def pairTupleEquiv (i : ℕ) {α : Type*} : (Fin i → α × α) ≃ (Fin (2 * i) → α) where
  toFun p r :=
    let js := finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 i) r)
    (finTwoArrowEquiv α).symm (p js.1) js.2
  invFun g j :=
    finTwoArrowEquiv α fun s ↦ g (finCongr (Nat.mul_comm i 2) (finProdFinEquiv (j, s)))
  left_inv p := by
    funext j
    have hsub :
        (fun s : Fin 2 ↦
          let js := finProdFinEquiv.symm
            (finCongr (Nat.mul_comm 2 i) (finCongr (Nat.mul_comm i 2) (finProdFinEquiv (j, s))))
          (finTwoArrowEquiv α).symm (p js.1) js.2) =
        (finTwoArrowEquiv α).symm (p j) := by
      funext s
      simp
    dsimp only
    rw [hsub, Equiv.apply_symm_apply]
  right_inv g := by
    funext r
    dsimp only
    set js := finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 i) r)
    have happ :
        (finTwoArrowEquiv α).symm
          (finTwoArrowEquiv α fun s ↦
            g (finCongr (Nat.mul_comm i 2) (finProdFinEquiv (js.1, s))))
          js.2 =
        g (finCongr (Nat.mul_comm i 2) (finProdFinEquiv js)) := by
      rw [Equiv.symm_apply_apply]
    rw [happ]
    dsimp only [js]
    rw [Equiv.apply_symm_apply]
    simp

/-- Evaluation of `pairTupleEquiv`. -/
theorem pairTupleEquiv_apply (i : ℕ) {α : Type*} (p : Fin i → α × α) (r : Fin (2 * i)) :
    pairTupleEquiv i p r =
      (finTwoArrowEquiv α).symm (p (finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 i) r)).1)
        (finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 i) r)).2 := by
  simp only [pairTupleEquiv, Equiv.coe_fn_mk]

/-- Evaluation of `(pairTupleEquiv i).symm`. -/
theorem pairTupleEquiv_symm_apply (i : ℕ) {α : Type*} (g : Fin (2 * i) → α) (j : Fin i) :
    (pairTupleEquiv i).symm g j =
      finTwoArrowEquiv α fun s ↦ g (finCongr (Nat.mul_comm i 2) (finProdFinEquiv (j, s))) := by
  simp only [pairTupleEquiv, Equiv.coe_fn_symm_mk]

/-- The `i`-th Kronecker power `(vec C)^{\otimes i}` of the columnwise vectorization `C.vec`
of an `n × n` matrix `C`. -/
noncomputable def vecMatKronPow {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i : ℕ) (α : Fin (2 * i) → Fin n) : ℝ :=
  vecKronPow C.vec i ((pairTupleEquiv i).symm α)

/-- Definitional equation for `vecMatKronPow`. -/
theorem vecMatKronPow_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    vecMatKronPow C i = fun α ↦ vecKronPow C.vec i ((pairTupleEquiv i).symm α) := by
  delta vecMatKronPow
  rfl

/-- Pointwise evaluation of `vecMatKronPow`. -/
@[simp]
theorem vecMatKronPow_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i : ℕ) (α : Fin (2 * i) → Fin n) :
    vecMatKronPow C i α = vecKronPow C.vec i ((pairTupleEquiv i).symm α) := by
  delta vecMatKronPow
  rfl

private theorem vecKronPow_pairTupleEquiv {n : ℕ} (t : Fin n → ℝ) (i : ℕ)
    (p : Fin i → Fin n × Fin n) :
    vecKronPow t (2 * i) (pairTupleEquiv i p) = ∏ j : Fin i, t (p j).1 * t (p j).2 := by
  let e : Fin i × Fin 2 ≃ Fin (2 * i) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm i 2))
  simp only [vecKronPow_apply]
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  simp only [e, Equiv.trans_apply, pairTupleEquiv_apply, finCongr_apply, Fin.cast_cast,
    Fin.cast_eq_self, Equiv.symm_apply_apply]
  rfl

/-- Quadratic-form Kronecker identity `((vec C)^{\otimes i})ᵀ t^{\otimes 2i} = (tᵀ C t)^i`. -/
theorem vecMatKronPow_dotProduct_vecKronPow {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (i : ℕ) :
    (∑ α : Fin (2 * i) → Fin n, vecMatKronPow C i α * vecKronPow t (2 * i) α) =
      (t ⬝ᵥ (C *ᵥ t)) ^ i := by
  rw [← Equiv.sum_comp (pairTupleEquiv i)]
  have hquad :
      (∑ ab : Fin n × Fin n, C.vec ab * (t ab.1 * t ab.2)) = t ⬝ᵥ (C *ᵥ t) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.vec_eq_uncurry, Function.uncurry_apply_pair, dotProduct, Matrix.mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  calc
    (∑ p : Fin i → Fin n × Fin n,
      vecMatKronPow C i (pairTupleEquiv i p) * vecKronPow t (2 * i) (pairTupleEquiv i p))
      = ∑ p : Fin i → Fin n × Fin n,
          ∏ j : Fin i, C.vec (p j) * (t (p j).1 * t (p j).2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [vecMatKronPow_apply, Equiv.symm_apply_apply, vecKronPow_apply,
            vecKronPow_pairTupleEquiv t i p, ← Finset.prod_mul_distrib]
    _ = ∏ _j : Fin i, ∑ ab : Fin n × Fin n, C.vec ab * (t ab.1 * t ab.2) :=
          (Fintype.prod_sum fun (_ : Fin i) (ab : Fin n × Fin n) ↦
            C.vec ab * (t ab.1 * t ab.2)).symm
    _ = (t ⬝ᵥ (C *ᵥ t)) ^ i := by
          rw [hquad, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 6. Tensor Product of Kronecker Vectors and Bridge to `Matrix.kronecker` -/

/-- Kronecker product `u ⊗ v` of two multi-index tensors `u : (Fin a → Fin n) → ℝ` and
`v : (Fin b → Fin n) → ℝ`, indexed by `Fin (a + b) → Fin n`. -/
def kronVecProd {n a b : ℕ} (u : (Fin a → Fin n) → ℝ) (v : (Fin b → Fin n) → ℝ)
    (α : Fin (a + b) → Fin n) : ℝ :=
  u (fun r ↦ α (Fin.castAdd b r)) * v (fun s ↦ α (Fin.natAdd a s))

/-- Definitional equation for `kronVecProd`. -/
theorem kronVecProd_def {n a b : ℕ} (u : (Fin a → Fin n) → ℝ) (v : (Fin b → Fin n) → ℝ) :
    kronVecProd u v = fun α ↦
      u (fun r ↦ α (Fin.castAdd b r)) * v (fun s ↦ α (Fin.natAdd a s)) := by
  delta kronVecProd
  rfl

/-- Pointwise evaluation of `kronVecProd`. -/
@[simp]
theorem kronVecProd_apply {n a b : ℕ} (u : (Fin a → Fin n) → ℝ) (v : (Fin b → Fin n) → ℝ)
    (α : Fin (a + b) → Fin n) :
    kronVecProd u v α = u (fun r ↦ α (Fin.castAdd b r)) * v (fun s ↦ α (Fin.natAdd a s)) := by
  delta kronVecProd
  rfl

/-- Mixed-product property
`(u ⊗ v)ᵀ t^{\otimes (a + b)} = (uᵀ t^{\otimes a})(vᵀ t^{\otimes b})`. -/
theorem kronVecProd_dotProduct_vecKronPow {n a b : ℕ}
    (u : (Fin a → Fin n) → ℝ) (v : (Fin b → Fin n) → ℝ) (t : Fin n → ℝ) :
    (∑ α : Fin (a + b) → Fin n, kronVecProd u v α * vecKronPow t (a + b) α) =
      (∑ β : Fin a → Fin n, u β * vecKronPow t a β) *
        (∑ γ : Fin b → Fin n, v γ * vecKronPow t b γ) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv a b)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  have happ : Fin.appendEquiv a b (β, γ) = Fin.append β γ := rfl
  rw [happ, kronVecProd_apply, ← vecKronPow_append]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- Identification of `kronVecProd` on concatenated indices `Fin.append β γ` with
`Matrix.kronecker (Matrix.replicateCol Unit u) (Matrix.replicateCol Unit v)`. -/
theorem kronVecProd_eq_kronecker {n a b : ℕ}
    (u : (Fin a → Fin n) → ℝ) (v : (Fin b → Fin n) → ℝ)
    (β : Fin a → Fin n) (γ : Fin b → Fin n) :
    kronVecProd u v (Fin.append β γ) =
      Matrix.kronecker (Matrix.replicateCol Unit u)
        (Matrix.replicateCol Unit v) (β, γ) ((), ()) := by
  simp [kronVecProd, Fin.append_left, Fin.append_right]

end Papers.arxiv_2601_19954
