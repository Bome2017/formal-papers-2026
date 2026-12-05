module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.RegularSymmetricCombinatorics

import Mathlib.Basic.Real.Sign
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raw Coordinate Model of the Even-Dimensional Regular Symmetric Spaces

This module builds the raw coordinate model of the even-dimensional regular symmetric subspaces
`V_{n, a} ⊆ ℓ_1^{2 n! 2^n}(ℝ)` (`n` even, `n ≥ 4`, `a ≥ 0`) indexed by
`EvenDimIdx n = Bool × (Equiv.Perm (Fin n) × (Fin n → ℤˣ))` (`Proposition 5.1(ii)` of
Kania–Lewicki, `arXiv:2604.10771`).

## Main declarations

- `Papers.arxiv_2604_10771.evenDimRawBasisVec`,
  `Papers.arxiv_2604_10771.evenDimRawSubspace`: raw basis vectors `u_k` (`k : Fin n`) and their
  linear span in `PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)`.
- `Papers.arxiv_2604_10771.evenDimRawProj`,
  `Papers.arxiv_2604_10771.evenDimRawProj_apply_self`,
  `Papers.arxiv_2604_10771.evenDimRawProj_row_norm`: weighted orthogonal projection onto
  `evenDimRawSubspace n a` and computation of its uniform column `ℓ_1`-norm `rhoN n a`.
- `Papers.arxiv_2604_10771.finrank_evenDimRawSubspace`: dimension `n` of `evenDimRawSubspace n a`.
- `Papers.arxiv_2604_10771.evenDimSignMat`,
  `Papers.arxiv_2604_10771.evenDimCMWeight`: Chalmers–Metcalf sign matrix and positive weights
  for `evenDimRawProj n a`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:examples}`,
`Proposition 5.1(ii)`, `lines 744–783`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Function Module
open scoped BigOperators ENNReal NNReal

section EvenDimRaw

private lemma submodule_coe_finset_sum {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) (s : Finset α) (f : α → S) :
    ((∑ x ∈ s, f x : S) : M) = ∑ x ∈ s, (f x : M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma raw_piLp_finset_sum_ofLp {α ι : Type*} (s : Finset α)
    (f : α → PiLp 1 (fun _ : ι ↦ ℝ)) (j : ι) :
    (∑ x ∈ s, f x).ofLp j = ∑ x ∈ s, (f x).ofLp j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Raw basis vector `u_k` (`k : Fin n`) indexed by `EvenDimIdx n`. -/
@[expose] noncomputable def evenDimRawBasisVec (n : ℕ) (a : ℝ) (k : Fin n) :
    PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ) :=
  WithLp.toLp 1 fun i : EvenDimIdx n ↦
    if a = 0 then (i.2.2 k : ℝ)
    else match i.1 with
      | false => (i.2.2 k : ℝ)
      | true =>
        if h0 : 0 < n then
          if i.2.1 ⟨0, h0⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0
        else 0

/-- Explicit coordinate formula for `evenDimRawBasisVec`. -/
theorem evenDimRawBasisVec_apply {n : ℕ} {a : ℝ} (k : Fin n) (i : EvenDimIdx n) :
    (evenDimRawBasisVec n a k).ofLp i =
      if a = 0 then (i.2.2 k : ℝ)
      else match i.1 with
        | false => (i.2.2 k : ℝ)
        | true =>
          if h0 : 0 < n then
            if i.2.1 ⟨0, h0⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0
          else 0 := rfl

/-- Coordinate formula for `evenDimRawBasisVec` when `a = 0`. -/
theorem evenDimRawBasisVec_of_zero {n : ℕ} {a : ℝ} (ha0 : a = 0) (k : Fin n)
    (i : EvenDimIdx n) :
    (evenDimRawBasisVec n a k).ofLp i = (i.2.2 k : ℝ) := by
  simp [evenDimRawBasisVec, ha0]

/-- Coordinate formula on the `false` copy of `EvenDimIdx n`. -/
theorem evenDimRawBasisVec_false {n : ℕ} {a : ℝ} (ha0 : a ≠ 0) (k : Fin n)
    (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    (evenDimRawBasisVec n a k).ofLp (false, (π, ε)) = (ε k : ℝ) := by
  simp [evenDimRawBasisVec, ha0]

/-- Coordinate formula on the `true` copy of `EvenDimIdx n`. -/
theorem evenDimRawBasisVec_true {n : ℕ} (hn1 : 1 ≤ n) {a : ℝ} (ha0 : a ≠ 0) (k : Fin n)
    (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    (evenDimRawBasisVec n a k).ofLp (true, (π, ε)) =
      if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0 := by
  have hpos : 0 < n := by omega
  simp [evenDimRawBasisVec, ha0, hpos]

/-- Coordinate formula on `i : EvenDimIdx n` with `i.1 = true`. -/
theorem evenDimRawBasisVec_true_coord {n : ℕ} (hpos : 0 < n) {a : ℝ} (ha0 : a ≠ 0)
    (k : Fin n) (i : EvenDimIdx n) (hi : i.1 = true) :
    (evenDimRawBasisVec n a k).ofLp i =
      if i.2.1 ⟨0, hpos⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0 := by
  simp [evenDimRawBasisVec, ha0, hi, hpos]

/-- Raw subspace spanned by `evenDimRawBasisVec n a` in `PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)`. -/
@[expose] noncomputable def evenDimRawSubspace (n : ℕ) (a : ℝ) :
    Submodule ℝ (PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)) :=
  Submodule.span ℝ (Set.range (evenDimRawBasisVec n a))

/-- Definitional unfolding of `evenDimRawSubspace`. -/
theorem evenDimRawSubspace_def (n : ℕ) (a : ℝ) :
    evenDimRawSubspace n a = Submodule.span ℝ (Set.range (evenDimRawBasisVec n a)) :=
  (rfl)

/-- Orthogonality weight on `EvenDimIdx n`. -/
@[expose] noncomputable def evenDimRawWeight (n : ℕ) (a : ℝ) (i : EvenDimIdx n) : ℝ :=
  if a = 0 then 1
  else match i.1 with
    | false => 1
    | true =>
      (2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
        ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))

/-- Definitional unfolding of `evenDimRawWeight`. -/
theorem evenDimRawWeight_def (n : ℕ) (a : ℝ) (i : EvenDimIdx n) :
    evenDimRawWeight n a i =
      if a = 0 then 1
      else match i.1 with
        | false => 1
        | true =>
          (2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
            ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a)) :=
  (rfl)

/-- Weighted squared norm of each raw basis vector `evenDimRawBasisVec n a k`. -/
@[expose] noncomputable def evenDimRawNormSq (n : ℕ) (a : ℝ) : ℝ :=
  if a = 0 then
    (2 : ℝ) * (n.factorial : ℝ) * (2 : ℝ) ^ n
  else
    let b := (n : ℝ) * a / (2 : ℝ) ^ (n - 1)
    let w := (2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
      ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))
    ((n - 1).factorial : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) + w * b ^ 2)

/-- Positivity of `evenDimRawNormSq n a` for `4 ≤ n` and `0 ≤ a`. -/
theorem evenDimRawNormSq_pos {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    0 < evenDimRawNormSq n a := by
  by_cases ha0 : a = 0
  · simp only [evenDimRawNormSq, ha0, ↓reduceIte]
    have hfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  · simp only [evenDimRawNormSq, ha0, ↓reduceIte]
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
    positivity

/-- Count of permutations in `Equiv.Perm (Fin n)` sending `0` to `r` cast to `ℝ`. -/
theorem sum_perm_apply_zero_eq {n : ℕ} (hn1 : 1 ≤ n) (r : Fin n) :
    ∑ π : Equiv.Perm (Fin n), (if π ⟨0, hn1⟩ = r then (1 : ℝ) else 0) =
      ((n - 1).factorial : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  exact card_perm_apply_zero hn1 r

/-- Weighted orthogonality of `evenDimRawBasisVec n a`. -/
theorem evenDimRawBasisVec_inner {n : ℕ} (hn4 : 4 ≤ n) (a : ℝ) (k m : Fin n) :
    ∑ i : EvenDimIdx n,
      evenDimRawWeight n a i * (evenDimRawBasisVec n a k).ofLp i *
        (evenDimRawBasisVec n a m).ofLp i =
      if k = m then evenDimRawNormSq n a else 0 := by
  have hn1 : 1 ≤ n := by omega
  have hperm_zero : ∀ r : Fin n,
      ∑ π : Equiv.Perm (Fin n), (if π ⟨0, hn1⟩ = r then (1 : ℝ) else 0) =
        ((n - 1).factorial : ℝ) := sum_perm_apply_zero_eq hn1
  by_cases ha0 : a = 0
  · simp only [evenDimRawWeight, evenDimRawNormSq, ha0, ↓reduceIte, one_mul,
      evenDimRawBasisVec_of_zero rfl]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    have hhalf : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ, (ε k : ℝ) * (ε m : ℝ) =
        if k = m then (n.factorial : ℝ) * (2 : ℝ) ^ n else 0 := by
      simp_rw [sum_units_int_mul k m]
      by_cases hkm : k = m
      · simp [hkm, Fintype.card_perm]
      · simp [hkm]
    rw [hhalf]
    by_cases hkm : k = m
    · simp only [hkm, ↓reduceIte]
      ring
    · simp [hkm]
  · simp only [evenDimRawWeight, evenDimRawNormSq, ha0, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, evenDimRawBasisVec_false ha0, evenDimRawBasisVec_true hn1 ha0]
    have ht1 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
        1 * (ε k : ℝ) * (ε m : ℝ) =
        if k = m then (n.factorial : ℝ) * (2 : ℝ) ^ n else 0 := by
      simp_rw [one_mul, sum_units_int_mul k m]
      by_cases hkm : k = m
      · simp [hkm, Fintype.card_perm]
      · simp [hkm]
    have ht2 : ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
        ((2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
          ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))) *
          (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0) *
          (if π ⟨0, hn1⟩ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0) =
        if k = m then
          ((n - 1).factorial : ℝ) * (2 : ℝ) ^ n *
            (((2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
              ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))) *
              ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2)
        else 0 := by
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte]
        have hterm : ∀ π : Equiv.Perm (Fin n), ∀ ε : Fin n → ℤˣ,
            ((2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
              ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))) *
              (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0) *
              (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0) =
            (if π ⟨0, hn1⟩ = k then (1 : ℝ) else 0) *
              (((2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
                ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))) *
                ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2) *
              ((ε k : ℝ) * (ε k : ℝ)) := by
          intro π ε
          by_cases hp : π ⟨0, hn1⟩ = k <;> simp [hp]; ring
        simp_rw [hterm, ← Finset.mul_sum, sum_units_int_mul k k]
        simp only [↓reduceIte, ← Finset.sum_mul, hperm_zero k]
        ring
      · simp only [hkm, ↓reduceIte]
        refine Finset.sum_eq_zero fun π _ ↦ Finset.sum_eq_zero fun ε _ ↦ ?_
        by_cases hpk : π ⟨0, hn1⟩ = k
        · simp [hpk, hkm]
        · simp [hpk]
    rw [ht1, ht2]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [Nat.factorial_succ]
      rw [hfact]
      ring
    · simp [hkm]

/-- Weighted orthogonal projection onto `evenDimRawSubspace n a`. -/
@[expose] noncomputable def evenDimRawProj (n : ℕ) (a : ℝ) :
    PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ) →L[ℝ] evenDimRawSubspace n a :=
  let d := (evenDimRawNormSq n a)⁻¹
  let f : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ) →ₗ[ℝ] evenDimRawSubspace n a :=
    { toFun := fun x ↦
        ∑ k : Fin n,
          (d * ∑ i : EvenDimIdx n,
            evenDimRawWeight n a i * (evenDimRawBasisVec n a k).ofLp i * x.ofLp i) •
            ⟨evenDimRawBasisVec n a k, Submodule.subset_span ⟨k, rfl⟩⟩
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_smul]
        congr 1
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul]
        congr 1
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hsum : ∑ i : EvenDimIdx n,
            evenDimRawWeight n a i * (evenDimRawBasisVec n a k).ofLp i * (r * x.ofLp i) =
            r * ∑ i : EvenDimIdx n,
              evenDimRawWeight n a i * (evenDimRawBasisVec n a k).ofLp i * x.ofLp i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]
        ring }
  f.toContinuousLinearMap

/-- `evenDimRawProj n a` fixes each raw basis vector `evenDimRawBasisVec n a m`. -/
theorem evenDimRawProj_apply_basis {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) (m : Fin n) :
    evenDimRawProj n a (evenDimRawBasisVec n a m) =
      ⟨evenDimRawBasisVec n a m, Submodule.subset_span ⟨m, rfl⟩⟩ := by
  have hd : evenDimRawNormSq n a ≠ 0 := (evenDimRawNormSq_pos hn4 ha).ne'
  apply Subtype.ext
  simp only [evenDimRawProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, submodule_coe_finset_sum, SetLike.val_smul]
  simp_rw [evenDimRawBasisVec_inner hn4 a]
  rw [Finset.sum_eq_single m]
  · simp [inv_mul_cancel₀ hd]
  · intro k _ hkm
    simp [hkm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- `evenDimRawProj n a` acts as the identity on `evenDimRawSubspace n a`. -/
theorem evenDimRawProj_apply_self {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (y : evenDimRawSubspace n a) :
    evenDimRawProj n a y = y := by
  obtain ⟨u, hu⟩ := y
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact evenDimRawProj_apply_basis hn4 ha m
  | zero =>
    exact map_zero (evenDimRawProj n a)
  | add x y _ _ ihx ihy =>
    change evenDimRawProj n a (x + y) =
      ⟨x, ‹x ∈ evenDimRawSubspace n a›⟩ + ⟨y, ‹y ∈ evenDimRawSubspace n a›⟩
    rw [map_add, ihx, ihy]
  | smul r x _ ihx =>
    change evenDimRawProj n a (r • x) = r • ⟨x, ‹x ∈ evenDimRawSubspace n a›⟩
    rw [map_smul, ihx]

/-- Dimension of `evenDimRawSubspace n a` is `n` for `4 ≤ n` and `0 ≤ a`. -/
theorem finrank_evenDimRawSubspace {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Module.finrank ℝ (evenDimRawSubspace n a) = n := by
  let v : Fin n → evenDimRawSubspace n a :=
    fun k ↦ ⟨evenDimRawBasisVec n a k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have hproj := congrArg (fun w : evenDimRawSubspace n a ↦ evenDimRawProj n a w) hc
    simp only [submodule_coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero, map_sum,
      map_smul, map_zero] at hproj
    dsimp only [v] at hproj
    simp_rw [evenDimRawProj_apply_basis hn4 ha] at hproj
    have hcoeff := congrArg (fun w : evenDimRawSubspace n a ↦
      ∑ i : EvenDimIdx n,
        evenDimRawWeight n a i * (evenDimRawBasisVec n a m).ofLp i *
          (w : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp i) hproj
    simp only [submodule_coe_finset_sum, SetLike.val_smul, raw_piLp_finset_sum_ofLp,
      PiLp.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, PiLp.zero_apply,
      mul_zero, Finset.sum_const_zero] at hcoeff
    have hswap : ∑ i : EvenDimIdx n,
        evenDimRawWeight n a i * (evenDimRawBasisVec n a m).ofLp i *
          ∑ k : Fin n, c k * (evenDimRawBasisVec n a k).ofLp i =
        ∑ k : Fin n, c k * ∑ i : EvenDimIdx n,
          evenDimRawWeight n a i * (evenDimRawBasisVec n a m).ofLp i *
            (evenDimRawBasisVec n a k).ofLp i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap] at hcoeff
    simp_rw [evenDimRawBasisVec_inner hn4 a] at hcoeff
    rw [Finset.sum_eq_single m] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (evenDimRawNormSq_pos hn4 ha).ne'
    · intro k _ hkm
      simp [Ne.symm hkm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨u, hu⟩ _
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, rfl⟩
    | zero =>
      exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      have heq : (⟨x + y, Submodule.add_mem _ hx hy⟩ : evenDimRawSubspace n a) =
          ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
      rw [heq]
      exact Submodule.add_mem _ (ihx trivial) (ihy trivial)
    | smul r x hx ihx =>
      have heq : (⟨r • x, Submodule.smul_mem _ r hx⟩ : evenDimRawSubspace n a) =
          r • ⟨x, hx⟩ := Subtype.ext rfl
      rw [heq]
      exact Submodule.smul_mem _ r (ihx trivial)
  simpa using finrank_eq_card_basis (Basis.mk hli hsp)

/-- Row inner product `∑_k (u_k)_i (u_k)_j` on `EvenDimIdx n`. -/
@[expose] noncomputable def evenDimRowDot (n : ℕ) (a : ℝ) (i j : EvenDimIdx n) : ℝ :=
  ∑ k : Fin n, (evenDimRawBasisVec n a k).ofLp i * (evenDimRawBasisVec n a k).ofLp j

/-- Definitional unfolding of `evenDimRowDot`. -/
theorem evenDimRowDot_def (n : ℕ) (a : ℝ) (i j : EvenDimIdx n) :
    evenDimRowDot n a i j =
      ∑ k : Fin n, (evenDimRawBasisVec n a k).ofLp i * (evenDimRawBasisVec n a k).ofLp j :=
  (rfl)

/-- Matrix entry `(i, j)` of `evenDimRawProj n a` in the canonical basis. -/
theorem evenDimRawProj_single_coord (n : ℕ) (a : ℝ) (i j : EvenDimIdx n) :
    (evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j =
      (evenDimRawNormSq n a)⁻¹ * evenDimRawWeight n a i * evenDimRowDot n a i j := by
  simp only [evenDimRawProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, submodule_coe_finset_sum, SetLike.val_smul, raw_piLp_finset_sum_ofLp,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [evenDimRowDot]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Sign matrix `ε_{ij} = sign(evenDimRowDot n a i j)` for `evenDimRawProj n a`. -/
@[expose] noncomputable def evenDimSignMat (n : ℕ) (a : ℝ) (i j : EvenDimIdx n) : ℝ :=
  Real.sign (evenDimRowDot n a i j)

/-- Definitional unfolding of `evenDimSignMat`. -/
theorem evenDimSignMat_def (n : ℕ) (a : ℝ) (i j : EvenDimIdx n) :
    evenDimSignMat n a i j = Real.sign (evenDimRowDot n a i j) :=
  (rfl)

/-- Every entry of `evenDimSignMat n a` has absolute value at most `1`. -/
theorem evenDimSignMat_abs_le_one (n : ℕ) (a : ℝ) (i j : EvenDimIdx n) :
    |evenDimSignMat n a i j| ≤ 1 := by
  dsimp only [evenDimSignMat]
  rcases lt_trichotomy (evenDimRowDot n a i j) 0 with h | h | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, h]

/-- Sign alignment between `evenDimSignMat n a` and the columns of `evenDimRawProj n a`. -/
theorem evenDimSignMat_align {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (i j : EvenDimIdx n) :
    evenDimSignMat n a i j *
        (evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j =
      |(evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j| := by
  rw [evenDimRawProj_single_coord]
  have hden : 0 ≤ (evenDimRawNormSq n a)⁻¹ := inv_nonneg.mpr (evenDimRawNormSq_pos hn4 ha).le
  have hw : 0 ≤ evenDimRawWeight n a i := by
    by_cases ha0 : a = 0
    · simp [evenDimRawWeight, ha0]
    · simp only [evenDimRawWeight, ha0, ↓reduceIte]
      cases i.1
      · exact zero_le_one
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
        have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hden, abs_of_nonneg hw]
  set d := evenDimRowDot n a i j
  dsimp only [evenDimSignMat]
  have hsign : Real.sign d * d = |d| := by
    rcases lt_trichotomy d 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [heq, Real.sign_zero, abs_zero, zero_mul]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  calc Real.sign d * ((evenDimRawNormSq n a)⁻¹ * evenDimRawWeight n a i * d)
      = (evenDimRawNormSq n a)⁻¹ * evenDimRawWeight n a i * (Real.sign d * d) := by ring
    _ = (evenDimRawNormSq n a)⁻¹ * evenDimRawWeight n a i * |d| := by rw [hsign]

/-- Every column of `evenDimRawProj n a` has `ℓ_1`-norm equal to `rhoN n a`. -/
theorem evenDimRawProj_row_norm {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (i : EvenDimIdx n) :
    ‖(evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ))‖ =
      rhoN n a := by
  have hn1 : 1 ≤ n := by omega
  have hden_pos : 0 < evenDimRawNormSq n a := evenDimRawNormSq_pos hn4 ha
  rw [PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs, evenDimRawProj_single_coord, abs_mul,
    abs_of_pos (inv_pos.mpr hden_pos)]
  rw [← Finset.mul_sum]
  by_cases ha0 : a = 0
  · simp only [evenDimRawWeight, evenDimRawNormSq, evenDimRowDot, evenDimRawBasisVec_apply,
      ha0, ↓reduceIte, abs_one, mul_one]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    have hslice : ∀ _ : Bool,
        ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          |∑ k : Fin n, (i.2.2 k : ℝ) * (ε k : ℝ)| =
          (n.factorial : ℝ) * (2 * (evenCombConst n : ℝ)) := by
      intro _
      let shift : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
        { toFun := fun ε k ↦ i.2.2 k * ε k
          invFun := fun ε k ↦ i.2.2 k * ε k
          left_inv := fun ε ↦ by
            ext k; rcases Int.units_eq_one_or (i.2.2 k) with h | h <;> simp [h]
          right_inv := fun ε ↦ by
            ext k; rcases Int.units_eq_one_or (i.2.2 k) with h | h <;> simp [h] }
      have hinner : ∑ ε : Fin n → ℤˣ, |∑ k : Fin n, (i.2.2 k : ℝ) * (ε k : ℝ)| =
          ∑ ε : Fin n → ℤˣ, |∑ k : Fin n, (ε k : ℝ)| := by
        rw [← shift.sum_comp]
        refine Finset.sum_congr rfl fun ε _ ↦ congrArg abs ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [shift]
        rcases Int.units_eq_one_or (i.2.2 k) with h | h <;> simp [h]
      rw [hinner, sum_abs_units_int_sum hn_even, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hslice false, rhoN_zero]
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ d => simp [pow_succ']
    rw [h2]
    field_simp
    ring
  · have hpos : 0 < n := by omega
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [Nat.factorial_succ]
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ d => simp [pow_succ']
    have hperm_zero : ∀ r : Fin n,
        ∑ π : Equiv.Perm (Fin n), (if π ⟨0, hn1⟩ = r then (1 : ℝ) else 0) =
          ((n - 1).factorial : ℝ) := sum_perm_apply_zero_eq hn1
    simp only [evenDimRawWeight, evenDimRawNormSq, evenDimRowDot, ha0, ↓reduceIte]
    cases hi : i.1
    · simp only [abs_one, mul_one]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_prod_type, evenDimRawBasisVec_false ha0,
        evenDimRawBasisVec_true hn1 ha0]
      have ht1 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          |∑ k : Fin n, (i.2.2 k : ℝ) * (ε k : ℝ)| =
          (n.factorial : ℝ) * (2 * (evenCombConst n : ℝ)) := by
        let shift : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
          { toFun := fun ε k ↦ i.2.2 k * ε k
            invFun := fun ε k ↦ i.2.2 k * ε k
            left_inv := fun ε ↦ by
              ext k; rcases Int.units_eq_one_or (i.2.2 k) with h | h <;> simp [h]
            right_inv := fun ε ↦ by
              ext k; rcases Int.units_eq_one_or (i.2.2 k) with h | h <;> simp [h] }
        have hinner : ∑ ε : Fin n → ℤˣ, |∑ k : Fin n, (i.2.2 k : ℝ) * (ε k : ℝ)| =
            ∑ ε : Fin n → ℤˣ, |∑ k : Fin n, (ε k : ℝ)| := by
          rw [← shift.sum_comp]
          refine Finset.sum_congr rfl fun ε _ ↦ congrArg abs ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [shift]
          rcases Int.units_eq_one_or (i.2.2 k) with h | h <;> simp [h]
        rw [hinner, sum_abs_units_int_sum hn_even, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have ht2 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          |∑ k : Fin n, (i.2.2 k : ℝ) *
            (if ‹Equiv.Perm (Fin n)› ⟨0, hn1⟩ = k then
              ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0)| =
          (n.factorial : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) := by
        have hterm : ∀ π : Equiv.Perm (Fin n), ∀ ε : Fin n → ℤˣ,
            |∑ k : Fin n, (i.2.2 k : ℝ) *
              (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0)| =
              (n : ℝ) * a / (2 : ℝ) ^ (n - 1) := by
          intro π ε
          rw [Finset.sum_eq_single (π ⟨0, hn1⟩)]
          · simp only [↓reduceIte, abs_mul, abs_of_pos (show 0 < (n : ℝ) * a / (2 : ℝ) ^ (n - 1) by
              positivity)]
            rcases Int.units_eq_one_or (i.2.2 (π ⟨0, hn1⟩)) with h1 | h1 <;>
              rcases Int.units_eq_one_or (ε (π ⟨0, hn1⟩)) with h2 | h2 <;>
              simp [h1, h2]
          · intro k _ hne
            simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp_rw [hterm]
        simp [Fintype.card_perm, mul_assoc]
      simp only [evenDimRawBasisVec_apply, ha0, hi, ↓reduceIte]
      rw [ht1, ht2, rhoN_def, hfact, h2n]
      field_simp
      ring
    · have hw_pos : 0 < (2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
          ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a)) := by positivity
      simp only [abs_of_pos hw_pos]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_prod_type, evenDimRawBasisVec_false ha0,
        evenDimRawBasisVec_true hn1 ha0]
      set k₀ := i.2.1 ⟨0, hn1⟩
      have ht1 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          |∑ k : Fin n, (if k₀ = k then
            ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0) * (ε k : ℝ)| =
          (n.factorial : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) := by
        have hterm : ∀ ε : Fin n → ℤˣ,
            |∑ k : Fin n, (if k₀ = k then
              ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0) * (ε k : ℝ)| =
              (n : ℝ) * a / (2 : ℝ) ^ (n - 1) := by
          intro ε
          rw [Finset.sum_eq_single k₀]
          · simp only [↓reduceIte, abs_mul, abs_of_pos (show 0 < (n : ℝ) * a / (2 : ℝ) ^ (n - 1) by
              positivity)]
            rcases Int.units_eq_one_or (i.2.2 k₀) with h1 | h1 <;>
              rcases Int.units_eq_one_or (ε k₀) with h2 | h2 <;>
              simp [h1, h2]
          · intro k _ hne
            simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp_rw [hterm]
        simp [Fintype.card_perm, mul_assoc]
      have ht2 : ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          |∑ k : Fin n,
            (if k₀ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0) *
            (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0)| =
          ((n - 1).factorial : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2 := by
        have hterm : ∀ π : Equiv.Perm (Fin n), ∀ ε : Fin n → ℤˣ,
            |∑ k : Fin n,
              (if k₀ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) else 0) *
              (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0)| =
            (if π ⟨0, hn1⟩ = k₀ then (1 : ℝ) else 0) *
              ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2 := by
          intro π ε
          rw [Finset.sum_eq_single k₀]
          · by_cases hp : π ⟨0, hn1⟩ = k₀
            · simp only [hp, ↓reduceIte, one_mul, abs_mul,
                abs_of_pos (show 0 < (n : ℝ) * a / (2 : ℝ) ^ (n - 1) by positivity)]
              rcases Int.units_eq_one_or (i.2.2 k₀) with h1 | h1 <;>
                rcases Int.units_eq_one_or (ε k₀) with h2 | h2 <;>
                simp [h1, h2] <;> ring
            · simp [hp]
          · intro k _ hne
            simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp_rw [hterm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_units_int,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul, hperm_zero k₀]
        ring
      have hi_coord : ∀ x : Fin n,
          (evenDimRawBasisVec n a x).ofLp i =
            if k₀ = x then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 x : ℝ) else 0 :=
        fun x ↦ evenDimRawBasisVec_true_coord hpos ha0 x i hi
      simp_rw [hi_coord]
      rw [ht1, ht2, rhoN_def, hfact, h2n]
      field_simp
      ring

/-- Chalmers–Metcalf positive weights on `EvenDimIdx n`. -/
@[expose] noncomputable def evenDimCMWeight (n : ℕ) (a : ℝ) (i : EvenDimIdx n) : ℝ :=
  if a = 0 then
    ((2 : ℝ) * (n.factorial : ℝ) * (2 : ℝ) ^ n)⁻¹
  else
    let b := (n : ℝ) * a / (2 : ℝ) ^ (n - 1)
    let μ₁ := (2 : ℝ) ^ n * ((n : ℝ) + b)
    let μ₂ := b * (2 * (evenCombConst n : ℝ) + (2 : ℝ) ^ n * b)
    let tot := (n.factorial : ℝ) * (2 : ℝ) ^ n * (μ₁ + μ₂)
    match i.1 with
    | false => μ₁ / tot
    | true => μ₂ / tot

/-- Definitional unfolding of `evenDimCMWeight`. -/
theorem evenDimCMWeight_def (n : ℕ) (a : ℝ) (i : EvenDimIdx n) :
    evenDimCMWeight n a i =
      if a = 0 then
        ((2 : ℝ) * (n.factorial : ℝ) * (2 : ℝ) ^ n)⁻¹
      else
        let b := (n : ℝ) * a / (2 : ℝ) ^ (n - 1)
        let μ₁ := (2 : ℝ) ^ n * ((n : ℝ) + b)
        let μ₂ := b * (2 * (evenCombConst n : ℝ) + (2 : ℝ) ^ n * b)
        let tot := (n.factorial : ℝ) * (2 : ℝ) ^ n * (μ₁ + μ₂)
        match i.1 with
        | false => μ₁ / tot
        | true => μ₂ / tot :=
  (rfl)

/-- Strict positivity of `evenDimCMWeight n a i` for `4 ≤ n` and `0 ≤ a`. -/
theorem evenDimCMWeight_pos {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) (i : EvenDimIdx n) :
    0 < evenDimCMWeight n a i := by
  by_cases ha0 : a = 0
  · simp only [evenDimCMWeight, ha0, ↓reduceIte]
    have hfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  · simp only [evenDimCMWeight, ha0, ↓reduceIte]
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    cases i.1 <;> positivity

/-- The Chalmers–Metcalf weights `evenDimCMWeight n a` sum to `1`. -/
theorem evenDimCMWeight_sum {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i : EvenDimIdx n, evenDimCMWeight n a i = 1 := by
  by_cases ha0 : a = 0
  · simp only [evenDimCMWeight, ha0, ↓reduceIte]
    change ∑ _ : Bool × (Equiv.Perm (Fin n) × (Fin n → ℤˣ)),
      ((2 : ℝ) * (n.factorial : ℝ) * (2 : ℝ) ^ n)⁻¹ = 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fun, card_units_int, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    ring
  · simp only [evenDimCMWeight, ha0, ↓reduceIte]
    change ∑ i : Bool × (Equiv.Perm (Fin n) × (Fin n → ℤˣ)),
      (let b := (n : ℝ) * a / (2 : ℝ) ^ (n - 1)
       let μ₁ := (2 : ℝ) ^ n * ((n : ℝ) + b)
       let μ₂ := b * (2 * (evenCombConst n : ℝ) + (2 : ℝ) ^ n * b)
       let tot := (n.factorial : ℝ) * (2 : ℝ) ^ n * (μ₁ + μ₂)
       match i.1 with
       | false => μ₁ / tot
       | true => μ₂ / tot) = 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fun, card_units_int, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    ring

end EvenDimRaw

end Papers.arxiv_2604_10771
