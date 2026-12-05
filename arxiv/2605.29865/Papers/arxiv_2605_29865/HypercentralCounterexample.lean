module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis
   N. G, Batkam Mbatchou V. Jacky III, "Descending Chain Conditions on Leibniz Algebras",
   arXiv:2605.29865, https://arxiv.org/abs/2605.29865. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_29865/README.md.
-/

public import Papers.arxiv_2605_29865.Defs
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Hypercentrality Implying `g^(ω) = 0` (Proposition 3.4(2) Proof)

This module constructs `HyperCentralQuotient`, the quotient of the countable direct sum
`⨁ m : ℕ, strictUpperSubalg (2 ^ (m + 1))` of strictly upper triangular nilpotent `ℚ`-Lie
algebras obtained by identifying all top-right corner central elements `E_{0, 2^(m+1) - 1}`.

We prove:
- `isHypercentral_hyperCentralQuotient`: `HyperCentralQuotient` is hypercentral
  (`IsHypercentral ℚ HyperCentralQuotient`).
- `iInf_derivedSeries_hyperCentralQuotient_ne_bot`:
  `⨅ k : ℕ, derivedSeries ℚ HyperCentralQuotient k ≠ ⊥`, refuting the claim in the proof of
  Proposition 3.4(2) of Tcheka, Biyogmam, Bogmis, and Mbatchou (`arXiv:2605.29865`) that
  hypercentrality implies `g^(ω) = 0`.
- `not_isSolvable_hyperCentralQuotient`: `HyperCentralQuotient` is not solvable.
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

section HyperCentralNonSolvable

open scoped LieRing DirectSum

/-- Associative ring Lie bracket on `Matrix (Fin m) (Fin m) ℚ`. -/
scoped instance instMatrixLieRing (m : ℕ) : LieRing (Matrix (Fin m) (Fin m) ℚ) :=
  LieRing.ofAssociativeRing

/-- Strictly upper triangular `m × m` rational matrices as a `ℚ`-Lie subalgebra. -/
def strictUpperSubalg (m : ℕ) :
    LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ) where
  carrier := {A | ∀ i j : Fin m, j ≤ i → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  smul_mem' r _ ha i j hij := by simp [ha i j hij]
  lie_mem' {A B} ha hb i j hij := by
    change (A * B - B * A) i j = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hAB : ∑ k : Fin m, A i k * B k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_or_gt k i with hki | hik
      · simp [ha i k hki]
      · simp [hb k j (le_trans hij (le_of_lt hik))]
    have hBA : ∑ k : Fin m, B i k * A k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_or_gt k i with hki | hik
      · simp [hb i k hki]
      · simp [ha k j (le_trans hij (le_of_lt hik))]
    rw [hAB, hBA, sub_self]

private theorem strictUpper_bracket_zero {m : ℕ} (k : ℕ) (U V : strictUpperSubalg m)
    (hU : ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) + k → U.1 i j = 0)
    (i j : Fin m) (hij : (j : ℕ) ≤ (i : ℕ) + (k + 1)) :
    (U.1 * V.1 - V.1 * U.1) i j = 0 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  have hUV : ∑ r : Fin m, U.1 i r * V.1 r j = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases le_or_gt j r with hjr | hrj
    · simp [V.2 r j hjr]
    · have hrj' : (r : ℕ) < (j : ℕ) := hrj
      simp [hU i r (by omega)]
  have hVU : ∑ r : Fin m, V.1 i r * U.1 r j = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases le_or_gt r i with hri | hir
    · simp [V.2 i r hri]
    · have hir' : (i : ℕ) < (r : ℕ) := hir
      simp [hU r j (by omega)]
  rw [hUV, hVU, sub_self]

private theorem strictUpperSubalg_isNilpotent (m : ℕ) :
    IsNilpotent ℚ (strictUpperSubalg m) := by
  rw [isNilpotent_iff_twoSidedLowerCentralSeries]
  have hstep : ∀ (k : ℕ) (A : strictUpperSubalg m),
      A ∈ twoSidedLowerCentralSeries ℚ (strictUpperSubalg m) k →
      ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) + k → A.1 i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro A _ i j hij
      exact A.2 i j (Fin.le_def.mpr hij)
    | succ k ih =>
      intro A hA i j hij
      rw [twoSidedLowerCentralSeries_succ] at hA
      rcases mem_sup.mp hA with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
      clear hA
      have h1 : ∀ i' j' : Fin m, (j' : ℕ) ≤ (i' : ℕ) + (k + 1) → A₁.1 i' j' = 0 := by
        clear hA₂ A₂ i j hij
        rw [idealBracket_def] at hA₁
        induction hA₁ using idealSpan_induction with
        | mem _ ha =>
          rcases ha with ⟨X, _, Y, hY, rfl⟩
          intro i' j' hij'
          have h := strictUpper_bracket_zero k Y X (ih Y hY) i' j' hij'
          change (X.1 * Y.1 - Y.1 * X.1) i' j' = 0
          have hneg : (X.1 * Y.1 - Y.1 * X.1) i' j' = -((Y.1 * X.1 - X.1 * Y.1) i' j') := by
            simp [sub_eq_add_neg]
          rw [hneg, h, neg_zero]
        | zero => intro _ _ _; rfl
        | add a b _ _ ha hb =>
          intro i' j' hij'
          change (a.1 + b.1) i' j' = 0
          simp [ha i' j' hij', hb i' j' hij']
        | smul r a _ ha =>
          intro i' j' hij'
          change (r • a.1) i' j' = 0
          simp [ha i' j' hij']
        | lie_left U V _ ha =>
          intro i' j' hij'
          change (U.1 * V.1 - V.1 * U.1) i' j' = 0
          exact strictUpper_bracket_zero (k + 1) U V ha i' j' (by omega)
        | lie_right V U _ ha =>
          intro i' j' hij'
          change (V.1 * U.1 - U.1 * V.1) i' j' = 0
          have h := strictUpper_bracket_zero (k + 1) U V ha i' j' (by omega)
          have hneg : (V.1 * U.1 - U.1 * V.1) i' j' = -((U.1 * V.1 - V.1 * U.1) i' j') := by
            simp [sub_eq_add_neg]
          rw [hneg, h, neg_zero]
      have h2 : ∀ i' j' : Fin m, (j' : ℕ) ≤ (i' : ℕ) + (k + 1) → A₂.1 i' j' = 0 := by
        clear hA₁ A₁ h1 i j hij
        rw [idealBracket_def] at hA₂
        induction hA₂ using idealSpan_induction with
        | mem _ ha =>
          rcases ha with ⟨Y, hY, X, _, rfl⟩
          intro i' j' hij'
          exact strictUpper_bracket_zero k Y X (ih Y hY) i' j' hij'
        | zero => intro _ _ _; rfl
        | add a b _ _ ha hb =>
          intro i' j' hij'
          change (a.1 + b.1) i' j' = 0
          simp [ha i' j' hij', hb i' j' hij']
        | smul r a _ ha =>
          intro i' j' hij'
          change (r • a.1) i' j' = 0
          simp [ha i' j' hij']
        | lie_left U V _ ha =>
          intro i' j' hij'
          change (U.1 * V.1 - V.1 * U.1) i' j' = 0
          exact strictUpper_bracket_zero (k + 1) U V ha i' j' (by omega)
        | lie_right V U _ ha =>
          intro i' j' hij'
          change (V.1 * U.1 - U.1 * V.1) i' j' = 0
          have h := strictUpper_bracket_zero (k + 1) U V ha i' j' (by omega)
          have hneg : (V.1 * U.1 - U.1 * V.1) i' j' = -((U.1 * V.1 - V.1 * U.1) i' j') := by
            simp [sub_eq_add_neg]
          rw [hneg, h, neg_zero]
      change (A₁.1 + A₂.1) i j = 0
      simp [h1 i j hij, h2 i j hij]
  refine ⟨m, eq_bot_iff.mpr fun A hA => ?_⟩
  rw [mem_bot]
  ext i j
  exact hstep m A hA i j (by omega)

private def doubleMatrixFun (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℚ :=
  fun p q =>
    if hp : p.1 % 2 = 0 then
      if hq : q.1 % 2 = 0 then
        A ⟨p.1 / 2, by omega⟩ ⟨q.1 / 2, by omega⟩
      else 0
    else 0

private theorem doubleMatrixFun_mul (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℚ) :
    doubleMatrixFun m (A * B) = doubleMatrixFun m A * doubleMatrixFun m B := by
  ext p q
  simp only [doubleMatrixFun, Matrix.mul_apply]
  split_ifs with hp hq
  · have hfilt : (∑ k : Fin (2 * m),
        (if hk : k.1 % 2 = 0 then A ⟨p.1 / 2, by omega⟩ ⟨k.1 / 2, by omega⟩ else 0) *
        (if hk : k.1 % 2 = 0 then B ⟨k.1 / 2, by omega⟩ ⟨q.1 / 2, by omega⟩ else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 % 2 = 0),
          A ⟨p.1 / 2, by omega⟩ ⟨k.1 / 2, by omega⟩ *
          B ⟨k.1 / 2, by omega⟩ ⟨q.1 / 2, by omega⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    symm
    refine Finset.sum_nbij' (fun k => ⟨k.1 / 2, by omega⟩)
      (fun r => ⟨2 * r.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      ?_ ?_ ?_
    · intro k hk
      have hke : k.1 % 2 = 0 := (Finset.mem_filter.mp hk).2
      ext; dsimp; omega
    · intro r _
      ext; dsimp; omega
    · intro k _; rfl
  · refine (Finset.sum_eq_zero fun k _ => ?_).symm
    split_ifs <;> simp
  · refine (Finset.sum_eq_zero fun k _ => ?_).symm
    split_ifs <;> simp
  · refine (Finset.sum_eq_zero fun k _ => ?_).symm
    split_ifs <;> simp

private def doubleMatrix (m : ℕ) :
    strictUpperSubalg m →ₗ⁅ℚ⁆ strictUpperSubalg (2 * m) where
  toFun A :=
    ⟨doubleMatrixFun m A.1, fun p q hpq => by
      simp only [doubleMatrixFun]
      split_ifs with hp hq
      · refine A.2 ⟨p.1 / 2, by omega⟩ ⟨q.1 / 2, by omega⟩ (Fin.le_def.mpr ?_)
        have hle := Fin.le_def.mp hpq
        dsimp
        omega
      · rfl
      · rfl⟩
  map_add' A B := by
    ext p q
    change doubleMatrixFun m (A.1 + B.1) p q =
      doubleMatrixFun m A.1 p q + doubleMatrixFun m B.1 p q
    simp only [doubleMatrixFun, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r A := by
    ext p q
    change doubleMatrixFun m (r • A.1) p q = r * doubleMatrixFun m A.1 p q
    simp only [doubleMatrixFun, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  map_lie' {A B} := by
    ext p q
    change doubleMatrixFun m (A.1 * B.1 - B.1 * A.1) p q =
      (doubleMatrixFun m A.1 * doubleMatrixFun m B.1 -
        doubleMatrixFun m B.1 * doubleMatrixFun m A.1) p q
    have hsub : doubleMatrixFun m (A.1 * B.1 - B.1 * A.1) =
        doubleMatrixFun m (A.1 * B.1) - doubleMatrixFun m (B.1 * A.1) := by
      ext r s
      simp only [doubleMatrixFun, Matrix.sub_apply]
      split_ifs <;> simp
    rw [hsub, doubleMatrixFun_mul, doubleMatrixFun_mul]

private theorem matrix_single_apply_eq {m : ℕ} (i j p q : Fin m) :
    (Matrix.single i j (1 : ℚ)) p q = if p.1 = i.1 ∧ q.1 = j.1 then 1 else 0 := by
  rw [Matrix.single_apply]
  by_cases hp : p.1 = i.1 <;> by_cases hq : q.1 = j.1
  · have hi : i = p := Fin.ext hp.symm
    have hj : j = q := Fin.ext hq.symm
    simp [hi, hj, hp, hq]
  · have hj : j ≠ q := fun h => hq (congrArg Fin.val h).symm
    simp [hj, hq]
  · have hi : i ≠ p := fun h => hp (congrArg Fin.val h).symm
    simp [hi, hp]
  · have hi : i ≠ p := fun h => hp (congrArg Fin.val h).symm
    simp [hi, hp]

private theorem doubleMatrix_mem_derivedSeries_one (m : ℕ) (A : strictUpperSubalg m) :
    doubleMatrix m A ∈ derivedSeries ℚ (strictUpperSubalg (2 * m)) 1 := by
  have hdecomp : A = ∑ i : Fin m, ∑ j : Fin m,
      if hij : i < j then
        A.1 i j • (⟨Matrix.single i j 1, fun r s hrs => by
          rw [Matrix.single_apply]
          split_ifs with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact False.elim (not_lt_of_ge hrs hij)
          · rfl⟩ : strictUpperSubalg m)
      else 0 := by
    ext p q
    change A.1 p q =
      ((strictUpperSubalg m).incl (∑ i : Fin m, ∑ j : Fin m,
        if hij : i < j then
          A.1 i j • (⟨Matrix.single i j 1, fun r s hrs => by
            rw [Matrix.single_apply]
            split_ifs with h1
            · rcases h1 with ⟨rfl, rfl⟩; exact False.elim (not_lt_of_ge hrs hij)
            · rfl⟩ : strictUpperSubalg m)
        else 0)) p q
    simp only [map_sum, LieSubalgebra.coe_incl, Matrix.sum_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · split_ifs with hpq
        · simp
        · have hqp : q ≤ p := not_lt.mp hpq
          simp [A.2 p q hqp]
      · intro j _ hj
        split_ifs
        · simp [hj]
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · simp [hi]
      · rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hdecomp, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  split_ifs with hij
  · rw [map_smul]
    refine SMulMemClass.smul_mem _ ?_
    let E₁ : strictUpperSubalg (2 * m) :=
      ⟨Matrix.single ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ 1, fun p q hpq => by
        rw [Matrix.single_apply]
        split_ifs with h1
        · rcases h1 with ⟨rfl, rfl⟩
          exact False.elim (absurd (Fin.le_def.mp hpq) (by simp))
        · rfl⟩
    let E₂ : strictUpperSubalg (2 * m) :=
      ⟨Matrix.single ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ 1, fun p q hpq => by
        rw [Matrix.single_apply]
        split_ifs with h1
        · rcases h1 with ⟨rfl, rfl⟩
          have hij' : (i : ℕ) < (j : ℕ) := hij
          exact False.elim (absurd (Fin.le_def.mp hpq) (by simp; omega))
        · rfl⟩
    have hbr : ⁅E₁, E₂⁆ = doubleMatrix m
        ⟨Matrix.single i j 1, fun r s hrs => by
          rw [Matrix.single_apply]
          split_ifs with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact False.elim (not_lt_of_ge hrs hij)
          · rfl⟩ := by
      ext p q
      change (E₁.1 * E₂.1 - E₂.1 * E₁.1) p q =
        doubleMatrixFun m (Matrix.single i j 1) p q
      have hij' : (i : ℕ) < (j : ℕ) := hij
      simp only [E₁, E₂, Matrix.sub_apply, Matrix.mul_apply, doubleMatrixFun]
      have hterm1 : (∑ k : Fin (2 * m),
          (Matrix.single (⟨2 * i.1, by omega⟩ : Fin (2 * m))
            ⟨2 * i.1 + 1, by omega⟩ (1 : ℚ)) p k *
          (Matrix.single (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m))
            ⟨2 * j.1, by omega⟩ (1 : ℚ)) k q) =
          if p.1 = 2 * i.1 ∧ q.1 = 2 * j.1 then 1 else 0 := by
        simp only [matrix_single_apply_eq]
        rw [Finset.sum_eq_single ⟨2 * i.1 + 1, by omega⟩]
        · by_cases hp : p.1 = 2 * i.1 <;> by_cases hq : q.1 = 2 * j.1
          · simp [hp, hq]
          · simp [hp, hq]
          · simp [hp, hq]
          · simp [hp, hq]
        · intro k _ hk
          have hk' : k.1 ≠ 2 * i.1 + 1 := fun h => hk (Fin.ext h)
          simp [hk']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hterm2 : (∑ k : Fin (2 * m),
          (Matrix.single (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m))
            ⟨2 * j.1, by omega⟩ (1 : ℚ)) p k *
          (Matrix.single (⟨2 * i.1, by omega⟩ : Fin (2 * m))
            ⟨2 * i.1 + 1, by omega⟩ (1 : ℚ)) k q) = 0 := by
        simp only [matrix_single_apply_eq]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · simp
      rw [hterm1, hterm2, sub_zero]
      have hsing : ∀ (a b : Fin m),
          (Matrix.single i j (1 : ℚ)) a b = if a.1 = i.1 ∧ b.1 = j.1 then 1 else 0 :=
        fun a b => matrix_single_apply_eq i j a b
      by_cases hp : p.1 = 2 * i.1 <;> by_cases hq : q.1 = 2 * j.1
      · have hp_even : p.1 % 2 = 0 := by omega
        have hq_even : q.1 % 2 = 0 := by omega
        rw [dite_eq_left hp_even, dite_eq_left hq_even, hsing]
        dsimp only
        simp [hp, hq]
      · simp only [hp, hq, and_false, ↓reduceIte]
        split_ifs with hp_even hq_even
        · rw [hsing]; dsimp only
          have hq2 : q.1 / 2 ≠ j.1 := by omega
          simp [hq2]
        · rfl
        · rfl
      · simp only [hp, hq, false_and, ↓reduceIte]
        split_ifs with hp_even hq_even
        · rw [hsing]; dsimp only
          have hp2 : p.1 / 2 ≠ i.1 := by omega
          simp [hp2]
        · rfl
        · rfl
      · simp only [hp, hq, false_and, ↓reduceIte]
        split_ifs with hp_even hq_even
        · rw [hsing]; dsimp only
          have hp2 : p.1 / 2 ≠ i.1 := by omega
          simp [hp2]
        · rfl
        · rfl
    rw [← hbr, derivedSeries_succ, derivedSeries_zero]
    exact lie_mem_idealBracket trivial trivial
  · simp

private lemma two_pow_succ_ge_two (m : ℕ) : 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc 2 ≤ 2 ^ (m + 1) := ih
      _ ≤ 2 ^ (m + 1) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
      _ = 2 ^ (m + 2) := by ring

private def topCorner (m : ℕ) : strictUpperSubalg (2 ^ (m + 1)) :=
  ⟨Matrix.single ⟨0, by have := two_pow_succ_ge_two m; omega⟩
    ⟨2 ^ (m + 1) - 1, by have := two_pow_succ_ge_two m; omega⟩ 1,
    fun p q hpq => by
      rw [Matrix.single_apply]
      split_ifs with h1
      · rcases h1 with ⟨rfl, h12⟩
        have hlt := two_pow_succ_ge_two m
        have hval : (2 ^ (m + 1) - 1 : ℕ) = q.1 := congrArg Fin.val h12
        have hle := Fin.le_def.mp hpq
        dsimp at hle
        omega
      · rfl⟩

private theorem topCorner_apply (m : ℕ) (p q : Fin (2 ^ (m + 1))) :
    (topCorner m).1 p q = if p.1 = 0 ∧ q.1 = 2 ^ (m + 1) - 1 then 1 else 0 :=
  matrix_single_apply_eq _ _ p q

private theorem topCorner_bracket_left (m : ℕ) (X : strictUpperSubalg (2 ^ (m + 1))) :
    ⁅X, topCorner m⁆ = 0 := by
  ext p q
  change (X.1 * (topCorner m).1 - (topCorner m).1 * X.1) p q = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply, topCorner_apply]
  have h1 : ∑ k : Fin (2 ^ (m + 1)), X.1 p k *
      (if k.1 = 0 ∧ q.1 = 2 ^ (m + 1) - 1 then (1 : ℚ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · have hk0 : k = ⟨0, by have := two_pow_succ_ge_two m; omega⟩ := Fin.ext hk.1
      rw [hk0, X.2 p ⟨0, by have := two_pow_succ_ge_two m; omega⟩ (Fin.zero_le p), zero_mul]
    · simp
  have h2 : ∑ k : Fin (2 ^ (m + 1)),
      (if p.1 = 0 ∧ k.1 = 2 ^ (m + 1) - 1 then (1 : ℚ) else 0) * X.1 k q = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · have hk0 : k = ⟨2 ^ (m + 1) - 1, by have := two_pow_succ_ge_two m; omega⟩ := Fin.ext hk.2
      have hle : q ≤ k := by rw [hk0, Fin.le_def]; dsimp; have := q.isLt; omega
      rw [X.2 k q hle, mul_zero]
    · simp
  rw [h1, h2, sub_self]

private theorem topCorner_bracket_right (m : ℕ) (X : strictUpperSubalg (2 ^ (m + 1))) :
    ⁅topCorner m, X⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]
  exact topCorner_bracket_left m X

/-- Countable direct sum `⨁_{m ∈ ℕ} strictUpperSubalg (2^(m+1))`. -/
abbrev HyperCentralSum := ⨁ m : ℕ, strictUpperSubalg (2 ^ (m + 1))

private def lofStrict (m : ℕ) :
    LeibnizHom ℚ (strictUpperSubalg (2 ^ (m + 1))) HyperCentralSum where
  toLinearMap := DirectSum.lof ℚ ℕ (fun i : ℕ => strictUpperSubalg (2 ^ (i + 1))) m
  map_lie' {a b} :=
    (DirectSum.lie_of_same (fun i : ℕ => strictUpperSubalg (2 ^ (i + 1))) a b).symm

private theorem lofStrict_apply_self (m : ℕ) (A : strictUpperSubalg (2 ^ (m + 1))) :
    lofStrict m A m = A := by
  change DirectSum.lof ℚ ℕ (fun i : ℕ => strictUpperSubalg (2 ^ (i + 1))) m A m = A
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]

private theorem lofStrict_apply_of_ne {m j : ℕ} (h : j ≠ m)
    (A : strictUpperSubalg (2 ^ (m + 1))) : lofStrict m A j = 0 := by
  change DirectSum.lof ℚ ℕ (fun i : ℕ => strictUpperSubalg (2 ^ (i + 1))) m A j = 0
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h]

private theorem bracket_lofStrict_left (m : ℕ) (A : strictUpperSubalg (2 ^ (m + 1)))
    (y : HyperCentralSum) : ⁅lofStrict m A, y⁆ = lofStrict m ⁅A, y m⁆ := by
  apply DirectSum.ext
  intro j
  rw [DirectSum.bracket_apply]
  by_cases hj : j = m
  · subst hj
    rw [lofStrict_apply_self, lofStrict_apply_self]
  · rw [lofStrict_apply_of_ne hj, lofStrict_apply_of_ne hj, zero_lie]

private theorem bracket_lofStrict_right (m : ℕ) (y : HyperCentralSum)
    (A : strictUpperSubalg (2 ^ (m + 1))) : ⁅y, lofStrict m A⁆ = lofStrict m ⁅y m, A⁆ := by
  apply DirectSum.ext
  intro j
  rw [DirectSum.bracket_apply]
  by_cases hj : j = m
  · subst hj
    rw [lofStrict_apply_self, lofStrict_apply_self]
  · rw [lofStrict_apply_of_ne hj, lofStrict_apply_of_ne hj, lie_zero]

private theorem isHypercentral_hyperCentralSum : IsHypercentral ℚ HyperCentralSum := by
  have hstep : ∀ (m k n : ℕ),
      twoSidedLowerCentralSeries ℚ (strictUpperSubalg (2 ^ (m + 1))) k = ⊥ →
      ∀ A : strictUpperSubalg (2 ^ (m + 1)),
        A ∈ twoSidedLowerCentralSeries ℚ (strictUpperSubalg (2 ^ (m + 1))) (k - n) →
        lofStrict m A ∈ upperCentralSeries ℚ HyperCentralSum (n : Ordinal.{0}) := by
    intro m k n hk
    induction n with
    | zero =>
      intro A hA
      rw [Nat.sub_zero, hk, mem_bot] at hA
      subst hA
      simp
    | succ n ih =>
      intro A hA
      rw [Nat.cast_add, Nat.cast_one, mem_upperCentralSeries_add_one_iff]
      refine ⟨fun y => ?_, fun y => ?_⟩
      · rw [bracket_lofStrict_right]
        by_cases hkn : n + 1 ≤ k
        · have hsub : k - (n + 1) + 1 = k - n := by omega
          have h2 : ⁅y m, A⁆ ∈ twoSidedLowerCentralSeries ℚ
              (strictUpperSubalg (2 ^ (m + 1))) (k - n) := by
            rw [← hsub, twoSidedLowerCentralSeries_succ]
            exact (le_sup_left : idealBracket ⊤ _ ≤ _) (lie_mem_idealBracket trivial hA)
          exact ih _ h2
        · have hk1 : k - n = 0 := by omega
          exact ih _ (by rw [hk1, twoSidedLowerCentralSeries_zero]; trivial)
      · rw [bracket_lofStrict_left]
        by_cases hkn : n + 1 ≤ k
        · have hsub : k - (n + 1) + 1 = k - n := by omega
          have h1 : ⁅A, y m⁆ ∈ twoSidedLowerCentralSeries ℚ
              (strictUpperSubalg (2 ^ (m + 1))) (k - n) := by
            rw [← hsub, twoSidedLowerCentralSeries_succ]
            exact (le_sup_right : idealBracket _ ⊤ ≤ _) (lie_mem_idealBracket hA trivial)
          exact ih _ h1
        · have hk1 : k - n = 0 := by omega
          exact ih _ (by rw [hk1, twoSidedLowerCentralSeries_zero]; trivial)
  rw [isHypercentral_def, hypercenter_eq_iSup, eq_top_iff]
  intro x _
  have hx_sum : x = ∑ m ∈ x.support, lofStrict m (x m) := by
    conv_lhs => rw [← DirectSum.sum_support_of x]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (DirectSum.lof_eq_of ℚ ℕ
      (fun i : ℕ => strictUpperSubalg (2 ^ (i + 1))) m (x m)).symm
  rw [hx_sum]
  refine sum_mem fun m _ => ?_
  rcases isNilpotent_iff_twoSidedLowerCentralSeries.mp
    (strictUpperSubalg_isNilpotent (2 ^ (m + 1))) with ⟨k, hk⟩
  have hm := hstep m k k hk (x m)
    (by rw [Nat.sub_self, twoSidedLowerCentralSeries_zero]; trivial)
  exact le_iSup (upperCentralSeries ℚ HyperCentralSum) (k : Ordinal.{0}) hm

private def centerGlueGen (m : ℕ) : HyperCentralSum :=
  lofStrict m (topCorner m) - lofStrict 0 (topCorner 0)

private theorem bracket_centerGlueGen_left (m : ℕ) (y : HyperCentralSum) :
    ⁅y, centerGlueGen m⁆ = 0 := by
  simp only [centerGlueGen, lie_sub, bracket_lofStrict_right, topCorner_bracket_left,
    map_zero, sub_self]

private theorem bracket_centerGlueGen_right (m : ℕ) (y : HyperCentralSum) :
    ⁅centerGlueGen m, y⁆ = 0 := by
  simp only [centerGlueGen, sub_lie, bracket_lofStrict_left, topCorner_bracket_right,
    map_zero, sub_self]

/-- Central ideal identifying all top-right corner elements `topCorner m` with `topCorner 0`. -/
def centerGlueIdeal : LeftLeibnizIdeal ℚ HyperCentralSum :=
  idealSpan ℚ HyperCentralSum (Set.range centerGlueGen)

private theorem centerGlueIdeal_le_center :
    centerGlueIdeal ≤ center ℚ HyperCentralSum :=
  idealSpan_le.mpr (by
    rintro _ ⟨m, rfl⟩
    exact mem_center_iff.mpr ⟨bracket_centerGlueGen_right m, bracket_centerGlueGen_left m⟩)

private def cornerSum : HyperCentralSum →ₗ[ℚ] ℚ :=
  DirectSum.toModule ℚ ℕ ℚ fun m =>
    { toFun := fun X => X.1 ⟨0, by have := two_pow_succ_ge_two m; omega⟩
        ⟨2 ^ (m + 1) - 1, by have := two_pow_succ_ge_two m; omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem cornerSum_lofStrict_topCorner (m : ℕ) :
    cornerSum (lofStrict m (topCorner m)) = 1 := by
  change DirectSum.toModule ℚ ℕ ℚ _
      (DirectSum.lof ℚ ℕ (fun i : ℕ => strictUpperSubalg (2 ^ (i + 1))) m (topCorner m)) = 1
  rw [DirectSum.toModule_lof]
  simp [topCorner]

private theorem bracket_centerGlueIdeal_left {w : HyperCentralSum} (hw : w ∈ centerGlueIdeal)
    (y : HyperCentralSum) : ⁅y, w⁆ = 0 :=
  (mem_center_iff.mp (centerGlueIdeal_le_center hw)).2 y

private theorem bracket_centerGlueIdeal_right {w : HyperCentralSum} (hw : w ∈ centerGlueIdeal)
    (y : HyperCentralSum) : ⁅w, y⁆ = 0 :=
  (mem_center_iff.mp (centerGlueIdeal_le_center hw)).1 y

private theorem cornerSum_eq_zero_of_mem_centerGlueIdeal {z : HyperCentralSum}
    (hz : z ∈ centerGlueIdeal) : cornerSum z = 0 := by
  induction hz using idealSpan_induction with
  | mem _ h =>
    rcases h with ⟨m, rfl⟩
    simp only [centerGlueGen, map_sub, cornerSum_lofStrict_topCorner, sub_self]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul r _ _ ha => simp [ha]
  | lie_left w y hw _ => rw [bracket_centerGlueIdeal_right hw y, map_zero]
  | lie_right y w hw _ => rw [bracket_centerGlueIdeal_left hw y, map_zero]

/-- Quotient of the countable direct sum of strictly upper triangular nilpotent `ℚ`-Lie algebras
identifying all top-right corner central elements: hypercentral, yet `⨅ k, L^(k) ≠ ⊥` and
non-solvable. -/
abbrev HyperCentralQuotient : Type :=
  HyperCentralSum ⧸ centerGlueIdeal

theorem isHypercentral_hyperCentralQuotient : IsHypercentral ℚ HyperCentralQuotient := by
  have hmap : ∀ α : Ordinal.{0},
      (upperCentralSeries ℚ HyperCentralSum α).map centerGlueIdeal.mkQ ≤
        upperCentralSeries ℚ HyperCentralQuotient α := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      rintro _ hx
      obtain ⟨x, hx', rfl⟩ :=
        (LeftLeibnizIdeal.mem_map_of_surjective centerGlueIdeal.mkQ_surjective).mp hx
      rw [upperCentralSeries_zero, mem_bot] at hx'
      subst hx'
      simp
    | add_one α ih =>
      rintro _ hx
      obtain ⟨x, hx', rfl⟩ :=
        (LeftLeibnizIdeal.mem_map_of_surjective centerGlueIdeal.mkQ_surjective).mp hx
      rw [mem_upperCentralSeries_add_one_iff] at hx' ⊢
      refine ⟨fun q => ?_, fun q => ?_⟩
      · obtain ⟨z, rfl⟩ := centerGlueIdeal.mkQ_surjective q
        rw [← centerGlueIdeal.mkQ.map_lie]
        exact ih (LeftLeibnizIdeal.mem_map centerGlueIdeal.mkQ (hx'.1 z))
      · obtain ⟨z, rfl⟩ := centerGlueIdeal.mkQ_surjective q
        rw [← centerGlueIdeal.mkQ.map_lie]
        exact ih (LeftLeibnizIdeal.mem_map centerGlueIdeal.mkQ (hx'.2 z))
    | limit o ho ih =>
      rw [upperCentralSeries_limit ho, upperCentralSeries_limit ho]
      rintro _ hx
      obtain ⟨x, hx', rfl⟩ :=
        (LeftLeibnizIdeal.mem_map_of_surjective centerGlueIdeal.mkQ_surjective).mp hx
      have : Nonempty (Set.Iio o) := ⟨⟨0, ho.bot_lt⟩⟩
      rw [LeftLeibnizIdeal.mem_iSup_of_directed] at hx'
      · rcases hx' with ⟨⟨β, hβ⟩, hxβ⟩
        exact le_iSup (fun γ : Set.Iio o => upperCentralSeries ℚ HyperCentralQuotient γ.1)
          ⟨β, hβ⟩ (ih β hβ (LeftLeibnizIdeal.mem_map centerGlueIdeal.mkQ hxβ))
      · intro ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
        refine ⟨⟨max β₁ β₂, Set.mem_Iio.mpr (max_lt h₁ h₂)⟩,
          upperCentralSeries_monotone (le_max_left β₁ β₂),
          upperCentralSeries_monotone (le_max_right β₁ β₂)⟩
  rw [isHypercentral_def, hypercenter_eq_iSup, eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := centerGlueIdeal.mkQ_surjective q
  have hx : x ∈ hypercenter ℚ HyperCentralSum := by
    rw [isHypercentral_def.mp isHypercentral_hyperCentralSum]
    trivial
  rw [hypercenter_eq_iSup, LeftLeibnizIdeal.mem_iSup_of_directed] at hx
  · rcases hx with ⟨α, hxα⟩
    exact le_iSup (upperCentralSeries ℚ HyperCentralQuotient) α
      (hmap α (LeftLeibnizIdeal.mem_map centerGlueIdeal.mkQ hxα))
  · intro α β
    exact ⟨max α β, upperCentralSeries_monotone (le_max_left α β),
      upperCentralSeries_monotone (le_max_right α β)⟩

private theorem leibnizHom_mem_derivedSeries {L₁ L₂ : Type}
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra ℚ L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra ℚ L₂]
    (f : LeibnizHom ℚ L₁ L₂) :
    ∀ (k : ℕ) {x : L₁}, x ∈ derivedSeries ℚ L₁ k → f x ∈ derivedSeries ℚ L₂ k
  | 0, _, _ => by rw [derivedSeries_zero]; trivial
  | k + 1, x, hx => by
    rw [derivedSeries_succ, idealBracket_def] at hx ⊢
    induction hx using idealSpan_induction with
    | mem _ ha =>
      rcases ha with ⟨a, ha, b, hb, rfl⟩
      rw [f.map_lie]
      exact subset_idealSpan ⟨f a, leibnizHom_mem_derivedSeries f k ha,
        f b, leibnizHom_mem_derivedSeries f k hb, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact SMulMemClass.smul_mem r ha
    | lie_left _ y _ hz =>
      rw [f.map_lie]
      exact (idealSpan ℚ L₂ _).lie_mem_left (y := f y) hz
    | lie_right x _ _ hz =>
      rw [f.map_lie]
      exact (idealSpan ℚ L₂ _).lie_mem_right (x := f x) hz

private theorem doubleMatrix_mem_derivedSeries_succ :
    ∀ (k m : ℕ) (A : strictUpperSubalg m),
      A ∈ derivedSeries ℚ (strictUpperSubalg m) k →
      doubleMatrix m A ∈ derivedSeries ℚ (strictUpperSubalg (2 * m)) (k + 1)
  | 0, m, A, _ => doubleMatrix_mem_derivedSeries_one m A
  | k + 1, m, A, hA => by
    rw [derivedSeries_succ, idealBracket_def] at hA
    rw [derivedSeries_succ]
    induction hA using idealSpan_induction with
    | mem _ ha =>
      rcases ha with ⟨a, ha, b, hb, rfl⟩
      rw [(doubleMatrix m).map_lie]
      exact lie_mem_idealBracket
        (doubleMatrix_mem_derivedSeries_succ k m a ha)
        (doubleMatrix_mem_derivedSeries_succ k m b hb)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact SMulMemClass.smul_mem r ha
    | lie_left _ y _ hpx =>
      rw [(doubleMatrix m).map_lie]
      exact LeftLeibnizIdeal.lie_mem_left _ (y := doubleMatrix m y) hpx
    | lie_right x _ _ hpy =>
      rw [(doubleMatrix m).map_lie]
      exact LeftLeibnizIdeal.lie_mem_right _ (x := doubleMatrix m x) hpy

private def matrixCast {a b : ℕ} (h : a = b) :
    strictUpperSubalg a →ₗ⁅ℚ⁆ strictUpperSubalg b := by
  subst h
  exact LieHom.id

private theorem matrixCast_apply {a b : ℕ} (h : a = b) (A : strictUpperSubalg a)
    (i j : Fin b) : (matrixCast h A).1 i j = A.1 ⟨i.1, h ▸ i.2⟩ ⟨j.1, h ▸ j.2⟩ := by
  subst h
  rfl

private def iterDoubleFrom : ∀ (m k : ℕ), strictUpperSubalg m →ₗ⁅ℚ⁆ strictUpperSubalg (2 ^ k * m)
  | m, 0 => matrixCast (by ring : m = 2 ^ 0 * m)
  | m, k + 1 =>
    (matrixCast (by ring : 2 ^ k * (2 * m) = 2 ^ (k + 1) * m)).comp
      ((iterDoubleFrom (2 * m) k).comp (doubleMatrix m))

private theorem iterDoubleFrom_succ_right :
    ∀ (k m : ℕ) (A : strictUpperSubalg m),
      iterDoubleFrom m (k + 1) A =
        matrixCast (by ring : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m)
          (doubleMatrix (2 ^ k * m) (iterDoubleFrom m k A))
  | 0, m, A => by
    ext i j
    simp [iterDoubleFrom, matrixCast_apply, doubleMatrix, doubleMatrixFun]
  | k + 1, m, A => by
    have ih := iterDoubleFrom_succ_right k (2 * m) (doubleMatrix m A)
    have hpow0 : 2 ^ k * (2 * m) = 2 ^ (k + 1) * m := by ring
    have hpow1 : 2 ^ (k + 1) * (2 * m) = 2 ^ (k + 2) * m := by ring
    have hpow2 : 2 * (2 ^ (k + 1) * m) = 2 ^ (k + 2) * m := by ring
    ext i j
    change (matrixCast hpow1 (iterDoubleFrom (2 * m) (k + 1) (doubleMatrix m A))).1 i j =
      (matrixCast hpow2 (doubleMatrix (2 ^ (k + 1) * m) (iterDoubleFrom m (k + 1) A))).1 i j
    rw [matrixCast_apply, ih, matrixCast_apply, matrixCast_apply]
    simp only [doubleMatrix, LieHom.coe_mk, doubleMatrixFun]
    split_ifs with hp hq
    · have hiter : iterDoubleFrom m (k + 1) A =
          matrixCast hpow0 (iterDoubleFrom (2 * m) k (doubleMatrix m A)) := rfl
      rw [hiter, matrixCast_apply]
      congr 2
    · rfl
    · rfl

private theorem iterDoubleFrom_mem_derivedSeries :
    ∀ (k m : ℕ) (A : strictUpperSubalg m),
      iterDoubleFrom m k A ∈ derivedSeries ℚ (strictUpperSubalg (2 ^ k * m)) k
  | 0, _, _ => by rw [derivedSeries_zero]; trivial
  | k + 1, m, A => by
    rw [iterDoubleFrom_succ_right]
    exact leibnizHom_mem_derivedSeries
      (LieHom.toLeibnizHom (matrixCast (by ring : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m)))
      (k + 1)
      (doubleMatrix_mem_derivedSeries_succ k (2 ^ k * m) (iterDoubleFrom m k A)
        (iterDoubleFrom_mem_derivedSeries k m A))

private theorem iterDoubleFrom_topCorner_zero :
    ∀ (k : ℕ) (p q : Fin (2 ^ k * 2)),
      (iterDoubleFrom 2 k (topCorner 0)).1 p q =
        if p.1 = 0 ∧ q.1 = 2 ^ k then (1 : ℚ) else 0
  | 0, p, q => by
    rw [iterDoubleFrom, matrixCast_apply]
    simp only [topCorner, matrix_single_apply_eq, pow_zero]
    rfl
  | k + 1, p, q => by
    rw [iterDoubleFrom_succ_right, matrixCast_apply]
    simp only [doubleMatrix, LieHom.coe_mk, doubleMatrixFun]
    by_cases hp : p.1 = 0 <;> by_cases hq : q.1 = 2 ^ (k + 1)
    · have hp_even : p.1 % 2 = 0 := by omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hq_even : q.1 % 2 = 0 := by omega
      rw [dite_eq_left hp_even, dite_eq_left hq_even, iterDoubleFrom_topCorner_zero k]
      dsimp only
      simp [hp, hq, hpow]
    · have hp_even : p.1 % 2 = 0 := by omega
      rw [dite_eq_left hp_even]
      simp only [hp, hq, and_false, ↓reduceIte]
      split_ifs with hq_even
      · rw [iterDoubleFrom_topCorner_zero k]
        dsimp only
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have hq2 : q.1 / 2 ≠ 2 ^ k := by omega
        simp [hq2]
      · rfl
    · simp only [hp, hq, false_and, ↓reduceIte]
      split_ifs with hp_even hq_even
      · rw [iterDoubleFrom_topCorner_zero k]
        dsimp only
        have hp2 : p.1 / 2 ≠ 0 := by omega
        simp [hp2]
      · rfl
      · rfl
    · simp only [hp, hq, false_and, ↓reduceIte]
      split_ifs with hp_even hq_even
      · rw [iterDoubleFrom_topCorner_zero k]
        dsimp only
        have hp2 : p.1 / 2 ≠ 0 := by omega
        simp [hp2]
      · rfl
      · rfl

private theorem topCorner_mem_derivedSeries :
    ∀ k : ℕ, topCorner k ∈ derivedSeries ℚ (strictUpperSubalg (2 ^ (k + 1))) k
  | 0 => by rw [derivedSeries_zero]; trivial
  | r + 1 => by
    have hpow : 2 ^ (r + 1) * 2 = 2 ^ (r + 2) := by ring
    let M : strictUpperSubalg (2 ^ (r + 2)) :=
      matrixCast hpow (iterDoubleFrom 2 (r + 1) (topCorner 0))
    have hM_mem : M ∈ derivedSeries ℚ (strictUpperSubalg (2 ^ (r + 2))) (r + 1) :=
      leibnizHom_mem_derivedSeries (LieHom.toLeibnizHom (matrixCast hpow)) (r + 1)
        (iterDoubleFrom_mem_derivedSeries (r + 1) 2 (topCorner 0))
    have htwo1 : 2 ≤ 2 ^ (r + 1) := two_pow_succ_ge_two r
    have hpow2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
    let S : strictUpperSubalg (2 ^ (r + 2)) :=
      ⟨Matrix.single ⟨2 ^ (r + 1), by omega⟩ ⟨2 ^ (r + 2) - 1, by omega⟩ 1,
        fun p q hpq => by
          rw [Matrix.single_apply]
          split_ifs with h1
          · rcases h1 with ⟨rfl, h12⟩
            have hval := congrArg Fin.val h12
            have hle := Fin.le_def.mp hpq
            dsimp at hval hle
            omega
          · rfl⟩
    have hS_apply : ∀ a b : Fin (2 ^ (r + 2)),
        S.1 a b = if a.1 = 2 ^ (r + 1) ∧ b.1 = 2 ^ (r + 2) - 1 then 1 else 0 :=
      fun a b => matrix_single_apply_eq _ _ a b
    have hbr : ⁅M, S⁆ = topCorner (r + 1) := by
      ext p q
      change (M.1 * S.1 - S.1 * M.1) p q = (topCorner (r + 1)).1 p q
      simp only [Matrix.sub_apply, Matrix.mul_apply, topCorner_apply]
      have hM_apply : ∀ a b : Fin (2 ^ (r + 2)),
          M.1 a b = if a.1 = 0 ∧ b.1 = 2 ^ (r + 1) then (1 : ℚ) else 0 := fun a b => by
        change (matrixCast hpow (iterDoubleFrom 2 (r + 1) (topCorner 0))).1 a b = _
        rw [matrixCast_apply, iterDoubleFrom_topCorner_zero (r + 1)]
      simp_rw [hM_apply, hS_apply]
      have ht1 : (∑ k : Fin (2 ^ (r + 2)),
          (if p.1 = 0 ∧ k.1 = 2 ^ (r + 1) then (1 : ℚ) else 0) *
          (if k.1 = 2 ^ (r + 1) ∧ q.1 = 2 ^ (r + 2) - 1 then (1 : ℚ) else 0)) =
          if p.1 = 0 ∧ q.1 = 2 ^ (r + 2) - 1 then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨2 ^ (r + 1), by omega⟩]
        · dsimp only
          by_cases hp : p.1 = 0 <;> by_cases hq : q.1 = 2 ^ (r + 2) - 1 <;> simp [hp, hq]
        · intro k _ hk
          have hk' : k.1 ≠ 2 ^ (r + 1) := fun h => hk (Fin.ext h)
          simp [hk']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have ht2 : (∑ k : Fin (2 ^ (r + 2)),
          (if p.1 = 2 ^ (r + 1) ∧ k.1 = 2 ^ (r + 2) - 1 then (1 : ℚ) else 0) *
          (if k.1 = 0 ∧ q.1 = 2 ^ (r + 1) then (1 : ℚ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · simp
      rw [ht1, ht2, sub_zero]
    rw [← hbr]
    exact (derivedSeries ℚ (strictUpperSubalg (2 ^ (r + 2))) (r + 1)).lie_mem_left
      (y := S) hM_mem

/-- In `HyperCentralQuotient`, the intersection `⨅ k : ℕ, L^(k)` is non-trivial, refuting the
claim in the proof of Proposition 3.4(2) that hypercentrality implies `g^(ω) = 0`. -/
theorem iInf_derivedSeries_hyperCentralQuotient_ne_bot :
    (⨅ k : ℕ, derivedSeries ℚ HyperCentralQuotient k) ≠ ⊥ := by
  let z : HyperCentralQuotient := centerGlueIdeal.mkQ (lofStrict 0 (topCorner 0))
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hmem : lofStrict 0 (topCorner 0) ∈ centerGlueIdeal :=
      (centerGlueIdeal.mkQ_eq_zero_iff).mp hz0
    have h1 := cornerSum_eq_zero_of_mem_centerGlueIdeal hmem
    rw [cornerSum_lofStrict_topCorner] at h1
    norm_num at h1
  intro hbot
  apply hz_ne
  rw [← LeftLeibnizIdeal.mem_bot (R := ℚ), ← hbot, LeftLeibnizIdeal.mem_iInf]
  intro k
  have hzk : z = centerGlueIdeal.mkQ (lofStrict k (topCorner k)) := by
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (centerGlueIdeal.mkQ_eq_zero_iff).mpr (subset_idealSpan ⟨k, rfl⟩)
  rw [hzk]
  have hmemk : lofStrict k (topCorner k) ∈ derivedSeries ℚ HyperCentralSum k :=
    leibnizHom_mem_derivedSeries (lofStrict k) k (topCorner_mem_derivedSeries k)
  rw [← map_derivedSeries_of_surjective centerGlueIdeal.mkQ_surjective k]
  exact LeftLeibnizIdeal.mem_map centerGlueIdeal.mkQ hmemk

/-- `HyperCentralQuotient` is hypercentral (`IsHypercentral ℚ`), yet not solvable
(`¬ IsSolvable ℚ`). -/
theorem not_isSolvable_hyperCentralQuotient : ¬ IsSolvable ℚ HyperCentralQuotient := by
  intro hsol
  rcases isSolvable_def.mp hsol with ⟨k, hk⟩
  apply iInf_derivedSeries_hyperCentralQuotient_ne_bot
  rw [eq_bot_iff]
  exact (iInf_le (derivedSeries ℚ HyperCentralQuotient) k).trans (le_of_eq hk)

end HyperCentralNonSolvable

end Papers.arxiv_2605_29865
