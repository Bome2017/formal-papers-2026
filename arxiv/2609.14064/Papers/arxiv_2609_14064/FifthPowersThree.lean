module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14064.Defs
public import Papers.arxiv_2609_14064.KatreWadikar
public import Papers.arxiv_2609_14064.MatrixTracePowers
public import Papers.arxiv_2609_14064.KatreKrishnamurthi
public import Papers.arxiv_2609_14064.TracePoly
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Sums of Fifth Powers in `3 × 3` and `4 × 4` Matrices over Non-Commutative Rings

Formalizes Subsection 2.2 (`n = 3, 4`, `p = 5`) of Kochrekar and Garge (*Matrices over
non-commutative rings as sums of fifth and seventh powers*, `arXiv:2609.14064`), together with
its `3 ≤ n` extensions, under standard Lean axioms.

## Main declarations
* `lcalc53_D_trace`, `lcalc53_F_trace`, `lcalc53_DF_sum`, `lem_lcalc53` — `3 × 3` trace identity
  showing every 5-cyclic sum lies in `T_{5, 3}`.
* `cor_c5r53` — every `5 • r` lies in `T_{5, 3}`.
* `thm_t53_i`–`thm_t53_v`, `thm_t53_ii_S53`, `thm_t53_iii_S53`, `thm_t53` — characterization of
  `T_{5, n}` for `n = 3` or `n = 4` (and `3 ≤ n` helpers).
* `thm_t53final`, `thm_t53final_S53`, `thm_t53final_commutator` — trace characterization of sums
  of fifth powers in `M_n(R)` for `n = 3` or `n = 4`.

## Source correspondence
* `waring-noncomm-final.tex` Subsection 2.2 (lines 329–388): `\label{lcalc53}`, and
  `\label{t53final}`.
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

section Helpers

private def lcalc53DPoly : Fin 3 → Fin 3 → NCPoly 5 := fun i j ↦
  match i.1, j.1 with
  | 0, 1 => ncVar 0
  | 1, 0 => ncVar 4
  | 1, 2 => ncVar 1
  | 2, 1 => ncVar 3
  | 2, 2 => ncVar 2
  | _, _ => ncZero

private def lcalc53FPoly : Fin 3 → Fin 3 → NCPoly 5 := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => ncNeg (ncVar 2)
  | 0, 1 => ncVar 3
  | 1, 0 => ncVar 1
  | _, _ => ncZero

private theorem lcalc53D_eval {R : Type*} [Ring R] (a b c d e : R) :
    (Matrix.of fun i j ↦ ncEval ![a, b, c, d, e] (lcalc53DPoly i j)) =
      Matrix.of ![![0, a, 0], ![e, 0, b], ![0, d, c]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lcalc53DPoly]

private theorem lcalc53F_eval {R : Type*} [Ring R] (a b c d e : R) :
    (Matrix.of fun i j ↦ ncEval ![a, b, c, d, e] (lcalc53FPoly i j)) =
      Matrix.of ![![-c, d, 0], ![b, 0, 0], ![0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lcalc53FPoly]

private theorem mat1_pow_zero_zero {R : Type*} [Semiring R] (a : R) :
    ∀ k : ℕ, ((Matrix.of ![![a]]) ^ k) 0 0 = a ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, mat1_pow_zero_zero a k]
      simp [← pow_succ]

private theorem cyclicSum_sum_finset_eq_finset_sum {R : Type*} [Semiring R] {p : ℕ}
    (hp : 1 ≤ p) :
    ∀ {m : ℕ} (S_f : Fin m → Finset (Fin p → R)),
      ∃ S : Finset (Fin p → R),
        (∑ k : Fin m, ∑ t ∈ S_f k, cyclicSum t) = ∑ t ∈ S, cyclicSum t
  | 0, _ => ⟨∅, by simp⟩
  | m + 1, S_f => by
      rcases cyclicSum_sum_finset_eq_finset_sum hp (fun k : Fin m ↦ S_f k.castSucc) with
        ⟨S₁, hS₁⟩
      rcases cyclicSum_add_finset_eq_finset_sum hp S₁ (S_f (Fin.last m)) with ⟨S, hS⟩
      exact ⟨S, by rw [Fin.sum_univ_castSucc, hS₁, hS]⟩

private theorem exists_fin_S53_sum_eq_finset_sum {R : Type*} [Semiring R]
    (S : Finset (Fin 5 → R)) :
    ∃ (m : ℕ) (f : Fin m → Fin 5 → R),
      (∀ i, f i ∈ S53 R) ∧ (∑ t ∈ S, cyclicSum t) = ∑ i, cyclicSum (f i) := by
  let e := S.equivFin
  choose rep hrep_mem hrep_shift using fun i : Fin S.card ↦
    exists_mem_S53_isCyclicShift (e.symm i).1
  refine ⟨S.card, rep, hrep_mem, ?_⟩
  rw [← Finset.sum_coe_sort S (fun t ↦ cyclicSum t)]
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hcs : cyclicSum (rep (e x)) = cyclicSum (e.symm (e x)).1 :=
    (hrep_shift (e x)).cyclicSum_eq
  simpa using hcs.symm

private theorem cyclicSum_finset_eq_commutator_add_nsmul {R : Type*} [Ring R]
    (S : Finset (Fin 5 → R)) :
    ∃ (q : ℕ) (a b : Fin q → R) (s : R), 1 ≤ q ∧
      (∑ t ∈ S, cyclicSum t) = (∑ j, (a j * b j - b j * a j)) + 5 • s := by
  choose u_t hu_mem hu_eq using fun t : Fin 5 → R ↦ cyclicSum_eq_sum_commutators_add_nsmul t
  have hsum_comm : (∑ t ∈ S, u_t t) ∈ commutatorSubgroup R :=
    (commutatorSubgroup R).sum_mem fun t _ ↦ hu_mem t
  rcases mem_commutatorSubgroup_iff_exists_sum.mp hsum_comm with ⟨q, a, b, hq, hcomm⟩
  refine ⟨q, a, b, ∑ t ∈ S, ((List.finRange 5).map t).prod, hq, ?_⟩
  calc
    ∑ t ∈ S, cyclicSum t
      = ∑ t ∈ S, (u_t t + 5 • ((List.finRange 5).map t).prod) :=
        Finset.sum_congr rfl fun t _ ↦ hu_eq t
    _ = (∑ t ∈ S, u_t t) + ∑ t ∈ S, 5 • ((List.finRange 5).map t).prod := Finset.sum_add_distrib
    _ = (∑ j, (a j * b j - b j * a j)) + 5 • ∑ t ∈ S, ((List.finRange 5).map t).prod := by
        rw [hcomm, Finset.smul_sum]

end Helpers

section FifthPowersThreeCalculations

/-- Trace formula for the first `3 × 3` matrix `D` in `\label{lcalc53}`. -/
theorem lcalc53_D_trace {R : Type*} [Ring R] (a b c d e : R) :
    (Matrix.of ![![0, a, 0], ![e, 0, b], ![0, d, c]] ^ 5).trace =
      c ^ 5 + cyclicSum ![a, b, c, d, e] +
        cyclicSum ![c, d, b, d, b] + cyclicSum ![c, c, c, d, b] := by
  let rhs : NCPoly 5 :=
    ncAdd (ncAdd (ncAdd (ncPow (ncVar 2) 5)
      (ncCyclicSum5 (ncVar 0) (ncVar 1) (ncVar 2) (ncVar 3) (ncVar 4)))
      (ncCyclicSum5 (ncVar 2) (ncVar 3) (ncVar 1) (ncVar 3) (ncVar 1)))
      (ncCyclicSum5 (ncVar 2) (ncVar 2) (ncVar 2) (ncVar 3) (ncVar 1))
  have hdiff : ncSub (ncMatTracePow lcalc53DPoly 5) rhs = [] := by decide
  let ρ : Fin 5 → R := ![a, b, c, d, e]
  have hzero := ncEval_eq_zero_of_eq ρ hdiff
  have hρ : ρ 0 = a ∧ ρ 1 = b ∧ ρ 2 = c ∧ ρ 3 = d ∧ ρ 4 = e := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ncEval_ncSub, ncEval_ncMatTracePow, ρ, lcalc53D_eval, rhs, ncEval_ncAdd,
    ncEval_ncPow, ncEval_ncCyclicSum5, ncEval_ncVar, hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1,
    hρ.2.2.2.2] at hzero
  exact sub_eq_zero.mp hzero

/-- Trace formula for the second `3 × 3` matrix `F` in `\label{lcalc53}`. -/
theorem lcalc53_F_trace {R : Type*} [Ring R] (b c d : R) :
    (Matrix.of ![![-c, d, 0], ![b, 0, 0], ![0, 0, 0]] ^ 5).trace =
      -(c ^ 5 + cyclicSum ![c, c, c, d, b] + cyclicSum ![c, d, b, d, b]) := by
  let rhs : NCPoly 5 :=
    ncNeg (ncAdd (ncAdd (ncPow (ncVar 2) 5)
      (ncCyclicSum5 (ncVar 2) (ncVar 2) (ncVar 2) (ncVar 3) (ncVar 1)))
      (ncCyclicSum5 (ncVar 2) (ncVar 3) (ncVar 1) (ncVar 3) (ncVar 1)))
  have hdiff : ncSub (ncMatTracePow lcalc53FPoly 5) rhs = [] := by decide
  let ρ : Fin 5 → R := ![0, b, c, d, 0]
  have hzero := ncEval_eq_zero_of_eq ρ hdiff
  have hρ : ρ 1 = b ∧ ρ 2 = c ∧ ρ 3 = d := ⟨rfl, rfl, rfl⟩
  simp only [ncEval_ncSub, ncEval_ncMatTracePow, ρ, lcalc53F_eval, rhs, ncEval_ncNeg,
    ncEval_ncAdd, ncEval_ncPow, ncEval_ncCyclicSum5, ncEval_ncVar, hρ.1, hρ.2.1,
    hρ.2.2] at hzero
  exact sub_eq_zero.mp hzero

/-- Sum of traces `(D ^ 5).trace + (F ^ 5).trace = cyclicSum ![a, b, c, d, e]`
in `\label{lcalc53}`. -/
theorem lcalc53_DF_sum {R : Type*} [Ring R] (a b c d e : R) :
    (Matrix.of ![![0, a, 0], ![e, 0, b], ![0, d, c]] ^ 5).trace +
      (Matrix.of ![![-c, d, 0], ![b, 0, 0], ![0, 0, 0]] ^ 5).trace =
      cyclicSum ![a, b, c, d, e] := by
  let rhs : NCPoly 5 := ncCyclicSum5 (ncVar 0) (ncVar 1) (ncVar 2) (ncVar 3) (ncVar 4)
  have hdiff :
      ncSub (ncAdd (ncMatTracePow lcalc53DPoly 5) (ncMatTracePow lcalc53FPoly 5)) rhs = [] := by
    decide
  let ρ : Fin 5 → R := ![a, b, c, d, e]
  have hzero := ncEval_eq_zero_of_eq ρ hdiff
  have hρ : ρ 0 = a ∧ ρ 1 = b ∧ ρ 2 = c ∧ ρ 3 = d ∧ ρ 4 = e := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ncEval_ncSub, ncEval_ncAdd, ncEval_ncMatTracePow, ρ, lcalc53D_eval, lcalc53F_eval,
    rhs, ncEval_ncCyclicSum5, ncEval_ncVar, hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1,
    hρ.2.2.2.2] at hzero
  exact sub_eq_zero.mp hzero

/-- Every 5-cyclic sum `cyclicSum ![a, b, c, d, e]` belongs to `T_{5, 3}`. -/
theorem lem_lcalc53 {R : Type*} [Ring R] (a b c d e : R) :
    cyclicSum ![a, b, c, d, e] ∈ tracePowerSubmonoid R 3 5 := by
  let D : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, a, 0], ![e, 0, b], ![0, d, c]]
  let F : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![-c, d, 0], ![b, 0, 0], ![0, 0, 0]]
  rw [← lcalc53_DF_sum a b c d e]
  exact (tracePowerSubmonoid R 3 5).add_mem
    (trace_pow_mem_tracePowerSubmonoid 3 5 D) (trace_pow_mem_tracePowerSubmonoid 3 5 F)

/-- Every element `5 • r` belongs to `T_{5, 3}`. -/
theorem cor_c5r53 {R : Type*} [Ring R] (r : R) : 5 • r ∈ tracePowerSubmonoid R 3 5 := by
  have h5 : (5 : ℕ) • r = cyclicSum ![r, (1 : R), 1, 1, 1] := by
    rw [cyclicSum_five]; simp only [mul_one, one_mul]; abel
  rw [h5]
  exact lem_lcalc53 r 1 1 1 1

end FifthPowersThreeCalculations

section GeneralThreeLe

/-- Any 5-cyclic sum `cyclicSum t` belongs to `T_{5, n}` for `3 ≤ n`. -/
theorem cyclicSum_mem_tracePowerSubmonoid_five_of_three_le {R : Type*} [Ring R] {n : ℕ}
    (hn : 3 ≤ n) (t : Fin 5 → R) : cyclicSum t ∈ tracePowerSubmonoid R n 5 := by
  have ht : t = ![t 0, t 1, t 2, t 3, t 4] := by ext i; fin_cases i <;> rfl
  rw [ht]
  exact tracePowerSubmonoid_mono hn (by decide) (lem_lcalc53 (t 0) (t 1) (t 2) (t 3) (t 4))

/-- Every multiple `5 • r` belongs to `T_{5, n}` for `3 ≤ n`. -/
theorem nsmul_five_mem_tracePowerSubmonoid_of_three_le {R : Type*} [Ring R] {n : ℕ}
    (hn : 3 ≤ n) (r : R) : 5 • r ∈ tracePowerSubmonoid R n 5 :=
  tracePowerSubmonoid_mono hn (by decide) (cor_c5r53 r)

/-- Every fifth power `a ^ 5` belongs to `T_{5, n}` whenever `1 ≤ n`. -/
theorem pow_five_mem_tracePowerSubmonoid_of_one_le {R : Type*} [Ring R] {n : ℕ}
    (hn : 1 ≤ n) (a : R) : a ^ 5 ∈ tracePowerSubmonoid R n 5 := by
  let M : Matrix (Fin 1) (Fin 1) R := Matrix.of ![![a]]
  have hM5 : (M ^ 5).trace = a ^ 5 := by
    rw [Matrix.trace, Fin.sum_univ_one]; exact mat1_pow_zero_zero a 5
  have htr : ((embedMatrix (Fin.castLEEmb hn) M) ^ 5).trace = a ^ 5 := by
    rw [embedMatrix_pow_trace (Fin.castLEEmb hn) M (by decide), hM5]
  rw [← htr]
  exact trace_pow_mem_tracePowerSubmonoid n 5 (embedMatrix (Fin.castLEEmb hn) M)

/-- Every ring commutator `x * y - y * x` belongs to `T_{5, n}` for `3 ≤ n`. -/
theorem commutator_mem_tracePowerSubmonoid_five_of_three_le {R : Type*} [Ring R] {n : ℕ}
    (hn : 3 ≤ n) (x y : R) : x * y - y * x ∈ tracePowerSubmonoid R n 5 := by
  have hdiff : cyclicSum ![x * y, (1 : R), 1, 1, 1] - cyclicSum ![x, y, 1, 1, 1] =
      x * y - y * x := by
    rw [cyclicSum_five, cyclicSum_five]; simp only [mul_one, one_mul]; abel
  have h1 : cyclicSum ![x * y, (1 : R), 1, 1, 1] ∈ tracePowerSubmonoid R n 5 :=
    cyclicSum_mem_tracePowerSubmonoid_five_of_three_le hn _
  have h2 : -(cyclicSum ![x, y, (1 : R), 1, 1]) ∈ tracePowerSubmonoid R n 5 :=
    (lem_subgrouplem (by decide : Nat.Prime 5) (Or.inl (by decide))).1 _
      (cyclicSum_mem_tracePowerSubmonoid_five_of_three_le hn _)
  rw [← hdiff, sub_eq_add_neg]
  exact (tracePowerSubmonoid R n 5).add_mem h1 h2

/-- General `3 ≤ n` form of `\label{t53}` part (i). -/
theorem thm_t53_i_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) (a b c d e r : R) :
    cyclicSum ![a, b, c, d, e] ∈ tracePowerSubmonoid R n 5 ∧
      5 • r ∈ tracePowerSubmonoid R n 5 ∧ a ^ 5 ∈ tracePowerSubmonoid R n 5 :=
  ⟨cyclicSum_mem_tracePowerSubmonoid_five_of_three_le hn _,
   nsmul_five_mem_tracePowerSubmonoid_of_three_le hn r,
   pow_five_mem_tracePowerSubmonoid_of_one_le (by omega) a⟩

/-- General `3 ≤ n` form of `\label{t53}` part (ii). -/
theorem thm_t53_ii_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 5 := by
  constructor
  · intro hr
    rcases (mem_tracePowerSubmonoid_iff_exists_sum (by decide : 5 ≠ 0)).mp hr with
      ⟨m, f, hm, rfl⟩
    choose S_f hS_f using fun k : Fin m ↦ prop_p3 (by decide : Nat.Prime 5) (f k)
    rcases cyclicSum_sum_finset_eq_finset_sum (by decide : 1 ≤ 5) S_f with ⟨S, hS⟩
    let c : Fin (m * n) → R := fun j ↦
      let p_idx := finProdFinEquiv.symm j
      f p_idx.1 p_idx.2 p_idx.2
    have hc_sum :
        (∑ k : Fin m, ∑ i : Fin n, (f k) i i ^ 5) = ∑ j : Fin (m * n), c j ^ 5 := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
        dsimp [c]; rw [finProdFinEquiv.symm_apply_apply]
    refine ⟨S, m * n, c, Nat.mul_pos hm (by omega), ?_⟩
    calc
      ∑ k : Fin m, ((f k) ^ 5).trace
        = ∑ k : Fin m, ((∑ i : Fin n, (f k) i i ^ 5) + ∑ t ∈ S_f k, cyclicSum t) :=
          Finset.sum_congr rfl fun k _ ↦ hS_f k
      _ = (∑ k : Fin m, ∑ i : Fin n, (f k) i i ^ 5) +
          ∑ k : Fin m, ∑ t ∈ S_f k, cyclicSum t := Finset.sum_add_distrib
      _ = (∑ t ∈ S, cyclicSum t) + ∑ j : Fin (m * n), c j ^ 5 := by
          rw [hc_sum, hS, add_comm]
  · rintro ⟨S, l, c, _, rfl⟩
    exact (tracePowerSubmonoid R n 5).add_mem
      ((tracePowerSubmonoid R n 5).sum_mem fun t _ ↦
        cyclicSum_mem_tracePowerSubmonoid_five_of_three_le hn t)
      ((tracePowerSubmonoid R n 5).sum_mem fun j _ ↦
        pow_five_mem_tracePowerSubmonoid_of_one_le (by omega) (c j))

/-- General `3 ≤ n` form of `\label{t53}` part (iii). -/
theorem thm_t53_iii_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 5 := by
  constructor
  · intro hr
    rcases (thm_t53_ii_of_three_le hn).mp hr with ⟨S₁, l, c, hl, rfl⟩
    rcases finset_sum_pow_prime_eq_single_pow (by decide : Nat.Prime 5) hl c with ⟨S₂, hS₂⟩
    rcases cyclicSum_add_finset_eq_finset_sum (by decide : 1 ≤ 5) S₁ S₂ with ⟨S, hS⟩
    refine ⟨S, ∑ j, c j, ?_⟩
    rw [hS₂, add_comm ((∑ j, c j) ^ 5), ← add_assoc, hS]
  · rintro ⟨S, c, rfl⟩
    exact (thm_t53_ii_of_three_le hn).mpr ⟨S, 1, fun _ ↦ c, le_rfl, by simp⟩

/-- General `3 ≤ n` form of `\label{t53}` part (iv). -/
theorem thm_t53_iv_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧ r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 5) + 5 • s := by
  constructor
  · intro hr
    rcases (thm_t53_ii_of_three_le hn).mp hr with ⟨S, l, c, hl, rfl⟩
    rcases cyclicSum_finset_eq_commutator_add_nsmul S with ⟨q, a, b, s, hq, hS⟩
    exact ⟨q, l, a, b, c, s, hq, hl, by rw [hS]; abel⟩
  · rintro ⟨q, l, a, b, c, s, _, _, rfl⟩
    refine (tracePowerSubmonoid R n 5).add_mem ?_
      (nsmul_five_mem_tracePowerSubmonoid_of_three_le hn s)
    exact (tracePowerSubmonoid R n 5).add_mem
      ((tracePowerSubmonoid R n 5).sum_mem fun j _ ↦
        commutator_mem_tracePowerSubmonoid_five_of_three_le hn (a j) (b j))
      ((tracePowerSubmonoid R n 5).sum_mem fun j _ ↦
        pow_five_mem_tracePowerSubmonoid_of_one_le (by omega) (c j))

/-- General `3 ≤ n` form of `\label{t53}` part (v). -/
theorem thm_t53_v_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 5 + 5 • s := by
  constructor
  · intro hr
    rcases (thm_t53_iii_of_three_le hn).mp hr with ⟨S, c, rfl⟩
    rcases cyclicSum_finset_eq_commutator_add_nsmul S with ⟨q, a, b, s, hq, hS⟩
    exact ⟨q, a, b, c, s, hq, by rw [hS]; abel⟩
  · rintro ⟨q, a, b, c, s, hq, rfl⟩
    exact (thm_t53_iv_of_three_le hn).mpr ⟨q, 1, a, b, fun _ ↦ c, s, hq, le_rfl, by simp⟩

/-- General `3 ≤ n` form of `\label{t53final}`: `A : M_n(R)` is a sum of fifth powers iff
`A.trace` is a finite sum of 5-cyclic sums and a single fifth power. -/
theorem thm_t53final_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 5 A ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 5 :=
  (thm_t2 (by omega) (by decide) A).trans (thm_t53_iii_of_three_le hn)

end GeneralThreeLe

section FifthPowersThreeMain

/-- Part (i) of `\label{t53}`: for `n = 3` or `n = 4`, every 5-cycle, `5 • r`, and `a ^ 5`
belong to `T_{5, n}`. -/
theorem thm_t53_i {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) (a b c d e r : R) :
    cyclicSum ![a, b, c, d, e] ∈ tracePowerSubmonoid R n 5 ∧
      5 • r ∈ tracePowerSubmonoid R n 5 ∧ a ^ 5 ∈ tracePowerSubmonoid R n 5 :=
  thm_t53_i_of_three_le (by omega) a b c d e r

/-- Part (ii) of `\label{t53}`: for `n = 3` or `n = 4`, `T_{5, n}` is the set of sums of a
finite family of 5-cyclic sums and at least one fifth power. -/
theorem thm_t53_ii {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 5 :=
  thm_t53_ii_of_three_le (by omega)

/-- Representative form of `\label{t53}` part (ii) using tuples from `S53 R`. -/
theorem thm_t53_ii_S53 {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (m : ℕ) (f : Fin m → Fin 5 → R) (l : ℕ) (c : Fin l → R),
        (∀ i, f i ∈ S53 R) ∧ 1 ≤ l ∧ r = (∑ i, cyclicSum (f i)) + ∑ j, c j ^ 5 := by
  have hn3 : 3 ≤ n := by omega
  constructor
  · intro hr
    rcases (thm_t53_ii_of_three_le hn3).mp hr with ⟨S, l, c, hl, rfl⟩
    rcases exists_fin_S53_sum_eq_finset_sum S with ⟨m, f, hf_mem, hf_sum⟩
    exact ⟨m, f, l, c, hf_mem, hl, by rw [hf_sum]⟩
  · rintro ⟨m, f, l, c, _, _, rfl⟩
    exact (tracePowerSubmonoid R n 5).add_mem
      ((tracePowerSubmonoid R n 5).sum_mem fun i _ ↦
        cyclicSum_mem_tracePowerSubmonoid_five_of_three_le hn3 (f i))
      ((tracePowerSubmonoid R n 5).sum_mem fun j _ ↦
        pow_five_mem_tracePowerSubmonoid_of_one_le (by omega) (c j))

/-- Part (iii) of `\label{t53}`: for `n = 3` or `n = 4`, `T_{5, n}` is the set of sums of a
finite family of 5-cyclic sums and a single fifth power. -/
theorem thm_t53_iii {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 5 :=
  thm_t53_iii_of_three_le (by omega)

/-- Representative form of `\label{t53}` part (iii) using tuples from `S53 R`. -/
theorem thm_t53_iii_S53 {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (m : ℕ) (f : Fin m → Fin 5 → R) (c : R),
        (∀ i, f i ∈ S53 R) ∧ r = (∑ i, cyclicSum (f i)) + c ^ 5 := by
  have hn3 : 3 ≤ n := by omega
  constructor
  · intro hr
    rcases (thm_t53_iii_of_three_le hn3).mp hr with ⟨S, c, rfl⟩
    rcases exists_fin_S53_sum_eq_finset_sum S with ⟨m, f, hf_mem, hf_sum⟩
    exact ⟨m, f, c, hf_mem, by rw [hf_sum]⟩
  · rintro ⟨m, f, c, _, rfl⟩
    exact (tracePowerSubmonoid R n 5).add_mem
      ((tracePowerSubmonoid R n 5).sum_mem fun i _ ↦
        cyclicSum_mem_tracePowerSubmonoid_five_of_three_le hn3 (f i))
      (pow_five_mem_tracePowerSubmonoid_of_one_le (by omega) c)

/-- Part (iv) of `\label{t53}`: for `n = 3` or `n = 4`, `T_{5, n}` is the set of sums of
commutators and fifth powers modulo `5R`. -/
theorem thm_t53_iv {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧ r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 5) + 5 • s :=
  thm_t53_iv_of_three_le (by omega)

/-- Part (v) of `\label{t53}`: for `n = 3` or `n = 4`, `T_{5, n}` is the set of sums of
commutators and a single fifth power modulo `5R`. -/
theorem thm_t53_v {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) {r : R} :
    r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 5 + 5 • s :=
  thm_t53_v_of_three_le (by omega)

/-- Combined statement of `\label{t53}` parts (i)–(v) for `n = 3` or `n = 4`. -/
theorem thm_t53 {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4) :
    (∀ a b c d e r : R,
      cyclicSum ![a, b, c, d, e] ∈ tracePowerSubmonoid R n 5 ∧
        5 • r ∈ tracePowerSubmonoid R n 5 ∧ a ^ 5 ∈ tracePowerSubmonoid R n 5) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 5) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 5) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧ r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 5) + 5 • s) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 5 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 5 + 5 • s) :=
  ⟨fun a b c d e r ↦ thm_t53_i hn a b c d e r, fun _ ↦ thm_t53_ii hn, fun _ ↦ thm_t53_iii hn,
   fun _ ↦ thm_t53_iv hn, fun _ ↦ thm_t53_v hn⟩

/-- Theorem `\label{t53final}`: for `n = 3` or `n = 4`, a matrix `A : M_n(R)` is a sum of fifth
powers over `M_n(R)` iff `A.trace` is a sum of a fifth power and a finite family of 5-cyclic
sums. -/
theorem thm_t53final {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 5 A ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 5 :=
  thm_t53final_of_three_le (by omega) A

/-- Representative form of `\label{t53final}` using tuples from `S53 R`. -/
theorem thm_t53final_S53 {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 5 A ↔
      ∃ (m : ℕ) (f : Fin m → Fin 5 → R) (c : R),
        (∀ i, f i ∈ S53 R) ∧ A.trace = (∑ i, cyclicSum (f i)) + c ^ 5 :=
  (thm_t2 (by omega) (by decide) A).trans (thm_t53_iii_S53 hn)

/-- Commutator-modulo-`5R` corollary of `\label{t53final}` via `\label{t53}` part (v) and
`\label{t2}`: for `n = 3` or `n = 4`, `A : M_n(R)` is a sum of fifth powers iff `A.trace` is a
sum of commutators and a single fifth power modulo `5R`. -/
theorem thm_t53final_commutator {R : Type*} [Ring R] {n : ℕ} (hn : n = 3 ∨ n = 4)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 5 A ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ A.trace = (∑ j, (a j * b j - b j * a j)) + c ^ 5 + 5 • s :=
  (thm_t2 (by omega) (by decide) A).trans (thm_t53_v hn)

end FifthPowersThreeMain

end

end Papers.arxiv_2609_14064
