module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Yang, "Maximal rank of $4\times
   4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$", arXiv:2609.05648 (v1),
   https://arxiv.org/abs/2609.05648v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2609_05648.Defs

/-!
# Maximum Tensor Rank Bounds, Substitution Method, and High-Rank Constructions

Formalization of Section 4 ("Maximum rank") and Section 5 ("Results") of Jason Yang, "Maximal rank
of $4\times 4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$" (`arXiv:2609.05648v1`).

## Main declarations

* `Papers.arxiv_2609_05648.maxRank`: maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ of a
  $k \times m \times n$ tensor, with upper bounds, monotonicity, symmetries, and base cases.
* `Papers.arxiv_2609_05648.exists_rank3_sub_one_of_contractMode0_ne_zero`,
  `Papers.arxiv_2609_05648.exists_tensorRank_sub_one_of_modeVecContract_ne_zero`,
  `Papers.arxiv_2609_05648.exists_fullRowRank_notMem_rowSpan_rank3_le`: substitution method along
  any axis and its full-row-rank projection matrix reformulation.
* `Papers.arxiv_2609_05648.example222`, `Papers.arxiv_2609_05648.maxRank_add_ge_of_le_sub`,
  `Papers.arxiv_2609_05648.maxRank_mul_sub_one`, `Papers.arxiv_2609_05648.tensor332`,
  `Papers.arxiv_2609_05648.maxRank_zmod2_mul_sub_three`: rank-3 $2 \times 2 \times 2$ tensor,
  1-hot expansion lower bound, $\mathcal{R}_{\mathbb{F}}(m n - 1, m, n) = m n - 1$, rank-5
  $3 \times 3 \times 2$ tensor, and $\mathcal{R}_{\mathbb{F}_2}(m n - 3, m, n) = m n - 1$.
* `Papers.arxiv_2609_05648.tensor244`..`Papers.arxiv_2609_05648.tensor843`,
  `Papers.arxiv_2609_05648.kronecker3`, `Papers.arxiv_2609_05648.tensor222A`,
  `Papers.arxiv_2609_05648.tensor222B`, `Papers.arxiv_2609_05648.tensor333`,
  `Papers.arxiv_2609_05648.tensor533`: high-rank example tensors over $\mathbb{F}_2$, optimal
  decompositions, Kronecker factorization of `tensor444`, and $k \times 4 \times 4$ lower bounds.

## Source correspondence

* Section 4 (lines 444–502): `maxRank`, `exists_rank3_sub_one_of_contractMode0_ne_zero`,
  `exists_fullRowRank_notMem_rowSpan_rank3_le`, `example222`, `rank3_example222`,
  `maxRank_add_ge_of_le_sub`, `maxRank_mul_sub_one`, `tensor332`, `rank3_tensor332`,
  `maxRank_zmod2_mul_sub_three`, `maxRank_zmod2_four_three_eq_eleven`,
  `maxRank_zmod2_three_three_eq_eight`.
* Section 5 (lines 531–631): `tensor244`..`tensor843`, `kronecker3`, `tensor222A`, `tensor222B`,
  `tensor444_eq_kronecker3`, `not_isomorphic3_tensor222A_tensor222B`, `tensor333`, `tensor533`,
  `maxRank_four_four_le_five_four_four`, `maxRank_four_four_ge_four_four_three_add`,
  `maxRank_four_four_ge_sub_four_add_four`, `maxRank_zmod2_four_four_eq_fifteen`.

## Formalization Notes

* Section 4, lines 500–501: Line 500 states "$\mathcal{R}(k, 4, 3) = 11$ for $0 \le k \le 11$"
  (a typographical slip for $9 \le k \le 11$, cf. Table 3 on line 624), and line 501 states
  "$\mathcal{R}(k, 3, 3) = 8$ for all $k \ge 6$" (omitting $k \le 8$, cf. Table 3 on line 623).
  Both counterexamples (`maxRank_zmod2_one_four_three_ne_eleven`,
  `maxRank_zmod2_nine_three_three_ne_eight`) and the repaired statements
  (`maxRank_zmod2_four_three_eq_eleven`, `maxRank_zmod2_three_three_eq_eight`) are proved below.
-/
@[expose] public section
namespace Papers.arxiv_2609_05648
open Matrix BigOperators
variable {k k' m m' n n' : ℕ} {F : Type*}

/-! ### Axis Permutations and Uniform Upper Bounds on `rank3` -/
/-- Swap axes 1 and 2 of a 3D tensor (`k × m × n` to `k × n × m`). -/
def swap12 (T : Tensor3 k m n F) : Tensor3 k n m F := fun i l j ↦ T i j l
/-- Swap axes 0 and 1 of a 3D tensor (`k × m × n` to `m × k × n`). -/
def swap01 (T : Tensor3 k m n F) : Tensor3 m k n F := fun j i l ↦ T i j l
/-- Swap axes 0 and 2 of a 3D tensor (`k × m × n` to `n × m × k`). -/
def swap02 (T : Tensor3 k m n F) : Tensor3 n m k F := fun l j i ↦ T i j l
/-- Entrywise evaluation of `swap12`. -/
@[simp] theorem swap12_apply (T : Tensor3 k m n F) (i) (l) (j) : swap12 T i l j = T i j l := rfl
/-- Entrywise evaluation of `swap01`. -/
@[simp] theorem swap01_apply (T : Tensor3 k m n F) (j) (i) (l) : swap01 T j i l = T i j l := rfl
/-- Entrywise evaluation of `swap02`. -/
@[simp] theorem swap02_apply (T : Tensor3 k m n F) (l) (j) (i) : swap02 T l j i = T i j l := rfl
/-- `swap12` is an involution. -/
@[simp] theorem swap12_swap12 (T : Tensor3 k m n F) : swap12 (swap12 T) = T := rfl
/-- `swap01` is an involution. -/
@[simp] theorem swap01_swap01 (T : Tensor3 k m n F) : swap01 (swap01 T) = T := rfl
/-- `swap02` is an involution. -/
@[simp] theorem swap02_swap02 (T : Tensor3 k m n F) : swap02 (swap02 T) = T := rfl
private theorem hasRank3AtMost_swap12 [CommSemiring F] {T : Tensor3 k m n F} {R : ℕ}
    (h : HasRank3AtMost T R) : HasRank3AtMost (swap12 T) R := by
  rcases h with ⟨A₀, A₁, A₂, rfl⟩; refine ⟨A₀, A₂, A₁, ?_⟩
  ext i l j; simp only [swap12_apply, cpd3_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem hasRank3AtMost_swap01 [CommSemiring F] {T : Tensor3 k m n F} {R : ℕ}
    (h : HasRank3AtMost T R) : HasRank3AtMost (swap01 T) R := by
  rcases h with ⟨A₀, A₁, A₂, rfl⟩; refine ⟨A₁, A₀, A₂, ?_⟩
  ext j i l; simp only [swap01_apply, cpd3_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem hasRank3AtMost_swap02 [CommSemiring F] {T : Tensor3 k m n F} {R : ℕ}
    (h : HasRank3AtMost T R) : HasRank3AtMost (swap02 T) R := by
  rcases h with ⟨A₀, A₁, A₂, rfl⟩; refine ⟨A₂, A₁, A₀, ?_⟩
  ext l j i; simp only [swap02_apply, cpd3_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Swapping axes 1 and 2 preserves `rank3`. -/
@[simp] theorem rank3_swap12 [CommSemiring F] (T : Tensor3 k m n F) :
    rank3 (swap12 T) = rank3 T :=
  le_antisymm ((rank3_le_iff _ _).mpr (hasRank3AtMost_swap12 (hasRank3AtMost_rank3 T)))
    ((rank3_le_iff _ _).mpr (hasRank3AtMost_swap12 (hasRank3AtMost_rank3 (swap12 T))))
/-- Swapping axes 0 and 1 preserves `rank3`. -/
@[simp] theorem rank3_swap01 [CommSemiring F] (T : Tensor3 k m n F) :
    rank3 (swap01 T) = rank3 T :=
  le_antisymm ((rank3_le_iff _ _).mpr (hasRank3AtMost_swap01 (hasRank3AtMost_rank3 T)))
    ((rank3_le_iff _ _).mpr (hasRank3AtMost_swap01 (hasRank3AtMost_rank3 (swap01 T))))
/-- Swapping axes 0 and 2 preserves `rank3`. -/
@[simp] theorem rank3_swap02 [CommSemiring F] (T : Tensor3 k m n F) :
    rank3 (swap02 T) = rank3 T :=
  le_antisymm ((rank3_le_iff _ _).mpr (hasRank3AtMost_swap02 (hasRank3AtMost_rank3 T)))
    ((rank3_le_iff _ _).mpr (hasRank3AtMost_swap02 (hasRank3AtMost_rank3 (swap02 T))))
/-- Every $k \times m \times n$ tensor has rank at most $m n$. -/
theorem rank3_le_mul_right [CommSemiring F] (T : Tensor3 k m n F) : rank3 T ≤ m * n := by
  classical
  rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨fun r i ↦ T i (e r).1 (e r).2, fun r j ↦ if j = (e r).1 then 1 else 0,
    fun r l ↦ if l = (e r).2 then 1 else 0, ?_⟩
  ext i j l; simp only [Finset.sum_apply, Matrix.sum_apply, outer3_apply]
  have hterm : ∀ r : Fin (m * n),
      T i (e r).1 (e r).2 * (if j = (e r).1 then 1 else 0) * (if l = (e r).2 then 1 else 0) =
        if (j, l) = e r then T i j l else 0 := fun r ↦ by
    rcases eq_or_ne j (e r).1 with rfl | hj
    · rcases eq_or_ne l (e r).2 with rfl | hl
      · simp
      · have hne : ((e r).1, l) ≠ e r := fun h ↦ hl (congrArg Prod.snd h); simp [hl, hne]
    · have hne : (j, l) ≠ e r := fun h ↦ hj (congrArg Prod.fst h); simp [hj, hne]
  simp_rw [hterm]
  rw [e.sum_comp (fun p : Fin m × Fin n ↦ if (j, l) = p then T i j l else 0), Finset.sum_ite_eq]
  simp
/-- Every $k \times m \times n$ tensor has rank at most $k m$. -/
theorem rank3_le_left_mul_mid [CommSemiring F] (T : Tensor3 k m n F) : rank3 T ≤ k * m := by
  rw [← rank3_swap02, mul_comm]; exact rank3_le_mul_right (swap02 T)
/-- Every $k \times m \times n$ tensor has rank at most $k n$. -/
theorem rank3_le_left_mul_right [CommSemiring F] (T : Tensor3 k m n F) : rank3 T ≤ k * n := by
  rw [← rank3_swap01]; exact rank3_le_mul_right (swap01 T)
/-! ### Maximum Rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ -/
/-- The maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ of a $k \times m \times n$ tensor. -/
noncomputable def maxRank (F : Type*) [CommSemiring F] (k m n : ℕ) : ℕ :=
  sSup (Set.range (rank3 : Tensor3 k m n F → ℕ))
/-- Definitional expansion of `maxRank`. -/
theorem maxRank_def (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n = sSup (Set.range (rank3 : Tensor3 k m n F → ℕ)) := rfl
/-- The set of tensor ranks of all $k \times m \times n$ tensors over `F` is bounded above. -/
theorem bddAbove_range_rank3 (F : Type*) [CommSemiring F] (k m n : ℕ) :
    BddAbove (Set.range (rank3 : Tensor3 k m n F → ℕ)) :=
  ⟨m * n, by rintro _ ⟨T, rfl⟩; exact rank3_le_mul_right T⟩
/-- The rank of any $k \times m \times n$ tensor is at most `maxRank F k m n`. -/
theorem rank3_le_maxRank [CommSemiring F] (T : Tensor3 k m n F) : rank3 T ≤ maxRank F k m n :=
  le_csSup (bddAbove_range_rank3 F k m n) (Set.mem_range_self T)
/-- There exists a $k \times m \times n$ tensor achieving the maximum rank `maxRank F k m n`. -/
theorem exists_rank3_eq_maxRank (F : Type*) [CommSemiring F] (k m n : ℕ) :
    ∃ T : Tensor3 k m n F, rank3 T = maxRank F k m n :=
  Nat.sSup_mem (Set.range_nonempty (rank3 : Tensor3 k m n F → ℕ)) (bddAbove_range_rank3 F k m n)
/-- `maxRank F k m n ≤ R` if and only if every $k \times m \times n$ tensor has rank at most `R`. -/
theorem maxRank_le_iff [CommSemiring F] {R : ℕ} :
    maxRank F k m n ≤ R ↔ ∀ T : Tensor3 k m n F, rank3 T ≤ R := by
  rw [maxRank,
    csSup_le_iff (bddAbove_range_rank3 F k m n) (Set.range_nonempty (rank3 : Tensor3 k m n F → ℕ)),
    Set.forall_mem_range]
/-- `R ≤ maxRank F k m n` iff there exists a $k \times m \times n$ tensor of rank at least `R`. -/
theorem le_maxRank_iff [CommSemiring F] {R : ℕ} :
    R ≤ maxRank F k m n ↔ ∃ T : Tensor3 k m n F, R ≤ rank3 T :=
  ⟨fun h ↦ let ⟨T, hT⟩ := exists_rank3_eq_maxRank F k m n; ⟨T, h.trans_eq hT.symm⟩,
   fun ⟨T, hT⟩ ↦ hT.trans (rank3_le_maxRank T)⟩
attribute [local irreducible] maxRank rank3
/-- The maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ is bounded above by $m n$. -/
theorem maxRank_le_mul_right (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n ≤ m * n := maxRank_le_iff.mpr rank3_le_mul_right
/-- Alias for `maxRank_le_mul_right`. -/
theorem maxRank_le_mul (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n ≤ m * n := maxRank_le_mul_right F k m n
/-- The maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ is bounded above by $k m$. -/
theorem maxRank_le_left_mul_mid (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n ≤ k * m := maxRank_le_iff.mpr rank3_le_left_mul_mid
/-- The maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ is bounded above by $k n$. -/
theorem maxRank_le_left_mul_right (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n ≤ k * n := maxRank_le_iff.mpr rank3_le_left_mul_right
/-- Alias for `maxRank_le_left_mul_right`. -/
theorem maxRank_le_left (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n ≤ k * n := maxRank_le_left_mul_right F k m n
/-- Symmetry of `maxRank` in the middle and right dimensions. -/
theorem maxRank_comm_mid_right (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n = maxRank F k n m :=
  le_antisymm (maxRank_le_iff.mpr fun T ↦ by rw [← rank3_swap12]; exact rank3_le_maxRank _)
    (maxRank_le_iff.mpr fun T ↦ by rw [← rank3_swap12]; exact rank3_le_maxRank _)
/-- Symmetry of `maxRank` in the left and middle dimensions. -/
theorem maxRank_comm_left_mid (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n = maxRank F m k n :=
  le_antisymm (maxRank_le_iff.mpr fun T ↦ by rw [← rank3_swap01]; exact rank3_le_maxRank _)
    (maxRank_le_iff.mpr fun T ↦ by rw [← rank3_swap01]; exact rank3_le_maxRank _)
/-- Symmetry of `maxRank` in the left and right dimensions. -/
theorem maxRank_comm_left_right (F : Type*) [CommSemiring F] (k m n : ℕ) :
    maxRank F k m n = maxRank F n m k :=
  le_antisymm (maxRank_le_iff.mpr fun T ↦ by rw [← rank3_swap02]; exact rank3_le_maxRank _)
    (maxRank_le_iff.mpr fun T ↦ by rw [← rank3_swap02]; exact rank3_le_maxRank _)
/-- Monotonicity of `maxRank` in the left dimension `k`. -/
theorem maxRank_mono_left (F : Type*) [CommSemiring F] {k k' : ℕ} (hk : k ≤ k') (m n : ℕ) :
    maxRank F k m n ≤ maxRank F k' m n := by
  rw [maxRank_le_iff]; intro T
  let E : Matrix (Fin k') (Fin k) F := Matrix.of fun i' i ↦ if i'.1 = i.1 then 1 else 0
  have hpre : prefix3 k hk (mulMode0 E T) = T := by
    ext i j l; rw [prefix3_apply, mulMode0_apply, Finset.sum_eq_single i]
    · simp [E]
    · intro b _ hne; have hval : i.1 ≠ b.1 := fun h ↦ hne (Fin.ext h).symm; simp [E, hval]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hrk : rank3 T ≤ rank3 (mulMode0 E T) := by
    simpa [hpre] using rank3_prefix3_le k hk (mulMode0 E T)
  exact hrk.trans (rank3_le_maxRank (mulMode0 E T))
/-- Monotonicity of `maxRank` in the middle dimension `m`. -/
theorem maxRank_mono_mid (F : Type*) [CommSemiring F] (k : ℕ) {m m' : ℕ} (hm : m ≤ m') (n : ℕ) :
    maxRank F k m n ≤ maxRank F k m' n := by
  rw [maxRank_comm_left_mid F k m n, maxRank_comm_left_mid F k m' n]
  exact maxRank_mono_left F hm k n
/-- Monotonicity of `maxRank` in the right dimension `n`. -/
theorem maxRank_mono_right (F : Type*) [CommSemiring F] (k m : ℕ) {n n' : ℕ} (hn : n ≤ n') :
    maxRank F k m n ≤ maxRank F k m n' := by
  rw [maxRank_comm_left_right F k m n, maxRank_comm_left_right F k m n']
  exact maxRank_mono_left F hn m k
/-- The maximum rank of a $0 \times m \times n$ tensor is `0`. -/
@[simp] theorem maxRank_zero_left (F : Type*) [CommSemiring F] (m n : ℕ) : maxRank F 0 m n = 0 :=
  Nat.eq_zero_of_le_zero ((maxRank_le_left_mul_right F 0 m n).trans (by simp))
/-- The maximum rank of a $k \times 0 \times n$ tensor is `0`. -/
@[simp] theorem maxRank_zero_mid (F : Type*) [CommSemiring F] (k n : ℕ) : maxRank F k 0 n = 0 :=
  Nat.eq_zero_of_le_zero ((maxRank_le_mul_right F k 0 n).trans (by simp))
/-- The maximum rank of a $k \times m \times 0$ tensor is `0`. -/
@[simp] theorem maxRank_zero_right (F : Type*) [CommSemiring F] (k m : ℕ) : maxRank F k m 0 = 0 :=
  Nat.eq_zero_of_le_zero ((maxRank_le_mul_right F k m 0).trans (by simp))
/-- The maximum rank $\mathcal{R}_{\mathbb{F}}(k, m, n)$ equals $m n$ whenever $k \ge m n$. -/
theorem maxRank_mul_eq_mul (F : Type*) [Field F] (k m n : ℕ) (hk : m * n ≤ k) :
    maxRank F k m n = m * n := by
  apply le_antisymm (maxRank_le_mul_right F k m n)
  suffices h : m * n ≤ maxRank F (m * n) m n from h.trans (maxRank_mono_left F hk m n)
  classical
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let T : Tensor3 (m * n) m n F := fun r ↦ Matrix.single (e r).1 (e r).2 1
  have hli : LinearIndependent F T := by
    rw [Fintype.linearIndependent_iff]; intro g hg r
    have hval := congrFun (congrFun hg (e r).1) (e r).2
    simp only [Matrix.sum_apply, Matrix.smul_apply, T, Matrix.single, smul_eq_mul,
      Matrix.zero_apply] at hval
    rw [Finset.sum_eq_single r] at hval
    · simpa using hval
    · intro b _ hne
      have hnot : ¬ ((e b).1 = (e r).1 ∧ (e b).2 = (e r).2) :=
        fun ⟨h1, h2⟩ ↦ hne (e.injective (Prod.ext h1 h2))
      simp [hnot]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hconc : axisRank0 T = m * n := (isAxis0Concise_iff_linearIndependent T).mpr hli
  exact (hconc.symm.trans_le (axisRank0_le_rank3 T)).trans (rank3_le_maxRank T)
/-- Over a field, the maximum rank of a $1 \times m \times n$ tensor is $\min(m, n)$. -/
theorem maxRank_one_left (F : Type*) [Field F] (m n : ℕ) : maxRank F 1 m n = min m n := by
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨by simpa using maxRank_le_left_mul_mid F 1 m n,
      by simpa using maxRank_le_left_mul_right F 1 m n⟩
  · classical
    let r := min m n
    have hrm : r ≤ m := Nat.min_le_left m n
    have hrn : r ≤ n := Nat.min_le_right m n
    let T : Tensor3 1 m n F := fun _ ↦
      ∑ s : Fin r, Matrix.single (Fin.castLE hrm s) (Fin.castLE hrn s) 1
    have hli : LinearIndependent F (slice1 T ∘ Fin.castLE hrm) := by
      rw [Fintype.linearIndependent_iff]; intro g hg s
      have hval := congrFun (congrFun hg 0) (Fin.castLE hrn s)
      have hsum :
          (∑ x : Fin r, g x • (slice1 T ∘ Fin.castLE hrm) x) 0 (Fin.castLE hrn s) = g s := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, Function.comp_apply, slice1_apply, T,
          smul_eq_mul]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s]
          · simp [Matrix.single]
          · intro b _ hne
            have h1 : Fin.castLE hrm b ≠ Fin.castLE hrm s :=
              fun h ↦ hne ((Fin.castLE_injective hrm) h)
            simp [Matrix.single, h1]
          · intro hs; exact (hs (Finset.mem_univ s)).elim
        · intro b _ hne
          have hinner : (∑ x : Fin r, Matrix.single (Fin.castLE hrm x) (Fin.castLE hrn x) (1 : F)
              (Fin.castLE hrm b) (Fin.castLE hrn s)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              by_cases hxb : x = b
              · subst hxb
                have h2 : Fin.castLE hrn x ≠ Fin.castLE hrn s :=
                  fun h ↦ hne ((Fin.castLE_injective hrn) h)
                simp [Matrix.single, h2]
              · have h1 : Fin.castLE hrm x ≠ Fin.castLE hrm b :=
                  fun h ↦ hxb ((Fin.castLE_injective hrm) h)
                simp [Matrix.single, h1]
          rw [hinner, mul_zero]
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      rw [← hsum, hval]; rfl
    have hspan : Submodule.span F (Set.range (slice1 T ∘ Fin.castLE hrm)) ≤ axisSpan1 T :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hfin : r ≤ axisRank1 T := by
      have hcard : r = Module.finrank F
          (Submodule.span F (Set.range (slice1 T ∘ Fin.castLE hrm))) := by
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli)
      rw [hcard]
      have : Module.Finite F (axisSpan1 T) :=
        Module.Finite.span_of_finite F (Set.finite_range (slice1 T))
      exact Submodule.finrank_mono hspan
    exact (hfin.trans (axisRank1_le_rank3 T)).trans (rank3_le_maxRank T)
/-! ### Section 4, Lemma 4 & Remark 5: The Substitution Method -/
private theorem mulVec_sub_vecMulVec_self [Field F] {w v : Fin k → F} (hvw : v ⬝ᵥ w ≠ 0) :
    (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)).mulVec w = 0 := by
  ext i; rw [sub_mulVec, one_mulVec]
  simp only [Pi.zero_apply, Pi.sub_apply, mulVec, dotProduct, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin k, w i * ((∑ x : Fin k, v x * w x)⁻¹ * v j) * w j =
      w i * (v ⬝ᵥ w)⁻¹ * (v ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, mul_assoc, inv_mul_cancel₀ hvw, mul_one, sub_self]
/-- The substitution method along axis 0: projecting out `w` along `v` decreases `rank3 T`. -/
theorem exists_rank3_add_one_le_of_contractMode0_ne_zero [Field F] {T : Tensor3 k m n F}
    {v : Fin k → F} (hv : contractMode0 v T ≠ 0) :
    ∃ w : Fin k → F, v ⬝ᵥ w ≠ 0 ∧
      rank3 (mulMode0 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) + 1 ≤ rank3 T := by
  classical
  let R := rank3 T
  obtain ⟨a, b, c, hT⟩ := (hasRank3AtMost_iff_exists_sum_outer3 T R).mp (hasRank3AtMost_rank3 T)
  have hsum : contractMode0 v T = ∑ r : Fin R, contractMode0 v (outer3 (a r) (b r) (c r)) := by
    ext j l; simp only [hT, contractMode0_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hex : ∃ r : Fin R, contractMode0 v (outer3 (a r) (b r) (c r)) ≠ 0 := by
    by_contra! hall; exact hv (hsum.trans (Finset.sum_eq_zero fun r _ ↦ hall r))
  rcases hex with ⟨r₀, hr₀⟩
  have hvw : v ⬝ᵥ a r₀ ≠ 0 := fun h0 ↦ hr₀ (by rw [contractMode0_outer3, h0]; ext; simp)
  refine ⟨a r₀, hvw, ?_⟩
  let P : Matrix (Fin k) (Fin k) F := 1 - Matrix.vecMulVec (a r₀) ((v ⬝ᵥ a r₀)⁻¹ • v)
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos r₀).ne'
  have hPT : mulMode0 P T = ∑ r : Fin R, outer3 (P.mulVec (a r)) (b r) (c r) := by
    ext i j l; simp only [hT, mulMode0_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simpa using congrFun (congrFun (congrFun (mulMode0_outer3 P (a r) (b r) (c r)) i) j) l
  have hr₀_zero : outer3 (P.mulVec (a r₀)) (b r₀) (c r₀) = (0 : Tensor3 k m n F) := by
    rw [mulVec_sub_vecMulVec_self hvw]; ext; simp
  have hR_le : HasRank3AtMost (mulMode0 P T) R' := by
    rw [hasRank3AtMost_iff_exists_sum_outer3]
    let r₀' : Fin (R' + 1) := Fin.cast hR' r₀
    let f : Fin (R' + 1) → Tensor3 k m n F :=
      fun r ↦ outer3 (P.mulVec (a (Fin.cast hR'.symm r)))
        (b (Fin.cast hR'.symm r)) (c (Fin.cast hR'.symm r))
    refine ⟨fun s ↦ P.mulVec (a (Fin.cast hR'.symm (r₀'.succAbove s))),
      fun s ↦ b (Fin.cast hR'.symm (r₀'.succAbove s)),
      fun s ↦ c (Fin.cast hR'.symm (r₀'.succAbove s)), ?_⟩
    have hcast : (∑ r : Fin R, outer3 (P.mulVec (a r)) (b r) (c r)) = ∑ r : Fin (R' + 1), f r :=
      Fintype.sum_equiv (Fin.castOrderIso hR').toEquiv _ _ fun _ ↦ rfl
    rw [hPT, hcast, Fin.sum_univ_succAbove f r₀',
      show f r₀' = 0 by simpa [f, r₀'] using hr₀_zero, zero_add]
  have hrk_le : rank3 (mulMode0 P T) ≤ R' := (rank3_le_iff _ _).mpr hR_le
  change rank3 (mulMode0 P T) + 1 ≤ R; omega
/-- The substitution method along axis 0 in subtraction form `rank3 (...) ≤ rank3 T - 1`. -/
theorem exists_rank3_sub_one_of_contractMode0_ne_zero [Field F] {T : Tensor3 k m n F}
    {v : Fin k → F} (hv : contractMode0 v T ≠ 0) :
    ∃ w : Fin k → F, v ⬝ᵥ w ≠ 0 ∧
      rank3 (mulMode0 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) ≤ rank3 T - 1 := by
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_add_one_le_of_contractMode0_ne_zero hv
  exact ⟨w, hvw, by omega⟩
/-- The substitution method along axis 1: projecting out `w` along `v` decreases `rank3 T`. -/
theorem exists_rank3_add_one_le_of_contractMode1_ne_zero [Field F] {T : Tensor3 k m n F}
    {v : Fin m → F} (hv : contractMode1 v T ≠ 0) :
    ∃ w : Fin m → F, v ⬝ᵥ w ≠ 0 ∧
      rank3 (mulMode1 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) + 1 ≤ rank3 T := by
  have hv' : contractMode0 v (swap01 T) ≠ 0 := fun h0 ↦ hv (by
    ext i l; simpa [contractMode0_apply, contractMode1_apply] using congrFun (congrFun h0 i) l)
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_add_one_le_of_contractMode0_ne_zero hv'; refine ⟨w, hvw, ?_⟩
  have hswap : mulMode0 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) (swap01 T) =
      swap01 (mulMode1 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) := rfl
  rw [hswap, rank3_swap01, rank3_swap01] at hrk; exact hrk
/-- The substitution method along axis 1 in subtraction form. -/
theorem exists_rank3_sub_one_of_contractMode1_ne_zero [Field F] {T : Tensor3 k m n F}
    {v : Fin m → F} (hv : contractMode1 v T ≠ 0) :
    ∃ w : Fin m → F, v ⬝ᵥ w ≠ 0 ∧
      rank3 (mulMode1 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) ≤ rank3 T - 1 := by
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_add_one_le_of_contractMode1_ne_zero hv
  exact ⟨w, hvw, by omega⟩
/-- The substitution method along axis 2: projecting out `w` along `v` decreases `rank3 T`. -/
theorem exists_rank3_add_one_le_of_contractMode2_ne_zero [Field F] {T : Tensor3 k m n F}
    {v : Fin n → F} (hv : contractMode2 v T ≠ 0) :
    ∃ w : Fin n → F, v ⬝ᵥ w ≠ 0 ∧
      rank3 (mulMode2 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) + 1 ≤ rank3 T := by
  have hv' : contractMode0 v (swap02 T) ≠ 0 := fun h0 ↦ hv (by
    ext i j; simpa [contractMode0_apply, contractMode2_apply] using congrFun (congrFun h0 j) i)
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_add_one_le_of_contractMode0_ne_zero hv'; refine ⟨w, hvw, ?_⟩
  have hswap : mulMode0 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) (swap02 T) =
      swap02 (mulMode2 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) := rfl
  rw [hswap, rank3_swap02, rank3_swap02] at hrk; exact hrk
/-- The substitution method along axis 2 in subtraction form. -/
theorem exists_rank3_sub_one_of_contractMode2_ne_zero [Field F] {T : Tensor3 k m n F}
    {v : Fin n → F} (hv : contractMode2 v T ≠ 0) :
    ∃ w : Fin n → F, v ⬝ᵥ w ≠ 0 ∧
      rank3 (mulMode2 (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) ≤ rank3 T - 1 := by
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_add_one_le_of_contractMode2_ne_zero hv
  exact ⟨w, hvw, by omega⟩
/-- The substitution method for general `(D + 1)`-dimensional tensors along any axis `d`. -/
theorem exists_tensorRank_sub_one_of_modeVecContract_ne_zero {D : ℕ} {s : Fin (D + 1) → ℕ}
    [Field F] (d : Fin (D + 1)) {T : Tensor (D + 1) s F} {v : Fin (s d) → F}
    (hv : modeVecContract d v T ≠ 0) :
    ∃ w : Fin (s d) → F, v ⬝ᵥ w ≠ 0 ∧
      tensorRank (modeMatrixProd d (1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)) T) ≤
        tensorRank T - 1 := by
  classical
  let R := tensorRank T
  obtain ⟨a, hT⟩ := (hasRankAtMost_iff_exists_sum_outerVec T R).mp (hasRankAtMost_tensorRank T)
  have hex : ∃ r : Fin R, v ⬝ᵥ a r d ≠ 0 := by
    by_contra! hall; apply hv; ext i
    simp only [hT, modeVecContract_apply, Finset.sum_apply, outerVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hprod : ∀ j : Fin (s d),
        v j * (∏ x : Fin (D + 1), a r x (@Fin.insertNth D (fun y ↦ Fin (s y)) d j i x)) =
          (v j * a r d j) * ∏ x : Fin D, a r (d.succAbove x) (i x) := fun j ↦ by
      rw [Fin.prod_univ_succAbove _ d, @Fin.insertNth_apply_same D (fun y ↦ Fin (s y)) d j i]
      have hrest : (∏ x : Fin D,
          a r (d.succAbove x) (@Fin.insertNth D (fun y ↦ Fin (s y)) d j i (d.succAbove x))) =
          ∏ x : Fin D, a r (d.succAbove x) (i x) :=
        Finset.prod_congr rfl fun x _ ↦ by
          rw [@Fin.insertNth_apply_succAbove D (fun y ↦ Fin (s y)) d j i x]
      rw [hrest]; ring
    simp_rw [hprod, ← Finset.sum_mul]
    change (v ⬝ᵥ a r d) * (∏ x : Fin D, a r (d.succAbove x) (i x)) = 0; rw [hall r, zero_mul]
  rcases hex with ⟨r₀, hvw⟩; refine ⟨a r₀ d, hvw, ?_⟩
  let P : Matrix (Fin (s d)) (Fin (s d)) F := 1 - Matrix.vecMulVec (a r₀ d) ((v ⬝ᵥ a r₀ d)⁻¹ • v)
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos r₀).ne'
  let a' : Fin R → (x : Fin (D + 1)) → Fin (Function.update s d (s d) x) → F :=
    fun r x j ↦ if hx : x = d then (P.mulVec (a r d)) (Fin.cast (by simp [hx]) j)
      else a r x (Fin.cast (Function.update_of_ne hx (s d) s) j)
  have hPT : modeMatrixProd d P T = ∑ r : Fin R, outerVec (a' r) := by
    ext i; simp only [hT, modeMatrixProd_apply, Finset.sum_apply, outerVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hterm : ∀ j : Fin (s d),
        P (Fin.cast (Function.update_self d (s d) s) (i d)) j *
          (∏ x : Fin (D + 1), a r x (replaceIdx d i j x)) =
        (P (Fin.cast (Function.update_self d (s d) s) (i d)) j * a r d j) *
          ∏ x : Fin D, a' r (d.succAbove x) (i (d.succAbove x)) := fun j ↦ by
      rw [Fin.prod_univ_succAbove _ d, replaceIdx_self]
      have hrest : (∏ x : Fin D, a r (d.succAbove x) (replaceIdx d i j (d.succAbove x))) =
          ∏ x : Fin D, a' r (d.succAbove x) (i (d.succAbove x)) :=
        Finset.prod_congr rfl fun x _ ↦ by
          have hne : d.succAbove x ≠ d := Fin.succAbove_ne d x
          simp [a', hne, replaceIdx_of_ne d i j hne]
      rw [hrest, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul]
    rw [Fin.prod_univ_succAbove (fun x ↦ a' r x (i x)) d]; congr 1; simp [a', mulVec, dotProduct]
  have hr₀_zero : outerVec (a' r₀) = 0 := by
    ext i; simp only [outerVec_apply, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
    simpa [a', P] using congrFun (mulVec_sub_vecMulVec_self hvw)
      (Fin.cast (Function.update_self d (s d) s) (i d))
  have hR_le : HasRankAtMost (modeMatrixProd d P T) R' := by
    rw [hasRankAtMost_iff_exists_sum_outerVec]
    let r₀' : Fin (R' + 1) := Fin.cast hR' r₀
    let f : Fin (R' + 1) → Tensor (D + 1) (Function.update s d (s d)) F :=
      fun r ↦ outerVec (a' (Fin.cast hR'.symm r))
    refine ⟨fun t ↦ a' (Fin.cast hR'.symm (r₀'.succAbove t)), ?_⟩
    have hcast : (∑ r : Fin R, outerVec (a' r)) = ∑ r : Fin (R' + 1), f r :=
      Fintype.sum_equiv (Fin.castOrderIso hR').toEquiv _ _ fun _ ↦ rfl
    rw [hPT, hcast, Fin.sum_univ_succAbove f r₀',
      show f r₀' = 0 by simpa [f, r₀'] using hr₀_zero, zero_add]
  have hrk_le : tensorRank (modeMatrixProd d P T) ≤ R' := (tensorRank_le_iff _ _).mpr hR_le
  change tensorRank (modeMatrixProd d P T) ≤ R - 1; omega
/-- Full-row-rank matrix reformulation of the substitution method along axis 0. -/
theorem exists_fullRowRank_notMem_rowSpan_rank3_le [Field F] {T : Tensor3 k m n F}
    {v : Fin k → F} (hv : contractMode0 v T ≠ 0) :
    ∃ M : Matrix (Fin (k - 1)) (Fin k) F,
      M.rank = k - 1 ∧ v ∉ Submodule.span F (Set.range M) ∧ rank3 (mulMode0 M T) ≤ rank3 T - 1 := by
  classical
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_sub_one_of_contractMode0_ne_zero hv
  have hv_ne : ∃ i₀ : Fin k, v i₀ ≠ 0 := by
    by_contra! hall; exact hvw (by simp [dotProduct, hall])
  rcases hv_ne with ⟨i₀, hvi₀⟩
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  let P : Matrix (Fin k) (Fin k) F := 1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)
  let i₀' : Fin (k' + 1) := Fin.cast hk' i₀
  let idx : Fin (k - 1) → Fin k := fun r ↦ Fin.cast hk'.symm (i₀'.succAbove (Fin.cast (by omega) r))
  let D : Matrix (Fin (k - 1)) (Fin k) F := Matrix.of fun r j ↦ if j = idx r then 1 else 0
  let M : Matrix (Fin (k - 1)) (Fin k) F := D * P
  have hM_row : ∀ r : Fin (k - 1), M r = P (idx r) := fun r ↦ by
    ext j; simp [M, D, Matrix.mul_apply]
  refine ⟨M, ?_, ?_, ?_⟩
  · have hli : LinearIndependent F (fun r ↦ M r) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hidx_inj : Function.Injective idx := fun r₁ r₂ h ↦
        (Fin.cast_injective (by omega))
          (Fin.succAbove_right_injective ((Fin.cast_injective hk'.symm) h))
      have hidx_ne : ∀ r, idx r ≠ i₀ := fun r h ↦
        Fin.succAbove_ne i₀' _ (Fin.cast_injective hk'.symm (by simpa [idx, i₀'] using h))
      let lam : F := (∑ r : Fin (k - 1), g r * w (idx r)) * (v ⬝ᵥ w)⁻¹
      have hM_entry : ∀ (r : Fin (k - 1)) (j : Fin k),
          M r j = (if idx r = j then 1 else 0) - w (idx r) * ((v ⬝ᵥ w)⁻¹ * v j) :=
        fun r j ↦ by rw [congrFun (hM_row r) j]; rfl
      have hcol : ∀ j : Fin k,
          (∑ r : Fin (k - 1), g r * (if idx r = j then 1 else 0)) - lam * v j = 0 := by
        intro j; have hj := congrFun hg j
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, hM_entry, smul_eq_mul,
          mul_sub, Finset.sum_sub_distrib] at hj
        refine Eq.trans ?_ hj; dsimp only [lam]; rw [Finset.sum_mul, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlam : lam = 0 := by
        have hi₀ := hcol i₀
        have hsum0 : (∑ r : Fin (k - 1), g r * (if idx r = i₀ then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [hidx_ne r]
        rw [hsum0, zero_sub, neg_eq_zero, mul_eq_zero] at hi₀; exact hi₀.resolve_right hvi₀
      intro s; have hs := hcol (idx s); rw [hlam, zero_mul, sub_zero, Finset.sum_eq_single s] at hs
      · simpa using hs
      · intro r _ hne; have h : idx r ≠ idx s := fun h ↦ hne (hidx_inj h); simp [h]
      · intro hs'; exact (hs' (Finset.mem_univ s)).elim
    rw [Matrix.rank_eq_finrank_span_row]
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
    rw [Fintype.card_fin] at hcard; exact hcard.symm
  · intro hv_mem
    have horth : ∀ u ∈ Submodule.span F (Set.range M), u ⬝ᵥ w = 0 := fun u hu ↦
      Submodule.span_induction
        (by rintro _ ⟨r, rfl⟩; rw [hM_row r]
            simpa [P, mulVec, dotProduct, mul_comm] using
              congrFun (mulVec_sub_vecMulVec_self hvw) (idx r))
        (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [smul_dotProduct, hx, smul_zero]) hu
    exact hvw (horth v hv_mem)
  · rw [show mulMode0 M T = mulMode0 D (mulMode0 P T) by rw [mulMode0_mulMode0]]
    exact (rank3_mulMode0_le D (mulMode0 P T)).trans hrk
/-! ### 1-Hot Slice Elimination Corollaries along Axes 0, 1, and 2 -/
/-- Subbing out a nonzero slice `i₀` along axis 0 decreases `rank3 T` by at least `1`. -/
theorem exists_delete_slice0_rank3_add_one_le [Field F] {T : Tensor3 (k + 1) m n F}
    (i₀ : Fin (k + 1)) (hi₀ : T i₀ ≠ 0) :
    ∃ c : Fin k → F, rank3 (fun i : Fin k ↦ T (i₀.succAbove i) - c i • T i₀) + 1 ≤ rank3 T := by
  classical
  let v : Fin (k + 1) → F := Pi.single i₀ 1
  have hv : contractMode0 v T ≠ 0 := by
    rwa [show contractMode0 v T = T i₀ by ext j l; simp [contractMode0_apply, v, Pi.single_apply]]
  obtain ⟨w, hvw, hrk⟩ := exists_rank3_add_one_le_of_contractMode0_ne_zero hv
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) F := 1 - Matrix.vecMulVec w ((v ⬝ᵥ w)⁻¹ • v)
  let D : Matrix (Fin k) (Fin (k + 1)) F :=
    Matrix.of fun i i' ↦ if i' = i₀.succAbove i then 1 else 0
  refine ⟨fun i ↦ w (i₀.succAbove i) * (v ⬝ᵥ w)⁻¹, ?_⟩
  have hDP : mulMode0 D (mulMode0 P T) =
      (fun i : Fin k ↦ T (i₀.succAbove i) - (w (i₀.succAbove i) * (v ⬝ᵥ w)⁻¹) • T i₀) := by
    ext i j l; rw [mulMode0_apply, Finset.sum_eq_single (i₀.succAbove i)]
    · rw [mulMode0_apply, show D i (i₀.succAbove i) = 1 by simp [D], one_mul]
      have hP : ∀ x : Fin (k + 1), P (i₀.succAbove i) x =
          (if i₀.succAbove i = x then 1 else 0) -
            w (i₀.succAbove i) * ((v ⬝ᵥ w)⁻¹ * (if x = i₀ then 1 else 0)) := fun x ↦ by
        change (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (i₀.succAbove i) x -
          w (i₀.succAbove i) * ((v ⬝ᵥ w)⁻¹ * v x) = _
        simp [Matrix.one_apply, v, Pi.single_apply]
      simp_rw [hP, sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ x : Fin (k + 1),
          (if i₀.succAbove i = x then 1 else 0) * T x j l) = T (i₀.succAbove i) j l := by
        rw [Finset.sum_eq_single (i₀.succAbove i)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : (∑ x : Fin (k + 1),
          w (i₀.succAbove i) * ((v ⬝ᵥ w)⁻¹ * (if x = i₀ then 1 else 0)) * T x j l) =
          w (i₀.succAbove i) * (v ⬝ᵥ w)⁻¹ * T i₀ j l := by
        rw [Finset.sum_eq_single i₀]
        · simp [mul_assoc]
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]; rfl
    · intro b _ hne; simp [D, hne]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [← hDP]; exact Nat.add_le_add_right (rank3_mulMode0_le D (mulMode0 P T)) 1 |>.trans hrk
/-- Subbing out a nonzero slice `j₀` along axis 1 decreases `rank3 T` by at least `1`. -/
theorem exists_delete_slice1_rank3_add_one_le [Field F] {T : Tensor3 k (m + 1) n F}
    (j₀ : Fin (m + 1)) (hj₀ : slice1 T j₀ ≠ 0) :
    ∃ c : Fin m → F,
      rank3 (fun i ↦ Matrix.of fun (j : Fin m) l ↦ T i (j₀.succAbove j) l - c j * T i j₀ l) + 1 ≤
        rank3 T := by
  obtain ⟨c, hrk⟩ := exists_delete_slice0_rank3_add_one_le (T := swap01 T) j₀ hj₀; refine ⟨c, ?_⟩
  let T' : Tensor3 k m n F :=
    fun i ↦ Matrix.of fun (j : Fin m) l ↦ T i (j₀.succAbove j) l - c j * T i j₀ l
  have hswap : (fun j : Fin m ↦ swap01 T (j₀.succAbove j) - c j • swap01 T j₀) = swap01 T' := rfl
  rw [hswap, rank3_swap01, rank3_swap01] at hrk; exact hrk
/-- Subbing out a nonzero slice `l₀` along axis 2 decreases `rank3 T` by at least `1`. -/
theorem exists_delete_slice2_rank3_add_one_le [Field F] {T : Tensor3 k m (n + 1) F}
    (l₀ : Fin (n + 1)) (hl₀ : slice2 T l₀ ≠ 0) :
    ∃ c : Fin n → F,
      rank3 (fun i ↦ Matrix.of fun j (l : Fin n) ↦ T i j (l₀.succAbove l) - c l * T i j l₀) + 1 ≤
        rank3 T := by
  have hl₀' : swap02 T l₀ ≠ 0 := fun h0 ↦ hl₀ (by ext i j; exact congrFun (congrFun h0 j) i)
  obtain ⟨c, hrk⟩ := exists_delete_slice0_rank3_add_one_le l₀ hl₀'; refine ⟨c, ?_⟩
  let T' : Tensor3 k m n F :=
    fun i ↦ Matrix.of fun j (l : Fin n) ↦ T i j (l₀.succAbove l) - c l * T i j l₀
  have hswap : (fun l : Fin n ↦ swap02 T (l₀.succAbove l) - c l • swap02 T l₀) = swap02 T' := rfl
  rw [hswap, rank3_swap02, rank3_swap02] at hrk; exact hrk
/-- Subbing out a nonzero slice `i₀` along axis 0 preserves entries where `T i₀ j l = 0`. -/
theorem exists_delete_slice_eq_on_of_ne_zero [Field F] {T : Tensor3 (k + 1) m n F}
    (i₀ : Fin (k + 1)) {j₀ : Fin m} {l₀ : Fin n} (h : T i₀ j₀ l₀ ≠ 0) :
    ∃ T' : Tensor3 k m n F, rank3 T' + 1 ≤ rank3 T ∧
      ∀ i j l, T i₀ j l = 0 → T' i j l = T (i₀.succAbove i) j l := by
  obtain ⟨c, hrk⟩ := exists_delete_slice0_rank3_add_one_le (T := T) i₀
    (fun h0 ↦ h (by rw [h0]; rfl))
  exact ⟨fun i ↦ T (i₀.succAbove i) - c i • T i₀, hrk, fun _ _ _ h0 ↦ by simp [h0]⟩
/-- Subbing out a nonzero row `j₀` along axis 1 preserves entries where `T i j₀ l = 0`. -/
theorem exists_delete_row_eq_on_of_ne_zero [Field F] {T : Tensor3 k (m + 1) n F}
    (j₀ : Fin (m + 1)) {i₀ : Fin k} {l₀ : Fin n} (h : T i₀ j₀ l₀ ≠ 0) :
    ∃ T' : Tensor3 k m n F, rank3 T' + 1 ≤ rank3 T ∧
      ∀ i j l, T i j₀ l = 0 → T' i j l = T i (j₀.succAbove j) l := by
  obtain ⟨c, hrk⟩ := exists_delete_slice1_rank3_add_one_le j₀
    (fun h0 ↦ h (congrFun (congrFun h0 i₀) l₀))
  exact ⟨fun i ↦ Matrix.of fun j l ↦ T i (j₀.succAbove j) l - c j * T i j₀ l, hrk,
    fun _ _ _ h0 ↦ by simp [h0]⟩
/-- Subbing out a nonzero column `l₀` along axis 2 preserves entries where `T i j l₀ = 0`. -/
theorem exists_delete_col_eq_on_of_ne_zero [Field F] {T : Tensor3 k m (n + 1) F}
    (l₀ : Fin (n + 1)) {i₀ : Fin k} {j₀ : Fin m} (h : T i₀ j₀ l₀ ≠ 0) :
    ∃ T' : Tensor3 k m n F, rank3 T' + 1 ≤ rank3 T ∧
      ∀ i j l, T i j l₀ = 0 → T' i j l = T i j (l₀.succAbove l) := by
  obtain ⟨c, hrk⟩ := exists_delete_slice2_rank3_add_one_le l₀
    (fun h0 ↦ h (congrFun (congrFun h0 i₀) j₀))
  exact ⟨fun i ↦ Matrix.of fun j l ↦ T i j (l₀.succAbove l) - c l * T i j l₀, hrk,
    fun _ _ _ h0 ↦ by simp [h0]⟩
private theorem two_le_rank3_of_antidiag_slice [Field F] {T : Tensor3 k 2 2 F} (i₀ : Fin k)
    (h10 : T i₀ 1 0 ≠ 0) (h11 : T i₀ 1 1 = 0) (h01 : T i₀ 0 1 ≠ 0) : 2 ≤ rank3 T := by
  obtain ⟨T₁, hrk₁, heq₁⟩ := exists_delete_row_eq_on_of_ne_zero (T := T) 1 h10
  have hT₁ : T₁ i₀ 0 1 ≠ 0 := (heq₁ i₀ 0 1 h11).symm ▸ h01
  have hrk₂ := Nat.pos_of_ne_zero ((rank3_eq_zero_iff T₁).not.mpr fun h0 ↦ hT₁ (by rw [h0]; rfl))
  omega
/-! ### Section 4, Example 6: The $2 \times 2 \times 2$ Tensor of Rank 3 -/
/-- The $2 \times 2 \times 2$ tensor with slices `!![0, 1; 1, 0]` and `!![1, 0; 0, 0]`. -/
def example222 (F : Type*) [Zero F] [One F] : Tensor3 2 2 2 F := ![!![0, 1; 1, 0], !![1, 0; 0, 0]]
/-- The $2 \times 2 \times 2$ tensor `example222 F` has rank `3` over any field `F`. -/
theorem rank3_example222 (F : Type*) [Field F] : rank3 (example222 F) = 3 := by
  apply le_antisymm
  · rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
    refine ⟨![![1, 0], ![1, 0], ![0, 1]], ![![0, 1], ![1, 0], ![1, 0]],
      ![![1, 0], ![0, 1], ![1, 0]], ?_⟩
    ext i j l; rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [example222, outer3]
  · obtain ⟨T₁, hrk₁, heq₁⟩ :=
      exists_delete_slice_eq_on_of_ne_zero (T := example222 F) 1 (j₀ := 0) (l₀ := 0) one_ne_zero
    have h2 : 2 ≤ rank3 T₁ := two_le_rank3_of_antidiag_slice 0
      ((heq₁ 0 1 0 rfl).symm ▸ one_ne_zero) (heq₁ 0 1 1 rfl) ((heq₁ 0 0 1 rfl).symm ▸ one_ne_zero)
    omega
/-! ### Section 4, Lemma 7: Lower Bound via 1-Hot Expansion -/
private theorem rank3_add_le_of_oneHot_ext [Field F] {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (k : ℕ) (T : Tensor3 k m n F) :
    ∀ (p : ℕ) (pts : Fin p → Fin m' × Fin n') (_hinj : Function.Injective pts)
      (_hout : ∀ r : Fin p, ¬ ((pts r).1.1 < m ∧ (pts r).2.1 < n)) (S : Tensor3 (k + p) m' n' F)
      (_hS_base : ∀ (i : Fin k) (j : Fin m) (l : Fin n),
        S (Fin.castAdd p i) (Fin.castLE hm j) (Fin.castLE hn l) = T i j l)
      (_hS_zero_box : ∀ (r : Fin p) (j : Fin m) (l : Fin n),
        S (Fin.natAdd k r) (Fin.castLE hm j) (Fin.castLE hn l) = 0)
      (_hS_zero_pts : ∀ (r s : Fin p), s.1 < r.1 → S (Fin.natAdd k r) (pts s).1 (pts s).2 = 0)
      (_hS_one : ∀ r : Fin p, S (Fin.natAdd k r) (pts r).1 (pts r).2 ≠ 0),
      rank3 T + p ≤ rank3 S
  | 0, _, _, _, S, hS_base, _, _, _ => by
    let D₁ : Matrix (Fin m) (Fin m') F := Matrix.of fun j j' ↦ if j' = Fin.castLE hm j then 1 else 0
    let D₂ : Matrix (Fin n) (Fin n') F := Matrix.of fun l l' ↦ if l' = Fin.castLE hn l then 1 else 0
    let S₀ : Tensor3 k m' n' F := prefix3 k (by omega) S
    have htrunc : mulMode1 D₁ (mulMode2 D₂ S₀) = T := by
      ext i j l; rw [mulMode1_apply, Finset.sum_eq_single (Fin.castLE hm j)]
      · rw [mulMode2_apply, Finset.sum_eq_single (Fin.castLE hn l)]
        · have hS0 : S₀ i (Fin.castLE hm j) (Fin.castLE hn l) = T i j l := hS_base i j l
          simp [D₁, D₂, hS0]
        · intro b _ hne; simp [D₂, hne]
        · intro hl; exact (hl (Finset.mem_univ _)).elim
      · intro b _ hne; simp [D₁, hne]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    have hrk : rank3 T ≤ rank3 S := by
      rw [← htrunc]; exact (rank3_mulMode1_le D₁ (mulMode2 D₂ S₀)).trans
        ((rank3_mulMode2_le D₂ S₀).trans (rank3_prefix3_le k (by omega) S))
    omega
  | p + 1, pts, hinj, hout, S, hS_base, hS_zero_box, hS_zero_pts, hS_one => by
    let lastIdx : Fin ((k + p) + 1) := Fin.last (k + p)
    have hlast_eq : lastIdx = Fin.natAdd k (Fin.last p) := by ext; simp [lastIdx]
    have hlast_ne : S lastIdx (pts (Fin.last p)).1 (pts (Fin.last p)).2 ≠ 0 := by
      rw [hlast_eq]; exact hS_one (Fin.last p)
    obtain ⟨S', hrkS', heqS'⟩ := exists_delete_slice_eq_on_of_ne_zero lastIdx hlast_ne
    have hsucc : ∀ x : Fin (k + p), lastIdx.succAbove x = x.castSucc :=
      fun x ↦ congrFun Fin.succAbove_last x
    have hih := rank3_add_le_of_oneHot_ext hm hn k T p (pts ∘ Fin.castSucc)
      (hinj.comp (Fin.castSucc_injective p)) (fun r ↦ hout r.castSucc) S'
      (fun i j l ↦ by
        rw [heqS', hsucc]; · exact hS_base i j l
        · rw [hlast_eq]; exact hS_zero_box (Fin.last p) j l)
      (fun r j l ↦ by
        rw [heqS', hsucc]; · exact hS_zero_box r.castSucc j l
        · rw [hlast_eq]; exact hS_zero_box (Fin.last p) j l)
      (fun r s hsr ↦ by
        rw [heqS', hsucc]; · exact hS_zero_pts r.castSucc s.castSucc hsr
        · rw [hlast_eq]; exact hS_zero_pts (Fin.last p) s.castSucc (Nat.lt_trans hsr r.2))
      (fun r ↦ by
        rw [heqS', hsucc]; · exact hS_one r.castSucc
        · rw [hlast_eq]; exact hS_zero_pts (Fin.last p) r.castSucc r.2)
    omega
/-- The 1-hot expansion lower bound for `maxRank F (k + p) m' n'`. -/
theorem maxRank_add_ge_of_le_sub (F : Type*) [Field F] {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (k : ℕ) {p : ℕ} (hp : p ≤ m' * n' - m * n) :
    maxRank F k m n + p ≤ maxRank F (k + p) m' n' := by
  classical
  obtain ⟨T, hT⟩ := exists_rank3_eq_maxRank F k m n
  let box : Finset (Fin m' × Fin n') :=
    Finset.univ.filter fun q : Fin m' × Fin n' ↦ q.1.1 < m ∧ q.2.1 < n
  let compl : Finset (Fin m' × Fin n') :=
    Finset.univ.filter fun q : Fin m' × Fin n' ↦ ¬ (q.1.1 < m ∧ q.2.1 < n)
  have hdisj : Disjoint box compl := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : box ∪ compl = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, box, compl]
    tauto
  have hcard_box : box.card ≤ m * n := by
    let f : Fin m × Fin n → Fin m' × Fin n' := fun q ↦ (Fin.castLE hm q.1, Fin.castLE hn q.2)
    have hsub : box ⊆ Finset.univ.image f := fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, box] at hq
      exact Finset.mem_image.mpr ⟨(⟨q.1.1, hq.1⟩, ⟨q.2.1, hq.2⟩), Finset.mem_univ _, by ext <;> rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hcard_compl : p ≤ compl.card := by
    have htot : box.card + compl.card = m' * n' := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    omega
  let e : Fin compl.card ≃ compl := compl.equivFin.symm
  let pts : Fin p → Fin m' × Fin n' := fun r ↦ (e (Fin.castLE hcard_compl r)).1
  have hinj : Function.Injective pts := fun r₁ r₂ h ↦
    Fin.castLE_injective hcard_compl (e.injective (Subtype.ext h))
  have hout : ∀ r : Fin p, ¬ ((pts r).1.1 < m ∧ (pts r).2.1 < n) := fun r ↦ by
    simpa [compl] using (e (Fin.castLE hcard_compl r)).2
  let S : Tensor3 (k + p) m' n' F := fun i j l ↦
    if hi : i.1 < k then
      if hj : j.1 < m then if hl : l.1 < n then T ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ else 0 else 0
    else if (j, l) = pts ⟨i.1 - k, by omega⟩ then 1 else 0
  have hrk := rank3_add_le_of_oneHot_ext hm hn k T p pts hinj hout S
    (fun i j l ↦ by simp [S, i.2, j.2, l.2])
    (fun r j l ↦ by
      have hne : (Fin.castLE hm j, Fin.castLE hn l) ≠ pts r := fun h ↦ hout r (h ▸ ⟨j.2, l.2⟩)
      simp [S, show ¬ (k + r.1 < k) by omega, hne])
    (fun r s hsr ↦ by
      have hne : pts s ≠ pts r := fun h ↦ (ne_of_lt hsr) (congrArg Fin.val (hinj h))
      simp [S, show ¬ (k + r.1 < k) by omega, hne])
    (fun r ↦ by simp [S, show ¬ (k + r.1 < k) by omega])
  rw [← hT]; exact hrk.trans (rank3_le_maxRank S)
/-! ### Section 4, Lemma 8: $\mathcal{R}_{\mathbb{F}}(m n - 1, m, n) = m n - 1$ -/
/-- For $m, n \ge 1$, $\mathcal{R}_{\mathbb{F}}(m n - 1, m, n) = m n - 1$ over any field. -/
theorem maxRank_mul_sub_one (F : Type*) [Field F] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    maxRank F (m * n - 1) m n = m * n - 1 := by
  have hmn : 1 ≤ m * n := Nat.mul_le_mul hm hn
  apply le_antisymm
  · rw [maxRank_le_iff]; intro T
    classical
    let L : Matrix (Fin m) (Fin n) F →ₗ[F] (Fin (m * n - 1) → F) :=
      { toFun := fun M s ↦ ∑ i : Fin m, ∑ j : Fin n, T s i j * M i j
        map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_left_comm] }
    have hlt : Module.finrank F (Fin (m * n - 1) → F) <
        Module.finrank F (Matrix (Fin m) (Fin n) F) := by
      simp only [Module.finrank_fin_fun, Module.finrank_matrix, Module.finrank_self,
        Fintype.card_fin, mul_one]; omega
    have hker : ∃ M : Matrix (Fin m) (Fin n) F, M ≠ 0 ∧ L M = 0 := by
      by_contra! hall
      have hinj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro M hM; by_contra hne; exact hall M hne hM
      exact not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
    rcases hker with ⟨M₀, hM₀_ne, hLM₀⟩
    have hex_entry : ∃ i₀ j₀, M₀ i₀ j₀ ≠ 0 := by
      by_contra! hall; exact hM₀_ne (Matrix.ext hall)
    rcases hex_entry with ⟨i₀, j₀, hM₀_ij⟩
    let M : Matrix (Fin m) (Fin n) F := (M₀ i₀ j₀)⁻¹ • M₀
    have hM : M i₀ j₀ = 1 := inv_mul_cancel₀ hM₀_ij
    have hLM : ∀ s : Fin (m * n - 1), ∑ i : Fin m, ∑ j : Fin n, T s i j * M i j = 0 := fun s ↦ by
      change L M s = 0
      rw [show L M = 0 by change L ((M₀ i₀ j₀)⁻¹ • M₀) = 0; rw [L.map_smul, hLM₀, smul_zero]]; rfl
    let Sset : Finset (Fin m × Fin n) := Finset.univ.erase (i₀, j₀)
    let Iset : Finset (Fin m) := Finset.univ.erase i₀
    let Jset : Finset (Fin n) := Finset.univ.erase j₀
    have hcard : Sset.card = m * n - 1 := by simp [Sset, Finset.card_erase_of_mem]
    let e : Fin (m * n - 1) ≃ Sset := (Sset.equivFin.trans (Fin.castOrderIso hcard).toEquiv).symm
    let α : Fin m → F := fun i ↦ 1 - M i j₀
    let β : Fin m → Fin n → F := fun i j ↦ M i j₀ * M i₀ j - M i j - M i₀ j
    let b : Fin m × Fin n → Fin m → F := fun p ↦
      if p.1 = i₀ then Pi.single i₀ 1
      else if p.2 = j₀ then Pi.single p.1 1 - M p.1 j₀ • Pi.single i₀ 1
      else Pi.single p.1 1 + α p.1 • Pi.single i₀ 1
    let c : Fin m × Fin n → Fin n → F := fun p ↦
      if p.1 = i₀ then Pi.single p.2 1 - M i₀ p.2 • Pi.single j₀ 1
      else if p.2 = j₀ then Pi.single j₀ 1
      else Pi.single p.2 1 + β p.1 p.2 • Pi.single j₀ 1
    let coeff : Matrix (Fin m) (Fin n) F → Fin m × Fin n → F := fun A p ↦
      if p.1 = i₀ then if p.2 = j₀ then 0 else A i₀ p.2 - ∑ i ∈ Iset, A i p.2 * α i
      else if p.2 = j₀ then A p.1 j₀ - ∑ j ∈ Jset, A p.1 j * β p.1 j
      else A p.1 p.2
    let B : Fin m × Fin n → Matrix (Fin m) (Fin n) F := fun p ↦ Matrix.vecMulVec (b p) (c p)
    let E : Fin m → Fin n → Matrix (Fin m) (Fin n) F :=
      fun i j ↦ Matrix.single i j 1 - M i j • Matrix.single i₀ j₀ 1
    have hB_row : ∀ j ≠ j₀, B (i₀, j) = E i₀ j := fun j hj ↦ by
      ext u v; simp only [B, E, b, c, ↓reduceIte, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.single, Pi.single_apply]
      rcases eq_or_ne u i₀ with rfl | hu
      · rcases eq_or_ne v j with rfl | hv
        · simp [hj, Ne.symm hj]
        · rcases eq_or_ne v j₀ with rfl | hv0
          · simp [hv, Ne.symm hv]
          · simp [hv, Ne.symm hv, hv0, Ne.symm hv0]
      · simp [hu, Ne.symm hu]
    have hB_col : ∀ i ≠ i₀, B (i, j₀) = E i j₀ := fun i hi ↦ by
      ext u v; simp only [B, E, b, c, hi, ↓reduceIte, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.single, Pi.single_apply]
      rcases eq_or_ne v j₀ with rfl | hv
      · rcases eq_or_ne u i with rfl | hu
        · simp [hi, Ne.symm hi]
        · rcases eq_or_ne u i₀ with rfl | hu0
          · simp [hu, Ne.symm hu]
          · simp [hu, Ne.symm hu, hu0, Ne.symm hu0]
      · simp [hv, Ne.symm hv]
    have hB_gen : ∀ i ≠ i₀, ∀ j ≠ j₀,
        B (i, j) - β i j • B (i, j₀) - α i • B (i₀, j) = E i j := fun i hi j hj ↦ by
      rw [hB_col i hi, hB_row j hj]; ext u v
      simp only [B, E, b, c, hi, hj, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
        vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.single, Pi.single_apply]
      rcases eq_or_ne u i with rfl | hui
      · rcases eq_or_ne v j with rfl | hvj
        · simp [hi, Ne.symm hi, hj, Ne.symm hj]
        · rcases eq_or_ne v j₀ with rfl | hv0
          · simp [hi, Ne.symm hi, hj, Ne.symm hj]
          · simp [hi, Ne.symm hi, hvj, Ne.symm hvj, hv0, Ne.symm hv0]
      · rcases eq_or_ne u i₀ with rfl | hu0
        · rcases eq_or_ne v j with rfl | hvj
          · simp [hui, Ne.symm hui, hj, Ne.symm hj]
          · rcases eq_or_ne v j₀ with rfl | hv0
            · simp [hui, Ne.symm hui, hvj, Ne.symm hvj, α, β]; ring
            · simp [hui, Ne.symm hui, hvj, Ne.symm hvj, hv0, Ne.symm hv0]
        · simp [hui, Ne.symm hui, hu0, Ne.symm hu0]
    have hdecomp : ∀ s : Fin (m * n - 1), T s = ∑ p ∈ Sset, coeff (T s) p • B p := fun s ↦ by
      let A := T s
      have hA_sumE : A = ∑ p ∈ Sset, A p.1 p.2 • E p.1 p.2 := by
        ext u v; simp only [Matrix.sum_apply, Matrix.smul_apply, E, Matrix.sub_apply,
          Matrix.single, smul_eq_mul]
        rcases eq_or_ne (u, v) (i₀, j₀) with huv | huv
        · cases huv
          have hsum_zero : (∑ x ∈ Sset, A x.1 x.2 * M x.1 x.2) + A i₀ j₀ * M i₀ j₀ = 0 := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ (i₀, j₀))]
            simpa [Fintype.sum_prod_type] using hLM s
          rw [hM, mul_one] at hsum_zero
          rw [eq_neg_of_add_eq_zero_right hsum_zero, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_ne : ¬ (p.1 = i₀ ∧ p.2 = j₀) :=
            fun ⟨h1, h2⟩ ↦ (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
          simp [hp_ne]
        · rw [Finset.sum_eq_single (u, v)]
          · have hne : ¬ (i₀ = u ∧ j₀ = v) := fun ⟨h1, h2⟩ ↦ huv (Prod.ext h1.symm h2.symm)
            simp [hne]
          · intro p _ hpne
            have hpuv : ¬ (p.1 = u ∧ p.2 = v) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1 h2)
            have hne : ¬ (i₀ = u ∧ j₀ = v) := fun ⟨h1, h2⟩ ↦ huv (Prod.ext h1.symm h2.symm)
            simp [hpuv, hne]
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)).elim
      have hsplit : ∀ (f : Fin m × Fin n → Matrix (Fin m) (Fin n) F),
          (∑ p ∈ Sset, f p) = (∑ j ∈ Jset, f (i₀, j)) + (∑ i ∈ Iset, f (i, j₀)) +
            (∑ i ∈ Iset, ∑ j ∈ Jset, f (i, j)) := fun f ↦ by
        have h1 := (Finset.add_sum_erase _ f (Finset.mem_univ (i₀, j₀))).symm
        have h2 : (∑ p : Fin m × Fin n, f p) = f (i₀, j₀) + ((∑ j ∈ Jset, f (i₀, j)) +
            (∑ i ∈ Iset, f (i, j₀)) + (∑ i ∈ Iset, ∑ j ∈ Jset, f (i, j))) := by
          rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have h3 : (∑ x ∈ Iset, ∑ y : Fin n, f (x, y)) =
              (∑ x ∈ Iset, f (x, j₀)) + (∑ x ∈ Iset, ∑ y ∈ Jset, f (x, y)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
              (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
          dsimp [Iset, Jset] at h3 ⊢; rw [h3]; abel
        exact add_left_cancel (h1.symm.trans h2)
      refine hA_sumE.trans ?_
      rw [hsplit (fun p ↦ A p.1 p.2 • E p.1 p.2), hsplit (fun p ↦ coeff A p • B p)]
      have hrow_eq : (∑ j ∈ Jset, A i₀ j • E i₀ j) = ∑ j ∈ Jset, A i₀ j • B (i₀, j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hB_row j (Finset.mem_erase.mp hj).1]
      have hcol_eq : (∑ i ∈ Iset, A i j₀ • E i j₀) = ∑ i ∈ Iset, A i j₀ • B (i, j₀) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hB_col i (Finset.mem_erase.mp hi).1]
      have hgen_eq : (∑ i ∈ Iset, ∑ j ∈ Jset, A i j • E i j) =
          (∑ i ∈ Iset, ∑ j ∈ Jset, A i j • B (i, j)) -
          (∑ i ∈ Iset, (∑ j ∈ Jset, A i j * β i j) • B (i, j₀)) -
          (∑ j ∈ Jset, (∑ i ∈ Iset, A i j * α i) • B (i₀, j)) := by
        have hinner : (∑ i ∈ Iset, ∑ j ∈ Jset, A i j • E i j) =
            (∑ i ∈ Iset, ∑ j ∈ Jset, A i j • B (i, j)) -
            (∑ i ∈ Iset, ∑ j ∈ Jset, (A i j * β i j) • B (i, j₀)) -
            (∑ i ∈ Iset, ∑ j ∈ Jset, (A i j * α i) • B (i₀, j)) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
            rw [← hB_gen i (Finset.mem_erase.mp hi).1 j (Finset.mem_erase.mp hj).1,
              smul_sub, smul_sub, smul_smul, smul_smul]
        rw [hinner]; congr 1
        · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_smul]
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_smul]
      have hcoeff_row : (∑ j ∈ Jset, coeff A (i₀, j) • B (i₀, j)) =
          (∑ j ∈ Jset, A i₀ j • B (i₀, j)) -
          (∑ j ∈ Jset, (∑ i ∈ Iset, A i j * α i) • B (i₀, j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [coeff, (Finset.mem_erase.mp hj).1, sub_smul]
      have hcoeff_col : (∑ i ∈ Iset, coeff A (i, j₀) • B (i, j₀)) =
          (∑ i ∈ Iset, A i j₀ • B (i, j₀)) -
          (∑ i ∈ Iset, (∑ j ∈ Jset, A i j * β i j) • B (i, j₀)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [coeff, (Finset.mem_erase.mp hi).1, sub_smul]
      have hcoeff_gen : (∑ i ∈ Iset, ∑ j ∈ Jset, coeff A (i, j) • B (i, j)) =
          ∑ i ∈ Iset, ∑ j ∈ Jset, A i j • B (i, j) :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
          simp [coeff, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1]
      rw [hrow_eq, hcol_eq, hgen_eq, hcoeff_row, hcoeff_col, hcoeff_gen]; abel
    rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
    refine ⟨fun r s ↦ coeff (T s) (e r).1, fun r ↦ b (e r).1, fun r ↦ c (e r).1, ?_⟩
    ext s j l; rw [congrFun (congrFun (hdecomp s) j) l]
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, B, vecMulVec_apply,
      outer3_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort Sset]; exact (Fintype.sum_equiv e _ _ fun _ ↦ mul_assoc _ _ _).symm
  · simpa using maxRank_add_ge_of_le_sub F (Nat.zero_le m) (Nat.zero_le n) 0
      (p := m * n - 1) (by omega)
/-! ### Section 4, Line 493 & Lemma 9: The $3 \times 3 \times 2$ Tensor of Rank 5 and
$\mathcal{R}_{\mathbb{F}_2}(m n - 3, m, n) = m n - 1$ -/
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
/-- The $3 \times 3 \times 2$ tensor of rank $5$ over $\mathbb{F}_2$. -/
def tensor332 : Tensor3 3 3 2 (ZMod 2) :=
  ![!![0, 0; 0, 1; 1, 0], !![0, 1; 1, 0; 0, 0], !![1, 0; 0, 0; 1, 1]]
private theorem not_isRankOne_contractMode0_tensor332 :
    ∀ u : Fin 3 → ZMod 2, u ≠ 0 → ∀ (b : Fin 3 → ZMod 2) (c : Fin 2 → ZMod 2),
      contractMode0 u tensor332 ≠ Matrix.vecMulVec b c := by decide
private theorem exists_orth_two_zmod2 (v₁ v₂ : Fin 3 → ZMod 2) :
    ∃ u : Fin 3 → ZMod 2, u ≠ 0 ∧ u ⬝ᵥ v₁ = 0 ∧ u ⬝ᵥ v₂ = 0 := by revert v₁ v₂; decide
private theorem exists_compl_two_fin4 (r₁ r₂ : Fin 4) (hne : r₁ ≠ r₂) :
    ∃ s₁ s₂ : Fin 4, ∀ r : Fin 4, r ≠ r₁ → r ≠ r₂ → r = s₁ ∨ r = s₂ := by revert r₁ r₂ hne; decide
/-- The $3 \times 3 \times 2$ tensor `tensor332` has rank `5` over $\mathbb{F}_2$. -/
theorem rank3_tensor332 : rank3 tensor332 = 5 := by
  apply le_antisymm
  · have hle := rank3_le_maxRank tensor332
    have hmono := maxRank_mono_left (ZMod 2) (k := 3) (k' := 3 * 2 - 1) (by omega) 3 2
    have hmax := maxRank_mul_sub_one (ZMod 2) (m := 3) (n := 2) (by omega) (by omega)
    omega
  · by_contra! hlt
    have hle4 : HasRank3AtMost tensor332 4 := (rank3_le_iff _ _).mp (by omega)
    obtain ⟨a, b, c, hT⟩ := (hasRank3AtMost_iff_exists_sum_outer3 tensor332 4).mp hle4
    let NZ := {v : Fin 2 → ZMod 2 // v ≠ 0}
    have h0_ne : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
    let c' : Fin 4 → NZ := fun r ↦ if h : c r = 0 then ⟨![1, 0], h0_ne⟩ else ⟨c r, h⟩
    let b' : Fin 4 → Fin 3 → ZMod 2 := fun r ↦ if c r = 0 then 0 else b r
    have hbc : ∀ r : Fin 4, outer3 (a r) (b r) (c r) = outer3 (a r) (b' r) (c' r).1 := by
      intro r; by_cases h : c r = 0 <;> (ext i j l; simp [b', c', h])
    have hcard : Fintype.card NZ < Fintype.card (Fin 4) := by decide
    obtain ⟨r₁, r₂, hne, hc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt c' hcard
    have hc_val : (c' r₁).1 = (c' r₂).1 := congrArg Subtype.val hc_eq
    obtain ⟨s₁, s₂, hcompl⟩ := exists_compl_two_fin4 r₁ r₂ hne
    obtain ⟨u, hu_ne, hu₁, hu₂⟩ := exists_orth_two_zmod2 (a s₁) (a s₂)
    have hu_orth : ∀ r : Fin 4, r ≠ r₁ → r ≠ r₂ → u ⬝ᵥ a r = 0 := fun r hr1 hr2 ↦ by
      rcases hcompl r hr1 hr2 with rfl | rfl <;> assumption
    have hcontract : contractMode0 u tensor332 =
        Matrix.vecMulVec ((u ⬝ᵥ a r₁) • b' r₁ + (u ⬝ᵥ a r₂) • b' r₂) (c' r₁).1 := by
      ext j l; simp only [hT, contractMode0_apply, Finset.sum_apply, Matrix.sum_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin 4, (∑ i : Fin 3, u i * outer3 (a r) (b r) (c r) i j l) =
          (u ⬝ᵥ a r) * b' r j * (c' r).1 l := fun r ↦ by
        rw [hbc r]
        simpa using congrFun (congrFun (contractMode0_outer3 u (a r) (b' r) (c' r).1) j) l
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
      have hrest : (∑ r ∈ (Finset.univ.erase r₁).erase r₂,
          (u ⬝ᵥ a r) * b' r j * (c' r).1 l) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [hu_orth r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            (Finset.mem_erase.mp hr).1, zero_mul, zero_mul]
      rw [hrest, add_zero, ← hc_val]; simp [vecMulVec_apply]; ring
    exact not_isRankOne_contractMode0_tensor332 u hu_ne _ _ hcontract
/-- The maximum rank of a $3 \times 3 \times 2$ tensor over $\mathbb{F}_2$ is `5`. -/
theorem maxRank_zmod2_three_three_two : maxRank (ZMod 2) 3 3 2 = 5 := by
  apply le_antisymm
  · have hmono := maxRank_mono_left (ZMod 2) (k := 3) (k' := 3 * 2 - 1) (by omega) 3 2
    have hmax := maxRank_mul_sub_one (ZMod 2) (m := 3) (n := 2) (by omega) (by omega)
    omega
  · rw [← rank3_tensor332]; exact rank3_le_maxRank tensor332
/-- For $m, n \ge 2$, $(m, n) \ne (2, 2)$, $\mathcal{R}_{\mathbb{F}_2}(m n - 3, m, n) = m n - 1$. -/
theorem maxRank_zmod2_mul_sub_three {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : (m, n) ≠ (2, 2)) :
    maxRank (ZMod 2) (m * n - 3) m n = m * n - 1 := by
  have hmn : 6 ≤ m * n := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · rcases eq_or_lt_of_le hn with rfl | hn3
      · exact (hne rfl).elim
      · nlinarith
    · nlinarith
  apply le_antisymm
  · have hmono := maxRank_mono_left (ZMod 2) (k := m * n - 3) (k' := m * n - 1) (by omega) m n
    have hmax := maxRank_mul_sub_one (ZMod 2) (m := m) (n := n) (by omega) (by omega)
    omega
  · rcases le_or_gt 3 m with hm3 | hm2
    · have h := maxRank_add_ge_of_le_sub (ZMod 2) hm3 hn 3 (p := m * n - 6) (by omega)
      have h332 : maxRank (ZMod 2) 3 3 2 = 5 := maxRank_zmod2_three_three_two
      rw [show 3 + (m * n - 6) = m * n - 3 by omega] at h; omega
    · have hm_eq : m = 2 := by omega
      have hn3 : 3 ≤ n := (eq_or_lt_of_le hn).resolve_left fun h ↦ hne (Prod.ext hm_eq h.symm)
      rw [maxRank_comm_mid_right (ZMod 2) (m * n - 3) m n]
      have hmn_comm : n * m = m * n := mul_comm n m
      have h := maxRank_add_ge_of_le_sub (ZMod 2) hn3 hm 3 (p := m * n - 6) (by omega)
      have h332 : maxRank (ZMod 2) 3 3 2 = 5 := maxRank_zmod2_three_three_two
      rw [show 3 + (m * n - 6) = m * n - 3 by omega] at h; omega
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(k, 4, 3) = 11$ for $9 \le k \le 11$. -/
theorem maxRank_zmod2_four_three_eq_eleven {k : ℕ} (hk₁ : 9 ≤ k) (hk₂ : k ≤ 11) :
    maxRank (ZMod 2) k 4 3 = 11 := by
  have h9 := maxRank_zmod2_mul_sub_three (m := 4) (n := 3) (by omega) (by omega) (by decide)
  have h11 := maxRank_mul_sub_one (ZMod 2) (m := 4) (n := 3) (by omega) (by omega)
  have hle := maxRank_mono_left (ZMod 2) (k := k) (k' := 4 * 3 - 1) hk₂ 4 3
  have hge := maxRank_mono_left (ZMod 2) (k := 4 * 3 - 3) (k' := k) hk₁ 4 3
  omega
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(12, 4, 3) = 12$. -/
theorem maxRank_zmod2_twelve_four_three : maxRank (ZMod 2) 12 4 3 = 12 := by
  have h := maxRank_mul_eq_mul (ZMod 2) 12 4 3 (by omega); omega
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(1, 4, 3) = 3$. -/
theorem maxRank_zmod2_one_four_three : maxRank (ZMod 2) 1 4 3 = 3 := by
  have h := maxRank_one_left (ZMod 2) 4 3; omega
/-- Counterexample to $0 \le k \le 11$ on line 500: $\mathcal{R}_{\mathbb{F}_2}(1, 4, 3) \ne 11$. -/
theorem maxRank_zmod2_one_four_three_ne_eleven : maxRank (ZMod 2) 1 4 3 ≠ 11 := by
  rw [maxRank_zmod2_one_four_three]; decide
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(k, 3, 3) = 8$ for $6 \le k \le 8$. -/
theorem maxRank_zmod2_three_three_eq_eight {k : ℕ} (hk₁ : 6 ≤ k) (hk₂ : k ≤ 8) :
    maxRank (ZMod 2) k 3 3 = 8 := by
  have h6 := maxRank_zmod2_mul_sub_three (m := 3) (n := 3) (by omega) (by omega) (by decide)
  have h8 := maxRank_mul_sub_one (ZMod 2) (m := 3) (n := 3) (by omega) (by omega)
  have hle := maxRank_mono_left (ZMod 2) (k := k) (k' := 3 * 3 - 1) hk₂ 3 3
  have hge := maxRank_mono_left (ZMod 2) (k := 3 * 3 - 3) (k' := k) hk₁ 3 3
  omega
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(9, 3, 3) = 9$. -/
theorem maxRank_zmod2_nine_three_three : maxRank (ZMod 2) 9 3 3 = 9 := by
  have h := maxRank_mul_eq_mul (ZMod 2) 9 3 3 (by omega); omega
/-- Counterexample to $k \ge 6$ on line 501: $\mathcal{R}_{\mathbb{F}_2}(9, 3, 3) \ne 8$. -/
theorem maxRank_zmod2_nine_three_three_ne_eight : maxRank (ZMod 2) 9 3 3 ≠ 8 := by
  rw [maxRank_zmod2_nine_three_three]; decide
/-! ### Section 5: Table 2 Example High-Rank Tensors over $\mathbb{F}_2$ -/
/-- The example $2 \times 4 \times 4$ tensor of rank $6$ over $\mathbb{F}_2$. -/
def tensor244 : Tensor3 2 4 4 (ZMod 2) :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]
/-- The example $3 \times 4 \times 4$ tensor of rank $8$ over $\mathbb{F}_2$. -/
def tensor344 : Tensor3 3 4 4 (ZMod 2) :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]]
/-- The example $4 \times 4 \times 4$ tensor of rank $9$ over $\mathbb{F}_2$. -/
def tensor444 : Tensor3 4 4 4 (ZMod 2) :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]]
/-- The example $2 \times 4 \times 3$ tensor of rank $5$ over $\mathbb{F}_2$. -/
def tensor243 : Tensor3 2 4 3 (ZMod 2) :=
  ![!![0, 0, 0; 0, 0, 0; 0, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 0, 0, 0; 1, 0, 0]]
/-- The example $3 \times 4 \times 3$ tensor of rank $6$ over $\mathbb{F}_2$. -/
def tensor343 : Tensor3 3 4 3 (ZMod 2) :=
  ![!![0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 1], !![0, 0, 0; 0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 1; 0, 1, 0; 0, 0, 0; 1, 0, 0]]
/-- The example $4 \times 4 \times 3$ tensor of rank $8$ over $\mathbb{F}_2$. -/
def tensor443 : Tensor3 4 4 3 (ZMod 2) := swap02 tensor344
/-- The example $6 \times 4 \times 3$ tensor of rank $9$ over $\mathbb{F}_2$. -/
def tensor643 : Tensor3 6 4 3 (ZMod 2) :=
  ![!![0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 1], !![0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 1, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 1; 0, 0, 0]]
/-- The example $8 \times 4 \times 3$ tensor of rank $10$ over $\mathbb{F}_2$. -/
def tensor843 : Tensor3 8 4 3 (ZMod 2) :=
  ![!![0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 1], !![0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 1, 0; 1, 0, 0; 0, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 0; 0, 0, 0]]
/-! ### Section 5: Optimal Decompositions and Exact Ranks -/
private abbrev delSlice := @exists_delete_slice_eq_on_of_ne_zero
private abbrev delRow := @exists_delete_row_eq_on_of_ne_zero
private abbrev delCol := @exists_delete_col_eq_on_of_ne_zero
/-- The $2 \times 4 \times 3$ tensor `tensor243` has rank at most `5`. -/
theorem rank3_tensor243_le_five : rank3 tensor243 ≤ 5 := by
  rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
  refine ⟨![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![0, 1]],
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]],
    ![![0, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], by decide⟩
/-- The $2 \times 4 \times 3$ tensor `tensor243` has rank `5` over $\mathbb{F}_2$. -/
theorem rank3_tensor243 : rank3 tensor243 = 5 := by
  apply le_antisymm rank3_tensor243_le_five
  obtain ⟨T₁, hrk₁, heq₁⟩ := delRow (T := tensor243) 0 (i₀ := 1) (l₀ := 2) one_ne_zero
  have hT₁_101 : T₁ 1 0 1 = 1 := heq₁ 1 0 1 rfl
  obtain ⟨T₂, hrk₂, heq₂⟩ := delRow (T := T₁) 0 (i₀ := 1) (l₀ := 1) (hT₁_101.symm ▸ one_ne_zero)
  have hT₂_110 : T₂ 1 1 0 = 1 := (heq₂ 1 1 0 (heq₁ 1 0 0 rfl)).trans (heq₁ 1 2 0 rfl)
  obtain ⟨T₃, hrk₃, heq₃⟩ := delCol (T := T₂) 0 (i₀ := 1) (j₀ := 1) (hT₂_110.symm ▸ one_ne_zero)
  have h0_col0 : ∀ j : Fin 2, T₂ 0 j 0 = 0 := fun j ↦ by
    fin_cases j <;> exact (heq₂ 0 _ 0 (heq₁ 0 0 0 rfl)).trans (heq₁ 0 _ 0 rfl)
  have h10 := (heq₃ 0 1 0 (h0_col0 1)).trans ((heq₂ 0 1 1 (heq₁ 0 0 1 rfl)).trans (heq₁ 0 2 1 rfl))
  have h11 := (heq₃ 0 1 1 (h0_col0 1)).trans ((heq₂ 0 1 2 (heq₁ 0 0 2 rfl)).trans (heq₁ 0 2 2 rfl))
  have h01 := (heq₃ 0 0 1 (h0_col0 0)).trans ((heq₂ 0 0 2 (heq₁ 0 0 2 rfl)).trans (heq₁ 0 1 2 rfl))
  have h2 := two_le_rank3_of_antidiag_slice 0 (h10.symm ▸ one_ne_zero) h11 (h01.symm ▸ one_ne_zero)
  omega
/-- The $3 \times 4 \times 3$ tensor `tensor343` has rank `6` over $\mathbb{F}_2$. -/
theorem rank3_tensor343 : rank3 tensor343 = 6 := by
  apply le_antisymm
  · rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
    refine ⟨![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1]],
      ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]],
      ![![0, 0, 1], ![0, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], by decide⟩
  · obtain ⟨T₁, hrk₁, heq₁⟩ := delRow (T := tensor343) 0 (i₀ := 2) (l₀ := 2) one_ne_zero
    have hT₁_201 : T₁ 2 0 1 = 1 := heq₁ 2 0 1 rfl
    obtain ⟨T₂, hrk₂, heq₂⟩ := delRow (T := T₁) 0 (i₀ := 2) (l₀ := 1) (hT₁_201.symm ▸ one_ne_zero)
    have hT₂_210 : T₂ 2 1 0 = 1 := (heq₂ 2 1 0 (heq₁ 2 0 0 rfl)).trans (heq₁ 2 2 0 rfl)
    obtain ⟨T₃, hrk₃, heq₃⟩ := delCol (T := T₂) 0 (i₀ := 2) (j₀ := 1) (hT₂_210.symm ▸ one_ne_zero)
    have h01 : ∀ (i : Fin 2) (j : Fin 2) (l : Fin 2),
        T₃ i.castSucc j l = tensor343 i.castSucc (Fin.natAdd 2 j) (Fin.natAdd 1 l) := fun i j l ↦ by
      have hc0 : T₂ i.castSucc j 0 = 0 := by
        fin_cases i <;> fin_cases j <;> exact (heq₂ _ _ 0 (heq₁ _ 0 0 rfl)).trans (heq₁ _ _ 0 rfl)
      refine (heq₃ i.castSucc j l hc0).trans ?_
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        exact (heq₂ _ _ _ (heq₁ _ 0 _ rfl)).trans (heq₁ _ _ _ rfl)
    obtain ⟨T₄, hrk₄, heq₄⟩ :=
      delSlice (T := T₃) 0 (j₀ := 1) (l₀ := 1) ((h01 0 1 1).symm ▸ one_ne_zero)
    have hT₄_10 : T₄ 0 1 0 = 1 := (heq₄ 0 1 0 (h01 0 1 0)).trans (h01 1 1 0)
    have hT₄_00 : T₄ 0 0 0 = 0 := (heq₄ 0 0 0 (h01 0 0 0)).trans (h01 1 0 0)
    have hT₄_01 : T₄ 0 0 1 = 1 := (heq₄ 0 0 1 (h01 0 0 1)).trans (h01 1 0 1)
    obtain ⟨T₅, hrk₅, heq₅⟩ := delRow (T := T₄) 0 (i₀ := 0) (l₀ := 1) (hT₄_01.symm ▸ one_ne_zero)
    have hT₅ : T₅ 0 0 0 ≠ 0 := ((heq₅ 0 0 0 hT₄_00).trans hT₄_10).symm ▸ one_ne_zero
    have hrk₆ := Nat.pos_of_ne_zero ((rank3_eq_zero_iff T₅).not.mpr fun h0 ↦ hT₅ (by rw [h0]; rfl))
    omega
/-- The $2 \times 4 \times 4$ tensor `tensor244` has rank `6` over $\mathbb{F}_2$. -/
theorem rank3_tensor244 : rank3 tensor244 = 6 := by
  apply le_antisymm
  · rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
    refine ⟨![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![0, 1], ![0, 1]],
      ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]],
      by decide⟩
  · obtain ⟨T₁, hrk₁, heq₁⟩ := delRow (T := tensor244) 0 (i₀ := 1) (l₀ := 3) one_ne_zero
    have hT₁_102 : T₁ 1 0 2 = 1 := heq₁ 1 0 2 rfl
    obtain ⟨T₂, hrk₂, heq₂⟩ := delRow (T := T₁) 0 (i₀ := 1) (l₀ := 2) (hT₁_102.symm ▸ one_ne_zero)
    have hT₂_110 : T₂ 1 1 0 = 1 := (heq₂ 1 1 0 (heq₁ 1 0 0 rfl)).trans (heq₁ 1 2 0 rfl)
    obtain ⟨T₃, hrk₃, heq₃⟩ := delCol (T := T₂) 0 (i₀ := 1) (j₀ := 1) (hT₂_110.symm ▸ one_ne_zero)
    have hT₃_100 : T₃ 1 0 0 = 1 :=
      (heq₃ 1 0 0 ((heq₂ 1 0 0 (heq₁ 1 0 0 rfl)).trans (heq₁ 1 1 0 rfl))).trans
        ((heq₂ 1 0 1 (heq₁ 1 0 1 rfl)).trans (heq₁ 1 1 1 rfl))
    obtain ⟨T₄, hrk₄, heq₄⟩ := delCol (T := T₃) 0 (i₀ := 1) (j₀ := 0) (hT₃_100.symm ▸ one_ne_zero)
    have h0_T₂ : ∀ (j : Fin 2) (l : Fin 4),
        T₂ 0 j l = tensor244 0 (Fin.natAdd 2 j) l := fun j l ↦ by
      fin_cases j <;> fin_cases l <;> exact (heq₂ 0 _ _ (heq₁ 0 0 _ rfl)).trans (heq₁ 0 _ _ rfl)
    have h0_T₄ : ∀ (j : Fin 2) (l : Fin 2),
        T₄ 0 j l = tensor244 0 (Fin.natAdd 2 j) (Fin.natAdd 2 l) := fun j l ↦ by
      have hc0 : T₂ 0 j 0 = 0 := by fin_cases j <;> exact h0_T₂ _ 0
      have hc1 : T₃ 0 j 0 = 0 := (heq₃ 0 j 0 hc0).trans (by fin_cases j <;> exact h0_T₂ _ 1)
      refine (heq₄ 0 j l hc1).trans ((heq₃ 0 j l.succ hc0).trans ?_)
      fin_cases j <;> fin_cases l <;> exact h0_T₂ _ _
    have h2 : 2 ≤ rank3 T₄ := two_le_rank3_of_antidiag_slice 0
      ((h0_T₄ 1 0).symm ▸ one_ne_zero) (h0_T₄ 1 1) ((h0_T₄ 0 1).symm ▸ one_ne_zero)
    omega
/-- The $3 \times 4 \times 4$ tensor `tensor344` has rank at most `8`. -/
theorem rank3_tensor344_le_eight : rank3 tensor344 ≤ 8 := by
  rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
  refine ⟨![![0, 0, 1], ![0, 1, 1], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, 0],
            ![1, 0, 0], ![1, 0, 0]],
    ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0],
      ![0, 0, 0, 1], ![0, 0, 1, 0]], by decide⟩
/-- The $4 \times 4 \times 3$ tensor `tensor443` has rank at most `8`. -/
theorem rank3_tensor443_le_eight : rank3 tensor443 ≤ 8 := by
  rw [tensor443, rank3_swap02]; exact rank3_tensor344_le_eight
/-- The $4 \times 4 \times 4$ tensor `tensor444` has rank at most `9`. -/
theorem rank3_tensor444_le_nine : rank3 tensor444 ≤ 9 := by
  rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
  refine ⟨![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 1],
            ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 0, 0, 0]],
    ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0],
      ![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0]], by decide⟩
/-- The $6 \times 4 \times 3$ tensor `tensor643` has rank at most `9`. -/
theorem rank3_tensor643_le_nine : rank3 tensor643 ≤ 9 := by
  rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
  refine ⟨![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1],
            ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1],
            ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0],
      ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1]],
    ![![0, 0, 1], ![1, 1, 1], ![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
      ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], by decide⟩
/-- The $8 \times 4 \times 3$ tensor `tensor843` has rank at most `10`. -/
theorem rank3_tensor843_le_ten : rank3 tensor843 ≤ 10 := by
  rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
  refine ⟨![![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0],
            ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 0, 0]],
    ![![1, 1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1]],
    ![![0, 1, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], by decide⟩
/-! ### Section 5, Remark 10: Kronecker Factorization of `tensor444` -/
/-- The 3D Kronecker product $A \otimes B$ of two 3D tensors `A` and `B`. -/
def kronecker3 {k₁ m₁ n₁ k₂ m₂ n₂ : ℕ} [CommSemiring F]
    (A : Tensor3 k₁ m₁ n₁ F) (B : Tensor3 k₂ m₂ n₂ F) :
    Tensor3 (k₁ * k₂) (m₁ * m₂) (n₁ * n₂) F :=
  fun i ↦ Matrix.of fun j l ↦
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l).2
/-- Entrywise evaluation of `kronecker3`. -/
@[simp] theorem kronecker3_apply {k₁ m₁ n₁ k₂ m₂ n₂ : ℕ} [CommSemiring F]
    (A : Tensor3 k₁ m₁ n₁ F) (B : Tensor3 k₂ m₂ n₂ F) (i) (j) (l) :
    kronecker3 A B i j l =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l).2 := rfl
/-- The first rank-3 $2 \times 2 \times 2$ Kronecker factor of `tensor444`. -/
def tensor222A : Tensor3 2 2 2 (ZMod 2) := ![!![0, 0; 0, 1], !![0, 1; 1, 0]]
/-- The second rank-3 $2 \times 2 \times 2$ Kronecker factor of `tensor444`. -/
def tensor222B : Tensor3 2 2 2 (ZMod 2) := ![!![0, 1; 1, 0], !![1, 0; 1, 1]]
/-- `tensor444` is the 3D Kronecker product of `tensor222A` and `tensor222B`. -/
theorem tensor444_eq_kronecker3 : tensor444 = kronecker3 tensor222A tensor222B := by decide
/-- The $2 \times 2 \times 2$ tensor `tensor222A` has rank `3` over $\mathbb{F}_2$. -/
theorem rank3_tensor222A : rank3 tensor222A = 3 := by
  apply le_antisymm
  · rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
    refine ⟨![![1, 0], ![0, 1], ![0, 1]], ![![0, 1], ![1, 0], ![0, 1]],
      ![![0, 1], ![0, 1], ![1, 0]], by decide⟩
  · obtain ⟨T₁, hrk₁, heq₁⟩ := delSlice (T := tensor222A) 0 (j₀ := 1) (l₀ := 1) one_ne_zero
    have h01 : T₁ 0 0 1 = 1 := heq₁ 0 0 1 rfl
    obtain ⟨T₂, hrk₂, heq₂⟩ := delRow (T := T₁) 0 (i₀ := 0) (l₀ := 1) (h01.symm ▸ one_ne_zero)
    have hT₂ : T₂ 0 0 0 ≠ 0 := ((heq₂ 0 0 0 (heq₁ 0 0 0 rfl)).trans (heq₁ 0 1 0 rfl)).symm ▸
      one_ne_zero
    have hrk₃ := Nat.pos_of_ne_zero ((rank3_eq_zero_iff T₂).not.mpr fun h0 ↦ hT₂ (by rw [h0]; rfl))
    omega
/-- The $2 \times 2 \times 2$ tensor `tensor222B` has rank `3` over $\mathbb{F}_2$. -/
theorem rank3_tensor222B : rank3 tensor222B = 3 := by
  apply le_antisymm
  · rw [rank3_le_iff, hasRank3AtMost_iff_exists_sum_outer3]
    refine ⟨![![0, 1], ![1, 1], ![1, 0]], ![![1, 1], ![1, 0], ![0, 1]],
      ![![1, 1], ![0, 1], ![1, 0]], by decide⟩
  · obtain ⟨c, hrk⟩ := exists_delete_slice0_rank3_add_one_le (T := tensor222B) 0 (by decide)
    let T₁ : Tensor3 1 2 2 (ZMod 2) := fun i ↦ tensor222B ((0 : Fin 2).succAbove i) -
      c i • tensor222B 0
    change rank3 T₁ + 1 ≤ rank3 tensor222B at hrk
    have h2 : 2 ≤ rank3 T₁ := by
      have hc : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = x; revert x; decide
      rcases hc with h0 | h1
      · have h00 : T₁ 0 0 0 = 1 := by simp [T₁, h0]; rfl
        obtain ⟨T₂, hrk₂, heq₂⟩ := delRow (T := T₁) 0 (i₀ := 0) (l₀ := 0) (h00.symm ▸ one_ne_zero)
        have hT₂ : T₂ 0 0 1 ≠ 0 :=
          ((heq₂ 0 0 1 (by simp [T₁, h0]; rfl)).trans (by simp [T₁, h0]; rfl)).symm ▸ one_ne_zero
        have := Nat.pos_of_ne_zero ((rank3_eq_zero_iff T₂).not.mpr fun h ↦ hT₂ (by rw [h]; rfl))
        omega
      · have h11 : T₁ 0 1 1 = 1 := by simp [T₁, h1]; rfl
        obtain ⟨T₂, hrk₂, heq₂⟩ := delRow (T := T₁) 1 (i₀ := 0) (l₀ := 1) (h11.symm ▸ one_ne_zero)
        have hT₂ : T₂ 0 0 0 ≠ 0 :=
          ((heq₂ 0 0 0 (by simp [T₁, h1]; rfl)).trans (by simp [T₁, h1]; rfl)).symm ▸ one_ne_zero
        have := Nat.pos_of_ne_zero ((rank3_eq_zero_iff T₂).not.mpr fun h ↦ hT₂ (by rw [h]; rfl))
        omega
    omega
private theorem det_contractMode0_tensor222B_ne_zero :
    ∀ v : Fin 2 → ZMod 2, v ≠ 0 → (contractMode0 v tensor222B).det ≠ 0 := by decide
/-- The rank-3 $2 \times 2 \times 2$ tensors `tensor222A` and `tensor222B` are not isomorphic. -/
theorem not_isomorphic3_tensor222A_tensor222B : ¬ Isomorphic3 tensor222A tensor222B := by
  rintro ⟨Q₀, Q₁, Q₂, hiso⟩
  let S : Tensor3 2 2 2 (ZMod 2) := mulMode1 Q₁.1 (mulMode2 Q₂.1 tensor222A)
  have hiso' : mulMode0 Q₀.1 S = tensor222B := hiso
  let v : Fin 2 → ZMod 2 := fun i ↦ (Q₀⁻¹).1 0 i
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hmul : ((Q₀⁻¹).1 * Q₀.1) 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 :=
      congrFun (congrFun (Units.inv_mul Q₀) 0) 0
    have h00 : (Q₀⁻¹).1 0 0 = 0 := congrFun h0 0; have h01 : (Q₀⁻¹).1 0 1 = 0 := congrFun h0 1
    have hzero : ((Q₀⁻¹).1 * Q₀.1) 0 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, zero_mul, zero_mul, add_zero]
    exact one_ne_zero (hmul.symm.trans hzero)
  have hcv : contractMode0 v tensor222B = S 0 := by
    have h1 : contractMode0 v tensor222B = mulMode0 (Q₀⁻¹).1 tensor222B 0 := by
      ext j l; simp [contractMode0_apply, mulMode0_apply, v]
    have h2 : mulMode0 (Q₀⁻¹).1 tensor222B = S := by
      rw [← hiso', mulMode0_mulMode0, Units.inv_mul, mulMode0_one]
    rw [h1, h2]
  have hdetS : (S 0).det = 0 := by
    dsimp only [S]; rw [mulMode1_mulMode2_slice Q₁.1 Q₂.1 tensor222A 0, det_mul, det_mul,
      show (tensor222A 0).det = 0 by decide, mul_zero, zero_mul]
  exact det_contractMode0_tensor222B_ne_zero v hv_ne (by rw [hcv, hdetS])
/-! ### Section 5, Remark 11: Augmentation of $3 \times 3 \times 3$ and $5 \times 3 \times 3$ -/
/-- The top $3 \times 3 \times 3$ subtensor of `tensor643` on slices $\{3, 4, 5\}$. -/
def tensor333 : Tensor3 3 3 3 (ZMod 2) :=
  ![!![0, 0, 0; 0, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 1]]
/-- The top $5 \times 3 \times 3$ subtensor of `tensor843` on slices $\{3, 4, 5, 6, 7\}$. -/
def tensor533 : Tensor3 5 3 3 (ZMod 2) :=
  ![!![0, 0, 0; 0, 0, 0; 0, 0, 1], !![0, 0, 0; 0, 0, 0; 0, 1, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 0]]
private theorem rank3_top33_add_three_le {k : ℕ} (T : Tensor3 (k + 3) 4 3 (ZMod 2))
    (B : Tensor3 k 3 3 (ZMod 2))
    (h0 : T 0 3 2 = 1 ∧ ∀ j : Fin 3, ∀ l : Fin 3, T 0 (Fin.castLE (by omega) j) l = 0)
    (h0_other : T 0 3 1 = 0 ∧ T 0 3 0 = 0)
    (h1 : T 1 3 1 = 1 ∧ ∀ j : Fin 3, ∀ l : Fin 3, T 1 (Fin.castLE (by omega) j) l = 0)
    (h1_other : T 1 3 0 = 0)
    (h2 : T 2 3 0 = 1 ∧ ∀ j : Fin 3, ∀ l : Fin 3, T 2 (Fin.castLE (by omega) j) l = 0)
    (hB : ∀ (i : Fin k) (j : Fin 3) (l : Fin 3),
      T i.succ.succ.succ (Fin.castLE (by omega) j) l = B i j l) : rank3 B + 3 ≤ rank3 T := by
  obtain ⟨T₁, hrk₁, heq₁⟩ := delSlice (T := T) 0 (j₀ := 3) (l₀ := 2) (h0.1.symm ▸ one_ne_zero)
  have hT₁_031 : T₁ 0 3 1 = 1 := (heq₁ 0 3 1 h0_other.1).trans h1.1
  have hT₁_030 : T₁ 0 3 0 = 0 := (heq₁ 0 3 0 h0_other.2).trans h1_other
  have hT₁_130 : T₁ 1 3 0 = 1 := (heq₁ 1 3 0 h0_other.2).trans h2.1
  obtain ⟨T₂, hrk₂, heq₂⟩ := delSlice (T := T₁) 0 (j₀ := 3) (l₀ := 1) (hT₁_031.symm ▸ one_ne_zero)
  have hT₂_030 : T₂ 0 3 0 = 1 := (heq₂ 0 3 0 hT₁_030).trans hT₁_130
  obtain ⟨T₃, hrk₃, heq₃⟩ := delSlice (T := T₂) 0 (j₀ := 3) (l₀ := 0) (hT₂_030.symm ▸ one_ne_zero)
  let D₁ : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    Matrix.of fun j j' ↦ if j' = Fin.castLE (by omega) j then 1 else 0
  have htrunc : mulMode1 D₁ T₃ = B := by
    ext i j l; let j' : Fin 4 := Fin.castLE (by omega) j
    rw [mulMode1_apply, Finset.sum_eq_single j']
    · rw [show D₁ j j' = 1 by simp [D₁, j'], one_mul]
      have hz0 : T 0 j' l = 0 := h0.2 j l
      have hz1 : T₁ 0 j' l = 0 := (heq₁ 0 j' l hz0).trans (h1.2 j l)
      have hz2 : T₂ 0 j' l = 0 :=
        (heq₂ 0 j' l hz1).trans ((heq₁ 1 j' l hz0).trans (h2.2 j l))
      exact (heq₃ i j' l hz2).trans
        ((heq₂ i.succ j' l hz1).trans ((heq₁ i.succ.succ j' l hz0).trans (hB i j l)))
    · intro b _ hne; simp [D₁, j', hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrkB : rank3 B ≤ rank3 T₃ := by rw [← htrunc]; exact rank3_mulMode1_le D₁ T₃
  omega
/-- Augmenting `tensor333` with three 1-hot slices increases rank by at least `3`. -/
theorem rank3_tensor333_add_three_le_rank3_tensor643 : rank3 tensor333 + 3 ≤ rank3 tensor643 :=
  rank3_top33_add_three_le (k := 3) tensor643 tensor333
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl)
/-- Augmenting `tensor533` with three 1-hot slices increases rank by at least `3`. -/
theorem rank3_tensor533_add_three_le_rank3_tensor843 : rank3 tensor533 + 3 ≤ rank3 tensor843 :=
  rank3_top33_add_three_le (k := 5) tensor843 tensor533
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl)
/-! ### Section 5.1: Lower Bounds for $k \times 4 \times 4$ -/
/-- Monotonicity lower bound `maxRank F 4 4 4 ≤ maxRank F 5 4 4`. -/
theorem maxRank_four_four_le_five_four_four (F : Type*) [CommSemiring F] :
    maxRank F 4 4 4 ≤ maxRank F 5 4 4 := maxRank_mono_left F (by omega) 4 4
/-- For $6 \le k \le 8$, `maxRank F 4 4 3 + (k - 4) ≤ maxRank F k 4 4`. -/
theorem maxRank_four_four_ge_four_four_three_add (F : Type*) [Field F] {k : ℕ}
    (hk₁ : 6 ≤ k) (hk₂ : k ≤ 8) : maxRank F 4 4 3 + (k - 4) ≤ maxRank F k 4 4 := by
  have h := maxRank_add_ge_of_le_sub F (le_refl 4) (show 3 ≤ 4 by omega) 4 (p := k - 4) (by omega)
  rwa [show 4 + (k - 4) = k by omega] at h
/-- For $9 \le k \le 12$, `maxRank F (k - 4) 4 3 + 4 ≤ maxRank F k 4 4`. -/
theorem maxRank_four_four_ge_sub_four_add_four (F : Type*) [Field F] {k : ℕ}
    (hk₁ : 9 ≤ k) (_hk₂ : k ≤ 12) : maxRank F (k - 4) 4 3 + 4 ≤ maxRank F k 4 4 := by
  have h := maxRank_add_ge_of_le_sub F (le_refl 4) (show 3 ≤ 4 by omega) (k - 4) (p := 4) (by omega)
  rwa [show k - 4 + 4 = k by omega] at h
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(k, 4, 4) = 15$ for $13 \le k \le 15$. -/
theorem maxRank_zmod2_four_four_eq_fifteen {k : ℕ} (hk₁ : 13 ≤ k) (hk₂ : k ≤ 15) :
    maxRank (ZMod 2) k 4 4 = 15 := by
  have h13 := maxRank_zmod2_mul_sub_three (m := 4) (n := 4) (by omega) (by omega) (by decide)
  have h15 := maxRank_mul_sub_one (ZMod 2) (m := 4) (n := 4) (by omega) (by omega)
  have hle := maxRank_mono_left (ZMod 2) (k := k) (k' := 4 * 4 - 1) hk₂ 4 4
  have hge := maxRank_mono_left (ZMod 2) (k := 4 * 4 - 3) (k' := k) hk₁ 4 4
  omega
/-- Over $\mathbb{F}_2$, $\mathcal{R}_{\mathbb{F}_2}(16, 4, 4) = 16$. -/
theorem maxRank_zmod2_sixteen_four_four : maxRank (ZMod 2) 16 4 4 = 16 := by
  have h := maxRank_mul_eq_mul (ZMod 2) 16 4 4 (by omega); omega
end Papers.arxiv_2609_05648
