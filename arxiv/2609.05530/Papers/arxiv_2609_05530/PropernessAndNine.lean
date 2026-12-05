module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "Tensor constructions
   for Euler magic matrices and proper examples of orders 9, 27, 81 and 243", arXiv:2609.05530
   (v1), https://arxiv.org/abs/2609.05530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05530.Basic
public import Papers.arxiv_2609_05530.OrthogonalityFactors
public import Papers.arxiv_2609_05530.FourierCriterion
public import Papers.arxiv_2609_05530.ConverseAndPrimeBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Properness Criterion, General Power-of-Three Existence, and Order-9 Witness

Formalization of Sections 2 (`ex:factors`), 3.4 (`ex:necessary`), 3.5 (`cor:LL`), 4 (`thm:nine`),
5 (`thm:general`), 6 (`prop:properness`), and 9 (`sec:open`) of S. S. Mehat, *Tensor
constructions for Euler magic matrices and proper examples of orders 9, 27, 81 and 243*
(`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».isProper_reindexedTensorProd_iff`,
  `Papers.«arxiv-2609.05530».IsProper.factor_of_reindexedTensorProd`: reduction of properness of
  $M_L(A_1,\dots,A_k)$ to distinctness of the $9^k$ entry-square products (Proposition 6.1).
- `Papers.«arxiv-2609.05530».reindexL27`, `Papers.«arxiv-2609.05530».isEulerMagic_reindexL9`,
  `Papers.«arxiv-2609.05530».isEulerMagic_reindexL27`: Corollary 3.11 for $L_9$ and $L_{27}$.
- `Papers.«arxiv-2609.05530».exists_eulerMagic_three_pow_prod`: Theorem 5.2 (Euler magic matrix
  of order $3^k$ with constant $\prod_i \gamma_i$ for every $k \ge 2$).
- `Papers.«arxiv-2609.05530».factorA9`, `Papers.«arxiv-2609.05530».factorB9`,
  `Papers.«arxiv-2609.05530».explicitMatrixM9`,
  `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_9`: Examples 2.3 and 3.3, and the explicit
  proper Euler magic matrix of order $9$ (Theorem 4.1).
- `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_three_pow_of_distinctProducts`: Section 9
  reduction of existence in order $3^k$ to distinctness of factor entry-square products.
-/

public section

namespace Papers.arxiv_2609_05530

open Matrix

/-! ### Fast Modular Bucket Distinctness Verifier -/

/-- Insert `x : ℕ` into a strictly ascending list of natural numbers, returning `none` if `x` is
already present. -/
def insertSortedUnique (x : ℕ) : List ℕ → Option (List ℕ)
  | [] => some [x]
  | y :: ys =>
      if x < y then some (x :: y :: ys)
      else if x == y then none
      else (insertSortedUnique x ys).map (y :: ·)

private theorem mem_insertSortedUnique {x : ℕ} :
    ∀ {xs ys : List ℕ}, insertSortedUnique x xs = some ys →
      ∀ z : ℕ, z ∈ ys ↔ z = x ∨ z ∈ xs
  | [], ys, h, z => by
      simp only [insertSortedUnique, Option.some.injEq] at h
      subst h
      simp
  | y :: ys', ys, h, z => by
      simp only [insertSortedUnique] at h
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [List.mem_cons]
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : x = y
        · simp [heq] at h
        · have hbeq : (x == y) = false := beq_eq_false_iff_ne.mpr heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
          cases hrec : insertSortedUnique x ys' with
          | none => simp [hrec] at h
          | some zs =>
              simp only [hrec, Option.map_some, Option.some.injEq] at h
              subst h
              have ih := mem_insertSortedUnique hrec z
              simp only [List.mem_cons, ih]
              tauto

private theorem insertSortedUnique_sorted {x : ℕ} :
    ∀ {xs ys : List ℕ}, xs.Pairwise (· < ·) → insertSortedUnique x xs = some ys →
      ys.Pairwise (· < ·)
  | [], ys, _, h => by
      simp only [insertSortedUnique, Option.some.injEq] at h
      subst h
      exact List.pairwise_singleton _ _
  | y :: ys', ys, hsort, h => by
      simp only [insertSortedUnique] at h
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine List.pairwise_cons.mpr ⟨?_, hsort⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hlt
        · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hsort).1 z hz')
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : x = y
        · simp [heq] at h
        · have hbeq : (x == y) = false := beq_eq_false_iff_ne.mpr heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
          cases hrec : insertSortedUnique x ys' with
          | none => simp [hrec] at h
          | some zs =>
              simp only [hrec, Option.map_some, Option.some.injEq] at h
              subst h
              have htail := insertSortedUnique_sorted (List.pairwise_cons.mp hsort).2 hrec
              refine List.pairwise_cons.mpr ⟨?_, htail⟩
              intro z hz
              rcases (mem_insertSortedUnique hrec z).mp hz with rfl | hz'
              · omega
              · exact (List.pairwise_cons.mp hsort).1 z hz'

private theorem insertSortedUnique_eq_none_of_mem {x : ℕ} :
    ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → x ∈ xs → insertSortedUnique x xs = none
  | [], _, h => by simp at h
  | y :: ys, hsort, h => by
      simp only [List.mem_cons] at h
      simp only [insertSortedUnique]
      rcases h with rfl | h'
      · simp
      · have hyx : y < x := (List.pairwise_cons.mp hsort).1 x h'
        have hlt : ¬ x < y := by omega
        have hbeq : (x == y) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hlt, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [insertSortedUnique_eq_none_of_mem (List.pairwise_cons.mp hsort).2 h']
        rfl

/-- Binary radix tree of depth `d` storing sorted `ℕ` buckets (`2^d` leaves), requiring only `O(d)`
kernel reduction steps per lookup/update. -/
inductive BucketTree
  | empty : BucketTree
  | leaf : List ℕ → BucketTree
  | node : BucketTree → BucketTree → BucketTree

private def BucketTree.left : BucketTree → BucketTree
  | .node l _ => l
  | _ => .empty

private def BucketTree.right : BucketTree → BucketTree
  | .node _ r => r
  | _ => .empty

/-- Look up the bucket at key `k` in a `BucketTree` of depth `d`. -/
def BucketTree.get : BucketTree → ℕ → ℕ → List ℕ
  | .leaf xs, 0, _ => xs
  | _, 0, _ => []
  | t, d + 1, k =>
      if k % 2 = 0 then t.left.get d (k / 2) else t.right.get d (k / 2)

/-- Update the bucket at key `k` in a `BucketTree` of depth `d` to `xs`. -/
def BucketTree.set : BucketTree → ℕ → ℕ → List ℕ → BucketTree
  | _, 0, _, xs => .leaf xs
  | t, d + 1, k, xs =>
      if k % 2 = 0 then .node (t.left.set d (k / 2) xs) t.right
      else .node t.left (t.right.set d (k / 2) xs)

private theorem BucketTree.get_empty : ∀ (d k : ℕ), BucketTree.empty.get d k = []
  | 0, _ => rfl
  | d + 1, k => by
      simp only [BucketTree.get, BucketTree.left, BucketTree.right, ite_self,
        BucketTree.get_empty d]

private theorem mod_two_pow_succ_eq_iff (d k₁ k₂ : ℕ) :
    k₁ % 2 ^ (d + 1) = k₂ % 2 ^ (d + 1) ↔
      k₁ % 2 = k₂ % 2 ∧ (k₁ / 2) % 2 ^ d = (k₂ / 2) % 2 ^ d := by
  rw [pow_succ', Nat.mod_mul, Nat.mod_mul]
  have h1 : k₁ % 2 < 2 := Nat.mod_lt k₁ (by omega)
  have h2 : k₂ % 2 < 2 := Nat.mod_lt k₂ (by omega)
  omega

private theorem BucketTree.get_set :
    ∀ (t : BucketTree) (d k₁ k₂ : ℕ) (xs : List ℕ),
      (t.set d k₁ xs).get d k₂ = if k₁ % 2 ^ d = k₂ % 2 ^ d then xs else t.get d k₂
  | _, 0, k₁, k₂, xs => by
      simp [BucketTree.set, BucketTree.get, Nat.mod_one]
  | t, d + 1, k₁, k₂, xs => by
      have hmod_iff := mod_two_pow_succ_eq_iff d k₁ k₂
      simp only [BucketTree.set]
      by_cases hk1 : k₁ % 2 = 0 <;> by_cases hk2 : k₂ % 2 = 0
      · simp only [hk1, hk2, ↓reduceIte, BucketTree.get, BucketTree.left,
          BucketTree.get_set, hmod_iff, true_and]
      · simp only [hk1, hk2, ↓reduceIte, BucketTree.get, BucketTree.right]
        split_ifs with h
        · have h1 := (hmod_iff.mp h).1; omega
        · rfl
      · simp only [hk1, hk2, ↓reduceIte, BucketTree.get, BucketTree.left]
        split_ifs with h
        · have h1 := (hmod_iff.mp h).1; omega
        · rfl
      · have hk12 : k₁ % 2 = k₂ % 2 := by omega
        simp only [hk2, ↓reduceIte, BucketTree.get, BucketTree.right,
          BucketTree.get_set, hmod_iff, hk12, true_and]

private theorem BucketTree.get_eq_of_mod_eq :
    ∀ (t : BucketTree) (d a b : ℕ), a % 2 ^ d = b % 2 ^ d → t.get d a = t.get d b
  | t, 0, _, _, _ => by
      cases t <;> rfl
  | t, d + 1, a, b, hab => by
      have hab2 := (mod_two_pow_succ_eq_iff d a b).mp hab
      simp only [BucketTree.get]
      by_cases ha : a % 2 = 0
      · have hb : b % 2 = 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        exact BucketTree.get_eq_of_mod_eq t.left d (a / 2) (b / 2) hab2.2
      · have hb : ¬ b % 2 = 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        exact BucketTree.get_eq_of_mod_eq t.right d (a / 2) (b / 2) hab2.2

/-- Structurally recursive `Option` fold over `[lo, lo + 2 ^ depth)` of recursion depth `depth`. -/
def foldPow2Option {α : Type*} (step : ℕ → α → Option α) : ℕ → ℕ → α → Option α
  | 0, lo, a => step lo a
  | depth + 1, lo, a =>
      match foldPow2Option step depth lo a with
      | none => none
      | some a' => foldPow2Option step depth (lo + 2 ^ depth) a'

private def boundedBucketStep (N : ℕ) (f : ℕ → ℕ) (d : ℕ) (i : ℕ) (t : BucketTree) :
    Option BucketTree :=
  if i < N then
    let x := f i
    match insertSortedUnique x (t.get d x) with
    | none => none
    | some ys => some (t.set d x ys)
  else some t

/-- Build `2^d` sorted radix buckets from `f 0, …, f (N - 1)` using a `2^depth` binary tree fold
(`N ≤ 2 ^ depth`), returning `none` if any duplicate value occurs. -/
def buildUniqueBuckets (N : ℕ) (f : ℕ → ℕ) (depth d : ℕ) : Option BucketTree :=
  foldPow2Option (boundedBucketStep N f d) depth 0 .empty

private theorem foldPow2Option_boundedBucketStep_spec (N : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    ∀ (depth lo : ℕ) (t₀ : BucketTree),
      (∀ k : ℕ, (t₀.get d k).Pairwise (· < ·)) →
      (∀ m : ℕ, lo ≤ m → m < lo + 2 ^ depth → m < N → f m ∈ t₀.get d (f m) →
        foldPow2Option (boundedBucketStep N f d) depth lo t₀ = none) ∧
      (∀ t : BucketTree, foldPow2Option (boundedBucketStep N f d) depth lo t₀ = some t →
        (∀ k : ℕ, (t.get d k).Pairwise (· < ·)) ∧
        (∀ k z : ℕ, z ∈ t₀.get d k → z ∈ t.get d k) ∧
        (∀ m : ℕ, lo ≤ m → m < lo + 2 ^ depth → m < N → f m ∈ t.get d (f m)) ∧
        (∀ j₁ j₂ : ℕ, lo ≤ j₁ → j₁ < lo + 2 ^ depth → j₁ < N →
          lo ≤ j₂ → j₂ < lo + 2 ^ depth → j₂ < N → f j₁ = f j₂ → j₁ = j₂))
  | 0, lo, t₀, hsort₀ => by
      refine ⟨fun m hlo hhi hmN hprev ↦ ?_, fun t hfold ↦ ?_⟩
      · have hm_eq : m = lo := by simp at hhi; omega
        subst hm_eq
        simp only [foldPow2Option, boundedBucketStep, hmN, ↓reduceIte]
        rw [insertSortedUnique_eq_none_of_mem (hsort₀ (f m)) hprev]
      · simp only [foldPow2Option, boundedBucketStep] at hfold
        by_cases hloN : lo < N
        · simp only [hloN, ↓reduceIte] at hfold
          cases hins : insertSortedUnique (f lo) (t₀.get d (f lo)) with
          | none => simp [hins] at hfold
          | some ys =>
              simp only [hins, Option.some.injEq] at hfold
              subst hfold
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro k
                rw [BucketTree.get_set]
                by_cases hmod : f lo % 2 ^ d = k % 2 ^ d
                · simp only [hmod, ↓reduceIte]
                  exact insertSortedUnique_sorted (hsort₀ (f lo)) hins
                · simp only [hmod, ↓reduceIte]
                  exact hsort₀ k
              · intro k z hz
                rw [BucketTree.get_set]
                by_cases hmod : f lo % 2 ^ d = k % 2 ^ d
                · simp only [hmod, ↓reduceIte]
                  rw [BucketTree.get_eq_of_mod_eq t₀ d (f lo) k hmod] at hins
                  exact (mem_insertSortedUnique hins z).mpr (Or.inr hz)
                · simp only [hmod, ↓reduceIte]
                  exact hz
              · intro m hlo hhi _
                have hm_eq : m = lo := by simp at hhi; omega
                subst hm_eq
                rw [BucketTree.get_set, ite_eq_left rfl]
                exact (mem_insertSortedUnique hins (f m)).mpr (Or.inl rfl)
              · intro j₁ j₂ hj₁ hj₁' _ hj₂ hj₂' _ _
                simp at hj₁' hj₂'
                omega
        · simp only [hloN, ↓reduceIte, Option.some.injEq] at hfold
          subst hfold
          exact ⟨hsort₀, fun _ _ hz ↦ hz,
            fun m hlo _ hmN ↦ absurd (by omega : lo < N) hloN,
            fun j₁ _ hj₁ _ hj₁N ↦ absurd (by omega : lo < N) hloN⟩
  | depth + 1, lo, t₀, hsort₀ => by
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
        rw [pow_succ', two_mul]
      obtain ⟨hnone1, hsome1⟩ := foldPow2Option_boundedBucketStep_spec N f d depth lo t₀ hsort₀
      refine ⟨?_, ?_⟩
      · intro m hlo hhi hmN hprev
        simp only [foldPow2Option]
        by_cases hm_left : m < lo + 2 ^ depth
        · rw [hnone1 m hlo hm_left hmN hprev]
        · cases hleft : foldPow2Option (boundedBucketStep N f d) depth lo t₀ with
          | none => rfl
          | some t₁ =>
              obtain ⟨hsort₁, hmono₁, _, _⟩ := hsome1 t₁ hleft
              obtain ⟨hnone2, _⟩ :=
                foldPow2Option_boundedBucketStep_spec N f d depth (lo + 2 ^ depth) t₁ hsort₁
              exact hnone2 m (by omega) (by omega) hmN (hmono₁ (f m) (f m) hprev)
      · intro t hfold
        simp only [foldPow2Option] at hfold
        cases hleft : foldPow2Option (boundedBucketStep N f d) depth lo t₀ with
        | none => simp [hleft] at hfold
        | some t₁ =>
            simp only [hleft] at hfold
            obtain ⟨hsort₁, hmono₁, hmem₁, hinj₁⟩ := hsome1 t₁ hleft
            obtain ⟨hnone2, hsome2⟩ :=
              foldPow2Option_boundedBucketStep_spec N f d depth (lo + 2 ^ depth) t₁ hsort₁
            obtain ⟨hsort_t, hmono_t, hmem_t, hinj_t⟩ := hsome2 t hfold
            refine ⟨hsort_t, fun k z hz ↦ hmono_t k z (hmono₁ k z hz), ?_, ?_⟩
            · intro m hlo hhi hmN
              by_cases hm_left : m < lo + 2 ^ depth
              · exact hmono_t (f m) (f m) (hmem₁ m hlo hm_left hmN)
              · exact hmem_t m (by omega) (by omega) hmN
            · intro j₁ j₂ hj₁ hj₁' hj₁N hj₂ hj₂' hj₂N hfeq
              by_cases hj1_left : j₁ < lo + 2 ^ depth
              · by_cases hj2_left : j₂ < lo + 2 ^ depth
                · exact hinj₁ j₁ j₂ hj₁ hj1_left hj₁N hj₂ hj2_left hj₂N hfeq
                · have hprev : f j₂ ∈ t₁.get d (f j₂) := by
                    rw [← hfeq]
                    exact hmem₁ j₁ hj₁ hj1_left hj₁N
                  have hbad := hnone2 j₂ (by omega) (by omega) hj₂N hprev
                  rw [hfold] at hbad
                  cases hbad
              · by_cases hj2_left : j₂ < lo + 2 ^ depth
                · have hprev : f j₁ ∈ t₁.get d (f j₁) := by
                    rw [hfeq]
                    exact hmem₁ j₂ hj₂ hj2_left hj₂N
                  have hbad := hnone2 j₁ (by omega) (by omega) hj₁N hprev
                  rw [hfold] at hbad
                  cases hbad
                · exact hinj_t j₁ j₂ (by omega) (by omega) hj₁N (by omega) (by omega) hj₂N hfeq

/-- Soundness of `buildUniqueBuckets`: if `(buildUniqueBuckets N f depth d).isSome = true` and
`N ≤ 2 ^ depth`, then `f` is injective on `{0, 1, …, N - 1}`. -/
theorem injective_on_range_of_buildUniqueBuckets {N depth d : ℕ} (hN : N ≤ 2 ^ depth)
    (f : ℕ → ℕ) (hok : (buildUniqueBuckets N f depth d).isSome = true) :
    ∀ i j : ℕ, i < N → j < N → f i = f j → i = j := by
  cases h : buildUniqueBuckets N f depth d with
  | none => simp [h] at hok
  | some t =>
      have hsort₀ : ∀ k : ℕ, (BucketTree.empty.get d k).Pairwise (· < ·) := by
        intro k
        rw [BucketTree.get_empty]
        exact List.Pairwise.nil
      have hspec :=
        (foldPow2Option_boundedBucketStep_spec N f d depth 0 .empty hsort₀).2 t h
      intro i j hi hj hfeq
      exact hspec.2.2.2 i j (Nat.zero_le i) (by omega) hi (Nat.zero_le j) (by omega) hj hfeq

/-- Product of `k` entry squares indexed by base-9 digits of `n` from `9`-element `Array ℕ`
tables. -/
def prodFromSqTables : List (Array ℕ) → ℕ → ℕ
  | [], _ => 1
  | t :: ts, n => t[n % 9]! * prodFromSqTables ts (n / 9)

private def encodeGridTuple : (k : ℕ) → (Fin k → Fin 3 × Fin 3) → Fin (9 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, p =>
      let d := 3 * (p 0).1.val + (p 0).2.val
      let rest := encodeGridTuple k (fun i ↦ p i.succ)
      ⟨d + 9 * rest.val, by
        have hd : d < 9 := by omega
        have hr := rest.isLt
        rw [pow_succ']
        omega⟩

private theorem encodeGridTuple_injective :
    ∀ (k : ℕ), Function.Injective (encodeGridTuple k)
  | 0, p, q, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, p, q, h => by
      have hval := congrArg Fin.val h
      simp only [encodeGridTuple] at hval
      have hd1 : 3 * (p 0).1.val + (p 0).2.val < 9 := by omega
      have hd2 : 3 * (q 0).1.val + (q 0).2.val < 9 := by omega
      have hd_eq : 3 * (p 0).1.val + (p 0).2.val = 3 * (q 0).1.val + (q 0).2.val := by omega
      have hr_eq : (encodeGridTuple k (fun i ↦ p i.succ)).val =
          (encodeGridTuple k (fun i ↦ q i.succ)).val := by omega
      have hp0 : p 0 = q 0 := by
        ext <;> omega
      have hsucc : (fun i : Fin k ↦ p i.succ) = (fun i : Fin k ↦ q i.succ) :=
        encodeGridTuple_injective k (Fin.ext hr_eq)
      funext i
      refine Fin.cases hp0 (fun j ↦ congrFun hsucc j) i

private theorem prodFromSqTables_encodeGridTuple :
    ∀ (k : ℕ) (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (tables : Fin k → Array ℕ),
      (∀ i (x y : Fin 3), ((tables i)[3 * x.val + y.val]! : ℤ) = entrySquareArray (A i) x y) →
      ∀ (p : Fin k → Fin 3 × Fin 3),
        (prodFromSqTables (List.ofFn tables) (encodeGridTuple k p).val : ℤ) =
          ∏ i : Fin k, entrySquareArray (A i) (p i).1 (p i).2
  | 0, _, _, _, _ => by simp [prodFromSqTables]
  | k + 1, A, tables, htab, p => by
      rw [List.ofFn_succ, prodFromSqTables, Fin.prod_univ_succ, Nat.cast_mul]
      simp only [encodeGridTuple]
      have hd : 3 * (p 0).1.val + (p 0).2.val < 9 := by omega
      have hmod : (3 * (p 0).1.val + (p 0).2.val +
          9 * (encodeGridTuple k (fun i ↦ p i.succ)).val) % 9 =
          3 * (p 0).1.val + (p 0).2.val := by omega
      have hdiv : (3 * (p 0).1.val + (p 0).2.val +
          9 * (encodeGridTuple k (fun i ↦ p i.succ)).val) / 9 =
          (encodeGridTuple k (fun i ↦ p i.succ)).val := by omega
      rw [hmod, hdiv, htab 0 (p 0).1 (p 0).2,
        prodFromSqTables_encodeGridTuple k (fun i ↦ A i.succ) (fun i ↦ tables i.succ)
          (fun i x y ↦ htab i.succ x y)]

/-- Fast verification of the distinct-product condition of Proposition 6.1 from a concrete list of
`9`-element `Array ℕ` entry-square tables using a `2^depth` binary fold and `2^d`-bucket radix
tree. -/
theorem injective_prod_entrySquareArray_of_tables {k depth d : ℕ} (hpow : 9 ^ k ≤ 2 ^ depth)
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (tables : Fin k → Array ℕ)
    (tabList : List (Array ℕ)) (htabList : tabList = List.ofFn tables)
    (htab : ∀ i (x y : Fin 3), ((tables i)[3 * x.val + y.val]! : ℤ) = entrySquareArray (A i) x y)
    (hok : (buildUniqueBuckets (9 ^ k) (prodFromSqTables tabList) depth d).isSome = true) :
    Function.Injective (fun p : Fin k → Fin 3 × Fin 3 ↦
      ∏ i : Fin k, entrySquareArray (A i) (p i).1 (p i).2) := by
  have hinj := injective_on_range_of_buildUniqueBuckets hpow (prodFromSqTables tabList) hok
  intro p q hpq
  apply encodeGridTuple_injective k
  apply Fin.ext
  apply hinj (encodeGridTuple k p).val (encodeGridTuple k q).val
    (encodeGridTuple k p).isLt (encodeGridTuple k q).isLt
  apply Nat.cast_injective (R := ℤ)
  rw [htabList, prodFromSqTables_encodeGridTuple k A tables htab p,
    prodFromSqTables_encodeGridTuple k A tables htab q]
  exact hpq

/-! ### Proposition 6.1: Properness and the Distinct-Product Condition -/

private def productIndexEquiv {k : ℕ} (L : Matrix.GeneralLinearGroup (Fin k) (ZMod 3)) :
    (Fin (3 ^ k) × Fin (3 ^ k)) ≃ (Fin k → Fin 3 × Fin 3) where
  toFun vw i :=
    (zmodFinEquiv 3 ((L.val *ᵥ (baseDigitsEquiv 3 k).symm vw.1) i),
      zmodFinEquiv 3 (((baseDigitsEquiv 3 k).symm vw.2) i))
  invFun p :=
    (baseDigitsEquiv 3 k (L⁻¹.val *ᵥ fun i ↦ (zmodFinEquiv 3).symm (p i).1),
      baseDigitsEquiv 3 k (fun i ↦ (zmodFinEquiv 3).symm (p i).2))
  left_inv vw := by
    rcases vw with ⟨v, w⟩
    ext <;> simp only [Equiv.symm_apply_apply]
    · congr 1
      have hmul : L⁻¹.val * L.val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Equiv.apply_symm_apply]
    · simp only [Equiv.apply_symm_apply]
  right_inv p := by
    funext i
    dsimp only
    apply Prod.ext
    · simp only [Equiv.symm_apply_apply]
      have hmul : L.val * L⁻¹.val = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Equiv.apply_symm_apply]
    · simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]


/-- **Proposition 6.1 (`prop:properness`)**: For any invertible `L ∈ GL_k(𝔽_3)` and any
`3 × 3` integer matrices `A_1, …, A_k` with entry-square arrays `a_1, …, a_k`, the reindexed
tensor product `M_L(A_1, …, A_k)` is proper if and only if the `9^k` products
`∏_{i=1}^k a_i(x_i, y_i)` are pairwise distinct. -/
theorem isProper_reindexedTensorProd_iff {k : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod 3))
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) :
    IsProper (reindexedTensorProd L A) ↔
      Function.Injective (fun p : Fin k → Fin 3 × Fin 3 ↦
        ∏ i : Fin k, entrySquareArray (A i) (p i).1 (p i).2) := by
  have hsq : ∀ vw : Fin (3 ^ k) × Fin (3 ^ k),
      (reindexedTensorProd L A vw.1 vw.2) ^ 2 =
        ∏ i : Fin k, entrySquareArray (A i)
          (productIndexEquiv L vw i).1 (productIndexEquiv L vw i).2 := by
    intro vw
    simp only [reindexedTensorProd, Matrix.of_apply, Finset.prod_pow, entrySquareArray_apply]
    rfl
  constructor
  · intro hprop p q hpq
    apply (productIndexEquiv L).symm.injective
    apply hprop
    dsimp only
    rw [hsq, hsq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hpq
  · intro hinj vw₁ vw₂ hvw
    apply (productIndexEquiv L).injective
    apply hinj
    dsimp only
    rw [← hsq, ← hsq]
    exact hvw

/-- Second part of **Proposition 6.1 (`prop:properness`)**: if `M_L(A_1, …, A_k)` is proper,
then each factor `A_i` must itself have nine pairwise distinct entry squares. -/
theorem IsProper.factor_of_reindexedTensorProd {k : ℕ}
    {L : Matrix.GeneralLinearGroup (Fin k) (ZMod 3)}
    {A : Fin k → Matrix (Fin 3) (Fin 3) ℤ}
    (hprop : IsProper (reindexedTensorProd L A)) (i : Fin k) :
    IsProper (A i) := by
  have hinj := (isProper_reindexedTensorProd_iff L A).mp hprop
  have hnonzero : ∀ j : Fin k, ∃ xy : Fin 3 × Fin 3, entrySquareArray (A j) xy.1 xy.2 ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos j)
    have h9 : 1 < Fintype.card (Fin k → Fin 3 × Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      calc
        1 < 9 ^ 1 := by norm_num
        _ ≤ 9 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    let p₀ : Fin k → Fin 3 × Fin 3 := fun _ ↦ (0, 0)
    obtain ⟨q, hpq⟩ := Fintype.exists_ne_of_one_lt_card h9 p₀
    have hp0 : (∏ m : Fin k, entrySquareArray (A m) (p₀ m).1 (p₀ m).2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hall (p₀ j))
    have hq0 : (∏ m : Fin k, entrySquareArray (A m) (q m).1 (q m).2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hall (q j))
    exact hpq (hinj (hq0.trans hp0.symm))
  choose base hbase using hnonzero
  intro xy₁ xy₂ hxy
  let p₁ : Fin k → Fin 3 × Fin 3 := Function.update base i xy₁
  let p₂ : Fin k → Fin 3 × Fin 3 := Function.update base i xy₂
  have hprod :
      (∏ j : Fin k, entrySquareArray (A j) (p₁ j).1 (p₁ j).2) =
        (∏ j : Fin k, entrySquareArray (A j) (p₂ j).1 (p₂ j).2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [p₁, p₂, Function.update_self, entrySquareArray_apply]
      exact hxy
    · simp only [p₁, p₂, Function.update_of_ne hj]
  have hp12 : p₁ i = p₂ i := congrFun (hinj hprod) i
  simpa only [p₁, p₂, Function.update_self] using hp12

/-! ### Corollary 3.11 and Theorem 5.2: Reindexings `L_9`, `L_{27}` and Order `3^k` -/

/-- The $3 \times 3$ reindexing matrix `L_{27} = [[0, 0, 1], [1, 1, 0], [1, 2, 0]] ∈ GL_3(𝔽_3)`. -/
def reindexL27 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) where
  val := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => 1
    | 2, 1 => 2
    | 2, 2 => 0
  inv := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 2
    | 0, 2 => 2
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => 0
    | 2, 2 => 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- `L_{27}` satisfies the support criterion `(\star)` over `𝔽_3` (`cor:LL`). -/
theorem satisfiesSupportCriterion_reindexL27 : satisfiesSupportCriterion reindexL27 := by
  intro s hs0 heq
  have hall : ∀ s : Fin 3 → ZMod 3, (∃ i : Fin 3, s i ≠ 0) →
      ∃ i : Fin 3, (((reindexL27.valᵀ *ᵥ s) i = 0) ↔ (s i ≠ 0)) := by
    decide
  have hs_ex : ∃ i : Fin 3, s i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hs0 (funext h0)
  obtain ⟨i, hi⟩ := hall s hs_ex
  have hmem := congrArg (fun S : Set (Fin 3) ↦ i ∈ S) heq
  simp only [mem_vecSupport_iff] at hmem
  tauto

/-- First half of **Corollary 3.11 (`cor:LL`)**: for orthogonality factors `A, B ∈ ℤ^{3×3}` with
constants `γ_A, γ_B` satisfying `γ_A γ_B ≠ 0`, `M_{L_9}(A, B)` is Euler magic of order `9` with
constant `γ_A γ_B`. -/
theorem isEulerMagic_reindexL9 {A B : Matrix (Fin 3) (Fin 3) ℤ} {γA γB : ℤ}
    (hA : IsOrthogonalityFactor A γA) (hB : IsOrthogonalityFactor B γB) :
    IsEulerMagic (reindexedTensorProd reindexL9 ![A, B]) (γA * γB) := by
  have hfac : ∀ i : Fin 2, IsOrthogonalityFactor (![A, B] i) (![γA, γB] i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
  have hprod : (∏ i : Fin 2, ![γA, γB] i) = γA * γB := Fin.prod_univ_two ![γA, γB]
  rw [← hprod]
  exact isEulerMagic_reindexedTensorProd reindexL9 satisfiesSupportCriterion_reindexL9
    ![A, B] ![γA, γB] hfac

/-- Second half of **Corollary 3.11 (`cor:LL`)**: for orthogonality factors `A, B, C ∈ ℤ^{3×3}`
with constants `γ_A, γ_B, γ_C` satisfying `γ_A γ_B γ_C ≠ 0`, `M_{L_{27}}(A, B, C)` is Euler
magic of order `27` with constant `γ_A γ_B γ_C`. -/
theorem isEulerMagic_reindexL27 {A B C : Matrix (Fin 3) (Fin 3) ℤ} {γA γB γC : ℤ}
    (hA : IsOrthogonalityFactor A γA) (hB : IsOrthogonalityFactor B γB)
    (hC : IsOrthogonalityFactor C γC) :
    IsEulerMagic (reindexedTensorProd reindexL27 ![A, B, C]) (γA * γB * γC) := by
  have hfac : ∀ i : Fin 3, IsOrthogonalityFactor (![A, B, C] i) (![γA, γB, γC] i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  have hprod : (∏ i : Fin 3, ![γA, γB, γC] i) = γA * γB * γC := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [← hprod]
  exact isEulerMagic_reindexedTensorProd reindexL27 satisfiesSupportCriterion_reindexL27
    ![A, B, C] ![γA, γB, γC] hfac

private theorem isEulerMagic_submatrix_finCongr {m n : ℕ} (hmn : n = m)
    {M : Matrix (Fin m) (Fin m) ℤ} {γ : ℤ} (hM : IsEulerMagic M γ) :
    IsEulerMagic (M.submatrix (finCongr hmn) (finCongr hmn)) γ := by
  subst hmn
  simpa using hM

private def eulerMagicThreePowMatrix :
    (k : ℕ) → (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) → Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℤ
  | 0, _ => 1
  | 1, _ => 1
  | 2, A => reindexedTensorProd reindexL9 ![A 0, A 1]
  | 3, A => reindexedTensorProd reindexL27 ![A 0, A 1, A 2]
  | m + 4, A =>
      let M₁ := eulerMagicThreePowMatrix (m + 2) (fun i ↦ A ⟨i.val, by omega⟩)
      let M₂ := reindexedTensorProd reindexL9 ![A ⟨m + 2, by omega⟩, A ⟨m + 3, by omega⟩]
      (lexKronecker M₁ M₂).submatrix
        (finCongr (by rw [← pow_add])) (finCongr (by rw [← pow_add]))

private theorem eulerMagicThreePowMatrix_isEulerMagic :
    ∀ (k : ℕ) (_hk : 2 ≤ k) (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (γ : Fin k → ℤ),
      (∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i)) →
      IsEulerMagic (eulerMagicThreePowMatrix k A) (∏ i : Fin k, γ i)
  | 0, hk, _, _, _ => by omega
  | 1, hk, _, _, _ => by omega
  | 2, _, A, γ, hA => by
      rw [Fin.prod_univ_two]
      exact isEulerMagic_reindexL9 (hA 0) (hA 1)
  | 3, _, A, γ, hA => by
      rw [Fin.prod_univ_three]
      exact isEulerMagic_reindexL27 (hA 0) (hA 1) (hA 2)
  | m + 4, _, A, γ, hA => by
      let A₁ : Fin (m + 2) → Matrix (Fin 3) (Fin 3) ℤ := fun i ↦ A ⟨i.val, by omega⟩
      let γ₁ : Fin (m + 2) → ℤ := fun i ↦ γ ⟨i.val, by omega⟩
      let γ₂ : ℤ := γ ⟨m + 2, by omega⟩ * γ ⟨m + 3, by omega⟩
      have hsplit : (∏ i : Fin (m + 4), γ i) = (∏ i : Fin (m + 2), γ₁ i) * γ₂ := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        exact mul_assoc _ _ _
      have hM₁ : IsEulerMagic (eulerMagicThreePowMatrix (m + 2) A₁) (∏ i : Fin (m + 2), γ₁ i) :=
        eulerMagicThreePowMatrix_isEulerMagic (m + 2) (by omega) A₁ γ₁
          (fun i ↦ hA ⟨i.val, by omega⟩)
      have hM₂ :
          IsEulerMagic
            (reindexedTensorProd reindexL9 ![A ⟨m + 2, by omega⟩, A ⟨m + 3, by omega⟩]) γ₂ :=
        isEulerMagic_reindexL9 (hA ⟨m + 2, by omega⟩) (hA ⟨m + 3, by omega⟩)
      have hkron := IsEulerMagic.lexKronecker hM₁ hM₂
      rw [hsplit]
      exact isEulerMagic_submatrix_finCongr (by rw [← pow_add]) hkron

/-- **Theorem 5.2 (`thm:general`)**: For every `k ≥ 2` and any orthogonality factors
`A_1, …, A_k ∈ ℤ^{3×3}` with constants `γ_1, …, γ_k` whose product `γ = ∏_i γ_i` is nonzero,
there exists an Euler magic matrix of order `3^k` with constant `γ`. -/
theorem exists_eulerMagic_three_pow_prod {k : ℕ} (hk : 2 ≤ k)
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (γ : Fin k → ℤ)
    (hA : ∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i))
    (_hγ : (∏ i : Fin k, γ i) ≠ 0) :
    ∃ M : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℤ, IsEulerMagic M (∏ i : Fin k, γ i) :=
  ⟨eulerMagicThreePowMatrix k A, eulerMagicThreePowMatrix_isEulerMagic k hk A γ hA⟩

/-! ### Examples 2.3 and 3.3, and Theorem 4.1 (Order-9 Proper Witness) -/

/-- First order-3 orthogonality factor `A` from Example 2.3 (`ex:factors`), with constant
`3249 = 57^2`. -/
def factorA9 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 28 | 0, 1 => 47 | 0, 2 => 16
    | 1, 0 => 44 | 1, 1 => -32 | 1, 2 => 17
    | 2, 0 => 23 | 2, 1 => 4 | 2, 2 => -52

/-- Second order-3 orthogonality factor `B` from Example 2.3 (`ex:factors`), with constant
`9025 = 95^2`. -/
def factorB9 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 75 | 0, 1 => 54 | 0, 2 => 22
    | 1, 0 => 50 | 1, 1 => -78 | 1, 2 => 21
    | 2, 0 => 30 | 2, 1 => -5 | 2, 2 => -90

private def sqTableA9 : Array ℕ := #[784, 2209, 256, 1936, 1024, 289, 529, 16, 2704]

private def sqTableB9 : Array ℕ := #[5625, 2916, 484, 2500, 6084, 441, 900, 25, 8100]

private theorem distinct_products_factorA9_factorB9 :
    Function.Injective (fun p : Fin 2 → Fin 3 × Fin 3 ↦
      ∏ i : Fin 2, entrySquareArray (![factorA9, factorB9] i) (p i).1 (p i).2) := by
  refine injective_prod_entrySquareArray_of_tables (depth := 7) (d := 8) (by decide)
    ![factorA9, factorB9] ![sqTableA9, sqTableB9] [sqTableA9, sqTableB9] rfl ?_ (by decide)
  intro i x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;> decide

private theorem unique_const_three {A : Matrix (Fin 3) (Fin 3) ℤ} {γ₁ γ₂ : ℤ}
    (h1 : IsOrthogonalityFactor A γ₁) (h2 : IsOrthogonalityFactor A γ₂) :
    γ₁ = γ₂ := by
  have h := congrFun (congrFun (h1.2.symm.trans h2.2) 0) 0
  simpa using h

private theorem unique_const_nine {A : Matrix (Fin 9) (Fin 9) ℤ} {γ₁ γ₂ : ℤ}
    (h1 : IsOrthogonalityFactor A γ₁) (h2 : IsOrthogonalityFactor A γ₂) :
    γ₁ = γ₂ := by
  have h := congrFun (congrFun (h1.2.symm.trans h2.2) 0) 0
  simpa using h

/-- Verification of Example 2.3 (`ex:factors`): `factorA9` is an orthogonality factor with
constant `3249 = 57^2` and has nine pairwise distinct entry squares, yet is not Euler magic
(its main-diagonal square-sum is `4512 ≠ 3249`). -/
theorem isOrthogonalityFactor_factorA9 : IsOrthogonalityFactor factorA9 3249 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isProper_factorA9 : IsProper factorA9 := by
  intro p q hpq
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp_all [factorA9]

theorem not_isEulerMagic_factorA9 (γ : ℤ) : ¬ IsEulerMagic factorA9 γ := by
  intro hM
  have horth := unique_const_three isOrthogonalityFactor_factorA9 hM.isOrthogonalityFactor
  have hdiag : (∑ i : Fin 3, (factorA9 i i) ^ 2) = 4512 := by decide
  have hmain := hM.2.2.1
  omega

/-- Verification of Example 2.3 (`ex:factors`): `factorB9` is an orthogonality factor with
constant `9025 = 95^2` and has nine pairwise distinct entry squares, yet is not Euler magic
(its main-diagonal square-sum is `19809 ≠ 9025`). -/
theorem isOrthogonalityFactor_factorB9 : IsOrthogonalityFactor factorB9 9025 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isProper_factorB9 : IsProper factorB9 := by
  intro p q hpq
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp_all [factorB9]

theorem not_isEulerMagic_factorB9 (γ : ℤ) : ¬ IsEulerMagic factorB9 γ := by
  intro hM
  have horth := unique_const_three isOrthogonalityFactor_factorB9 hM.isOrthogonalityFactor
  have hdiag : (∑ i : Fin 3, (factorB9 i i) ^ 2) = 19809 := by decide
  have hmain := hM.2.2.1
  omega

/-- Quaternion parametrization correspondence from Example 2.3 (`ex:factors`): `factorA9` and
`factorB9` arise from `R(-6, -4, -2, -1)` and `R(-7, -6, -3, -1)` modulo transposition,
permutations of rows/columns, and sign changes. -/
theorem factorA9_and_factorB9_quaternion_correspondence :
    let σA : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
    let τA : Fin 3 → Fin 3 := fun j ↦ match j with | 0 => 1 | 1 => 0 | 2 => 2
    let τB : Fin 3 → Fin 3 := fun j ↦ match j with | 0 => 0 | 1 => 2 | 2 => 1
    let sr : Fin 3 → ℤ := fun i ↦ match i with | 0 => 1 | 1 => -1 | 2 => 1
    let sc : Fin 3 → ℤ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => -1
    let sb : Fin 3 → ℤ := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => -1
    (factorA9 = Matrix.of fun i j ↦
      sr i * sc j * (quaternionRotation (-6) (-4) (-2) (-1)).transpose (σA i) (τA j)) ∧
    (factorB9 = Matrix.of fun i j ↦
      sb i * quaternionRotation (-7) (-6) (-3) (-1) i (τB j)) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Verification of **Example 3.3 (`ex:necessary`)**: the plain lexicographic Kronecker product
`factorA9 ⊗ factorB9` satisfies `(A ⊗ B)(A ⊗ B)ᵀ = 29322225 • I` and is proper, but fails both
diagonal square-sum conditions (`89378208` and `13509612`), hence is not Euler magic. -/
theorem lexKronecker_factorA9_factorB9_orth_and_proper :
    IsOrthogonalityFactor (lexKronecker factorA9 factorB9) 29322225 ∧
      IsProper (lexKronecker factorA9 factorB9) := by
  refine ⟨?_, ?_⟩
  · rw [isOrthogonalityFactor_iff]
    refine ⟨by norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · let φ : Fin 9 × Fin 9 → (Fin 2 → Fin 3 × Fin 3) := fun p ↦
      ![(((finProdFinEquiv (m := 3) (n := 3)).symm p.1).1,
         ((finProdFinEquiv (m := 3) (n := 3)).symm p.2).1),
        (((finProdFinEquiv (m := 3) (n := 3)).symm p.1).2,
         ((finProdFinEquiv (m := 3) (n := 3)).symm p.2).2)]
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      have h0 : φ p 0 = φ q 0 := congrFun hpq 0
      have h1 : φ p 1 = φ q 1 := congrFun hpq 1
      have h0' :
          (((finProdFinEquiv (m := 3) (n := 3)).symm p.1).1,
            ((finProdFinEquiv (m := 3) (n := 3)).symm p.2).1) =
          (((finProdFinEquiv (m := 3) (n := 3)).symm q.1).1,
            ((finProdFinEquiv (m := 3) (n := 3)).symm q.2).1) := h0
      have h1' :
          (((finProdFinEquiv (m := 3) (n := 3)).symm p.1).2,
            ((finProdFinEquiv (m := 3) (n := 3)).symm p.2).2) =
          (((finProdFinEquiv (m := 3) (n := 3)).symm q.1).2,
            ((finProdFinEquiv (m := 3) (n := 3)).symm q.2).2) := h1
      have hp1 : (finProdFinEquiv (m := 3) (n := 3)).symm p.1 =
          (finProdFinEquiv (m := 3) (n := 3)).symm q.1 :=
        Prod.ext (Prod.mk.inj h0').1 (Prod.mk.inj h1').1
      have hp2 : (finProdFinEquiv (m := 3) (n := 3)).symm p.2 =
          (finProdFinEquiv (m := 3) (n := 3)).symm q.2 :=
        Prod.ext (Prod.mk.inj h0').2 (Prod.mk.inj h1').2
      exact Prod.ext
        ((finProdFinEquiv (m := 3) (n := 3)).symm.injective hp1)
        ((finProdFinEquiv (m := 3) (n := 3)).symm.injective hp2)
    have hsq : ∀ p : Fin 9 × Fin 9,
        (lexKronecker factorA9 factorB9 p.1 p.2) ^ 2 =
          ∏ i : Fin 2, entrySquareArray (![factorA9, factorB9] i) (φ p i).1 (φ p i).2 := by
      intro p
      simp only [lexKronecker, Matrix.of_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_two,
        entrySquareArray_apply, φ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    intro p q hpq
    apply hφ_inj
    apply distinct_products_factorA9_factorB9
    dsimp only
    rw [← hsq p, ← hsq q]
    exact hpq

theorem lexKronecker_factorA9_factorB9_not_eulerMagic :
    (∑ i : Fin 9, (lexKronecker factorA9 factorB9 i i) ^ 2) = 89378208 ∧
      (∑ i : Fin 9, (lexKronecker factorA9 factorB9 i i.rev) ^ 2) = 13509612 ∧
      ∀ γ : ℤ, ¬ IsEulerMagic (lexKronecker factorA9 factorB9) γ := by
  have hmain : (∑ i : Fin 9, (lexKronecker factorA9 factorB9 i i) ^ 2) = 89378208 := by decide
  have hanti : (∑ i : Fin 9, (lexKronecker factorA9 factorB9 i i.rev) ^ 2) = 13509612 := by
    decide
  refine ⟨hmain, hanti, fun γ hM ↦ ?_⟩
  have hconst : 29322225 = γ :=
    unique_const_nine lexKronecker_factorA9_factorB9_orth_and_proper.1 hM.isOrthogonalityFactor
  have hm := hM.2.2.1
  rw [hmain] at hm
  omega

/-- The explicit $9 \times 9$ matrix `M_9` displayed in **Theorem 4.1 (`thm:nine`)**. -/
def explicitMatrixM9 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2100 | 0, 1 => 1512 | 0, 2 => 616
    | 0, 3 => 3525 | 0, 4 => 2538 | 0, 5 => 1034
    | 0, 6 => 1200 | 0, 7 => 864 | 0, 8 => 352
    | 1, 0 => 2200 | 1, 1 => -3432 | 1, 2 => 924
    | 1, 3 => -1600 | 1, 4 => 2496 | 1, 5 => -672
    | 1, 6 => 850 | 1, 7 => -1326 | 1, 8 => 357
    | 2, 0 => 690 | 2, 1 => -115 | 2, 2 => -2070
    | 2, 3 => 120 | 2, 4 => -20 | 2, 5 => -360
    | 2, 6 => -1560 | 2, 7 => 260 | 2, 8 => 4680
    | 3, 0 => 1320 | 3, 1 => -220 | 3, 2 => -3960
    | 3, 3 => -960 | 3, 4 => 160 | 3, 5 => 2880
    | 3, 6 => 510 | 3, 7 => -85 | 3, 8 => -1530
    | 4, 0 => 1725 | 4, 1 => 1242 | 4, 2 => 506
    | 4, 3 => 300 | 4, 4 => 216 | 4, 5 => 88
    | 4, 6 => -3900 | 4, 7 => -2808 | 4, 8 => -1144
    | 5, 0 => 1400 | 5, 1 => -2184 | 5, 2 => 588
    | 5, 3 => 2350 | 5, 4 => -3666 | 5, 5 => 987
    | 5, 6 => 800 | 5, 7 => -1248 | 5, 8 => 336
    | 6, 0 => 1150 | 6, 1 => -1794 | 6, 2 => 483
    | 6, 3 => 200 | 6, 4 => -312 | 6, 5 => 84
    | 6, 6 => -2600 | 6, 7 => 4056 | 6, 8 => -1092
    | 7, 0 => 840 | 7, 1 => -140 | 7, 2 => -2520
    | 7, 3 => 1410 | 7, 4 => -235 | 7, 5 => -4230
    | 7, 6 => 480 | 7, 7 => -80 | 7, 8 => -1440
    | 8, 0 => 3300 | 8, 1 => 2376 | 8, 2 => 968
    | 8, 3 => -2400 | 8, 4 => -1728 | 8, 5 => -704
    | 8, 6 => 1275 | 8, 7 => 918 | 8, 8 => 374

/-- Identification in **Theorem 4.1 (`thm:nine`)**:
`M_{L_9}(factorA9, factorB9) = explicitMatrixM9`. -/
theorem reindexedTensorProd_reindexL9_eq_explicitMatrixM9 :
    reindexedTensorProd reindexL9 ![factorA9, factorB9] = explicitMatrixM9 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `explicitMatrixM9` is Euler magic of order `9` with constant `29322225 = 5415^2`. -/
theorem isEulerMagic_explicitMatrixM9 :
    IsEulerMagic explicitMatrixM9 29322225 ∧ (29322225 : ℤ) = 5415 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  rw [← reindexedTensorProd_reindexL9_eq_explicitMatrixM9]
  have h := isEulerMagic_reindexL9 isOrthogonalityFactor_factorA9 isOrthogonalityFactor_factorB9
  simpa only [show (3249 : ℤ) * 9025 = 29322225 by norm_num] using h

/-- `explicitMatrixM9` is proper (`81` pairwise distinct entry squares). -/
theorem isProper_explicitMatrixM9 : IsProper explicitMatrixM9 := by
  rw [← reindexedTensorProd_reindexL9_eq_explicitMatrixM9, isProper_reindexedTensorProd_iff]
  exact distinct_products_factorA9_factorB9

/-- The entries of `explicitMatrixM9` have greatest common divisor `1`. -/
theorem gcd_entries_explicitMatrixM9_eq_one (d : ℕ)
    (hd : ∀ i j : Fin 9, (d : ℤ) ∣ explicitMatrixM9 i j) : d = 1 := by
  have h00 : d ∣ 2100 := Int.natCast_dvd.mp (hd 0 0)
  have h22 : d ∣ 2070 := Int.natCast_dvd.mp (hd 2 2)
  have h12 : d ∣ 924 := Int.natCast_dvd.mp (hd 1 2)
  have h18 : d ∣ 357 := Int.natCast_dvd.mp (hd 1 8)
  have h02 : d ∣ 616 := Int.natCast_dvd.mp (hd 0 2)
  have hg : d ∣ Nat.gcd 2100 (Nat.gcd 2070 (Nat.gcd 924 (Nat.gcd 357 616))) :=
    Nat.dvd_gcd h00 (Nat.dvd_gcd h22 (Nat.dvd_gcd h12 (Nat.dvd_gcd h18 h02)))
  norm_num at hg
  exact hg

/-- **Theorem 4.1 (`thm:nine`)**: A proper Euler magic matrix of order `9` exists (with constant
`29322225 = 5415^2` and coprime entries). -/
theorem exists_proper_eulerMagic_9 :
    ∃ (M : Matrix (Fin 9) (Fin 9) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨explicitMatrixM9, 29322225, isEulerMagic_explicitMatrixM9.1, isProper_explicitMatrixM9⟩

/-! ### Section 9 Open-Problem Reduction -/

private def supportCriterionGLThreePow :
    (k : ℕ) → Matrix.GeneralLinearGroup (Fin k) (ZMod 3)
  | 0 => 1
  | 1 => 1
  | 2 => reindexL9
  | 3 => reindexL27
  | m + 4 =>
      let L₁ := supportCriterionGLThreePow (m + 2)
      let L₂ := reindexL9
      let e : Fin (m + 4) ≃ Fin ((m + 2) + 2) := finCongr (by omega)
      ⟨(directSumGL L₁ L₂).val.submatrix e e,
        (directSumGL L₁ L₂)⁻¹.val.submatrix e e,
        by
          rw [Matrix.submatrix_mul_equiv _ _ e e e, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, Matrix.submatrix_one_equiv],
        by
          rw [Matrix.submatrix_mul_equiv _ _ e e e, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.submatrix_one_equiv]⟩

private theorem supportCriterionGLThreePow_satisfies :
    ∀ (k : ℕ) (_hk : 2 ≤ k), satisfiesSupportCriterion (supportCriterionGLThreePow k)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => satisfiesSupportCriterion_reindexL9
  | 3, _ => satisfiesSupportCriterion_reindexL27
  | m + 4, _ => by
      have h12 : satisfiesSupportCriterion
          (directSumGL (supportCriterionGLThreePow (m + 2)) reindexL9) :=
        (satisfiesSupportCriterion_directSumGL_iff
          (supportCriterionGLThreePow (m + 2)) reindexL9).mpr
          ⟨supportCriterionGLThreePow_satisfies (m + 2) (by omega),
            satisfiesSupportCriterion_reindexL9⟩
      intro s hs0 heq
      let e : Fin (m + 4) ≃ Fin ((m + 2) + 2) := finCongr (by omega)
      let s' : Fin ((m + 2) + 2) → ZMod 3 := fun idx ↦ s (e.symm idx)
      have hs'0 : s' ≠ 0 := by
        intro h0
        apply hs0
        ext i
        simpa [s', e] using congrFun h0 (e i)
      have heq' :
          vecSupport
            ((directSumGL (supportCriterionGLThreePow (m + 2)) reindexL9).val.transpose *ᵥ s') =
            vecSupport s' := by
        ext idx
        have hidx := congrArg (fun S : Set (Fin (m + 4)) ↦ e.symm idx ∈ S) heq
        simp only [mem_vecSupport_iff, s', supportCriterionGLThreePow, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.submatrix_apply] at hidx ⊢
        rw [← Equiv.sum_comp e]
        simpa [e] using hidx
      exact h12 s' hs'0 heq'

/-- **Section 9 Reduction (`sec:open`)**: For any `k ≥ 2`, the existence of `k` orthogonality
factors of order `3` whose `9^k` entry-square products are pairwise distinct implies the existence
of a proper Euler magic matrix of order `3^k`. -/
theorem exists_proper_eulerMagic_three_pow_of_distinctProducts {k : ℕ} (hk : 2 ≤ k)
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (γ : Fin k → ℤ)
    (hA : ∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i))
    (hdist : Function.Injective (fun p : Fin k → Fin 3 × Fin 3 ↦
      ∏ i : Fin k, entrySquareArray (A i) (p i).1 (p i).2)) :
    ∃ (M : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℤ) (γ' : ℤ), IsEulerMagic M γ' ∧ IsProper M := by
  let L := supportCriterionGLThreePow k
  have hL := supportCriterionGLThreePow_satisfies k hk
  refine ⟨reindexedTensorProd L A, ∏ i : Fin k, γ i,
    isEulerMagic_reindexedTensorProd L hL A γ hA, ?_⟩
  exact (isProper_reindexedTensorProd_iff L A).mpr hdist

end Papers.arxiv_2609_05530
