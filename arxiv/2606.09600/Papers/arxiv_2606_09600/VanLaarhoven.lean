module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.VanLaarhovenData
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Explicit van Laarhoven Covering Code Certificates

Formalizes Section 8 (`sec:casestudy`) and Section 9.3 (`subsec:db-vlaarhoven-integration`) of
`arXiv:2606.09600v1`, proving `K_3(6, 1) ≤ 73`, `K_3(7, 1) ≤ 186`, and `K_3(8, 1) ≤ 486` under
standard Lean axioms without `native_decide`.

## Main declarations
* `Papers.arxiv_2606_09600.ExplicitQaryUpper`, `.toUpper`, `.minCoveringCard_le`,
  `liftCosetCode`, `coversFinset_liftCosetCode`, `blokhuisLamCode`,
  `coversFinset_blokhuisLamCode`, `vanLaarhoven6Explicit`, `vanLaarhoven6Upper_valid`,
  `vanLaarhoven7Explicit`, `vanLaarhoven7Upper_valid`, `vanLaarhoven8Explicit`,
  `vanLaarhoven8Upper_valid`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 8, Section 9.3, Appendix A.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

section ExplicitCertificates

/-- An explicit `q`-ary covering-code certificate of length `n`, radius `r`, and size `≤ k`. -/
structure ExplicitQaryUpper (q n r k : ℕ) : Type where
  /-- Explicit finite set of codewords. -/ code : Finset (QaryWord q n)
  /-- Upper bound on code cardinality. -/ card_le : code.card ≤ k
  /-- Proof that `code` covers `QaryWord q n` at radius `r`. -/ covers : CoversFinset code r

/-- Project an explicit covering-code certificate to a `QaryKUpper` bound. -/
theorem ExplicitQaryUpper.toUpper {q n r k : ℕ} (e : ExplicitQaryUpper q n r k) :
    QaryKUpper q n r k := (qaryKUpper_def q n r k).mpr ⟨e.code, e.card_le, e.covers⟩

/-- Extract a `TauCeti.minCoveringCard` upper bound from an explicit certificate when `1 ≤ q`. -/
theorem ExplicitQaryUpper.minCoveringCard_le {q : ℕ} (hq : 1 ≤ q) {n r k : ℕ}
    (e : ExplicitQaryUpper q n r k) : TauCeti.minCoveringCard q n r ≤ k :=
  (qaryKUpper_iff_minCoveringCard_le hq n r k).mp e.toUpper

/-- Build an `ExplicitQaryUpper 3 n 1 k` certificate from a `TernaryTrie` code and move tree. -/
def ExplicitQaryUpper.ofTernaryTrie {n k : ℕ} (code : TernaryTrie Bool n)
    (moves : TernaryTrie (CoverMove n) n) (hcard : code.countLeaves ≤ k)
    (hcov : moves.checkAll code = true) : ExplicitQaryUpper 3 n 1 k :=
  ⟨code.toFinset, code.card_toFinset_le.trans hcard, TernaryTrie.coversFinset_of_checkAll hcov⟩

end ExplicitCertificates

section CosetLifting

/-- Lift a length-`n` coset representative `r` by shift `c : Fin 3` along `(1, ..., 1)`. -/
def liftCosetWord {n : ℕ} (r : QaryWord 3 n) (c : Fin 3) : QaryWord 3 (n + 1) :=
  fun i ↦ if h : i.1 < n then addMod3 (r ⟨i.1, h⟩) c else c

/-- Definitional expansion of `liftCosetWord`. -/
theorem liftCosetWord_def {n : ℕ} (r : QaryWord 3 n) (c : Fin 3) :
    liftCosetWord r c = fun i ↦ if h : i.1 < n then addMod3 (r ⟨i.1, h⟩) c else c := by rfl

/-- Code obtained by lifting every `r ∈ R` through all three shifts `c ∈ Fin 3`. -/
def liftCosetCode {n : ℕ} (R : Finset (QaryWord 3 n)) : Finset (QaryWord 3 (n + 1)) :=
  (R ×ˢ (Finset.univ : Finset (Fin 3))).image fun p ↦ liftCosetWord p.1 p.2

/-- Cardinality of `liftCosetCode R` is at most `3 * R.card`. -/
theorem card_liftCosetCode_le {n : ℕ} (R : Finset (QaryWord 3 n)) :
    (liftCosetCode R).card ≤ 3 * R.card :=
  Finset.card_image_le.trans (by simp [Finset.card_product, Nat.mul_comm])

/-- General 1-coset lifting lemma for `liftCosetCode R` at radius `1`. -/
theorem coversFinset_liftCosetCode {n : ℕ} {R : Finset (QaryWord 3 n)}
    (hR : ∀ y : QaryWord 3 n, (∃ r ∈ R, dist y r ≤ 1) ∨
      (∃ r ∈ R, (∀ i, y i = addMod3 (r i) 1) ∨ (∀ i, y i = addMod3 (r i) 2))) :
    CoversFinset (liftCosetCode R) 1 := by
  rw [coversFinset_def]; intro x
  let c : Fin 3 := x ⟨n, Nat.lt_succ_self n⟩
  let y : QaryWord 3 n := fun i ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - c
  have hmem (r) (hr : r ∈ R) (s : Fin 3) : liftCosetWord r s ∈ liftCosetCode R :=
    Finset.mem_image.mpr ⟨(r, s), Finset.mem_product.mpr ⟨hr, Finset.mem_univ s⟩, rfl⟩
  rcases hR y with ⟨r, hr, hdist⟩ | ⟨r, hr, h12⟩
  · refine ⟨liftCosetWord r c, hmem r hr c, ?_⟩; rw [dist_eq_card_filter]
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i ≠ liftCosetWord r c i) ⊆
        (Finset.univ.filter fun j : Fin n ↦ y j ≠ r j).image Fin.castSucc := by
      intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_image]
      refine Fin.lastCases (fun h ↦ False.elim (h ?_)) (fun j h ↦ ?_) i hi.2
      · simp [liftCosetWord, c, Fin.last]
      · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ h ?_⟩, rfl⟩
        rw [show j.castSucc = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ from rfl]
        simpa [liftCosetWord, j.isLt, y, sub_add_cancel] using congrArg (· + c) heq
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simpa [dist_eq_card_filter] using hdist))
  · obtain ⟨a, ha⟩ : ∃ a : Fin 3, ∀ i, y i = addMod3 (r i) a :=
      h12.elim (fun h1 ↦ ⟨1, h1⟩) (fun h2 ↦ ⟨2, h2⟩)
    refine ⟨_, hmem r hr (c + a), dist_le_one_of_eq_ne ⟨n, Nat.lt_succ_self n⟩ fun i hne ↦ ?_⟩
    have hlt : i.1 < n := by have : i.1 ≠ n := fun h ↦ hne (Fin.ext h); have := i.isLt; omega
    simpa [y, liftCosetWord, hlt, sub_add_cancel, add_assoc, add_comm a c] using
      congrArg (· + c) (ha ⟨i.1, hlt⟩)

/-- Build an `ExplicitQaryUpper 3 (n + 1) 1 (3 * k)` certificate from a coset trie. -/
def ExplicitQaryUpper.ofCosetTrie {n k : ℕ} (R : TernaryTrie Bool n)
    (moves : TernaryTrie (CosetMove n) n) (hcard : R.countLeaves ≤ k)
    (hcov : moves.checkCosetAll R = true) : ExplicitQaryUpper 3 (n + 1) 1 (3 * k) :=
  ⟨liftCosetCode R.toFinset, (card_liftCosetCode_le _).trans
    (Nat.mul_le_mul_left 3 (R.card_toFinset_le.trans hcard)),
    coversFinset_liftCosetCode (TernaryTrie.coset_hypothesis_of_checkCosetAll hcov)⟩

end CosetLifting

section BlokhuisLam

/-- Concatenate `u : QaryWord 3 k` and `v : QaryWord 3 m` into `QaryWord 3 (k + m)`. -/
def joinWord {k m : ℕ} (u : QaryWord 3 k) (v : QaryWord 3 m) : QaryWord 3 (k + m) :=
  fun i ↦ if h : i.1 < k then u ⟨i.1, h⟩ else v ⟨i.1 - k, by omega⟩

/-- Definitional expansion of `joinWord`. -/
theorem joinWord_def {k m : ℕ} (u : QaryWord 3 k) (v : QaryWord 3 m) :
    joinWord u v = fun i ↦ if h : i.1 < k then u ⟨i.1, h⟩ else v ⟨i.1 - k, by omega⟩ := by rfl

private def mulVecZ3 {k m : ℕ} (B : Matrix (Fin k) (Fin m) (Fin 3)) (y : QaryWord 3 m) :
    Fin k → Fin 3 := Matrix.mulVec (B : Matrix (Fin k) (Fin m) (ZMod 3)) (y : Fin m → ZMod 3)

/-- Blokhuis--Lam code `C = {(s - B y, y) : s ∈ S, y ∈ (Fin 3)^m}` for `[I_k | B]` and `S`. -/
def blokhuisLamCode {k m : ℕ} (B : Matrix (Fin k) (Fin m) (Fin 3))
    (S : Finset (Fin k → Fin 3)) : Finset (QaryWord 3 (k + m)) :=
  (S ×ˢ (Finset.univ : Finset (QaryWord 3 m))).image fun p ↦
    joinWord (fun i ↦ p.1 i - mulVecZ3 B p.2 i) p.2

/-- Cardinality of `blokhuisLamCode B S` is at most `S.card * 3 ^ m`. -/
theorem card_blokhuisLamCode_le {k m : ℕ} (B : Matrix (Fin k) (Fin m) (Fin 3))
    (S : Finset (Fin k → Fin 3)) : (blokhuisLamCode B S).card ≤ S.card * 3 ^ m :=
  Finset.card_image_le.trans (by simp [Finset.card_product])

private lemma fin_sub_add_eq {k m : ℕ} {i : Fin (k + m)} (h : ¬ i.1 < k) :
    i = ⟨i.1 - k + k, by have := i.isLt; omega⟩ :=
  Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt h)).symm

private lemma mulVecZ3_add_single {k m : ℕ} (B : Matrix (Fin k) (Fin m) (Fin 3))
    (y : QaryWord 3 m) (j : Fin m) (a : Fin 3) (i : Fin k) :
    mulVecZ3 B (fun t ↦ y t + if t = j then a else 0) i = mulVecZ3 B y i + a * B i j := by
  change Matrix.mulVec (B : Matrix (Fin k) (Fin m) (ZMod 3))
      (fun t ↦ (y t : ZMod 3) + if t = j then (a : ZMod 3) else 0) i =
    Matrix.mulVec (B : Matrix (Fin k) (Fin m) (ZMod 3)) y i + (a : ZMod 3) * B i j
  simp only [Matrix.mulVec, dotProduct, mul_add]
  rw [Finset.sum_add_distrib]; congr 1; simp [mul_ite, mul_comm]

/-- General Blokhuis--Lam syndrome-covering theorem at Hamming radius `1`. -/
theorem coversFinset_blokhuisLamCode {k m : ℕ} (B : Matrix (Fin k) (Fin m) (Fin 3))
    (S : Finset (Fin k → Fin 3))
    (hS : ∀ z : Fin k → Fin 3, z ∈ S ∨
      (∃ j : Fin k, ∃ a : Fin 3, (fun i ↦ addMod3 (z i) (if i = j then a else 0)) ∈ S) ∨
      (∃ j : Fin m, ∃ a : Fin 3, (fun i ↦ addMod3 (z i) (a * B i j)) ∈ S)) :
    CoversFinset (blokhuisLamCode B S) 1 := by
  rw [coversFinset_def]; intro x
  let x₀ : Fin k → Fin 3 := fun i ↦ x ⟨i.1, by omega⟩
  let y : QaryWord 3 m := fun i ↦ x ⟨i.1 + k, by omega⟩
  let z : Fin k → Fin 3 := fun i ↦ x₀ i + mulVecZ3 B y i
  have hmem (s) (hs : s ∈ S) (y' : QaryWord 3 m) :
      joinWord (fun i ↦ s i - mulVecZ3 B y' i) y' ∈ blokhuisLamCode B S :=
    Finset.mem_image.mpr ⟨(s, y'), Finset.mem_product.mpr ⟨hs, Finset.mem_univ y'⟩, rfl⟩
  rcases hS z with hz | ⟨j, a, hj⟩ | ⟨j, a, hj⟩
  · refine ⟨_, hmem z hz y, ?_⟩
    suffices h : joinWord (fun i ↦ z i - mulVecZ3 B y i) y = x by simp [h]
    funext i; by_cases hlt : i.1 < k
    · simp [joinWord, hlt, z, x₀]
    · simp only [joinWord, hlt, dite_false, y]; exact congrArg x (fin_sub_add_eq hlt).symm
  · refine ⟨_, hmem _ hj y, dist_le_one_of_eq_ne ⟨j.1, by omega⟩ fun i hne ↦ ?_⟩
    by_cases hlt : i.1 < k
    · have hij : (⟨i.1, hlt⟩ : Fin k) ≠ j :=
        fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      simp [joinWord, hlt, hij, addMod3_eq, z, x₀]
    · simp only [joinWord, hlt, dite_false, y]; exact congrArg x (fin_sub_add_eq hlt)
  · let y' : QaryWord 3 m := fun t ↦ y t + if t = j then a else 0
    refine ⟨_, hmem _ hj y', dist_le_one_of_eq_ne ⟨j.1 + k, by omega⟩ fun i hne ↦ ?_⟩
    by_cases hlt : i.1 < k
    · simp [joinWord, hlt, addMod3_eq, y', mulVecZ3_add_single, z, x₀, add_assoc]
    · have hij : (⟨i.1 - k, by have := i.isLt; omega⟩ : Fin m) ≠ j := fun h ↦
        hne (Fin.ext (Nat.eq_add_of_sub_eq (Nat.le_of_not_lt hlt)
          (congrArg (Fin.val : Fin m → ℕ) h)))
      simp only [joinWord, hlt, dite_false, y', hij, ite_false, add_zero, y]
      exact congrArg x (fin_sub_add_eq hlt)

end BlokhuisLam

section VanLaarhovenBounds

/-- Explicit certificate witnessing `K_3(6, 1) ≤ 73`. -/
def vanLaarhoven6Explicit : ExplicitQaryUpper 3 6 1 73 :=
  ⟨vanLaarhoven6Code, vanLaarhoven6Code_card_le, vanLaarhoven6Code_covers⟩

/-- Certified upper bound `K_3(6, 1) ≤ 73`. -/
theorem vanLaarhoven6Upper_valid : QaryKUpper 3 6 1 73 := vanLaarhoven6Explicit.toUpper

/-- Explicit 186-word ternary covering code for `K_3(7, 1) ≤ 186` obtained by 1-coset lifting. -/
def vanLaarhoven7Code : Finset (QaryWord 3 7) := liftCosetCode vanLaarhoven7RepsTrie.toFinset

/-- Explicit certificate witnessing `K_3(7, 1) ≤ 186`. -/
def vanLaarhoven7Explicit : ExplicitQaryUpper 3 7 1 186 where
  code := vanLaarhoven7Code
  card_le := (card_liftCosetCode_le _).trans (Nat.mul_le_mul_left 3 vanLaarhoven7RepsTrie_card_le)
  covers := coversFinset_liftCosetCode vanLaarhoven7RepsTrie_coset_covers

/-- Certified upper bound `K_3(7, 1) ≤ 186`. -/
theorem vanLaarhoven7Upper_valid : QaryKUpper 3 7 1 186 := vanLaarhoven7Explicit.toUpper

/-- The `4 × 4` block `B` of the Blokhuis--Lam parity-check matrix `A = [I_4 | B]`. -/
def vanLaarhoven8B : Matrix (Fin 4) (Fin 4) (Fin 3) :=
  Matrix.of ![![1, 1, 1, 1], ![1, 2, 1, 2], ![1, 1, 2, 2], ![0, 0, 0, 0]]

/-- Explicit 486-word Blokhuis--Lam covering code for `K_3(8, 1) ≤ 486`. -/
def vanLaarhoven8Code : Finset (QaryWord 3 8) := blokhuisLamCode vanLaarhoven8B vanLaarhoven8S

/-- Explicit certificate witnessing `K_3(8, 1) ≤ 486`. -/
def vanLaarhoven8Explicit : ExplicitQaryUpper 3 8 1 486 :=
  ⟨vanLaarhoven8Code, (card_blokhuisLamCode_le _ _).trans
    ((Nat.mul_le_mul_right (3 ^ 4) vanLaarhoven8S_card_le).trans (by decide)),
    coversFinset_blokhuisLamCode vanLaarhoven8B vanLaarhoven8S
      (vanLaarhoven8S_syndrome_covers_of_cols vanLaarhoven8B (by decide))⟩

/-- Certified upper bound `K_3(8, 1) ≤ 486`. -/
theorem vanLaarhoven8Upper_valid : QaryKUpper 3 8 1 486 := vanLaarhoven8Explicit.toUpper

end VanLaarhovenBounds

end Papers.arxiv_2606_09600
