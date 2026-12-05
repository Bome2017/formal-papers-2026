module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihe Huang, Sizhe Cui, Jiaqi Wang, Jujian
   Zhang, "Formalizing $A_1^{(1)}$ Curve Neighborhoods in Lean 4", arXiv:2604.23211 (v1),
   https://arxiv.org/abs/2604.23211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23211.CoxeterSystem

/-!
# Bidegree Monoid and Word Degree Map (arXiv:2604.23211)

Componentwise ordered bidegree monoid `Degree`, word degree map `wordDegree` (`φ`) on
`DihedralGroup 0` counting occurrences of `s₀` and `s₁` in reduced words, additivity on
length-additive products, and parity preservation under group multiplication.

## Main declarations

* `Papers.arxiv_2604_23211.Degree`: componentwise ordered commutative additive monoid `ℕ × ℕ`
  of word and edge bidegrees.
* `Papers.arxiv_2604_23211.wordDegree`,
  `Papers.arxiv_2604_23211.wordDegree_of_isReduced`,
  `Papers.arxiv_2604_23211.wordDegree_sum`,
  `Papers.arxiv_2604_23211.length_eq_wordDegree_sum`:
  the word degree map `φ : DihedralGroup 0 → Degree`, independence of choice of reduced word, and
  sum identity `(φ g).a + (φ g).b = ℓ(g)`.
* `Papers.arxiv_2604_23211.wordDegree_mul_of_length_add`,
  `Papers.arxiv_2604_23211.wordDegree_mul_parity`,
  `Papers.arxiv_2604_23211.wordDegree_simple_mul_le_of_isLeftDescent`:
  additivity on length-additive products, parity preservation under multiplication
  (`degree_add_parity`), and monotonicity under left-descent cancellation.

## Source correspondence

Formalizes the bidegree and word-degree parity sections of
`main.tex` (`arXiv:2604.23211v1`):
* Section 2.1: word degree map `wordDegree` (`φ`) and componentwise partial order on `Degree`.
* Section 3.3: `Degree` structure with componentwise `AddCommMonoid` and `PartialOrder`.
* Section 4: `wordDegree_mul_parity` (`degree_add_parity`).
-/

@[expose] public section

namespace Papers.arxiv_2604_23211

open DihedralGroup

private lemma zmodCast_add (i j : ZMod 0) :
    (ZMod.cast (i + j) : ℤ) = (ZMod.cast i : ℤ) + (ZMod.cast j : ℤ) :=
  ZMod.cast_add (dvd_refl 0) i j

private lemma zmodCast_sub (i j : ZMod 0) :
    (ZMod.cast (i - j) : ℤ) = (ZMod.cast i : ℤ) - (ZMod.cast j : ℤ) :=
  ZMod.cast_sub (dvd_refl 0) i j

/-! ### Bidegree monoid and componentwise order -/

/-- Bidegree `(a, b) ∈ ℕ × ℕ` recording counts of `s₀` and `s₁` in a reduced word. -/
@[ext]
structure Degree where
  /-- Count of `s₀` generators. -/
  a : ℕ
  /-- Count of `s₁` generators. -/
  b : ℕ
  deriving DecidableEq, Repr

namespace Degree

/-- Zero bidegree `⟨0, 0⟩`. -/
instance instZero : Zero Degree where
  zero := ⟨0, 0⟩

/-- Componentwise addition on `Degree`. -/
instance instAdd : Add Degree where
  add d₁ d₂ := ⟨d₁.a + d₂.a, d₁.b + d₂.b⟩

/-- Componentwise scalar multiplication by `ℕ` on `Degree`. -/
instance instSMulNat : SMul ℕ Degree where
  smul n d := ⟨n * d.a, n * d.b⟩

/-- Componentwise `AddCommMonoid` structure on `Degree`. -/
instance instAddCommMonoid : AddCommMonoid Degree where
  add_assoc _ _ _ := by ext <;> exact Nat.add_assoc _ _ _
  zero_add _ := by ext <;> exact Nat.zero_add _
  add_zero _ := by ext <;> exact Nat.add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact Nat.zero_mul _
  nsmul_succ n _ := by ext <;> exact Nat.succ_mul n _
  add_comm _ _ := by ext <;> exact Nat.add_comm _ _

/-- Componentwise `LE` relation on `Degree`. -/
instance instLE : LE Degree where
  le d₁ d₂ := d₁.a ≤ d₂.a ∧ d₁.b ≤ d₂.b

/-- Componentwise `LT` relation on `Degree`. -/
instance instLT : LT Degree where
  lt d₁ d₂ := d₁ ≤ d₂ ∧ ¬ d₂ ≤ d₁

/-- Componentwise `PartialOrder` structure on `Degree`. -/
instance instPartialOrder : PartialOrder Degree where
  __ := (inferInstance : LE Degree)
  __ := (inferInstance : LT Degree)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := Degree.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Decidable `≤` on `Degree`. -/
instance instDecidableLE : DecidableLE Degree := fun d₁ d₂ ↦
  inferInstanceAs (Decidable (d₁.a ≤ d₂.a ∧ d₁.b ≤ d₂.b))

/-- Decidable `<` on `Degree`. -/
instance instDecidableLT : DecidableLT Degree := fun d₁ d₂ ↦
  inferInstanceAs (Decidable (d₁ ≤ d₂ ∧ ¬ d₂ ≤ d₁))

/-- Addition on `Degree` preserves the componentwise order. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid Degree where
  add_le_add_left _ _ h c := ⟨Nat.add_le_add_right h.1 c.a, Nat.add_le_add_right h.2 c.b⟩

@[simp, grind =]
theorem zero_a : (0 : Degree).a = 0 := rfl

@[simp, grind =]
theorem zero_b : (0 : Degree).b = 0 := rfl

@[simp, grind =]
theorem add_a (d₁ d₂ : Degree) : (d₁ + d₂).a = d₁.a + d₂.a := rfl

@[simp, grind =]
theorem add_b (d₁ d₂ : Degree) : (d₁ + d₂).b = d₁.b + d₂.b := rfl

@[simp, grind =]
theorem nsmul_a (n : ℕ) (d : Degree) : (n • d).a = n * d.a := rfl

@[simp, grind =]
theorem nsmul_b (n : ℕ) (d : Degree) : (n • d).b = n * d.b := rfl

@[simp, grind =]
theorem mk_zero_zero : (⟨0, 0⟩ : Degree) = 0 := rfl

@[simp, grind =]
theorem mk_add_mk (a₁ b₁ a₂ b₂ : ℕ) :
    (⟨a₁, b₁⟩ : Degree) + ⟨a₂, b₂⟩ = ⟨a₁ + a₂, b₁ + b₂⟩ := rfl

@[simp, grind =]
theorem le_iff (d₁ d₂ : Degree) : d₁ ≤ d₂ ↔ d₁.a ≤ d₂.a ∧ d₁.b ≤ d₂.b := Iff.rfl

@[simp, grind =]
theorem lt_iff (d₁ d₂ : Degree) :
    d₁ < d₂ ↔ d₁.a < d₂.a ∧ d₁.b ≤ d₂.b ∨ d₁.a ≤ d₂.a ∧ d₁.b < d₂.b := by
  change (d₁.a ≤ d₂.a ∧ d₁.b ≤ d₂.b) ∧ ¬ (d₂.a ≤ d₁.a ∧ d₂.b ≤ d₁.b) ↔ _
  omega

end Degree

/-! ### Word degree map and parity preservation -/

/-- The bidegree `φ(g)` counting occurrences of `0` and `1` in `reducedWord g`. -/
def wordDegree (g : DihedralGroup 0) : Degree :=
  ⟨(reducedWord g).count 0, (reducedWord g).count 1⟩

/-- Unfolding identity for `wordDegree`. -/
theorem wordDegree_def (g : DihedralGroup 0) :
    wordDegree g = ⟨(reducedWord g).count 0, (reducedWord g).count 1⟩ := rfl

/-- Any reduced word spelling `g` has counts `(0, 1)` equal to `wordDegree g`. -/
theorem wordDegree_of_isReduced {ω : List (Fin 2)} {g : DihedralGroup 0}
    (hred : infiniteCoxeterSystem.IsReduced ω)
    (hprod : infiniteCoxeterSystem.wordProd ω = g) :
    (⟨ω.count 0, ω.count 1⟩ : Degree) = wordDegree g := by
  rw [eq_reducedWord_of_isReduced hred hprod, wordDegree_def]

@[simp, grind =]
theorem wordDegree_one : wordDegree 1 = 0 := by
  simp [wordDegree]

@[simp, grind =]
theorem wordDegree_s0 : wordDegree s0 = ⟨1, 0⟩ := by
  simp [wordDegree]

@[simp, grind =]
theorem wordDegree_s1 : wordDegree s1 = ⟨0, 1⟩ := by
  simp [wordDegree]

private lemma count_alternatingWord {a b : Fin 2} (hab : a ≠ b) (m : ℕ) :
    (CoxeterSystem.alternatingWord a b m).count b = (m + 1) / 2 ∧
      (CoxeterSystem.alternatingWord a b m).count a = m / 2 := by
  induction m generalizing a b with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    obtain ⟨ihb, iha⟩ := ih hab.symm
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.count_append,
      List.count_append, ihb, iha]
    have hbb : ([b] : List (Fin 2)).count b = 1 := by simp
    have hba : ([b] : List (Fin 2)).count a = 0 := by
      simp [hab.symm]
    rw [hbb, hba]
    omega

@[simp, grind =]
theorem wordDegree_r (k : ZMod 0) :
    wordDegree (.r k) = ⟨(ZMod.cast k : ℤ).natAbs, (ZMod.cast k : ℤ).natAbs⟩ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [wordDegree_def, reducedWord_r]
  split_ifs
  · obtain ⟨hc1, hc0⟩ := count_alternatingWord h01 (2 * (ZMod.cast k : ℤ).natAbs)
    rw [hc0, hc1]
    ext <;> dsimp <;> omega
  · obtain ⟨hc0, hc1⟩ := count_alternatingWord h01.symm (2 * (ZMod.cast k : ℤ).natAbs)
    rw [hc0, hc1]
    ext <;> dsimp <;> omega

/-- Evaluation of `wordDegree` on a reflection `.sr k`. -/
theorem wordDegree_sr (k : ZMod 0) :
    wordDegree (.sr k) =
      if (0 : ℤ) < (ZMod.cast k : ℤ) then
        ⟨(ZMod.cast k : ℤ).natAbs - 1, (ZMod.cast k : ℤ).natAbs⟩
      else
        ⟨(ZMod.cast k : ℤ).natAbs + 1, (ZMod.cast k : ℤ).natAbs⟩ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [wordDegree_def, reducedWord_sr]
  split_ifs with hk
  · obtain ⟨hc1, hc0⟩ := count_alternatingWord h01 (2 * (ZMod.cast k : ℤ).natAbs - 1)
    rw [hc0, hc1]
    have hk1 : 1 ≤ (ZMod.cast k : ℤ).natAbs := by omega
    ext <;> dsimp <;> omega
  · obtain ⟨hc0, hc1⟩ := count_alternatingWord h01.symm (2 * (ZMod.cast k : ℤ).natAbs + 1)
    rw [hc0, hc1]
    ext <;> dsimp <;> omega

private lemma wordDegree_sr_a (k : ZMod 0) :
    (wordDegree (.sr k)).a = ((ZMod.cast k : ℤ) - 1).natAbs := by
  rw [wordDegree_sr]
  split_ifs <;> dsimp <;> omega

private lemma wordDegree_sr_b (k : ZMod 0) :
    (wordDegree (.sr k)).b = (ZMod.cast k : ℤ).natAbs := by
  rw [wordDegree_sr]
  split_ifs <;> rfl

@[simp, grind =]
theorem wordDegree_sum (g : DihedralGroup 0) :
    (wordDegree g).a + (wordDegree g).b = explicitLength g := by
  cases g with
  | r k =>
    rw [wordDegree_r, explicitLength_r]
    dsimp
    omega
  | sr k =>
    rw [wordDegree_sr, explicitLength_sr]
    split_ifs <;> dsimp <;> omega

/-- The Coxeter length of `g` equals the sum `(wordDegree g).a + (wordDegree g).b` of its simple
reflection counts. -/
theorem length_eq_wordDegree_sum (g : DihedralGroup 0) :
    infiniteCoxeterSystem.length g = (wordDegree g).a + (wordDegree g).b := by
  rw [length_infiniteCoxeterSystem_eq_explicitLength, wordDegree_sum]

@[simp, grind =]
theorem wordDegree_inv (g : DihedralGroup 0) : wordDegree g⁻¹ = wordDegree g := by
  rw [wordDegree_def, wordDegree_def, reducedWord_inv, List.count_reverse, List.count_reverse]

/-- On length-additive products, `wordDegree` is additive. -/
theorem wordDegree_mul_of_length_add {u v : DihedralGroup 0}
    (h : explicitLength (u * v) = explicitLength u + explicitLength v) :
    wordDegree (u * v) = wordDegree u + wordDegree v := by
  let ω := reducedWord u ++ reducedWord v
  have hprod : infiniteCoxeterSystem.wordProd ω = u * v := by
    simp [ω, infiniteCoxeterSystem.wordProd_append]
  have hred : infiniteCoxeterSystem.IsReduced ω := by
    rw [CoxeterSystem.IsReduced, hprod, length_infiniteCoxeterSystem_eq_explicitLength, h]
    simp [ω]
  rw [← wordDegree_of_isReduced hred hprod, wordDegree_def, wordDegree_def]
  simp [ω, List.count_append]

private lemma natAbs_add_natAbs_eq_natAbs_add_two_mul (x y : ℤ) :
    ∃ r : ℕ, x.natAbs + y.natAbs = (x + y).natAbs + 2 * r :=
  ⟨(x.natAbs + y.natAbs - (x + y).natAbs) / 2, by omega⟩

/-- Parity preservation under multiplication in `DihedralGroup 0`: the sum of component degrees of
`g` and `h` exceeds that of `g * h` by an even natural number in each component. -/
theorem wordDegree_mul_parity (g h : DihedralGroup 0) :
    ∃ r s : ℕ,
      (wordDegree g).a + (wordDegree h).a = (wordDegree (g * h)).a + 2 * r ∧
      (wordDegree g).b + (wordDegree h).b = (wordDegree (g * h)).b + 2 * s := by
  cases g with
  | r i =>
    cases h with
    | r j =>
      obtain ⟨r, hr⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul (ZMod.cast i : ℤ) (ZMod.cast j : ℤ)
      refine ⟨r, r, ?_, ?_⟩ <;> simpa [r_mul_r, zmodCast_add] using hr
    | sr j =>
      obtain ⟨r, hr⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul (-(ZMod.cast i : ℤ)) ((ZMod.cast j : ℤ) - 1)
      obtain ⟨s, hs⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul (-(ZMod.cast i : ℤ)) (ZMod.cast j : ℤ)
      refine ⟨r, s, ?_, ?_⟩
      · simp only [r_mul_sr, wordDegree_r, wordDegree_sr_a, zmodCast_sub]
        have h1 : (-(ZMod.cast i : ℤ)).natAbs = (ZMod.cast i : ℤ).natAbs := Int.natAbs_neg _
        have h2 : -(ZMod.cast i : ℤ) + ((ZMod.cast j : ℤ) - 1) =
            (ZMod.cast j : ℤ) - (ZMod.cast i : ℤ) - 1 := by omega
        rw [h1, h2] at hr
        exact hr
      · simp only [r_mul_sr, wordDegree_r, wordDegree_sr_b, zmodCast_sub]
        simpa [Int.natAbs_neg, neg_add_eq_sub] using hs
  | sr i =>
    cases h with
    | r j =>
      obtain ⟨r, hr⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul ((ZMod.cast i : ℤ) - 1) (ZMod.cast j : ℤ)
      obtain ⟨s, hs⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul (ZMod.cast i : ℤ) (ZMod.cast j : ℤ)
      refine ⟨r, s, ?_, ?_⟩
      · simp only [sr_mul_r, wordDegree_sr_a, zmodCast_add]
        simpa [add_sub_right_comm] using hr
      · simp only [sr_mul_r, wordDegree_sr_b, wordDegree_r, zmodCast_add]
        exact hs
    | sr j =>
      obtain ⟨r, hr⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul (-((ZMod.cast i : ℤ) - 1)) ((ZMod.cast j : ℤ) - 1)
      obtain ⟨s, hs⟩ :=
        natAbs_add_natAbs_eq_natAbs_add_two_mul (-(ZMod.cast i : ℤ)) (ZMod.cast j : ℤ)
      refine ⟨r, s, ?_, ?_⟩
      · simp only [sr_mul_sr, wordDegree_sr_a, wordDegree_r, zmodCast_sub]
        have h1 : (-((ZMod.cast i : ℤ) - 1)).natAbs = ((ZMod.cast i : ℤ) - 1).natAbs :=
          Int.natAbs_neg _
        have h2 : -((ZMod.cast i : ℤ) - 1) + ((ZMod.cast j : ℤ) - 1) =
            (ZMod.cast j : ℤ) - (ZMod.cast i : ℤ) := by omega
        rw [h1, h2] at hr
        exact hr
      · simp only [sr_mul_sr, wordDegree_sr_b, wordDegree_r, zmodCast_sub]
        simpa [Int.natAbs_neg, neg_add_eq_sub] using hs

/-- Left-multiplying `z` by a left descent `i` does not increase `wordDegree`. -/
theorem wordDegree_simple_mul_le_of_isLeftDescent {z : DihedralGroup 0} {i : Fin 2}
    (hd : infiniteCoxeterSystem.IsLeftDescent z i) :
    wordDegree (infiniteCoxeterSystem.simple i * z) ≤ wordDegree z := by
  rw [Degree.le_iff, wordDegree_def, wordDegree_def, reducedWord_simple_mul_of_isLeftDescent hd]
  rw [List.count_cons, List.count_cons]
  dsimp
  constructor <;> omega

end Papers.arxiv_2604_23211
