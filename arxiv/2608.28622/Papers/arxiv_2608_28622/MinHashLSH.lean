module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yang, Erik Edward Aldape, Beren
   Millidge, "PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora",
   arXiv:2608.28622, https://arxiv.org/abs/2608.28622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.LocalitySensitiveHash
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Probability.PMF.Event
import Mathlib.MeasureTheory.OuterMeasure.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# MinHash-LSH Banding and Fixed-Width Hash Collision Residual

This module formalizes the MinHash-LSH fuzzy-deduplication rule and fixed-width band-key
collision residual bound from Section 2 (`sec:methods`, lines 354–388) of
`arXiv:2608.28622` (*PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*).

The Jaccard similarity, MinHash signature, and banding S-curve are imported directly from
`CslibFrontier.Probability.LocalitySensitiveHash.MinHash`. On top of
`Cslib.Probability.IsUniversalHash`, we prove the union bound `B * U / 2 ^ w` on the per-document
spurious fixed-width hash collision residual across `B` bands against at most `U` distinct
historical band tuples per band, together with the paper's 64-bit numerical estimates at
`B = 16`, `U ∈ {10 ^ 9, 10 ^ 12}` and the `2 ^ 64` suppression factor for 128-bit keys.

## Main definitions

* `Papers.arxiv_2608_28622.jaccard`: Jaccard similarity `|A ∩ B| / |A ∪ B|` (recalled from
  `Cslib.Probability.jaccard`).
* `Papers.arxiv_2608_28622.minHash`: single-permutation MinHash (recalled from
  `Cslib.Probability.minHash`).
* `Papers.arxiv_2608_28622.lshCollisionProb`: banding S-curve `1 - (1 - J ^ R) ^ B` (recalled
  from `Cslib.Probability.sCurve`).
* `Papers.arxiv_2608_28622.hashCollisionResidualBound`: closed-form residual union bound
  `B * U / 2 ^ w`.

## Main results

* `Papers.arxiv_2608_28622.minHash_lsh_collisionProb`: `B` bands of `R` independent MinHash
  rows collide in at least one band with probability `1 - (1 - J(A, B) ^ R) ^ B`.
* `Papers.arxiv_2608_28622.bandHashCollisionProb_le`: union bound `≤ B * U / 2 ^ w` on the
  probability that a document's `w`-bit band key collides with any of at most `U` distinct
  historical band tuples across `B` bands.
* `Papers.arxiv_2608_28622.hashCollisionResidual_64_1e9` and
  `Papers.arxiv_2608_28622.hashCollisionResidual_64_1e12`: exact brackets for the paper's
  `8.7 × 10⁻¹⁰` and `8.7 × 10⁻⁷` estimates at `B = 16`, `w = 64`.
-/

public section

namespace Papers.arxiv_2608_28622

open scoped ENNReal

section JaccardRecalls

variable {α : Type*} [DecidableEq α]

/-- Jaccard similarity `J(A, B) = |A ∩ B| / |A ∪ B|` of two shingle sets, recalled from
`Cslib.Probability.jaccard` (Section 2, `sec:methods`, line 358). -/
public abbrev jaccard (A B : Finset α) : ℚ :=
  Cslib.Probability.jaccard A B

/-- For shingle sets with nonempty union, `J(A, B) = |A ∩ B| / |A ∪ B|`. -/
theorem jaccard_eq_div {A B : Finset α} (h : (A ∪ B).Nonempty) :
    jaccard A B = ((A ∩ B).card : ℚ) / (A ∪ B).card :=
  Cslib.Probability.jaccard_eq_div h

end JaccardRecalls

section MinHashRecalls

variable {α : Type*} [LinearOrder α]

/-- Single-permutation MinHash value of a finite shingle set, recalled from
`Cslib.Probability.minHash` (Section 2, `sec:methods`, line 363). -/
public abbrev minHash (σ : Equiv.Perm α) (A : Finset α) : WithTop α :=
  Cslib.Probability.minHash σ A

/-- Banding LSH collision probability `P_LSH(J) = 1 - (1 - J ^ R) ^ B` for `B` bands of `R`
MinHash rows, recalled from `Cslib.Probability.sCurve` (Section 2, `sec:methods`, line 386). -/
public abbrev lshCollisionProb (R B : ℕ) (J : ℝ) : ℝ :=
  Cslib.Probability.sCurve R B J

/-- Explicit formula `lshCollisionProb R B J = 1 - (1 - J ^ R) ^ B`. -/
theorem lshCollisionProb_eq (R B : ℕ) (J : ℝ) :
    lshCollisionProb R B J = 1 - (1 - J ^ R) ^ B :=
  rfl

/-- Agreement probability of a single MinHash coordinate equals the Jaccard similarity
(Section 2, `sec:methods`, line 365; Broder's theorem). -/
theorem minHash_collisionProb [Fintype α] (A B : Finset α) :
    Cslib.Probability.collisionProb (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α))
      Cslib.Probability.minHash A B = jaccard A B :=
  Cslib.Probability.collisionProb_minHash A B

/-- Under standard MinHash-LSH with `B` bands of `R` rows, documents with Jaccard similarity `J`
collide in at least one band with probability `1 - (1 - J ^ R) ^ B`
(Section 2, `sec:methods`, line 386). -/
theorem minHash_lsh_collisionProb [Fintype α] (R B : ℕ) (A B' : Finset α) :
    Cslib.Probability.orCollisionProb
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)) R)
      (Cslib.Probability.andHash Cslib.Probability.minHash R) B A B' =
      lshCollisionProb R B (jaccard A B') :=
  Cslib.Probability.orCollisionProb_andHash_minHash R B A B'

end MinHashRecalls

section FixedWidthCollision

/-- Union-bound estimate `B * U / 2 ^ w` for the per-document fixed-width `w`-bit band-key hash
collision residual across `B` bands and `U` distinct historical keys per band
(Section 2, `sec:methods`, line 380). -/
noncomputable def hashCollisionResidualBound (B U w : ℕ) : ℝ :=
  (B * U : ℝ) / (2 : ℝ) ^ w

/-- The `ENNReal` union bound on the probability that a query document's band tuple `x b` suffers
a fixed-width hash collision with any distinct historical band tuple `y ∈ hist b` in at least one
of `B` bands, given `ε`-universal band-key hashes `h b`. -/
theorem bandHashCollisionProb_ennreal_le {Ω α Y : Type*} {B U : ℕ}
    (seed : PMF Ω) (h : Fin B → Ω → α → Y) (ε : ℝ≥0∞)
    (hh : ∀ b : Fin B, Cslib.Probability.IsUniversalHash seed (h b) ε)
    (x : Fin B → α) (hist : Fin B → Finset α)
    (hnotmem : ∀ b : Fin B, x b ∉ hist b)
    (hcard : ∀ b : Fin B, (hist b).card ≤ U) :
    seed.toOuterMeasure {ω : Ω | ∃ b : Fin B, ∃ y ∈ hist b, h b ω (x b) = h b ω y} ≤
      (B : ℝ≥0∞) * (U : ℝ≥0∞) * ε := by
  have hset :
      {ω : Ω | ∃ b : Fin B, ∃ y ∈ hist b, h b ω (x b) = h b ω y} =
        ⋃ b ∈ (Finset.univ : Finset (Fin B)),
          ⋃ y ∈ hist b, {ω : Ω | h b ω (x b) = h b ω y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop]
  rw [hset]
  calc
    seed.toOuterMeasure
        (⋃ b ∈ (Finset.univ : Finset (Fin B)),
          ⋃ y ∈ hist b, {ω : Ω | h b ω (x b) = h b ω y})
      ≤ ∑ b ∈ (Finset.univ : Finset (Fin B)),
          seed.toOuterMeasure (⋃ y ∈ hist b, {ω : Ω | h b ω (x b) = h b ω y}) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin B)),
          ∑ y ∈ hist b, seed.toOuterMeasure {ω : Ω | h b ω (x b) = h b ω y} := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin B)), ∑ _y ∈ hist b, ε := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y hy => ?_
        have hne : x b ≠ y := fun heq => hnotmem b (heq ▸ hy)
        exact hh b (x b) y hne
    _ = ∑ b ∈ (Finset.univ : Finset (Fin B)), ((hist b).card : ℝ≥0∞) * ε := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin B)), (U : ℝ≥0∞) * ε := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_left (Nat.cast_le.mpr (hcard b)) ε
    _ = (B : ℝ≥0∞) * (U : ℝ≥0∞) * ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Real-valued union bound `(B * U) / 2 ^ w` on the per-document spurious fixed-width `w`-bit
band-key collision probability (Section 2, `sec:methods`, line 380). -/
theorem bandHashCollisionProb_le {Ω α Y : Type*} {B U w : ℕ}
    (seed : PMF Ω) (h : Fin B → Ω → α → Y)
    (hh : ∀ b : Fin B, Cslib.Probability.IsUniversalHash seed (h b) (((2 ^ w : ℕ) : ℝ≥0∞)⁻¹))
    (x : Fin B → α) (hist : Fin B → Finset α)
    (hnotmem : ∀ b : Fin B, x b ∉ hist b)
    (hcard : ∀ b : Fin B, (hist b).card ≤ U) :
    (seed.toOuterMeasure {ω : Ω | ∃ b : Fin B, ∃ y ∈ hist b, h b ω (x b) = h b ω y}).toReal ≤
      hashCollisionResidualBound B U w := by
  have hle := bandHashCollisionProb_ennreal_le seed h (((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) hh x hist
    hnotmem hcard
  have hfin : ((B : ℝ≥0∞) * (U : ℝ≥0∞) * (((2 ^ w : ℕ) : ℝ≥0∞)⁻¹)) ≠ ⊤ := by
    have hpow : ((2 ^ w : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (pow_ne_zero w (by decide : (2 : ℕ) ≠ 0))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top B)
      (ENNReal.natCast_ne_top U)) (ENNReal.inv_ne_top.mpr hpow)
  have hreal := ENNReal.toReal_mono hfin hle
  refine hreal.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
    hashCollisionResidualBound, div_eq_mul_inv]

/-- Numerical check at `B = 16`, `U = 10 ^ 9`, 64-bit keys:
`8.6 × 10⁻¹⁰ < 16 · 10⁹ / 2⁶⁴ < 8.7 × 10⁻¹⁰` (Section 2, `sec:methods`, line 381). -/
theorem hashCollisionResidual_64_1e9 :
    (86 : ℝ) / 10 ^ 11 < hashCollisionResidualBound 16 (10 ^ 9) 64 ∧
      hashCollisionResidualBound 16 (10 ^ 9) 64 < (87 : ℝ) / 10 ^ 11 := by
  unfold hashCollisionResidualBound
  constructor <;> norm_num

/-- Numerical check at `B = 16`, `U = 10 ^ 12`, 64-bit keys:
`8.6 × 10⁻⁷ < 16 · 10¹² / 2⁶⁴ < 8.7 × 10⁻⁷` (Section 2, `sec:methods`, line 382). -/
theorem hashCollisionResidual_64_1e12 :
    (86 : ℝ) / 10 ^ 8 < hashCollisionResidualBound 16 (10 ^ 12) 64 ∧
      hashCollisionResidualBound 16 (10 ^ 12) 64 < (87 : ℝ) / 10 ^ 8 := by
  unfold hashCollisionResidualBound
  constructor <;> norm_num

/-- Switching from 64-bit to 128-bit keys suppresses the union-bound residual by an exact factor
of `2 ^ 64` (Section 2, `sec:methods`, line 382). -/
theorem hashCollisionResidual_128_eq_div_64 (B U : ℕ) :
    hashCollisionResidualBound B U 128 = hashCollisionResidualBound B U 64 / (2 : ℝ) ^ 64 := by
  unfold hashCollisionResidualBound
  rw [div_div, ← pow_add]

/-- For any nonempty finite type `α` and finite additive group `Y`, evaluating a uniformly random
function `f : α → Y` is `(Fintype.card Y)⁻¹`-universal. -/
private theorem isUniversalHash_randomFun {α Y : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype Y] [AddGroup Y] [Nonempty Y] :
    Cslib.Probability.IsUniversalHash (Cslib.Probability.PMF.uniformOfFintype (α → Y))
      (fun f x => f x) ((Fintype.card Y : ℝ≥0∞)⁻¹) := by
  classical
  have _ : Nonempty (α → Y) := ⟨fun _ => 0⟩
  have hcard : ∀ x y : α, x ≠ y →
      (Finset.univ.filter fun f : α → Y => f x = f y).card * Fintype.card Y =
        Fintype.card (α → Y) := by
    intro x y hxy
    let e : (α → Y) ≃ Y × ({i : α // i ≠ x} → Y) :=
      { toFun := fun f => (f x - f y, fun i => f i.1)
        invFun := fun p i =>
          if hi : i = x then p.1 + p.2 ⟨y, hxy.symm⟩ else p.2 ⟨i, hi⟩
        left_inv := fun f => by
          funext i
          by_cases hi : i = x
          · subst hi
            simp only [↓reduceDIte, sub_add_cancel]
          · simp only [hi, ↓reduceDIte]
        right_inv := fun ⟨d, g⟩ => by
          ext
          · simp only [↓reduceDIte, hxy.symm, add_sub_cancel_right]
          · rename_i i
            simp only [i.2, ↓reduceDIte] }
    have hfilt : (Finset.univ.filter fun f : α → Y => f x = f y).card =
        Fintype.card ({i : α // i ≠ x} → Y) := by
      refine Finset.card_bij (fun f _ => fun i : {i : α // i ≠ x} => f i.1)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        funext i
        by_cases hi : i = x
        · subst hi
          rw [hf₁, hf₂]
          exact congrFun heq ⟨y, hxy.symm⟩
        · exact congrFun heq ⟨i, hi⟩
      · intro g _
        refine ⟨fun i => if hi : i = x then g ⟨y, hxy.symm⟩ else g ⟨i, hi⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, hxy.symm]
        · funext i
          simp only [i.2, ↓reduceDIte]
    rw [hfilt, Fintype.card_congr e, Fintype.card_prod, mul_comm]
  have hstep := Cslib.Probability.IsUniversalHash.of_card_le
    (ι := α → Y) (X := α) (Y := Y) (hash := fun f x => f x)
    (c := Fintype.card (α → Y) / Fintype.card Y) fun x y hxy => by
      have hpos : 0 < Fintype.card Y := Fintype.card_pos
      have hmul := hcard x y hxy
      exact le_of_eq (Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hmul)
  have hdiv : (((Fintype.card (α → Y) / Fintype.card Y : ℕ) : ℝ≥0∞) /
      (Fintype.card (α → Y) : ℝ≥0∞)) = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    have hdvd : Fintype.card Y ∣ Fintype.card (α → Y) := by
      rw [Fintype.card_fun]
      exact dvd_pow_self _ (Nat.ne_of_gt Fintype.card_pos)
    have hmulNat : (Fintype.card (α → Y) / Fintype.card Y) * Fintype.card Y =
        Fintype.card (α → Y) := Nat.div_mul_cancel hdvd
    have hmulE : ((Fintype.card (α → Y) / Fintype.card Y : ℕ) : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞) =
        (Fintype.card (α → Y) : ℝ≥0∞) := by
      exact_mod_cast hmulNat
    have hqpos : 0 < Fintype.card (α → Y) / Fintype.card Y := by
      by_contra h0
      have h0' : Fintype.card (α → Y) / Fintype.card Y = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', zero_mul] at hmulNat
      exact (Fintype.card_pos (α := α → Y)).ne' hmulNat.symm
    have hneQ : ((Fintype.card (α → Y) / Fintype.card Y : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast hqpos.ne'
    rw [← hmulE, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hneQ) (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel hneQ (ENNReal.natCast_ne_top _), one_mul]
  exact hstep.mono (le_of_eq hdiv)

/-- Concrete non-degenerate witness for the MinHash-LSH S-curve and `64`-bit universal hash
collision union bound on a 3-shingle pair with Jaccard similarity `1 / 2`, `B = 2`, `R = 2`,
and `64`-bit universal hashing into 64-bit keys `Fin 64 → ZMod 2`. -/
theorem minHashLSH_nonvacuity_witness :
    let A : Finset (Fin 6) := {0, 1, 2}
    let B' : Finset (Fin 6) := {1, 2, 3}
    jaccard A B' = 1 / 2 ∧
      lshCollisionProb 2 2 (jaccard A B') = 7 / 16 ∧
      ∃ (seed : PMF (Fin 4 → Fin 64 → ZMod 2))
        (h : Fin 2 → (Fin 4 → Fin 64 → ZMod 2) → Fin 4 → (Fin 64 → ZMod 2)),
        (∀ b : Fin 2, Cslib.Probability.IsUniversalHash seed (h b) (((2 ^ 64 : ℕ) : ℝ≥0∞)⁻¹)) := by
  have hJ : jaccard ({0, 1, 2} : Finset (Fin 6)) ({1, 2, 3} : Finset (Fin 6)) = 1 / 2 := by
    rw [jaccard_eq_div (by decide)]
    have h1 : (({0, 1, 2} : Finset (Fin 6)) ∩ {1, 2, 3}).card = 2 := by decide
    have h2 : (({0, 1, 2} : Finset (Fin 6)) ∪ {1, 2, 3}).card = 4 := by decide
    rw [h1, h2]
    norm_num
  refine ⟨hJ, ?_, ?_⟩
  · rw [hJ, lshCollisionProb_eq]
    norm_num
  · refine ⟨Cslib.Probability.PMF.uniformOfFintype (Fin 4 → Fin 64 → ZMod 2),
      fun _ f x => f x, fun _ => ?_⟩
    have hcard : Fintype.card (Fin 64 → ZMod 2) = 2 ^ 64 := by
      rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    have hU := isUniversalHash_randomFun (α := Fin 4) (Y := Fin 64 → ZMod 2)
    rwa [hcard] at hU

end FixedWidthCollision

end Papers.arxiv_2608_28622
