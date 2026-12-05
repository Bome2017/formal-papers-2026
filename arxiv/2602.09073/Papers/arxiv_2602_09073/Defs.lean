module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, Neetu, "Exact and Asymptotic
   Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups", arXiv:2602.09073 (v1),
   https://arxiv.org/abs/2602.09073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumDominant
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Core Dicyclic Group Coordinates, Subset Families, and Restricted Counts

This module establishes the coordinate system and subset-type families for the dicyclic group
$\mathrm{Dic}_{4n} = \langle a, b : a^{2n} = 1,\, a^n = b^2,\, b^{-1}ab = a^{-1} \rangle$,
represented canonically by `QuaternionGroup n` (`Mathlib.GroupTheory.SpecificGroups.Quaternion`).

## Main declarations

* `Papers.arxiv_2602_09073.genA`, `Papers.arxiv_2602_09073.genB`,
  `Papers.arxiv_2602_09073.rot`, `Papers.arxiv_2602_09073.refl`: generators $a, b$ and explicit
  group elements $a^i$ and $a^i b$ indexed by $i \in \mathbb{Z}/2n\mathbb{Z}$, together with
  presentation relations, Lemma 1.3 (`Cheng_Feng_Huang_2019`, Lemma 2.6), and full multiplication
  and division simplification rules.
* `Papers.arxiv_2602_09073.rotCoset`, `Papers.arxiv_2602_09073.reflCoset`: the shifted cosets
  $\mathcal{R}_{2r} = \{a^{2r}, \dots, a^{2r+2n-1}\}$ and
  $\mathcal{F}_{2r} = \{a^{2r}b, \dots, a^{2r+2n-1}b\}$ partitioning $\mathrm{Dic}_{4n}$.
* `Papers.arxiv_2602_09073.quaternionGroupOneEquivZModFour`,
  `Papers.arxiv_2602_09073.isMulDivBalanced_quaternionGroup_one`,
  `Papers.arxiv_2602_09073.millerVissuetConjecture`,
  `Papers.arxiv_2602_09073.isMulDivBalanced_of_two_mul_lt_card`: isomorphism
  $\mathrm{Dic}_4 \simeq \mathbb{Z}/4\mathbb{Z}$, universal balancedness for $n = 1$,
  Conjecture 1.2 (`\label{millerconjecture}`, `Main.tex:117`, `\cite{Miller_Vissuet_2014}`)
  recalling `DihedralGroup.MillerVissuetConjecture`, and balancedness for all subsets of
  cardinality $> 2n$ (`Main.tex:261`).
* `Papers.arxiv_2602_09073.familyMulDominantCount`,
  `Papers.arxiv_2602_09073.familyDivDominantCount`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount`: restricted MSTD, MDTS, and balanced subset
  counts $\mathrm{S}_{\mathrm{Dic}_{4n}}(k, \mathcal{F})$,
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(k, \mathcal{F})$, and
  $\mathrm{B}_{\mathrm{Dic}_{4n}}(k, \mathcal{F})$ on subset families $\mathcal{F}$.
* `Papers.arxiv_2602_09073.sizeTwoTypeA`, `Papers.arxiv_2602_09073.sizeTwoTypeB`,
  `Papers.arxiv_2602_09073.sizeTwoTypeC`: partition of $2$-element subsets of $\mathrm{Dic}_{4n}$.
* `Papers.arxiv_2602_09073.sizeThreeTypeA`, `Papers.arxiv_2602_09073.sizeThreeTypeB`,
  `Papers.arxiv_2602_09073.sizeThreeTypeC`, `Papers.arxiv_2602_09073.sizeThreeTypeD`:
  partition of $3$-element subsets of $\mathrm{Dic}_{4n}$.
* `Papers.arxiv_2602_09073.halfGroupArcType`: the boundary family of $2n$-element subsets
  $A = R \cup Sb$ where $R = \{a^r, \dots, a^{r+n-1}\}$ ($0 \le r \le n$) and
  $S \subseteq \mathcal{R}_0$ with $|S| = n$.

## Source correspondence

Corresponds to `Main.tex` (v1, Section 1):
* Conjecture 1.2 (`\label{millerconjecture}`, `Main.tex:117`, `\cite{Miller_Vissuet_2014}`):
  `millerVissuetConjecture`.
* Presentation of $\mathrm{Dic}_{4n}$ (`Main.tex:121`): `genA`, `genB`, `genA_pow_two_mul`,
  `genA_pow_eq_genB_sq`, `genB_inv_mul_genA_mul_genB`.
* Lemma 1.3 (`Main.tex:123-130`, `\cite[Lemma 2.6]{Cheng_Feng_Huang_2019}`): `genB_mul_rot`,
  `rot_mul_genB`, `refl_mul_refl`, `genB_mul_rot_inv`, `refl_inv`.
* Explicit representation (`Main.tex:132`): `rot`, `refl`, `rot_or_refl`, `rot_injective`,
  `refl_injective`.
* Case $n = 1$ (`Main.tex:134`): `quaternionGroupOneEquivZModFour`,
  `isMulDivBalanced_quaternionGroup_one`.
* Count notation (`Main.tex:183-199`): `familyMulDominantCount`, `familyDivDominantCount`,
  `familyMulDivBalancedCount`, `rotCoset`, `reflCoset`.
* Super-half balancedness (`Main.tex:261`, `\cite[Theorem 2.1]{gr12}`):
  `isMulDivBalanced_of_two_mul_lt_card`.
* Subset-type decompositions (`Main.tex:264-265`, `Main.tex:465-468`, `Main.tex:676-681`):
  `sizeTwoTypeA`–`sizeTwoTypeC`, `sizeThreeTypeA`–`sizeThreeTypeD`, `halfGroupArcType`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-! ### 1. Dicyclic Group Coordinates and Presentation Relations -/

/-- The rotation generator $a$ of $\mathrm{Dic}_{4n}$. -/
def genA (n : ℕ) : QuaternionGroup n :=
  QuaternionGroup.a 1

/-- The reflection generator $b$ of $\mathrm{Dic}_{4n}$. -/
def genB (n : ℕ) : QuaternionGroup n :=
  QuaternionGroup.xa 0

/-- The rotation element $a^i \in \mathrm{Dic}_{4n}$ for $i \in \mathbb{Z}/2n\mathbb{Z}$. -/
def rot (n : ℕ) (i : ZMod (2 * n)) : QuaternionGroup n :=
  QuaternionGroup.a i

/-- The reflection element $a^i b \in \mathrm{Dic}_{4n}$ for $i \in \mathbb{Z}/2n\mathbb{Z}$. -/
def refl (n : ℕ) (i : ZMod (2 * n)) : QuaternionGroup n :=
  QuaternionGroup.a i * QuaternionGroup.xa 0

/-- Definitional unfolding of `genA`. -/
theorem genA_def (n : ℕ) : genA n = QuaternionGroup.a 1 := by
  rfl

/-- Definitional unfolding of `genB`. -/
theorem genB_def (n : ℕ) : genB n = QuaternionGroup.xa 0 := by
  rfl

/-- Definitional unfolding of `rot`. -/
theorem rot_def (n : ℕ) (i : ZMod (2 * n)) : rot n i = QuaternionGroup.a i := by
  rfl

/-- Definitional unfolding of `refl`. -/
theorem refl_def (n : ℕ) (i : ZMod (2 * n)) :
    refl n i = QuaternionGroup.a i * QuaternionGroup.xa 0 := by
  rfl

theorem refl_eq_xa (n : ℕ) (i : ZMod (2 * n)) : refl n i = QuaternionGroup.xa (-i) := by
  simp [refl]

theorem xa_eq_refl (n : ℕ) (i : ZMod (2 * n)) : QuaternionGroup.xa i = refl n (-i) := by
  simp [refl_eq_xa]

@[simp]
theorem rot_zero (n : ℕ) : rot n 0 = 1 := by
  rfl

@[simp]
theorem refl_zero (n : ℕ) : refl n 0 = genB n := by
  simp [refl, genB]

@[simp]
theorem rot_natCast_eq_genA_pow (n k : ℕ) : rot n (k : ZMod (2 * n)) = genA n ^ k := by
  simp [rot, genA]

theorem refl_eq_rot_mul_genB (n : ℕ) (i : ZMod (2 * n)) : refl n i = rot n i * genB n := by
  rfl

/-- Presentation relation $a^{2n} = 1$ in $\mathrm{Dic}_{4n}$. -/
theorem genA_pow_two_mul (n : ℕ) : genA n ^ (2 * n) = 1 := by
  exact QuaternionGroup.a_one_pow_n

/-- Presentation relation $a^n = b^2$ in $\mathrm{Dic}_{4n}$. -/
theorem genA_pow_eq_genB_sq (n : ℕ) : genA n ^ n = genB n ^ 2 := by
  simp [genA, genB]

/-- Presentation relation $b^{-1} a b = a^{-1}$ in $\mathrm{Dic}_{4n}$. -/
theorem genB_inv_mul_genA_mul_genB (n : ℕ) : (genB n)⁻¹ * genA n * genB n = (genA n)⁻¹ := by
  have h1 : (genB n)⁻¹ = QuaternionGroup.xa ((n : ZMod (2 * n)) + 0) := rfl
  rw [add_zero] at h1
  rw [h1, genA, genB]
  simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  have hinv : (QuaternionGroup.a (1 : ZMod (2 * n)))⁻¹ = QuaternionGroup.a (-1) := rfl
  rw [hinv]
  congr 1
  ring

/-! ### 2. Lemma 1.3 (Cheng--Feng--Huang) and Multiplication / Division Arithmetic -/

private theorem n_add_n_eq_zero (n : ℕ) :
    (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
  simpa [Nat.cast_mul, two_mul] using h2n

/-- Part (1a) of Lemma 1.3 (`Cheng_Feng_Huang_2019`, Lemma 2.6): $b a^k = a^{-k} b$. -/
theorem genB_mul_rot (n : ℕ) (k : ZMod (2 * n)) : genB n * rot n k = rot n (-k) * genB n := by
  simp [genB, rot]

/-- Part (1b) of Lemma 1.3 (`Cheng_Feng_Huang_2019`, Lemma 2.6): $a^k b = b a^{-k}$. -/
theorem rot_mul_genB (n : ℕ) (k : ZMod (2 * n)) : rot n k * genB n = genB n * rot n (-k) := by
  simp [genB, rot]

/-- Part (2) of Lemma 1.3 (`Cheng_Feng_Huang_2019`, Lemma 2.6): $a^k b a^m b = a^{k - m + n}$. -/
@[simp]
theorem refl_mul_refl (n : ℕ) (k m : ZMod (2 * n)) :
    refl n k * refl n m = rot n (k - m + (n : ZMod (2 * n))) := by
  simp only [refl_eq_xa, QuaternionGroup.xa_mul_xa, rot]
  congr 1
  ring

/-- Part (3a) of Lemma 1.3 (`Cheng_Feng_Huang_2019`, Lemma 2.6): $(b a^k)^{-1} = b a^{n + k}$. -/
theorem genB_mul_rot_inv (n : ℕ) (k : ZMod (2 * n)) :
    (genB n * rot n k)⁻¹ = genB n * rot n ((n : ZMod (2 * n)) + k) := by
  have h1 : genB n * rot n k = QuaternionGroup.xa k := by simp [genB, rot]
  have h2 : genB n * rot n ((n : ZMod (2 * n)) + k) =
      QuaternionGroup.xa ((n : ZMod (2 * n)) + k) := by
    simp [genB, rot]
  rw [h1, h2]
  rfl

/-- Part (3b) of Lemma 1.3 (`Cheng_Feng_Huang_2019`, Lemma 2.6): $(a^k b)^{-1} = a^{n + k} b$. -/
@[simp]
theorem refl_inv (n : ℕ) (k : ZMod (2 * n)) :
    (refl n k)⁻¹ = refl n ((n : ZMod (2 * n)) + k) := by
  rw [refl_eq_xa, refl_eq_xa]
  have h : (QuaternionGroup.xa (-k))⁻¹ = QuaternionGroup.xa ((n : ZMod (2 * n)) + -k) := rfl
  rw [h]
  congr 1
  have h2n := n_add_n_eq_zero n
  calc
    (n : ZMod (2 * n)) + -k
      = (n : ZMod (2 * n)) + -k - ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) := by
        rw [h2n, sub_zero]
    _ = -((n : ZMod (2 * n)) + k) := by ring

@[simp]
theorem rot_mul_rot (n : ℕ) (i j : ZMod (2 * n)) : rot n i * rot n j = rot n (i + j) := by
  rfl

@[simp]
theorem rot_mul_refl (n : ℕ) (i j : ZMod (2 * n)) : rot n i * refl n j = refl n (i + j) := by
  simp only [refl_eq_xa, rot, QuaternionGroup.a_mul_xa]
  congr 1
  ring

@[simp]
theorem refl_mul_rot (n : ℕ) (i j : ZMod (2 * n)) : refl n i * rot n j = refl n (i - j) := by
  simp only [refl_eq_xa, rot, QuaternionGroup.xa_mul_a]
  congr 1
  ring

@[simp]
theorem rot_inv (n : ℕ) (i : ZMod (2 * n)) : (rot n i)⁻¹ = rot n (-i) := by
  rfl

@[simp]
theorem rot_div_rot (n : ℕ) (i j : ZMod (2 * n)) : rot n i / rot n j = rot n (i - j) := by
  rw [div_eq_mul_inv, rot_inv, rot_mul_rot, sub_eq_add_neg]

@[simp]
theorem rot_div_refl (n : ℕ) (i j : ZMod (2 * n)) :
    rot n i / refl n j = refl n (i + j + (n : ZMod (2 * n))) := by
  rw [div_eq_mul_inv, refl_inv, rot_mul_refl]
  congr 1
  ring

@[simp]
theorem refl_div_rot (n : ℕ) (i j : ZMod (2 * n)) : refl n i / rot n j = refl n (i + j) := by
  rw [div_eq_mul_inv, rot_inv, refl_mul_rot, sub_neg_eq_add]

@[simp]
theorem refl_div_refl (n : ℕ) (i j : ZMod (2 * n)) : refl n i / refl n j = rot n (i - j) := by
  rw [div_eq_mul_inv, refl_inv, refl_mul_refl]
  congr 1
  calc
    i - ((n : ZMod (2 * n)) + j) + (n : ZMod (2 * n))
      = i - j - (n : ZMod (2 * n)) + (n : ZMod (2 * n)) := by ring
    _ = i - j := sub_add_cancel _ _

/-- Injectivity of `rot n`. -/
theorem rot_injective (n : ℕ) : Function.Injective (rot n) := by
  intro i j h
  injection h

/-- Injectivity of `refl n`. -/
theorem refl_injective (n : ℕ) : Function.Injective (refl n) := by
  intro i j h
  simp only [refl_eq_xa] at h
  injection h with h'
  exact neg_injective h'

@[simp]
theorem rot_inj {n : ℕ} {i j : ZMod (2 * n)} : rot n i = rot n j ↔ i = j :=
  (rot_injective n).eq_iff

@[simp]
theorem refl_inj {n : ℕ} {i j : ZMod (2 * n)} : refl n i = refl n j ↔ i = j :=
  (refl_injective n).eq_iff

@[simp]
theorem rot_ne_refl (n : ℕ) (i j : ZMod (2 * n)) : rot n i ≠ refl n j := by
  simp [rot, refl_eq_xa]

@[simp]
theorem refl_ne_rot (n : ℕ) (i j : ZMod (2 * n)) : refl n i ≠ rot n j :=
  (rot_ne_refl n j i).symm

/-- Every element of `QuaternionGroup n` is uniquely either `rot n i` or `refl n i`. -/
theorem rot_or_refl (n : ℕ) (g : QuaternionGroup n) :
    (∃ i : ZMod (2 * n), g = rot n i) ∨ (∃ i : ZMod (2 * n), g = refl n i) := by
  cases g with
  | a i => exact Or.inl ⟨i, rfl⟩
  | xa i => exact Or.inr ⟨-i, by simp [refl_eq_xa]⟩

/-! ### 3. Shifted Cosets $\mathcal{R}_{2r}$ and $\mathcal{F}_{2r}$ and Case $n = 1$ -/

/-- The rotation coset $\mathcal{R}_{2r} = \{a^{2r}, a^{2r+1}, \dots, a^{2r+2n-1}\}$. -/
def rotCoset (n r : ℕ) : Finset (QuaternionGroup n) :=
  (Finset.range (2 * n)).image fun t ↦ rot n ((2 * r + t : ℕ) : ZMod (2 * n))

/-- Definitional unfolding of `rotCoset`. -/
theorem rotCoset_def (n r : ℕ) :
    rotCoset n r =
      (Finset.range (2 * n)).image fun t ↦ rot n ((2 * r + t : ℕ) : ZMod (2 * n)) := by
  rfl

/-- The reflection coset $\mathcal{F}_{2r} = \{a^{2r}b, a^{2r+1}b, \dots, a^{2r+2n-1}b\}$. -/
def reflCoset (n r : ℕ) : Finset (QuaternionGroup n) :=
  (Finset.range (2 * n)).image fun t ↦ refl n ((2 * r + t : ℕ) : ZMod (2 * n))

/-- Definitional unfolding of `reflCoset`. -/
theorem reflCoset_def (n r : ℕ) :
    reflCoset n r =
      (Finset.range (2 * n)).image fun t ↦ refl n ((2 * r + t : ℕ) : ZMod (2 * n)) := by
  rfl

theorem mem_rotCoset_iff {n r : ℕ} [NeZero n] {g : QuaternionGroup n} :
    g ∈ rotCoset n r ↔ ∃ i : ZMod (2 * n), g = rot n i := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  simp only [rotCoset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    let offset : ZMod (2 * n) := i - ((2 * r : ℕ) : ZMod (2 * n))
    refine ⟨offset.val, ZMod.val_lt offset, ?_⟩
    congr 1
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]

theorem mem_reflCoset_iff {n r : ℕ} [NeZero n] {g : QuaternionGroup n} :
    g ∈ reflCoset n r ↔ ∃ i : ZMod (2 * n), g = refl n i := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  simp only [reflCoset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    let offset : ZMod (2 * n) := i - ((2 * r : ℕ) : ZMod (2 * n))
    refine ⟨offset.val, ZMod.val_lt offset, ?_⟩
    congr 1
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]

theorem rotCoset_eq_rotCoset_zero (n r : ℕ) [NeZero n] : rotCoset n r = rotCoset n 0 := by
  ext g
  simp [mem_rotCoset_iff]

theorem reflCoset_eq_reflCoset_zero (n r : ℕ) [NeZero n] : reflCoset n r = reflCoset n 0 := by
  ext g
  simp [mem_reflCoset_iff]

theorem rotCoset_union_reflCoset (n r : ℕ) [NeZero n] :
    rotCoset n r ∪ reflCoset n r = Finset.univ := by
  ext g
  simp only [Finset.mem_union, mem_rotCoset_iff, mem_reflCoset_iff, Finset.mem_univ, iff_true]
  exact rot_or_refl n g

theorem disjoint_rotCoset_reflCoset (n r : ℕ) [NeZero n] :
    Disjoint (rotCoset n r) (reflCoset n r) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨i, rfl⟩ := mem_rotCoset_iff.mp h1
  obtain ⟨j, h⟩ := mem_reflCoset_iff.mp h2
  exact rot_ne_refl n i j h

theorem card_rotCoset (n r : ℕ) [NeZero n] : #(rotCoset n r) = 2 * n := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  rw [rotCoset, Finset.card_image_of_injOn, Finset.card_range]
  intro t1 ht1 t2 ht2 h
  rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
  rw [rot_inj] at h
  have hcast : ((t1 : ℕ) : ZMod (2 * n)) = ((t2 : ℕ) : ZMod (2 * n)) := by
    have := congrArg (· - ((2 * r : ℕ) : ZMod (2 * n))) h
    simpa [Nat.cast_add] using this
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt ht1, ZMod.val_natCast_of_lt ht2] at hval

theorem card_reflCoset (n r : ℕ) [NeZero n] : #(reflCoset n r) = 2 * n := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  rw [reflCoset, Finset.card_image_of_injOn, Finset.card_range]
  intro t1 ht1 t2 ht2 h
  rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
  rw [refl_inj] at h
  have hcast : ((t1 : ℕ) : ZMod (2 * n)) = ((t2 : ℕ) : ZMod (2 * n)) := by
    have := congrArg (· - ((2 * r : ℕ) : ZMod (2 * n))) h
    simpa [Nat.cast_add] using this
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt ht1, ZMod.val_natCast_of_lt ht2] at hval

/-- Group isomorphism $\mathrm{Dic}_4 \simeq \mathbb{Z}/4\mathbb{Z}$ (`Main.tex:134`). -/
def quaternionGroupOneEquivZModFour : QuaternionGroup 1 ≃* Multiplicative (ZMod 4) where
  toFun
    | QuaternionGroup.a i => Multiplicative.ofAdd (2 * (i.val : ZMod 4))
    | QuaternionGroup.xa i => Multiplicative.ofAdd (1 + 2 * (i.val : ZMod 4))
  invFun x :=
    match (Multiplicative.toAdd x).val with
    | 0 => QuaternionGroup.a 0
    | 1 => QuaternionGroup.xa 0
    | 2 => QuaternionGroup.a 1
    | _ => QuaternionGroup.xa 1
  left_inv := by
    rintro (i | i) <;> fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨y, hy⟩
    interval_cases y <;> rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

/-- When $n = 1$, every subset of $\mathrm{Dic}_4$ is balanced (`Main.tex:134`). -/
theorem isMulDivBalanced_quaternionGroup_one (A : Finset (QuaternionGroup 1)) :
    A.IsMulDivBalanced := by
  let f : QuaternionGroup 1 → ZMod 4 := fun x ↦
    Multiplicative.toAdd (quaternionGroupOneEquivZModFour x)
  have hf_inj : Function.Injective f :=
    Multiplicative.toAdd.injective.comp quaternionGroupOneEquivZModFour.injective
  have hf_mul : ∀ x y : QuaternionGroup 1, f (x * y) = f x + f y := fun x y ↦ by
    simp [f, map_mul]
  have hf_div : ∀ x y : QuaternionGroup 1, f (x / y) = f x - f y := fun x y ↦ by
    simp [f, map_div]
  have hmul_im : (A * A).image f = A.image f + A.image f := by
    ext z
    simp only [Finset.mem_image, Finset.mem_mul, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (hf_mul a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, hf_mul a b⟩
  have hdiv_im : (A / A).image f = A.image f - A.image f := by
    ext z
    simp only [Finset.mem_image, Finset.mem_div, Finset.mem_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (hf_div a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a / b, ⟨a, ha, b, hb, rfl⟩, hf_div a b⟩
  rw [Finset.isMulDivBalanced_iff, ← Finset.card_image_of_injective (A * A) hf_inj,
    ← Finset.card_image_of_injective (A / A) hf_inj, hmul_im, hdiv_im]
  exact Finset.isAddSubBalanced_iff.mp (ZMod.isAddSubBalanced_four (A.image f))

/-- Conjecture 1.2 (`\label{millerconjecture}`, `Main.tex:117`, `\cite{Miller_Vissuet_2014}`):
for every integer $n \ge 3$, $D_{2n}$ (`DihedralGroup n`) contains strictly more MSTD subsets
than MDTS subsets. -/
abbrev millerVissuetConjecture : Prop := DihedralGroup.MillerVissuetConjecture

/-- Consequence of `\cite[Theorem 2.1]{gr12}` (`Main.tex:261`): every subset
$A \subseteq \mathrm{Dic}_{4n}$ with $|A| > 2n$ is balanced. -/
theorem isMulDivBalanced_of_two_mul_lt_card {n : ℕ} [NeZero n]
    {A : Finset (QuaternionGroup n)} (hA : 2 * n < #A) : A.IsMulDivBalanced := by
  apply Finset.isMulDivBalanced_of_card_lt_two_mul
  rw [QuaternionGroup.card]
  omega

/-! ### 4. Restricted Subset-Family Counts and Partitions -/

/-- Number of MSTD subsets of cardinality `k` in a finite family `ℱ` of subsets of
$\mathrm{Dic}_{4n}$. -/
def familyMulDominantCount (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) : ℕ :=
  #(ℱ.filter fun A ↦ #A = k ∧ A.IsMulDominant)

/-- Definitional unfolding of `familyMulDominantCount`. -/
theorem familyMulDominantCount_def (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) :
    familyMulDominantCount n k ℱ = #(ℱ.filter fun A ↦ #A = k ∧ A.IsMulDominant) := by
  rfl

/-- Number of MDTS subsets of cardinality `k` in a finite family `ℱ` of subsets of
$\mathrm{Dic}_{4n}$. -/
def familyDivDominantCount (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) : ℕ :=
  #(ℱ.filter fun A ↦ #A = k ∧ A.IsDivDominant)

/-- Definitional unfolding of `familyDivDominantCount`. -/
theorem familyDivDominantCount_def (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) :
    familyDivDominantCount n k ℱ = #(ℱ.filter fun A ↦ #A = k ∧ A.IsDivDominant) := by
  rfl

/-- Number of balanced subsets of cardinality `k` in a finite family `ℱ` of subsets of
$\mathrm{Dic}_{4n}$. -/
def familyMulDivBalancedCount (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) : ℕ :=
  #(ℱ.filter fun A ↦ #A = k ∧ A.IsMulDivBalanced)

/-- Definitional unfolding of `familyMulDivBalancedCount`. -/
theorem familyMulDivBalancedCount_def (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) :
    familyMulDivBalancedCount n k ℱ = #(ℱ.filter fun A ↦ #A = k ∧ A.IsMulDivBalanced) := by
  rfl

/-- Partition identity on any finite subset family `ℱ`. -/
theorem familyCounts_sum_eq (n k : ℕ) (ℱ : Finset (Finset (QuaternionGroup n))) :
    familyMulDominantCount n k ℱ + familyDivDominantCount n k ℱ +
      familyMulDivBalancedCount n k ℱ = #(ℱ.filter fun A ↦ #A = k) := by
  unfold familyMulDominantCount familyDivDominantCount familyMulDivBalancedCount
  let P := ℱ.filter fun A ↦ #A = k
  have h1 : (ℱ.filter fun A ↦ #A = k ∧ A.IsMulDominant) = P.filter Finset.IsMulDominant := by
    ext A; simp [P, and_assoc]
  have h2 : (ℱ.filter fun A ↦ #A = k ∧ A.IsDivDominant) = P.filter Finset.IsDivDominant := by
    ext A; simp [P, and_assoc]
  have h3 : (ℱ.filter fun A ↦ #A = k ∧ A.IsMulDivBalanced) =
      P.filter Finset.IsMulDivBalanced := by
    ext A; simp [P, and_assoc]
  rw [h1, h2, h3]
  have hd12 : Disjoint (P.filter Finset.IsMulDominant) (P.filter Finset.IsDivDominant) :=
    Finset.disjoint_filter.mpr fun _ _ hm hd ↦ hm.not_isDivDominant hd
  have hd123 : Disjoint (P.filter Finset.IsMulDominant ∪ P.filter Finset.IsDivDominant)
      (P.filter Finset.IsMulDivBalanced) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ hm hb ↦ hm.not_isMulDivBalanced hb,
      Finset.disjoint_filter.mpr fun _ _ hd hb ↦ hd.not_isMulDivBalanced hb⟩
  have hunion : (P.filter Finset.IsMulDominant ∪ P.filter Finset.IsDivDominant) ∪
      P.filter Finset.IsMulDivBalanced = P := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩ <;> exact hP, fun hP ↦ ?_⟩
    rcases Finset.isMulDominant_or_isMulDivBalanced_or_isDivDominant A with hm | hb | hd
    · exact Or.inl (Or.inl ⟨hP, hm⟩)
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl (Or.inr ⟨hP, hd⟩)
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion]

theorem familyMulDominantCount_union_of_disjoint {n k : ℕ}
    {ℱ₁ ℱ₂ : Finset (Finset (QuaternionGroup n))} (hd : Disjoint ℱ₁ ℱ₂) :
    familyMulDominantCount n k (ℱ₁ ∪ ℱ₂) =
      familyMulDominantCount n k ℱ₁ + familyMulDominantCount n k ℱ₂ := by
  unfold familyMulDominantCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

theorem familyDivDominantCount_union_of_disjoint {n k : ℕ}
    {ℱ₁ ℱ₂ : Finset (Finset (QuaternionGroup n))} (hd : Disjoint ℱ₁ ℱ₂) :
    familyDivDominantCount n k (ℱ₁ ∪ ℱ₂) =
      familyDivDominantCount n k ℱ₁ + familyDivDominantCount n k ℱ₂ := by
  unfold familyDivDominantCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

theorem familyMulDivBalancedCount_union_of_disjoint {n k : ℕ}
    {ℱ₁ ℱ₂ : Finset (Finset (QuaternionGroup n))} (hd : Disjoint ℱ₁ ℱ₂) :
    familyMulDivBalancedCount n k (ℱ₁ ∪ ℱ₂) =
      familyMulDivBalancedCount n k ℱ₁ + familyMulDivBalancedCount n k ℱ₂ := by
  unfold familyMulDivBalancedCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

theorem mulDominantCardCount_eq_familyMulDominantCount (n k : ℕ) [NeZero n] :
    Group.mulDominantCardCount (QuaternionGroup n) k =
      familyMulDominantCount n k ((Finset.univ : Finset (QuaternionGroup n)).powersetCard k) := by
  rw [Group.mulDominantCardCount_eq_card_filter, familyMulDominantCount]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

theorem divDominantCardCount_eq_familyDivDominantCount (n k : ℕ) [NeZero n] :
    Group.divDominantCardCount (QuaternionGroup n) k =
      familyDivDominantCount n k ((Finset.univ : Finset (QuaternionGroup n)).powersetCard k) := by
  rw [Group.divDominantCardCount_eq_card_filter, familyDivDominantCount]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

theorem mulDivBalancedCardCount_eq_familyMulDivBalancedCount (n k : ℕ) [NeZero n] :
    Group.mulDivBalancedCardCount (QuaternionGroup n) k =
      familyMulDivBalancedCount n k
        ((Finset.univ : Finset (QuaternionGroup n)).powersetCard k) := by
  rw [Group.mulDivBalancedCardCount_eq_card_filter, familyMulDivBalancedCount]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

/-! ### 5. Exact Subset-Type Families for Sizes $2$, $3$, and $2n$ -/

/-- Type $A$ subsets of size $2$ in $\mathrm{Dic}_{4n}$: $\{a^i, a^j\} \subseteq \mathcal{R}_0$
with $i \neq j$ (`Main.tex:466`). -/
def sizeTwoTypeA (n : ℕ) : Finset (Finset (QuaternionGroup n)) :=
  (rotCoset n 0).powersetCard 2

/-- Definitional unfolding of `sizeTwoTypeA`. -/
theorem sizeTwoTypeA_def (n : ℕ) :
    sizeTwoTypeA n = (rotCoset n 0).powersetCard 2 := by
  rfl

/-- Type $B$ subsets of size $2$ in $\mathrm{Dic}_{4n}$: $\{a^i, a^j b\}$ (`Main.tex:467`). -/
def sizeTwoTypeB (n : ℕ) [NeZero n] : Finset (Finset (QuaternionGroup n)) :=
  ((Finset.univ : Finset (ZMod (2 * n))) ×ˢ (Finset.univ : Finset (ZMod (2 * n)))).image
    fun p ↦ {rot n p.1, refl n p.2}

/-- Definitional unfolding of `sizeTwoTypeB`. -/
theorem sizeTwoTypeB_def (n : ℕ) [NeZero n] :
    sizeTwoTypeB n =
      ((Finset.univ : Finset (ZMod (2 * n))) ×ˢ (Finset.univ : Finset (ZMod (2 * n)))).image
        fun p ↦ {rot n p.1, refl n p.2} := by
  rfl

/-- Type $C$ subsets of size $2$ in $\mathrm{Dic}_{4n}$: $\{a^i b, a^j b\} \subseteq \mathcal{F}_0$
with $i \neq j$ (`Main.tex:468`). -/
def sizeTwoTypeC (n : ℕ) : Finset (Finset (QuaternionGroup n)) :=
  (reflCoset n 0).powersetCard 2

/-- Definitional unfolding of `sizeTwoTypeC`. -/
theorem sizeTwoTypeC_def (n : ℕ) :
    sizeTwoTypeC n = (reflCoset n 0).powersetCard 2 := by
  rfl

theorem disjoint_sizeTwoTypeA_sizeTwoTypeB (n : ℕ) [NeZero n] :
    Disjoint (sizeTwoTypeA n) (sizeTwoTypeB n) := by
  rw [Finset.disjoint_left]
  intro S hA hB
  rcases Finset.mem_image.mp hB with ⟨⟨i, j⟩, _, rfl⟩
  have hsub := (Finset.mem_powersetCard.mp hA).1
  have hmem : refl n j ∈ rotCoset n 0 := hsub (by simp)
  obtain ⟨k, hk⟩ := mem_rotCoset_iff.mp hmem
  exact refl_ne_rot n j k hk

theorem disjoint_sizeTwoTypeA_sizeTwoTypeC (n : ℕ) [NeZero n] :
    Disjoint (sizeTwoTypeA n) (sizeTwoTypeC n) := by
  rw [Finset.disjoint_left]
  intro S hA hC
  obtain ⟨hsubA, hcardA⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hsubC, _⟩ := Finset.mem_powersetCard.mp hC
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.mp (disjoint_rotCoset_reflCoset n 0) (hsubA hx) (hsubC hx)

theorem disjoint_sizeTwoTypeB_sizeTwoTypeC (n : ℕ) [NeZero n] :
    Disjoint (sizeTwoTypeB n) (sizeTwoTypeC n) := by
  rw [Finset.disjoint_left]
  intro S hB hC
  rcases Finset.mem_image.mp hB with ⟨⟨i, j⟩, _, rfl⟩
  have hsub := (Finset.mem_powersetCard.mp hC).1
  have hmem : rot n i ∈ reflCoset n 0 := hsub (by simp)
  obtain ⟨k, hk⟩ := mem_reflCoset_iff.mp hmem
  exact rot_ne_refl n i k hk

/-- Every $2$-element subset of $\mathrm{Dic}_{4n}$ belongs to `sizeTwoTypeA`, `sizeTwoTypeB`, or
`sizeTwoTypeC` (`Main.tex:465-468`). -/
theorem powersetCard_two_eq_union (n : ℕ) [NeZero n] :
    (Finset.univ : Finset (QuaternionGroup n)).powersetCard 2 =
      (sizeTwoTypeA n ∪ sizeTwoTypeB n) ∪ sizeTwoTypeC n := by
  ext S
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union]
  constructor
  · intro hcard
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases rot_or_refl n x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases rot_or_refl n y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left; left
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact mem_rotCoset_iff.mpr ⟨_, rfl⟩
    · left; right
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    · left; right
      refine Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, ?_⟩
      exact Finset.pair_comm (rot n j) (refl n i)
    · right
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact mem_reflCoset_iff.mpr ⟨_, rfl⟩
  · rintro ((hA | hB) | hC)
    · exact (Finset.mem_powersetCard.mp hA).2
    · rcases Finset.mem_image.mp hB with ⟨⟨i, j⟩, _, rfl⟩
      exact Finset.card_pair (rot_ne_refl n i j)
    · exact (Finset.mem_powersetCard.mp hC).2

/-- Type $A$ subsets of size $3$ in $\mathrm{Dic}_{4n}$: $\{a^i, a^j, a^k\} \subseteq \mathcal{R}_0$
(`Main.tex:677`). -/
def sizeThreeTypeA (n : ℕ) : Finset (Finset (QuaternionGroup n)) :=
  (rotCoset n 0).powersetCard 3

/-- Definitional unfolding of `sizeThreeTypeA`. -/
theorem sizeThreeTypeA_def (n : ℕ) :
    sizeThreeTypeA n = (rotCoset n 0).powersetCard 3 := by
  rfl

/-- Type $B$ subsets of size $3$ in $\mathrm{Dic}_{4n}$: $\{a^i, a^j, a^k b\}$ with $i \neq j$
(`Main.tex:678`). -/
def sizeThreeTypeB (n : ℕ) : Finset (Finset (QuaternionGroup n)) :=
  ((rotCoset n 0).powersetCard 2 ×ˢ reflCoset n 0).image fun p ↦ insert p.2 p.1

/-- Definitional unfolding of `sizeThreeTypeB`. -/
theorem sizeThreeTypeB_def (n : ℕ) :
    sizeThreeTypeB n =
      ((rotCoset n 0).powersetCard 2 ×ˢ reflCoset n 0).image fun p ↦ insert p.2 p.1 := by
  rfl

/-- Type $C$ subsets of size $3$ in $\mathrm{Dic}_{4n}$: $\{a^i, a^j b, a^k b\}$ with $j \neq k$
(`Main.tex:679`). -/
def sizeThreeTypeC (n : ℕ) : Finset (Finset (QuaternionGroup n)) :=
  (rotCoset n 0 ×ˢ (reflCoset n 0).powersetCard 2).image fun p ↦ insert p.1 p.2

/-- Definitional unfolding of `sizeThreeTypeC`. -/
theorem sizeThreeTypeC_def (n : ℕ) :
    sizeThreeTypeC n =
      (rotCoset n 0 ×ˢ (reflCoset n 0).powersetCard 2).image fun p ↦ insert p.1 p.2 := by
  rfl

/-- Type $D$ subsets of size $3$ in $\mathrm{Dic}_{4n}$:
$\{a^i b, a^j b, a^k b\} \subseteq \mathcal{F}_0$ (`Main.tex:680`). -/
def sizeThreeTypeD (n : ℕ) : Finset (Finset (QuaternionGroup n)) :=
  (reflCoset n 0).powersetCard 3

/-- Definitional unfolding of `sizeThreeTypeD`. -/
theorem sizeThreeTypeD_def (n : ℕ) :
    sizeThreeTypeD n = (reflCoset n 0).powersetCard 3 := by
  rfl

private theorem count_rot_of_mem_sizeThreeTypeA {n : ℕ} [NeZero n]
    {S : Finset (QuaternionGroup n)} (h : S ∈ sizeThreeTypeA n) :
    #(S ∩ rotCoset n 0) = 3 ∧ #(S ∩ reflCoset n 0) = 0 := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h
  have h1 : S ∩ rotCoset n 0 = S := Finset.inter_eq_left.mpr hsub
  have h2 : S ∩ reflCoset n 0 = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp
      ((disjoint_rotCoset_reflCoset n 0).mono_left hsub)
  rw [h1, h2, hcard, Finset.card_empty]
  exact ⟨rfl, rfl⟩

private theorem count_rot_of_mem_sizeThreeTypeB {n : ℕ} [NeZero n]
    {S : Finset (QuaternionGroup n)} (h : S ∈ sizeThreeTypeB n) :
    #(S ∩ rotCoset n 0) = 2 ∧ #(S ∩ reflCoset n 0) = 1 := by
  rcases Finset.mem_image.mp h with ⟨⟨R, f⟩, hp, rfl⟩
  rw [Finset.mem_product, Finset.mem_powersetCard] at hp
  obtain ⟨⟨hRsub, hRcard⟩, hf⟩ := hp
  have hf_not_rot : f ∉ rotCoset n 0 :=
    Finset.disjoint_right.mp (disjoint_rotCoset_reflCoset n 0) hf
  have h1 : insert f R ∩ rotCoset n 0 = R := by
    rw [Finset.insert_inter_of_notMem hf_not_rot, Finset.inter_eq_left.mpr hRsub]
  have hR_disj : Disjoint R (reflCoset n 0) :=
    (disjoint_rotCoset_reflCoset n 0).mono_left hRsub
  have h2 : insert f R ∩ reflCoset n 0 = {f} := by
    rw [Finset.insert_inter_of_mem hf, Finset.disjoint_iff_inter_eq_empty.mp hR_disj]
    rfl
  dsimp only
  rw [h1, h2, hRcard, Finset.card_singleton]
  exact ⟨rfl, rfl⟩

private theorem count_rot_of_mem_sizeThreeTypeC {n : ℕ} [NeZero n]
    {S : Finset (QuaternionGroup n)} (h : S ∈ sizeThreeTypeC n) :
    #(S ∩ rotCoset n 0) = 1 ∧ #(S ∩ reflCoset n 0) = 2 := by
  rcases Finset.mem_image.mp h with ⟨⟨r, F⟩, hp, rfl⟩
  rw [Finset.mem_product, Finset.mem_powersetCard] at hp
  obtain ⟨hr, ⟨hFsub, hFcard⟩⟩ := hp
  have hr_not_refl : r ∉ reflCoset n 0 :=
    Finset.disjoint_left.mp (disjoint_rotCoset_reflCoset n 0) hr
  have hF_disj : Disjoint F (rotCoset n 0) :=
    (disjoint_rotCoset_reflCoset n 0).symm.mono_left hFsub
  have h1 : insert r F ∩ rotCoset n 0 = {r} := by
    rw [Finset.insert_inter_of_mem hr, Finset.disjoint_iff_inter_eq_empty.mp hF_disj]
    rfl
  have h2 : insert r F ∩ reflCoset n 0 = F := by
    rw [Finset.insert_inter_of_notMem hr_not_refl, Finset.inter_eq_left.mpr hFsub]
  dsimp only
  rw [h1, h2, Finset.card_singleton, hFcard]
  exact ⟨rfl, rfl⟩

private theorem count_rot_of_mem_sizeThreeTypeD {n : ℕ} [NeZero n]
    {S : Finset (QuaternionGroup n)} (h : S ∈ sizeThreeTypeD n) :
    #(S ∩ rotCoset n 0) = 0 ∧ #(S ∩ reflCoset n 0) = 3 := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h
  have h1 : S ∩ rotCoset n 0 = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp
      ((disjoint_rotCoset_reflCoset n 0).symm.mono_left hsub)
  have h2 : S ∩ reflCoset n 0 = S := Finset.inter_eq_left.mpr hsub
  rw [h1, h2, Finset.card_empty, hcard]
  exact ⟨rfl, rfl⟩

theorem disjoint_sizeThreeTypeA_sizeThreeTypeB (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeA n) (sizeThreeTypeB n) :=
  Finset.disjoint_left.mpr fun _ hA hB ↦ by
    have := (count_rot_of_mem_sizeThreeTypeA hA).1
    have := (count_rot_of_mem_sizeThreeTypeB hB).1
    omega

theorem disjoint_sizeThreeTypeA_sizeThreeTypeC (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeA n) (sizeThreeTypeC n) :=
  Finset.disjoint_left.mpr fun _ hA hC ↦ by
    have := (count_rot_of_mem_sizeThreeTypeA hA).1
    have := (count_rot_of_mem_sizeThreeTypeC hC).1
    omega

theorem disjoint_sizeThreeTypeA_sizeThreeTypeD (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeA n) (sizeThreeTypeD n) :=
  Finset.disjoint_left.mpr fun _ hA hD ↦ by
    have := (count_rot_of_mem_sizeThreeTypeA hA).1
    have := (count_rot_of_mem_sizeThreeTypeD hD).1
    omega

theorem disjoint_sizeThreeTypeB_sizeThreeTypeC (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeB n) (sizeThreeTypeC n) :=
  Finset.disjoint_left.mpr fun _ hB hC ↦ by
    have := (count_rot_of_mem_sizeThreeTypeB hB).1
    have := (count_rot_of_mem_sizeThreeTypeC hC).1
    omega

theorem disjoint_sizeThreeTypeB_sizeThreeTypeD (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeB n) (sizeThreeTypeD n) :=
  Finset.disjoint_left.mpr fun _ hB hD ↦ by
    have := (count_rot_of_mem_sizeThreeTypeB hB).1
    have := (count_rot_of_mem_sizeThreeTypeD hD).1
    omega

theorem disjoint_sizeThreeTypeC_sizeThreeTypeD (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeC n) (sizeThreeTypeD n) :=
  Finset.disjoint_left.mpr fun _ hC hD ↦ by
    have := (count_rot_of_mem_sizeThreeTypeC hC).1
    have := (count_rot_of_mem_sizeThreeTypeD hD).1
    omega

/-- Every $3$-element subset of $\mathrm{Dic}_{4n}$ belongs to `sizeThreeTypeA`, `sizeThreeTypeB`,
`sizeThreeTypeC`, or `sizeThreeTypeD` (`Main.tex:676-681`). -/
theorem powersetCard_three_eq_union (n : ℕ) [NeZero n] :
    (Finset.univ : Finset (QuaternionGroup n)).powersetCard 3 =
      ((sizeThreeTypeA n ∪ sizeThreeTypeB n) ∪ sizeThreeTypeC n) ∪ sizeThreeTypeD n := by
  ext S
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union]
  constructor
  · intro hcard
    let R := S ∩ rotCoset n 0
    let F := S ∩ reflCoset n 0
    have hRF_union : R ∪ F = S := by
      rw [← Finset.inter_union_distrib_left, rotCoset_union_reflCoset, Finset.inter_univ]
    have hRF_disj : Disjoint R F :=
      (disjoint_rotCoset_reflCoset n 0).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : #R + #F = 3 := by
      rw [← Finset.card_union_of_disjoint hRF_disj, hRF_union, hcard]
    have hRsub : R ⊆ rotCoset n 0 := Finset.inter_subset_right
    have hFsub : F ⊆ reflCoset n 0 := Finset.inter_subset_right
    rcases (by omega :
        (#R = 3 ∧ #F = 0) ∨ (#R = 2 ∧ #F = 1) ∨ (#R = 1 ∧ #F = 2) ∨ (#R = 0 ∧ #F = 3)) with
      ⟨hR3, _⟩ | ⟨hR2, hF1⟩ | ⟨hR1, hF2⟩ | ⟨_, hF3⟩
    · left; left; left
      exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hRF_union.symm.subset
        (Finset.union_subset hRsub (by simp [Finset.card_eq_zero.mp ‹#F = 0›])), hcard⟩
    · left; left; right
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hF1
      have hf_mem : f ∈ reflCoset n 0 := hFsub (hf ▸ Finset.mem_singleton_self f)
      refine Finset.mem_image.mpr ⟨(R, f),
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRsub, hR2⟩, hf_mem⟩, ?_⟩
      rw [← hRF_union, hf, Finset.union_singleton]
    · left; right
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hR1
      have hr_mem : r ∈ rotCoset n 0 := hRsub (hr ▸ Finset.mem_singleton_self r)
      refine Finset.mem_image.mpr ⟨(r, F),
        Finset.mem_product.mpr ⟨hr_mem, Finset.mem_powersetCard.mpr ⟨hFsub, hF2⟩⟩, ?_⟩
      rw [← hRF_union, hr, Finset.singleton_union]
    · right
      exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hRF_union.symm.subset
        (Finset.union_subset (by simp [Finset.card_eq_zero.mp ‹#R = 0›]) hFsub), hcard⟩
  · rintro (((hA | hB) | hC) | hD)
    · exact (Finset.mem_powersetCard.mp hA).2
    · rcases Finset.mem_image.mp hB with ⟨⟨R, f⟩, hp, rfl⟩
      rw [Finset.mem_product, Finset.mem_powersetCard] at hp
      obtain ⟨⟨hRsub, hRcard⟩, hf⟩ := hp
      have hf_not : f ∉ R := fun h ↦
        Finset.disjoint_left.mp (disjoint_rotCoset_reflCoset n 0) (hRsub h) hf
      rw [Finset.card_insert_of_notMem hf_not, hRcard]
    · rcases Finset.mem_image.mp hC with ⟨⟨r, F⟩, hp, rfl⟩
      rw [Finset.mem_product, Finset.mem_powersetCard] at hp
      obtain ⟨hr, ⟨hFsub, hFcard⟩⟩ := hp
      have hr_not : r ∉ F := fun h ↦
        Finset.disjoint_left.mp (disjoint_rotCoset_reflCoset n 0) hr (hFsub h)
      rw [Finset.card_insert_of_notMem hr_not, hFcard]
    · exact (Finset.mem_powersetCard.mp hD).2

/-- The arithmetic-progression rotation arc $R_r = \{a^r, a^{r+1}, \dots, a^{r+n-1}\}$. -/
def rotArc (n r : ℕ) : Finset (QuaternionGroup n) :=
  (Finset.range n).image fun t ↦ rot n ((r + t : ℕ) : ZMod (2 * n))

/-- Definitional unfolding of `rotArc`. -/
theorem rotArc_def (n r : ℕ) :
    rotArc n r = (Finset.range n).image fun t ↦ rot n ((r + t : ℕ) : ZMod (2 * n)) := by
  rfl

/-- The reflection image $S b$ of a subset $S \subseteq \mathbb{Z}/2n\mathbb{Z}$ of exponents. -/
def reflOfExponents (n : ℕ) (S : Finset (ZMod (2 * n))) : Finset (QuaternionGroup n) :=
  S.image (refl n)

/-- Definitional unfolding of `reflOfExponents`. -/
theorem reflOfExponents_def (n : ℕ) (S : Finset (ZMod (2 * n))) :
    reflOfExponents n S = S.image (refl n) := by
  rfl

/-- The boundary family of subsets $A = R_r \cup S b \subseteq \mathrm{Dic}_{4n}$ of size $2n$,
where $0 \le r \le n$ and $S \subseteq \mathbb{Z}/2n\mathbb{Z}$ has cardinality $n$
(`Main.tex:264-265`). -/
def halfGroupArcType (n : ℕ) [NeZero n] : Finset (Finset (QuaternionGroup n)) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.univ : Finset (ZMod (2 * n))).powersetCard n).image
    fun p ↦ rotArc n p.1 ∪ reflOfExponents n p.2

/-- Definitional unfolding of `halfGroupArcType`. -/
theorem halfGroupArcType_def (n : ℕ) [NeZero n] :
    halfGroupArcType n =
      ((Finset.range (n + 1)) ×ˢ (Finset.univ : Finset (ZMod (2 * n))).powersetCard n).image
        fun p ↦ rotArc n p.1 ∪ reflOfExponents n p.2 := by
  rfl

theorem card_rotArc (n r : ℕ) [NeZero n] : #(rotArc n r) = n := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  rw [rotArc, Finset.card_image_of_injOn, Finset.card_range]
  intro t1 ht1 t2 ht2 h
  rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
  rw [rot_inj] at h
  have hcast : ((t1 : ℕ) : ZMod (2 * n)) = ((t2 : ℕ) : ZMod (2 * n)) := by
    have := congrArg (· - ((r : ℕ) : ZMod (2 * n))) h
    simpa [Nat.cast_add] using this
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact hval

theorem card_reflOfExponents (n : ℕ) (S : Finset (ZMod (2 * n))) :
    #(reflOfExponents n S) = #S := by
  exact Finset.card_image_of_injective S (refl_injective n)

theorem disjoint_rotArc_reflOfExponents (n r : ℕ) (S : Finset (ZMod (2 * n))) :
    Disjoint (rotArc n r) (reflOfExponents n S) := by
  rw [Finset.disjoint_left]
  intro g hR hS
  rcases Finset.mem_image.mp hR with ⟨t, _, rfl⟩
  rcases Finset.mem_image.mp hS with ⟨s, _, h⟩
  exact refl_ne_rot n s _ h

theorem card_mem_halfGroupArcType {n : ℕ} [NeZero n]
    {A : Finset (QuaternionGroup n)} (hA : A ∈ halfGroupArcType n) : #A = 2 * n := by
  rcases Finset.mem_image.mp hA with ⟨⟨r, S⟩, hp, rfl⟩
  rw [Finset.mem_product, Finset.mem_powersetCard] at hp
  rw [Finset.card_union_of_disjoint (disjoint_rotArc_reflOfExponents n r S),
    card_rotArc, card_reflOfExponents, hp.2.2, two_mul]

/-- The parameterization $(r, S) \mapsto R_r \cup S b$ is injective for $0 \le r \le n$ and
$|S| = n$ when $n \ge 2$, yielding $(n + 1)\binom{2n}{n}$ distinct subsets of size $2n$. -/
theorem card_halfGroupArcType {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    #(halfGroupArcType n) = (n + 1) * (2 * n).choose n := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  rw [halfGroupArcType, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  rintro ⟨r1, S1⟩ hp1 ⟨r2, S2⟩ hp2 heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_powersetCard] at hp1 hp2
  have hr1 : r1 < n + 1 := hp1.1
  have hr2 : r2 < n + 1 := hp2.1
  clear hp1 hp2
  dsimp only at heq
  have hR_eq : rotArc n r1 = rotArc n r2 := by
    ext g
    constructor
    · intro hg
      have hmem : g ∈ rotArc n r2 ∪ reflOfExponents n S2 := heq ▸ Finset.mem_union_left _ hg
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact h1
      · exact False.elim (Finset.disjoint_left.mp (disjoint_rotArc_reflOfExponents n r1 S2) hg h2)
    · intro hg
      have hmem : g ∈ rotArc n r1 ∪ reflOfExponents n S1 := heq.symm ▸ Finset.mem_union_left _ hg
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact h1
      · exact False.elim (Finset.disjoint_left.mp (disjoint_rotArc_reflOfExponents n r2 S1) hg h2)
  have hS_eq : S1 = S2 := by
    ext s
    have hmem : refl n s ∈ reflOfExponents n S1 ↔ refl n s ∈ reflOfExponents n S2 := by
      constructor
      · intro hs
        have hu : refl n s ∈ rotArc n r2 ∪ reflOfExponents n S2 :=
          heq ▸ Finset.mem_union_right _ hs
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact False.elim
            (Finset.disjoint_right.mp (disjoint_rotArc_reflOfExponents n r2 S1) hs h1)
        · exact h2
      · intro hs
        have hu : refl n s ∈ rotArc n r1 ∪ reflOfExponents n S1 :=
          heq.symm ▸ Finset.mem_union_right _ hs
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact False.elim
            (Finset.disjoint_right.mp (disjoint_rotArc_reflOfExponents n r1 S2) hs h1)
        · exact h2
    simp only [reflOfExponents, Finset.mem_image, refl_inj, exists_eq_right] at hmem
    exact hmem
  have hr_eq : r1 = r2 := by
    have h0_mem : rot n (r1 : ZMod (2 * n)) ∈ rotArc n r2 := by
      rw [← hR_eq]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have h1_mem : rot n (r2 : ZMod (2 * n)) ∈ rotArc n r1 := by
      rw [hR_eq]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    rcases Finset.mem_image.mp h0_mem with ⟨t0, ht0, ht0_eq⟩
    rcases Finset.mem_image.mp h1_mem with ⟨t1, ht1, ht1_eq⟩
    rw [Finset.mem_range] at ht0 ht1
    rw [rot_inj] at ht0_eq ht1_eq
    have ht0_val := congrArg ZMod.val ht0_eq
    have ht1_val := congrArg ZMod.val ht1_eq
    have hlt0a : r2 + t0 < 2 * n := by omega
    have hlt0b : r1 < 2 * n := by omega
    have hlt1a : r1 + t1 < 2 * n := by omega
    have hlt1b : r2 < 2 * n := by omega
    rw [ZMod.val_natCast_of_lt hlt0a, ZMod.val_natCast_of_lt hlt0b] at ht0_val
    rw [ZMod.val_natCast_of_lt hlt1a, ZMod.val_natCast_of_lt hlt1b] at ht1_val
    omega
  exact Prod.ext hr_eq hS_eq

end Papers.arxiv_2602_09073
