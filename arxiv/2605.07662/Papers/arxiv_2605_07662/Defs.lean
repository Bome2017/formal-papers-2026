module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Direction-Preserving Number Representations: Core Definitions

Core definitions and structural properties for product-structured directional codes on Euclidean
unit spheres, canonical floating-point and fixed-point scalar alphabets, harmonic witness
directions, alphabet sign counts, nearest-neighbor scalar and vector quantization, and concrete
4-bit benchmark alphabets.

## Main declarations

* `Papers.arxiv_2605_07662.IsScalarAlphabet`: predicate `A.card = q` for `q`-element finite
  scalar alphabets, with `exists_ne_zero_of_isScalarAlphabet`.
* `Papers.arxiv_2605_07662.prodDirCode` and `Papers.arxiv_2605_07662.prodDirSet`: unit-sphere
  product code direction set `‖x‖⁻¹ • x` over `x ∈ A ^ n \ {0}`, with nonemptiness,
  monotonicity, positive-scaling invariance (`prodDirCode_smul`), and cardinality bounds
  (`prodDirCode_card_le`, `prodDirCode_card_le_sub_one_of_zero_mem`).
* `Papers.arxiv_2605_07662.fpPosAlphabet` and `Papers.arxiv_2605_07662.fpAlphabet`: positive
  decoded floating-point magnitudes and sign-symmetric floating-point alphabets with `e` exponent
  bits and `t` trailing mantissa bits, including cardinalities, consecutive ratio bound
  (`fpPosAlphabet_ratio_le_two`), and the `e = 1` fixed-point identification
  (`fpAlphabet_one_eq`).
* `Papers.arxiv_2605_07662.harmonicNum` and `Papers.arxiv_2605_07662.harmonicWitness`: real
  harmonic numbers `H_n` (diverging to `+∞`) and the unit-sphere harmonic witness direction `u^(n)`
  with positive antitone coordinates.
* `Papers.arxiv_2605_07662.posSignCount`, `Papers.arxiv_2605_07662.negSignCount`, and
  `Papers.arxiv_2605_07662.minSignCount`: positive, negative, and minimum sign counts of a
  finite scalar alphabet.
* `Papers.arxiv_2605_07662.nearestNeighborQuantizer` and `Papers.arxiv_2605_07662.vecQuantize`:
  elementwise nearest-neighbor scalar quantization and coordinatewise vector quantization.
* `Papers.arxiv_2605_07662.e2m1Alphabet`, `Papers.arxiv_2605_07662.e3m0Alphabet`,
  `Papers.arxiv_2605_07662.e1m2Alphabet`, `Papers.arxiv_2605_07662.int4Alphabet`, and
  `Papers.arxiv_2605_07662.optAlphabet16`: concrete 4-bit benchmark alphabets with verified
  cardinalities and the relation `int4Alphabet = insert (-8 : ℝ) e1m2Alphabet`.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Section II: `nearestNeighborQuantizer`, `vecQuantize`.
  - Section III: `IsScalarAlphabet`,
    `prodDirCode`, `prodDirSet`, `prodDirCode_smul`.
  - Section V: `harmonicNum`,
    `harmonicWitness`, `posSignCount`, `negSignCount`, `minSignCount`.
  - Section VII:
    `fpPosAlphabet`, `fpAlphabet`, `fpAlphabet_one_eq`.
  - Section VIII (`\label{sec:experiments}`, Table II): `e2m1Alphabet`, `e3m0Alphabet`,
    `e1m2Alphabet`, `int4Alphabet`, `optAlphabet16`.
  - Appendix A: `prodDirCode_card_le`,
    `prodDirCode_card_le_sub_one_of_zero_mem`.
  - Appendix D: `fpPosAlphabet_card`, `fpPosAlphabet_ratio_le_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_07662

/-! ### 1. Finite Scalar Alphabets -/

section ScalarAlphabets

/-- A finite real alphabet `A` belongs to the `q`-element family `\mathcal{A}_q` if its
cardinality equals `q`. -/
def IsScalarAlphabet (q : ℕ) (A : Finset ℝ) : Prop :=
  A.card = q

/-- Definitional unfolding of `IsScalarAlphabet`. -/
theorem isScalarAlphabet_def (q : ℕ) (A : Finset ℝ) :
    IsScalarAlphabet q A ↔ A.card = q :=
  Iff.rfl

@[simp, grind =]
theorem isScalarAlphabet_iff (q : ℕ) (A : Finset ℝ) :
    IsScalarAlphabet q A ↔ A.card = q :=
  Iff.rfl

/-- Any scalar alphabet of cardinality at least `2` contains a nonzero element. -/
theorem exists_ne_zero_of_isScalarAlphabet {q : ℕ} {A : Finset ℝ}
    (hA : IsScalarAlphabet q A) (hq : 2 ≤ q) : ∃ a ∈ A, a ≠ 0 := by
  by_contra! h
  have hsub : A ⊆ ({0} : Finset ℝ) := fun x hx ↦ Finset.mem_singleton.mpr (h x hx)
  have hcard : A.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
  rw [isScalarAlphabet_iff] at hA
  omega

end ScalarAlphabets

/-! ### 2. Product Code Direction Sets -/

section ProductDirectionCodes

private noncomputable def rawProdVecs (n : ℕ) (A : Finset ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  ((Fintype.piFinset fun _ : Fin n ↦ A).map
    (WithLp.equiv 2 (Fin n → ℝ)).symm.toEmbedding).erase 0

private lemma mem_rawProdVecs {n : ℕ} {A : Finset ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rawProdVecs n A ↔ (∀ i : Fin n, x i ∈ A) ∧ x ≠ 0 := by
  rw [rawProdVecs, Finset.mem_erase, Finset.mem_map]
  constructor
  · rintro ⟨hx0, f, hf, rfl⟩
    exact ⟨fun i ↦ (Fintype.mem_piFinset.mp hf) i, hx0⟩
  · rintro ⟨hxA, hx0⟩
    refine ⟨hx0, (WithLp.equiv 2 (Fin n → ℝ)) x, Fintype.mem_piFinset.mpr hxA, ?_⟩
    exact (WithLp.equiv 2 (Fin n → ℝ)).symm_apply_apply x

private lemma norm_inv_smul_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The finite set `\mathcal{P}_n(A)` of unit-sphere directions `‖x‖⁻¹ • x` obtained by
normalizing all nonzero vectors `x ∈ A ^ n \ {0}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def prodDirCode (n : ℕ) (A : Finset ℝ) :
    Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (((Fintype.piFinset fun _ : Fin n ↦ A).map
    (WithLp.equiv 2 (Fin n → ℝ)).symm.toEmbedding).erase 0).attach.image fun x ↦
    ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x.1)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Finset.mem_erase.mp x.2).1)])⟩

/-- Definitional unfolding of `prodDirCode`. -/
theorem prodDirCode_def (n : ℕ) (A : Finset ℝ) :
    prodDirCode n A =
      (((Fintype.piFinset fun _ : Fin n ↦ A).map
        (WithLp.equiv 2 (Fin n → ℝ)).symm.toEmbedding).erase 0).attach.image fun x ↦
        ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x.1)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Finset.mem_erase.mp x.2).1)])⟩ :=
  rfl

private lemma prodDirCode_eq_attach_rawProdVecs (n : ℕ) (A : Finset ℝ) :
    prodDirCode n A = (rawProdVecs n A).attach.image fun x ↦
      ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.mpr
        (norm_inv_smul_eq_one (mem_rawProdVecs.mp x.2).2)⟩ :=
  rfl

@[simp]
theorem mem_prodDirCode (n : ℕ) (A : Finset ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u ∈ prodDirCode n A ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, x i ∈ A) ∧ x ≠ 0 ∧ ‖x‖⁻¹ • x = (u : EuclideanSpace ℝ (Fin n)) := by
  rw [prodDirCode_eq_attach_rawProdVecs, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx⟩, -, rfl⟩
    obtain ⟨hxA, hx0⟩ := mem_rawProdVecs.mp hx
    exact ⟨x, hxA, hx0, rfl⟩
  · rintro ⟨x, hxA, hx0, hxu⟩
    refine ⟨⟨x, mem_rawProdVecs.mpr ⟨hxA, hx0⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext hxu

/-- The set of unit-sphere directions `\mathcal{P}_n(A) ⊆ \mathbb{S}^{n-1}` induced by a finite
scalar alphabet `A`. -/
noncomputable def prodDirSet (n : ℕ) (A : Finset ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (prodDirCode n A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Definitional unfolding of `prodDirSet`. -/
theorem prodDirSet_def (n : ℕ) (A : Finset ℝ) :
    prodDirSet n A = (prodDirCode n A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  rfl

@[simp]
theorem mem_prodDirSet (n : ℕ) (A : Finset ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u ∈ prodDirSet n A ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, x i ∈ A) ∧ x ≠ 0 ∧ ‖x‖⁻¹ • x = (u : EuclideanSpace ℝ (Fin n)) :=
  mem_prodDirCode n A u

/-- Membership in `prodDirSet n A` coincides with membership in `prodDirCode n A`. -/
theorem mem_prodDirSet_iff_mem_prodDirCode (n : ℕ) (A : Finset ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u ∈ prodDirSet n A ↔ u ∈ prodDirCode n A :=
  Iff.rfl

/-- If `1 ≤ n` and `A` contains at least one nonzero element, then `prodDirCode n A` is
nonempty. -/
theorem prodDirCode_nonempty {n : ℕ} {A : Finset ℝ}
    (hn : 1 ≤ n) (hA : ∃ a ∈ A, a ≠ 0) : (prodDirCode n A).Nonempty := by
  obtain ⟨a, haA, ha0⟩ := hA
  let x : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ a)
  have hx0 : x ≠ 0 := by
    intro h
    have hi : x ⟨0, hn⟩ = (0 : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ := congrArg (· ⟨0, hn⟩) h
    exact ha0 hi
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_inv_smul_eq_one hx0
  refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
  rw [mem_prodDirCode]
  exact ⟨x, fun _ ↦ haA, hx0, rfl⟩

/-- If `1 ≤ n` and `A` contains at least one nonzero element, then `prodDirSet n A` is
nonempty. -/
theorem prodDirSet_nonempty {n : ℕ} {A : Finset ℝ}
    (hn : 1 ≤ n) (hA : ∃ a ∈ A, a ≠ 0) : (prodDirSet n A).Nonempty :=
  prodDirCode_nonempty hn hA

/-- Enlarging the scalar alphabet enlarges the product code direction set. -/
theorem prodDirCode_mono {n : ℕ} {A B : Finset ℝ} (hAB : A ⊆ B) :
    prodDirCode n A ⊆ prodDirCode n B := by
  intro u hu
  rw [mem_prodDirCode] at hu ⊢
  obtain ⟨x, hxA, hx0, hxu⟩ := hu
  exact ⟨x, fun i ↦ hAB (hxA i), hx0, hxu⟩

/-- Enlarging the scalar alphabet enlarges `prodDirSet`. -/
theorem prodDirSet_mono {n : ℕ} {A B : Finset ℝ} (hAB : A ⊆ B) :
    prodDirSet n A ⊆ prodDirSet n B :=
  prodDirCode_mono hAB

/-- Positive scaling of a scalar alphabet leaves its product code direction set unchanged. -/
@[simp]
theorem prodDirCode_smul (n : ℕ) (A : Finset ℝ) {r : ℝ} (hr : 0 < r) :
    prodDirCode n (A.image (r * ·)) = prodDirCode n A := by
  ext u
  rw [mem_prodDirCode, mem_prodDirCode]
  constructor
  · rintro ⟨x, hx, hx0, hxu⟩
    have hcoord : ∀ i : Fin n, ∃ a ∈ A, r * a = x i := fun i ↦ Finset.mem_image.mp (hx i)
    choose f hfA hfx using hcoord
    let y : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm f
    have hxy : x = r • y := by
      ext i
      exact (hfx i).symm
    have hy0 : y ≠ 0 := by
      intro hy
      apply hx0
      rw [hxy, hy, smul_zero]
    refine ⟨y, hfA, hy0, ?_⟩
    rw [← hxu, hxy, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul,
      inv_mul_cancel_right₀ hr.ne']
  · rintro ⟨y, hyA, hy0, hyu⟩
    refine ⟨r • y, fun i ↦ Finset.mem_image.mpr ⟨y i, hyA i, rfl⟩, smul_ne_zero hr.ne' hy0, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul,
      inv_mul_cancel_right₀ hr.ne', hyu]

/-- Positive scaling of a scalar alphabet leaves `prodDirSet` unchanged. -/
@[simp]
theorem prodDirSet_smul (n : ℕ) (A : Finset ℝ) {r : ℝ} (hr : 0 < r) :
    prodDirSet n (A.image (r * ·)) = prodDirSet n A := by
  rw [prodDirSet, prodDirSet, prodDirCode_smul n A hr]

/-- The number of directions in `prodDirCode n A` is at most `A.card ^ n`. -/
theorem prodDirCode_card_le (n : ℕ) (A : Finset ℝ) :
    (prodDirCode n A).card ≤ A.card ^ n := by
  rw [prodDirCode_eq_attach_rawProdVecs]
  calc
    ((rawProdVecs n A).attach.image _).card
      ≤ (rawProdVecs n A).attach.card := Finset.card_image_le
    _ = (rawProdVecs n A).card := Finset.card_attach
    _ ≤ ((Fintype.piFinset fun _ : Fin n ↦ A).map
          (WithLp.equiv 2 (Fin n → ℝ)).symm.toEmbedding).card := Finset.card_erase_le
    _ = (Fintype.piFinset fun _ : Fin n ↦ A).card := Finset.card_map _
    _ = A.card ^ n := by simp

/-- If `0 ∈ A` and `1 ≤ n`, then `prodDirCode n A` has at most `A.card ^ n - 1` directions. -/
theorem prodDirCode_card_le_sub_one_of_zero_mem {n : ℕ} {A : Finset ℝ}
    (h0 : (0 : ℝ) ∈ A) (hn : 1 ≤ n) :
    (prodDirCode n A).card ≤ A.card ^ n - 1 := by
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
      (Fintype.piFinset fun _ : Fin n ↦ A).map
        (WithLp.equiv 2 (Fin n → ℝ)).symm.toEmbedding := by
    rw [Finset.mem_map]
    refine ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ h0, ?_⟩
    ext i
    rfl
  have hpos : 1 ≤ A.card ^ n := by
    rw [← Nat.sub_add_cancel hn, pow_succ]
    exact Nat.mul_pos (Nat.one_le_pow _ _ (Finset.card_pos.mpr ⟨0, h0⟩))
      (Finset.card_pos.mpr ⟨0, h0⟩)
  rw [Nat.le_sub_iff_add_le hpos, prodDirCode_eq_attach_rawProdVecs]
  calc
    ((rawProdVecs n A).attach.image _).card + 1
      ≤ (rawProdVecs n A).attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = (rawProdVecs n A).card + 1 := by rw [Finset.card_attach]
    _ = ((Fintype.piFinset fun _ : Fin n ↦ A).map
          (WithLp.equiv 2 (Fin n → ℝ)).symm.toEmbedding).card :=
        Finset.card_erase_add_one hzero_mem
    _ = (Fintype.piFinset fun _ : Fin n ↦ A).card := Finset.card_map _
    _ = A.card ^ n := by simp

end ProductDirectionCodes

/-! ### 3. Canonical Floating-Point and Fixed-Point Alphabets -/

section FloatingPointAlphabets

private def fpPosNat (e t : ℕ) : Finset ℕ :=
  Finset.Icc 1 (2 ^ t - 1) ∪
    ((Finset.range (2 ^ t) ×ˢ Finset.range (2 ^ e - 1)).image fun p ↦ (2 ^ t + p.1) * 2 ^ p.2)

/-- The set of positive decoded floating-point magnitudes `\Phi_{e,t}^+` for `e` exponent bits
and `t` trailing mantissa bits, scaled so the smallest positive denormal value is `1`. -/
noncomputable def fpPosAlphabet (e t : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (2 ^ t - 1) ∪
    ((Finset.range (2 ^ t) ×ˢ Finset.range (2 ^ e - 1)).image
      fun p ↦ (2 ^ t + p.1) * 2 ^ p.2)).image Nat.cast

/-- Definitional unfolding of `fpPosAlphabet`. -/
theorem fpPosAlphabet_def (e t : ℕ) :
    fpPosAlphabet e t =
      (Finset.Icc 1 (2 ^ t - 1) ∪
        ((Finset.range (2 ^ t) ×ˢ Finset.range (2 ^ e - 1)).image
          fun p ↦ (2 ^ t + p.1) * 2 ^ p.2)).image Nat.cast :=
  rfl

private lemma fpPosAlphabet_eq_image_fpPosNat (e t : ℕ) :
    fpPosAlphabet e t = (fpPosNat e t).image Nat.cast :=
  rfl

/-- Membership characterization for `fpPosAlphabet e t`. -/
theorem mem_fpPosAlphabet (e t : ℕ) (x : ℝ) :
    x ∈ fpPosAlphabet e t ↔
      (∃ k ∈ Finset.Icc (1 : ℕ) (2 ^ t - 1), (k : ℝ) = x) ∨
      (∃ m : ℕ, m < 2 ^ t ∧ ∃ j : ℕ, j < 2 ^ e - 1 ∧ ((2 : ℝ) ^ t + m) * (2 : ℝ) ^ j = x) := by
  rw [fpPosAlphabet_eq_image_fpPosNat, fpPosNat, Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rcases Finset.mem_union.mp hn with hn1 | hn2
    · exact Or.inl ⟨n, hn1, rfl⟩
    · rw [Finset.mem_image] at hn2
      obtain ⟨⟨m, j⟩, hmj, hxy⟩ := hn2
      dsimp only at hxy
      subst hxy
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmj
      refine Or.inr ⟨m, hmj.1, j, hmj.2, ?_⟩
      push_cast
      rfl
  · rintro (⟨k, hk, rfl⟩ | ⟨m, hm, j, hj, rfl⟩)
    · exact ⟨k, Finset.mem_union_left _ hk, rfl⟩
    · refine ⟨(2 ^ t + m) * 2 ^ j, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(m, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, Finset.mem_range.mpr hj⟩, rfl⟩),
        ?_⟩
      push_cast
      rfl

private lemma fpPosNat_pos {e t n : ℕ} (hn : n ∈ fpPosNat e t) : 0 < n := by
  rcases Finset.mem_union.mp hn with hn1 | hn2
  · exact (Finset.mem_Icc.mp hn1).1
  · rw [Finset.mem_image] at hn2
    obtain ⟨⟨m, j⟩, _, rfl⟩ := hn2
    exact Nat.mul_pos (Nat.add_pos_left (Nat.pow_pos two_pos) m) (Nat.pow_pos two_pos)

/-- Every element of `fpPosAlphabet e t` is strictly positive. -/
theorem fpPosAlphabet_pos {e t : ℕ} {x : ℝ} (hx : x ∈ fpPosAlphabet e t) : 0 < x := by
  rw [fpPosAlphabet_eq_image_fpPosNat, Finset.mem_image] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  exact Nat.cast_pos.mpr (fpPosNat_pos hn)

private lemma fpNormal_lt_of_lt {t m₁ m₂ j₁ j₂ : ℕ}
    (hm₁ : m₁ < 2 ^ t) (hj : j₁ < j₂) :
    (2 ^ t + m₁) * 2 ^ j₁ < (2 ^ t + m₂) * 2 ^ j₂ := by
  calc
    (2 ^ t + m₁) * 2 ^ j₁
      < (2 ^ t + 2 ^ t) * 2 ^ j₁ :=
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hm₁ _) (Nat.pow_pos two_pos)
    _ = 2 ^ t * 2 ^ (j₁ + 1) := by ring
    _ ≤ 2 ^ t * 2 ^ j₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hj)
    _ ≤ (2 ^ t + m₂) * 2 ^ j₂ :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- For `1 ≤ e`, the positive floating-point alphabet `fpPosAlphabet e t` has `2 ^ (e + t) - 1`
elements. -/
theorem fpPosAlphabet_card {e : ℕ} (he : 1 ≤ e) (t : ℕ) :
    (fpPosAlphabet e t).card = 2 ^ (e + t) - 1 := by
  rw [fpPosAlphabet_eq_image_fpPosNat, Finset.card_image_of_injective _ Nat.cast_injective,
    fpPosNat]
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ t - 1))
      ((Finset.range (2 ^ t) ×ˢ Finset.range (2 ^ e - 1)).image
        fun p ↦ (2 ^ t + p.1) * 2 ^ p.2) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1
    rw [Finset.mem_image] at hn2
    obtain ⟨⟨m, j⟩, _, hxy⟩ := hn2
    dsimp only at hxy
    subst hxy
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ t ≤ (2 ^ t + m) * 2 ^ j :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos two_pos))
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (2 ^ t + p.1) * 2 ^ p.2)
      ↑(Finset.range (2 ^ t) ×ˢ Finset.range (2 ^ e - 1)) := by
    rintro ⟨m₁, j₁⟩ h1 ⟨m₂, j₂⟩ h2 heq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at h1 h2
    rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact False.elim (ne_of_lt (fpNormal_lt_of_lt h1.1 hj) heq)
    · have hm : m₁ = m₂ := by
        have hmul := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos two_pos) heq
        omega
      exact Prod.ext hm rfl
    · exact False.elim (ne_of_gt (fpNormal_lt_of_lt h2.1 hj) heq)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
    Finset.card_product, Finset.card_range, Finset.card_range, Nat.card_Icc,
    Nat.add_sub_cancel]
  have ht1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have he1 : 1 ≤ 2 ^ e := le_trans (by decide) (Nat.pow_le_pow_right two_pos he)
  have het1 : 1 ≤ 2 ^ (e + t) := Nat.one_le_two_pow
  zify [ht1, he1, het1]
  rw [pow_add]
  ring

private lemma fpPosNat_step {e t x : ℕ} (hx : x ∈ fpPosNat e t)
    (hmax : ∃ y ∈ fpPosNat e t, x < y) :
    ∃ y ∈ fpPosNat e t, x < y ∧ y ≤ 2 * x := by
  obtain ⟨y₀, hy₀, hxy₀⟩ := hmax
  rcases Finset.mem_union.mp hx with hx_den | hx_norm
  · rw [Finset.mem_Icc] at hx_den
    by_cases hx_lt : x < 2 ^ t - 1
    · refine ⟨x + 1, Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by omega, by omega⟩
    · have hx_eq : x = 2 ^ t - 1 := by omega
      by_cases he : 2 ^ e - 1 = 0
      · exfalso
        rcases Finset.mem_union.mp hy₀ with hy_den | hy_norm
        · rw [Finset.mem_Icc] at hy_den
          omega
        · rw [he, Finset.range_zero, Finset.product_empty, Finset.image_empty] at hy_norm
          exact Finset.notMem_empty y₀ hy_norm
      · refine ⟨(2 ^ t + 0) * 2 ^ 0, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(0, 0), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.pow_pos two_pos),
             Finset.mem_range.mpr (Nat.pos_of_ne_zero he)⟩, rfl⟩), ?_, ?_⟩
        · simp only [add_zero, pow_zero, mul_one]
          omega
        · simp only [add_zero, pow_zero, mul_one]
          omega
  · rw [Finset.mem_image] at hx_norm
    obtain ⟨⟨m, j⟩, hmj, hxy⟩ := hx_norm
    dsimp only at hxy
    subst hxy
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmj
    rcases hmj with ⟨hm, hj⟩
    by_cases hm_lt : m + 1 < 2 ^ t
    · refine ⟨(2 ^ t + (m + 1)) * 2 ^ j, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(m + 1, j), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hm_lt, Finset.mem_range.mpr hj⟩, rfl⟩), ?_, ?_⟩
      · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos two_pos)
      · calc
          (2 ^ t + (m + 1)) * 2 ^ j
            ≤ (2 * (2 ^ t + m)) * 2 ^ j :=
              Nat.mul_le_mul_right _ (by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega)
          _ = 2 * ((2 ^ t + m) * 2 ^ j) := by ring
    · by_cases hj_lt : j + 1 < 2 ^ e - 1
      · refine ⟨(2 ^ t + 0) * 2 ^ (j + 1), Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(0, j + 1), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.pow_pos two_pos), Finset.mem_range.mpr hj_lt⟩, rfl⟩), ?_, ?_⟩
        · have hm_eq : m + 1 = 2 ^ t := by omega
          calc
            (2 ^ t + m) * 2 ^ j
              < (2 ^ t + (m + 1)) * 2 ^ j :=
                Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos two_pos)
            _ = (2 ^ t + 0) * 2 ^ (j + 1) := by rw [hm_eq]; ring
        · have ht1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          calc
            (2 ^ t + 0) * 2 ^ (j + 1)
              = (2 * 2 ^ t) * 2 ^ j := by ring
            _ ≤ (2 * (2 ^ t + m)) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * ((2 ^ t + m) * 2 ^ j) := by ring
      · exfalso
        have hy_le : y₀ ≤ (2 ^ t + m) * 2 ^ j := by
          rcases Finset.mem_union.mp hy₀ with hy_den | hy_norm
          · rw [Finset.mem_Icc] at hy_den
            have h1 : y₀ ≤ 2 ^ t := by omega
            have h2 : 2 ^ t ≤ (2 ^ t + m) * 2 ^ j :=
              le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos two_pos))
            exact h1.trans h2
          · rw [Finset.mem_image] at hy_norm
            obtain ⟨⟨m', j'⟩, hm'j', hy'⟩ := hy_norm
            dsimp only at hy'
            subst hy'
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hm'j'
            have hm' : m' ≤ m := by omega
            have hj' : j' ≤ j := by omega
            exact Nat.mul_le_mul (Nat.add_le_add_left hm' _)
              (Nat.pow_le_pow_right two_pos hj')
        omega

/-- Consecutive elements `a_0 < a_1 < ...` of the sorted positive floating-point alphabet
`fpPosAlphabet e t` satisfy `a_{j + 1} ≤ 2 * a_j`. -/
theorem fpPosAlphabet_ratio_le_two (e t j : ℕ)
    (hj : j + 1 < (fpPosAlphabet e t).card) :
    (fpPosAlphabet e t).orderEmbOfFin rfl ⟨j + 1, hj⟩ ≤
      2 * (fpPosAlphabet e t).orderEmbOfFin rfl ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  let a := (fpPosAlphabet e t).orderEmbOfFin rfl
  have hx_mem : a ⟨j, Nat.lt_of_succ_lt hj⟩ ∈ (fpPosNat e t).image Nat.cast :=
    Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl ⟨j, Nat.lt_of_succ_lt hj⟩
  have hz_mem : a ⟨j + 1, hj⟩ ∈ (fpPosNat e t).image Nat.cast :=
    Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl ⟨j + 1, hj⟩
  rw [Finset.mem_image] at hx_mem hz_mem
  obtain ⟨x, hx, hxa⟩ := hx_mem
  obtain ⟨z, hz, hza⟩ := hz_mem
  have hxz : x < z := by
    rw [← Nat.cast_lt (α := ℝ), hxa, hza]
    exact a.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
  obtain ⟨y, hy, hxy, hy2x⟩ := fpPosNat_step hx ⟨z, hz, hxz⟩
  have hy_mem : (y : ℝ) ∈ fpPosAlphabet e t :=
    Finset.mem_image_of_mem Nat.cast hy
  obtain ⟨k, hk⟩ := (Finset.mem_coe.symm.trans (Finset.range_orderEmbOfFin
    (fpPosAlphabet e t) rfl ▸ Set.mem_range)).mp hy_mem
  have hjk : ⟨j + 1, hj⟩ ≤ k := by
    change j + 1 ≤ k.1
    rw [Nat.succ_le_iff]
    have hlt : a ⟨j, Nat.lt_of_succ_lt hj⟩ < a k := by
      rw [← hxa, hk, Nat.cast_lt]
      exact hxy
    exact a.lt_iff_lt.mp hlt
  calc
    a ⟨j + 1, hj⟩
      ≤ a k := a.monotone hjk
    _ = (y : ℝ) := hk
    _ ≤ 2 * (x : ℝ) := by exact_mod_cast hy2x
    _ = 2 * a ⟨j, Nat.lt_of_succ_lt hj⟩ := by rw [hxa]

/-- Consecutive elements `a_0 < a_1 < ...` of the sorted positive floating-point alphabet
`fpPosAlphabet e t` satisfy `a_{j + 1} / a_j ≤ 2`. -/
theorem fpPosAlphabet_div_le_two (e t j : ℕ)
    (hj : j + 1 < (fpPosAlphabet e t).card) :
    (fpPosAlphabet e t).orderEmbOfFin rfl ⟨j + 1, hj⟩ /
      (fpPosAlphabet e t).orderEmbOfFin rfl ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 2 := by
  have hpos : 0 < (fpPosAlphabet e t).orderEmbOfFin rfl ⟨j, Nat.lt_of_succ_lt hj⟩ :=
    fpPosAlphabet_pos (Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl _)
  exact (div_le_iff₀ hpos).mpr (fpPosAlphabet_ratio_le_two e t j hj)

/-- For `e = 1` exponent bit, `fpPosAlphabet 1 t` equals the consecutive positive integers
`{1, ..., 2 ^ (t + 1) - 1}` (the 0-symmetric fixed-point positive levels). -/
theorem fpAlphabet_one_eq (t : ℕ) :
    fpPosAlphabet 1 t = (Finset.Icc 1 (2 ^ (t + 1) - 1)).image Nat.cast := by
  rw [fpPosAlphabet_eq_image_fpPosNat]
  congr 1
  ext n
  rw [fpPosNat, Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_Icc]
  have ht1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  constructor
  · rintro (h | ⟨⟨m, j⟩, hmj, rfl⟩)
    · omega
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [pow_zero, mul_one]
      omega
  · intro hn
    by_cases hnt : n ≤ 2 ^ t - 1
    · exact Or.inl ⟨hn.1, hnt⟩
    · refine Or.inr ⟨(n - 2 ^ t, 0), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      simp only [pow_zero, mul_one]
      omega

/-- The full decoded sign-symmetric floating-point alphabet
`\Phi_{e,t} = {0} ∪ \Phi_{e,t}^+ ∪ (-\Phi_{e,t}^+)`. -/
noncomputable def fpAlphabet (e t : ℕ) : Finset ℝ :=
  insert 0 (fpPosAlphabet e t ∪ (fpPosAlphabet e t).image Neg.neg)

/-- Definitional unfolding of `fpAlphabet`. -/
theorem fpAlphabet_def (e t : ℕ) :
    fpAlphabet e t = insert 0 (fpPosAlphabet e t ∪ (fpPosAlphabet e t).image Neg.neg) :=
  rfl

/-- Membership characterization for `fpAlphabet e t`. -/
theorem mem_fpAlphabet (e t : ℕ) (x : ℝ) :
    x ∈ fpAlphabet e t ↔ x = 0 ∨ x ∈ fpPosAlphabet e t ∨ -x ∈ fpPosAlphabet e t := by
  rw [fpAlphabet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (rfl | hx | ⟨y, hy, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (by simpa using hy))
  · rintro (rfl | hx | hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨-x, hx, neg_neg x⟩)

/-- Zero belongs to `fpAlphabet e t`. -/
@[simp]
theorem zero_mem_fpAlphabet (e t : ℕ) : (0 : ℝ) ∈ fpAlphabet e t :=
  Finset.mem_insert_self 0 _

/-- Positive decoded levels belong to `fpAlphabet e t`. -/
theorem mem_fpAlphabet_of_mem_fpPosAlphabet {e t : ℕ} {x : ℝ}
    (hx : x ∈ fpPosAlphabet e t) : x ∈ fpAlphabet e t :=
  (mem_fpAlphabet e t x).mpr (Or.inr (Or.inl hx))

/-- `fpAlphabet e t` is closed under negation. -/
theorem neg_mem_fpAlphabet {e t : ℕ} {x : ℝ} (hx : x ∈ fpAlphabet e t) :
    -x ∈ fpAlphabet e t := by
  rw [mem_fpAlphabet] at hx ⊢
  rcases hx with rfl | hx | hx
  · exact Or.inl neg_zero
  · exact Or.inr (Or.inr (by simpa using hx))
  · exact Or.inr (Or.inl hx)

/-- Negation invariance of membership in `fpAlphabet e t`. -/
@[simp]
theorem neg_mem_fpAlphabet_iff (e t : ℕ) (x : ℝ) :
    -x ∈ fpAlphabet e t ↔ x ∈ fpAlphabet e t :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_fpAlphabet h, neg_mem_fpAlphabet⟩

/-- For `1 ≤ e`, the sign-symmetric floating-point alphabet `fpAlphabet e t` has cardinality
`2 ^ (e + t + 1) - 1`. -/
theorem fpAlphabet_card {e : ℕ} (he : 1 ≤ e) (t : ℕ) :
    (fpAlphabet e t).card = 2 ^ (e + t + 1) - 1 := by
  rw [fpAlphabet]
  have hdisj : Disjoint (fpPosAlphabet e t) ((fpPosAlphabet e t).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    have h1 : 0 < -y := fpPosAlphabet_pos hx1
    have h2 : 0 < y := fpPosAlphabet_pos hy
    linarith
  have h0_not_mem : (0 : ℝ) ∉ fpPosAlphabet e t ∪ (fpPosAlphabet e t).image Neg.neg := by
    rw [Finset.mem_union, Finset.mem_image]
    rintro (h0 | ⟨y, hy, hy0⟩)
    · exact (fpPosAlphabet_pos h0).ne' rfl
    · have hy_pos : 0 < y := fpPosAlphabet_pos hy
      linarith
  rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective, fpPosAlphabet_card he t]
  have het1 : 1 ≤ 2 ^ (e + t) := Nat.one_le_two_pow
  have het2 : 1 ≤ 2 ^ (e + t + 1) := Nat.one_le_two_pow
  zify [het1, het2]
  rw [pow_succ]
  ring

/-- For `1 ≤ e`, the positive floating-point alphabet `fpPosAlphabet e t` is nonempty. -/
theorem fpPosAlphabet_nonempty {e : ℕ} (he : 1 ≤ e) (t : ℕ) :
    (fpPosAlphabet e t).Nonempty := by
  rw [← Finset.card_pos, fpPosAlphabet_card he t]
  have het : 2 ≤ 2 ^ (e + t) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by omega))
  omega

/-- The sign-symmetric floating-point alphabet `fpAlphabet e t` is nonempty. -/
theorem fpAlphabet_nonempty (e t : ℕ) : (fpAlphabet e t).Nonempty :=
  ⟨0, zero_mem_fpAlphabet e t⟩

end FloatingPointAlphabets

/-! ### 4. Harmonic Numbers and the Harmonic Witness -/

section HarmonicWitness

/-- The `n`-th harmonic number `H_n = ∑_{i=1}^n 1 / i` as a real number. -/
def harmonicNum (n : ℕ) : ℝ :=
  (harmonic n : ℝ)

/-- Definitional unfolding of `harmonicNum`. -/
theorem harmonicNum_def (n : ℕ) : harmonicNum n = (harmonic n : ℝ) :=
  rfl

@[simp]
theorem harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum]

/-- Recurrence relation `H_{n+1} = H_n + (n + 1)⁻¹` for `harmonicNum`. -/
theorem harmonicNum_succ (n : ℕ) :
    harmonicNum (n + 1) = harmonicNum n + ((n : ℝ) + 1)⁻¹ := by
  rw [harmonicNum, harmonic_succ]
  push_cast
  rfl

/-- For `1 ≤ n`, the `n`-th harmonic number `harmonicNum n` is strictly positive. -/
theorem harmonicNum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicNum n := by
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    push_cast
    linarith
  exact lt_of_lt_of_le hlog (log_add_one_le_harmonic n)

/-- The harmonic numbers diverge to `+∞` as `n → ∞`. -/
theorem tendsto_harmonicNum_atTop :
    Filter.Tendsto harmonicNum Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono log_add_one_le_harmonic ?_
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact Real.tendsto_log_atTop.comp h1

/-- The unit-sphere harmonic witness vector `u^(n) ∈ \mathbb{S}^{n-1}` with `i`-th coordinate
`1 / √((i + 1) * H_n)` (0-indexed `i : Fin n`). -/
noncomputable def harmonicWitness (n : ℕ) (hn : 1 ≤ n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨WithLp.toLp 2 (fun i : Fin n ↦ 1 / Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n)),
    mem_sphere_zero_iff_norm.mpr (by
      let v : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n ↦ 1 / Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n)
      have hH : 0 < harmonicNum n := harmonicNum_pos hn
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm : ∀ i : Fin n,
            (v i) ^ 2 = (((i : ℕ) : ℝ) + 1)⁻¹ * (harmonicNum n)⁻¹ := by
          intro i
          have hi : 0 < ((i : ℕ) + 1 : ℝ) * harmonicNum n := by positivity
          change (1 / Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n)) ^ 2 =
            (((i : ℕ) : ℝ) + 1)⁻¹ * (harmonicNum n)⁻¹
          rw [div_pow, one_pow, Real.sq_sqrt hi.le, one_div, mul_inv]
        simp_rw [hterm, ← Finset.sum_mul]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n]
        have hsum : (∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) = harmonicNum n := by
          rw [harmonicNum, harmonic]
          push_cast
          rfl
        rw [hsum, mul_inv_cancel₀ hH.ne']
      exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by simpa using hsq))⟩

/-- Definitional unfolding of `harmonicWitness` as a vector in `EuclideanSpace ℝ (Fin n)`. -/
theorem harmonicWitness_def (n : ℕ) (hn : 1 ≤ n) :
    (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun i : Fin n ↦ 1 / Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n)) :=
  rfl

/-- Coordinate evaluation of `harmonicWitness`. -/
@[simp, grind =]
theorem harmonicWitness_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i =
      1 / Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n) :=
  rfl

/-- Every coordinate of `harmonicWitness n hn` is strictly positive. -/
theorem harmonicWitness_pos (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    0 < (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i := by
  rw [harmonicWitness_apply]
  have hH : 0 < harmonicNum n := harmonicNum_pos hn
  positivity

/-- The coordinates of `harmonicWitness n hn` are nonincreasing (`Antitone`). -/
theorem harmonicWitness_antitone (n : ℕ) (hn : 1 ≤ n) :
    Antitone (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) := by
  intro i j hij
  rw [harmonicWitness_apply, harmonicWitness_apply]
  have hH : 0 < harmonicNum n := harmonicNum_pos hn
  have hpos : 0 < Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n) := by positivity
  refine one_div_le_one_div_of_le hpos (Real.sqrt_le_sqrt ?_)
  have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hij
  exact mul_le_mul_of_nonneg_right hij' hH.le

end HarmonicWitness

/-! ### 5. Alphabet Sign Counts -/

section SignCounts

/-- The number `p_+(A) = |A ∩ (0, ∞)|` of strictly positive elements in a finite real alphabet
`A`. -/
noncomputable def posSignCount (A : Finset ℝ) : ℕ :=
  (A.filter (0 < ·)).card

/-- Definitional unfolding of `posSignCount`. -/
theorem posSignCount_def (A : Finset ℝ) :
    posSignCount A = (A.filter (0 < ·)).card :=
  rfl

/-- The number `p_-(A) = |A ∩ (-∞, 0)|` of strictly negative elements in a finite real alphabet
`A`. -/
noncomputable def negSignCount (A : Finset ℝ) : ℕ :=
  (A.filter (· < 0)).card

/-- Definitional unfolding of `negSignCount`. -/
theorem negSignCount_def (A : Finset ℝ) :
    negSignCount A = (A.filter (· < 0)).card :=
  rfl

/-- The minimum sign count `m(A) = min p_+(A) p_-(A)` of a finite real alphabet `A`. -/
noncomputable def minSignCount (A : Finset ℝ) : ℕ :=
  min (posSignCount A) (negSignCount A)

/-- Definitional unfolding of `minSignCount`. -/
theorem minSignCount_def (A : Finset ℝ) :
    minSignCount A = min (posSignCount A) (negSignCount A) :=
  rfl

/-- The sum of positive and negative element counts of `A` is at most `A.card`. -/
theorem posSignCount_add_negSignCount_le (A : Finset ℝ) :
    posSignCount A + negSignCount A ≤ A.card := by
  rw [posSignCount, negSignCount]
  have hdisj : Disjoint (A.filter (0 < ·)) (A.filter (· < 0)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    linarith
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ A)
    (Finset.filter_subset _ A))

/-- Twice the minimum sign count of `A` is at most `A.card`. -/
theorem two_mul_minSignCount_le_card (A : Finset ℝ) :
    2 * minSignCount A ≤ A.card := by
  have h := posSignCount_add_negSignCount_le A
  rw [minSignCount]
  omega

/-- The minimum sign count of `A` is at most `A.card / 2`. -/
theorem minSignCount_le_div_two (A : Finset ℝ) :
    minSignCount A ≤ A.card / 2 := by
  have h := two_mul_minSignCount_le_card A
  omega

/-- The positive sign count of `fpAlphabet e t` equals `(fpPosAlphabet e t).card`. -/
@[simp]
theorem posSignCount_fpAlphabet (e t : ℕ) :
    posSignCount (fpAlphabet e t) = (fpPosAlphabet e t).card := by
  rw [posSignCount]
  congr 1
  ext x
  rw [Finset.mem_filter, mem_fpAlphabet]
  constructor
  · rintro ⟨rfl | hx | hx, hx0⟩
    · exact False.elim (lt_irrefl 0 hx0)
    · exact hx
    · have hneg : 0 < -x := fpPosAlphabet_pos hx
      linarith
  · intro hx
    exact ⟨Or.inr (Or.inl hx), fpPosAlphabet_pos hx⟩

/-- The negative sign count of `fpAlphabet e t` equals `(fpPosAlphabet e t).card`. -/
@[simp]
theorem negSignCount_fpAlphabet (e t : ℕ) :
    negSignCount (fpAlphabet e t) = (fpPosAlphabet e t).card := by
  rw [negSignCount, ← Finset.card_image_of_injective (fpPosAlphabet e t) neg_injective]
  congr 1
  ext x
  rw [Finset.mem_filter, mem_fpAlphabet, Finset.mem_image]
  constructor
  · rintro ⟨rfl | hx | hx, hx0⟩
    · exact False.elim (lt_irrefl 0 hx0)
    · have hpos : 0 < x := fpPosAlphabet_pos hx
      linarith
    · exact ⟨-x, hx, neg_neg x⟩
  · rintro ⟨y, hy, rfl⟩
    have hpos : 0 < y := fpPosAlphabet_pos hy
    exact ⟨Or.inr (Or.inr (by simpa using hy)), by linarith⟩

/-- The minimum sign count of `fpAlphabet e t` equals `(fpPosAlphabet e t).card`. -/
@[simp]
theorem minSignCount_fpAlphabet (e t : ℕ) :
    minSignCount (fpAlphabet e t) = (fpPosAlphabet e t).card := by
  rw [minSignCount, posSignCount_fpAlphabet, negSignCount_fpAlphabet, min_self]

end SignCounts

/-! ### 6. Nearest-Neighbor Scalar and Vector Quantization -/

section Quantization

/-- A scalar nearest-neighbor quantizer `Q : ℝ → A` mapping each real number `x` to an element
of a nonempty finite alphabet `A` minimizing `|x - s|`. -/
noncomputable def nearestNeighborQuantizer (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) : ℝ :=
  Classical.choose (A.exists_min_image (fun s ↦ |x - s|) hA)

/-- Definitional unfolding of `nearestNeighborQuantizer`. -/
theorem nearestNeighborQuantizer_def (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) :
    nearestNeighborQuantizer A hA x =
      Classical.choose (A.exists_min_image (fun s ↦ |x - s|) hA) :=
  rfl

/-- Every output of `nearestNeighborQuantizer A hA` lies in the alphabet `A`. -/
theorem nearestNeighborQuantizer_mem (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) :
    nearestNeighborQuantizer A hA x ∈ A :=
  (Classical.choose_spec (A.exists_min_image (fun s ↦ |x - s|) hA)).1

/-- Nearest-neighbor optimality: `|x - Q(x)| ≤ |x - s|` for every `s ∈ A`. -/
theorem nearestNeighborQuantizer_min (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ)
    {s : ℝ} (hs : s ∈ A) :
    |x - nearestNeighborQuantizer A hA x| ≤ |x - s| :=
  (Classical.choose_spec (A.exists_min_image (fun s ↦ |x - s|) hA)).2 s hs

/-- Elementwise application of a scalar quantizer `q : ℝ → ℝ` to a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def vecQuantize (q : ℝ → ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ q (v i)

/-- Definitional unfolding of `vecQuantize`. -/
theorem vecQuantize_def (q : ℝ → ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vecQuantize q v = WithLp.toLp 2 fun i ↦ q (v i) :=
  rfl

/-- Coordinate evaluation of `vecQuantize`. -/
@[simp, grind =]
theorem vecQuantize_apply (q : ℝ → ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecQuantize q v i = q (v i) :=
  rfl

/-- If `q` takes values in `A`, then every coordinate of `vecQuantize q v` lies in `A`. -/
theorem vecQuantize_mem {A : Finset ℝ} {q : ℝ → ℝ} (hq : ∀ x, q x ∈ A)
    {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecQuantize q v i ∈ A :=
  hq (v i)

end Quantization

/-! ### 7. Concrete 4-Bit Benchmark Alphabets -/

section BenchmarkAlphabets

/-- The 4-bit `E2M1` floating-point alphabet `\Phi_{2,1}` (1 sign bit, 2 exponent bits,
1 trailing mantissa bit). -/
noncomputable def e2m1Alphabet : Finset ℝ :=
  fpAlphabet 2 1

/-- Definitional unfolding of `e2m1Alphabet`. -/
theorem e2m1Alphabet_def : e2m1Alphabet = fpAlphabet 2 1 :=
  rfl

/-- The `E2M1` alphabet has cardinality `15`. -/
@[simp]
theorem e2m1Alphabet_card : e2m1Alphabet.card = 15 := by
  rw [e2m1Alphabet, fpAlphabet_card (by omega) 1]
  norm_num

/-- The `E2M1` alphabet is nonempty. -/
theorem e2m1Alphabet_nonempty : e2m1Alphabet.Nonempty :=
  fpAlphabet_nonempty 2 1

/-- The 4-bit `E3M0` floating-point alphabet `\Phi_{3,0}` (1 sign bit, 3 exponent bits,
0 trailing mantissa bits). -/
noncomputable def e3m0Alphabet : Finset ℝ :=
  fpAlphabet 3 0

/-- Definitional unfolding of `e3m0Alphabet`. -/
theorem e3m0Alphabet_def : e3m0Alphabet = fpAlphabet 3 0 :=
  rfl

/-- The `E3M0` alphabet has cardinality `15`. -/
@[simp]
theorem e3m0Alphabet_card : e3m0Alphabet.card = 15 := by
  rw [e3m0Alphabet, fpAlphabet_card (by omega) 0]
  norm_num

/-- The `E3M0` alphabet is nonempty. -/
theorem e3m0Alphabet_nonempty : e3m0Alphabet.Nonempty :=
  fpAlphabet_nonempty 3 0

/-- The 4-bit symmetric fixed-point alphabet `E1M2` (`\Phi_{1,2}`), corresponding to integers
`{-7, -6, ..., 6, 7}`. -/
noncomputable def e1m2Alphabet : Finset ℝ :=
  fpAlphabet 1 2

/-- Definitional unfolding of `e1m2Alphabet`. -/
theorem e1m2Alphabet_def : e1m2Alphabet = fpAlphabet 1 2 :=
  rfl

/-- The `E1M2` alphabet has cardinality `15`. -/
@[simp]
theorem e1m2Alphabet_card : e1m2Alphabet.card = 15 := by
  rw [e1m2Alphabet, fpAlphabet_card (by omega) 2]
  norm_num

/-- The `E1M2` alphabet is nonempty. -/
theorem e1m2Alphabet_nonempty : e1m2Alphabet.Nonempty :=
  fpAlphabet_nonempty 1 2

/-- The signed 4-bit two's-complement integer alphabet `INT4 = {-8, -7, ..., 7}`. -/
noncomputable def int4Alphabet : Finset ℝ :=
  (Finset.Icc (-8 : ℤ) 7).image Int.cast

/-- Definitional unfolding of `int4Alphabet`. -/
theorem int4Alphabet_def :
    int4Alphabet = (Finset.Icc (-8 : ℤ) 7).image Int.cast :=
  rfl

/-- The `INT4` alphabet has cardinality `16`. -/
@[simp]
theorem int4Alphabet_card : int4Alphabet.card = 16 := by
  rw [int4Alphabet, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
  decide

/-- The `INT4` alphabet is nonempty. -/
theorem int4Alphabet_nonempty : int4Alphabet.Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.cast_zero⟩⟩

/-- The 4-bit two's-complement alphabet `INT4` equals `E1M2` together with the single unmatched
negative level `-8`. -/
theorem int4Alphabet_eq_insert_e1m2Alphabet :
    int4Alphabet = insert (-8 : ℝ) e1m2Alphabet := by
  ext x
  rw [int4Alphabet, Finset.mem_image, Finset.mem_insert, e1m2Alphabet, mem_fpAlphabet,
    fpAlphabet_one_eq]
  simp only [Finset.mem_Icc, Nat.reduceAdd, Nat.reducePow, Nat.add_one_sub_one, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    by_cases hk8 : k = -8
    · exact Or.inl (by subst hk8; norm_num)
    · by_cases hk0 : k = 0
      · exact Or.inr (Or.inl (by subst hk0; norm_num))
      · by_cases hkpos : 0 < k
        · refine Or.inr (Or.inr (Or.inl ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩))
          have hk_nonneg : 0 ≤ k := by omega
          exact_mod_cast Int.toNat_of_nonneg hk_nonneg
        · refine Or.inr (Or.inr (Or.inr ⟨(-k).toNat, ⟨by omega, by omega⟩, ?_⟩))
          have hk_nonneg : 0 ≤ -k := by omega
          exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  · rintro (rfl | rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, hk⟩)
    · exact ⟨-8, ⟨by omega, by omega⟩, by norm_num⟩
    · exact ⟨0, ⟨by omega, by omega⟩, by norm_num⟩
    · exact ⟨(k : ℤ), ⟨by omega, by omega⟩, by norm_num⟩
    · refine ⟨-(k : ℤ), ⟨by omega, by omega⟩, ?_⟩
      have hkx : (k : ℝ) = -x := hk
      push_cast
      linarith

/-- The 15-element sign-symmetric 4-bit scalar alphabet optimized for dimension `d = 16`:
`{0} ∪ ±{1, 2.12, 3.40, 5.04, 7.25, 10.5, 13.2}`. -/
noncomputable def optAlphabet16 : Finset ℝ :=
  insert 0 (({1, 2.12, 3.40, 5.04, 7.25, 10.5, 13.2} : Finset ℝ) ∪
    ({1, 2.12, 3.40, 5.04, 7.25, 10.5, 13.2} : Finset ℝ).image Neg.neg)

/-- Definitional unfolding of `optAlphabet16`. -/
theorem optAlphabet16_def :
    optAlphabet16 =
      insert 0 (({1, 2.12, 3.40, 5.04, 7.25, 10.5, 13.2} : Finset ℝ) ∪
        ({1, 2.12, 3.40, 5.04, 7.25, 10.5, 13.2} : Finset ℝ).image Neg.neg) :=
  rfl

/-- Zero belongs to `optAlphabet16`. -/
@[simp]
theorem zero_mem_optAlphabet16 : (0 : ℝ) ∈ optAlphabet16 :=
  Finset.mem_insert_self 0 _

/-- `optAlphabet16` is closed under negation. -/
theorem neg_mem_optAlphabet16 {x : ℝ} (hx : x ∈ optAlphabet16) : -x ∈ optAlphabet16 := by
  rw [optAlphabet16, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with rfl | hx | ⟨y, hy, rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inl (by simpa using hy))

/-- The `d = 16` optimized 4-bit scalar alphabet is nonempty. -/
theorem optAlphabet16_nonempty : optAlphabet16.Nonempty :=
  ⟨0, zero_mem_optAlphabet16⟩

/-- The `d = 16` optimized 4-bit scalar alphabet has cardinality `15`. -/
@[simp]
theorem optAlphabet16_card : optAlphabet16.card = 15 := by
  let optPos16 : Finset ℝ := {1, 2.12, 3.40, 5.04, 7.25, 10.5, 13.2}
  have hpos : ∀ x ∈ optPos16, 0 < x := by
    intro x hx
    simp only [optPos16, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : optPos16.card = 7 := by
    dsimp only [optPos16]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have hdisj : Disjoint optPos16 (optPos16.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    have h1 : 0 < -y := hpos (-y) hx1
    have h2 : 0 < y := hpos y hy
    linarith
  have h0_not_mem : (0 : ℝ) ∉ optPos16 ∪ optPos16.image Neg.neg := by
    rw [Finset.mem_union, Finset.mem_image]
    rintro (h0 | ⟨y, hy, hy0⟩)
    · exact (hpos 0 h0).ne' rfl
    · have hy_pos : 0 < y := hpos y hy
      linarith
  change (insert 0 (optPos16 ∪ optPos16.image Neg.neg)).card = 15
  rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective, hcard]

end BenchmarkAlphabets

end Papers.arxiv_2605_07662
