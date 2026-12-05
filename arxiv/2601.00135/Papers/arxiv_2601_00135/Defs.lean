module

public import PaperLib.Combinatorics.Additive.FourierWrapper
public import PaperLib.Combinatorics.Additive.PopularCauchyDavenport
public import PaperLib.NumberTheory.ExponentialSum.PolynomialWeilBound
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Shared Definitions and Bridges for `arxiv-2601.00135`

This module defines the core problem structures, solution counts, discrete Fourier normalizations,
and modular Bohr sets used throughout the formalization of Chow–Lim–Mudgal (`arXiv:2601.00135`).

## Main declarations

- `Papers.arxiv_2601_00135.IntervalPartition`: partition of `{0, ..., s - 1}` into `r`
  nonempty discrete intervals `I_1, ..., I_r` of cardinalities `k_1, ..., k_r`.
- `Papers.arxiv_2601_00135.fermatSolCount`,
  `Papers.arxiv_2601_00135.tupleAddConvolution_image_le_fermatSolCount`: generalised Fermat
  solution counts and their lower bound by `s`-fold additive convolutions.
- `Papers.arxiv_2601_00135.paperHat`, `Papers.arxiv_2601_00135.paperL1Norm`,
  `Papers.arxiv_2601_00135.paperL1Norm_paperHat_eq_spectralNorm`: the paper's unnormalized
  Fourier transform `∑ x, f x * γ x`, normalized dual `L¹` norm, inversion, and exact equivalence
  with `AddChar.spectralNorm`.
- `Papers.arxiv_2601_00135.zmodBohrSet`,
  `Papers.arxiv_2601_00135.arcBohrCell_eq_zmodBohrSet`: inhomogeneous `ZMod N` Bohr sets and
  their identification with `AddChar.arcBohrCell`.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_00135

/-! ### 1. Discrete Interval Partitions and Generalised Fermat Solution Counts -/

section IntervalPartitionDefs

/-- A partition of `Fin s` (`{0, ..., s - 1}`, corresponding to `[s] = {1, ..., s}`) into `r`
nonempty contiguous discrete intervals `sets 0, ..., sets (r - 1)` of sizes `sizes j`. -/
structure IntervalPartition (r s : ℕ) where
  /-- The `j`-th discrete interval `I_j ⊆ Fin s` in the partition. -/
  sets : Fin r → Finset (Fin s)
  /-- The cardinality `k_j = |I_j|` of the `j`-th discrete interval. -/
  sizes : Fin r → ℕ
  isInterval : ∀ j : Fin r, ∃ a b : ℕ, a ≤ b ∧ b < s ∧
    ∀ n : Fin s, n ∈ sets j ↔ a ≤ n.1 ∧ n.1 ≤ b
  card_eq : ∀ j : Fin r, #(sets j) = sizes j
  pairwiseDisjoint : Pairwise fun j₁ j₂ : Fin r ↦ Disjoint (sets j₁) (sets j₂)
  biUnion_eq : (Finset.univ : Finset (Fin r)).biUnion sets = Finset.univ

namespace IntervalPartition

/-- Every part of a discrete interval partition is nonempty. -/
theorem sets_nonempty {r s : ℕ} (P : IntervalPartition r s) (j : Fin r) :
    (P.sets j).Nonempty := by
  obtain ⟨a, b, hab, hbs, hmem⟩ := P.isInterval j
  exact ⟨⟨a, lt_of_le_of_lt hab hbs⟩, (hmem _).mpr ⟨le_rfl, hab⟩⟩

/-- Every part size `P.sizes j` is positive (`1 ≤ P.sizes j`). -/
theorem one_le_sizes {r s : ℕ} (P : IntervalPartition r s) (j : Fin r) :
    1 ≤ P.sizes j := by
  rw [← P.card_eq j]
  exact (P.sets_nonempty j).card_pos

/-- The sum of the part sizes equals `s`. -/
theorem sum_sizes {r s : ℕ} (P : IntervalPartition r s) :
    ∑ j : Fin r, P.sizes j = s := by
  have hcard : ∑ j : Fin r, #(P.sets j) =
      #((Finset.univ : Finset (Fin r)).biUnion P.sets) :=
    (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ P.pairwiseDisjoint hne).symm
  rw [P.biUnion_eq, Finset.card_univ, Fintype.card_fin] at hcard
  calc ∑ j : Fin r, P.sizes j
      = ∑ j : Fin r, #(P.sets j) := Finset.sum_congr rfl fun j _ ↦ (P.card_eq j).symm
    _ = s := hcard

/-- Every coordinate `n : Fin s` belongs to a unique interval `P.sets j`. -/
theorem existsUnique_mem {r s : ℕ} (P : IntervalPartition r s) (n : Fin s) :
    ∃! j : Fin r, n ∈ P.sets j := by
  have hmem : n ∈ (Finset.univ : Finset (Fin r)).biUnion P.sets := by
    rw [P.biUnion_eq]; exact Finset.mem_univ n
  obtain ⟨j, _, hnj⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨j, hnj, fun j' hnj' ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hnj' hnj⟩

/-- The unique block index `j : Fin r` containing `n : Fin s`. -/
noncomputable def blockOf {r s : ℕ} (P : IntervalPartition r s) (n : Fin s) : Fin r :=
  Classical.choose (P.existsUnique_mem n).exists

theorem mem_sets_blockOf {r s : ℕ} (P : IntervalPartition r s) (n : Fin s) :
    n ∈ P.sets (P.blockOf n) :=
  Classical.choose_spec (P.existsUnique_mem n).exists

@[simp]
theorem blockOf_eq_iff {r s : ℕ} (P : IntervalPartition r s) {j : Fin r} {n : Fin s} :
    P.blockOf n = j ↔ n ∈ P.sets j :=
  ⟨fun h ↦ h ▸ P.mem_sets_blockOf n,
   fun h ↦ ((P.existsUnique_mem n).unique (P.mem_sets_blockOf n) h)⟩

/-- Partitioning `Fin s` into a single interval `I_1 = [s]` for Waring-type equations (`r = 1`). -/
def single {s : ℕ} (hs : 1 ≤ s) : IntervalPartition 1 s where
  sets _ := Finset.univ
  sizes _ := s
  isInterval _ := ⟨0, s - 1, Nat.zero_le _, by omega,
    fun n ↦ ⟨fun _ ↦ ⟨Nat.zero_le _, by have := n.2; omega⟩, fun _ ↦ Finset.mem_univ n⟩⟩
  card_eq _ := by simp
  pairwiseDisjoint j₁ j₂ hne := absurd (Subsingleton.elim j₁ j₂) hne
  biUnion_eq := by ext n; simp

@[simp]
theorem single_sets {s : ℕ} (hs : 1 ≤ s) (j : Fin 1) :
    (single hs).sets j = Finset.univ := by rfl

@[simp]
theorem single_sizes {s : ℕ} (hs : 1 ≤ s) (j : Fin 1) : (single hs).sizes j = s := by rfl

/-- Partitioning `Fin 3` into `{0, 1} ⊔ {2}` (corresponding to `[3] = {1, 2} ∪ {3}`). -/
def twoOne : IntervalPartition 2 3 where
  sets j := if j = 0 then {0, 1} else {2}
  sizes j := if j = 0 then 2 else 1
  isInterval j := by
    fin_cases j
    · exact ⟨0, 1, by decide, by decide, fun n ↦ by fin_cases n <;> decide⟩
    · exact ⟨2, 2, by decide, by decide, fun n ↦ by fin_cases n <;> decide⟩
  card_eq j := by fin_cases j <;> decide
  pairwiseDisjoint j₁ j₂ hne := by
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  biUnion_eq := by ext n; fin_cases n <;> decide

@[simp]
theorem twoOne_sets_zero : twoOne.sets 0 = {0, 1} := by rfl

@[simp]
theorem twoOne_sets_one : twoOne.sets 1 = {2} := by rfl

@[simp]
theorem twoOne_sizes_zero : twoOne.sizes 0 = 2 := by rfl

@[simp]
theorem twoOne_sizes_one : twoOne.sizes 1 = 1 := by rfl

end IntervalPartition

/-- Number of solutions `x ∈ A^s` to the generalised Fermat equation
`∑_{j} ∑_{n ∈ I_j} c_n x_n^{i_j} = u` over a commutative ring `R`. -/
def fermatSolCount {R : Type*} [CommRing R] [DecidableEq R] {r s : ℕ}
    (P : IntervalPartition r s) (exps : Fin r → ℕ) (c : Fin s → R) (u : R)
    (A : Finset R) : ℕ :=
  #((Fintype.piFinset fun _ : Fin s ↦ A).filter
    fun x : Fin s → R ↦ (∑ j : Fin r, ∑ n ∈ P.sets j, c n * x n ^ exps j) = u)

theorem fermatSolCount_def {R : Type*} [CommRing R] [DecidableEq R] {r s : ℕ}
    (P : IntervalPartition r s) (exps : Fin r → ℕ) (c : Fin s → R) (u : R) (A : Finset R) :
    fermatSolCount P exps c u A =
      #((Fintype.piFinset fun _ : Fin s ↦ A).filter
        fun x : Fin s → R ↦ (∑ j : Fin r, ∑ n ∈ P.sets j, c n * x n ^ exps j) = u) := by
  rfl

/-- Rewrite the nested block sum in `fermatSolCount` as a single sum over `n : Fin s`. -/
theorem sum_blockOf_eq_nested {R : Type*} [CommSemiring R] {r s : ℕ}
    (P : IntervalPartition r s) (exps : Fin r → ℕ) (c : Fin s → R) (x : Fin s → R) :
    (∑ n : Fin s, c n * x n ^ exps (P.blockOf n)) =
      ∑ j : Fin r, ∑ n ∈ P.sets j, c n * x n ^ exps j := by
  have hfib : ∑ n : Fin s, c n * x n ^ exps (P.blockOf n) =
      ∑ j : Fin r,
        ∑ n ∈ (Finset.univ : Finset (Fin s)).filter (fun n ↦ P.blockOf n = j),
          c n * x n ^ exps (P.blockOf n) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
      (fun n ↦ c n * x n ^ exps (P.blockOf n))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Fin s)).filter (fun n ↦ P.blockOf n = j) = P.sets j := by
    ext n; simp [P.blockOf_eq_iff]
  rw [hfilt]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [P.blockOf_eq_iff.mpr hn]

/-- Specialization of `fermatSolCount` to Waring-type equations
`c_1 x_1^k + ... + c_s x_s^k = u`. -/
theorem fermatSolCount_single_eq {R : Type*} [CommRing R] [DecidableEq R] {s : ℕ}
    (hs : 1 ≤ s) (k : ℕ) (c : Fin s → R) (u : R) (A : Finset R) :
    fermatSolCount (IntervalPartition.single hs) (fun _ ↦ k) c u A =
      #((Fintype.piFinset fun _ : Fin s ↦ A).filter
        fun x : Fin s → R ↦ (∑ n : Fin s, c n * x n ^ k) = u) := by
  simp [fermatSolCount_def]

/-- Specialization of `fermatSolCount` to `x + y = z^2`. -/
theorem fermatSolCount_twoOne_eq_sum_eq_sq {R : Type*} [CommRing R] [DecidableEq R]
    (A : Finset R) :
    fermatSolCount IntervalPartition.twoOne ![1, 2] ![1, 1, -1] 0 A =
      #{xyz ∈ A ×ˢ A ×ˢ A | xyz.1 + xyz.2.1 = xyz.2.2 ^ 2} := by
  rw [fermatSolCount_def]
  refine Finset.card_nbij'
    (fun x ↦ (x 0, x 1, x 2))
    (fun xyz n ↦ match n with | 0 => xyz.1 | 1 => xyz.2.1 | 2 => xyz.2.2)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Fin.sum_univ_two,
      IntervalPartition.twoOne_sets_zero, IntervalPartition.twoOne_sets_one,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_one, one_mul, neg_one_mul, Finset.mem_product] at hx ⊢
    refine ⟨⟨hx.1 0, hx.1 1, hx.1 2⟩, ?_⟩
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc] using hx.2)
  · intro xyz hxyz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.sum_univ_two, IntervalPartition.twoOne_sets_zero, IntervalPartition.twoOne_sets_one,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_one, one_mul, neg_one_mul] at hxyz ⊢
    refine ⟨fun n ↦ by fin_cases n <;> [exact hxyz.1.1; exact hxyz.1.2.1; exact hxyz.1.2.2], ?_⟩
    linear_combination hxyz.2
  · intro x _
    ext n; fin_cases n <;> rfl
  · intro xyz _
    rfl

/-- Number of solutions to `∑_{n} w_n = u` with `w_n ∈ B_n = c_n · A^{i_j}` is at most
`fermatSolCount P exps c u A`. -/
theorem tupleAddConvolution_image_le_fermatSolCount {R : Type*} [CommRing R] [DecidableEq R]
    {r s : ℕ} (P : IntervalPartition r s) (exps : Fin r → ℕ) (c : Fin s → R) (u : R)
    (A : Finset R) :
    Finset.tupleAddConvolution
        (fun n : Fin s ↦ A.image fun a : R ↦ c n * a ^ exps (P.blockOf n)) u ≤
      fermatSolCount P exps c u A := by
  rw [Finset.tupleAddConvolution_def, fermatSolCount_def]
  refine Finset.card_le_card_of_surjOn
    (fun (x : Fin s → R) (n : Fin s) ↦ c n * x n ^ exps (P.blockOf n)) ?_
  intro w hw
  simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_image] at hw
  choose a ha hwa using hw.1
  refine ⟨a, ?_, funext hwa⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨ha, ?_⟩
  rw [← sum_blockOf_eq_nested]
  simp only [hwa]
  exact hw.2

end IntervalPartitionDefs

/-! ### 2. Normalized Discrete Fourier Transform and Paper Norm Bridge -/

section PaperFourierBridge

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The paper's unnormalized discrete Fourier transform `f̂(γ) = ∑_{x ∈ G} f(x) γ(x)`
(`DenseFermat.tex` Section 2). Matches `|G| * AddChar.fourierTransform f (-γ)`. -/
noncomputable def paperHat (f : G → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * γ x

theorem paperHat_def (f : G → ℂ) (γ : AddChar G ℂ) :
    paperHat f γ = ∑ x : G, f x * γ x := by rfl

@[simp]
theorem paperHat_apply (f : G → ℂ) (γ : AddChar G ℂ) :
    paperHat f γ = ∑ x : G, f x * γ x := by rfl

theorem paperHat_eq_card_mul_fourierTransform (f : G → ℂ) (γ : AddChar G ℂ) :
    paperHat f γ = (Fintype.card G : ℂ) * AddChar.fourierTransform f (-γ) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard,
    paperHat_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [AddChar.neg_apply, neg_neg]

theorem paperHat_zero_char (f : G → ℂ) : paperHat f 0 = ∑ x : G, f x := by
  simp [paperHat_apply]

theorem paperHat_indicator [DecidableEq G] (A : Finset G) (γ : AddChar G ℂ) :
    paperHat (fun x : G ↦ if x ∈ A then (1 : ℂ) else 0) γ = ∑ x ∈ A, γ x := by
  simp [paperHat_apply]

/-- Fourier inversion formula (`DenseFermat.tex` Section 2):
`f(y) = |G|⁻¹ ∑_{γ ∈ Ĝ} f̂(γ) star (γ y)`. -/
theorem paperInversion (f : G → ℂ) (y : G) :
    f y = (Fintype.card G : ℂ)⁻¹ * ∑ γ : AddChar G ℂ, paperHat f γ * star (γ y) := by
  have hinv := congrFun (AddChar.invFourierTransform_fourierTransform f) y
  rw [AddChar.invFourierTransform_apply] at hinv
  have hsum : ∑ γ : AddChar G ℂ, paperHat f γ * star (γ y) =
      (Fintype.card G : ℂ) * ∑ γ : AddChar G ℂ, AddChar.fourierTransform f γ * γ y := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun γ ↦ ?_).symm
    rw [Equiv.neg_apply, paperHat_eq_card_mul_fourierTransform, neg_neg, AddChar.neg_apply,
      AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def,
      starRingEnd_self_apply]
    ring
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  exact hinv.symm

/-- The paper's expectation-normalized `L¹` norm on `Ĝ`:
`‖g‖₁ = |G|⁻¹ ∑_{γ ∈ Ĝ} ‖g γ‖`. -/
noncomputable def paperL1Norm (g : AddChar G ℂ → ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ, ‖g γ‖

theorem paperL1Norm_def (g : AddChar G ℂ → ℂ) :
    paperL1Norm g = (Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ, ‖g γ‖ := by rfl

@[simp]
theorem paperL1Norm_apply (g : AddChar G ℂ → ℂ) :
    paperL1Norm g = (Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ, ‖g γ‖ := by rfl

theorem paperL1Norm_nonneg (g : AddChar G ℂ → ℂ) : 0 ≤ paperL1Norm g := by
  rw [paperL1Norm_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Exact identity `paperL1Norm (paperHat f) = AddChar.spectralNorm f`. -/
theorem paperL1Norm_paperHat_eq_spectralNorm (f : G → ℂ) :
    paperL1Norm (paperHat f) = AddChar.spectralNorm f := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [paperL1Norm_apply, AddChar.spectralNorm_def]
  have hsum : ∑ γ : AddChar G ℂ, ‖paperHat f γ‖ =
      (Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ, ‖AddChar.fourierTransform f χ‖ := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun χ ↦ ?_).symm
    rw [Equiv.neg_apply, paperHat_eq_card_mul_fourierTransform, neg_neg, norm_mul,
      Complex.norm_natCast]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- The paper's physical convolution `(f₁ * f₂)(x) = ∑ y, f₁ y * f₂ (x - y)`. -/
def paperConvG (f₁ f₂ : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f₁ y * f₂ (x - y)

@[simp]
theorem paperConvG_apply (f₁ f₂ : G → ℂ) (x : G) :
    paperConvG f₁ f₂ x = ∑ y : G, f₁ y * f₂ (x - y) := by rfl

/-- The paper's dual convolution `(g₁ * g₂)(γ) = |G|⁻¹ ∑ γ', g₁ γ' * g₂ (γ - γ')`. -/
noncomputable def paperConvDual (g₁ g₂ : AddChar G ℂ → ℂ) (γ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ γ' : AddChar G ℂ, g₁ γ' * g₂ (γ - γ')

@[simp]
theorem paperConvDual_apply (g₁ g₂ : AddChar G ℂ → ℂ) (γ : AddChar G ℂ) :
    paperConvDual g₁ g₂ γ =
      (Fintype.card G : ℂ)⁻¹ * ∑ γ' : AddChar G ℂ, g₁ γ' * g₂ (γ - γ') := by rfl

theorem paperHat_convG (f₁ f₂ : G → ℂ) (γ : AddChar G ℂ) :
    paperHat (paperConvG f₁ f₂) γ = paperHat f₁ γ * paperHat f₂ γ := by
  simp only [paperHat_apply, paperConvG_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ y : G, ∑ x : G, f₁ y * f₂ (x - y) * γ x
      = ∑ y : G, ∑ x : G, (f₁ y * γ y) * (f₂ (x - y) * γ (x - y)) :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
          have hγ : γ x = γ y * γ (x - y) := by
            conv_lhs => rw [show x = y + (x - y) by abel]
            exact AddChar.map_add_eq_mul γ y (x - y)
          rw [hγ]; ring
    _ = ∑ y : G, ∑ z : G, (f₁ y * γ y) * (f₂ z * γ z) :=
        Finset.sum_congr rfl fun y _ ↦
          Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
    _ = ∑ x : G, ∑ y : G, f₁ y * γ y * (f₂ x * γ x) := Finset.sum_comm

theorem paperHat_mul (f₁ f₂ : G → ℂ) (γ : AddChar G ℂ) :
    paperHat (f₁ * f₂) γ = paperConvDual (paperHat f₁) (paperHat f₂) γ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [paperHat_eq_card_mul_fourierTransform, AddChar.fourierTransform_mul, paperConvDual_apply]
  have hsum : ∑ γ' : AddChar G ℂ, paperHat f₁ γ' * paperHat f₂ (γ - γ') =
      (Fintype.card G : ℂ) ^ 2 *
        ∑ ψ : AddChar G ℂ,
          AddChar.fourierTransform f₁ ψ * AddChar.fourierTransform f₂ (-γ - ψ) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun ψ ↦ ?_).symm
    rw [Equiv.neg_apply, paperHat_eq_card_mul_fourierTransform,
      paperHat_eq_card_mul_fourierTransform, neg_neg,
      show -(γ - -ψ) = -γ - ψ by abel]
    ring
  rw [hsum]; field_simp [hcard]

theorem paperL1Norm_convDual_le (g₁ g₂ : AddChar G ℂ → ℂ) :
    paperL1Norm (paperConvDual g₁ g₂) ≤ paperL1Norm g₁ * paperL1Norm g₂ := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [paperL1Norm_apply, paperL1Norm_apply, paperL1Norm_apply]
  calc (Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ, ‖paperConvDual g₁ g₂ γ‖
      = (Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ,
          (Fintype.card G : ℝ)⁻¹ * ‖∑ γ' : AddChar G ℂ, g₁ γ' * g₂ (γ - γ')‖ := by
        congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [paperConvDual_apply, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ,
          (Fintype.card G : ℝ)⁻¹ * ∑ γ' : AddChar G ℂ, ‖g₁ γ'‖ * ‖g₂ (γ - γ')‖ := by
        gcongr with γ
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ = ((Fintype.card G : ℝ)⁻¹) ^ 2 *
          ∑ γ' : AddChar G ℂ, ‖g₁ γ'‖ * ∑ γ : AddChar G ℂ, ‖g₂ (γ - γ')‖ := by
        rw [← Finset.mul_sum, ← mul_assoc, sq]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ((Fintype.card G : ℝ)⁻¹ * ∑ γ' : AddChar G ℂ, ‖g₁ γ'‖) *
          ((Fintype.card G : ℝ)⁻¹ * ∑ γ : AddChar G ℂ, ‖g₂ γ‖) := by
        have hshift : ∀ γ' : AddChar G ℂ,
            (∑ γ : AddChar G ℂ, ‖g₂ (γ - γ')‖) = ∑ γ : AddChar G ℂ, ‖g₂ γ‖ := fun γ' ↦
          Fintype.sum_equiv (Equiv.subRight γ') _ _ fun _ ↦ rfl
        simp_rw [hshift, ← Finset.sum_mul]; ring

/-- Indicator-function `paperL1Norm (paperHat 1_S)` is invariant under translation. -/
theorem paperL1Norm_paperHat_vadd_indicator [DecidableEq G] (S : Finset G) (b : G) :
    paperL1Norm (paperHat (fun x : G ↦ if x ∈ b +ᵥ S then (1 : ℂ) else 0)) =
      paperL1Norm (paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0)) := by
  rw [paperL1Norm_paperHat_eq_spectralNorm, paperL1Norm_paperHat_eq_spectralNorm]
  have hmem : ∀ x : G, (x ∈ b +ᵥ S ↔ x - b ∈ S) := fun x ↦
    ⟨fun h ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp h; simpa using hy,
     fun h ↦ Finset.mem_vadd_finset.mpr ⟨x - b, h, add_sub_cancel b x⟩⟩
  have hind : (fun x : G ↦ if x ∈ b +ᵥ S then (1 : ℂ) else 0) =
      fun x : G ↦ (fun z : G ↦ if z ∈ S then (1 : ℂ) else 0) (x - b) := by
    ext x; simp [hmem x]
  rw [hind]
  exact AddChar.spectralNorm_translate (fun z : G ↦ if z ∈ S then (1 : ℂ) else 0) b

end PaperFourierBridge

section PaperSublevel

/-- Sublevel set `Δ_f(ℓ₁, ℓ₂) = {x ∈ G | ℓ₁ ≤ f x ∧ f x ≤ ℓ₂}` (`DenseFermat.tex` Section 2). -/
noncomputable def paperSublevel {G : Type*} [Fintype G] (f : G → ℝ) (ℓ₁ ℓ₂ : ℝ) : Finset G :=
  @Finset.filter G (fun x ↦ ℓ₁ ≤ f x ∧ f x ≤ ℓ₂) (Classical.decPred _) Finset.univ

theorem paperSublevel_def {G : Type*} [Fintype G] (f : G → ℝ) (ℓ₁ ℓ₂ : ℝ) :
    paperSublevel f ℓ₁ ℓ₂ =
      @Finset.filter G (fun x ↦ ℓ₁ ≤ f x ∧ f x ≤ ℓ₂) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_paperSublevel_iff {G : Type*} [Fintype G] {f : G → ℝ} {ℓ₁ ℓ₂ : ℝ} {x : G} :
    x ∈ paperSublevel f ℓ₁ ℓ₂ ↔ ℓ₁ ≤ f x ∧ f x ≤ ℓ₂ := by
  simp [paperSublevel]

end PaperSublevel

/-! ### 3. Inhomogeneous Bohr Sets in `ZMod N` -/

section ZModBohr

/-- The inhomogeneous Bohr set `B(β_1, ..., β_d; I_1, ..., I_d)` in `ZMod N` (`DenseFermat.tex`
Section 5): `{x ∈ ZMod N | ∀ j, (β_j x) / N ∈ I_j mod 1}`. -/
noncomputable def zmodBohrSet (N : ℕ) [NeZero N] {d : ℕ} (β : Fin d → ZMod N)
    (I : Fin d → Set ℝ) : Finset (ZMod N) :=
  @Finset.filter (ZMod N)
    (fun x ↦ ∀ j : Fin d, (ZMod.toAddCircle (β j * x) : UnitAddCircle) ∈ ((↑) '' I j))
    (Classical.decPred _) Finset.univ

theorem zmodBohrSet_def (N : ℕ) [NeZero N] {d : ℕ} (β : Fin d → ZMod N) (I : Fin d → Set ℝ) :
    zmodBohrSet N β I = @Finset.filter (ZMod N)
      (fun x ↦ ∀ j : Fin d, (ZMod.toAddCircle (β j * x) : UnitAddCircle) ∈ ((↑) '' I j))
      (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_zmodBohrSet_iff {N : ℕ} [NeZero N] {d : ℕ} {β : Fin d → ZMod N}
    {I : Fin d → Set ℝ} {x : ZMod N} :
    x ∈ zmodBohrSet N β I ↔
      ∀ j : Fin d, (ZMod.toAddCircle (β j * x) : UnitAddCircle) ∈ ((↑) '' I j) := by
  simp [zmodBohrSet]

/-- Rank-`d` `zmodBohrSet` as the intersection of `d` rank-`1` `zmodBohrSet`s. -/
theorem zmodBohrSet_eq_univ_inf {N : ℕ} [NeZero N] {d : ℕ} (β : Fin d → ZMod N)
    (I : Fin d → Set ℝ) :
    zmodBohrSet N β I = Finset.univ.filter (fun x : ZMod N ↦
      ∀ j : Fin d, x ∈ zmodBohrSet N (fun _ : Fin 1 ↦ β j) (fun _ : Fin 1 ↦ I j)) := by
  ext x; simp

/-- Every `AddChar.arcBohrCell` in `ZMod N` is a `zmodBohrSet` on convex real intervals
`Set.Ico (endpoints ...)`. -/
theorem arcBohrCell_eq_zmodBohrSet {N : ℕ} [NeZero N] {τ : ℝ} {d : ℕ}
    (γ : Fin d → AddChar (ZMod N) ℂ) (P : Fin d → Circle.ArcPartition τ)
    (v : ∀ j : Fin d, Fin (P j).r) :
    let β : Fin d → ZMod N := fun j ↦ (AddChar.zmodAddEquiv (n := N)).symm (γ j)
    let I : Fin d → Set ℝ := fun j ↦
      Set.Ico ((P j).endpoints (v j).castSucc) ((P j).endpoints (v j).succ)
    AddChar.arcBohrCell γ P v = zmodBohrSet N β I := by
  intro β I
  ext x
  rw [AddChar.mem_arcBohrCell_iff, mem_zmodBohrSet_iff]
  refine forall_congr' fun j ↦ ?_
  have hγj : γ j = AddChar.zmodAddEquiv (n := N) (β j) :=
    ((AddChar.zmodAddEquiv (n := N)).apply_symm_apply (γ j)).symm
  have htoCircle : (γ j).toCircle x = AddCircle.toCircle (ZMod.toAddCircle (β j * x)) := by
    ext : 1
    rw [AddChar.coe_toCircle, hγj, AddChar.zmodAddEquiv_apply]
    let bZ : ℤ := ((β j).val : ℤ)
    let xZ : ℤ := (x.val : ℤ)
    have hb_cast : (bZ : ZMod N) = β j := by simp [bZ]
    have hx_cast : (xZ : ZMod N) = x := by simp [xZ]
    have hL : ((AddChar.circleEquivComplex (AddChar.zmod N (β j)) x : ℂ)) =
        (Circle.exp (2 * Real.pi * ((bZ : ℝ) * (xZ : ℝ) / (N : ℝ))) : ℂ) := by
      change ((AddChar.zmod N (β j) x : Circle) : ℂ) = _
      rw [← hb_cast, ← hx_cast, AddChar.zmod_intCast]
    have hR : (AddCircle.toCircle (ZMod.toAddCircle (β j * x)) : ℂ) =
        (Circle.exp (2 * Real.pi * ((bZ : ℝ) * (xZ : ℝ) / (N : ℝ))) : ℂ) := by
      rw [← hb_cast, ← hx_cast, ← Int.cast_mul, ZMod.toAddCircle_intCast,
        AddCircle.toCircle_apply_mk, div_one]; push_cast; rfl
    exact hL.trans hR.symm
  rw [htoCircle, Circle.ArcPartition.mem_arc_iff]
  constructor
  · rintro ⟨t, ht, htz⟩
    refine ⟨t, ht, ?_⟩
    apply AddCircle.injective_toCircle one_ne_zero
    rw [← htz, AddCircle.toCircle_apply_mk, div_one]
  · rintro ⟨t, ht, htz⟩
    refine ⟨t, ht, ?_⟩
    have h := congrArg AddCircle.toCircle htz
    rwa [AddCircle.toCircle_apply_mk, div_one] at h

end ZModBohr

/-! ### 4. Non-Vacuity Sanity Checks -/

section NonVacuity

example : fermatSolCount IntervalPartition.twoOne ![1, 2] ![1, 1, -1] 0
    ({0, 1, 2} : Finset (ZMod 5)) = 4 := by
  decide

example : (IntervalPartition.twoOne.sizes 0 = 2 ∧
    ∑ j : Fin 2, IntervalPartition.twoOne.sizes j = 3) := by
  exact ⟨rfl, IntervalPartition.sum_sizes _⟩

end NonVacuity

end Papers.arxiv_2601_00135
