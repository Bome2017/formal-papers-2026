module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Paata Ivanisvili and Shengtong Zhang, "A proof of the
Holmes--Holroyd--Ramirez cyclic-product conjecture", arXiv:2609.27843 (v1),
https://arxiv.org/abs/2609.27843v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2609_27843/README.md. -/

public import PaperLib.Analysis.Convex.Majorization

/-!
# Core Definitions for the Cyclic-Product Conjecture (`arXiv:2609.27843`)

Foundational definitions and API lemmas for the proof of the Holmes--Holroyd--Ramírez
cyclic-product conjecture by Paata Ivanisvili and Shengtong Zhang (`arXiv:2609.27843`):

1. **Index identification `ZMod m` and `Fin m`**: `CyclicProduct.toFin`, summation/product
   transport, and permutation invariance of `TauCeti.decSort`.
2. **Cyclic product sums and logarithmic window sums**: `CyclicProduct.cyclicProdSum`,
   `CyclicProduct.cyclicWindowSum`, and the exponential bridge `P_r(e^b) = ∑_k e^{S_k(b)}`.
3. **Circular arrangements and the greedy arrangement**: `CyclicProduct.IsCircularArrangement`,
   `CyclicProduct.greedyPerm`, and `CyclicProduct.greedySeq`.
4. **Cyclic majorization and Ky Fan sums**: `CyclicProduct.ZModMajorizes` and
   `CyclicProduct.kyFanSum`.
5. **Circular convolution, windows, arcs, and coverage**: `CyclicProduct.circConv`,
   `CyclicProduct.setInd`, `CyclicProduct.windowSet`, `CyclicProduct.circularArc`,
   `CyclicProduct.IsCircularArc`, and `CyclicProduct.coverage`.
6. **Circular Lipschitz-1 sequences, steep trapezoids, and superlevel sets**:
   `CyclicProduct.IsCircularLipOne`, `CyclicProduct.stdSteepTrapezoid`,
   `CyclicProduct.IsSteepTrapezoid`, `CyclicProduct.superlevelCard`, and
   `CyclicProduct.superlevelVec`, together with concrete non-vacuity witnesses.

## Main declarations

* `CyclicProduct.toFin`, `CyclicProduct.sum_toFin`, `CyclicProduct.prod_toFin`,
  `CyclicProduct.sum_mul_toFin`, `CyclicProduct.decSort_toFin_comp_equiv`
* `CyclicProduct.cyclicProdSum`, `CyclicProduct.cyclicWindowSum`,
  `CyclicProduct.cyclicProdSum_eq_sum_exp_cyclicWindowSum`, `CyclicProduct.sum_cyclicWindowSum`
* `CyclicProduct.IsCircularArrangement`, `CyclicProduct.greedyPerm`, `CyclicProduct.greedySeq`
* `CyclicProduct.ZModMajorizes`, `CyclicProduct.zmodMajorizes_decSort_iff`,
  `CyclicProduct.kyFanSum`, `CyclicProduct.sum_subset_cyclicWindowSum_le_kyFanSum`,
  `CyclicProduct.exists_finset_card_eq_sum_cyclicWindowSum_eq_kyFanSum`
* `CyclicProduct.circConv`, `CyclicProduct.setInd`, `CyclicProduct.windowSet`,
  `CyclicProduct.circularArc`, `CyclicProduct.IsCircularArc`, `CyclicProduct.coverage`,
  `CyclicProduct.coverage_eq_circConv`, `CyclicProduct.sum_cyclicWindowSum_eq_sum_coverage`
* `CyclicProduct.IsCircularLipOne`, `CyclicProduct.stdSteepTrapezoid`,
  `CyclicProduct.IsSteepTrapezoid`, `CyclicProduct.superlevelCard`, `CyclicProduct.superlevelVec`
* `CyclicProduct.greedyPerm_fin5_eq`, `CyclicProduct.exists_isSteepTrapezoid_zmod6`,
  `CyclicProduct.exists_not_isSteepTrapezoid_zmod6`

## Source correspondence

* `max_cyclic.tex`, Section 1:
  `CyclicProduct.cyclicProdSum`, `CyclicProduct.IsCircularArrangement`, `CyclicProduct.greedyPerm`,
  `CyclicProduct.greedySeq`.
* Section 2: `CyclicProduct.cyclicWindowSum`, `CyclicProduct.ZModMajorizes`.
* Section 3: `CyclicProduct.kyFanSum`, `CyclicProduct.circConv`,
  `CyclicProduct.setInd`, `CyclicProduct.windowSet`, `CyclicProduct.coverage`,
  `CyclicProduct.circularArc`, `CyclicProduct.IsCircularArc`.
* Section 5: `CyclicProduct.IsCircularLipOne`,
  `CyclicProduct.stdSteepTrapezoid`, `CyclicProduct.IsSteepTrapezoid`,
  `CyclicProduct.superlevelCard`, `CyclicProduct.superlevelVec`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace CyclicProduct

/-! ### 1. Bridging `ZMod m` and `Fin m` -/

section ZModFin

private lemma finEquiv_mk {m k : ℕ} [NeZero m] (hk : k < m) :
    ZMod.finEquiv m ⟨k, hk⟩ = (k : ZMod m) := by
  rcases m with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    rfl

private lemma finEquiv_symm_natCast {m k : ℕ} [NeZero m] (hk : k < m) :
    (ZMod.finEquiv m).symm (k : ZMod m) = ⟨k, hk⟩ :=
  (ZMod.finEquiv m).symm_apply_eq.mpr (finEquiv_mk hk).symm

/-- Reindex a function `f : ZMod m → α` to `Fin m → α` along `ZMod.finEquiv m`. -/
def toFin {m : ℕ} [NeZero m] {α : Type*} (f : ZMod m → α) : Fin m → α :=
  f ∘ ZMod.finEquiv m

theorem toFin_def {m : ℕ} [NeZero m] {α : Type*} (f : ZMod m → α) :
    toFin f = f ∘ ZMod.finEquiv m := by
  rw [toFin]

@[simp, grind =]
theorem toFin_apply {m : ℕ} [NeZero m] {α : Type*} (f : ZMod m → α) (i : Fin m) :
    toFin f i = f (ZMod.finEquiv m i) :=
  rfl

/-- Summing `toFin f` over `Fin m` equals summing `f` over `ZMod m`. -/
theorem sum_toFin {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M] (f : ZMod m → M) :
    ∑ i : Fin m, toFin f i = ∑ t : ZMod m, f t := by
  rw [toFin_def]
  exact Equiv.sum_comp (ZMod.finEquiv m).toEquiv f

/-- Multiplying `toFin f` over `Fin m` equals multiplying `f` over `ZMod m`. -/
theorem prod_toFin {m : ℕ} [NeZero m] {M : Type*} [CommMonoid M] (f : ZMod m → M) :
    ∏ i : Fin m, toFin f i = ∏ t : ZMod m, f t := by
  rw [toFin_def]
  exact Equiv.prod_comp (ZMod.finEquiv m).toEquiv f

/-- Inner product transport between `Fin m` and `ZMod m`. -/
theorem sum_mul_toFin {m : ℕ} [NeZero m] {R : Type*} [AddCommMonoid R] [Mul R]
    (f g : ZMod m → R) :
    ∑ i : Fin m, toFin f i * toFin g i = ∑ t : ZMod m, f t * g t := by
  simpa [toFin_apply] using sum_toFin (fun t ↦ f t * g t)

/-- `toFin` commutes with postcomposition. -/
theorem toFin_comp {m : ℕ} [NeZero m] {α β : Type*} (g : α → β) (f : ZMod m → α) :
    toFin (g ∘ f) = g ∘ toFin f :=
  rfl

/-- Reindexing by an equivalence of `ZMod m` preserves `TauCeti.decSort (toFin f)`. -/
@[simp, grind =]
theorem decSort_toFin_comp_equiv {m : ℕ} [NeZero m] {α : Type*} [LinearOrder α]
    (f : ZMod m → α) (e : ZMod m ≃ ZMod m) :
    TauCeti.decSort (toFin (f ∘ e)) = TauCeti.decSort (toFin f) := by
  rw [toFin_def, toFin_def]
  have hcomp : (f ∘ e) ∘ ZMod.finEquiv m =
      (f ∘ ZMod.finEquiv m) ∘ ((ZMod.finEquiv m).toEquiv.trans
        (e.trans (ZMod.finEquiv m).symm.toEquiv)) := by
    ext i
    simp
  rw [hcomp]
  exact TauCeti.decSort_comp_perm (f ∘ ZMod.finEquiv m) _

end ZModFin

/-! ### 2. Cyclic product sums and cyclic window sums -/

section CyclicSums

/-- The consecutive cyclic product sum `P_r(z) = ∑_{k ∈ ZMod m} ∏_{j < r} z (k + j)`. -/
def cyclicProdSum {m : ℕ} [NeZero m] (r : ℕ) (z : ZMod m → ℝ) : ℝ :=
  ∑ k : ZMod m, ∏ j ∈ Finset.range r, z (k + (j : ZMod m))

theorem cyclicProdSum_def {m : ℕ} [NeZero m] (r : ℕ) (z : ZMod m → ℝ) :
    cyclicProdSum r z = ∑ k : ZMod m, ∏ j ∈ Finset.range r, z (k + (j : ZMod m)) := by
  rw [cyclicProdSum]

/-- The consecutive cyclic window sum `S_k(b) = ∑_{j < r} b (k + j)`. -/
def cyclicWindowSum {m : ℕ} (r : ℕ) (b : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  ∑ j ∈ Finset.range r, b (k + (j : ZMod m))

theorem cyclicWindowSum_def {m : ℕ} (r : ℕ) (b : ZMod m → ℝ) :
    cyclicWindowSum r b = fun k ↦ ∑ j ∈ Finset.range r, b (k + (j : ZMod m)) :=
  rfl

@[simp, grind =]
theorem cyclicWindowSum_apply {m : ℕ} (r : ℕ) (b : ZMod m → ℝ) (k : ZMod m) :
    cyclicWindowSum r b k = ∑ j ∈ Finset.range r, b (k + (j : ZMod m)) :=
  rfl

/-- Exponential identity `P_r(exp ∘ b) = ∑_k exp (S_k(b))`. -/
theorem cyclicProdSum_eq_sum_exp_cyclicWindowSum {m : ℕ} [NeZero m] (r : ℕ) (b : ZMod m → ℝ) :
    cyclicProdSum r (fun t ↦ Real.exp (b t)) = ∑ k : ZMod m, Real.exp (cyclicWindowSum r b k) := by
  rw [cyclicProdSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cyclicWindowSum_apply, Real.exp_sum]

/-- The total sum of the window sums `S_k(b)` is `r * ∑ t, b t`. -/
theorem sum_cyclicWindowSum {m : ℕ} [NeZero m] (r : ℕ) (b : ZMod m → ℝ) :
    ∑ k : ZMod m, cyclicWindowSum r b k = (r : ℝ) * ∑ t : ZMod m, b t := by
  simp_rw [cyclicWindowSum_apply]
  rw [Finset.sum_comm]
  have hshift (j : ℕ) : ∑ k : ZMod m, b (k + (j : ZMod m)) = ∑ t : ZMod m, b t :=
    Equiv.sum_comp (Equiv.addRight (j : ZMod m)) b
  simp_rw [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Window sum of length `1` returns the original function. -/
@[simp, grind =]
theorem cyclicWindowSum_one {m : ℕ} (b : ZMod m → ℝ) :
    cyclicWindowSum 1 b = b := by
  ext k
  simp [cyclicWindowSum_apply]

/-- Window sum of full length `m` equals the total sum at every coordinate. -/
theorem cyclicWindowSum_self {m : ℕ} [NeZero m] (b : ZMod m → ℝ) (k : ZMod m) :
    cyclicWindowSum m b k = ∑ t : ZMod m, b t := by
  rw [cyclicWindowSum_apply, ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ b (k + (j : ZMod m)))]
  have hfin : ∑ j : Fin m, b (k + (j.val : ZMod m)) = ∑ u : ZMod m, b (k + u) := by
    have hcongr : ∑ j : Fin m, b (k + (j.val : ZMod m)) =
        ∑ j : Fin m, b (k + ZMod.finEquiv m j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [finEquiv_mk j.isLt]
    rw [hcongr]
    exact Equiv.sum_comp (ZMod.finEquiv m).toEquiv (fun u ↦ b (k + u))
  rw [hfin]
  exact Equiv.sum_comp (Equiv.addLeft k) b

end CyclicSums

/-! ### 3. Circular arrangements and the greedy permutation -/

section Arrangements

/-- `z : ZMod m → α` is a circular arrangement of `a : Fin m → α` if `z = a ∘ e` for some
equivalence `e : ZMod m ≃ Fin m`. -/
def IsCircularArrangement {m : ℕ} {α : Type*} (a : Fin m → α) (z : ZMod m → α) :
    Prop :=
  ∃ e : ZMod m ≃ Fin m, z = a ∘ e

theorem isCircularArrangement_def {m : ℕ} {α : Type*} (a : Fin m → α)
    (z : ZMod m → α) :
    IsCircularArrangement a z ↔ ∃ e : ZMod m ≃ Fin m, z = a ∘ e := by
  rw [IsCircularArrangement]

@[simp, grind =]
theorem isCircularArrangement_iff {m : ℕ} {α : Type*} (a : Fin m → α)
    (z : ZMod m → α) :
    IsCircularArrangement a z ↔ ∃ e : ZMod m ≃ Fin m, z = a ∘ e :=
  isCircularArrangement_def a z

/-- Postcomposition preserves circular arrangements. -/
theorem IsCircularArrangement.comp {m : ℕ} {α β : Type*} {a : Fin m → α}
    {z : ZMod m → α} (h : IsCircularArrangement a z) (g : α → β) :
    IsCircularArrangement (g ∘ a) (g ∘ z) := by
  obtain ⟨e, rfl⟩ := (isCircularArrangement_def a z).mp h
  exact (isCircularArrangement_def (g ∘ a) (g ∘ a ∘ e)).mpr
    ⟨e, (Function.comp_assoc g a e).symm⟩

/-- Every circular arrangement of `a` has the same total sum as `a`. -/
theorem IsCircularArrangement.sum_eq {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M]
    {a : Fin m → M} {z : ZMod m → M} (h : IsCircularArrangement a z) :
    ∑ t : ZMod m, z t = ∑ i : Fin m, a i := by
  obtain ⟨e, rfl⟩ := (isCircularArrangement_def a z).mp h
  exact Equiv.sum_comp e a

/-- Every circular arrangement of `a` has the same total product as `a`. -/
theorem IsCircularArrangement.prod_eq {m : ℕ} [NeZero m] {M : Type*} [CommMonoid M]
    {a : Fin m → M} {z : ZMod m → M} (h : IsCircularArrangement a z) :
    ∏ t : ZMod m, z t = ∏ i : Fin m, a i := by
  obtain ⟨e, rfl⟩ := (isCircularArrangement_def a z).mp h
  exact Equiv.prod_comp e a

/-- Every circular arrangement of `a` has the same decreasing rearrangement as `a`. -/
theorem IsCircularArrangement.decSort_toFin_eq {m : ℕ} [NeZero m] {α : Type*} [LinearOrder α]
    {a : Fin m → α} {z : ZMod m → α} (h : IsCircularArrangement a z) :
    TauCeti.decSort (toFin z) = TauCeti.decSort a := by
  obtain ⟨e, rfl⟩ := (isCircularArrangement_def a z).mp h
  rw [toFin_def, Function.comp_assoc]
  exact TauCeti.decSort_comp_perm a ((ZMod.finEquiv m).toEquiv.trans e)

/-- The greedy permutation on `Fin m`: maps `i < ⌊m/2⌋` to `2i`, `m - 1 - i` to `2i + 1`, and
(for odd `m`) `⌊m/2⌋` to `m - 1`. -/
def greedyPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun j := if h : 2 * j.val < m then ⟨2 * j.val, h⟩ else ⟨2 * (m - 1 - j.val) + 1, by omega⟩
  invFun k := if h : k.val % 2 = 0 then ⟨k.val / 2, by omega⟩ else ⟨m - 1 - k.val / 2, by omega⟩
  left_inv j := by
    dsimp only
    by_cases h : 2 * j.val < m
    · simp only [h, ↓reduceDIte]
      split_ifs with hm
      · ext; dsimp only; omega
      · exfalso; omega
    · simp only [h, ↓reduceDIte]
      split_ifs with hm
      · exfalso; omega
      · ext; dsimp only; omega
  right_inv k := by
    dsimp only
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      split_ifs with h2
      · ext; dsimp only; omega
      · exfalso; omega
    · simp only [h, ↓reduceDIte]
      split_ifs with h2
      · exfalso; omega
      · ext; dsimp only; omega

theorem greedyPerm_def (m : ℕ) (j : Fin m) :
    greedyPerm m j =
      if h : 2 * j.val < m then ⟨2 * j.val, h⟩ else ⟨2 * (m - 1 - j.val) + 1, by omega⟩ := by
  rw [greedyPerm]
  rfl

/-- Evaluation of `greedyPerm m` on the first half `2 * j.val < m`. -/
theorem greedyPerm_apply_of_two_mul_lt {m : ℕ} {j : Fin m} (h : 2 * j.val < m) :
    greedyPerm m j = ⟨2 * j.val, h⟩ := by
  simp [greedyPerm_def, h]

/-- Evaluation of `greedyPerm m` at `m - 1 - i` for `i < m / 2`. -/
theorem greedyPerm_apply_sub_of_lt_half {m i : ℕ} (hi : i < m / 2) :
    greedyPerm m ⟨m - 1 - i, by omega⟩ = ⟨2 * i + 1, by omega⟩ := by
  rw [greedyPerm_def]
  split_ifs with h
  · exfalso
    dsimp only at h
    omega
  · ext
    dsimp only
    omega

/-- Evaluation of `greedyPerm m` at the middle index `m / 2` when `m` is odd. -/
theorem greedyPerm_apply_half_of_odd {m : ℕ} (hm : Odd m) :
    greedyPerm m ⟨m / 2, Nat.div_lt_self hm.pos (by decide)⟩ =
      ⟨m - 1, Nat.sub_lt hm.pos zero_lt_one⟩ := by
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [greedyPerm_def]
  split_ifs with h
  · ext
    dsimp only
    omega
  · exfalso
    dsimp only at h
    omega

/-- Inverse of `greedyPerm m` at an even index `2 * i < m`. -/
theorem greedyPerm_symm_two_mul {m i : ℕ} (hi : 2 * i < m) :
    (greedyPerm m).symm ⟨2 * i, hi⟩ = ⟨i, by omega⟩ :=
  (Equiv.symm_apply_eq (greedyPerm m)).mpr
    (greedyPerm_apply_of_two_mul_lt (j := ⟨i, by omega⟩) (by simpa using hi)).symm

/-- Inverse of `greedyPerm m` at an odd index `2 * i + 1 < m`. -/
theorem greedyPerm_symm_two_mul_add_one {m i : ℕ} (hi : 2 * i + 1 < m) :
    (greedyPerm m).symm ⟨2 * i + 1, hi⟩ = ⟨m - 1 - i, by omega⟩ :=
  (Equiv.symm_apply_eq (greedyPerm m)).mpr
    (greedyPerm_apply_sub_of_lt_half (m := m) (i := i) (by omega)).symm

/-- The greedy circular-symmetric arrangement `a^G : ZMod m → α` of `a : Fin m → α`. -/
def greedySeq {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α) (t : ZMod m) : α :=
  a (greedyPerm m ((ZMod.finEquiv m).symm t))

theorem greedySeq_def {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α) :
    greedySeq a = fun t ↦ a (greedyPerm m ((ZMod.finEquiv m).symm t)) :=
  rfl

@[simp, grind =]
theorem greedySeq_apply {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α) (t : ZMod m) :
    greedySeq a t = a (greedyPerm m ((ZMod.finEquiv m).symm t)) :=
  rfl

/-- `greedySeq a` is a circular arrangement of `a`. -/
theorem isCircularArrangement_greedySeq {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α) :
    IsCircularArrangement a (greedySeq a) :=
  (isCircularArrangement_def a (greedySeq a)).mpr
    ⟨(ZMod.finEquiv m).symm.toEquiv.trans (greedyPerm m), rfl⟩

/-- `greedySeq` commutes with postcomposition. -/
@[simp, grind =]
theorem greedySeq_comp {m : ℕ} [NeZero m] {α β : Type*} (g : α → β) (a : Fin m → α) :
    greedySeq (g ∘ a) = g ∘ greedySeq a :=
  rfl

/-- `greedySeq a` at `(i : ZMod m)` for `2 * i < m`. -/
theorem greedySeq_cast_of_two_mul_lt {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α)
    {i : ℕ} (hi : 2 * i < m) :
    greedySeq a (i : ZMod m) = a ⟨2 * i, hi⟩ := by
  rw [greedySeq_apply, finEquiv_symm_natCast (by omega), greedyPerm_apply_of_two_mul_lt hi]

/-- `greedySeq a` at `(i : ZMod m)` for `i < m / 2`. -/
theorem greedySeq_cast_lt_half {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α)
    {i : ℕ} (hi : i < m / 2) :
    greedySeq a (i : ZMod m) = a ⟨2 * i, by omega⟩ :=
  greedySeq_cast_of_two_mul_lt a (by omega)

/-- `greedySeq a` at `((m - 1 - i : ℕ) : ZMod m)` for `i < m / 2`. -/
theorem greedySeq_cast_sub_lt_half {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α)
    {i : ℕ} (hi : i < m / 2) :
    greedySeq a ((m - 1 - i : ℕ) : ZMod m) = a ⟨2 * i + 1, by omega⟩ := by
  have hm : 0 < m := NeZero.pos m
  rw [greedySeq_apply, finEquiv_symm_natCast (by omega), greedyPerm_apply_sub_of_lt_half hi]

/-- `greedySeq a` at the middle residue `((m / 2 : ℕ) : ZMod m)` when `m` is odd. -/
theorem greedySeq_cast_half_of_odd {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α)
    (hm : Odd m) :
    greedySeq a ((m / 2 : ℕ) : ZMod m) = a ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := by
  rw [greedySeq_apply, finEquiv_symm_natCast (Nat.div_lt_self hm.pos (by decide)),
    greedyPerm_apply_half_of_odd hm]

/-- Evaluating `greedySeq a` along the inverse greedy order recovers `a k`. -/
theorem greedySeq_symm_cast {m : ℕ} [NeZero m] {α : Type*} (a : Fin m → α) (k : Fin m) :
    greedySeq a (((greedyPerm m).symm k).val : ZMod m) = a k := by
  rw [greedySeq_apply, finEquiv_symm_natCast ((greedyPerm m).symm k).isLt, Fin.eta,
    Equiv.apply_symm_apply]

end Arrangements

/-! ### 4. Majorization on `ZMod m` and Ky Fan sums -/

section MajorizationAndKyFan

/-- Majorization `u ≻ v` on `ZMod m → ℝ`: `toFin v` is majorized by `toFin u`. -/
def ZModMajorizes {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) : Prop :=
  TauCeti.MajorizedBy (toFin v) (toFin u)

theorem zmodMajorizes_def {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    ZModMajorizes u v ↔ TauCeti.MajorizedBy (toFin v) (toFin u) := by
  rw [ZModMajorizes]

@[simp, grind =]
theorem zmodMajorizes_iff {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    ZModMajorizes u v ↔
      (∀ k : ℕ, TauCeti.prefixSum k (TauCeti.incSort (toFin u)) ≤
        TauCeti.prefixSum k (TauCeti.incSort (toFin v))) ∧
        ∑ t : ZMod m, v t = ∑ t : ZMod m, u t := by
  rw [zmodMajorizes_def, TauCeti.majorizedBy_iff, sum_toFin, sum_toFin]

/-- Majorization `u ≻ v` in terms of decreasing rearrangements `decSort`. -/
theorem zmodMajorizes_decSort_iff {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    ZModMajorizes u v ↔
      (∀ k : ℕ, TauCeti.prefixSum k (TauCeti.decSort (toFin v)) ≤
        TauCeti.prefixSum k (TauCeti.decSort (toFin u))) ∧
        ∑ t : ZMod m, v t = ∑ t : ZMod m, u t := by
  rw [zmodMajorizes_def, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def, sum_toFin, sum_toFin]

namespace ZModMajorizes

/-- Extract the underlying `TauCeti.MajorizedBy` relation on `Fin m`. -/
theorem majorizedBy {m : ℕ} [NeZero m] {u v : ZMod m → ℝ} (h : ZModMajorizes u v) :
    TauCeti.MajorizedBy (toFin v) (toFin u) :=
  (zmodMajorizes_def u v).mp h

/-- Majorization on `ZMod m → ℝ` is reflexive. -/
theorem refl {m : ℕ} [NeZero m] (u : ZMod m → ℝ) : ZModMajorizes u u :=
  (zmodMajorizes_def u u).mpr (TauCeti.MajorizedBy.refl (toFin u))

/-- Majorization on `ZMod m → ℝ` is transitive. -/
@[trans]
theorem trans {m : ℕ} [NeZero m] {u v w : ZMod m → ℝ} (huv : ZModMajorizes u v)
    (hvw : ZModMajorizes v w) : ZModMajorizes u w :=
  (zmodMajorizes_def u w).mpr (hvw.majorizedBy.trans huv.majorizedBy)

/-- Majorized functions on `ZMod m` have the same total sum. -/
theorem sum_eq {m : ℕ} [NeZero m] {u v : ZMod m → ℝ} (h : ZModMajorizes u v) :
    ∑ t : ZMod m, u t = ∑ t : ZMod m, v t :=
  ((zmodMajorizes_decSort_iff u v).mp h).2.symm

end ZModMajorizes

/-- Reindexing the majorizing function by an equivalence of `ZMod m` preserves `ZModMajorizes`. -/
theorem zmodMajorizes_comp_equiv_left {m : ℕ} [NeZero m] (u v : ZMod m → ℝ)
    (e : ZMod m ≃ ZMod m) :
    ZModMajorizes (u ∘ e) v ↔ ZModMajorizes u v := by
  rw [zmodMajorizes_decSort_iff, zmodMajorizes_decSort_iff, decSort_toFin_comp_equiv]
  simp only [Function.comp_apply, Equiv.sum_comp e u]

/-- Reindexing the majorized function by an equivalence of `ZMod m` preserves `ZModMajorizes`. -/
theorem zmodMajorizes_comp_equiv_right {m : ℕ} [NeZero m] (u v : ZMod m → ℝ)
    (e : ZMod m ≃ ZMod m) :
    ZModMajorizes u (v ∘ e) ↔ ZModMajorizes u v := by
  rw [zmodMajorizes_decSort_iff, zmodMajorizes_decSort_iff, decSort_toFin_comp_equiv]
  simp only [Function.comp_apply, Equiv.sum_comp e v]

/-- The Ky Fan sum `Φ_{r,s}(b)`: the sum of the `s` largest cyclic window sums `S_k(b)`. -/
noncomputable def kyFanSum {m : ℕ} [NeZero m] (r s : ℕ) (b : ZMod m → ℝ) : ℝ :=
  TauCeti.prefixSum s (TauCeti.decSort (toFin (cyclicWindowSum r b)))

theorem kyFanSum_def {m : ℕ} [NeZero m] (r s : ℕ) (b : ZMod m → ℝ) :
    kyFanSum r s b = TauCeti.prefixSum s (TauCeti.decSort (toFin (cyclicWindowSum r b))) := by
  rw [kyFanSum]

@[simp, grind =]
theorem kyFanSum_zero {m : ℕ} [NeZero m] (r : ℕ) (b : ZMod m → ℝ) :
    kyFanSum r 0 b = 0 := by
  rw [kyFanSum_def, TauCeti.prefixSum_zero]

/-- The full Ky Fan sum `Φ_{r,m}(b)` equals `r * ∑ t, b t`. -/
theorem kyFanSum_self {m : ℕ} [NeZero m] (r : ℕ) (b : ZMod m → ℝ) :
    kyFanSum r m b = (r : ℝ) * ∑ t : ZMod m, b t := by
  rw [kyFanSum_def, TauCeti.prefixSum_of_le le_rfl, TauCeti.sum_decSort, sum_toFin,
    sum_cyclicWindowSum]

/-- The sum of `S_k(b)` over any subset `B` is at most `Φ_{r, |B|}(b)`. -/
theorem sum_subset_cyclicWindowSum_le_kyFanSum {m : ℕ} [NeZero m] (r : ℕ) (b : ZMod m → ℝ)
    (B : Finset (ZMod m)) :
    ∑ k ∈ B, cyclicWindowSum r b k ≤ kyFanSum r B.card b := by
  let e : ZMod m ≃ Fin m := (ZMod.finEquiv m).symm.toEquiv
  let S : Finset (Fin m) := B.map e.toEmbedding
  have hsum : ∑ k ∈ B, cyclicWindowSum r b k = ∑ i ∈ S, toFin (cyclicWindowSum r b) i := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [e, toFin_apply]
  rw [hsum, kyFanSum_def, show B.card = S.card by simp [S]]
  exact TauCeti.sum_le_prefixSum_decSort (toFin (cyclicWindowSum r b)) S

/-- For `s ≤ m`, some `s`-element subset `B` attains `Φ_{r,s}(b)`. -/
theorem exists_finset_card_eq_sum_cyclicWindowSum_eq_kyFanSum {m : ℕ} [NeZero m]
    (r : ℕ) {s : ℕ} (hs : s ≤ m) (b : ZMod m → ℝ) :
    ∃ B : Finset (ZMod m), B.card = s ∧ ∑ k ∈ B, cyclicWindowSum r b k = kyFanSum r s b := by
  let x : Fin m → ℝ := toFin (cyclicWindowSum r b)
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc x
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < s
  have hAcard : A.card = s := by
    have hbij : A = Finset.univ.map (Fin.castLEEmb hs) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  let S : Finset (Fin m) := A.map σ.toEmbedding
  let B : Finset (ZMod m) := S.map (ZMod.finEquiv m).toEquiv.toEmbedding
  refine ⟨B, by simp [B, S, hAcard], ?_⟩
  have hsum : ∑ k ∈ B, cyclicWindowSum r b k = ∑ i ∈ A, TauCeti.decSort x i := by
    rw [Finset.sum_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [σ, x, TauCeti.decSort_eq_comp_sortDesc, toFin_apply]
  rw [hsum, kyFanSum_def, TauCeti.prefixSum_def]

end MajorizationAndKyFan

/-! ### 5. Circular convolution, indicator functions, windows, arcs, and coverage -/

section ConvolutionAndCoverage

/-- Circular convolution `(f * h)(t) = ∑_{u ∈ ZMod m} f u * h (t - u)`. -/
def circConv {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f h : ZMod m → R) (t : ZMod m) : R :=
  ∑ u : ZMod m, f u * h (t - u)

theorem circConv_def {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f h : ZMod m → R) :
    circConv f h = fun t ↦ ∑ u : ZMod m, f u * h (t - u) :=
  rfl

@[simp, grind =]
theorem circConv_apply {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f h : ZMod m → R)
    (t : ZMod m) :
    circConv f h t = ∑ u : ZMod m, f u * h (t - u) :=
  rfl

/-- Circular convolution is commutative. -/
theorem circConv_comm {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f h : ZMod m → R) :
    circConv f h = circConv h f := by
  ext t
  rw [circConv_apply, circConv_apply]
  rw [← Equiv.sum_comp (Equiv.subLeft t) (fun u ↦ f u * h (t - u))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [Equiv.subLeft_apply, mul_comm]

/-- Circular convolution is additive in the left argument. -/
theorem circConv_add_left {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f₁ f₂ h : ZMod m → R) :
    circConv (f₁ + f₂) h = circConv f₁ h + circConv f₂ h := by
  ext t
  simp [circConv_apply, add_mul, Finset.sum_add_distrib]

/-- Circular convolution is additive in the right argument. -/
theorem circConv_add_right {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f h₁ h₂ : ZMod m → R) :
    circConv f (h₁ + h₂) = circConv f h₁ + circConv f h₂ := by
  ext t
  simp [circConv_apply, mul_add, Finset.sum_add_distrib]

/-- Circular convolution is homogeneous in the left argument. -/
theorem circConv_smul_left {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (c : R)
    (f h : ZMod m → R) :
    circConv (c • f) h = c • circConv f h := by
  ext t
  simp [circConv_apply, mul_assoc, Finset.mul_sum]

/-- Circular convolution is homogeneous in the right argument. -/
theorem circConv_smul_right {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (c : R)
    (f h : ZMod m → R) :
    circConv f (c • h) = c • circConv f h := by
  rw [circConv_comm, circConv_smul_left, circConv_comm]

@[simp, grind =]
theorem circConv_zero_left {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (h : ZMod m → R) :
    circConv 0 h = 0 := by
  ext t
  simp [circConv_apply]

@[simp, grind =]
theorem circConv_zero_right {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f : ZMod m → R) :
    circConv f 0 = 0 := by
  ext t
  simp [circConv_apply]

/-- Circular convolution commutes with coercion from `ℤ` to any `CommRing R`. -/
theorem circConv_int_cast {m : ℕ} [NeZero m] {R : Type*} [CommRing R] (f h : ZMod m → ℤ)
    (t : ZMod m) :
    ((circConv f h t : ℤ) : R) = circConv (fun u ↦ (f u : R)) (fun u ↦ (h u : R)) t := by
  simp [circConv_apply]

/-- Indicator function `1_S` of a `Finset α` taking values `1` on `S` and `0` outside `S`. -/
def setInd {α R : Type*} [DecidableEq α] [Zero R] [One R] (S : Finset α) (x : α) : R :=
  if x ∈ S then 1 else 0

theorem setInd_def {α R : Type*} [DecidableEq α] [Zero R] [One R] (S : Finset α) :
    (setInd S : α → R) = fun x ↦ if x ∈ S then 1 else 0 :=
  rfl

@[simp, grind =]
theorem setInd_apply {α R : Type*} [DecidableEq α] [Zero R] [One R] (S : Finset α) (x : α) :
    (setInd S x : R) = if x ∈ S then 1 else 0 :=
  rfl

/-- `setInd` commutes with coercion from `ℤ`. -/
theorem setInd_cast {α R : Type*} [DecidableEq α] [AddGroupWithOne R] (S : Finset α) (x : α) :
    ((setInd S x : ℤ) : R) = setInd S x := by
  by_cases hx : x ∈ S <;> simp [setInd_apply, hx]

/-- Summing `setInd S` over a finite domain gives the cardinality of `S`. -/
theorem sum_setInd {α R : Type*} [DecidableEq α] [Fintype α] [AddCommMonoidWithOne R]
    (S : Finset α) :
    ∑ x : α, (setInd S x : R) = (S.card : R) := by
  simp [setInd_apply]

/-- The backward window `V_t = {t, t - 1, ..., t - (r - 1)}` in `ZMod m`. -/
def windowSet {m : ℕ} (r : ℕ) (t : ZMod m) : Finset (ZMod m) :=
  (Finset.range r).image (fun j : ℕ ↦ t - (j : ZMod m))

theorem windowSet_def {m : ℕ} (r : ℕ) (t : ZMod m) :
    windowSet r t = (Finset.range r).image (fun j : ℕ ↦ t - (j : ZMod m)) := by
  rw [windowSet]

@[simp, grind =]
theorem mem_windowSet_iff {m : ℕ} (r : ℕ) (t x : ZMod m) :
    x ∈ windowSet r t ↔ ∃ j < r, x = t - (j : ZMod m) := by
  rw [windowSet_def, Finset.mem_image]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, Finset.mem_range.mp hj, hx.symm⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, Finset.mem_range.mpr hj, hx.symm⟩⟩

/-- A window `windowSet r t` has cardinality `r` whenever `r ≤ m`. -/
theorem card_windowSet_of_le {m : ℕ} {r : ℕ} (hr : r ≤ m) (t : ZMod m) :
    (windowSet r t).card = r := by
  rw [windowSet_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < r := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' : j < r := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  have hcast : (i : ZMod m) = (j : ZMod m) := sub_right_inj.mp hij
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hi'.trans_le hr),
    Nat.mod_eq_of_lt (hj'.trans_le hr)] at hcast
  exact hcast

/-- The forward circular arc `{σ, σ + 1, ..., σ + (s - 1)}` in `ZMod m`. -/
def circularArc {m : ℕ} (s : ℕ) (σ : ZMod m) : Finset (ZMod m) :=
  (Finset.range s).image (fun j : ℕ ↦ σ + (j : ZMod m))

theorem circularArc_def {m : ℕ} (s : ℕ) (σ : ZMod m) :
    circularArc s σ = (Finset.range s).image (fun j : ℕ ↦ σ + (j : ZMod m)) := by
  rw [circularArc]

@[simp, grind =]
theorem mem_circularArc_iff {m : ℕ} (s : ℕ) (σ x : ZMod m) :
    x ∈ circularArc s σ ↔ ∃ j < s, x = σ + (j : ZMod m) := by
  rw [circularArc_def, Finset.mem_image]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, Finset.mem_range.mp hj, hx.symm⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, Finset.mem_range.mpr hj, hx.symm⟩⟩

/-- A circular arc `circularArc s σ` has cardinality `s` whenever `s ≤ m`. -/
theorem card_circularArc_of_le {m : ℕ} {s : ℕ} (hs : s ≤ m) (σ : ZMod m) :
    (circularArc s σ).card = s := by
  rw [circularArc_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < s := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' : j < s := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  have hcast : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hi'.trans_le hs),
    Nat.mod_eq_of_lt (hj'.trans_le hs)] at hcast
  exact hcast

/-- `I : Finset (ZMod m)` is an `s`-arc if it has cardinality `s` and equals `circularArc s σ` for
some `σ : ZMod m`. -/
def IsCircularArc {m : ℕ} (s : ℕ) (I : Finset (ZMod m)) : Prop :=
  I.card = s ∧ ∃ σ : ZMod m, I = circularArc s σ

theorem isCircularArc_def {m : ℕ} (s : ℕ) (I : Finset (ZMod m)) :
    IsCircularArc s I ↔ I.card = s ∧ ∃ σ : ZMod m, I = circularArc s σ := by
  rw [IsCircularArc]

@[simp, grind =]
theorem isCircularArc_iff {m : ℕ} (s : ℕ) (I : Finset (ZMod m)) :
    IsCircularArc s I ↔ I.card = s ∧ ∃ σ : ZMod m, I = circularArc s σ :=
  isCircularArc_def s I

/-- Every `circularArc s σ` with `s ≤ m` satisfies `IsCircularArc s`. -/
theorem isCircularArc_circularArc {m : ℕ} {s : ℕ} (hs : s ≤ m) (σ : ZMod m) :
    IsCircularArc s (circularArc s σ) :=
  (isCircularArc_def s (circularArc s σ)).mpr ⟨card_circularArc_of_le hs σ, σ, rfl⟩

/-- The coverage `c_B(t) = |B ∩ V_t|` of a subset `B ⊆ ZMod m`. -/
def coverage {m : ℕ} (r : ℕ) (B : Finset (ZMod m)) (t : ZMod m) : ℤ :=
  ((B ∩ windowSet r t).card : ℤ)

theorem coverage_def {m : ℕ} (r : ℕ) (B : Finset (ZMod m)) (t : ZMod m) :
    coverage r B t = ((B ∩ windowSet r t).card : ℤ) := by
  rw [coverage]

/-- The coverage `c_B` equals the circular convolution `1_B * 1_{0, ..., r - 1}`. -/
theorem coverage_eq_circConv {m : ℕ} [NeZero m] (r : ℕ) (B : Finset (ZMod m)) (t : ZMod m) :
    coverage r B t = circConv (setInd B) (setInd (circularArc r 0)) t := by
  have hmem : ∀ u : ZMod m, u ∈ windowSet r t ↔ t - u ∈ circularArc r 0 := fun u ↦ by
    rw [mem_windowSet_iff, mem_circularArc_iff]
    exact ⟨fun ⟨j, hj, hu⟩ ↦ ⟨j, hj, by rw [zero_add, hu, sub_sub_cancel]⟩,
      fun ⟨j, hj, htu⟩ ↦ ⟨j, hj, by rw [zero_add] at htu; rw [← htu, sub_sub_cancel]⟩⟩
  rw [coverage_def, circConv_apply, ← sum_setInd (R := ℤ) (B ∩ windowSet r t)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huB : u ∈ B <;> by_cases huW : u ∈ windowSet r t
  · simp [setInd_apply, huB, huW, (hmem u).mp huW]
  · simp [setInd_apply, huB, huW, (hmem u).not.mp huW]
  · simp [setInd_apply, huB, huW]
  · simp [setInd_apply, huB, huW]

/-- For `r ≤ m`, `∑_{k ∈ B} S_k(b) = ∑_t c_B(t) b_t`. -/
theorem sum_cyclicWindowSum_eq_sum_coverage {m : ℕ} [NeZero m] {r : ℕ} (hr : r ≤ m)
    (B : Finset (ZMod m)) (b : ZMod m → ℝ) :
    ∑ k ∈ B, cyclicWindowSum r b k = ∑ t : ZMod m, (coverage r B t : ℝ) * b t := by
  simp_rw [cyclicWindowSum_apply]
  have hsplit (k : ZMod m) (j : ℕ) :
      b (k + (j : ZMod m)) = ∑ t : ZMod m, if k + (j : ZMod m) = t then b t else 0 := by
    simp
  calc
    ∑ k ∈ B, ∑ j ∈ Finset.range r, b (k + (j : ZMod m))
        = ∑ k ∈ B, ∑ j ∈ Finset.range r, ∑ t : ZMod m,
            if k + (j : ZMod m) = t then b t else 0 :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit k j
    _ = ∑ k ∈ B, ∑ t : ZMod m, ∑ j ∈ Finset.range r,
          if k + (j : ZMod m) = t then b t else 0 :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ t : ZMod m, ∑ k ∈ B, ∑ j ∈ Finset.range r,
          if k + (j : ZMod m) = t then b t else 0 :=
          Finset.sum_comm
    _ = ∑ t : ZMod m, (coverage r B t : ℝ) * b t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hcard (k : ZMod m) :
              (∑ j ∈ Finset.range r, if k + (j : ZMod m) = t then (1 : ℝ) else 0) =
                if k ∈ windowSet r t then 1 else 0 := by
            rw [Finset.sum_boole]
            by_cases hk : k ∈ windowSet r t
            · obtain ⟨j₀, hj₀, rfl⟩ := (mem_windowSet_iff r t k).mp hk
              have hfilt :
                  (Finset.range r).filter (fun j : ℕ ↦ t - (j₀ : ZMod m) + (j : ZMod m) = t) =
                    {j₀} := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
                refine ⟨fun ⟨hj, heq⟩ ↦ ?_, fun hj ↦ ⟨hj ▸ hj₀, by rw [hj]; ring⟩⟩
                have hcast : (j : ZMod m) = (j₀ : ZMod m) := by
                  calc
                    (j : ZMod m) = t - (t - (j₀ : ZMod m)) := (eq_sub_of_add_eq' heq)
                    _ = (j₀ : ZMod m) := sub_sub_cancel t _
                rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hj.trans_le hr),
                  Nat.mod_eq_of_lt (hj₀.trans_le hr)] at hcast
                exact hcast
              simp [hfilt, hk]
            · have hfilt : (Finset.range r).filter (fun j : ℕ ↦ k + (j : ZMod m) = t) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro j hj heq
                exact hk ((mem_windowSet_iff r t k).mpr
                  ⟨j, Finset.mem_range.mp hj, eq_sub_of_add_eq heq⟩)
              simp [hfilt, hk]
          have hinner : ∀ k : ZMod m,
              (∑ j ∈ Finset.range r, if k + (j : ZMod m) = t then b t else 0) =
                (if k ∈ windowSet r t then (1 : ℝ) else 0) * b t := fun k ↦ by
            rw [← hcard k, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
          simp_rw [hinner, ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
            coverage_def, Int.cast_natCast]

end ConvolutionAndCoverage

/-! ### 6. Circular Lipschitz-1 sequences, steep trapezoids, and superlevel sets -/

section SteepTrapezoidsAndSuperlevels

/-- A sequence `v : ZMod m → ℤ` is circular Lipschitz-1 if `|v (t + 1) - v t| ≤ 1` for all `t`. -/
def IsCircularLipOne {m : ℕ} (v : ZMod m → ℤ) : Prop :=
  ∀ t : ZMod m, |v (t + 1) - v t| ≤ 1

theorem isCircularLipOne_def {m : ℕ} (v : ZMod m → ℤ) :
    IsCircularLipOne v ↔ ∀ t : ZMod m, |v (t + 1) - v t| ≤ 1 := by
  rw [IsCircularLipOne]

@[simp, grind =]
theorem isCircularLipOne_iff {m : ℕ} (v : ZMod m → ℤ) :
    IsCircularLipOne v ↔ ∀ t : ZMod m, |v (t + 1) - v t| ≤ 1 :=
  isCircularLipOne_def v

/-- The canonical steep circular `[μ, M]`-trapezoid with top plateau of length `H` starting at
`0 : ZMod m`, unit-slope descent, bottom plateau, and unit-slope ascent. -/
def stdSteepTrapezoid (m : ℕ) (μ M : ℤ) (H : ℕ) (t : ZMod m) : ℤ :=
  if t.val < H then M
  else if t.val < H + ((M - μ).toNat - 1) then M - ((t.val - H + 1 : ℕ) : ℤ)
  else if t.val + ((M - μ).toNat - 1) < m then μ
  else M - ((m - t.val : ℕ) : ℤ)

theorem stdSteepTrapezoid_def (m : ℕ) (μ M : ℤ) (H : ℕ) (t : ZMod m) :
    stdSteepTrapezoid m μ M H t =
      if t.val < H then M
      else if t.val < H + ((M - μ).toNat - 1) then M - ((t.val - H + 1 : ℕ) : ℤ)
      else if t.val + ((M - μ).toNat - 1) < m then μ
      else M - ((m - t.val : ℕ) : ℤ) := by
  rw [stdSteepTrapezoid]

/-- `τ : ZMod m → ℤ` is a steep circular `[μ, M]`-trapezoid if `μ < M` and there exist plateau
lengths `H, L ≥ 1` with `H + L + 2 * ((M - μ).toNat - 1) = m` such that `τ` equals
`stdSteepTrapezoid m μ M H` up to rotation and reversal. -/
def IsSteepTrapezoid {m : ℕ} (μ M : ℤ) (τ : ZMod m → ℤ) : Prop :=
  μ < M ∧ ∃ H L : ℕ, 1 ≤ H ∧ 1 ≤ L ∧ H + L + 2 * ((M - μ).toNat - 1) = m ∧
    ∃ (shift : ZMod m) (rev : Bool),
      ∀ t, τ t = stdSteepTrapezoid m μ M H (if rev then -t + shift else t + shift)

theorem isSteepTrapezoid_def {m : ℕ} (μ M : ℤ) (τ : ZMod m → ℤ) :
    IsSteepTrapezoid μ M τ ↔
      μ < M ∧ ∃ H L : ℕ, 1 ≤ H ∧ 1 ≤ L ∧ H + L + 2 * ((M - μ).toNat - 1) = m ∧
        ∃ (shift : ZMod m) (rev : Bool),
          ∀ t, τ t = stdSteepTrapezoid m μ M H (if rev then -t + shift else t + shift) := by
  rw [IsSteepTrapezoid]

@[simp, grind =]
theorem isSteepTrapezoid_iff {m : ℕ} (μ M : ℤ) (τ : ZMod m → ℤ) :
    IsSteepTrapezoid μ M τ ↔
      μ < M ∧ ∃ H L : ℕ, 1 ≤ H ∧ 1 ≤ L ∧ H + L + 2 * ((M - μ).toNat - 1) = m ∧
        ∃ (shift : ZMod m) (rev : Bool),
          ∀ t, τ t = stdSteepTrapezoid m μ M H (if rev then -t + shift else t + shift) :=
  isSteepTrapezoid_def μ M τ

/-- `stdSteepTrapezoid m μ M H` is a steep circular `[μ, M]`-trapezoid whenever `μ < M`, `1 ≤ H`,
`1 ≤ L`, and `H + L + 2 * ((M - μ).toNat - 1) = m`. -/
theorem isSteepTrapezoid_stdSteepTrapezoid {m : ℕ} {μ M : ℤ} {H L : ℕ}
    (hμM : μ < M) (hH : 1 ≤ H) (hL : 1 ≤ L) (hm : H + L + 2 * ((M - μ).toNat - 1) = m) :
    IsSteepTrapezoid μ M (stdSteepTrapezoid m μ M H) := by
  rw [isSteepTrapezoid_def]
  exact ⟨hμM, H, L, hH, hL, hm, 0, false, fun t ↦ by simp⟩

/-- The `j`-th superlevel cardinality `n_j(v) = #{t : ZMod m | μ + j ≤ v t}`. -/
def superlevelCard {m : ℕ} [NeZero m] (μ : ℤ) (v : ZMod m → ℤ) (j : ℕ) : ℕ :=
  #{t : ZMod m | μ + (j : ℤ) ≤ v t}

theorem superlevelCard_def {m : ℕ} [NeZero m] (μ : ℤ) (v : ZMod m → ℤ) (j : ℕ) :
    superlevelCard μ v j = #{t : ZMod m | μ + (j : ℤ) ≤ v t} := by
  rw [superlevelCard]

/-- The superlevel vector `(n_1(v), ..., n_Δ(v)) : Fin Δ → ℝ` relative to baseline `μ`. -/
def superlevelVec {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ) (v : ZMod m → ℤ) : Fin Δ → ℝ :=
  fun j ↦ (superlevelCard μ v (j.val + 1) : ℝ)

theorem superlevelVec_def {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ) (v : ZMod m → ℤ) :
    superlevelVec μ Δ v = fun j ↦ (superlevelCard μ v (j.val + 1) : ℝ) :=
  rfl

@[simp, grind =]
theorem superlevelVec_apply {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ) (v : ZMod m → ℤ) (j : Fin Δ) :
    superlevelVec μ Δ v j = (superlevelCard μ v (j.val + 1) : ℝ) :=
  rfl

/-- `superlevelCard μ v` is antitone (nonincreasing) in the level `j`. -/
theorem superlevelCard_antitone {m : ℕ} [NeZero m] (μ : ℤ) (v : ZMod m → ℤ) :
    Antitone (superlevelCard μ v) := by
  intro j₁ j₂ hj
  rw [superlevelCard_def, superlevelCard_def]
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  linarith [Int.ofNat_le.mpr hj]

/-- `superlevelVec μ Δ v` is antitone (nonincreasing) in its coordinate `j : Fin Δ`. -/
theorem superlevelVec_antitone {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ) (v : ZMod m → ℤ) :
    Antitone (superlevelVec μ Δ v) := fun _ _ hj ↦ by
  rw [superlevelVec_apply, superlevelVec_apply, Nat.cast_le]
  exact superlevelCard_antitone μ v (Nat.add_le_add_right hj 1)

/-- Every coordinate of `superlevelVec μ Δ v` is at most `m = Fintype.card (ZMod m)`. -/
theorem superlevelVec_le_card {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ) (v : ZMod m → ℤ)
    (j : Fin Δ) :
    superlevelVec μ Δ v j ≤ (m : ℝ) := by
  rw [superlevelVec_apply, superlevelCard_def, Nat.cast_le]
  calc
    #{t : ZMod m | μ + ((j.val + 1 : ℕ) : ℤ) ≤ v t}
        ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_le_univ _
    _ = m := ZMod.card m

/-- Superlevel cardinality at baseline `0`: `superlevelCard 0 v j = #{t | (j : ℤ) ≤ v t}`. -/
theorem superlevelCard_zero_add {m : ℕ} [NeZero m] (v : ZMod m → ℤ) (j : ℕ) :
    superlevelCard 0 v j = #{t : ZMod m | (j : ℤ) ≤ v t} := by
  rw [superlevelCard_def]
  simp_rw [zero_add]

/-- Shifting the level `j` by `a` in `superlevelCard` shifts the baseline `μ` by `a`. -/
theorem superlevelCard_add {m : ℕ} [NeZero m] (μ : ℤ) (v : ZMod m → ℤ) (a b : ℕ) :
    superlevelCard μ v (a + b) = superlevelCard (μ + (a : ℤ)) v b := by
  rw [superlevelCard_def, superlevelCard_def]
  congr 1
  ext t
  simp [add_assoc]

/-- Reindexing `v` by an equivalence of `ZMod m` preserves superlevel cardinalities. -/
@[simp, grind =]
theorem superlevelCard_comp_equiv {m : ℕ} [NeZero m] (μ : ℤ) (v : ZMod m → ℤ)
    (e : ZMod m ≃ ZMod m) (j : ℕ) :
    superlevelCard μ (v ∘ e) j = superlevelCard μ v j := by
  rw [superlevelCard_def, superlevelCard_def]
  exact Finset.card_equiv e fun t ↦ by simp

/-- Reindexing `v` by an equivalence of `ZMod m` preserves `superlevelVec`. -/
@[simp, grind =]
theorem superlevelVec_comp_equiv {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ) (v : ZMod m → ℤ)
    (e : ZMod m ≃ ZMod m) :
    superlevelVec μ Δ (v ∘ e) = superlevelVec μ Δ v := by
  ext j
  simp [superlevelVec_apply]

/-- Decomposition of `superlevelCard μ v j` into `superlevelCard μ v (j + 1)` and the level set
`{t | v t = μ + j}`. -/
theorem superlevelCard_eq_succ_add {m : ℕ} [NeZero m] (μ : ℤ) (v : ZMod m → ℤ) (j : ℕ) :
    superlevelCard μ v j =
      superlevelCard μ v (j + 1) + #{t : ZMod m | v t = μ + (j : ℤ)} := by
  rw [superlevelCard_def, superlevelCard_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro t _ h1 h2
    omega

end SteepTrapezoidsAndSuperlevels

/-! ### 7. Non-vacuity witnesses -/

section Witnesses

/-- Concrete witness for `greedyPerm` on `Fin 5`: `[0, 1, 2, 3, 4] ↦ [0, 2, 4, 3, 1]`. -/
theorem greedyPerm_fin5_eq : ∀ i : Fin 5, greedyPerm 5 i = ![0, 2, 4, 3, 1] i := by
  intro i
  fin_cases i <;> decide

/-- Positive intended-domain witness for `IsSteepTrapezoid` on `ZMod 6` with `μ = 0`, `M = 2`. -/
theorem exists_isSteepTrapezoid_zmod6 :
    ∃ τ : ZMod 6 → ℤ,
      IsSteepTrapezoid 0 2 τ ∧ IsCircularLipOne τ ∧
        (∀ t : ZMod 6, 0 ≤ τ t ∧ τ t ≤ 2) ∧ ∑ t : ZMod 6, τ t = 6 := by
  refine ⟨stdSteepTrapezoid 6 0 2 2,
    isSteepTrapezoid_stdSteepTrapezoid (H := 2) (L := 2)
      (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [isCircularLipOne_def]
    intro t
    fin_cases t <;> decide
  · intro t
    fin_cases t <;> decide
  · decide

/-- Negative intended-domain witness on `ZMod 6`: the constant sequence `1` is Lipschitz-1 with
values in `[0, 2]` and sum `6`, yet is not a steep `[0, 2]`-trapezoid. -/
theorem exists_not_isSteepTrapezoid_zmod6 :
    ∃ v : ZMod 6 → ℤ,
      IsCircularLipOne v ∧ (∀ t : ZMod 6, 0 ≤ v t ∧ v t ≤ 2) ∧
        ∑ t : ZMod 6, v t = 6 ∧ ¬ IsSteepTrapezoid 0 2 v := by
  refine ⟨fun _ ↦ 1, fun t ↦ by simp, fun _ ↦ by simp, by decide, fun h ↦ ?_⟩
  rw [isSteepTrapezoid_def] at h
  obtain ⟨_, H, L, hH, _, _, shift, rev, hτ⟩ := h
  have hval := hτ (if rev then shift else -shift)
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel] at hval
    rw [stdSteepTrapezoid_def] at hval
    simp only [ZMod.val_zero] at hval
    split_ifs at hval <;> omega
  · simp only [↓reduceIte, neg_add_cancel] at hval
    rw [stdSteepTrapezoid_def] at hval
    simp only [ZMod.val_zero] at hval
    split_ifs at hval <;> omega

end Witnesses

end CyclicProduct
