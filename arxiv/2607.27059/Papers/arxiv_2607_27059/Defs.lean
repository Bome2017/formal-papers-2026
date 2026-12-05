module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.MinimalAddComplement.BrauerBound
public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Defs
public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Dilation
public import Mathlib.Data.Nat.Nth

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Definitions and Section 2 Brauer Lemma for INEP S-Difference Sets

This module defines eventual periodicity on `Set ℤ` and `Set ℕ`, minimal additive complements for
subsets of `ℕ`, `S`-difference sets, and infinite, not eventually periodic (INEP) `S`-difference
sets inside `namespace Papers.arxiv_2607_27059`, together with consecutive-element
characterizations, an unbounded arithmetic-progression aperiodicity criterion, and the `ℤ`-valued
specialization of Brauer's positive linear combination lemma.

## Main declarations

- `Papers.arxiv_2607_27059.IsEventuallyPeriodicWithZ`,
  `Papers.arxiv_2607_27059.IsEventuallyPeriodicSetZ`: eventual periodicity on `Set ℤ`.
- `Papers.arxiv_2607_27059.IsEventuallyPeriodicWith`,
  `Papers.arxiv_2607_27059.IsEventuallyPeriodicSet`,
  `Papers.arxiv_2607_27059.isEventuallyPeriodicWith_iff_int`,
  `Papers.arxiv_2607_27059.isEventuallyPeriodicSet_iff_int`,
  `Papers.arxiv_2607_27059.isEventuallyPeriodicSet_image_mul_iff`:
  eventual periodicity on `Set ℕ`, integer-cast bridge, and dilation invariance.
- `Papers.arxiv_2607_27059.HasMinimalAddComplement`: existence of a minimal additive
  complement in `ℤ`.
- `Papers.arxiv_2607_27059.IsDiffSet`, `Papers.arxiv_2607_27059.IsInepDiffSet`,
  `Papers.arxiv_2607_27059.nth_lt_nth_succ`, `Papers.arxiv_2607_27059.nth_succ_intCast_sub`,
  `Papers.arxiv_2607_27059.nth_pair_consecutive`,
  `Papers.arxiv_2607_27059.consecutive_eq_nth_pair`,
  `Papers.arxiv_2607_27059.isDiffSet_iff_consecutive`,
  `Papers.arxiv_2607_27059.not_isEventuallyPeriodicSet_of_unbounded_ap_and_larger_gap`,
  `Papers.arxiv_2607_27059.isInepDiffSet_of_unbounded_ap`:
  `S`-difference sets, INEP `S`-difference sets, consecutive-element characterization, and
  unbounded arithmetic-progression aperiodicity criterion.
- `Papers.arxiv_2607_27059.exists_pos_linear_combination_int_of_gt_brauerPosBound`:
  `ℤ`-valued specialization of Brauer's positive linear combination lemma.

## Source correspondence

Corresponds to Section 1 definitions and Section 2 Lemma `\label{lem1}` of `arXiv:2607.27059v1`:

- Section 1 (eventual periodicity): `IsEventuallyPeriodicWithZ`, `IsEventuallyPeriodicSetZ`,
  `IsEventuallyPeriodicWith`, `IsEventuallyPeriodicSet`.
- Section 1 (`S`-difference sets and INEP `S`-difference sets): `IsDiffSet`, `IsInepDiffSet`,
  `HasMinimalAddComplement`.
- `\label{lem1}` (Brauer's positive linear combination lemma):
  `exists_pos_linear_combination_int_of_gt_brauerPosBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Set
export PaperLib.MinimalAddComplement (IsAddComplement IsMinimalAddComplement)
end Set

namespace Papers.arxiv_2607_27059

/-! ### 1. Eventual periodicity on `Set ℤ` and `Set ℕ` -/

/-- A subset `X : Set ℤ` is eventually periodic with positive integer period `T` if `x + T ∈ X`
for all sufficiently large `x ∈ X`. -/
def IsEventuallyPeriodicWithZ (T : ℕ) (X : Set ℤ) : Prop :=
  0 < T ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + (T : ℤ) ∈ X

/-- Definitional unfolding of `IsEventuallyPeriodicWithZ`. -/
theorem isEventuallyPeriodicWithZ_def (T : ℕ) (X : Set ℤ) :
    IsEventuallyPeriodicWithZ T X =
      (0 < T ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + (T : ℤ) ∈ X) := rfl

/-- Characterization of `IsEventuallyPeriodicWithZ`. -/
@[simp, grind =]
theorem isEventuallyPeriodicWithZ_iff {T : ℕ} {X : Set ℤ} :
    IsEventuallyPeriodicWithZ T X ↔
      0 < T ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + (T : ℤ) ∈ X := Iff.rfl

/-- A subset `X : Set ℤ` is eventually periodic if it is eventually periodic with some positive
integer period `T`. -/
def IsEventuallyPeriodicSetZ (X : Set ℤ) : Prop :=
  ∃ T : ℕ, IsEventuallyPeriodicWithZ T X

/-- Definitional unfolding of `IsEventuallyPeriodicSetZ`. -/
theorem isEventuallyPeriodicSetZ_def (X : Set ℤ) :
    IsEventuallyPeriodicSetZ X = ∃ T : ℕ, IsEventuallyPeriodicWithZ T X := rfl

/-- Characterization of `IsEventuallyPeriodicSetZ`. -/
@[simp, grind =]
theorem isEventuallyPeriodicSetZ_iff {X : Set ℤ} :
    IsEventuallyPeriodicSetZ X ↔
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℤ, ∀ x ∈ X, N ≤ x → x + (T : ℤ) ∈ X := Iff.rfl

/-- A subset `W : Set ℕ` is eventually periodic with positive period `T` if `w + T ∈ W` for all
sufficiently large `w ∈ W`. -/
def IsEventuallyPeriodicWith (T : ℕ) (W : Set ℕ) : Prop :=
  0 < T ∧ ∃ N : ℕ, ∀ w ∈ W, N ≤ w → w + T ∈ W

/-- Definitional unfolding of `IsEventuallyPeriodicWith`. -/
theorem isEventuallyPeriodicWith_def (T : ℕ) (W : Set ℕ) :
    IsEventuallyPeriodicWith T W = (0 < T ∧ ∃ N : ℕ, ∀ w ∈ W, N ≤ w → w + T ∈ W) := rfl

/-- Characterization of `IsEventuallyPeriodicWith`. -/
@[simp, grind =]
theorem isEventuallyPeriodicWith_iff {T : ℕ} {W : Set ℕ} :
    IsEventuallyPeriodicWith T W ↔ 0 < T ∧ ∃ N : ℕ, ∀ w ∈ W, N ≤ w → w + T ∈ W := Iff.rfl

/-- A subset `W : Set ℕ` is eventually periodic if it is eventually periodic with some positive
period `T`. -/
def IsEventuallyPeriodicSet (W : Set ℕ) : Prop :=
  ∃ T : ℕ, IsEventuallyPeriodicWith T W

/-- Definitional unfolding of `IsEventuallyPeriodicSet`. -/
theorem isEventuallyPeriodicSet_def (W : Set ℕ) :
    IsEventuallyPeriodicSet W = ∃ T : ℕ, IsEventuallyPeriodicWith T W := rfl

/-- Characterization of `IsEventuallyPeriodicSet`. -/
@[simp, grind =]
theorem isEventuallyPeriodicSet_iff {W : Set ℕ} :
    IsEventuallyPeriodicSet W ↔ ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, ∀ w ∈ W, N ≤ w → w + T ∈ W := Iff.rfl

/-- Bridge between eventual periodicity with period `T` on `Set ℕ` and on its image in `ℤ`. -/
theorem isEventuallyPeriodicWith_iff_int {T : ℕ} {W : Set ℕ} :
    IsEventuallyPeriodicWith T W ↔
      IsEventuallyPeriodicWithZ T (((↑) : ℕ → ℤ) '' W) := by
  simp only [isEventuallyPeriodicWith_iff, isEventuallyPeriodicWithZ_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN⟩
    refine ⟨(N : ℤ), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hNw
    have hNw' : N ≤ w := by exact_mod_cast hNw
    exact ⟨w + T, hN w hw hNw', by push_cast; rfl⟩
  · rintro ⟨N, hN⟩
    refine ⟨N.toNat, fun w hw hNw ↦ ?_⟩
    have hNw' : N ≤ (w : ℤ) := by omega
    obtain ⟨w', hw', hweq⟩ := hN (w : ℤ) ⟨w, hw, rfl⟩ hNw'
    have hw'_eq : w' = w + T := by exact_mod_cast hweq
    exact hw'_eq ▸ hw'

/-- Bridge between eventual periodicity of `W : Set ℕ` and of its coercion image in `ℤ`. -/
theorem isEventuallyPeriodicSet_iff_int {W : Set ℕ} :
    IsEventuallyPeriodicSet W ↔ IsEventuallyPeriodicSetZ (((↑) : ℕ → ℤ) '' W) := by
  simp only [isEventuallyPeriodicSet_def, isEventuallyPeriodicSetZ_def,
    isEventuallyPeriodicWith_iff_int]

private lemma isEventuallyPeriodicWith_add_nsmul {T : ℕ} {W : Set ℕ} {N : ℕ}
    (hper : ∀ w ∈ W, N ≤ w → w + T ∈ W) {w : ℕ} (hw : w ∈ W) (hNw : N ≤ w) (k : ℕ) :
    w + k * T ∈ W := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    have hle : N ≤ w + k * T := hNw.trans (Nat.le_add_right w (k * T))
    have hnext := hper (w + k * T) ih hle
    simpa [Nat.succ_mul, Nat.add_assoc] using hnext

/-- Dilation by `d ≥ 1` preserves and reflects eventual periodicity of subsets of `ℕ`. -/
theorem isEventuallyPeriodicSet_image_mul_iff {d : ℕ} (hd : 1 ≤ d) {W : Set ℕ} :
    IsEventuallyPeriodicSet ((d * ·) '' W) ↔ IsEventuallyPeriodicSet W := by
  simp only [isEventuallyPeriodicSet_iff]
  constructor
  · rintro ⟨T, hT, N, hN⟩
    refine ⟨T, hT, N, fun w hw hNw ↦ ?_⟩
    have hdw_mem : d * w ∈ (d * ·) '' W := ⟨w, hw, rfl⟩
    have hNdw : N ≤ d * w := hNw.trans (Nat.le_mul_of_pos_left w hd)
    have hstep : d * w + d * T ∈ (d * ·) '' W :=
      isEventuallyPeriodicWith_add_nsmul hN hdw_mem hNdw d
    obtain ⟨w', hw', hw'_eq⟩ := hstep
    dsimp only at hw'_eq
    have heq : d * w' = d * (w + T) := by rw [hw'_eq, Nat.mul_add]
    exact (Nat.mul_left_cancel hd heq) ▸ hw'
  · rintro ⟨T, hT, N, hN⟩
    refine ⟨d * T, Nat.mul_pos hd hT, d * N, ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hNw
    have hNw' : N ≤ w := Nat.le_of_mul_le_mul_left hNw hd
    refine ⟨w + T, hN w hw hNw', ?_⟩
    dsimp only
    rw [Nat.mul_add]

/-! ### 2. Minimal additive complements on `Set ℕ` -/

/-- A subset `W : Set ℕ` has a minimal additive complement if there exists `C : Set ℤ` such that
`C` is a minimal additive complement to `((↑) : ℕ → ℤ) '' W` in `ℤ`. -/
def HasMinimalAddComplement (W : Set ℕ) : Prop :=
  ∃ C : Set ℤ, C.IsMinimalAddComplement (((↑) : ℕ → ℤ) '' W)

/-- Definitional unfolding of `HasMinimalAddComplement`. -/
theorem hasMinimalAddComplement_def (W : Set ℕ) :
    HasMinimalAddComplement W =
      (∃ C : Set ℤ, C.IsMinimalAddComplement (((↑) : ℕ → ℤ) '' W)) := rfl

/-- Characterization of `HasMinimalAddComplement`. -/
@[simp, grind =]
theorem hasMinimalAddComplement_iff {W : Set ℕ} :
    HasMinimalAddComplement W ↔
      ∃ C : Set ℤ, C.IsMinimalAddComplement (((↑) : ℕ → ℤ) '' W) := Iff.rfl

/-! ### 3. `S`-difference sets, INEP `S`-difference sets, and aperiodicity criterion -/

/-- Strict monotonicity step for `Nat.nth (· ∈ W)` on an infinite set `W : Set ℕ`. -/
theorem nth_lt_nth_succ {W : Set ℕ} (hW : W.Infinite) (i : ℕ) :
    Nat.nth (· ∈ W) i < Nat.nth (· ∈ W) (i + 1) :=
  Nat.nth_strictMono hW (Nat.lt_succ_self i)

/-- Exact integer difference identity for consecutive elements of `Nat.nth (· ∈ W)`. -/
theorem nth_succ_intCast_sub {W : Set ℕ} (hW : W.Infinite) (i : ℕ) :
    (Nat.nth (· ∈ W) (i + 1) : ℤ) - (Nat.nth (· ∈ W) i : ℤ) =
      ↑(Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i) := by
  have hlt := nth_lt_nth_succ hW i
  omega

/-- An infinite subset `W : Set ℕ` is an `S`-difference set if every consecutive difference
`w_{i+1} - w_i` lies in `S` and every `s ∈ S` occurs as `w_{i+1} - w_i` infinitely often. -/
def IsDiffSet (S : Finset ℕ) (W : Set ℕ) : Prop :=
  W.Infinite ∧
    (∀ i : ℕ, Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i ∈ S) ∧
    ∀ s ∈ S, {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s}.Infinite

/-- Definitional unfolding of `IsDiffSet`. -/
theorem isDiffSet_def (S : Finset ℕ) (W : Set ℕ) :
    IsDiffSet S W =
      (W.Infinite ∧
        (∀ i : ℕ, Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i ∈ S) ∧
        ∀ s ∈ S, {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s}.Infinite) := rfl

/-- Characterization of `IsDiffSet`. -/
@[grind =]
theorem isDiffSet_iff {S : Finset ℕ} {W : Set ℕ} :
    IsDiffSet S W ↔
      W.Infinite ∧
        (∀ i : ℕ, Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i ∈ S) ∧
        ∀ s ∈ S, {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s}.Infinite := Iff.rfl

/-- `W : Set ℕ` is an INEP `S`-difference set if it is an `S`-difference set and not eventually
periodic. -/
def IsInepDiffSet (S : Finset ℕ) (W : Set ℕ) : Prop :=
  IsDiffSet S W ∧ ¬ IsEventuallyPeriodicSet W

/-- Definitional unfolding of `IsInepDiffSet`. -/
theorem isInepDiffSet_def (S : Finset ℕ) (W : Set ℕ) :
    IsInepDiffSet S W = (IsDiffSet S W ∧ ¬ IsEventuallyPeriodicSet W) := rfl

/-- Characterization of `IsInepDiffSet`. -/
@[grind =]
theorem isInepDiffSet_iff {S : Finset ℕ} {W : Set ℕ} :
    IsInepDiffSet S W ↔ IsDiffSet S W ∧ ¬ IsEventuallyPeriodicSet W := Iff.rfl

/-- Successive `Nat.nth` values of an infinite set `W : Set ℕ` are consecutive in `W`. -/
theorem nth_pair_consecutive {W : Set ℕ} (hW : W.Infinite) (i : ℕ) :
    Nat.nth (· ∈ W) i ∈ W ∧ Nat.nth (· ∈ W) (i + 1) ∈ W ∧
      Nat.nth (· ∈ W) i < Nat.nth (· ∈ W) (i + 1) ∧
      ∀ z ∈ W, Nat.nth (· ∈ W) i < z → Nat.nth (· ∈ W) (i + 1) ≤ z := by
  refine ⟨Nat.nth_mem_of_infinite hW i, Nat.nth_mem_of_infinite hW (i + 1),
    nth_lt_nth_succ hW i, fun z hz hlt ↦ ?_⟩
  exact (Nat.nth_add_one_le_iff hW hz).mpr hlt

/-- Any consecutive pair `x < y` in an infinite set `W : Set ℕ` is realized by `Nat.nth` at
`Nat.count (· ∈ W) x`. -/
theorem consecutive_eq_nth_pair {W : Set ℕ} (hW : W.Infinite) [DecidablePred (· ∈ W)]
    {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) (hxy : x < y) (hcon : ∀ z ∈ W, x < z → y ≤ z) :
    Nat.nth (· ∈ W) (Nat.count (· ∈ W) x) = x ∧
      Nat.nth (· ∈ W) (Nat.count (· ∈ W) x + 1) = y := by
  have h0 : Nat.nth (· ∈ W) (Nat.count (· ∈ W) x) = x := Nat.nth_count hx
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · exact (Nat.nth_add_one_le_iff hW hy).mpr (h0.symm ▸ hxy)
  · have hmem : Nat.nth (· ∈ W) (Nat.count (· ∈ W) x + 1) ∈ W :=
      Nat.nth_mem_of_infinite hW _
    have hlt : x < Nat.nth (· ∈ W) (Nat.count (· ∈ W) x + 1) := by
      have hsucc := nth_lt_nth_succ hW (Nat.count (· ∈ W) x)
      rwa [h0] at hsucc
    exact hcon _ hmem hlt

/-- Order-theoretic characterization of `IsDiffSet` in terms of consecutive pairs in `W`,
eliminating `Nat.nth` from membership and gap proofs. -/
theorem isDiffSet_iff_consecutive {S : Finset ℕ} {W : Set ℕ} :
    IsDiffSet S W ↔
      W.Infinite ∧
        (∀ x ∈ W, ∀ y ∈ W, x < y → (∀ z ∈ W, x < z → y ≤ z) → y - x ∈ S) ∧
        ∀ s ∈ S, ∀ N : ℕ, ∃ x ∈ W, ∃ y ∈ W,
          N ≤ x ∧ x < y ∧ (∀ z ∈ W, x < z → y ≤ z) ∧ y - x = s := by
  classical
  constructor
  · rintro ⟨hW, hmem, hinf⟩
    refine ⟨hW, fun x hx y hy hxy hcon ↦ ?_, fun s hs N ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := consecutive_eq_nth_pair hW hx hy hxy hcon
      simpa only [h0, h1] using hmem (Nat.count (· ∈ W) x)
    · have hinf_s := hinf s hs
      have hex : ∃ i, i ∈ {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s} ∧
          N ≤ i := by
        by_contra! hle
        have hsub : {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s} ⊆
            Finset.range N := fun i hi ↦ Finset.mem_range.mpr (hle i hi)
        exact hinf_s ((Finset.finite_toSet (Finset.range N)).subset hsub)
      obtain ⟨i, hi, hNi⟩ := hex
      obtain ⟨hx, hy, hxy, hcon⟩ := nth_pair_consecutive hW i
      have hNx : N ≤ Nat.nth (· ∈ W) i := hNi.trans ((Nat.nth_strictMono hW).id_le i)
      exact ⟨Nat.nth (· ∈ W) i, hx, Nat.nth (· ∈ W) (i + 1), hy, hNx, hxy, hcon, hi⟩
  · rintro ⟨hW, hgap, hocc⟩
    refine ⟨hW, fun i ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨hx, hy, hxy, hcon⟩ := nth_pair_consecutive hW i
      exact hgap _ hx _ hy hxy hcon
    · rw [Set.infinite_iff_exists_gt]
      intro M
      let N := Nat.nth (· ∈ W) M + 1
      obtain ⟨x, hx, y, hy, hNx, hxy, hcon, hdiff⟩ := hocc s hs N
      obtain ⟨h0, h1⟩ := consecutive_eq_nth_pair hW hx hy hxy hcon
      refine ⟨Nat.count (· ∈ W) x, ?_, ?_⟩
      · simpa only [Set.mem_ofPred_eq, h0, h1] using hdiff
      · have hlt : Nat.nth (· ∈ W) M < Nat.nth (· ∈ W) (Nat.count (· ∈ W) x) := by
          rw [h0]
          exact Nat.lt_of_succ_le hNx
        exact (Nat.nth_lt_nth hW).mp hlt

/-- **Aperiodicity criterion**: if `W : Set ℕ` is an `S`-difference set containing arbitrarily long
arithmetic progressions of step `s₁ > 0` arbitrarily far out, and `S` contains an element `s₂ > s₁`,
then `W` is not eventually periodic. -/
theorem not_isEventuallyPeriodicSet_of_unbounded_ap_and_larger_gap
    {S : Finset ℕ} {W : Set ℕ} (hW : IsDiffSet S W)
    {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : s₂ ∈ S) (hgap : s₁ < s₂)
    (hap : ∀ L N : ℕ, ∃ b ≥ N, ∀ t ≤ L, b + t * s₁ ∈ W) :
    ¬ IsEventuallyPeriodicSet W := by
  intro hper
  rw [isEventuallyPeriodicSet_iff] at hper
  obtain ⟨T, hT, N₀, hN₀⟩ := hper
  obtain ⟨b, hbN, hbAP⟩ := hap T N₀
  have hb_all : ∀ q : ℕ, b + q * s₁ ∈ W := by
    intro q
    let t := q % T
    let m := q / T
    have ht : t < T := Nat.mod_lt q hT
    have hbt : b + t * s₁ ∈ W := hbAP t ht.le
    have hNbt : N₀ ≤ b + t * s₁ := hbN.trans (Nat.le_add_right b (t * s₁))
    have hshift := isEventuallyPeriodicWith_add_nsmul hN₀ hbt hNbt (m * s₁)
    have hq : q = m * T + t := (Nat.div_add_mod' q T).symm
    have heq : (b + t * s₁) + (m * s₁) * T = b + q * s₁ := by
      rw [hq]
      ring
    rwa [heq] at hshift
  obtain ⟨_, _, hW_occ⟩ := isDiffSet_iff_consecutive.mp hW
  obtain ⟨x, _, y, _, _, _, hcon, _⟩ := hW_occ s₂ hs₂ b
  let q : ℕ := (x - b) / s₁ + 1
  have hmod_lt : (x - b) % s₁ < s₁ := Nat.mod_lt (x - b) hs₁
  have hdiv_add : (x - b) / s₁ * s₁ + (x - b) % s₁ = x - b := Nat.div_add_mod' (x - b) s₁
  have hbq_gt : x < b + q * s₁ := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hbq_le : b + q * s₁ ≤ x + s₁ := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hy_le : y ≤ b + q * s₁ := hcon (b + q * s₁) (hb_all q) hbq_gt
  omega

/-- Convenience corollary yielding `IsInepDiffSet S W` from `IsDiffSet S W` and the unbounded-AP
criterion. -/
theorem isInepDiffSet_of_unbounded_ap {S : Finset ℕ} {W : Set ℕ} (hW : IsDiffSet S W)
    {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : s₂ ∈ S) (hgap : s₁ < s₂)
    (hap : ∀ L N : ℕ, ∃ b ≥ N, ∀ t ≤ L, b + t * s₁ ∈ W) :
    IsInepDiffSet S W :=
  ⟨hW, not_isEventuallyPeriodicSet_of_unbounded_ap_and_larger_gap hW hs₁ hs₂ hgap hap⟩

/-! ### 4. Section 2 Brauer positive linear combination lemma -/

/-- `ℤ`-valued specialization of Brauer's positive linear combination theorem: if `S : Finset ℕ`
satisfies `2 ≤ S.card`, `∀ s ∈ S, 0 < s`, and `S.gcd id = 1`, then every integer
`m > (S.brauerPosBound : ℤ)` admits positive natural coefficients `1 ≤ x s` with
`∑ s ∈ S, (s : ℤ) * (x s : ℤ) = m`. -/
theorem exists_pos_linear_combination_int_of_gt_brauerPosBound {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) (hgcd : S.gcd id = 1)
    {m : ℤ} (hm : (S.brauerPosBound : ℤ) < m) :
    ∃ x : ℕ → ℕ, (∀ s ∈ S, 1 ≤ x s) ∧ ∑ s ∈ S, (s : ℤ) * (x s : ℤ) = m := by
  have hm_pos : 0 < m := lt_of_le_of_lt (Int.natCast_nonneg _) hm
  have hm_nat : S.brauerPosBound < m.toNat := by omega
  obtain ⟨x, hx_pos, hx_sum⟩ :=
    Finset.exists_pos_linear_combination_of_gt_brauerPosBound hcard hpos hgcd hm_nat
  refine ⟨x, fun s hs ↦ hx_pos s hs, ?_⟩
  have hcast : ((∑ s ∈ S, s * x s : ℕ) : ℤ) = (m.toNat : ℤ) := congrArg Nat.cast hx_sum
  push_cast at hcast
  omega

end Papers.arxiv_2607_27059
