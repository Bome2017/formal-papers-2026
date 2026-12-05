module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_28376.Defs

/-!
# Dyadic Base Colouring on $\mathbb{R}$ and Localization of Abelian Squares

This module constructs the dyadic base colouring $g : \mathbb{R} \to \{R, G, B\}$ of
Subsection 4.8 and proves Lemma `lem:base-col-R` under standard Lean axioms: any measurable
colouring $h$ with $d_{\mathbb{R}}(h, g) \le \varepsilon < 1/2$ can only have abelian squares
contained in $[-1, 2] \pm \varepsilon$, $[-2^i + 1, -2^{i-1} + 1] \pm \varepsilon$, or
$[2^{i-1} - 1, 2^i - 1] \pm \varepsilon$ for some $i \ge 2$.

## Main declarations

- `Papers.«arxiv-2610.28376».dyadicLeftColour`,
  `Papers.«arxiv-2610.28376».dyadicRightColour`: 3-periodic colour assignments on the dyadic
  pieces $[-2^i + 1, -2^{i-1} + 1)$ and $[2^{i-1} - 1, 2^i - 1)$ for $i \ge 1$.
- `Papers.«arxiv-2610.28376».dyadicBaseColouring`: the dyadic base colouring $g$ on $\mathbb{R}$.
- `Papers.«arxiv-2610.28376».measurable_dyadicBaseColouring`: measurability of $g$.
- `Papers.«arxiv-2610.28376».exists_subset_baseInterval_of_isAbelianSquare`: localization of
  abelian squares of $h$ close to $g$ (`lem:base-col-R`).

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.8 (`sec:extend`,
  Figure `fig:base-col-R`, Lemma `lem:base-col-R`, Equation `eq:intervals-big`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Left and right dyadic colour cycles -/

/-- Left-ray colour assignment on $[-2^i + 1, -2^{i-1} + 1)$ for $i \ge 1$:
$B$ if $i \equiv 1 \pmod 3$, $G$ if $i \equiv 2 \pmod 3$, and $R$ if $i \equiv 0 \pmod 3$. -/
def dyadicLeftColour (i : ℕ) : Colour :=
  match i % 3 with
  | 1 => .B
  | 2 => .G
  | _ => .R

theorem dyadicLeftColour_def (i : ℕ) :
    dyadicLeftColour i =
      match i % 3 with
      | 1 => .B
      | 2 => .G
      | _ => .R := by
  rfl

/-- Right-ray colour assignment on $[2^{i-1} - 1, 2^i - 1)$ for $i \ge 1$:
$R$ if $i \equiv 1 \pmod 3$, $B$ if $i \equiv 2 \pmod 3$, and $G$ if $i \equiv 0 \pmod 3$. -/
def dyadicRightColour (i : ℕ) : Colour :=
  match i % 3 with
  | 1 => .R
  | 2 => .B
  | _ => .G

theorem dyadicRightColour_def (i : ℕ) :
    dyadicRightColour i =
      match i % 3 with
      | 1 => .R
      | 2 => .B
      | _ => .G := by
  rfl

@[simp] theorem dyadicLeftColour_zero : dyadicLeftColour 0 = .R := by rfl
@[simp] theorem dyadicLeftColour_one : dyadicLeftColour 1 = .B := by rfl
@[simp] theorem dyadicLeftColour_two : dyadicLeftColour 2 = .G := by rfl
@[simp] theorem dyadicRightColour_zero : dyadicRightColour 0 = .G := by rfl
@[simp] theorem dyadicRightColour_one : dyadicRightColour 1 = .R := by rfl
@[simp] theorem dyadicRightColour_two : dyadicRightColour 2 = .B := by rfl

@[simp]
theorem dyadicLeftColour_add_three (i : ℕ) :
    dyadicLeftColour (i + 3) = dyadicLeftColour i := by
  simp [dyadicLeftColour]

@[simp]
theorem dyadicRightColour_add_three (i : ℕ) :
    dyadicRightColour (i + 3) = dyadicRightColour i := by
  simp [dyadicRightColour]

theorem dyadicRightColour_eq_dyadicLeftColour (i : ℕ) :
    dyadicRightColour i = dyadicLeftColour (i + 2) := by
  rw [dyadicRightColour, dyadicLeftColour, Nat.add_mod]
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp [h]

theorem dyadicLeftColour_eq_dyadicRightColour (i : ℕ) :
    dyadicLeftColour i = dyadicRightColour (i + 1) := by
  rw [dyadicRightColour_eq_dyadicLeftColour]
  exact (dyadicLeftColour_add_three i).symm

theorem dyadicLeftColour_eq_iff {j k : ℕ} :
    dyadicLeftColour j = dyadicLeftColour k ↔ j % 3 = k % 3 := by
  simp only [dyadicLeftColour]
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hj with h1 | h1 | h1 <;> rcases hk with h2 | h2 | h2 <;> simp [h1, h2]

theorem dyadicRightColour_eq_iff {j k : ℕ} :
    dyadicRightColour j = dyadicRightColour k ↔ j % 3 = k % 3 := by
  simp only [dyadicRightColour]
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hj with h1 | h1 | h1 <;> rcases hk with h2 | h2 | h2 <;> simp [h1, h2]

theorem dyadicLeftColour_ne_succ (i : ℕ) :
    dyadicLeftColour i ≠ dyadicLeftColour (i + 1) := by
  rw [ne_eq, dyadicLeftColour_eq_iff]; omega

theorem dyadicLeftColour_ne_add_two (i : ℕ) :
    dyadicLeftColour i ≠ dyadicLeftColour (i + 2) := by
  rw [ne_eq, dyadicLeftColour_eq_iff]; omega

theorem dyadicRightColour_ne_succ (i : ℕ) :
    dyadicRightColour i ≠ dyadicRightColour (i + 1) := by
  rw [ne_eq, dyadicRightColour_eq_iff]; omega

theorem dyadicRightColour_ne_add_two (i : ℕ) :
    dyadicRightColour i ≠ dyadicRightColour (i + 2) := by
  rw [ne_eq, dyadicRightColour_eq_iff]; omega

theorem isColourPerm_dyadicLeftColour (i : ℕ) :
    IsColourPerm (dyadicLeftColour (i + 2)) (dyadicLeftColour (i + 1)) (dyadicLeftColour i) := by
  rw [isColourPerm_iff]
  exact ⟨(dyadicLeftColour_ne_succ (i + 1)).symm, (dyadicLeftColour_ne_succ i).symm,
    (dyadicLeftColour_ne_add_two i).symm⟩

theorem isColourPerm_dyadicRightColour (i : ℕ) :
    IsColourPerm (dyadicRightColour i) (dyadicRightColour (i + 1)) (dyadicRightColour (i + 2)) := by
  rw [isColourPerm_iff]
  exact ⟨dyadicRightColour_ne_succ i, dyadicRightColour_ne_succ (i + 1),
    dyadicRightColour_ne_add_two i⟩

/-! ### The dyadic base colouring on $\mathbb{R}$ -/

/-- Dyadic base colouring $g : \mathbb{R} \to \{R, G, B\}$ from Subsection 4.8 (`lem:base-col-R`):
equal to `dyadicLeftColour i` on $[-2^i + 1, -2^{i-1} + 1)$ and `dyadicRightColour i` on
$[2^{i-1} - 1, 2^i - 1)$ for every $i \ge 1$. -/
noncomputable def dyadicBaseColouring (x : ℝ) : Colour :=
  if 0 ≤ x then
    dyadicRightColour (Nat.log 2 ⌊x + 1⌋₊ + 1)
  else
    dyadicLeftColour (Nat.log 2 (⌈1 - x⌉₊ - 1) + 1)

theorem dyadicBaseColouring_def (x : ℝ) :
    dyadicBaseColouring x =
      if 0 ≤ x then
        dyadicRightColour (Nat.log 2 ⌊x + 1⌋₊ + 1)
      else
        dyadicLeftColour (Nat.log 2 (⌈1 - x⌉₊ - 1) + 1) := by
  rfl

theorem dyadicBaseColouring_of_mem_right {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Ico ((2 : ℝ) ^ (i - 1) - 1) ((2 : ℝ) ^ i - 1)) :
    dyadicBaseColouring x = dyadicRightColour i := by
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
  rw [dyadicBaseColouring_def]
  split_ifs with h0
  swap
  · exfalso; linarith [hx.1]
  have hle : 2 ^ (i - 1) ≤ ⌊x + 1⌋₊ := Nat.le_floor (by push_cast; linarith [hx.1])
  have hlt : ⌊x + 1⌋₊ < 2 ^ i := by
    by_contra hnot; push Not at hnot
    have h1 : ((2 ^ i : ℕ) : ℝ) ≤ (⌊x + 1⌋₊ : ℝ) := Nat.cast_le.mpr hnot
    have h2 : (⌊x + 1⌋₊ : ℝ) ≤ x + 1 := Nat.floor_le (by linarith [hx.1, hpow1])
    have h3 : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; rfl
    linarith [hx.2]
  have hne : ⌊x + 1⌋₊ ≠ 0 := by
    have := Nat.one_le_two_pow (n := i - 1)
    omega
  have hlog : Nat.log 2 ⌊x + 1⌋₊ = i - 1 :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, hne⟩)).mpr ⟨hle, by rwa [Nat.sub_add_cancel hi]⟩
  rw [hlog, Nat.sub_add_cancel hi]

theorem dyadicBaseColouring_eqOn_right {i : ℕ} (hi : 1 ≤ i) :
    EqOn dyadicBaseColouring (fun _ ↦ dyadicRightColour i)
      (Ico ((2 : ℝ) ^ (i - 1) - 1) ((2 : ℝ) ^ i - 1)) :=
  fun _ hx ↦ dyadicBaseColouring_of_mem_right hi hx

theorem dyadicBaseColouring_of_mem_left {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Ico (-(2 : ℝ) ^ i + 1) (-(2 : ℝ) ^ (i - 1) + 1)) :
    dyadicBaseColouring x = dyadicLeftColour i := by
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
  rw [dyadicBaseColouring_def]
  split_ifs with h0
  · exfalso; linarith [hx.2]
  have hgt : 2 ^ (i - 1) < ⌈1 - x⌉₊ := by
    by_contra hnot; push Not at hnot
    have h1 : 1 - x ≤ (⌈1 - x⌉₊ : ℝ) := Nat.le_ceil (1 - x)
    have h2 : (⌈1 - x⌉₊ : ℝ) ≤ ((2 ^ (i - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnot
    have h3 : ((2 ^ (i - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i - 1) := by push_cast; rfl
    linarith [hx.2]
  have hle_ceil : ⌈1 - x⌉₊ ≤ 2 ^ i := Nat.ceil_le.mpr (by push_cast; linarith [hx.1])
  have h2pos : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
  have hle : 2 ^ (i - 1) ≤ ⌈1 - x⌉₊ - 1 := by omega
  have hlt : ⌈1 - x⌉₊ - 1 < 2 ^ i := by omega
  have hne : ⌈1 - x⌉₊ - 1 ≠ 0 := by omega
  have hlog : Nat.log 2 (⌈1 - x⌉₊ - 1) = i - 1 :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, hne⟩)).mpr ⟨hle, by rwa [Nat.sub_add_cancel hi]⟩
  rw [hlog, Nat.sub_add_cancel hi]

theorem dyadicBaseColouring_eqOn_left {i : ℕ} (hi : 1 ≤ i) :
    EqOn dyadicBaseColouring (fun _ ↦ dyadicLeftColour i)
      (Ico (-(2 : ℝ) ^ i + 1) (-(2 : ℝ) ^ (i - 1) + 1)) :=
  fun _ hx ↦ dyadicBaseColouring_of_mem_left hi hx

theorem measurable_dyadicBaseColouring : Measurable dyadicBaseColouring := by
  have heq : dyadicBaseColouring = fun x : ℝ ↦
      if 0 ≤ x then dyadicRightColour (Nat.log 2 ⌊x + 1⌋₊ + 1)
      else dyadicLeftColour (Nat.log 2 (⌈1 - x⌉₊ - 1) + 1) := by
    ext x; exact dyadicBaseColouring_def x
  rw [heq]
  refine Measurable.ite measurableSet_Ici ?_ ?_
  · have hm : Monotone (fun x : ℝ ↦ Nat.log 2 ⌊x + 1⌋₊ + 1) := fun a b hab ↦
      Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono (by linarith))) 1
    exact Measurable.comp (measurable_of_countable (f := dyadicRightColour)) hm.measurable
  · have ha : Antitone (fun x : ℝ ↦ Nat.log 2 (⌈1 - x⌉₊ - 1) + 1) := fun a b hab ↦
      Nat.add_le_add_right (Nat.log_mono_right
        (Nat.sub_le_sub_right (Nat.ceil_mono (sub_le_sub_left hab 1)) 1)) 1
    exact Measurable.comp (measurable_of_countable (f := dyadicLeftColour)) ha.measurable

/-! ### Measure bounds on intervals and rays -/

private lemma volume_real_inter_Icc_eq_Ico (S : Set ℝ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (S ∩ Icc a b) = volume.real (S ∩ Ico a b) := by
  have hle1 : volume (S ∩ Ico a b) ≤ volume (S ∩ Icc a b) :=
    measure_mono (inter_subset_inter_right S Ico_subset_Icc_self)
  have hsub : S ∩ Icc a b ⊆ (S ∩ Ico a b) ∪ {b} := by
    rintro x ⟨hxS, hax, hxb⟩
    rcases lt_or_eq_of_le hxb with hlt | rfl
    · exact Or.inl ⟨hxS, hax, hlt⟩
    · exact Or.inr (mem_singleton _)
  have hle2 : volume (S ∩ Icc a b) ≤ volume (S ∩ Ico a b) := by
    calc volume (S ∩ Icc a b) ≤ volume ((S ∩ Ico a b) ∪ {b}) := measure_mono hsub
      _ ≤ volume (S ∩ Ico a b) + volume {b} := measure_union_le _ _
      _ = volume (S ∩ Ico a b) := by rw [Real.volume_singleton, add_zero]
  simp only [Measure.real, le_antisymm hle2 hle1]

private lemma volume_real_inter_Icc_eq_zero_of_Ioo {X : Colour} {a b : ℝ}
    (havoid : ∀ t ∈ Ioo a b, dyadicBaseColouring t ≠ X) :
    volume.real (dyadicBaseColouring ⁻¹' {X} ∩ Icc a b) = 0 := by
  have hsub : dyadicBaseColouring ⁻¹' {X} ∩ Icc a b ⊆ {a, b} := by
    rintro t ⟨ht, hat, htb⟩
    rcases eq_or_lt_of_le hat with rfl | hlt1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le htb with rfl | hlt2
      · exact Or.inr rfl
      · exact absurd (mem_singleton_iff.mp ht) (havoid t ⟨hlt1, hlt2⟩)
  have hnull : volume (dyadicBaseColouring ⁻¹' {X} ∩ Icc a b) = 0 := by
    refine measure_mono_null hsub ?_
    rw [← singleton_union]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  rw [Measure.real, hnull, ENNReal.toReal_zero]

private lemma le_volume_real_inter_Icc_of_eqOn {X : Colour} {c d a b u v : ℝ}
    (heq : EqOn dyadicBaseColouring (fun _ ↦ X) (Ico c d))
    (huv : u ≤ v) (hcu : c ≤ u) (hvd : v ≤ d) (hau : a ≤ u) (hvb : v ≤ b) :
    v - u ≤ volume.real (dyadicBaseColouring ⁻¹' {X} ∩ Icc a b) := by
  have hsub : Ico u v ⊆ dyadicBaseColouring ⁻¹' {X} ∩ Icc a b := fun t ⟨hut, htv⟩ ↦
    ⟨heq ⟨hcu.trans hut, htv.trans_le hvd⟩, ⟨hau.trans hut, htv.le.trans hvb⟩⟩
  have hfin : volume (dyadicBaseColouring ⁻¹' {X} ∩ Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  calc v - u = volume.real (Ico u v) := by rw [Real.volume_real_Ico_of_le huv]
    _ ≤ volume.real (dyadicBaseColouring ⁻¹' {X} ∩ Icc a b) := measureReal_mono hsub hfin

private lemma volume_real_inter_Ico_add {S : Set ℝ} (hS : MeasurableSet S) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    volume.real (S ∩ Ico a c) = volume.real (S ∩ Ico a b) + volume.real (S ∩ Ico b c) := by
  have hunion : S ∩ Ico a c = (S ∩ Ico a b) ∪ (S ∩ Ico b c) := by
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico hab hbc]
  have hdisj : Disjoint (S ∩ Ico a b) (S ∩ Ico b c) :=
    Disjoint.mono inter_subset_right inter_subset_right Ico_disjoint_Ico_same
  have hfin1 : volume (S ∩ Ico a b) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  have hfin2 : volume (S ∩ Ico b c) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  rw [hunion, measureReal_union hdisj (hS.inter measurableSet_Ico) hfin1 hfin2]

private lemma volume_real_inter_Ico_eq_zero_of_ne {X C : Colour} (hXC : X ≠ C) {a b : ℝ}
    (heq : EqOn dyadicBaseColouring (fun _ ↦ C) (Ico a b)) :
    volume.real (dyadicBaseColouring ⁻¹' {X} ∩ Ico a b) = 0 := by
  have hempty : dyadicBaseColouring ⁻¹' {X} ∩ Ico a b = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    exact fun ht htab ↦ hXC (ht.symm.trans (heq htab))
  simp [hempty]

private lemma volume_real_inter_Ico_eq_length_of_eqOn {C : Colour} {a b : ℝ} (hab : a ≤ b)
    (heq : EqOn dyadicBaseColouring (fun _ ↦ C) (Ico a b)) :
    volume.real (dyadicBaseColouring ⁻¹' {C} ∩ Ico a b) = b - a := by
  have hsub : dyadicBaseColouring ⁻¹' {C} ∩ Ico a b = Ico a b := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_iff_right_iff_imp]
    exact fun ht ↦ heq ht
  rw [hsub, Real.volume_real_Ico_of_le hab]

private lemma right_ray_measure_le (k : ℕ) :
    volume.real (dyadicBaseColouring ⁻¹' {dyadicRightColour k} ∩
        Ico 0 ((2 : ℝ) ^ k - 1)) ≤ (4 / 7 : ℝ) * (2 : ℝ) ^ k ∧
      volume.real (dyadicBaseColouring ⁻¹' {dyadicRightColour (k + 1)} ∩
        Ico 0 ((2 : ℝ) ^ k - 1)) ≤ (1 / 7 : ℝ) * (2 : ℝ) ^ k ∧
      volume.real (dyadicBaseColouring ⁻¹' {dyadicRightColour (k + 2)} ∩
        Ico 0 ((2 : ℝ) ^ k - 1)) ≤ (2 / 7 : ℝ) * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hb0 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
    have hbc : (2 : ℝ) ^ k - 1 ≤ (2 : ℝ) ^ (k + 1) - 1 := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      linarith
    have hEq' : EqOn dyadicBaseColouring (fun _ ↦ dyadicRightColour (k + 1))
        (Ico ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1)) := by
      simpa using dyadicBaseColouring_eqOn_right (i := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hsplit : ∀ C : Colour,
        volume.real (dyadicBaseColouring ⁻¹' {C} ∩ Ico 0 ((2 : ℝ) ^ (k + 1) - 1)) =
          volume.real (dyadicBaseColouring ⁻¹' {C} ∩ Ico 0 ((2 : ℝ) ^ k - 1)) +
          volume.real (dyadicBaseColouring ⁻¹' {C} ∩
            Ico ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1)) :=
      fun C ↦ volume_real_inter_Ico_add (measurable_dyadicBaseColouring trivial) hb0 hbc
    have hlen : ((2 : ℝ) ^ (k + 1) - 1) - ((2 : ℝ) ^ k - 1) = (2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit, volume_real_inter_Ico_eq_length_of_eqOn hbc hEq', hlen]; linarith [ih.2.1]
    · rw [hsplit,
        volume_real_inter_Ico_eq_zero_of_ne (dyadicRightColour_ne_succ (k + 1)).symm hEq',
        add_zero]
      linarith [ih.2.2]
    · rw [dyadicRightColour_add_three k, hsplit,
        volume_real_inter_Ico_eq_zero_of_ne (dyadicRightColour_ne_succ k) hEq', add_zero]
      linarith [ih.1]

private lemma left_ray_measure_le (k : ℕ) :
    volume.real (dyadicBaseColouring ⁻¹' {dyadicLeftColour k} ∩
        Ico (-(2 : ℝ) ^ k + 1) 0) ≤ (4 / 7 : ℝ) * (2 : ℝ) ^ k ∧
      volume.real (dyadicBaseColouring ⁻¹' {dyadicLeftColour (k + 1)} ∩
        Ico (-(2 : ℝ) ^ k + 1) 0) ≤ (1 / 7 : ℝ) * (2 : ℝ) ^ k ∧
      volume.real (dyadicBaseColouring ⁻¹' {dyadicLeftColour (k + 2)} ∩
        Ico (-(2 : ℝ) ^ k + 1) 0) ≤ (2 / 7 : ℝ) * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hb0 : -(2 : ℝ) ^ k + 1 ≤ 0 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
    have hab : -(2 : ℝ) ^ (k + 1) + 1 ≤ -(2 : ℝ) ^ k + 1 := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      linarith
    have hEq' : EqOn dyadicBaseColouring (fun _ ↦ dyadicLeftColour (k + 1))
        (Ico (-(2 : ℝ) ^ (k + 1) + 1) (-(2 : ℝ) ^ k + 1)) := by
      simpa using dyadicBaseColouring_eqOn_left (i := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hsplit : ∀ C : Colour,
        volume.real (dyadicBaseColouring ⁻¹' {C} ∩ Ico (-(2 : ℝ) ^ (k + 1) + 1) 0) =
          volume.real (dyadicBaseColouring ⁻¹' {C} ∩
            Ico (-(2 : ℝ) ^ (k + 1) + 1) (-(2 : ℝ) ^ k + 1)) +
          volume.real (dyadicBaseColouring ⁻¹' {C} ∩ Ico (-(2 : ℝ) ^ k + 1) 0) :=
      fun C ↦ volume_real_inter_Ico_add (measurable_dyadicBaseColouring trivial) hab hb0
    have hlen : (-(2 : ℝ) ^ k + 1) - (-(2 : ℝ) ^ (k + 1) + 1) = (2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit, volume_real_inter_Ico_eq_length_of_eqOn hab hEq', hlen]; linarith [ih.2.1]
    · rw [hsplit,
        volume_real_inter_Ico_eq_zero_of_ne (dyadicLeftColour_ne_succ (k + 1)).symm hEq',
        zero_add]
      linarith [ih.2.2]
    · rw [dyadicLeftColour_add_three k, hsplit,
        volume_real_inter_Ico_eq_zero_of_ne (dyadicLeftColour_ne_succ k) hEq', zero_add]
      linarith [ih.1]

private lemma volume_real_inter_Icc_le_left_add_right (S : Set ℝ) {a b : ℝ} {L R : ℕ}
    (hab : a ≤ b) (ha : -(2 : ℝ) ^ L + 1 ≤ a) (hb : b ≤ (2 : ℝ) ^ R - 1) :
    volume.real (S ∩ Icc a b) ≤
      volume.real (S ∩ Ico (-(2 : ℝ) ^ L + 1) 0) +
      volume.real (S ∩ Ico 0 ((2 : ℝ) ^ R - 1)) := by
  rw [volume_real_inter_Icc_eq_Ico S hab]
  have hsub : S ∩ Ico a b ⊆ (S ∩ Ico (-(2 : ℝ) ^ L + 1) 0) ∪ (S ∩ Ico 0 ((2 : ℝ) ^ R - 1)) := by
    rintro t ⟨htS, hat, htb⟩
    rcases lt_or_ge t 0 with ht0 | ht0
    · exact Or.inl ⟨htS, ha.trans hat, ht0⟩
    · exact Or.inr ⟨htS, ht0, htb.trans_le hb⟩
  have hfinL : volume (S ∩ Ico (-(2 : ℝ) ^ L + 1) 0) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  have hfinR : volume (S ∩ Ico 0 ((2 : ℝ) ^ R - 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  have hfinU : volume ((S ∩ Ico (-(2 : ℝ) ^ L + 1) 0) ∪ (S ∩ Ico 0 ((2 : ℝ) ^ R - 1))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfinL, hfinR⟩) (measure_union_le _ _)
  calc volume.real (S ∩ Ico a b)
      ≤ volume.real ((S ∩ Ico (-(2 : ℝ) ^ L + 1) 0) ∪ (S ∩ Ico 0 ((2 : ℝ) ^ R - 1))) :=
        measureReal_mono hsub hfinU
    _ ≤ volume.real (S ∩ Ico (-(2 : ℝ) ^ L + 1) 0) +
        volume.real (S ∩ Ico 0 ((2 : ℝ) ^ R - 1)) := measureReal_union_le _ _

/-! ### Imbalance helpers and dyadic index witnesses -/

private lemma not_isAbelianSquare_of_imbalance_base {h : ℝ → Colour} (hh : NullMeasurable h volume)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {m l : ℝ} {X : Colour}
    (himb : ε < |colourLeft X (Icc (m - l) (m + l)) dyadicBaseColouring -
      colourRight X (Icc (m - l) (m + l)) dyadicBaseColouring|) :
    ¬ IsAbelianSquare h (Icc (m - l) (m + l)) := by
  refine not_isAbelianSquare_of_imbalance hh measurable_dyadicBaseColouring.nullMeasurable
    (subset_univ _) ?_ himb
  have hdist' : distSet univ h dyadicBaseColouring ≤ ENNReal.ofReal ε := by
    rw [distSet_def]
    simpa only [mem_univ, true_and, ← distReal_def] using hdist
  have h1 : (distSet univ h dyadicBaseColouring : EReal) ≤ (ENNReal.ofReal ε : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdist'
  rwa [EReal.coe_ennreal_ofReal, max_eq_left hε0] at h1

private lemma false_of_left_zero_right_ge {h : ℝ → Colour} (hh : NullMeasurable h volume)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {m l : ℝ} (hl : 0 ≤ l) (hsq : IsAbelianSquare h (Icc (m - l) (m + l))) {C : Colour}
    (hL : ∀ t ∈ Ioo (m - l) m, dyadicBaseColouring t ≠ C) {c d u v : ℝ}
    (heq : EqOn dyadicBaseColouring (fun _ ↦ C) (Ico c d))
    (huv : u ≤ v) (hcu : c ≤ u) (hvd : v ≤ d) (hmu : m ≤ u) (hvm : v ≤ m + l)
    (hgt : ε < v - u) : False := by
  refine not_isAbelianSquare_of_imbalance_base hh hε0 hdist (X := C) ?_ hsq
  have hLZ : colourLeft C (Icc (m - l) (m + l)) dyadicBaseColouring = 0 := by
    rw [colourLeft_Icc_mid hl]; exact volume_real_inter_Icc_eq_zero_of_Ioo hL
  have hRle : v - u ≤ colourRight C (Icc (m - l) (m + l)) dyadicBaseColouring := by
    rw [colourRight_Icc_mid hl]; exact le_volume_real_inter_Icc_of_eqOn heq huv hcu hvd hmu hvm
  rw [hLZ, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]
  exact lt_of_lt_of_le hgt hRle

private lemma false_of_right_zero_left_ge {h : ℝ → Colour} (hh : NullMeasurable h volume)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {m l : ℝ} (hl : 0 ≤ l) (hsq : IsAbelianSquare h (Icc (m - l) (m + l))) {C : Colour}
    (hR : ∀ t ∈ Ioo m (m + l), dyadicBaseColouring t ≠ C) {c d u v : ℝ}
    (heq : EqOn dyadicBaseColouring (fun _ ↦ C) (Ico c d))
    (huv : u ≤ v) (hcu : c ≤ u) (hvd : v ≤ d) (hmu : m - l ≤ u) (hvm : v ≤ m)
    (hgt : ε < v - u) : False := by
  refine not_isAbelianSquare_of_imbalance_base hh hε0 hdist (X := C) ?_ hsq
  have hRZ : colourRight C (Icc (m - l) (m + l)) dyadicBaseColouring = 0 := by
    rw [colourRight_Icc_mid hl]; exact volume_real_inter_Icc_eq_zero_of_Ioo hR
  have hLle : v - u ≤ colourLeft C (Icc (m - l) (m + l)) dyadicBaseColouring := by
    rw [colourLeft_Icc_mid hl]; exact le_volume_real_inter_Icc_of_eqOn heq huv hcu hvd hmu hvm
  rw [hRZ, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]
  exact lt_of_lt_of_le hgt hLle

private lemma exists_nat_right_dyadic {y : ℝ} (hy : 3 < y) :
    ∃ i : ℕ, 2 ≤ i ∧ (2 : ℝ) ^ i - 1 < y ∧ y ≤ (2 : ℝ) ^ (i + 1) - 1 := by
  set j := Nat.clog 2 ⌈y + 1⌉₊
  have hj_le : ⌈y + 1⌉₊ ≤ 2 ^ j := Nat.le_pow_clog (by norm_num) _
  have h4 : (4 : ℝ) < y + 1 := by linarith
  have hj_gt3 : 3 ≤ j := by
    by_contra hlt
    have hj2 : j ≤ 2 := by omega
    have hpow : (2 : ℝ) ^ j ≤ 4 := by
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hj2
      norm_num at this; exact this
    have hceil : y + 1 ≤ (⌈y + 1⌉₊ : ℝ) := Nat.le_ceil (y + 1)
    have hcast : (⌈y + 1⌉₊ : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hj_le
    linarith
  have hj_pos : 0 < j := by omega
  have hlt_ceil : 2 ^ (j - 1) < ⌈y + 1⌉₊ := by
    by_contra hle
    push Not at hle
    have : j ≤ j - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
    omega
  have hlow : (2 : ℝ) ^ (j - 1) < y + 1 := by
    by_contra hnot; push Not at hnot
    have : ⌈y + 1⌉₊ ≤ 2 ^ (j - 1) := Nat.ceil_le.mpr (by exact_mod_cast hnot)
    omega
  have hhigh : y + 1 ≤ (2 : ℝ) ^ j := by
    have h1 : y + 1 ≤ (⌈y + 1⌉₊ : ℝ) := Nat.le_ceil (y + 1)
    have h2 : (⌈y + 1⌉₊ : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hj_le
    linarith
  refine ⟨j - 1, by omega, by linarith, ?_⟩
  rw [Nat.sub_add_cancel hj_pos]; linarith

private lemma exists_nat_left_dyadic {x : ℝ} (hx : x < -3) :
    ∃ i : ℕ, 2 ≤ i ∧ -(2 : ℝ) ^ (i + 1) + 1 ≤ x ∧ x < -(2 : ℝ) ^ i + 1 := by
  obtain ⟨i, hi2, hlow, hhigh⟩ := exists_nat_right_dyadic (y := -x) (by linarith)
  exact ⟨i, hi2, by linarith, by linarith⟩

/-! ### Case-by-case proofs of `lem:base-col-R` -/

private lemma case_right_big {h : ℝ → Colour} (hh : NullMeasurable h volume) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {m l : ℝ} (hl : 0 < l) (hm0 : 0 ≤ m) (hy3 : 3 < m + l)
    (hsq : IsAbelianSquare h (Icc (m - l) (m + l))) :
    ∃ i : ℕ, 2 ≤ i ∧
      Icc (m - l) (m + l) ⊆ expandIcc (Icc ((2 : ℝ) ^ (i - 1) - 1) ((2 : ℝ) ^ i - 1)) ε := by
  set x := m - l
  set y := m + l
  obtain ⟨i, hi2, hy_low, hy_high⟩ := exists_nat_right_dyadic hy3
  by_contra hnone; push Not at hnone
  have hnot1 := hnone i hi2
  have hnot2 := hnone (i + 1) (by omega)
  have hpow_le1 : (2 : ℝ) ^ (i - 1) - 1 ≤ (2 : ℝ) ^ i - 1 := by
    have : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega); linarith
  have hpow_le2 : (2 : ℝ) ^ i - 1 ≤ (2 : ℝ) ^ (i + 1) - 1 := by
    have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega); linarith
  rw [expandIcc_Icc hpow_le1, Icc_subset_Icc_iff (by linarith : x ≤ y),
    not_and_or, not_le, not_le] at hnot1
  rw [show i + 1 - 1 = i by omega, expandIcc_Icc hpow_le2,
    Icc_subset_Icc_iff (by linarith : x ≤ y), not_and_or, not_le, not_le] at hnot2
  have hEqX' : EqOn dyadicBaseColouring (fun _ ↦ dyadicRightColour (i - 1))
      (Ico ((2 : ℝ) ^ (i - 2) - 1) ((2 : ℝ) ^ (i - 1) - 1)) := by
    simpa [show i - 1 - 1 = i - 2 by omega] using dyadicBaseColouring_eqOn_right (i := i - 1)
      (by omega)
  have hEqY := dyadicBaseColouring_eqOn_right (i := i) (by omega)
  have hEqZ' : EqOn dyadicBaseColouring (fun _ ↦ dyadicRightColour (i + 1))
      (Ico ((2 : ℝ) ^ i - 1) ((2 : ℝ) ^ (i + 1) - 1)) := by
    simpa using dyadicBaseColouring_eqOn_right (i := i + 1) (by omega)
  set X := dyadicRightColour (i - 1)
  set Y := dyadicRightColour i
  set Z := dyadicRightColour (i + 1)
  have hperm := isColourPerm_dyadicRightColour (i - 1)
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega, isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hpow_i2 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := one_le_pow₀ (by norm_num)
  have hpow_split : (2 : ℝ) ^ (i - 1) = 2 * (2 : ℝ) ^ (i - 2) := by
    rw [show i - 1 = (i - 2) + 1 by omega, pow_succ]; ring
  have hpow_i1 : (2 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := by linarith
  have hpow_step : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rcases le_or_gt ((2 : ℝ) ^ (i - 1) - 1) x with hx_ge | hx_lt
  · have hy_gt : (2 : ℝ) ^ i - 1 + ε < y := by
      rcases hnot1 with h1 | h1 <;> [linarith; exact h1]
    rcases le_or_gt m ((2 : ℝ) ^ i - 1) with hm_le | hm_gt
    · exact false_of_left_zero_right_ge hh hε0 hdist hl.le hsq
        (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne (hEqY ⟨hx_ge.trans ht1.le, ht2.trans_le hm_le⟩) hYZ)
        hEqZ' (by linarith) le_rfl hy_high (by linarith) le_rfl (by linarith)
    · have hx_lt_mid : x < (2 : ℝ) ^ i - 1 - ε := by
        rcases hnot2 with h2 | h2 <;> [exact h2; linarith]
      exact false_of_right_zero_left_ge hh hε0 hdist hl.le hsq
        (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne (hEqZ' ⟨hm_gt.le.trans ht1.le, ht2.trans_le hy_high⟩)
          hYZ.symm)
        hEqY (by linarith) hx_ge le_rfl le_rfl hm_gt.le (by linarith)
  · rcases lt_or_ge ((2 : ℝ) ^ (i - 1) - 1) m with hm_gt | hm_le
    · rcases lt_or_ge x ((2 : ℝ) ^ (i - 1) - 1 - ε) with hx_eps | hx_ge_eps
      · refine false_of_right_zero_left_ge hh hε0 hdist hl.le hsq (fun t ⟨ht1, ht2⟩ ↦ ?_)
          hEqX' (max_le hx_lt.le (by linarith)) (le_max_right _ _) le_rfl (le_max_left _ _) hm_gt.le
          ?_
        · rcases lt_or_ge t ((2 : ℝ) ^ i - 1) with ht_mid | ht_mid
          · exact ne_of_eq_of_ne (hEqY ⟨(hm_gt.trans ht1).le, ht_mid⟩) hXY.symm
          · exact ne_of_eq_of_ne (hEqZ' ⟨ht_mid, ht2.trans_le hy_high⟩) hXZ.symm
        · rcases max_cases x ((2 : ℝ) ^ (i - 2) - 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
            rw [hmax] <;> linarith
      · have hy_gt : (2 : ℝ) ^ i - 1 + ε < y := by
          rcases hnot1 with h1 | h1 <;> [linarith; exact h1]
        have hx_above : (2 : ℝ) ^ (i - 2) - 1 < x := by linarith
        rcases le_or_gt m ((2 : ℝ) ^ i - 1) with hm_le | hm_gt2
        · refine false_of_left_zero_right_ge hh hε0 hdist hl.le hsq (fun t ⟨ht1, ht2⟩ ↦ ?_)
            hEqZ' (by linarith) le_rfl hy_high (by linarith) le_rfl (by linarith)
          rcases lt_or_ge t ((2 : ℝ) ^ (i - 1) - 1) with ht_lo | ht_lo
          · exact ne_of_eq_of_ne (hEqX' ⟨(hx_above.trans ht1).le, ht_lo⟩) hXZ
          · exact ne_of_eq_of_ne (hEqY ⟨ht_lo, ht2.trans_le hm_le⟩) hYZ
        · exact false_of_right_zero_left_ge hh hε0 hdist hl.le hsq
            (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne
              (hEqZ' ⟨hm_gt2.le.trans ht1.le, ht2.trans_le hy_high⟩) hYZ.symm)
            hEqY (by linarith) le_rfl le_rfl hx_lt.le hm_gt2.le (by linarith)
    · have hYR : (2 : ℝ) ^ (i - 1) ≤ colourRight Y (Icc x y) dyadicBaseColouring := by
        rw [colourRight_Icc_mid hl.le]
        have h1 := le_volume_real_inter_Icc_of_eqOn hEqY (by linarith) le_rfl le_rfl hm_le hy_low.le
        linarith
      have hx_bound : -(2 : ℝ) ^ (i + 1) + 1 ≤ x := by
        have : x = 2 * m - y := by simp [x, y]; ring
        linarith
      have hYL :
          colourLeft Y (Icc x y) dyadicBaseColouring ≤ (5 / 7 : ℝ) * (2 : ℝ) ^ (i - 1) := by
        rw [colourLeft_Icc_mid hl.le]
        have hsum := volume_real_inter_Icc_le_left_add_right (dyadicBaseColouring ⁻¹' {Y})
          (by linarith : x ≤ m) hx_bound hm_le (R := i - 1)
        have hL_eq : Y = dyadicLeftColour ((i + 1) + 1) := by
          simpa [Y, show i + 1 + 1 = i + 2 by omega] using
            dyadicRightColour_eq_dyadicLeftColour i
        have hL_ray := (left_ray_measure_le (i + 1)).2.1
        rw [← hL_eq] at hL_ray
        have hR_eq : Y = dyadicRightColour ((i - 1) + 1) := by
          simp [Y, show i - 1 + 1 = i by omega]
        have hR_ray := (right_ray_measure_le (i - 1)).2.1
        rw [← hR_eq] at hR_ray
        have hpow_up : (2 : ℝ) ^ (i + 1) = 4 * (2 : ℝ) ^ (i - 1) := by
          rw [show i + 1 = (i - 1) + 2 by omega, pow_add]; ring
        linarith
      refine not_isAbelianSquare_of_imbalance_base hh hε0 hdist (X := Y) ?_ hsq
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith

private lemma case_left_big {h : ℝ → Colour} (hh : NullMeasurable h volume) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {m l : ℝ} (hl : 0 < l) (hm0 : m < 0) (hx3 : m - l < -3)
    (hsq : IsAbelianSquare h (Icc (m - l) (m + l))) :
    ∃ i : ℕ, 2 ≤ i ∧
      Icc (m - l) (m + l) ⊆
        expandIcc (Icc (-(2 : ℝ) ^ i + 1) (-(2 : ℝ) ^ (i - 1) + 1)) ε := by
  set x := m - l
  set y := m + l
  obtain ⟨i, hi2, hx_low, hx_high⟩ := exists_nat_left_dyadic hx3
  by_contra hnone; push Not at hnone
  have hnot1 := hnone (i + 1) (by omega)
  have hnot2 := hnone i hi2
  have hpow_le1 : -(2 : ℝ) ^ (i + 1) + 1 ≤ -(2 : ℝ) ^ i + 1 := by
    have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega); linarith
  have hpow_le2 : -(2 : ℝ) ^ i + 1 ≤ -(2 : ℝ) ^ (i - 1) + 1 := by
    have : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega); linarith
  rw [show i + 1 - 1 = i by omega, expandIcc_Icc hpow_le1,
    Icc_subset_Icc_iff (by linarith : x ≤ y), not_and_or, not_le, not_le] at hnot1
  rw [expandIcc_Icc hpow_le2, Icc_subset_Icc_iff (by linarith : x ≤ y),
    not_and_or, not_le, not_le] at hnot2
  have hEqX' : EqOn dyadicBaseColouring (fun _ ↦ dyadicLeftColour (i + 1))
      (Ico (-(2 : ℝ) ^ (i + 1) + 1) (-(2 : ℝ) ^ i + 1)) := by
    simpa using dyadicBaseColouring_eqOn_left (i := i + 1) (by omega)
  have hEqY := dyadicBaseColouring_eqOn_left (i := i) (by omega)
  have hEqZ' : EqOn dyadicBaseColouring (fun _ ↦ dyadicLeftColour (i - 1))
      (Ico (-(2 : ℝ) ^ (i - 1) + 1) (-(2 : ℝ) ^ (i - 2) + 1)) := by
    simpa [show i - 1 - 1 = i - 2 by omega] using dyadicBaseColouring_eqOn_left (i := i - 1)
      (by omega)
  set X := dyadicLeftColour (i + 1)
  set Y := dyadicLeftColour i
  set Z := dyadicLeftColour (i - 1)
  have hperm := isColourPerm_dyadicLeftColour (i - 1)
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega, isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hpow_i2 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := one_le_pow₀ (by norm_num)
  have hpow_split : (2 : ℝ) ^ (i - 1) = 2 * (2 : ℝ) ^ (i - 2) := by
    rw [show i - 1 = (i - 2) + 1 by omega, pow_succ]; ring
  have hpow_i1 : (2 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := by linarith
  have hpow_step : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rcases le_or_gt y (-(2 : ℝ) ^ (i - 1) + 1) with hy_le | hy_gt
  · have hy_gt_mid : -(2 : ℝ) ^ i + 1 + ε < y := by
      rcases hnot1 with h1 | h1 <;> [linarith; exact h1]
    have hx_lt_mid : x < -(2 : ℝ) ^ i + 1 - ε := by
      rcases hnot2 with h2 | h2 <;> [exact h2; linarith]
    rcases le_or_gt m (-(2 : ℝ) ^ i + 1) with hm_le | hm_gt
    · exact false_of_left_zero_right_ge hh hε0 hdist hl.le hsq
        (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne (hEqX' ⟨hx_low.trans ht1.le, ht2.trans_le hm_le⟩) hXY)
        hEqY (by linarith) le_rfl hy_le (by linarith) le_rfl (by linarith)
    · exact false_of_right_zero_left_ge hh hε0 hdist hl.le hsq
        (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne (hEqY ⟨hm_gt.le.trans ht1.le, ht2.trans_le hy_le⟩)
          hXY.symm)
        hEqX' (by linarith) hx_low le_rfl le_rfl hm_gt.le (by linarith)
  · rcases lt_or_ge m (-(2 : ℝ) ^ (i - 1) + 1) with hm_lt | hm_ge
    · rcases lt_or_ge (-(2 : ℝ) ^ (i - 1) + 1 + ε) y with hy_eps | hy_le_eps
      · refine false_of_left_zero_right_ge hh hε0 hdist hl.le hsq (fun t ⟨ht1, ht2⟩ ↦ ?_)
          hEqZ' (le_min hy_gt.le (by linarith)) le_rfl (min_le_right _ _) hm_lt.le
          (min_le_left _ _) ?_
        · rcases lt_or_ge t (-(2 : ℝ) ^ i + 1) with ht_mid | ht_mid
          · exact ne_of_eq_of_ne (hEqX' ⟨hx_low.trans ht1.le, ht_mid⟩) hXZ
          · exact ne_of_eq_of_ne (hEqY ⟨ht_mid, ht2.trans hm_lt⟩) hYZ
        · rcases min_cases y (-(2 : ℝ) ^ (i - 2) + 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
            rw [hmin] <;> linarith
      · have hx_lt_eps : x < -(2 : ℝ) ^ i + 1 - ε := by
          rcases hnot2 with h2 | h2 <;> [exact h2; linarith]
        have hy_below : y < -(2 : ℝ) ^ (i - 2) + 1 := by linarith
        rcases le_or_gt m (-(2 : ℝ) ^ i + 1) with hm_le | hm_gt2
        · exact false_of_left_zero_right_ge hh hε0 hdist hl.le hsq
            (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne
              (hEqX' ⟨hx_low.trans ht1.le, ht2.trans_le hm_le⟩) hXY)
            hEqY (by linarith) le_rfl le_rfl hm_le hy_gt.le (by linarith)
        · refine false_of_right_zero_left_ge hh hε0 hdist hl.le hsq (fun t ⟨ht1, ht2⟩ ↦ ?_)
            hEqX' (by linarith) hx_low le_rfl le_rfl hm_gt2.le (by linarith)
          rcases lt_or_ge t (-(2 : ℝ) ^ (i - 1) + 1) with ht_hi | ht_hi
          · exact ne_of_eq_of_ne (hEqY ⟨hm_gt2.le.trans ht1.le, ht_hi⟩) hXY.symm
          · exact ne_of_eq_of_ne (hEqZ' ⟨ht_hi, ht2.trans hy_below⟩) hXZ.symm
    · have hy_bound : y < (2 : ℝ) ^ (i + 1) - 1 := by
        have : y = 2 * m - x := by simp [x, y]; ring
        linarith
      rcases le_or_gt y ((2 : ℝ) ^ i - 1) with hy_le | hy_gt2
      · have hYL : (2 : ℝ) ^ (i - 1) ≤ colourLeft Y (Icc x y) dyadicBaseColouring := by
          rw [colourLeft_Icc_mid hl.le]
          have h1 := le_volume_real_inter_Icc_of_eqOn hEqY (by linarith) le_rfl le_rfl
            hx_high.le hm_ge
          linarith
        have hYR : colourRight Y (Icc x y) dyadicBaseColouring ≤
            (3 / 7 : ℝ) * (2 : ℝ) ^ (i - 1) := by
          rw [colourRight_Icc_mid hl.le]
          have hsum := volume_real_inter_Icc_le_left_add_right (dyadicBaseColouring ⁻¹' {Y})
            (by linarith : m ≤ y) hm_ge hy_le (L := i - 1) (R := i)
          have hL_eq : Y = dyadicLeftColour ((i - 1) + 1) := by
            simp [Y, show i - 1 + 1 = i by omega]
          have hL_ray := (left_ray_measure_le (i - 1)).2.1
          rw [← hL_eq] at hL_ray
          have hR_eq : Y = dyadicRightColour (i + 1) := by
            simpa [Y] using dyadicLeftColour_eq_dyadicRightColour i
          have hR_ray := (right_ray_measure_le i).2.1
          rw [← hR_eq] at hR_ray
          linarith
        refine not_isAbelianSquare_of_imbalance_base hh hε0 hdist (X := Y) ?_ hsq
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hEqZ_right : EqOn dyadicBaseColouring (fun _ ↦ Z)
            (Ico ((2 : ℝ) ^ (i - 1) - 1) ((2 : ℝ) ^ i - 1)) := by
          have heqC : Z = dyadicRightColour i := by
            have h1 := dyadicRightColour_eq_dyadicLeftColour i
            have h2 := dyadicLeftColour_add_three (i - 1)
            rw [show i - 1 + 3 = i + 2 by omega] at h2
            exact (h1.trans h2).symm
          rw [heqC]
          exact dyadicBaseColouring_eqOn_right (i := i) (by omega)
        have hZR : (2 : ℝ) ^ (i - 1) ≤ colourRight Z (Icc x y) dyadicBaseColouring := by
          rw [colourRight_Icc_mid hl.le]
          have hm_le : m ≤ (2 : ℝ) ^ (i - 1) - 1 := by linarith
          have h1 := le_volume_real_inter_Icc_of_eqOn hEqZ_right (a := m) (b := m + l)
            (by linarith) le_rfl le_rfl hm_le hy_gt2.le
          linarith
        have hZL : colourLeft Z (Icc x y) dyadicBaseColouring ≤
            (4 / 7 : ℝ) * (2 : ℝ) ^ (i - 1) := by
          rw [colourLeft_Icc_mid hl.le]
          have hsum := volume_real_inter_Icc_le_left_add_right (dyadicBaseColouring ⁻¹' {Z})
            (by linarith : x ≤ m) hx_low (by linarith : m ≤ (2 : ℝ) ^ 0 - 1)
            (L := i + 1) (R := 0)
          have hL_eq : Z = dyadicLeftColour ((i + 1) + 1) := by
            have h2 := dyadicLeftColour_add_three (i - 1)
            rw [show i - 1 + 3 = i + 1 + 1 by omega] at h2
            exact h2.symm
          have hL_ray := (left_ray_measure_le (i + 1)).2.1
          rw [← hL_eq] at hL_ray
          have hR_zero : volume.real (dyadicBaseColouring ⁻¹' {Z} ∩
              Ico 0 ((2 : ℝ) ^ 0 - 1)) = 0 := by norm_num
          have hpow_up : (2 : ℝ) ^ (i + 1) = 4 * (2 : ℝ) ^ (i - 1) := by
            rw [show i + 1 = (i - 1) + 2 by omega, pow_add]; ring
          linarith
        refine not_isAbelianSquare_of_imbalance_base hh hε0 hdist (X := Z) ?_ hsq
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith

private lemma case_central {h : ℝ → Colour} (hh : NullMeasurable h volume) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {m l : ℝ} (hl : 0 < l) (hx3 : -3 ≤ m - l) (hy3 : m + l ≤ 3)
    (hsq : IsAbelianSquare h (Icc (m - l) (m + l))) :
    Icc (m - l) (m + l) ⊆ expandIcc (Icc (-1) 2) ε ∨
      Icc (m - l) (m + l) ⊆ expandIcc (Icc (-3) (-1)) ε ∨
      Icc (m - l) (m + l) ⊆ expandIcc (Icc 1 3) ε := by
  set x := m - l
  set y := m + l
  by_contra hnone; push Not at hnone
  rcases hnone with ⟨hnotM, hnotL, hnotR⟩
  rw [expandIcc_Icc (by norm_num : (-1 : ℝ) ≤ 2), Icc_subset_Icc_iff (by linarith : x ≤ y),
    not_and_or, not_le, not_le] at hnotM
  rw [expandIcc_Icc (by norm_num : (-3 : ℝ) ≤ -1), Icc_subset_Icc_iff (by linarith : x ≤ y),
    not_and_or, not_le, not_le] at hnotL
  rw [expandIcc_Icc (by norm_num : (1 : ℝ) ≤ 3), Icc_subset_Icc_iff (by linarith : x ≤ y),
    not_and_or, not_le, not_le] at hnotR
  have hy_gt : -1 + ε < y := by rcases hnotL with hL | hL <;> [linarith; exact hL]
  have hx_lt : x < 1 - ε := by rcases hnotR with hR | hR <;> [exact hR; linarith]
  have hG : EqOn dyadicBaseColouring (fun _ ↦ .G) (Ico (-3) (-1)) := by
    have h1 := dyadicBaseColouring_eqOn_left (i := 2) (by omega); norm_num at h1; exact h1
  have hB1 : EqOn dyadicBaseColouring (fun _ ↦ .B) (Ico (-1) 0) := by
    have h1 := dyadicBaseColouring_eqOn_left (i := 1) (by omega); norm_num at h1; exact h1
  have hR1 : EqOn dyadicBaseColouring (fun _ ↦ .R) (Ico 0 1) := by
    have h1 := dyadicBaseColouring_eqOn_right (i := 1) (by omega); norm_num at h1; exact h1
  have hB2 : EqOn dyadicBaseColouring (fun _ ↦ .B) (Ico 1 3) := by
    have h1 := dyadicBaseColouring_eqOn_right (i := 2) (by omega); norm_num at h1; exact h1
  rcases le_or_gt m (-1) with hm1 | hm1
  · refine false_of_left_zero_right_ge hh hε0 hdist hl.le hsq
      (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne (hG ⟨hx3.trans ht1.le, ht2.trans_le hm1⟩)
        (by decide : Colour.G ≠ Colour.B))
      hB1 (le_min (by norm_num) (by linarith)) le_rfl (min_le_left _ _) hm1 (min_le_right _ _) ?_
    rcases min_cases 0 y with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> linarith
  · rcases le_or_gt m 1 with hm2 | hm2
    · rcases hnotM with hxM | hyM
      · refine false_of_right_zero_left_ge hh hε0 hdist hl.le hsq (fun t ⟨ht1, ht2⟩ ↦ ?_)
          hG (by linarith) hx3 le_rfl le_rfl hm1.le (by linarith)
        rcases lt_or_ge t 0 with ht0 | ht0
        · exact ne_of_eq_of_ne (hB1 ⟨(hm1.trans ht1).le, ht0⟩)
            (by decide : Colour.B ≠ Colour.G)
        · rcases lt_or_ge t 1 with ht1' | ht1'
          · exact ne_of_eq_of_ne (hR1 ⟨ht0, ht1'⟩) (by decide : Colour.R ≠ Colour.G)
          · exact ne_of_eq_of_ne (hB2 ⟨ht1', ht2.trans_le hy3⟩)
              (by decide : Colour.B ≠ Colour.G)
      · have hBR : y - 1 ≤ colourRight .B (Icc x y) dyadicBaseColouring := by
          rw [colourRight_Icc_mid hl.le]
          exact le_volume_real_inter_Icc_of_eqOn hB2 (by linarith) le_rfl hy3 hm2 (by linarith)
        have hBL : colourLeft .B (Icc x y) dyadicBaseColouring ≤ 1 := by
          rw [colourLeft_Icc_mid hl.le]
          have hsub : dyadicBaseColouring ⁻¹' {.B} ∩ Icc x m ⊆ Ico (-1) 0 ∪ {m} := by
            rintro t ⟨ht, hxt, htm⟩
            rcases eq_or_lt_of_le htm with rfl | ht_lt
            · exact Or.inr (mem_singleton _)
            · have ht_val : dyadicBaseColouring t = .B := mem_singleton_iff.mp ht
              by_contra hnot
              simp only [mem_union, mem_Ico, mem_singleton_iff, not_or, not_and, not_lt] at hnot
              rcases lt_or_ge t (-1) with ht1 | ht1
              · have := hG ⟨hx3.trans hxt, ht1⟩; simp_all
              · have := hR1 ⟨hnot.1 ht1, ht_lt.trans_le hm2⟩; simp_all
          have hfin : volume (Ico (-1 : ℝ) 0 ∪ {m}) ≠ ⊤ :=
            ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_Ico_lt_top.ne, by
              rw [Real.volume_singleton]; exact ENNReal.zero_ne_top⟩) (measure_union_le _ _)
          calc volume.real (dyadicBaseColouring ⁻¹' {.B} ∩ Icc x m)
              ≤ volume.real (Ico (-1 : ℝ) 0 ∪ {m}) := measureReal_mono hsub hfin
            _ ≤ volume.real (Ico (-1 : ℝ) 0) + volume.real ({m} : Set ℝ) :=
                measureReal_union_le _ _
            _ = 1 := by
                rw [Real.volume_real_Ico_of_le (by norm_num), Measure.real,
                  Real.volume_singleton, ENNReal.toReal_zero]
                norm_num
        refine not_isAbelianSquare_of_imbalance_base hh hε0 hdist (X := .B) ?_ hsq
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    · refine false_of_right_zero_left_ge hh hε0 hdist hl.le hsq
        (fun t ⟨ht1, ht2⟩ ↦ ne_of_eq_of_ne (hB2 ⟨(hm2.trans ht1).le, ht2.trans_le hy3⟩)
          (by decide : Colour.B ≠ Colour.R))
        hR1 (max_le (by linarith) (by norm_num)) (le_max_right _ _) le_rfl
        (le_max_left _ _) hm2.le ?_
      rcases max_cases x 0 with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax] <;> linarith

/-! ### Main localization lemma (`lem:base-col-R`) -/

/-- Localization of abelian squares near `dyadicBaseColouring` (Lemma `lem:base-col-R`,
Equation `eq:intervals-big`): if $h : \mathbb{R} \to \{R, G, B\}$ is Lebesgue measurable with
$d_{\mathbb{R}}(h, g) \le \varepsilon < 1/2$, then every abelian square $U$ of $h$ is contained in
$[-1, 2] \pm \varepsilon$, $[-2^i + 1, -2^{i-1} + 1] \pm \varepsilon$, or
$[2^{i-1} - 1, 2^i - 1] \pm \varepsilon$ for some $i \ge 2$. -/
theorem exists_subset_baseInterval_of_isAbelianSquare
    {h : ℝ → Colour} (hh : NullMeasurable h volume) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hdist : distReal h dyadicBaseColouring ≤ ENNReal.ofReal ε)
    {U : Set ℝ} (hU : IsAbelianSquare h U) :
    U ⊆ expandIcc (Icc (-1) 2) ε ∨
      ∃ i : ℕ, 2 ≤ i ∧
        (U ⊆ expandIcc (Icc (-(2 : ℝ) ^ i + 1) (-(2 : ℝ) ^ (i - 1) + 1)) ε ∨
          U ⊆ expandIcc (Icc ((2 : ℝ) ^ (i - 1) - 1) ((2 : ℝ) ^ i - 1)) ε) := by
  obtain ⟨m, l, hl, rfl, -⟩ := hU.exists_mid_len
  by_cases h1 : 0 ≤ m ∧ 3 < m + l
  · obtain ⟨i, hi2, hsub⟩ := case_right_big hh hε0 hε hdist hl h1.1 h1.2 hU
    exact Or.inr ⟨i, hi2, Or.inr hsub⟩
  · by_cases h2 : m < 0 ∧ m - l < -3
    · obtain ⟨i, hi2, hsub⟩ := case_left_big hh hε0 hε hdist hl h2.1 h2.2 hU
      exact Or.inr ⟨i, hi2, Or.inl hsub⟩
    · have hx3 : -3 ≤ m - l := by
        rcases lt_or_ge m 0 with hm0 | hm0
        · by_contra hlt; exact h2 ⟨hm0, by linarith⟩
        · have hm_le : m + l ≤ 3 := by by_contra hgt; exact h1 ⟨hm0, by linarith⟩
          linarith
      have hy3 : m + l ≤ 3 := by
        rcases lt_or_ge m 0 with hm0 | hm0
        · linarith
        · by_contra hgt; exact h1 ⟨hm0, by linarith⟩
      rcases case_central hh hε0 hε hdist hl hx3 hy3 hU with hM | hL | hR
      · exact Or.inl hM
      · refine Or.inr ⟨2, le_rfl, Or.inl ?_⟩
        have ha : (-(2 : ℝ) ^ 2 + 1 : ℝ) = -3 := by norm_num
        have hb : (-(2 : ℝ) ^ (2 - 1) + 1 : ℝ) = -1 := by norm_num
        rwa [ha, hb]
      · refine Or.inr ⟨2, le_rfl, Or.inr ?_⟩
        have ha : ((2 : ℝ) ^ (2 - 1) - 1 : ℝ) = 1 := by norm_num
        have hb : ((2 : ℝ) ^ 2 - 1 : ℝ) = 3 := by norm_num
        rwa [ha, hb]

end Papers.arxiv_2610_28376
