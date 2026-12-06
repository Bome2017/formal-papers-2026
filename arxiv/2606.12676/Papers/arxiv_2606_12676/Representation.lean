module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
public import Papers.arxiv_2606_12676.Separation
public import Papers.arxiv_2606_12676.Separoids
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Effective Rational Representation and Geometric Completeness

This module formalizes Section 4.1 (Lemma 4.2, Theorem 4.3, Corollary 4.6) and the rational-height
and generating-point bounds of Proposition 3.7 of Alpay and Basaran (`arXiv:2606.12676`):

## Main results

* `achievableAverages_eq_Iic`, `achievableAverages_eq_Ici`, `achievableAverages_eq_univ`, and
  `exists_rational_admissible_target` (Lemma 4.2, `lem:onecoordinate`): exact classification of
  achievable averages and bounded-height rational realization.
* `effectiveScene`, `effective_representation`, and `effective_point_and_bit_bounds`
  (Theorem 4.3 `thm:representation` and the fourth bullet of Proposition 3.7 `prop:effective`):
  rational polytope realization in `ℝ^k` (`k = |M_Σ|`) with `1 + #{P ∈ R_Σ : e ∈ supp(P)}`
  generators per body, denominators `1 ≤ q ≤ n`, numerators `|p| ≤ n(2n + 1)`, and uniform
  bilateral margin `μ ≥ 2`.
* `realizable_iff_apartness` and `entailsGeo_iff_entailsSep` (Corollary 4.6, `cor:invariance`).
-/

public section

namespace Papers.arxiv_2606_12676

open scoped ENNReal

/-! ### Lemma 4.2: One-coordinate averaging (`lem:onecoordinate`) -/

/-- Side constraint for a coordinate in the effective representation construction (Lemma 4.2). -/
inductive SideType where
  /-- Constrained to `(-∞, -1]`. -/
  | neg
  /-- Constrained to `[1, ∞)`. -/
  | pos
  /-- Unconstrained in `ℝ`. -/
  | free
deriving DecidableEq

/-- An assignment `f : X → ℝ` is admissible for `s : X → SideType` when negative entries lie in
`(-∞, -1]` and positive entries lie in `[1, ∞)` (Lemma 4.2). -/
def SideType.Admissible {X : Type*} (s : X → SideType) (f : X → ℝ) : Prop :=
  ∀ x, (s x = .neg → f x ≤ -1) ∧ (s x = .pos → 1 ≤ f x)

/-- The set `I(X)` of averages of admissible real assignments on a finite set `X` (Lemma 4.2). -/
def achievableAverages {X : Type*} [Fintype X] (s : X → SideType) : Set ℝ :=
  {a | ∃ f : X → ℝ, SideType.Admissible s f ∧ (∑ x, f x) / (Fintype.card X : ℝ) = a}

/-- **Lemma 4.2 (pure negative case)**: if all members are negative, `I(X) = (-∞, -1]`. -/
theorem achievableAverages_eq_Iic {X : Type*} [Fintype X] [Nonempty X]
    {s : X → SideType} (hneg : ∀ x, s x = .neg) :
    achievableAverages s = Set.Iic (-1 : ℝ) := by
  ext a
  simp only [achievableAverages, Set.mem_ofPred_eq, Set.mem_Iic]
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [div_le_iff₀ hpos]
    calc ∑ x, f x ≤ ∑ _x : X, (-1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ (hf x).1 (hneg x)
      _ = -1 * (Fintype.card X : ℝ) := by simp
  · intro ha
    refine ⟨fun _ ↦ a, fun x ↦ ⟨fun _ ↦ ha, fun h ↦ by rw [hneg x] at h; cases h⟩, ?_⟩
    simp [mul_div_cancel_left₀ a hpos.ne']

/-- **Lemma 4.2 (pure positive case)**: if all members are positive, `I(X) = [1, ∞)`. -/
theorem achievableAverages_eq_Ici {X : Type*} [Fintype X] [Nonempty X]
    {s : X → SideType} (hposAll : ∀ x, s x = .pos) :
    achievableAverages s = Set.Ici (1 : ℝ) := by
  ext a
  simp only [achievableAverages, Set.mem_ofPred_eq, Set.mem_Ici]
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [le_div_iff₀ hpos]
    calc 1 * (Fintype.card X : ℝ) = ∑ _x : X, (1 : ℝ) := by simp
      _ ≤ ∑ x, f x := Finset.sum_le_sum fun x _ ↦ (hf x).2 (hposAll x)
  · intro ha
    refine ⟨fun _ ↦ a, fun x ↦ ⟨fun h ↦ (by rw [hposAll x] at h; cases h), fun _ ↦ ha⟩, ?_⟩
    simp [mul_div_cancel_left₀ a hpos.ne']

private lemma card_partition_sideType {X : Type*} [Fintype X] (s : X → SideType) :
    (Finset.univ.filter fun x ↦ s x = .neg).card +
      (Finset.univ.filter fun x ↦ s x = .pos).card +
      (Finset.univ.filter fun x ↦ s x = .free).card = Fintype.card X := by
  classical
  have hdisj1 : Disjoint (Finset.univ.filter fun x ↦ s x = .neg)
      (Finset.univ.filter fun x ↦ s x = .pos) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; rw [h1] at h2; cases h2
  have hdisj2 : Disjoint
      ((Finset.univ.filter fun x ↦ s x = .neg) ∪ (Finset.univ.filter fun x ↦ s x = .pos))
      (Finset.univ.filter fun x ↦ s x = .free) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with h | h <;> rw [h] at hx2 <;> cases hx2
  have hunion : ((Finset.univ.filter fun x ↦ s x = .neg) ∪
      (Finset.univ.filter fun x ↦ s x = .pos)) ∪
      (Finset.univ.filter fun x ↦ s x = .free) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases s x <;> simp
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
    Finset.card_univ]

private lemma sum_by_sideType {X : Type*} [Fintype X] (s : X → SideType) (a b c : ℝ) :
    (∑ x : X, match s x with | .neg => a | .pos => b | .free => c) =
      ((Finset.univ.filter fun x ↦ s x = .neg).card : ℝ) * a +
      ((Finset.univ.filter fun x ↦ s x = .pos).card : ℝ) * b +
      ((Finset.univ.filter fun x ↦ s x = .free).card : ℝ) * c := by
  have h1 : ∀ x : X, (match s x with | .neg => a | .pos => b | .free => c) =
      (if s x = .neg then a else 0) + (if s x = .pos then b else 0) +
      (if s x = .free then c else 0) := by
    intro x; cases s x <;> simp
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 4.2 (mixed/free case)**: if `X` is neither pure negative nor pure positive, then
`I(X) = ℝ`. -/
theorem achievableAverages_eq_univ {X : Type*} [Fintype X] [Nonempty X]
    {s : X → SideType} (hnotNeg : ¬ ∀ x, s x = .neg) (hnotPos : ¬ ∀ x, s x = .pos) :
    achievableAverages s = Set.univ := by
  ext a
  simp only [achievableAverages, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  set r := (Finset.univ.filter fun x ↦ s x = .neg).card with hr_def
  set p := (Finset.univ.filter fun x ↦ s x = .pos).card with hp_def
  set f := (Finset.univ.filter fun x ↦ s x = .free).card with hf_def
  set m := Fintype.card X
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hf : 0 < f
  · have hfR : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hf)
    let z : ℝ := (a * (m : ℝ) + (r : ℝ) - (p : ℝ)) / (f : ℝ)
    refine ⟨fun x ↦ match s x with | .neg => -1 | .pos => 1 | .free => z,
      fun x ↦ by cases h : s x <;> simp [h], ?_⟩
    rw [sum_by_sideType, ← hr_def, ← hp_def, ← hf_def]
    dsimp only [z]
    field_simp [hfR, hmpos.ne']
    ring
  · have hf0 : f = 0 := Nat.eq_zero_of_not_pos hf
    have hrpos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      apply hnotPos
      intro x
      cases hx : s x
      · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .neg := by simp [hx]
        exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
      · rfl
      · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .free := by simp [hx]
        exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
    have hppos : 0 < p := by
      by_contra hp0
      have hp0' : p = 0 := Nat.eq_zero_of_not_pos hp0
      apply hnotNeg
      intro x
      cases hx : s x
      · rfl
      · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .pos := by simp [hx]
        exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
      · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .free := by simp [hx]
        exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
    by_cases hsign : 0 ≤ a * (m : ℝ) + (r : ℝ) - (p : ℝ)
    · let u : ℝ := (a * (m : ℝ) + (r : ℝ) - (p : ℝ)) / (p : ℝ)
      have hu : 0 ≤ u := div_nonneg hsign (Nat.cast_nonneg p)
      refine ⟨fun x ↦ match s x with | .neg => -1 | .pos => 1 + u | .free => 0,
        fun x ↦ by cases h : s x <;> simp [h, hu], ?_⟩
      rw [sum_by_sideType, ← hr_def, ← hp_def, ← hf_def, hf0]
      dsimp only [u]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      field_simp [hpR, hmpos.ne']
      ring
    · push Not at hsign
      let v : ℝ := ((p : ℝ) - (r : ℝ) - a * (m : ℝ)) / (r : ℝ)
      have hv : 0 ≤ v := div_nonneg (by linarith) (Nat.cast_nonneg r)
      refine ⟨fun x ↦ match s x with | .neg => -1 - v | .pos => 1 | .free => 0,
        fun x ↦ by cases h : s x <;> simp [h, hv], ?_⟩
      rw [sum_by_sideType, ← hr_def, ← hp_def, ← hf_def, hf0]
      dsimp only [v]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      field_simp [hrR, hmpos.ne']
      ring

private lemma rat_den_and_num_bounds {a : ℤ} {b n : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    (ha : a.natAbs ≤ 2 * n) :
    1 ≤ ((a : ℚ) / (b : ℚ)).den ∧
    ((a : ℚ) / (b : ℚ)).den ≤ n ∧
    |(((a : ℚ) / (b : ℚ) : ℚ) : ℝ)| ≤ 2 * (n : ℝ) + 1 ∧
    ((a : ℚ) / (b : ℚ)).num.natAbs ≤ n * (2 * n + 1) := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have h1 : 1 ≤ q.den := q.pos
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have hqb : q * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1' : (q.num : ℚ) / (q.den : ℚ) * (b : ℚ) = (a : ℚ) := by
      rwa [q.num_div_den]
    have h2' : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hden0] at h1'
      exact h1'
    exact_mod_cast h2'
  have hmul : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using this
  have hden_dvd : q.den ∣ b := by
    have hdvd : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hden_le : q.den ≤ n := (Nat.le_of_dvd hb hden_dvd).trans hbn
  have habs : |(q : ℝ)| ≤ 2 * (n : ℝ) + 1 := by
    have hqr : (q : ℝ) = (a : ℝ) / (b : ℝ) := by simp [q]
    rw [hqr, abs_div, Nat.abs_cast]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have haR : |(a : ℝ)| ≤ 2 * (n : ℝ) := by
      have hnat : (a.natAbs : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast ha
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simpa using hnat
    calc |(a : ℝ)| / (b : ℝ) ≤ |(a : ℝ)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hb1
      _ = |(a : ℝ)| := div_one _
      _ ≤ 2 * (n : ℝ) + 1 := by linarith
  have hnum : q.num.natAbs ≤ n * (2 * n + 1) := by
    have hle1 : q.num.natAbs ≤ a.natAbs := by
      have h1' : q.num.natAbs * b ≤ a.natAbs * b := by
        rw [hmul]
        exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hb hden_dvd)
      exact Nat.le_of_mul_le_mul_right h1' hb
    have hnpos : 1 ≤ n := hb.trans_le hbn
    calc q.num.natAbs ≤ a.natAbs := hle1
      _ ≤ 2 * n := ha
      _ ≤ 1 * (2 * n + 1) := by omega
      _ ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hnpos
  exact ⟨h1, hden_le, habs, hnum⟩

private lemma int_natAbs_le_of_bounds {a : ℤ} {k : ℕ} (h1 : -(k : ℤ) ≤ a) (h2 : a ≤ (k : ℤ)) :
    a.natAbs ≤ k := by
  have habs : |a| ≤ (k : ℤ) := abs_le.mpr ⟨h1, h2⟩
  exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using habs)

/-- **Lemma 4.2 (rational height bound, `lem:onecoordinate`)**: for every target
`τ ∈ {-1, 0, 1}` with `τ ∈ I(X)` and `|X| ≤ n`, there exists an admissible rational assignment
achieving average `τ` with denominators `1 ≤ q ≤ n`, absolute values `≤ 2n + 1`, and numerators
`|p| ≤ n(2n + 1)`. -/
theorem exists_rational_admissible_target {X : Type*} [Fintype X] [Nonempty X] {n : ℕ}
    (hn : Fintype.card X ≤ n) (s : X → SideType) {τ : ℤ}
    (hτ : τ = -1 ∨ τ = 0 ∨ τ = 1) (hmem : (τ : ℝ) ∈ achievableAverages s) :
    ∃ q : X → ℚ,
      SideType.Admissible s (fun x ↦ (q x : ℝ)) ∧
      (∑ x : X, (q x : ℝ)) / (Fintype.card X : ℝ) = (τ : ℝ) ∧
      ∀ x, 1 ≤ (q x).den ∧ (q x).den ≤ n ∧ |(q x : ℝ)| ≤ 2 * (n : ℝ) + 1 ∧
        (q x).num.natAbs ≤ n * (2 * n + 1) := by
  set r := (Finset.univ.filter fun x ↦ s x = .neg).card with hr_def
  set p := (Finset.univ.filter fun x ↦ s x = .pos).card with hp_def
  set f := (Finset.univ.filter fun x ↦ s x = .free).card with hf_def
  set m := Fintype.card X
  have hmpos : 0 < m := Fintype.card_pos
  have hnpos : 1 ≤ n := hmpos.trans_le hn
  have hpart : r + p + f = m := card_partition_sideType s
  have hconst_bds : ∀ c : ℤ, c = -1 ∨ c = 0 ∨ c = 1 →
      1 ≤ (c : ℚ).den ∧ (c : ℚ).den ≤ n ∧ |((c : ℚ) : ℝ)| ≤ 2 * (n : ℝ) + 1 ∧
        (c : ℚ).num.natAbs ≤ n * (2 * n + 1) := by
    intro c hc
    have hden : (c : ℚ).den = 1 := Rat.den_intCast c
    have hnum : (c : ℚ).num = c := Rat.num_intCast c
    rw [hden, hnum]
    refine ⟨le_rfl, hnpos, ?_, ?_⟩
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rcases hc with rfl | rfl | rfl <;>
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Rat.cast_neg, Rat.cast_one,
          Rat.cast_zero, abs_neg, abs_one, abs_zero] <;> linarith
    · rcases hc with rfl | rfl | rfl <;>
        exact le_trans (by decide : _ ≤ 1 * (2 * 1 + 1)) (by nlinarith)
  by_cases hneg : ∀ x, s x = .neg
  · have hτle : (τ : ℝ) ≤ -1 := by
      rw [achievableAverages_eq_Iic hneg] at hmem; exact hmem
    have hτeq : τ = -1 := by
      rcases hτ with rfl | rfl | rfl
      · rfl
      · norm_num at hτle
      · norm_num at hτle
    subst hτeq
    refine ⟨fun _ ↦ -1, fun x ↦ ⟨fun _ ↦ by norm_num, fun h ↦ by rw [hneg x] at h; cases h⟩,
      ?_, fun _ ↦ hconst_bds (-1) (Or.inl rfl)⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
    simp [m, hm0]
  · by_cases hposAll : ∀ x, s x = .pos
    · have hτge : (1 : ℝ) ≤ (τ : ℝ) := by
        rw [achievableAverages_eq_Ici hposAll] at hmem; exact hmem
      have hτeq : τ = 1 := by
        rcases hτ with rfl | rfl | rfl
        · norm_num at hτge
        · norm_num at hτge
        · rfl
      subst hτeq
      refine ⟨fun _ ↦ 1,
        fun x ↦ ⟨fun h ↦ (by rw [hposAll x] at h; cases h), fun _ ↦ by norm_num⟩,
        ?_, fun _ ↦ hconst_bds 1 (Or.inr (Or.inr rfl))⟩
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
      simp [m, hm0]
    · by_cases hf : 0 < f
      · set numZ : ℤ := τ * (m : ℤ) + (r : ℤ) - (p : ℤ)
        have hfR : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
        have hfn : f ≤ n := by omega
        have hnumAbs : numZ.natAbs ≤ 2 * n := by
          apply int_natAbs_le_of_bounds
          · rcases hτ with rfl | rfl | rfl <;> omega
          · rcases hτ with rfl | rfl | rfl <;> omega
        let q : X → ℚ := fun x ↦ match s x with
          | .neg => -1
          | .pos => 1
          | .free => (numZ : ℚ) / (f : ℚ)
        refine ⟨q, fun x ↦ by dsimp only [q]; cases s x <;> simp, ?_, fun x ↦ ?_⟩
        · have hsum : (∑ x : X, (q x : ℝ)) =
            ∑ x : X, match s x with
              | .neg => (-1 : ℝ)
              | .pos => 1
              | .free => (numZ : ℝ) / (f : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ by dsimp only [q]; cases s x <;> simp
          rw [hsum, sum_by_sideType, ← hr_def, ← hp_def, ← hf_def]
          dsimp only [numZ]
          push_cast
          field_simp [hfR, hmR]
          ring
        · dsimp only [q]
          cases hx : s x
          · exact hconst_bds (-1) (Or.inl rfl)
          · exact hconst_bds 1 (Or.inr (Or.inr rfl))
          · exact rat_den_and_num_bounds hf hfn hnumAbs
      · have hf0 : f = 0 := Nat.eq_zero_of_not_pos hf
        have hrpos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
          apply hposAll
          intro x
          cases hx : s x
          · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .neg := by simp [hx]
            exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
          · rfl
          · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .free := by simp [hx]
            exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
        have hppos : 0 < p := by
          by_contra hp0
          have hp0' : p = 0 := Nat.eq_zero_of_not_pos hp0
          apply hneg
          intro x
          cases hx : s x
          · rfl
          · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .pos := by simp [hx]
            exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
          · have hmem : x ∈ Finset.univ.filter fun y ↦ s y = .free := by simp [hx]
            exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
        have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
        by_cases hsign : 0 ≤ τ * (m : ℤ) + (r : ℤ) - (p : ℤ)
        · set aZ : ℤ := τ * (m : ℤ) + (r : ℤ)
          have haAbs : aZ.natAbs ≤ 2 * n := by
            apply int_natAbs_le_of_bounds
            · rcases hτ with rfl | rfl | rfl <;> omega
            · rcases hτ with rfl | rfl | rfl <;> omega
          have hge1 : (1 : ℝ) ≤ (aZ : ℝ) / (p : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr hppos)]
            have : (p : ℤ) ≤ aZ := by omega
            exact_mod_cast this
          let q : X → ℚ := fun x ↦ match s x with
            | .neg => -1
            | .pos => (aZ : ℚ) / (p : ℚ)
            | .free => 0
          refine ⟨q, fun x ↦ by dsimp only [q]; cases s x <;> simp [hge1], ?_, fun x ↦ ?_⟩
          · have hsum : (∑ x : X, (q x : ℝ)) =
              ∑ x : X, match s x with
                | .neg => (-1 : ℝ)
                | .pos => (aZ : ℝ) / (p : ℝ)
                | .free => 0 :=
              Finset.sum_congr rfl fun x _ ↦ by dsimp only [q]; cases s x <;> simp
            rw [hsum, sum_by_sideType, ← hr_def, ← hp_def, ← hf_def, hf0]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            dsimp only [aZ]
            push_cast
            field_simp [hpR, hmR]
            ring
          · dsimp only [q]
            cases hx : s x
            · exact hconst_bds (-1) (Or.inl rfl)
            · exact rat_den_and_num_bounds hppos (by omega) haAbs
            · exact hconst_bds 0 (Or.inr (Or.inl rfl))
        · push Not at hsign
          set aZ : ℤ := τ * (m : ℤ) - (p : ℤ)
          have haAbs : aZ.natAbs ≤ 2 * n := by
            apply int_natAbs_le_of_bounds
            · rcases hτ with rfl | rfl | rfl <;> omega
            · rcases hτ with rfl | rfl | rfl <;> omega
          have hle1 : (aZ : ℝ) / (r : ℝ) ≤ -1 := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hrpos)]
            have : aZ ≤ -(r : ℤ) := by omega
            exact_mod_cast (by linarith : (aZ : ℤ) ≤ -1 * (r : ℤ))
          let q : X → ℚ := fun x ↦ match s x with
            | .neg => (aZ : ℚ) / (r : ℚ)
            | .pos => 1
            | .free => 0
          refine ⟨q, fun x ↦ by dsimp only [q]; cases s x <;> simp [hle1], ?_, fun x ↦ ?_⟩
          · have hsum : (∑ x : X, (q x : ℝ)) =
              ∑ x : X, match s x with
                | .neg => (aZ : ℝ) / (r : ℝ)
                | .pos => 1
                | .free => 0 :=
              Finset.sum_congr rfl fun x _ ↦ by dsimp only [q]; cases s x <;> simp
            rw [hsum, sum_by_sideType, ← hr_def, ← hp_def, ← hf_def, hf0]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            dsimp only [aZ]
            push_cast
            field_simp [hrR, hmR]
            ring
          · dsimp only [q]
            cases hx : s x
            · exact rat_den_and_num_bounds hrpos (by omega) haAbs
            · exact hconst_bds 1 (Or.inr (Or.inr rfl))
            · exact hconst_bds 0 (Or.inr (Or.inl rfl))

/-! ### Theorem 4.3: Effective rational representation (`thm:representation`) -/

section EffectiveRep

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Chosen ordered representative of each unordered maximal bilateral separation of `S`. -/
private noncomputable def maxRep (S : ApartnessSeparoid E) :
    Fin S.maximalSeparations.card → DisjointPair E :=
  fun i ↦
    let eM := (S.maximalSeparations.equivFin).symm i
    Classical.choose ((S.mem_maximalSeparations_iff).mp eM.2)

private lemma maxRep_spec (S : ApartnessSeparoid E) (i : Fin S.maximalSeparations.card) :
    S.IsMaximalBilateral (maxRep S i) ∧
      (maxRep S i).toSym2 = ((S.maximalSeparations.equivFin).symm i).1 :=
  Classical.choose_spec
    ((S.mem_maximalSeparations_iff).mp ((S.maximalSeparations.equivFin).symm i).2)

/-- Chosen ordered representative of each unordered minimal Radon partition of `S`. -/
private noncomputable def radonRep (S : ApartnessSeparoid E) :
    Fin S.minimalRadons.card → DisjointPair E :=
  fun j ↦
    let eR := (S.minimalRadons.equivFin).symm j
    Classical.choose ((S.mem_minimalRadons_iff).mp eR.2)

private lemma radonRep_spec (S : ApartnessSeparoid E) (j : Fin S.minimalRadons.card) :
    S.IsMinimalRadon (radonRep S j) ∧
      (radonRep S j).toSym2 = ((S.minimalRadons.equivFin).symm j).1 :=
  Classical.choose_spec
    ((S.mem_minimalRadons_iff).mp ((S.minimalRadons.equivFin).symm j).2)

private lemma radonRep_left_nonempty (S : ApartnessSeparoid E) (j : Fin S.minimalRadons.card) :
    Nonempty {a // a ∈ (radonRep S j).left} := by
  have hP := (S.isMinimalRadon_iff _).mp (radonRep_spec S j).1
  have hbi := DisjointPair.isBilateral_iff.mp (S.isBilateral_of_cross hP.1)
  exact ⟨⟨hbi.1.choose, hbi.1.choose_spec⟩⟩

private lemma radonRep_right_nonempty (S : ApartnessSeparoid E) (j : Fin S.minimalRadons.card) :
    Nonempty {b // b ∈ (radonRep S j).right} := by
  have hP := (S.isMinimalRadon_iff _).mp (radonRep_spec S j).1
  have hbi := DisjointPair.isBilateral_iff.mp (S.isBilateral_of_cross hP.1)
  exact ⟨⟨hbi.2.choose, hbi.2.choose_spec⟩⟩

private noncomputable def coordSide (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (e : E) : SideType :=
  if e ∈ (maxRep S i).left then .neg
  else if e ∈ (maxRep S i).right then .pos
  else .free

private noncomputable def commonTarget (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) : ℤ :=
  if (radonRep S j).left ⊆ (maxRep S i).left ∨ (radonRep S j).right ⊆ (maxRep S i).left then -1
  else if (radonRep S j).left ⊆ (maxRep S i).right ∨ (radonRep S j).right ⊆ (maxRep S i).right
    then 1
  else 0

private lemma commonTarget_mem_both (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    (commonTarget S i j = -1 ∨ commonTarget S i j = 0 ∨ commonTarget S i j = 1) ∧
    (commonTarget S i j : ℝ) ∈
      achievableAverages (fun a : {a // a ∈ (radonRep S j).left} ↦ coordSide S i a.1) ∧
    (commonTarget S i j : ℝ) ∈
      achievableAverages (fun b : {b // b ∈ (radonRep S j).right} ↦ coordSide S i b.1) := by
  have hM := (S.isMaximalBilateral_iff _).mp (maxRep_spec S i).1
  have hP := (S.isMinimalRadon_iff _).mp (radonRep_spec S j).1
  have hPbi := DisjointPair.isBilateral_iff.mp (S.isBilateral_of_cross hP.1)
  have := radonRep_left_nonempty S j
  have := radonRep_right_nonempty S j
  have hdisjM := (maxRep S i).disjoint
  have hside_neg : ∀ (A : Finset E), (∀ a : {x // x ∈ A}, coordSide S i a.1 = .neg) ↔
      A ⊆ (maxRep S i).left := by
    intro A
    constructor
    · intro h x hx
      have hx' := h ⟨x, hx⟩
      dsimp only [coordSide] at hx'
      by_contra hn
      rw [ite_eq_right_iff.mpr (fun hL ↦ absurd hL hn)] at hx'
      split_ifs at hx'
    · intro h ⟨x, hx⟩
      simp [coordSide, h hx]
  have hside_pos : ∀ (A : Finset E), (∀ a : {x // x ∈ A}, coordSide S i a.1 = .pos) ↔
      A ⊆ (maxRep S i).right := by
    intro A
    constructor
    · intro h x hx
      have hx' := h ⟨x, hx⟩
      dsimp only [coordSide] at hx'
      by_cases hL : x ∈ (maxRep S i).left
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hL hn)] at hx'; cases hx'
      · rw [ite_eq_right_iff.mpr (fun hL' ↦ absurd hL' hL)] at hx'
        by_contra hn
        rw [ite_eq_right_iff.mpr (fun hR ↦ absurd hR hn)] at hx'; cases hx'
    · intro h ⟨x, hx⟩
      have hnotL : x ∉ (maxRep S i).left := Finset.disjoint_right.mp hdisjM (h hx)
      simp [coordSide, hnotL, h hx]
  have hnot_opp1 : ¬ ((radonRep S j).left ⊆ (maxRep S i).left ∧
      (radonRep S j).right ⊆ (maxRep S i).right) := by
    rintro ⟨h1, h2⟩
    exact (S.cross_iff _).mp hP.1 (S.subsumption hM.2.1 (DisjointPair.dominates_mk h1 h2))
  have hnot_opp2 : ¬ ((radonRep S j).right ⊆ (maxRep S i).left ∧
      (radonRep S j).left ⊆ (maxRep S i).right) := by
    rintro ⟨h1, h2⟩
    exact (S.cross_iff _).mp hP.1
      (S.subsumption (S.symm _ hM.2.1) (DisjointPair.dominates_mk h2 h1))
  have hnot_bothL : ¬ ((radonRep S j).left ⊆ (maxRep S i).left ∧
      (radonRep S j).left ⊆ (maxRep S i).right) := by
    rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := hPbi.1
    exact Finset.disjoint_left.mp hdisjM (h1 ha) (h2 ha)
  have hnot_bothR : ¬ ((radonRep S j).right ⊆ (maxRep S i).left ∧
      (radonRep S j).right ⊆ (maxRep S i).right) := by
    rintro ⟨h1, h2⟩
    obtain ⟨b, hb⟩ := hPbi.2
    exact Finset.disjoint_left.mp hdisjM (h1 hb) (h2 hb)
  have hmem_one : ∀ (A : Finset E) [Nonempty {x // x ∈ A}] (t : ℤ),
      (A ⊆ (maxRep S i).left → t = -1) →
      (A ⊆ (maxRep S i).right → t = 1) →
      (t : ℝ) ∈ achievableAverages (fun a : {x // x ∈ A} ↦ coordSide S i a.1) := by
    intro A _ t hL hR
    by_cases h1 : ∀ a : {x // x ∈ A}, coordSide S i a.1 = .neg
    · rw [achievableAverages_eq_Iic h1]
      simp [hL ((hside_neg A).mp h1)]
    · by_cases h2 : ∀ a : {x // x ∈ A}, coordSide S i a.1 = .pos
      · rw [achievableAverages_eq_Ici h2]
        simp [hR ((hside_pos A).mp h2)]
      · rw [achievableAverages_eq_univ h1 h2]
        trivial
  have ht_vals : commonTarget S i j = -1 ∨ commonTarget S i j = 0 ∨ commonTarget S i j = 1 := by
    unfold commonTarget
    split_ifs <;> simp
  refine ⟨ht_vals, ?_, ?_⟩
  · refine hmem_one (radonRep S j).left (commonTarget S i j) ?_ ?_
    · intro hsub
      unfold commonTarget
      rw [ite_eq_left_iff]
      intro hn; exact absurd (Or.inl hsub) hn
    · intro hsub
      have hno : ¬ ((radonRep S j).left ⊆ (maxRep S i).left ∨
          (radonRep S j).right ⊆ (maxRep S i).left) := by
        rintro (h | h)
        · exact hnot_bothL ⟨h, hsub⟩
        · exact hnot_opp2 ⟨h, hsub⟩
      unfold commonTarget
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hsub) h)]
  · refine hmem_one (radonRep S j).right (commonTarget S i j) ?_ ?_
    · intro hsub
      unfold commonTarget
      rw [ite_eq_left_iff]
      intro hn; exact absurd (Or.inr hsub) hn
    · intro hsub
      have hno : ¬ ((radonRep S j).left ⊆ (maxRep S i).left ∨
          (radonRep S j).right ⊆ (maxRep S i).left) := by
        rintro (h | h)
        · exact hnot_opp1 ⟨h, hsub⟩
        · exact hnot_bothR ⟨h, hsub⟩
      unfold commonTarget
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hsub) h)]

private lemma anchorLeft_exists (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    ∃ q : {a // a ∈ (radonRep S j).left} → ℚ,
      SideType.Admissible (fun a : {a // a ∈ (radonRep S j).left} ↦ coordSide S i a.1)
        (fun a ↦ (q a : ℝ)) ∧
      (∑ a : {a // a ∈ (radonRep S j).left}, (q a : ℝ)) /
        ((radonRep S j).left.card : ℝ) = (commonTarget S i j : ℝ) ∧
      ∀ a, 1 ≤ (q a).den ∧ (q a).den ≤ Fintype.card E ∧
        |(q a : ℝ)| ≤ 2 * (Fintype.card E : ℝ) + 1 ∧
        (q a).num.natAbs ≤ Fintype.card E * (2 * Fintype.card E + 1) := by
  have := radonRep_left_nonempty S j
  have hcard : Fintype.card {a // a ∈ (radonRep S j).left} ≤ Fintype.card E := by
    rw [Fintype.card_coe]; exact Finset.card_le_univ _
  have hmem := commonTarget_mem_both S i j
  simpa [Fintype.card_coe] using exists_rational_admissible_target hcard
    (fun a : {a // a ∈ (radonRep S j).left} ↦ coordSide S i a.1) hmem.1 hmem.2.1

private noncomputable def anchorLeftRat (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    {a // a ∈ (radonRep S j).left} → ℚ :=
  Classical.choose (anchorLeft_exists S i j)

private lemma anchorLeftRat_spec (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    SideType.Admissible (fun a : {a // a ∈ (radonRep S j).left} ↦ coordSide S i a.1)
      (fun a ↦ (anchorLeftRat S i j a : ℝ)) ∧
    (∑ a : {a // a ∈ (radonRep S j).left}, (anchorLeftRat S i j a : ℝ)) /
      ((radonRep S j).left.card : ℝ) = (commonTarget S i j : ℝ) ∧
    ∀ a, 1 ≤ (anchorLeftRat S i j a).den ∧ (anchorLeftRat S i j a).den ≤ Fintype.card E ∧
      |(anchorLeftRat S i j a : ℝ)| ≤ 2 * (Fintype.card E : ℝ) + 1 ∧
      (anchorLeftRat S i j a).num.natAbs ≤ Fintype.card E * (2 * Fintype.card E + 1) :=
  Classical.choose_spec (anchorLeft_exists S i j)

private lemma anchorRight_exists (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    ∃ q : {b // b ∈ (radonRep S j).right} → ℚ,
      SideType.Admissible (fun b : {b // b ∈ (radonRep S j).right} ↦ coordSide S i b.1)
        (fun b ↦ (q b : ℝ)) ∧
      (∑ b : {b // b ∈ (radonRep S j).right}, (q b : ℝ)) /
        ((radonRep S j).right.card : ℝ) = (commonTarget S i j : ℝ) ∧
      ∀ b, 1 ≤ (q b).den ∧ (q b).den ≤ Fintype.card E ∧
        |(q b : ℝ)| ≤ 2 * (Fintype.card E : ℝ) + 1 ∧
        (q b).num.natAbs ≤ Fintype.card E * (2 * Fintype.card E + 1) := by
  have := radonRep_right_nonempty S j
  have hcard : Fintype.card {b // b ∈ (radonRep S j).right} ≤ Fintype.card E := by
    rw [Fintype.card_coe]; exact Finset.card_le_univ _
  have hmem := commonTarget_mem_both S i j
  simpa [Fintype.card_coe] using exists_rational_admissible_target hcard
    (fun b : {b // b ∈ (radonRep S j).right} ↦ coordSide S i b.1) hmem.1 hmem.2.2

private noncomputable def anchorRightRat (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    {b // b ∈ (radonRep S j).right} → ℚ :=
  Classical.choose (anchorRight_exists S i j)

private lemma anchorRightRat_spec (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (j : Fin S.minimalRadons.card) :
    SideType.Admissible (fun b : {b // b ∈ (radonRep S j).right} ↦ coordSide S i b.1)
      (fun b ↦ (anchorRightRat S i j b : ℝ)) ∧
    (∑ b : {b // b ∈ (radonRep S j).right}, (anchorRightRat S i j b : ℝ)) /
      ((radonRep S j).right.card : ℝ) = (commonTarget S i j : ℝ) ∧
    ∀ b, 1 ≤ (anchorRightRat S i j b).den ∧ (anchorRightRat S i j b).den ≤ Fintype.card E ∧
      |(anchorRightRat S i j b : ℝ)| ≤ 2 * (Fintype.card E : ℝ) + 1 ∧
      (anchorRightRat S i j b).num.natAbs ≤ Fintype.card E * (2 * Fintype.card E + 1) :=
  Classical.choose_spec (anchorRight_exists S i j)

private noncomputable def baseRat (S : ApartnessSeparoid E)
    (i : Fin S.maximalSeparations.card) (e : E) : ℚ :=
  match coordSide S i e with
  | .neg => -1
  | .pos => 1
  | .free => 0

/-- Index type for the generating points of site `e` in `effectiveScene S`: one base point
(`Sum.inl ()`) plus one anchor (`Sum.inr u`) for each unordered minimal Radon partition
`u ∈ R_Σ` containing `e` in its support. -/
abbrev EffectiveGenIdx (S : ApartnessSeparoid E) (e : E) : Type _ :=
  Unit ⊕ {u : Sym2 (Finset E) // u ∈ S.minimalRadons ∧ e ∈ DisjointPair.sym2Support u}

/-- Rational coordinate assignment of the generating points of site `e` in `effectiveScene S`. -/
noncomputable def effectiveGeneratorRat (S : ApartnessSeparoid E) (e : E) :
    EffectiveGenIdx S e → Fin S.maximalSeparations.card → ℚ
  | .inl (), i => baseRat S i e
  | .inr ⟨u, hu, heu⟩, i =>
      let j : Fin S.minimalRadons.card := S.minimalRadons.equivFin ⟨u, hu⟩
      have hj : e ∈ (radonRep S j).support := by
        have hspec := (radonRep_spec S j).2
        simp only [j, Equiv.symm_apply_apply] at hspec
        rw [← DisjointPair.sym2Support_toSym2, hspec]
        exact heu
      if hL : e ∈ (radonRep S j).left then anchorLeftRat S i j ⟨e, hL⟩
      else
        have hR : e ∈ (radonRep S j).right :=
          (DisjointPair.mem_support_iff.mp hj).resolve_left hL
        anchorRightRat S i j ⟨e, hR⟩

/-- Real generating point in `ℝ^k` obtained by embedding `effectiveGeneratorRat`. -/
noncomputable def effectiveGenerator (S : ApartnessSeparoid E) (e : E)
    (idx : EffectiveGenIdx S e) :
    EuclideanSpace ℝ (Fin S.maximalSeparations.card) :=
  (EuclideanSpace.equiv (Fin S.maximalSeparations.card) ℝ).symm
    fun i ↦ (effectiveGeneratorRat S e idx i : ℝ)

/-- The canonical rational polytope scene `𝒞 = (k, (C_e)_{e ∈ E})` of Theorem 4.3
(`thm:representation`), where `k = |M_Σ|`. -/
noncomputable def effectiveScene (S : ApartnessSeparoid E) :
    Scene E S.maximalSeparations.card where
  body e := convexHull ℝ (Set.range (effectiveGenerator S e))
  nonempty e := ⟨effectiveGenerator S e (.inl ()),
    subset_convexHull ℝ _ ⟨Sum.inl (), rfl⟩⟩
  compact _ := (Set.finite_range _).isCompact.convexHull
  convex _ := convex_convexHull ℝ _

private lemma effectiveGenerator_apply (S : ApartnessSeparoid E) (e : E)
    (idx : EffectiveGenIdx S e) (i : Fin S.maximalSeparations.card) :
    (effectiveGenerator S e idx).ofLp i = (effectiveGeneratorRat S e idx i : ℝ) := rfl

private lemma effectiveGenerator_side (S : ApartnessSeparoid E) (e : E)
    (idx : EffectiveGenIdx S e) (i : Fin S.maximalSeparations.card) :
    (e ∈ (maxRep S i).left → (effectiveGenerator S e idx).ofLp i ≤ -1) ∧
    (e ∈ (maxRep S i).right → 1 ≤ (effectiveGenerator S e idx).ofLp i) := by
  have hsideL : e ∈ (maxRep S i).left → coordSide S i e = .neg := fun h ↦ by
    simp [coordSide, h]
  have hsideR : e ∈ (maxRep S i).right → coordSide S i e = .pos := fun h ↦ by
    have hnotL : e ∉ (maxRep S i).left := Finset.disjoint_right.mp (maxRep S i).disjoint h
    simp [coordSide, hnotL, h]
  rw [effectiveGenerator_apply]
  cases idx with
  | inl u =>
    cases u
    dsimp only [effectiveGeneratorRat, baseRat]
    exact ⟨fun h ↦ by simp [hsideL h], fun h ↦ by simp [hsideR h]⟩
  | inr uh =>
    rcases uh with ⟨u, hu, heu⟩
    dsimp only [effectiveGeneratorRat]
    set j : Fin S.minimalRadons.card := S.minimalRadons.equivFin ⟨u, hu⟩
    split_ifs with hL
    · have hadm := (anchorLeftRat_spec S i j).1 ⟨e, hL⟩
      exact ⟨fun h ↦ hadm.1 (hsideL h), fun h ↦ hadm.2 (hsideR h)⟩
    · have hj : e ∈ (radonRep S j).support := by
        have hspec := (radonRep_spec S j).2
        simp only [j, Equiv.symm_apply_apply] at hspec
        rw [← DisjointPair.sym2Support_toSym2, hspec]
        exact heu
      have hR : e ∈ (radonRep S j).right :=
        (DisjointPair.mem_support_iff.mp hj).resolve_left hL
      have hadm := (anchorRightRat_spec S i j).1 ⟨e, hR⟩
      exact ⟨fun h ↦ hadm.1 (hsideL h), fun h ↦ hadm.2 (hsideR h)⟩

private lemma effectiveGenerator_rat_bounds [Nonempty E] (S : ApartnessSeparoid E) (e : E)
    (idx : EffectiveGenIdx S e) (i : Fin S.maximalSeparations.card) :
    1 ≤ (effectiveGeneratorRat S e idx i).den ∧
    (effectiveGeneratorRat S e idx i).den ≤ Fintype.card E ∧
    (effectiveGeneratorRat S e idx i).num.natAbs ≤ Fintype.card E * (2 * Fintype.card E + 1) := by
  have hnpos : 1 ≤ Fintype.card E := Fintype.card_pos
  cases idx with
  | inl u =>
    cases u
    dsimp only [effectiveGeneratorRat, baseRat]
    cases coordSide S i e
    · exact ⟨le_rfl, hnpos, by norm_num; nlinarith⟩
    · exact ⟨le_rfl, hnpos, by norm_num; nlinarith⟩
    · exact ⟨le_rfl, hnpos, by norm_num⟩
  | inr uh =>
    rcases uh with ⟨u, hu, heu⟩
    dsimp only [effectiveGeneratorRat]
    set j : Fin S.minimalRadons.card := S.minimalRadons.equivFin ⟨u, hu⟩
    split_ifs with hL
    · have hb := (anchorLeftRat_spec S i j).2.2 ⟨e, hL⟩
      exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
    · have hj : e ∈ (radonRep S j).support := by
        have hspec := (radonRep_spec S j).2
        simp only [j, Equiv.symm_apply_apply] at hspec
        rw [← DisjointPair.sym2Support_toSym2, hspec]
        exact heu
      have hR : e ∈ (radonRep S j).right :=
        (DisjointPair.mem_support_iff.mp hj).resolve_left hL
      have hb := (anchorRightRat_spec S i j).2.2 ⟨e, hR⟩
      exact ⟨hb.1, hb.2.1, hb.2.2.2⟩

private lemma effectiveScene_bilateral_margin (S : ApartnessSeparoid E)
    {p : DisjointPair E} (hb : p.IsBilateral) (ha : S.apart p) :
    (2 : ℝ≥0∞) ≤ (effectiveScene S).margin p := by
  obtain ⟨m, hm_max, hpm⟩ := exists_maximalBilateral_dominating S hb ha
  have hu : m.toSym2 ∈ S.maximalSeparations :=
    (S.mem_maximalSeparations_iff).mpr ⟨m, hm_max, rfl⟩
  let i : Fin S.maximalSeparations.card := S.maximalSeparations.equivFin ⟨m.toSym2, hu⟩
  have hi_eq : (maxRep S i).toSym2 = m.toSym2 := by
    have := (maxRep_spec S i).2
    simpa [i] using this
  have hcoord_sep :
      ((∀ x ∈ (effectiveScene S).hull p.left, x.ofLp i ≤ -1) ∧
       (∀ y ∈ (effectiveScene S).hull p.right, 1 ≤ y.ofLp i)) ∨
      ((∀ x ∈ (effectiveScene S).hull p.left, 1 ≤ x.ofLp i) ∧
       (∀ y ∈ (effectiveScene S).hull p.right, y.ofLp i ≤ -1)) := by
    have hcv_le : Convex ℝ
        {x : EuclideanSpace ℝ (Fin S.maximalSeparations.card) | x.ofLp i ≤ -1} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc s * x.ofLp i + t * y.ofLp i
          ≤ s * (-1) + t * (-1) :=
            add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
        _ = (s + t) * (-1) := (add_mul s t (-1)).symm
        _ = -1 := by rw [hst, one_mul]
    have hcv_ge : Convex ℝ
        {x : EuclideanSpace ℝ (Fin S.maximalSeparations.card) | 1 ≤ x.ofLp i} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc (1 : ℝ) = (s + t) * 1 := by rw [hst, one_mul]
        _ = s * 1 + t * 1 := add_mul s t 1
        _ ≤ s * x.ofLp i + t * y.ofLp i :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    have hbody_le : ∀ e, e ∈ (maxRep S i).left →
        (effectiveScene S).body e ⊆ {x | x.ofLp i ≤ -1} := fun e he ↦
      convexHull_min (by rintro _ ⟨idx, rfl⟩; exact (effectiveGenerator_side S e idx i).1 he) hcv_le
    have hbody_ge : ∀ e, e ∈ (maxRep S i).right →
        (effectiveScene S).body e ⊆ {x | 1 ≤ x.ofLp i} := fun e he ↦
      convexHull_min (by rintro _ ⟨idx, rfl⟩; exact (effectiveGenerator_side S e idx i).2 he) hcv_ge
    rcases DisjointPair.toSym2_eq_iff.mp hi_eq with heq | hswap
    · left
      refine ⟨(effectiveScene S).hull_subset_of_convex (fun e he ↦ hbody_le e ?_) hcv_le,
        (effectiveScene S).hull_subset_of_convex (fun e he ↦ hbody_ge e ?_) hcv_ge⟩
      · rw [heq]; exact DisjointPair.dominates_left hpm he
      · rw [heq]; exact DisjointPair.dominates_right hpm he
    · right
      refine ⟨(effectiveScene S).hull_subset_of_convex (fun e he ↦ hbody_ge e ?_) hcv_ge,
        (effectiveScene S).hull_subset_of_convex (fun e he ↦ hbody_le e ?_) hcv_le⟩
      · have : (maxRep S i).right = m.left := congrArg DisjointPair.right hswap
        rw [this]; exact DisjointPair.dominates_left hpm he
      · have : (maxRep S i).left = m.right := congrArg DisjointPair.left hswap
        rw [this]; exact DisjointPair.dominates_right hpm he
  rw [(effectiveScene S).margin_eq, le_margin_iff]
  intro x hx y hy
  rw [edist_dist]
  have hdist : (2 : ℝ) ≤ dist x y := by
    have hcoord_le : |x.ofLp i - y.ofLp i| ≤ dist x y := by
      rw [dist_eq_norm]
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    rcases hcoord_sep with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1 := hL x hx
      have h2' := hR y hy
      calc (2 : ℝ) ≤ y.ofLp i - x.ofLp i := by linarith
        _ ≤ |x.ofLp i - y.ofLp i| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ dist x y := hcoord_le
    · have h1 := hL x hx
      have h2' := hR y hy
      calc (2 : ℝ) ≤ x.ofLp i - y.ofLp i := by linarith
        _ ≤ |x.ofLp i - y.ofLp i| := le_abs_self _
        _ ≤ dist x y := hcoord_le
  calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    _ ≤ ENNReal.ofReal (dist x y) := ENNReal.ofReal_le_ofReal hdist

private lemma effectiveScene_cross_of_cross (S : ApartnessSeparoid E)
    {p : DisjointPair E} (hc : S.Cross p) : (effectiveScene S).Cross p := by
  obtain ⟨r, hr_min, hrp⟩ := exists_minimalRadon_dominated S hc
  have hu : r.toSym2 ∈ S.minimalRadons :=
    (S.mem_minimalRadons_iff).mpr ⟨r, hr_min, rfl⟩
  let j : Fin S.minimalRadons.card := S.minimalRadons.equivFin ⟨r.toSym2, hu⟩
  have hj_eq : (radonRep S j).toSym2 = r.toSym2 := by
    have := (radonRep_spec S j).2
    simpa [j] using this
  let P := radonRep S j
  have hP := (S.isMinimalRadon_iff P).mp (radonRep_spec S j).1
  have hPbi := DisjointPair.isBilateral_iff.mp (S.isBilateral_of_cross hP.1)
  let w : EuclideanSpace ℝ (Fin S.maximalSeparations.card) :=
    (EuclideanSpace.equiv (Fin S.maximalSeparations.card) ℝ).symm
      fun i ↦ (commonTarget S i j : ℝ)
  have hsum_ofLp : ∀ (A : Finset E) (f : E → EuclideanSpace ℝ (Fin S.maximalSeparations.card))
      (i : Fin S.maximalSeparations.card),
      (∑ a ∈ A, f a).ofLp i = ∑ a ∈ A, (f a).ofLp i := by
    intro A f i
    induction A using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
  have hwL : w ∈ (effectiveScene S).hull P.left := by
    let fL : E → EuclideanSpace ℝ (Fin S.maximalSeparations.card) := fun a ↦
      if h : a ∈ P.left then
        have hau : a ∈ DisjointPair.sym2Support r.toSym2 := by
          rw [← hj_eq, DisjointPair.sym2Support_toSym2, DisjointPair.mem_support_iff]
          exact Or.inl h
        effectiveGenerator S a (.inr ⟨r.toSym2, hu, hau⟩)
      else 0
    have hw_eq : P.left.centerMass (fun _ ↦ (1 : ℝ)) fL = w := by
      ext i
      simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, PiLp.smul_apply,
        smul_eq_mul, one_smul]
      rw [hsum_ofLp]
      have hsum : ∑ a ∈ P.left, (fL a).ofLp i =
          ∑ a : {x // x ∈ P.left}, (anchorLeftRat S i j a : ℝ) := by
        rw [← Finset.sum_attach P.left (fun a ↦ (fL a).ofLp i)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [fL]
        split_ifs with hmem
        · rw [effectiveGenerator_apply]
          dsimp only [effectiveGeneratorRat]
          congr 1
          split_ifs with hL
          · rfl
          · exact absurd a.2 hL
        · exact absurd a.2 hmem
      rw [hsum, inv_mul_eq_div]
      exact (anchorLeftRat_spec S i j).2.1
    rw [← hw_eq]
    refine ((effectiveScene S).hull_convex P.left).centerMass_mem
      (fun _ _ ↦ zero_le_one) (by simp [Nat.cast_pos.mpr hPbi.1.card_pos]) fun a ha ↦ ?_
    refine (effectiveScene S).subset_hull ha ?_
    dsimp only [fL]
    split_ifs
    have hau : a ∈ DisjointPair.sym2Support r.toSym2 := by
      rw [← hj_eq, DisjointPair.sym2Support_toSym2, DisjointPair.mem_support_iff]
      exact Or.inl ha
    exact subset_convexHull ℝ _ ⟨Sum.inr ⟨r.toSym2, hu, hau⟩, rfl⟩
  have hwR : w ∈ (effectiveScene S).hull P.right := by
    let fR : E → EuclideanSpace ℝ (Fin S.maximalSeparations.card) := fun b ↦
      if h : b ∈ P.right then
        have hbu : b ∈ DisjointPair.sym2Support r.toSym2 := by
          rw [← hj_eq, DisjointPair.sym2Support_toSym2, DisjointPair.mem_support_iff]
          exact Or.inr h
        effectiveGenerator S b (.inr ⟨r.toSym2, hu, hbu⟩)
      else 0
    have hw_eq : P.right.centerMass (fun _ ↦ (1 : ℝ)) fR = w := by
      ext i
      simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, PiLp.smul_apply,
        smul_eq_mul, one_smul]
      rw [hsum_ofLp]
      have hsum : ∑ b ∈ P.right, (fR b).ofLp i =
          ∑ b : {x // x ∈ P.right}, (anchorRightRat S i j b : ℝ) := by
        rw [← Finset.sum_attach P.right (fun b ↦ (fR b).ofLp i)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hnotL : b.1 ∉ (radonRep S j).left := Finset.disjoint_right.mp P.disjoint b.2
        dsimp only [fR]
        split_ifs with hmem
        · rw [effectiveGenerator_apply]
          dsimp only [effectiveGeneratorRat]
          congr 1
          split_ifs with hL
          · exact absurd hL hnotL
          · rfl
        · exact absurd b.2 hmem
      rw [hsum, inv_mul_eq_div]
      exact (anchorRightRat_spec S i j).2.1
    rw [← hw_eq]
    refine ((effectiveScene S).hull_convex P.right).centerMass_mem
      (fun _ _ ↦ zero_le_one) (by simp [Nat.cast_pos.mpr hPbi.2.card_pos]) fun b hb ↦ ?_
    refine (effectiveScene S).subset_hull hb ?_
    dsimp only [fR]
    split_ifs
    have hbu : b ∈ DisjointPair.sym2Support r.toSym2 := by
      rw [← hj_eq, DisjointPair.sym2Support_toSym2, DisjointPair.mem_support_iff]
      exact Or.inr hb
    exact subset_convexHull ℝ _ ⟨Sum.inr ⟨r.toSym2, hu, hbu⟩, rfl⟩
  rw [Scene.cross_iff_inter_nonempty]
  rcases DisjointPair.toSym2_eq_iff.mp hj_eq with heq | hswap
  · refine ⟨w, (effectiveScene S).hull_mono ?_ hwL, (effectiveScene S).hull_mono ?_ hwR⟩
    · have : P.left = r.left := congrArg DisjointPair.left heq
      rw [this]; exact DisjointPair.dominates_left hrp
    · have : P.right = r.right := congrArg DisjointPair.right heq
      rw [this]; exact DisjointPair.dominates_right hrp
  · refine ⟨w, (effectiveScene S).hull_mono ?_ hwR, (effectiveScene S).hull_mono ?_ hwL⟩
    · have : P.right = r.left := congrArg DisjointPair.right hswap
      rw [this]; exact DisjointPair.dominates_left hrp
    · have : P.left = r.right := congrArg DisjointPair.left hswap
      rw [this]; exact DisjointPair.dominates_right hrp

/-- **Theorem 4.3 (Effective representation, `thm:representation`)**: every apartness separoid
`Σ` on `n = |E| ≥ 1` sites is realized in `ℝ^k` (`k = |M_Σ|`) by `effectiveScene Σ`, where:
1. each body `C_e` is the convex hull of `1 + #{P ∈ R_Σ : e ∈ supp(P)}` explicit rational points;
2. every coordinate `p / q` satisfies `1 ≤ q ≤ n` and `|p| ≤ n(2n + 1)`;
3. every bilateral separation holds with Euclidean margin `μ ≥ 2`;
4. `gd(Σ) ≤ k`. -/
theorem effective_representation [Nonempty E] (S : ApartnessSeparoid E) :
    (effectiveScene S).Realizes S ∧
    (∀ e : E,
      Fintype.card (EffectiveGenIdx S e) =
        1 + (S.minimalRadons.filter fun u ↦ e ∈ DisjointPair.sym2Support u).card) ∧
    (∀ e idx i,
      1 ≤ (effectiveGeneratorRat S e idx i).den ∧
      (effectiveGeneratorRat S e idx i).den ≤ Fintype.card E ∧
      (effectiveGeneratorRat S e idx i).num.natAbs ≤ Fintype.card E * (2 * Fintype.card E + 1)) ∧
    (∀ p : DisjointPair E, p.IsBilateral → S.apart p →
      (2 : ℝ≥0∞) ≤ (effectiveScene S).margin p) ∧
    geomDim S ≤ S.maximalSeparations.card := by
  have hreal : (effectiveScene S).Realizes S := by
    rw [Scene.realizes_iff]
    intro p
    constructor
    · intro hap
      by_contra hna
      exact (Scene.cross_iff_not_apart _ p).mp
        (effectiveScene_cross_of_cross S ((S.cross_iff p).mpr hna)) hap
    · intro ha
      by_cases hv : p.IsVacuous
      · rw [Scene.apart_iff_disjoint]
        rcases DisjointPair.isVacuous_iff.mp hv with h | h <;> simp [h]
      · have hb := DisjointPair.isBilateral_iff_not_isVacuous.mpr hv
        rw [Scene.apart_iff_margin_pos]
        exact lt_of_lt_of_le (by norm_num) (effectiveScene_bilateral_margin S hb ha)
  have hcard : ∀ e : E,
      Fintype.card (EffectiveGenIdx S e) =
        1 + (S.minimalRadons.filter fun u ↦ e ∈ DisjointPair.sym2Support u).card := by
    intro e
    rw [Fintype.card_sum, Fintype.card_unit]
    congr 1
    let eqv : {u : Sym2 (Finset E) // u ∈ S.minimalRadons ∧ e ∈ DisjointPair.sym2Support u} ≃
        {u : Sym2 (Finset E) //
          u ∈ S.minimalRadons.filter fun u ↦ e ∈ DisjointPair.sym2Support u} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp only [Finset.mem_filter]
    rw [Fintype.card_congr eqv, Fintype.card_coe]
  exact ⟨hreal, hcard, fun e idx i ↦ effectiveGenerator_rat_bounds S e idx i,
    fun p hb ha ↦ effectiveScene_bilateral_margin S hb ha,
    geomDim_le_of_realizes hreal⟩

/-- **Proposition 3.7 (fourth bullet, `prop:effective`)**: the effective realization uses at most
`n(1 + |R_Σ|)` generating points in `|M_Σ|` coordinates, with numerator and denominator bit lengths
bounded by `O(log n)`. -/
theorem effective_point_and_bit_bounds [Nonempty E] (S : ApartnessSeparoid E) :
    (∑ e : E, Fintype.card (EffectiveGenIdx S e)) ≤
        Fintype.card E * (1 + S.minimalRadons.card) ∧
    (∀ e idx i,
      Nat.log2 (effectiveGeneratorRat S e idx i).den ≤ Nat.log2 (Fintype.card E) ∧
      Nat.log2 (effectiveGeneratorRat S e idx i).num.natAbs ≤
        Nat.log2 (Fintype.card E * (2 * Fintype.card E + 1))) := by
  have hrep := effective_representation S
  constructor
  · calc ∑ e : E, Fintype.card (EffectiveGenIdx S e)
        = ∑ e : E,
            (1 + (S.minimalRadons.filter fun u ↦ e ∈ DisjointPair.sym2Support u).card) :=
          Finset.sum_congr rfl fun e _ ↦ hrep.2.1 e
      _ ≤ ∑ _e : E, (1 + S.minimalRadons.card) :=
          Finset.sum_le_sum fun e _ ↦ Nat.add_le_add_left (Finset.card_filter_le _ _) 1
      _ = Fintype.card E * (1 + S.minimalRadons.card) := by simp
  · intro e idx i
    have hb := hrep.2.2.1 e idx i
    simp only [Nat.log2_eq_log_two]
    exact ⟨Nat.log_mono_right hb.2.1, Nat.log_mono_right hb.2.2⟩

end EffectiveRep

/-! ### Corollary 4.6: Geometric completeness and invariance (`cor:invariance`) -/

/-- A scene is a rational polytope scene when each body is the convex hull of a nonempty finite set
of points with rational coordinates. -/
def Scene.IsRationalPolytope {E : Type*} {d : ℕ} (C : Scene E d) : Prop :=
  ∀ e : E, ∃ (ι : Type) (_ : Fintype ι) (pts : ι → Fin d → ℚ),
    C.body e = convexHull ℝ
      (Set.range fun j ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (pts j i : ℝ)))

theorem effectiveScene_isRationalPolytope {E : Type*} [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) : (effectiveScene S).IsRationalPolytope := by
  intro e
  let eqv : Fin (Fintype.card (EffectiveGenIdx S e)) ≃ EffectiveGenIdx S e :=
    (Fintype.equivFin (EffectiveGenIdx S e)).symm
  refine ⟨Fin (Fintype.card (EffectiveGenIdx S e)), inferInstance,
    fun idx i ↦ effectiveGeneratorRat S e (eqv idx) i, ?_⟩
  change convexHull ℝ (Set.range (effectiveGenerator S e)) = _
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨eqv.symm u, by simp [effectiveGenerator]⟩
  · rintro ⟨idx, rfl⟩
    exact ⟨eqv idx, rfl⟩

/-- **Corollary 4.6 (part 1, `cor:invariance`)**: a relation on `𝒟(E)` is the apartness relation
of a Euclidean scene iff it satisfies `(A1)`–`(A3)` iff it is realized by a scene of rational
polytopes. -/
theorem realizable_iff_apartness {E : Type*} [Finite E] [Nonempty E]
    (R : DisjointPair E → Prop) :
    ((∃ (d : ℕ) (C : Scene E d), ∀ p, C.Apart p ↔ R p) ↔
     (∃ S : ApartnessSeparoid E, ∀ p, S.apart p ↔ R p)) ∧
    ((∃ S : ApartnessSeparoid E, ∀ p, S.apart p ↔ R p) ↔
     (∃ (d : ℕ) (C : Scene E d), C.IsRationalPolytope ∧ ∀ p, C.Apart p ↔ R p)) := by
  have := Fintype.ofFinite E
  classical
  constructor
  · constructor
    · rintro ⟨d, C, hC⟩
      exact ⟨C.toApartnessSeparoid, fun p ↦ (C.toApartnessSeparoid_apart p).trans (hC p)⟩
    · rintro ⟨S, hS⟩
      refine ⟨S.maximalSeparations.card, effectiveScene S, fun p ↦ ?_⟩
      exact ((Scene.realizes_iff _ _).mp (effective_representation S).1 p).trans (hS p)
  · constructor
    · rintro ⟨S, hS⟩
      refine ⟨S.maximalSeparations.card, effectiveScene S, effectiveScene_isRationalPolytope S,
        fun p ↦ ((Scene.realizes_iff _ _).mp (effective_representation S).1 p).trans (hS p)⟩
    · rintro ⟨d, C, _, hC⟩
      exact ⟨C.toApartnessSeparoid, fun p ↦ (C.toApartnessSeparoid_apart p).trans (hC p)⟩

/-- **Corollary 4.6 (part 2, `cor:invariance`)**: `⊨_geo` and `⊨_sep` coincide on `𝓛_E`. -/
theorem entailsGeo_iff_entailsSep {E : Type*} [Finite E] [Nonempty E]
    (Γ : Set (Formula E)) (φ : Formula E) :
    EntailsGeo Γ φ ↔ EntailsSep Γ φ := by
  have := Fintype.ofFinite E
  classical
  constructor
  · intro hgeo
    rw [entailsSep_iff]
    intro S hΓ
    have hreal := (effective_representation S).1
    have hmodels : ∀ ψ : Formula E, (effectiveScene S).Models ψ ↔ S.Models ψ := by
      intro ψ
      rw [Scene.models_iff, ApartnessSeparoid.models_iff]
      induction ψ with
      | atom p => exact (Scene.realizes_iff _ _).mp hreal p
      | neg ψ ih => exact not_congr ih
      | and ψ₁ ψ₂ ih₁ ih₂ => exact and_congr ih₁ ih₂
      | or ψ₁ ψ₂ ih₁ ih₂ => exact or_congr ih₁ ih₂
      | imp ψ₁ ψ₂ ih₁ ih₂ => exact imp_congr ih₁ ih₂
    exact (hmodels φ).mp (entailsGeo_iff.mp hgeo _ (effectiveScene S) fun γ hγ ↦
      (hmodels γ).mpr (hΓ γ hγ))
  · exact entailsSep_imp_entailsGeo

attribute [nolint defsWithUnderscore]
  EffectiveGenIdx
  Scene.IsRationalPolytope
  SideType.Admissible
  achievableAverages
  effectiveGenerator
  effectiveGeneratorRat
  effectiveScene
  instDecidableEqSideType

end Papers.arxiv_2606_12676
