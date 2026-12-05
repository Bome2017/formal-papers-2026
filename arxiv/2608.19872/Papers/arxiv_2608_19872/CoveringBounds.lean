module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Covering Code Preliminaries, Propagation Bounds, and Fractional Covering LP

Formalizes the covering-code preliminaries, propagation rules, remark on $K_{17}(7,2)$, and
fractional covering linear program analysis from Márk Marosi,
*New upper and lower bounds on covering codes $K_q(n,R)$ for alphabets of size $5 \le q \le 21$*
(`arXiv:2608.19872v3`, Section 2, Section 3, Remark 1, Section 5.4, and Section 6.4).

## Main declarations
- `coverageCount`, `coverageCountFinset`, `coveringRadius_le_iff_forall_coverageCount_pos`:
  coverage multiplicity `cnt(w)` and covering-radius equivalence.
- `ceil_pow_div_hammingBallVolume_le_minCoveringCard`,
  `nat_ceil_pow_div_hammingBallVolume_le_minCoveringCard`: sphere-covering ceiling bound.
- `directSumCode`, `coveringRadius_directSumCode_le`, `minCoveringCard_directSum`:
  direct-sum construction and inequality
  $K_q(n_1 + n_2, R_1 + R_2) \le K_q(n_1, R_1) K_q(n_2, R_2)$.
- `minCoveringCard_succ_length_le`, `minCoveringCard_succ_length_succ_radius_le`,
  `minCoveringCard_mul_alphabet`: coordinate monotonicity and alphabet product rule.
- `keri17_improved_bound`, `propagated_seven_nine_five`, `directSum_six_ten_four`,
  `directSum_eight_ten_four`, `sphere_covering_six_seven_one`: explicit propagation bounds.
- `fractional_covering_lp_lower_bound`, `fractional_covering_lp_uniform_feasible_and_attains`:
  exact LP optimum $q^n / |B_R|$ of the fractional covering linear program.

## Source correspondence
- `main.tex` (`\label{sec:prelim}`, `\label{eq:directsum}`,
  `\label{rem:keri17}`, `\label{sec:results}`, `\label{sec:ls:search}`, `\label{sec:lns:fail}`,
  `\label{sec:lb:limits}`).
-/

public section

namespace Papers.arxiv_2608_19872

open Finset Function Set TauCeti

/-! ### Coverage multiplicity and covering-radius equivalence -/

section CoverageCount

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The number `cnt(w)` of codewords in a multiset code `C` within Hamming distance `r` of `w`. -/
def coverageCount (C : Multiset (ι → α)) (r : ℕ) (w : ι → α) : ℕ :=
  (C.filter fun c ↦ hammingDist w c ≤ r).card

/-- Definitional expansion of `coverageCount`. -/
theorem coverageCount_def (C : Multiset (ι → α)) (r : ℕ) (w : ι → α) :
    coverageCount C r w = (C.filter fun c ↦ hammingDist w c ≤ r).card := by
  unfold coverageCount
  rfl

@[simp, grind =] theorem coverageCount_zero (r : ℕ) (w : ι → α) :
    coverageCount (0 : Multiset (ι → α)) r w = 0 := by
  simp [coverageCount_def]

@[simp, grind =] theorem coverageCount_cons (c : ι → α) (C : Multiset (ι → α)) (r : ℕ)
    (w : ι → α) :
    coverageCount (c ::ₘ C) r w =
      coverageCount C r w + if hammingDist w c ≤ r then 1 else 0 := by
  simp only [coverageCount_def, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

@[simp, grind =] theorem coverageCount_add (C₁ C₂ : Multiset (ι → α)) (r : ℕ) (w : ι → α) :
    coverageCount (C₁ + C₂) r w = coverageCount C₁ r w + coverageCount C₂ r w := by
  simp [coverageCount_def]

/-- The number `cnt(w)` of codewords in a finset code `C` within Hamming distance `r` of `w`. -/
def coverageCountFinset (C : Finset (ι → α)) (r : ℕ) (w : ι → α) : ℕ :=
  (C.filter fun c ↦ hammingDist w c ≤ r).card

/-- Definitional expansion of `coverageCountFinset`. -/
theorem coverageCountFinset_def (C : Finset (ι → α)) (r : ℕ) (w : ι → α) :
    coverageCountFinset C r w = (C.filter fun c ↦ hammingDist w c ≤ r).card := by
  unfold coverageCountFinset
  rfl

@[simp] theorem coverageCount_coe (C : Finset (ι → α)) (r : ℕ) (w : ι → α) :
    coverageCount C.val r w = coverageCountFinset C r w := by
  simp [coverageCount_def, coverageCountFinset_def]
  rfl

/-- Positive finset coverage count characterizes membership in at least one codeword ball. -/
theorem coverageCountFinset_pos_iff {C : Finset (ι → α)} {r : ℕ} {w : ι → α} :
    0 < coverageCountFinset C r w ↔ ∃ c ∈ C, hammingDist w c ≤ r := by
  rw [coverageCountFinset_def, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Positive multiset coverage count characterizes membership in at least one codeword ball. -/
theorem coverageCount_pos_iff {C : Multiset (ι → α)} {r : ℕ} {w : ι → α} :
    0 < coverageCount C r w ↔ ∃ c ∈ C, hammingDist w c ≤ r := by
  rw [coverageCount_def, Multiset.card_pos]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨c, Multiset.mem_filter.mp hc⟩
  · rintro ⟨c, hcC, hdist⟩
    intro hzero
    have hmem : c ∈ C.filter (fun c ↦ hammingDist w c ≤ r) :=
      Multiset.mem_filter.mpr ⟨hcC, hdist⟩
    rw [hzero] at hmem
    exact Multiset.notMem_zero c hmem

/-- A nonempty finset code `C` has covering radius at most `r` if and only if every word `w` has
strictly positive coverage count `coverageCountFinset C r w`. -/
theorem coveringRadius_le_iff_forall_coverageCount_pos [Fintype α] {C : Finset (ι → α)}
    (hC : C.Nonempty) (r : ℕ) :
    coveringRadius (C : Set (ι → α)) ≤ r ↔ ∀ w : ι → α, 0 < coverageCountFinset C r w := by
  rw [coveringRadius_le_iff (Finset.coe_nonempty.mpr hC)]
  refine forall_congr' fun w ↦ ?_
  rw [coverageCountFinset_pos_iff]
  simp only [Finset.mem_coe, mem_hammingBall, hammingDist_comm]

/-- A nonempty multiset code `C` has covering radius at most `r` on its support if and only if
every word `w` has strictly positive coverage count `coverageCount C r w`. -/
theorem coveringRadius_coe_multiset_le_iff [Fintype α] {C : Multiset (ι → α)}
    (hC : C ≠ 0) (r : ℕ) :
    coveringRadius {c | c ∈ C} ≤ r ↔ ∀ w : ι → α, 0 < coverageCount C r w := by
  obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hC
  rw [coveringRadius_le_iff ⟨c₀, hc₀⟩]
  refine forall_congr' fun w ↦ ?_
  rw [coverageCount_pos_iff]
  simp only [Set.mem_ofPred_eq, mem_hammingBall, hammingDist_comm]

/-- Over a nonempty alphabet, a finset code `C` is nonempty and has covering radius at most `r`
if and only if every word `w` has strictly positive coverage count `coverageCountFinset C r w`. -/
theorem nonempty_and_coveringRadius_le_iff_forall_coverageCount_pos [Fintype α] [Nonempty α]
    (C : Finset (ι → α)) (r : ℕ) :
    (C.Nonempty ∧ coveringRadius (C : Set (ι → α)) ≤ r) ↔
      ∀ w : ι → α, 0 < coverageCountFinset C r w := by
  constructor
  · rintro ⟨hC, hr⟩
    exact (coveringRadius_le_iff_forall_coverageCount_pos hC r).mp hr
  · intro hall
    have hpos := hall (fun _ ↦ Classical.arbitrary α)
    obtain ⟨c, hc, _⟩ := coverageCountFinset_pos_iff.mp hpos
    have hC : C.Nonempty := ⟨c, hc⟩
    exact ⟨hC, (coveringRadius_le_iff_forall_coverageCount_pos hC r).mpr hall⟩

end CoverageCount

/-! ### Sphere-covering ceiling bound -/

section SphereCovering

/-- Real ceiling form of the sphere-covering lower bound: `⌈q^n / |B_R|⌉ ≤ K_q(n, R)`. -/
theorem ceil_pow_div_hammingBallVolume_le_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    Nat.ceil ((q : ℝ) ^ n / (hammingBallVolume q n r : ℝ)) ≤ minCoveringCard q n r := by
  rw [Nat.ceil_le]
  have hV : (0 : ℝ) < hammingBallVolume q n r := Nat.cast_pos.mpr (hammingBallVolume_pos q n r)
  rw [div_le_iff₀ hV]
  exact_mod_cast pow_le_minCoveringCard_mul_hammingBallVolume hq n r

/-- Natural-number ceiling form of the sphere-covering lower bound:
`(q^n + |B_R| - 1) / |B_R| ≤ K_q(n, R)`. -/
theorem nat_ceil_pow_div_hammingBallVolume_le_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    (q ^ n + hammingBallVolume q n r - 1) / hammingBallVolume q n r ≤ minCoveringCard q n r := by
  have hV : 0 < hammingBallVolume q n r := hammingBallVolume_pos q n r
  have hle : q ^ n ≤ hammingBallVolume q n r * minCoveringCard q n r := by
    rw [mul_comm]
    exact pow_le_minCoveringCard_mul_hammingBallVolume hq n r
  rw [Nat.div_le_iff_le_mul_add_pred hV]
  omega

/-- Exact sphere-covering lower bound `7776 ≤ K_6(7, 1)` (`6^7 / 36 = 7776`). -/
theorem sphere_covering_six_seven_one : 7776 ≤ minCoveringCard 6 7 1 := by
  have h := nat_ceil_pow_div_hammingBallVolume_le_minCoveringCard (q := 6) (by decide) 7 1
  have hV : hammingBallVolume 6 7 1 = 36 := by
    rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]
    decide
  rw [hV] at h
  exact (by decide : 7776 ≤ (6 ^ 7 + 36 - 1) / 36).trans h

end SphereCovering

/-! ### Direct sum, monotonicity, and alphabet product rules -/

section Constructions

/-- Direct sum of two nonlinear codes `C₁ ⊆ ι → α` and `C₂ ⊆ κ → α` on the disjoint union of
coordinate types `ι ⊕ κ`. -/
def directSumCode {ι κ α : Type*} (C₁ : Set (ι → α)) (C₂ : Set (κ → α)) :
    Set (ι ⊕ κ → α) :=
  {w | (fun i ↦ w (.inl i)) ∈ C₁ ∧ (fun j ↦ w (.inr j)) ∈ C₂}

/-- Definitional expansion of `directSumCode`. -/
theorem directSumCode_def {ι κ α : Type*} (C₁ : Set (ι → α)) (C₂ : Set (κ → α)) :
    directSumCode C₁ C₂ = {w | (fun i ↦ w (.inl i)) ∈ C₁ ∧ (fun j ↦ w (.inr j)) ∈ C₂} := by
  unfold directSumCode
  rfl

@[simp, grind =] theorem mem_directSumCode_iff {ι κ α : Type*} {C₁ : Set (ι → α)}
    {C₂ : Set (κ → α)} {w : ι ⊕ κ → α} :
    w ∈ directSumCode C₁ C₂ ↔ (fun i ↦ w (.inl i)) ∈ C₁ ∧ (fun j ↦ w (.inr j)) ∈ C₂ := by
  rw [directSumCode_def]
  rfl

/-- A direct sum of two nonempty codes is nonempty. -/
theorem nonempty_directSumCode {ι κ α : Type*} {C₁ : Set (ι → α)} {C₂ : Set (κ → α)}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) : (directSumCode C₁ C₂).Nonempty := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  exact ⟨Sum.elim c₁ c₂, mem_directSumCode_iff.mpr ⟨hc₁, hc₂⟩⟩

/-- Cardinality of a direct sum of two codes equals the product of their cardinalities. -/
theorem natCard_directSumCode {ι κ α : Type*} (C₁ : Set (ι → α)) (C₂ : Set (κ → α)) :
    Nat.card (directSumCode C₁ C₂) = Nat.card C₁ * Nat.card C₂ := by
  let e : (C₁ × C₂) ≃ directSumCode C₁ C₂ :=
    { toFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, mem_directSumCode_iff.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun w ↦
        (⟨fun i ↦ w.1 (.inl i), (mem_directSumCode_iff.mp w.2).1⟩,
          ⟨fun j ↦ w.1 (.inr j), (mem_directSumCode_iff.mp w.2).2⟩)
      left_inv := fun ⟨⟨c₁, _⟩, ⟨c₂, _⟩⟩ ↦ by ext <;> rfl
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun x ↦ by cases x <;> rfl) }
  rw [← Nat.card_congr e, Nat.card_prod]

/-- Covering radius of a direct sum `directSumCode C₁ C₂` is at most the sum of the covering
radii bounds of `C₁` and `C₂`. -/
theorem coveringRadius_directSumCode_le {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq α] {C₁ : Set (ι → α)} {C₂ : Set (κ → α)} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty)
    {r₁ r₂ : ℕ} (hr₁ : coveringRadius C₁ ≤ r₁) (hr₂ : coveringRadius C₂ ≤ r₂) :
    coveringRadius (directSumCode C₁ C₂) ≤ r₁ + r₂ := by
  rw [coveringRadius_le_iff (nonempty_directSumCode h₁ h₂)]
  intro y
  obtain ⟨c₁, hc₁, hb₁⟩ := (coveringRadius_le_iff h₁).mp hr₁ (fun i ↦ y (.inl i))
  obtain ⟨c₂, hc₂, hb₂⟩ := (coveringRadius_le_iff h₂).mp hr₂ (fun j ↦ y (.inr j))
  refine ⟨Sum.elim c₁ c₂, mem_directSumCode_iff.mpr ⟨hc₁, hc₂⟩, mem_hammingBall.mpr ?_⟩
  have hy : y = Sum.elim (fun i ↦ y (.inl i)) (fun j ↦ y (.inr j)) :=
    funext fun x ↦ by cases x <;> rfl
  rw [hy, hammingDist_sumElim]
  exact Nat.add_le_add (mem_hammingBall.mp hb₁) (mem_hammingBall.mp hb₂)

private theorem minCoveringCard_le_of_equiv {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {q n r : ℕ} (eι : Fin n ≃ ι) (eα : Fin q ≃ α) {C : Set (ι → α)} (hC : C.Nonempty)
    (hr : coveringRadius C ≤ r) :
    minCoveringCard q n r ≤ Nat.card C := by
  classical
  let φ : (Fin n → Fin q) ≃ (ι → α) :=
    { toFun := fun x i ↦ eα (x (eι.symm i))
      invFun := fun y j ↦ eα.symm (y (eι j))
      left_inv := fun x ↦ funext fun j ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp }
  let C' : Set (Fin n → Fin q) := φ ⁻¹' C
  have hC' : C'.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨φ.symm c, by simp [C', hc]⟩
  have hdist : ∀ x y : Fin n → Fin q, hammingDist (φ x) (φ y) = hammingDist x y := fun x y ↦ by
    simp only [hammingDist, φ]
    refine Finset.card_bij (fun i _ ↦ eι.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ eι.symm.injective h) (fun j hj ↦ ⟨eι j, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun h ↦ hi (congrArg eα h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact fun h ↦ hj (eα.injective (by simpa using h))
  have hr' : coveringRadius C' ≤ r := by
    rw [coveringRadius_le_iff hC']
    intro y
    obtain ⟨c, hc, hball⟩ := (coveringRadius_le_iff hC).mp hr (φ y)
    refine ⟨φ.symm c, by simp [C', hc], mem_hammingBall.mpr ?_⟩
    rw [← hdist, Equiv.apply_symm_apply]
    exact mem_hammingBall.mp hball
  have hcard : Nat.card C' = Nat.card C := by
    have himg : φ.symm '' C = C' := by
      ext x
      simp [C']
    rw [← himg]
    exact (Nat.card_congr (Equiv.Set.image φ.symm C φ.symm.injective)).symm
  exact hcard ▸ minCoveringCard_le_natCard hC' hr'

/-- **Direct-sum inequality**: $K_q(n_1 + n_2, R_1 + R_2) \le K_q(n_1, R_1) K_q(n_2, R_2)$. -/
theorem minCoveringCard_directSum {q : ℕ} (hq : 1 ≤ q) (n₁ n₂ r₁ r₂ : ℕ) :
    minCoveringCard q (n₁ + n₂) (r₁ + r₂) ≤
      minCoveringCard q n₁ r₁ * minCoveringCard q n₂ r₂ := by
  obtain ⟨C₁, hC₁, hc₁, hr₁⟩ := exists_code_of_minCoveringCard hq n₁ r₁
  obtain ⟨C₂, hC₂, hc₂, hr₂⟩ := exists_code_of_minCoveringCard hq n₂ r₂
  have hcov := coveringRadius_directSumCode_le hC₁ hC₂ hr₁ hr₂
  have hle := minCoveringCard_le_of_equiv finSumFinEquiv.symm (Equiv.refl (Fin q))
    (nonempty_directSumCode hC₁ hC₂) hcov
  rwa [natCard_directSumCode, hc₁, hc₂] at hle

/-- Coordinate extension monotonicity: $K_q(n + 1, R) \le q \cdot K_q(n, R)$. -/
theorem minCoveringCard_succ_length_le {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    minCoveringCard q (n + 1) r ≤ q * minCoveringCard q n r := by
  have hds := minCoveringCard_directSum hq n 1 r 0
  have h1 : minCoveringCard q 1 0 ≤ q := by simpa using minCoveringCard_le_pow hq 1 0
  have hmul : minCoveringCard q n r * minCoveringCard q 1 0 ≤ q * minCoveringCard q n r := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ h1
  simpa using hds.trans hmul

/-- Simultaneous length-and-radius monotonicity: $K_q(n + 1, R + 1) \le K_q(n, R)$. -/
theorem minCoveringCard_succ_length_succ_radius_le {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    minCoveringCard q (n + 1) (r + 1) ≤ minCoveringCard q n r := by
  have hds := minCoveringCard_directSum hq n 1 r 1
  have h1 : minCoveringCard q 1 1 = 1 := minCoveringCard_eq_one_of_le hq le_rfl
  simpa [h1] using hds

/-- Alphabet product of two codes `C₁ ⊆ ι → α` and `C₂ ⊆ ι → β` inside `ι → α × β`. -/
def alphabetProductCode {ι α β : Type*} (C₁ : Set (ι → α)) (C₂ : Set (ι → β)) :
    Set (ι → α × β) :=
  {w | (fun i ↦ (w i).1) ∈ C₁ ∧ (fun i ↦ (w i).2) ∈ C₂}

/-- Definitional expansion of `alphabetProductCode`. -/
theorem alphabetProductCode_def {ι α β : Type*} (C₁ : Set (ι → α)) (C₂ : Set (ι → β)) :
    alphabetProductCode C₁ C₂ = {w | (fun i ↦ (w i).1) ∈ C₁ ∧ (fun i ↦ (w i).2) ∈ C₂} := by
  unfold alphabetProductCode
  rfl

@[simp, grind =] theorem mem_alphabetProductCode_iff {ι α β : Type*} {C₁ : Set (ι → α)}
    {C₂ : Set (ι → β)} {w : ι → α × β} :
    w ∈ alphabetProductCode C₁ C₂ ↔ (fun i ↦ (w i).1) ∈ C₁ ∧ (fun i ↦ (w i).2) ∈ C₂ := by
  rw [alphabetProductCode_def]
  rfl

/-- An alphabet product of two nonempty codes is nonempty. -/
theorem nonempty_alphabetProductCode {ι α β : Type*} {C₁ : Set (ι → α)} {C₂ : Set (ι → β)}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) : (alphabetProductCode C₁ C₂).Nonempty := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  exact ⟨fun i ↦ (c₁ i, c₂ i), mem_alphabetProductCode_iff.mpr ⟨hc₁, hc₂⟩⟩

/-- Cardinality of an alphabet product code equals the product of the factor cardinalities. -/
theorem natCard_alphabetProductCode {ι α β : Type*} (C₁ : Set (ι → α)) (C₂ : Set (ι → β)) :
    Nat.card (alphabetProductCode C₁ C₂) = Nat.card C₁ * Nat.card C₂ := by
  let e : (C₁ × C₂) ≃ alphabetProductCode C₁ C₂ :=
    { toFun := fun p ↦
        ⟨fun i ↦ (p.1.1 i, p.2.1 i), mem_alphabetProductCode_iff.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun w ↦
        (⟨fun i ↦ (w.1 i).1, (mem_alphabetProductCode_iff.mp w.2).1⟩,
          ⟨fun i ↦ (w.1 i).2, (mem_alphabetProductCode_iff.mp w.2).2⟩)
      left_inv := fun ⟨⟨c₁, _⟩, ⟨c₂, _⟩⟩ ↦ by ext <;> rfl
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun _ ↦ Prod.ext rfl rfl) }
  rw [← Nat.card_congr e, Nat.card_prod]

/-- Covering radius of an alphabet product code is at most `r₁ + r₂`. -/
theorem coveringRadius_alphabetProductCode_le {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {C₁ : Set (ι → α)} {C₂ : Set (ι → β)}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) {r₁ r₂ : ℕ}
    (hr₁ : coveringRadius C₁ ≤ r₁) (hr₂ : coveringRadius C₂ ≤ r₂) :
    coveringRadius (alphabetProductCode C₁ C₂) ≤ r₁ + r₂ := by
  classical
  rw [coveringRadius_le_iff (nonempty_alphabetProductCode h₁ h₂)]
  intro y
  obtain ⟨c₁, hc₁, hb₁⟩ := (coveringRadius_le_iff h₁).mp hr₁ (fun i ↦ (y i).1)
  obtain ⟨c₂, hc₂, hb₂⟩ := (coveringRadius_le_iff h₂).mp hr₂ (fun i ↦ (y i).2)
  refine ⟨fun i ↦ (c₁ i, c₂ i), mem_alphabetProductCode_iff.mpr ⟨hc₁, hc₂⟩, mem_hammingBall.mpr ?_⟩
  have hsub : (Finset.univ.filter fun i : ι ↦ (c₁ i, c₂ i) ≠ y i) ⊆
      (Finset.univ.filter fun i : ι ↦ c₁ i ≠ (y i).1) ∪
        (Finset.univ.filter fun i : ι ↦ c₂ i ≠ (y i).2) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (Prod.ext hnot.1 hnot.2)
  have hdist : hammingDist (fun i ↦ (c₁ i, c₂ i)) y ≤
      hammingDist c₁ (fun i ↦ (y i).1) + hammingDist c₂ (fun i ↦ (y i).2) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact hdist.trans (Nat.add_le_add (mem_hammingBall.mp hb₁) (mem_hammingBall.mp hb₂))

/-- **Alphabet product inequality**:
$K_{q_1 q_2}(n, R_1 + R_2) \le K_{q_1}(n, R_1) K_{q_2}(n, R_2)$. -/
theorem minCoveringCard_mul_alphabet {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (n r₁ r₂ : ℕ) :
    minCoveringCard (q₁ * q₂) n (r₁ + r₂) ≤
      minCoveringCard q₁ n r₁ * minCoveringCard q₂ n r₂ := by
  obtain ⟨C₁, hC₁, hc₁, hr₁⟩ := exists_code_of_minCoveringCard hq₁ n r₁
  obtain ⟨C₂, hC₂, hc₂, hr₂⟩ := exists_code_of_minCoveringCard hq₂ n r₂
  have hcov := coveringRadius_alphabetProductCode_le hC₁ hC₂ hr₁ hr₂
  have hle := minCoveringCard_le_of_equiv (Equiv.refl (Fin n)) finProdFinEquiv.symm
    (nonempty_alphabetProductCode hC₁ hC₂) hcov
  rwa [natCard_alphabetProductCode, hc₁, hc₂] at hle

/-- Alphabet factor extension inequality: $K_{q_1 q_2}(n, R) \le K_{q_1}(n, R) \cdot q_2^n$. -/
theorem minCoveringCard_mul_alphabet_pow {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (n r : ℕ) :
    minCoveringCard (q₁ * q₂) n r ≤ minCoveringCard q₁ n r * q₂ ^ n := by
  have hprod : minCoveringCard (q₁ * q₂) n r ≤
      minCoveringCard q₁ n r * minCoveringCard q₂ n 0 := by
    simpa using minCoveringCard_mul_alphabet hq₁ hq₂ n r 0
  exact hprod.trans (Nat.mul_le_mul_left _ (minCoveringCard_le_pow hq₂ n 0))

end Constructions

/-! ### Explicit propagation bounds and Remark 1 (`rem:keri17`) -/

section PropagatedBounds

/-- Unconditional length-monotonicity step $K_{17}(7, 2) \le 17 \cdot K_{17}(6, 2)$. -/
theorem keri17_step : minCoveringCard 17 7 2 ≤ 17 * minCoveringCard 17 6 2 :=
  minCoveringCard_succ_length_le (q := 17) (by decide) 6 2

/-- From $K_{17}(6, 2) \le 14424$ and length monotonicity,
$K_{17}(7, 2) \le 17 \cdot 14424 = 245208 < 252735$. -/
theorem keri17_improved_bound (h : minCoveringCard 17 6 2 ≤ 14424) :
    minCoveringCard 17 7 2 ≤ 245208 ∧ 245208 < 252735 :=
  ⟨keri17_step.trans (by omega), by decide⟩

/-- Monotonicity propagation from $K_7(8, 4) \le 316$ to $K_7(9, 5) \le 316$. -/
theorem propagated_seven_nine_five (h : minCoveringCard 7 8 4 ≤ 316) :
    minCoveringCard 7 9 5 ≤ 316 :=
  (minCoveringCard_succ_length_succ_radius_le (q := 7) (by decide) 8 4).trans h

/-- Direct-sum construction starting bound for $K_6(10, 4)$ from $K_6(4, 1)$ and $K_6(6, 3)$. -/
theorem directSum_six_ten_four {M₁ M₂ : ℕ} (h₁ : minCoveringCard 6 4 1 ≤ M₁)
    (h₂ : minCoveringCard 6 6 3 ≤ M₂) :
    minCoveringCard 6 10 4 ≤ M₁ * M₂ :=
  (minCoveringCard_directSum (q := 6) (by decide) 4 6 1 3).trans (Nat.mul_le_mul h₁ h₂)

/-- Direct-sum upper bound $K_8(10, 4) \le 23 \cdot 512 = 11776$ from $K_8(4, 2) \le 23$ and
$K_8(6, 2) \le 512$. -/
theorem directSum_eight_ten_four (h₁ : minCoveringCard 8 4 2 ≤ 23)
    (h₂ : minCoveringCard 8 6 2 ≤ 512) :
    minCoveringCard 8 10 4 ≤ 11776 :=
  (minCoveringCard_directSum (q := 8) (by decide) 4 6 2 2).trans
    ((Nat.mul_le_mul h₁ h₂).trans (by decide))

/-- Conditional direct-sum implication: $K_8(4, 2) \le 22$ and $K_8(6, 2) \le 512$ would yield
$K_8(10, 4) \le 11264$. -/
theorem directSum_eight_ten_four_hypothetical (h₁ : minCoveringCard 8 4 2 ≤ 22)
    (h₂ : minCoveringCard 8 6 2 ≤ 512) :
    minCoveringCard 8 10 4 ≤ 11264 :=
  (minCoveringCard_directSum (q := 8) (by decide) 4 6 2 2).trans
    ((Nat.mul_le_mul h₁ h₂).trans (by decide))

end PropagatedBounds

/-! ### Fractional covering linear program (`sec:lb:limits`) -/

section FractionalLP

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Every word `w : ι → α` belongs to exactly
`hammingBallVolume (Fintype.card α) (Fintype.card ι) r` closed Hamming balls of radius `r`. -/
theorem card_balls_containing_word (w : ι → α) (r : ℕ) :
    (Finset.univ.filter fun x : ι → α ↦ w ∈ hammingBall x r).card =
      hammingBallVolume (Fintype.card α) (Fintype.card ι) r := by
  have hball : (Finset.univ.filter fun x : ι → α ↦ w ∈ hammingBall x r) = hammingBall w r := by
    ext x
    simp [mem_hammingBall, hammingDist_comm]
  rw [hball, card_hammingBall]

/-- Any function `f : (ι → α) → ℝ` satisfying the covering constraints
`∑ x ∈ hammingBall w r, f x ≥ 1` for every word `w` has total sum at least `q^n / |B_R|`.
(In particular this holds for any nonnegative feasible point of the fractional covering LP.) -/
theorem fractional_covering_lp_lower_bound (r : ℕ) (f : (ι → α) → ℝ)
    (hf_cover : ∀ w : ι → α, 1 ≤ ∑ x ∈ hammingBall w r, f x) :
    (Fintype.card α : ℝ) ^ Fintype.card ι /
      (hammingBallVolume (Fintype.card α) (Fintype.card ι) r : ℝ) ≤ ∑ x : ι → α, f x := by
  have hV_pos : (0 : ℝ) < hammingBallVolume (Fintype.card α) (Fintype.card ι) r :=
    Nat.cast_pos.mpr (hammingBallVolume_pos (Fintype.card α) (Fintype.card ι) r)
  have hsum_ge : (Fintype.card α : ℝ) ^ Fintype.card ι ≤
      ∑ w : ι → α, ∑ x ∈ hammingBall w r, f x := by
    have hcard : (Fintype.card α : ℝ) ^ Fintype.card ι = ∑ _w : ι → α, (1 : ℝ) := by
      simp [Fintype.card_pi]
    rw [hcard]
    exact Finset.sum_le_sum fun w _ ↦ hf_cover w
  have hswap : (∑ w : ι → α, ∑ x ∈ hammingBall w r, f x) =
      (hammingBallVolume (Fintype.card α) (Fintype.card ι) r : ℝ) * ∑ x : ι → α, f x := by
    have hsplit : (∑ w : ι → α, ∑ x ∈ hammingBall w r, f x) =
        ∑ w : ι → α, ∑ x : ι → α, if x ∈ hammingBall w r then f x else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit, Finset.sum_comm]
    have hinner : ∀ x : ι → α, (∑ w : ι → α, if x ∈ hammingBall w r then f x else 0) =
        (hammingBallVolume (Fintype.card α) (Fintype.card ι) r : ℝ) * f x := fun x ↦ by
      have hite : ∀ w : ι → α, (if x ∈ hammingBall w r then f x else 0) =
          if w ∈ hammingBall x r then f x else 0 := fun w ↦ by
        simp [mem_hammingBall, hammingDist_comm]
      simp_rw [hite, ← Finset.sum_filter]
      rw [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, card_hammingBall,
        nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hswap] at hsum_ge
  exact (div_le_iff₀' hV_pos).mpr hsum_ge

/-- The uniform solution `f(x) = 1 / |B_R|` is feasible for the fractional covering LP and attains
the exact optimum `q^n / |B_R|`. -/
theorem fractional_covering_lp_uniform_feasible_and_attains (r : ℕ) :
    let V : ℝ := hammingBallVolume (Fintype.card α) (Fintype.card ι) r
    let f : (ι → α) → ℝ := fun _ ↦ V⁻¹
    (∀ x : ι → α, 0 ≤ f x) ∧
      (∀ w : ι → α, ∑ x ∈ hammingBall w r, f x = 1) ∧
      ∑ x : ι → α, f x = (Fintype.card α : ℝ) ^ Fintype.card ι / V := by
  intro V f
  have hV_pos : (0 : ℝ) < V :=
    Nat.cast_pos.mpr (hammingBallVolume_pos (Fintype.card α) (Fintype.card ι) r)
  refine ⟨fun _ ↦ by positivity, fun w ↦ ?_, ?_⟩
  · rw [Finset.sum_const, card_hammingBall, nsmul_eq_mul]
    exact mul_inv_cancel₀ hV_pos.ne'
  · simp [f, Finset.sum_const, Fintype.card_pi, div_eq_mul_inv]

end FractionalLP

end Papers.arxiv_2608_19872
