module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Wilson, "A face-isolation proof of
   the two-variable Gaussian Moments Conjecture", arXiv:2607.23887,
   https://arxiv.org/abs/2607.23887. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: The Mixed-Edge Lemma

Formalization of Section 5 (`sec:edge`, Lemma `lem:edge`) of Michael Wilson,
*A face-isolation proof of the two-variable Gaussian Moments Conjecture* (`arXiv:2607.23887`),
proved under standard Lean axioms.

Given a finite set `S ⊂ ℕ × ℕ` carrying weights `w(a, b) = a - b` of both strict signs, we
construct a primitive integral linear form `ℓ(a, b) = c * a + d * b` with `c + d > 0` whose
minimum `λ` on `S` satisfies `0 ≤ λ / (c + d)` and whose exposed face
`F = {α ∈ S | ℓ(α) = λ}` does not have a single strict sign of `w`.
-/

public section

namespace Papers.arxiv_2607_23887

/-- Weight `w(a, b) = a - b` of a lattice exponent pair `(a, b) ∈ ℕ × ℕ`. -/
@[expose] def pairWeight (α : ℕ × ℕ) : ℤ := (α.1 : ℤ) - (α.2 : ℤ)

@[simp]
theorem pairWeight_apply (α : ℕ × ℕ) : pairWeight α = (α.1 : ℤ) - (α.2 : ℤ) := rfl

theorem pairWeight_def : pairWeight = fun α : ℕ × ℕ ↦ (α.1 : ℤ) - (α.2 : ℤ) := rfl

/-- Evaluation `ℓ(a, b) = c * a + d * b` of an integral linear form on `(a, b) ∈ ℕ × ℕ`. -/
@[expose] def evalForm (c d : ℤ) (α : ℕ × ℕ) : ℤ := c * (α.1 : ℤ) + d * (α.2 : ℤ)

@[simp]
theorem evalForm_apply (c d : ℤ) (α : ℕ × ℕ) :
    evalForm c d α = c * (α.1 : ℤ) + d * (α.2 : ℤ) := rfl

theorem evalForm_def :
    evalForm = fun (c d : ℤ) (α : ℕ × ℕ) ↦ c * (α.1 : ℤ) + d * (α.2 : ℤ) := rfl

/-- Rational weight `w(a, b) = a - b` of a lattice pair. -/
private def wQ (α : ℕ × ℕ) : ℚ := (α.1 : ℚ) - (α.2 : ℚ)

/-- Rational coordinate sum `s(a, b) = a + b` of a lattice pair. -/
private def sQ (α : ℕ × ℕ) : ℚ := (α.1 : ℚ) + (α.2 : ℚ)

/-- Shifted coordinate sum `u_t(a, b) = a + b - 2 * t` relative to diagonal point `(t, t)`. -/
private def uQ (t : ℚ) (α : ℕ × ℕ) : ℚ := sQ α - 2 * t

/-- Common coordinate `t` where the line through `α₁` and `α₂` meets the diagonal `x = y`. -/
private def diagMeet (α₁ α₂ : ℕ × ℕ) : ℚ :=
  ((α₁.1 : ℚ) * (α₂.2 : ℚ) - (α₂.1 : ℚ) * (α₁.2 : ℚ)) / (wQ α₁ - wQ α₂)

private lemma wQ_eq_cast (α : ℕ × ℕ) : wQ α = (pairWeight α : ℚ) := by
  simp [wQ, pairWeight]

private lemma wQ_pos_iff {α : ℕ × ℕ} : 0 < wQ α ↔ 0 < pairWeight α := by
  rw [wQ_eq_cast]
  exact Int.cast_pos

private lemma wQ_neg_iff {α : ℕ × ℕ} : wQ α < 0 ↔ pairWeight α < 0 := by
  rw [wQ_eq_cast]
  exact Int.cast_lt_zero

private lemma wQ_eq_zero_iff {α : ℕ × ℕ} : wQ α = 0 ↔ pairWeight α = 0 := by
  rw [wQ_eq_cast]
  exact Int.cast_eq_zero

private lemma diagMeet_nonneg {α₁ α₂ : ℕ × ℕ} (h₁ : 0 < wQ α₁) (h₂ : wQ α₂ < 0) :
    0 ≤ diagMeet α₁ α₂ := by
  have hb₁ : (α₁.2 : ℚ) < (α₁.1 : ℚ) := by linarith [show 0 < (α₁.1 : ℚ) - (α₁.2 : ℚ) from h₁]
  have ha₂ : (α₂.1 : ℚ) < (α₂.2 : ℚ) := by linarith [show (α₂.1 : ℚ) - (α₂.2 : ℚ) < 0 from h₂]
  have hb₁_nn : (0 : ℚ) ≤ α₁.2 := Nat.cast_nonneg _
  have ha₂_nn : (0 : ℚ) ≤ α₂.1 := Nat.cast_nonneg _
  have hnum : 0 ≤ (α₁.1 : ℚ) * (α₂.2 : ℚ) - (α₂.1 : ℚ) * (α₁.2 : ℚ) := by nlinarith
  have hden : 0 < wQ α₁ - wQ α₂ := by linarith
  exact div_nonneg hnum hden.le

private lemma slope_diff_identity (t : ℚ) (α₁ α₂ : ℕ × ℕ) (hden : wQ α₁ - wQ α₂ ≠ 0) :
    uQ t α₁ * wQ α₂ - uQ t α₂ * wQ α₁ =
      2 * (wQ α₁ - wQ α₂) * (t - diagMeet α₁ α₂) := by
  simp only [uQ, sQ, wQ, diagMeet] at *
  field_simp [hden]
  ring

private lemma slope_le_iff_le_diagMeet {t : ℚ} {α₁ α₂ : ℕ × ℕ}
    (h₁ : 0 < wQ α₁) (h₂ : wQ α₂ < 0) :
    uQ t α₂ / wQ α₂ ≤ uQ t α₁ / wQ α₁ ↔ t ≤ diagMeet α₁ α₂ := by
  have hden : 0 < wQ α₁ - wQ α₂ := by linarith
  have hid := slope_diff_identity t α₁ α₂ hden.ne'
  have hneg_pos : 0 < -wQ α₂ := neg_pos.mpr h₂
  have hrew : uQ t α₂ / wQ α₂ = (-uQ t α₂) / (-wQ α₂) := by
    rw [neg_div_neg_eq]
  rw [hrew, div_le_div_iff₀ hneg_pos h₁]
  constructor
  · intro h
    have hnonpos : 2 * (wQ α₁ - wQ α₂) * (t - diagMeet α₁ α₂) ≤ 0 := by linarith
    nlinarith
  · intro h
    have hnonpos : 2 * (wQ α₁ - wQ α₂) * (t - diagMeet α₁ α₂) ≤ 0 := by nlinarith
    linarith

private lemma slope_eq_iff_eq_diagMeet {t : ℚ} {α₁ α₂ : ℕ × ℕ}
    (h₁ : 0 < wQ α₁) (h₂ : wQ α₂ < 0) :
    uQ t α₂ / wQ α₂ = uQ t α₁ / wQ α₁ ↔ t = diagMeet α₁ α₂ := by
  have hden : 0 < wQ α₁ - wQ α₂ := by linarith
  have hid := slope_diff_identity t α₁ α₂ hden.ne'
  rw [div_eq_div_iff h₂.ne h₁.ne']
  constructor
  · intro h
    have hzero : 2 * (wQ α₁ - wQ α₂) * (t - diagMeet α₁ α₂) = 0 := by linarith
    have hfac : t - diagMeet α₁ α₂ = 0 := by
      rcases mul_eq_zero.mp hzero with h2 | hsub
      · linarith
      · exact hsub
    linarith
  · intro h
    have hzero : 2 * (wQ α₁ - wQ α₂) * (t - diagMeet α₁ α₂) = 0 := by
      rw [h, sub_self, mul_zero]
    linarith

private lemma evalForm_unreduced_eq (m n : ℤ) (hn : n ≠ 0) (t : ℚ) (α : ℕ × ℕ) :
    (evalForm (n - m) (n + m) α : ℚ) - (((n - m) + (n + m) : ℤ) : ℚ) * t =
      (n : ℚ) * (uQ t α - ((m : ℚ) / (n : ℚ)) * wQ α) := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simp only [evalForm, uQ, sQ, wQ, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  field_simp [hnq]
  ring

private lemma primitive_reduction (c₀ d₀ : ℤ) (hsum : 0 < c₀ + d₀) :
    ∃ c d : ℤ, 0 < c + d ∧ Int.gcd c d = 1 ∧
      ∀ α : ℕ × ℕ, (evalForm c₀ d₀ α : ℚ) = (Int.gcd c₀ d₀ : ℚ) * (evalForm c d α : ℚ) := by
  set g : ℕ := Int.gcd c₀ d₀
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [Int.gcd_eq_zero_iff] at hg0
    omega
  have hg_pos : (0 : ℤ) < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg_ne)
  obtain ⟨c, hc⟩ := Int.gcd_dvd_left c₀ d₀
  obtain ⟨d, hd⟩ := Int.gcd_dvd_right c₀ d₀
  refine ⟨c, d, ?_, ?_, ?_⟩
  · nlinarith
  · set k : ℕ := Int.gcd c d
    obtain ⟨c', hc'⟩ := Int.gcd_dvd_left c d
    obtain ⟨d', hd'⟩ := Int.gcd_dvd_right c d
    have hdvd_c₀ : ((g * k : ℕ) : ℤ) ∣ c₀ := ⟨c', by push_cast; rw [hc, hc']; ring⟩
    have hdvd_d₀ : ((g * k : ℕ) : ℤ) ∣ d₀ := ⟨d', by push_cast; rw [hd, hd']; ring⟩
    have hdvd_g : g * k ∣ g := Int.dvd_gcd hdvd_c₀ hdvd_d₀
    have hk_pos : 0 < k := by
      refine Nat.pos_of_ne_zero (fun hk0 ↦ ?_)
      simp only [hk0, mul_zero, zero_dvd_iff] at hdvd_g
      exact hg_ne hdvd_g
    have hk_le : k ≤ 1 := by
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) hdvd_g
      nlinarith
    omega
  · intro α
    have hcQ : (c₀ : ℚ) = ((Int.gcd c₀ d₀ : ℕ) : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hdQ : (d₀ : ℚ) = ((Int.gcd c₀ d₀ : ℕ) : ℚ) * (d : ℚ) := by exact_mod_cast hd
    calc
      (evalForm c₀ d₀ α : ℚ) = (c₀ : ℚ) * (α.1 : ℚ) + (d₀ : ℚ) * (α.2 : ℚ) := by
          simp [evalForm]
      _ = ((Int.gcd c₀ d₀ : ℕ) : ℚ) * (c : ℚ) * (α.1 : ℚ) +
            ((Int.gcd c₀ d₀ : ℕ) : ℚ) * (d : ℚ) * (α.2 : ℚ) := by
          rw [hcQ, hdQ]
      _ = (Int.gcd c₀ d₀ : ℚ) * (evalForm c d α : ℚ) := by
          simp only [evalForm, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          ring

/-- If a finite set `S ⊂ ℕ × ℕ` carries weights `a - b` of both strict signs, then there
exists a primitive integral linear form `ℓ(a, b) = c * a + d * b` with `c + d > 0` whose
minimum `λ` on `S` satisfies `0 ≤ (λ : ℚ) / (c + d)` (equivalently `0 ≤ λ`) and whose exposed
face `F = {α ∈ S | c * α.1 + d * α.2 = λ}` does not have a single strict sign of `a - b`. -/
theorem mixed_edge {S : Finset (ℕ × ℕ)}
    (hpos : ∃ α ∈ S, 0 < pairWeight α)
    (hneg : ∃ α ∈ S, pairWeight α < 0) :
    ∃ c d : ℤ, 0 < c + d ∧ Int.gcd c d = 1 ∧
      ∃ (hS : S.Nonempty),
        let lam := (S.image (evalForm c d)).min' (hS.image _)
        let F := S.filter (fun α ↦ evalForm c d α = lam)
        0 ≤ (lam : ℚ) / ((c + d : ℤ) : ℚ) ∧
          ¬ ((∀ α ∈ F, 0 < pairWeight α) ∨ (∀ α ∈ F, pairWeight α < 0)) := by
  let S₀ := S.filter (fun α ↦ pairWeight α = 0)
  let Spos := S.filter (fun α ↦ 0 < pairWeight α)
  let Sneg := S.filter (fun α ↦ pairWeight α < 0)
  have hSpos : Spos.Nonempty := by
    rcases hpos with ⟨α, hα, hw⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, hw⟩⟩
  have hSneg : Sneg.Nonempty := by
    rcases hneg with ⟨α, hα, hw⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, hw⟩⟩
  have hS : S.Nonempty := by
    rcases hpos with ⟨α, hα, _⟩
    exact ⟨α, hα⟩
  let T : Finset ℚ :=
    S₀.image (fun α ↦ (α.1 : ℚ)) ∪
      Spos.biUnion (fun α₁ ↦ Sneg.image (fun α₂ ↦ diagMeet α₁ α₂))
  have hT : T.Nonempty := by
    rcases hSpos with ⟨α₁, h₁⟩
    rcases hSneg with ⟨α₂, h₂⟩
    refine ⟨diagMeet α₁ α₂, Finset.mem_union_right _ ?_⟩
    exact Finset.mem_biUnion.mpr ⟨α₁, h₁, Finset.mem_image.mpr ⟨α₂, h₂, rfl⟩⟩
  let t : ℚ := T.min' hT
  have ht_nonneg : 0 ≤ t := by
    refine (Finset.le_min'_iff T hT).mpr ?_
    intro x hx
    rcases Finset.mem_union.mp hx with hx₀ | hx₁₂
    · rcases Finset.mem_image.mp hx₀ with ⟨α, _, rfl⟩
      exact Nat.cast_nonneg _
    · rcases Finset.mem_biUnion.mp hx₁₂ with ⟨α₁, hp₁, hx₂⟩
      rcases Finset.mem_image.mp hx₂ with ⟨α₂, hp₂, rfl⟩
      exact diagMeet_nonneg (wQ_pos_iff.mpr (Finset.mem_filter.mp hp₁).2)
        (wQ_neg_iff.mpr (Finset.mem_filter.mp hp₂).2)
  have ht_zero : ∀ α ∈ S₀, 0 ≤ uQ t α := by
    intro α hα
    have hmem : (α.1 : ℚ) ∈ T :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
    have hle : t ≤ (α.1 : ℚ) := Finset.min'_le T _ hmem
    have hw0 : (α.1 : ℤ) - (α.2 : ℤ) = 0 := (Finset.mem_filter.mp hα).2
    have heq : (α.1 : ℚ) = (α.2 : ℚ) := by exact_mod_cast sub_eq_zero.mp hw0
    unfold uQ sQ
    linarith
  have ht_pair : ∀ α₁ ∈ Spos, ∀ α₂ ∈ Sneg, uQ t α₂ / wQ α₂ ≤ uQ t α₁ / wQ α₁ := by
    intro α₁ h₁ α₂ h₂
    have hmem : diagMeet α₁ α₂ ∈ T :=
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨α₁, h₁, Finset.mem_image.mpr ⟨α₂, h₂, rfl⟩⟩)
    have hle : t ≤ diagMeet α₁ α₂ := Finset.min'_le T _ hmem
    exact (slope_le_iff_le_diagMeet (wQ_pos_iff.mpr (Finset.mem_filter.mp h₁).2)
      (wQ_neg_iff.mpr (Finset.mem_filter.mp h₂).2)).mpr hle
  let L : Finset ℚ := Sneg.image (fun α₂ ↦ uQ t α₂ / wQ α₂)
  have hL : L.Nonempty := hSneg.image _
  let q : ℚ := L.max' hL
  have hq_neg : ∀ α₂ ∈ Sneg, uQ t α₂ / wQ α₂ ≤ q :=
    fun α₂ h₂ ↦ Finset.le_max' L _ (Finset.mem_image.mpr ⟨α₂, h₂, rfl⟩)
  have hq_pos : ∀ α₁ ∈ Spos, q ≤ uQ t α₁ / wQ α₁ := by
    intro α₁ h₁
    refine (Finset.max'_le_iff L hL).mpr ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨α₂, h₂, rfl⟩
    exact ht_pair α₁ h₁ α₂ h₂
  have hmem_t : t ∈ T := Finset.min'_mem T hT
  have hwit : ∃ αStar ∈ S, uQ t αStar - q * wQ αStar = 0 ∧
      ∃ βStar ∈ S, uQ t βStar - q * wQ βStar = 0 ∧
        ¬ (0 < pairWeight αStar ∧ 0 < pairWeight βStar) ∧
        ¬ (pairWeight αStar < 0 ∧ pairWeight βStar < 0) := by
    rcases Finset.mem_union.mp hmem_t with ht₀ | ht₁₂
    · rcases Finset.mem_image.mp ht₀ with ⟨α₀, hα₀, hα₀t⟩
      rcases Finset.mem_filter.mp hα₀ with ⟨hα₀S, hw₀⟩
      have hwQ₀ : wQ α₀ = 0 := wQ_eq_zero_iff.mpr hw₀
      have heq : (α₀.1 : ℚ) = (α₀.2 : ℚ) := by exact_mod_cast sub_eq_zero.mp hw₀
      have hu₀ : uQ t α₀ = 0 := by
        unfold uQ sQ
        linarith
      have hvan : uQ t α₀ - q * wQ α₀ = 0 := by rw [hu₀, hwQ₀]; ring
      exact ⟨α₀, hα₀S, hvan, α₀, hα₀S, hvan, by omega, by omega⟩
    · rcases Finset.mem_biUnion.mp ht₁₂ with ⟨α₁, h₁, ht₂⟩
      rcases Finset.mem_image.mp ht₂ with ⟨α₂, h₂, hdiag⟩
      rcases Finset.mem_filter.mp h₁ with ⟨h₁S, hw₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨h₂S, hw₂⟩
      have hwQ₁ : 0 < wQ α₁ := wQ_pos_iff.mpr hw₁
      have hwQ₂ : wQ α₂ < 0 := wQ_neg_iff.mpr hw₂
      have heq_slope : uQ t α₂ / wQ α₂ = uQ t α₁ / wQ α₁ :=
        (slope_eq_iff_eq_diagMeet hwQ₁ hwQ₂).mpr hdiag.symm
      have hle₁ : q ≤ uQ t α₁ / wQ α₁ := hq_pos α₁ h₁
      have hle₂ : uQ t α₂ / wQ α₂ ≤ q := hq_neg α₂ h₂
      have hq₁ : uQ t α₁ / wQ α₁ = q := by linarith
      have hq₂ : uQ t α₂ / wQ α₂ = q := by linarith
      have hvan₁ : uQ t α₁ - q * wQ α₁ = 0 := by
        rw [← hq₁, div_mul_cancel₀ _ hwQ₁.ne', sub_self]
      have hvan₂ : uQ t α₂ - q * wQ α₂ = 0 := by
        rw [← hq₂, div_mul_cancel₀ _ hwQ₂.ne, sub_self]
      exact ⟨α₁, h₁S, hvan₁, α₂, h₂S, hvan₂, by omega, by omega⟩
  let m : ℤ := q.num
  let n : ℤ := (q.den : ℤ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr q.den_pos
  have hq_eq : (m : ℚ) / (n : ℚ) = q := Rat.num_div_den q
  let c₀ : ℤ := n - m
  let d₀ : ℤ := n + m
  have hsum₀ : 0 < c₀ + d₀ := by dsimp [c₀, d₀]; linarith
  obtain ⟨c, d, hsum, hgcd, hscale⟩ := primitive_reduction c₀ d₀ hsum₀
  set g : ℕ := Int.gcd c₀ d₀
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [Int.gcd_eq_zero_iff] at hg0
    dsimp [c₀, d₀] at hg0
    omega
  have hg_pos : (0 : ℚ) < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg_ne)
  have hform_rel : ∀ α : ℕ × ℕ,
      (evalForm c d α : ℚ) - ((c + d : ℤ) : ℚ) * t =
        ((n : ℚ) / (g : ℚ)) * (uQ t α - q * wQ α) := by
    intro α
    have h₁ := evalForm_unreduced_eq m n hn_pos.ne' t α
    rw [hq_eq] at h₁
    have h₂ := hscale α
    have hsum_rel : (g : ℚ) * ((c + d : ℤ) : ℚ) = ((c₀ + d₀ : ℤ) : ℚ) := by
      have hc : (c₀ : ℚ) = (g : ℚ) * (c : ℚ) := by
        have := hscale (1, 0)
        simpa [evalForm] using this
      have hd : (d₀ : ℚ) = (g : ℚ) * (d : ℚ) := by
        have := hscale (0, 1)
        simpa [evalForm] using this
      push_cast
      linarith
    have hmul : (g : ℚ) * ((evalForm c d α : ℚ) - ((c + d : ℤ) : ℚ) * t) =
        (n : ℚ) * (uQ t α - q * wQ α) := by
      calc
        (g : ℚ) * ((evalForm c d α : ℚ) - ((c + d : ℤ) : ℚ) * t)
            = (g : ℚ) * (evalForm c d α : ℚ) - ((g : ℚ) * ((c + d : ℤ) : ℚ)) * t := by ring
        _ = (evalForm c₀ d₀ α : ℚ) - ((c₀ + d₀ : ℤ) : ℚ) * t := by rw [← h₂, hsum_rel]
        _ = (n : ℚ) * (uQ t α - q * wQ α) := h₁
    calc
      (evalForm c d α : ℚ) - ((c + d : ℤ) : ℚ) * t
          = ((g : ℚ) * ((evalForm c d α : ℚ) - ((c + d : ℤ) : ℚ) * t)) / (g : ℚ) := by
              rw [mul_div_cancel_left₀ _ hg_pos.ne']
      _ = ((n : ℚ) * (uQ t α - q * wQ α)) / (g : ℚ) := by rw [hmul]
      _ = ((n : ℚ) / (g : ℚ)) * (uQ t α - q * wQ α) := by ring
  have hfac_pos : 0 < (n : ℚ) / (g : ℚ) :=
    div_pos (Int.cast_pos.mpr hn_pos) hg_pos
  have hall_ge : ∀ α ∈ S, ((c + d : ℤ) : ℚ) * t ≤ (evalForm c d α : ℚ) := by
    intro α hα
    have hnonneg : 0 ≤ uQ t α - q * wQ α := by
      rcases lt_trichotomy (pairWeight α) 0 with hw_neg | hw_zero | hw_pos
      · have h₂ : α ∈ Sneg := Finset.mem_filter.mpr ⟨hα, hw_neg⟩
        have hwQ : wQ α < 0 := wQ_neg_iff.mpr hw_neg
        have hneg_pos : 0 < -wQ α := neg_pos.mpr hwQ
        have hle : (-uQ t α) / (-wQ α) ≤ q := by
          rw [neg_div_neg_eq]
          exact hq_neg α h₂
        rw [div_le_iff₀ hneg_pos] at hle
        linarith
      · have h₀ : α ∈ S₀ := Finset.mem_filter.mpr ⟨hα, hw_zero⟩
        have hwQ : wQ α = 0 := wQ_eq_zero_iff.mpr hw_zero
        have hu := ht_zero α h₀
        rw [hwQ]
        linarith
      · have h₁ : α ∈ Spos := Finset.mem_filter.mpr ⟨hα, hw_pos⟩
        have hwQ : 0 < wQ α := wQ_pos_iff.mpr hw_pos
        have hle := hq_pos α h₁
        rw [le_div_iff₀ hwQ] at hle
        linarith
    have hdiff := hform_rel α
    have hprod_nn : 0 ≤ ((n : ℚ) / (g : ℚ)) * (uQ t α - q * wQ α) :=
      mul_nonneg hfac_pos.le hnonneg
    linarith
  rcases hwit with ⟨αStar, hαStarS, hvanαStar, βStar, hβStarS, hvanβStar, hnot_pos, hnot_neg⟩
  refine ⟨c, d, hsum, hgcd, hS, ?_⟩
  dsimp only
  set lam : ℤ := (S.image (evalForm c d)).min' (hS.image _)
  set F : Finset (ℕ × ℕ) := S.filter (fun α ↦ evalForm c d α = lam)
  have hlam_eq : (lam : ℚ) = ((c + d : ℤ) : ℚ) * t := by
    have hαStar_eq : (evalForm c d αStar : ℚ) = ((c + d : ℤ) : ℚ) * t := by
      have h := hform_rel αStar
      rw [hvanαStar, mul_zero] at h
      linarith
    have hle₁ : (lam : ℚ) ≤ ((c + d : ℤ) : ℚ) * t := by
      rw [← hαStar_eq]
      exact Int.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨αStar, hαStarS, rfl⟩))
    have hmem_lam : lam ∈ S.image (evalForm c d) := Finset.min'_mem _ (hS.image _)
    rcases Finset.mem_image.mp hmem_lam with ⟨γ, hγS, hγ_eq⟩
    have hle₂ : ((c + d : ℤ) : ℚ) * t ≤ (lam : ℚ) := by
      rw [← hγ_eq]
      exact hall_ge γ hγS
    linarith
  refine ⟨?_, ?_⟩
  · rw [hlam_eq]
    have hcd_ne : ((c + d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsum.ne'
    rw [mul_div_cancel_left₀ _ hcd_ne]
    exact ht_nonneg
  · have hmemF_of_van : ∀ α ∈ S, uQ t α - q * wQ α = 0 → α ∈ F := by
      intro α hαS hvan
      refine Finset.mem_filter.mpr ⟨hαS, ?_⟩
      have h := hform_rel α
      rw [hvan, mul_zero, ← hlam_eq] at h
      exact Int.cast_injective (sub_eq_zero.mp h)
    have hαStarF : αStar ∈ F := hmemF_of_van αStar hαStarS hvanαStar
    have hβStarF : βStar ∈ F := hmemF_of_van βStar hβStarS hvanβStar
    rintro (hall_pos | hall_neg)
    · exact hnot_pos ⟨hall_pos αStar hαStarF, hall_pos βStar hβStarF⟩
    · exact hnot_neg ⟨hall_neg αStar hαStarF, hall_neg βStar hβStarF⟩

end Papers.arxiv_2607_23887
