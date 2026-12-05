module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4.1 & 4.3: Unconditional and BMM Conditional Lower Bounds for Geometric-CLAV

This module formalizes Sections 4.1 and 4.3 of `arXiv:2601.09489` (Section 4.2, Theorem
`thm:condlb1`, lives in `Papers.arxiv_2601_09489.GeoCondLB1`):

* **Section 4.1 (`sec:geolbuncon`, Theorem `thm:geolbuncon`)**:
  - `axisPoint`, `uncondPts`, `validRect`, `rectRank`, `rectOrder`, `uncondBitInstance`.
  - `thm_geolbuncon_state` and `thm_geolbuncon`: any exact data structure (or
    `StaticCellProbeScheme`) for `d`-dimensional Geometric-CLAV with `n` users and `m` points
    requires at least `min n ((m / (2 * d)) ^ (2 * d))` bits of storage regardless of query time.
* **Section 4.3 (`sec:condlb2`, Conjecture 4 & Theorem `thm:condlb2`)**:
  - `bmmPts`, `bmmRect`, `bmmGeoInstance`, `bmmGeoInstance_tripleCount_le`, and
    `bmmGeoInstance_geoClavCount_pos_iff`: exact 2D two-segment geometric reduction from
    `m × m` Boolean Matrix Multiplication to 2D Geometric-CLAV on `2m` users, `2m` points,
    and at most `2 m^2` triplets.
  - `CombinatorialBMMConjecture` (Conjecture 4, `main.tex:820-830`, faithfully scoped to a
    combinatorial algorithm class to avoid vacuity against algebraic Strassen-type algorithms),
    `thm_condlb2`, and a concrete non-vacuity witness `combinatorialBMMConjecture_witness`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### Section 4.1: Unconditional Space Lower Bound (`thm:geolbuncon`) -/

/-- Axis-aligned point `X_{i:s}` having `s` in coordinate `i` and `0` in all other coordinates
(`main.tex:664`). -/
def axisPoint (d : ℕ) (i : Fin d) (s : ℤ) : Fin d → ℝ :=
  fun c => if c = i then (s : ℝ) else 0

/-- Coordinate evaluation of `axisPoint`. -/
theorem axisPoint_apply (d : ℕ) (i c : Fin d) (s : ℤ) :
    axisPoint d i s c = if c = i then (s : ℝ) else 0 := by rfl

/-- Two nonzero axis points are equal iff they share both axis index and signed coordinate. -/
theorem axisPoint_inj {d : ℕ} {i₁ i₂ : Fin d} {s₁ s₂ : ℤ} (hs₁ : s₁ ≠ 0)
    (heq : axisPoint d i₁ s₁ = axisPoint d i₂ s₂) : i₁ = i₂ ∧ s₁ = s₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hval := congrFun heq i₁
    simp only [axisPoint, ↓reduceIte, hne] at hval
    exact hs₁ (Int.cast_eq_zero.mp hval)
  subst hi
  have hval := congrFun heq i₁
  simp only [axisPoint, ↓reduceIte] at hval
  exact ⟨rfl, Int.cast_injective hval⟩

/-- The `m` distinct points `X` in `ℝ^d` used in Section 4.1 (`main.tex:665-669`):
the `2 * d * m'` axis points `X_{i:s}` (`1 ≤ |s| ≤ m' = ⌊m / (2d)⌋`), padded when `2d ∤ m` with
`m - 2 d m'` extra points `X_{0:m'+1+t}` strictly outside `[-m', m']^d`. -/
def uncondPts (d m : ℕ) (hd : 0 < d) (idx : Fin m) : Fin d → ℝ :=
  let m' := m / (2 * d)
  if hlt : idx.val < 2 * d * m' then
    if hm' : 0 < m' then
      let ax : Fin d := ⟨idx.val / (2 * m'), by
        have hpos : 0 < 2 * m' := by omega
        exact Nat.div_lt_of_lt_mul (by linarith [mul_comm d (2 * m')])⟩
      let rem := idx.val % (2 * m')
      let s : ℤ := if rem < m' then -((rem + 1 : ℕ) : ℤ) else ((rem - m' + 1 : ℕ) : ℤ)
      axisPoint d ax s
    else axisPoint d ⟨0, hd⟩ ((idx.val + 1 : ℕ) : ℤ)
  else
    axisPoint d ⟨0, hd⟩ ((m' + 1 + (idx.val - 2 * d * m') : ℕ) : ℤ)

/-- All `m` points in `uncondPts d m hd` are pairwise distinct. -/
theorem uncondPts_injective (d m : ℕ) (hd : 0 < d) : Function.Injective (uncondPts d m hd) := by
  intro a b hab
  let m' := m / (2 * d)
  by_cases hm' : 0 < m'
  · have h2m' : 0 < 2 * m' := by omega
    have hm'Raw : 0 < m / (2 * d) := hm'
    by_cases ha : a.val < 2 * d * m' <;> by_cases hb : b.val < 2 * d * m'
    · have haRaw : a.val < 2 * d * (m / (2 * d)) := ha
      have hbRaw : b.val < 2 * d * (m / (2 * d)) := hb
      unfold uncondPts at hab
      dsimp only at hab
      simp only [haRaw, hbRaw, hm'Raw, ↓reduceDIte] at hab
      set sa : ℤ := if a.val % (2 * m') < m' then -((a.val % (2 * m') + 1 : ℕ) : ℤ)
        else ((a.val % (2 * m') - m' + 1 : ℕ) : ℤ)
      set sb : ℤ := if b.val % (2 * m') < m' then -((b.val % (2 * m') + 1 : ℕ) : ℤ)
        else ((b.val % (2 * m') - m' + 1 : ℕ) : ℤ)
      have hsa : sa ≠ 0 := by
        dsimp only [sa]; split_ifs <;> omega
      obtain ⟨hax, hs⟩ := axisPoint_inj hsa hab
      have hdiv : a.val / (2 * m') = b.val / (2 * m') := Fin.mk.inj hax
      have hrem_a : a.val % (2 * m') < 2 * m' := Nat.mod_lt _ h2m'
      have hrem_b : b.val % (2 * m') < 2 * m' := Nat.mod_lt _ h2m'
      have hmod : a.val % (2 * m') = b.val % (2 * m') := by
        dsimp only [sa, sb] at hs
        split_ifs at hs <;> omega
      exact Fin.ext (by
        rw [← Nat.div_add_mod a.val (2 * m'), ← Nat.div_add_mod b.val (2 * m'), hdiv, hmod])
    · exfalso
      have haRaw : a.val < 2 * d * (m / (2 * d)) := ha
      have hbRaw : ¬ b.val < 2 * d * (m / (2 * d)) := hb
      unfold uncondPts at hab
      dsimp only at hab
      simp only [haRaw, hbRaw, hm'Raw, ↓reduceDIte] at hab
      have h0 := congrFun hab ⟨0, hd⟩
      simp only [axisPoint, ↓reduceIte] at h0
      have hrem_a : a.val % (2 * m') < 2 * m' := Nat.mod_lt _ h2m'
      have hle : (if (⟨0, hd⟩ : Fin d) = ⟨a.val / (2 * m'), by
            exact Nat.div_lt_of_lt_mul (by linarith [mul_comm d (2 * m')])⟩ then
            ((if a.val % (2 * m') < m' then -((a.val % (2 * m') + 1 : ℕ) : ℤ)
              else ((a.val % (2 * m') - m' + 1 : ℕ) : ℤ) : ℤ) : ℝ) else 0) ≤ (m' : ℝ) := by
        split_ifs
        · exact_mod_cast (by omega : -((a.val % (2 * m') + 1 : ℕ) : ℤ) ≤ (m' : ℤ))
        · exact_mod_cast (by omega : ((a.val % (2 * m') - m' + 1 : ℕ) : ℤ) ≤ (m' : ℤ))
        · exact Nat.cast_nonneg m'
      have hgt : (m' : ℝ) < (((m' + 1 + (b.val - 2 * d * m') : ℕ) : ℤ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (b.val - 2 * d * m')]
      linarith
    · exfalso
      have haRaw : ¬ a.val < 2 * d * (m / (2 * d)) := ha
      have hbRaw : b.val < 2 * d * (m / (2 * d)) := hb
      unfold uncondPts at hab
      dsimp only at hab
      simp only [haRaw, hbRaw, hm'Raw, ↓reduceDIte] at hab
      have h0 := congrFun hab ⟨0, hd⟩
      simp only [axisPoint, ↓reduceIte] at h0
      have hrem_b : b.val % (2 * m') < 2 * m' := Nat.mod_lt _ h2m'
      have hle : (if (⟨0, hd⟩ : Fin d) = ⟨b.val / (2 * m'), by
            exact Nat.div_lt_of_lt_mul (by linarith [mul_comm d (2 * m')])⟩ then
            ((if b.val % (2 * m') < m' then -((b.val % (2 * m') + 1 : ℕ) : ℤ)
              else ((b.val % (2 * m') - m' + 1 : ℕ) : ℤ) : ℤ) : ℝ) else 0) ≤ (m' : ℝ) := by
        split_ifs
        · exact_mod_cast (by omega : -((b.val % (2 * m') + 1 : ℕ) : ℤ) ≤ (m' : ℤ))
        · exact_mod_cast (by omega : ((b.val % (2 * m') - m' + 1 : ℕ) : ℤ) ≤ (m' : ℤ))
        · exact Nat.cast_nonneg m'
      have hgt : (m' : ℝ) < (((m' + 1 + (a.val - 2 * d * m') : ℕ) : ℤ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (a.val - 2 * d * m')]
      linarith
    · have haRaw : ¬ a.val < 2 * d * (m / (2 * d)) := ha
      have hbRaw : ¬ b.val < 2 * d * (m / (2 * d)) := hb
      unfold uncondPts at hab
      dsimp only at hab
      simp only [haRaw, hbRaw, ↓reduceDIte] at hab
      have h0 := congrFun hab ⟨0, hd⟩
      simp only [axisPoint, ↓reduceIte] at h0
      have hz : ((m' + 1 + (a.val - 2 * d * m') : ℕ) : ℤ) =
          ((m' + 1 + (b.val - 2 * d * m') : ℕ) : ℤ) := Int.cast_injective h0
      exact Fin.ext (by omega)
  · have hm0 : m' = 0 := Nat.eq_zero_of_not_pos hm'
    have hmul0 : 2 * d * m' = 0 := by simp [hm0]
    have haRaw : ¬ a.val < 2 * d * (m / (2 * d)) := by change ¬ a.val < 2 * d * m'; omega
    have hbRaw : ¬ b.val < 2 * d * (m / (2 * d)) := by change ¬ b.val < 2 * d * m'; omega
    unfold uncondPts at hab
    dsimp only at hab
    simp only [haRaw, hbRaw, ↓reduceDIte] at hab
    have h0 := congrFun hab ⟨0, hd⟩
    simp only [axisPoint, ↓reduceIte] at h0
    have hz : ((m' + 1 + (a.val - 2 * d * m') : ℕ) : ℤ) =
        ((m' + 1 + (b.val - 2 * d * m') : ℕ) : ℤ) := Int.cast_injective h0
    exact Fin.ext (by omega)

/-- Valid rectangle `Q(σ) = ∏_{i} [-(σ i).1 - 1, (σ i).2 + 1]` for `σ : Fin d → Fin m' × Fin m'`
(`main.tex:671-675`). -/
def validRect (d m' : ℕ) (σ : Fin d → Fin m' × Fin m') : Hyperrectangle d where
  lo i := -(((σ i).1.val + 1 : ℕ) : ℝ)
  hi i := (((σ i).2.val + 1 : ℕ) : ℝ)

/-- Number of interior points of `X` inside `Q(σ)`: `∑_{i} ((ℓ_i - 1) + (r_i - 1))`. -/
def rectRank {d m' : ℕ} (σ : Fin d → Fin m' × Fin m') : ℕ :=
  ∑ i : Fin d, ((σ i).1.val + (σ i).2.val)

/-- Coordinatewise inclusion `Q(σ₁) ⊆ Q(σ₂)` of valid rectangles. -/
def rectContained {d m' : ℕ} (σ₁ σ₂ : Fin d → Fin m' × Fin m') : Prop :=
  ∀ i : Fin d, (σ₁ i).1 ≤ (σ₂ i).1 ∧ (σ₁ i).2 ≤ (σ₂ i).2

instance {d m' : ℕ} (σ₁ σ₂ : Fin d → Fin m' × Fin m') : Decidable (rectContained σ₁ σ₂) :=
  inferInstanceAs (Decidable (∀ i : Fin d, (σ₁ i).1 ≤ (σ₂ i).1 ∧ (σ₁ i).2 ≤ (σ₂ i).2))

/-- Proper containment of valid rectangles strictly increases `rectRank`. -/
theorem rectRank_lt_of_contained_ne {d m' : ℕ} {σ₁ σ₂ : Fin d → Fin m' × Fin m'}
    (hsub : rectContained σ₁ σ₂) (hne : σ₁ ≠ σ₂) : rectRank σ₁ < rectRank σ₂ := by
  have hex : ∃ i : Fin d, (σ₁ i).1.val + (σ₁ i).2.val < (σ₂ i).1.val + (σ₂ i).2.val := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    have hi := hsub i
    have hle := hall i
    have h1 : (σ₁ i).1 = (σ₂ i).1 := Fin.ext (by
      have := Fin.le_iff_val_le_val.mp hi.1
      have := Fin.le_iff_val_le_val.mp hi.2
      omega)
    have h2 : (σ₁ i).2 = (σ₂ i).2 := Fin.ext (by
      have := Fin.le_iff_val_le_val.mp hi.1
      have := Fin.le_iff_val_le_val.mp hi.2
      omega)
    exact Prod.ext h1 h2
  obtain ⟨i₀, hi₀⟩ := hex
  exact sum_lt_sum (fun i _ => Nat.add_le_add (hsub i).1 (hsub i).2) ⟨i₀, mem_univ i₀, hi₀⟩

/-- Injective base-`(m' + 1)` integer encoding of `σ : Fin d → Fin m' × Fin m'` (used to break
interior-count ties lexicographically, matching `main.tex:691-693`). -/
private def baseEncode (m' : ℕ) : ∀ {d : ℕ}, (Fin d → Fin m' × Fin m') → ℕ
  | 0, _ => 0
  | _ + 1, σ =>
      let b := m' + 1
      ((σ 0).1.val * b + (σ 0).2.val) + b * b * baseEncode m' (fun i => σ i.succ)

private theorem baseEncode_injective (m' : ℕ) :
    ∀ {d : ℕ}, Function.Injective (baseEncode m' (d := d))
  | 0, σ₁, σ₂, _ => funext fun i => Fin.elim0 i
  | d + 1, σ₁, σ₂, heq => by
      dsimp only [baseEncode] at heq
      set b := m' + 1
      have h1a : (σ₁ 0).1.val < b := Nat.lt_succ_of_lt (σ₁ 0).1.isLt
      have h1b : (σ₁ 0).2.val < b := Nat.lt_succ_of_lt (σ₁ 0).2.isLt
      have h2a : (σ₂ 0).1.val < b := Nat.lt_succ_of_lt (σ₂ 0).1.isLt
      have h2b : (σ₂ 0).2.val < b := Nat.lt_succ_of_lt (σ₂ 0).2.isLt
      have hlow1 : (σ₁ 0).1.val * b + (σ₁ 0).2.val < b * b := by nlinarith
      have hlow2 : (σ₂ 0).1.val * b + (σ₂ 0).2.val < b * b := by nlinarith
      have hb2_pos : 0 < b * b := by positivity
      have hmod1 : ((σ₁ 0).1.val * b + (σ₁ 0).2.val +
          b * b * baseEncode m' (fun i => σ₁ i.succ)) % (b * b) =
          (σ₁ 0).1.val * b + (σ₁ 0).2.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow1]
      have hmod2 : ((σ₂ 0).1.val * b + (σ₂ 0).2.val +
          b * b * baseEncode m' (fun i => σ₂ i.succ)) % (b * b) =
          (σ₂ 0).1.val * b + (σ₂ 0).2.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow2]
      have hlow_eq : (σ₁ 0).1.val * b + (σ₁ 0).2.val = (σ₂ 0).1.val * b + (σ₂ 0).2.val := by
        rw [← hmod1, ← hmod2, heq]
      have htail_eq : baseEncode m' (fun i => σ₁ i.succ) = baseEncode m' (fun i => σ₂ i.succ) := by
        have hmul : b * b * baseEncode m' (fun i => σ₁ i.succ) =
            b * b * baseEncode m' (fun i => σ₂ i.succ) := by omega
        exact Nat.eq_of_mul_eq_mul_left hb2_pos hmul
      have h0_eq : σ₁ 0 = σ₂ 0 := by
        have hq : (σ₁ 0).1.val = (σ₂ 0).1.val := by
          have hbpos : 0 < b := Nat.succ_pos m'
          have := congrArg (· / b) hlow_eq
          rw [Nat.mul_comm _ b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt h1b,
            Nat.mul_comm _ b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt h2b] at this
          omega
        have hr : (σ₁ 0).2.val = (σ₂ 0).2.val := by nlinarith
        exact Prod.ext (Fin.ext hq) (Fin.ext hr)
      have hsucc : (fun i : Fin d => σ₁ i.succ) = (fun i : Fin d => σ₂ i.succ) :=
        baseEncode_injective m' htail_eq
      funext i
      refine Fin.cases h0_eq (fun j => congrFun hsucc j) i

/-- Lexicographic sort key `(rectRank σ, baseEncode m' σ)` on valid sequences. -/
private def rectKey (d m' : ℕ) (σ : Fin d → Fin m' × Fin m') : ℕ ×ₗ ℕ :=
  toLex (rectRank σ, baseEncode m' σ)

private theorem rectKey_injective (d m' : ℕ) : Function.Injective (rectKey d m') := by
  intro σ₁ σ₂ h
  have h2 : baseEncode m' σ₁ = baseEncode m' σ₂ := congrArg (fun p => (ofLex p).2) h
  exact baseEncode_injective m' h2

/-- Cardinality of valid sequences `Fin d → Fin m' × Fin m'` is `m' ^ (2 * d)`. -/
private theorem card_validSeq (d m' : ℕ) :
    Fintype.card (Fin d → Fin m' × Fin m') = m' ^ (2 * d) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← sq, ← pow_mul]

/-- The paper's ordering of `Q` (`main.tex:691-693`): ordered by strictly increasing interior
point count `rectRank`, breaking ties via `baseEncode`. -/
noncomputable def rectOrder (d m' : ℕ) : Fin (m' ^ (2 * d)) ≃ (Fin d → Fin m' × Fin m') := by
  classical
  let keys : Finset (ℕ ×ₗ ℕ) := univ.image (rectKey d m')
  have hcard : keys.card = m' ^ (2 * d) := by
    rw [card_image_of_injective _ (rectKey_injective d m'), card_univ, card_validSeq]
  let emb : Fin (m' ^ (2 * d)) ↪o ℕ ×ₗ ℕ := keys.orderEmbOfFin hcard
  have hmem : ∀ i : Fin (m' ^ (2 * d)), emb i ∈ keys := fun i => orderEmbOfFin_mem keys hcard i
  let fwd : Fin (m' ^ (2 * d)) → (Fin d → Fin m' × Fin m') :=
    fun i => Classical.choose (mem_image.mp (hmem i))
  have hfwd_key : ∀ i, rectKey d m' (fwd i) = emb i :=
    fun i => (Classical.choose_spec (mem_image.mp (hmem i))).2
  have hfwd_inj : Function.Injective fwd := fun i j hij =>
    emb.injective (by rw [← hfwd_key i, ← hfwd_key j, hij])
  exact Equiv.ofBijective fwd
    ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, by rw [Fintype.card_fin,
      card_validSeq]⟩)

/-- Key monotonicity property of `rectOrder`: if `Q(rectOrder u) ⊊ Q(rectOrder v)`, then `u < v`. -/
theorem rectOrder_lt_of_contained_ne (d m' : ℕ) {u v : Fin (m' ^ (2 * d))}
    (hsub : rectContained (rectOrder d m' u) (rectOrder d m' v)) (hne : u ≠ v) : u < v := by
  classical
  have hσ_ne : rectOrder d m' u ≠ rectOrder d m' v := fun h => hne ((rectOrder d m').injective h)
  have hrank : rectRank (rectOrder d m' u) < rectRank (rectOrder d m' v) :=
    rectRank_lt_of_contained_ne hsub hσ_ne
  let keys : Finset (ℕ ×ₗ ℕ) := univ.image (rectKey d m')
  have hcard : keys.card = m' ^ (2 * d) := by
    rw [card_image_of_injective _ (rectKey_injective d m'), card_univ, card_validSeq]
  let emb : Fin (m' ^ (2 * d)) ↪o ℕ ×ₗ ℕ := keys.orderEmbOfFin hcard
  have hkey_eq : ∀ i, rectKey d m' (rectOrder d m' i) = emb i := fun i => by
    unfold rectOrder
    dsimp only [Equiv.ofBijective_apply]
    exact (Classical.choose_spec (mem_image.mp (orderEmbOfFin_mem keys hcard i))).2
  have hlt_key : rectKey d m' (rectOrder d m' u) < rectKey d m' (rectOrder d m' v) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl hrank)
  rw [hkey_eq u, hkey_eq v] at hlt_key
  exact emb.lt_iff_lt.mp hlt_key

/-- Index in `Fin m` of the negative boundary point `X_{i : -(ℓ + 1)}` for `i : Fin d`,
`ℓ : Fin (m / (2 * d))`. -/
private def negBoundaryIdx (d m : ℕ) (i : Fin d) (ℓ : Fin (m / (2 * d))) : Fin m :=
  ⟨i.val * (2 * (m / (2 * d))) + ℓ.val, by
    let m' := m / (2 * d)
    have hmul : 2 * d * m' ≤ m := Nat.mul_div_le m (2 * d)
    have h1 : (i.val + 1) * (2 * m') ≤ d * (2 * m') := Nat.mul_le_mul_right _ i.isLt
    have hℓ : ℓ.val < m' := ℓ.isLt
    change i.val * (2 * m') + ℓ.val < m
    nlinarith⟩

/-- Index in `Fin m` of the positive boundary point `X_{i : r + 1}` for `i : Fin d`,
`r : Fin (m / (2 * d))`. -/
private def posBoundaryIdx (d m : ℕ) (i : Fin d) (r : Fin (m / (2 * d))) : Fin m :=
  ⟨i.val * (2 * (m / (2 * d))) + (m / (2 * d)) + r.val, by
    let m' := m / (2 * d)
    have hmul : 2 * d * m' ≤ m := Nat.mul_div_le m (2 * d)
    have h1 : (i.val + 1) * (2 * m') ≤ d * (2 * m') := Nat.mul_le_mul_right _ i.isLt
    have hr : r.val < m' := r.isLt
    change i.val * (2 * m') + m' + r.val < m
    nlinarith⟩

private theorem uncondPts_negBoundaryIdx (d m : ℕ) (hd : 0 < d) (i : Fin d)
    (ℓ : Fin (m / (2 * d))) :
    uncondPts d m hd (negBoundaryIdx d m i ℓ) = axisPoint d i (-((ℓ.val + 1 : ℕ) : ℤ)) := by
  let m' := m / (2 * d)
  have hm' : 0 < m' := Nat.pos_of_ne_zero (by intro h0; have := ℓ.isLt; omega)
  have hm'Raw : 0 < m / (2 * d) := hm'
  have h2m' : 0 < 2 * m' := by omega
  have hℓ : ℓ.val < m' := ℓ.isLt
  have hltRaw : (negBoundaryIdx d m i ℓ).val < 2 * d * (m / (2 * d)) := by
    change i.val * (2 * m') + ℓ.val < 2 * d * m'
    have h1 : (i.val + 1) * (2 * m') ≤ d * (2 * m') := Nat.mul_le_mul_right _ i.isLt
    nlinarith
  unfold uncondPts
  dsimp only
  simp only [hltRaw, hm'Raw, ↓reduceDIte]
  have hdiv : (negBoundaryIdx d m i ℓ).val / (2 * m') = i.val := by
    change (i.val * (2 * m') + ℓ.val) / (2 * m') = i.val
    rw [Nat.mul_comm i.val (2 * m'), Nat.mul_add_div h2m', Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  have hmod : (negBoundaryIdx d m i ℓ).val % (2 * m') = ℓ.val := by
    change (i.val * (2 * m') + ℓ.val) % (2 * m') = ℓ.val
    rw [Nat.mul_comm i.val (2 * m'), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  apply congrArg₂ (axisPoint d)
  · exact Fin.ext hdiv
  · simp only [show (negBoundaryIdx d m i ℓ).val % (2 * (m / (2 * d))) = ℓ.val from hmod,
      ℓ.isLt, ↓reduceIte]

private theorem uncondPts_posBoundaryIdx (d m : ℕ) (hd : 0 < d) (i : Fin d)
    (r : Fin (m / (2 * d))) :
    uncondPts d m hd (posBoundaryIdx d m i r) = axisPoint d i ((r.val + 1 : ℕ) : ℤ) := by
  let m' := m / (2 * d)
  have hm' : 0 < m' := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
  have hm'Raw : 0 < m / (2 * d) := hm'
  have h2m' : 0 < 2 * m' := by omega
  have hr : r.val < m' := r.isLt
  have hltRaw : (posBoundaryIdx d m i r).val < 2 * d * (m / (2 * d)) := by
    change i.val * (2 * m') + m' + r.val < 2 * d * m'
    have h1 : (i.val + 1) * (2 * m') ≤ d * (2 * m') := Nat.mul_le_mul_right _ i.isLt
    nlinarith
  unfold uncondPts
  dsimp only
  simp only [hltRaw, hm'Raw, ↓reduceDIte]
  have hdiv : (posBoundaryIdx d m i r).val / (2 * m') = i.val := by
    change (i.val * (2 * m') + m' + r.val) / (2 * m') = i.val
    rw [Nat.add_assoc, Nat.mul_comm i.val (2 * m'), Nat.mul_add_div h2m',
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (posBoundaryIdx d m i r).val % (2 * m') = m' + r.val := by
    change (i.val * (2 * m') + m' + r.val) % (2 * m') = m' + r.val
    rw [Nat.add_assoc, Nat.mul_comm i.val (2 * m'), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hnotlt : ¬ m / (2 * d) + r.val < m / (2 * d) := by omega
  have hsub : m / (2 * d) + r.val - m / (2 * d) = r.val := by omega
  apply congrArg₂ (axisPoint d)
  · exact Fin.ext hdiv
  · simp only [show (posBoundaryIdx d m i r).val % (2 * (m / (2 * d))) =
        m / (2 * d) + r.val from hmod, hnotlt, ↓reduceIte, hsub]

/-- The `2 * d` boundary point indices of `Q(σ)` inside `Fin m`. -/
def boundaryRegionSet (d m : ℕ) (σ : Fin d → Fin (m / (2 * d)) × Fin (m / (2 * d))) :
    Finset (Fin m) :=
  (univ.image fun i : Fin d => negBoundaryIdx d m i (σ i).1) ∪
    (univ.image fun i : Fin d => posBoundaryIdx d m i (σ i).2)

/-- Every valid rectangle has exactly `2 * d` distinct boundary points in `X`. -/
theorem card_boundaryRegionSet (d m : ℕ) (hd : 0 < d)
    (σ : Fin d → Fin (m / (2 * d)) × Fin (m / (2 * d))) :
    (boundaryRegionSet d m σ).card = 2 * d := by
  have hneg_inj : Function.Injective fun i : Fin d => negBoundaryIdx d m i (σ i).1 := by
    intro i₁ i₂ h
    have hpt := congrArg (uncondPts d m hd) h
    rw [uncondPts_negBoundaryIdx, uncondPts_negBoundaryIdx] at hpt
    exact (axisPoint_inj (by omega) hpt).1
  have hpos_inj : Function.Injective fun i : Fin d => posBoundaryIdx d m i (σ i).2 := by
    intro i₁ i₂ h
    have hpt := congrArg (uncondPts d m hd) h
    rw [uncondPts_posBoundaryIdx, uncondPts_posBoundaryIdx] at hpt
    exact (axisPoint_inj (by omega) hpt).1
  have hdisj : Disjoint (univ.image fun i : Fin d => negBoundaryIdx d m i (σ i).1)
      (univ.image fun i : Fin d => posBoundaryIdx d m i (σ i).2) := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨i₂, _, heq⟩ := mem_image.mp hx₂
    have hpt := congrArg (uncondPts d m hd) heq
    rw [uncondPts_posBoundaryIdx, uncondPts_negBoundaryIdx] at hpt
    have hs := (axisPoint_inj (by omega) hpt).2
    omega
  rw [boundaryRegionSet, card_union_of_disjoint hdisj,
    card_image_of_injective _ hneg_inj, card_image_of_injective _ hpos_inj,
    card_univ, Fintype.card_fin]
  omega

/-- All `2 * d` boundary points of `Q(σ₁)` lie in `Q(σ₂)` iff `rectContained σ₁ σ₂`. -/
theorem boundaryRegionSet_subset_validRect_iff (d m : ℕ) (hd : 0 < d)
    (σ₁ σ₂ : Fin d → Fin (m / (2 * d)) × Fin (m / (2 * d))) :
    (∀ j ∈ boundaryRegionSet d m σ₁, uncondPts d m hd j ∈ validRect d (m / (2 * d)) σ₂) ↔
      rectContained σ₁ σ₂ := by
  constructor
  · intro hall i
    have hneg := hall (negBoundaryIdx d m i (σ₁ i).1)
      (mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
    have hpos := hall (posBoundaryIdx d m i (σ₁ i).2)
      (mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
    rw [uncondPts_negBoundaryIdx, Hyperrectangle.mem_iff] at hneg
    rw [uncondPts_posBoundaryIdx, Hyperrectangle.mem_iff] at hpos
    have h1 := (hneg i).1
    have h2 := (hpos i).2
    simp only [validRect, axisPoint, ↓reduceIte] at h1 h2
    push_cast at h1 h2
    have h1N : (σ₁ i).1.val ≤ (σ₂ i).1.val := by
      exact_mod_cast (by linarith : ((σ₁ i).1.val : ℝ) ≤ (σ₂ i).1.val)
    have h2N : (σ₁ i).2.val ≤ (σ₂ i).2.val := by
      exact_mod_cast (by linarith : ((σ₁ i).2.val : ℝ) ≤ (σ₂ i).2.val)
    exact ⟨Fin.le_iff_val_le_val.mpr h1N, Fin.le_iff_val_le_val.mpr h2N⟩
  · intro hsub j hj
    rcases mem_union.mp hj with hneg | hpos
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hneg
      rw [uncondPts_negBoundaryIdx, Hyperrectangle.mem_iff]
      intro c
      simp only [validRect, axisPoint]
      split_ifs with hci
      · subst hci
        have h1 : ((σ₁ c).1.val : ℝ) ≤ (σ₂ c).1.val := Nat.cast_le.mpr (hsub c).1
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (σ₁ c).1.val,
          Nat.cast_nonneg (α := ℝ) (σ₂ c).2.val]
      · push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (σ₂ c).1.val,
          Nat.cast_nonneg (α := ℝ) (σ₂ c).2.val]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hpos
      rw [uncondPts_posBoundaryIdx, Hyperrectangle.mem_iff]
      intro c
      simp only [validRect, axisPoint]
      split_ifs with hci
      · subst hci
        have h2 : ((σ₁ c).2.val : ℝ) ≤ (σ₂ c).2.val := Nat.cast_le.mpr (hsub c).2
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (σ₁ c).2.val,
          Nat.cast_nonneg (α := ℝ) (σ₂ c).1.val]
      · push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (σ₂ c).1.val,
          Nat.cast_nonneg (α := ℝ) (σ₂ c).2.val]

/-- Geometric-CLAV instance encoding an arbitrary `b`-bit string `B : Fin b → Bool`
(`b = min n ((m / (2 * d)) ^ (2 * d))`) as in the proof of Theorem `thm:geolbuncon`
(`main.tex:695-699`). -/
noncomputable def uncondBitInstance (d n m : ℕ) (hd : 0 < d)
    (B : Fin (min n ((m / (2 * d)) ^ (2 * d))) → Bool) : GeoCLAVInstance d n m where
  pts := uncondPts d m hd
  pts_injective := uncondPts_injective d m hd
  time u j :=
    if hu : u.val < min n ((m / (2 * d)) ^ (2 * d)) then
      let σ := rectOrder d (m / (2 * d)) ⟨u.val, lt_of_lt_of_le hu (min_le_right _ _)⟩
      if B ⟨u.val, hu⟩ = true ∧ j ∈ boundaryRegionSet d m σ then 1 else 0
    else 0
  time_nonneg u j := by
    dsimp only
    split_ifs <;> norm_num

/-- Exact query count of `uncondBitInstance` on the `i`-th rectangle `Q_i` at threshold `2 * d`:
equals `(if B i then 1 else 0)` plus the count of strictly earlier bits `u < i` with `B u = true`
whose rectangle `Q_u` lies inside `Q_i` (`main.tex:706-715`). -/
theorem uncondBitInstance_geoClavCount (d n m : ℕ) (hd : 0 < d)
    (B : Fin (min n ((m / (2 * d)) ^ (2 * d))) → Bool)
    (i : Fin (min n ((m / (2 * d)) ^ (2 * d)))) :
    let b := min n ((m / (2 * d)) ^ (2 * d))
    let m' := m / (2 * d)
    let σOf : Fin b → (Fin d → Fin m' × Fin m') :=
      fun u => rectOrder d m' ⟨u.val, lt_of_lt_of_le u.isLt (min_le_right _ _)⟩
    (uncondBitInstance d n m hd B).geoClavCount (validRect d m' (σOf i)) ((2 * d : ℕ) : ℝ) =
      (if B i = true then 1 else 0) +
        (univ.filter fun u : Fin b => u < i ∧ B u = true ∧ rectContained (σOf u) (σOf i)).card := by
  classical
  dsimp only
  let b := min n ((m / (2 * d)) ^ (2 * d))
  let m' := m / (2 * d)
  let σOf : Fin b → (Fin d → Fin m' × Fin m') :=
    fun u => rectOrder d m' ⟨u.val, lt_of_lt_of_le u.isLt (min_le_right _ _)⟩
  let Q := validRect d m' (σOf i)
  let inst := uncondBitInstance d n m hd B
  -- Characterize qualifying users `u : Fin n`
  have hqual : ∀ u : Fin n,
      u ∈ inst.toCLAVInstance.qualifyingUsers (inst.queryRegions Q) ((2 * d : ℕ) : ℝ) ↔
        ∃ hu : u.val < b, B ⟨u.val, hu⟩ = true ∧ rectContained (σOf ⟨u.val, hu⟩) (σOf i) := by
    intro u
    rw [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.aggTime_eq_sum]
    by_cases hu : u.val < b
    · by_cases hB : B ⟨u.val, hu⟩ = true
      · have hsum : ∑ j ∈ inst.queryRegions Q, inst.time u j =
            (((inst.queryRegions Q).filter
              fun j => j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu⟩)).card : ℝ) := by
          rw [card_filter, Nat.cast_sum]
          refine sum_congr rfl fun j _ => ?_
          change (if hu' : u.val < b then
            if B ⟨u.val, hu'⟩ = true ∧ j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu'⟩) then
              (1 : ℝ) else 0 else 0) = _
          simp only [hu, ↓reduceDIte, hB, true_and]
          split_ifs <;> simp
        rw [hsum, Nat.cast_le]
        have hcard_bd := card_boundaryRegionSet d m hd (σOf ⟨u.val, hu⟩)
        constructor
        · intro hge
          refine ⟨hu, hB, (boundaryRegionSet_subset_validRect_iff d m hd _ _).mp ?_⟩
          have hsub_bd : (inst.queryRegions Q).filter
              (fun j => j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu⟩)) ⊆
              boundaryRegionSet d m (σOf ⟨u.val, hu⟩) := fun j hj => (mem_filter.mp hj).2
          have heq_bd : (inst.queryRegions Q).filter
              (fun j => j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu⟩)) =
              boundaryRegionSet d m (σOf ⟨u.val, hu⟩) :=
            eq_of_subset_of_card_le hsub_bd (hcard_bd.symm ▸ hge)
          intro j hj
          have hj' : j ∈ (inst.queryRegions Q).filter
              (fun j => j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu⟩)) := heq_bd.symm ▸ hj
          exact (inst.mem_queryRegions_iff Q j).mp (mem_filter.mp hj').1
        · rintro ⟨_, _, hcont⟩
          have hsub : boundaryRegionSet d m (σOf ⟨u.val, hu⟩) ⊆
              (inst.queryRegions Q).filter
                (fun j => j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu⟩)) := fun j hj =>
            mem_filter.mpr ⟨(inst.mem_queryRegions_iff Q j).mpr
              ((boundaryRegionSet_subset_validRect_iff d m hd _ _).mpr hcont j hj), hj⟩
          exact hcard_bd ▸ card_le_card hsub
      · have hzero : ∑ j ∈ inst.queryRegions Q, inst.time u j = 0 :=
          sum_eq_zero fun j _ => by
            change (if hu' : u.val < b then
              if B ⟨u.val, hu'⟩ = true ∧ j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu'⟩) then
                (1 : ℝ) else 0 else 0) = 0
            simp [hu, hB]
        rw [hzero]
        have hpos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
        constructor
        · intro hle; linarith
        · rintro ⟨_, hBt, _⟩; exact absurd hBt hB
    · have hzero : ∑ j ∈ inst.queryRegions Q, inst.time u j = 0 :=
        sum_eq_zero fun j _ => by
          change (if hu' : u.val < b then
            if B ⟨u.val, hu'⟩ = true ∧ j ∈ boundaryRegionSet d m (σOf ⟨u.val, hu'⟩) then
              (1 : ℝ) else 0 else 0) = 0
          simp [hu]
      rw [hzero]
      have hpos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
      constructor
      · intro hle; linarith
      · rintro ⟨hu', _, _⟩; exact absurd hu' hu
  -- Count qualifying users by bijecting onto `{u : Fin b | B u = true ∧ rectContained ...}`
  let S : Finset (Fin b) := univ.filter fun u => B u = true ∧ rectContained (σOf u) (σOf i)
  have hbij : inst.geoClavCount Q ((2 * d : ℕ) : ℝ) = S.card := by
    rw [GeoCLAVInstance.geoClavCount_eq, CLAVInstance.clavCount_eq_card_qualifyingUsers]
    refine Finset.card_bij
      (fun u hu => ⟨u.val, ((hqual u).mp hu).1⟩)
      (fun u hu => by
        obtain ⟨h1, h2, h3⟩ := (hqual u).mp hu
        exact mem_filter.mpr ⟨mem_univ _, h2, h3⟩)
      (fun u₁ _ u₂ _ heq => Fin.ext (Fin.mk.inj heq))
      (fun u hu => by
        obtain ⟨hB, hcont⟩ := (mem_filter.mp hu).2
        refine ⟨⟨u.val, lt_of_lt_of_le u.isLt (min_le_left _ _)⟩, ?_, Fin.ext rfl⟩
        exact (hqual _).mpr ⟨u.isLt, hB, hcont⟩)
  rw [hbij]
  -- Split `S` into `{u ∈ S | u < i}` and the optional element `i` (no `u > i` can belong to `S`)
  let Slt : Finset (Fin b) :=
    univ.filter fun u => u < i ∧ B u = true ∧ rectContained (σOf u) (σOf i)
  have hno_gt : ∀ u ∈ S, u ≤ i := by
    intro u hu
    have hcont := (mem_filter.mp hu).2.2
    rcases eq_or_ne u i with rfl | hne
    · exact le_rfl
    · have hne' : (⟨u.val, lt_of_lt_of_le u.isLt (min_le_right _ _)⟩ : Fin (m' ^ (2 * d))) ≠
          ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ :=
        fun h => hne (Fin.ext (Fin.mk.inj h))
      have hlt := rectOrder_lt_of_contained_ne d m' hcont hne'
      exact le_of_lt (Fin.lt_def.mpr (Fin.lt_def.mp hlt))
  by_cases hBi : B i = true
  · have hSeq : S = insert i Slt := by
      ext u
      simp only [S, Slt, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · intro ⟨hBu, hcont⟩
        have hle := hno_gt u (mem_filter.mpr ⟨mem_univ u, hBu, hcont⟩)
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hBu, hcont⟩
      · rintro (rfl | ⟨_, hBu, hcont⟩)
        · exact ⟨hBi, fun c => ⟨le_rfl, le_rfl⟩⟩
        · exact ⟨hBu, hcont⟩
    have hnotmem : i ∉ Slt := by simp [Slt]
    rw [hSeq, card_insert_of_notMem hnotmem]
    simp only [hBi, ↓reduceIte]
    exact Nat.add_comm _ 1
  · have hSeq : S = Slt := by
      ext u
      simp only [S, Slt, mem_filter, mem_univ, true_and]
      constructor
      · intro ⟨hBu, hcont⟩
        have hle := hno_gt u (mem_filter.mpr ⟨mem_univ u, hBu, hcont⟩)
        have hne : u ≠ i := fun h => hBi (h ▸ hBu)
        exact ⟨lt_of_le_of_ne hle hne, hBu, hcont⟩
      · rintro ⟨_, hBu, hcont⟩
        exact ⟨hBu, hcont⟩
    rw [hSeq]
    have hBf : B i = false := Bool.eq_false_iff.mpr hBi
    simp only [hBf, Bool.false_eq_true, ↓reduceIte, zero_add]
    rfl

/-- Injectivity of the Section 4.1 bitstring encoding: if two bitstrings `B₁, B₂` produce identical
Geometric-CLAV answers on all valid rectangles at threshold `2 * d`, then `B₁ = B₂`
(`main.tex:701-715`). -/
theorem uncondBitInstance_decode_injective (d n m : ℕ) (hd : 0 < d)
    {B₁ B₂ : Fin (min n ((m / (2 * d)) ^ (2 * d))) → Bool}
    (heq : ∀ σ : Fin d → Fin (m / (2 * d)) × Fin (m / (2 * d)),
      (uncondBitInstance d n m hd B₁).geoClavCount
          (validRect d (m / (2 * d)) σ) ((2 * d : ℕ) : ℝ) =
      (uncondBitInstance d n m hd B₂).geoClavCount
          (validRect d (m / (2 * d)) σ) ((2 * d : ℕ) : ℝ)) :
    B₁ = B₂ := by
  let b := min n ((m / (2 * d)) ^ (2 * d))
  let m' := m / (2 * d)
  let σOf : Fin b → (Fin d → Fin m' × Fin m') :=
    fun u => rectOrder d m' ⟨u.val, lt_of_lt_of_le u.isLt (min_le_right _ _)⟩
  have hind : ∀ k : ℕ, ∀ hk : k < b, B₁ ⟨k, hk⟩ = B₂ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin b := ⟨k, hk⟩
      have hq := heq (σOf i)
      have hq1 := uncondBitInstance_geoClavCount d n m hd B₁ i
      have hq2 := uncondBitInstance_geoClavCount d n m hd B₂ i
      dsimp only at hq1 hq2
      dsimp only [m', σOf] at hq
      rw [hq1, hq2] at hq
      have hfilt : (univ.filter fun u : Fin b =>
            u < i ∧ B₁ u = true ∧ rectContained (σOf u) (σOf i)) =
          (univ.filter fun u : Fin b =>
            u < i ∧ B₂ u = true ∧ rectContained (σOf u) (σOf i)) := by
        ext u
        simp only [mem_filter, mem_univ, true_and]
        constructor <;> rintro ⟨hlt, hB, hcont⟩
        · have hu : B₁ u = B₂ u := ih u.val (Fin.lt_def.mp hlt) u.isLt
          exact ⟨hlt, hu ▸ hB, hcont⟩
        · have hu : B₁ u = B₂ u := ih u.val (Fin.lt_def.mp hlt) u.isLt
          exact ⟨hlt, hu.symm ▸ hB, hcont⟩
      dsimp only [b, m', σOf] at hfilt
      rw [hfilt] at hq
      have hbit : (if B₁ i = true then (1 : ℕ) else 0) = (if B₂ i = true then 1 else 0) := by
        omega
      cases h1 : B₁ i <;> cases h2 : B₂ i <;> simp_all
  funext i
  exact hind i.val i.isLt

/-- Closed integer-grid hyperrectangle in `[-m, m]^d`, encoded by `Fin (2 * m + 1)` coordinates
(`x.val - m ∈ [-m, m]`). -/
def gridHyperrect {d m : ℕ} (q : Fin d → Fin (2 * m + 1) × Fin (2 * m + 1)) : Hyperrectangle d where
  lo c := ((q c).1.val : ℝ) - (m : ℝ)
  hi c := ((q c).2.val : ℝ) - (m : ℝ)

/-- Every point of `uncondPts d m hd` lies on the integer grid `[-m, m]^d ∩ ℤ^d`. -/
theorem uncondPts_mem_grid (d m : ℕ) (hd : 0 < d) (idx : Fin m) (c : Fin d) :
    ∃ x : Fin (2 * m + 1), uncondPts d m hd idx c = (x.val : ℝ) - (m : ℝ) := by
  have hm'_le : m / (2 * d) ≤ m := Nat.div_le_self m (2 * d)
  have h2dm'_le : 2 * d * (m / (2 * d)) ≤ m := Nat.mul_div_le m (2 * d)
  unfold uncondPts
  split_ifs with h1 h2
  · rw [axisPoint_apply]
    split_ifs with hax hrem
    · refine ⟨⟨m - (idx.val % (2 * (m / (2 * d))) + 1), by omega⟩, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega)]
      push_cast; ring
    · have hrem_lt : idx.val % (2 * (m / (2 * d))) < 2 * (m / (2 * d)) := Nat.mod_lt _ (by omega)
      refine ⟨⟨m + (idx.val % (2 * (m / (2 * d))) - m / (2 * d) + 1), by omega⟩, ?_⟩
      rw [Int.cast_natCast]; push_cast; ring
    · refine ⟨⟨m, by omega⟩, by ring⟩
  · rw [axisPoint_apply]
    split_ifs with hax
    · have := idx.isLt
      refine ⟨⟨m + (idx.val + 1), by omega⟩, ?_⟩
      rw [Int.cast_natCast]; push_cast; ring
    · refine ⟨⟨m, by omega⟩, by ring⟩
  · rw [axisPoint_apply]
    split_ifs with hax
    · have hlt := idx.isLt
      have hcoord_le : m / (2 * d) + 1 + (idx.val - 2 * d * (m / (2 * d))) ≤ m := by
        have hmul : 2 * (m / (2 * d)) ≤ 2 * d * (m / (2 * d)) :=
          Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * d)
        omega
      refine ⟨⟨m + (m / (2 * d) + 1 + (idx.val - 2 * d * (m / (2 * d)))), by omega⟩, ?_⟩
      rw [Int.cast_natCast]; push_cast; ring
    · refine ⟨⟨m, by omega⟩, by ring⟩

/-- Every valid rectangle `validRect d (m / (2 * d)) σ` is realized as `gridHyperrect q` in
`[-m, m]^d ∩ ℤ^d`. -/
theorem validRect_eq_gridHyperrect (d m : ℕ) (σ : Fin d → Fin (m / (2 * d)) × Fin (m / (2 * d))) :
    ∃ q : Fin d → Fin (2 * m + 1) × Fin (2 * m + 1),
      gridHyperrect q = validRect d (m / (2 * d)) σ := by
  have hm'_le : m / (2 * d) ≤ m := Nat.div_le_self m (2 * d)
  refine ⟨fun c =>
    (⟨m - ((σ c).1.val + 1), by have := (σ c).1.isLt; omega⟩,
     ⟨m + ((σ c).2.val + 1), by have := (σ c).2.isLt; omega⟩), ?_⟩
  ext c
  · dsimp only [gridHyperrect, validRect]
    have hle : (σ c).1.val + 1 ≤ m := by have := (σ c).1.isLt; omega
    rw [Nat.cast_sub hle]; push_cast; ring
  · dsimp only [gridHyperrect, validRect]
    push_cast; ring

/-- **Theorem 4.1 (`thm:geolbuncon`, information-theoretic state form, `main.tex:678-681`)**:
any exact data structure (finite state representation + exact query decoder) for `d`-dimensional
Geometric-CLAV with `n` users and `m` integer-grid points in `[-m, m]^d` at threshold `k = 2 * d`
requires at least `2 ^ min(n, (m / (2d))^(2d))` distinct memory states, regardless of query time. -/
theorem thm_geolbuncon_state {d n m : ℕ} (hd : 0 < d) {State : Type*} [Fintype State]
    (encode : {inst : GeoCLAVInstance d n m //
      ∀ j c, ∃ x : Fin (2 * m + 1), inst.pts j c = (x.val : ℝ) - (m : ℝ)} → State)
    (decode : State → (Fin d → Fin (2 * m + 1) × Fin (2 * m + 1)) → ℕ)
    (hcorrect : ∀ inst q,
      decode (encode inst) q = inst.val.geoClavCount (gridHyperrect q) ((2 * d : ℕ) : ℝ)) :
    2 ^ min n ((m / (2 * d)) ^ (2 * d)) ≤ Fintype.card State := by
  let b := min n ((m / (2 * d)) ^ (2 * d))
  let toGrid : (Fin b → Bool) → {inst : GeoCLAVInstance d n m //
      ∀ j c, ∃ x : Fin (2 * m + 1), inst.pts j c = (x.val : ℝ) - (m : ℝ)} := fun B =>
    ⟨uncondBitInstance d n m hd B, fun j c => uncondPts_mem_grid d m hd j c⟩
  have hinj : Function.Injective (fun B : Fin b → Bool => encode (toGrid B)) := by
    intro B₁ B₂ h
    dsimp only at h
    refine uncondBitInstance_decode_injective d n m hd fun σ => ?_
    obtain ⟨q, hq⟩ := validRect_eq_gridHyperrect d m σ
    rw [← hq, ← hcorrect (toGrid B₁) q, ← hcorrect (toGrid B₂) q, h]
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- **Theorem 4.1 (`thm:geolbuncon`, cell-probe bit-space form, `main.tex:678-681`)**:
any static cell-probe data structure (`StaticCellProbeScheme`) solving `d`-dimensional
Geometric-CLAV with `n` users and `m` integer-grid points in `[-m, m]^d` at threshold `k = 2 * d`
requires at least `min(n, (m / (2d))^(2d))` bits of storage (`space * wordBits`), regardless of
query time. -/
theorem thm_geolbuncon {d n m : ℕ} (hd : 0 < d)
    (sch : StaticCellProbeScheme
      {inst : GeoCLAVInstance d n m //
        ∀ j c, ∃ x : Fin (2 * m + 1), inst.pts j c = (x.val : ℝ) - (m : ℝ)}
      (Fin d → Fin (2 * m + 1) × Fin (2 * m + 1)) ℕ)
    (hcorrect : ∀ inst q,
      sch.answer inst q = inst.val.geoClavCount (gridHyperrect q) ((2 * d : ℕ) : ℝ)) :
    min n ((m / (2 * d)) ^ (2 * d)) ≤ sch.space * sch.wordBits := by
  have hcard := thm_geolbuncon_state hd sch.preprocess
    (fun mem q => (sch.queryTree q).eval mem)
    (fun inst q => (sch.answer_eq inst q).symm.trans (hcorrect inst q))
  rw [Cslib.CellProbe.card_mem, ← pow_mul, mul_comm sch.wordBits sch.space] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-! ### Section 4.3: Conditional Lower Bound for `d = 2` from BMM (`thm:condlb2`) -/

/-- The `2 * m` planar points on the two parallel segments `ℓ_0` (`(0, 1)–(1, 2)`) and
`ℓ_1` (`(1, 0)–(2, 1)`) from Section 4.3 (`main.tex:833-838`):
- `p_i = ((i+1)/(m+1), 1 + (i+1)/(m+1))` for `i < m`,
- `q_j = (1 + (j+1)/(m+1), (j+1)/(m+1))` for `j = idx - m < m`. -/
noncomputable def bmmPts (m : ℕ) (idx : Fin (2 * m)) : Fin 2 → ℝ :=
  if idx.val < m then
    let t : ℝ := ((idx.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    fun c => if c.val = 0 then t else 1 + t
  else
    let s : ℝ := ((idx.val - m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    fun c => if c.val = 0 then 1 + s else s

/-- All `2 * m` points in `bmmPts m` are pairwise distinct. -/
theorem bmmPts_injective (m : ℕ) : Function.Injective (bmmPts m) := by
  intro a b hab
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · have h0 := congrFun hab 0
    unfold bmmPts at h0
    simp only [ha, hb, ↓reduceIte, Fin.val_zero] at h0
    have hN : ((a.val + 1 : ℕ) : ℝ) = ((b.val + 1 : ℕ) : ℝ) :=
      (div_left_inj₀ hmpos.ne').mp h0
    push_cast at hN
    exact Fin.ext (by exact_mod_cast (by linarith : ((a.val : ℕ) : ℝ) = b.val))
  · exfalso
    have h0 := congrFun hab 0
    unfold bmmPts at h0
    simp only [ha, hb, ↓reduceIte, Fin.val_zero] at h0
    have hlt1 : ((a.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hmpos]
      exact_mod_cast (by omega : a.val + 1 < m + 1)
    have hgt1 : 1 < 1 + ((b.val - m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have : 0 < ((b.val - m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    linarith
  · exfalso
    have h0 := congrFun hab 0
    unfold bmmPts at h0
    simp only [ha, hb, ↓reduceIte, Fin.val_zero] at h0
    have hlt1 : ((b.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hmpos]
      exact_mod_cast (by omega : b.val + 1 < m + 1)
    have hgt1 : 1 < 1 + ((a.val - m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have : 0 < ((a.val - m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    linarith
  · have h1 := congrFun hab 1
    unfold bmmPts at h1
    simp only [ha, hb, ↓reduceIte, Fin.val_one, one_ne_zero] at h1
    have hN : ((a.val - m + 1 : ℕ) : ℝ) = ((b.val - m + 1 : ℕ) : ℝ) :=
      (div_left_inj₀ hmpos.ne').mp h1
    push_cast at hN
    have hsub : a.val - m = b.val - m := by
      exact_mod_cast (by linarith : ((a.val - m : ℕ) : ℝ) = (b.val - m : ℕ))
    exact Fin.ext (by omega)

/-- Query rectangle `R_{i,j} = [t_i, 1 + s_j] × [s_j, 1 + t_i]` isolating `{p_i, q_j}`
(`main.tex:839-840, 846-847`). -/
noncomputable def bmmRect (m : ℕ) (i j : Fin m) : Hyperrectangle 2 :=
  let ti : ℝ := ((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  let sj : ℝ := ((j.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  { lo := fun c => if c.val = 0 then ti else sj
    hi := fun c => if c.val = 0 then 1 + sj else 1 + ti }

/-- The 2D Geometric-CLAV instance of size `(2m users, 2m points, ≤ 2 m^2 triplets)` encoding
Boolean matrices `A, B : Matrix (Fin m) (Fin m) Bool` (`main.tex:841-845`; the last `m` users are
idle so `n = m_pts = 2 m` with `N ≤ 2 m^2 ≤ (2 m)^2`). -/
noncomputable def bmmGeoInstance {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) :
    GeoCLAVInstance 2 (2 * m) (2 * m) where
  pts := bmmPts m
  pts_injective := bmmPts_injective m
  time u idx :=
    if hu : u.val < m then
      if hi : idx.val < m then
        if A ⟨idx.val, hi⟩ ⟨u.val, hu⟩ = true then 1 else 0
      else
        if B ⟨u.val, hu⟩ ⟨idx.val - m, by omega⟩ = true then 1 else 0
    else 0
  time_nonneg u idx := by split_ifs <;> norm_num

/-- `bmmGeoInstance A B` has at most `2 * m ^ 2` positive-time triplets (`main.tex:845`). -/
theorem bmmGeoInstance_tripleCount_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) :
    (bmmGeoInstance A B).toCLAVInstance.tripleCount ≤ 2 * m ^ 2 := by
  classical
  rw [CLAVInstance.tripleCount_eq_card_triples]
  let S : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (univ.filter fun u : Fin (2 * m) => u.val < m) ×ˢ (univ : Finset (Fin (2 * m)))
  have hsub : (bmmGeoInstance A B).toCLAVInstance.triples ⊆ S := by
    intro ⟨u, idx⟩ hp
    rw [CLAVInstance.mem_triples_iff] at hp
    rw [Finset.mem_product]
    refine ⟨mem_filter.mpr ⟨mem_univ u, ?_⟩, mem_univ idx⟩
    by_contra hge
    unfold bmmGeoInstance at hp
    simp [hge] at hp
  have hcardU : (univ.filter fun u : Fin (2 * m) => u.val < m).card = m := by
    refine Finset.card_bij (fun u hu => (⟨u.val, (mem_filter.mp hu).2⟩ : Fin m))
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun u _ => ⟨⟨u.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, u.isLt⟩, Fin.ext rfl⟩)
      |>.trans (by simp)
  calc (bmmGeoInstance A B).toCLAVInstance.triples.card
      ≤ S.card := card_le_card hsub
    _ = m * (2 * m) := by simp [S, card_product, hcardU]
    _ = 2 * m ^ 2 := by ring

/-- Exact isolation lemma (`main.tex:839-840`): `bmmRect m i j` contains `p_i` and `q_j` and NO
other point of `bmmPts m`. -/
theorem bmmGeoInstance_queryRegions {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) (i j : Fin m) :
    (bmmGeoInstance A B).queryRegions (bmmRect m i j) =
      {⟨i.val, by omega⟩, ⟨m + j.val, by omega⟩} := by
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  ext idx
  rw [GeoCLAVInstance.mem_queryRegions_iff, Hyperrectangle.mem_iff, mem_insert, mem_singleton]
  by_cases hidx : idx.val < m
  · have hneq2 : idx ≠ ⟨m + j.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hneq2, or_false]
    constructor
    · intro hall
      have h0 := (hall 0).1
      have h1 := (hall 1).2
      unfold bmmGeoInstance bmmPts bmmRect at h0 h1
      simp only [hidx, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero] at h0 h1
      have hle1 : ((i.val + 1 : ℕ) : ℝ) ≤ ((idx.val + 1 : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hmpos).mp h0
      have hle2 : ((idx.val + 1 : ℕ) : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hmpos).mp (by linarith)
      push_cast at hle1 hle2
      have heq : idx.val = i.val := by
        exact_mod_cast (by linarith : ((idx.val : ℕ) : ℝ) = i.val)
      exact Fin.ext heq
    · rintro rfl c
      unfold bmmGeoInstance bmmPts bmmRect
      simp only [i.isLt, ↓reduceIte]
      fin_cases c
      · simp only [↓reduceIte, le_refl, true_and]
        have hlt1 : ((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hmpos]; exact_mod_cast (by omega : i.val + 1 < m + 1)
        have hnn : 0 ≤ ((j.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
      · simp only [one_ne_zero, ↓reduceIte, le_refl, and_true]
        have hlt1 : ((j.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hmpos]; exact_mod_cast (by omega : j.val + 1 < m + 1)
        have hnn : 0 ≤ ((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
  · have hneq1 : idx ≠ ⟨i.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hneq1, false_or]
    constructor
    · intro hall
      have h0 := (hall 0).2
      have h1 := (hall 1).1
      unfold bmmGeoInstance bmmPts bmmRect at h0 h1
      simp only [hidx, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero] at h0 h1
      have hle1 : ((idx.val - m + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hmpos).mp (by linarith)
      have hle2 : ((j.val + 1 : ℕ) : ℝ) ≤ ((idx.val - m + 1 : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hmpos).mp h1
      push_cast at hle1 hle2
      have heq : idx.val - m = j.val := by
        exact_mod_cast (by linarith : ((idx.val - m : ℕ) : ℝ) = j.val)
      exact Fin.ext (by change idx.val = m + j.val; omega)
    · rintro rfl c
      unfold bmmGeoInstance bmmPts bmmRect
      have hnot : ¬ m + j.val < m := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      fin_cases c
      · simp only [↓reduceIte, le_refl, and_true]
        have hlt1 : ((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hmpos]; exact_mod_cast (by omega : i.val + 1 < m + 1)
        have hnn : 0 ≤ ((j.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
      · simp only [one_ne_zero, ↓reduceIte, le_refl, true_and]
        have hlt1 : ((j.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hmpos]; exact_mod_cast (by omega : j.val + 1 < m + 1)
        have hnn : 0 ≤ ((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- Exactness of the Section 4.3 BMM reduction (`main.tex:848-850`):
`geoClavCount (bmmRect m i j) 2 > 0 ↔ boolMatMul A B i j = true`. -/
theorem bmmGeoInstance_geoClavCount_pos_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool)
    (i j : Fin m) :
    0 < (bmmGeoInstance A B).geoClavCount (bmmRect m i j) 2 ↔ boolMatMul A B i j = true := by
  classical
  rw [GeoCLAVInstance.geoClavCount_eq, CLAVInstance.clavCount_eq_card_qualifyingUsers,
    Finset.card_pos, boolMatMul_apply_eq_true_iff, bmmGeoInstance_queryRegions]
  have hne : (⟨i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨m + j.val, by omega⟩ := fun h => by
    have := Fin.mk.inj h; omega
  constructor
  · rintro ⟨u, hu⟩
    rw [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.aggTime_eq_sum, sum_pair hne] at hu
    by_cases hlt : u.val < m
    · refine ⟨⟨u.val, hlt⟩, ?_⟩
      unfold bmmGeoInstance at hu
      dsimp only at hu
      have hnot : ¬ m + j.val < m := by omega
      simp only [hlt, i.isLt, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hu
      cases hA : A i ⟨u.val, hlt⟩ <;> cases hB : B ⟨u.val, hlt⟩ j <;> simp_all; linarith
    · unfold bmmGeoInstance at hu
      simp [hlt] at hu
      linarith
  · rintro ⟨k, hA, hB⟩
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    rw [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.aggTime_eq_sum, sum_pair hne]
    unfold bmmGeoInstance
    dsimp only
    have hnot : ¬ m + j.val < m := by omega
    simp only [k.isLt, i.isLt, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hA, hB, ↓reduceIte]
    norm_num

/-- A static 2D Geometric-CLAV solver family on `M` users, `M` points, and `≤ M ^ 2` triplets with
preprocessing time `preprocessTime M` and query time `queryTime M` (`main.tex:853-856`). -/
structure GeoCLAV2DSolver : Type 1 where
  /-- Preprocessing time bound `P(M)` on instances with `M` users, `M` points, `≤ M^2` triplets. -/
  preprocessTime : ℕ → ℕ
  /-- Query time bound `T(M)` on instances with `M` users, `M` points, `≤ M^2` triplets. -/
  queryTime : ℕ → ℕ
  /-- Internal preprocessed state type. -/
  State : ℕ → Type
  /-- Preprocessing algorithm. -/
  preprocess : ∀ M : ℕ, {inst : GeoCLAVInstance 2 M M // inst.tripleCount ≤ M ^ 2} → State M
  /-- Query algorithm. -/
  query : ∀ M : ℕ, State M → Hyperrectangle 2 → ℝ → ℕ
  /-- Exactness of query answers. -/
  correct : ∀ M inst Q k, query M (preprocess M inst) Q k = inst.val.geoClavCount Q k

/-- Explicit combinatorial BMM algorithm obtained by reducing `m × m` BMM to a `GeoCLAV2DSolver`
on `M = 2 * m` users, `2 * m` points, and `≤ 2 m^2 ≤ (2 m)^2` triplets (`main.tex:846-850`). -/
noncomputable def GeoCLAV2DSolver.toBMM (sol : GeoCLAV2DSolver) {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) Bool) : Matrix (Fin m) (Fin m) Bool :=
  let inst : {inst : GeoCLAVInstance 2 (2 * m) (2 * m) // inst.tripleCount ≤ (2 * m) ^ 2} :=
    ⟨bmmGeoInstance A B, (bmmGeoInstance_tripleCount_le A B).trans (by nlinarith)⟩
  let st := sol.preprocess (2 * m) inst
  Matrix.of fun i j => decide (0 < sol.query (2 * m) st (bmmRect m i j) 2)

/-- Exactness of the induced BMM algorithm `sol.toBMM`. -/
theorem GeoCLAV2DSolver.toBMM_eq_boolMatMul (sol : GeoCLAV2DSolver) {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) Bool) : sol.toBMM A B = boolMatMul A B := by
  ext i j
  unfold toBMM
  dsimp only [Matrix.of_apply]
  rw [sol.correct]
  simp only [bmmGeoInstance_geoClavCount_pos_iff]
  cases boolMatMul A B i j <;> simp

/-- Total runtime of the induced combinatorial BMM algorithm:
`2 m^2` steps to construct `bmmGeoInstance A B`, `preprocessTime (2 m)` preprocessing, and `m^2`
queries of cost `queryTime (2 m)` each (`main.tex:845, 850`). -/
def GeoCLAV2DSolver.inducedBMMTime (sol : GeoCLAV2DSolver) (m : ℕ) : ℕ :=
  2 * m ^ 2 + sol.preprocessTime (2 * m) + m ^ 2 * sol.queryTime (2 * m)

/-- **Conjecture 4** (`Boolean Matrix Multiplication (BMM) Conjecture`, Vassilevska Williams &
Williams / Bansal & Williams; `main.tex:820-830`):
no algorithm in the combinatorial BMM class `IsComb` solves `m × m` Boolean matrix multiplication
in `O(m ^ (3 - ε))` time for any constant `ε > 0`. Parameterizing explicitly by the combinatorial
runtime class `IsComb` faithfully mirrors `main.tex:821-826` and avoids vacuity against algebraic
Strassen-type fast matrix multiplication algorithms. -/
def CombinatorialBMMConjecture (IsComb : (ℕ → ℕ) → Prop) : Prop :=
  ∀ T : ℕ → ℕ, IsComb T → ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C →
    ¬ (∀ m : ℕ, 1 ≤ m → (T m : ℝ) ≤ C * (m : ℝ) ^ (3 - ε))

/-- Semantic characterization of `CombinatorialBMMConjecture`. -/
theorem combinatorialBMMConjecture_iff {IsComb : (ℕ → ℕ) → Prop} :
    CombinatorialBMMConjecture IsComb ↔
      ∀ T : ℕ → ℕ, IsComb T → ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C →
        ¬ (∀ m : ℕ, 1 ≤ m → (T m : ℝ) ≤ C * (m : ℝ) ^ (3 - ε)) :=
  Iff.rfl

/-- **Theorem 4.3 (`thm:condlb2`, `main.tex:853-856`)**:
assume Conjecture 4 (`CombinatorialBMMConjecture IsComb`) holds. Then any combinatorial 2D
Geometric-CLAV data structure `sol` (i.e., whose induced BMM algorithm `sol.toBMM` lies in
`IsComb`) for `M` users, `M` points, and `O(M ^ 2)` triplets cannot simultaneously achieve
`O(M ^ (3 - ε))` preprocessing time and `O(M ^ (1 - ε))` query time for any `ε > 0`. -/
theorem thm_condlb2 {IsComb : (ℕ → ℕ) → Prop} (hconj : CombinatorialBMMConjecture IsComb)
    (sol : GeoCLAV2DSolver) (hcomb : IsComb sol.inducedBMMTime)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ((∃ C_p : ℝ, 0 < C_p ∧
          ∀ M : ℕ, 1 ≤ M → (sol.preprocessTime M : ℝ) ≤ C_p * (M : ℝ) ^ (3 - ε)) ∧
       (∃ C_q : ℝ, 0 < C_q ∧
          ∀ M : ℕ, 1 ≤ M → (sol.queryTime M : ℝ) ≤ C_q * (M : ℝ) ^ (1 - ε))) := by
  rintro ⟨⟨C_p, hCp, hP⟩, ⟨C_q, hCq, hQ⟩⟩
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  have hδ_le_1 : δ ≤ 1 := min_le_right ε 1
  set C : ℝ := 2 + C_p * (2 : ℝ) ^ (3 - δ) + C_q * (2 : ℝ) ^ (1 - δ)
  have hC : 0 < C := by positivity
  refine hconj sol.inducedBMMTime hcomb δ hδ0 C hC fun m hm => ?_
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by positivity
  have h2m1 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have hP' : (sol.preprocessTime (2 * m) : ℝ) ≤ C_p * (2 : ℝ) ^ (3 - δ) * (m : ℝ) ^ (3 - δ) := by
    calc (sol.preprocessTime (2 * m) : ℝ)
        ≤ C_p * ((2 * m : ℕ) : ℝ) ^ (3 - ε) := hP (2 * m) (by omega)
      _ ≤ C_p * ((2 * m : ℕ) : ℝ) ^ (3 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2m1 (by linarith)) hCp.le
      _ = C_p * (2 * (m : ℝ)) ^ (3 - δ) := by rw [h2m_cast]
      _ = C_p * ((2 : ℝ) ^ (3 - δ) * (m : ℝ) ^ (3 - δ)) := by
          rw [Real.mul_rpow (by norm_num) hmpos.le]
      _ = C_p * (2 : ℝ) ^ (3 - δ) * (m : ℝ) ^ (3 - δ) := by ring
  have hQ' : ((m ^ 2 : ℕ) : ℝ) * (sol.queryTime (2 * m) : ℝ) ≤
      C_q * (2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (3 - δ) := by
    have hq1 : (sol.queryTime (2 * m) : ℝ) ≤ C_q * (2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (1 - δ) := by
      calc (sol.queryTime (2 * m) : ℝ)
          ≤ C_q * ((2 * m : ℕ) : ℝ) ^ (1 - ε) := hQ (2 * m) (by omega)
        _ ≤ C_q * ((2 * m : ℕ) : ℝ) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2m1 (by linarith)) hCq.le
        _ = C_q * (2 * (m : ℝ)) ^ (1 - δ) := by rw [h2m_cast]
        _ = C_q * ((2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (1 - δ)) := by
            rw [Real.mul_rpow (by norm_num) hmpos.le]
        _ = C_q * (2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (1 - δ) := by ring
    have hm2 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_two]
    calc ((m ^ 2 : ℕ) : ℝ) * (sol.queryTime (2 * m) : ℝ)
        ≤ (m : ℝ) ^ (2 : ℝ) * (C_q * (2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (1 - δ)) := by
          rw [hm2]; gcongr
      _ = C_q * (2 : ℝ) ^ (1 - δ) * ((m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (1 - δ)) := by ring
      _ = C_q * (2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (3 - δ) := by
          rw [← Real.rpow_add hmpos]; congr 2; ring
  have hm2_le : 2 * ((m ^ 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (3 - δ) := by
    have h1 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_two]
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by norm_num)
  unfold GeoCLAV2DSolver.inducedBMMTime
  push_cast
  have hsum : 2 * (m : ℝ) ^ 2 + (sol.preprocessTime (2 * m) : ℝ) +
      (m : ℝ) ^ 2 * (sol.queryTime (2 * m) : ℝ) ≤ C * (m : ℝ) ^ (3 - δ) := by
    have hm2_le' : 2 * (m : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ (3 - δ) := by
      simpa [Nat.cast_pow] using hm2_le
    have hQ'' : (m : ℝ) ^ 2 * (sol.queryTime (2 * m) : ℝ) ≤
        C_q * (2 : ℝ) ^ (1 - δ) * (m : ℝ) ^ (3 - δ) := by
      simpa [Nat.cast_pow] using hQ'
    dsimp only [C]
    linarith
  exact hsum

/-- Non-vacuity witness for Conjecture 4 and Theorem 4.3: the class of cubic-lower-bounded
combinatorial runtimes satisfies `CombinatorialBMMConjecture` unconditionally AND admits the
concrete naive `O(M^2)`-preprocessing, `O(M)`-query `GeoCLAV2DSolver`. -/
theorem combinatorialBMMConjecture_witness :
    let IsComb : (ℕ → ℕ) → Prop :=
      fun T => ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ 3 ≤ (T m : ℝ)
    CombinatorialBMMConjecture IsComb ∧
      ∃ sol : GeoCLAV2DSolver, IsComb sol.inducedBMMTime ∧
        (∀ M, sol.preprocessTime M = M ^ 2) ∧ (∀ M, sol.queryTime M = M) := by
  intro IsComb
  constructor
  · intro T ⟨c, hc, hT⟩ ε hε C hC hbound
    -- Choose `m` large enough that `C / c < m ^ ε`
    obtain ⟨m, hm⟩ := exists_nat_gt ((max 1 (C / c)) ^ (1 / ε))
    have hm1 : 1 ≤ m := by
      have hge1 : (1 : ℝ) ≤ (max 1 (C / c)) ^ (1 / ε) :=
        Real.one_le_rpow (le_max_left _ _) (by positivity)
      have : (1 : ℝ) < m := lt_of_le_of_lt hge1 hm
      exact_mod_cast this.le
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have h1 := hT m hm1
    have h2 := hbound m hm1
    have hcmp : c * (m : ℝ) ^ 3 ≤ C * (m : ℝ) ^ (3 - ε) := h1.trans h2
    have hmul : (m : ℝ) ^ (3 - ε) * (m : ℝ) ^ ε = (m : ℝ) ^ 3 := by
      rw [← Real.rpow_add hmpos, sub_add_cancel]
      norm_cast
    have hpow_le : (m : ℝ) ^ ε ≤ C / c := by
      rw [le_div_iff₀ hc]
      have hpos3 : 0 < (m : ℝ) ^ (3 - ε) := Real.rpow_pos_of_pos hmpos _
      have : (m : ℝ) ^ (3 - ε) * ((m : ℝ) ^ ε * c) ≤ (m : ℝ) ^ (3 - ε) * C := by
        calc (m : ℝ) ^ (3 - ε) * ((m : ℝ) ^ ε * c)
            = c * ((m : ℝ) ^ (3 - ε) * (m : ℝ) ^ ε) := by ring
          _ = c * (m : ℝ) ^ 3 := by rw [hmul]
          _ ≤ C * (m : ℝ) ^ (3 - ε) := hcmp
          _ = (m : ℝ) ^ (3 - ε) * C := by ring
      exact le_of_mul_le_mul_left this hpos3
    have hpow_gt : C / c < (m : ℝ) ^ ε := by
      have hlt : max 1 (C / c) < (m : ℝ) ^ ε := by
        have hbase : 0 < max 1 (C / c) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        calc max 1 (C / c)
            = ((max 1 (C / c)) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hε.ne', Real.rpow_one]
          _ < (m : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) hm hε
      exact lt_of_le_of_lt (le_max_right _ _) hlt
    linarith
  · refine ⟨⟨fun M => M ^ 2, fun M => M,
      fun M => {inst : GeoCLAVInstance 2 M M // inst.tripleCount ≤ M ^ 2},
      fun _ inst => inst,
      fun _ inst Q k => inst.val.geoClavCount Q k,
      fun _ _ _ _ => rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
    refine ⟨1, zero_lt_one, fun m _ => ?_⟩
    unfold GeoCLAV2DSolver.inducedBMMTime
    dsimp only
    push_cast
    nlinarith [sq_nonneg (m : ℝ)]

end Papers.arxiv_2601_09489
