module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.Moulds

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mould Symmetries, Mould Exponential, and Conjugation Invariance

Formalizes the alternality and symmetrality symmetry classes of moulds, closure under Lie
commutators and mould multiplication, the nilpotent mould exponential `exp_×(L)`, symmetrality of
`exp_×(L)` for alternal `L`, and preservation of alternality under conjugation `P * R * Q` from
Sections 3 and 5.1 of Jacky Cresson and Jordy Palafox, "Variance of vector fields -- Definition and
properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.Mould.IsAlternal`, `Papers.arxiv_2601_05382.Mould.IsSymmetral`:
  alternality and symmetrality predicates with `IsAlternal.comm` and `IsSymmetral.mul`.
- `Papers.arxiv_2601_05382.Mould.expMould`, `Papers.arxiv_2601_05382.Mould.expMould_add`,
  `Papers.arxiv_2601_05382.Mould.expMould_mul_neg`: mould exponential and group inverse.
- `Papers.arxiv_2601_05382.Mould.IsSymmetral.expMould_of_isAlternal`,
  `Papers.arxiv_2601_05382.Mould.IsAlternal.conj_of_symmetral`,
  `Papers.arxiv_2601_05382.Mould.IsAlternal.conj_expMould`:
  symmetrality of `expMould L` and conjugation invariance `P * R * P⁻¹` of alternal moulds.

## Source correspondence

- `main.tex` (`\label{universal}`, lines 261–268;
  `\label{varnilpo}`, lines 643–655).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- None in the mould symmetry theorems formalized here.
-/

public section

namespace Papers.arxiv_2601_05382

namespace Mould

section Symmetry

variable {α : Type*}

/-- A mould `M` is **alternal** if `M [] = 0` and all nonempty shuffle sums `∑_{w ∈ u ⊔ v} M w`
vanish. -/
def IsAlternal (M : Mould α) : Prop :=
  M [] = 0 ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → List.shufSum M u v = 0

@[simp] theorem isAlternal_iff {M : Mould α} :
    IsAlternal M ↔ M [] = 0 ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → List.shufSum M u v = 0 :=
  Iff.rfl

/-- A mould `M` is **symmetral** if `M [] = 1` and `∑_{w ∈ u ⊔ v} M w = M u * M v` for all
words `u, v`. -/
def IsSymmetral (M : Mould α) : Prop :=
  M [] = 1 ∧ ∀ u v : List α, List.shufSum M u v = M u * M v

@[simp] theorem isSymmetral_iff {M : Mould α} :
    IsSymmetral M ↔ M [] = 1 ∧ ∀ u v : List α, List.shufSum M u v = M u * M v :=
  Iff.rfl

/-- For an alternal mould `M`, `shufSum M u v = (1 : Mould α) u * M v + M u * (1 : Mould α) v`
for all words `u, v`. -/
theorem IsAlternal.shufSum_eq {M : Mould α} (hM : IsAlternal M) (u v : List α) :
    List.shufSum M u v = (1 : Mould α) u * M v + M u * (1 : Mould α) v := by
  by_cases hu : u = []
  · subst hu
    by_cases hv : v = []
    · subst hv; simp [hM.1]
    · simp [hv]
  · by_cases hv : v = []
    · subst hv; simp [hu]
    · simp [hu, hv, hM.2 u v hu hv]

theorem isAlternal_zero : IsAlternal (0 : Mould α) :=
  ⟨rfl, fun _ _ _ _ ↦ List.shufSum_zero _ _⟩

theorem IsAlternal.add {M N : Mould α} (hM : IsAlternal M) (hN : IsAlternal N) :
    IsAlternal (M + N) := by
  refine ⟨by simp [hM.1, hN.1], fun u v hu hv ↦ ?_⟩
  change List.shufSum (fun w ↦ M w + N w) u v = 0
  rw [List.shufSum_add, hM.2 u v hu hv, hN.2 u v hu hv, add_zero]

theorem IsAlternal.neg {M : Mould α} (hM : IsAlternal M) : IsAlternal (-M) := by
  refine ⟨by simp [hM.1], fun u v hu hv ↦ ?_⟩
  have hneg : (⇑(-M)) = fun w ↦ (-1 : ℂ) * M w := funext fun w ↦ by simp
  rw [hneg, List.shufSum_const_mul, hM.2 u v hu hv, mul_zero]

theorem IsAlternal.sub {M N : Mould α} (hM : IsAlternal M) (hN : IsAlternal N) :
    IsAlternal (M - N) := by
  rw [sub_eq_add_neg]
  exact hM.add hN.neg

theorem IsAlternal.smul (c : ℂ) {M : Mould α} (hM : IsAlternal M) : IsAlternal (c • M) := by
  refine ⟨by simp [hM.1], fun u v hu hv ↦ ?_⟩
  have hsm : (⇑(c • M)) = fun w ↦ c * M w := funext fun w ↦ by simp
  rw [hsm, List.shufSum_const_mul, hM.2 u v hu hv, mul_zero]

private lemma shufSum_eq_zero_of_length {M : Mould α} {u v : List α}
    (hM : ∀ z : List α, z.length = u.length + v.length → M z = 0) :
    List.shufSum M u v = 0 := by
  rw [List.shufSum_def]
  refine List.sum_eq_zero fun x hx ↦ ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨z, hz, rfl⟩
  exact hM z (List.length_mem_shuffleWords hz)

theorem isAlternal_letterMould [DecidableEq α] (c : α) : IsAlternal (letterMould c) := by
  refine ⟨by simp, fun u v hu hv ↦ shufSum_eq_zero_of_length fun z hz ↦ ?_⟩
  have hu0 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hv0 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  have hne : z ≠ [c] := fun h ↦ by subst h; simp at hz; omega
  simp [hne]

theorem isAlternal_unitMould : IsAlternal (unitMould α) := by
  refine ⟨by simp, fun u v hu hv ↦ shufSum_eq_zero_of_length fun z hz ↦ ?_⟩
  have hu0 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hv0 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  have hne : z.length ≠ 1 := by omega
  simp [hne]

theorem isSymmetral_one : IsSymmetral (1 : Mould α) := by
  refine ⟨by simp, fun u v ↦ ?_⟩
  by_cases hu : u = []
  · subst hu; simp
  · by_cases hv : v = []
    · subst hv; simp
    · simp only [one_apply, hu, hv, ↓reduceIte, mul_zero]
      refine shufSum_eq_zero_of_length fun z hz ↦ ?_
      have hne : z ≠ [] := fun hz0 ↦ by
        subst hz0
        have hu0 : u.length = 0 := by simp at hz; omega
        exact hu (List.length_eq_zero_iff.mp hu0)
      simp [hne]

/-- The product of two symmetral moulds is symmetral. -/
theorem IsSymmetral.mul {M N : Mould α} (hM : IsSymmetral M) (hN : IsSymmetral N) :
    IsSymmetral (M * N) := by
  refine ⟨by simp [mul_apply, hM.1, hN.1], fun u v ↦ ?_⟩
  change List.shufSum (List.wordConv M N) u v = List.wordConv M N u * List.wordConv M N v
  rw [List.shufSum_wordConv_eq, List.shufConvDoubleSum_def, List.wordConv_def, List.wordConv_def]
  simp_rw [hM.2, hN.2]
  induction List.wordSplits u with
  | nil => simp
  | cons pu pus ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul]
    congr 1
    have hpull : ∀ (c : ℂ) (f : List α × List α → ℂ) (ls : List (List α × List α)),
        (ls.map fun pv ↦ c * f pv).sum = c * (ls.map f).sum := by
      intro c f ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, mul_add]
    have hmul : (fun pv : List α × List α ↦ (M pu.1 * M pv.1) * (N pu.2 * N pv.2)) =
        fun pv ↦ (M pu.1 * N pu.2) * (M pv.1 * N pv.2) := funext fun pv ↦ by ring
    rw [hmul, hpull, mul_assoc]

/-- The Lie commutator `M * N - N * M` of two alternal moulds is alternal. -/
theorem IsAlternal.comm {M N : Mould α} (hM : IsAlternal M) (hN : IsAlternal N) :
    IsAlternal (M * N - N * M) := by
  refine ⟨by simp [mul_apply, hM.1, hN.1], fun u v hu hv ↦ ?_⟩
  change List.shufSum (fun w ↦ List.wordConv M N w - List.wordConv N M w) u v = 0
  have hsub : List.shufSum (fun w ↦ List.wordConv M N w - List.wordConv N M w) u v =
      List.shufSum (List.wordConv M N) u v - List.shufSum (List.wordConv N M) u v := by
    have hf : (fun w ↦ List.wordConv M N w - List.wordConv N M w) =
        fun w ↦ List.wordConv M N w + (-1 : ℂ) * List.wordConv N M w := funext fun w ↦ by ring
    rw [hf, List.shufSum_add, List.shufSum_const_mul]
    ring
  rw [hsub, sub_eq_zero, List.shufSum_wordConv_eq, List.shufSum_wordConv_eq]
  simp only [List.shufConvDoubleSum_def, hM.shufSum_eq, hN.shufSum_eq]
  have expand : ∀ (A B : Mould α), IsAlternal A → IsAlternal B →
      ((List.wordSplits u).map fun pu ↦ ((List.wordSplits v).map fun pv ↦
        ((1 : Mould α) pu.1 * A pv.1 + A pu.1 * (1 : Mould α) pv.1) *
        ((1 : Mould α) pu.2 * B pv.2 + B pu.2 * (1 : Mould α) pv.2)).sum).sum =
      A u * B v + B u * A v := by
    intro A B _ _
    have hpullL : ∀ (c : ℂ) (f : List α × List α → ℂ) (ls : List (List α × List α)),
        (ls.map fun p ↦ c * f p).sum = c * (ls.map f).sum := by
      intro c f ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, mul_add]
    have hpullR : ∀ (f : List α × List α → ℂ) (c : ℂ) (ls : List (List α × List α)),
        (ls.map fun p ↦ f p * c).sum = (ls.map f).sum * c := by
      intro f c ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, add_mul]
    have hsplit : ∀ pu ∈ List.wordSplits u,
        ((List.wordSplits v).map fun pv ↦
          ((1 : Mould α) pu.1 * A pv.1 + A pu.1 * (1 : Mould α) pv.1) *
          ((1 : Mould α) pu.2 * B pv.2 + B pu.2 * (1 : Mould α) pv.2)).sum =
        ((1 : Mould α) pu.1 * (1 : Mould α) pu.2) * List.wordConv A B v +
        ((1 : Mould α) pu.1 * B pu.2) * List.wordConv A (1 : Mould α) v +
        (A pu.1 * (1 : Mould α) pu.2) * List.wordConv (1 : Mould α) B v +
        (A pu.1 * B pu.2) * List.wordConv (1 : Mould α) (1 : Mould α) v := by
      intro pu _
      have hre : ∀ pv : List α × List α,
          ((1 : Mould α) pu.1 * A pv.1 + A pu.1 * (1 : Mould α) pv.1) *
          ((1 : Mould α) pu.2 * B pv.2 + B pu.2 * (1 : Mould α) pv.2) =
          (1 : Mould α) pu.1 * (1 : Mould α) pu.2 * (A pv.1 * B pv.2) +
          (1 : Mould α) pu.1 * B pu.2 * (A pv.1 * (1 : Mould α) pv.2) +
          A pu.1 * (1 : Mould α) pu.2 * ((1 : Mould α) pv.1 * B pv.2) +
          A pu.1 * B pu.2 * ((1 : Mould α) pv.1 * (1 : Mould α) pv.2) := fun pv ↦ by ring
      simp_rw [hre, List.sum_map_add, hpullL]
      rfl
    have hL : ((List.wordSplits u).map fun pu ↦ ((List.wordSplits v).map fun pv ↦
        ((1 : Mould α) pu.1 * A pv.1 + A pu.1 * (1 : Mould α) pv.1) *
        ((1 : Mould α) pu.2 * B pv.2 + B pu.2 * (1 : Mould α) pv.2)).sum).sum =
      ((List.wordSplits u).map fun pu ↦
        ((1 : Mould α) pu.1 * (1 : Mould α) pu.2) * List.wordConv A B v +
        ((1 : Mould α) pu.1 * B pu.2) * List.wordConv A (1 : Mould α) v +
        (A pu.1 * (1 : Mould α) pu.2) * List.wordConv (1 : Mould α) B v +
        (A pu.1 * B pu.2) * List.wordConv (1 : Mould α) (1 : Mould α) v).sum :=
      congrArg List.sum (List.map_congr_left hsplit)
    rw [hL]
    simp_rw [List.sum_map_add, hpullR]
    change ((1 : Mould α) * 1) u * (A * B) v + ((1 : Mould α) * B) u * (A * 1) v +
        (A * 1) u * ((1 : Mould α) * B) v +
        (A * B) u * ((1 : Mould α) * 1) v = A u * B v + B u * A v
    simp only [one_mul, mul_one, one_apply, hu, hv, ↓reduceIte, zero_mul, mul_zero, zero_add,
      add_zero]
    ring
  rw [expand M N hM hN, expand N M hN hM]
  ring

/-- Mould exponential `exp_×(L) = ∑_{k ≥ 0} (k!)⁻¹ L^k` for a mould `L` with `L [] = 0`. -/
noncomputable def expMould (L : Mould α) : Mould α :=
  ⟨fun w ↦ ∑ k ∈ Finset.range (w.length + 1), (k.factorial : ℂ)⁻¹ * (L ^ k) w⟩

@[simp] theorem expMould_apply (L : Mould α) (w : List α) :
    expMould L w = ∑ k ∈ Finset.range (w.length + 1), (k.factorial : ℂ)⁻¹ * (L ^ k) w := by
  rfl

theorem expMould_nil (L : Mould α) : expMould L [] = 1 := by
  simp [expMould]

theorem expMould_add {L₁ L₂ : Mould α} (h₁ : L₁ [] = 0) (h₂ : L₂ [] = 0)
    (hcomm : L₁ * L₂ = L₂ * L₁) :
    expMould L₁ * expMould L₂ = expMould (L₁ + L₂) := by
  ext w
  rw [mul_apply_fin, expMould_apply]
  let N := w.length
  have hexp_eq : ∀ u : List α, u.length ≤ N →
      ∀ (A : Mould α), A [] = 0 →
        expMould A u = ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ * (A ^ k) u := by
    intro u hu A hA
    rw [expMould_apply]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [pow_apply_eq_zero_of_length_lt hA hk, mul_zero]
  have h1 : ∀ i : Fin (N + 1),
      expMould L₁ (w.take i.val) * expMould L₂ (w.drop i.val) =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        (p.factorial : ℂ)⁻¹ * (q.factorial : ℂ)⁻¹ *
          ((L₁ ^ p) (w.take i.val) * (L₂ ^ q) (w.drop i.val)) := by
    intro i
    rw [hexp_eq _ (by dsimp [N]; simp) L₁ h₁, hexp_eq _ (by dsimp [N]; simp) L₂ h₂,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∀ p : ℕ, (∑ i : Fin (N + 1), ∑ q ∈ Finset.range (N + 1),
      (p.factorial : ℂ)⁻¹ * (q.factorial : ℂ)⁻¹ *
        ((L₁ ^ p) (w.take i.val) * (L₂ ^ q) (w.drop i.val))) =
      ∑ q ∈ Finset.range (N + 1), (p.factorial : ℂ)⁻¹ * (q.factorial : ℂ)⁻¹ *
        ((L₁ ^ p * L₂ ^ q) w) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, mul_apply_fin]
  rw [Finset.sum_congr rfl fun p _ ↦ hswap p]
  let T := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 ≤ N)
  have hT : ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
      (p.factorial : ℂ)⁻¹ * (q.factorial : ℂ)⁻¹ * ((L₁ ^ p * L₂ ^ q) w) =
      ∑ pq ∈ T, (pq.1.factorial : ℂ)⁻¹ * (pq.2.factorial : ℂ)⁻¹ *
        ((L₁ ^ pq.1 * L₂ ^ pq.2) w) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro ⟨p, q⟩ hmem hnot
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    have hgt : N < p + q := by
      by_contra hle
      exact absurd (Nat.le_of_not_lt hle) (hnot hmem)
    rw [mul_apply_fin]
    have hzero : ∑ i : Fin (N + 1), (L₁ ^ p) (w.take i.val) * (L₂ ^ q) (w.drop i.val) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : (w.take i.val).length < p
      · rw [pow_apply_eq_zero_of_length_lt h₁ hi, zero_mul]
      · have hdi : (w.drop i.val).length < q := by simp at hi ⊢; omega
        rw [pow_apply_eq_zero_of_length_lt h₂ hdi, mul_zero]
    rw [hzero, mul_zero]
  rw [hT]
  have hreidx :
      ∑ pq ∈ T, (pq.1.factorial : ℂ)⁻¹ * (pq.2.factorial : ℂ)⁻¹ *
          ((L₁ ^ pq.1 * L₂ ^ pq.2) w) =
      ∑ x ∈ (Finset.range (N + 1)).sigma (fun k ↦ Finset.range (k + 1)),
        (x.2.factorial : ℂ)⁻¹ * ((x.1 - x.2).factorial : ℂ)⁻¹ *
          ((L₁ ^ x.2 * L₂ ^ (x.1 - x.2)) w) := by
    refine Finset.sum_nbij' (fun ⟨p, q⟩ ↦ ⟨p + q, p⟩) (fun ⟨k, p⟩ ↦ (p, k - p))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k, p⟩ hkp
      simp only [Finset.mem_sigma, Finset.mem_range] at hkp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨p, q⟩ hpq
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
      exact Prod.ext rfl (by dsimp only; omega)
    · rintro ⟨k, p⟩ hkp
      simp only [Finset.mem_sigma, Finset.mem_range] at hkp
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨p, q⟩ hpq
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
      have hq : (p + q) - p = q := by omega
      dsimp only
      rw [hq]
  rw [hreidx, ← Finset.sum_sigma' (Finset.range (N + 1)) (fun k ↦ Finset.range (k + 1))
    fun k p ↦ (p.factorial : ℂ)⁻¹ * ((k - p).factorial : ℂ)⁻¹ * ((L₁ ^ p * L₂ ^ (k - p)) w)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbinom : ((L₁ + L₂) ^ k) w = ∑ p ∈ Finset.range (k + 1),
      (k.choose p : ℂ) * ((L₁ ^ p * L₂ ^ (k - p)) w) := by
    have hpow := (Commute.add_pow (hcomm : Commute L₁ L₂) k)
    rw [hpow]
    change (∑ p ∈ Finset.range (k + 1), L₁ ^ p * L₂ ^ (k - p) * (k.choose p : Mould α)) w = _
    have heval : ∀ (S : Finset ℕ) (F : ℕ → Mould α) (z : List α),
        (∑ p ∈ S, F p) z = ∑ p ∈ S, F p z := by
      intro S F z
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [heval]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← nsmul_eq_mul', nsmul_apply]
  rw [hbinom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hfac : (k.factorial : ℂ)⁻¹ * (k.choose p : ℂ) =
      (p.factorial : ℂ)⁻¹ * ((k - p).factorial : ℂ)⁻¹ := by
    have hcb : (k.choose p : ℂ) * (p.factorial : ℂ) * ((k - p).factorial : ℂ) =
        (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpk
    have hp0 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hkp0 : ((k - p).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - p))
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hc0 : (k.choose p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hpk).ne'
    rw [← hcb]
    field_simp [hp0, hkp0, hk0, hc0]
  rw [← mul_assoc, hfac]

@[simp] theorem expMould_zero : expMould (0 : Mould α) = 1 := by
  ext w
  rw [expMould_apply, one_apply]
  cases w with
  | nil => simp
  | cons a w =>
    simp only [ite_eq_right (List.cons_ne_nil a w)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

theorem expMould_mul_neg {L : Mould α} (hL : L [] = 0) :
    expMould L * expMould (-L) = 1 := by
  have hneg : (-L) [] = 0 := by simp [hL]
  have hcomm : L * (-L) = (-L) * L := by rw [mul_neg, neg_mul]
  rw [expMould_add hL hneg hcomm, add_neg_cancel, expMould_zero]

theorem expMould_neg_mul {L : Mould α} (hL : L [] = 0) :
    expMould (-L) * expMould L = 1 := by
  have h := expMould_mul_neg (L := -L) (by simp [hL])
  rwa [neg_neg] at h

private lemma shufSum_pow_of_isAlternal {L : Mould α} (hL : IsAlternal L) (k : ℕ)
    (u v : List α) :
    List.shufSum (L ^ k) u v =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((L ^ i) u * (L ^ (k - i)) v) := by
  induction k generalizing u v with
  | zero =>
    simpa [pow_zero] using isSymmetral_one.2 u v
  | succ k ih =>
    change List.shufSum ((L ^ k) * L) u v = _
    change List.shufSum (List.wordConv (L ^ k) L) u v = _
    rw [List.shufSum_wordConv_eq, List.shufConvDoubleSum_def]
    have hsplit : ∀ pu : List α × List α,
        ((List.wordSplits v).map fun pv ↦
          List.shufSum (L ^ k) pu.1 pv.1 * List.shufSum L pu.2 pv.2).sum =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          (((L ^ i) pu.1 * (1 : Mould α) pu.2) * List.wordConv (L ^ (k - i)) L v +
           ((L ^ i) pu.1 * L pu.2) * List.wordConv (L ^ (k - i)) (1 : Mould α) v) := by
      intro pu
      have hterm : ∀ pv : List α × List α,
          List.shufSum (L ^ k) pu.1 pv.1 * List.shufSum L pu.2 pv.2 =
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
              (((L ^ i) pu.1 * (1 : Mould α) pu.2) * ((L ^ (k - i)) pv.1 * L pv.2) +
               ((L ^ i) pu.1 * L pu.2) * ((L ^ (k - i)) pv.1 * (1 : Mould α) pv.2)) := by
        intro pv
        rw [ih pu.1 pv.1, hL.shufSum_eq pu.2 pv.2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp_rw [hterm]
      have hsum_map : ∀ (S : Finset ℕ) (g : ℕ → List α × List α → ℂ) (ls : List (List α × List α)),
          (ls.map fun pv ↦ ∑ i ∈ S, g i pv).sum = ∑ i ∈ S, (ls.map fun pv ↦ g i pv).sum := by
        intro S g ls
        induction ls with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.map_cons, List.sum_cons, ihxs, Finset.sum_add_distrib]
      rw [hsum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpull : ∀ (c : ℂ) (f : List α × List α → ℂ) (ls : List (List α × List α)),
          (ls.map fun pv ↦ c * f pv).sum = c * (ls.map f).sum := by
        intro c f ls; induction ls with | nil => simp | cons x xs ihs => simp [ihs, mul_add]
      rw [hpull, List.sum_map_add, hpull, hpull]
      rfl
    have houter :
        ((List.wordSplits u).map fun pu ↦ ((List.wordSplits v).map fun pv ↦
          List.shufSum (L ^ k) pu.1 pv.1 * List.shufSum L pu.2 pv.2).sum).sum =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          ((L ^ i * 1) u * (L ^ (k - i) * L) v + (L ^ i * L) u * (L ^ (k - i) * 1) v) := by
      have hcongr :
          ((List.wordSplits u).map fun pu ↦ ((List.wordSplits v).map fun pv ↦
            List.shufSum (L ^ k) pu.1 pv.1 * List.shufSum L pu.2 pv.2).sum).sum =
          ((List.wordSplits u).map fun pu ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
            (((L ^ i) pu.1 * (1 : Mould α) pu.2) * List.wordConv (L ^ (k - i)) L v +
             ((L ^ i) pu.1 * L pu.2) * List.wordConv (L ^ (k - i)) (1 : Mould α) v)).sum :=
        congrArg List.sum (List.map_congr_left fun pu _ ↦ hsplit pu)
      rw [hcongr]
      have hsum_map : ∀ (S : Finset ℕ) (g : ℕ → List α × List α → ℂ) (ls : List (List α × List α)),
          (ls.map fun pu ↦ ∑ i ∈ S, g i pu).sum = ∑ i ∈ S, (ls.map fun pu ↦ g i pu).sum := by
        intro S g ls
        induction ls with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.map_cons, List.sum_cons, ihxs, Finset.sum_add_distrib]
      rw [hsum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpull : ∀ (c : ℂ) (f : List α × List α → ℂ) (ls : List (List α × List α)),
          (ls.map fun pu ↦ c * f pu).sum = c * (ls.map f).sum := by
        intro c f ls; induction ls with | nil => simp | cons x xs ihs => simp [ihs, mul_add]
      have hpullR : ∀ (f : List α × List α → ℂ) (c : ℂ) (ls : List (List α × List α)),
          (ls.map fun pu ↦ f pu * c).sum = (ls.map f).sum * c := by
        intro f c ls; induction ls with | nil => simp | cons x xs ihs => simp [ihs, add_mul]
      rw [hpull, List.sum_map_add, hpullR, hpullR]
      rfl
    rw [houter]
    simp only [mul_one, ← pow_succ]
    have hpas :
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          ((L ^ i) u * (L ^ (k - i + 1)) v + (L ^ (i + 1)) u * (L ^ (k - i)) v) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((L ^ i) u * (L ^ (k + 1 - i)) v) +
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((L ^ (i + 1)) u * (L ^ (k - i)) v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k - i + 1 = k + 1 - i := by omega
      rw [hsub, mul_add]
    rw [hpas, Finset.sum_range_succ' (fun i ↦ (k.choose i : ℂ) * ((L ^ i) u * (L ^ (k + 1 - i)) v)),
      Finset.sum_range_succ (fun i ↦ (k.choose i : ℂ) * ((L ^ (i + 1)) u * (L ^ (k - i)) v)),
      Finset.sum_range_succ' (fun j ↦ ((k + 1).choose j : ℂ) * ((L ^ j) u * (L ^ (k + 1 - j)) v)),
      Finset.sum_range_succ (fun x ↦
        ((k + 1).choose (x + 1) : ℂ) * ((L ^ (x + 1)) u * (L ^ (k + 1 - (x + 1))) v))]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      one_mul]
    have hmid :
        ∑ x ∈ Finset.range k,
          (k.choose (x + 1) : ℂ) * ((L ^ (x + 1)) u * (L ^ (k + 1 - (x + 1))) v) +
        ∑ x ∈ Finset.range k,
          (k.choose x : ℂ) * ((L ^ (x + 1)) u * (L ^ (k - x)) v) =
        ∑ x ∈ Finset.range k, ((k + 1).choose (x + 1) : ℂ) *
          ((L ^ (x + 1)) u * (L ^ (k + 1 - (x + 1))) v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : k - x = k + 1 - (x + 1) := by omega
      rw [hx, ← add_mul, add_comm (k.choose (x + 1) : ℂ), ← Nat.cast_add,
        ← Nat.choose_succ_succ']
    have hre : ∀ a b c d : ℂ, (a + b) + (c + d) = b + (a + c) + d := fun _ _ _ _ ↦ by ring
    rw [hre, hmid]
    ring

/-- The mould exponential `expMould L` of an alternal mould `L` is symmetral. -/
theorem IsSymmetral.expMould_of_isAlternal {L : Mould α} (hL : IsAlternal L) :
    IsSymmetral (expMould L) := by
  refine ⟨by rw [expMould_nil], fun u v ↦ ?_⟩
  let N := u.length + v.length
  have hshuf : List.shufSum (expMould L) u v =
      ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ * List.shufSum (L ^ k) u v := by
    have hcongr : List.shufSum (expMould L) u v =
        List.shufSum (fun w ↦ ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ * (L ^ k) w) u v := by
      simp only [List.shufSum_def]
      refine congrArg List.sum (List.map_congr_left fun z hz ↦ ?_)
      have hlen := List.length_mem_shuffleWords hz
      rw [expMould_apply, hlen]
    rw [hcongr, List.shufSum_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ List.shufSum_const_mul _ _ u v
  rw [hshuf]
  simp_rw [shufSum_pow_of_isAlternal hL, Finset.mul_sum]
  have hfac : ∀ k ∈ Finset.range (N + 1), ∀ i ∈ Finset.range (k + 1),
      (k.factorial : ℂ)⁻¹ * ((k.choose i : ℂ) * ((L ^ i) u * (L ^ (k - i)) v)) =
      (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ * ((L ^ i) u * (L ^ (k - i)) v) := by
    intro k _ i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcb : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
        (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hki0 : ((k - i).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hc0 : (k.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
    rw [← mul_assoc]
    congr 1
    rw [← hcb]
    field_simp [hi0, hki0, hk0, hc0]
  have hrewrite :
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1),
        (k.factorial : ℂ)⁻¹ * ((k.choose i : ℂ) * ((L ^ i) u * (L ^ (k - i)) v)) =
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ * ((L ^ i) u * (L ^ (k - i)) v) :=
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl (hfac k hk)
  rw [hrewrite, Finset.sum_sigma' (Finset.range (N + 1)) (fun k ↦ Finset.range (k + 1))]
  let T := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ N)
  have hT :
      ∑ x ∈ (Finset.range (N + 1)).sigma (fun k ↦ Finset.range (k + 1)),
        (x.2.factorial : ℂ)⁻¹ * ((x.1 - x.2).factorial : ℂ)⁻¹ *
          ((L ^ x.2) u * (L ^ (x.1 - x.2)) v) =
      ∑ ij ∈ T,
        (ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹ * ((L ^ ij.1) u * (L ^ ij.2) v) := by
    refine Finset.sum_nbij' (fun ⟨k, i⟩ ↦ (i, k - i)) (fun ⟨i, j⟩ ↦ ⟨i + j, i⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨i, j⟩ hij
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨i, j⟩ _
      exact Prod.ext rfl (by dsimp only; omega)
    · rintro ⟨k, i⟩ _
      rfl
  rw [hT]
  have hprod :
      ∑ ij ∈ T, (ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹ * ((L ^ ij.1) u * (L ^ ij.2) v) =
      ∑ ij ∈ Finset.range (u.length + 1) ×ˢ Finset.range (v.length + 1),
        (ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹ * ((L ^ ij.1) u * (L ^ ij.2) v) := by
    have hsub : Finset.range (u.length + 1) ×ˢ Finset.range (v.length + 1) ⊆ T := by
      intro ⟨i, j⟩ hij
      simp only [Finset.mem_product, Finset.mem_range] at hij
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, N]
      omega
    refine (Finset.sum_subset hsub ?_).symm
    intro ⟨i, j⟩ _ hij
    simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hij
    by_cases hi : u.length < i
    · rw [pow_apply_eq_zero_of_length_lt hL.1 hi, zero_mul, mul_zero]
    · have hj : v.length < j := by omega
      rw [pow_apply_eq_zero_of_length_lt hL.1 hj, mul_zero, mul_zero]
  rw [hprod, Finset.sum_product, expMould_apply, expMould_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma shufSum_symmetral_mul_alternal {P R : Mould α} (hP : IsSymmetral P)
    (hR : IsAlternal R) (u v : List α) :
    List.shufSum (P * R) u v = P u * (P * R) v + (P * R) u * P v := by
  change List.shufSum (List.wordConv P R) u v = _
  rw [List.shufSum_wordConv_eq, List.shufConvDoubleSum_def]
  have hpullL : ∀ (c : ℂ) (f : List α × List α → ℂ) (ls : List (List α × List α)),
      (ls.map fun pv ↦ c * f pv).sum = c * (ls.map f).sum := by
    intro c f ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, mul_add]
  have hpullR : ∀ (f : List α × List α → ℂ) (c : ℂ) (ls : List (List α × List α)),
      (ls.map fun pu ↦ f pu * c).sum = (ls.map f).sum * c := by
    intro f c ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, add_mul]
  have hterm : ∀ pu : List α × List α,
      ((List.wordSplits v).map fun pv ↦ List.shufSum P pu.1 pv.1 * List.shufSum R pu.2 pv.2).sum =
      (P pu.1 * (1 : Mould α) pu.2) * List.wordConv P R v +
      (P pu.1 * R pu.2) * List.wordConv P (1 : Mould α) v := by
    intro pu
    have hin : ∀ pv : List α × List α,
        List.shufSum P pu.1 pv.1 * List.shufSum R pu.2 pv.2 =
        (P pu.1 * (1 : Mould α) pu.2) * (P pv.1 * R pv.2) +
        (P pu.1 * R pu.2) * (P pv.1 * (1 : Mould α) pv.2) := by
      intro pv
      rw [hP.2 pu.1 pv.1, hR.shufSum_eq pu.2 pv.2]
      ring
    simp_rw [hin, List.sum_map_add, hpullL]
    rfl
  rw [congrArg List.sum (List.map_congr_left fun pu _ ↦ hterm pu),
    List.sum_map_add, hpullR, hpullR]
  change (P * 1) u * (P * R) v + (P * R) u * (P * 1) v = _
  rw [mul_one]

/-- Conjugating an alternal mould `R` by a symmetral mould `P` and its symmetral inverse `Q`
yields an alternal mould `P * R * Q`. -/
theorem IsAlternal.conj_of_symmetral {P Q R : Mould α} (hP : IsSymmetral P) (hQ : IsSymmetral Q)
    (hPQ : P * Q = 1) (hR : IsAlternal R) :
    IsAlternal (P * R * Q) := by
  refine ⟨?_, fun u v hu hv ↦ ?_⟩
  · change List.wordConv (P * R) Q [] = 0
    simp [mul_apply, hR.1]
  · change List.shufSum (List.wordConv (P * R) Q) u v = 0
    rw [List.shufSum_wordConv_eq, List.shufConvDoubleSum_def]
    have hpullL : ∀ (c : ℂ) (f : List α × List α → ℂ) (ls : List (List α × List α)),
        (ls.map fun pv ↦ c * f pv).sum = c * (ls.map f).sum := by
      intro c f ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, mul_add]
    have hpullR : ∀ (f : List α × List α → ℂ) (c : ℂ) (ls : List (List α × List α)),
        (ls.map fun pu ↦ f pu * c).sum = (ls.map f).sum * c := by
      intro f c ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, add_mul]
    have hterm : ∀ pu : List α × List α,
        ((List.wordSplits v).map fun pv ↦
          List.shufSum (P * R) pu.1 pv.1 * List.shufSum Q pu.2 pv.2).sum =
        (P pu.1 * Q pu.2) * List.wordConv (P * R) Q v +
        ((P * R) pu.1 * Q pu.2) * List.wordConv P Q v := by
      intro pu
      have hin : ∀ pv : List α × List α,
          List.shufSum (P * R) pu.1 pv.1 * List.shufSum Q pu.2 pv.2 =
          (P pu.1 * Q pu.2) * ((P * R) pv.1 * Q pv.2) +
          ((P * R) pu.1 * Q pu.2) * (P pv.1 * Q pv.2) := by
        intro pv
        rw [shufSum_symmetral_mul_alternal hP hR pu.1 pv.1, hQ.2 pu.2 pv.2]
        ring
      simp_rw [hin, List.sum_map_add, hpullL]
      rfl
    rw [congrArg List.sum (List.map_congr_left fun pu _ ↦ hterm pu),
      List.sum_map_add, hpullR, hpullR]
    change (P * Q) u * (P * R * Q) v + (P * R * Q) u * (P * Q) v = 0
    rw [hPQ, one_apply u, one_apply v, ite_eq_right hu, ite_eq_right hv, zero_mul, mul_zero,
      add_zero]

/-- Conjugating an alternal mould `R` by `expMould L` (for alternal `L`) preserves alternality. -/
theorem IsAlternal.conj_expMould {L R : Mould α} (hL : IsAlternal L) (hR : IsAlternal R) :
    IsAlternal (expMould L * R * expMould (-L)) :=
  hR.conj_of_symmetral (IsSymmetral.expMould_of_isAlternal hL)
    (IsSymmetral.expMould_of_isAlternal hL.neg) (expMould_mul_neg hL.1)

end Symmetry

end Mould

end Papers.arxiv_2601_05382
