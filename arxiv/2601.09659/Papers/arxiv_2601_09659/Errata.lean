module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Source Discrepancy Counterexamples for Corollary 2

This module formally refutes Corollary 2 (`\label{KLATB}`, `paper.tex:178-184`, Section 2.1,
and its proof in Section 4.1) of Miguel de Carvalho, *On the Kolmogorov Superposition Theorem and
Regular Means* (`arXiv:2601.09659`).

Corollary 2 claims that every symmetric continuous function `f : A → ℝ` on a compact domain
(intended as `A ⊂ ℝ^n`, printed as `A ⊂ ℝ`) admits a single-outer-function superposition
representation `f(x) = l(λ ∑ᵢ g(xᵢ))` with continuous `l, g`, increasing `g`, and `0 ≤ λ`,
`λ n ≤ 1`. Here `ClaimedSymmetricSuperposition` formalizes "increasing" as monotone nondecreasing
(`Monotone g`, matching Lorentz 1996's convention), while `ClaimedStrictSymmetricSuperposition`
formalizes the stronger `StrictMono g` variant. On the nonempty, compact, permutation-symmetric
unit square `A = [0, 1]^2`, symmetric continuous functions such as `f(x₀, x₁) = (x₀ - x₁)^2` and
`f(x₀, x₁) = x₀ x₁` admit neither representation (indeed, the refutation proofs only require
continuity of `g` and do not even use `Monotone g` or the bounds on `λ`), whereas the standing
hypotheses of Corollary 2 are non-vacuous as witnessed by `f(x₀, x₁) = x₀ + x₁`.

## Main declarations

* `Papers.arxiv_2601_09659.ClaimedSymmetricSuperposition`: the representation asserted in
  Corollary 2 with `Monotone g`.
* `Papers.arxiv_2601_09659.ClaimedStrictSymmetricSuperposition`: the strict-monotonicity variant
  with `StrictMono g`.
* `Papers.arxiv_2601_09659.not_claimedSymmetricSuperposition_sub_sq`,
  `Papers.arxiv_2601_09659.not_claimedStrictSymmetricSuperposition_sub_sq`: explicit disproofs
  on `[0, 1]^2` for the symmetric polynomial `f(x₀, x₁) = (x₀ - x₁)^2`.
* `Papers.arxiv_2601_09659.not_claimedSymmetricSuperposition_mul`,
  `Papers.arxiv_2601_09659.not_claimedStrictSymmetricSuperposition_mul`: explicit disproofs on
  `[0, 1]^2` for the symmetric product `f(x₀, x₁) = x₀ x₁`.
* `Papers.arxiv_2601_09659.not_forall_symmetric_continuous_claimedSymmetricSuperposition`:
  existential refutation showing that Corollary 2 fails for `n = 2` on the nonempty, compact,
  permutation-symmetric domain `[0, 1]^2`.
* `Papers.arxiv_2601_09659.exists_symmetric_continuous_claimedSymmetricSuperposition_witness`:
  standing-hypothesis non-vacuity witness showing `f(x₀, x₁) = x₀ + x₁` on `[0, 1]^2` satisfies
  all hypotheses and both `ClaimedSymmetricSuperposition` and
  `ClaimedStrictSymmetricSuperposition`.

## Source correspondence

* Section 2.1, Corollary 2 (`\label{KLATB}`, `paper.tex:178-184`) and Section 4.1 (`\label{fin}`,
  `paper.tex:442-466`): `ClaimedSymmetricSuperposition`, `ClaimedStrictSymmetricSuperposition`,
  `not_claimedSymmetricSuperposition_sub_sq`, `not_claimedSymmetricSuperposition_mul`,
  `not_forall_symmetric_continuous_claimedSymmetricSuperposition`.

## Formalization notes

Documents and formally refutes Corollary 2 (`\label{KLATB}`, `paper.tex:178-184`, and its proof
in Section 4.1); see `Papers/arxiv_2601_09659/README.md` (`## Formalization Notes` and
`## Refuted Key Results`).
-/

public section

namespace Papers.arxiv_2601_09659

open Finset Set

/-- The single-outer-function symmetric superposition representation asserted in Corollary 2
(`\label{KLATB}`, Equation `\label{KLATB2}`): `f(x) = l(λ ∑ᵢ g(xᵢ))` on `A ⊆ ℝ^n` with
continuous `l, g`, monotone nondecreasing ("increasing") `g`, and `0 ≤ λ`, `λ n ≤ 1`. -/
def ClaimedSymmetricSuperposition
    (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (l g : ℝ → ℝ) (lam : ℝ),
    Continuous l ∧ Continuous g ∧ Monotone g ∧ 0 ≤ lam ∧ lam * (n : ℝ) ≤ 1 ∧
      ∀ x ∈ A, f x = l (lam * ∑ i : Fin n, g (x i))

theorem claimedSymmetricSuperposition_iff (n : ℕ) (A : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    ClaimedSymmetricSuperposition n A f ↔
      ∃ (l g : ℝ → ℝ) (lam : ℝ),
        Continuous l ∧ Continuous g ∧ Monotone g ∧ 0 ≤ lam ∧ lam * (n : ℝ) ≤ 1 ∧
          ∀ x ∈ A, f x = l (lam * ∑ i : Fin n, g (x i)) :=
  Iff.rfl

/-- Strict-monotonicity variant of `ClaimedSymmetricSuperposition` with `StrictMono g`. -/
def ClaimedStrictSymmetricSuperposition
    (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (l g : ℝ → ℝ) (lam : ℝ),
    Continuous l ∧ Continuous g ∧ StrictMono g ∧ 0 ≤ lam ∧ lam * (n : ℝ) ≤ 1 ∧
      ∀ x ∈ A, f x = l (lam * ∑ i : Fin n, g (x i))

theorem claimedStrictSymmetricSuperposition_iff (n : ℕ) (A : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    ClaimedStrictSymmetricSuperposition n A f ↔
      ∃ (l g : ℝ → ℝ) (lam : ℝ),
        Continuous l ∧ Continuous g ∧ StrictMono g ∧ 0 ≤ lam ∧ lam * (n : ℝ) ≤ 1 ∧
          ∀ x ∈ A, f x = l (lam * ∑ i : Fin n, g (x i)) :=
  Iff.rfl

/-- Any strict-monotonicity representation satisfies the monotone representation
`ClaimedSymmetricSuperposition`. -/
theorem ClaimedStrictSymmetricSuperposition.to_claimedSymmetricSuperposition
    {n : ℕ} {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : ClaimedStrictSymmetricSuperposition n A f) :
    ClaimedSymmetricSuperposition n A f := by
  rcases h with ⟨l, g, lam, hl, hg, hg_mono, hlam0, hlamn, hrep⟩
  exact ⟨l, g, lam, hl, hg, hg_mono.monotone, hlam0, hlamn, hrep⟩

/-- The compact unit square `[0, 1]^2` in `Fin 2 → ℝ`. -/
def unitSquare : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

@[simp]
theorem mem_unitSquare_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquare ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitSquare, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem nonempty_unitSquare : unitSquare.Nonempty :=
  ⟨fun _ ↦ 0, mem_unitSquare_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

theorem perm_mem_unitSquare (σ : Equiv.Perm (Fin 2)) {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) :
    x ∘ σ ∈ unitSquare :=
  mem_unitSquare_iff.mpr fun i ↦ mem_unitSquare_iff.mp hx (σ i)

/-- Every continuous function `g : ℝ → ℝ` admits a midpoint `c ∈ [0, 1]` whose doubled value
equals `g 0 + g 1`, by the Intermediate Value Theorem. -/
private lemma exists_midpoint_image_eq {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, g c + g c = g 0 + g 1 := by
  let m : ℝ := (g 0 + g 1) / 2
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hg.continuousOn
  rcases le_total (g 0) (g 1) with hle | hge
  · have hm : m ∈ Set.Icc (g 0) (g 1) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc zero_le_one hcont hm
    exact ⟨c, hc, by dsimp [m] at hgc; linarith⟩
  · have hm : m ∈ Set.Icc (g 1) (g 0) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' zero_le_one hcont hm
    exact ⟨c, hc, by dsimp [m] at hgc; linarith⟩

/-- Any function on `[0, 1]^2` of the form `x ↦ l(λ(g(x₀) + g(x₁)))` with continuous `g` must
agree at `(c, c)` and `(0, 1)` for some `c ∈ [0, 1]`. -/
private lemma eq_diag_of_single_sum_rep {l g : ℝ → ℝ} {lam : ℝ}
    {F : (Fin 2 → ℝ) → ℝ} (hg : Continuous g)
    (hrep : ∀ x ∈ unitSquare, F x = l (lam * ∑ i : Fin 2, g (x i))) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, F ![c, c] = F ![0, 1] := by
  obtain ⟨c, hc, hgc⟩ := exists_midpoint_image_eq hg
  have hcc_mem : (![c, c] : Fin 2 → ℝ) ∈ unitSquare := by
    intro i _
    fin_cases i <;> exact hc
  have h01_mem : (![0, 1] : Fin 2 → ℝ) ∈ unitSquare := by
    intro i _
    fin_cases i
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨c, hc, ?_⟩
  rw [hrep ![c, c] hcc_mem, hrep ![0, 1] h01_mem]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hgc]

/-- **Counterexample 1 to Corollary 2**: the symmetric polynomial
`f(x₀, x₁) = (x₀ - x₁)^2` on `[0, 1]^2` does not admit a representation `l(λ(g(x₀) + g(x₁)))`
(the proof does not even use `Monotone g` or the bounds on `λ`). -/
theorem not_claimedSymmetricSuperposition_sub_sq :
    ¬ ClaimedSymmetricSuperposition 2 unitSquare (fun x : Fin 2 → ℝ ↦ (x 0 - x 1) ^ 2) := by
  rintro ⟨l, g, lam, _, hg, _, _, _, hrep⟩
  obtain ⟨c, _, heq⟩ := eq_diag_of_single_sum_rep hg hrep
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_sub] at heq
  norm_num at heq

/-- **Counterexample 1 (strict-monotonicity variant)**: the symmetric polynomial
`f(x₀, x₁) = (x₀ - x₁)^2` on `[0, 1]^2` does not admit a representation `l(λ(g(x₀) + g(x₁)))`
with strictly increasing `g`. -/
theorem not_claimedStrictSymmetricSuperposition_sub_sq :
    ¬ ClaimedStrictSymmetricSuperposition 2 unitSquare
      (fun x : Fin 2 → ℝ ↦ (x 0 - x 1) ^ 2) :=
  fun h ↦ not_claimedSymmetricSuperposition_sub_sq h.to_claimedSymmetricSuperposition

/-- **Counterexample 2 to Corollary 2**: the symmetric product
`f(x₀, x₁) = x₀ * x₁` on `[0, 1]^2` does not admit a representation `l(λ(g(x₀) + g(x₁)))`
(the proof does not even use `Monotone g` or the bounds on `λ`). -/
theorem not_claimedSymmetricSuperposition_mul :
    ¬ ClaimedSymmetricSuperposition 2 unitSquare (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := by
  rintro ⟨l, g, lam, _, hg, _, _, _, hrep⟩
  obtain ⟨c, _, heq⟩ := eq_diag_of_single_sum_rep hg hrep
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul] at heq
  have hc0 : c = 0 := mul_self_eq_zero.mp heq
  have h01_mem : (![0, 1] : Fin 2 → ℝ) ∈ unitSquare := by
    intro i _
    fin_cases i
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h11_mem : (![1, 1] : Fin 2 → ℝ) ∈ unitSquare := by
    intro i _
    fin_cases i <;> exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨d, hd, hgd⟩ := exists_midpoint_image_eq hg
  have hdd_mem : (![d, d] : Fin 2 → ℝ) ∈ unitSquare := by
    intro i _
    fin_cases i <;> exact hd
  have hd_eq : d * d = 0 := by
    have h1 := hrep ![d, d] hdd_mem
    have h2 := hrep ![0, 1] h01_mem
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hgd] at h1 h2
    linarith
  have hd0 : d = 0 := mul_self_eq_zero.mp hd_eq
  rw [hd0] at hgd
  have hg01 : g 0 = g 1 := by linarith
  have h11_eq_01 : (![1, 1] : Fin 2 → ℝ) 0 * (![1, 1] : Fin 2 → ℝ) 1 =
      (![0, 1] : Fin 2 → ℝ) 0 * (![0, 1] : Fin 2 → ℝ) 1 := by
    change (fun x : Fin 2 → ℝ ↦ x 0 * x 1) ![1, 1] =
      (fun x : Fin 2 → ℝ ↦ x 0 * x 1) ![0, 1]
    rw [hrep ![1, 1] h11_mem, hrep ![0, 1] h01_mem]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg01]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h11_eq_01
  norm_num at h11_eq_01

/-- **Counterexample 2 (strict-monotonicity variant)**: the symmetric product
`f(x₀, x₁) = x₀ * x₁` on `[0, 1]^2` does not admit a representation `l(λ(g(x₀) + g(x₁)))`
with strictly increasing `g`. -/
theorem not_claimedStrictSymmetricSuperposition_mul :
    ¬ ClaimedStrictSymmetricSuperposition 2 unitSquare
      (fun x : Fin 2 → ℝ ↦ x 0 * x 1) :=
  fun h ↦ not_claimedSymmetricSuperposition_mul h.to_claimedSymmetricSuperposition

/-- **Refutation of Corollary 2**: there exist `n`, a nonempty, compact,
permutation-symmetric domain `A ⊂ ℝ^n`, and a symmetric continuous function `f : (Fin n → ℝ) → ℝ`
that violates `ClaimedSymmetricSuperposition n A f`. -/
theorem not_forall_symmetric_continuous_claimedSymmetricSuperposition :
    ∃ (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
      IsCompact A ∧ A.Nonempty ∧
        (∀ σ : Equiv.Perm (Fin n), ∀ x ∈ A, x ∘ σ ∈ A) ∧
        Continuous f ∧
        (∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x) ∧
        ¬ ClaimedSymmetricSuperposition n A f := by
  refine ⟨2, unitSquare, fun x : Fin 2 → ℝ ↦ (x 0 - x 1) ^ 2,
    isCompact_unitSquare, nonempty_unitSquare, fun σ _ hx ↦ perm_mem_unitSquare σ hx,
    ?_, ?_, not_claimedSymmetricSuperposition_sub_sq⟩
  · exact ((continuous_apply 0).sub (continuous_apply 1)).pow 2
  · intro σ x
    have hinj : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    match h0 : σ 0, h1 : σ 1 with
    | 0, 0 => exact absurd (h0.trans h1.symm) hinj
    | 0, 1 => simp only [Function.comp_apply, h0, h1]
    | 1, 0 =>
      simp only [Function.comp_apply, h0, h1]
      ring
    | 1, 1 => exact absurd (h0.trans h1.symm) hinj

/-- **Standing-hypothesis non-vacuity witness for Corollary 2**: the compact
unit square `unitSquare = [0, 1]^2` is nonempty and permutation-symmetric, and the symmetric
continuous function `f x := x 0 + x 1` genuinely satisfies `ClaimedSymmetricSuperposition 2
unitSquare f` and `ClaimedStrictSymmetricSuperposition 2 unitSquare f`, confirming that the
hypotheses of Corollary 2 are non-vacuous and that the failure of `(x 0 - x 1)^2` and
`x 0 * x 1` is a genuine mathematical counterexample rather than vacuity. -/
theorem exists_symmetric_continuous_claimedSymmetricSuperposition_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    IsCompact unitSquare ∧ unitSquare.Nonempty ∧
      (∀ σ : Equiv.Perm (Fin 2), ∀ x ∈ unitSquare, x ∘ σ ∈ unitSquare) ∧
      Continuous f ∧
      (∀ σ : Equiv.Perm (Fin 2), ∀ x, f (x ∘ σ) = f x) ∧
      ClaimedSymmetricSuperposition 2 unitSquare f ∧
      ClaimedStrictSymmetricSuperposition 2 unitSquare f := by
  intro f
  have hcont : Continuous f := (continuous_apply 0).add (continuous_apply 1)
  have hsymm : ∀ σ : Equiv.Perm (Fin 2), ∀ x, f (x ∘ σ) = f x := by
    intro σ x
    dsimp [f]
    have heq := Equiv.sum_comp σ x
    simp only [Fin.sum_univ_two] at heq
    exact heq
  have hstrict : ClaimedStrictSymmetricSuperposition 2 unitSquare f := by
    refine ⟨fun y ↦ 2 * y, id, (2 : ℝ)⁻¹, continuous_const.mul continuous_id,
      continuous_id, strictMono_id, by norm_num, by norm_num, fun x _ ↦ ?_⟩
    dsimp [f]
    simp only [Fin.sum_univ_two]
    ring
  exact ⟨isCompact_unitSquare, nonempty_unitSquare, fun σ _ hx ↦ perm_mem_unitSquare σ hx,
    hcont, hsymm, hstrict.to_claimedSymmetricSuperposition, hstrict⟩

end Papers.arxiv_2601_09659
