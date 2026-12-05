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

public import Papers.arxiv_2601_09659.RegularMeans

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Bisymmetric Binary Means and Dyadic Grid Construction

This module develops the bisymmetric binary-mean machinery used in Section 4.2 of Miguel de
Carvalho, *On the Kolmogorov Superposition Theorem and Regular Means* (`arXiv:2601.09659`) to
prove Kolmogorov's 1930 characterization theorem (Corollary 3) directly from
axioms A1–A4 without invoking the false intermediate Corollary 2:

* **Bisymmetric binary mean `binMean M x y = M 2 ![x, y]`**: idempotence (`binMean_self`),
  symmetry (`binMean_comm`), strict coordinatewise monotonicity (`binMean_strictMono_left`,
  `binMean_strictMono_right`), interval invariance (`binMean_mem`), mediality/bisymmetry
  `(x ⊕ y) ⊕ (u ⊕ v) = (x ⊕ u) ⊕ (y ⊕ v)` derived from A2 and A4 (`binMean_medial`), and joint
  continuity (`binMean_continuousOn`).

The dyadic-grid construction and global continuous strictly monotone generator gluing for
Corollary 3 are performed via `MeasureTheory.wqmGlobalMidGen`
(`PaperLib.Analysis.QuasiArithmeticMean.WeightedMidpoint`) in
`Papers.arxiv_2601_09659.RegularMeanCharacterization`.
-/

public section

namespace Papers.arxiv_2601_09659

open Filter Finset Set
open scoped Topology

/-! ### 1. Bisymmetric Binary Mean Induced by Axioms A1–A4 -/

/-- Binary mean operation `x ⊕ y := M 2 ![x, y]`. -/
@[expose] def binMean (M : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x y : ℝ) : ℝ :=
  M 2 ![x, y]

theorem binMean_def (M : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (x y : ℝ) :
    binMean M x y = M 2 ![x, y] :=
  rfl

theorem binMean_self {Ω : Set ℝ} {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) {x : ℝ} (hx : x ∈ Ω) :
    binMean M x x = x := by
  dsimp [binMean]
  have hconst : (![x, x] : Fin 2 → ℝ) = fun _ ↦ x := by
    ext i
    fin_cases i <;> rfl
  rw [hconst, hM.idempotent (by omega) hx]

theorem binMean_comm {Ω : Set ℝ} {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) {x y : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    binMean M x y = binMean M y x := by
  dsimp [binMean]
  have hyx : (![y, x] : Fin 2 → ℝ) ∈ tupleDomain Ω 2 :=
    mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have hcomp : ((![y, x] : Fin 2 → ℝ) ∘ Equiv.swap 0 1) = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hM.symmetric 2 (Equiv.swap 0 1) hyx

theorem binMean_strictMono_left {Ω : Set ℝ} {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) {x₁ x₂ y : ℝ} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hy : y ∈ Ω)
    (hlt : x₁ < x₂) :
    binMean M x₁ y < binMean M x₂ y := by
  dsimp [binMean]
  refine hM.strictMono_coord 2
    (mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption)
    (mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption) ?_ ⟨0, hlt⟩
  intro i
  fin_cases i
  · exact hlt.le
  · exact le_rfl

theorem binMean_strictMono_right {Ω : Set ℝ} {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) {x y₁ y₂ : ℝ} (hx : x ∈ Ω) (hy₁ : y₁ ∈ Ω) (hy₂ : y₂ ∈ Ω)
    (hlt : y₁ < y₂) :
    binMean M x y₁ < binMean M x y₂ := by
  rw [binMean_comm hM hx hy₁, binMean_comm hM hx hy₂]
  exact binMean_strictMono_left hM hy₁ hy₂ hx hlt

theorem binMean_mem {Ω : Set ℝ} (hΩ : Ω.OrdConnected) {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) {x y : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    binMean M x y ∈ Ω := by
  rcases le_total x y with hle | hge
  · have hlo : x ≤ binMean M x y := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [binMean_self hM hx]
      · conv_lhs => rw [← binMean_self hM hx]
        exact (binMean_strictMono_right hM hx hx hy hlt).le
    have hhi : binMean M x y ≤ y := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [binMean_self hM hy]
      · conv_rhs => rw [← binMean_self hM hy]
        exact (binMean_strictMono_left hM hx hy hy hlt).le
    exact hΩ.out hx hy ⟨hlo, hhi⟩
  · have hlo : y ≤ binMean M x y := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rw [binMean_self hM hy]
      · conv_lhs => rw [← binMean_self hM hy]
        exact (binMean_strictMono_left hM hy hx hy hlt).le
    have hhi : binMean M x y ≤ x := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rw [binMean_self hM hx]
      · conv_rhs => rw [← binMean_self hM hx]
        exact (binMean_strictMono_right hM hx hy hx hlt).le
    exact hΩ.out hy hx ⟨hlo, hhi⟩

private lemma quadMean_eq_binMean {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {p q : ℝ} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    M 4 ![p, p, q, q] = binMean M p q := by
  set w := binMean M p q
  have hw : w ∈ Ω := binMean_mem hΩ hM hp hq
  have hpqpq : (![p, q, p, q] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
    mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have h1 : M 4 ![p, p, q, q] = M 4 ![p, q, p, q] := by
    have hcomp : ((![p, q, p, q] : Fin 4 → ℝ) ∘ Equiv.swap 1 2) = ![p, p, q, q] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact hM.symmetric 4 (Equiv.swap 1 2) hpqpq
  have h2 : M 4 ![w, w, p, q] = M 4 ![p, q, p, q] := by
    have htake : takePrefix (by omega : 2 ≤ 4) (![p, q, p, q] : Fin 4 → ℝ) = ![p, q] := by
      ext j; simp only [takePrefix_apply]; fin_cases j <;> rfl
    have hrep : replacePrefix 2 w (![p, q, p, q] : Fin 4 → ℝ) = ![w, w, p, q] := by
      ext i; simp only [replacePrefix_apply]; fin_cases i <;> rfl
    have hassoc := hM.associative (n := 4) (n₀ := 2) (by omega) (by omega) hpqpq
    rw [htake] at hassoc
    change M 4 (replacePrefix 2 w ![p, q, p, q]) = M 4 ![p, q, p, q] at hassoc
    rwa [hrep] at hassoc
  have hpqww : (![p, q, w, w] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
    mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have h3 : M 4 ![p, q, w, w] = M 4 ![w, w, p, q] := by
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hcomp : ((![w, w, p, q] : Fin 4 → ℝ) ∘ τ) = ![p, q, w, w] := by
      ext i; fin_cases i <;> rfl
    have hwwpq : (![w, w, p, q] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
      mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
    rw [← hcomp]
    exact hM.symmetric 4 τ hwwpq
  have h4 : M 4 ![w, w, w, w] = M 4 ![p, q, w, w] := by
    have htake : takePrefix (by omega : 2 ≤ 4) (![p, q, w, w] : Fin 4 → ℝ) = ![p, q] := by
      ext j; simp only [takePrefix_apply]; fin_cases j <;> rfl
    have hrep : replacePrefix 2 w (![p, q, w, w] : Fin 4 → ℝ) = ![w, w, w, w] := by
      ext i; simp only [replacePrefix_apply]; fin_cases i <;> rfl
    have hassoc := hM.associative (n := 4) (n₀ := 2) (by omega) (by omega) hpqww
    rw [htake] at hassoc
    change M 4 (replacePrefix 2 w ![p, q, w, w]) = M 4 ![p, q, w, w] at hassoc
    rwa [hrep] at hassoc
  have h5 : M 4 ![w, w, w, w] = w := by
    have hconst : (![w, w, w, w] : Fin 4 → ℝ) = fun _ ↦ w := by
      ext i; fin_cases i <;> rfl
    rw [hconst, hM.idempotent (by omega) hw]
  rw [h1, ← h2, ← h3, ← h4, h5]

private lemma quadMean_eq_binMean_binMean {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {x y u v : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω) :
    M 4 ![x, y, u, v] = binMean M (binMean M x y) (binMean M u v) := by
  set p := binMean M x y
  set q := binMean M u v
  have hp : p ∈ Ω := binMean_mem hΩ hM hx hy
  have hq : q ∈ Ω := binMean_mem hΩ hM hu hv
  have hxyuv : (![x, y, u, v] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
    mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have h1 : M 4 ![p, p, u, v] = M 4 ![x, y, u, v] := by
    have htake : takePrefix (by omega : 2 ≤ 4) (![x, y, u, v] : Fin 4 → ℝ) = ![x, y] := by
      ext j; simp only [takePrefix_apply]; fin_cases j <;> rfl
    have hrep : replacePrefix 2 p (![x, y, u, v] : Fin 4 → ℝ) = ![p, p, u, v] := by
      ext i; simp only [replacePrefix_apply]; fin_cases i <;> rfl
    have hassoc := hM.associative (n := 4) (n₀ := 2) (by omega) (by omega) hxyuv
    rw [htake] at hassoc
    change M 4 (replacePrefix 2 p ![x, y, u, v]) = M 4 ![x, y, u, v] at hassoc
    rwa [hrep] at hassoc
  have huvpp : (![u, v, p, p] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
    mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have h2 : M 4 ![u, v, p, p] = M 4 ![p, p, u, v] := by
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hcomp : ((![p, p, u, v] : Fin 4 → ℝ) ∘ τ) = ![u, v, p, p] := by
      ext i; fin_cases i <;> rfl
    have hppuv : (![p, p, u, v] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
      mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
    rw [← hcomp]
    exact hM.symmetric 4 τ hppuv
  have h3 : M 4 ![q, q, p, p] = M 4 ![u, v, p, p] := by
    have htake : takePrefix (by omega : 2 ≤ 4) (![u, v, p, p] : Fin 4 → ℝ) = ![u, v] := by
      ext j; simp only [takePrefix_apply]; fin_cases j <;> rfl
    have hrep : replacePrefix 2 q (![u, v, p, p] : Fin 4 → ℝ) = ![q, q, p, p] := by
      ext i; simp only [replacePrefix_apply]; fin_cases i <;> rfl
    have hassoc := hM.associative (n := 4) (n₀ := 2) (by omega) (by omega) huvpp
    rw [htake] at hassoc
    change M 4 (replacePrefix 2 q ![u, v, p, p]) = M 4 ![u, v, p, p] at hassoc
    rwa [hrep] at hassoc
  rw [← h1, ← h2, ← h3, quadMean_eq_binMean hΩ hM hq hp, binMean_comm hM hq hp]

/-- Bisymmetry (mediality) of the binary mean `x ⊕ y = M 2 ![x, y]` induced by A2 and A4. -/
theorem binMean_medial {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {x y u v : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω) :
    binMean M (binMean M x y) (binMean M u v) =
      binMean M (binMean M x u) (binMean M y v) := by
  rw [← quadMean_eq_binMean_binMean hΩ hM hx hy hu hv,
    ← quadMean_eq_binMean_binMean hΩ hM hx hu hy hv]
  have hxuyv : (![x, u, y, v] : Fin 4 → ℝ) ∈ tupleDomain Ω 4 :=
    mem_tupleDomain_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have hcomp : ((![x, u, y, v] : Fin 4 → ℝ) ∘ Equiv.swap 1 2) = ![x, y, u, v] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hM.symmetric 4 (Equiv.swap 1 2) hxuyv

/-- Continuity of `binMean M` on `Ω ×ˢ Ω`. -/
theorem binMean_continuousOn {Ω : Set ℝ} {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ binMean M p.1 p.2) (Ω ×ˢ Ω) := by
  refine (hM.continuousOn 2).comp ?_ ?_
  · refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact continuous_fst.continuousOn
    · exact continuous_snd.continuousOn
  · intro p hp
    refine mem_tupleDomain_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hp.1
    · exact hp.2

end Papers.arxiv_2601_09659
