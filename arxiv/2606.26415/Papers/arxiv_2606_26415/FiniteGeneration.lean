module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony A. Ruffa and Bourama Toni,
   "A Finitely Generated Module Representation of the Bickley-Naylor Functions",
   arXiv:2606.26415v1, https://arxiv.org/abs/2606.26415v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26415.LinearSystem
public import Papers.arxiv_2606_26415.PosRealModule

/-!
# Finite Generation of the Bickley–Naylor Family over `ℝ[X]`

Algebraic characterization of the infinite family of Bickley–Naylor functions `{Ki_n : n ∈ ℕ}` on
`(0, ∞)` inside the four-generator `ℝ[X]`-submodule `M = Span_{ℝ[X]}({1, K_0, K_1, A})` of
`PosRealFunModule`, constructive recursive polynomial coefficient sequences
`(C_n, R_n, P_n, Q_n) ∈ ℝ[X]^4` for all `n : ℕ`, verification against the closed-form polynomials
at `n = 3` and `n = 4`, and strict inclusion `{Ki_n} ⊂ Span_{ℝ[X]}({Ki_n}) < M` in Sections 2–4 of
Anthony A. Ruffa and Bourama Toni, *A Finitely Generated Module Representation of the
Bickley-Naylor Functions* (`arXiv:2606.26415v1`, `sn-article.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2606_26415`.

* `genBesselStruveA`, `besselStruveModule`, `fg_besselStruveModule`,
  `exists_finset_card_le_four_span_eq_besselStruveModule`, `mem_besselStruveModule_iff`,
  `mem_besselStruveModule_iff_eval`: the fourth generator `A = K_0 L_{-1} + K_1 L_0` in
  `PosRealFunModule`, the finitely generated four-generator `ℝ[X]`-submodule
  `besselStruveModule = Span_{ℝ[X]}({1, K_0, K_1, A})`, and its four-polynomial coordinate
  characterizations.
* `bickleyNaylorElem_one_eq`, `bickleyNaylorElem_one_mem_span_one_A`,
  `bickleyNaylorElem_two_eq`, `bickleyNaylorElem_three_eq`,
  `bickleyNaylorElem_four_eq`, `bickleyNaylorElem_mem_of_mem_one_to_four`: explicit
  `ℝ[X]`-module decompositions and membership of `Ki_1, Ki_2, Ki_3, Ki_4`.
* `bickleyNaylorElem_mem_besselStruveModule`,
  `range_bickleyNaylorElem_subset_besselStruveModule`,
  `span_range_bickleyNaylorElem_le_besselStruveModule`: the Finite-Generation Theorem showing
  that every `Ki_n` (`n : ℕ`) and its `ℝ[X]`-span lie inside `besselStruveModule`.
* `bickleyPolyTuple`, `bickleyCoeffC`, `bickleyCoeffR`, `bickleyCoeffP`,
  `bickleyCoeffQ`, `bickleyNaylorElem_eq_bickleyCoeffs`,
  `bickleyNaylor_eq_eval_bickleyCoeffs`, `bickleyCoeffC_three`,
  `bickleyCoeffR_three`, `bickleyCoeffP_three`, `bickleyCoeffQ_three`,
  `bickleyCoeffC_four`, `bickleyCoeffR_four`, `bickleyCoeffP_four`,
  `bickleyCoeffQ_four`: constructive recursive polynomial coefficients expressing every
  `Ki_n(x)` in `{1, K_0, K_1, A}` and exact agreement with the closed-form polynomials at orders
  `3` and `4`.
* `range_bickleyNaylorElem_ne_besselStruveModule`,
  `range_bickleyNaylorElem_ssubset_besselStruveModule`,
  `span_range_bickleyNaylorElem_ne_besselStruveModule`,
  `span_range_bickleyNaylorElem_lt_besselStruveModule`: strict inclusion of both
  `{Ki_n : n ∈ ℕ}` and `Span_{ℝ[X]}({Ki_n : n ∈ ℕ})` inside `besselStruveModule`.

## Source correspondence

* `sn-article.tex` (`arXiv:2606.26415v1`):
  - Section 1, Remark 1 (`line 141`, `Ki_1 ∈ Span_{ℝ[x]}({1, A})`):
    `bickleyNaylorElem_one_eq`, `bickleyNaylorElem_one_mem_span_one_A`.
  - Section 2, Eq. (17) (`lines 320–334`, four-generator `ℝ[x]`-module `M` and membership of
    `Ki_{1,2,3,4}`): `genBesselStruveA`, `besselStruveModule`,
    `fg_besselStruveModule`, `exists_finset_card_le_four_span_eq_besselStruveModule`,
    `mem_besselStruveModule_iff`, `mem_besselStruveModule_iff_eval`,
    `bickleyNaylorElem_two_eq`, `bickleyNaylorElem_three_eq`,
    `bickleyNaylorElem_four_eq`, `bickleyNaylorElem_mem_of_mem_one_to_four`.
  - Section 2, Theorem 2 [Finite-Generation Theorem] (`lines 338–352`, Eq. (18)):
    `bickleyNaylorElem_mem_besselStruveModule`,
    `range_bickleyNaylorElem_subset_besselStruveModule`,
    `span_range_bickleyNaylorElem_le_besselStruveModule`.
  - Section 2 (`lines 354–355`, strict inclusion remark):
    `range_bickleyNaylorElem_ne_besselStruveModule`,
    `range_bickleyNaylorElem_ssubset_besselStruveModule`,
    `span_range_bickleyNaylorElem_ne_besselStruveModule`,
    `span_range_bickleyNaylorElem_lt_besselStruveModule`.
  - Section 3–4 (`lines 359–374`, polynomial-arithmetic evaluation of `Ki_n` via
    `{1, K_0, K_1, A}`):
    `bickleyPolyTuple`, `bickleyCoeffC`, `bickleyCoeffR`, `bickleyCoeffP`,
    `bickleyCoeffQ`, `bickleyNaylorElem_eq_bickleyCoeffs`,
    `bickleyNaylor_eq_eval_bickleyCoeffs`, `bickleyCoeffC_three`,
    `bickleyCoeffR_three`, `bickleyCoeffP_three`, `bickleyCoeffQ_three`,
    `bickleyCoeffC_four`, `bickleyCoeffR_four`, `bickleyCoeffP_four`,
    `bickleyCoeffQ_four`.
-/

public section

noncomputable section

open Polynomial Set Real

namespace Papers.arxiv_2606_26415

/-! ### Fourth generator `A` and the four-generator `ℝ[X]`-submodule `besselStruveModule` -/

/-- The combined modified Bessel–Struve function `A(x) = K_0(x) L_{-1}(x) + K_1(x) L_0(x)` on
`(0, ∞)` as an element of `PosRealFunModule`. -/
def genBesselStruveA : PosRealFunModule := toPosRealFunModule besselStruveA

/-- Unfolds `genBesselStruveA` to `toPosRealFunModule besselStruveA`. -/
theorem genBesselStruveA_def : genBesselStruveA = toPosRealFunModule besselStruveA := by rfl

/-- Evaluation of `genBesselStruveA` at `x ∈ (0, ∞)` equals `besselStruveA x`. -/
@[simp, grind =]
theorem evalPosReal_genBesselStruveA (x : Ioi (0 : ℝ)) :
    evalPosReal genBesselStruveA x = besselStruveA x := by
  rw [genBesselStruveA_def, evalPosReal_toPosRealFunModule]

/-- The four-generator `ℝ[X]`-submodule `Span_{ℝ[X]}({1, K_0, K_1, A})` of `PosRealFunModule`. -/
def besselStruveModule : Submodule ℝ[X] PosRealFunModule :=
  Submodule.span ℝ[X] {genOne, genBesselK0, genBesselK1, genBesselStruveA}

/-- Unfolds `besselStruveModule` to `Submodule.span ℝ[X]`. -/
theorem besselStruveModule_def :
    besselStruveModule =
      Submodule.span ℝ[X] {genOne, genBesselK0, genBesselK1, genBesselStruveA} := by
  rfl

/-- Membership `1 ∈ besselStruveModule`. -/
theorem genOne_mem_besselStruveModule : genOne ∈ besselStruveModule := by
  rw [besselStruveModule_def]
  exact Submodule.subset_span (by simp)

/-- Membership `K_0 ∈ besselStruveModule`. -/
theorem genBesselK0_mem_besselStruveModule : genBesselK0 ∈ besselStruveModule := by
  rw [besselStruveModule_def]
  exact Submodule.subset_span (by simp)

/-- Membership `K_1 ∈ besselStruveModule`. -/
theorem genBesselK1_mem_besselStruveModule : genBesselK1 ∈ besselStruveModule := by
  rw [besselStruveModule_def]
  exact Submodule.subset_span (by simp)

/-- Membership `A ∈ besselStruveModule`. -/
theorem genBesselStruveA_mem_besselStruveModule : genBesselStruveA ∈ besselStruveModule := by
  rw [besselStruveModule_def]
  exact Submodule.subset_span (by simp)

/-- `besselStruveModule` is spanned over `ℝ[X]` by a `Finset` of cardinality at most `4`. -/
theorem exists_finset_card_le_four_span_eq_besselStruveModule :
    ∃ S : Finset PosRealFunModule,
      S.card ≤ 4 ∧ Submodule.span ℝ[X] (S : Set PosRealFunModule) = besselStruveModule := by
  classical
  refine ⟨{genOne, genBesselK0, genBesselK1, genBesselStruveA}, ?_, ?_⟩
  · calc ({genOne, genBesselK0, genBesselK1, genBesselStruveA} : Finset PosRealFunModule).card
        ≤ ({genBesselK0, genBesselK1, genBesselStruveA} : Finset PosRealFunModule).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({genBesselK1, genBesselStruveA} : Finset PosRealFunModule).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({genBesselStruveA} : Finset PosRealFunModule).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  · rw [besselStruveModule_def]
    simp

/-- `besselStruveModule` is finitely generated as an `ℝ[X]`-module. -/
theorem fg_besselStruveModule : besselStruveModule.FG := by
  obtain ⟨S, _, hS⟩ := exists_finset_card_le_four_span_eq_besselStruveModule
  exact ⟨S, hS⟩

/-- Explicit four-polynomial coordinate characterization of membership in
`besselStruveModule`. -/
theorem mem_besselStruveModule_iff (g : PosRealFunModule) :
    g ∈ besselStruveModule ↔
      ∃ C R P Q : ℝ[X],
        g = C • genOne + R • genBesselK0 + P • genBesselK1 + Q • genBesselStruveA := by
  constructor
  · rw [besselStruveModule_def]
    intro hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨C₁, R₁, P₁, Q₁, rfl⟩ ⟨C₂, R₂, P₂, Q₂, rfl⟩
      refine ⟨C₁ + C₂, R₁ + R₂, P₁ + P₂, Q₁ + Q₂, ?_⟩
      simp only [add_smul]
      abel
    · rintro p _ _ ⟨C₁, R₁, P₁, Q₁, rfl⟩
      exact ⟨p * C₁, p * R₁, p * P₁, p * Q₁, by simp only [mul_smul, smul_add]⟩
  · rintro ⟨C, R, P, Q, rfl⟩
    exact besselStruveModule.add_mem
      (besselStruveModule.add_mem
        (besselStruveModule.add_mem
          (besselStruveModule.smul_mem C genOne_mem_besselStruveModule)
          (besselStruveModule.smul_mem R genBesselK0_mem_besselStruveModule))
        (besselStruveModule.smul_mem P genBesselK1_mem_besselStruveModule))
      (besselStruveModule.smul_mem Q genBesselStruveA_mem_besselStruveModule)

/-- Pointwise evaluation characterization of membership in `besselStruveModule` on
`(0, ∞)`. -/
theorem mem_besselStruveModule_iff_eval (g : PosRealFunModule) :
    g ∈ besselStruveModule ↔
      ∃ C R P Q : ℝ[X], ∀ x : ℝ, (hx : 0 < x) →
        evalPosReal g ⟨x, hx⟩ =
          C.eval x + R.eval x * besselK 0 x + P.eval x * besselK 1 x +
            Q.eval x * besselStruveA x := by
  rw [mem_besselStruveModule_iff]
  refine exists_congr fun C ↦ exists_congr fun R ↦ exists_congr fun P ↦ exists_congr fun Q ↦ ?_
  rw [PosRealFunModule.ext_iff]
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  simp only [evalPosReal_add, evalPosReal_smul_poly, evalPosReal_genOne, evalPosReal_genBesselK0,
    evalPosReal_genBesselK1, evalPosReal_genBesselStruveA, mul_one]

/-! ### Explicit `ℝ[X]` decompositions of `Ki_1`, `Ki_2`, `Ki_3`, and `Ki_4` -/

/-- Decomposition `Ki_1 = C_1 • 1 + P_1 • A` in `PosRealFunModule`. -/
theorem bickleyNaylorElem_one_eq :
    bickleyNaylorElem 1 = bickleyPolyC1 • genOne + bickleyPolyP1 • genBesselStruveA := by
  ext x hx
  simp only [evalPosReal_bickleyNaylorElem, evalPosReal_add, evalPosReal_smul_poly,
    evalPosReal_genOne, evalPosReal_genBesselStruveA, mul_one]
  exact bickleyNaylor_one_eq_poly hx

/-- First-order membership `Ki_1 ∈ Span_{ℝ[X]}({1, A})`. -/
theorem bickleyNaylorElem_one_mem_span_one_A :
    bickleyNaylorElem 1 ∈ Submodule.span ℝ[X] {genOne, genBesselStruveA} := by
  rw [bickleyNaylorElem_one_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Decomposition `Ki_2 = P_2 • K_1 + Q_2 • A + C_2 • 1` in `PosRealFunModule`. -/
theorem bickleyNaylorElem_two_eq :
    bickleyNaylorElem 2 =
      bickleyPolyP2 • genBesselK1 + bickleyPolyQ2 • genBesselStruveA + bickleyPolyC2 • genOne := by
  ext x hx
  simp only [evalPosReal_bickleyNaylorElem, evalPosReal_add, evalPosReal_smul_poly,
    evalPosReal_genBesselK1, evalPosReal_genBesselStruveA, evalPosReal_genOne, mul_one]
  exact bickleyNaylor_two_eq_poly hx

/-- Decomposition `Ki_3 = P_3 • K_1 + R_3 • K_0 + Q_3 • A + C_3 • 1` in `PosRealFunModule`. -/
theorem bickleyNaylorElem_three_eq :
    bickleyNaylorElem 3 =
      bickleyPolyP3 • genBesselK1 + bickleyPolyR3 • genBesselK0 +
        bickleyPolyQ3 • genBesselStruveA + bickleyPolyC3 • genOne := by
  ext x hx
  simp only [evalPosReal_bickleyNaylorElem, evalPosReal_add, evalPosReal_smul_poly,
    evalPosReal_genBesselK1, evalPosReal_genBesselK0, evalPosReal_genBesselStruveA,
    evalPosReal_genOne, mul_one]
  exact bickleyNaylor_three_eq_poly hx

/-- Decomposition `Ki_4 = P_4 • K_1 + R_4 • K_0 + Q_4 • A + C_4 • 1` in `PosRealFunModule`. -/
theorem bickleyNaylorElem_four_eq :
    bickleyNaylorElem 4 =
      bickleyPolyP4 • genBesselK1 + bickleyPolyR4 • genBesselK0 +
        bickleyPolyQ4 • genBesselStruveA + bickleyPolyC4 • genOne := by
  ext x hx
  simp only [evalPosReal_bickleyNaylorElem, evalPosReal_add, evalPosReal_smul_poly,
    evalPosReal_genBesselK1, evalPosReal_genBesselK0, evalPosReal_genBesselStruveA,
    evalPosReal_genOne, mul_one]
  exact bickleyNaylor_four_eq_poly hx

/-- Membership `Ki_n ∈ besselStruveModule` for `n ∈ {1, 2, 3, 4}`. -/
theorem bickleyNaylorElem_mem_of_mem_one_to_four {n : ℕ} (hn : n ∈ ({1, 2, 3, 4} : Set ℕ)) :
    bickleyNaylorElem n ∈ besselStruveModule := by
  rcases hn with rfl | rfl | rfl | rfl
  · rw [mem_besselStruveModule_iff, bickleyNaylorElem_one_eq]
    exact ⟨bickleyPolyC1, 0, 0, bickleyPolyP1, by simp⟩
  · rw [mem_besselStruveModule_iff, bickleyNaylorElem_two_eq]
    exact ⟨bickleyPolyC2, 0, bickleyPolyP2, bickleyPolyQ2, by simp only [zero_smul, add_zero]; abel⟩
  · rw [mem_besselStruveModule_iff, bickleyNaylorElem_three_eq]
    exact ⟨bickleyPolyC3, bickleyPolyR3, bickleyPolyP3, bickleyPolyQ3, by abel⟩
  · rw [mem_besselStruveModule_iff, bickleyNaylorElem_four_eq]
    exact ⟨bickleyPolyC4, bickleyPolyR4, bickleyPolyP4, bickleyPolyQ4, by abel⟩

/-! ### Finite-Generation Theorem for all `n : ℕ` -/

/-- **Finite-Generation Theorem (elementwise form)**: for every `n : ℕ`,
`Ki_n ∈ Span_{ℝ[X]}({1, K_0, K_1, A})`. -/
theorem bickleyNaylorElem_mem_besselStruveModule (n : ℕ) :
    bickleyNaylorElem n ∈ besselStruveModule := by
  refine bickleyNaylorElem_mem_of_base besselStruveModule ?_
    (bickleyNaylorElem_mem_of_mem_one_to_four (by simp))
    (bickleyNaylorElem_mem_of_mem_one_to_four (by simp)) n
  rw [bickleyNaylorElem_zero]
  exact genBesselK0_mem_besselStruveModule

/-- **Finite-Generation Theorem (set-inclusion form)**:
`{Ki_n : n ∈ ℕ} ⊆ Span_{ℝ[X]}({1, K_0, K_1, A})`. -/
theorem range_bickleyNaylorElem_subset_besselStruveModule :
    Set.range bickleyNaylorElem ⊆ (besselStruveModule : Set PosRealFunModule) := by
  rintro _ ⟨n, rfl⟩
  exact bickleyNaylorElem_mem_besselStruveModule n

/-- **Finite-Generation Theorem (`ℝ[X]`-submodule form)**:
`Span_{ℝ[X]}({Ki_n : n ∈ ℕ}) ≤ Span_{ℝ[X]}({1, K_0, K_1, A})`. -/
theorem span_range_bickleyNaylorElem_le_besselStruveModule :
    Submodule.span ℝ[X] (Set.range bickleyNaylorElem) ≤ besselStruveModule :=
  Submodule.span_le.mpr range_bickleyNaylorElem_subset_besselStruveModule

/-! ### Constructive recursive polynomial coefficients `(C_n, R_n, P_n, Q_n)` -/

private abbrev PolyQuad : Type := ℝ[X] × ℝ[X] × ℝ[X] × ℝ[X]

private def bickleyPolyTriple : ℕ → PolyQuad × PolyQuad × PolyQuad
  | 0 =>
    ((0, 1, 0, 0),
      (bickleyPolyC1, 0, 0, bickleyPolyP1),
      (bickleyPolyC2, 0, bickleyPolyP2, bickleyPolyQ2))
  | k + 1 =>
    let t := bickleyPolyTriple k
    (t.2.1, t.2.2,
      (((k : ℝ) + 2)⁻¹ : ℝ) •
        (-(X : ℝ[X]) • t.2.2 + (C ((k : ℝ) + 1) : ℝ[X]) • t.2.1 + (X : ℝ[X]) • t.1))

/-- Recursive quadruple `(C_n, R_n, P_n, Q_n) ∈ ℝ[X]^4` of polynomial coefficients satisfying
`Ki_n = C_n • 1 + R_n • K_0 + P_n • K_1 + Q_n • A` for all `n : ℕ`. -/
def bickleyPolyTuple (n : ℕ) : ℝ[X] × ℝ[X] × ℝ[X] × ℝ[X] :=
  (bickleyPolyTriple n).1

@[simp, grind =]
theorem bickleyPolyTuple_zero : bickleyPolyTuple 0 = (0, 1, 0, 0) := by rfl

@[simp, grind =]
theorem bickleyPolyTuple_one : bickleyPolyTuple 1 = (bickleyPolyC1, 0, 0, bickleyPolyP1) := by rfl

@[simp, grind =]
theorem bickleyPolyTuple_two :
    bickleyPolyTuple 2 = (bickleyPolyC2, 0, bickleyPolyP2, bickleyPolyQ2) := by rfl

/-- Three-term recurrence for `bickleyPolyTuple`: for all `k : ℕ`,
`bickleyPolyTuple (k + 3) = (k + 2)⁻¹ • (-X • t_{k + 2} + C (k + 1) • t_{k + 1} + X • t_k)`. -/
theorem bickleyPolyTuple_add_three (k : ℕ) :
    bickleyPolyTuple (k + 3) =
      (((k : ℝ) + 2)⁻¹ : ℝ) •
        (-(X : ℝ[X]) • bickleyPolyTuple (k + 2) +
          (C ((k : ℝ) + 1) : ℝ[X]) • bickleyPolyTuple (k + 1) +
          (X : ℝ[X]) • bickleyPolyTuple k) := by
  rfl

/-- Polynomial coefficient `C_n ∈ ℝ[X]` of `1` in the canonical recursive expansion of `Ki_n`. -/
def bickleyCoeffC (n : ℕ) : ℝ[X] := (bickleyPolyTuple n).1

/-- Unfolds `bickleyCoeffC`. -/
theorem bickleyCoeffC_def (n : ℕ) : bickleyCoeffC n = (bickleyPolyTuple n).1 := by rfl

/-- Polynomial coefficient `R_n ∈ ℝ[X]` of `K_0` in the canonical recursive expansion of `Ki_n`. -/
def bickleyCoeffR (n : ℕ) : ℝ[X] := (bickleyPolyTuple n).2.1

/-- Unfolds `bickleyCoeffR`. -/
theorem bickleyCoeffR_def (n : ℕ) : bickleyCoeffR n = (bickleyPolyTuple n).2.1 := by rfl

/-- Polynomial coefficient `P_n ∈ ℝ[X]` of `K_1` in the canonical recursive expansion of `Ki_n`. -/
def bickleyCoeffP (n : ℕ) : ℝ[X] := (bickleyPolyTuple n).2.2.1

/-- Unfolds `bickleyCoeffP`. -/
theorem bickleyCoeffP_def (n : ℕ) : bickleyCoeffP n = (bickleyPolyTuple n).2.2.1 := by rfl

/-- Polynomial coefficient `Q_n ∈ ℝ[X]` of `A` in the canonical recursive expansion of `Ki_n`. -/
def bickleyCoeffQ (n : ℕ) : ℝ[X] := (bickleyPolyTuple n).2.2.2

/-- Unfolds `bickleyCoeffQ`. -/
theorem bickleyCoeffQ_def (n : ℕ) : bickleyCoeffQ n = (bickleyPolyTuple n).2.2.2 := by rfl

@[simp, grind =] theorem bickleyCoeffC_zero : bickleyCoeffC 0 = 0 := by rfl
@[simp, grind =] theorem bickleyCoeffR_zero : bickleyCoeffR 0 = 1 := by rfl
@[simp, grind =] theorem bickleyCoeffP_zero : bickleyCoeffP 0 = 0 := by rfl
@[simp, grind =] theorem bickleyCoeffQ_zero : bickleyCoeffQ 0 = 0 := by rfl

@[simp, grind =] theorem bickleyCoeffC_one : bickleyCoeffC 1 = bickleyPolyC1 := by rfl
@[simp, grind =] theorem bickleyCoeffR_one : bickleyCoeffR 1 = 0 := by rfl
@[simp, grind =] theorem bickleyCoeffP_one : bickleyCoeffP 1 = 0 := by rfl
@[simp, grind =] theorem bickleyCoeffQ_one : bickleyCoeffQ 1 = bickleyPolyP1 := by rfl

@[simp, grind =] theorem bickleyCoeffC_two : bickleyCoeffC 2 = bickleyPolyC2 := by rfl
@[simp, grind =] theorem bickleyCoeffR_two : bickleyCoeffR 2 = 0 := by rfl
@[simp, grind =] theorem bickleyCoeffP_two : bickleyCoeffP 2 = bickleyPolyP2 := by rfl
@[simp, grind =] theorem bickleyCoeffQ_two : bickleyCoeffQ 2 = bickleyPolyQ2 := by rfl

/-- Three-term recurrence for the polynomial coefficient `C_n ∈ ℝ[X]` of `1`. -/
theorem bickleyCoeffC_add_three (k : ℕ) :
    bickleyCoeffC (k + 3) =
      (((k : ℝ) + 2)⁻¹ : ℝ) •
        (-X * bickleyCoeffC (k + 2) + C ((k : ℝ) + 1) * bickleyCoeffC (k + 1) +
          X * bickleyCoeffC k) := by
  rfl

/-- Three-term recurrence for the polynomial coefficient `R_n ∈ ℝ[X]` of `K_0`. -/
theorem bickleyCoeffR_add_three (k : ℕ) :
    bickleyCoeffR (k + 3) =
      (((k : ℝ) + 2)⁻¹ : ℝ) •
        (-X * bickleyCoeffR (k + 2) + C ((k : ℝ) + 1) * bickleyCoeffR (k + 1) +
          X * bickleyCoeffR k) := by
  rfl

/-- Three-term recurrence for the polynomial coefficient `P_n ∈ ℝ[X]` of `K_1`. -/
theorem bickleyCoeffP_add_three (k : ℕ) :
    bickleyCoeffP (k + 3) =
      (((k : ℝ) + 2)⁻¹ : ℝ) •
        (-X * bickleyCoeffP (k + 2) + C ((k : ℝ) + 1) * bickleyCoeffP (k + 1) +
          X * bickleyCoeffP k) := by
  rfl

/-- Three-term recurrence for the polynomial coefficient `Q_n ∈ ℝ[X]` of `A`. -/
theorem bickleyCoeffQ_add_three (k : ℕ) :
    bickleyCoeffQ (k + 3) =
      (((k : ℝ) + 2)⁻¹ : ℝ) •
        (-X * bickleyCoeffQ (k + 2) + C ((k : ℝ) + 1) * bickleyCoeffQ (k + 1) +
          X * bickleyCoeffQ k) := by
  rfl

private def realizePolyTuple (t : PolyQuad) : PosRealFunModule :=
  t.1 • genOne + t.2.1 • genBesselK0 + t.2.2.1 • genBesselK1 + t.2.2.2 • genBesselStruveA

private lemma realizePolyTuple_add (s t : PolyQuad) :
    realizePolyTuple (s + t) = realizePolyTuple s + realizePolyTuple t := by
  dsimp only [realizePolyTuple, Prod.fst_add, Prod.snd_add]
  simp only [add_smul]
  abel

private lemma realizePolyTuple_smul_poly (p : ℝ[X]) (t : PolyQuad) :
    realizePolyTuple (p • t) = p • realizePolyTuple t := by
  dsimp only [realizePolyTuple, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  simp only [mul_smul, smul_add]

private lemma realizePolyTuple_smul_real (c : ℝ) (t : PolyQuad) :
    realizePolyTuple (c • t) = c • realizePolyTuple t := by
  have hC : c • t = (C c : ℝ[X]) • t := by
    ext <;> simp [Algebra.smul_def]
  rw [hC, realizePolyTuple_smul_poly]
  ext x hx
  simp

private lemma bickleyNaylorElem_eq_realizePolyTuple (n : ℕ) :
    bickleyNaylorElem n = realizePolyTuple (bickleyPolyTuple n) := by
  suffices htriple : ∀ k : ℕ,
      bickleyNaylorElem k = realizePolyTuple (bickleyPolyTuple k) ∧
        bickleyNaylorElem (k + 1) = realizePolyTuple (bickleyPolyTuple (k + 1)) ∧
        bickleyNaylorElem (k + 2) = realizePolyTuple (bickleyPolyTuple (k + 2)) from
    (htriple n).1
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [realizePolyTuple]
    · rw [Nat.zero_add, bickleyNaylorElem_one_eq]
      simp [realizePolyTuple]
    · rw [Nat.zero_add, bickleyNaylorElem_two_eq, bickleyPolyTuple_two]
      dsimp only [realizePolyTuple]
      simp only [zero_smul, add_zero]
      abel
  | succ k ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    refine ⟨ih1, ih2, ?_⟩
    have hc : (C ((k : ℝ) + 1) : ℝ[X]) • bickleyNaylorElem (k + 1) =
        ((k : ℝ) + 1) • bickleyNaylorElem (k + 1) := by
      ext x hx
      simp
    rw [bickleyPolyTuple_add_three k, realizePolyTuple_smul_real, realizePolyTuple_add,
      realizePolyTuple_add, realizePolyTuple_smul_poly, realizePolyTuple_smul_poly,
      realizePolyTuple_smul_poly, ← ih2, ← ih1, ← ih0, hc,
      ← add_two_smul_bickleyNaylorElem_add_three k,
      inv_smul_smul₀ (by positivity : (k : ℝ) + 2 ≠ 0)]

/-- Constructive four-generator decomposition of `Ki_n` in `PosRealFunModule` for all `n : ℕ`:
`Ki_n = C_n • 1 + R_n • K_0 + P_n • K_1 + Q_n • A`. -/
theorem bickleyNaylorElem_eq_bickleyCoeffs (n : ℕ) :
    bickleyNaylorElem n =
      bickleyCoeffC n • genOne + bickleyCoeffR n • genBesselK0 +
        bickleyCoeffP n • genBesselK1 + bickleyCoeffQ n • genBesselStruveA := by
  exact bickleyNaylorElem_eq_realizePolyTuple n

/-- Constructive evaluation formula for `Ki_n(x)` on `(0, ∞)` via the recursively defined
polynomials `(C_n, R_n, P_n, Q_n)`. -/
theorem bickleyNaylor_eq_eval_bickleyCoeffs (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x =
      (bickleyCoeffC n).eval x + (bickleyCoeffR n).eval x * besselK 0 x +
        (bickleyCoeffP n).eval x * besselK 1 x +
        (bickleyCoeffQ n).eval x * besselStruveA x := by
  have h := congrArg (fun g ↦ evalPosReal g ⟨x, hx⟩) (bickleyNaylorElem_eq_bickleyCoeffs n)
  simpa only [evalPosReal_bickleyNaylorElem, evalPosReal_add, evalPosReal_smul_poly,
    evalPosReal_genOne, evalPosReal_genBesselK0, evalPosReal_genBesselK1,
    evalPosReal_genBesselStruveA, mul_one] using h

private lemma poly_eq_of_eval_eq {p q : ℝ[X]} (h : ∀ x : ℝ, p.eval x = q.eval x) : p = q :=
  Polynomial.funext h

private lemma eval_recurrence_step (k : ℕ) (f : ℕ → ℝ[X])
    (hf : f (k + 3) =
      (((k : ℝ) + 2)⁻¹ : ℝ) • (-X * f (k + 2) + C ((k : ℝ) + 1) * f (k + 1) + X * f k))
    (x : ℝ) :
    (f (k + 3)).eval x =
      ((k : ℝ) + 2)⁻¹ *
        (-x * (f (k + 2)).eval x + ((k : ℝ) + 1) * (f (k + 1)).eval x + x * (f k).eval x) := by
  rw [hf, Algebra.smul_def, algebraMap_eq]
  simp only [eval_mul, eval_add, eval_neg, eval_C, eval_X]

/-- Exact agreement `bickleyCoeffC 3 = bickleyPolyC3` at order `3`. -/
@[simp, grind =]
theorem bickleyCoeffC_three : bickleyCoeffC 3 = bickleyPolyC3 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 0 bickleyCoeffC (bickleyCoeffC_add_three 0) x]
  simp only [Nat.zero_add, Nat.cast_zero, bickleyCoeffC_two, bickleyCoeffC_one, bickleyCoeffC_zero,
    eval_zero, eval_bickleyPolyC2, eval_bickleyPolyC1, eval_bickleyPolyC3]
  ring

/-- Exact agreement `bickleyCoeffR 3 = bickleyPolyR3` at order `3`. -/
@[simp, grind =]
theorem bickleyCoeffR_three : bickleyCoeffR 3 = bickleyPolyR3 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 0 bickleyCoeffR (bickleyCoeffR_add_three 0) x]
  simp only [Nat.zero_add, Nat.cast_zero, bickleyCoeffR_two, bickleyCoeffR_one, bickleyCoeffR_zero,
    eval_zero, eval_one, eval_bickleyPolyR3]
  ring

/-- Exact agreement `bickleyCoeffP 3 = bickleyPolyP3` at order `3`. -/
@[simp, grind =]
theorem bickleyCoeffP_three : bickleyCoeffP 3 = bickleyPolyP3 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 0 bickleyCoeffP (bickleyCoeffP_add_three 0) x]
  simp only [Nat.zero_add, Nat.cast_zero, bickleyCoeffP_two, bickleyCoeffP_one, bickleyCoeffP_zero,
    eval_zero, eval_bickleyPolyP2, eval_bickleyPolyP3]
  ring

/-- Exact agreement `bickleyCoeffQ 3 = bickleyPolyQ3` at order `3`. -/
@[simp, grind =]
theorem bickleyCoeffQ_three : bickleyCoeffQ 3 = bickleyPolyQ3 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 0 bickleyCoeffQ (bickleyCoeffQ_add_three 0) x]
  simp only [Nat.zero_add, Nat.cast_zero, bickleyCoeffQ_two, bickleyCoeffQ_one, bickleyCoeffQ_zero,
    eval_zero, eval_bickleyPolyQ2, eval_bickleyPolyP1, eval_bickleyPolyQ3]
  ring

/-- Exact agreement `bickleyCoeffC 4 = bickleyPolyC4` at order `4`. -/
@[simp, grind =]
theorem bickleyCoeffC_four : bickleyCoeffC 4 = bickleyPolyC4 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 1 bickleyCoeffC (bickleyCoeffC_add_three 1) x]
  simp only [show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl, Nat.cast_one, bickleyCoeffC_three,
    bickleyCoeffC_two, bickleyCoeffC_one, eval_bickleyPolyC3, eval_bickleyPolyC2,
    eval_bickleyPolyC1, eval_bickleyPolyC4]
  ring

/-- Exact agreement `bickleyCoeffR 4 = bickleyPolyR4` at order `4`. -/
@[simp, grind =]
theorem bickleyCoeffR_four : bickleyCoeffR 4 = bickleyPolyR4 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 1 bickleyCoeffR (bickleyCoeffR_add_three 1) x]
  simp only [show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl, Nat.cast_one, bickleyCoeffR_three,
    bickleyCoeffR_two, bickleyCoeffR_one, eval_zero, eval_bickleyPolyR3, eval_bickleyPolyR4]
  ring

/-- Exact agreement `bickleyCoeffP 4 = bickleyPolyP4` at order `4`. -/
@[simp, grind =]
theorem bickleyCoeffP_four : bickleyCoeffP 4 = bickleyPolyP4 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 1 bickleyCoeffP (bickleyCoeffP_add_three 1) x]
  simp only [show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl, Nat.cast_one, bickleyCoeffP_three,
    bickleyCoeffP_two, bickleyCoeffP_one, eval_zero, eval_bickleyPolyP3, eval_bickleyPolyP2,
    eval_bickleyPolyP4]
  ring

/-- Exact agreement `bickleyCoeffQ 4 = bickleyPolyQ4` at order `4`. -/
@[simp, grind =]
theorem bickleyCoeffQ_four : bickleyCoeffQ 4 = bickleyPolyQ4 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_recurrence_step 1 bickleyCoeffQ (bickleyCoeffQ_add_three 1) x]
  simp only [show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl, Nat.cast_one, bickleyCoeffQ_three,
    bickleyCoeffQ_two, bickleyCoeffQ_one, eval_bickleyPolyQ3, eval_bickleyPolyQ2,
    eval_bickleyPolyP1, eval_bickleyPolyQ4]
  ring

/-! ### Proper inclusion of `{Ki_n}` and `Span_{ℝ[X]}({Ki_n})` inside `besselStruveModule` -/

/-- Non-equality `{Ki_n : n ∈ ℕ} ≠ besselStruveModule`, witnessed by the constant generator `1`. -/
theorem range_bickleyNaylorElem_ne_besselStruveModule :
    Set.range bickleyNaylorElem ≠ (besselStruveModule : Set PosRealFunModule) := by
  intro heq
  have hmem : genOne ∈ (besselStruveModule : Set PosRealFunModule) := genOne_mem_besselStruveModule
  rw [← heq] at hmem
  exact genOne_notMem_range_bickleyNaylorElem hmem

/-- Strict set inclusion `{Ki_n : n ∈ ℕ} ⊂ besselStruveModule`. -/
theorem range_bickleyNaylorElem_ssubset_besselStruveModule :
    Set.range bickleyNaylorElem ⊂ (besselStruveModule : Set PosRealFunModule) :=
  ssubset_iff_subset_ne.mpr
    ⟨range_bickleyNaylorElem_subset_besselStruveModule,
      range_bickleyNaylorElem_ne_besselStruveModule⟩

/-- Non-equality `Span_{ℝ[X]}({Ki_n : n ∈ ℕ}) ≠ besselStruveModule`, witnessed by the constant
generator `1`. -/
theorem span_range_bickleyNaylorElem_ne_besselStruveModule :
    Submodule.span ℝ[X] (Set.range bickleyNaylorElem) ≠ besselStruveModule := by
  intro heq
  have hmem : genOne ∈ besselStruveModule := genOne_mem_besselStruveModule
  rw [← heq] at hmem
  exact genOne_notMem_span_bickleyNaylorElem hmem

/-- Strict submodule inclusion `Span_{ℝ[X]}({Ki_n : n ∈ ℕ}) < besselStruveModule`. -/
theorem span_range_bickleyNaylorElem_lt_besselStruveModule :
    Submodule.span ℝ[X] (Set.range bickleyNaylorElem) < besselStruveModule :=
  lt_of_le_of_ne span_range_bickleyNaylorElem_le_besselStruveModule
    span_range_bickleyNaylorElem_ne_besselStruveModule

end Papers.arxiv_2606_26415

end
