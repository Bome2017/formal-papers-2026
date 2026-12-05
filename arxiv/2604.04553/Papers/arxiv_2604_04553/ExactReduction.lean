module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Jinxia Liang, Yaping Mao,
   Chenxu Yang, and Ayun Zhang, "On the minimum number of monochromatic solutions to the strict
   Schur inequality in 2-colored integer intervals with negative left endpoint",
   arXiv:2604.04553 (v1), https://arxiv.org/abs/2604.04553. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_04553.Defs

import Papers.arxiv_2604_04553.Nonpositive
import Papers.arxiv_2604_04553.PositiveInterval

/-!
# Exact Finite Reduction on Mixed-Sign Integer Intervals

Exact parameter reduction for the Ramsey multiplicity $M_{-t}(n)$ of the strict Schur inequality
system $x_1 \le x_2 \le x_3$ and $x_1 + x_2 < x_3$ on $2$-colored mixed-sign integer intervals
$[1 - t, n - t]$ with $t \ge 2$ and $n \ge t + 1$, together with the unified exact formula across
all $n \ge 1$, following Gang Yang, Jinxia Liang, Yaping Mao, Chenxu Yang, and Ayun Zhang
(`arXiv:2604.04553v1`).

## Main declarations

- **Complement-coloring parameter symmetry and half-interval reduction**:
  `Int.negColorZeroCount_complementColoring`, `Int.zeroColorParam_complementColoring`,
  `Int.posColorZeroCount_complementColoring`, `Int.params_complementColoring`,
  `Int.exists_minimizer_posColorZeroCount_le_half`.
- **Exact counts for mixed-sign triple types `QQQ`, `QQP`, and `QPP`**:
  `Int.countQQQ_eq`, `Int.countQQP_eq`, `Int.countQPP_eq`.
- **Type-`PPP` lower bound, two-block attainment, and objective comparison**:
  `Int.countPPP_ge_strictSchurCount`, `Int.posColorZeroCount_of_isPosTwoBlockColoring`,
  `Int.countPPP_eq_of_isPosTwoBlockColoring`,
  `Int.reductionObjective_le_monoStrictSchurCount`,
  `Int.monoStrictSchurCount_eq_reductionObjective_of_isPosTwoBlockColoring`.
- **Canonical mixed-sign witness coloring and exact finite reduction**:
  `Int.canonicalMixedColoring`, `Int.canonicalMixedColoring_def`,
  `Int.canonicalMixedColoring_apply`, `Int.isPosTwoBlockColoring_canonicalMixedColoring`,
  `Int.negColorZeroCount_canonicalMixedColoring`,
  `Int.zeroColorParam_canonicalMixedColoring`,
  `Int.posColorZeroCount_canonicalMixedColoring`,
  `Int.monoStrictSchurCount_canonicalMixedColoring`,
  `Int.exists_isPosTwoBlockColoring_eq_reductionObjective`,
  `Int.strictSchurMultiplicity_le_reductionObjective`,
  `Int.exists_reductionObjective_eq_strictSchurMultiplicity`,
  `Int.strictSchurMultiplicity_exact_reduction`,
  `Int.strictSchurMultiplicity_intro_exact`.
- **Proof-step formalization notes and concrete benchmarks**:
  `Int.countPPP_eq_not_only_if_posTwoBlock`, `Int.literal_zero_color_eps_discrepancy`,
  `Int.strictSchurMultiplicity_neg_two_four`.

## Source correspondence

- Section 1: `Int.strictSchurMultiplicity_exact_reduction`,
  `Int.strictSchurMultiplicity_intro_exact`.
- Section 4:
  `Int.negColorZeroCount_complementColoring`, `Int.zeroColorParam_complementColoring`,
  `Int.posColorZeroCount_complementColoring`, `Int.params_complementColoring`,
  `Int.exists_minimizer_posColorZeroCount_le_half`.
- Section 4:
  `Int.countQQQ_eq`, `Int.countQQP_eq`, `Int.countQPP_eq`.
- Section 4:
  `Int.countPPP_ge_strictSchurCount`, `Int.countPPP_eq_of_isPosTwoBlockColoring`,
  `Int.reductionObjective_le_monoStrictSchurCount`,
  `Int.monoStrictSchurCount_eq_reductionObjective_of_isPosTwoBlockColoring`,
  `Int.canonicalMixedColoring`, `Int.exists_isPosTwoBlockColoring_eq_reductionObjective`,
  `Int.strictSchurMultiplicity_le_reductionObjective`,
  `Int.exists_reductionObjective_eq_strictSchurMultiplicity`,
  `Int.strictSchurMultiplicity_exact_reduction`.

## Formalization Notes

Two minor proof-step discrepancies in the proof of `\label{thm:exact-reduction}` in
`arXiv:2604.04553v1` (neither affecting the theorem statement):

1. Line 471 asserts that equality $N_{PPP} = S(1, q) + S(q + 1, N)$ holds "exactly when" the
   restriction of $\Delta$ to $P_N = [1, N]$ is the two-block coloring $[1, q]$ in color $0$ and
   $[q + 1, N]$ in color $1$. Sufficiency holds unconditionally
   (`Int.countPPP_eq_of_isPosTwoBlockColoring`), whereas necessity fails for small $N$: at
   $t = 2, n = 5$ ($N = 3, q = 1$), assigning color $0$ to $3$ and color $1$ to $1, 2$ is not a
   positive two-block coloring yet still gives $N_{PPP} = 0 = S(1, 1) + S(2, 3)$
   (`Int.countPPP_eq_not_only_if_posTwoBlock`). Only sufficiency is needed in the theorem proof.
2. Line 505 of the reverse-inequality witness construction writes "color $0$ by $\varepsilon$",
   whereas the parameter definition in lines 330--334 sets $\varepsilon = 1$ when $\Delta(0) = 0$
   and $\varepsilon = 0$ when $\Delta(0) = 1$, i.e., $\Delta(0) = 1 - \varepsilon$. At
   $t = 2, n = 4$ ($N = 2, a = 0, \varepsilon = 1, q = 0$), setting $\Delta(0) = \varepsilon = 1$
   literally gives $13$ monochromatic solutions rather than $G_{2,2,0,1}(0) = 6$, while setting
   $\Delta(0) = 1 - \varepsilon = 0$ (`Int.canonicalMixedColoring`) recovers parameter
   $\varepsilon$ and attains $G_{t,N,a,\varepsilon}(q)$
   (`Int.literal_zero_color_eps_discrepancy`).
-/

namespace Papers.arxiv_2604_04553.Int

@[expose] public section

/-! ### 1. Color-class slice helpers and complement-coloring symmetry -/

private lemma colorClass_inter_disjoint {a b c d : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    Disjoint (colorClass a b Δ 0 ∩ Finset.Icc c d) (colorClass a b Δ 1 ∩ Finset.Icc c d) :=
  disjoint_colorClass_zero_one.mono Finset.inter_subset_left Finset.inter_subset_left

private lemma colorClass_inter_union {a b c d : ℤ} (hca : a ≤ c) (hdb : d ≤ b)
    (Δ : ↥(Finset.Icc a b) → Fin 2) :
    (colorClass a b Δ 0 ∩ Finset.Icc c d) ∪ (colorClass a b Δ 1 ∩ Finset.Icc c d) =
      Finset.Icc c d := by
  rw [← Finset.union_inter_distrib_right, colorClass_zero_union_one,
    Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc hca hdb)]

private lemma card_colorClass_inter_add {a b c d : ℤ} (hca : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (Δ : ↥(Finset.Icc a b) → Fin 2) :
    ((colorClass a b Δ 0 ∩ Finset.Icc c d).card : ℤ) +
        ((colorClass a b Δ 1 ∩ Finset.Icc c d).card : ℤ) =
      d - c + 1 := by
  have hcard :
      (colorClass a b Δ 0 ∩ Finset.Icc c d).card +
          (colorClass a b Δ 1 ∩ Finset.Icc c d).card =
        (Finset.Icc c d).card := by
    rw [← Finset.card_union_of_disjoint (colorClass_inter_disjoint Δ),
      colorClass_inter_union hca hdb Δ]
  have hIcc : ((Finset.Icc c d).card : ℤ) = d + 1 - c := Int.card_Icc_of_le c d (by omega)
  omega

private lemma card_colorClass_one_inter_neg {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    ((colorClass (1 - t) (n - t) Δ 1 ∩ Finset.Icc (1 - t) (-1)).card : ℤ) =
      t - 1 - negColorZeroCount Δ := by
  have hsum := card_colorClass_inter_add (c := 1 - t) (d := -1) le_rfl (by omega) (by omega) Δ
  have h0 := negColorZeroCount_eq_card_inter Δ
  omega

private lemma card_colorClass_one_inter_pos {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    ((colorClass (1 - t) (n - t) Δ 1 ∩ Finset.Icc 1 (n - t)).card : ℤ) =
      (n - t) - posColorZeroCount Δ := by
  have hsum := card_colorClass_inter_add (c := 1) (d := n - t) (by omega) (by omega) le_rfl Δ
  have h0 := posColorZeroCount_eq_card_inter Δ
  omega

private lemma zero_ind_colorClass_zero {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (Δ : ↥(Finset.Icc a b) → Fin 2) :
    (if (0 : ℤ) ∈ colorClass a b Δ 0 then (1 : ℤ) else 0) = zeroColorParam Δ := by
  rw [zeroColorParam_eq_ite ha hb Δ]
  have hmem : (0 : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨ha, hb⟩
  have hiff : (0 : ℤ) ∈ colorClass a b Δ 0 ↔ Δ ⟨0, hmem⟩ = 0 := by
    rw [mem_colorClass]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hmem, h⟩⟩
  by_cases h0 : Δ ⟨0, hmem⟩ = 0 <;> simp [hiff, h0]

private lemma zero_ind_colorClass_one {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (Δ : ↥(Finset.Icc a b) → Fin 2) :
    (if (0 : ℤ) ∈ colorClass a b Δ 1 then (1 : ℤ) else 0) = 1 - zeroColorParam Δ := by
  rw [zeroColorParam_eq_ite ha hb Δ]
  have hmem : (0 : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨ha, hb⟩
  have hiff : (0 : ℤ) ∈ colorClass a b Δ 1 ↔ Δ ⟨0, hmem⟩ = 1 := by
    rw [mem_colorClass]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hmem, h⟩⟩
  have hcases : Δ ⟨0, hmem⟩ = 0 ∨ Δ ⟨0, hmem⟩ = 1 := by omega
  rcases hcases with h0 | h1
  · simp [hiff, h0]
  · simp [hiff, h1]

private lemma card_colorClass_zero_inter_nonpos {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    ((colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc (1 - t) 0).card : ℤ) =
      negColorZeroCount Δ + zeroColorParam Δ := by
  set C₀ := colorClass (1 - t) (n - t) Δ 0
  have hneg := negColorZeroCount_eq_card_inter Δ
  have hz := zero_ind_colorClass_zero (a := 1 - t) (b := n - t) (by omega) (by omega) Δ
  by_cases h0 : (0 : ℤ) ∈ C₀
  · have hins : C₀ ∩ Finset.Icc (1 - t) 0 = insert 0 (C₀ ∩ Finset.Icc (1 - t) (-1)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlo, hhi⟩
        exact (eq_or_lt_of_le hhi).elim Or.inl fun _ ↦ Or.inr ⟨hx, hlo, by omega⟩
      · rintro (rfl | ⟨hx, hlo, _⟩)
        · exact ⟨h0, by omega, le_rfl⟩
        · exact ⟨hx, hlo, by omega⟩
    have hnotMem : (0 : ℤ) ∉ C₀ ∩ Finset.Icc (1 - t) (-1) := by simp
    rw [hins, Finset.card_insert_of_notMem hnotMem, Nat.cast_add, Nat.cast_one, ← hneg]
    simp only [C₀, h0, ↓reduceIte] at hz; omega
  · have heq : C₀ ∩ Finset.Icc (1 - t) 0 = C₀ ∩ Finset.Icc (1 - t) (-1) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      exact ⟨fun ⟨hx, hlo, _⟩ ↦ ⟨hx, hlo, by have : x ≠ 0 := fun e ↦ h0 (e ▸ hx); omega⟩,
        fun ⟨hx, hlo, _⟩ ↦ ⟨hx, hlo, by omega⟩⟩
    rw [heq, ← hneg]
    simp only [C₀, h0, ↓reduceIte] at hz; omega

private lemma card_colorClass_one_inter_nonpos {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    ((colorClass (1 - t) (n - t) Δ 1 ∩ Finset.Icc (1 - t) 0).card : ℤ) =
      t - negColorZeroCount Δ - zeroColorParam Δ := by
  have hsum := card_colorClass_inter_add (c := 1 - t) (d := 0) le_rfl (by omega) (by omega) Δ
  have h0 := card_colorClass_zero_inter_nonpos ht hn Δ
  omega

/-- Under color complementation on `[1 - t, n - t]` (`2 ≤ t`, `t + 1 ≤ n`), the number `a` of
negative color-`0` elements transforms as `t - 1 - a`. -/
theorem negColorZeroCount_complementColoring {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    negColorZeroCount (complementColoring Δ) = t - 1 - negColorZeroCount Δ := by
  rw [negColorZeroCount_eq_card_inter, colorClass_complementColoring_zero]
  exact card_colorClass_one_inter_neg ht hn Δ

/-- Under color complementation on `[1 - t, n - t]` (`2 ≤ t`, `t + 1 ≤ n`), the zero-element
color indicator `ε` transforms as `1 - ε`. -/
theorem zeroColorParam_complementColoring {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    zeroColorParam (complementColoring Δ) = 1 - zeroColorParam Δ := by
  have ha : 1 - t ≤ 0 := by omega
  have hb : 0 ≤ n - t := by omega
  rw [← zero_ind_colorClass_zero ha hb (complementColoring Δ),
    colorClass_complementColoring_zero, zero_ind_colorClass_one ha hb Δ]

/-- Under color complementation on `[1 - t, n - t]` (`2 ≤ t`, `t + 1 ≤ n`), the number `q` of
positive color-`0` elements transforms as `(n - t) - q`. -/
theorem posColorZeroCount_complementColoring {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    posColorZeroCount (complementColoring Δ) = (n - t) - posColorZeroCount Δ := by
  rw [posColorZeroCount_eq_card_inter, colorClass_complementColoring_zero]
  exact card_colorClass_one_inter_pos ht hn Δ

/-- Under color complementation on `[1 - t, n - t]` (`2 ≤ t`, `t + 1 ≤ n`), the parameter triple
`(a, ε, q)` transforms into `(t - 1 - a, 1 - ε, (n - t) - q)`. -/
theorem params_complementColoring {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    (negColorZeroCount (complementColoring Δ),
      zeroColorParam (complementColoring Δ),
      posColorZeroCount (complementColoring Δ)) =
      (t - 1 - negColorZeroCount Δ, 1 - zeroColorParam Δ, (n - t) - posColorZeroCount Δ) := by
  rw [negColorZeroCount_complementColoring ht hn Δ,
    zeroColorParam_complementColoring ht hn Δ,
    posColorZeroCount_complementColoring ht hn Δ]

/-- For `2 ≤ t` and `t + 1 ≤ n`, there exists an optimal `2`-coloring of `[1 - t, n - t]`
attaining `M_{-t}(n)` whose positive color-`0` count satisfies `q ≤ (n - t) / 2`. -/
theorem exists_minimizer_posColorZeroCount_le_half {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n) :
    ∃ Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2,
      monoStrictSchurCount (1 - t) (n - t) Δ = strictSchurMultiplicity (-t) n ∧
        (posColorZeroCount Δ : ℚ) ≤ ((n - t : ℤ) : ℚ) / 2 := by
  have hex := exists_monoStrictSchurCount_eq_strictSchurMultiplicity (-t) n
  rw [show -t + 1 = 1 - t by omega, show -t + n = n - t by omega] at hex
  obtain ⟨Δ, hΔ⟩ := hex
  by_cases hq : (posColorZeroCount Δ : ℚ) ≤ ((n - t : ℤ) : ℚ) / 2
  · exact ⟨Δ, hΔ, hq⟩
  · refine ⟨complementColoring Δ, ?_, ?_⟩
    · rw [monoStrictSchurCount_complementColoring, hΔ]
    · rw [posColorZeroCount_complementColoring ht hn Δ]
      push_cast at hq ⊢
      linarith

/-! ### 2. Exact formulas for types `QQQ`, `QQP`, and `QPP` -/

private lemma card_filter_monoStrictSchurTriples (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2)
    (P : ℤ × ℤ × ℤ → Prop) [DecidablePred P] :
    ((monoStrictSchurTriples a b Δ).filter P).card =
      ((setStrictSchurTriples (colorClass a b Δ 0)).filter P).card +
        ((setStrictSchurTriples (colorClass a b Δ 1)).filter P).card := by
  rw [monoStrictSchurTriples_eq_union, Finset.filter_union,
    Finset.card_union_of_disjoint
      (disjoint_setStrictSchurTriples_colorClass.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma card_filter_setStrictSchurTriples_pos {a b : ℤ} {X : Finset ℤ}
    (hX : X ⊆ Finset.Icc a b) :
    ((setStrictSchurTriples X).filter fun t ↦ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2).card =
      setStrictSchurCount (X ∩ Finset.Icc 1 b) := by
  rw [setStrictSchurCount_def]
  congr 1
  ext ⟨x₁, x₂, x₃⟩
  simp only [Finset.mem_filter, mem_setStrictSchurTriples, Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx₁, hx₂, hx₃, h12, h23, hsum⟩, hp₁, hp₂, hp₃⟩
    exact ⟨⟨hx₁, by omega, (Finset.mem_Icc.mp (hX hx₁)).2⟩,
      ⟨hx₂, by omega, (Finset.mem_Icc.mp (hX hx₂)).2⟩,
      ⟨hx₃, by omega, (Finset.mem_Icc.mp (hX hx₃)).2⟩, h12, h23, hsum⟩
  · rintro ⟨⟨hx₁, hp₁, _⟩, ⟨hx₂, hp₂, _⟩, ⟨hx₃, hp₃, _⟩, h12, h23, hsum⟩
    exact ⟨⟨hx₁, hx₂, hx₃, h12, h23, hsum⟩, by omega, by omega, by omega⟩

private lemma card_filter_setStrictSchurTriples_nonpos {a b : ℤ} {X : Finset ℤ}
    (hX : X ⊆ Finset.Icc a b) :
    ((setStrictSchurTriples X).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ t.2.2 ≤ 0).card =
      setStrictSchurCount (X ∩ Finset.Icc a 0) := by
  rw [setStrictSchurCount_def]
  congr 1
  ext ⟨x₁, x₂, x₃⟩
  simp only [Finset.mem_filter, mem_setStrictSchurTriples, Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx₁, hx₂, hx₃, h12, h23, hsum⟩, hq₁, hq₂, hq₃⟩
    exact ⟨⟨hx₁, (Finset.mem_Icc.mp (hX hx₁)).1, hq₁⟩,
      ⟨hx₂, (Finset.mem_Icc.mp (hX hx₂)).1, hq₂⟩,
      ⟨hx₃, (Finset.mem_Icc.mp (hX hx₃)).1, hq₃⟩, h12, h23, hsum⟩
  · rintro ⟨⟨hx₁, _, hq₁⟩, ⟨hx₂, _, hq₂⟩, ⟨hx₃, _, hq₃⟩, h12, h23, hsum⟩
    exact ⟨⟨hx₁, hx₂, hx₃, h12, h23, hsum⟩, hq₁, hq₂, hq₃⟩

private lemma card_filter_setStrictSchurTriples_qqp {a b : ℤ} {X : Finset ℤ}
    (hX : X ⊆ Finset.Icc a b) :
    (((setStrictSchurTriples X).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ 0 < t.2.2).card : ℤ) =
      Ring.choose (((X ∩ Finset.Icc a 0).card : ℤ) + 1) 2 *
        ((X ∩ Finset.Icc 1 b).card : ℤ) := by
  let Q := X ∩ Finset.Icc a 0
  let P := X ∩ Finset.Icc 1 b
  have hbij :
      ((setStrictSchurTriples X).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ 0 < t.2.2).card =
        (((Q ×ˢ Q).filter fun p ↦ p.1 ≤ p.2) ×ˢ P).card := by
    refine Finset.card_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂, x₃⟩ ht
      simp only [Finset.mem_filter, mem_setStrictSchurTriples] at ht
      rcases ht with ⟨⟨hx₁, hx₂, hx₃, h12, _, _⟩, hq₁, hq₂, hp₃⟩
      simp only [Q, P, Finset.mem_product, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hx₁, (Finset.mem_Icc.mp (hX hx₁)).1, hq₁⟩,
        ⟨hx₂, (Finset.mem_Icc.mp (hX hx₂)).1, hq₂⟩⟩, h12⟩,
        ⟨hx₃, by omega, (Finset.mem_Icc.mp (hX hx₃)).2⟩⟩
    · rintro ⟨x₁, x₂, x₃⟩ _ ⟨y₁, y₂, y₃⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl
    · rintro ⟨⟨x₁, x₂⟩, x₃⟩ hp
      simp only [Q, P, Finset.mem_product, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨⟨hx₁, _, hq₁⟩, ⟨hx₂, _, hq₂⟩⟩, h12⟩, ⟨hx₃, hp₃, _⟩⟩
      refine ⟨(x₁, x₂, x₃), ?_, rfl⟩
      simp only [Finset.mem_filter, mem_setStrictSchurTriples]
      exact ⟨⟨hx₁, hx₂, hx₃, h12, by omega, by omega⟩, hq₁, hq₂, by omega⟩
  rw [hbij, Finset.card_product, Nat.cast_mul, card_filter_le_pair]

private lemma card_filter_setStrictSchurTriples_qpp {a b : ℤ} {X : Finset ℤ}
    (hX : X ⊆ Finset.Icc a b) :
    (((setStrictSchurTriples X).filter fun t ↦ t.1 ≤ 0 ∧ 0 < t.2.1 ∧ 0 < t.2.2).card : ℤ) =
      ((X ∩ Finset.Icc a (-1)).card : ℤ) *
          Ring.choose (((X ∩ Finset.Icc 1 b).card : ℤ) + 1) 2 +
        (if (0 : ℤ) ∈ X then (1 : ℤ) else 0) *
          Ring.choose ((X ∩ Finset.Icc 1 b).card : ℤ) 2 := by
  let S := (setStrictSchurTriples X).filter fun t ↦ t.1 ≤ 0 ∧ 0 < t.2.1 ∧ 0 < t.2.2
  let Sneg := S.filter fun t ↦ t.1 < 0
  let Szero := S.filter fun t ↦ t.1 = 0
  let R := X ∩ Finset.Icc a (-1)
  let P := X ∩ Finset.Icc 1 b
  have hdisj : Disjoint Sneg Szero :=
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      simp only [Sneg, Szero, Finset.mem_filter] at ht₁ ht₂; omega
  have hunion : S = Sneg ∪ Szero := by
    ext t
    simp only [S, Sneg, Szero, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ht ↦ (lt_or_eq_of_le ht.2.1).elim (fun h ↦ Or.inl ⟨ht, h⟩) (fun h ↦ Or.inr ⟨ht, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hneg_card : (Sneg.card : ℤ) = (R.card : ℤ) * Ring.choose ((P.card : ℤ) + 1) 2 := by
    have hbij : Sneg.card = (R ×ˢ ((P ×ˢ P).filter fun p ↦ p.1 ≤ p.2)).card := by
      refine Finset.card_bij (fun t _ ↦ (t.1, (t.2.1, t.2.2))) ?_ ?_ ?_
      · rintro ⟨x₁, x₂, x₃⟩ ht
        simp only [Sneg, S, Finset.mem_filter, mem_setStrictSchurTriples] at ht
        rcases ht with ⟨⟨⟨hx₁, hx₂, hx₃, _, h23, _⟩, _, hp₂, hp₃⟩, hneg⟩
        simp only [R, P, Finset.mem_product, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
        exact ⟨⟨hx₁, (Finset.mem_Icc.mp (hX hx₁)).1, by omega⟩,
          ⟨⟨hx₂, by omega, (Finset.mem_Icc.mp (hX hx₂)).2⟩,
            ⟨hx₃, by omega, (Finset.mem_Icc.mp (hX hx₃)).2⟩⟩, h23⟩
      · rintro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ hEq
        rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩; rfl
      · rintro ⟨x₁, ⟨x₂, x₃⟩⟩ hp
        simp only [R, P, Finset.mem_product, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_Icc] at hp
        rcases hp with ⟨⟨hx₁, _, hneg⟩, ⟨⟨hx₂, hp₂, _⟩, ⟨hx₃, hp₃, _⟩⟩, h23⟩
        refine ⟨(x₁, x₂, x₃), ?_, rfl⟩
        simp only [Sneg, S, Finset.mem_filter, mem_setStrictSchurTriples]
        exact ⟨⟨⟨hx₁, hx₂, hx₃, by omega, h23, by omega⟩, by omega, by omega, by omega⟩,
          by omega⟩
    rw [hbij, Finset.card_product, Nat.cast_mul, card_filter_le_pair]
  have hzero_card :
      (Szero.card : ℤ) = (if (0 : ℤ) ∈ X then (1 : ℤ) else 0) * Ring.choose (P.card : ℤ) 2 := by
    by_cases h0 : (0 : ℤ) ∈ X
    · simp only [h0, ↓reduceIte, one_mul]
      have hbij : Szero.card = ((P ×ˢ P).filter fun p ↦ p.1 < p.2).card := by
        refine Finset.card_bij (fun t _ ↦ (t.2.1, t.2.2)) ?_ ?_ ?_
        · rintro ⟨x₁, x₂, x₃⟩ ht
          simp only [Szero, S, Finset.mem_filter, mem_setStrictSchurTriples] at ht
          rcases ht with ⟨⟨⟨_, hx₂, hx₃, _, _, hsum⟩, _, hp₂, hp₃⟩, rfl⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_inter, Finset.mem_Icc]
          exact ⟨⟨⟨hx₂, by omega, (Finset.mem_Icc.mp (hX hx₂)).2⟩,
            ⟨hx₃, by omega, (Finset.mem_Icc.mp (hX hx₃)).2⟩⟩, by omega⟩
        · rintro ⟨x₁, x₂, x₃⟩ ht₁ ⟨y₁, y₂, y₃⟩ ht₂ hEq
          simp only [Szero, Finset.mem_filter] at ht₁ ht₂
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          rw [ht₁.2, ht₂.2]
        · rintro ⟨x₂, x₃⟩ hp
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
            Finset.mem_Icc] at hp
          rcases hp with ⟨⟨⟨hx₂, hp₂, _⟩, ⟨hx₃, hp₃, _⟩⟩, hlt⟩
          refine ⟨(0, x₂, x₃), ?_, rfl⟩
          simp only [Szero, S, Finset.mem_filter, mem_setStrictSchurTriples]
          exact ⟨⟨⟨h0, hx₂, hx₃, by omega, hlt.le, by omega⟩, le_rfl, by omega, by omega⟩,
            trivial⟩
      rw [hbij, card_filter_lt_pair]
    · simp only [h0, ↓reduceIte, zero_mul]
      have hemp : Szero = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x₁, x₂, x₃⟩ ht
        simp only [Szero, S, Finset.mem_filter, mem_setStrictSchurTriples] at ht
        rcases ht with ⟨⟨⟨hx₁, _⟩, _⟩, rfl⟩
        exact h0 hx₁
      rw [hemp, Finset.card_empty, Int.ofNat_zero]
  change (S.card : ℤ) = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hneg_card, hzero_card]

/-- Exact formula for the number `N_QQQ` of type-`QQQ` monochromatic strict Schur triples on
`[1 - t, n - t]` for `2 ≤ t` and `t + 1 ≤ n`. -/
theorem countQQQ_eq {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    (countQQQ (1 - t) (n - t) Δ : ℤ) =
      Ring.choose (negColorZeroCount Δ + zeroColorParam Δ + 2) 3 +
        Ring.choose (t - negColorZeroCount Δ - zeroColorParam Δ + 2) 3 - 1 := by
  rw [countQQQ_def, monoTriplesQQQ_def, card_filter_monoStrictSchurTriples,
    card_filter_setStrictSchurTriples_nonpos colorClass_subset_Icc,
    card_filter_setStrictSchurTriples_nonpos colorClass_subset_Icc, Nat.cast_add]
  set Q₀ := colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc (1 - t) 0
  set Q₁ := colorClass (1 - t) (n - t) Δ 1 ∩ Finset.Icc (1 - t) 0
  have hQ₀_nonpos : ∀ x ∈ Q₀, x ≤ 0 := fun x hx ↦ (Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).2
  have hQ₁_nonpos : ∀ x ∈ Q₁, x ≤ 0 := fun x hx ↦ (Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).2
  rw [setStrictSchurCount_of_forall_nonpos hQ₀_nonpos,
    setStrictSchurCount_of_forall_nonpos hQ₁_nonpos,
    card_colorClass_zero_inter_nonpos ht hn Δ,
    card_colorClass_one_inter_nonpos ht hn Δ]
  have h0Icc : (0 : ℤ) ∈ Finset.Icc (1 - t) 0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h0Q₀ : (0 : ℤ) ∈ Q₀ ↔ (0 : ℤ) ∈ colorClass (1 - t) (n - t) Δ 0 := by
    simp [Q₀, h0Icc]
  have h0Q₁ : (0 : ℤ) ∈ Q₁ ↔ (0 : ℤ) ∈ colorClass (1 - t) (n - t) Δ 1 := by
    simp [Q₁, h0Icc]
  have hz₀ := zero_ind_colorClass_zero (a := 1 - t) (b := n - t) (by omega) (by omega) Δ
  have hz₁ := zero_ind_colorClass_one (a := 1 - t) (b := n - t) (by omega) (by omega) Δ
  have hzsum : (if (0 : ℤ) ∈ Q₀ then (1 : ℤ) else 0) + (if (0 : ℤ) ∈ Q₁ then 1 else 0) = 1 := by
    simp only [h0Q₀, h0Q₁]
    linarith
  linarith

/-- Exact formula for the number `N_QQP` of type-`QQP` monochromatic strict Schur triples on
`[1 - t, n - t]` for `2 ≤ t` and `t + 1 ≤ n`. -/
theorem countQQP_eq {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    (countQQP (1 - t) (n - t) Δ : ℤ) =
      Ring.choose (negColorZeroCount Δ + zeroColorParam Δ + 1) 2 * posColorZeroCount Δ +
        Ring.choose (t - negColorZeroCount Δ - zeroColorParam Δ + 1) 2 *
          ((n - t) - posColorZeroCount Δ) := by
  rw [countQQP_def, monoTriplesQQP_def, card_filter_monoStrictSchurTriples, Nat.cast_add,
    card_filter_setStrictSchurTriples_qqp colorClass_subset_Icc,
    card_filter_setStrictSchurTriples_qqp colorClass_subset_Icc,
    card_colorClass_zero_inter_nonpos ht hn Δ,
    card_colorClass_one_inter_nonpos ht hn Δ,
    ← posColorZeroCount_eq_card_inter,
    card_colorClass_one_inter_pos ht hn Δ]

/-- Exact formula for the number `N_QPP` of type-`QPP` monochromatic strict Schur triples on
`[1 - t, n - t]` for `2 ≤ t` and `t + 1 ≤ n`. -/
theorem countQPP_eq {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    (countQPP (1 - t) (n - t) Δ : ℤ) =
      negColorZeroCount Δ * Ring.choose (posColorZeroCount Δ + 1) 2 +
        (t - 1 - negColorZeroCount Δ) *
          Ring.choose ((n - t) - posColorZeroCount Δ + 1) 2 +
        zeroColorParam Δ * Ring.choose (posColorZeroCount Δ) 2 +
        (1 - zeroColorParam Δ) * Ring.choose ((n - t) - posColorZeroCount Δ) 2 := by
  rw [countQPP_def, monoTriplesQPP_def, card_filter_monoStrictSchurTriples, Nat.cast_add,
    card_filter_setStrictSchurTriples_qpp colorClass_subset_Icc,
    card_filter_setStrictSchurTriples_qpp colorClass_subset_Icc,
    ← negColorZeroCount_eq_card_inter,
    card_colorClass_one_inter_neg ht hn Δ,
    ← posColorZeroCount_eq_card_inter,
    card_colorClass_one_inter_pos ht hn Δ,
    zero_ind_colorClass_zero (show 1 - t ≤ 0 by omega) (show 0 ≤ n - t by omega) Δ,
    zero_ind_colorClass_one (show 1 - t ≤ 0 by omega) (show 0 ≤ n - t by omega) Δ]
  ring

/-! ### 3. Type-`PPP` lower bound, two-block attainment, and objective comparison -/

private lemma countPPP_eq_add_setStrictSchurCount (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    countPPP a b Δ =
      setStrictSchurCount (colorClass a b Δ 0 ∩ Finset.Icc 1 b) +
        setStrictSchurCount (colorClass a b Δ 1 ∩ Finset.Icc 1 b) := by
  rw [countPPP_def, monoTriplesPPP_def, card_filter_monoStrictSchurTriples,
    card_filter_setStrictSchurTriples_pos colorClass_subset_Icc,
    card_filter_setStrictSchurTriples_pos colorClass_subset_Icc]

/-- Kosek–Robertson–Sabo–Schaal lower bound applied to the positive part `[1, n - t]` of a
`2`-coloring `Δ` of `[1 - t, n - t]` (`2 ≤ t`, `t + 1 ≤ n`) satisfying `q ≤ (n - t) / 2`. -/
theorem countPPP_ge_strictSchurCount {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2)
    (hq : (posColorZeroCount Δ : ℚ) ≤ ((n - t : ℤ) : ℚ) / 2) :
    strictSchurCount 1 (posColorZeroCount Δ) +
        strictSchurCount (posColorZeroCount Δ + 1) (n - t) ≤
      countPPP (1 - t) (n - t) Δ := by
  rw [countPPP_eq_add_setStrictSchurCount]
  have h2q : 2 * posColorZeroCount Δ ≤ n - t := by
    have hq' : 2 * (posColorZeroCount Δ : ℚ) ≤ ((n - t : ℤ) : ℚ) := by linarith
    exact_mod_cast hq'
  have hunion :
      (colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc 1 (n - t)) ∪
          (colorClass (1 - t) (n - t) Δ 1 ∩ Finset.Icc 1 (n - t)) =
        Finset.Icc (0 + 1) (0 + (n - t)) := by
    rw [zero_add, zero_add]
    exact colorClass_inter_union (by omega) le_rfl Δ
  have hbound := setStrictSchurCount_add_ge_of_partition_Icc (k := 0) (m := posColorZeroCount Δ)
    (n := n - t) le_rfl (posColorZeroCount_nonneg Δ) (by omega) h2q
    (colorClass_inter_disjoint Δ) hunion (posColorZeroCount_eq_card_inter Δ).symm
  simpa only [zero_add] using hbound

private lemma colorClass_zero_inter_pos_of_isPosTwoBlockColoring {t n q : ℤ}
    (ht : 2 ≤ t) (hqN : q ≤ n - t) (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2)
    (hpos : IsPosTwoBlockColoring q Δ) :
    colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc 1 (n - t) = Finset.Icc 1 q := by
  ext x
  simp only [Finset.mem_inter, mem_colorClass, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hxIcc, hΔ⟩, hx1, _⟩
    have hxpos : 0 < x := by omega
    have hEq := isPosTwoBlockColoring_iff.mp hpos ⟨x, Finset.mem_Icc.mpr hxIcc⟩ hxpos
    dsimp only at hEq
    rw [hEq] at hΔ
    split_ifs at hΔ with hxq
    · exact ⟨hx1, hxq⟩
    · cases hΔ
  · rintro ⟨hx1, hxq⟩
    have hxpos : 0 < x := by omega
    have hxIcc : 1 - t ≤ x ∧ x ≤ n - t := ⟨by omega, hxq.trans hqN⟩
    have hEq := isPosTwoBlockColoring_iff.mp hpos ⟨x, Finset.mem_Icc.mpr hxIcc⟩ hxpos
    dsimp only at hEq
    exact ⟨⟨hxIcc, by simp [hEq, hxq]⟩, hx1, hxq.trans hqN⟩

private lemma colorClass_one_inter_pos_of_isPosTwoBlockColoring {t n q : ℤ}
    (ht : 2 ≤ t) (hq₀ : 0 ≤ q) (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2)
    (hpos : IsPosTwoBlockColoring q Δ) :
    colorClass (1 - t) (n - t) Δ 1 ∩ Finset.Icc 1 (n - t) = Finset.Icc (q + 1) (n - t) := by
  ext x
  simp only [Finset.mem_inter, mem_colorClass, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hxIcc, hΔ⟩, hx1, hxb⟩
    have hxpos : 0 < x := by omega
    have hEq := isPosTwoBlockColoring_iff.mp hpos ⟨x, Finset.mem_Icc.mpr hxIcc⟩ hxpos
    dsimp only at hEq
    rw [hEq] at hΔ
    split_ifs at hΔ with hxq
    · cases hΔ
    · exact ⟨by omega, hxb⟩
  · rintro ⟨hxq1, hxb⟩
    have hxpos : 0 < x := by omega
    have hxIcc : 1 - t ≤ x ∧ x ≤ n - t := ⟨by omega, hxb⟩
    have hEq := isPosTwoBlockColoring_iff.mp hpos ⟨x, Finset.mem_Icc.mpr hxIcc⟩ hxpos
    dsimp only at hEq
    exact ⟨⟨hxIcc, by simp [hEq, show ¬ x ≤ q by omega]⟩, by omega, hxb⟩

/-- If `Δ` restricts on `[1, n - t]` to the positive two-block coloring with cut `q`
(`0 ≤ q ≤ n - t`, `2 ≤ t`), then `posColorZeroCount Δ = q`. -/
theorem posColorZeroCount_of_isPosTwoBlockColoring {t n q : ℤ}
    (ht : 2 ≤ t) (hq₀ : 0 ≤ q) (hqN : q ≤ n - t)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) (hpos : IsPosTwoBlockColoring q Δ) :
    posColorZeroCount Δ = q := by
  rw [posColorZeroCount_eq_card_inter,
    colorClass_zero_inter_pos_of_isPosTwoBlockColoring ht hqN Δ hpos]
  rcases eq_or_lt_of_le hq₀ with rfl | hq_pos
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.card_empty, Int.ofNat_zero]
  · rw [Int.card_Icc_of_le 1 q (by omega)]
    omega

/-- If `Δ` restricts on `[1, n - t]` to the positive two-block coloring with cut `q`
(`0 ≤ q ≤ n - t`, `2 ≤ t`), then `countPPP (1 - t) (n - t) Δ` equals
`S(1, q) + S(q + 1, n - t)`. -/
theorem countPPP_eq_of_isPosTwoBlockColoring {t n q : ℤ}
    (ht : 2 ≤ t) (hq₀ : 0 ≤ q) (hqN : q ≤ n - t)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) (hpos : IsPosTwoBlockColoring q Δ) :
    countPPP (1 - t) (n - t) Δ = strictSchurCount 1 q + strictSchurCount (q + 1) (n - t) := by
  rw [countPPP_eq_add_setStrictSchurCount,
    colorClass_zero_inter_pos_of_isPosTwoBlockColoring ht hqN Δ hpos,
    colorClass_one_inter_pos_of_isPosTwoBlockColoring ht hq₀ Δ hpos,
    setStrictSchurCount_Icc, setStrictSchurCount_Icc]

/-- For every `2`-coloring `Δ` of `[1 - t, n - t]` (`2 ≤ t`, `t + 1 ≤ n`) satisfying
`posColorZeroCount Δ ≤ (n - t) / 2`, the monochromatic strict Schur count is bounded below by
`reductionObjective t (n - t) a ε q`. -/
theorem reductionObjective_le_monoStrictSchurCount {t n : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2)
    (hq : (posColorZeroCount Δ : ℚ) ≤ ((n - t : ℤ) : ℚ) / 2) :
    reductionObjective t (n - t) (negColorZeroCount Δ) (zeroColorParam Δ)
        (posColorZeroCount Δ) ≤
      (monoStrictSchurCount (1 - t) (n - t) Δ : ℤ) := by
  have hppp :
      (strictSchurCount 1 (posColorZeroCount Δ) : ℤ) +
          (strictSchurCount (posColorZeroCount Δ + 1) (n - t) : ℤ) ≤
        (countPPP (1 - t) (n - t) Δ : ℤ) := by
    exact_mod_cast countPPP_ge_strictSchurCount ht hn Δ hq
  rw [monoStrictSchurCount_eq_add_four_types, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    countQQQ_eq ht hn Δ, countQQP_eq ht hn Δ, countQPP_eq ht hn Δ, reductionObjective_def]
  linarith

/-- If `Δ` restricts on `[1, n - t]` (`2 ≤ t`, `t + 1 ≤ n`) to the positive two-block coloring
with cut `posColorZeroCount Δ`, then `monoStrictSchurCount (1 - t) (n - t) Δ` equals
`reductionObjective t (n - t) a ε q` exactly. -/
theorem monoStrictSchurCount_eq_reductionObjective_of_isPosTwoBlockColoring {t n : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2)
    (hpos : IsPosTwoBlockColoring (posColorZeroCount Δ) Δ) :
    (monoStrictSchurCount (1 - t) (n - t) Δ : ℤ) =
      reductionObjective t (n - t) (negColorZeroCount Δ) (zeroColorParam Δ)
        (posColorZeroCount Δ) := by
  have hppp := countPPP_eq_of_isPosTwoBlockColoring ht (posColorZeroCount_nonneg Δ)
    (posColorZeroCount_le (by omega) Δ) Δ hpos
  rw [monoStrictSchurCount_eq_add_four_types, hppp, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    Nat.cast_add, countQQQ_eq ht hn Δ, countQQP_eq ht hn Δ, countQPP_eq ht hn Δ,
    reductionObjective_def]
  ring

/-! ### 4. Canonical mixed-sign witness coloring and exact finite reduction -/

/-- Canonical mixed-sign witness `2`-coloring on `[1 - t, n - t]`: colors `[1 - t, 1 - t + a - 1]`
by `0` and `[1 - t + a, -1]` by `1` on the negative block, assigns `1 - ε` to `0` (`0` iff
`ε = 1`), and places the two-block coloring `[1, q]` in color `0`, `[q + 1, n - t]` in color `1`
on the positive tail. -/
def canonicalMixedColoring (t n a ε q : ℤ) : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2 :=
  fun x ↦
    if (x : ℤ) < 0 then
      if (x : ℤ) ≤ 1 - t + a - 1 then 0 else 1
    else if (x : ℤ) = 0 then
      if ε = 1 then 0 else 1
    else
      if (x : ℤ) ≤ q then 0 else 1

/-- Definitional unfolding of `Int.canonicalMixedColoring`. -/
theorem canonicalMixedColoring_def (t n a ε q : ℤ) :
    canonicalMixedColoring t n a ε q =
      fun x : ↥(Finset.Icc (1 - t) (n - t)) ↦
        if (x : ℤ) < 0 then
          if (x : ℤ) ≤ 1 - t + a - 1 then 0 else 1
        else if (x : ℤ) = 0 then
          if ε = 1 then 0 else 1
        else
          if (x : ℤ) ≤ q then 0 else 1 := rfl

/-- Pointwise evaluation of `Int.canonicalMixedColoring`. -/
@[simp, grind =]
theorem canonicalMixedColoring_apply (t n a ε q : ℤ) (x : ↥(Finset.Icc (1 - t) (n - t))) :
    canonicalMixedColoring t n a ε q x =
      if (x : ℤ) < 0 then
        if (x : ℤ) ≤ 1 - t + a - 1 then 0 else 1
      else if (x : ℤ) = 0 then
        if ε = 1 then 0 else 1
      else
        if (x : ℤ) ≤ q then 0 else 1 := rfl

/-- `Int.canonicalMixedColoring t n a ε q` restricts to the positive two-block coloring with cut
`q` on positive elements. -/
theorem isPosTwoBlockColoring_canonicalMixedColoring (t n a ε q : ℤ) :
    IsPosTwoBlockColoring q (canonicalMixedColoring t n a ε q) := by
  rw [isPosTwoBlockColoring_iff]
  intro x hx
  simp [show ¬ (x : ℤ) < 0 by omega, show (x : ℤ) ≠ 0 by omega]

/-- Recovery of the negative color-`0` count `a` for `Int.canonicalMixedColoring`. -/
theorem negColorZeroCount_canonicalMixedColoring {t n a : ℤ}
    (hn : t + 1 ≤ n) (ha₀ : 0 ≤ a) (ha₁ : a ≤ t - 1) (ε q : ℤ) :
    negColorZeroCount (canonicalMixedColoring t n a ε q) = a := by
  rw [negColorZeroCount_eq_card_inter]
  have hslice :
      colorClass (1 - t) (n - t) (canonicalMixedColoring t n a ε q) 0 ∩
          Finset.Icc (1 - t) (-1) =
        Finset.Icc (1 - t) (1 - t + a - 1) := by
    ext x
    simp only [Finset.mem_inter, mem_colorClass, canonicalMixedColoring_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hΔ⟩, hlo, hhi⟩
      simp only [show x < 0 by omega, ↓reduceIte] at hΔ
      split_ifs at hΔ with hxa
      · exact ⟨hlo, hxa⟩
      · cases hΔ
    · rintro ⟨hlo, hxa⟩
      have hxIcc : 1 - t ≤ x ∧ x ≤ n - t := ⟨hlo, by omega⟩
      exact ⟨⟨hxIcc, by simp [show x < 0 by omega, hxa]⟩, hlo, by omega⟩
  rw [hslice]
  rcases eq_or_lt_of_le ha₀ with rfl | ha_pos
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.card_empty, Int.ofNat_zero]
  · rw [Int.card_Icc_of_le (1 - t) (1 - t + a - 1) (by omega)]
    omega

/-- Recovery of the zero-element color indicator `ε` for `Int.canonicalMixedColoring`. -/
theorem zeroColorParam_canonicalMixedColoring {t n ε : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) (hε : ε ∈ ({0, 1} : Finset ℤ)) (a q : ℤ) :
    zeroColorParam (canonicalMixedColoring t n a ε q) = ε := by
  rw [zeroColorParam_eq_ite (show 1 - t ≤ 0 by omega) (show 0 ≤ n - t by omega)]
  rcases Finset.mem_insert.mp hε with rfl | h1
  · simp
  · rw [Finset.mem_singleton.mp h1]
    simp

/-- Recovery of the positive color-`0` count `q` for `Int.canonicalMixedColoring`. -/
theorem posColorZeroCount_canonicalMixedColoring {t n q : ℤ}
    (ht : 2 ≤ t) (hq₀ : 0 ≤ q) (hqN : q ≤ n - t) (a ε : ℤ) :
    posColorZeroCount (canonicalMixedColoring t n a ε q) = q :=
  posColorZeroCount_of_isPosTwoBlockColoring ht hq₀ hqN _
    (isPosTwoBlockColoring_canonicalMixedColoring t n a ε q)

/-- Exact monochromatic strict Schur count of `Int.canonicalMixedColoring t n a ε q` for all
admissible parameters `2 ≤ t`, `t + 1 ≤ n`, `ε ∈ {0, 1}`, `0 ≤ a ≤ t - 1`, and `0 ≤ q ≤ n - t`. -/
theorem monoStrictSchurCount_canonicalMixedColoring {t n a ε q : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) (hε : ε ∈ ({0, 1} : Finset ℤ))
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ t - 1) (hq₀ : 0 ≤ q) (hqN : q ≤ n - t) :
    (monoStrictSchurCount (1 - t) (n - t) (canonicalMixedColoring t n a ε q) : ℤ) =
      reductionObjective t (n - t) a ε q := by
  have hq_eq := posColorZeroCount_canonicalMixedColoring ht hq₀ hqN a ε
  have hpos :
      IsPosTwoBlockColoring (posColorZeroCount (canonicalMixedColoring t n a ε q))
        (canonicalMixedColoring t n a ε q) := by
    rw [hq_eq]
    exact isPosTwoBlockColoring_canonicalMixedColoring t n a ε q
  rw [monoStrictSchurCount_eq_reductionObjective_of_isPosTwoBlockColoring ht hn _ hpos,
    negColorZeroCount_canonicalMixedColoring hn ha₀ ha₁ ε q,
    zeroColorParam_canonicalMixedColoring ht hn hε a q, hq_eq]

/-- Attainment clause for the exact reduction objective: for every admissible parameter triple
`(a, ε, q)` with `0 ≤ q ≤ (n - t) / 2`, there exists a `2`-coloring of `[1 - t, n - t]` with
parameters `(a, ε, q)` whose positive part is the two-block coloring with cut `q` and whose
monochromatic strict Schur count equals `reductionObjective t (n - t) a ε q`. -/
theorem exists_isPosTwoBlockColoring_eq_reductionObjective {t n a ε q : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) (hε : ε ∈ ({0, 1} : Finset ℤ))
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ t - 1) (hq₀ : 0 ≤ q)
    (hq₁ : (q : ℚ) ≤ ((n - t : ℤ) : ℚ) / 2) :
    ∃ Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2,
      negColorZeroCount Δ = a ∧
        zeroColorParam Δ = ε ∧
        posColorZeroCount Δ = q ∧
        IsPosTwoBlockColoring q Δ ∧
        (monoStrictSchurCount (1 - t) (n - t) Δ : ℤ) = reductionObjective t (n - t) a ε q := by
  have h2q : 2 * q ≤ n - t := by
    have hq' : 2 * (q : ℚ) ≤ ((n - t : ℤ) : ℚ) := by linarith
    exact_mod_cast hq'
  have hqN : q ≤ n - t := by omega
  exact ⟨canonicalMixedColoring t n a ε q,
    negColorZeroCount_canonicalMixedColoring hn ha₀ ha₁ ε q,
    zeroColorParam_canonicalMixedColoring ht hn hε a q,
    posColorZeroCount_canonicalMixedColoring ht hq₀ hqN a ε,
    isPosTwoBlockColoring_canonicalMixedColoring t n a ε q,
    monoStrictSchurCount_canonicalMixedColoring ht hn hε ha₀ ha₁ hq₀ hqN⟩

private lemma strictSchurMultiplicity_neg_le {t n : ℤ}
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    strictSchurMultiplicity (-t) n ≤ monoStrictSchurCount (1 - t) (n - t) Δ := by
  have h : ∀ Δ' : ↥(Finset.Icc (-t + 1) (-t + n)) → Fin 2,
      strictSchurMultiplicity (-t) n ≤ monoStrictSchurCount (-t + 1) (-t + n) Δ' :=
    strictSchurMultiplicity_le (-t) n
  rw [show -t + 1 = 1 - t by omega, show -t + n = n - t by omega] at h
  exact h Δ

/-- Upper bound `M_{-t}(n) ≤ G_{t, n - t, a, ε}(q)` for all admissible parameters `2 ≤ t`,
`t + 1 ≤ n`, `ε ∈ {0, 1}`, `0 ≤ a ≤ t - 1`, and `0 ≤ q ≤ ⌊(n - t) / 2⌋`. -/
theorem strictSchurMultiplicity_le_reductionObjective {t n a ε q : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) (hε : ε ∈ ({0, 1} : Finset ℤ))
    (ha : a ∈ Finset.Icc 0 (t - 1))
    (hq : q ∈ Finset.Icc 0 ⌊((n - t : ℤ) : ℚ) / 2⌋) :
    (strictSchurMultiplicity (-t) n : ℤ) ≤ reductionObjective t (n - t) a ε q := by
  obtain ⟨ha₀, ha₁⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hq₀, hq_fl⟩ := Finset.mem_Icc.mp hq
  obtain ⟨Δ, -, -, -, -, hcount⟩ := exists_isPosTwoBlockColoring_eq_reductionObjective ht hn hε
    ha₀ ha₁ hq₀ (Int.le_floor.mp hq_fl)
  rw [← hcount]
  exact Int.ofNat_le.mpr (strictSchurMultiplicity_neg_le Δ)

/-- Existence of admissible parameters `ε ∈ {0, 1}`, `0 ≤ a ≤ t - 1`, and
`0 ≤ q ≤ ⌊(n - t) / 2⌋` attaining `G_{t, n - t, a, ε}(q) = M_{-t}(n)` when `2 ≤ t` and
`t + 1 ≤ n`. -/
theorem exists_reductionObjective_eq_strictSchurMultiplicity {t n : ℤ}
    (ht : 2 ≤ t) (hn : t + 1 ≤ n) :
    ∃ ε ∈ ({0, 1} : Finset ℤ), ∃ a ∈ Finset.Icc 0 (t - 1),
      ∃ q ∈ Finset.Icc 0 ⌊((n - t : ℤ) : ℚ) / 2⌋,
        reductionObjective t (n - t) a ε q = (strictSchurMultiplicity (-t) n : ℤ) := by
  obtain ⟨Δ, hΔ_mult, hq_half⟩ := exists_minimizer_posColorZeroCount_le_half ht hn
  have hε : zeroColorParam Δ ∈ ({0, 1} : Finset ℤ) := zeroColorParam_mem_pair Δ
  have ha : negColorZeroCount Δ ∈ Finset.Icc 0 (t - 1) :=
    Finset.mem_Icc.mpr ⟨negColorZeroCount_nonneg Δ, negColorZeroCount_le (by omega) (by omega) Δ⟩
  have hq : posColorZeroCount Δ ∈ Finset.Icc 0 ⌊((n - t : ℤ) : ℚ) / 2⌋ :=
    Finset.mem_Icc.mpr ⟨posColorZeroCount_nonneg Δ, Int.le_floor.mpr hq_half⟩
  refine ⟨zeroColorParam Δ, hε, negColorZeroCount Δ, ha, posColorZeroCount Δ, hq,
    le_antisymm ?_ (strictSchurMultiplicity_le_reductionObjective ht hn hε ha hq)⟩
  have hle := reductionObjective_le_monoStrictSchurCount ht hn Δ hq_half
  rwa [hΔ_mult] at hle

/-- Exact finite reduction formula for `M_{-t}(n)` when `2 ≤ t` and `t + 1 ≤ n`:
`M_{-t}(n)` equals the nested minimum of `reductionObjective t (n - t) a ε q` over `ε ∈ {0, 1}`,
`0 ≤ a ≤ t - 1`, and `0 ≤ q ≤ ⌊(n - t) / 2⌋`. -/
theorem strictSchurMultiplicity_exact_reduction {t n : ℤ} (ht : 2 ≤ t) (hn : t + 1 ≤ n) :
    (strictSchurMultiplicity (-t) n : ℤ) =
      (({0, 1} : Finset ℤ).image fun ε ↦
        ((Finset.Icc 0 (t - 1)).image fun a ↦
          ((Finset.Icc 0 ⌊((n - t : ℤ) : ℚ) / 2⌋).image fun q ↦
            reductionObjective t (n - t) a ε q).min'
            ((Finset.nonempty_Icc.mpr
              (Int.floor_nonneg.mpr (div_nonneg (Int.cast_nonneg (by omega)) zero_le_two))).image
              _)).min'
          ((Finset.nonempty_Icc.mpr (by omega)).image _)).min'
        ((Finset.insert_nonempty 0 {1}).image _) := by
  apply le_antisymm
  · rw [Finset.le_min'_iff]
    intro y₁ hy₁
    rcases Finset.mem_image.mp hy₁ with ⟨ε, hε, rfl⟩
    rw [Finset.le_min'_iff]
    intro y₂ hy₂
    rcases Finset.mem_image.mp hy₂ with ⟨a, ha, rfl⟩
    rw [Finset.le_min'_iff]
    intro y₃ hy₃
    rcases Finset.mem_image.mp hy₃ with ⟨q, hq, rfl⟩
    exact strictSchurMultiplicity_le_reductionObjective ht hn hε ha hq
  · obtain ⟨ε, hε, a, ha, q, hq, heq⟩ :=
      exists_reductionObjective_eq_strictSchurMultiplicity ht hn
    rw [← heq]
    refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hε)).trans ?_
    refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)).trans ?_
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)

/-- Unified exact Ramsey multiplicity formula for `M_{-t}(n)` across all `2 ≤ t` and `1 ≤ n`,
combining the purely nonpositive regime (`1 ≤ n ≤ t`) and the mixed-sign finite reduction regime
(`t + 1 ≤ n`). -/
theorem strictSchurMultiplicity_intro_exact {t n : ℤ} (ht : 2 ≤ t) (hn : 1 ≤ n) :
    (strictSchurMultiplicity (-t) n : ℤ) =
      if hnt : n ≤ t then
        if n < t then
          Ring.choose (⌊(n : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(n : ℚ) / 2⌉ + 2) 3
        else
          Ring.choose (⌊(t : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(t : ℚ) / 2⌉ + 2) 3 - 1
      else
        (({0, 1} : Finset ℤ).image fun ε ↦
          ((Finset.Icc 0 (t - 1)).image fun a ↦
            ((Finset.Icc 0 ⌊((n - t : ℤ) : ℚ) / 2⌋).image fun q ↦
              reductionObjective t (n - t) a ε q).min'
              ((Finset.nonempty_Icc.mpr
                (Int.floor_nonneg.mpr (div_nonneg (Int.cast_nonneg (by omega)) zero_le_two))).image
                _)).min'
            ((Finset.nonempty_Icc.mpr (by omega)).image _)).min'
          ((Finset.insert_nonempty 0 {1}).image _) := by
  by_cases hnt : n ≤ t
  · simp only [hnt, ↓reduceDIte]
    exact strictSchurMultiplicity_nonpositive ht hn hnt
  · simp only [hnt, ↓reduceDIte]
    exact strictSchurMultiplicity_exact_reduction ht (by omega)

/-! ### 5. Proof-step formalization witnesses and concrete benchmarks -/

private lemma choose_int_ofNat (m k : ℕ) :
    Ring.choose (m : ℤ) k = (Nat.choose m k : ℤ) :=
  Ring.choose_natCast m k

private lemma reductionObjective_two_two_vals :
    reductionObjective 2 2 0 0 0 = 13 ∧
      reductionObjective 2 2 0 0 1 = 7 ∧
      reductionObjective 2 2 1 0 0 = 4 ∧
      reductionObjective 2 2 1 0 1 = 4 ∧
      reductionObjective 2 2 0 1 0 = 6 ∧
      reductionObjective 2 2 0 1 1 = 4 ∧
      reductionObjective 2 2 1 1 0 = 3 ∧
      reductionObjective 2 2 1 1 1 = 7 := by
  have hc02 : Ring.choose (0 : ℤ) 2 = 0 := (choose_int_ofNat 0 2).trans (by decide)
  have hc12 : Ring.choose (1 : ℤ) 2 = 0 := (choose_int_ofNat 1 2).trans (by decide)
  have hc22 : Ring.choose (2 : ℤ) 2 = 1 := (choose_int_ofNat 2 2).trans (by decide)
  have hc32 : Ring.choose (3 : ℤ) 2 = 3 := (choose_int_ofNat 3 2).trans (by decide)
  have hc23 : Ring.choose (2 : ℤ) 3 = 0 := (choose_int_ofNat 2 3).trans (by decide)
  have hc33 : Ring.choose (3 : ℤ) 3 = 1 := (choose_int_ofNat 3 3).trans (by decide)
  have hc43 : Ring.choose (4 : ℤ) 3 = 4 := (choose_int_ofNat 4 3).trans (by decide)
  have hs0 : strictSchurCount 1 0 = 0 := strictSchurCount_of_gt (by omega)
  have hs1 : strictSchurCount 1 1 = 0 :=
    strictSchurCount_eq_zero_of_sub_two_mul_nonpos le_rfl le_rfl (by omega)
  have hs12 : strictSchurCount 1 2 = 0 :=
    strictSchurCount_eq_zero_of_sub_two_mul_nonpos le_rfl (by omega) (by omega)
  have hs22 : strictSchurCount 2 2 = 0 :=
    strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) le_rfl (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [reductionObjective_def]
      norm_num [hs0, hs1, hs12, hs22, hc02, hc12, hc22, hc32, hc23, hc33, hc43]

/-- Witness showing that equality `countPPP = S(1, q) + S(q + 1, N)` does not imply that the
restriction to `[1, N]` is a positive two-block coloring: at `t = 2`, `n = 5` (`N = 3`, `q = 1`),
coloring `3` by `0` and `1, 2` by `1` on `[-1, 3]` satisfies `posColorZeroCount Δ = 1 ≤ 3 / 2` and
`countPPP (-1) 3 Δ = 0 = S(1, 1) + S(2, 3)` while violating `IsPosTwoBlockColoring 1 Δ`. -/
theorem countPPP_eq_not_only_if_posTwoBlock :
    ∃ Δ : ↥(Finset.Icc (-1) 3) → Fin 2,
      Δ ⟨3, by decide⟩ = 0 ∧
        Δ ⟨1, by decide⟩ = 1 ∧
        Δ ⟨2, by decide⟩ = 1 ∧
        posColorZeroCount Δ = 1 ∧
        (posColorZeroCount Δ : ℚ) ≤ ((5 - 2 : ℤ) : ℚ) / 2 ∧
        ¬ IsPosTwoBlockColoring 1 Δ ∧
        countPPP (-1) 3 Δ = strictSchurCount 1 1 + strictSchurCount 2 3 := by
  let Δ : ↥(Finset.Icc (-1) 3) → Fin 2 := fun x ↦ if (x : ℤ) = 3 then 0 else 1
  have hC₀ : colorClass (-1) 3 Δ 0 ∩ Finset.Icc 1 3 = Finset.Icc 3 3 := by
    ext x
    simp only [Finset.mem_inter, mem_colorClass, Finset.mem_Icc, Δ]
    constructor
    · rintro ⟨⟨_, hΔ⟩, _, _⟩
      split_ifs at hΔ with hx3
      · omega
      · cases hΔ
    · exact fun hx ↦ ⟨⟨⟨by omega, by omega⟩, by simp [show x = 3 by omega]⟩, by omega, by omega⟩
  have hC₁ : colorClass (-1) 3 Δ 1 ∩ Finset.Icc 1 3 = Finset.Icc 1 2 := by
    ext x
    simp only [Finset.mem_inter, mem_colorClass, Finset.mem_Icc, Δ]
    constructor
    · rintro ⟨⟨_, hΔ⟩, _, _⟩
      split_ifs at hΔ with hEq
      · cases hΔ
      · omega
    · exact fun hx ↦ ⟨⟨⟨by omega, by omega⟩, by simp [show x ≠ 3 by omega]⟩, by omega, by omega⟩
  have hq : posColorZeroCount Δ = 1 := by
    rw [posColorZeroCount_eq_card_inter, hC₀, Int.card_Icc_of_le 3 3 (by omega)]; omega
  refine ⟨Δ, rfl, rfl, rfl, hq, by rw [hq]; norm_num, ?_, ?_⟩
  · rw [isPosTwoBlockColoring_iff]
    intro h
    have h1 := h ⟨1, by decide⟩ (show (0 : ℤ) < 1 by omega)
    dsimp only [Δ] at h1; revert h1; decide
  · rw [countPPP_eq_add_setStrictSchurCount, hC₀, hC₁, setStrictSchurCount_Icc,
      setStrictSchurCount_Icc,
      strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) le_rfl (by omega),
      strictSchurCount_eq_zero_of_sub_two_mul_nonpos le_rfl (by omega) (by omega),
      strictSchurCount_eq_zero_of_sub_two_mul_nonpos le_rfl le_rfl (by omega),
      strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) (by omega) (by omega)]

/-- Witness at `t = 2`, `n = 4` (`N = 2`, `a = 0`, `ε = 1`, `q = 0`) contrasting the literal
assignment `Δ(0) = ε = 1` (`fun _ ↦ 1` on `[-1, 2]`, which yields `13` monochromatic strict Schur
triples instead of `reductionObjective 2 2 0 1 0 = 6`) against `canonicalMixedColoring 2 4 0 1 0`
(which sets `Δ(0) = 1 - ε = 0` and attains `6 = reductionObjective 2 2 0 1 0`). -/
theorem literal_zero_color_eps_discrepancy :
    let Δ_lit : ↥(Finset.Icc (-1) 2) → Fin 2 := fun _ ↦ 1
    negColorZeroCount Δ_lit = 0 ∧
      posColorZeroCount Δ_lit = 0 ∧
      IsPosTwoBlockColoring 0 Δ_lit ∧
      Δ_lit ⟨0, by decide⟩ = 1 ∧
      zeroColorParam Δ_lit = 0 ∧
      (monoStrictSchurCount (-1) 2 Δ_lit : ℤ) = 13 ∧
      reductionObjective 2 2 0 1 0 = 6 ∧
      (monoStrictSchurCount (-1) 2 Δ_lit : ℤ) ≠ reductionObjective 2 2 0 1 0 ∧
      canonicalMixedColoring 2 4 0 1 0 ⟨0, by decide⟩ = 0 ∧
      zeroColorParam (canonicalMixedColoring 2 4 0 1 0) = 1 ∧
      (monoStrictSchurCount (1 - 2) (4 - 2) (canonicalMixedColoring 2 4 0 1 0) : ℤ) = 6 ∧
      (monoStrictSchurCount (1 - 2) (4 - 2) (canonicalMixedColoring 2 4 0 1 0) : ℤ) =
        reductionObjective 2 2 0 1 0 := by
  intro Δ_lit
  obtain ⟨hg000, -, -, -, hg010, -, -, -⟩ := reductionObjective_two_two_vals
  have hlit_claims :
      ∀ a b : ℤ, a = 1 - 2 → b = 4 - 2 →
        let Δ' : ↥(Finset.Icc a b) → Fin 2 := fun _ ↦ 1
        negColorZeroCount Δ' = 0 ∧ posColorZeroCount Δ' = 0 ∧ IsPosTwoBlockColoring 0 Δ' ∧
          zeroColorParam Δ' = 0 ∧ (monoStrictSchurCount a b Δ' : ℤ) = 13 := by
    rintro _ _ rfl rfl Δ'
    have hΔ' : Δ' = canonicalMixedColoring 2 4 0 0 0 := by
      ext x
      have hx := Finset.mem_Icc.mp x.2
      simp only [Δ', canonicalMixedColoring_apply]
      split_ifs <;> omega
    rw [hΔ']
    exact ⟨negColorZeroCount_canonicalMixedColoring (t := 2) (n := 4) (by omega) le_rfl (by omega)
        0 0,
      posColorZeroCount_canonicalMixedColoring (t := 2) (n := 4) (by omega) le_rfl (by omega) 0 0,
      isPosTwoBlockColoring_canonicalMixedColoring 2 4 0 0 0,
      zeroColorParam_canonicalMixedColoring (t := 2) (n := 4) (by omega) (by omega) (by simp) 0 0,
      (monoStrictSchurCount_canonicalMixedColoring (t := 2) (n := 4) (a := 0) (ε := 0) (q := 0)
        (by omega) (by omega) (by simp) le_rfl (by omega) le_rfl (by omega)).trans hg000⟩
  obtain ⟨hneg_lit, hpos_cnt_lit, hpos_lit, hzero_lit, hlit_count⟩ :=
    hlit_claims (-1) 2 (by omega) (by omega)
  have hcan_count :
      (monoStrictSchurCount (1 - 2) (4 - 2) (canonicalMixedColoring 2 4 0 1 0) : ℤ) = 6 :=
    (monoStrictSchurCount_canonicalMixedColoring (t := 2) (n := 4) (a := 0) (ε := 1) (q := 0)
      (by omega) (by omega) (by simp) le_rfl (by omega) le_rfl (by omega)).trans hg010
  refine ⟨hneg_lit, hpos_cnt_lit, hpos_lit, rfl, hzero_lit, hlit_count, hg010, ?_, by simp,
    zeroColorParam_canonicalMixedColoring (t := 2) (n := 4) (by omega) (by omega) (by simp) 0 0,
    hcan_count, hcan_count.trans hg010.symm⟩
  rw [hlit_count, hg010]; decide

/-- Concrete benchmark in the mixed-sign regime (`t = 2`, `n = 4`, interval `[-1, 2]`):
`M_{-2}(4) = 3`, attained by coloring `{-1, 0}` with `0` and `{1, 2}` with `1`. -/
theorem strictSchurMultiplicity_neg_two_four : strictSchurMultiplicity (-2) 4 = 3 := by
  obtain ⟨hg000, hg001, hg100, hg101, hg010, hg011, hg110, hg111⟩ :=
    reductionObjective_two_two_vals
  have hfl : ⌊((4 - 2 : ℤ) : ℚ) / 2⌋ = 1 := by norm_num
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  have hle : (strictSchurMultiplicity (-2) 4 : ℤ) ≤ 3 := by
    have h := strictSchurMultiplicity_le_reductionObjective (t := 2) (n := 4) (a := 1) (ε := 1)
      (q := 0) (by omega) (by omega) (by simp) (by decide) (by rw [hfl]; decide)
    exact hg110 ▸ h
  have hge : (3 : ℤ) ≤ (strictSchurMultiplicity (-2) 4 : ℤ) := by
    obtain ⟨ε, hε, a, ha, q, hq, heq⟩ :=
      exists_reductionObjective_eq_strictSchurMultiplicity (t := 2) (n := 4) (by omega) (by omega)
    rw [← heq]
    change reductionObjective 2 2 a ε q ≥ 3
    rw [show (2 : ℤ) - 1 = 1 by omega, hIcc] at ha
    rw [hfl, hIcc] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε ha hq
    rcases hε with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hq with rfl | rfl <;> omega
  omega

end

end Papers.arxiv_2604_04553.Int
