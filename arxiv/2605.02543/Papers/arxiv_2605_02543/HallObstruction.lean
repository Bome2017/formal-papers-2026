module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Papers.arxiv_2605_02543.ResidualClaims

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual Hall Obstructions and the Exact Chromatic Bound

This module formalizes the core Section 4 Hall-feasibility argument of `arXiv:2605.02543v1`:
ruling out large Hall obstructions, proving the parametric numerical lemma for `I₁`-indices,
excluding `I₁`-indices and middle-size `I₀`-only obstructions, establishing residual Hall
feasibility above `3k - 1`, and deriving the exact chromatic bound `χ(H) ≥ |C| - 2k + 3`.

## Main declarations

- `Papers.arxiv_2605_02543.IsHallFeasible`, `Papers.arxiv_2605_02543.IsHallBad`:
  Hall-feasibility and Hall-badness for an indexed family of finite available color lists
  `L : ι → Finset C`.
- `Papers.arxiv_2605_02543.no_large_hall_obstruction`: excludes Hall-bad `A ⊆ R.I` with
  `|A| ≥ k + d + 1`.
- `Papers.arxiv_2605_02543.parametric_I1_numerical`: numerical inequality ruling out middle-size
  mixed `I₁`/`I₀` obstructions.
- `Papers.arxiv_2605_02543.parametric_I1_exclusion`: excludes `A ∩ R.I1 ≠ ∅` for Hall-bad
  `A ⊆ R.I` with `3 ≤ |A| ≤ k + d`.
- `Papers.arxiv_2605_02543.no_middle_I0_parametric`: excludes Hall-bad `A ⊆ R.I0` with
  `3 ≤ |A| ≤ k + d`.
- `Papers.arxiv_2605_02543.residual_hall_feasible_parametric`: proves `IsHallFeasible R.L R.I`
  when `|C| = 3k - 1 + d` (`d ≥ 1`) and `χ ≤ |C| - 2k + 2`.
- `Papers.arxiv_2605_02543.exact_nguyen_chromatic`: proves
  `(|C| - 2k + 3 : ℕ∞) ≤ H.chromaticNumber` for every minimal `(C, k)`-inextensible graph `H`
  admitting a good template with `|C| ≥ 3k`.

## Source correspondence

- `main.tex`:
  - Section 4, Definition (Hall-feasible family): `IsHallFeasible`, `IsHallBad`.
  - Section 4, Theorem `\ref{thm:no-large-hall-obstruction}`: `no_large_hall_obstruction`.
  - Section 4, Lemma `\ref{lem:parametric-I1-numerical}`: `parametric_I1_numerical`.
  - Section 4, Theorem `\ref{thm:parametric-I1-exclusion}`: `parametric_I1_exclusion`.
  - Section 4, Theorem `\ref{thm:no-middle-I0-parametric}`: `no_middle_I0_parametric`.
  - Section 4, Theorem `\ref{thm:residual-hall-feasible-parametric}`:
    `residual_hall_feasible_parametric`.
  - Section 4, Theorem `\ref{thm:exact-nguyen-chromatic}`: `exact_nguyen_chromatic`.

## Formalization Notes

Note that Lemma `\ref{lem:nguyen-claim410}` uses the Section 4 standing bound `|C| ≥ 3k - 1`.
Otherwise Section 4 introduces no additional discrepancies beyond Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section HallObstructions

/-- A family of finite color lists `L_i` indexed by `i ∈ I` is Hall-feasible if every
subfamily `A ⊆ I` satisfies `|A| ≤ |⋃_{i ∈ A} L_i|`. -/
def IsHallFeasible {ι C : Type*} [DecidableEq C] (L : ι → Finset C) (I : Finset ι) : Prop :=
  ∀ A : Finset ι, A ⊆ I → A.card ≤ (A.biUnion L).card

theorem isHallFeasible_iff {ι C : Type*} [DecidableEq C] (L : ι → Finset C) (I : Finset ι) :
    IsHallFeasible L I ↔ ∀ A : Finset ι, A ⊆ I → A.card ≤ (A.biUnion L).card :=
  Iff.rfl

/-- A subfamily `A` is Hall-bad for `L` if `|⋃_{i ∈ A} L_i| < |A|`. -/
def IsHallBad {ι C : Type*} [DecidableEq C] (L : ι → Finset C) (A : Finset ι) : Prop :=
  (A.biUnion L).card < A.card

theorem isHallBad_iff {ι C : Type*} [DecidableEq C] (L : ι → Finset C) (A : Finset ι) :
    IsHallBad L A ↔ (A.biUnion L).card < A.card :=
  Iff.rfl

theorem isHallFeasible_iff_forall_not_isHallBad {ι C : Type*} [DecidableEq C]
    (L : ι → Finset C) (I : Finset ι) :
    IsHallFeasible L I ↔ ∀ A : Finset ι, A ⊆ I → ¬ IsHallBad L A := by
  simp only [isHallFeasible_iff, isHallBad_iff, not_lt]

/-- **No large Hall obstruction**: when `|C| = 3k - 1 + d` (`k ≥ 1`) and `χ ≤ |C| - 2k + 2`,
there is no Hall-bad subfamily `A ⊆ R.I` with `|A| ≥ k + d + 1`. -/
theorem no_large_hall_obstruction {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : SimpleGraph V} {k d χ : ℕ} (hk : 1 ≤ k) (hCd : Fintype.card C = 3 * k - 1 + d)
    (hχ : χ ≤ Fintype.card C - 2 * k + 2) {T : Template H C} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) {A : Finset (Fin χ)} (hAI : A ⊆ R.I)
    (hA_card : k + d + 1 ≤ A.card) :
    ¬ IsHallBad R.L A := by
  intro hbad
  have hC : 3 * k - 1 ≤ Fintype.card C := by omega
  obtain ⟨J, -, -, hJ_card, hJ_L⟩ := R.claim410 hk hχ hC
  have hJ_kd : J.card ≤ k + d := by omega
  have hex : ∃ i ∈ A, i ∉ J := by
    by_contra hnone
    push Not at hnone
    have hle := Finset.card_le_card (fun i hi ↦ hnone i hi)
    omega
  obtain ⟨i, hiA, hiJ⟩ := hex
  have hiI : i ∈ R.I := hAI hiA
  have hLi : R.I.card ≤ (R.L i).card := hJ_L i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)
  have hA_le_I : A.card ≤ R.I.card := Finset.card_le_card hAI
  have hL_le_un : (R.L i).card ≤ (A.biUnion R.L).card :=
    Finset.card_le_card (Finset.subset_biUnion_of_mem R.L hiA)
  have hbad' : (A.biUnion R.L).card < A.card := hbad
  omega

/-- **Parametric numerical inequality**: for integers `k, d, r, t', a` and natural `b ≥ 1`
with `d ≥ 0`, `r ≤ k + d`, `1 ≤ t' ≤ r - d - 2`, `a + b = r`, and integers `1 ≤ t_j` (`j : Fin b`),
setting `A = k + d - r + t'`, `M = r - d - 1 - t'`, and `T = ∑ j, t_j`, we have
`a * A + ∑ j, max (t_j * (t' + T + d - 1)) (A + t_j * (t_j - M)) ≥ k * t'`. -/
theorem parametric_I1_numerical {k d r t' a : ℤ} {b : ℕ}
    (hd : 0 ≤ d) (hrk : r ≤ k + d) (ht1 : 1 ≤ t') (htr : t' ≤ r - d - 2)
    (hb1 : 1 ≤ b) (hab : a + b = r) (tSeq : Fin b → ℤ)
    (ht_pos : ∀ j, 1 ≤ tSeq j) :
    let A : ℤ := k + d - r + t'
    let M : ℤ := r - d - 1 - t'
    let T : ℤ := ∑ j : Fin b, tSeq j
    a * A + ∑ j : Fin b, max (tSeq j * (t' + T + d - 1)) (A + tSeq j * (tSeq j - M)) ≥
      k * t' := by
  intro A M T
  have hsum_max_ge :
      max (∑ j : Fin b, tSeq j * (t' + T + d - 1))
          (∑ j : Fin b, (A + tSeq j * (tSeq j - M))) ≤
        ∑ j : Fin b, max (tSeq j * (t' + T + d - 1)) (A + tSeq j * (tSeq j - M)) :=
    max_le
      (Finset.sum_le_sum fun j _ ↦ le_max_left _ _)
      (Finset.sum_le_sum fun j _ ↦ le_max_right _ _)
  let D1 : ℤ := a * A + T * (t' + T + d - 1) - k * t'
  let D2 : ℤ := a * A + ∑ j : Fin b, (A + tSeq j * (tSeq j - M)) - k * t'
  have hD1_or_D2 : 0 ≤ D1 ∨ 0 ≤ D2 := by
    let n : ℤ := k + d - r
    have hn_nn : 0 ≤ n := by linarith
    have hA_eq : A = n + t' := by dsimp [A, n]
    have hr_eq : r = M + d + t' + 1 := by dsimp [M]; ring
    have ha_eq : a = M + d + t' + 1 - b := by linarith
    have hT_ge_b : (b : ℤ) ≤ T := by
      have h1 : (b : ℤ) = ∑ _j : Fin b, (1 : ℤ) := by simp
      rw [h1]
      exact Finset.sum_le_sum fun j _ ↦ ht_pos j
    have hT_ge_1 : 1 ≤ T := le_trans (by exact_mod_cast hb1) hT_ge_b
    have hM_ge_1 : 1 ≤ M := by dsimp [M]; linarith
    have hD1_eq : D1 = n * (M + d + 1 - b) + T * (T + d - 1) + t' * (T + d - b) := by
      dsimp [D1]
      rw [hA_eq, ha_eq]
      have hk_eq : k = n + M + t' + 1 := by linarith
      rw [hk_eq]
      ring
    have hD2_eq : D2 = n * (M + d + 1) + d * t' + ∑ j : Fin b, tSeq j * (tSeq j - M) := by
      dsimp [D2]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hA_eq, ha_eq]
      have hk_eq : k = n + M + t' + 1 := by linarith
      rw [hk_eq]
      ring
    by_cases hcase : (b : ℤ) ≤ M + d + 1
    · left
      rw [hD1_eq]
      have hterm1 : 0 ≤ n * (M + d + 1 - b) := mul_nonneg hn_nn (by linarith)
      have hterm2 : 0 ≤ T * (T + d - 1) := mul_nonneg (by linarith) (by linarith)
      have hterm3 : 0 ≤ t' * (T + d - b) := mul_nonneg (by linarith) (by linarith)
      linarith
    · push Not at hcase
      by_cases hD1_nn : 0 ≤ D1
      · exact Or.inl hD1_nn
      · right
        push Not at hD1_nn
        let B : ℤ := (b : ℤ) - M - d - 1
        have hB_pos : 0 < B := by dsimp [B]; linarith
        have hterm3 : 0 ≤ t' * (T + d - b) := mul_nonneg (by linarith) (by linarith)
        have hnB_gt : T * (T + d - 1) < n * B := by
          have h1 : n * (M + d + 1 - b) = - (n * B) := by dsimp [B]; ring
          linarith
        have hM_nn : 0 ≤ M + d + 1 := by linarith
        have hnB_mul : T * (T + d - 1) * (M + d + 1) < n * B * (M + d + 1) :=
          mul_lt_mul_of_pos_right hnB_gt (by linarith)
        have hquad : (M - 1) * B ≤ (T + d - 1) * (M + d + 1) := by
          have hT_ge : M + d + 1 + B ≤ T := by dsimp [B]; linarith
          have h1 : M + 2 * d + B ≤ T + d - 1 := by linarith
          have h2 : (M + 2 * d + B) * (M + d + 1) ≤ (T + d - 1) * (M + d + 1) :=
            mul_le_mul_of_nonneg_right h1 hM_nn
          have h3 : 0 ≤ (M + 2 * d) * (M + d + 1) := mul_nonneg (by linarith) hM_nn
          have h4 : B * (M - 1) ≤ B * (M + d + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hB_pos)
          nlinarith
        have hTquad : T * ((M - 1) * B) ≤ T * ((T + d - 1) * (M + d + 1)) :=
          mul_le_mul_of_nonneg_left hquad (by linarith)
        have hB_nM : B * (T * (M - 1)) < B * (n * (M + d + 1)) := by
          linarith [show T * ((M - 1) * B) = B * (T * (M - 1)) by ring,
            show T * ((T + d - 1) * (M + d + 1)) = T * (T + d - 1) * (M + d + 1) by ring,
            show n * B * (M + d + 1) = B * (n * (M + d + 1)) by ring]
        have hn_gt_TM : T * (M - 1) < n * (M + d + 1) := by
          by_contra hle
          push Not at hle
          have hle2 := mul_le_mul_of_nonneg_left hle (le_of_lt hB_pos)
          linarith
        have hsum_term : -(T * (M - 1)) ≤ ∑ j : Fin b, tSeq j * (tSeq j - M) := by
          have hterm : ∀ j : Fin b, -(tSeq j * (M - 1)) ≤ tSeq j * (tSeq j - M) := fun j ↦ by
            have hj1 := ht_pos j
            nlinarith
          have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
          have hsum_neg : ∑ j : Fin b, -(tSeq j * (M - 1)) = -(T * (M - 1)) := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          linarith
        have hdt : 0 ≤ d * t' := mul_nonneg hd (by linarith)
        rw [hD2_eq]
        linarith
  have hsum_eq1 : ∑ j : Fin b, tSeq j * (t' + T + d - 1) = T * (t' + T + d - 1) := by
    rw [← Finset.sum_mul]
  rcases hD1_or_D2 with h1 | h2
  · have hstep : k * t' ≤ a * A + ∑ j : Fin b, tSeq j * (t' + T + d - 1) := by
      rw [hsum_eq1]
      dsimp [D1] at h1
      linarith
    exact hstep.trans (Int.add_le_add_left ((le_max_left _ _).trans hsum_max_ge) _)
  · have hstep : k * t' ≤ a * A + ∑ j : Fin b, (A + tSeq j * (tSeq j - M)) := by
      dsimp [D2] at h2
      linarith
    exact hstep.trans (Int.add_le_add_left ((le_max_right _ _).trans hsum_max_ge) _)

private lemma residual_yi_lower {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : SimpleGraph V} {k d χ : ℕ} (hCd : Fintype.card C = 3 * k - 1 + d)
    {T : Template H C} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) {A : Finset (Fin χ)} (hAI : A ⊆ R.I)
    (hbad : IsHallBad R.L A) {i : Fin χ} (hiA : i ∈ A) :
    (k : ℤ) + d - A.card + R.t' + (T.S ∩ S i).card + R.pVal i ≤ R.y i := by
  have hiI : i ∈ R.I := hAI hiA
  have hL_le : (R.L i).card ≤ A.card - 1 := by
    have h1 : (R.L i).card ≤ (A.biUnion R.L).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem R.L hiA)
    have h2 : (A.biUnion R.L).card < A.card := hbad
    omega
  have hL_ge : (Fintype.card C : ℤ) - (2 * k - R.t' - (T.S ∩ S i).card - R.pVal i) - R.y i ≤
      (R.L i).card := by
    have hbi : ((R.Y i).biUnion T.F).card ≤ R.y i := by
      rw [R.y_eq]
      have hdisj : Disjoint (R.Y i) T.S := by
        have hsub := R.Y_sub_P i
        rw [R.P_eq i] at hsub
        exact Finset.disjoint_left.mpr fun v hv hS ↦ (Finset.mem_sdiff.mp (hsub hv)).2 hS
      rw [Template.forbiddenWeight_eq_sum_of_disjoint T hdisj]
      exact Finset.card_biUnion_le
    have hcard_sdiff : (R.L i).card =
        Fintype.card C - (R.c3UsedOutside i ∪ (R.Y i).biUnion T.F).card := by
      rw [R.L_eq, ← Finset.card_univ]
      exact Finset.card_sdiff_of_subset (Finset.subset_univ _)
    have hcard_un : (R.c3UsedOutside i ∪ (R.Y i).biUnion T.F).card ≤
        (R.c3UsedOutside i).card + ((R.Y i).biUnion T.F).card :=
      Finset.card_union_le _ _
    have hcout := R.c3UsedOutside_card i hiI
    have hSi_le : (T.S ∩ S i).card ≤ T.S.card := Finset.card_le_card Finset.inter_subset_left
    have hpi_le : R.pVal i ≤ R.p := by
      rw [R.p_eq]
      exact Finset.single_le_sum (f := R.pVal) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hSpt' := R.S_add_p_add_t'
    have h2k_ge : (T.S ∩ S i).card + R.pVal i + R.t' ≤ 2 * k := by omega
    have hnat : Fintype.card C ≤
        (R.L i).card + (2 * k - R.t' - (T.S ∩ S i).card - R.pVal i) + R.y i := by omega
    omega
  have hk1 : 1 ≤ k := by
    have h := R.y_lt i hiI
    omega
  have hC_z : (Fintype.card C : ℤ) = 3 * k - 1 + d := by
    have h3k1 : 1 ≤ 3 * k := by omega
    have hz : (Fintype.card C : ℤ) = ((3 * k - 1 : ℕ) : ℤ) + d := by exact_mod_cast hCd
    rwa [Int.ofNat_sub h3k1] at hz
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hiA⟩
  have hL_le_z : ((R.L i).card : ℤ) ≤ (A.card : ℤ) - 1 := by
    have hz : ((R.L i).card : ℤ) ≤ ((A.card - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hL_le
    rwa [Int.ofNat_sub hA_pos] at hz
  linarith

/-- **Exclusion of `I₁`-indices from small Hall-bad families**: when `|C| = 3k - 1 + d` and
`A ⊆ R.I` is Hall-bad with `|A| ≤ k + d`, `A` is disjoint from `R.I1`. -/
theorem parametric_I1_exclusion {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : SimpleGraph V} {k d χ : ℕ} (hCd : Fintype.card C = 3 * k - 1 + d)
    {T : Template H C} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) {A : Finset (Fin χ)} (hAI : A ⊆ R.I)
    (hbad : IsHallBad R.L A) (hAkd : A.card ≤ k + d) :
    Disjoint A R.I1 := by
  rw [Finset.disjoint_left]
  intro i₀ hi₀A hi₀1
  let B : Finset (Fin χ) := A ∩ R.I1
  let A0 : Finset (Fin χ) := A ∩ R.I0
  have hi₀B : i₀ ∈ B := Finset.mem_inter.mpr ⟨hi₀A, hi₀1⟩
  have hb1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨i₀, hi₀B⟩
  have hI01_disj : Disjoint R.I0 R.I1 := Finset.disjoint_left.mpr fun j hj0 hj1 ↦
    (Finset.mem_sdiff.mp (R.I1_eq ▸ hj1)).2 (Finset.mem_union_left _ hj0)
  have hAB_disj : Disjoint A0 B :=
    hI01_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hAB_un : A0 ∪ B = A := by
    ext i
    simp only [A0, B, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hiA
      have hiI : i ∈ R.I0 ∪ R.I1 := R.I_eq ▸ hAI hiA
      rcases Finset.mem_union.mp hiI with hi0 | hi1
      · exact Or.inl ⟨hiA, hi0⟩
      · exact Or.inr ⟨hiA, hi1⟩
  have hab_nat : A0.card + B.card = A.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_un]
  have hyi_low : ∀ i ∈ A, (k : ℤ) + d - A.card + R.t' + (T.S ∩ S i).card + R.pVal i ≤ R.y i :=
    fun i hi ↦ residual_yi_lower hCd R hAI hbad hi
  have hx_A0 : ∀ i ∈ A0, (k : ℤ) + d - A.card + R.t' ≤ R.x i := fun i hi ↦ by
    have hiA : i ∈ A := (Finset.mem_inter.mp hi).1
    have hi0 : i ∈ R.I0 := (Finset.mem_inter.mp hi).2
    have hxy := R.x_eq_y_I0 i hi0
    have hyl := hyi_low i hiA
    have hnn1 : (0 : ℤ) ≤ (T.S ∩ S i).card := Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ R.pVal i := Int.natCast_nonneg _
    linarith
  have hk1 : 1 ≤ k := by
    have h := R.y_lt i₀ (hAI hi₀A)
    omega
  have ht_pos_B : ∀ i ∈ B, 1 ≤ R.tVal i := fun i hiB ↦ by
    have hi1 : i ∈ R.I1 := (Finset.mem_inter.mp hiB).2
    have hi_not0 : i ∉ R.I0 := fun h0 ↦
      (Finset.mem_sdiff.mp (R.I1_eq ▸ hi1)).2 (Finset.mem_union_left _ h0)
    have hne : R.tVal i ≠ 0 := fun h0 ↦
      hi_not0 (R.I0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    omega
  have hx_B1 : ∀ i ∈ B, (k : ℤ) + d - A.card + R.t' +
      (R.tVal i : ℤ) * (R.t' - A.card + d + R.tVal i + 1) ≤ R.x i := fun i hiB ↦ by
    have hiA : i ∈ A := (Finset.mem_inter.mp hiB).1
    have hi1 : i ∈ R.I1 := (Finset.mem_inter.mp hiB).2
    obtain ⟨j₀, -, -, hmul⟩ := R.Y_min_I1 i hi1
    have hwx : (R.tVal i + 1) * R.y i ≤ R.x i + R.tVal i * k := by
      rw [R.y_eq i, ← R.x_spec i]
      exact hmul
    have hwx_z : ((R.tVal i : ℤ) + 1) * R.y i ≤ R.x i + R.tVal i * k := by exact_mod_cast hwx
    have hyl := hyi_low i hiA
    have hpi_ge : (R.tVal i : ℤ) ≤ R.pVal i := by
      have h := R.q_add_t i
      omega
    have hyl' : (k : ℤ) + d - A.card + R.t' + R.tVal i ≤ R.y i := by
      have hnn : (0 : ℤ) ≤ (T.S ∩ S i).card := Int.natCast_nonneg _
      linarith
    have hti_nn : (0 : ℤ) ≤ (R.tVal i : ℤ) + 1 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hyl' hti_nn
    linarith
  let Tsum : ℤ := ∑ i ∈ B, (R.tVal i : ℤ)
  have hTsum_le_s1 : Tsum ≤ R.s1 := by
    rw [R.s1_eq]
    have hsub : B ⊆ R.I1 := Finset.inter_subset_right
    have hnat := Finset.sum_le_sum_of_subset (f := R.tVal) hsub
    have hz : ((∑ i ∈ B, R.tVal i : ℕ) : ℤ) ≤ (∑ i ∈ R.I1, R.tVal i : ℕ) :=
      Int.ofNat_le.mpr hnat
    simpa only [Tsum, Nat.cast_sum] using hz
  have hx_B2 : ∀ i ∈ B, (R.tVal i : ℤ) * (R.t' + Tsum + d - 1) ≤ R.x i := fun i hiB ↦ by
    have hiA : i ∈ A := (Finset.mem_inter.mp hiB).1
    have h48 := R.claim48 (hAI hiA)
    have hC_z : (Fintype.card C : ℤ) = 3 * k - 1 + d := by
      have h3k1 : 1 ≤ 3 * k := by omega
      have hz : (Fintype.card C : ℤ) = ((3 * k - 1 : ℕ) : ℤ) + d := by exact_mod_cast hCd
      rwa [Int.ofNat_sub h3k1] at hz
    have hti_nn : (0 : ℤ) ≤ R.tVal i := Int.natCast_nonneg _
    have hnn1 : (0 : ℤ) ≤ (T.S ∩ S i).card := Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ R.qVal i := Int.natCast_nonneg _
    have hle : (R.t' : ℤ) + Tsum + d - 1 ≤
        (Fintype.card C : ℤ) - 3 * k + R.t' + R.s1 + (T.S ∩ S i).card + R.qVal i := by
      linarith
    exact (mul_le_mul_of_nonneg_left hle hti_nn).trans h48
  have ht'_pos : (1 : ℤ) ≤ R.t' := by exact_mod_cast R.t'_pos
  have ht'_range : (R.t' : ℤ) ≤ (A.card : ℤ) - d - 2 := by
    have hiA := hi₀A
    have hy_lt := R.y_lt i₀ (hAI hiA)
    have hyl := hyi_low i₀ hiA
    have hpi_ge : 1 ≤ R.pVal i₀ := by
      have h1 := ht_pos_B i₀ hi₀B
      have h2 := R.q_add_t i₀
      omega
    have hnn : (0 : ℤ) ≤ (T.S ∩ S i₀).card := Int.natCast_nonneg _
    linarith
  let e := B.equivFin
  let tSeq : Fin B.card → ℤ := fun j ↦ (R.tVal (e.symm j).1 : ℤ)
  have hT_eq : (∑ j : Fin B.card, tSeq j) = Tsum := by
    dsimp only [Tsum, tSeq]
    rw [← Finset.sum_coe_sort B (fun i ↦ (R.tVal i : ℤ))]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
  have hnum := parametric_I1_numerical (k := k) (d := d) (r := A.card) (t' := R.t')
    (a := A0.card) (b := B.card) (Int.natCast_nonneg d)
    (by exact_mod_cast hAkd) ht'_pos ht'_range hb1 (by exact_mod_cast hab_nat) tSeq
    (fun j ↦ Int.ofNat_le.mpr (ht_pos_B (e.symm j).1 (e.symm j).2))
  have hA_low : (A0.card : ℤ) * ((k : ℤ) + d - A.card + R.t') ≤
      ∑ i ∈ A0, (R.x i : ℤ) := by
    have h1 := Finset.sum_le_sum fun i hi ↦ hx_A0 i hi
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hB_low : ∑ j : Fin B.card,
      max (tSeq j * (R.t' + (∑ m : Fin B.card, tSeq m) + d - 1))
        ((k : ℤ) + d - A.card + R.t' + tSeq j * (tSeq j - (A.card - d - 1 - R.t'))) ≤
      ∑ i ∈ B, (R.x i : ℤ) := by
    have h1 : ∀ j : Fin B.card,
        max (tSeq j * (R.t' + Tsum + d - 1))
          ((k : ℤ) + d - A.card + R.t' + tSeq j * (tSeq j - (A.card - d - 1 - R.t'))) ≤
        (R.x (e.symm j).1 : ℤ) := fun j ↦ by
      refine max_le (hx_B2 (e.symm j).1 (e.symm j).2) ?_
      have h2 := hx_B1 (e.symm j).1 (e.symm j).2
      have heq : (R.t' : ℤ) - A.card + d + R.tVal (e.symm j).1 + 1 =
          R.tVal (e.symm j).1 - (A.card - d - 1 - R.t') := by ring
      have h2' : (k : ℤ) + d - A.card + R.t' +
          (R.tVal (e.symm j).1 : ℤ) * (R.tVal (e.symm j).1 - (A.card - d - 1 - R.t')) ≤
          R.x (e.symm j).1 := by
        rw [← heq]
        exact h2
      simpa only [tSeq] using h2'
    have hsum1 : ∑ j : Fin B.card,
        max (tSeq j * (R.t' + (∑ m : Fin B.card, tSeq m) + d - 1))
          ((k : ℤ) + d - A.card + R.t' + tSeq j * (tSeq j - (A.card - d - 1 - R.t'))) ≤
        ∑ j : Fin B.card, (R.x (e.symm j).1 : ℤ) := by
      rw [hT_eq]
      exact Finset.sum_le_sum fun j _ ↦ h1 j
    have hsum_eq : ∑ j : Fin B.card, (R.x (e.symm j).1 : ℤ) = ∑ i ∈ B, (R.x i : ℤ) := by
      rw [← Finset.sum_coe_sort B (fun i ↦ (R.x i : ℤ))]
      exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
    linarith
  have hsum_A : ∑ i ∈ A, (R.x i : ℤ) ≤ ∑ i : Fin χ, (R.x i : ℤ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset (f := R.x) (Finset.subset_univ A)
  have hsum_AB : ∑ i ∈ A0, (R.x i : ℤ) + ∑ i ∈ B, (R.x i : ℤ) = ∑ i ∈ A, (R.x i : ℤ) := by
    rw [← Finset.sum_union hAB_disj, hAB_un]
  have hsum_lt : (∑ i : Fin χ, (R.x i : ℤ)) < k * R.t' := by exact_mod_cast R.sum_x_lt
  linarith

/-- **No small `I₀`-only Hall obstruction**: when `|C| = 3k - 1 + d`, there is no Hall-bad
subfamily `A ⊆ R.I0` with `|A| ≤ k + d`. -/
theorem no_middle_I0_parametric {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : SimpleGraph V} {k d χ : ℕ} (hCd : Fintype.card C = 3 * k - 1 + d)
    {T : Template H C} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) {A : Finset (Fin χ)} (hAI0 : A ⊆ R.I0)
    (hAkd : A.card ≤ k + d) :
    ¬ IsHallBad R.L A := by
  intro hbad
  have hAI : A ⊆ R.I := hAI0.trans (R.I_eq ▸ Finset.subset_union_left)
  have ht'_pos : (1 : ℤ) ≤ R.t' := by exact_mod_cast R.t'_pos
  have hA_pos : 0 < A.card := lt_of_le_of_lt (Nat.zero_le _) hbad
  obtain ⟨i₀, hi₀A⟩ := Finset.card_pos.mp hA_pos
  have hx_low : ∀ i ∈ A, (k : ℤ) + d - A.card + R.t' ≤ R.x i := fun i hiA ↦ by
    have hyl := residual_yi_lower hCd R hAI hbad hiA
    have hxy := R.x_eq_y_I0 i (hAI0 hiA)
    have hnn1 : (0 : ℤ) ≤ (T.S ∩ S i).card := Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ R.pVal i := Int.natCast_nonneg _
    linarith
  have hsum_A : (A.card : ℤ) * ((k : ℤ) + d - A.card + R.t') ≤ ∑ i ∈ A, (R.x i : ℤ) := by
    have h1 := Finset.sum_le_sum fun i hi ↦ hx_low i hi
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hquad : (k : ℤ) * R.t' ≤ (A.card : ℤ) * ((k : ℤ) + d - A.card + R.t') := by
    by_cases hAk : k ≤ A.card
    · have h1 : 0 ≤ (A.card : ℤ) * ((k : ℤ) + d - A.card) :=
        mul_nonneg (Int.natCast_nonneg _) (by omega)
      have h2 : 0 ≤ ((A.card : ℤ) - k) * R.t' :=
        mul_nonneg (by omega) (le_trans zero_le_one ht'_pos)
      linarith [show (A.card : ℤ) * ((k : ℤ) + d - A.card + R.t') - (k : ℤ) * R.t' =
        (A.card : ℤ) * ((k : ℤ) + d - A.card) + ((A.card : ℤ) - k) * R.t' by ring]
    · have hy_lt := R.y_lt i₀ (hAI hi₀A)
      have hyl := residual_yi_lower hCd R hAI hbad hi₀A
      have ht'_upper : (R.t' : ℤ) ≤ (A.card : ℤ) - d - 1 := by
        have hnn1 : (0 : ℤ) ≤ (T.S ∩ S i₀).card := Int.natCast_nonneg _
        have hnn2 : (0 : ℤ) ≤ R.pVal i₀ := Int.natCast_nonneg _
        linarith
      have hk_gt_r : (0 : ℤ) < (k : ℤ) - A.card := by omega
      have hstep : ((k : ℤ) - A.card) * R.t' ≤ ((k : ℤ) - A.card) * ((A.card : ℤ) - d - 1) :=
        mul_le_mul_of_nonneg_left ht'_upper (le_of_lt hk_gt_r)
      have hdiff_id : (A.card : ℤ) * ((k : ℤ) + d - A.card) -
          ((k : ℤ) - A.card) * ((A.card : ℤ) - d - 1) =
          (k : ℤ) * (d + 1) - A.card := by ring
      have hk_pos : (0 : ℤ) < k := by omega
      have hr_pos : 0 ≤ (A.card : ℤ) - d - 1 := by linarith
      have hd1 : (A.card : ℤ) ≤ (k : ℤ) * (d + 1) := by
        nlinarith [show (1 : ℤ) ≤ d + 1 by omega]
      linarith [show (A.card : ℤ) * ((k : ℤ) + d - A.card + R.t') - (k : ℤ) * R.t' =
        (A.card : ℤ) * ((k : ℤ) + d - A.card) - ((k : ℤ) - A.card) * R.t' by ring]
  have hsum_le : ∑ i ∈ A, (R.x i : ℤ) ≤ ∑ i : Fin χ, (R.x i : ℤ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset (f := R.x) (Finset.subset_univ A)
  have hsum_lt : (∑ i : Fin χ, (R.x i : ℤ)) < k * R.t' := by exact_mod_cast R.sum_x_lt
  linarith

/-- **Residual Hall feasibility above the exact threshold**: when `|C| = 3k - 1 + d` with
`d ≥ 1`, `1 ≤ k`, and `χ ≤ |C| - 2k + 2`, the residual family `(R.L i)_{i ∈ R.I}` is
Hall-feasible. -/
theorem residual_hall_feasible_parametric {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : SimpleGraph V} {k d χ : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hCd : Fintype.card C = 3 * k - 1 + d) (hχ : χ ≤ Fintype.card C - 2 * k + 2)
    {T : Template H C} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) :
    IsHallFeasible R.L R.I := by
  rw [isHallFeasible_iff_forall_not_isHallBad]
  intro A hAI hbad
  by_cases hA0 : A.card = 0
  · have hlt : (A.biUnion R.L).card < 0 := hA0 ▸ hbad
    omega
  · by_cases hA2 : A.card ≤ 2
    · obtain ⟨i₀, hi₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hi₀I : i₀ ∈ R.I := hAI hi₀A
      have hL_ge2 : 2 ≤ (R.L i₀).card := by
        have hbi : ((R.Y i₀).biUnion T.F).card ≤ R.y i₀ := by
          rw [R.y_eq]
          have hdisj : Disjoint (R.Y i₀) T.S := by
            have hsub := R.Y_sub_P i₀
            rw [R.P_eq i₀] at hsub
            exact Finset.disjoint_left.mpr fun v hv hS ↦ (Finset.mem_sdiff.mp (hsub hv)).2 hS
          rw [Template.forbiddenWeight_eq_sum_of_disjoint T hdisj]
          exact Finset.card_biUnion_le
        have hcard_sdiff : (R.L i₀).card =
            Fintype.card C - (R.c3UsedOutside i₀ ∪ (R.Y i₀).biUnion T.F).card := by
          rw [R.L_eq, ← Finset.card_univ]
          exact Finset.card_sdiff_of_subset (Finset.subset_univ _)
        have hcard_un : (R.c3UsedOutside i₀ ∪ (R.Y i₀).biUnion T.F).card ≤
            (R.c3UsedOutside i₀).card + ((R.Y i₀).biUnion T.F).card :=
          Finset.card_union_le _ _
        have hcout := R.c3UsedOutside_card i₀ hi₀I
        have hy_lt := R.y_lt i₀ hi₀I
        have ht'_pos := R.t'_pos
        have hSi_le : (T.S ∩ S i₀).card ≤ T.S.card := Finset.card_le_card Finset.inter_subset_left
        have hpi_le : R.pVal i₀ ≤ R.p := by
          rw [R.p_eq]
          exact Finset.single_le_sum (f := R.pVal) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hSpt' := R.S_add_p_add_t'
        omega
      have hL_le_un : (R.L i₀).card ≤ (A.biUnion R.L).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem R.L hi₀A)
      have hbad' : (A.biUnion R.L).card < A.card := hbad
      omega
    · by_cases hAkd : A.card ≤ k + d
      · have hdisj := parametric_I1_exclusion hCd R hAI hbad hAkd
        have hAI0 : A ⊆ R.I0 := fun i hi ↦ by
          have hiI : i ∈ R.I0 ∪ R.I1 := R.I_eq ▸ hAI hi
          exact (Finset.mem_union.mp hiI).resolve_right (Finset.disjoint_left.mp hdisj hi)
        exact no_middle_I0_parametric hCd R hAI0 hAkd hbad
      · exact no_large_hall_obstruction hk hCd hχ R hAI (by omega) hbad

/-- **Exact chromatic lower bound from a good template**: if a finite graph `H` admits a good
`k`-template `T` with `k ≥ 1` and `|C| ≥ 3k`, then `(|C| - 2k + 3 : ℕ∞) ≤ H.chromaticNumber`. -/
theorem exact_nguyen_chromatic {V C : Type*} [Fintype V] [Fintype C]
    {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hC : 3 * k ≤ Fintype.card C)
    (T : Template H C) (hT : T.IsGood k) :
    ((Fintype.card C - 2 * k + 3 : ℕ) : ℕ∞) ≤ H.chromaticNumber := by
  classical
  by_contra hlt
  push Not at hlt
  have hχ_le : H.chromaticNumber ≤ ((Fintype.card C - 2 * k + 2 : ℕ) : ℕ∞) := by
    cases h : H.chromaticNumber with
    | top =>
      rw [h] at hlt
      exact absurd hlt (not_lt.mpr le_top)
    | coe r =>
      rw [h] at hlt
      have hr : r < Fintype.card C - 2 * k + 3 := by exact_mod_cast hlt
      exact_mod_cast (by omega : r ≤ Fintype.card C - 2 * k + 2)
  set χ : ℕ := Fintype.card C - 2 * k + 2
  have hcol : H.Colorable χ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ_le
  rcases hcol with ⟨col⟩
  let S : Fin χ → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ col v = i)
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij (((Finset.mem_filter.mp hvi).2).symm.trans (Finset.mem_filter.mp hvj).2)
  have hS_cov : ∀ v : V, ∃ i, v ∈ S i := fun v ↦
    ⟨col v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hS_ind : ∀ i, H.IsIndepSet (S i : Set V) := fun i x hx y hy _ hadj ↦ by
    have hxi : col x = i := (Finset.mem_filter.mp hx).2
    have hyi : col y = i := (Finset.mem_filter.mp hy).2
    exact col.valid hadj (hxi.trans hyi.symm)
  have hC3k1 : 3 * k - 1 ≤ Fintype.card C := by omega
  obtain ⟨R⟩ := exists_residualReduction H k hk hC3k1 T hT χ S hS_disj hS_cov hS_ind
  let d : ℕ := Fintype.card C - (3 * k - 1)
  have hd : 1 ≤ d := by omega
  have hCd : Fintype.card C = 3 * k - 1 + d := by omega
  have hhall : IsHallFeasible R.L R.I :=
    residual_hall_feasible_parametric hk hd hCd le_rfl R
  have hhall_set : ∀ s : Finset (R.I : Set (Fin χ)), s.card ≤ (s.biUnion (fun i ↦ R.L i.1)).card :=
    fun s ↦ by
      let A : Finset (Fin χ) := s.image Subtype.val
      have hAI : A ⊆ R.I := fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
        exact x.2
      have hcard_eq : A.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hbi_eq : s.biUnion (fun i ↦ R.L i.1) = A.biUnion R.L := by
        ext c
        simp only [Finset.mem_biUnion, A, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, hcx⟩
          exact ⟨x.1, ⟨x, hx, rfl⟩, hcx⟩
        · rintro ⟨i, ⟨x, hx, rfl⟩, hcx⟩
          exact ⟨x, hx, hcx⟩
      rw [← hcard_eq, hbi_eq]
      exact hhall A hAI
  obtain ⟨γ, hγ_inj, hγ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : R.I ↦ R.L i.1)).mp hhall_set
  have hcompl_ex : ∀ v : V, v ∉ R.S3 → ∃! i : Fin χ, i ∈ R.I ∧ v ∈ R.Y i := fun v hv ↦ by
    obtain ⟨i, hiI, hvY⟩ := (R.S3_compl v).mp hv
    refine ⟨i, ⟨hiI, hvY⟩, fun j ⟨_, hjY⟩ ↦ ?_⟩
    by_contra hne
    have hvSi : v ∈ S i := (Finset.mem_sdiff.mp (R.P_eq i ▸ R.Y_sub_P i hvY)).1
    have hvSj : v ∈ S j := (Finset.mem_sdiff.mp (R.P_eq j ▸ R.Y_sub_P j hjY)).1
    exact Finset.disjoint_left.mp (hS_disj hne) hvSj hvSi
  let φfun : V → C := fun v ↦
    if hv3 : v ∈ R.S3 then R.c3 ⟨v, hv3⟩
    else γ ⟨(hcompl_ex v hv3).choose, (hcompl_ex v hv3).choose_spec.1.1⟩
  have hφ_S3 : ∀ {v : V} (hv3 : v ∈ R.S3), φfun v = R.c3 ⟨v, hv3⟩ := fun {v} hv3 ↦ by
    simp [φfun, hv3]
  have hφ_Y : ∀ {v : V} {i : Fin χ} (hiI : i ∈ R.I) (hvY : v ∈ R.Y i),
      φfun v = γ ⟨i, hiI⟩ := fun {v} {i} hiI hvY ↦ by
    have hv_not3 : v ∉ R.S3 := (R.S3_compl v).mpr ⟨i, hiI, hvY⟩
    have hi_eq : (hcompl_ex v hv_not3).choose = i :=
      ((hcompl_ex v hv_not3).choose_spec.2 i ⟨hiI, hvY⟩).symm
    simp only [φfun, hv_not3, ↓reduceDIte]
    exact congrArg γ (Subtype.ext hi_eq)
  have hγ_L : ∀ (i : Fin χ) (hiI : i ∈ R.I), γ ⟨i, hiI⟩ ∈ R.L i := fun i hiI ↦
    hγ_mem ⟨i, hiI⟩
  have hγ_not_out : ∀ {i : Fin χ} (hiI : i ∈ R.I) {w : V} (hw3 : w ∈ R.S3),
      w ∉ S i → γ ⟨i, hiI⟩ ≠ R.c3 ⟨w, hw3⟩ := fun {i} hiI {w} hw3 hwSi heq ↦ by
    have hmem := hγ_L i hiI
    rw [R.L_eq] at hmem
    have hnot := (Finset.mem_sdiff.mp hmem).2
    apply hnot
    exact Finset.mem_union_left _ (heq ▸ R.c3UsedOutside_mem i w hw3 hwSi)
  have hγ_not_F : ∀ {i : Fin χ} (hiI : i ∈ R.I) {v : V},
      v ∈ R.Y i → γ ⟨i, hiI⟩ ∉ T.F v := fun {i} hiI {v} hvY hFv ↦ by
    have hmem := hγ_L i hiI
    rw [R.L_eq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvY, hFv⟩))
  let φ : H.Coloring C := SimpleGraph.Coloring.mk φfun (fun {x y} hadj ↦ by
    by_cases hx3 : x ∈ R.S3 <;> by_cases hy3 : y ∈ R.S3
    · rw [hφ_S3 hx3, hφ_S3 hy3]
      exact R.c3.valid (by exact hadj)
    · obtain ⟨j, hjI, hyY⟩ := (R.S3_compl y).mp hy3
      rw [hφ_S3 hx3, hφ_Y hjI hyY]
      have hx_not_Sj : x ∉ S j := fun hxSj ↦ by
        have hySj : y ∈ S j := (Finset.mem_sdiff.mp (R.P_eq j ▸ R.Y_sub_P j hyY)).1
        exact hS_ind j hxSj hySj hadj.ne hadj
      exact (hγ_not_out hjI hx3 hx_not_Sj).symm
    · obtain ⟨i, hiI, hxY⟩ := (R.S3_compl x).mp hx3
      rw [hφ_Y hiI hxY, hφ_S3 hy3]
      have hy_not_Si : y ∉ S i := fun hySi ↦ by
        have hxSi : x ∈ S i := (Finset.mem_sdiff.mp (R.P_eq i ▸ R.Y_sub_P i hxY)).1
        exact hS_ind i hxSi hySi hadj.ne hadj
      exact hγ_not_out hiI hy3 hy_not_Si
    · obtain ⟨i, hiI, hxY⟩ := (R.S3_compl x).mp hx3
      obtain ⟨j, hjI, hyY⟩ := (R.S3_compl y).mp hy3
      rw [hφ_Y hiI hxY, hφ_Y hjI hyY]
      intro heq
      have hij : (⟨i, hiI⟩ : R.I) = ⟨j, hjI⟩ := hγ_inj heq
      have hij' : i = j := congrArg Subtype.val hij
      subst hij'
      have hxSi : x ∈ S i := (Finset.mem_sdiff.mp (R.P_eq i ▸ R.Y_sub_P i hxY)).1
      have hySi : y ∈ S i := (Finset.mem_sdiff.mp (R.P_eq i ▸ R.Y_sub_P i hyY)).1
      exact hS_ind i hxSi hySi hadj.ne hadj)
  apply hT.2.2
  refine ⟨φ, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hv3 : v ∈ R.S3 := by
      have hv1 : v ∈ R.S1 := R.S1_eq ▸ Finset.mem_union_left _ hv
      have hv2 : v ∈ R.S2 := R.S2_eq ▸ Finset.mem_union_left _ hv1
      exact R.S3_eq ▸ Finset.mem_union_left _ hv2
    change φfun v = T.c ⟨v, hv⟩
    rw [hφ_S3 hv3]
    exact R.c3_S v hv hv3
  · change φfun v ∉ T.F v
    by_cases hv3 : v ∈ R.S3
    · rw [hφ_S3 hv3]
      exact R.c3_avoids v hv3 hv
    · obtain ⟨i, hiI, hvY⟩ := (R.S3_compl v).mp hv3
      rw [hφ_Y hiI hvY]
      exact hγ_not_F hiI hvY

end HallObstructions

end Papers.arxiv_2605_02543
