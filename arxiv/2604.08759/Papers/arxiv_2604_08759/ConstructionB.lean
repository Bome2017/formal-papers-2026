module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Chao Tian, Krishna
   Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
   Constraints", arXiv:2604.08759 (v1), https://arxiv.org/abs/2604.08759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08759.Decomposition
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Construction B: Pseudo-Token Approach, Achievability, Key-Size Ratio, and Benchmarks

Formalization of Sections 6, 7.2, and Appendix F of Yu-Shin Huang, Chao Tian, and Krishna
Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
Constraints" (`arXiv:2604.08759v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Augmented pseudo-token distribution**: `pseudoTokenCount`, `extendedPXOfCount`, `extendedPX`,
  `sum_decompPX3_pos_of_not_isTHotRepresentable`, `capVec_last_eq_div_of_not_isTHotRepresentable`,
  `capVec_last_pos_of_not_isTHotRepresentable`,
  `one_le_pseudoTokenCount_of_not_isTHotRepresentable`, `isProbDist_extendedPX_of_pos`,
  `isTHotRepresentable_extendedPX`, `extendedPX_eq_capVec_of_zero`.
- **Construction B scheme**: `schemeBDecoderOfCount`, `schemeBDecoder`, `schemeBPmOfCount`,
  `schemeBPm`, `schemeBPZOfCount`, `schemeBPZ`, `schemeBPm_nonneg`, `xMarginal_schemeBPm`,
  `zMarginal_schemeBPm_eq`, `isValidScheme_schemeB`, `cappedColSum_schemeB`,
  `alphaBoundedTotalSum_schemeB`, `worstCaseFalseAlarm_schemeB_le`,
  `worstCaseMissDetection_schemeB_le`.
- **Theorem 3 achievability, key-size ratio, and worked examples**:
  `achievability_constructionB`, `optimalMissDetection_eq_of_constructionB`,
  `card_reducedKey_ratio_constructionB`, `constructionB_example_3_2`,
  `constructionB_example_3_2_pos`.

## Source correspondence (`opt_multibit_WM.tex`, `v1`)

- Section 6.1 (Lemma 2 `lemma:extend_PX`): `pseudoTokenCount`, `extendedPXOfCount`,
  `extendedPX`, `isProbDist_extendedPX_of_pos`, `isTHotRepresentable_extendedPX`,
  `extendedPX_eq_capVec_of_zero`.
- Section 6.1 (Algorithm 5 `alg:construction_B`, Proposition 9 `prop:construct_big_Pm`) and
  Appendix F: `schemeBDecoder`, `schemeBPm`, `schemeBPZ`, `schemeBPm_nonneg`,
  `xMarginal_schemeBPm`, `zMarginal_schemeBPm_eq`, `isValidScheme_schemeB`,
  `cappedColSum_schemeB`, `alphaBoundedTotalSum_schemeB`, `worstCaseFalseAlarm_schemeB_le`,
  `worstCaseMissDetection_schemeB_le`.
- Section 3 (Theorem 1 `thm:main_thm`, Theorem 3 `thm:forward`): `achievability_constructionB`,
  `optimalMissDetection_eq_of_constructionB`.
- Section 7.2 (Eq. (17) / line 1108): `card_reducedKey_ratio_constructionB`.
- Section 6.2 (worked example, Tables 3–4; see `README.md#formalization-notes`):
  `constructionB_example_3_2`, `constructionB_example_3_2_pos`.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2604_08759

/-! ### Augmented Pseudo-Token Distribution -/

section PseudoTokenExtension

private lemma forall_fin_add {m n : ℕ} {P : Fin (m + n) → Prop}
    (hl : ∀ i : Fin m, P (Fin.castAdd n i)) (hr : ∀ j : Fin n, P (Fin.natAdd m j))
    (k : Fin (m + n)) : P k := by
  by_cases hk : k.val < m
  · rw [show k = Fin.castAdd n ⟨k.val, hk⟩ from Fin.ext rfl]
    exact hl _
  · rw [show k = Fin.natAdd m ⟨k.val - m, by omega⟩ from
      Fin.ext (by simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hk)])]
    exact hr _

private lemma capVec_add_decompPX3 {N : ℕ} (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    capVec T α P_X i + decompPX3 T α P_X i = P_X i := by
  have h12 := decompPX1_add_decompPX2_eq_capVec_apply N T α P_X i
  have h123 := decompPX1_add_decompPX2_add_decompPX3_apply N T α P_X i
  linarith

private lemma sum_capVec_add_sum_decompPX3 {N : ℕ} (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    (∑ i : Fin N, capVec T α P_X i) + ∑ i : Fin N, decompPX3 T α P_X i = ∑ i : Fin N, P_X i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ capVec_add_decompPX3 T α P_X i

/-- Number of pseudo-tokens $n \ge 0$ introduced in Construction B: $0$ if
`capVec T α P_X` is already $T$-hot representable (or $N = 0$), and otherwise
$\lceil R / \boldsymbol{a}(N - 1) \rceil$. -/
noncomputable def pseudoTokenCount (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) : ℕ := by
  classical
  exact if IsTHotRepresentable N T (capVec T α P_X) then 0
  else if hN : 0 < N then
    Nat.ceil ((∑ i : Fin N, decompPX3 T α P_X i) /
      capVec T α P_X ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩)
  else 0

/-- Unfolding formula for `pseudoTokenCount`. -/
lemma pseudoTokenCount_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    pseudoTokenCount N T α P_X = by
      classical
      exact if IsTHotRepresentable N T (capVec T α P_X) then 0
      else if hN : 0 < N then
        Nat.ceil ((∑ i : Fin N, decompPX3 T α P_X i) /
          capVec T α P_X ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩)
      else 0 := rfl

/-- When `capVec T α P_X` is $T$-hot representable, `pseudoTokenCount` is $0$. -/
lemma pseudoTokenCount_eq_zero_of_isTHotRepresentable {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (ha : IsTHotRepresentable N T (capVec T α P_X)) :
    pseudoTokenCount N T α P_X = 0 := by
  classical simp [pseudoTokenCount_def, ha]

/-- Extended distribution of length $N + n$ appending $n$ uniform pseudo-tokens of weight $R / n$
to `capVec T α P_X`. -/
noncomputable def extendedPXOfCount (N T n : ℕ) (α : ℝ) (P_X : Fin N → ℝ) : Fin (N + n) → ℝ :=
  Fin.addCases (capVec T α P_X) (fun _ ↦ (∑ i : Fin N, decompPX3 T α P_X i) / (n : ℝ))

/-- Unfolding formula for `extendedPXOfCount`. -/
lemma extendedPXOfCount_def (N T n : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    extendedPXOfCount N T n α P_X =
      Fin.addCases (capVec T α P_X) (fun _ ↦ (∑ i : Fin N, decompPX3 T α P_X i) / (n : ℝ)) :=
  rfl

/-- Prefix evaluation of `extendedPXOfCount` on original tokens. -/
@[simp, grind =]
lemma extendedPXOfCount_castAdd (N T n : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    extendedPXOfCount N T n α P_X (Fin.castAdd n i) = capVec T α P_X i :=
  Fin.addCases_left i

/-- Suffix evaluation of `extendedPXOfCount` on pseudo-tokens. -/
@[simp, grind =]
lemma extendedPXOfCount_natAdd (N T n : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (j : Fin n) :
    extendedPXOfCount N T n α P_X (Fin.natAdd N j) =
      (∑ i : Fin N, decompPX3 T α P_X i) / (n : ℝ) :=
  Fin.addCases_right j

/-- Extended vector $P'_X$ of length $N + \mathrm{pseudoTokenCount}\,N\,T\,\alpha\,P_X$. -/
noncomputable def extendedPX (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    Fin (N + pseudoTokenCount N T α P_X) → ℝ :=
  extendedPXOfCount N T (pseudoTokenCount N T α P_X) α P_X

/-- Unfolding formula for `extendedPX`. -/
lemma extendedPX_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    extendedPX N T α P_X =
      Fin.addCases (capVec T α P_X)
        (fun _ ↦ (∑ i : Fin N, decompPX3 T α P_X i) / (pseudoTokenCount N T α P_X : ℝ)) := rfl

/-- Prefix evaluation of `extendedPX` on original tokens. -/
@[simp, grind =]
lemma extendedPX_castAdd (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    extendedPX N T α P_X (Fin.castAdd (pseudoTokenCount N T α P_X) i) = capVec T α P_X i :=
  extendedPXOfCount_castAdd N T (pseudoTokenCount N T α P_X) α P_X i

/-- Suffix evaluation of `extendedPX` on pseudo-tokens. -/
@[simp, grind =]
lemma extendedPX_natAdd (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ)
    (j : Fin (pseudoTokenCount N T α P_X)) :
    extendedPX N T α P_X (Fin.natAdd N j) =
      (∑ i : Fin N, decompPX3 T α P_X i) / (pseudoTokenCount N T α P_X : ℝ) :=
  extendedPXOfCount_natAdd N T (pseudoTokenCount N T α P_X) α P_X j

/-- When `pseudoTokenCount N T α P_X = 0`, `extendedPX` coincides with `capVec T α P_X`. -/
lemma extendedPX_eq_capVec_of_zero {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (hn : pseudoTokenCount N T α P_X = 0) (i : Fin (N + pseudoTokenCount N T α P_X)) :
    extendedPX N T α P_X i = capVec T α P_X (Fin.cast (by rw [hn, add_zero]) i) := by
  have hi : i = Fin.castAdd (pseudoTokenCount N T α P_X) (Fin.cast (by rw [hn, add_zero]) i) :=
    Fin.ext rfl
  conv_lhs => rw [hi]
  exact extendedPX_castAdd N T α P_X _

/-- When `capVec T α P_X` is not $T$-hot representable, the residual mass
$R = \sum_i P_X^{(3)}(i)$ is strictly positive. -/
theorem sum_decompPX3_pos_of_not_isTHotRepresentable {N T : ℕ} (hT : 1 ≤ T) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    0 < ∑ i : Fin N, decompPX3 T α P_X i := by
  have hR_nonneg : 0 ≤ ∑ i : Fin N, decompPX3 T α P_X i :=
    Finset.sum_nonneg fun i _ ↦ decompPX3_nonneg T α P_X i
  by_contra hle
  have hR0 : ∑ i : Fin N, decompPX3 T α P_X i = 0 := le_antisymm (not_lt.mp hle) hR_nonneg
  have hsum_a : ∑ i : Fin N, capVec T α P_X i = 1 := by
    linarith [sum_capVec_add_sum_decompPX3 T α P_X, hPX.sum_eq_one]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine hnot ((tHotRepresentable_iff_mul_le_sum hT _).mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
  · exact le_min (div_nonneg hα0 (Nat.cast_nonneg T)) (hPX.nonneg i)
  · rw [hsum_a]
    have hmul : (T : ℝ) * capVec T α P_X i ≤ (T : ℝ) * (α / T) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hTpos.le
    rw [mul_div_cancel₀ _ hTpos.ne'] at hmul
    exact hmul.trans hα1

/-- When `capVec T α P_X` is not $T$-hot representable and `P_X` is nondecreasing, the last
entry $\boldsymbol{a}(N - 1)$ equals $\alpha / T$. -/
lemma capVec_last_eq_div_of_not_isTHotRepresentable {N T : ℕ} (hT : 1 ≤ T) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    capVec T α P_X ⟨N - 1, Nat.sub_lt
      (Fintype.card_fin N ▸ Fintype.card_pos_iff.mpr hPX.nonempty) Nat.zero_lt_one⟩ =
      α / T := by
  have hN : 0 < N := Fintype.card_fin N ▸ Fintype.card_pos_iff.mpr hPX.nonempty
  have hk1 : 1 ≤ tildeK T α P_X :=
    one_le_tildeK_of_not_isTHotRepresentable_capVec hT hα0 hα1 hPX hnot
  have hne : (Finset.univ.filter fun i : Fin N ↦ α / T ≤ P_X i).Nonempty :=
    Finset.card_pos.mp (by rw [← tildeK_def]; omega)
  rcases hne with ⟨i, hi⟩
  have hi_le : i ≤ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := Nat.le_sub_one_of_lt i.isLt
  exact min_eq_left ((Finset.mem_filter.mp hi).2.trans (hMono hi_le))

/-- When `capVec T α P_X` is not $T$-hot representable and `P_X` is nondecreasing, the last
entry $\boldsymbol{a}(N - 1)$ is strictly positive. -/
lemma capVec_last_pos_of_not_isTHotRepresentable {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    0 < capVec T α P_X ⟨N - 1, Nat.sub_lt
      (Fintype.card_fin N ▸ Fintype.card_pos_iff.mpr hPX.nonempty) Nat.zero_lt_one⟩ := by
  rw [capVec_last_eq_div_of_not_isTHotRepresentable hT hα0 hα1 hPX hMono hnot]
  exact div_pos (zero_lt_alpha_of_not_isTHotRepresentable_capVec hα0 hPX hnot) (Nat.cast_pos.mpr hT)

/-- When `capVec T α P_X` is not $T$-hot representable and `P_X` is nondecreasing,
`1 ≤ pseudoTokenCount N T α P_X`. -/
theorem one_le_pseudoTokenCount_of_not_isTHotRepresentable {N T : ℕ} (hT : 1 ≤ T) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    1 ≤ pseudoTokenCount N T α P_X := by
  classical
  have hN : 0 < N := Fintype.card_fin N ▸ Fintype.card_pos_iff.mpr hPX.nonempty
  have hR := sum_decompPX3_pos_of_not_isTHotRepresentable hT hα0 hα1 hPX hnot
  have ha := capVec_last_pos_of_not_isTHotRepresentable hT hα0 hα1 hPX hMono hnot
  rw [pseudoTokenCount_def]
  simp only [hnot, hN, ↓reduceIte, ↓reduceDIte]
  exact Nat.ceil_pos.mpr (div_pos hR ha)

/-- Characterization of `pseudoTokenCount N T α P_X = 0` under standard hypotheses. -/
lemma pseudoTokenCount_eq_zero_iff {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    pseudoTokenCount N T α P_X = 0 ↔ IsTHotRepresentable N T (capVec T α P_X) := by
  refine ⟨fun hn ↦ ?_, pseudoTokenCount_eq_zero_of_isTHotRepresentable⟩
  by_contra hnot
  have h1 := one_le_pseudoTokenCount_of_not_isTHotRepresentable hT hα0 hα1 hPX hMono hnot
  omega

/-- Whenever $0 < n$, `extendedPXOfCount N T n α P_X` is a probability distribution. -/
lemma isProbDist_extendedPXOfCount_of_pos {N T n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) :
    IsProbDist (extendedPXOfCount N T n α P_X) := by
  refine isProbDist_iff.mpr ⟨forall_fin_add ?_ ?_, ?_⟩
  · intro i
    rw [extendedPXOfCount_castAdd]
    exact le_min (div_nonneg hα0 (Nat.cast_nonneg T)) (hPX.nonneg i)
  · intro j
    rw [extendedPXOfCount_natAdd]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ decompPX3_nonneg T α P_X i) (Nat.cast_nonneg n)
  · rw [Fin.sum_univ_add]
    simp only [extendedPXOfCount_castAdd, extendedPXOfCount_natAdd, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [mul_div_cancel₀ _ hn_ne, sum_capVec_add_sum_decompPX3, hPX.sum_eq_one]

/-- Whenever `0 < pseudoTokenCount N T α P_X`, `extendedPX N T α P_X` is a probability
distribution. -/
theorem isProbDist_extendedPX_of_pos {N T : ℕ} {α : ℝ} (hα0 : 0 ≤ α) {P_X : Fin N → ℝ}
    (hPX : IsProbDist P_X) (hn : 0 < pseudoTokenCount N T α P_X) :
    IsProbDist (extendedPX N T α P_X) :=
  isProbDist_extendedPXOfCount_of_pos hn hα0 hPX

/-- Sufficient condition for `extendedPXOfCount N T n α P_X` to be $T$-hot representable when
$0 < n$: it suffices that $R / n \le \alpha / T$. -/
lemma isTHotRepresentable_extendedPXOfCount_of_pos {N T n : ℕ} (hT : 1 ≤ T) (hn : 0 < n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hdiv : (∑ i : Fin N, decompPX3 T α P_X i) / (n : ℝ) ≤ α / T) :
    IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X) := by
  have hProb : IsProbDist (extendedPXOfCount N T n α P_X) :=
    isProbDist_extendedPXOfCount_of_pos hn hα0 hPX
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine (tHotRepresentable_iff_mul_le_sum hT _).mpr ⟨hProb.nonneg, fun k ↦ ?_⟩
  rw [hProb.sum_eq_one]
  have hle : extendedPXOfCount N T n α P_X k ≤ α / T := by
    refine forall_fin_add (P := fun k ↦ extendedPXOfCount N T n α P_X k ≤ α / T)
      (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [extendedPXOfCount_castAdd]; exact min_le_left _ _
    · rw [extendedPXOfCount_natAdd]; exact hdiv
  have hmul : (T : ℝ) * extendedPXOfCount N T n α P_X k ≤ (T : ℝ) * (α / T) :=
    mul_le_mul_of_nonneg_left hle hTpos.le
  rw [mul_div_cancel₀ _ hTpos.ne'] at hmul
  exact hmul.trans hα1

/-- Construction B pseudo-token extension: `extendedPX N T α P_X` is always $T$-hot representable
when $1 \le T$, $\alpha \in [0, 1]$, and `P_X` is a nondecreasing probability distribution. -/
theorem isTHotRepresentable_extendedPX {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    IsTHotRepresentable (N + pseudoTokenCount N T α P_X) T (extendedPX N T α P_X) := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · have hn : pseudoTokenCount N T α P_X = 0 := pseudoTokenCount_eq_zero_of_isTHotRepresentable ha
    have hcrit := (tHotRepresentable_iff_mul_le_sum hT _).mp ha
    refine (tHotRepresentable_iff_mul_le_sum hT _).mpr ⟨?_, fun k ↦ ?_⟩
    · refine forall_fin_add (fun i ↦ ?_) (fun j ↦ absurd j.isLt (by omega))
      rw [extendedPX_castAdd]; exact hcrit.1 i
    · have hsum : ∑ j : Fin (N + pseudoTokenCount N T α P_X), extendedPX N T α P_X j =
          ∑ j : Fin N, capVec T α P_X j := by
        rw [Fin.sum_univ_add]
        have hzero : (∑ j : Fin (pseudoTokenCount N T α P_X),
            extendedPX N T α P_X (Fin.natAdd N j)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ extendedPX_castAdd N T α P_X i
      rw [hsum]
      refine forall_fin_add
        (P := fun k ↦ (T : ℝ) * extendedPX N T α P_X k ≤ ∑ j : Fin N, capVec T α P_X j)
        (fun i ↦ ?_) (fun j ↦ absurd j.isLt (by omega)) k
      rw [extendedPX_castAdd]; exact hcrit.2 i
  · have hN : 0 < N := Fintype.card_fin N ▸ Fintype.card_pos_iff.mpr hPX.nonempty
    let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    have hn : 1 ≤ pseudoTokenCount N T α P_X :=
      one_le_pseudoTokenCount_of_not_isTHotRepresentable hT hα0 hα1 hPX hMono ha
    have ha_eq : capVec T α P_X iLast = α / T :=
      capVec_last_eq_div_of_not_isTHotRepresentable hT hα0 hα1 hPX hMono ha
    have ha_pos : 0 < capVec T α P_X iLast :=
      capVec_last_pos_of_not_isTHotRepresentable hT hα0 hα1 hPX hMono ha
    have hceil : (∑ i : Fin N, decompPX3 T α P_X i) / capVec T α P_X iLast ≤
        (pseudoTokenCount N T α P_X : ℝ) := by
      have hdef : pseudoTokenCount N T α P_X =
          Nat.ceil ((∑ i : Fin N, decompPX3 T α P_X i) / capVec T α P_X iLast) := by
        classical
        rw [pseudoTokenCount_def]
        simp [ha, hN, iLast]
      rw [hdef]
      exact Nat.le_ceil _
    have hmul : ∑ i : Fin N, decompPX3 T α P_X i ≤
        (pseudoTokenCount N T α P_X : ℝ) * capVec T α P_X iLast :=
      (div_le_iff₀ ha_pos).mp hceil
    have hdiv : (∑ i : Fin N, decompPX3 T α P_X i) / (pseudoTokenCount N T α P_X : ℝ) ≤ α / T := by
      rw [← ha_eq]
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by rw [mul_comm]; exact hmul)
    exact isTHotRepresentable_extendedPXOfCount_of_pos hT hn hα0 hα1 hPX hdiv

end PseudoTokenExtension

/-! ### Construction B Scheme and Structural Properties -/

section ConstructionBScheme

/-- Deterministic decoder for Construction B parameterized by pseudo-token count $n$, evaluating
the reduced-key decoder on original token coordinates `Fin.castAdd n x`. -/
def schemeBDecoderOfCount (N T n : ℕ) :
    WatermarkingDecoder (Fin N) (ReducedKey (N + n) T) T :=
  fun x ζ ↦ reducedKeyDecoder (N + n) T (Fin.castAdd n x) ζ

/-- Unfolding formula for `schemeBDecoderOfCount`. -/
lemma schemeBDecoderOfCount_def (N T n : ℕ) :
    schemeBDecoderOfCount N T n = fun x ζ ↦ reducedKeyDecoder (N + n) T (Fin.castAdd n x) ζ :=
  rfl

/-- Pointwise evaluation of `schemeBDecoderOfCount`. -/
@[simp, grind =]
lemma schemeBDecoderOfCount_apply (N T n : ℕ) (x : Fin N) (ζ : ReducedKey (N + n) T) :
    schemeBDecoderOfCount N T n x ζ = reducedKeyDecoder (N + n) T (Fin.castAdd n x) ζ := rfl

/-- Canonical deterministic decoder for Construction B on `ReducedKey (N + pseudoTokenCount) T`.
-/
noncomputable def schemeBDecoder (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    WatermarkingDecoder (Fin N) (ReducedKey (N + pseudoTokenCount N T α P_X) T) T :=
  fun x ζ ↦ reducedKeyDecoder (N + pseudoTokenCount N T α P_X) T
    (Fin.castAdd (pseudoTokenCount N T α P_X) x) ζ

/-- Unfolding formula for `schemeBDecoder`. -/
lemma schemeBDecoder_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    schemeBDecoder N T α P_X =
      fun x ζ ↦ reducedKeyDecoder (N + pseudoTokenCount N T α P_X) T
        (Fin.castAdd (pseudoTokenCount N T α P_X) x) ζ := rfl

/-- Pointwise evaluation of `schemeBDecoder`. -/
@[simp, grind =]
lemma schemeBDecoder_apply (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (x : Fin N)
    (ζ : ReducedKey (N + pseudoTokenCount N T α P_X) T) :
    schemeBDecoder N T α P_X x ζ =
      reducedKeyDecoder (N + pseudoTokenCount N T α P_X) T
        (Fin.castAdd (pseudoTokenCount N T α P_X) x) ζ := rfl

/-- Joint distributions $P_m$ of Construction B parameterized by pseudo-token count $n \ge 0$ and a
$T$-hot representability witness for `extendedPXOfCount N T n α P_X`. -/
noncomputable def schemeBPmOfCount (N T n : ℕ) (α : ℝ) (P_X : Fin N → ℝ)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (m : Fin T) (p : Fin N × ReducedKey (N + n) T) : ℝ :=
  let R := ∑ i : Fin N, decompPX3 T α P_X i
  if n = 0 then
    pm1 (N + n) T h_rep m (Fin.castAdd n p.1, p.2) +
      if p.2 = zeroReducedKey (N + n) T then decompPX3 T α P_X p.1 else 0
  else
    pm1 (N + n) T h_rep m (Fin.castAdd n p.1, p.2) +
      (decompPX3 T α P_X p.1 / R) * ∑ j : Fin n, pm1 (N + n) T h_rep m (Fin.natAdd N j, p.2)

/-- Unfolding formula for `schemeBPmOfCount`. -/
lemma schemeBPmOfCount_def (N T n : ℕ) (α : ℝ) (P_X : Fin N → ℝ)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (m : Fin T) (p : Fin N × ReducedKey (N + n) T) :
    schemeBPmOfCount N T n α P_X h_rep m p =
      if n = 0 then
        pm1 (N + n) T h_rep m (Fin.castAdd n p.1, p.2) +
          if p.2 = zeroReducedKey (N + n) T then decompPX3 T α P_X p.1 else 0
      else
        pm1 (N + n) T h_rep m (Fin.castAdd n p.1, p.2) +
          (decompPX3 T α P_X p.1 / ∑ i : Fin N, decompPX3 T α P_X i) *
            ∑ j : Fin n, pm1 (N + n) T h_rep m (Fin.natAdd N j, p.2) := rfl

/-- Key marginal distribution $P_Z$ of Construction B parameterized by $n \ge 0$. -/
noncomputable def schemeBPZOfCount (N T n : ℕ) (hT : 1 ≤ T) (α : ℝ) (P_X : Fin N → ℝ)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X)) :
    ReducedKey (N + n) T → ℝ :=
  zMarginal (schemeBPmOfCount N T n α P_X h_rep ⟨0, hT⟩)

/-- Unfolding formula for `schemeBPZOfCount`. -/
lemma schemeBPZOfCount_def (N T n : ℕ) (hT : 1 ≤ T) (α : ℝ) (P_X : Fin N → ℝ)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X)) :
    schemeBPZOfCount N T n hT α P_X h_rep =
      zMarginal (schemeBPmOfCount N T n α P_X h_rep ⟨0, hT⟩) := rfl

/-- Joint distributions $P_m$ of Construction B using `pseudoTokenCount`. -/
noncomputable def schemeBPm (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (hT : 1 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) (p : Fin N × ReducedKey (N + pseudoTokenCount N T α P_X) T) : ℝ :=
  schemeBPmOfCount N T (pseudoTokenCount N T α P_X) α P_X
    (isTHotRepresentable_extendedPX hT hα0 hα1 hPX hMono) m p

/-- Unfolding formula for `schemeBPm`. -/
lemma schemeBPm_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (hT : 1 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) (p : Fin N × ReducedKey (N + pseudoTokenCount N T α P_X) T) :
    schemeBPm N T α P_X hT hα0 hα1 hPX hMono m p =
      let n := pseudoTokenCount N T α P_X
      let h_rep := isTHotRepresentable_extendedPX hT hα0 hα1 hPX hMono
      if n = 0 then
        pm1 (N + n) T h_rep m (Fin.castAdd n p.1, p.2) +
          if p.2 = zeroReducedKey (N + n) T then decompPX3 T α P_X p.1 else 0
      else
        pm1 (N + n) T h_rep m (Fin.castAdd n p.1, p.2) +
          (decompPX3 T α P_X p.1 / ∑ i : Fin N, decompPX3 T α P_X i) *
            ∑ j : Fin n, pm1 (N + n) T h_rep m (Fin.natAdd N j, p.2) := rfl

/-- Key marginal distribution $P_Z$ of Construction B. -/
noncomputable def schemeBPZ (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (hT : 1 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    ReducedKey (N + pseudoTokenCount N T α P_X) T → ℝ :=
  zMarginal (schemeBPm N T α P_X hT hα0 hα1 hPX hMono ⟨0, hT⟩)

/-- Unfolding formula for `schemeBPZ`. -/
lemma schemeBPZ_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (hT : 1 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    schemeBPZ N T α P_X hT hα0 hα1 hPX hMono =
      zMarginal (schemeBPm N T α P_X hT hα0 hα1 hPX hMono ⟨0, hT⟩) := rfl

/-- Every entry of `schemeBPmOfCount` is nonnegative. -/
lemma schemeBPmOfCount_nonneg {N T n : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (m : Fin T) (p : Fin N × ReducedKey (N + n) T) :
    0 ≤ schemeBPmOfCount N T n α P_X h_rep m p := by
  rw [schemeBPmOfCount_def]
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte]
    refine add_nonneg (pm1_nonneg h_rep m _) ?_
    split_ifs
    · exact decompPX3_nonneg T α P_X p.1
    · exact le_rfl
  · simp only [hn0, ↓reduceIte]
    refine add_nonneg (pm1_nonneg h_rep m _) (mul_nonneg ?_ ?_)
    · exact div_nonneg (decompPX3_nonneg T α P_X p.1)
        (Finset.sum_nonneg fun i _ ↦ decompPX3_nonneg T α P_X i)
    · exact Finset.sum_nonneg fun j _ ↦ pm1_nonneg h_rep m _

/-- Every entry of `schemeBPm` is nonnegative. -/
theorem schemeBPm_nonneg {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hT : 1 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) (m : Fin T)
    (p : Fin N × ReducedKey (N + pseudoTokenCount N T α P_X) T) :
    0 ≤ schemeBPm N T α P_X hT hα0 hα1 hPX hMono m p :=
  schemeBPmOfCount_nonneg _ m p

/-- Column-sum invariance for `schemeBPmOfCount`: `xMarginal (schemeBPmOfCount ... m) = P_X`. -/
lemma xMarginal_schemeBPmOfCount {N T n : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) (m : Fin T) :
    xMarginal (schemeBPmOfCount N T n α P_X h_rep m) = P_X := by
  ext x
  rw [xMarginal_apply]
  by_cases hn0 : n = 0
  · have hcongr : (∑ ζ : ReducedKey (N + n) T, schemeBPmOfCount N T n α P_X h_rep m (x, ζ)) =
        (∑ ζ : ReducedKey (N + n) T, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)) +
          ∑ ζ : ReducedKey (N + n) T,
            if ζ = zeroReducedKey (N + n) T then decompPX3 T α P_X x else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ζ _ ↦ by simp [schemeBPmOfCount_def, hn0]
    have hx1 : (∑ ζ : ReducedKey (N + n) T, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)) =
        capVec T α P_X x := by
      have hxm := congr_fun (xMarginal_pm1 h_rep m) (Fin.castAdd n x)
      simpa [xMarginal_apply, extendedPXOfCount_castAdd] using hxm
    have hx2 : (∑ ζ : ReducedKey (N + n) T,
        if ζ = zeroReducedKey (N + n) T then decompPX3 T α P_X x else 0) =
        decompPX3 T α P_X x := by
      simp
    rw [hcongr, hx1, hx2, capVec_add_decompPX3]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hRpos : 0 < ∑ i : Fin N, decompPX3 T α P_X i := hR hnpos
    have hcongr : (∑ ζ : ReducedKey (N + n) T, schemeBPmOfCount N T n α P_X h_rep m (x, ζ)) =
        (∑ ζ : ReducedKey (N + n) T, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)) +
          (decompPX3 T α P_X x / ∑ i : Fin N, decompPX3 T α P_X i) *
            ∑ j : Fin n, ∑ ζ : ReducedKey (N + n) T,
              pm1 (N + n) T h_rep m (Fin.natAdd N j, ζ) := by
      simp_rw [schemeBPmOfCount_def]
      simp only [hn0, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_comm
    have hx1 : (∑ ζ : ReducedKey (N + n) T, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)) =
        capVec T α P_X x := by
      have hxm := congr_fun (xMarginal_pm1 h_rep m) (Fin.castAdd n x)
      simpa [xMarginal_apply, extendedPXOfCount_castAdd] using hxm
    have hx2 : (∑ j : Fin n, ∑ ζ : ReducedKey (N + n) T,
        pm1 (N + n) T h_rep m (Fin.natAdd N j, ζ)) =
        ∑ i : Fin N, decompPX3 T α P_X i := by
      have hterm : ∀ j : Fin n, (∑ ζ : ReducedKey (N + n) T,
          pm1 (N + n) T h_rep m (Fin.natAdd N j, ζ)) =
          (∑ i : Fin N, decompPX3 T α P_X i) / (n : ℝ) := fun j ↦ by
        have hxm := congr_fun (xMarginal_pm1 h_rep m) (Fin.natAdd N j)
        simpa [xMarginal_apply, extendedPXOfCount_natAdd] using hxm
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hnpos.ne')
    rw [hcongr, hx1, hx2, div_mul_cancel₀ _ hRpos.ne', capVec_add_decompPX3]

private lemma pseudoTokenCount_pos_imp_sum_decompPX3_pos {N T : ℕ} (hT : 1 ≤ T) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hn : 0 < pseudoTokenCount N T α P_X) :
    0 < ∑ i : Fin N, decompPX3 T α P_X i := by
  have hnot : ¬ IsTHotRepresentable N T (capVec T α P_X) := fun ha ↦ by
    have hz := pseudoTokenCount_eq_zero_of_isTHotRepresentable ha
    omega
  exact sum_decompPX3_pos_of_not_isTHotRepresentable hT hα0 hα1 hPX hnot

/-- Column-sum invariance for `schemeBPm`: `xMarginal (schemeBPm ... m) = P_X`. -/
theorem xMarginal_schemeBPm {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hT : 1 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) (m : Fin T) :
    xMarginal (schemeBPm N T α P_X hT hα0 hα1 hPX hMono m) = P_X :=
  xMarginal_schemeBPmOfCount _ (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX) m

private lemma zMarginal_schemeBPmOfCount_eq_pm1 {N T n : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) (m : Fin T)
    (ζ : ReducedKey (N + n) T) :
    zMarginal (schemeBPmOfCount N T n α P_X h_rep m) ζ =
      zMarginal (pm1 (N + n) T h_rep m) ζ +
        if n = 0 then (if ζ = zeroReducedKey (N + n) T then ∑ i : Fin N, decompPX3 T α P_X i else 0)
        else 0 := by
  rw [zMarginal_apply]
  by_cases hn0 : n = 0
  · have hsplit : zMarginal (pm1 (N + n) T h_rep m) ζ =
        ∑ x : Fin N, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ) := by
      rw [zMarginal_apply, Fin.sum_univ_add]
      have hzero : (∑ j : Fin n, pm1 (N + n) T h_rep m (Fin.natAdd N j, ζ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
      rw [hzero, add_zero]
    have hcongr : (∑ x : Fin N, schemeBPmOfCount N T n α P_X h_rep m (x, ζ)) =
        (∑ x : Fin N, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)) +
          ∑ x : Fin N, if ζ = zeroReducedKey (N + n) T then decompPX3 T α P_X x else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [schemeBPmOfCount_def, hn0]
    rw [hcongr, ← hsplit]
    simp only [hn0, ↓reduceIte]
    congr 1
    by_cases hζ : ζ = zeroReducedKey (N + n) T
    · simp [hζ]
    · simp [hζ]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hRpos : 0 < ∑ i : Fin N, decompPX3 T α P_X i := hR hnpos
    let R := ∑ i : Fin N, decompPX3 T α P_X i
    have hcongr : (∑ x : Fin N, schemeBPmOfCount N T n α P_X h_rep m (x, ζ)) =
        (∑ x : Fin N, pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)) +
          (∑ x : Fin N, decompPX3 T α P_X x / R) *
            ∑ j : Fin n, pm1 (N + n) T h_rep m (Fin.natAdd N j, ζ) := by
      simp_rw [schemeBPmOfCount_def]
      simp only [hn0, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_mul, R]
    have hsum_ratio : ∑ x : Fin N, decompPX3 T α P_X x / R = 1 := by
      rw [← Finset.sum_div]
      exact div_self hRpos.ne'
    rw [hcongr, hsum_ratio, one_mul, zMarginal_apply, Fin.sum_univ_add]
    simp [hn0]

/-- Row-sum invariance for `schemeBPmOfCount`. -/
lemma zMarginal_schemeBPmOfCount_eq {N T n : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) (m₁ m₂ : Fin T) :
    zMarginal (schemeBPmOfCount N T n α P_X h_rep m₁) =
      zMarginal (schemeBPmOfCount N T n α P_X h_rep m₂) := by
  ext ζ
  rw [zMarginal_schemeBPmOfCount_eq_pm1 h_rep hR m₁ ζ,
    zMarginal_schemeBPmOfCount_eq_pm1 h_rep hR m₂ ζ, zMarginal_pm1_eq h_rep m₁ m₂]

/-- Row-sum invariance for `schemeBPm` across all messages $m_1, m_2 \in \mathrm{Fin}\,T$. -/
theorem zMarginal_schemeBPm_eq {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hT : 1 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) (m₁ m₂ : Fin T) :
    zMarginal (schemeBPm N T α P_X hT hα0 hα1 hPX hMono m₁) =
      zMarginal (schemeBPm N T α P_X hT hα0 hα1 hPX hMono m₂) :=
  zMarginal_schemeBPmOfCount_eq _ (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX)
    m₁ m₂

/-- Every `schemeBPmOfCount` distribution is a joint probability distribution on
$\mathrm{Fin}\,N \times \mathcal{Z}_T^{N+n}$. -/
lemma isProbDist_schemeBPmOfCount {N T n : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) (m : Fin T) :
    IsProbDist (schemeBPmOfCount N T n α P_X h_rep m) := by
  refine isProbDist_iff.mpr ⟨schemeBPmOfCount_nonneg h_rep m, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← xMarginal_apply, xMarginal_schemeBPmOfCount h_rep hR m]
  exact hPX.sum_eq_one

/-- Every `schemeBPm` distribution is a joint probability distribution. -/
theorem isProbDist_schemeBPm {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hT : 1 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) (m : Fin T) :
    IsProbDist (schemeBPm N T α P_X hT hα0 hα1 hPX hMono m) :=
  isProbDist_schemeBPmOfCount hPX _ (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX) m

/-- Validity of Construction B for general pseudo-token count $n$. -/
lemma isValidScheme_schemeBOfCount {N T n : ℕ} (hT : 1 ≤ T) {α : ℝ} {P_X : Fin N → ℝ}
    (hPX : IsProbDist P_X)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) :
    IsValidScheme P_X (schemeBPZOfCount N T n hT α P_X h_rep)
      (schemeBPmOfCount N T n α P_X h_rep) :=
  ⟨isProbDist_zMarginal (isProbDist_schemeBPmOfCount hPX h_rep hR ⟨0, hT⟩), fun m ↦
    ⟨isProbDist_schemeBPmOfCount hPX h_rep hR m, xMarginal_schemeBPmOfCount h_rep hR m,
      zMarginal_schemeBPmOfCount_eq h_rep hR m ⟨0, hT⟩⟩⟩

/-- Scheme validity (`IsValidScheme`) for Construction B. -/
theorem isValidScheme_schemeB {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    IsValidScheme P_X (schemeBPZ N T α P_X hT hα0 hα1 hPX hMono)
      (schemeBPm N T α P_X hT hα0 hα1 hPX hMono) :=
  isValidScheme_schemeBOfCount hT hPX _
    (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX)

/-- The $\alpha / T$-capped column sum property for `schemeBPmOfCount` and `schemeBDecoderOfCount`.
-/
lemma cappedColSum_schemeBOfCount {N T n : ℕ} {α : ℝ} {P_X : Fin N → ℝ}
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X)) :
    CappedColSum P_X (schemeBPmOfCount N T n α P_X h_rep) (schemeBDecoderOfCount N T n) α := by
  intro m x
  have hsum : (∑ ζ : ReducedKey (N + n) T,
      if schemeBDecoderOfCount N T n x ζ = m.succ then
        schemeBPmOfCount N T n α P_X h_rep m (x, ζ)
      else 0) =
      ∑ ζ : ReducedKey (N + n) T,
        if reducedKeyDecoder (N + n) T (Fin.castAdd n x) ζ = m.succ then
          pm1 (N + n) T h_rep m (Fin.castAdd n x, ζ)
        else 0 := by
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [schemeBDecoderOfCount_apply]
    split_ifs with hdec
    · rw [schemeBPmOfCount_def]
      dsimp only
      by_cases hn0 : n = 0
      · have hne0 : ζ ≠ zeroReducedKey (N + n) T := fun h0 ↦ by
          rw [h0] at hdec
          simp only [reducedKeyDecoder_apply, zeroReducedKey_coe, Pi.zero_apply] at hdec
          exact Fin.succ_ne_zero m hdec.symm
        simp [hn0, hne0]
      · have hzero : (∑ j : Fin n, pm1 (N + n) T h_rep m (Fin.natAdd N j, ζ)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            refine pm1_eq_zero_of_decoder_ne h_rep fun heq ↦ ?_
            have hne : Fin.castAdd n x ≠ Fin.natAdd N j := fun h ↦ by
              have hv := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              omega
            have hdisj := disjoint_decoderPreimageX_reducedKey hne m
            rw [Finset.disjoint_left] at hdisj
            exact hdisj (mem_decoderPreimageX.mpr hdec) (mem_decoderPreimageX.mpr heq)
        simp [hn0, hzero]
    · rfl
  rw [hsum, sum_pm1_preimageX, extendedPXOfCount_castAdd, capVec_apply]

/-- The $\alpha / T$-capped column sum property for Construction B. -/
theorem cappedColSum_schemeB {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hT : 1 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    CappedColSum P_X (schemeBPm N T α P_X hT hα0 hα1 hPX hMono)
      (schemeBDecoder N T α P_X) α :=
  cappedColSum_schemeBOfCount _

/-- The $\alpha$-bounded total sum property for `schemeBPZOfCount` and `schemeBDecoderOfCount`.
-/
lemma alphaBoundedTotalSum_schemeBOfCount {N T n : ℕ} (hT : 1 ≤ T) {α : ℝ} {P_X : Fin N → ℝ}
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) :
    AlphaBoundedTotalSum (schemeBPZOfCount N T n hT α P_X h_rep)
      (schemeBDecoderOfCount N T n) α := by
  intro x
  have hterm : ∀ m : Fin T, (∑ ζ : ReducedKey (N + n) T,
      if schemeBDecoderOfCount N T n x ζ = m.succ then
        schemeBPZOfCount N T n hT α P_X h_rep ζ
      else 0) = capVec T α P_X x := fun m ↦ by
    have hcongr : (∑ ζ : ReducedKey (N + n) T,
        if schemeBDecoderOfCount N T n x ζ = m.succ then
          schemeBPZOfCount N T n hT α P_X h_rep ζ
        else 0) =
        ∑ ζ : ReducedKey (N + n) T,
          if reducedKeyDecoder (N + n) T (Fin.castAdd n x) ζ = m.succ then
            zMarginal (pm1 (N + n) T h_rep ⟨0, hT⟩) ζ
          else 0 := by
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [schemeBDecoderOfCount_apply]
      split_ifs with hdec
      · have hne0 : ζ ≠ zeroReducedKey (N + n) T := fun h0 ↦ by
          rw [h0] at hdec
          simp only [reducedKeyDecoder_apply, zeroReducedKey_coe, Pi.zero_apply] at hdec
          exact Fin.succ_ne_zero m hdec.symm
        rw [schemeBPZOfCount_def, zMarginal_schemeBPmOfCount_eq_pm1 h_rep hR ⟨0, hT⟩ ζ]
        by_cases hn0 : n = 0
        · simp [hn0, hne0]
        · simp [hn0]
      · rfl
    rw [hcongr, sum_zMarginal_pm1_preimageX, extendedPXOfCount_castAdd]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmul : (T : ℝ) * capVec T α P_X x ≤ (T : ℝ) * (α / T) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hTpos.le
  rwa [mul_div_cancel₀ _ hTpos.ne'] at hmul

/-- The $\alpha$-bounded total sum property for Construction B. -/
theorem alphaBoundedTotalSum_schemeB {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    AlphaBoundedTotalSum (schemeBPZ N T α P_X hT hα0 hα1 hPX hMono)
      (schemeBDecoder N T α P_X) α :=
  alphaBoundedTotalSum_schemeBOfCount hT _
    (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX)

/-- Worst-case false-alarm bound for general-count Construction B. -/
lemma worstCaseFalseAlarm_schemeBOfCount_le {N T n : ℕ} (hT : 1 ≤ T) {α : ℝ} {P_X : Fin N → ℝ}
    (hPX : IsProbDist P_X)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) :
    worstCaseFalseAlarm (schemeBPZOfCount N T n hT α P_X h_rep)
      (schemeBDecoderOfCount N T n) ≤ α := by
  have : Nonempty (Fin N) := hPX.nonempty
  exact worstCaseFalseAlarm_le_of_alphaBoundedTotalSum
    (alphaBoundedTotalSum_schemeBOfCount hT h_rep hR)

/-- Worst-case false-alarm bound $\beta_0^* \le \alpha$ for Construction B. -/
theorem worstCaseFalseAlarm_schemeB_le {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    worstCaseFalseAlarm (schemeBPZ N T α P_X hT hα0 hα1 hPX hMono)
      (schemeBDecoder N T α P_X) ≤ α :=
  worstCaseFalseAlarm_schemeBOfCount_le hT hPX _
    (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX)

/-- Worst-case miss-detection bound for general-count Construction B. -/
lemma worstCaseMissDetection_schemeBOfCount_le {N T n : ℕ} (hT : 1 ≤ T) {α : ℝ} {P_X : Fin N → ℝ}
    (hPX : IsProbDist P_X)
    (h_rep : IsTHotRepresentable (N + n) T (extendedPXOfCount N T n α P_X))
    (hR : 0 < n → 0 < ∑ i : Fin N, decompPX3 T α P_X i) :
    worstCaseMissDetection (schemeBPmOfCount N T n α P_X h_rep)
      (schemeBDecoderOfCount N T n) ≤ 1 - ∑ x : Fin N, min (α / T) (P_X x) :=
  worstCaseMissDetection_le_of_cappedColSum hT (isProbDist_schemeBPmOfCount hPX h_rep hR)
    (cappedColSum_schemeBOfCount h_rep)

/-- Worst-case miss-detection bound $\max_m \beta_m \le 1 - \sum_x \min(\alpha / T, P_X(x))$ for
Construction B. -/
theorem worstCaseMissDetection_schemeB_le {N T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    worstCaseMissDetection (schemeBPm N T α P_X hT hα0 hα1 hPX hMono)
      (schemeBDecoder N T α P_X) ≤ 1 - ∑ x : Fin N, min (α / T) (P_X x) :=
  worstCaseMissDetection_schemeBOfCount_le hT hPX _
    (pseudoTokenCount_pos_imp_sum_decompPX3_pos hT hα0 hα1 hPX)

end ConstructionBScheme

/-! ### Achievability, Key-Size Ratio, and Benchmarks -/

section AchievabilityAndComparison

/-- Achievability of the optimal false-alarm and miss-detection tradeoff via Construction B: for any
finite vocabulary `𝒳`, `1 ≤ T`, `0 ≤ α ≤ 1`, and `IsProbDist P_X`, there exist a finite key
space `𝒵`, a valid scheme `(P_Z, P_m)`, a decoder `γ`, and a distortionless encoder `f` achieving
`worstCaseFalseAlarm P_Z γ ≤ α` and `worstCaseMissDetection P_m γ ≤ 1 - ∑ x, min (α / T) (P_X x)`.
-/
theorem achievability_constructionB {𝒳 : Type*} [Fintype 𝒳] {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) :
    ∃ (𝒵 : Type) (_ : Fintype 𝒵) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
      (γ : WatermarkingDecoder 𝒳 𝒵 T) (f : WatermarkingEncoder 𝒳 𝒵 T),
      IsDistortionlessEncoder f ∧ IsValidScheme P_X P_Z P_m ∧
      (fun m : Fin T ↦ f m.succ P_X) = P_m ∧ f 0 P_X = prodDist P_X P_Z ∧
      worstCaseFalseAlarm P_Z γ ≤ α ∧
      worstCaseMissDetection P_m γ ≤ 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
  let N := Fintype.card 𝒳
  let e : Fin N ≃ 𝒳 := sortedFinEquiv P_X
  let P_X' : Fin N → ℝ := P_X ∘ e
  have hPX' : IsProbDist P_X' := isProbDist_comp_sortedFinEquiv hPX
  have hMono' : Monotone P_X' := monotone_comp_sortedFinEquiv P_X
  let 𝒵 : Type := ReducedKey (N + pseudoTokenCount N T α P_X') T
  let P_Z : 𝒵 → ℝ := schemeBPZ N T α P_X' hT hα0 hα1 hPX' hMono'
  let P_m' := schemeBPm N T α P_X' hT hα0 hα1 hPX' hMono'
  let γ' := schemeBDecoder N T α P_X'
  let P_m := transportScheme e P_m'
  let γ := transportDecoder e γ'
  have hScheme : IsValidScheme P_X P_Z P_m :=
    isValidScheme_transport e (isValidScheme_schemeB hT hα0 hα1 hPX' hMono')
  have hFA : worstCaseFalseAlarm P_Z γ ≤ α := by
    rw [worstCaseFalseAlarm_transport]
    exact worstCaseFalseAlarm_schemeB_le hT hα0 hα1 hPX' hMono'
  have hMD : worstCaseMissDetection P_m γ ≤ 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
    rw [worstCaseMissDetection_transport, ← sum_min_comp_equiv e (α / T) P_X]
    exact worstCaseMissDetection_schemeB_le hT hα0 hα1 hPX' hMono'
  obtain ⟨f, hf_dist, hf_zero, _, hf_m⟩ :=
    exists_isDistortionlessEncoder_of_isValidScheme P_X hScheme
  exact ⟨𝒵, inferInstance, P_Z, P_m, γ, f, hf_dist, hScheme, hf_m, hf_zero, hFA, hMD⟩

/-- Exact minimax characterization of `optimalMissDetection` obtained via Construction B and the
converse bound. -/
theorem optimalMissDetection_eq_of_constructionB (𝒳 : Type*) [Fintype 𝒳] {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) :
    optimalMissDetection 𝒳 T α P_X = 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
  obtain ⟨𝒵, _, P_Z, P_m, γ, _, _, hScheme, _, _, hFA, hMD⟩ :=
    achievability_constructionB hT hα0 hα1 hPX
  refine le_antisymm ?_ (converse_bound_optimalMissDetection 𝒳 hT hα0 hPX)
  exact (optimalMissDetection_le_of_mem (mem_achievableMissDetection_of_scheme hScheme γ hFA)).trans
    hMD

/-- Key-size ratio comparing `ReducedKey (N + n) T` against `ReducedKey N T`. -/
theorem card_reducedKey_ratio_constructionB {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) (n : ℕ) :
    ((Fintype.card (ReducedKey (N + n) T) - 1 : ℕ) : ℝ) /
        ((Fintype.card (ReducedKey N T) - 1 : ℕ) : ℝ) =
      ((N + n).factorial * (N - T).factorial : ℝ) /
        (N.factorial * (N + n - T).factorial : ℝ) := by
  have hTNn : T ≤ N + n := le_trans hTN (Nat.le_add_right N n)
  have hcN : Fintype.card (ReducedKey N T) - 1 = N.factorial / (N - T).factorial := by
    rw [card_reducedKey_eq_factorial_div hT hTN, Nat.add_sub_cancel]
  have hcNn : Fintype.card (ReducedKey (N + n) T) - 1 =
      (N + n).factorial / (N + n - T).factorial := by
    rw [card_reducedKey_eq_factorial_div hT hTNn, Nat.add_sub_cancel]
  have hdvdN : (N - T).factorial ∣ N.factorial := Nat.factorial_dvd_factorial (Nat.sub_le N T)
  have hdvdNn : (N + n - T).factorial ∣ (N + n).factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le (N + n) T)
  have hcastN : ((Fintype.card (ReducedKey N T) - 1 : ℕ) : ℝ) =
      (N.factorial : ℝ) / ((N - T).factorial : ℝ) := by
    rw [hcN, Nat.cast_div hdvdN (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hcastNn : ((Fintype.card (ReducedKey (N + n) T) - 1 : ℕ) : ℝ) =
      ((N + n).factorial : ℝ) / ((N + n - T).factorial : ℝ) := by
    rw [hcNn, Nat.cast_div hdvdNn (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [hcastNn, hcastN]
  have hfac1 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((N - T).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((N + n - T).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private noncomputable def ex32PX : Fin 3 → ℝ := ![1 / 10, 3 / 10, 6 / 10]

private lemma isProbDist_ex32PX : IsProbDist ex32PX := by
  refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [ex32PX]
  · rw [Fin.sum_univ_three]; norm_num [ex32PX]

private lemma monotone_ex32PX : Monotone ex32PX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [ex32PX]

private noncomputable def ex32PosPX : Fin 3 → ℝ := ![1 / 10, 2 / 10, 7 / 10]

private lemma isProbDist_ex32PosPX : IsProbDist ex32PosPX := by
  refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [ex32PosPX]
  · rw [Fin.sum_univ_three]; norm_num [ex32PosPX]

private lemma monotone_ex32PosPX : Monotone ex32PosPX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [ex32PosPX]

/-- Non-vacuity worked example ($N = 3, T = 2, \alpha = 0.8, P_X = (0.1, 0.3, 0.6)$): verifies
that $\boldsymbol{a} = (0.1, 0.3, 0.4)$ is already $2$-hot representable (so
`pseudoTokenCount = 0`), while the pseudo-token choice $n = 1 = \lceil R / \boldsymbol{a}(2) \rceil$
gives $P'_X = (0.1, 0.3, 0.4, 0.2)$, $|\mathcal{Z}_2^4| = 13$, and optimal false-alarm and
miss-detection performance $\le 0.8$ and $\le 0.2$ (matching the $n = 0$ scheme on
$\mathcal{Z}_2^3$). -/
theorem constructionB_example_3_2 :
    IsProbDist ![1 / 10, 3 / 10, 6 / 10] ∧
    Monotone (![1 / 10, 3 / 10, 6 / 10] : Fin 3 → ℝ) ∧
    IsTHotRepresentable 3 2 (capVec 2 (4 / 5) ![1 / 10, 3 / 10, 6 / 10]) ∧
    pseudoTokenCount 3 2 (4 / 5) ![1 / 10, 3 / 10, 6 / 10] = 0 ∧
    Nat.ceil ((∑ i : Fin 3, decompPX3 2 (4 / 5) ![1 / 10, 3 / 10, 6 / 10] i) /
      capVec 2 (4 / 5) ![1 / 10, 3 / 10, 6 / 10] ⟨2, by decide⟩) = 1 ∧
    extendedPXOfCount 3 2 1 (4 / 5) ![1 / 10, 3 / 10, 6 / 10] = ![1 / 10, 3 / 10, 4 / 10, 2 / 10] ∧
    Fintype.card (ReducedKey (3 + 1) 2) = 13 ∧
    ∃ (h_rep1 : IsTHotRepresentable (3 + 1) 2
        (extendedPXOfCount 3 2 1 (4 / 5) ![1 / 10, 3 / 10, 6 / 10])),
      IsValidScheme ![1 / 10, 3 / 10, 6 / 10]
        (schemeBPZOfCount 3 2 1 (by decide) (4 / 5) ![1 / 10, 3 / 10, 6 / 10] h_rep1)
        (schemeBPmOfCount 3 2 1 (4 / 5) ![1 / 10, 3 / 10, 6 / 10] h_rep1) ∧
      worstCaseFalseAlarm
        (schemeBPZOfCount 3 2 1 (by decide) (4 / 5) ![1 / 10, 3 / 10, 6 / 10] h_rep1)
        (schemeBDecoderOfCount 3 2 1) ≤ 4 / 5 ∧
      worstCaseMissDetection
        (schemeBPmOfCount 3 2 1 (4 / 5) ![1 / 10, 3 / 10, 6 / 10] h_rep1)
        (schemeBDecoderOfCount 3 2 1) ≤ 1 / 5 ∧
      ∀ (hPX : IsProbDist ![1 / 10, 3 / 10, 6 / 10])
        (hMono : Monotone (![1 / 10, 3 / 10, 6 / 10] : Fin 3 → ℝ)),
        worstCaseMissDetection
          (schemeBPm 3 2 (4 / 5) ![1 / 10, 3 / 10, 6 / 10]
            (by decide) (by norm_num) (by norm_num) hPX hMono)
          (schemeBDecoder 3 2 (4 / 5) ![1 / 10, 3 / 10, 6 / 10]) ≤ 1 / 5 := by
  have hrep0 : IsTHotRepresentable 3 2 (capVec 2 (4 / 5) ex32PX) := by
    refine (tHotRepresentable_iff_mul_le_sum (by decide) _).mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [capVec_apply, ex32PX]
    · rw [Fin.sum_univ_three]
      fin_cases i <;> norm_num [capVec_apply, ex32PX]
  have hR : ∑ i : Fin 3, decompPX3 2 (4 / 5) ex32PX i = 1 / 5 := by
    rw [Fin.sum_univ_three]; norm_num [decompPX3_apply, ex32PX]
  have ha2 : capVec 2 (4 / 5) ex32PX ⟨2, by decide⟩ = 2 / 5 := by
    norm_num [capVec_apply, ex32PX]
  have hceil : Nat.ceil ((∑ i : Fin 3, decompPX3 2 (4 / 5) ex32PX i) /
      capVec 2 (4 / 5) ex32PX ⟨2, by decide⟩) = 1 := by
    rw [hR, ha2, show ((1 / 5 : ℝ) / (2 / 5)) = 1 / 2 by norm_num]
    exact (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by norm_num, by norm_num⟩
  have hext1 : extendedPXOfCount 3 2 1 (4 / 5) ex32PX = ![1 / 10, 3 / 10, 4 / 10, 2 / 10] := by
    ext i
    fin_cases i
    · change extendedPXOfCount 3 2 1 (4 / 5) ex32PX (Fin.castAdd 1 0) = _
      rw [extendedPXOfCount_castAdd]; norm_num [capVec_apply, ex32PX]
    · change extendedPXOfCount 3 2 1 (4 / 5) ex32PX (Fin.castAdd 1 1) = _
      rw [extendedPXOfCount_castAdd]; norm_num [capVec_apply, ex32PX]
    · change extendedPXOfCount 3 2 1 (4 / 5) ex32PX (Fin.castAdd 1 2) = _
      rw [extendedPXOfCount_castAdd]; norm_num [capVec_apply, ex32PX]
    · change extendedPXOfCount 3 2 1 (4 / 5) ex32PX (Fin.natAdd 3 0) = _
      rw [extendedPXOfCount_natAdd, hR]; norm_num
  have hcard : Fintype.card (ReducedKey (3 + 1) 2) = 13 := by
    rw [card_reducedKey (by decide) (by decide)]
    decide
  have hrep1 : IsTHotRepresentable (3 + 1) 2 (extendedPXOfCount 3 2 1 (4 / 5) ex32PX) :=
    isTHotRepresentable_extendedPXOfCount_of_pos (by decide) (by decide) (by norm_num)
      (by norm_num) isProbDist_ex32PX (by rw [hR]; norm_num)
  have hRpos : 0 < 1 → 0 < ∑ i : Fin 3, decompPX3 2 (4 / 5) ex32PX i := fun _ ↦ by
    rw [hR]; norm_num
  have hbound : 1 - ∑ x : Fin 3, min ((4 / 5 : ℝ) / 2) (ex32PX x) = 1 / 5 := by
    rw [Fin.sum_univ_three]; norm_num [ex32PX]
  refine ⟨isProbDist_ex32PX, monotone_ex32PX, hrep0,
    pseudoTokenCount_eq_zero_of_isTHotRepresentable hrep0, hceil, hext1, hcard, hrep1,
    isValidScheme_schemeBOfCount (by decide) isProbDist_ex32PX hrep1 hRpos,
    worstCaseFalseAlarm_schemeBOfCount_le (by decide) isProbDist_ex32PX hrep1 hRpos, ?_, ?_⟩
  · exact (worstCaseMissDetection_schemeBOfCount_le (by decide) isProbDist_ex32PX hrep1
      hRpos).trans_eq hbound
  · intro hPX hMono
    exact (worstCaseMissDetection_schemeB_le (by decide) (by norm_num) (by norm_num)
      hPX hMono).trans_eq hbound

/-- Non-vacuity worked example with a strictly positive pseudo-token count
($N = 3, T = 2, \alpha = 0.8, P_X = (0.1, 0.2, 0.7)$): `pseudoTokenCount = 1`,
`extendedPX = (0.1, 0.2, 0.4, 0.3)`, `Fintype.card (ReducedKey (3 + 1) 2) = 13`,
`worstCaseFalseAlarm ≤ 0.8`, and `worstCaseMissDetection ≤ 0.3`. -/
theorem constructionB_example_3_2_pos :
    IsProbDist ![1 / 10, 2 / 10, 7 / 10] ∧
    Monotone (![1 / 10, 2 / 10, 7 / 10] : Fin 3 → ℝ) ∧
    ¬ IsTHotRepresentable 3 2 (capVec 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]) ∧
    ∃ hn : pseudoTokenCount 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10] = 1,
      Fintype.card
        (ReducedKey (3 + pseudoTokenCount 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]) 2) = 13 ∧
      (∀ i : Fin 4,
        extendedPX 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]
          (Fin.cast (by rw [hn]) i) =
          (![1 / 10, 2 / 10, 4 / 10, 3 / 10] : Fin 4 → ℝ) i) ∧
      ∀ (hPX : IsProbDist ![1 / 10, 2 / 10, 7 / 10])
        (hMono : Monotone (![1 / 10, 2 / 10, 7 / 10] : Fin 3 → ℝ)),
        IsValidScheme ![1 / 10, 2 / 10, 7 / 10]
          (schemeBPZ 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]
            (by decide) (by norm_num) (by norm_num) hPX hMono)
          (schemeBPm 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]
            (by decide) (by norm_num) (by norm_num) hPX hMono) ∧
        worstCaseFalseAlarm
          (schemeBPZ 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]
            (by decide) (by norm_num) (by norm_num) hPX hMono)
          (schemeBDecoder 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]) ≤ 4 / 5 ∧
        worstCaseMissDetection
          (schemeBPm 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]
            (by decide) (by norm_num) (by norm_num) hPX hMono)
          (schemeBDecoder 3 2 (4 / 5) ![1 / 10, 2 / 10, 7 / 10]) ≤ 3 / 10 := by
  have hnot : ¬ IsTHotRepresentable 3 2 (capVec 2 (4 / 5) ex32PosPX) := by
    intro hrep
    have hmul := ((tHotRepresentable_iff_mul_le_sum (by decide) _).mp hrep).2 ⟨2, by decide⟩
    rw [Fin.sum_univ_three] at hmul
    norm_num [capVec_apply, ex32PosPX] at hmul
  have hR : ∑ i : Fin 3, decompPX3 2 (4 / 5) ex32PosPX i = 3 / 10 := by
    rw [Fin.sum_univ_three]; norm_num [decompPX3_apply, ex32PosPX]
  have ha2 : capVec 2 (4 / 5) ex32PosPX ⟨2, by decide⟩ = 2 / 5 := by
    norm_num [capVec_apply, ex32PosPX]
  have hn : pseudoTokenCount 3 2 (4 / 5) ex32PosPX = 1 := by
    classical
    rw [pseudoTokenCount_def]
    simp only [hnot, ↓reduceIte, show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    rw [hR, ha2, show ((3 / 10 : ℝ) / (2 / 5)) = 3 / 4 by norm_num]
    exact (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by norm_num, by norm_num⟩
  have hcard :
      Fintype.card (ReducedKey (3 + pseudoTokenCount 3 2 (4 / 5) ex32PosPX) 2) = 13 := by
    rw [hn, card_reducedKey (by decide) (by decide)]
    decide
  have hbound : 1 - ∑ x : Fin 3, min ((4 / 5 : ℝ) / 2) (ex32PosPX x) = 3 / 10 := by
    rw [Fin.sum_univ_three]; norm_num [ex32PosPX]
  refine ⟨isProbDist_ex32PosPX, monotone_ex32PosPX, hnot, hn, hcard, fun i ↦ ?_,
    fun hPX hMono ↦ ⟨isValidScheme_schemeB (by decide) (by norm_num) (by norm_num) hPX hMono,
      worstCaseFalseAlarm_schemeB_le (by decide) (by norm_num) (by norm_num) hPX hMono,
      (worstCaseMissDetection_schemeB_le (by decide) (by norm_num) (by norm_num)
        hPX hMono).trans_eq hbound⟩⟩
  · fin_cases i
    · change extendedPX 3 2 (4 / 5) ex32PosPX
          (Fin.castAdd (pseudoTokenCount 3 2 (4 / 5) ex32PosPX) 0) = _
      rw [extendedPX_castAdd]; norm_num [capVec_apply, ex32PosPX]
    · change extendedPX 3 2 (4 / 5) ex32PosPX
          (Fin.castAdd (pseudoTokenCount 3 2 (4 / 5) ex32PosPX) 1) = _
      rw [extendedPX_castAdd]; norm_num [capVec_apply, ex32PosPX]
    · change extendedPX 3 2 (4 / 5) ex32PosPX
          (Fin.castAdd (pseudoTokenCount 3 2 (4 / 5) ex32PosPX) 2) = _
      rw [extendedPX_castAdd]; norm_num [capVec_apply, ex32PosPX]
    · change extendedPX 3 2 (4 / 5) ex32PosPX
          (Fin.natAdd 3 (⟨0, by rw [hn]; decide⟩ :
            Fin (pseudoTokenCount 3 2 (4 / 5) ex32PosPX))) = _
      rw [extendedPX_natAdd, hR, hn]; norm_num

end AchievabilityAndComparison

end Papers.arxiv_2604_08759
