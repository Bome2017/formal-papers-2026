module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28162.FisherIdentities

/-!
# Optimal Boolean Functions for Fisher Information

Formalization of unbiased and biased Fisher information optimality from Sections 4.1 and 4.2 of
Jun Chen, Shun Watanabe, and Lei Yu, *On The Most Discriminative Boolean Functions for Correlated
Sources* (`arXiv:2607.28162v1`):

1. **Unbiased Functions (Section 4.1)**: for $\rho \in (-1, 1)$ and unbiased Boolean
   functions $f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$,
   $G(n, f, g, \rho) \le \max_{1 \le k \le n} \frac{k^2 \rho^{2(k-1)}}{1 - \rho^{2k}}$.
2. **Biased Identical Functions (Section 4.2)**: the variance-reduction weight bound
   $F(\tau, \eta) \le F(\tau, 1/2) = \frac{1}{1 - \tau^2}$ and the bound
   $G(n, f, f, \rho) \le \max_{1 \le k \le n} \frac{k^2 \rho^{2(k-1)}}{1 - \rho^{2k}}$ for
   arbitrary Boolean functions $f$ and nonnegative correlation $\rho \in [0, 1)$.

## Main declarations

- `Papers.arxiv_2607_28162.fisherInfo_unbiased_le`
- `Papers.arxiv_2607_28162.fisherBiasedWeightFun`
- `Papers.arxiv_2607_28162.fisherBiasedWeightFun_le`
- `Papers.arxiv_2607_28162.fisherInfo_biased_le`

## Source correspondence

- `Most-Discriminative-Function.tex`, Section 4:
  Theorem `\label{theorem:Fisher-unbiased}` (Section 4.1),
  Lemma `\label{lemma:Fisher-proof-biased-unbiased}`, and
  Theorem `\label{theorem:Fisher-biased}` (Section 4.2).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open MeasureTheory
open scoped BigOperators BooleanFunction

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

private lemma sq_sum_mul_le_sum_mul_sq {ι : Type*} (s : Finset ι) (α u : ι → ℝ)
    (hα_nn : ∀ i ∈ s, 0 ≤ α i) (hα_sum : ∑ i ∈ s, α i = 1) :
    (∑ i ∈ s, α i * u i) ^ 2 ≤ ∑ i ∈ s, α i * u i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(α i)) (fun i ↦ √(α i) * u i)
  have h1 : (∑ i ∈ s, √(α i) * (√(α i) * u i)) = ∑ i ∈ s, α i * u i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hα_nn i hi)]
  have h2 : (∑ i ∈ s, √(α i) ^ 2) = 1 := by
    rw [← hα_sum]
    exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hα_nn i hi)
  have h3 : (∑ i ∈ s, (√(α i) * u i) ^ 2) = ∑ i ∈ s, α i * u i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_pow, Real.sq_sqrt (hα_nn i hi)]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

private lemma sSup_AK_nonneg {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
      Set.Icc 1 n) := by
  have h1 : (1 : ℝ) ^ 2 * ρ ^ (2 * (1 - 1)) / (1 - ρ ^ (2 * 1)) ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) :=
    le_csSup ((Set.finite_Icc 1 n).image _).bddAbove ⟨1, ⟨le_rfl, hn⟩, by simp⟩
  have hsq : ρ ^ 2 < 1 := (abs_lt.mp (by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ) two_ne_zero)).2
  have hpos : 0 ≤ (1 : ℝ) ^ 2 * ρ ^ (2 * (1 - 1)) / (1 - ρ ^ (2 * 1)) := by
    simp only [one_pow, Nat.sub_self, mul_zero, pow_zero, mul_one]
    exact div_nonneg zero_le_one (sub_pos.mpr hsq).le
  exact hpos.trans h1

private lemma sum_weight_one_sub_pow_pos {n : ℕ} (s : Finset (Finset (Fin n)))
    (hs : ∀ S ∈ s, S.Nonempty) (w : Finset (Fin n) → ℝ)
    (hw_nn : ∀ S ∈ s, 0 ≤ w S) (hw_sum : ∑ S ∈ s, w S = 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < ∑ S ∈ s, w S * (1 - ρ ^ (2 * S.card)) := by
  have hB_pos : ∀ S ∈ s, 0 < 1 - ρ ^ (2 * S.card) := fun S hS ↦ by
    have hpow : ρ ^ (2 * S.card) < 1 := (abs_lt.mp (by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ)
        (by have := (hs S hS).card_pos; omega))).2
    linarith
  by_contra hle; push Not at hle
  have hzero : ∑ S ∈ s, w S * (1 - ρ ^ (2 * S.card)) = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun S hS ↦ mul_nonneg (hw_nn S hS) (hB_pos S hS).le)
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun S hS ↦ mul_nonneg (hw_nn S hS) (hB_pos S hS).le)] at hzero
  have hw0 : ∑ S ∈ s, w S = 0 := Finset.sum_eq_zero fun S hS ↦
    (mul_eq_zero.mp (hzero S hS)).resolve_right (hB_pos S hS).ne'
  linarith

private lemma sum_weight_AK_div_le {n : ℕ} (s : Finset (Finset (Fin n)))
    (hs : ∀ S ∈ s, S.Nonempty) (w : Finset (Fin n) → ℝ)
    (hw_nn : ∀ S ∈ s, 0 ≤ w S) (hw_sum : ∑ S ∈ s, w S = 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (∑ S ∈ s, w S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) /
      (∑ S ∈ s, w S * (1 - ρ ^ (2 * S.card))) ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) := by
  have hden := sum_weight_one_sub_pow_pos s hs w hw_nn hw_sum hρ
  rw [div_le_iff₀ hden, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hSne := hs S hS
  have hB : 0 < 1 - ρ ^ (2 * S.card) := by
    have hpow : ρ ^ (2 * S.card) < 1 := (abs_lt.mp (by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ)
        (by have := hSne.card_pos; omega))).2
    linarith
  have hle : (S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)) / (1 - ρ ^ (2 * S.card)) ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) :=
    le_csSup ((Set.finite_Icc 1 n).image _).bddAbove
      ⟨S.card, ⟨hSne.card_pos, (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩, rfl⟩
  have hiB := (div_le_iff₀ hB).mp hle
  calc w S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))
      ≤ w S * (sSup _ * (1 - ρ ^ (2 * S.card))) := mul_le_mul_of_nonneg_left hiB (hw_nn S hS)
    _ = sSup _ * (w S * (1 - ρ ^ (2 * S.card))) := by ring

/-- **Unbiased Fisher information optimality**: for $\rho \in (-1, 1)$ and unbiased Boolean-valued
functions $f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$
($\widehat{f}(\emptyset) = \widehat{g}(\emptyset) = 0$),
$G(n, f, g, \rho) \le \max_{1 \le k \le n} \frac{k^2 \rho^{2(k-1)}}{1 - \rho^{2k}}$. -/
theorem fisherInfo_unbiased_le {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0) :
    correlatedFisherInfo n f g ρ ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact InformationTheory.amariKobayashiConjecture_zero ρ f g
  · classical
    let s := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty)
    have hs : ∀ S ∈ s, S.Nonempty := fun S hS ↦ (Finset.mem_filter.mp hS).2
    have hparseval : ∀ h : Ω[n] → ℝ, IsBoolValued h → fourierCoeff h ∅ = 0 →
        ∑ S ∈ s, |fourierCoeff h S| ^ 2 = 1 := fun h hh hh0 ↦ by
      have hp := (parseval h).symm.trans hh.cubeExpect_sq
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))),
        hh0, sq, mul_zero, zero_add] at hp
      simp_rw [sq_abs]
      refine Eq.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl) hp
      ext S; simp [s, Finset.nonempty_iff_ne_empty]
    let K : ℝ := ∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S|
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hK_le : K ≤ 1 := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
        (fun S ↦ |fourierCoeff f S|) (fun S ↦ |fourierCoeff g S|)
      rw [hparseval f hf hf0, hparseval g hg hg0, Real.sqrt_one, mul_one] at hcs
      simpa only [K, abs_mul] using hcs
    have hcorr : |cubeInner f (noiseOp ρ g)| < 1 := by
      have hsum_eq : cubeInner f (noiseOp ρ g) =
          ∑ S ∈ s, ρ ^ S.card * fourierCoeff f S * fourierCoeff g S := by
        have hc := crossCorrCoeff_eq_sum f g ρ
        rw [crossCorrCoeff_def, hf0, hg0, mul_zero, sub_zero] at hc
        linarith
      rw [hsum_eq]
      have hle : |∑ S ∈ s, ρ ^ S.card * fourierCoeff f S * fourierCoeff g S| ≤ |ρ| * K := by
        calc |∑ S ∈ s, ρ ^ S.card * fourierCoeff f S * fourierCoeff g S|
            ≤ ∑ S ∈ s, |ρ ^ S.card * fourierCoeff f S * fourierCoeff g S| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ S ∈ s, |ρ| ^ S.card * |fourierCoeff f S * fourierCoeff g S| := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [mul_assoc, abs_mul, abs_pow]
          _ ≤ ∑ S ∈ s, |ρ| * |fourierCoeff f S * fourierCoeff g S| := by
              refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              simpa using pow_le_pow_of_le_one (abs_nonneg ρ) (abs_lt.mpr hρ).le (hs S hS).card_pos
          _ = |ρ| * K := (Finset.mul_sum s _ |ρ|).symm
      exact hle.trans_lt (by nlinarith [abs_nonneg ρ, abs_lt.mpr hρ])
    rw [correlatedFisherInfo_apply,
      InformationTheory.toReal_fisherInfo_realOutputJointFamily_of_unbiased hf hg hf0 hg0 hρ hcorr]
    rcases eq_or_lt_of_le hK_nn with hK0 | hK_pos
    · have hzero : ∀ S ∈ s, fourierCoeff f S * fourierCoeff g S = 0 := fun S hS ↦ by
        have hle : |fourierCoeff f S * fourierCoeff g S| ≤ K :=
          Finset.single_le_sum (fun T _ ↦ abs_nonneg (fourierCoeff f T * fourierCoeff g T)) hS
        rw [← hK0] at hle
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      have hnum0 : (∑ S ∈ s, (S.card : ℝ) * ρ ^ (S.card - 1) *
          fourierCoeff f S * fourierCoeff g S) = 0 := Finset.sum_eq_zero fun S hS ↦ by
        rw [mul_assoc _ (fourierCoeff f S), hzero S hS, mul_zero]
      rw [hnum0, sq, mul_zero, zero_div]
      exact sSup_AK_nonneg hn hρ
    · let α : Finset (Fin n) → ℝ := fun S ↦ |fourierCoeff f S * fourierCoeff g S| / K
      let β : Finset (Fin n) → ℝ := fun S ↦
        if 0 ≤ fourierCoeff f S * fourierCoeff g S then 1 else -1
      have hα_nn : ∀ S ∈ s, 0 ≤ α S := fun S _ ↦ div_nonneg (abs_nonneg _) hK_pos.le
      have hα_sum : ∑ S ∈ s, α S = 1 := by
        simp_rw [α, ← Finset.sum_div]
        exact div_self hK_pos.ne'
      have hβ_sq : ∀ S, β S ^ 2 = 1 := fun S ↦ by
        dsimp [β]; split_ifs <;> norm_num
      have hfg_eq : ∀ S, fourierCoeff f S * fourierCoeff g S = K * (α S * β S) := fun S ↦ by
        dsimp [α, β]
        split_ifs with hnonneg
        · rw [abs_of_nonneg hnonneg]; field_simp [hK_pos.ne']
        · rw [abs_of_neg (lt_of_not_ge hnonneg)]; field_simp [hK_pos.ne']
      have hnum_eq : (∑ S ∈ s, (S.card : ℝ) * ρ ^ (S.card - 1) *
          fourierCoeff f S * fourierCoeff g S) =
          K * ∑ S ∈ s, α S * (β S * (S.card : ℝ) * ρ ^ (S.card - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [mul_assoc _ (fourierCoeff f S), hfg_eq S]
        ring
      have hden_eq : cubeInner f (noiseOp ρ g) =
          K * ∑ S ∈ s, α S * (β S * ρ ^ S.card) := by
        have hc := crossCorrCoeff_eq_sum f g ρ
        rw [crossCorrCoeff_def, hf0, hg0, mul_zero, sub_zero] at hc
        have hsum : cubeInner f (noiseOp ρ g) =
            ∑ S ∈ s, ρ ^ S.card * fourierCoeff f S * fourierCoeff g S := by linarith
        rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [mul_assoc _ (fourierCoeff f S), hfg_eq S]
        ring
      have hnum_le : (∑ S ∈ s, (S.card : ℝ) * ρ ^ (S.card - 1) *
          fourierCoeff f S * fourierCoeff g S) ^ 2 ≤
          K ^ 2 * ∑ S ∈ s, α S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1))) := by
        rw [hnum_eq, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
        have hj := sq_sum_mul_le_sum_mul_sq s α
          (fun S ↦ β S * (S.card : ℝ) * ρ ^ (S.card - 1)) hα_nn hα_sum
        refine hj.trans_eq (Finset.sum_congr rfl fun S _ ↦ ?_)
        rw [mul_pow, mul_pow, hβ_sq S, one_mul, ← pow_mul, mul_comm (S.card - 1) 2]
      have hden_le : cubeInner f (noiseOp ρ g) ^ 2 ≤
          K ^ 2 * ∑ S ∈ s, α S * ρ ^ (2 * S.card) := by
        rw [hden_eq, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
        have hj := sq_sum_mul_le_sum_mul_sq s α (fun S ↦ β S * ρ ^ S.card) hα_nn hα_sum
        refine hj.trans_eq (Finset.sum_congr rfl fun S _ ↦ ?_)
        rw [mul_pow, hβ_sq S, one_mul, ← pow_mul, mul_comm S.card 2]
      have hsum_B_pos := sum_weight_one_sub_pow_pos s hs α hα_nn hα_sum hρ
      have hden_ge : K ^ 2 * ∑ S ∈ s, α S * (1 - ρ ^ (2 * S.card)) ≤
          1 - cubeInner f (noiseOp ρ g) ^ 2 := by
        have hsplit : ∑ S ∈ s, α S * (1 - ρ ^ (2 * S.card)) =
            1 - ∑ S ∈ s, α S * ρ ^ (2 * S.card) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hα_sum]
        rw [hsplit]
        have hK_sq : K ^ 2 ≤ 1 := by nlinarith
        linarith
      have hK_den_pos : 0 < K ^ 2 * ∑ S ∈ s, α S * (1 - ρ ^ (2 * S.card)) :=
        mul_pos (sq_pos_of_pos hK_pos) hsum_B_pos
      have hsum_A_nn : 0 ≤ K ^ 2 * ∑ S ∈ s, α S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1))) :=
        mul_nonneg (sq_nonneg K) (Finset.sum_nonneg fun S hS ↦
          mul_nonneg (hα_nn S hS) (mul_nonneg (sq_nonneg _) (by rw [pow_mul]; positivity)))
      have hdiv1 : (∑ S ∈ s, (S.card : ℝ) * ρ ^ (S.card - 1) *
          fourierCoeff f S * fourierCoeff g S) ^ 2 / (1 - cubeInner f (noiseOp ρ g) ^ 2) ≤
          (∑ S ∈ s, α S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) /
            (∑ S ∈ s, α S * (1 - ρ ^ (2 * S.card))) := by
        calc (∑ S ∈ s, (S.card : ℝ) * ρ ^ (S.card - 1) *
              fourierCoeff f S * fourierCoeff g S) ^ 2 / (1 - cubeInner f (noiseOp ρ g) ^ 2)
            ≤ (K ^ 2 * ∑ S ∈ s, α S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) /
                (1 - cubeInner f (noiseOp ρ g) ^ 2) :=
              div_le_div_of_nonneg_right hnum_le (by linarith [hK_den_pos])
          _ ≤ (K ^ 2 * ∑ S ∈ s, α S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) /
                (K ^ 2 * ∑ S ∈ s, α S * (1 - ρ ^ (2 * S.card))) :=
              div_le_div_of_nonneg_left hsum_A_nn hK_den_pos hden_ge
          _ = (∑ S ∈ s, α S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) /
                (∑ S ∈ s, α S * (1 - ρ ^ (2 * S.card))) :=
              mul_div_mul_left _ _ (sq_pos_of_pos hK_pos).ne'
      exact hdiv1.trans (sum_weight_AK_div_le s hs α hα_nn hα_sum hρ)

/-- Auxiliary rational weight function $F(\tau, \eta)$ appearing in the biased-to-unbiased
Fisher information reduction. -/
def fisherBiasedWeightFun (τ η : ℝ) : ℝ :=
  (1 - η) ^ 2 * η ^ 2 / ((1 - η) ^ 2 + (1 - η) * η * τ) +
    (1 - η) ^ 2 * η ^ 2 / (η ^ 2 + (1 - η) * η * τ) +
    2 * (1 - η) ^ 2 * η ^ 2 / ((1 - η) * η - (1 - η) * η * τ)

/-- Definitional unfolding of `fisherBiasedWeightFun`. -/
lemma fisherBiasedWeightFun_def (τ η : ℝ) :
    fisherBiasedWeightFun τ η =
      (1 - η) ^ 2 * η ^ 2 / ((1 - η) ^ 2 + (1 - η) * η * τ) +
        (1 - η) ^ 2 * η ^ 2 / (η ^ 2 + (1 - η) * η * τ) +
        2 * (1 - η) ^ 2 * η ^ 2 / ((1 - η) * η - (1 - η) * η * τ) := rfl

/-- Pointwise evaluation of `fisherBiasedWeightFun`. -/
@[simp, grind =] lemma fisherBiasedWeightFun_apply (τ η : ℝ) :
    fisherBiasedWeightFun τ η =
      (1 - η) ^ 2 * η ^ 2 / ((1 - η) ^ 2 + (1 - η) * η * τ) +
        (1 - η) ^ 2 * η ^ 2 / (η ^ 2 + (1 - η) * η * τ) +
        2 * (1 - η) ^ 2 * η ^ 2 / ((1 - η) * η - (1 - η) * η * τ) := rfl

private lemma fisherBiasedWeightFun_sub_eq {τ η : ℝ} (hτ1 : τ ≠ 1) (hτm1 : τ ≠ -1)
    (hη0 : η ≠ 0) (hη1 : η ≠ 1) (hd1 : 1 - η + η * τ ≠ 0) (hd2 : η + τ - η * τ ≠ 0) :
    1 / (1 - τ ^ 2) - fisherBiasedWeightFun τ η =
      τ * (1 - 2 * η) ^ 2 / ((1 - τ ^ 2) * (1 - η + η * τ) * (η + τ - η * τ)) := by
  rw [fisherBiasedWeightFun_apply]
  have h1mη : 1 - η ≠ 0 := sub_ne_zero.mpr hη1.symm
  have h1mτ : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ1.symm
  have h1pτ : 1 + τ ≠ 0 := fun h ↦ hτm1 (by linarith)
  have h1τ2 : 1 - τ ^ 2 ≠ 0 := fun h ↦ by
    rcases mul_eq_zero.mp (show (1 - τ) * (1 + τ) = 0 by linear_combination h) with ha | hb
    · exact h1mτ ha
    · exact h1pτ hb
  set D : ℝ := (1 - τ ^ 2) * (1 - η + η * τ) * (η + τ - η * τ)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero h1τ2 hd1) hd2
  have ht0 : 1 / (1 - τ ^ 2) = ((1 - η + η * τ) * (η + τ - η * τ)) / D := by
    rw [div_eq_div_iff h1τ2 hD]; dsimp [D]; ring
  have ht1 : (1 - η) ^ 2 * η ^ 2 / ((1 - η) ^ 2 + (1 - η) * η * τ) =
      ((1 - η) * η ^ 2 * (1 - τ ^ 2) * (η + τ - η * τ)) / D := by
    rw [div_eq_div_iff (by rw [show (1 - η) ^ 2 + (1 - η) * η * τ =
      (1 - η) * (1 - η + η * τ) by ring]; exact mul_ne_zero h1mη hd1) hD]
    dsimp [D]; ring
  have ht2 : (1 - η) ^ 2 * η ^ 2 / (η ^ 2 + (1 - η) * η * τ) =
      ((1 - η) ^ 2 * η * (1 - τ ^ 2) * (1 - η + η * τ)) / D := by
    rw [div_eq_div_iff (by rw [show η ^ 2 + (1 - η) * η * τ =
      η * (η + τ - η * τ) by ring]; exact mul_ne_zero hη0 hd2) hD]
    dsimp [D]; ring
  have ht3 : 2 * (1 - η) ^ 2 * η ^ 2 / ((1 - η) * η - (1 - η) * η * τ) =
      (2 * (1 - η) * η * (1 + τ) * (1 - η + η * τ) * (η + τ - η * τ)) / D := by
    rw [div_eq_div_iff (by rw [show (1 - η) * η - (1 - η) * η * τ =
      (1 - η) * η * (1 - τ) by ring]; exact mul_ne_zero (mul_ne_zero h1mη hη0) h1mτ) hD]
    dsimp [D]; ring
  rw [ht0, ht1, ht2, ht3, ← add_div, ← add_div, ← sub_div]
  congr 1
  ring

/-- **Biased-to-unbiased Fisher weight bound**: for $\tau \in (0, 1)$ and $\eta \in (0, 1)$,
$F(\tau, \eta) \le F(\tau, 1/2) = \frac{1}{1 - \tau^2}$. -/
lemma fisherBiasedWeightFun_le {τ η : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    fisherBiasedWeightFun τ η ≤ fisherBiasedWeightFun τ (1 / 2) ∧
      fisherBiasedWeightFun τ (1 / 2) = 1 / (1 - τ ^ 2) := by
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h1pτ : 0 < 1 + τ := by linarith [hτ.1]
  have h1τ2 : 0 < 1 - τ ^ 2 := by nlinarith
  have hhalf : fisherBiasedWeightFun τ (1 / 2) = 1 / (1 - τ ^ 2) := by
    have hd1 : 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * τ ≠ 0 := by linarith [hτ.1]
    have hd2 : (1 / 2 : ℝ) + τ - (1 / 2 : ℝ) * τ ≠ 0 := by linarith [hτ.1]
    have hsub := fisherBiasedWeightFun_sub_eq hτ.2.ne (by linarith [hτ.1])
      (by norm_num) (by norm_num) hd1 hd2
    have hnum0 : τ * (1 - 2 * (1 / 2 : ℝ)) ^ 2 = 0 := by ring
    rw [hnum0, zero_div, sub_eq_zero] at hsub
    exact hsub.symm
  refine ⟨?_, hhalf⟩
  have hητ : 0 < η * τ := mul_pos hη.1 hτ.1
  have h1mητ : 0 < (1 - η) * τ := mul_pos (sub_pos.mpr hη.2) hτ.1
  have hd1 : 0 < 1 - η + η * τ := by linarith [hη.2]
  have hd2 : 0 < η + τ - η * τ := by linarith [hη.1]
  have hsub := fisherBiasedWeightFun_sub_eq hτ.2.ne (by linarith [hτ.1])
    hη.1.ne' hη.2.ne hd1.ne' hd2.ne'
  have hnn : 0 ≤ τ * (1 - 2 * η) ^ 2 / ((1 - τ ^ 2) * (1 - η + η * τ) * (η + τ - η * τ)) :=
    div_nonneg (mul_nonneg hτ.1.le (sq_nonneg _)) (mul_nonneg (mul_nonneg h1τ2.le hd1.le) hd2.le)
  rw [hhalf]
  linarith

private lemma fisherBiasedWeightFun_le_of_mem_Ico {τ η : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    fisherBiasedWeightFun τ η ≤ 1 / (1 - τ ^ 2) := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · rw [fisherBiasedWeightFun_apply]
    have h1mη : 1 - η ≠ 0 := sub_ne_zero.mpr hη.2.ne.symm
    have hη0 : η ≠ 0 := hη.1.ne'
    have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h02, sub_zero, div_one, mul_zero, add_zero, sub_zero]
    field_simp [hη0, h1mη]
    exact le_of_eq (by ring)
  · have h := fisherBiasedWeightFun_le ⟨hτ_pos, hτ.2⟩ hη
    exact h.1.trans_eq h.2

/-- **Biased identical-function Fisher information optimality**: for $\rho \in [0, 1)$ and any
Boolean-valued function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$,
$G(n, f, f, \rho) \le \max_{1 \le k \le n} \frac{k^2 \rho^{2(k-1)}}{1 - \rho^{2k}}$. -/
theorem fisherInfo_biased_le {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    correlatedFisherInfo n f f ρ ≤
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact InformationTheory.amariKobayashiConjecture_zero ρ f f
  · have hρ_Ioo : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
    by_cases hconst : ∃ c : ℝ, f = fun _ ↦ c
    · have hfam : realOutputJointFamily f f = fun _ ↦ realOutputJointFamily f f ρ :=
        funext fun r ↦ realOutputJointFamily_eq_const_of_isConst hf hf (Or.inl hconst) r ρ
      rw [correlatedFisherInfo_apply, hfam, InformationTheory.fisherInfo_const, ENNReal.toReal_zero]
      exact sSup_AK_nonneg hn hρ_Ioo
    · classical
      let s := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty)
      have hs : ∀ S ∈ s, S.Nonempty := fun S hS ↦ (Finset.mem_filter.mp hS).2
      have hf0_lt : |fourierCoeff f ∅| < 1 := by
        have hp := (parseval f).symm.trans hf.cubeExpect_sq
        have hle : fourierCoeff f ∅ ^ 2 ≤ 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
          linarith [Finset.sum_nonneg (s := Finset.univ.erase (∅ : Finset (Fin n)))
            fun S _ ↦ sq_nonneg (fourierCoeff f S)]
        have hne1 : fourierCoeff f ∅ ≠ 1 := fun h1 ↦ by
          have hex : cubeExpect (fun x ↦ 1 - f x) = 0 := by
            rw [cubeExpect_sub, cubeExpect_const, ← fourierCoeff_empty, h1, sub_self]
          rw [cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ by
            rcases hf x with hx | hx <;> linarith)] at hex
          exact hconst ⟨1, funext fun x ↦ by linarith [hex x]⟩
        have hnem1 : fourierCoeff f ∅ ≠ -1 := fun hm1 ↦ by
          have hex : cubeExpect (fun x ↦ f x + 1) = 0 := by
            rw [cubeExpect_add, cubeExpect_const, ← fourierCoeff_empty, hm1, neg_add_cancel]
          rw [cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ by
            rcases hf x with hx | hx <;> linarith)] at hex
          exact hconst ⟨-1, funext fun x ↦ by linarith [hex x]⟩
        exact abs_lt.mpr ⟨lt_of_le_of_ne (by nlinarith) hnem1.symm,
          lt_of_le_of_ne (by nlinarith) hne1⟩
      let η : ℝ := marginalPos f
      have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := by
        obtain ⟨ha, hb⟩ := abs_lt.mp hf0_lt
        exact ⟨by dsimp [η, marginalPos_def]; linarith, by dsimp [η, marginalPos_def]; linarith⟩
      have h1mη_eq : 1 - η = marginalNeg f := by
        dsimp [η, marginalPos_def, marginalNeg_def]; ring
      have h4η_pos : 0 < 4 * η * (1 - η) := by nlinarith [hη_mem.1, hη_mem.2]
      have hsum_sq : ∑ S ∈ s, fourierCoeff f S ^ 2 = 4 * η * (1 - η) := by
        have hp := (parseval f).symm.trans hf.cubeExpect_sq
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
        have hsub : ∑ S ∈ s, fourierCoeff f S ^ 2 =
            ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff f S ^ 2 := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S; simp [s, Finset.nonempty_iff_ne_empty]
        rw [hsub]
        have h4 : 4 * η * (1 - η) = 1 - fourierCoeff f ∅ ^ 2 := by
          dsimp [η, marginalPos_def]; ring
        linarith
      let τ : ℝ := (∑ S ∈ s, fourierCoeff f S ^ 2 * ρ ^ S.card) / (4 * η * (1 - η))
      let τ' : ℝ := (∑ S ∈ s, fourierCoeff f S ^ 2 * (S.card : ℝ) * ρ ^ (S.card - 1)) /
        (4 * η * (1 - η))
      have hτ_mem : τ ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Finset.sum_nonneg fun S _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1 _)) h4η_pos.le, ?_⟩
        rw [div_lt_one h4η_pos, ← hsum_sq]
        have hle : ∑ S ∈ s, fourierCoeff f S ^ 2 * ρ ^ S.card ≤
            ∑ S ∈ s, fourierCoeff f S ^ 2 * ρ := by
          refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa using pow_le_pow_of_le_one hρ.1 hρ.2.le (hs S hS).card_pos
        rw [← Finset.sum_mul, hsum_sq] at hle
        nlinarith [hρ.2]
      have hfi_eq : correlatedFisherInfo n f f ρ = fisherBiasedWeightFun τ η * τ' ^ 2 := by
        rw [correlatedFisherInfo_eq_fourierSum hf hf hρ_Ioo]
        have hs1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
            ρ ^ S.card * fourierCoeff f S * fourierCoeff f S) = 4 * η * (1 - η) * τ := by
          dsimp [τ]
          rw [mul_div_cancel₀ _ h4η_pos.ne']
          refine Finset.sum_congr rfl fun S _ ↦ by ring
        have hs2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
            (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff f S) =
            4 * η * (1 - η) * τ' := by
          dsimp [τ']
          rw [mul_div_cancel₀ _ h4η_pos.ne']
          refine Finset.sum_congr rfl fun S _ ↦ by ring
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, boolSign_false, boolSign_true]
        rw [hs1, hs2, ← h1mη_eq, fisherBiasedWeightFun_apply]
        have h1mη : 0 < 1 - η := sub_pos.mpr hη_mem.2
        have hτ0 : 0 ≤ τ := hτ_mem.1
        have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_mem.2
        have hd1 : (1 - η) ^ 2 + (1 - η) * η * τ ≠ 0 := by
          nlinarith [sq_pos_of_pos h1mη, mul_nonneg (mul_nonneg h1mη.le hη_mem.1.le) hτ0]
        have hd2 : η ^ 2 + (1 - η) * η * τ ≠ 0 := by
          nlinarith [sq_pos_of_pos hη_mem.1, mul_nonneg (mul_nonneg h1mη.le hη_mem.1.le) hτ0]
        have hd3 : (1 - η) * η - (1 - η) * η * τ ≠ 0 := by
          have hpos3 : 0 < (1 - η) * η * (1 - τ) := mul_pos (mul_pos h1mη hη_mem.1) h1mτ
          linarith
        have hd1' : 4 * (1 - η) * (1 - η) + -1 * -1 * (4 * η * (1 - η) * τ) ≠ 0 := by
          rw [show 4 * (1 - η) * (1 - η) + -1 * -1 * (4 * η * (1 - η) * τ) =
            4 * ((1 - η) ^ 2 + (1 - η) * η * τ) by ring]
          exact mul_ne_zero (by norm_num) hd1
        have hd2' : 4 * η * η + 1 * 1 * (4 * η * (1 - η) * τ) ≠ 0 := by
          rw [show 4 * η * η + 1 * 1 * (4 * η * (1 - η) * τ) =
            4 * (η ^ 2 + (1 - η) * η * τ) by ring]
          exact mul_ne_zero (by norm_num) hd2
        have hd3a : 4 * (1 - η) * η + -1 * 1 * (4 * η * (1 - η) * τ) ≠ 0 := by
          rw [show 4 * (1 - η) * η + -1 * 1 * (4 * η * (1 - η) * τ) =
            4 * ((1 - η) * η - (1 - η) * η * τ) by ring]
          exact mul_ne_zero (by norm_num) hd3
        have hd3b : 4 * η * (1 - η) + 1 * -1 * (4 * η * (1 - η) * τ) ≠ 0 := by
          rw [show 4 * η * (1 - η) + 1 * -1 * (4 * η * (1 - η) * τ) =
            4 * ((1 - η) * η - (1 - η) * η * τ) by ring]
          exact mul_ne_zero (by norm_num) hd3
        have hq1 : (1 / 4 : ℝ) * (-1 * -1 * (4 * η * (1 - η) * τ')) ^ 2 /
            (4 * (1 - η) * (1 - η) + -1 * -1 * (4 * η * (1 - η) * τ)) =
            (1 - η) ^ 2 * η ^ 2 * τ' ^ 2 / ((1 - η) ^ 2 + (1 - η) * η * τ) := by
          rw [div_eq_div_iff hd1' hd1]; ring
        have hq2 : (1 / 4 : ℝ) * (-1 * 1 * (4 * η * (1 - η) * τ')) ^ 2 /
            (4 * (1 - η) * η + -1 * 1 * (4 * η * (1 - η) * τ)) =
            (1 - η) ^ 2 * η ^ 2 * τ' ^ 2 / ((1 - η) * η - (1 - η) * η * τ) := by
          rw [div_eq_div_iff hd3a hd3]; ring
        have hq3 : (1 / 4 : ℝ) * (1 * -1 * (4 * η * (1 - η) * τ')) ^ 2 /
            (4 * η * (1 - η) + 1 * -1 * (4 * η * (1 - η) * τ)) =
            (1 - η) ^ 2 * η ^ 2 * τ' ^ 2 / ((1 - η) * η - (1 - η) * η * τ) := by
          rw [div_eq_div_iff hd3b hd3]; ring
        have hq4 : (1 / 4 : ℝ) * (1 * 1 * (4 * η * (1 - η) * τ')) ^ 2 /
            (4 * η * η + 1 * 1 * (4 * η * (1 - η) * τ)) =
            (1 - η) ^ 2 * η ^ 2 * τ' ^ 2 / (η ^ 2 + (1 - η) * η * τ) := by
          rw [div_eq_div_iff hd2' hd2]; ring
        rw [hq1, hq2, hq3, hq4]
        ring
      let w : Finset (Fin n) → ℝ := fun S ↦ fourierCoeff f S ^ 2 / (4 * η * (1 - η))
      have hw_nn : ∀ S ∈ s, 0 ≤ w S := fun S _ ↦ div_nonneg (sq_nonneg _) h4η_pos.le
      have hw_sum : ∑ S ∈ s, w S = 1 := by
        simp_rw [w, ← Finset.sum_div, hsum_sq]
        exact div_self h4η_pos.ne'
      have hτ'_eq : τ' = ∑ S ∈ s, w S * ((S.card : ℝ) * ρ ^ (S.card - 1)) := by
        dsimp [τ', w]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ ↦ by ring
      have hτ_eq : τ = ∑ S ∈ s, w S * ρ ^ S.card := by
        dsimp [τ, w]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ ↦ by ring
      have hnum_le : τ' ^ 2 ≤ ∑ S ∈ s, w S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1))) := by
        rw [hτ'_eq]
        refine (sq_sum_mul_le_sum_mul_sq s w
          (fun S ↦ (S.card : ℝ) * ρ ^ (S.card - 1)) hw_nn hw_sum).trans_eq
          (Finset.sum_congr rfl fun S _ ↦ ?_)
        rw [mul_pow, ← pow_mul, mul_comm (S.card - 1) 2]
      have hτsq_le : τ ^ 2 ≤ ∑ S ∈ s, w S * ρ ^ (2 * S.card) := by
        rw [hτ_eq]
        refine (sq_sum_mul_le_sum_mul_sq s w (fun S ↦ ρ ^ S.card) hw_nn hw_sum).trans_eq
          (Finset.sum_congr rfl fun S _ ↦ ?_)
        rw [← pow_mul, mul_comm S.card 2]
      have hsum_B_pos := sum_weight_one_sub_pow_pos s hs w hw_nn hw_sum hρ_Ioo
      have hden_ge : ∑ S ∈ s, w S * (1 - ρ ^ (2 * S.card)) ≤ 1 - τ ^ 2 := by
        have hsplit : ∑ S ∈ s, w S * (1 - ρ ^ (2 * S.card)) =
            1 - ∑ S ∈ s, w S * ρ ^ (2 * S.card) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
        linarith
      have hsum_A_nn : 0 ≤ ∑ S ∈ s, w S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1))) :=
        Finset.sum_nonneg fun S hS ↦
          mul_nonneg (hw_nn S hS) (mul_nonneg (sq_nonneg _) (by rw [pow_mul]; positivity))
      have hwt := fisherBiasedWeightFun_le_of_mem_Ico hτ_mem hη_mem
      calc correlatedFisherInfo n f f ρ
          = fisherBiasedWeightFun τ η * τ' ^ 2 := hfi_eq
        _ ≤ (1 / (1 - τ ^ 2)) * τ' ^ 2 := mul_le_mul_of_nonneg_right hwt (sq_nonneg τ')
        _ = τ' ^ 2 / (1 - τ ^ 2) := by ring
        _ ≤ (∑ S ∈ s, w S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) / (1 - τ ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by linarith [hsum_B_pos])
        _ ≤ (∑ S ∈ s, w S * ((S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)))) /
              (∑ S ∈ s, w S * (1 - ρ ^ (2 * S.card))) :=
            div_le_div_of_nonneg_left hsum_A_nn hsum_B_pos hden_ge
        _ ≤ sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
              Set.Icc 1 n) := sum_weight_AK_div_le s hs w hw_nn hw_sum hρ_Ioo

end Papers.arxiv_2607_28162
