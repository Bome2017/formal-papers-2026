module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.LowWeightJump

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Escape Potential and Bounded-Weight Pair Analysis (Lemma 3.9 Helpers)

This module establishes the escape potential function $R_t = (n / (2 X_t))^{\theta a}$,
the one-step ratio split (Eq. `\label{eq:rt-exp}`), and the bounded-weight no-$11$-pair
decay bound used in the proof of Lemma 3.9 (`\label{lem:escape-time}`, lines 854–909) of
Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from
Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.escapePotential`: potential $(n / (2u))^{\theta a}$ on $[a, n/2)$.
* `Papers.arxiv_2608_18536.relRatio_sum_le_split`: one-step ratio split Eq. `(eq:rt-exp)`.
* `Papers.arxiv_2608_18536.has11Pair`, `Papers.arxiv_2608_18536.card_has11Pair_div_le`,
  `Papers.arxiv_2608_18536.goodPerm_relRatio_le`: bounded-weight no-$11$-pair analysis.

## Source correspondence

* `arxiv_ver.tex`, Section 3.2 (lines 854–908).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Potential Function and Eq. (eq:rt-exp) -/

/-- Potential function $(n / (2u))^{\theta a}$ on $u \in [a, n / 2)$ and $0$ outside, used in
Lemma 3.9 (`arxiv_ver.tex`, lines 854–859). -/
noncomputable def escapePotential (n : ℕ) (theta : ℝ) (a u : ℕ) : ℝ :=
  if a ≤ u ∧ 2 * u < n then ((n : ℝ) / (2 * (u : ℝ))) ^ (theta * (a : ℝ)) else 0

lemma escapePotential_def (n : ℕ) (theta : ℝ) (a u : ℕ) :
    escapePotential n theta a u =
      if a ≤ u ∧ 2 * u < n then ((n : ℝ) / (2 * (u : ℝ))) ^ (theta * (a : ℝ)) else 0 := rfl

lemma escapePotential_nonneg {n : ℕ} {theta : ℝ} {a u : ℕ} :
    0 ≤ escapePotential n theta a u := by
  rw [escapePotential_def]; split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

lemma one_le_escapePotential {n : ℕ} {theta : ℝ} (htheta : 0 ≤ theta) {a u : ℕ}
    (ha : a ≤ u) (hu : 2 * u < n) :
    1 ≤ escapePotential n theta a u := by
  rw [escapePotential_def]
  simp only [ha, hu, and_self, ↓reduceIte]
  rcases Nat.eq_zero_or_pos u with rfl | _
  · simp [show theta * (a : ℝ) = 0 from by
      have : a = 0 := by omega
      simp [this]]
  · have hratio : (1 : ℝ) ≤ (n : ℝ) / (2 * (u : ℝ)) := by
      rw [one_le_div (by positivity)]; exact_mod_cast hu.le
    exact Real.one_le_rpow hratio (by positivity)

lemma escapePotential_le_rpow {n : ℕ} {theta : ℝ} (htheta : 0 ≤ theta) {a u : ℕ}
    (hu1 : 1 ≤ u) :
    escapePotential n theta a u ≤ (n : ℝ) ^ (theta * (a : ℝ)) := by
  rw [escapePotential_def]; split_ifs with h
  · refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hu2 : (1 : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * u)
    exact div_le_self (by positivity) hu2
  · positivity

private lemma escapePotential_eq_mul {n : ℕ} {theta : ℝ} {a u ℓ : ℕ}
    (hau : a ≤ u) (hu : 2 * u < n) (haℓ : a ≤ ℓ) (hℓ : 2 * ℓ < n) (hu1 : 1 ≤ u) :
    escapePotential n theta a ℓ =
      escapePotential n theta a u * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) := by
  rw [escapePotential_def, escapePotential_def]
  simp only [hau, hu, haℓ, hℓ, and_self, ↓reduceIte]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  have hu0 : (u : ℝ) ≠ 0 := by positivity
  field_simp [hu0]

lemma oneStep_potential_eq_of_low {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (theta : ℝ) {a u : ℕ}
    (hau : a ≤ u) (hu : 2 * u < n) (hu1 : 1 ≤ u) :
    ∑ ℓ ∈ Finset.range (n + 1),
        weightChainKernel n K u ℓ * escapePotential n theta a ℓ =
      escapePotential n theta a u *
        ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a ≤ ℓ ∧ 2 * ℓ < n),
          weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : a ≤ ℓ ∧ 2 * ℓ < n
  · rw [escapePotential_eq_mul hau hu hℓ.1 hℓ.2 hu1]
    simp only [hℓ.1, hℓ.2, and_self, ↓reduceIte]
    ring
  · rw [escapePotential_def]
    have hfalse : (a ≤ ℓ ∧ 2 * ℓ < n) = False := eq_false hℓ
    simp only [hfalse, ↓reduceIte, mul_zero]

lemma relRatio_sum_le_split {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {a u : ℕ} (ha1 : 1 ≤ a) (hau : a ≤ u) (hu : 2 * u < n) :
    let gamma : ℝ := (1 - K (true, true) (true, true)) / 4
    let theta : ℝ := gamma ^ 2 / 64
    ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a ≤ ℓ ∧ 2 * ℓ < n),
        weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) ≤
      Real.exp (-theta * Real.log (1 + gamma) * (a : ℝ)) +
        Real.exp (-gamma ^ 2 * (u : ℝ) / 32) * ((u : ℝ) / (a : ℝ)) ^ (theta * (a : ℝ)) := by
  intro gamma theta
  have h1mp : 0 < 1 - K (true, true) (true, true) := sub_pos.mpr hK.p11_lt_one
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have hu1 : 1 ≤ u := le_trans ha1 hau
  have hur : (0 : ℝ) < u := by exact_mod_cast hu1
  have har : (0 : ℝ) < a := by exact_mod_cast ha1
  let S := (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a ≤ ℓ ∧ 2 * ℓ < n)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ℓ : ℕ ↦ (1 + gamma) * (u : ℝ) < (ℓ : ℝ))]
  refine add_le_add ?_ ?_
  · have hterm : ∀ ℓ ∈ S.filter (fun ℓ : ℕ ↦ (1 + gamma) * (u : ℝ) < (ℓ : ℝ)),
        weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) ≤
          weightChainKernel n K u ℓ * Real.exp (-theta * Real.log (1 + gamma) * (a : ℝ)) := by
      intro ℓ hℓ
      have hgt : (1 + gamma) * (u : ℝ) < (ℓ : ℝ) := (Finset.mem_filter.mp hℓ).2
      have hℓ0 : (0 : ℝ) < ℓ := lt_of_le_of_lt (by positivity) hgt
      have hdiv_le : (u : ℝ) / (ℓ : ℝ) ≤ (1 + gamma)⁻¹ := by
        rw [div_le_iff₀ hℓ0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hrpow : ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) ≤
          Real.exp (-theta * Real.log (1 + gamma) * (a : ℝ)) := by
        refine (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)).trans_eq ?_
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), neg_one_mul,
          Real.rpow_def_of_pos (by positivity)]
        congr 1; ring
      exact mul_le_mul_of_nonneg_left hrpow (weightChainKernel_nonneg hK u ℓ)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum1 : ∑ ℓ ∈ S.filter (fun ℓ : ℕ ↦ (1 + gamma) * (u : ℝ) < (ℓ : ℝ)),
        weightChainKernel n K u ℓ ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun _ _ _ ↦ weightChainKernel_nonneg hK u _)).trans_eq ?_
      exact sum_weightChainKernel hn hK (by omega)
    exact mul_le_of_le_one_left (Real.exp_pos _).le hsum1
  · have hterm : ∀ ℓ ∈ S.filter (fun ℓ : ℕ ↦ ¬((1 + gamma) * (u : ℝ) < (ℓ : ℝ))),
        weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) ≤
          weightChainKernel n K u ℓ * ((u : ℝ) / (a : ℝ)) ^ (theta * (a : ℝ)) := by
      intro ℓ hℓ
      have hℓS := Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1
      have haℓ : a ≤ ℓ := hℓS.2.1
      have hdiv_le : (u : ℝ) / (ℓ : ℝ) ≤ (u : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left hur.le har (by exact_mod_cast haℓ)
      have hrpow : ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a : ℝ)) ≤
          ((u : ℝ) / (a : ℝ)) ^ (theta * (a : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
      exact mul_le_mul_of_nonneg_left hrpow (weightChainKernel_nonneg hK u ℓ)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg hur.le har.le) _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ weightChainKernel_nonneg hK u _)).trans
        (sum_weightChainKernel_le_of_low_weight hn hK hu1 hu)
    intro ℓ hℓ
    have hmem := Finset.mem_filter.mp hℓ
    have hmemS := Finset.mem_filter.mp hmem.1
    exact Finset.mem_filter.mpr ⟨hmemS.1, not_lt.mp hmem.2⟩

lemma exp_gamma_rpow_le {gamma : ℝ} (hgamma : 0 < gamma) {a u : ℕ}
    (ha1 : 1 ≤ a) (hau : a ≤ u) :
    let theta : ℝ := gamma ^ 2 / 64
    Real.exp (-gamma ^ 2 * (u : ℝ) / 32) * ((u : ℝ) / (a : ℝ)) ^ (theta * (a : ℝ)) ≤
      Real.exp (-gamma ^ 2 * (a : ℝ) / 64) := by
  intro theta
  have har : (0 : ℝ) < a := by exact_mod_cast ha1
  have hur : (0 : ℝ) < u := by exact_mod_cast le_trans ha1 hau
  have hdiv_pos : 0 < (u : ℝ) / (a : ℝ) := div_pos hur har
  have hlog : Real.log ((u : ℝ) / (a : ℝ)) ≤ (u : ℝ) / (a : ℝ) :=
    (Real.log_le_sub_one_of_pos hdiv_pos).trans (by linarith)
  have hmul : theta * (a : ℝ) * Real.log ((u : ℝ) / (a : ℝ)) ≤ gamma ^ 2 * (u : ℝ) / 64 := by
    have hta : 0 ≤ theta * (a : ℝ) := by dsimp [theta]; positivity
    calc
      theta * (a : ℝ) * Real.log ((u : ℝ) / (a : ℝ))
          ≤ theta * (a : ℝ) * ((u : ℝ) / (a : ℝ)) := mul_le_mul_of_nonneg_left hlog hta
      _ = gamma ^ 2 * (u : ℝ) / 64 := by
          dsimp [theta]; field_simp [har.ne']
  rw [Real.rpow_def_of_pos hdiv_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hau_r : (a : ℝ) ≤ (u : ℝ) := by exact_mod_cast hau
  have hlin : -gamma ^ 2 * (u : ℝ) / 32 + gamma ^ 2 * (u : ℝ) / 64 ≤
      -gamma ^ 2 * (a : ℝ) / 64 := by
    have hg2 : 0 ≤ gamma ^ 2 := sq_nonneg gamma
    nlinarith
  linarith

/-! ### 2. Bounded-Weight Regime: No-11 Pairs and `p12` Identities -/

/-- Predicate indicating that matching $\sigma \in S_n$ pairs two active bits (`true`, `true`)
of the binary string $y$. -/
def has11Pair (n : ℕ) (y : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : Fin (n / 2),
    y (σ (pairFirstIdx k)) = true ∧ y (σ (pairSecondIdx k)) = true

instance instDecidablePredHas11Pair (n : ℕ) (y : Fin n → Bool) :
    DecidablePred (has11Pair n y) := fun σ ↦
  inferInstanceAs (Decidable (∃ k : Fin (n / 2),
    y (σ (pairFirstIdx k)) = true ∧ y (σ (pairSecondIdx k)) = true))

lemma has11Pair_iff (n : ℕ) (y : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    has11Pair n y σ ↔
      ∃ k : Fin (n / 2), y (σ (pairFirstIdx k)) = true ∧ y (σ (pairSecondIdx k)) = true :=
  Iff.rfl

lemma card_has11Pair_div_le {n u : ℕ} (hn2 : 2 ≤ n) (hu : u ≤ n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        has11Pair n (canonicalWeightString n u) σ)).card : ℝ) / (n.factorial : ℝ) ≤
      (u : ℝ) ^ 2 / (n : ℝ) := by
  let y₀ := canonicalWeightString n u
  let bad := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ has11Pair n y₀ σ)
  have hcard_le : (bad.card : ℝ) ≤
      ∑ k : Fin (n / 2), ∑ σ : Equiv.Perm (Fin n),
        if y₀ (σ (pairFirstIdx k)) = true ∧ y₀ (σ (pairSecondIdx k)) = true
        then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    refine (Finset.sum_le_sum fun σ hσ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    obtain ⟨k₀, hk₀⟩ := (Finset.mem_filter.mp hσ).2
    simpa [hk₀] using Finset.single_le_sum
      (f := fun k : Fin (n / 2) ↦
        if y₀ (σ (pairFirstIdx k)) = true ∧ y₀ (σ (pairSecondIdx k)) = true
        then (1 : ℝ) else 0)
      (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k₀)
  have hdiv_le : (bad.card : ℝ) / (n.factorial : ℝ) ≤
      (∑ k : Fin (n / 2), (∑ σ : Equiv.Perm (Fin n),
        if y₀ (σ (pairFirstIdx k)) = true ∧ y₀ (σ (pairSecondIdx k)) = true
        then (1 : ℝ) else 0) / (n.factorial : ℝ)) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcard_le (by positivity)
  refine hdiv_le.trans ?_
  let f : Bool × Bool → ℝ := fun ab ↦ if ab.1 = true ∧ ab.2 = true then 1 else 0
  have havg (k : Fin (n / 2)) :
      (∑ σ : Equiv.Perm (Fin n),
        if y₀ (σ (pairFirstIdx k)) = true ∧ y₀ (σ (pairSecondIdx k)) = true
        then (1 : ℝ) else 0) / (n.factorial : ℝ) =
      ((u : ℝ) ^ 2 - (u : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    change (∑ σ : Equiv.Perm (Fin n),
        f (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k)))) / (n.factorial : ℝ) = _
    rw [sum_perm_pair_avg hn2 (pairFirstIdx_ne_pairSecondIdx k)
      (fun ab ↦ f (y₀ ab.1, y₀ ab.2))]
    rw [sum_canonicalWeight_offDiag hu f (by simp [f])]
    simp [f]
  simp_rw [havg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
  have hnum : (u : ℝ) ^ 2 - (u : ℝ) ≤ (u : ℝ) ^ 2 := by linarith [show (0 : ℝ) ≤ u by positivity]
  calc
    ((n / 2 : ℕ) : ℝ) * (((u : ℝ) ^ 2 - (u : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)))
        ≤ ((n : ℝ) / 2) * ((u : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
          refine mul_le_mul hhalf
            (div_le_div_of_nonneg_right hnum (by positivity)) (by
              refine div_nonneg ?_ (by positivity)
              have : (u : ℝ) ≤ (u : ℝ) ^ 2 := by
                rcases Nat.eq_zero_or_pos u with rfl | hu0
                · simp
                · exact le_self_pow₀ (by exact_mod_cast hu0) (by omega)
              linarith) (by positivity)
    _ = (u : ℝ) ^ 2 / (2 * ((n : ℝ) - 1)) := by field_simp [hn_pos.ne']
    _ ≤ (u : ℝ) ^ 2 / (n : ℝ) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) hn_pos (by linarith)

lemma symmetrizeTwoBitKernel_to_11_vals
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    let K' := symmetrizeTwoBitKernel K
    let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
    K' (false, true) (true, true) = p12 ∧
      K' (true, false) (true, true) = p12 ∧ 0 < p12 ∧ p12 ≤ 1 := by
  intro K' p12
  have h01 : K' (false, true) (true, true) =
      (K (false, true) (true, true) + K (true, false) (true, true)) / 2 := by
    simp [K', symmetrizeTwoBitKernel_def, swapTwoBitKernel_def]
  have h10 : K' (true, false) (true, true) =
      (K (false, true) (true, true) + K (true, false) (true, true)) / 2 := by
    simp [K', symmetrizeTwoBitKernel_def, swapTwoBitKernel_def, add_comm]
  have hadd := hK.add_transition_to_11
  have hp12_eq01 : K' (false, true) (true, true) = p12 := by
    rw [h01, hadd]; dsimp [p12]; ring
  have hp12_eq10 : K' (true, false) (true, true) = p12 := by
    rw [h10, hadd]; dsimp [p12]; ring
  have hpos : 0 < p12 := by dsimp [p12]; linarith [hK.p11_lt_one]
  have hle1 : p12 ≤ 1 := by rw [← hp12_eq01]; exact hK.symmetrize.le_one _ _
  exact ⟨hp12_eq01, hp12_eq10, hpos, hle1⟩

private lemma bitStringWeight_symm_stringToPairsEquiv {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) (q : Fin (n / 2) → Bool × Bool) :
    bitStringWeight ((stringToPairsEquiv hn σ).symm q) =
      ∑ k : Fin (n / 2), twoBitWeight (q k) := by
  rw [← sum_twoBitWeight_pairs hn σ ((stringToPairsEquiv hn σ).symm q)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [stringToPairsEquiv_apply] using
      congrArg twoBitWeight (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) k)

lemma goodPerm_relRatio_le {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {U a u : ℕ} (ha1 : 1 ≤ a) (hau : a ≤ u) (huU : u ≤ U) (hu : 2 * u < n)
    {σ : Equiv.Perm (Fin n)} (hgood : ¬ has11Pair n (canonicalWeightString n u) σ) :
    let K' := symmetrizeTwoBitKernel K
    let y₀ := canonicalWeightString n u
    let gamma := (1 - K (true, true) (true, true)) / 4
    let theta := gamma ^ 2 / 64
    let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
    (∑ z ∈ Finset.univ.filter
        (fun z : Fin n → Bool ↦ a ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
        stringChainCondProb K' σ y₀ z *
          ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a : ℝ))) ≤
      Real.exp (-(p12 * theta / (2 * ((U : ℝ) + 1))) * (a : ℝ)) := by
  intro K' y₀ gamma theta p12
  have hK' := hK.symmetrize
  obtain ⟨hp01, hp10, hp12_pos, hp12_le⟩ := symmetrizeTwoBitKernel_to_11_vals hK
  have hgamma_pos : 0 < gamma := by dsimp [gamma]; linarith [hK.p11_lt_one]
  have hgamma_lt : gamma < 1 / 4 := by dsimp [gamma]; linarith [hK.p11_pos]
  have htheta_pos : 0 < theta := by dsimp [theta]; positivity
  have htheta_le : theta ≤ 1 := by
    dsimp [theta]
    have hg2 : gamma ^ 2 ≤ 1 := by nlinarith
    linarith
  have hu1 : 1 ≤ u := le_trans ha1 hau
  let p : Fin (n / 2) → Bool × Bool := fun k ↦
    (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k)))
  have hsum_w : ∑ k : Fin (n / 2), twoBitWeight (p k) = u := by
    simpa [p, y₀, bitStringWeight_canonicalWeightString (by omega : u ≤ n)] using
      sum_twoBitWeight_pairs hn σ y₀
  have hne11 : ∀ k : Fin (n / 2), p k ≠ (true, true) := fun k hk ↦
    hgood ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩
  have hk₀_ex : ∃ k₀ : Fin (n / 2), p k₀ = (false, true) ∨ p k₀ = (true, false) := by
    by_contra hnone
    push Not at hnone
    have hw0 : ∀ k : Fin (n / 2), twoBitWeight (p k) = 0 := fun k ↦ by
      rcases hp : p k with ⟨_ | _, _ | _⟩
      · rfl
      · exact False.elim ((hnone k).1 hp)
      · exact False.elim ((hnone k).2 hp)
      · exact False.elim (hne11 k hp)
    rw [Finset.sum_eq_zero fun k _ ↦ hw0 k] at hsum_w
    omega
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hk₀_prob : K' (p k₀) (true, true) = p12 := by
    rcases hk₀ with h | h <;> rw [h] <;> [exact hp01; exact hp10]
  let r : ℝ := ((u : ℝ) / ((u : ℝ) + 1)) ^ (theta * (a : ℝ))
  have hr_pos : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hreindex :
      (∑ z ∈ Finset.univ.filter
          (fun z : Fin n → Bool ↦ a ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
          stringChainCondProb K' σ y₀ z *
            ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a : ℝ))) ≤
        ∑ q : Fin (n / 2) → Bool × Bool,
          (if q k₀ = (true, true) then r else 1) * ∏ k : Fin (n / 2), K' (p k) (q k) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp (stringToPairsEquiv hn σ).symm]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hcond : stringChainCondProb K' σ y₀ ((stringToPairsEquiv hn σ).symm q) =
        ∏ k : Fin (n / 2), K' (p k) (q k) := by
      rw [stringChainCondProb_def]
      exact Finset.prod_congr rfl fun k _ ↦
        congrArg (K' _) (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) k)
    have hbw : bitStringWeight ((stringToPairsEquiv hn σ).symm q) =
        ∑ k : Fin (n / 2), twoBitWeight (q k) := bitStringWeight_symm_stringToPairsEquiv hn σ q
    rw [hcond, hbw]
    set wq : ℕ := ∑ k : Fin (n / 2), twoBitWeight (q k)
    by_cases hsupp : ∀ k : Fin (n / 2), K' (p k) (q k) ≠ 0
    · have hmono : ∀ k : Fin (n / 2), twoBitWeight (p k) ≤ twoBitWeight (q k) := fun k ↦ by
        rcases hp : p k with ⟨_ | _, _ | _⟩
        · exact Nat.zero_le _
        · have hq00 : q k ≠ (false, false) := fun hq ↦ by
            have := hK'.nonzero_to_zero (false, true) (by decide)
            rw [← hp, ← hq] at this; exact hsupp k this
          rcases hq : q k with ⟨_ | _, _ | _⟩ <;> [exact False.elim (hq00 hq); simp; simp; simp]
        · have hq00 : q k ≠ (false, false) := fun hq ↦ by
            have := hK'.nonzero_to_zero (true, false) (by decide)
            rw [← hp, ← hq] at this; exact hsupp k this
          rcases hq : q k with ⟨_ | _, _ | _⟩ <;> [exact False.elim (hq00 hq); simp; simp; simp]
        · exact False.elim (hne11 k hp)
      have huwq : u ≤ wq := by
        rw [← hsum_w]; exact Finset.sum_le_sum fun k _ ↦ hmono k
      split_ifs with hwin hq11
      · have hq2 : twoBitWeight (p k₀) + 1 ≤ twoBitWeight (q k₀) := by
          rcases hk₀ with h | h <;> simp [h, hq11]
        have hu1wq : u + 1 ≤ wq := by
          rw [← hsum_w]
          have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ twoBitWeight (p k))
            (Finset.mem_univ k₀)
          have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ twoBitWeight (q k))
            (Finset.mem_univ k₀)
          have hrest := Finset.sum_le_sum fun k (hk : k ∈ Finset.univ.erase k₀) ↦ hmono k
          have hwq_eq : wq = ∑ k : Fin (n / 2), twoBitWeight (q k) := rfl
          omega
        have hdiv : (u : ℝ) / (wq : ℝ) ≤ (u : ℝ) / ((u : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hu1wq)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hdiv (by positivity))
          (Finset.prod_nonneg fun k _ ↦ hK'.nonneg _ _)
      · have hdiv : (u : ℝ) / (wq : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < wq))]; exact_mod_cast huwq
        rw [mul_comm, one_mul]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ hK'.nonneg _ _)
          (Real.rpow_le_one (by positivity) hdiv (mul_nonneg htheta_pos.le (Nat.cast_nonneg a)))
      · exact mul_nonneg hr_pos (Finset.prod_nonneg fun k _ ↦ hK'.nonneg _ _)
      · exact mul_nonneg zero_le_one (Finset.prod_nonneg fun k _ ↦ hK'.nonneg _ _)
    · push Not at hsupp
      obtain ⟨k_zero, hk_zero⟩ := hsupp
      have hprod0 : (∏ k : Fin (n / 2), K' (p k) (q k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k_zero) hk_zero
      simp [hprod0]
  have hprod_eval :
      (∑ q : Fin (n / 2) → Bool × Bool,
          (if q k₀ = (true, true) then r else 1) * ∏ k : Fin (n / 2), K' (p k) (q k)) =
        1 - p12 * (1 - r) := by
    have hterm : ∀ q : Fin (n / 2) → Bool × Bool,
        (if q k₀ = (true, true) then r else 1) * ∏ k : Fin (n / 2), K' (p k) (q k) =
          ∏ k : Fin (n / 2),
            (if k = k₀ then (if q k = (true, true) then r else 1) else 1) * K' (p k) (q k) := by
      intro q; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun k b ↦
        (if k = k₀ then (if b = (true, true) then r else 1) else 1) * K' (p k) b),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      Finset.prod_eq_one (fun k hk ↦ by
        simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, one_mul]
        exact hK'.row_sum _),
      mul_one]
    simp only [↓reduceIte]
    have hsplit_sum :
        (∑ b : Bool × Bool, (if b = (true, true) then r else 1) * K' (p k₀) b) =
          r * K' (p k₀) (true, true) +
            ∑ b ∈ Finset.univ.erase (true, true), K' (p k₀) b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (true, true))]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
    have hrest :
        ∑ b ∈ Finset.univ.erase (true, true), K' (p k₀) b = 1 - K' (p k₀) (true, true) := by
      have h := Finset.add_sum_erase Finset.univ (fun b ↦ K' (p k₀) b)
        (Finset.mem_univ (true, true))
      rw [hK'.row_sum] at h; linarith
    rw [hsplit_sum, hrest, hk₀_prob]
    ring
  have hratio_le : r ≤ Real.exp (-(theta * (a : ℝ) / ((U : ℝ) + 1))) := by
    have hdiv_pos : 0 < (u : ℝ) / ((u : ℝ) + 1) := by positivity
    have hlog : Real.log ((u : ℝ) / ((u : ℝ) + 1)) ≤ -(1 / ((U : ℝ) + 1)) := by
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have hsub : (u : ℝ) / ((u : ℝ) + 1) - 1 = -(1 / ((u : ℝ) + 1)) := by
        have hpos : (u : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]; ring
      have hU : 1 / ((U : ℝ) + 1) ≤ 1 / ((u : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ huU)
      linarith
    have hta : 0 ≤ theta * (a : ℝ) := by positivity
    dsimp [r]
    rw [Real.rpow_def_of_pos hdiv_pos]
    refine Real.exp_le_exp.mpr ?_
    calc
      Real.log ((u : ℝ) / ((u : ℝ) + 1)) * (theta * (a : ℝ))
          ≤ -(1 / ((U : ℝ) + 1)) * (theta * (a : ℝ)) := mul_le_mul_of_nonneg_right hlog hta
      _ = -(theta * (a : ℝ) / ((U : ℝ) + 1)) := by ring
  let x : ℝ := theta * (a : ℝ) / ((U : ℝ) + 1)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by positivity)]
    have ha1_le : (a : ℝ) ≤ (U : ℝ) + 1 := by
      have : (a : ℝ) ≤ (U : ℝ) := by exact_mod_cast le_trans hau huU
      linarith
    nlinarith [htheta_le, ha1_le]
  have hexp_x : Real.exp (-x) ≤ 1 - x / 2 := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have : (1 + x) * (1 - x / 2) = 1 + x * (1 - x) / 2 := by ring
      have hx2 : 0 ≤ x * (1 - x) / 2 := by nlinarith
      linarith
    exact hinv.trans h2
  have h1mr : x / 2 ≤ 1 - r := by linarith [hratio_le, hexp_x]
  have hfin : 1 - p12 * (1 - r) ≤
      Real.exp (-(p12 * theta / (2 * ((U : ℝ) + 1))) * (a : ℝ)) := by
    have h1 : 1 - p12 * (1 - r) ≤ 1 - p12 * (x / 2) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left h1mr hp12_pos.le) 1
    have h2 : 1 - p12 * (x / 2) ≤ Real.exp (-(p12 * (x / 2))) := by
      linarith [Real.add_one_le_exp (-(p12 * (x / 2)))]
    refine h1.trans (h2.trans_eq ?_)
    congr 1; dsimp [x]
    have hUpos : (U : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hUpos]
  exact hreindex.trans (hprod_eval.le.trans hfin)

end Papers.arxiv_2608_18536
