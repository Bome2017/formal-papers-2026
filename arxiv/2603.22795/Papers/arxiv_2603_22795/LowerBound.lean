module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Exponential
   Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication",
   arXiv:2603.22795, https://arxiv.org/abs/2603.22795. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_2603_22795.Disperser
public import Papers.arxiv_2603_22795.HiddenMatching
public import Papers.arxiv_2603_22795.Preliminaries
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information Complexity Lower Bounds and Main Separation Theorem

This module formalizes Section 3.3 (`QCCvsRCC.tex:76-200`) and Theorem `main_theorem`
(`Introduction.tex:57-59`, `QCCvsRCC.tex:5-7`, and the abstract's Player-1-once generalization
at `main.tex:98`, arXiv:2603.22795):

- `info_upper_bound`: Lemma `info_upper_bound` (`QCCvsRCC.tex:118-153`), proving
  `I(τ; Z) ≤ c₁ + 2` for any simplified protocol whose remaining cost satisfies
  `c₀ + n₀ + ⌈log₂(n₀ + 1)⌉ ≤ N = n / 2^k` (in particular whenever `c₀ ≤ N / 4`, `n₀ ≤ N / 4`,
  and `N ≥ 64`).
- `condEntropy_upper_bound` and `entropy_loss`: Lemma `entropy_loss` (`QCCvsRCC.tex:161-200`),
  proving `H(Z | τ) ≤ n₀ - (1 / 32) √n₀` and `I(τ; Z) ≥ (1 / 32) √n₀ - 1` (hence
  `I(τ; Z) ≥ (1 / 64) √n₀` for `n₀ ≥ 4096`) for any simplified protocol with error `≤ 1 / 16`.
- `information_complexity_lower_bound`: Theorem `Information_complexity` (`QCCvsRCC.tex:90-110`).
- `main_theorem_playerOneOnce`, `main_theorem`, and `exponential_separation_quantum_vs_classical`:
  Theorem `main_theorem` (`Introduction.tex:57-59`, `QCCvsRCC.tex:5-7`), establishing an explicit
  `Ω((n / 2^k)^(1/3))` randomized one-way (and Player-1-once) NOF lower bound paired with an
  `O(log n)`-qubit `0`-error one-way quantum NOF upper bound, together with non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2603_22795

open Cslib Cslib.Communication Cslib.Probability Cslib.Quantum Finset
open scoped BigOperators ENNReal

/-! ### Joint law of transcript and gadget output -/

/-- Joint distribution `(τ, Z)` of the simplified protocol's transcript `τ = P.transcript xTail`
and target gadget value `Z = g xTail` under uniform `xTail ∈ ({0,1}^n)^p`. -/
noncomputable def jointTranscriptZ {p m n : ℕ} (P : SimplifiedProtocol p m n)
    (g : (Fin p → BitString n) → BitString (2 * m)) :
    PMF (P.Transcript × BitString (2 * m)) :=
  (PMF.uniformOfFintype (Fin p → BitString n)).map fun x => (P.transcript x, g x)

/-- Marginal probability of a transcript `τ` under uniform `xTail`. -/
private theorem transcript_marginal_toReal {p m n : ℕ} (P : SimplifiedProtocol p m n)
    (g : (Fin p → BitString n) → BitString (2 * m)) (τ : P.Transcript) :
    (((jointTranscriptZ P g).map Prod.fst) τ).toReal =
      ((Finset.univ.filter fun x : Fin p → BitString n => P.transcript x = τ).card : ℝ) /
        ((2 : ℝ) ^ (n * p)) := by
  classical
  have hfst : (jointTranscriptZ P g).map Prod.fst =
      (PMF.uniformOfFintype (Fin p → BitString n)).map P.transcript := by
    rw [jointTranscriptZ, PMF.map_comp]; rfl
  have htot : Fintype.card (Fin p → BitString n) = 2 ^ (n * p) := by
    simp [← pow_mul]
  rw [hfst, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, htot]
  rw [ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  push_cast
  congr 1
  norm_cast
  apply congrArg Finset.card
  ext x; simp [eq_comm]

/-- Conditional probability `Pr[Z = z | τ]` as a fiber cardinality ratio over `S_τ`. -/
private theorem conditionalSnd_jointTranscriptZ_toReal {p m n : ℕ}
    (P : SimplifiedProtocol p m n) (g : (Fin p → BitString n) → BitString (2 * m))
    (τ : P.Transcript) (hτ : ((jointTranscriptZ P g).map Prod.fst) τ ≠ 0)
    (z : BitString (2 * m)) :
    ((PMF.conditionalSnd (jointTranscriptZ P g) τ) z).toReal =
      (((Finset.univ.filter fun x : Fin p → BitString n =>
          P.transcript x = τ).filter fun x => g x = z).card : ℝ) /
        ((Finset.univ.filter fun x : Fin p → BitString n => P.transcript x = τ).card : ℝ) := by
  classical
  have hmem : τ ∈ ((jointTranscriptZ P g).map Prod.fst).support :=
    (PMF.mem_support_iff _ _).mpr hτ
  rw [PMF.conditionalSnd_apply _ _ hmem, ENNReal.toReal_div]
  have htot : Fintype.card (Fin p → BitString n) = 2 ^ (n * p) := by
    simp [← pow_mul]
  have hnum : ((jointTranscriptZ P g) (τ, z)).toReal =
      (((Finset.univ.filter fun x : Fin p → BitString n =>
          P.transcript x = τ).filter fun x => g x = z).card : ℝ) /
        ((2 : ℝ) ^ (n * p)) := by
    rw [jointTranscriptZ, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, htot]
    rw [ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    push_cast
    congr 1
    norm_cast
    apply congrArg Finset.card
    ext x
    simp [Prod.mk.injEq, eq_comm]
  rw [hnum, transcript_marginal_toReal]
  have h2ne : (2 : ℝ) ^ (n * p) ≠ 0 := by positivity
  field_simp [h2ne]

/-! ### Part 1: Information Upper Bound (Lemma `info_upper_bound`, `QCCvsRCC.tex:118-153`) -/

/-- **Lemma `info_upper_bound`** (`QCCvsRCC.tex:118-153`):
for any simplified protocol `P` whose remaining-player communication satisfies
`P.c₀ + 2 * m + Nat.clog 2 (2 * m + 1) ≤ n / 2 ^ (p + 1)` (corresponding to `c₀ = o(n / 2^k)`),
the mutual information between the gadget output `Z` and full transcript `τ` satisfies
`I(τ; Z) ≤ P.c₁ + 2`. -/
theorem info_upper_bound {p m n : ℕ} (hp : 1 ≤ p) (hN : 0 < n / 2 ^ (p + 1))
    (hp4 : p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1))) (hn₀ : 2 * m ≤ n / 2 ^ (p + 1))
    (P : SimplifiedProtocol p m n)
    (hc0 : P.c₀ + 2 * m + Nat.clog 2 (2 * m + 1) ≤ n / 2 ^ (p + 1)) :
    mutualInfo (jointTranscriptZ P (gadget p n (2 * m) hN hn₀)) ≤ (P.c₁ : ℝ) + 2 := by
  classical
  set N := n / 2 ^ (p + 1)
  set n₀ := 2 * m
  set g := gadget p n n₀ hN hn₀
  set joint := jointTranscriptZ P g
  have hHZ_le : shannonEntropy (joint.map Prod.snd) ≤ (n₀ : ℝ) := by
    have h1 := PMF.entropy_le_log_card (joint.map Prod.snd)
    have hcard : Fintype.card (BitString n₀) = 2 ^ n₀ := by simp
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    exact h1
  -- Case 1: if `c₁ ≥ n₀`, then `I(τ; Z) ≤ H(Z) ≤ n₀ ≤ c₁ + 2` immediately.
  by_cases hc1_big : n₀ ≤ P.c₁
  · have hle := PMF.mutualInfo_le_entropy_map_snd joint
    have hc1R : (n₀ : ℝ) ≤ (P.c₁ : ℝ) := by exact_mod_cast hc1_big
    linarith
  push Not at hc1_big
  -- Case 2: `c₁ < n₀`. Decompose transcripts into good (`|C_τ| ≥ 2^(n*p - N)`) and bad.
  let S (τ : P.Transcript) : Finset (Fin p → BitString n) :=
    Finset.univ.filter fun x => P.transcript x = τ
  let C (τ : P.Transcript) : Finset (Fin p → BitString n) :=
    Finset.univ.filter fun x => (P.rest τ.1).leaf x = τ.2
  let pτ (τ : P.Transcript) : ℝ := ((joint.map Prod.fst) τ).toReal
  let qτ (τ : P.Transcript) : ℝ := ((C τ).card : ℝ) / ((2 : ℝ) ^ (n * p))
  have hpτ_eq (τ : P.Transcript) : pτ τ = ((S τ).card : ℝ) / ((2 : ℝ) ^ (n * p)) :=
    transcript_marginal_toReal P g τ
  have hS_sub_C (τ : P.Transcript) : S τ ⊆ C τ := by
    intro x hx
    simp only [S, C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [P.transcript_eq x] at hx
    rcases τ with ⟨m₁, leaf⟩
    simp only [Sigma.mk.inj_iff] at hx
    rcases hx with ⟨h1, h2⟩
    subst h1
    exact eq_of_heq h2
  have hp_le_q (τ : P.Transcript) : pτ τ ≤ qτ τ := by
    rw [hpτ_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hS_sub_C τ)))
      (by positivity)
  have hsum_q : ∑ τ : P.Transcript, qτ τ = (2 : ℝ) ^ P.c₁ := by
    rw [Fintype.sum_sigma]
    have hinner (m₁ : BitString P.c₁) :
        ∑ leaf : Fin (P.rest m₁).leafCount, qτ ⟨m₁, leaf⟩ = 1 := by
      dsimp only [qτ, C]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have hpart : ∑ leaf : Fin (P.rest m₁).leafCount,
          (Finset.univ.filter fun x : Fin p → BitString n => (P.rest m₁).leaf x = leaf).card =
          Fintype.card (Fin p → BitString n) := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := (P.rest m₁).leaf)
          fun _ _ => Finset.mem_univ _]
      have htot : Fintype.card (Fin p → BitString n) = 2 ^ (n * p) := by
        simp [← pow_mul]
      rw [hpart, htot]
      push_cast
      exact div_self (by positivity)
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  -- Good transcripts have large cylinder intersections and positive probability.
  let Good : Finset P.Transcript :=
    Finset.univ.filter fun τ => 2 ^ (n * p - N) ≤ (C τ).card ∧ 0 < (S τ).card
  let Bad : Finset P.Transcript :=
    Finset.univ.filter fun τ => (C τ).card < 2 ^ (n * p - N)
  have hsum_p : ∑ τ : P.Transcript, pτ τ = 1 := PMF.sum_toReal (joint.map Prod.fst)
  have hsplit_p : (∑ τ ∈ Good, pτ τ) + (∑ τ ∈ Bad, pτ τ) = 1 := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro τ hG hB
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hG hB
      omega
    rw [← Finset.sum_union hdisj, ← hsum_p]
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot => ?_
    have h0 : (S τ).card = 0 := by
      by_contra hne
      have hpos : 0 < (S τ).card := Nat.pos_of_ne_zero hne
      by_cases hC : 2 ^ (n * p - N) ≤ (C τ).card
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hpos⟩))
      · exact hnot (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    rw [hpτ_eq, h0, Nat.cast_zero, zero_div]
  set Pgood : ℝ := ∑ τ ∈ Good, pτ τ
  set Pbad : ℝ := ∑ τ ∈ Bad, pτ τ
  -- Bound `Pbad ≤ 2 ^ (c₁ + c₀ - N)`, hence `Pbad * (n₀ + 1) ≤ 1`.
  have hNle : N ≤ n * p := by
    have h1 : N ≤ 2 ^ (p + 1) * N := Nat.le_mul_of_pos_left N (by positivity)
    have h2 : 2 ^ (p + 1) * N ≤ n := Nat.mul_div_le n (2 ^ (p + 1))
    have h3 : n ≤ n * p := Nat.le_mul_of_pos_right n hp
    omega
  have hBad_card : Fintype.card P.Transcript ≤ 2 ^ (P.c₁ + P.c₀) := by
    rw [Fintype.card_sigma, pow_add]
    calc ∑ m₁ : BitString P.c₁, Fintype.card (Fin (P.rest m₁).leafCount)
        = ∑ m₁ : BitString P.c₁, (P.rest m₁).leafCount := by simp
      _ ≤ ∑ _m₁ : BitString P.c₁, 2 ^ P.c₀ :=
          sum_le_sum fun m₁ _ =>
            (NOF.Protocol.leafCount_le_two_pow_depth _).trans
              (Nat.pow_le_pow_right (by norm_num) (P.rest_depth_le m₁))
      _ = 2 ^ P.c₁ * 2 ^ P.c₀ := by simp
  have hPbad_le : Pbad ≤ ((2 : ℝ) ^ (P.c₁ + P.c₀)) / ((2 : ℝ) ^ N) := by
    have hterm (τ : P.Transcript) (hτ : τ ∈ Bad) : pτ τ ≤ ((2 : ℝ) ^ N)⁻¹ := by
      have hlt : (C τ).card < 2 ^ (n * p - N) := (Finset.mem_filter.mp hτ).2
      have hle : ((C τ).card : ℝ) ≤ (2 : ℝ) ^ (n * p - N) := by exact_mod_cast hlt.le
      refine (hp_le_q τ).trans ?_
      dsimp only [qτ]
      have hpow : (2 : ℝ) ^ (n * p) = (2 : ℝ) ^ N * (2 : ℝ) ^ (n * p - N) := by
        rw [← pow_add, Nat.add_sub_of_le hNle]
      rw [hpow, div_le_iff₀ (by positivity)]
      calc ((C τ).card : ℝ) ≤ (2 : ℝ) ^ (n * p - N) := hle
        _ = ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (2 : ℝ) ^ (n * p - N)) := by field_simp
    calc Pbad ≤ ∑ _τ ∈ Bad, ((2 : ℝ) ^ N)⁻¹ := sum_le_sum hterm
      _ = (Bad.card : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card P.Transcript : ℕ) : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by
          gcongr
          exact_mod_cast Finset.card_le_univ Bad
      _ ≤ ((2 : ℝ) ^ (P.c₁ + P.c₀)) * ((2 : ℝ) ^ N)⁻¹ := by
          gcongr
          exact_mod_cast hBad_card
      _ = ((2 : ℝ) ^ (P.c₁ + P.c₀)) / ((2 : ℝ) ^ N) := by rw [div_eq_mul_inv]
  have hPbad_mul : Pbad * ((n₀ : ℝ) + 1) ≤ 1 := by
    have hgap : Nat.clog 2 (n₀ + 1) ≤ N - (P.c₁ + P.c₀) := by omega
    have hpow_ge : n₀ + 1 ≤ 2 ^ (N - (P.c₁ + P.c₀)) :=
      (Nat.le_pow_clog (by norm_num) (n₀ + 1)).trans (Nat.pow_le_pow_right (by norm_num) hgap)
    have hpow_geR : (n₀ : ℝ) + 1 ≤ (2 : ℝ) ^ (N - (P.c₁ + P.c₀)) := by exact_mod_cast hpow_ge
    have hN_split : (2 : ℝ) ^ N = (2 : ℝ) ^ (P.c₁ + P.c₀) * (2 : ℝ) ^ (N - (P.c₁ + P.c₀)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc Pbad * ((n₀ : ℝ) + 1)
        ≤ (((2 : ℝ) ^ (P.c₁ + P.c₀)) / ((2 : ℝ) ^ N)) * ((2 : ℝ) ^ (N - (P.c₁ + P.c₀))) := by
          gcongr
      _ = 1 := by rw [hN_split]; field_simp
  -- For each good transcript `τ ∈ Good`, lower-bound `H(Z | τ)` via Lemma `extractor`.
  have hGood_ent (τ : P.Transcript) (hτ : τ ∈ Good) :
      (n₀ : ℝ) - 1 - Real.logb 2 (qτ τ / pτ τ) ≤
        shannonEntropy (PMF.conditionalSnd joint τ) := by
    have hCcard : 2 ^ (n * p - N) ≤ (C τ).card := (Finset.mem_filter.mp hτ).2.1
    have hSpos : 0 < (S τ).card := (Finset.mem_filter.mp hτ).2.2
    have hCpos : 0 < (C τ).card := lt_of_lt_of_le (by positivity) hCcard
    have hp_pos : 0 < pτ τ := by rw [hpτ_eq]; positivity
    have hq_pos : 0 < qτ τ := by dsimp only [qτ]; positivity
    have hτne : (joint.map Prod.fst) τ ≠ 0 := by
      intro h0
      have : pτ τ = 0 := by simp only [pτ, h0, ENNReal.toReal_zero]
      linarith
    have hCis : IsCylinderIntersection ((C τ : Finset (Fin p → BitString n)) :
        Set (Fin p → BitString n)) := by
      have heq : ((C τ : Finset (Fin p → BitString n)) : Set (Fin p → BitString n)) =
          {x | (P.rest τ.1).leaf x = τ.2} := by
        ext x; simp [C]
      rw [heq]
      exact NOF.Protocol.isCylinderIntersection_leaf (P.rest τ.1) τ.2
    have hpoint (z : BitString n₀) :
        ((PMF.conditionalSnd joint τ) z).toReal ≤
          (qτ τ / pτ τ) * (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by
      rw [conditionalSnd_jointTranscriptZ_toReal P g τ hτne z]
      have hex := gadget_extractor hp hN hp4 hn₀ (C τ) hCis hCcard z
      have h2le : (2 : ℝ) ^ (-(2 * n₀ : ℤ)) ≤ (2 : ℝ) ^ (-(n₀ : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hdouble : (2 : ℝ) ^ (-(n₀ : ℤ)) + (2 : ℝ) ^ (-(n₀ : ℤ)) =
          (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by
        have hz : (2 : ℝ) ^ (-(n₀ : ℤ)) = (2 : ℝ) ^ (-(n₀ : ℝ)) := by
          rw [← Real.rpow_intCast]; norm_cast
        rw [← two_mul, hz]
        calc (2 : ℝ) * (2 : ℝ) ^ (-(n₀ : ℝ))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(n₀ : ℝ)) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((1 : ℝ) + -(n₀ : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by congr 1; ring
      have hCbound : (((C τ).filter fun x => g x = z).card : ℝ) / ((C τ).card : ℝ) ≤
          (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by linarith
      have hsub : ((S τ).filter fun x => g x = z).card ≤ ((C τ).filter fun x => g x = z).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (hS_sub_C τ))
      have hratio : qτ τ / pτ τ = ((C τ).card : ℝ) / ((S τ).card : ℝ) := by
        rw [hpτ_eq]; dsimp only [qτ]
        have h2ne : (2 : ℝ) ^ (n * p) ≠ 0 := by positivity
        field_simp [h2ne]
      rw [hratio]
      calc ((((S τ).filter fun x => g x = z).card : ℝ)) / ((S τ).card : ℝ)
          ≤ (((C τ).filter fun x => g x = z).card : ℝ) / ((S τ).card : ℝ) := by
            gcongr
        _ = (((C τ).card : ℝ) / ((S τ).card : ℝ)) *
              ((((C τ).filter fun x => g x = z).card : ℝ) / ((C τ).card : ℝ)) := by
            have hCne : ((C τ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCpos.ne'
            field_simp [hCne]
        _ ≤ (((C τ).card : ℝ) / ((S τ).card : ℝ)) * (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by
            gcongr
    have hsurp (z : BitString n₀) (hz : ((PMF.conditionalSnd joint τ) z).toReal ≠ 0) :
        (n₀ : ℝ) - 1 - Real.logb 2 (qτ τ / pτ τ) ≤
          PMF.surprisal (PMF.conditionalSnd joint τ) z := by
      have hz_pos : 0 < ((PMF.conditionalSnd joint τ) z).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg hz.symm
      have hlog_le : Real.logb 2 ((PMF.conditionalSnd joint τ) z).toReal ≤
          Real.logb 2 (qτ τ / pτ τ) + -((n₀ : ℝ) - 1) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hz_pos (hpoint z)
        rw [Real.logb_mul (div_pos hq_pos hp_pos).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
        exact h1
      rw [PMF.surprisal]
      linarith
    change (n₀ : ℝ) - 1 - Real.logb 2 (qτ τ / pτ τ) ≤ PMF.entropy (PMF.conditionalSnd joint τ)
    rw [PMF.entropy_eq_sum_surprisal]
    calc (n₀ : ℝ) - 1 - Real.logb 2 (qτ τ / pτ τ)
        = ∑ z : BitString n₀, ((PMF.conditionalSnd joint τ) z).toReal *
            ((n₀ : ℝ) - 1 - Real.logb 2 (qτ τ / pτ τ)) := by
          rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      _ ≤ ∑ z : BitString n₀, ((PMF.conditionalSnd joint τ) z).toReal *
            PMF.surprisal (PMF.conditionalSnd joint τ) z := by
          refine sum_le_sum fun z _ => ?_
          by_cases hz : ((PMF.conditionalSnd joint τ) z).toReal = 0
          · simp [hz]
          · exact mul_le_mul_of_nonneg_left (hsurp z hz) ENNReal.toReal_nonneg
  -- Bound `∑ τ ∈ Good, pτ τ * log₂(qτ τ / pτ τ) ≤ Pgood * c₁ + 2 * Pbad` via `log x ≤ x - 1`.
  have hlog_sum :
      ∑ τ ∈ Good, pτ τ * Real.logb 2 (qτ τ / pτ τ) ≤ (P.c₁ : ℝ) + 2 * Pbad := by
    by_cases hGempty : Good = ∅
    · have hPb : 0 ≤ Pbad := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      simp only [hGempty, Finset.sum_empty]
      positivity
    have hGne : Good.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGempty
    set a : ℝ := ∑ τ ∈ Good, qτ τ
    have ha_pos : 0 < a := by
      obtain ⟨τ₀, hτ₀⟩ := hGne
      have hq0 : 0 < qτ τ₀ := by
        have hC := (Finset.mem_filter.mp hτ₀).2.1
        have hpos : 0 < (C τ₀).card := lt_of_lt_of_le (by positivity) hC
        dsimp only [qτ]; positivity
      exact lt_of_lt_of_le hq0 (Finset.single_le_sum (f := qτ)
        (fun _ _ => by dsimp only [qτ]; positivity) hτ₀)
    have ha_le : a ≤ (2 : ℝ) ^ P.c₁ := by
      rw [← hsum_q]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by dsimp only [qτ]; positivity
    have hln_sum : ∑ τ ∈ Good, pτ τ * Real.log (qτ τ / pτ τ) ≤
        Pgood * Real.log a + Pbad := by
      have hterm (τ : P.Transcript) (hτ : τ ∈ Good) :
          pτ τ * Real.log (qτ τ / pτ τ) - pτ τ * Real.log a ≤ qτ τ / a - pτ τ := by
        have hp_pos : 0 < pτ τ := by
          have := (Finset.mem_filter.mp hτ).2.2
          rw [hpτ_eq]; positivity
        have hq_pos : 0 < qτ τ := lt_of_lt_of_le hp_pos (hp_le_q τ)
        have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hq_pos ha_pos) hp_pos)
        have hlog_eq : Real.log ((qτ τ / a) / pτ τ) = Real.log (qτ τ / pτ τ) - Real.log a := by
          rw [Real.log_div (div_pos hq_pos ha_pos).ne' hp_pos.ne',
            Real.log_div hq_pos.ne' ha_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne']
          ring
        rw [hlog_eq] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
        have hcancel : pτ τ * (qτ τ / a / pτ τ - 1) = qτ τ / a - pτ τ := by
          field_simp [hp_pos.ne']
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_div] at hsum
      have ha_div : a / a = 1 := div_self ha_pos.ne'
      change (∑ τ ∈ Good, pτ τ * Real.log (qτ τ / pτ τ)) - Pgood * Real.log a ≤
        a / a - Pgood at hsum
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogb_sum : ∑ τ ∈ Good, pτ τ * Real.logb 2 (qτ τ / pτ τ) ≤
        Pgood * Real.logb 2 a + Pbad / Real.log 2 := by
      have hrewrite : ∑ τ ∈ Good, pτ τ * Real.logb 2 (qτ τ / pτ τ) =
          (∑ τ ∈ Good, pτ τ * Real.log (qτ τ / pτ τ)) / Real.log 2 := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun τ _ => ?_
        rw [Real.logb, mul_div_assoc]
      rw [hrewrite, Real.logb]
      calc (∑ τ ∈ Good, pτ τ * Real.log (qτ τ / pτ τ)) / Real.log 2
          ≤ (Pgood * Real.log a + Pbad) / Real.log 2 :=
            div_le_div_of_nonneg_right hln_sum hlog2_pos.le
        _ = Pgood * (Real.log a / Real.log 2) + Pbad / Real.log 2 := by ring
    have hlogb_a : Real.logb 2 a ≤ (P.c₁ : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ha_pos ha_le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    have hPgood_le1 : Pgood ≤ 1 := by
      have hPb : 0 ≤ Pbad := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      linarith
    have hPgood_nonneg : 0 ≤ Pgood := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hPbad_nonneg : 0 ≤ Pbad := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hdiv_le : Pbad / Real.log 2 ≤ 2 * Pbad := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hterm1 : Pgood * Real.logb 2 a ≤ (P.c₁ : ℝ) := by
      calc Pgood * Real.logb 2 a ≤ Pgood * (P.c₁ : ℝ) := by gcongr
        _ ≤ 1 * (P.c₁ : ℝ) := by gcongr
        _ = (P.c₁ : ℝ) := one_mul _
    linarith
  -- Combine into a lower bound on `H(Z | τ)` and upper bound on `I(τ; Z)`.
  have hcond_ge : (n₀ : ℝ) - (P.c₁ : ℝ) - 2 ≤ condEntropy joint := by
    change (n₀ : ℝ) - (P.c₁ : ℝ) - 2 ≤ PMF.conditionalEntropy joint
    rw [PMF.conditionalEntropy_eq_sum]
    have hdrop : ∑ τ ∈ Good, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) ≤
        ∑ τ : P.Transcript, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) :=
      Finset.sum_le_univ_sum_of_nonneg fun τ =>
        mul_nonneg ENNReal.toReal_nonneg (PMF.entropy_nonneg _)
    have hgood_sum : Pgood * ((n₀ : ℝ) - 1) - ∑ τ ∈ Good, pτ τ * Real.logb 2 (qτ τ / pτ τ) ≤
        ∑ τ ∈ Good, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine sum_le_sum fun τ hτ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hGood_ent τ hτ) ENNReal.toReal_nonneg
    have hPgood_eq : Pgood = 1 - Pbad := by linarith
    have halg : (n₀ : ℝ) - (P.c₁ : ℝ) - 2 ≤
        Pgood * ((n₀ : ℝ) - 1) - ((P.c₁ : ℝ) + 2 * Pbad) := by
      rw [hPgood_eq]
      nlinarith [hPbad_mul]
    linarith
  change PMF.mutualInfo joint ≤ (P.c₁ : ℝ) + 2
  rw [PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
  linarith

/-! ### Part 2: Information Lower Bound (Lemma `entropy_loss`, `QCCvsRCC.tex:161-200`) -/

/-- Change-of-variables identity for expectations over a mapped finite PMF. -/
private theorem pmf_sum_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hterm (b : β) : ((p.map f) b).toReal * g b =
      ∑ a : α, if b = f a then (p a).toReal * g b else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ => by split_ifs <;> simp [PMF.apply_ne_top], Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact decomposition of a simplified protocol's uniform error as the average over transcripts
`τ` and matchings `i ∈ Fin m` of conditional parity-prediction errors. -/
private theorem uniformError_eq_sum_transcript_matching {p m n : ℕ} (hm : 0 < m)
    (P : SimplifiedProtocol p m n) (g : (Fin p → BitString n) → BitString (2 * m)) :
    P.uniformError hm g =
      ∑ τ : P.Transcript, (((jointTranscriptZ P g).map Prod.fst) τ).toReal *
        ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∑ z : BitString (2 * m),
            ((PMF.conditionalSnd (jointTranscriptZ P g) τ) z).toReal *
              (if (P.predict τ i).2 ≠
                xor (z (leftVertex m (P.predict τ i).1))
                  (z (rightVertex m (matchingRight m i (P.predict τ i).1)))
              then (1 : ℝ) else 0)) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set joint := jointTranscriptZ P g
  -- Rewrite the LHS error probability as a double sum over `i : Fin m` and `xTail`.
  have hLHS := P.uniformError_eq_sum_matching hm g
  -- Rewrite the RHS by collapsing `marginal * conditionalSnd = joint` and using `pmf_sum_map_mul`.
  have hRHS_inner (τ : P.Transcript) :
      (((joint.map Prod.fst) τ).toReal) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∑ z : BitString (2 * m),
            ((PMF.conditionalSnd joint τ) z).toReal *
              (if (P.predict τ i).2 ≠
                xor (z (leftVertex m (P.predict τ i).1))
                  (z (rightVertex m (matchingRight m i (P.predict τ i).1)))
              then (1 : ℝ) else 0)) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ z : BitString (2 * m),
        (joint (τ, z)).toReal *
          (if (P.predict τ i).2 ≠
            xor (z (leftVertex m (P.predict τ i).1))
              (z (rightVertex m (matchingRight m i (P.predict τ i).1)))
          then (1 : ℝ) else 0) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← ENNReal.toReal_mul, PMF.marginal_mul_conditionalSnd]
  simp_rw [hRHS_inner, ← Finset.mul_sum]
  rw [hLHS]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hpair : ∑ τ : P.Transcript, ∑ z : BitString (2 * m),
      (joint (τ, z)).toReal *
        (if (P.predict τ i).2 ≠
          xor (z (leftVertex m (P.predict τ i).1))
            (z (rightVertex m (matchingRight m i (P.predict τ i).1)))
        then (1 : ℝ) else 0) =
      ∑ tz : P.Transcript × BitString (2 * m),
        (joint tz).toReal *
          (if (P.predict tz.1 i).2 ≠
            xor (tz.2 (leftVertex m (P.predict tz.1 i).1))
              (tz.2 (rightVertex m (matchingRight m i (P.predict tz.1 i).1)))
          then (1 : ℝ) else 0) :=
    (Fintype.sum_prod_type fun tz : P.Transcript × BitString (2 * m) =>
      (joint tz).toReal *
        (if (P.predict tz.1 i).2 ≠
          xor (tz.2 (leftVertex m (P.predict tz.1 i).1))
            (tz.2 (rightVertex m (matchingRight m i (P.predict tz.1 i).1)))
        then (1 : ℝ) else 0)).symm
  rw [hpair]
  exact pmf_sum_map_mul (PMF.uniformOfFintype (Fin p → BitString n))
    (fun x => (P.transcript x, g x)) _

/-- Conditional entropy upper bound for any simplified protocol solving `HM * g` with uniform
error at most `1 / 16` (`QCCvsRCC.tex:161-196`):
`H(Z | τ) ≤ 2 * m - (1 / 32) * √(2 * m)`. -/
theorem condEntropy_upper_bound {p m n : ℕ} (hm : 0 < m) (P : SimplifiedProtocol p m n)
    (g : (Fin p → BitString n) → BitString (2 * m))
    (herr : P.uniformError hm g ≤ 1 / 16) :
    condEntropy (jointTranscriptZ P g) ≤ (2 * m : ℝ) - (1 / 32 : ℝ) * Real.sqrt (2 * m : ℝ) := by
  classical
  set joint := jointTranscriptZ P g
  let n₀ : ℕ := 2 * m
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let pτ (τ : P.Transcript) : ℝ := ((joint.map Prod.fst) τ).toReal
  let errτi (τ : P.Transcript) (i : Fin m) : ℝ :=
    ∑ z : BitString n₀, ((PMF.conditionalSnd joint τ) z).toReal *
      (if (P.predict τ i).2 ≠
        xor (z (leftVertex m (P.predict τ i).1))
          (z (rightVertex m (matchingRight m i (P.predict τ i).1)))
      then (1 : ℝ) else 0)
  let errτ (τ : P.Transcript) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, errτi τ i
  have herrτi_nonneg (τ : P.Transcript) (i : Fin m) : 0 ≤ errτi τ i :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have herrτ_nonneg (τ : P.Transcript) : 0 ≤ errτ τ :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => herrτi_nonneg τ i)
  have havg_err : ∑ τ : P.Transcript, pτ τ * errτ τ ≤ 1 / 16 := by
    have heq := uniformError_eq_sum_transcript_matching hm P g
    change P.uniformError hm g = ∑ τ : P.Transcript, pτ τ * errτ τ at heq
    linarith
  -- First Markov's inequality: at least `1/2` of transcript probability has `errτ τ ≤ 1/8`.
  let Tgood : Finset P.Transcript := Finset.univ.filter fun τ => errτ τ ≤ 1 / 8
  have hTgood_mass : (1 / 2 : ℝ) ≤ ∑ τ ∈ Tgood, pτ τ := by
    let Tbad := Finset.univ.filter fun τ => ¬ errτ τ ≤ 1 / 8
    have hsum1 : (∑ τ ∈ Tgood, pτ τ) + (∑ τ ∈ Tbad, pτ τ) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact PMF.sum_toReal (joint.map Prod.fst)
    have hbad_bound : (1 / 8 : ℝ) * ∑ τ ∈ Tbad, pτ τ ≤ ∑ τ ∈ Tbad, pτ τ * errτ τ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun τ hτ => ?_
      have hgt : (1 / 8 : ℝ) < errτ τ := not_le.mp (Finset.mem_filter.mp hτ).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
    have hbad_le : ∑ τ ∈ Tbad, pτ τ * errτ τ ≤ 1 / 16 :=
      (Finset.sum_le_univ_sum_of_nonneg fun τ =>
        mul_nonneg ENNReal.toReal_nonneg (herrτ_nonneg τ)).trans havg_err
    linarith
  -- For every good transcript `τ ∈ Tgood`, bound `H(Z | τ) ≤ n₀ - (1 / 16) √n₀`.
  have hgood_ent (τ : P.Transcript) (hτ : τ ∈ Tgood) :
      shannonEntropy (PMF.conditionalSnd joint τ) ≤
        (n₀ : ℝ) - (1 / 16 : ℝ) * Real.sqrt (n₀ : ℝ) := by
    have herrτ_le : errτ τ ≤ 1 / 8 := (Finset.mem_filter.mp hτ).2
    -- Second Markov's inequality: at least `m / 2` matchings have `errτi τ i ≤ 1 / 4`.
    let Mgood : Finset (Fin m) := Finset.univ.filter fun i => errτi τ i ≤ 1 / 4
    have hMgood_card : (m : ℝ) / 2 ≤ (Mgood.card : ℝ) := by
      let Mbad := Finset.univ.filter fun i => ¬ errτi τ i ≤ 1 / 4
      have hcard_sum : Mgood.card + Mbad.card = m := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
          (fun i => errτi τ i ≤ 1 / 4) (fun _ => (1 : ℕ))
        simpa [Mgood, Mbad] using h
      have hbad : (1 / 4 : ℝ) * (Mbad.card : ℝ) ≤ ∑ i ∈ Mbad, errτi τ i := by
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        refine sum_le_sum fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le
      have hsum_le : ∑ i ∈ Mbad, errτi τ i ≤ (m : ℝ) / 8 := by
        have h1 : ∑ i ∈ Mbad, errτi τ i ≤ ∑ i : Fin m, errτi τ i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => herrτi_nonneg τ i
        have h2 : ∑ i : Fin m, errτi τ i = (m : ℝ) * errτ τ := by
          dsimp only [errτ]; field_simp [hmpos.ne']
        nlinarith
      have hcard_sumR : (Mgood.card : ℝ) + (Mbad.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard_sum
      linarith
    -- Build bipartite graph `E'` from edge-disjoint predictions on `Mgood`.
    let edgeOf (i : Fin m) : Fin m × Fin m :=
      ((P.predict τ i).1, matchingRight m i (P.predict τ i).1)
    have hedgeOf_inj : Function.Injective edgeOf := by
      intro i₁ i₂ h
      have h1 : (P.predict τ i₁).1 = (P.predict τ i₂).1 :=
        congrArg (Prod.fst : Fin m × Fin m → Fin m) h
      have h2 : matchingRight m i₁ (P.predict τ i₁).1 = matchingRight m i₂ (P.predict τ i₂).1 :=
        congrArg (Prod.snd : Fin m × Fin m → Fin m) h
      rw [← h1] at h2
      exact matchingRight_injective_left m _ h2
    let E' : Finset (Fin m × Fin m) := Mgood.image edgeOf
    have hE'_card : E'.card = Mgood.card := Finset.card_image_of_injective Mgood hedgeOf_inj
    -- Extract a spanning bipartite forest `F ⊆ E'` with `|E'| ≤ |F|^2`.
    obtain ⟨F, hFE, hFfor, hFsq⟩ := exists_bipartiteForest_sq_ge E'
    have hF_ge : Real.sqrt (n₀ : ℝ) / 2 ≤ (F.card : ℝ) := by
      have hsq : (n₀ : ℝ) / 4 ≤ ((F.card : ℝ)) ^ 2 := by
        have hE_ge : (n₀ : ℝ) / 4 ≤ (E'.card : ℝ) := by
          rw [hE'_card]
          dsimp only [n₀]
          push_cast
          linarith
        have hFsqR : (E'.card : ℝ) ≤ ((F.card : ℝ)) ^ 2 := by exact_mod_cast hFsq
        linarith
      calc Real.sqrt (n₀ : ℝ) / 2
          = Real.sqrt ((n₀ : ℝ) / 4) := by
            rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ Real.sqrt (((F.card : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (F.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    -- Enumerate `F` and construct the parity map `parMap : BitString n₀ → BitString F.card`.
    let eF : Fin F.card ≃ F := F.equivFin.symm
    let preIdx (s : Fin F.card) : Fin m :=
      (Finset.mem_image.mp (hFE (eF s).2)).choose
    have hpre_mem (s : Fin F.card) : preIdx s ∈ Mgood :=
      (Finset.mem_image.mp (hFE (eF s).2)).choose_spec.1
    have hpre_edge (s : Fin F.card) : edgeOf (preIdx s) = (eF s).1 :=
      (Finset.mem_image.mp (hFE (eF s).2)).choose_spec.2
    let parMap (z : BitString n₀) : BitString F.card := fun s =>
      xor (z (leftVertex m (eF s).1.1)) (z (rightVertex m (eF s).1.2))
    let predVec : BitString F.card := fun s => (P.predict τ (preIdx s)).2
    set condZ := PMF.conditionalSnd joint τ
    -- Step 1: Bound `H(parMap(Z) | τ) ≤ |F| * H_2(1/4)` via Lemma `fano`.
    have hHamming :
        ∑ w : BitString F.card, ((condZ.map parMap) w).toReal * (hammingDistance w predVec : ℝ) ≤
          (1 / 4 : ℝ) * (F.card : ℝ) := by
      rw [pmf_sum_map_mul]
      have hswap :
          ∑ z : BitString n₀, (condZ z).toReal * (hammingDistance (parMap z) predVec : ℝ) =
          ∑ s : Fin F.card, errτi τ (preIdx s) := by
        have hpoint (z : BitString n₀) :
            (hammingDistance (parMap z) predVec : ℝ) =
            ∑ s : Fin F.card,
              if (P.predict τ (preIdx s)).2 ≠
                xor (z (leftVertex m (P.predict τ (preIdx s)).1))
                  (z (rightVertex m (matchingRight m (preIdx s) (P.predict τ (preIdx s)).1)))
              then (1 : ℝ) else 0 := by
          change (hammingDist (parMap z) predVec : ℝ) = _
          rw [hammingDist, Finset.card_filter, Nat.cast_sum]
          refine sum_congr rfl fun s _ => ?_
          have he1 : (eF s).1.1 = (P.predict τ (preIdx s)).1 :=
            (congrArg Prod.fst (hpre_edge s)).symm
          have he2 : (eF s).1.2 = matchingRight m (preIdx s) (P.predict τ (preIdx s)).1 :=
            (congrArg Prod.snd (hpre_edge s)).symm
          dsimp only [parMap, predVec]
          simp only [he1, he2]
          by_cases hne : (P.predict τ (preIdx s)).2 ≠
              xor (z (leftVertex m (P.predict τ (preIdx s)).1))
                (z (rightVertex m (matchingRight m (preIdx s) (P.predict τ (preIdx s)).1)))
          · simp [hne, hne.symm]
          · simp [(not_not.mp hne).symm]
        simp_rw [hpoint, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ s : Fin F.card, errτi τ (preIdx s)
          ≤ ∑ _s : Fin F.card, (1 / 4 : ℝ) :=
            sum_le_sum fun s _ => (Finset.mem_filter.mp (hpre_mem s)).2
        _ = (1 / 4 : ℝ) * (F.card : ℝ) := by simp [mul_comm]
    have hH_u : shannonEntropy (condZ.map parMap) ≤ (F.card : ℝ) * binaryEntropy (1 / 4 : ℝ) :=
      generalized_fano (condZ.map parMap) predVec (by norm_num) (by norm_num) hHamming
    -- Step 2: Bound `H(Z | parMap(Z), τ) ≤ n₀ - |F|` via `bipartiteForest_parity_fiber_card`.
    have hH_rem : condEntropy (condZ.map fun z => (parMap z, z)) ≤ (n₀ : ℝ) - (F.card : ℝ) := by
      change PMF.conditionalEntropy (condZ.map fun z => (parMap z, z)) ≤ (n₀ : ℝ) - (F.card : ℝ)
      rw [PMF.conditionalEntropy_eq_sum]
      have hfiber (u : BitString F.card) :
          (((condZ.map fun z => (parMap z, z)).map Prod.fst) u).toReal *
            shannonEntropy (PMF.conditionalSnd (condZ.map fun z => (parMap z, z)) u) ≤
          (((condZ.map fun z => (parMap z, z)).map Prod.fst) u).toReal *
            ((n₀ : ℝ) - (F.card : ℝ)) := by
        by_cases hu : (condZ.map parMap) u = 0
        · have hu' : ((condZ.map fun z => (parMap z, z)).map Prod.fst) u = 0 := by
            rwa [PMF.map_fst_map_prodMk]
          simp [hu']
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          let uExt (e : Fin m × Fin m) : Bool :=
            if he : e ∈ F then u (eF.symm ⟨e, he⟩) else false
          let fib : Finset (BitString n₀) :=
            Finset.univ.filter fun z =>
              ∀ e ∈ F, xor (z (leftVertex m e.1)) (z (rightVertex m e.2)) = uExt e
          have hsupp : (PMF.conditionalSnd (condZ.map fun z => (parMap z, z)) u).support ⊆
              (fib : Set (BitString n₀)) := by
            intro z hz
            have hpar : parMap z = u := PMF.eq_of_mem_support_conditionalSnd_map condZ parMap hu hz
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun e he => ?_⟩
            dsimp only [uExt]
            simp only [he, ↓reduceDIte]
            have := congrFun hpar (eF.symm ⟨e, he⟩)
            simpa [parMap] using this
          have hcard_fib : fib.card = 2 ^ (n₀ - F.card) :=
            bipartiteForest_parity_fiber_card hFfor uExt
          have hF_le_n0 : F.card ≤ n₀ := by
            have h1 : F.card ≤ E'.card := Finset.card_le_card hFE
            have h2 : E'.card ≤ m := by
              rw [hE'_card]; simpa using Finset.card_le_univ Mgood
            omega
          have hent_le := PMF.entropy_le_logb_card_of_support_subset _ hsupp
          rw [hcard_fib, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
            Nat.cast_sub hF_le_n0] at hent_le
          exact hent_le
      calc ∑ u : BitString F.card,
            (((condZ.map fun z => (parMap z, z)).map Prod.fst) u).toReal *
              shannonEntropy (PMF.conditionalSnd (condZ.map fun z => (parMap z, z)) u)
          ≤ ∑ u : BitString F.card,
            (((condZ.map fun z => (parMap z, z)).map Prod.fst) u).toReal *
              ((n₀ : ℝ) - (F.card : ℝ)) := sum_le_sum fun u _ => hfiber u
        _ = (n₀ : ℝ) - (F.card : ℝ) := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    -- Step 3: Chain rule `H(Z | τ) = H(parMap(Z) | τ) + H(Z | parMap(Z), τ)`.
    have hchain : shannonEntropy condZ =
        shannonEntropy (condZ.map parMap) + condEntropy (condZ.map fun z => (parMap z, z)) := by
      have hinj : Function.Injective (fun z : BitString n₀ => (parMap z, z)) :=
        fun _ _ h => congrArg Prod.snd h
      have h1 : PMF.entropy (condZ.map fun z => (parMap z, z)) = PMF.entropy condZ :=
        PMF.entropy_map_of_injective condZ hinj
      have h2 : (condZ.map fun z => (parMap z, z)).map Prod.fst = condZ.map parMap :=
        PMF.map_fst_map_prodMk condZ parMap
      change PMF.entropy condZ = PMF.entropy (condZ.map parMap) +
        PMF.conditionalEntropy (condZ.map fun z => (parMap z, z))
      rw [PMF.conditionalEntropy, h1, h2]
      ring
    have hH2 : binaryEntropy (1 / 4 : ℝ) < 7 / 8 := binaryEntropy_quarter_lt_seven_eighths
    have hF_nonneg : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
    have hgap : (1 / 8 : ℝ) * (F.card : ℝ) ≤ (F.card : ℝ) * (1 - binaryEntropy (1 / 4 : ℝ)) := by
      nlinarith
    linarith
  -- Average over all transcripts using `H(Z | τ) ≤ n₀` on bad transcripts.
  change PMF.conditionalEntropy joint ≤ (2 * m : ℝ) - (1 / 32 : ℝ) * Real.sqrt (2 * m : ℝ)
  rw [PMF.conditionalEntropy_eq_sum]
  have htriv (τ : P.Transcript) : shannonEntropy (PMF.conditionalSnd joint τ) ≤ (n₀ : ℝ) := by
    have h1 := PMF.entropy_le_log_card (PMF.conditionalSnd joint τ)
    have hcard : Fintype.card (BitString n₀) = 2 ^ n₀ := by simp
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    exact h1
  let Tbad := Finset.univ.filter fun τ : P.Transcript => ¬ errτ τ ≤ 1 / 8
  have hsplit : ∑ τ : P.Transcript, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) =
      (∑ τ ∈ Tgood, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ)) +
      (∑ τ ∈ Tbad, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hpart1 : ∑ τ ∈ Tgood, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) ≤
      (∑ τ ∈ Tgood, pτ τ) * ((n₀ : ℝ) - (1 / 16 : ℝ) * Real.sqrt (n₀ : ℝ)) := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hgood_ent τ hτ) ENNReal.toReal_nonneg
  have hpart2 : ∑ τ ∈ Tbad, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) ≤
      (∑ τ ∈ Tbad, pτ τ) * (n₀ : ℝ) := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (htriv τ) ENNReal.toReal_nonneg
  have hmass1 : (∑ τ ∈ Tgood, pτ τ) + (∑ τ ∈ Tbad, pτ τ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact PMF.sum_toReal (joint.map Prod.fst)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n₀ : ℝ) := Real.sqrt_nonneg _
  have hcalc : (∑ τ ∈ Tgood, pτ τ) * ((n₀ : ℝ) - (1 / 16 : ℝ) * Real.sqrt (n₀ : ℝ)) +
      (∑ τ ∈ Tbad, pτ τ) * (n₀ : ℝ) ≤ (n₀ : ℝ) - (1 / 32 : ℝ) * Real.sqrt (n₀ : ℝ) := by
    nlinarith
  change ∑ τ : P.Transcript, pτ τ * shannonEntropy (PMF.conditionalSnd joint τ) ≤
    (2 * m : ℝ) - (1 / 32 : ℝ) * Real.sqrt (2 * m : ℝ)
  have hcast : ((n₀ : ℕ) : ℝ) = (2 * m : ℝ) := by dsimp only [n₀]; push_cast; rfl
  rw [hcast] at hpart1 hpart2 hcalc
  linarith

/-- **Lemma `entropy_loss`** (`QCCvsRCC.tex:161-200`):
for any simplified protocol `P` solving `HM * g` (with `g = gadget p n (2 * m)`) with uniform
expected error at most `1 / 16`, the mutual information satisfies
`I(τ; Z) ≥ (1 / 32) * √(2 * m) - 1`. -/
theorem entropy_loss {p m n : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    (hN : 0 < n / 2 ^ (p + 1)) (hp4 : p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1)))
    (hn₀ : 2 * m ≤ n / 2 ^ (p + 1)) (P : SimplifiedProtocol p m n)
    (herr : P.uniformError hm (gadget p n (2 * m) hN hn₀) ≤ 1 / 16) :
    (1 / 32 : ℝ) * Real.sqrt (2 * m : ℝ) - 1 ≤
      mutualInfo (jointTranscriptZ P (gadget p n (2 * m) hN hn₀)) := by
  set g := gadget p n (2 * m) hN hn₀
  have hH_ge : (2 * m : ℝ) - 1 ≤ shannonEntropy ((jointTranscriptZ P g).map Prod.snd) := by
    have hsnd : (jointTranscriptZ P g).map Prod.snd =
        (PMF.uniformOfFintype (Fin p → BitString n)).map g := by
      rw [jointTranscriptZ, PMF.map_comp]; rfl
    rw [hsnd]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      entropy_gadget_ge hp hN hp4 hn₀ (by omega : 1 ≤ 2 * m)
  have hcond_le := condEntropy_upper_bound hm P g herr
  change (1 / 32 : ℝ) * Real.sqrt (2 * m : ℝ) - 1 ≤ PMF.mutualInfo (jointTranscriptZ P g)
  rw [PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
  linarith

/-! ### Theorem `Information_complexity` and Theorem `main_theorem` -/

/-- **Theorem `Information_complexity`** (`QCCvsRCC.tex:90-110`):
for any simplified protocol `P` solving `HM * g` with uniform expected error at most `1 / 16`,
either the first player sends `c₁ ≥ (1 / 32) √n₀ - 3` bits, or the remaining players' cost
satisfies `c₀ + n₀ + ⌈log₂(n₀ + 1)⌉ > n / 2 ^ (p + 1)`. -/
theorem information_complexity_lower_bound {p m n : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    (hN : 0 < n / 2 ^ (p + 1)) (hp4 : p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1)))
    (hn₀ : 2 * m ≤ n / 2 ^ (p + 1)) (P : SimplifiedProtocol p m n)
    (herr : P.uniformError hm (gadget p n (2 * m) hN hn₀) ≤ 1 / 16) :
    (1 / 32 : ℝ) * Real.sqrt (2 * m : ℝ) - 3 ≤ (P.c₁ : ℝ) ∨
      n / 2 ^ (p + 1) < P.c₀ + 2 * m + Nat.clog 2 (2 * m + 1) := by
  by_cases hc0 : P.c₀ + 2 * m + Nat.clog 2 (2 * m + 1) ≤ n / 2 ^ (p + 1)
  · left
    have hup := info_upper_bound hp hN hp4 hn₀ P hc0
    have hlo := entropy_loss hp hm hN hp4 hn₀ P herr
    linarith
  · right
    omega

/-- Auxiliary integer bound `(4 * t) ^ 3 ≤ 2 ^ (t - 1)` for all `t ≥ 24`. -/
private theorem four_mul_cube_le_two_pow : ∀ t : ℕ, 24 ≤ t → (4 * t) ^ 3 ≤ 2 ^ (t - 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
      have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
      have hsq : 24 * t ≤ t * t := Nat.mul_le_mul_right t ht
      have ht3 : 24 * (t * t) ≤ t ^ 3 := by
        calc 24 * (t * t) ≤ t * (t * t) := Nat.mul_le_mul_right _ ht
          _ = t ^ 3 := by ring
      have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
        have hcube_eq : (t + 1) ^ 3 = t ^ 3 + 3 * (t * t) + 3 * t + 1 := by ring
        omega
      calc (4 * (t + 1)) ^ 3 = 64 * (t + 1) ^ 3 := by ring
        _ ≤ 64 * (2 * t ^ 3) := Nat.mul_le_mul_left 64 hstep
        _ = 2 * (4 * t) ^ 3 := by ring
        _ ≤ 2 * 2 ^ (t - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (t + 1 - 1) := by rw [hsub, pow_succ']

/-- Explicit matching count `m(n, p) = ⌊(n / 2^(p+1))^(2/3) / 2⌋` so `n₀ = 2 * m ≈ (n / 2^k)^(2/3)`
(`Introduction.tex:48,58`). -/
noncomputable def mainMatchingCount (p n : ℕ) : ℕ :=
  Nat.floor ((((n / 2 ^ (p + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) / 2)

/-- Parameter inequalities for `mainMatchingCount p n` whenever `2 ^ 24 ≤ n / 2 ^ (p + 1)`. -/
theorem mainMatchingCount_bounds {p n : ℕ} (hNbig : 2 ^ 24 ≤ n / 2 ^ (p + 1)) :
    let N := n / 2 ^ (p + 1)
    let m := mainMatchingCount p n
    0 < m ∧
    (2 * m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) ∧
    (N : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (2 * m : ℝ) ∧
    2 * m ≤ N / 4 ∧
    Nat.clog 2 (2 * m + 1) ≤ N / 4 ∧
    m * Nat.clog 2 (2 * m) ≤ N / 8 ∧
    (256 : ℝ) ≤ Real.sqrt (2 * m : ℝ) := by
  set N := n / 2 ^ (p + 1)
  set m := mainMatchingCount p n
  have hNR : (2 ^ 24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig
  have hNpos : (0 : ℝ) < N := by positivity
  -- Lower bound `N^(1/3) ≥ 256` and `N^(2/3) ≥ 65536`.
  have hN13 : (256 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow : ((256 : ℝ)) ^ (3 : ℕ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
      norm_num
      linarith
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
    linarith
  have hN23_eq : (N : ℝ) ^ ((2 : ℝ) / 3) = ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    norm_num
  have hN23_ge : (65536 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hN23_eq]; nlinarith
  have hN_eq : (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hNpos]; norm_num
  -- Floor bounds on `m`.
  have hm_le : (m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2 :=
    Nat.floor_le (by positivity)
  have hm_gt : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 - 1 < (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((N : ℝ) ^ ((2 : ℝ) / 3)) / 2)
    change ((N : ℝ) ^ ((2 : ℝ) / 3)) / 2 < (m : ℝ) + 1 at hlt
    linarith
  have h2m_le : (2 * m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  have h2m_ge : (N : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (2 * m : ℝ) := by linarith
  have hm_pos : 0 < m := by
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < m)
  have h2m_le_N4 : 2 * m ≤ N / 4 := by
    have h4 : (4 : ℝ) * (2 * m : ℝ) ≤ (N : ℝ) := by
      rw [hN_eq]
      have : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      nlinarith
    have h4N : 4 * (2 * m) ≤ N := by exact_mod_cast h4
    omega
  have hclog_le_N4 : Nat.clog 2 (2 * m + 1) ≤ N / 4 := by
    have hle : Nat.clog 2 (2 * m + 1) ≤ 2 * m + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
    have h2m_le_N8 : 4 * (2 * m + 1) ≤ N := by
      have h4 : (4 : ℝ) * ((2 * m : ℝ) + 1) ≤ (N : ℝ) := by
        rw [hN_eq]; nlinarith
      exact_mod_cast h4
    omega
  -- Bound `m * Nat.clog 2 (2 * m) ≤ N / 8` using `(4 * t)^3 ≤ 2^(t - 1)` for `t = clog 2 N ≥ 24`.
  have hm_clog : m * Nat.clog 2 (2 * m) ≤ N / 8 := by
    set t := Nat.clog 2 N
    have ht_ge : 24 ≤ t := by
      have h1 : 24 = Nat.clog 2 (2 ^ 24) := by
        rw [Nat.clog_pow 2 24 (by norm_num)]
      rw [h1]
      exact Nat.clog_mono_right 2 hNbig
    have ht_pow : 2 ^ (t - 1) < N := by
      have ht_pos : 0 < t := by omega
      have hlt : t - 1 < Nat.clog 2 N := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
    have h4t3 : (4 * t) ^ 3 ≤ N :=
      le_trans (four_mul_cube_le_two_pow t ht_ge) ht_pow.le
    have h4t_le_N13 : (4 * t : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have h4t3R : ((4 * t : ℝ)) ^ (3 : ℕ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
        norm_num
        exact_mod_cast h4t3
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    have hclog_le_t : Nat.clog 2 (2 * m) ≤ t := Nat.clog_mono_right 2 (by omega)
    have h8 : (8 : ℝ) * ((m * Nat.clog 2 (2 * m) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hle_t : (Nat.clog 2 (2 * m) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hclog_le_t
      calc (8 : ℝ) * ((m * Nat.clog 2 (2 * m) : ℕ) : ℝ)
          = (2 * m : ℝ) * (4 * (Nat.clog 2 (2 * m) : ℝ)) := by push_cast; ring
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (4 * (t : ℝ)) := by gcongr
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
        _ = (N : ℝ) := hN_eq.symm
    have h8N : 8 * (m * Nat.clog 2 (2 * m)) ≤ N := by exact_mod_cast h8
    omega
  have hsqrt_ge : (256 : ℝ) ≤ Real.sqrt (2 * m : ℝ) := by
    have h65534 : (256 : ℝ) ^ 2 ≤ (2 * m : ℝ) := by
      -- Since `N ≥ 2^24` and `2*m ≥ N^(2/3) - 2 ≥ 65534`, wait: `256^2 = 65536`!
      -- Use `255` or note `m = ⌊N^(2/3)/2⌋`: if `N = 2^24`, `N^(2/3) = 65536` so `m = 32768`,
      -- `2*m = 65536 = 256^2`!
      have hge32768 : 32768 ≤ m := by
        refine Nat.le_floor ?_
        linarith
      have : (65536 : ℝ) ≤ (2 * m : ℝ) := by
        have hnat : 65536 ≤ 2 * m := by omega
        exact_mod_cast hnat
      nlinarith
    calc (256 : ℝ) = Real.sqrt ((256 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * m : ℝ) := Real.sqrt_le_sqrt h65534
  exact ⟨hm_pos, h2m_le, h2m_ge, h2m_le_N4, hclog_le_N4, hm_clog, hsqrt_ge⟩

/-- Explicit gadget `g = gadget p n (2 * mainMatchingCount p n)` used in `main_theorem` whenever
`2 ^ 24 ≤ n / 2 ^ (p + 1)`. -/
noncomputable abbrev mainGadget {p n : ℕ} (hNbig : 2 ^ 24 ≤ n / 2 ^ (p + 1)) :
    (Fin p → BitString n) → BitString (2 * mainMatchingCount p n) :=
  gadget p n (2 * mainMatchingCount p n) (lt_of_lt_of_le (by positivity) hNbig)
    (le_trans (mainMatchingCount_bounds hNbig).2.2.2.1 (Nat.div_le_self _ _))

/-- **Generalized Main Theorem (Abstract, `main.tex:98`)**:
for any `k = p + 1 ≥ 2` players and `n` satisfying `k ≤ (log₂ n) / 2` (`2 ^ (2 * (p + 1)) ≤ n`)
and `n / 2 ^ (p + 1) ≥ 2 ^ 24`, with `m = mainMatchingCount p n` (`n₀ = 2 * m ≈ (n / 2^k)^(2/3)`),
every public-coin randomized protocol in the generalized Player-1-once NOF model solving `HM * g`
with error at most `1 / 16` has communication complexity at least
`(1 / 256) * (n / 2 ^ (p + 1)) ^ (1 / 3)` (i.e. `Ω(n^(1/3) / 2^(k/3))`). -/
theorem main_theorem_playerOneOnce {p n : ℕ} (hp : 1 ≤ p)
    (hkn : 2 ^ (2 * (p + 1)) ≤ n) (hNbig : 2 ^ 24 ≤ n / 2 ^ (p + 1)) :
    ∀ c : ℕ,
      PlayerOneOnceNOFProtocol.randomizedComplexity hp (1 / 16)
          (LiftedHMRel (mainGadget hNbig)) ≤ c →
      (1 / 256 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (p + 1)) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) := by
  intro c hcomp
  let m := mainMatchingCount p n
  let hN : 0 < n / 2 ^ (p + 1) := lt_of_lt_of_le (by positivity) hNbig
  let hn₀ : 2 * m ≤ n / 2 ^ (p + 1) :=
    le_trans (mainMatchingCount_bounds hNbig).2.2.2.1 (Nat.div_le_self _ _)
  let g := mainGadget hNbig
  obtain ⟨hm_pos, h2m_le, h2m_ge, h2m_N4, hclog_N4, hm_clog, hsqrt_ge⟩ :=
    mainMatchingCount_bounds hNbig
  set N := n / 2 ^ (p + 1)
  have hp4 : p ^ 4 ≤ 2 ^ N := pow_four_le_two_pow_div hp hkn
  -- Yao's minimax averaging gives a deterministic protocol `π` with uniform error `≤ 1/16`.
  have hdist : PlayerOneOnceNOFProtocol.distributionalComplexity hp (1 / 16) (LiftedHMRel g)
      (uniformLiftedHMInput p m n hm_pos) ≤ c :=
    (PlayerOneOnceNOFProtocol.distributionalComplexity_le_randomizedComplexity hp (1 / 16)
      (LiftedHMRel g) (uniformLiftedHMInput p m n hm_pos)).trans hcomp
  obtain ⟨π, hπ_err, hπ_cost⟩ :=
    (PlayerOneOnceNOFProtocol.distributionalComplexity_le_iff hp (1 / 16)
      (LiftedHMRel g) (uniformLiftedHMInput p m n hm_pos) c).mp hdist
  rw [PlayerOneOnceNOFProtocol.cost_eq] at hπ_cost
  -- Simplify `π` into `P` and apply Theorem `Information_complexity`.
  let P := simplifyPlayerOneOnce hp hm_pos π
  have hP_err : P.uniformError hm_pos g ≤ 1 / 16 :=
    (simplifyPlayerOneOnce_error_le hp hm_pos g π).trans hπ_err
  have hIC := information_complexity_lower_bound hp hm_pos hN hp4 hn₀ P hP_err
  -- Relate `N^(1/3)` to `(n / 2^(p+1))^(1/3)`: since `N ≥ 1`, `n / 2^(p+1) ≤ 2 * N`.
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hreal_le_2N : (n : ℝ) / (2 : ℝ) ^ (p + 1) ≤ 2 * (N : ℝ) := by
    have hdiv : n < (N + 1) * 2 ^ (p + 1) := by
      have hdm : 2 ^ (p + 1) * N + n % 2 ^ (p + 1) = n := Nat.div_add_mod n (2 ^ (p + 1))
      have hmod := Nat.mod_lt n (by positivity : 0 < 2 ^ (p + 1))
      have hmul : (N + 1) * 2 ^ (p + 1) = 2 ^ (p + 1) * N + 2 ^ (p + 1) := by ring
      omega
    have h2N : N + 1 ≤ 2 * N := by omega
    have hle : n ≤ 2 * N * 2 ^ (p + 1) := le_trans hdiv.le (Nat.mul_le_mul_right _ h2N)
    rw [div_le_iff₀ (by positivity)]
    have hleR : (n : ℝ) ≤ (2 * N : ℝ) * (2 : ℝ) ^ (p + 1) := by exact_mod_cast hle
    exact hleR
  have hrpow_ratio : ((n : ℝ) / (2 : ℝ) ^ (p + 1)) ^ ((1 : ℝ) / 3) ≤
      2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hreal_le_2N (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hNpos.le] at h1
    have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have : (2 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      gcongr
    exact h1.trans this
  -- Combine both branches of Theorem `Information_complexity`.
  have hc_ge_N13 : (1 / 128 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) := by
    rcases hIC with hc1_lb | hc0_lb
    · -- Branch 1: Player 1 sends `c₁ = Ω(√n₀) = Ω(N^(1/3))`.
      have hc1_le_c : (P.c₁ : ℝ) ≤ (c : ℝ) := by
        have hc1_eq : P.c₁ = π.firstLen := simplifyPlayerOneOnce_c₁ hp hm_pos π
        have : P.c₁ ≤ c := by rw [hc1_eq]; exact le_trans (Nat.le_add_right _ _) hπ_cost
        exact_mod_cast this
      have hc1_ge_sqrt : (1 / 64 : ℝ) * Real.sqrt (2 * m : ℝ) ≤ (P.c₁ : ℝ) := by linarith
      have hN23_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have hN_ge : (2 ^ 24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig
        have h43 : (4 : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          norm_num
          nlinarith
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      have hsqrt_N13 : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt (2 * m : ℝ) := by
        have hsq : ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤ (2 * m : ℝ) := by
          have hpow : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
            norm_num
          have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 =
              (1 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_pow, hpow]; ring
          rw [h1]; linarith
        calc (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)
            = Real.sqrt (((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (2 * m : ℝ) := Real.sqrt_le_sqrt hsq
      linarith
    · -- Branch 2: `P.c₀ = m * (π.restCost + clog 2 (2*m)) > N / 2`, so `π.restCost = Ω(N^(1/3))`.
      change N < P.c₀ + 2 * m + Nat.clog 2 (2 * m + 1) at hc0_lb
      change 2 * m ≤ N / 4 at h2m_N4
      change Nat.clog 2 (2 * m + 1) ≤ N / 4 at hclog_N4
      change m * Nat.clog 2 (2 * m) ≤ N / 8 at hm_clog
      have hPc0_gt : N / 2 < P.c₀ := by omega
      have hPc0_eq : P.c₀ = m * π.restCost + m * Nat.clog 2 (2 * m) := by
        rw [show P.c₀ = m * (π.restCost + Nat.clog 2 (2 * m)) from
          simplifyPlayerOneOnce_c₀ hp hm_pos π, Nat.mul_add]
      have hm_rest_gt : N / 4 < m * π.restCost := by omega
      have hm_restR : (N : ℝ) / 8 ≤ (m : ℝ) * (π.restCost : ℝ) := by
        have h1 : N ≤ 8 * (m * π.restCost) := by omega
        have h1R : (N : ℝ) ≤ 8 * ((m : ℝ) * (π.restCost : ℝ)) := by exact_mod_cast h1
        linarith
      have hrest_le_c : (π.restCost : ℝ) ≤ (c : ℝ) := by
        have : π.restCost ≤ c := le_trans (Nat.le_add_left _ _) hπ_cost
        exact_mod_cast this
      have hm_le_half : (m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by linarith
      have hN_eq : (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hbound : (N : ℝ) / 8 ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) / 2) * (c : ℝ) := by
        calc (N : ℝ) / 8 ≤ (m : ℝ) * (π.restCost : ℝ) := hm_restR
          _ ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) / 2) * (c : ℝ) := by gcongr
      have hN23_pos : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      have hc_quarter : (1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) := by
        rw [hN_eq] at hbound
        nlinarith
      have hN13_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      linarith
  linarith

/-- **Theorem `main_theorem`** (`Introduction.tex:57-59`, `QCCvsRCC.tex:5-7`):
for any `k = p + 1 ≥ 2` players and `n` satisfying `2 ^ (2 * (p + 1)) ≤ n` and
`2 ^ 24 ≤ n / 2 ^ (p + 1)`, with `n₀ = 2 * mainMatchingCount p n ≈ (n / 2^k)^(2/3)`,
the explicit gadget `g = gadget p n (2 * m)` has `(p + 1)`-party randomized one-way NOF
communication complexity `Ω((n / 2^k)^(1/3))` (explicitly `≥ (1 / 256) * (n / 2^(p+1))^(1/3)`). -/
theorem main_theorem {p n : ℕ} (hp : 1 ≤ p)
    (hkn : 2 ^ (2 * (p + 1)) ≤ n) (hNbig : 2 ^ 24 ≤ n / 2 ^ (p + 1)) :
    ∀ c : ℕ,
      OneWayNOFProtocol.randomizedComplexity (1 / 16) (LiftedHMRel (mainGadget hNbig)) ≤ c →
      (1 / 256 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (p + 1)) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) := by
  intro c hcomp
  exact main_theorem_playerOneOnce hp hkn hNbig c
    ((OneWayNOFProtocol.playerOneOnce_randomizedComplexity_le hp (1 / 16)
      (LiftedHMRel (mainGadget hNbig))).trans hcomp)

/-- **Combined Exponential Quantum-vs-Classical Separation** (`Introduction.tex:55-59`,
`appendix.tex:1-26`): for every `k = p + 1 ≥ 2` players and `n` with `2 ^ (2 * (p + 1)) ≤ n` and
`2 ^ 24 ≤ n / 2 ^ (p + 1)`, the explicit gadget `mainGadget hNbig` on
`n₀ = 2 * mainMatchingCount p n` output bits simultaneously satisfies:
1. **Quantum one-way NOF upper bound (`0`-error, `O(log n)` qubits)**: Player 1 sends a unit
   state in `ℂ^{n₀}` (at most `Nat.clog 2 n₀ ≤ Nat.clog 2 n` qubits), and the last player
   measures in `hmMatchingPOVM (x 0)` and outputs a valid answer with probability `1`.
2. **Classical randomized one-way (and Player-1-once) NOF lower bound**: every public-coin
   protocol with error `≤ 1 / 16` requires at least `(1 / 256) * (n / 2 ^ (p + 1)) ^ (1 / 3)`
   bits of communication. -/
theorem exponential_separation_quantum_vs_classical {p n : ℕ} (hp : 1 ≤ p)
    (hkn : 2 ^ (2 * (p + 1)) ≤ n) (hNbig : 2 ^ 24 ≤ n / 2 ^ (p + 1)) :
    (Nat.clog 2 (2 * mainMatchingCount p n) ≤ Nat.clog 2 n ∧
      ∀ (x : ∀ i, liftedHMInput p (mainMatchingCount p n) n i)
          (out : Fin (mainMatchingCount p n) × Bool),
        out ∈ ((hmMatchingPOVM (x 0)).measure (hmQuantumState (mainGadget hNbig fun i => x i.succ))
          (norm_hmQuantumState (mainMatchingCount_bounds hNbig).1 _)).support →
        LiftedHMRel (mainGadget hNbig) x (mkValidOutput (mainMatchingCount p n) (x 0) out)) ∧
    (∀ c : ℕ,
      OneWayNOFProtocol.randomizedComplexity (1 / 16) (LiftedHMRel (mainGadget hNbig)) ≤ c →
      (1 / 256 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (p + 1)) ^ ((1 : ℝ) / 3) ≤ (c : ℝ)) := by
  refine ⟨⟨?_, fun x out hout =>
    hmQuantumProtocol_zero_error (mainMatchingCount_bounds hNbig).1 (mainGadget hNbig) x out hout⟩,
    main_theorem hp hkn hNbig⟩
  have hn₀ : 2 * mainMatchingCount p n ≤ n / 2 ^ (p + 1) :=
    le_trans (mainMatchingCount_bounds hNbig).2.2.2.1 (Nat.div_le_self _ _)
  exact Nat.clog_mono_right 2 (le_trans hn₀ (Nat.div_le_self n _))

/-! ### Non-vacuity witnesses on concrete intended-domain parameters -/

/-- Non-vacuity witness for the 3-party (`p = 2`, `k = 3`) exponential separation theorem at
`n = 2 ^ 45`: all hypotheses hold, the `0`-error quantum protocol uses at most `45` qubits, while
every `1 / 16`-error randomized one-way NOF protocol requires at least `64` classical bits
(`64 > 45`). -/
theorem nonvacuity_three_party_separation :
    Nat.clog 2 (2 * mainMatchingCount 2 (2 ^ 45)) ≤ 45 ∧
      ∀ c : ℕ,
        OneWayNOFProtocol.randomizedComplexity (1 / 16)
            (LiftedHMRel (mainGadget (p := 2) (n := 2 ^ 45) (by norm_num))) ≤ c →
        64 ≤ c := by
  have hsep := exponential_separation_quantum_vs_classical (p := 2) (n := 2 ^ 45)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, fun c hc => ?_⟩
  · have hq := hsep.1.1
    have hlog : Nat.clog 2 (2 ^ 45) = 45 := Nat.clog_pow 2 45 (by norm_num)
    omega
  · have hcl := hsep.2 c hc
    have hval : (1 / 256 : ℝ) * (((2 ^ 45 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) ^ ((1 : ℝ) / 3) =
        (64 : ℝ) := by
      have hdiv : (((2 ^ 45 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = ((2 : ℝ) ^ (14 : ℕ)) ^ (3 : ℕ) := by
        norm_num
      rw [hdiv, ← Real.rpow_natCast ((2 : ℝ) ^ (14 : ℕ)), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hval] at hcl
    exact_mod_cast hcl

/-- Non-vacuity witness for Lemma `disperser` on `k = 2`, `r = 8`, `F = ZMod 2`, and `S = univ`. -/
theorem nonvacuity_disperser :
    0 < (2 : ℕ) ∧ 2 ^ (2 + 1) ≤ (8 : ℕ) ∧
    IsCylinderIntersection ((Finset.univ : Finset (Fin 2 → Fin 8 → ZMod 2)) :
      Set (Fin 2 → Fin 8 → ZMod 2)) ∧
    Fintype.card (ZMod 2) ^ (8 * 2 - 1) ≤
      (Finset.univ : Finset (Fin 2 → Fin 8 → ZMod 2)).card := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Finset.coe_univ]
    exact NOF.isCylinderIntersection_iff.mpr
      ⟨fun _ _ => true, NOF.cylinderIntersection_true.symm⟩
  · simp

end Papers.arxiv_2603_22795

end
