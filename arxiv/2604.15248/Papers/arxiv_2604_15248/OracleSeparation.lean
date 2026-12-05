module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
public import Papers.arxiv_2604_15248.AmplifiedIQP
public import Papers.arxiv_2604_15248.PHLowerBound
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Separation `(BPP^IQP)^O ⊄ PH^O`

This module completes Section 4.2 of Buzet and Chailloux, *"IQP circuits for 2-Forrelation"*
(`arXiv:2604.15248`, `iqpmain3.tex:198-215`):

- **Countable `PH^O` enumeration & diagonalization stage (`phStage`)**: combines
  **Proposition `Proposition:JM`** (`proposition_JM_razTal`, `proposition_JM_uniform`),
  **Proposition `Theorem:PH`** (`proposition_PH_negligible_advantage`), and the deterministic
  coin-fixed oracle-machine characterization (`IsOraclePPTOn.exists_fin_run_pure_false`) to extend
  any finite promise-preserving oracle approximation so as to defeat the next `PH^O` candidate
  while maintaining `SatisfiesForrelationPromise`.
- **Theorem `Theorem:OracleSeparation`** (`iqpmain3.tex:200-202`):
  - `theorem_oracle_separation_explicit`: constructs an oracle `O : Set (List Bool)` satisfying
    `SatisfiesForrelationPromise O` such that `forrelationLanguage O ∈ BPPWithIQPOracle O encBits`
    and `forrelationLanguage O ∉ PHWithOracle O encBits`.
  - `theorem_oracle_separation`:
    `∃ O : Set (List Bool), ¬ (BPPWithIQPOracle O encBits ⊆ PHWithOracle O encBits)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Complexity
open Turing Turing.MultiTapeTM
open scoped BigOperators

/-! ## Countable `PH^O` Candidates and Stage Diagonalization -/

/-- A countable candidate `PH^O` verifier: tape count `k`, finite control size `m`, quantifier
block polynomials `ps`, clocked oracle machine `machine`, and polynomial clock constants `c, d`. -/
abbrev PHCandidate : Type :=
  Σ k m : ℕ, List (Polynomial ℕ) × MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ

/-- The block-length list evaluated at input length `n` for a `PHCandidate`. -/
@[expose]
def PHCandidate.witnessLens (cand : PHCandidate) (n : ℕ) : List ℕ :=
  cand.2.2.1.map fun p ↦ p.eval n

/-- The deterministic clock bound of a `PHCandidate` on `(1ⁿ, w)` where
`w.length = (cand.witnessLens n).sum`. -/
@[expose]
def PHCandidate.clock (cand : PHCandidate) (n : ℕ) : ℕ :=
  cand.2.2.2.2.1 * (2 * n + 1 + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2

/-- The coin-fixed deterministic oracle program of a `PHCandidate` on input `(1ⁿ, w)`. -/
@[expose]
def PHCandidate.prog (cand : PHCandidate) (n : ℕ) (w : List Bool) : WordQueryComp Unit Bool :=
  (fun out ↦ decide (out = encBool true)) <$>
    cand.2.2.2.1.run (pure false)
      (fun op word ↦ OracleComp.query (op, word))
      (cand.clock n)
      (encPair encBits encBits (List.replicate n true, w))

private lemma countable_natPoly : Countable (Polynomial ℕ) := by
  refine Function.Injective.countable (f := fun p : Polynomial ℕ ↦
    (List.range (p.natDegree + 1)).map p.coeff) ?_
  intro p q h
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    have := congrArg List.length h
    simpa using this
  have hdeg : p.natDegree = q.natDegree := by omega
  ext i
  by_cases hi : i < p.natDegree + 1
  · have hiq : i < q.natDegree + 1 := by omega
    have hget : ((List.range (p.natDegree + 1)).map p.coeff)[i]'(by simpa using hi) =
        ((List.range (q.natDegree + 1)).map q.coeff)[i]'(by simpa using hiq) := by
      simp [h]
    simpa using hget
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma PHCandidate.length_queriesWith_prog_le (cand : PHCandidate) (n : ℕ) (w : List Bool)
    (A : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle A) (cand.prog n w)).length ≤
      (cand.2.2.2.2.1 * 2 ^ cand.2.2.2.2.2) *
        (n + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2 := by
  have h1 : (OracleComp.queriesWith (languageOracle A) (cand.prog n w)).length ≤ cand.clock n := by
    simp only [PHCandidate.prog, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
    exact MultiTapeMachine.length_queriesWith_runConfigFrom_le cand.2.2.2.1
      (fun choices ↦ choices false) _ _ _
  have hbase : 2 * n + 1 + (cand.witnessLens n).sum + 1 ≤
      2 * (n + (cand.witnessLens n).sum + 1) := by omega
  have hpow : (2 * n + 1 + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2 ≤
      2 ^ cand.2.2.2.2.2 * (n + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hbase _
  calc (OracleComp.queriesWith (languageOracle A) (cand.prog n w)).length
      ≤ cand.2.2.2.2.1 * (2 * n + 1 + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2 := h1
    _ ≤ cand.2.2.2.2.1 * (2 ^ cand.2.2.2.2.2 *
          (n + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2) := Nat.mul_le_mul_left _ hpow
    _ = (cand.2.2.2.2.1 * 2 ^ cand.2.2.2.2.2) *
          (n + (cand.witnessLens n).sum + 1) ^ cand.2.2.2.2.2 := by ring

private lemma oraclePairAt_patchOracle_eq (S : Set (List Bool)) (n : ℕ)
    (x : BitString (n + 1) → Bool) :
    oraclePairAt (patchOracle S n x) n =
      (fun y ↦ x (Fin.cons false y), fun y ↦ x (Fin.cons true y)) := by
  classical
  ext y
  · simp only [oraclePairAt_fst, mem_patchOracle_iff, List.length_cons,
      List.length_ofFn, ↓reduceDIte]
    have hfun : (fun i : Fin (n + 1) ↦ (false :: List.ofFn y)[i.1]'(by simp; omega)) =
        Fin.cons false y := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [hfun]
    simp
  · simp only [oraclePairAt_snd, mem_patchOracle_iff, List.length_cons,
      List.length_ofFn, ↓reduceDIte]
    have hfun : (fun i : Fin (n + 1) ↦ (true :: List.ofFn y)[i.1]'(by simp; omega)) =
        Fin.cons true y := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [hfun]
    simp

private lemma oraclePairAt_patchOracle_ne (S : Set (List Bool)) {n ℓ : ℕ} (hne : ℓ ≠ n)
    (x : BitString (n + 1) → Bool) :
    oraclePairAt (patchOracle S n x) ℓ = oraclePairAt S ℓ := by
  classical
  ext y
  · simp [oraclePairAt_fst, mem_patchOracle_iff, hne]
  · simp [oraclePairAt_snd, mem_patchOracle_iff, hne]

private lemma const_mul_pow_four_le_two_pow {n : ℕ} (hn : 60 ≤ n) :
    9216 * 4608 * n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by
        have hk2 : 1 ≤ k := by omega
        have hk3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk2 (by omega)
        have hk1 : k ≤ k ^ 3 := le_self_pow₀ hk2 (by omega)
        have h15 : 15 * k ^ 3 ≤ k ^ 4 := by
          calc 15 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) (by omega)
            _ = k ^ 4 := by rw [← pow_succ']
        omega
      have hexp : (k + 1) ^ 4 = k ^ 4 + (4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) := by ring
      omega
    calc 9216 * 4608 * (k + 1) ^ 4 ≤ 9216 * 4608 * (2 * k ^ 4) := Nat.mul_le_mul_left _ h4
      _ = 2 * (9216 * 4608 * k ^ 4) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma alternation_congr_len :
    ∀ (qFlag : Bool) (ns : List ℕ) (P Q : List Bool → Prop),
      (∀ w, w.length = ns.sum → (P w ↔ Q w)) →
      (Alternation qFlag ns P ↔ Alternation qFlag ns Q) := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro P Q hPQ
    cases qFlag <;> exact hPQ [] rfl
  | cons m ms ih =>
    intro P Q hPQ
    cases qFlag
    · simp only [alternation_false_cons]
      refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ih true _ _ fun v hv ↦ ?_
      exact hPQ (w ++ v) (by simp [hw, hv])
    · simp only [alternation_true_cons]
      refine exists_congr fun w ↦ and_congr_right fun hw ↦ ih false _ _ fun v hv ↦ ?_
      exact hPQ (w ++ v) (by simp [hw, hv])

private lemma expectRazTal_mono {n : ℕ} {p q : (BitString (n + 1) → Bool) → ℝ}
    (hle : ∀ x, p x ≤ q x) :
    expectRazTal n p ≤ expectRazTal n q := by
  rw [expectRazTal_eq_sum, expectRazTal_eq_sum]
  refine Finset.sum_le_sum fun fg _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle (pairToOracle fg.1 fg.2)) ENNReal.toReal_nonneg

private lemma expectRazTal_const {n : ℕ} (c : ℝ) :
    expectRazTal n (fun _ ↦ c) = c := by
  rw [expectRazTal_eq_sum]
  rw [← Finset.sum_mul]
  have hsum : ∑ fg : (BitString n → Bool) × (BitString n → Bool),
      (razTalDist n fg).toReal = 1 := by
    have hts := (razTalDist n).tsum_coe
    rw [tsum_fintype] at hts
    have hto := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun fg _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at hto
    exact hto
  rw [hsum, one_mul]

private lemma expectRazTal_add {n : ℕ} (p q : (BitString (n + 1) → Bool) → ℝ) :
    expectRazTal n (fun x ↦ p x + q x) = expectRazTal n p + expectRazTal n q := by
  rw [expectRazTal_eq_sum, expectRazTal_eq_sum, expectRazTal_eq_sum]
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma expectUniform_mono {n : ℕ} {p q : (BitString (n + 1) → Bool) → ℝ}
    (hle : ∀ x, p x ≤ q x) :
    expectUniform n p ≤ expectUniform n q := by
  rw [expectUniform_eq_fourierCoeff, expectUniform_eq_fourierCoeff]
  rw [fourierCoeff_empty, fourierCoeff_empty]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hle x) (by positivity)

private lemma expectUniform_mul_const {n : ℕ} (c : ℝ) (p : (BitString (n + 1) → Bool) → ℝ) :
    expectUniform n (fun x ↦ c * p x) = c * expectUniform n p := by
  rw [expectUniform_eq_fourierCoeff, expectUniform_eq_fourierCoeff]
  rw [fourierCoeff_empty, fourierCoeff_empty, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

/-- One stage of the diagonalization against a single `PHCandidate`: extends `(S, m)` by words of
a single chosen length `n + 1 > m`, preserves `SatisfiesForrelationPromise`, and locks in a witness
length `n ≥ 23` where the candidate disagrees with `forrelationLanguage B` for every oracle `B`
agreeing with `S'` up to `m'`. -/
private theorem phStage (cand : PHCandidate) (S : Set (List Bool)) (m : ℕ)
    (hS : ∀ w ∈ S, w.length ≤ m) (hprom : SatisfiesForrelationPromise S) :
    ∃ (m' : ℕ) (S' : Set (List Bool)),
      m < m' ∧ S ⊆ S' ∧ (∀ w ∈ S', w.length ≤ m') ∧
      (∀ w ∈ S', w.length ≤ m → w ∈ S) ∧
      SatisfiesForrelationPromise S' ∧
      ∃ n : ℕ, 23 ≤ n ∧ ∀ B : Set (List Bool),
        (∀ w, w.length ≤ m' → (w ∈ B ↔ w ∈ S')) →
        ¬(Alternation true (cand.witnessLens n) (fun w ↦
            OracleComp.interpret (m := Id) (languageOracle B) (cand.prog n w) = true) ↔
          List.replicate n true ∈ forrelationLanguage B) := by
  classical
  obtain ⟨N_adv, hN_adv⟩ := proposition_PH_negligible_advantage true cand.2.2.1
    (cand.2.2.2.2.1 * 2 ^ cand.2.2.2.2.2) cand.2.2.2.2.2 3
  set n := max (max N_adv (m + 1)) 5000
  have hn_adv : N_adv ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn_m : m + 1 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_5000 : 5000 ≤ n := le_max_right _ _
  have hn_23 : 23 ≤ n := by omega
  have hn_1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let p : (BitString (n + 1) → Bool) → ℝ := fun x ↦
    if Alternation true (cand.witnessLens n) fun w ↦
        OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) (cand.prog n w) = true
      then 1 else 0
  have hadv : |expectRazTal n p - expectUniform n p| < ((n : ℝ) ^ 3)⁻¹ :=
    hN_adv n hn_adv hn_1 S (cand.prog n) fun w x _ ↦
      cand.length_queriesWith_prog_le n w (patchOracle S n x)
  have hex_bad : ∃ x : BitString (n + 1) → Bool,
      ((2304 * (n : ℝ) ^ 2)⁻¹ ≤ forrelation (fun y ↦ x (Fin.cons false y))
          (fun y ↦ x (Fin.cons true y)) ^ 2 ∨
        forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 ≤
          (9216 * (n : ℝ) ^ 2)⁻¹) ∧
      ¬(Alternation true (cand.witnessLens n) (fun w ↦
          OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x))
            (cand.prog n w) = true) ↔
        (2304 * (n : ℝ) ^ 2)⁻¹ ≤
          forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2) := by
    by_contra hall
    push Not at hall
    have hD_ge : (2304 * (n : ℝ) ^ 2)⁻¹ ≤ expectRazTal n p := by
      have hjm := proposition_JM_razTal hn_1
      have hpt : ∀ x : BitString (n + 1) → Bool,
          forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 ≤
            p x + (2304 * (n : ℝ) ^ 2)⁻¹ := by
        intro x
        by_cases hhi : (2304 * (n : ℝ) ^ 2)⁻¹ ≤
            forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2
        · have hacc := (hall x (Or.inl hhi)).mpr hhi
          have hpx : p x = 1 := ite_eq_left_iff.mpr fun hc ↦ absurd hacc hc
          have hle1 : forrelation (fun y ↦ x (Fin.cons false y))
              (fun y ↦ x (Fin.cons true y)) ^ 2 ≤ 1 := by
            have ha := abs_forrelation_le_one (fun y ↦ x (Fin.cons false y))
              (fun y ↦ x (Fin.cons true y))
            have hsq : |forrelation (fun y ↦ x (Fin.cons false y))
                (fun y ↦ x (Fin.cons true y))| ^ 2 ≤ (1 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) ha 2
            simpa [sq_abs] using hsq
          rw [hpx]
          have hpos : (0 : ℝ) ≤ (2304 * (n : ℝ) ^ 2)⁻¹ := by positivity
          linarith
        · have hpx_nn : 0 ≤ p x := by dsimp only [p]; split_ifs <;> norm_num
          linarith
      have hmono := expectRazTal_mono hpt
      rw [expectRazTal_add, expectRazTal_const] at hmono
      have hhalf : (1152 * (n : ℝ) ^ 2)⁻¹ - (2304 * (n : ℝ) ^ 2)⁻¹ = (2304 * (n : ℝ) ^ 2)⁻¹ := by
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring
      linarith
    have hU_le : expectUniform n p ≤ (4608 * (n : ℝ) ^ 2)⁻¹ := by
      have hjm := proposition_JM_uniform n
      have hpt : ∀ x : BitString (n + 1) → Bool,
          p x ≤ (9216 * (n : ℝ) ^ 2) *
            forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 := by
        intro x
        by_cases hlo : forrelation (fun y ↦ x (Fin.cons false y))
            (fun y ↦ x (Fin.cons true y)) ^ 2 ≤ (9216 * (n : ℝ) ^ 2)⁻¹
        · have hnot_hi : ¬(2304 * (n : ℝ) ^ 2)⁻¹ ≤
              forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 := by
            have hlt : (9216 * (n : ℝ) ^ 2)⁻¹ < (2304 * (n : ℝ) ^ 2)⁻¹ := by
              rw [inv_lt_inv₀ (by positivity) (by positivity)]
              have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
              linarith
            linarith
          have hnot_acc : ¬Alternation true (cand.witnessLens n) (fun w ↦
              OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x))
                (cand.prog n w) = true) := fun h ↦ hnot_hi ((hall x (Or.inr hlo)).mp h)
          have hpx : p x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot_acc
          rw [hpx]
          positivity
        · have hpx_le1 : p x ≤ 1 := by dsimp only [p]; split_ifs <;> norm_num
          have hgt : (9216 * (n : ℝ) ^ 2)⁻¹ <
              forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 :=
            lt_of_not_ge hlo
          have hmul : 1 ≤ (9216 * (n : ℝ) ^ 2) *
              forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hgt.le (by positivity : (0 : ℝ) ≤ 9216 * (n : ℝ) ^ 2)
            rw [mul_inv_cancel₀ (by positivity)] at this
            exact this
          linarith
      have hmono := expectUniform_mono hpt
      rw [expectUniform_mul_const, hjm] at hmono
      have hpow4 : (9216 * (n : ℝ) ^ 2) * ((2 : ℝ) ^ n)⁻¹ ≤ (4608 * (n : ℝ) ^ 2)⁻¹ := by
        have hnat : (9216 * 4608 * (n : ℝ) ^ 4) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast const_mul_pow_four_le_two_pow (by omega : 60 ≤ n)
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        linarith
      exact hmono.trans hpow4
    have hgap : (4608 * (n : ℝ) ^ 2)⁻¹ ≤ expectRazTal n p - expectUniform n p := by
      have heq : (2304 * (n : ℝ) ^ 2)⁻¹ - (4608 * (n : ℝ) ^ 2)⁻¹ = (4608 * (n : ℝ) ^ 2)⁻¹ := by
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring
      linarith
    have hlt_inv : ((n : ℝ) ^ 3)⁻¹ < (4608 * (n : ℝ) ^ 2)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      have hn_5000R : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_5000
      have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have : (4608 : ℝ) * (n : ℝ) ^ 2 < (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) hsq
      linarith [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
    have habs : (4608 * (n : ℝ) ^ 2)⁻¹ ≤ |expectRazTal n p - expectUniform n p| :=
      hgap.trans (le_abs_self _)
    linarith
  obtain ⟨xStar, hx_prom, hx_bad⟩ := hex_bad
  set S' := patchOracle S n xStar
  set W := (cand.witnessLens n).sum
  set m' := max (n + 1) (Finset.univ.sup fun v : BitString W ↦
    ((OracleComp.queriesWith (languageOracle S') (cand.prog n (List.ofFn v))).map
      fun q ↦ q.2.length).sum)
  have hSS' : S ⊆ S' := by
    intro w hw
    have hlen : w.length ≠ n + 1 := by
      have := hS w hw
      omega
    simp [S', mem_patchOracle_iff, hlen, hw]
  have hS'_len : ∀ w ∈ S', w.length ≤ m' := by
    intro w hw
    simp only [S', mem_patchOracle_iff] at hw
    split_ifs at hw with hlen
    · exact hlen.le.trans (le_max_left _ _)
    · exact (hS w hw).trans (by omega)
  have hS'_back : ∀ w ∈ S', w.length ≤ m → w ∈ S := by
    intro w hw hwm
    have hlen : w.length ≠ n + 1 := by omega
    simpa [S', mem_patchOracle_iff, hlen] using hw
  have hS'_prom : SatisfiesForrelationPromise S' := by
    intro ℓ hℓ
    by_cases hEq : ℓ = n
    · subst hEq
      rw [oraclePairAt_patchOracle_eq]
      exact hx_prom
    · rw [oraclePairAt_patchOracle_ne S hEq]
      exact hprom ℓ hℓ
  refine ⟨m', S', by omega, hSS', hS'_len, hS'_back, hS'_prom, n, hn_23, fun B hB ↦ ?_⟩
  have hprog_eq : ∀ w : List Bool, w.length = W →
      OracleComp.interpret (m := Id) (languageOracle B) (cand.prog n w) =
        OracleComp.interpret (m := Id) (languageOracle S') (cand.prog n w) := by
    intro w hw
    let v : BitString W := fun i ↦ w[i.1]'(by omega)
    have hofFn : List.ofFn v = w := by
      apply List.ext_getElem
      · simp [hw]
      · intro i h1 h2
        simp [v]
    refine (interpret_languageOracle_congr (cand.prog n w) fun q hq ↦ ?_).1
    apply hB q.2
    rw [← hofFn] at hq
    have hmem : q.2.length ∈ (OracleComp.queriesWith (languageOracle S')
        (cand.prog n (List.ofFn v))).map (fun q ↦ q.2.length) :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    have hle_sum := List.le_sum_of_mem hmem
    have hle_sup : ((OracleComp.queriesWith (languageOracle S')
        (cand.prog n (List.ofFn v))).map (fun q ↦ q.2.length)).sum ≤
        Finset.univ.sup fun u : BitString W ↦
          ((OracleComp.queriesWith (languageOracle S') (cand.prog n (List.ofFn u))).map
            fun q ↦ q.2.length).sum :=
      Finset.le_sup (f := fun u : BitString W ↦
        ((OracleComp.queriesWith (languageOracle S') (cand.prog n (List.ofFn u))).map
          fun q ↦ q.2.length).sum) (Finset.mem_univ v)
    exact hle_sum.trans (hle_sup.trans (le_max_right _ _))
  have halt_eq :
      Alternation true (cand.witnessLens n) (fun w ↦
        OracleComp.interpret (m := Id) (languageOracle B) (cand.prog n w) = true) ↔
      Alternation true (cand.witnessLens n) (fun w ↦
        OracleComp.interpret (m := Id) (languageOracle S') (cand.prog n w) = true) :=
    alternation_congr_len true (cand.witnessLens n) _ _ fun w hw ↦ by rw [hprog_eq w hw]
  have hpair_eq : oraclePairAt B n =
      (fun y ↦ xStar (Fin.cons false y), fun y ↦ xStar (Fin.cons true y)) := by
    rw [← oraclePairAt_patchOracle_eq S n xStar]
    ext y
    · simp only [oraclePairAt_fst]
      exact decide_eq_decide.mpr (hB _ (by simp; omega))
    · simp only [oraclePairAt_snd]
      exact decide_eq_decide.mpr (hB _ (by simp; omega))
  rw [halt_eq, replicate_mem_forrelationLanguage_iff B hn_23, hpair_eq]
  exact hx_bad

/-- **Theorem `Theorem:OracleSeparation` (explicit witness form)** (`iqpmain3.tex:200-202`):
there exists an oracle `O` satisfying the 2-Forrelation promise such that
`forrelationLanguage O ∈ BPPWithIQPOracle O encBits` and
`forrelationLanguage O ∉ PHWithOracle O encBits`. -/
theorem theorem_oracle_separation_explicit :
    ∃ O : Set (List Bool),
      SatisfiesForrelationPromise O ∧
      forrelationLanguage O ∈ BPPWithIQPOracle O encBits ∧
      forrelationLanguage O ∉ PHWithOracle O encBits := by
  classical
  have : Countable (Polynomial ℕ) := countable_natPoly
  rcases isEmpty_or_nonempty PHCandidate with hempty | hne
  · refine ⟨∅, satisfiesForrelationPromise_empty,
      forrelationLanguage_empty_mem_BPPIQP, fun hPH ↦ ?_⟩
    obtain ⟨_, ps, V, -, ⟨program, hcert, -⟩, -⟩ := Set.mem_iUnion.mp hPH
    obtain ⟨k_tapes, m_ctrl, machine, c, d, -⟩ := hcert.exists_fin_run_pure_false
    exact hempty.false ⟨k_tapes, m_ctrl, ps, machine, c, d⟩
  obtain ⟨e, he⟩ := exists_surjective_nat PHCandidate
  let Data := {p : Set (List Bool) × ℕ //
    (∀ w ∈ p.1, w.length ≤ p.2) ∧ SatisfiesForrelationPromise p.1}
  have hstep (k : ℕ) (p : Data) := phStage (e k) p.1.1 p.1.2 p.2.1 p.2.2
  let seq : ℕ → Data := Nat.rec ⟨(∅, 23), ⟨by simp, satisfiesForrelationPromise_empty⟩⟩ fun k p ↦
    ⟨((hstep k p).choose_spec.choose, (hstep k p).choose),
      ⟨(hstep k p).choose_spec.choose_spec.2.2.1,
       (hstep k p).choose_spec.choose_spec.2.2.2.2.1⟩⟩
  have hmono (k : ℕ) : (seq k).1.2 < (seq (k + 1)).1.2 ∧ (seq k).1.1 ⊆ (seq (k + 1)).1.1 ∧
      ∀ w ∈ (seq (k + 1)).1.1, w.length ≤ (seq k).1.2 → w ∈ (seq k).1.1 := by
    obtain ⟨h₁, h₂, -, h₄, -⟩ := (hstep k (seq k)).choose_spec.choose_spec
    exact ⟨h₁, h₂, h₄⟩
  have hbound_mono : StrictMono fun k ↦ (seq k).1.2 :=
    strictMono_nat_of_lt_succ fun k ↦ (hmono k).1
  have hsub_mono : Monotone fun k ↦ (seq k).1.1 :=
    monotone_nat_of_le_succ fun k ↦ (hmono k).2.1
  have hstable (k j : ℕ) (hkj : k ≤ j) (w : List Bool) (hw : w.length ≤ (seq k).1.2) :
      w ∈ (seq j).1.1 ↔ w ∈ (seq k).1.1 := by
    induction j, hkj using Nat.le_induction with
    | base => exact Iff.rfl
    | succ j hkj ih =>
      exact ⟨fun h ↦ ih.mp ((hmono j).2.2 w h (hw.trans (hbound_mono.monotone hkj))),
        fun h ↦ (hmono j).2.1 (ih.mpr h)⟩
  let O : Set (List Bool) := ⋃ k, (seq k).1.1
  have hagree_O (k : ℕ) (w : List Bool) (hw : w.length ≤ (seq k).1.2) :
      w ∈ O ↔ w ∈ (seq k).1.1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_iUnion.mpr ⟨k, h⟩⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact (le_total j k).elim (fun hjk ↦ hsub_mono hjk hj)
      (fun hkj ↦ (hstable k j hkj w hw).mp hj)
  have hO_prom : SatisfiesForrelationPromise O := by
    intro n hn
    have hle : n + 1 ≤ (seq (n + 1)).1.2 := hbound_mono.id_le (n + 1)
    have hpair : oraclePairAt O n = oraclePairAt (seq (n + 1)).1.1 n := by
      ext y
      · simp only [oraclePairAt_fst]
        exact decide_eq_decide.mpr (hagree_O (n + 1) _ (by simpa using hle))
      · simp only [oraclePairAt_snd]
        exact decide_eq_decide.mpr (hagree_O (n + 1) _ (by simpa using hle))
    rw [hpair]
    exact (seq (n + 1)).2.2 n hn
  refine ⟨O, hO_prom, forrelationLanguage_mem_BPPWithIQPOracle hO_prom, fun hPH ↦ ?_⟩
  obtain ⟨_, ps, V, -, ⟨program, hcert, hprog⟩, hV_alt⟩ := Set.mem_iUnion.mp hPH
  obtain ⟨k_tapes, m_ctrl, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let cand : PHCandidate := ⟨k_tapes, m_ctrl, ps, machine, c, d⟩
  obtain ⟨k, hk⟩ := he cand
  obtain ⟨-, -, -, -, -, n, -, hdefeat⟩ := (hstep k (seq k)).choose_spec.choose_spec
  have hbad := hdefeat O fun w hw ↦ hagree_O (k + 1) w hw
  rw [hk] at hbad
  apply hbad
  have hV_n := hV_alt (List.replicate n true)
  simp only [encBits, Function.Embedding.refl_apply, List.length_replicate] at hV_n
  rw [hV_n]
  refine alternation_congr_len true (cand.witnessLens n) _ _ fun w hw ↦ ?_
  have hrun_w := hrun (List.replicate n true, w) (languageOracle O)
  have hlen_pair : (encPair encBits encBits (List.replicate n true, w)).length =
      2 * n + 1 + (cand.witnessLens n).sum := by
    rw [length_encPair]
    simp [encBits, hw]
  simp only [PHCandidate.prog, PHCandidate.clock, OracleComp.interpret_map, cand]
  rw [← hlen_pair, hrun_w, hprog]
  change decide (encBool (V (List.replicate n true, w)) = encBool true) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun h ↦ encBool.injective h, fun h ↦ by rw [h]⟩

/-- **Theorem `Theorem:OracleSeparation`** (`iqpmain3.tex:200-202`): there exists an oracle
`O : Set (List Bool)` relative to which `(BPP^IQP)^O ⊄ PH^O`. -/
theorem theorem_oracle_separation :
    ∃ O : Set (List Bool), ¬ (BPPWithIQPOracle O encBits ⊆ PHWithOracle O encBits) := by
  obtain ⟨O, -, hBPP, hnotPH⟩ := theorem_oracle_separation_explicit
  exact ⟨O, fun hsub ↦ hnotPH (hsub hBPP)⟩

private lemma expectRazTal_mul_const {n : ℕ} (c : ℝ) (p : (BitString (n + 1) → Bool) → ℝ) :
    expectRazTal n (fun x ↦ c * p x) = c * expectRazTal n p := by
  rw [expectRazTal_eq_sum, expectRazTal_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma expectUniform_const {n : ℕ} (c : ℝ) :
    expectUniform n (fun _ ↦ c) = c := by
  rw [expectUniform_eq_fourierCoeff]
  rw [fourierCoeff_empty, Finset.expect_const Finset.univ_nonempty]

private lemma expectUniform_add {n : ℕ} (p q : (BitString (n + 1) → Bool) → ℝ) :
    expectUniform n (fun x ↦ p x + q x) = expectUniform n p + expectUniform n q := by
  rw [expectUniform_eq_fourierCoeff, expectUniform_eq_fourierCoeff, expectUniform_eq_fourierCoeff]
  rw [fourierCoeff_empty, fourierCoeff_empty, fourierCoeff_empty, Finset.expect_add_distrib]

/-- **Introduction Theorem (Raz–Tal distinguishing advantage)** (`introduction3d.tex:315-327`):
the two-query non-adaptive IQP computation `forrelationTwoQueryComp` distinguishes the Raz–Tal
distribution `D_n` from the uniform distribution `U_n` with `1 / poly(n)` advantage
`≥ 1 / (18432 n²)` for all `n ≥ 23` (with `𝔼_{D_n}[P_acc] ≥ 1/2 + 1/(9216 n²)` and
`𝔼_{U_n}[P_acc] ≤ 1/2 + 2⁻ⁿ / 4` for all `n ≥ 1`). -/
theorem theorem_iqp_razTal_distinguishing {n : ℕ} (hn : 1 ≤ n) :
    let accProb : (BitString (n + 1) → Bool) → ℝ := fun x ↦
      ((ProbOracleComp.runWith (iqpOracle (patchOracle ∅ n x)) (forrelationTwoQueryComp n) ()).map
        Prod.fst true).toReal
    1 / 2 + (9216 * (n : ℝ) ^ 2)⁻¹ ≤ expectRazTal n accProb ∧
    expectUniform n accProb ≤ 1 / 2 + (4 : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹ ∧
    (23 ≤ n → (18432 * (n : ℝ) ^ 2)⁻¹ ≤ expectRazTal n accProb - expectUniform n accProb) := by
  intro accProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hacc_eq : ∀ x : BitString (n + 1) → Bool,
      accProb x =
        if Odd n then
          1 / 2 + (1 / 4 : ℝ) *
            forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2
        else
          1 / 2 + (1 / 8 : ℝ) *
            forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 := by
    intro x
    dsimp only [accProb]
    rw [theorem_absolute_forrelation, oraclePairAt_patchOracle_eq]
  have hD : 1 / 2 + (9216 * (n : ℝ) ^ 2)⁻¹ ≤ expectRazTal n accProb := by
    have hpt : ∀ x : BitString (n + 1) → Bool,
        1 / 2 + (1 / 8 : ℝ) *
            forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 ≤
          accProb x := by
      intro x
      rw [hacc_eq x]
      have hnn : 0 ≤ forrelation (fun y ↦ x (Fin.cons false y))
          (fun y ↦ x (Fin.cons true y)) ^ 2 := sq_nonneg _
      split_ifs <;> linarith
    have hmono := expectRazTal_mono hpt
    rw [expectRazTal_add, expectRazTal_const, expectRazTal_mul_const] at hmono
    have hjm := proposition_JM_razTal hn
    have hconst : (9216 * (n : ℝ) ^ 2)⁻¹ = (1 / 8 : ℝ) * (1152 * (n : ℝ) ^ 2)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    linarith
  have hU : expectUniform n accProb ≤ 1 / 2 + (4 : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
    have hpt : ∀ x : BitString (n + 1) → Bool,
        accProb x ≤ 1 / 2 + (1 / 4 : ℝ) *
            forrelation (fun y ↦ x (Fin.cons false y)) (fun y ↦ x (Fin.cons true y)) ^ 2 := by
      intro x
      rw [hacc_eq x]
      have hnn : 0 ≤ forrelation (fun y ↦ x (Fin.cons false y))
          (fun y ↦ x (Fin.cons true y)) ^ 2 := sq_nonneg _
      split_ifs <;> linarith
    have hmono := expectUniform_mono hpt
    rw [expectUniform_add, expectUniform_const, expectUniform_mul_const,
      proposition_JM_uniform] at hmono
    linarith
  refine ⟨hD, hU, fun hn23 ↦ ?_⟩
  have hcf := forrelation_const_false_sq_le hn23
  rw [forrelation_const_false_sq] at hcf
  have hconst : (18432 * (n : ℝ) ^ 2)⁻¹ + (4 : ℝ)⁻¹ * (9216 * (n : ℝ) ^ 2)⁻¹ ≤
      (9216 * (n : ℝ) ^ 2)⁻¹ := by
    have hpos : (0 : ℝ) < (9216 * (n : ℝ) ^ 2)⁻¹ := by positivity
    have h2 : (18432 * (n : ℝ) ^ 2)⁻¹ = (1 / 2 : ℝ) * (9216 * (n : ℝ) ^ 2)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    linarith
  linarith

end Papers.arxiv_2604_15248
