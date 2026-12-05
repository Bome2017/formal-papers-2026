module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahzad Ahmad, Stefan Rass, Zahra Seyedi,
   "Plausible Deniability in Fully Homomorphic Computation", arXiv:2605.01985v1,
   https://arxiv.org/abs/2605.01985v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2605_01985.Privacy

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Image-Instantiation Refutations & Bayesian Analysis (`arXiv:2605.01985`, §6.1 & App. A.1)

Contains unconditional standard-Lean-axioms refutations and exact closed-form analyses for
Section 6.1 and Appendix A.1 of Ahmad, Rass, and Seyedi, *"Plausible Deniability in Fully
Homomorphic Computation"* (`arXiv:2605.01985`):

- **Refutation of Corollary 1 (`cor:image-privacy`, `main.tex:517-533`)**:
  - `imagePrivacy_not_negligible`: on `imageDCM h 1` (`n = 3h`), `L = 1, ℓ = 1`, deterministic
    secret bit `true`, and fair-coin noise `Ber(1/2)`, `firstMatchingPosAdversary` achieves
    exact privacy advantage `(1 - 2^{-(3h-1)}) / (3h) ≥ 1 / (6h)`, which is **not** negligible.
  - `imagePrivacy_refutes_factorial_bound`: for every constant `C : ℝ`, there exists `h ≥ 1`
    where the achieved privacy advantage strictly exceeds `C / (n - 1)!`, refuting the claimed
    `L · Θ(1 / (n - 1)!)` bound.
- **Counterexample to Literal Theorem 1 Without Factor `ℓ` (`main.tex:507, 789`)**:
  - `twoPos_firstMatchingPos_winProb` and `thm_privacy_without_ell_counterexample`: on
    `imageDCM 2 1` (`n = 6`), every single-position adversary has advantage `≤ 31 / 192`, yet
    for `L = 1, ℓ = 2` with inputs `(true, true)`, `firstMatchingPosAdversary` achieves
    advantage `49 / 240 > 1 · (31 / 192)`.
- **Exact Appendix A.1 Bayesian Permutation Model (`main.tex:792-796`)**:
  - `bayesian_perm_zero_prob`: `Pr[σ 0 = 0] = 1 / n` (not `1 / (n - 1)!`).
  - `bayesian_posterior_M0_exact`: `Pr[S = true | M 0 = true] = p + (1 - p) / n`, so
    `|Pr[S = true | M 0 = true] - p| = (1 - p) / n`.
  - `bayesian_posterior_full_vector`: `Pr[S = true | M = m] = wt(m) / n`.
  - `bayesian_paper_formula_refuted`: at `n = 2, p = 1/2`, the paper's claimed advantage
    `(1 - p²) / (p · (n - 1)!)` evaluates to `3 / 2 > 1` (and posterior `2 > 1`), while the
    true advantage `(1 - p) / n` is not negligible for any `p ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2605_01985

open scoped NNReal ENNReal

/-! ## Refutation of Corollary 1 (`cor:image-privacy`, `main.tex:517-529`) -/

/-- Lower bound: for all `n ≥ 2`, `(1 - 2^{-(n-1)}) / n ≥ 1 / (2 * n)`. -/
theorem singlePos_advantage_ge_inv_two_mul {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (2 * (n : ℝ)) ≤ (1 - (2 : ℝ)⁻¹ ^ (n - 1)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (1 / 2 : ℝ) := by
    calc
      (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  rw [div_le_div_iff₀ (by positivity) hn_pos]
  nlinarith

/-- Nonnegative-real sequence of exact single-position privacy advantages on `imageDCM h 1`
(with `n = 3h` LSB positions) for `L = 1, ℓ = 1`, deterministic secret bit `true`, and
fair-coin noise `Ber(1/2)`. -/
@[expose] noncomputable def imageSinglePosAdvSeq (h : ℕ) : ℝ≥0 :=
  if hh : 0 < h then
    let hpos : 0 < Fintype.card (ImagePos h 1) := by rw [imagePos_card]; omega
    let hcap : 1 * 1 ≤ Fintype.card (ImagePos h 1) := by omega
    Real.toNNReal (privacyAdvantage (imageDCM h 1)
      (Cslib.Probability.PMF.coin halfUnitInterval) hcap (fun _ _ ↦ 0#8)
      (fun _ _ _ ↦ true) [] (firstMatchingPosAdversary (imageDCM h 1) hpos true))
  else 0

/-- **Refutation of Corollary 1 (`cor:image-privacy`, `main.tex:517-529`)**:
On `imageDCM h 1` (`n = 3h`), `L = 1, ℓ = 1`, deterministic secret bit `true`, and `Ber(1/2)`
noise, the achieved privacy advantage is **not** negligible (`¬ HasComputationalPrivacy`). -/
theorem imagePrivacy_not_negligible :
    ¬ HasComputationalPrivacy imageSinglePosAdvSeq := by
  rw [hasComputationalPrivacy_iff, Cslib.Crypto.negligible_iff]
  push Not
  refine ⟨1, ⟨1 / 12, by norm_num⟩,
    by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 12),
    fun m ↦ ⟨max m 1, le_max_left m 1, ?_⟩⟩
  let h := max m 1
  have hh : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  have hcard : Fintype.card (ImagePos h 1) = 3 * h := by rw [imagePos_card]; ring
  have hge2 : 2 ≤ Fintype.card (ImagePos h 1) := by omega
  have hpos : 0 < Fintype.card (ImagePos h 1) := by omega
  have hcap : 1 * 1 ≤ Fintype.card (ImagePos h 1) := by omega
  have hexact := singlePos_firstMatchingPos_exact (imageDCM h 1) hpos (fun _ _ ↦ 0#8) true
  have hge := singlePos_advantage_ge_inv_two_mul hge2
  rw [← hexact] at hge
  have hadv_ge : (1 : ℝ) / (6 * (h : ℝ)) ≤
      privacyAdvantage (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval)
        hcap (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) []
        (firstMatchingPosAdversary (imageDCM h 1) hpos true) := by
    have hcast : (2 * (Fintype.card (ImagePos h 1) : ℝ)) = 6 * (h : ℝ) := by
      rw [hcard]; push_cast; ring
    rwa [hcast] at hge
  have hreal : (1 / 12 : ℝ) ≤ ((h : ℝ≥0) ^ 1 * imageSinglePosAdvSeq h : ℝ) := by
    simp only [imageSinglePosAdvSeq, hh, ↓reduceDIte, pow_one, NNReal.coe_natCast]
    have hnonneg : (0 : ℝ) ≤ privacyAdvantage (imageDCM h 1)
        (Cslib.Probability.PMF.coin halfUnitInterval)
        hcap (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) []
        (firstMatchingPosAdversary (imageDCM h 1) hpos true) :=
      le_trans (by positivity) hadv_ge
    rw [Real.coe_toNNReal _ hnonneg]
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hmul : (h : ℝ) * ((1 : ℝ) / (6 * (h : ℝ))) = 1 / 6 := by
      field_simp [ne_of_gt hh_pos]
    have hstep := mul_le_mul_of_nonneg_left hadv_ge (le_of_lt hh_pos)
    linarith
  exact_mod_cast hreal

/-- **Refutation of Corollary 1 (`cor:image-privacy`, `main.tex:517-529`) — Refutation of
`Θ(1 / (n - 1)!)` Bound**:
For every constant `C : ℝ`, there exists an image height `h ≥ 1` (`n = 3h` LSB positions in
`imageDCM h 1`) such that the achieved privacy advantage strictly exceeds `C / (n - 1)!`,
refuting `Adv_priv(n, L, ℓ) ≤ L · Θ(1 / (n - 1)!)`. -/
theorem imagePrivacy_refutes_factorial_bound (C : ℝ) :
    ∃ h : ℕ, ∃ hh : 0 < h,
      let hpos : 0 < Fintype.card (ImagePos h 1) := by rw [imagePos_card]; omega
      let hcap : 1 * 1 ≤ Fintype.card (ImagePos h 1) := by omega
      C / ((Fintype.card (ImagePos h 1) - 1).factorial : ℝ) <
        privacyAdvantage (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval)
          hcap (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) []
          (firstMatchingPosAdversary (imageDCM h 1) hpos true) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
  let h : ℕ := max k 2
  have hh : 0 < h := by omega
  refine ⟨h, hh, ?_⟩
  intro hpos hcap
  let n := Fintype.card (ImagePos h 1)
  have hcard : n = 3 * h := by dsimp [n]; rw [imagePos_card]; ring
  have hge2 : 2 ≤ n := by omega
  rw [singlePos_firstMatchingPos_exact (imageDCM h 1) hpos (fun _ _ ↦ 0#8) true]
  have hlb := singlePos_advantage_ge_inv_two_mul hge2
  refine lt_of_lt_of_le ?_ hlb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_lt_div_iff₀ hfac_pos (by positivity)]
  have hfac_ge : 2 * n * k ≤ (n - 1).factorial := by
    have hstep1 : (n - 1) * (n - 2) * 6 ≤ (n - 1).factorial := by
      have hsub : n - 1 = (n - 3) + 2 := by omega
      have hsub2 : n - 2 = (n - 3) + 1 := by omega
      have hge3 : 3 ≤ n - 3 := by omega
      have hfac3 : 6 ≤ (n - 3).factorial := by
        calc
          6 = Nat.factorial 3 := by decide
          _ ≤ (n - 3).factorial := Nat.factorial_le hge3
      have hmul : (n - 1).factorial = (n - 1) * (n - 2) * (n - 3).factorial := by
        rw [hsub, Nat.factorial_succ, Nat.factorial_succ, ← hsub, ← hsub2]
        ring
      rw [hmul]
      exact Nat.mul_le_mul_left _ hfac3
    have hkn : k ≤ n - 2 := by omega
    have h6 : 2 * n ≤ 6 * (n - 1) := by omega
    calc
      2 * n * k ≤ (6 * (n - 1)) * (n - 2) := Nat.mul_le_mul h6 hkn
      _ = (n - 1) * (n - 2) * 6 := by ring
      _ ≤ (n - 1).factorial := hstep1
  have hC_lt : C < (k : ℝ) := lt_of_le_of_lt (le_max_left C 0) hk
  have hcast : (2 * (n : ℝ)) * (k : ℝ) ≤ ((n - 1).factorial : ℝ) := by
    exact_mod_cast hfac_ge
  nlinarith

/-! ## Counterexample to Literal Theorem 1 Without Factor `ℓ` (`main.tex:507, 789`) -/

/-- Exact win probability of `firstMatchingPosAdversary M hpos true` for `L = 1, ℓ = 2`,
deterministic inputs `(true, true)`, and fair-coin noise `Ber(1/2)` on any medium with
`n = |P| ≥ 2`. -/
theorem twoPos_firstMatchingPos_winProb {D P : Type*} {κ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ)
    (hge2 : 2 ≤ Fintype.card P)
    (covers : Fin 1 → D) :
    let hpos : 0 < Fintype.card P := by omega
    let hcap : 1 * 2 ≤ Fintype.card P := by omega
    privacyWinProb M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ true) [] (firstMatchingPosAdversary M hpos true) =
      (2 * ((Fintype.card P : ℝ) * (2 : ℝ) ^ (Fintype.card P - 1) -
        (2 : ℝ) ^ Fintype.card P + 1)) /
        ((Fintype.card P : ℝ) * ((Fintype.card P : ℝ) - 1) *
          (2 : ℝ) ^ (Fintype.card P - 2)) := by
  intro hpos hcap
  classical
  have _ : Nonempty P := Fintype.card_pos_iff.mp hpos
  have _ : Nonempty (OrderedLocations P 1 2) := nonempty_orderedLocations hcap
  let DistPair := {pq : P × P // pq.1 ≠ pq.2}
  let locEquiv : OrderedLocations P 1 2 ≃ DistPair :=
    { toFun := fun loc ↦ ⟨(loc (0, 0), loc (0, 1)), fun h ↦ by
        have := (Prod.mk.inj (loc.injective h)).2
        exact Fin.zero_ne_one this⟩
      invFun := fun pq ↦
        ⟨fun x ↦ if x.2 = 0 then pq.1.1 else pq.1.2, fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by
          apply Prod.ext (Subsingleton.elim a1 b1)
          fin_cases a2 <;> fin_cases b2
          · rfl
          · change pq.1.1 = pq.1.2 at h; exact absurd h pq.2
          · change pq.1.2 = pq.1.1 at h; exact absurd h.symm pq.2
          · rfl⟩
      left_inv := fun loc ↦ by
        ext ⟨j, i⟩
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> rfl }
  have hcard_loc :
      Fintype.card (OrderedLocations P 1 2) = Fintype.card P * (Fintype.card P - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      one_mul, Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  let mkView : (P → Bool) → (Fin 1 → D) × (Fin 1 → D) := fun bits ↦
    let m' : Fin 1 → D := fun w ↦ writeBitMap M (covers w) bits
    (m', m')
  let A := firstMatchingPosAdversary M hpos true
  let regEquiv : (Fin 1 → P → Bool) ≃ (P → Bool) :=
    { toFun := fun f ↦ f 0
      invFun := fun g _ ↦ g
      left_inv := fun f ↦ by funext w; rw [Subsingleton.elim w 0]
      right_inv := fun _ ↦ rfl }
  have hwin_sum :
      privacyWinProb M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
          (fun _ _ _ ↦ true) [] A =
        (1 / ((Fintype.card P * (Fintype.card P - 1) : ℕ) : ℝ)) *
          (2 : ℝ)⁻¹ ^ (Fintype.card P - 2) *
          ∑ bits : P → Bool,
            ∑ pq : DistPair,
              if bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
                (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)
              then (1 : ℝ) else 0 := by
    rw [privacyWinProb_eq_bind_toReal, Cslib.Probability.PMF.bind_apply_toReal,
      ← Equiv.sum_comp locEquiv.symm]
    have hloc_prob : ∀ pq : DistPair,
        (locGenPMF P 1 2 hcap (locEquiv.symm pq)).toReal =
          1 / ((Fintype.card P * (Fintype.card P - 1) : ℕ) : ℝ) := by
      intro pq
      rw [locGenPMF_apply, hcard_loc, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    have hper_pq :
        ∀ pq : DistPair,
          ((Cslib.Probability.PMF.pi fun _ : Fin 1 ↦
              Cslib.Probability.PMF.pi fun _ : P ↦
                Cslib.Probability.PMF.coin halfUnitInterval).bind fun noise ↦
            let m' : Fin 1 → D := fun w ↦
              writeBitMap M (covers w)
                (embedBitsHybrid (1 * 2) (locEquiv.symm pq) (fun _ _ ↦ true) (noise w))
            let m'' : Fin 1 → D := applyCircuitUniform M [] m'
            (A (m', m'')).map fun pStar ↦
              decide (pStar ∈ allSecretPos (locEquiv.symm pq))) true =
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (Fintype.card P - 2)) *
            ∑ bits : P → Bool,
              if bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
                (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)
              then (1 : ℝ≥0∞) else 0 := by
      intro pq
      rw [PMF.bind_apply, tsum_fintype, ← Equiv.sum_comp regEquiv.symm]
      let emb : (P → Bool) → (P → Bool) := fun noise ↦
        Function.update (Function.update noise pq.1.1 true) pq.1.2 true
      have hemb_eq : ∀ (noise : P → Bool) (w : Fin 1),
          embedBitsHybrid (1 * 2) (locEquiv.symm pq) (fun _ _ ↦ true) (regEquiv.symm noise w) =
            emb noise := by
        intro noise w
        rw [embedBitsHybrid_full]
        funext q
        by_cases hq2 : q = pq.1.2
        · subst hq2
          simp only [emb, Function.update_self]
          exact embedBits_loc (locEquiv.symm pq) (fun _ _ ↦ true) noise 0 1
        · by_cases hq1 : q = pq.1.1
          · subst hq1
            simp only [emb, Function.update_of_ne hq2, Function.update_self]
            exact embedBits_loc (locEquiv.symm pq) (fun _ _ ↦ true) noise 0 0
          · simp only [emb, Function.update_of_ne hq2, Function.update_of_ne hq1]
            have hnot : q ∉ allSecretPos (locEquiv.symm pq) := by
              rw [mem_allSecretPos_iff]
              rintro ⟨⟨_, i⟩, hi⟩
              fin_cases i
              · exact hq1 hi.symm
              · exact hq2 hi.symm
            exact embedBits_of_notMem (locEquiv.symm pq) (fun _ _ ↦ true) noise hnot
      have hnoise_p : ∀ noise : P → Bool,
          (Cslib.Probability.PMF.pi fun _ : Fin 1 ↦
              Cslib.Probability.PMF.pi fun _ : P ↦
                Cslib.Probability.PMF.coin halfUnitInterval) (regEquiv.symm noise) =
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ Fintype.card P) := by
        intro noise
        simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one, regEquiv,
          Equiv.coe_fn_symm_mk]
        simp only [coin_halfUnitInterval, Finset.prod_const, Finset.card_univ, one_div]
        exact (ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) _).symm
      have hterm :
          ∀ noise : P → Bool,
            ((A (fun w ↦ writeBitMap M (covers w)
                  (embedBitsHybrid (1 * 2) (locEquiv.symm pq) (fun _ _ ↦ true)
                    (regEquiv.symm noise w)),
                applyCircuitUniform M [] fun w ↦ writeBitMap M (covers w)
                  (embedBitsHybrid (1 * 2) (locEquiv.symm pq) (fun _ _ ↦ true)
                    (regEquiv.symm noise w)))).map fun pStar ↦
                  decide (pStar ∈ allSecretPos (locEquiv.symm pq))) true =
              if A (mkView (emb noise)) pq.1.1 = 1 ∨ A (mkView (emb noise)) pq.1.2 = 1
              then 1 else 0 := by
        intro noise
        have hview :
            (fun w ↦ writeBitMap M (covers w)
                (embedBitsHybrid (1 * 2) (locEquiv.symm pq) (fun _ _ ↦ true)
                  (regEquiv.symm noise w)),
              applyCircuitUniform M [] fun w ↦ writeBitMap M (covers w)
                (embedBitsHybrid (1 * 2) (locEquiv.symm pq) (fun _ _ ↦ true)
                  (regEquiv.symm noise w))) = mkView (emb noise) := by
          simp only [applyCircuitUniform_nil, hemb_eq, mkView]
        rw [hview]
        have hex : ∃ p : P, M.read ((mkView (emb noise)).1 0) p = true :=
          ⟨pq.1.2, by simp only [mkView, read_writeBitMap, emb, Function.update_self]⟩
        obtain ⟨p₀, _, hA_pure⟩ :=
          firstMatchingPosAdversary_eq_pure_of_exists M hpos true (mkView (emb noise)) hex
        change A (mkView (emb noise)) = PMF.pure p₀ at hA_pure
        rw [hA_pure, PMF.pure_map, PMF.pure_apply]
        have hmem_iff : p₀ ∈ allSecretPos (locEquiv.symm pq) ↔ p₀ = pq.1.1 ∨ p₀ = pq.1.2 := by
          rw [mem_allSecretPos_iff]
          constructor
          · rintro ⟨⟨_, i⟩, hi⟩
            fin_cases i
            · left; exact hi.symm
            · right; exact hi.symm
          · rintro (hp0 | hp0)
            · exact ⟨(0, 0), hp0.symm⟩
            · exact ⟨(0, 1), hp0.symm⟩
        have hor_iff : (PMF.pure p₀ pq.1.1 = 1 ∨ PMF.pure p₀ pq.1.2 = 1) ↔
            (p₀ = pq.1.1 ∨ p₀ = pq.1.2) := by
          simp only [PMF.pure_apply]
          constructor
          · rintro (h1 | h2)
            · left
              by_contra hne
              have hne' : pq.1.1 ≠ p₀ := Ne.symm hne
              simp only [hne', ↓reduceIte] at h1
              exact zero_ne_one h1
            · right
              by_contra hne
              have hne' : pq.1.2 ≠ p₀ := Ne.symm hne
              simp only [hne', ↓reduceIte] at h2
              exact zero_ne_one h2
          · rintro (hp0 | hp0)
            · left; simp only [hp0, ↓reduceIte]
            · right; simp only [hp0, ↓reduceIte]
        by_cases hmem : p₀ = pq.1.1 ∨ p₀ = pq.1.2
        · have h1 : p₀ ∈ allSecretPos (locEquiv.symm pq) := hmem_iff.mpr hmem
          have h2 : PMF.pure p₀ pq.1.1 = 1 ∨ PMF.pure p₀ pq.1.2 = 1 := hor_iff.mpr hmem
          simp only [h1, h2, decide_true, ↓reduceIte]
        · have h1 : p₀ ∉ allSecretPos (locEquiv.symm pq) := fun hc ↦ hmem (hmem_iff.mp hc)
          have h2 : ¬ (PMF.pure p₀ pq.1.1 = 1 ∨ PMF.pure p₀ pq.1.2 = 1) :=
            fun hc ↦ hmem (hor_iff.mp hc)
          simp only [h1, h2, decide_false, Bool.true_eq_false, ↓reduceIte]
      rw [Finset.sum_congr rfl fun noise _ ↦ by rw [hnoise_p noise, hterm noise]]
      rw [← Finset.sum_fiberwise_of_maps_to (g := emb) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun bits _ ↦ ?_
      by_cases hb : bits pq.1.1 = true ∧ bits pq.1.2 = true
      · have hfib_card :
            (Finset.univ.filter (fun noise : P → Bool ↦ emb noise = bits)).card = 4 := by
          let toPair : (P → Bool) → Bool × Bool := fun f ↦ (f pq.1.1, f pq.1.2)
          let fromPair : Bool × Bool → (P → Bool) := fun ab ↦
            Function.update (Function.update bits pq.1.1 ab.1) pq.1.2 ab.2
          have hbij :
              Finset.univ.filter (fun noise : P → Bool ↦ emb noise = bits) =
                Finset.univ.image fromPair := by
            ext noise
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hupd
              refine ⟨toPair noise, ?_⟩
              funext q
              by_cases hq2 : q = pq.1.2
              · subst hq2; simp only [fromPair, toPair, Function.update_self]
              · by_cases hq1 : q = pq.1.1
                · subst hq1
                  simp only [fromPair, toPair, Function.update_of_ne hq2, Function.update_self]
                · have := congrFun hupd q
                  simp only [fromPair, Function.update_of_ne hq2, Function.update_of_ne hq1]
                  simpa only [emb, Function.update_of_ne hq2, Function.update_of_ne hq1] using
                    this.symm
            · rintro ⟨⟨a, b⟩, rfl⟩
              funext q
              by_cases hq2 : q = pq.1.2
              · subst hq2; simp only [emb, Function.update_self, hb.2]
              · by_cases hq1 : q = pq.1.1
                · subst hq1
                  simp only [emb, Function.update_of_ne hq2, Function.update_self, hb.1]
                · simp only [emb, fromPair, Function.update_of_ne hq2, Function.update_of_ne hq1]
          have hinj : Function.Injective fromPair := by
            intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
            have h2 := congrFun h pq.1.2
            have h1 := congrFun h pq.1.1
            simp only [fromPair, Function.update_self, Function.update_of_ne pq.2] at h1 h2
            exact Prod.ext h1 h2
          rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_bool]
        have hconst_fib :
            ∀ noise ∈ Finset.univ.filter (fun noise : P → Bool ↦ emb noise = bits),
              ENNReal.ofReal ((2 : ℝ)⁻¹ ^ Fintype.card P) *
                  (if A (mkView (emb noise)) pq.1.1 = 1 ∨ A (mkView (emb noise)) pq.1.2 = 1
                  then (1 : ℝ≥0∞) else 0) =
                ENNReal.ofReal ((2 : ℝ)⁻¹ ^ Fintype.card P) *
                  (if A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1
                  then (1 : ℝ≥0∞) else 0) := by
          intro noise hmem
          rw [(Finset.mem_filter.mp hmem).2]
        rw [Finset.sum_congr rfl hconst_fib, Finset.sum_const, hfib_card, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hpow4 : (4 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ Fintype.card P) =
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (Fintype.card P - 2)) := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge2
          have hsub : Fintype.card P - 2 = m := by omega
          rw [hsub, hm, add_comm, pow_add]
          norm_num
          ring
        rw [← mul_assoc, hpow4]
        simp only [hb, true_and]
      · have hzero :
            ∀ noise ∈ Finset.univ.filter (fun noise : P → Bool ↦ emb noise = bits), False := by
          intro noise hmem
          have hupd := (Finset.mem_filter.mp hmem).2
          have h1 := congrFun hupd pq.1.1
          have h2 := congrFun hupd pq.1.2
          simp only [emb, Function.update_self, Function.update_of_ne pq.2] at h1 h2
          exact hb ⟨h1.symm, h2.symm⟩
        have hemp : Finset.univ.filter (fun noise : P → Bool ↦ emb noise = bits) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr hzero
        rw [hemp, Finset.sum_empty]
        have hneg : ¬ (bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
            (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)) := by
          rintro ⟨h1, h2, _⟩
          exact hb ⟨h1, h2⟩
        simp only [hneg, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun pq _ ↦ by
      rw [hloc_prob pq, hper_pq pq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]]
    have htoReal :
        ∀ pq : DistPair,
          (∑ bits : P → Bool,
            if bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
              (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)
            then (1 : ℝ≥0∞) else 0).toReal =
          ∑ bits : P → Bool,
            if bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
              (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)
            then (1 : ℝ) else 0 := by
      intro pq
      rw [ENNReal.toReal_sum (fun bits _ ↦ by split_ifs <;> simp)]
      refine Finset.sum_congr rfl fun bits _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun pq _ ↦ by rw [htoReal pq, ← mul_assoc]]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hcount_bits :
      ∀ bits : P → Bool,
        (∑ pq : DistPair,
            if bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
              (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)
            then (1 : ℝ) else 0) =
          if bits = (fun _ ↦ false) then 0 else (2 : ℝ) * ((hammingWeight bits : ℝ) - 1) := by
    intro bits
    by_cases hzero : bits = (fun _ ↦ false)
    · simp only [hzero, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [hzero, ↓reduceIte]
      have hex_bits : ∃ p : P, bits p = true := by
        by_contra hnone
        push Not at hnone
        apply hzero
        funext p
        cases hb : bits p <;> simp_all
      have hex_read : ∃ p : P, M.read ((mkView bits).1 0) p = true := by
        obtain ⟨p, hp⟩ := hex_bits
        exact ⟨p, by simp only [mkView, read_writeBitMap, hp]⟩
      obtain ⟨p₀, hspec, hA_pure⟩ :=
        firstMatchingPosAdversary_eq_pure_of_exists M hpos true (mkView bits) hex_read
      change A (mkView bits) = PMF.pure p₀ at hA_pure
      have hp₀ : bits p₀ = true := by
        rw [show M.read ((mkView bits).1 0) p₀ = bits p₀ from
          read_writeBitMap M (covers 0) bits p₀] at hspec
        exact hspec
      let T := Finset.univ.filter (fun q : P ↦ bits q = true ∧ q ≠ p₀)
      have hT_card : (T.card : ℝ) = (hammingWeight bits : ℝ) - 1 := by
        have hsub : T = (Finset.univ.filter (fun q : P ↦ bits q = true)).erase p₀ := by
          ext q
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
        have hp₀_mem : p₀ ∈ Finset.univ.filter (fun q : P ↦ bits q = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩
        have hpos_wt : 1 ≤ hammingWeight bits := by
          rw [hammingWeight_eq_card_filter]
          exact Finset.one_le_card.mpr ⟨p₀, hp₀_mem⟩
        rw [hsub, Finset.card_erase_of_mem hp₀_mem, ← hammingWeight_eq_card_filter,
          Nat.cast_sub hpos_wt, Nat.cast_one]
      let S₁ : Finset DistPair :=
        T.attach.image (fun q ↦ ⟨(p₀, q.1), Ne.symm (Finset.mem_filter.mp q.2).2.2⟩)
      let S₂ : Finset DistPair :=
        T.attach.image (fun q ↦ ⟨(q.1, p₀), (Finset.mem_filter.mp q.2).2.2⟩)
      have hS₁_card : S₁.card = T.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b h
          exact Subtype.ext (Prod.mk.inj (congrArg Subtype.val h)).2
      have hS₂_card : S₂.card = T.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b h
          exact Subtype.ext (Prod.mk.inj (congrArg Subtype.val h)).1
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro pq h1 h2
        simp only [S₁, S₂, Finset.mem_image, Finset.mem_attach, true_and] at h1 h2
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        have heq := congrArg (fun x : DistPair ↦ x.1.1) (ha.trans hb.symm)
        exact (Finset.mem_filter.mp b.2).2.2 heq.symm
      have hfilt_eq :
          Finset.univ.filter (fun pq : DistPair ↦
              bits pq.1.1 = true ∧ bits pq.1.2 = true ∧
                (A (mkView bits) pq.1.1 = 1 ∨ A (mkView bits) pq.1.2 = 1)) =
            S₁ ∪ S₂ := by
        ext pq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          S₁, S₂, Finset.mem_image, Finset.mem_attach, true_and, hA_pure, PMF.pure_apply]
        constructor
        · rintro ⟨h1, h2, h3 | h3⟩
          · have hp1 : pq.1.1 = p₀ := by
              by_contra hne
              simp only [hne, ↓reduceIte] at h3
              exact zero_ne_one h3
            left
            have hq_mem : pq.1.2 ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h2, fun h ↦ pq.2 (hp1.trans h.symm)⟩
            exact ⟨⟨pq.1.2, hq_mem⟩, Subtype.ext (Prod.ext hp1.symm rfl)⟩
          · have hp2 : pq.1.2 = p₀ := by
              by_contra hne
              simp only [hne, ↓reduceIte] at h3
              exact zero_ne_one h3
            right
            have hq_mem : pq.1.1 ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h1, fun h ↦ pq.2 (h.trans hp2.symm)⟩
            exact ⟨⟨pq.1.1, hq_mem⟩, Subtype.ext (Prod.ext rfl hp2.symm)⟩
        · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
          · have hq1 := (Finset.mem_filter.mp q.2).2.1
            have hval := congrArg Subtype.val hq
            have hfst : pq.1.1 = p₀ := (Prod.mk.inj hval).1.symm
            have hsnd : pq.1.2 = q.1 := (Prod.mk.inj hval).2.symm
            rw [hfst, hsnd]
            exact ⟨hp₀, hq1, Or.inl (by simp only [↓reduceIte])⟩
          · have hq1 := (Finset.mem_filter.mp q.2).2.1
            have hval := congrArg Subtype.val hq
            have hfst : pq.1.1 = q.1 := (Prod.mk.inj hval).1.symm
            have hsnd : pq.1.2 = p₀ := (Prod.mk.inj hval).2.symm
            rw [hfst, hsnd]
            exact ⟨hq1, hp₀, Or.inr (by simp only [↓reduceIte])⟩
      rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card, Nat.cast_add, hT_card]
      ring
  rw [hwin_sum, Finset.sum_congr rfl fun bits _ ↦ hcount_bits bits]
  have hsum_wt :
      (∑ bits : P → Bool, (hammingWeight bits : ℝ)) =
        (Fintype.card P : ℝ) * (2 : ℝ) ^ (Fintype.card P - 1) := by
    have hrewrite :
        ∑ bits : P → Bool, (hammingWeight bits : ℝ) =
          ∑ bits : P → Bool, ∑ p : P, if bits p = true then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun bits _ ↦ ?_
      rw [hammingWeight_eq_card_filter, Finset.sum_boole]
    rw [hrewrite, Finset.sum_comm]
    have hper_p :
        ∀ p : P, (∑ bits : P → Bool, if bits p = true then (1 : ℝ) else 0) =
          (2 : ℝ) ^ (Fintype.card P - 1) := by
      intro p
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let e : {bits : P → Bool // bits p = true} ≃ ({q : P // q ≠ p} → Bool) :=
        { toFun := fun f q ↦ f.1 q.1
          invFun := fun g ↦ ⟨fun q ↦ if hq : q = p then true else g ⟨q, hq⟩,
            by simp only [↓reduceDIte]⟩
          left_inv := fun ⟨f, hf⟩ ↦ by
            ext q; dsimp only; split_ifs with hq
            · subst hq; exact hf.symm
            · rfl
          right_inv := fun g ↦ by
            ext q; simp only [q.2, ↓reduceDIte] }
      have hcard_filt :
          (Finset.univ.filter (fun bits : P → Bool ↦ bits p = true)).card =
            2 ^ (Fintype.card P - 1) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hcard_filt, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl fun p _ ↦ hper_p p, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hsum_total :
      (∑ bits : P → Bool,
          if bits = (fun _ ↦ false) then (0 : ℝ) else (2 : ℝ) * ((hammingWeight bits : ℝ) - 1)) =
        2 * ((Fintype.card P : ℝ) * (2 : ℝ) ^ (Fintype.card P - 1) -
          (2 : ℝ) ^ Fintype.card P + 1) := by
    have hsplit :
        ∀ bits : P → Bool,
          (if bits = (fun _ ↦ false) then (0 : ℝ) else (2 : ℝ) * ((hammingWeight bits : ℝ) - 1)) =
            2 * (hammingWeight bits : ℝ) - (if bits = (fun _ ↦ false) then 0 else 2) := by
      intro bits
      by_cases hz : bits = (fun _ ↦ false)
      · subst hz
        have hwt0 : hammingWeight (fun _ : P ↦ false) = 0 := by
          rw [hammingWeight_eq_card_filter]
          simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
        simp only [↓reduceIte, hwt0, Nat.cast_zero, mul_zero, sub_self]
      · simp only [hz, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun bits _ ↦ hsplit bits, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_wt]
    have hsum2 :
        (∑ bits : P → Bool, if bits = (fun _ ↦ false) then (0 : ℝ) else (2 : ℝ)) =
          2 * ((2 : ℝ) ^ Fintype.card P - 1) := by
      rw [← Finset.sum_filter_not_add_sum_filter Finset.univ
        (fun bits : P → Bool ↦ bits = fun _ ↦ false)]
      have h1 : (∑ bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ bits = fun _ ↦ false),
          if bits = (fun _ ↦ false) then (0 : ℝ) else (2 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun bits hb ↦ ?_
        have heq := (Finset.mem_filter.mp hb).2
        simp only [heq, ↓reduceIte]
      have h2 : (∑ bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ ¬ bits = fun _ ↦ false),
          if bits = (fun _ ↦ false) then (0 : ℝ) else (2 : ℝ)) =
          ((Finset.univ.filter (fun bits : P → Bool ↦ bits ≠ fun _ ↦ false)).card : ℝ) * 2 := by
        have hcongr :
            (∑ bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ ¬ bits = fun _ ↦ false),
                if bits = (fun _ ↦ false) then (0 : ℝ) else (2 : ℝ)) =
              ∑ _bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ bits ≠ fun _ ↦ false),
                (2 : ℝ) := by
          refine Finset.sum_congr rfl fun bits hb ↦ ?_
          have hne := (Finset.mem_filter.mp hb).2
          simp only [hne, ↓reduceIte]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [h1, add_zero, h2]
      have hfilt :
          Finset.univ.filter (fun bits : P → Bool ↦ bits ≠ fun _ ↦ false) =
            Finset.univ.erase (fun _ ↦ false) := by
        ext bits
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool]
      have hge1 : 1 ≤ 2 ^ Fintype.card P := Nat.one_le_pow (Fintype.card P) 2 (by decide)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hsum2]
    ring
  rw [hsum_total]
  have hn_cast : ((Fintype.card P * (Fintype.card P - 1) : ℕ) : ℝ) =
      (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn_cast, inv_pow]
  have hn_ne : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (Fintype.card P : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hge2
    linarith
  field_simp [hn_ne, hn1_ne]

/-- **Counterexample to Literal Theorem 1 Without Factor `ℓ` (`main.tex:507, 789`)**:
On `imageDCM 2 1` (`n = 6` LSB positions), every adversary in the `L = 1, ℓ = 1` game has
advantage `≤ 31 / 192`, yet for `L = 1, ℓ = 2` with inputs `(true, true)`,
`firstMatchingPosAdversary` achieves advantage `49 / 240 > 1 * (31 / 192)`, refuting the
literal bound `Adv_priv(n, L, ℓ) ≤ L * ε(n)` when `ℓ = 2` is dropped. -/
theorem thm_privacy_without_ell_counterexample :
    let M := imageDCM 2 1
    let π := Cslib.Probability.PMF.coin halfUnitInterval
    let hcap1 : 1 * 1 ≤ Fintype.card (ImagePos 2 1) := by rw [imagePos_card]; norm_num
    let hcap2 : 1 * 2 ≤ Fintype.card (ImagePos 2 1) := by rw [imagePos_card]; norm_num
    (∀ (s : Bool) (A : (Fin 1 → RgbImage 2 1) × (Fin 1 → RgbImage 2 1) → PMF (ImagePos 2 1)),
      privacyAdvantage M π hcap1 (fun _ _ ↦ 0#8) (fun _ _ _ ↦ s) [] A ≤ 31 / 192) ∧
    (∃ A : (Fin 1 → RgbImage 2 1) × (Fin 1 → RgbImage 2 1) → PMF (ImagePos 2 1),
      privacyAdvantage M π hcap2 (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] A = 49 / 240 ∧
      (1 : ℝ) * (31 / 192 : ℝ) <
        privacyAdvantage M π hcap2 (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] A) := by
  intro M π hcap1 hcap2
  have hcard : Fintype.card (ImagePos 2 1) = 6 := by rw [imagePos_card]
  have hpos : 0 < Fintype.card (ImagePos 2 1) := by omega
  have hge2 : 2 ≤ Fintype.card (ImagePos 2 1) := by omega
  constructor
  · intro s A
    have hle := singlePos_privacyAdvantage_le M hpos (fun _ _ ↦ 0#8) s A
    exact le_trans hle (by rw [hcard]; norm_num)
  · refine ⟨firstMatchingPosAdversary M hpos true, ?_, ?_⟩
    · rw [privacyAdvantage_eq_sub, twoPos_firstMatchingPos_winProb M hge2 (fun _ _ ↦ 0#8), hcard]
      norm_num
    · rw [privacyAdvantage_eq_sub, twoPos_firstMatchingPos_winProb M hge2 (fun _ _ ↦ 0#8), hcard]
      norm_num

/-! ## Exact Appendix A.1 Bayesian Permutation Model & Refutation (`main.tex:521, 792-796`) -/

/-- Exact Bayesian single-position hiding experiment of Appendix A.1 (`main.tex:792-796`):
samples a uniformly random permutation `perm : Equiv.Perm (Fin n)` and `n` i.i.d. `Ber(p)` bits
`bits : Fin n → Bool` (secret bit `S := bits 0`, observed permuted vector
`M i := bits (perm.symm i)`). -/
@[expose] noncomputable def bayesianSinglePosPMF (n : ℕ) (p : unitInterval) :
    PMF (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun perm ↦
    (iidBernoulliPMF (Fin n) p).map fun bits ↦ (perm, bits)

/-- Under a uniformly random permutation `perm ∈ S_n` (`n ≥ 1`), the probability that
`perm 0 = 0` equals `1 / n` (not `1 / (n - 1)!` as written at `main.tex:794`). -/
theorem bayesian_perm_zero_prob (n : ℕ) (hn : 0 < n) :
    let zero : Fin n := ⟨0, hn⟩
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {perm | perm zero = zero}).toReal = 1 / (n : ℝ) := by
  intro zero
  let f : Fin n → ℝ := fun i ↦
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {perm | perm zero = i}).toReal
  have hconst : ∀ i : Fin n, f i = f zero := by
    intro i
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft (Equiv.swap zero i)
    simp only [f]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun perm _ ↦ ?_
    have hiff : (e perm) zero = i ↔ perm zero = zero := by
      have he : (e perm) zero = Equiv.swap zero i (perm zero) := rfl
      rw [he]
      constructor
      · intro h
        have := congrArg (Equiv.swap zero i) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      · intro h
        rw [h, Equiv.swap_apply_left]
    simp only [Set.mem_ofPred_eq, hiff, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hsum : ∑ i : Fin n, f i = 1 := by
    have hrew :
        ∑ i : Fin n, f i =
          ∑ i : Fin n, ∑ perm : Equiv.Perm (Fin n),
            if perm zero = i then
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show f i = ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
        {perm | perm zero = i}).toReal from rfl, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun perm _ ↦ ?_
      by_cases h : perm zero = i <;> simp [h]
    rw [hrew, Finset.sum_comm]
    have hinner :
        ∀ perm : Equiv.Perm (Fin n),
          (∑ i : Fin n, if perm zero = i then
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) =
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal := by
      intro perm
      rw [Finset.sum_eq_single (perm zero)]
      · simp only [↓reduceIte]
      · intro i _ hi
        simp only [Ne.symm hi, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_congr rfl fun perm _ ↦ hinner perm, Cslib.Probability.PMF.sum_toReal]
  have hconst_sum : ∑ i : Fin n, f i = (n : ℝ) * f zero := by
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  change f zero = 1 / (n : ℝ)
  rw [eq_div_iff hn_ne, mul_comm, ← hconst_sum, hsum]

/-- Helper: product point mass of `bayesianSinglePosPMF n p`. -/
private theorem bayesianSinglePosPMF_apply (n : ℕ) (p : unitInterval)
    (perm : Equiv.Perm (Fin n)) (bits : Fin n → Bool) :
    bayesianSinglePosPMF n p (perm, bits) =
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm *
        iidBernoulliPMF (Fin n) p bits := by
  unfold bayesianSinglePosPMF
  rw [PMF.bind_apply, tsum_eq_single perm]
  · rw [PMF.map_apply, tsum_eq_single bits]
    · simp only [↓reduceIte]
    · intro b hb
      have hne : (perm, bits) ≠ (perm, b) := fun h ↦ hb (Prod.mk.inj h).2.symm
      simp only [hne, ↓reduceIte]
  · intro tau htau
    have h0 : ((iidBernoulliPMF (Fin n) p).map fun b ↦ (tau, b)) (perm, bits) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun b ↦ ?_
      have hne : (perm, bits) ≠ (tau, b) := fun h ↦ htau (Prod.mk.inj h).1.symm
      simp only [hne, ↓reduceIte]
    rw [h0, mul_zero]

/-- **Exact Joint & Conditional Bayesian Probability (`main.tex:794-796`)**:
In the Appendix A.1 permutation model (`n ≥ 1`, `p ∈ (0, 1]`):
- `Pr[S = true ∧ M 0 = true] = (1 / n) * p + (1 - 1 / n) * p²`,
- `Pr[M 0 = true] = p`,
- `Pr[S = true | M 0 = true] = p + (1 - p) / n`, so
  `|Pr[S = true | M 0 = true] - p| = (1 - p) / n` (`Θ(1 / n)`, not `Θ(1 / (n - 1)!)`). -/
theorem bayesian_posterior_M0_exact (n : ℕ) (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ)) :
    let zero : Fin n := ⟨0, hn⟩
    let joint : ℝ :=
      ((bayesianSinglePosPMF n p).toOuterMeasure
        {ω | ω.2 zero = true ∧ ω.2 (ω.1.symm zero) = true}).toReal
    let marg : ℝ :=
      ((bayesianSinglePosPMF n p).toOuterMeasure
        {ω | ω.2 (ω.1.symm zero) = true}).toReal
    joint = (1 / (n : ℝ)) * (p : ℝ) + (1 - 1 / (n : ℝ)) * (p : ℝ) ^ 2 ∧
    marg = (p : ℝ) ∧
    joint / marg = (p : ℝ) + (1 - (p : ℝ)) / (n : ℝ) ∧
    |joint / marg - (p : ℝ)| = (1 - (p : ℝ)) / (n : ℝ) := by
  intro zero joint marg
  have h1bit : ∀ i : Fin n,
      ((iidBernoulliPMF (Fin n) p).toOuterMeasure {bits | bits i = true}).toReal = (p : ℝ) := by
    intro i
    have hmap :
        (iidBernoulliPMF (Fin n) p).toOuterMeasure {bits | bits i = true} =
          ((iidBernoulliPMF (Fin n) p).map (fun bits ↦ bits i)) true := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun bits ↦ ?_
      by_cases hb : bits i = true <;> simp [hb]
    rw [hmap, iidBernoulliPMF_map_eval, Cslib.Probability.PMF.coin_apply_toReal]
    simp only [↓reduceIte]
  have h2bit : ∀ {i j : Fin n}, i ≠ j →
      ((iidBernoulliPMF (Fin n) p).toOuterMeasure
        {bits | bits i = true ∧ bits j = true}).toReal = (p : ℝ) ^ 2 := by
    intro i j hij
    have hmap :
        (iidBernoulliPMF (Fin n) p).toOuterMeasure {bits | bits i = true ∧ bits j = true} =
          ((iidBernoulliPMF (Fin n) p).map (fun bits ↦ (bits i, bits j))) (true, true) := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun bits ↦ ?_
      by_cases hb : bits i = true ∧ bits j = true
      · have hmem : bits ∈ {bits : Fin n → Bool | bits i = true ∧ bits j = true} := hb
        rw [Set.indicator_of_mem hmem]
        have heq : (true, true) = (bits i, bits j) := Prod.ext hb.1.symm hb.2.symm
        simp only [heq, ↓reduceIte]
      · have hnot : bits ∉ {bits : Fin n → Bool | bits i = true ∧ bits j = true} := hb
        rw [Set.indicator_of_notMem hnot]
        have hne : (true, true) ≠ (bits i, bits j) := fun h ↦
          hb ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        simp only [hne, ↓reduceIte]
    have hprod :
        ((iidBernoulliPMF (Fin n) p).map (fun bits ↦ (bits i, bits j))) (true, true) =
          Cslib.Probability.PMF.coin p true * Cslib.Probability.PMF.coin p true := by
      let S : Finset (Fin n) := {i, j}
      let eqS : (Fin n → Bool) ≃ ((S → Bool) × ({k : Fin n // k ∉ S} → Bool)) :=
        { toFun := fun f ↦ (fun u ↦ f u.1, fun u ↦ f u.1)
          invFun := fun ab k ↦ if hk : k ∈ S then ab.1 ⟨k, hk⟩ else ab.2 ⟨k, hk⟩
          left_inv := fun f ↦ by funext k; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨a, b⟩ ↦ by
            ext u
            · simp only [u.2, ↓reduceDIte]
            · simp only [u.2, ↓reduceDIte] }
      rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp eqS.symm, Fintype.sum_prod_type]
      let a₀ : S → Bool := fun _ ↦ true
      have hiS : i ∈ S := Finset.mem_insert_self i {j}
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      rw [Finset.sum_eq_single a₀]
      · have hterm :
            ∀ b : {k : Fin n // k ∉ S} → Bool,
              (if (true, true) = (eqS.symm (a₀, b) i, eqS.symm (a₀, b) j) then
                iidBernoulliPMF (Fin n) p (eqS.symm (a₀, b)) else 0) =
              (Cslib.Probability.PMF.coin p true * Cslib.Probability.PMF.coin p true) *
                ∏ u : {k : Fin n // k ∉ S}, Cslib.Probability.PMF.coin p (b u) := by
          intro b
          have hcond_ok : (true, true) = (eqS.symm (a₀, b) i, eqS.symm (a₀, b) j) := by
            simp only [eqS, Equiv.coe_fn_symm_mk, hiS, hjS, ↓reduceDIte, a₀]
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond_ok hc, iidBernoulliPMF_apply]
          have hpart :
              ∏ k : Fin n, Cslib.Probability.PMF.coin p (eqS.symm (a₀, b) k) =
                (∏ k ∈ S, Cslib.Probability.PMF.coin p (eqS.symm (a₀, b) k)) *
                (∏ k ∈ (Finset.univ : Finset (Fin n)) \ S,
                  Cslib.Probability.PMF.coin p (eqS.symm (a₀, b) k)) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          rw [hpart]
          congr 1
          · rw [Finset.prod_pair hij]
            simp only [eqS, Equiv.coe_fn_symm_mk, hiS, hjS, ↓reduceDIte, a₀]
          · refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_sdiff.mp hk).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun u _ ↦ ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩, Subtype.ext rfl⟩)
              fun k hk ↦ ?_
            have hnot : k ∉ S := (Finset.mem_sdiff.mp hk).2
            simp only [eqS, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
        trans (∑ b : {k : Fin n // k ∉ S} → Bool,
            (Cslib.Probability.PMF.coin p true * Cslib.Probability.PMF.coin p true) *
              ∏ u : {k : Fin n // k ∉ S}, Cslib.Probability.PMF.coin p (b u))
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          convert hterm b
        rw [← Finset.mul_sum]
        have hsum1 :
            (∑ b : {k : Fin n // k ∉ S} → Bool,
              ∏ u : {k : Fin n // k ∉ S}, Cslib.Probability.PMF.coin p (b u)) = 1 := by
          have := (Cslib.Probability.PMF.pi (fun _ : {k : Fin n // k ∉ S} ↦
            Cslib.Probability.PMF.coin p)).tsum_coe
          rw [tsum_fintype] at this
          simpa only [Cslib.Probability.PMF.pi_apply] using this
        rw [hsum1, mul_one]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (true, true) ≠ (eqS.symm (a, b) i, eqS.symm (a, b) j) := by
          intro h
          apply ha
          funext ⟨k, hk⟩
          have hk' : k = i ∨ k = j := by
            simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl
          · have := (Prod.mk.inj h).1
            simpa only [eqS, Equiv.coe_fn_symm_mk, hiS, ↓reduceDIte] using this.symm
          · have := (Prod.mk.inj h).2
            simpa only [eqS, Equiv.coe_fn_symm_mk, hjS, ↓reduceDIte] using this.symm
        simp only [hne, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
    rw [hmap, hprod, ENNReal.toReal_mul, Cslib.Probability.PMF.coin_apply_toReal]
    simp only [↓reduceIte, sq]
  have hEvalEvent :
      ∀ E : Equiv.Perm (Fin n) → Set (Fin n → Bool),
        ((bayesianSinglePosPMF n p).toOuterMeasure {ω | ω.2 ∈ E ω.1}).toReal =
          ∑ perm : Equiv.Perm (Fin n),
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal *
              ((iidBernoulliPMF (Fin n) p).toOuterMeasure (E perm)).toReal := by
    intro E
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun perm _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bits _ ↦ ?_
    by_cases hmem : bits ∈ E perm
    · simp only [Set.mem_ofPred_eq, hmem, ↓reduceIte, bayesianSinglePosPMF_apply,
        ENNReal.toReal_mul]
    · simp only [Set.mem_ofPred_eq, hmem, ↓reduceIte, mul_zero]
  have hmarg : marg = (p : ℝ) := by
    have hset : {ω : Equiv.Perm (Fin n) × (Fin n → Bool) | ω.2 (ω.1.symm zero) = true} =
        {ω | ω.2 ∈ {bits : Fin n → Bool | bits (ω.1.symm zero) = true}} := rfl
    change ((bayesianSinglePosPMF n p).toOuterMeasure _).toReal = (p : ℝ)
    rw [hset, hEvalEvent (fun perm ↦ {bits | bits (perm.symm zero) = true})]
    have hcongr : ∀ perm : Equiv.Perm (Fin n),
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal *
            ((iidBernoulliPMF (Fin n) p).toOuterMeasure
              {bits | bits (perm.symm zero) = true}).toReal =
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal * (p : ℝ) := by
      intro perm
      rw [h1bit (perm.symm zero)]
    rw [Finset.sum_congr rfl fun perm _ ↦ hcongr perm, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  have hjoint : joint = (1 / (n : ℝ)) * (p : ℝ) + (1 - 1 / (n : ℝ)) * (p : ℝ) ^ 2 := by
    have hset :
        {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
            ω.2 zero = true ∧ ω.2 (ω.1.symm zero) = true} =
          {ω | ω.2 ∈ {bits : Fin n → Bool | bits zero = true ∧ bits (ω.1.symm zero) = true}} := rfl
    change ((bayesianSinglePosPMF n p).toOuterMeasure _).toReal = _
    rw [hset, hEvalEvent (fun perm ↦ {bits | bits zero = true ∧ bits (perm.symm zero) = true})]
    have hsplit :
        ∀ perm : Equiv.Perm (Fin n),
          ((iidBernoulliPMF (Fin n) p).toOuterMeasure
            {bits | bits zero = true ∧ bits (perm.symm zero) = true}).toReal =
            if perm zero = zero then (p : ℝ) else (p : ℝ) ^ 2 := by
      intro perm
      by_cases hfix : perm zero = zero
      · have hsymm : perm.symm zero = zero := by
          have := congrArg perm.symm hfix
          rw [Equiv.symm_apply_apply] at this
          exact this.symm
        simp only [hfix, ↓reduceIte]
        have hsub : {bits : Fin n → Bool | bits zero = true ∧ bits (perm.symm zero) = true} =
            {bits : Fin n → Bool | bits zero = true} := by
          ext bits; simp only [Set.mem_ofPred_eq, hsymm, and_self]
        rw [hsub, h1bit zero]
      · simp only [hfix, ↓reduceIte]
        have hne : zero ≠ perm.symm zero := by
          intro h
          apply hfix
          have := congrArg perm h
          rwa [Equiv.apply_symm_apply] at this
        exact h2bit hne
    rw [Finset.sum_congr rfl fun perm _ ↦ by rw [hsplit perm]]
    have hprob0 := bayesian_perm_zero_prob n hn
    have hsum_fix :
        (∑ perm : Equiv.Perm (Fin n),
            if perm zero = zero then
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal
            else 0) = 1 / (n : ℝ) := by
      rw [← hprob0, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun perm _ ↦ ?_
      by_cases h : perm zero = zero
      · have hmem : perm ∈ {perm : Equiv.Perm (Fin n) | perm ⟨0, hn⟩ = ⟨0, hn⟩} := h
        simp only [h, hmem, ↓reduceIte]
      · have hmem : perm ∉ {perm : Equiv.Perm (Fin n) | perm ⟨0, hn⟩ = ⟨0, hn⟩} := h
        simp only [h, hmem, ↓reduceIte]
    have hsum_nofix :
        (∑ perm : Equiv.Perm (Fin n),
            if perm zero = zero then (0 : ℝ) else
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal) =
          1 - 1 / (n : ℝ) := by
      have htot :
          (∑ perm : Equiv.Perm (Fin n),
              if perm zero = zero then
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) +
          (∑ perm : Equiv.Perm (Fin n),
              if perm zero = zero then (0 : ℝ) else
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal) = 1 := by
        rw [← Finset.sum_add_distrib]
        have hadd : ∀ perm : Equiv.Perm (Fin n),
            (if perm zero = zero then
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) +
            (if perm zero = zero then (0 : ℝ) else
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal) =
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal := by
          intro perm; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun perm _ ↦ hadd perm, Cslib.Probability.PMF.sum_toReal]
      linarith
    have hdecomp :
        ∑ perm : Equiv.Perm (Fin n),
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal *
              (if perm zero = zero then (p : ℝ) else (p : ℝ) ^ 2) =
          (∑ perm : Equiv.Perm (Fin n),
              if perm zero = zero then
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) *
            (p : ℝ) +
          (∑ perm : Equiv.Perm (Fin n),
              if perm zero = zero then (0 : ℝ) else
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal) *
            (p : ℝ) ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun perm _ ↦ ?_
      split_ifs <;> ring
    rw [hdecomp, hsum_fix, hsum_nofix]
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp
  have hdiv : joint / marg = (p : ℝ) + (1 - (p : ℝ)) / (n : ℝ) := by
    rw [hjoint, hmarg]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hp_ne, hn_ne]
    ring
  have habs : |joint / marg - (p : ℝ)| = (1 - (p : ℝ)) / (n : ℝ) := by
    rw [hdiv, add_sub_cancel_left]
    have hnonneg : (0 : ℝ) ≤ (1 - (p : ℝ)) / (n : ℝ) :=
      div_nonneg (sub_nonneg.mpr p.2.2) (Nat.cast_nonneg n)
    exact abs_of_nonneg hnonneg
  exact ⟨hjoint, hmarg, hdiv, habs⟩

/-- **Exact Full-Vector Bayesian Posterior (`main.tex:792-793`)**:
Conditioned on the full observed vector `M = m`, `Pr[S = true | M = m] = wt(m) / n`. -/
theorem bayesian_posterior_full_vector (n : ℕ) (hn : 0 < n) (p : unitInterval)
    (m : Fin n → Bool)
    (hm : 0 < ((bayesianSinglePosPMF n p).toOuterMeasure
      {ω | (fun i ↦ ω.2 (ω.1.symm i)) = m}).toReal) :
    let zero : Fin n := ⟨0, hn⟩
    let joint : ℝ :=
      ((bayesianSinglePosPMF n p).toOuterMeasure
        {ω | ω.2 zero = true ∧ (fun i ↦ ω.2 (ω.1.symm i)) = m}).toReal
    let marg : ℝ :=
      ((bayesianSinglePosPMF n p).toOuterMeasure
        {ω | (fun i ↦ ω.2 (ω.1.symm i)) = m}).toReal
    joint / marg = (hammingWeight m : ℝ) / (n : ℝ) := by
  intro zero joint marg
  have hwt_const : ∀ perm : Equiv.Perm (Fin n),
      iidBernoulliPMF (Fin n) p (m ∘ perm) = iidBernoulliPMF (Fin n) p m := by
    intro perm
    rw [iidBernoulliPMF_apply_eq_pow, iidBernoulliPMF_apply_eq_pow, hammingWeight_comp_equiv]
  have hmarg_eq : marg = (iidBernoulliPMF (Fin n) p m).toReal := by
    change ((bayesianSinglePosPMF n p).toOuterMeasure
      {ω | (fun i ↦ ω.2 (ω.1.symm i)) = m}).toReal = _
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    have hinner : ∀ perm : Equiv.Perm (Fin n),
        (∑ bits : Fin n → Bool,
          if (perm, bits) ∈ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
              (fun i ↦ ω.2 (ω.1.symm i)) = m} then
            (bayesianSinglePosPMF n p (perm, bits)).toReal
          else 0) =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal *
          (iidBernoulliPMF (Fin n) p m).toReal := by
      intro perm
      rw [Finset.sum_eq_single (m ∘ perm)]
      · have hok : (perm, m ∘ perm) ∈ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
            (fun i ↦ ω.2 (ω.1.symm i)) = m} := by
          change (fun i ↦ (m ∘ perm) (perm.symm i)) = m
          funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hok hc, bayesianSinglePosPMF_apply,
          ENNReal.toReal_mul, hwt_const]
      · intro bits _ hne
        have hbad : (perm, bits) ∉ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
            (fun i ↦ ω.2 (ω.1.symm i)) = m} := by
          intro heq
          apply hne
          funext i
          have h1 := congrFun heq (perm i)
          simp only [Equiv.symm_apply_apply] at h1
          exact h1
        simp only [hbad, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    trans (∑ perm : Equiv.Perm (Fin n),
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal *
          (iidBernoulliPMF (Fin n) p m).toReal)
    · refine Finset.sum_congr rfl fun perm _ ↦ ?_
      convert hinner perm
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hjoint_eq :
      joint = ((hammingWeight m : ℝ) / (n : ℝ)) * (iidBernoulliPMF (Fin n) p m).toReal := by
    change ((bayesianSinglePosPMF n p).toOuterMeasure
      {ω | ω.2 zero = true ∧ (fun i ↦ ω.2 (ω.1.symm i)) = m}).toReal = _
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    have hinner : ∀ perm : Equiv.Perm (Fin n),
        (∑ bits : Fin n → Bool,
          if (perm, bits) ∈ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
              ω.2 zero = true ∧ (fun i ↦ ω.2 (ω.1.symm i)) = m} then
            (bayesianSinglePosPMF n p (perm, bits)).toReal else 0) =
        (if m (perm zero) = true then
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) *
          (iidBernoulliPMF (Fin n) p m).toReal := by
      intro perm
      rw [Finset.sum_eq_single (m ∘ perm)]
      · have hok : (fun i ↦ (m ∘ perm) (perm.symm i)) = m := by
          funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
        by_cases hm0 : m (perm zero) = true
        · have hmem : (perm, m ∘ perm) ∈ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
              ω.2 zero = true ∧ (fun i ↦ ω.2 (ω.1.symm i)) = m} := ⟨hm0, hok⟩
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmem hc,
            ite_eq_left_iff.mpr fun hc ↦ absurd hm0 hc,
            bayesianSinglePosPMF_apply, ENNReal.toReal_mul, hwt_const]
        · have hnot : (perm, m ∘ perm) ∉ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
              ω.2 zero = true ∧ (fun i ↦ ω.2 (ω.1.symm i)) = m} := fun h ↦ hm0 h.1
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hm0, zero_mul]
      · intro bits _ hne
        have hbad : (perm, bits) ∉ {ω : Equiv.Perm (Fin n) × (Fin n → Bool) |
            ω.2 zero = true ∧ (fun i ↦ ω.2 (ω.1.symm i)) = m} := by
          rintro ⟨_, heq⟩
          apply hne
          funext i
          have h1 := congrFun heq (perm i)
          simp only [Equiv.symm_apply_apply] at h1
          exact h1
        simp only [hbad, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    trans (∑ perm : Equiv.Perm (Fin n),
        (if m (perm zero) = true then
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) *
          (iidBernoulliPMF (Fin n) p m).toReal)
    · refine Finset.sum_congr rfl fun perm _ ↦ ?_
      convert hinner perm
    rw [← Finset.sum_mul]
    congr 1
    have hsplit :
        ∀ perm : Equiv.Perm (Fin n),
          (if m (perm zero) = true then
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) =
            ∑ i : Fin n,
              if m i = true ∧ perm zero = i then
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal
              else 0 := by
      intro perm
      rw [Finset.sum_eq_single (perm zero)]
      · simp only [and_true]
      · intro i _ hi
        have hne : perm zero ≠ i := Ne.symm hi
        simp only [hne, and_false, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_congr rfl fun perm _ ↦ hsplit perm, Finset.sum_comm]
    have hper_i :
        ∀ i : Fin n,
          (∑ perm : Equiv.Perm (Fin n),
            if m i = true ∧ perm zero = i then
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) perm).toReal else 0) =
          if m i = true then 1 / (n : ℝ) else 0 := by
      intro i
      by_cases hmi : m i = true
      · simp only [hmi, true_and, ↓reduceIte]
        let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft (Equiv.swap zero i)
        rw [← Equiv.sum_comp e]
        have hrew :
            (∑ perm : Equiv.Perm (Fin n),
              if (e perm) zero = i then
                (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) (e perm)).toReal
              else 0) =
            ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
              {perm | perm zero = zero}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun perm _ ↦ ?_
          have hiff : (e perm) zero = i ↔ perm zero = zero := by
            have he : (e perm) zero = Equiv.swap zero i (perm zero) := rfl
            rw [he]
            constructor
            · intro h
              have := congrArg (Equiv.swap zero i) h
              rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
            · intro h; rw [h, Equiv.swap_apply_left]
          simp only [Set.mem_ofPred_eq, hiff, Cslib.Probability.PMF.uniformOfFintype_apply]
        rw [hrew, bayesian_perm_zero_prob n hn]
      · have hmif : m i = false := Bool.eq_false_iff.mpr hmi
        simp only [hmif, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hper_i i, ← Finset.sum_filter, Finset.sum_const,
      ← hammingWeight_eq_card_filter, nsmul_eq_mul, mul_one_div]
  have hmarg_ne : (iidBernoulliPMF (Fin n) p m).toReal ≠ 0 := by
    rw [← hmarg_eq]; exact ne_of_gt hm
  rw [hjoint_eq, hmarg_eq, mul_div_cancel_right₀ _ hmarg_ne]

/-- **Refutation of the Literal Formula in Corollary 1 & Appendix A.1 (`main.tex:521, 794-796`)**:
At `n = 2` and `p_b = 1/2`:
1. The paper's claimed advantage `(1 - p_b²) / (p_b · (n - 1)!)` evaluates to `3 / 2 > 1`;
2. The paper's claimed posterior evaluates to `2 > 1`;
3. For every `p ∈ [0, 1)`, the true Bayesian advantage `(1 - p) / n` is **not** negligible. -/
theorem bayesian_paper_formula_refuted :
    let pb : ℝ := 1 / 2
    let n : ℕ := 2
    (1 - pb ^ 2) / (pb * ((n - 1).factorial : ℝ)) = 3 / 2 ∧
    (1 : ℝ) < (1 - pb ^ 2) / (pb * ((n - 1).factorial : ℝ)) ∧
    ((1 / ((n - 1).factorial : ℝ) + (1 - 1 / ((n - 1).factorial : ℝ)) * pb ^ 2) / pb) = 2 ∧
    ∀ p : unitInterval, (p : ℝ) < 1 →
      ¬ Cslib.Crypto.Negligible (fun k : ℕ ↦
        if k = 0 then 0 else Real.toNNReal ((1 - (p : ℝ)) / (k : ℝ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro p hp
  rw [Cslib.Crypto.negligible_iff]
  push Not
  have hpos : (0 : ℝ) < 1 - (p : ℝ) := sub_pos.mpr hp
  refine ⟨1, ⟨(1 - (p : ℝ)) / 2, by linarith⟩,
    by exact_mod_cast (by linarith : (0 : ℝ) < (1 - (p : ℝ)) / 2),
    fun m ↦ ⟨max m 1, le_max_left m 1, ?_⟩⟩
  let k := max m 1
  have hk_ne : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hreal : (1 - (p : ℝ)) / 2 ≤
      ((k : ℝ≥0) ^ 1 * (if k = 0 then 0 else Real.toNNReal ((1 - (p : ℝ)) / (k : ℝ))) : ℝ) := by
    simp only [hk_ne, ↓reduceIte, pow_one, NNReal.coe_natCast]
    rw [Real.coe_toNNReal _ (div_nonneg (le_of_lt hpos) (le_of_lt hk_pos))]
    rw [mul_div_cancel₀ _ (ne_of_gt hk_pos)]
    linarith
  exact_mod_cast hreal

end Papers.arxiv_2605_01985

end
