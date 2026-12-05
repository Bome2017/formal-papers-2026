module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dahia, "Szemerédi's theorem with
   random differences and Arithmetic Kakeya", arXiv:2610.18859,
   https://arxiv.org/abs/2610.18859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_18859.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2610_18859.ArithmeticKakeya
import Papers.arxiv_2610_18859.Varnavides

/-!
# Small Fingerprint Cover Lemma and Szemerédi's Theorem with Random Differences

This module completes the formalization of Gabriel Dahia's *Szemerédi's theorem with random
differences and Arithmetic Kakeya* (`arXiv:2610.18859v1`), proved under standard Lean axioms:

1. **Small fingerprint cover lemma**: combining Varnavides' supersaturation theorem (`varnavides`)
   with the Green–Ruzsa arithmetic Kakeya construction (`green_ruzsa_arithmetic_kakeya`), we show
   that for every $k \ge 3$ and $\delta > 0$, all $\delta$-dense subsets $S \subseteq [n]$ admit a
   cover $\mathcal{F} \subseteq 2^{[n]}$ of cardinality at most
   $C n \exp(n^{1 - c / \log \log k})$ such that every $F \in \mathcal{F}$ determines at least
   $\gamma n$ common differences of $k$-term arithmetic progressions (`fingerprints`,
   `fingerprints_explicit`, `fingerprints_diffSet`).
2. **Union bound and missing-difference cylinder probabilities**: under the $p$-random subset
   measure `setBer([n], p)`, the avoidance event `avoidsRandomDiffsEvent k n δ` is bounded by the
   sum over $F \in \mathcal{F}$ of missing-difference cylinder probabilities
   $(1 - p)^{|\mathcal{D}_k(F)|} \le \exp(-\gamma p n)$ (`avoidsRandomDiffs_union_bound`,
   `prob_arithProgDiffSet_inter_eq_empty`, `prob_arithProgDiffSet_inter_eq_empty_le`).
3. **Szemerédi's theorem with random differences**: quantitative exponential tail bound for finite
   $n$ (`szemeredi_random_differences_bound`), asymptotic convergence of the avoidance probability
   to $0$ whenever $p(n) \ge C n^{-c / \log \log k}$ eventually (`szemeredi_random_differences`),
   and the random progression hypergraph independence reformulations
   (`szemeredi_random_differences_hypergraph`, `szemeredi_random_differences_strongIndep`).
4. **Intended-domain joint non-vacuity**: explicit construction of sparse probability sequences
   $p : \mathbb{N} \to [0, 1]$ matching the threshold $C n^{-c / \log \log k}$ with $p(n) \to 0$
   (`exists_sparse_threshold_prob_seq`) and simultaneous verification of all hypotheses and
   conclusions for every $k \ge 3$ and $0 < \delta \le 1$
   (`szemeredi_random_differences_nonvacuous`).

## Main declarations

- `Papers.arxiv_2610_18859.fingerprints`,
  `Papers.arxiv_2610_18859.fingerprints_explicit`,
  `Papers.arxiv_2610_18859.fingerprints_diffSet`
- `Papers.arxiv_2610_18859.avoidsRandomDiffs_union_bound`,
  `Papers.arxiv_2610_18859.prob_arithProgDiffSet_inter_eq_empty`,
  `Papers.arxiv_2610_18859.prob_arithProgDiffSet_inter_eq_empty_le`
- `Papers.arxiv_2610_18859.szemeredi_random_differences_bound`,
  `Papers.arxiv_2610_18859.szemeredi_random_differences`,
  `Papers.arxiv_2610_18859.szemeredi_random_differences_hypergraph`,
  `Papers.arxiv_2610_18859.szemeredi_random_differences_strongIndep`
- `Papers.arxiv_2610_18859.exists_sparse_threshold_prob_seq`,
  `Papers.arxiv_2610_18859.szemeredi_random_differences_nonvacuous`

## Source correspondence

- `main.tex`, Section 1, Lemma 1.2 (`\label{stmt:fingerprints}`,
  lines 180–196) and Section 2 proof (lines 283–312): `fingerprints`, `fingerprints_explicit`,
  `fingerprints_diffSet`.
- `main.tex`, Section 1, Equations (1)–(2) (`\label{eq:unionBound}`, lines 206–217):
  `avoidsRandomDiffs_union_bound`,
  `prob_arithProgDiffSet_inter_eq_empty`, `prob_arithProgDiffSet_inter_eq_empty_le`.
- `main.tex`, Section 1, Theorem 1.1 (`\label{stmt:main}`,
  lines 130–140), hypergraph interpretation (lines 163–174), and proof (lines 201–228):
  `szemeredi_random_differences_bound`, `szemeredi_random_differences`,
  `szemeredi_random_differences_hypergraph`, `szemeredi_random_differences_strongIndep`,
  `exists_sparse_threshold_prob_seq`, `szemeredi_random_differences_nonvacuous`.

## Formalization Notes

None.
-/

public section

open scoped Finset BigOperators

namespace Papers.arxiv_2610_18859

/-! ### Small fingerprint cover lemma -/

/-- Upper bound `#(Finset.Icc (-M) M) ≤ 2 * M + 1` in `ℤ` via surjection from
`Finset.range (2 * M + 1)`. -/
private lemma card_Icc_neg_int_le (M : ℕ) :
    #(Finset.Icc (-(M : ℤ)) (M : ℤ)) ≤ 2 * M + 1 := by
  have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆
      (Finset.range (2 * M + 1)).image (fun i : ℕ ↦ (i : ℤ) - (M : ℤ)) := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    refine Finset.mem_image.mpr ⟨(t + (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (Finset.card_range (2 * M + 1)))

/-- Elementary bound `2 ^ m ≤ exp m` on `ℝ` for every `m : ℕ`. -/
private lemma two_pow_le_exp_nat (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by positivity) h2 m
    _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 m).symm
    _ = Real.exp (m : ℝ) := by rw [mul_one]

/-- **Small fingerprint cover lemma**: there exists an absolute constant $c > 0$ such that for every
$k \ge 3$, there exists $C > 0$ such that for every $\delta > 0$, there exist $\gamma > 0$ and
$n_0 \ge 1$ such that for all $n \ge n_0$, there is a family $\mathcal{F}$ of subsets of $[n]$ of
cardinality at most $C n \exp(n^{1 - c / \log \log k})$ covering all $\delta$-dense subsets
$S \subseteq [n]$ from below while every $F \in \mathcal{F}$ has at least $\gamma n$ common
differences of $k$-term arithmetic progressions. -/
theorem fingerprints :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 3 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ →
        ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
          ∃ ℱ : Finset (Finset ℕ),
            (∀ F ∈ ℱ, F ⊆ Finset.Icc 1 n) ∧
            (#ℱ : ℝ) ≤
              C * (n : ℝ) * Real.exp ((n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ)))) ∧
            (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ (#S : ℝ) →
              ∃ F ∈ ℱ, F ⊆ S) ∧
            (∀ F ∈ ℱ, γ * (n : ℝ) ≤ (#(arithProgDiffFinset k F) : ℝ)) := by
  classical
  obtain ⟨c, hc, hGR⟩ := green_ruzsa_arithmetic_kakeya
  refine ⟨c, hc, fun {k} hk ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨C_GR, hC_GR, n_GR, hn_GR1, hY_ex⟩ := hGR hk
  let C : ℝ := 2 * C_GR + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {δ} hδ ↦ ?_⟩
  by_cases hδ1 : δ ≤ 1
  · obtain ⟨ε, hε, n_V, _, hV⟩ := varnavides hk2 hδ
    let γ : ℝ := ε / C
    have hγ : 0 < γ := by positivity
    let n₀ : ℕ := max n_GR n_V
    refine ⟨γ, hγ, n₀, hn_GR1.trans (le_max_left _ _), fun {n} hn ↦ ?_⟩
    have hn1 : 1 ≤ n := hn_GR1.trans ((le_max_left _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    obtain ⟨Y, hY_sub, hY_card, hY_ap⟩ := hY_ex ((le_max_left _ _).trans hn)
    let M : ℕ := ⌊C_GR * (n : ℝ)⌋₊
    have hM_le_real : (M : ℝ) ≤ C_GR * (n : ℝ) := Nat.floor_le (by positivity)
    have hn_le_M : n ≤ M := by
      rcases hY_ap n (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩) with ⟨a_n, ha_n⟩
      have hmem : a_n + 1 * n ∈ Y := ha_n (mem_arithProgFinset_iff.mpr ⟨1, by omega, rfl⟩)
      have hle : a_n + 1 * n ≤ M := (Finset.mem_Icc.mp (hY_sub hmem)).2
      omega
    let T_int : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hT_nonempty : T_int.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hT_card_nat : #T_int ≤ 2 * M + 1 := card_Icc_neg_int_le M
    have hT_card_real : (#T_int : ℝ) ≤ C * (n : ℝ) := by
      have hcast : (#T_int : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hT_card_nat
      dsimp [C]
      linarith
    let b : ℕ → ℕ := fun d ↦ if hd : d ∈ Finset.Icc 1 n then (hY_ap d hd).choose else 0
    have hb_ap : ∀ {d : ℕ}, d ∈ Finset.Icc 1 n → arithProgFinset k (b d) d ⊆ Y := by
      intro d hd
      simp only [b, hd, ↓reduceDIte]
      exact (hY_ap d hd).choose_spec
    have hb_le_M : ∀ {d : ℕ}, d ∈ Finset.Icc 1 n → 1 ≤ b d ∧ b d ≤ M := by
      intro d hd
      have hbY : b d ∈ Y :=
        hb_ap hd (mem_arithProgFinset_iff.mpr ⟨0, by omega, by simp⟩)
      exact Finset.mem_Icc.mp (hY_sub hbY)
    let ℱ_raw : Finset (Finset ℕ) :=
      (T_int ×ˢ Y.powerset).image (fun p : ℤ × Finset ℕ ↦ intTranslateImage p.1 p.2)
    let ℱ : Finset (Finset ℕ) :=
      ℱ_raw.filter (fun F : Finset ℕ ↦
        F ⊆ Finset.Icc 1 n ∧ γ * (n : ℝ) ≤ (#(arithProgDiffFinset k F) : ℝ))
    refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
    · intro F hF
      exact (Finset.mem_filter.mp hF).2.1
    · have hcard_nat : #ℱ ≤ #T_int * 2 ^ #Y := by
        calc
          #ℱ ≤ #ℱ_raw := Finset.card_filter_le _ _
          _ ≤ #(T_int ×ˢ Y.powerset) := Finset.card_image_le
          _ = #T_int * 2 ^ #Y := by rw [Finset.card_product, Finset.card_powerset]
      have hcard_real : (#ℱ : ℝ) ≤ (#T_int : ℝ) * (2 : ℝ) ^ #Y := by exact_mod_cast hcard_nat
      have hexp_Y : (2 : ℝ) ^ #Y ≤
          Real.exp ((n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ)))) :=
        (two_pow_le_exp_nat #Y).trans (Real.exp_le_exp.mpr hY_card)
      calc
        (#ℱ : ℝ) ≤ (#T_int : ℝ) * (2 : ℝ) ^ #Y := hcard_real
        _ ≤ (C * (n : ℝ)) *
              Real.exp ((n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ)))) :=
          mul_le_mul hT_card_real hexp_Y (by positivity) (by positivity)
    · intro S hS hScard
      have hV_S : ε * (n : ℝ) ^ 2 ≤ (#(arithProgsIn k S) : ℝ) :=
        hV ((le_max_right _ _).trans hn) S hS hScard
      let Pairs_S : Finset (ℕ × ℕ) :=
        (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ arithProgFinset k p.1 p.2 ⊆ S)
      let D_good : ℤ → Finset ℕ := fun t ↦
        (Finset.Icc 1 n).filter (fun d ↦
          IsIntTranslateSubset t (arithProgFinset k (b d) d) S)
      have hpairs_le_sigma : #Pairs_S ≤ #(T_int.sigma D_good) := by
        refine Finset.card_le_card_of_injOn
          (fun p : ℕ × ℕ ↦ (⟨(p.1 : ℤ) - (b p.2 : ℤ), p.2⟩ : Σ _ : ℤ, ℕ)) ?_ ?_
        · rintro ⟨a, d⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpSub⟩
          rcases Finset.mem_product.mp hpIcc with ⟨haIcc, hdIcc⟩
          dsimp only at haIcc hdIcc hpSub
          rcases Finset.mem_Icc.mp haIcc with ⟨ha1, han⟩
          rcases hb_le_M hdIcc with ⟨hb1, hbM⟩
          rw [Finset.mem_coe, Finset.mem_sigma]
          dsimp only
          refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_filter.mpr ⟨hdIcc, isIntTranslateSubset_arithProgFinset_sub hpSub⟩⟩
        · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ hEq
          dsimp only at hEq
          have hdEq : d₁ = d₂ := congrArg Sigma.snd hEq
          have htEq : (a₁ : ℤ) - (b d₁ : ℤ) = (a₂ : ℤ) - (b d₂ : ℤ) :=
            congrArg Sigma.fst hEq
          subst hdEq
          exact Prod.ext (by omega) rfl
      have hsum_ge : ε * (n : ℝ) ^ 2 ≤ ∑ t ∈ T_int, (#(D_good t) : ℝ) := by
        have hnat : #(arithProgsIn k S) ≤ ∑ t ∈ T_int, #(D_good t) := by
          rw [card_arithProgsIn_eq_card_pairs hk2 hS, ← Finset.card_sigma]
          exact hpairs_le_sigma
        exact hV_S.trans (by exact_mod_cast hnat)
      have hex_t : ∃ t ∈ T_int, γ * (n : ℝ) ≤ (#(D_good t) : ℝ) := by
        by_contra! h_lt
        have hsum_lt : ∑ t ∈ T_int, (#(D_good t) : ℝ) < ∑ _t ∈ T_int, γ * (n : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hT_nonempty h_lt
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        have hprod_le : (#T_int : ℝ) * (γ * (n : ℝ)) ≤ ε * (n : ℝ) ^ 2 := by
          calc
            (#T_int : ℝ) * (γ * (n : ℝ)) ≤ (C * (n : ℝ)) * (γ * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hT_card_real (by positivity)
            _ = (C * (ε / C)) * (n : ℝ) ^ 2 := by dsimp [γ]; ring
            _ = ε * (n : ℝ) ^ 2 := by rw [mul_div_cancel₀ ε hC.ne']
        linarith
      rcases hex_t with ⟨t, htT, ht_card⟩
      let F : Finset ℕ := intTranslateInter t Y S
      have hFS : F ⊆ S := intTranslateInter_subset_right t Y S
      have hF_Icc : F ⊆ Finset.Icc 1 n := hFS.trans hS
      have hD_sub : D_good t ⊆ arithProgDiffFinset k F := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdTrans⟩
        have hd_pos : 0 < d := by
          have h1 := (Finset.mem_Icc.mp hdIcc).1
          omega
        exact mem_arithProgDiffFinset_of_isIntTranslateSubset hk2 hd_pos
          (hdTrans.to_intTranslateInter (hb_ap hdIcc))
      have hF_diff : γ * (n : ℝ) ≤ (#(arithProgDiffFinset k F) : ℝ) :=
        ht_card.trans (by exact_mod_cast Finset.card_le_card hD_sub)
      have hF_raw : F ∈ ℱ_raw := by
        let Z : Finset ℕ := Y.filter (fun y : ℕ ↦ ∃ s ∈ S, (s : ℤ) = t + (y : ℤ))
        have hFZ : intTranslateImage t Z = F :=
          (intTranslateInter_eq_intTranslateImage t Y S).symm
        exact Finset.mem_image.mpr
          ⟨(t, Z), Finset.mem_product.mpr ⟨htT, filter_exists_eq_add_mem_powerset t Y S⟩, hFZ⟩
      exact ⟨F, Finset.mem_filter.mpr ⟨hF_raw, hF_Icc, hF_diff⟩, hFS⟩
    · intro F hF
      exact (Finset.mem_filter.mp hF).2.2
  · have hδ_gt : 1 < δ := not_le.mp hδ1
    refine ⟨1, zero_lt_one, 1, le_rfl,
      fun {n} hn ↦
        ⟨∅, by simp, by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity, ?_,
          by simp⟩⟩
    intro S hS hScard
    have hSne : #S ≤ n :=
      (Finset.card_le_card hS).trans_eq (by simp [Nat.card_Icc])
    have hSreal : (#S : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSne
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith

/-- Refinement of `fingerprints` recording the upper bound $c \le \frac{1}{2} \log \log 3$, which
ensures $1 - c / \log \log k \ge \frac{1}{2}$ for every $k \ge 3$. -/
theorem fingerprints_explicit :
    ∃ c : ℝ, 0 < c ∧ c ≤ Real.log (Real.log 3) / 2 ∧
      ∀ {k : ℕ}, 3 ≤ k →
        ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ →
          ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
            ∃ ℱ : Finset (Finset ℕ),
              (∀ F ∈ ℱ, F ⊆ Finset.Icc 1 n) ∧
              (#ℱ : ℝ) ≤
                C * (n : ℝ) * Real.exp ((n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ)))) ∧
              (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ (#S : ℝ) →
                ∃ F ∈ ℱ, F ⊆ S) ∧
              (∀ F ∈ ℱ, γ * (n : ℝ) ≤ (#(arithProgDiffFinset k F) : ℝ)) := by
  obtain ⟨c₀, hc₀, hfp⟩ := fingerprints
  have hll3 : 0 < Real.log (Real.log (3 : ℝ)) := by
    simpa using log_log_pos_of_three_le (le_rfl : 3 ≤ 3)
  let c : ℝ := min c₀ (Real.log (Real.log 3) / 2)
  refine ⟨c, lt_min hc₀ (by positivity), min_le_right _ _, fun {k} hk ↦ ?_⟩
  obtain ⟨C, hC, hfp_k⟩ := hfp hk
  refine ⟨C, hC, fun {δ} hδ ↦ ?_⟩
  obtain ⟨γ, hγ, n₀, hn₀, hfp_δ⟩ := hfp_k hδ
  refine ⟨γ, hγ, n₀, hn₀, fun {n} hn ↦ ?_⟩
  obtain ⟨ℱ, hsub, hcard, hcov, hdiff⟩ := hfp_δ hn
  refine ⟨ℱ, hsub, ?_, hcov, hdiff⟩
  have hL : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_three_le hk
  have hexp_le :
      1 - c₀ / Real.log (Real.log (k : ℝ)) ≤ 1 - c / Real.log (Real.log (k : ℝ)) := by
    have hdiv : c / Real.log (Real.log (k : ℝ)) ≤ c₀ / Real.log (Real.log (k : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hL.le
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₀.trans hn
  have hrpow :
      (n : ℝ) ^ (1 - c₀ / Real.log (Real.log (k : ℝ))) ≤
        (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  exact hcard.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrpow) (by positivity))

/-- Set-cardinality reformulation of `fingerprints` via `(arithProgDiffSet k (F : Set ℕ)).ncard`. -/
theorem fingerprints_diffSet :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 3 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ →
        ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
          ∃ ℱ : Finset (Finset ℕ),
            (∀ F ∈ ℱ, F ⊆ Finset.Icc 1 n) ∧
            (#ℱ : ℝ) ≤
              C * (n : ℝ) * Real.exp ((n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ)))) ∧
            (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ (#S : ℝ) →
              ∃ F ∈ ℱ, F ⊆ S) ∧
            (∀ F ∈ ℱ, γ * (n : ℝ) ≤ ((arithProgDiffSet k (F : Set ℕ)).ncard : ℝ)) := by
  obtain ⟨c, hc, hfp⟩ := fingerprints
  refine ⟨c, hc, fun {k} hk ↦ ?_⟩
  obtain ⟨C, hC, hfp_k⟩ := hfp hk
  refine ⟨C, hC, fun {δ} hδ ↦ ?_⟩
  obtain ⟨γ, hγ, n₀, hn₀, hfp_δ⟩ := hfp_k hδ
  refine ⟨γ, hγ, n₀, hn₀, fun {n} hn ↦ ?_⟩
  obtain ⟨ℱ, hsub, hcard, hcov, hdiff⟩ := hfp_δ hn
  refine ⟨ℱ, hsub, hcard, hcov, fun F hF ↦ ?_⟩
  rw [ncard_arithProgDiffSet_of_two_le (by omega : 2 ≤ k) F]
  exact hdiff F hF

/-! ### Union bound and missing-difference cylinder probabilities -/

/-- Union bound over a fingerprint cover $\mathcal{F}$: if every $\delta$-dense subset
$S \subseteq [n]$ contains some $F \in \mathcal{F}$, then the probability under `setBer([n], p)` of
`avoidsRandomDiffsEvent k n δ` is bounded by the sum over $F \in \mathcal{F}$ of the probabilities
that $\mathcal{D}_k(F)$ misses the random difference set. -/
theorem avoidsRandomDiffs_union_bound {k n : ℕ} (hk : 2 ≤ k) {δ : ℝ} (p : unitInterval)
    {ℱ : Finset (Finset ℕ)}
    (hcov : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ (#S : ℝ) → ∃ F ∈ ℱ, F ⊆ S) :
    (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
      (avoidsRandomDiffsEvent k n δ) ≤
      ∑ F ∈ ℱ, (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
        {D : Set ℕ | arithProgDiffSet k (F : Set ℕ) ∩ D = ∅} := by
  let μ := ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p
  have hsub := avoidsRandomDiffsEvent_subset_biUnion hk hcov
  calc
    μ.real (avoidsRandomDiffsEvent k n δ) ≤
        μ.real (⋃ F ∈ ℱ, {D : Set ℕ | Disjoint (arithProgDiffFinset k F : Set ℕ) D}) :=
      MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)
    _ ≤ ∑ F ∈ ℱ, μ.real {D : Set ℕ | Disjoint (arithProgDiffFinset k F : Set ℕ) D} :=
      MeasureTheory.measureReal_biUnion_finset_le ℱ _
    _ = ∑ F ∈ ℱ, μ.real {D : Set ℕ | arithProgDiffSet k (F : Set ℕ) ∩ D = ∅} := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      congr 1
      ext D
      simp only [Set.mem_ofPred_eq, arithProgDiffSet_inter_eq_empty_iff_disjoint hk]

/-- Exact probability that a $p$-random subset of $[n]$ misses $\mathcal{D}_k(F)$ for
$F \subseteq [n]$ and $k \ge 2$: $(1 - p)^{|\mathcal{D}_k(F)|}$. -/
theorem prob_arithProgDiffSet_inter_eq_empty {k n : ℕ} (hk : 2 ≤ k) (p : unitInterval)
    {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 n) :
    (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
      {D : Set ℕ | arithProgDiffSet k (F : Set ℕ) ∩ D = ∅} =
      (1 - (p : ℝ)) ^ #(arithProgDiffFinset k F) := by
  have heq : {D : Set ℕ | arithProgDiffSet k (F : Set ℕ) ∩ D = ∅} =
      {D : Set ℕ | Disjoint (arithProgDiffFinset k F : Set ℕ) D} := by
    ext D
    simp only [Set.mem_ofPred_eq, arithProgDiffSet_inter_eq_empty_iff_disjoint hk]
  have hsub : (arithProgDiffFinset k F : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) :=
    Finset.coe_subset.mpr (arithProgDiffFinset_subset_Icc hk hF)
  rw [heq, ProbabilityTheory.setBernoulli_real_disjoint_finset p hsub]

/-- Exponential upper bound $\mathbb{P}(\mathcal{D}_k(F) \cap [n]_p = \emptyset) \le
\exp(-\gamma p n)$ when $F \subseteq [n]$ satisfies $|\mathcal{D}_k(F)| \ge \gamma n$. -/
theorem prob_arithProgDiffSet_inter_eq_empty_le {k n : ℕ} (hk : 2 ≤ k) {γ : ℝ} (p : unitInterval)
    {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 n)
    (hcard : γ * (n : ℝ) ≤ (#(arithProgDiffFinset k F) : ℝ)) :
    (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
      {D : Set ℕ | arithProgDiffSet k (F : Set ℕ) ∩ D = ∅} ≤
      Real.exp (-γ * (p : ℝ) * (n : ℝ)) := by
  rw [prob_arithProgDiffSet_inter_eq_empty hk p hF]
  let m : ℕ := #(arithProgDiffFinset k F)
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1mp : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hmul : (p : ℝ) * (γ * (n : ℝ)) ≤ (p : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hcard hp0
  calc
    (1 - (p : ℝ)) ^ m ≤ (Real.exp (-(p : ℝ))) ^ m := pow_le_pow_left₀ hp1 h1mp m
    _ = Real.exp ((m : ℝ) * (-(p : ℝ))) := (Real.exp_nat_mul (-(p : ℝ)) m).symm
    _ ≤ Real.exp (-γ * (p : ℝ) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)

/-! ### Szemerédi's theorem with random differences -/

/-- Elementary growth estimate $2 \log x \le x^{1/2}$ for all $x \ge 4096 = 8^4$. -/
private lemma two_mul_log_le_rpow_half {x : ℝ} (hx : (4096 : ℝ) ≤ x) :
    2 * Real.log x ≤ x ^ (1 / 2 : ℝ) := by
  have hx_pos : 0 < x := by positivity
  let u : ℝ := x ^ (1 / 4 : ℝ)
  have hu_ge : (8 : ℝ) ≤ u := by
    have h8 : (8 : ℝ) = (4096 : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [hpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8)]
      norm_num
    rw [h8]
    exact Real.rpow_le_rpow (by positivity) hx (by positivity)
  have hu_pos : 0 < u := by positivity
  have hlog_u : Real.log u ≤ u := by
    have hexp := Real.add_one_le_exp (Real.log u)
    rw [Real.exp_log hu_pos] at hexp
    linarith
  have hlog_x : (1 / 4 : ℝ) * Real.log x ≤ u := by
    rwa [Real.log_rpow hx_pos (1 / 4 : ℝ)] at hlog_u
  have hu_sq : u * u = x ^ (1 / 2 : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_add hx_pos]
    norm_num
  nlinarith

/-- Quantitative finite-$n$ exponential tail bound for Szemerédi's theorem with random differences:
for $p \ge C n^{-c / \log \log k}$ and $n \ge n_0$, the probability under `setBer([n], p)` that
some $\delta$-dense subset $S \subseteq [n]$ avoids all common differences in $[n]_p$ is at most
$\exp(-\gamma n^{1 - c / \log \log k})$. -/
theorem szemeredi_random_differences_bound :
    ∃ c : ℝ, 0 < c ∧ c ≤ Real.log (Real.log 3) / 2 ∧
      ∀ {k : ℕ}, 3 ≤ k → ∀ {δ : ℝ}, 0 < δ →
        ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
          ∀ {n : ℕ}, n₀ ≤ n → ∀ p : unitInterval,
            C * (n : ℝ) ^ (-c / Real.log (Real.log (k : ℝ))) ≤ (p : ℝ) →
            (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
              (avoidsRandomDiffsEvent k n δ) ≤
              Real.exp (-γ * (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ)))) := by
  obtain ⟨c, hc_pos, hc_le, hfp⟩ := fingerprints_explicit
  refine ⟨c, hc_pos, hc_le, fun {k} hk {δ} hδ ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨C₁, hC₁, hfp_k⟩ := hfp hk
  obtain ⟨γ, hγ, n₁, _, hfp_δ⟩ := hfp_k hδ
  let C : ℝ := 3 / γ + 1
  have hC : 0 < C := by positivity
  let n₀ : ℕ := max (max n₁ 4096) ⌈C₁⌉₊
  have hn₀_ge1 : 1 ≤ n₀ := by
    have h4096 : 1 ≤ max n₁ 4096 := le_trans (by decide : 1 ≤ 4096) (le_max_right _ _)
    exact h4096.trans (le_max_left _ _)
  refine ⟨C, γ, hC, hγ, n₀, hn₀_ge1, fun {n} hn p hp ↦ ?_⟩
  have hn_n₁ : n₁ ≤ n := ((le_max_left n₁ 4096).trans (le_max_left _ _)).trans hn
  have hn_4096 : 4096 ≤ n := ((le_max_right n₁ 4096).trans (le_max_left _ _)).trans hn
  have hn_ceil : ⌈C₁⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hn₀_ge1.trans hn)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₀_ge1.trans hn
  have hC₁_le_n : C₁ ≤ (n : ℝ) := (Nat.le_ceil C₁).trans (by exact_mod_cast hn_ceil)
  obtain ⟨ℱ, hℱ_sub, hℱ_card, hℱ_cov, hℱ_diff⟩ := hfp_δ hn_n₁
  let L : ℝ := Real.log (Real.log (k : ℝ))
  let X : ℝ := (n : ℝ) ^ (1 - c / L)
  have hL_pos : 0 < L := log_log_pos_of_three_le hk
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hn_pos _
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - c / L := by
    have h3_le_L : Real.log (Real.log 3) ≤ L := by
      simpa [L] using log_log_mono_of_three_le (le_rfl : 3 ≤ 3) hk
    have hc_le_half_L : c ≤ L / 2 := hc_le.trans (by linarith)
    have hdiv : c / L ≤ (L / 2) / L := div_le_div_of_nonneg_right hc_le_half_L hL_pos.le
    rw [div_div_cancel_left₀ hL_pos.ne'] at hdiv
    linarith
  have h2log_le_X : 2 * Real.log (n : ℝ) ≤ X := by
    calc
      2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        two_mul_log_le_rpow_half (by exact_mod_cast hn_4096)
      _ ≤ X := Real.rpow_le_rpow_of_exponent_le hn_one hhalf_le
  have hC₁n_le_exp : C₁ * (n : ℝ) ≤ Real.exp (2 * Real.log (n : ℝ)) := by
    have hexp2 : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) * (n : ℝ) := by
      have h2 : 2 * Real.log (n : ℝ) = Real.log (n : ℝ) + Real.log (n : ℝ) := by ring
      rw [h2, Real.exp_add, Real.exp_log hn_pos]
    rw [hexp2]
    exact mul_le_mul_of_nonneg_right hC₁_le_n hn_pos.le
  have hCX_le_pn : C * X ≤ (p : ℝ) * (n : ℝ) := by
    have hrpow_mul : (n : ℝ) ^ (-c / L) * (n : ℝ) = X := by
      calc
        (n : ℝ) ^ (-c / L) * (n : ℝ) = (n : ℝ) ^ (-c / L) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-c / L + 1) := (Real.rpow_add hn_pos (-c / L) 1).symm
        _ = X := by dsimp [X]; congr 1; ring
    calc
      C * X = (C * (n : ℝ) ^ (-c / L)) * (n : ℝ) := by rw [← hrpow_mul, mul_assoc]
      _ ≤ (p : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hp hn_pos.le
  have hγC : γ * (C * X) = (3 + γ) * X := by
    dsimp [C]
    field_simp [hγ.ne']
  have hγpn_ge : (3 + γ) * X ≤ γ * (p : ℝ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hCX_le_pn hγ.le
    linarith
  calc
    (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
        (avoidsRandomDiffsEvent k n δ) ≤
        ∑ F ∈ ℱ, (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) p).real
          {D : Set ℕ | arithProgDiffSet k (F : Set ℕ) ∩ D = ∅} :=
      avoidsRandomDiffs_union_bound hk2 p hℱ_cov
    _ ≤ ∑ _F ∈ ℱ, Real.exp (-γ * (p : ℝ) * (n : ℝ)) :=
      Finset.sum_le_sum fun F hF ↦
        prob_arithProgDiffSet_inter_eq_empty_le hk2 p (hℱ_sub F hF) (hℱ_diff F hF)
    _ = (#ℱ : ℝ) * Real.exp (-γ * (p : ℝ) * (n : ℝ)) := by simp [Finset.sum_const]
    _ ≤ (C₁ * (n : ℝ) * Real.exp X) * Real.exp (-γ * (p : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hℱ_card (by positivity)
    _ ≤ (Real.exp (2 * Real.log (n : ℝ)) * Real.exp X) *
          Real.exp (-γ * (p : ℝ) * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hC₁n_le_exp (by positivity)
    _ = Real.exp (2 * Real.log (n : ℝ) + X + (-γ * (p : ℝ) * (n : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-γ * X) := Real.exp_le_exp.mpr (by linarith)

/-- **Szemerédi's theorem with random differences**: there exists an absolute constant $c > 0$ such
that for every progression length $k \ge 3$ and density $\delta > 0$, there exists $C > 0$ such
that for every sequence of probabilities $p : \mathbb{N} \to [0, 1]$ satisfying
$p(n) \ge C n^{-c / \log \log k}$ eventually, the probability that $[n]$ admits a $\delta$-dense
subset $S \subseteq [n]$ with $\mathcal{D}_k(S) \cap [n]_{p(n)} = \emptyset$ tends to $0$ as
$n \to \infty$. -/
theorem szemeredi_random_differences :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 3 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (n : ℝ) ^ (-c / Real.log (Real.log (k : ℝ))) ≤ (p n : ℝ)) →
        Filter.Tendsto
          (fun n : ℕ ↦
            (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) (p n)).real
              (avoidsRandomDiffsEvent k n δ))
          Filter.atTop (nhds 0) := by
  obtain ⟨c, hc_pos, hc_le, hbound⟩ := szemeredi_random_differences_bound
  refine ⟨c, hc_pos, fun {k} hk {δ} hδ ↦ ?_⟩
  obtain ⟨C, γ, hC, hγ, n₀, _, htail⟩ := hbound hk hδ
  refine ⟨C, hC, fun p hp ↦ ?_⟩
  let α : ℝ := 1 - c / Real.log (Real.log (k : ℝ))
  have hα_pos : 0 < α := by
    have hL_pos : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_three_le hk
    have h3_le_L : Real.log (Real.log 3) ≤ Real.log (Real.log (k : ℝ)) := by
      simpa using log_log_mono_of_three_le (le_rfl : 3 ≤ 3) hk
    have hc_le_half_L : c ≤ Real.log (Real.log (k : ℝ)) / 2 := hc_le.trans (by linarith)
    have hdiv : c / Real.log (Real.log (k : ℝ)) ≤
        (Real.log (Real.log (k : ℝ)) / 2) / Real.log (Real.log (k : ℝ)) :=
      div_le_div_of_nonneg_right hc_le_half_L hL_pos.le
    rw [div_div_cancel_left₀ hL_pos.ne'] at hdiv
    dsimp [α]
    linarith
  have h_upper_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ) ^ α)) Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun n : ℕ ↦ γ * (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hγ
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrpow).congr fun n ↦ by
      dsimp
      rw [neg_mul]
  have h_le : ∀ᶠ n : ℕ in Filter.atTop,
      (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) (p n)).real
        (avoidsRandomDiffsEvent k n δ) ≤ Real.exp (-γ * (n : ℝ) ^ α) :=
    ((Filter.eventually_ge_atTop n₀).and hp).mono fun n ⟨hn, hpn⟩ ↦ htail hn (p n) hpn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto
    (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) h_le

/-- Random progression hypergraph reformulation of `szemeredi_random_differences`: for
$p(n) \ge C n^{-c / \log \log k}$ eventually, the probability that $\mathcal{H}_{k, [n]_{p(n)}}$
admits a vertex subset $U \subseteq [n]$ of cardinality $|U| \ge \delta n$ inducing no hyperedges
tends to $0$ as $n \to \infty$. -/
theorem szemeredi_random_differences_hypergraph :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 3 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (n : ℝ) ^ (-c / Real.log (Real.log (k : ℝ))) ≤ (p n : ℝ)) →
        Filter.Tendsto
          (fun n : ℕ ↦
            (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) (p n)).real
              {D : Set ℕ | ∃ U : Finset ↥(Finset.Icc 1 n),
                δ * (n : ℝ) ≤ (#U : ℝ) ∧
                  ((randomArithProgHypergraph k n D).induce U).edges = ∅})
          Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hmain⟩ := szemeredi_random_differences
  refine ⟨c, hc, fun {k} hk {δ} hδ ↦ ?_⟩
  obtain ⟨C, hC, hprob⟩ := hmain hk hδ
  refine ⟨C, hC, fun p hp ↦ (hprob p hp).congr fun n ↦ ?_⟩
  congr 1
  ext D
  exact mem_avoidsRandomDiffsEvent_iff_exists_induce_edges_eq_empty δ D

/-- Strong-independent-set hypergraph reformulation of `szemeredi_random_differences` using
`TauCeti.UniformHypergraph.IsStrongIndep`. -/
theorem szemeredi_random_differences_strongIndep :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 3 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (n : ℝ) ^ (-c / Real.log (Real.log (k : ℝ))) ≤ (p n : ℝ)) →
        Filter.Tendsto
          (fun n : ℕ ↦
            (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) (p n)).real
              {D : Set ℕ | ∃ U : Finset ↥(Finset.Icc 1 n),
                δ * (n : ℝ) ≤ (#U : ℝ) ∧
                  (randomArithProgHypergraph k n D).IsStrongIndep U})
          Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hmain⟩ := szemeredi_random_differences
  refine ⟨c, hc, fun {k} hk {δ} hδ ↦ ?_⟩
  obtain ⟨C, hC, hprob⟩ := hmain hk hδ
  refine ⟨C, hC, fun p hp ↦ (hprob p hp).congr fun n ↦ ?_⟩
  congr 1
  ext D
  exact mem_avoidsRandomDiffsEvent_iff_exists_isStrongIndep δ D

/-! ### Intended-domain joint non-vacuity witnesses -/

/-- For every $k \ge 3$, $c > 0$, and $C > 0$, clamping $C n^{-c / \log \log k}$ into $[0, 1]$
yields a valid probability sequence $p : \mathbb{N} \to [0, 1]$ that eventually equals
$C n^{-c / \log \log k}$ and converges to $0$ as $n \to \infty$. -/
theorem exists_sparse_threshold_prob_seq {k : ℕ} (hk : 3 ≤ k) {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) :
    ∃ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in Filter.atTop,
        (p n : ℝ) = C * (n : ℝ) ^ (-c / Real.log (Real.log (k : ℝ)))) ∧
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
  let L : ℝ := Real.log (Real.log (k : ℝ))
  have hL : 0 < L := log_log_pos_of_three_le hk
  let f : ℕ → ℝ := fun n ↦ C * (n : ℝ) ^ (-c / L)
  let p : ℕ → unitInterval := fun n ↦
    ⟨min 1 (max 0 (f n)), ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩⟩
  have hf_zero : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(c / L))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (div_pos hc hL)).comp tendsto_natCast_atTop_atTop
    have hmul := hrpow.const_mul C
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ by
      dsimp [f]
      rw [neg_div]
  have hp_eq : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = f n := by
    refine ((Filter.eventually_ge_atTop 1).and
      (hf_zero.eventually (gt_mem_nhds zero_lt_one))).mono fun n ⟨hn1, hflt1⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hf_nonneg : 0 ≤ f n := mul_nonneg hC.le (Real.rpow_pos_of_pos hn_pos _).le
    change min 1 (max 0 (f n)) = f n
    rw [max_eq_right hf_nonneg, min_eq_right hflt1.le]
  exact ⟨p, hp_eq, hf_zero.congr' (hp_eq.mono fun _ hn ↦ hn.symm)⟩

/-- Joint intended-domain non-vacuity of `szemeredi_random_differences`: for every $k \ge 3$ and
$0 < \delta \le 1$, there exists a genuinely sparse probability sequence $p : \mathbb{N} \to [0, 1]$
(eventually strictly positive with $p(n) \to 0$) while $\delta$-dense subsets $S \subseteq [n]$
exist for every $n \ge 1$ and the avoidance probability under `setBer([n], p n)` tends to $0$. -/
theorem szemeredi_random_differences_nonvacuous {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in Filter.atTop, 0 < (p n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ δ * (n : ℝ) ≤ (#S : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (ProbabilityTheory.setBernoulli (Finset.Icc 1 n : Set ℕ) (p n)).real
            (avoidsRandomDiffsEvent k n δ))
        Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hmain⟩ := szemeredi_random_differences
  obtain ⟨C, hC, hprob⟩ := hmain hk hδ
  obtain ⟨p, hp_eq, hp_zero⟩ := exists_sparse_threshold_prob_seq hk hc hC
  have hp_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < (p n : ℝ) := by
    refine ((Filter.eventually_ge_atTop 1).and hp_eq).mono fun n ⟨hn1, hpn⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [hpn]
    exact mul_pos hC (Real.rpow_pos_of_pos hn_pos _)
  have hdense : ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ δ * (n : ℝ) ≤ (#S : ℝ) := by
    intro n _
    let m : ℕ := ⌈δ * (n : ℝ)⌉₊
    have hm_le : m ≤ n := by
      refine Nat.ceil_le.mpr ?_
      calc
        δ * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg n)
        _ = (n : ℝ) := one_mul _
    refine ⟨Finset.Icc 1 m, Finset.Icc_subset_Icc_right hm_le, ?_⟩
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.le_ceil _
  exact ⟨p, hp_pos, hp_zero, hdense, hprob p (hp_eq.mono fun _ hn ↦ hn.symm.le)⟩

end Papers.arxiv_2610_18859
