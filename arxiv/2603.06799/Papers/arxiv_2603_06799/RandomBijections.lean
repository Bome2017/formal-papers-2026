module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.RandomExposureRounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Random Bijection Lemma and Reversal / Injection Transfers

This module completes Section 3.1 of Ayush Basu, Daniel Dobak, Vojtěch Rödl, and Marcelo Sales,
*"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`), combining the three-round exposure
bounds from `RandomExposure` and `RandomExposureRounds` into Lemma 3.4 (`lem_random`) and its
reversed-family and random-injection counterparts from Remark 3.5:

- Combined exponential bad-bijection bound $\exp(-c_0 n^2)$ both as a normalized cardinality ratio
  (`lem_random`) and under `ProbabilityTheory.uniformOn Set.univ` (`lem_random_uniformOn`).
- Exact probability-preserving transfer to the reversed family $\mathrm{rev}\,\mathcal{G}_I^{(k)}$
  via `Fin.revPerm` (`rem_random_rev`, `rem_random_rev_uniformOn`).
- Exact probability-preserving transfer to uniform injections
  $\varphi : V(R) \hookrightarrow \mathrm{Fin}\,M$ for all $M \ge N$ (`rem_random_inj`,
  `rem_random_inj_uniformOn`, `rem_random_rev_inj`, `rem_random_rev_inj_uniformOn`).

## Main declarations

- `Papers.«arxiv-2603.06799».lem_random`, `lem_random_uniformOn`: exponential upper bound
  $\exp(-c_0 n^2)$ on the fraction / uniform probability of bad bijections.
- `Papers.«arxiv-2603.06799».rem_random_rev`, `rem_random_rev_uniformOn`: reversed-family random
  bijection bound.
- `Papers.«arxiv-2603.06799».rem_random_inj`, `rem_random_inj_uniformOn`,
  `rem_random_rev_inj`, `rem_random_rev_inj_uniformOn`: uniform random injection bounds.

## Source correspondence

- `ramsey_steiner.tex`, lines 3073–3221 (`\label{lem:random}`): `lem_random`,
  `lem_random_uniformOn`.
- `ramsey_steiner.tex`, lines 3223–3225: `rem_random_rev`, `rem_random_inj`, `rem_random_rev_inj`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section RandomBijections

/-- Local decidable equality on `AuxVertex k n I` derived from finite-domain function equality. -/
local instance instDecidableEqAuxVertexBij (k n : ℕ) (I : Finset ℕ) :
    DecidableEq (AuxVertex k n I) :=
  @instDecidableEqSum _ _
    (@Sigma.instDecidableEqSigma _ _ inferInstance fun _ ↦ Fintype.decidablePiFintype)
    inferInstance

/-! ### Main random bijection lemma and reversal / injection transfers -/

private lemma nat_pow_le_exp_of_le {k n : ℕ} (hk : 1 ≤ k) (hn : 32768 * k ≤ n) :
    ((n : ℝ) ^ k + (n : ℝ) + 1) ≤ Real.exp ((1 / 32768 : ℝ) * (n : ℝ) ^ 2) := by
  have hn_ge : 32768 ≤ n := le_trans (by omega) hn
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 32768 := by
    have : (32768 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n : Real.log (3 : ℝ) + Real.log (n : ℝ) * (k : ℝ) ≤
      (1 / 32768 : ℝ) * (n : ℝ) ^ 2 := by
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlog_half : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have hsq : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdiv : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log (2 : ℝ) :=
        Real.log_div hn_pos.ne' (by norm_num)
      linarith
    have hk_n : Real.log (n : ℝ) * (k : ℝ) ≤ (1 / 65536 : ℝ) * (n : ℝ) ^ 2 := by
      have h1 : Real.log (n : ℝ) * (k : ℝ) ≤ ((n : ℝ) / 2) * ((n : ℝ) / 32768) :=
        mul_le_mul hlog_half hk_le (by positivity) (by positivity)
      linarith
    have hn_big : (2 : ℝ) ≤ (1 / 65536 : ℝ) * (n : ℝ) ^ 2 := by
      have hnR : (32768 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      nlinarith
    linarith
  have hpow_le : (n : ℝ) ^ k ≤ Real.exp ((1 / 32768 : ℝ) * (n : ℝ) ^ 2) / 3 := by
    have hexp := Real.exp_le_exp.mpr hlog_n
    rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_def_of_pos hn_pos,
      Real.rpow_natCast] at hexp
    linarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.one_le_pow k n (by omega)
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ k := by
    have : n ^ 1 ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [pow_one] at this
    exact_mod_cast this
  linarith

/-- Three-round random bijection lemma: for every $k \ge 3$, there exist constants $c_0 > 0$ and
$n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ and all $I \in [n]^{(k-1)}$ with $1 \in I$, the
fraction of bijections $\psi : V(R) \simeq \mathrm{Fin}\,N$ that fail `IsGoodBijection` is at most
$\exp(-c_0 n^2)$. -/
theorem lem_random {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          ∀ (hk1 : 1 ≤ k) [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
              ¬ IsGoodBijection hk1 hI ψ],
            (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
                ¬ IsGoodBijection hk1 hI ψ) : ℝ) /
              (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) ≤
              Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  refine ⟨1 / 32768, 32768 * k, by norm_num, ?_⟩
  intro n hn I hI h1 hk1 instDec
  classical
  have hdecEq :
      (@Finset.filter _ (fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsGoodBijection hk1 hI ψ) instDec Finset.univ) =
        Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsGoodBijection hk1 hI ψ := by
    ext ψ; simp
  rw [hdecEq]
  have hn64 : 64 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hcardV : Fintype.card (AuxVertex k n I) = auxN k n := card_auxVertex (by omega) hI h1
  have hNonempty : Nonempty (AuxVertex k n I ≃ Fin (auxN k n)) :=
    ⟨Fintype.equivFinOfCardEq hcardV⟩
  have hBpos : (0 : ℝ) < Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let E₁ := auxVertBaseAll k n I
  have hdecomp :
      Finset.univ.filter (fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsGoodBijection hk1 hI ψ) ⊆
        (Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            ¬ IsRound1Good (resEmb E₁ ψ)) ∪
        (Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            IsRound1Good (resEmb E₁ ψ) ∧ ¬ IsRound2GoodΨ (resEmb E₁ ψ) ψ) ∪
        (Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            IsRound1Good (resEmb E₁ ψ) ∧
              (IsRound2GoodΨ (resEmb E₁ ψ) ψ ∧ ¬ IsGoodBijection hk1 hI ψ)) := by
    intro ψ hψ
    have hbad := (Finset.mem_filter.mp hψ).2
    by_cases h1g : IsRound1Good (resEmb E₁ ψ)
    · by_cases h2g : IsRound2GoodΨ (resEmb E₁ ψ) ψ
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1g, h2g, hbad⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1g, h2g⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1g⟩))
  have hcard_sum :
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsGoodBijection hk1 hI ψ) : ℝ) ≤
        (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            ¬ IsRound1Good (resEmb E₁ ψ)) : ℝ) +
        (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            IsRound1Good (resEmb E₁ ψ) ∧ ¬ IsRound2GoodΨ (resEmb E₁ ψ) ψ) : ℝ) +
        (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
            IsRound1Good (resEmb E₁ ψ) ∧
              (IsRound2GoodΨ (resEmb E₁ ψ) ψ ∧ ¬ IsGoodBijection hk1 hI ψ)) : ℝ) := by
    have hnat := (Finset.card_le_card hdecomp).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  have hr1 :
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsRound1Good (resEmb E₁ ψ)) : ℝ) ≤
        (n : ℝ) * Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) *
          (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) :=
    (div_le_iff₀ hBpos).mp (round1_bad_prob_le hk hn64 hI h1)
  have hr2 :
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          IsRound1Good (resEmb E₁ ψ) ∧ ¬ IsRound2GoodΨ (resEmb E₁ ψ) ψ) : ℝ) ≤
        (n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) *
          (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) := by
    have hcond : ∀ f₁ : ↥E₁ ↪ Fin (auxN k n), IsRound1Good f₁ →
        (#((extBij E₁ f₁).filter fun ψ ↦ ¬ IsRound2GoodΨ (resEmb E₁ ψ) ψ) : ℝ) ≤
          ((n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2))) *
            (#(extBij E₁ f₁) : ℝ) := by
      intro f₁ hf₁
      have heq : (extBij E₁ f₁).filter (fun ψ ↦ ¬ IsRound2GoodΨ (resEmb E₁ ψ) ψ) =
          (extBij E₁ f₁).filter (fun ψ ↦ ¬ IsRound2GoodΨ f₁ ψ) := by
        ext ψ
        simp only [Finset.mem_filter, mem_extBij_iff]
        exact ⟨fun ⟨h, hp⟩ ↦ ⟨h, h ▸ hp⟩, fun ⟨h, hp⟩ ↦ ⟨h, h.symm ▸ hp⟩⟩
      rw [heq]
      exact round2_bad_card_le hk hn64 hI h1 hf₁
    exact card_filter_resEmb_and_le E₁ IsRound1Good (fun ψ ↦ ¬ IsRound2GoodΨ (resEmb E₁ ψ) ψ)
      (by positivity) hcond
  have hr3 :
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          IsRound1Good (resEmb E₁ ψ) ∧
            (IsRound2GoodΨ (resEmb E₁ ψ) ψ ∧ ¬ IsGoodBijection hk1 hI ψ)) : ℝ) ≤
        Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) *
          (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) := by
    have hcond : ∀ f₁ : ↥E₁ ↪ Fin (auxN k n), IsRound1Good f₁ →
        (#((extBij E₁ f₁).filter fun ψ ↦
            IsRound2GoodΨ (resEmb E₁ ψ) ψ ∧ ¬ IsGoodBijection hk1 hI ψ) : ℝ) ≤
          Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) * (#(extBij E₁ f₁) : ℝ) := by
      intro f₁ hf₁
      have heq :
          (extBij E₁ f₁).filter (fun ψ ↦
              IsRound2GoodΨ (resEmb E₁ ψ) ψ ∧ ¬ IsGoodBijection hk1 hI ψ) =
            (extBij E₁ f₁).filter (fun ψ ↦
              IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ) := by
        ext ψ
        simp only [Finset.mem_filter, mem_extBij_iff]
        exact ⟨fun ⟨h, hp⟩ ↦ ⟨h, h ▸ hp.1, hp.2⟩, fun ⟨h, hp⟩ ↦ ⟨h, h.symm ▸ hp.1, hp.2⟩⟩
      rw [heq]
      exact round3_bad_card_le hk hn64 hkn hI h1 hf₁ hk1
    exact card_filter_resEmb_and_le E₁ IsRound1Good
      (fun ψ ↦ IsRound2GoodΨ (resEmb E₁ ψ) ψ ∧ ¬ IsGoodBijection hk1 hI ψ)
      (by positivity) hcond
  rw [div_le_iff₀ hBpos]
  have hexp1 : Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) ≤
      Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hexp2 : Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) ≤
      Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hnk_le : (n : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
  have hsum_coeff :
      (n : ℝ) * Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) +
        (n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) +
        Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) ≤
      Real.exp (-(1 / 32768 : ℝ) * (n : ℝ) ^ 2) := by
    have h1 : (n : ℝ) * Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) ≤
        (n : ℝ) * Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)
    have h2 : (n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) ≤
        (n : ℝ) ^ k * Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) :=
      mul_le_mul hnk_le hexp2 (Real.exp_pos _).le (by positivity)
    have hfactor :
        ((n : ℝ) ^ k + (n : ℝ) + 1) * Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) ≤
          Real.exp (-(1 / 32768 : ℝ) * (n : ℝ) ^ 2) := by
      have hpoly := nat_pow_le_exp_of_le (k := k) (n := n) (by omega) hn
      have hmul := mul_le_mul_of_nonneg_right hpoly
        (Real.exp_pos (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2))).le
      rw [← Real.exp_add] at hmul
      refine hmul.trans_eq (congrArg Real.exp (by ring))
    linarith
  have htot :
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsGoodBijection hk1 hI ψ) : ℝ) ≤
        ((n : ℝ) * Real.exp (-((9 / 512 : ℝ) * (n : ℝ) ^ 3)) +
          (n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) +
          Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2))) *
          (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) := by
    linarith
  exact htot.trans (mul_le_mul_of_nonneg_right hsum_coeff hBpos.le)

/-- Uniform-measure form of `lem_random` stated on `ProbabilityTheory.uniformOn Set.univ`. -/
theorem lem_random_uniformOn {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          let _ : MeasurableSpace (AuxVertex k n I ≃ Fin (auxN k n)) := ⊤
          (uniformOn (Set.univ : Set (AuxVertex k n I ≃ Fin (auxN k n)))).real
              {ψ | ¬ IsGoodBijection (by omega) hI ψ} ≤
            Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := lem_random hk
  refine ⟨c₀, n₀, hc₀, fun n hn I hI h1 ↦ ?_⟩
  classical
  dsimp only
  let _ : MeasurableSpace (AuxVertex k n I ≃ Fin (auxN k n)) := ⊤
  have _ : MeasurableSingletonClass (AuxVertex k n I ≃ Fin (auxN k n)) := ⟨fun _ ↦ trivial⟩
  have hset : ({ψ : AuxVertex k n I ≃ Fin (auxN k n) |
      ¬ IsGoodBijection (by omega) hI ψ} : Set _) =
      ((Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
        ¬ IsGoodBijection (by omega) hI ψ : Finset _) : Set _) := by
    ext ψ; simp
  rw [hset, Finset.uniformOn_univ_real_finset]
  exact hbound hn hI h1 (by omega)

private lemma isRevGoodBijection_iff_isGoodBijection_trans_revPerm {k n : ℕ} {I : Finset ℕ}
    {hk : 1 ≤ k} {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) :
    IsRevGoodBijection hk hI ψ ↔ IsGoodBijection hk hI (ψ.trans Fin.revPerm) := by
  let R₁ := orderedAuxHypergraph hk hI ψ
  let R₂ := orderedAuxHypergraph hk hI (ψ.trans Fin.revPerm)
  have hrev_iso : ∀ (G : OrderedHypergraph.{0} k),
      OrdEmbeds G R₁ ↔ OrdEmbeds G.rev R₂ := by
    intro G
    let flipR : R₁.rev.V ≃o R₂.V :=
      { toEquiv := R₁.revEquiv
        map_rel_iff' := by
          intro a b
          change (ψ.trans Fin.revPerm) (R₁.revEquiv a) ≤ (ψ.trans Fin.revPerm) (R₁.revEquiv b) ↔
            a ≤ b
          change Fin.rev (ψ (OrderDual.ofDual a)) ≤ Fin.rev (ψ (OrderDual.ofDual b)) ↔
            ψ (OrderDual.ofDual b) ≤ ψ (OrderDual.ofDual a)
          exact Fin.rev_le_rev }
    have hR12 : OrdEmbeds R₁.rev R₂ := ordEmbeds_iff.mpr
      ⟨flipR.toOrderEmbedding, isOrdEmbed_iff.mpr fun e he ↦
        (OrderedHypergraph.mem_rev_edges_iff R₁ e).mp he⟩
    have hR21 : OrdEmbeds R₂ R₁.rev := by
      refine ordEmbeds_iff.mpr ⟨flipR.symm.toOrderEmbedding, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
      rw [OrderedHypergraph.mem_rev_edges_iff, Finset.map_map]
      have hmap : e.map (flipR.symm.toOrderEmbedding.toEmbedding.trans R₁.revEquiv.toEmbedding) =
          e := by
        ext x
        simp only [Finset.mem_map, Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact (flipR.apply_symm_apply y).symm ▸ hy
        · intro hx
          exact ⟨x, hx, flipR.apply_symm_apply x⟩
      change e.map (flipR.symm.toOrderEmbedding.toEmbedding.trans R₁.revEquiv.toEmbedding) ∈
        (auxHypergraph hk hI).edges
      rw [hmap]
      exact he
    constructor
    · intro h
      exact h.rev.trans hR12
    · intro h
      have h1 : OrdEmbeds G.rev.rev R₁.rev.rev := (h.trans hR21).rev
      let unrevG : G.V ↪o G.rev.rev.V :=
        { toEmbedding := (G.rev.revEquiv.trans G.revEquiv).symm.toEmbedding
          map_rel_iff' := Iff.rfl }
      let unrevR : R₁.rev.rev.V ↪o R₁.V :=
        { toEmbedding := (R₁.rev.revEquiv.trans R₁.revEquiv).toEmbedding
          map_rel_iff' := Iff.rfl }
      have hG_emb : OrdEmbeds G G.rev.rev := by
        refine ordEmbeds_iff.mpr ⟨unrevG, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
        rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
          Finset.map_map, Finset.map_map]
        have hcomp : unrevG.toEmbedding.trans
            (G.rev.revEquiv.toEmbedding.trans G.revEquiv.toEmbedding) =
            Function.Embedding.refl _ := by
          ext x
          exact (G.rev.revEquiv.trans G.revEquiv).apply_symm_apply x
        rwa [hcomp, Finset.map_refl]
      have hR_emb : OrdEmbeds R₁.rev.rev R₁ := by
        refine ordEmbeds_iff.mpr ⟨unrevR, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
        rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
          Finset.map_map] at he
        exact he
      exact (hG_emb.trans h1).trans hR_emb
  rw [isRevGoodBijection_iff, isGoodBijection_iff]
  constructor
  · rintro ⟨G, hG, hemb⟩
    exact ⟨G.rev, mem_revGFamily_iff.mp hG, (hrev_iso G).mp hemb⟩
  · rintro ⟨G, hG, hemb⟩
    have hemb' : OrdEmbeds G.rev.rev R₂ := by
      let rev2 : G.rev.rev.V ↪o G.V :=
        { toEmbedding := (G.rev.revEquiv.trans G.revEquiv).toEmbedding
          map_rel_iff' := Iff.rfl }
      refine OrdEmbeds.trans (ordEmbeds_iff.mpr ⟨rev2, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩) hemb
      rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
        Finset.map_map] at he
      exact he
    exact ⟨G.rev, rev_mem_revGFamily_of_mem_GFamily hG, (hrev_iso G.rev).mpr hemb'⟩

/-- Exact cardinality equality between bad bijections for $\mathcal{G}_I^{(k)}(n)$ and
$\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$, via composition with `Fin.revPerm`. -/
private theorem card_not_isRevGoodBijection_eq {k n : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦ ¬ IsRevGoodBijection hk hI ψ]
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦ ¬ IsGoodBijection hk hI ψ] :
    #(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
        ¬ IsRevGoodBijection hk hI ψ) =
      #(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
        ¬ IsGoodBijection hk hI ψ) := by
  refine Finset.card_bij (fun ψ _ ↦ ψ.trans Fin.revPerm) ?_ ?_ ?_
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← isRevGoodBijection_iff_isGoodBijection_trans_revPerm]
    exact hψ.2
  · intro ψ₁ _ ψ₂ _ hEq
    apply Equiv.ext
    intro v
    exact Fin.revPerm.injective (Equiv.congr_fun hEq v)
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ
    refine ⟨ψ.trans Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [isRevGoodBijection_iff_isGoodBijection_trans_revPerm]
      have hself : (ψ.trans Fin.revPerm).trans Fin.revPerm = ψ := by
        ext v; simp [Fin.revPerm]
      rw [hself]
      exact hψ.2
    · ext v; simp [Fin.revPerm]

/-- Reversed-family counterpart of `lem_random`: bad bijections for
$\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$ occur with fraction at most $\exp(-c_0 n^2)$. -/
theorem rem_random_rev {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          ∀ (hk1 : 1 ≤ k) [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
              ¬ IsRevGoodBijection hk1 hI ψ],
            (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
                ¬ IsRevGoodBijection hk1 hI ψ) : ℝ) /
              (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) ≤
              Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := lem_random hk
  refine ⟨c₀, n₀, hc₀, fun n hn I hI h1 hk1 _ ↦ ?_⟩
  classical
  rw [card_not_isRevGoodBijection_eq]
  exact hbound hn hI h1 hk1

/-- Uniform-measure form of `rem_random_rev`. -/
theorem rem_random_rev_uniformOn {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          let _ : MeasurableSpace (AuxVertex k n I ≃ Fin (auxN k n)) := ⊤
          (uniformOn (Set.univ : Set (AuxVertex k n I ≃ Fin (auxN k n)))).real
              {ψ | ¬ IsRevGoodBijection (by omega) hI ψ} ≤
            Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := rem_random_rev hk
  refine ⟨c₀, n₀, hc₀, fun n hn I hI h1 ↦ ?_⟩
  classical
  dsimp only
  let _ : MeasurableSpace (AuxVertex k n I ≃ Fin (auxN k n)) := ⊤
  have _ : MeasurableSingletonClass (AuxVertex k n I ≃ Fin (auxN k n)) := ⟨fun _ ↦ trivial⟩
  have hset : ({ψ : AuxVertex k n I ≃ Fin (auxN k n) |
      ¬ IsRevGoodBijection (by omega) hI ψ} : Set _) =
      ((Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
        ¬ IsRevGoodBijection (by omega) hI ψ : Finset _) : Set _) := by
    ext ψ; simp
  rw [hset, Finset.uniformOn_univ_real_finset]
  exact hbound hn hI h1 (by omega)

private noncomputable def embFactorEquiv {V : Type*} [Fintype V] {N M : ℕ}
    (hcard : Fintype.card V = N) :
    (V ↪ Fin M) ≃ ↥((Finset.univ : Finset (Fin M)).powersetCard N) × (V ≃ Fin N) where
  toFun φ :=
    let S : Finset (Fin M) := Finset.univ.map φ
    have hS : S ∈ (Finset.univ : Finset (Fin M)).powersetCard N :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, hcard]⟩
    let ordIso : Fin N ≃o ↥S := S.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2
    let bij : V ≃ Fin N :=
      (Equiv.ofBijective (fun v ↦ (⟨φ v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩ : ↥S))
        ⟨fun _ _ h ↦ φ.injective (Subtype.mk.inj h), fun y ↦ by
          rcases Finset.mem_map.mp y.2 with ⟨v, _, hv⟩
          exact ⟨v, Subtype.ext hv⟩⟩).trans ordIso.symm.toEquiv
    (⟨S, hS⟩, bij)
  invFun p :=
    let ordEmb : Fin N ↪o Fin M := p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2
    p.2.toEmbedding.trans ordEmb.toEmbedding
  left_inv φ := by
    apply Function.Embedding.ext
    intro v
    have hScard : #(Finset.univ.map φ) = N := by
      rw [Finset.card_map, Finset.card_univ, hcard]
    have hv : φ v ∈ Finset.univ.map φ := Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
    change ((Finset.univ.map φ).orderEmbOfFin hScard
      (((Finset.univ.map φ).orderIsoOfFin hScard).symm ⟨φ v, hv⟩)) = φ v
    have h1 := ((Finset.univ.map φ).orderIsoOfFin hScard).apply_symm_apply ⟨φ v, hv⟩
    exact congrArg Subtype.val h1
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, ψ⟩
    have hScard : #S = N := (Finset.mem_powersetCard.mp hS).2
    have himg : Finset.univ.map (ψ.toEmbedding.trans (S.orderEmbOfFin hScard).toEmbedding) = S := by
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨v, rfl⟩
        exact (S.orderIsoOfFin hScard (ψ v)).2
      · intro hy
        let i : Fin N := (S.orderIsoOfFin hScard).symm ⟨y, hy⟩
        refine ⟨ψ.symm i, ?_⟩
        rw [ψ.apply_symm_apply]
        exact congrArg Subtype.val ((S.orderIsoOfFin hScard).apply_symm_apply ⟨y, hy⟩)
    apply Prod.ext
    · exact Subtype.ext himg
    · apply Equiv.ext
      intro v
      have hcast : ∀ (S' : Finset (Fin M)) (hS' : #S' = N) (heq : S = S')
          (hmem : (S.orderEmbOfFin hScard) (ψ v) ∈ S'),
          (S'.orderIsoOfFin hS').symm ⟨(S.orderEmbOfFin hScard) (ψ v), hmem⟩ = ψ v := by
        rintro _ hS' rfl hmem
        have hpt : (⟨(S.orderEmbOfFin hScard) (ψ v), hmem⟩ : ↥S) = S.orderIsoOfFin hScard (ψ v) :=
          Subtype.ext rfl
        rw [hpt]
        exact (S.orderIsoOfFin hScard).symm_apply_apply (ψ v)
      exact hcast _ _ himg.symm _

private lemma orderedAuxHypergraphEmb_iso_iff {k n M : ℕ} {I : Finset ℕ}
    {hk : 1 ≤ k} {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    (hcard : Fintype.card (AuxVertex k n I) = auxN k n) (φ : AuxVertex k n I ↪ Fin M)
    (G : OrderedHypergraph.{0} k) :
    OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ) ↔
      OrdEmbeds G (orderedAuxHypergraph hk hI (embFactorEquiv hcard φ).2) := by
  let ψ := (embFactorEquiv hcard φ).2
  let S := (embFactorEquiv hcard φ).1
  have hScard : #S.1 = auxN k n := (Finset.mem_powersetCard.mp S.2).2
  have hφ_eq : ∀ v, φ v = S.1.orderEmbOfFin hScard (ψ v) := fun v ↦
    (congrArg (fun g : AuxVertex k n I ↪ Fin M ↦ g v) ((embFactorEquiv hcard).left_inv φ)).symm
  have hord : ∀ a b : AuxVertex k n I, ψ a ≤ ψ b ↔ φ a ≤ φ b := by
    intro a b
    rw [hφ_eq a, hφ_eq b]
    exact (S.1.orderEmbOfFin hScard).le_iff_le.symm
  let R₁ := orderedAuxHypergraphEmb hk hI φ
  let R₂ := orderedAuxHypergraph hk hI ψ
  let id12 : R₁.V ↪o R₂.V :=
    { toEmbedding := Function.Embedding.refl _
      map_rel_iff' := by intro a b; exact hord a b }
  let id21 : R₂.V ↪o R₁.V :=
    { toEmbedding := Function.Embedding.refl _
      map_rel_iff' := by intro a b; exact (hord a b).symm }
  have h12 : OrdEmbeds R₁ R₂ := by
    refine ordEmbeds_iff.mpr ⟨id12, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
    have hmap : e.map id12.toEmbedding = e := Finset.map_refl
    exact hmap.symm ▸ he
  have h21 : OrdEmbeds R₂ R₁ := by
    refine ordEmbeds_iff.mpr ⟨id21, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
    have hmap : e.map id21.toEmbedding = e := Finset.map_refl
    exact hmap.symm ▸ he
  exact ⟨fun h ↦ h.trans h12, fun h ↦ h.trans h21⟩

private lemma card_not_isGoodInjection_ratio_eq {k n M : ℕ} {I : Finset ℕ}
    {hk : 1 ≤ k} {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    (hcard : Fintype.card (AuxVertex k n I) = auxN k n) (hM : auxN k n ≤ M)
    (P : OrderedHypergraph.{0} k → Prop)
    [DecidablePred fun φ : AuxVertex k n I ↪ Fin M ↦
      ¬ ∃ G, P G ∧ OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ)]
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
      ¬ ∃ G, P G ∧ OrdEmbeds G (orderedAuxHypergraph hk hI ψ)] :
    (#(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
        ¬ ∃ G, P G ∧ OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ)) : ℝ) /
      (Fintype.card (AuxVertex k n I ↪ Fin M) : ℝ) =
      (#(Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ ∃ G, P G ∧ OrdEmbeds G (orderedAuxHypergraph hk hI ψ)) : ℝ) /
        (Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) : ℝ) := by
  let e := embFactorEquiv (M := M) hcard
  let Psets := (Finset.univ : Finset (Fin M)).powersetCard (auxN k n)
  let Bψ := Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
    ¬ ∃ G, P G ∧ OrdEmbeds G (orderedAuxHypergraph hk hI ψ)
  have hnum : #(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
        ¬ ∃ G, P G ∧ OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ)) =
      #Psets * #Bψ := by
    have hprod_card : #((Finset.univ : Finset ↥Psets) ×ˢ Bψ) = #Psets * #Bψ := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
    rw [← hprod_card]
    refine Finset.card_bij (fun φ _ ↦ e φ) ?_ ?_ ?_
    · intro φ hφ
      have hbad := (Finset.mem_filter.mp hφ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro ⟨G, hPG, hemb⟩
      exact hbad ⟨G, hPG, (orderedAuxHypergraphEmb_iso_iff hcard φ G).mpr hemb⟩
    · intro φ₁ _ φ₂ _ hEq; exact e.injective hEq
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hpB⟩
      have hbad := (Finset.mem_filter.mp hpB).2
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      intro ⟨G, hPG, hemb⟩
      have hemb' := (orderedAuxHypergraphEmb_iso_iff hcard (e.symm p) G).mp hemb
      rw [e.apply_symm_apply] at hemb'
      exact hbad ⟨G, hPG, hemb'⟩
  have hden : Fintype.card (AuxVertex k n I ↪ Fin M) =
      #Psets * Fintype.card (AuxVertex k n I ≃ Fin (auxN k n)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  have hPpos : (0 : ℝ) < #Psets := by
    have : 0 < M.choose (auxN k n) := Nat.choose_pos hM
    have hPcard : #Psets = M.choose (auxN k n) := by
      dsimp [Psets]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hPcard]
    exact Nat.cast_pos.mpr this
  rw [hnum, hden]
  push_cast
  exact mul_div_mul_left _ _ hPpos.ne'

/-- Uniform random injection bound (forward family): for $M \ge N$, the fraction of injections
$\varphi : V(R) \hookrightarrow \mathrm{Fin}\,M$ failing `IsGoodInjection` equals the bad-bijection
fraction and is at most $\exp(-c_0 n^2)$. -/
theorem rem_random_inj {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n M : ℕ⦄, n₀ ≤ n → auxN k n ≤ M →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          ∀ (hk1 : 1 ≤ k) [DecidablePred fun φ : AuxVertex k n I ↪ Fin M ↦
              ¬ IsGoodInjection hk1 hI φ],
            (#(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
                ¬ IsGoodInjection hk1 hI φ) : ℝ) /
              (Fintype.card (AuxVertex k n I ↪ Fin M) : ℝ) ≤
              Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := lem_random hk
  refine ⟨c₀, max n₀ 1, hc₀, fun n M hn hM I hI h1 hk1 instDec ↦ ?_⟩
  classical
  have hcardV : Fintype.card (AuxVertex k n I) = auxN k n :=
    card_auxVertex (le_trans (le_max_right n₀ 1) hn) hI h1
  have hdecEq :
      (@Finset.filter _ (fun φ : AuxVertex k n I ↪ Fin M ↦
          ¬ IsGoodInjection hk1 hI φ) instDec Finset.univ) =
        Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
          ¬ ∃ G, G ∈ GFamily.{0} k n I ∧ OrdEmbeds G (orderedAuxHypergraphEmb hk1 hI φ) := by
    ext φ; simp [isGoodInjection_iff]
  rw [hdecEq, card_not_isGoodInjection_ratio_eq (M := M) (hk := hk1) (hI := hI) hcardV hM
    (· ∈ GFamily.{0} k n I)]
  have hdecEq2 :
      (Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ ∃ G, G ∈ GFamily.{0} k n I ∧ OrdEmbeds G (orderedAuxHypergraph hk1 hI ψ)) =
        Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsGoodBijection hk1 hI ψ := by
    ext ψ; simp [isGoodBijection_iff]
  rw [hdecEq2]
  exact hbound (le_trans (le_max_left n₀ 1) hn) hI h1 hk1

/-- Uniform-measure form of `rem_random_inj`. -/
theorem rem_random_inj_uniformOn {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n M : ℕ⦄, n₀ ≤ n → auxN k n ≤ M →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          let _ : MeasurableSpace (AuxVertex k n I ↪ Fin M) := ⊤
          (uniformOn (Set.univ : Set (AuxVertex k n I ↪ Fin M))).real
              {φ | ¬ IsGoodInjection (by omega) hI φ} ≤
            Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := rem_random_inj hk
  refine ⟨c₀, n₀, hc₀, fun n M hn hM I hI h1 ↦ ?_⟩
  classical
  dsimp only
  let _ : MeasurableSpace (AuxVertex k n I ↪ Fin M) := ⊤
  have _ : MeasurableSingletonClass (AuxVertex k n I ↪ Fin M) := ⟨fun _ ↦ trivial⟩
  have hset : ({φ : AuxVertex k n I ↪ Fin M | ¬ IsGoodInjection (by omega) hI φ} : Set _) =
      ((Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
        ¬ IsGoodInjection (by omega) hI φ : Finset _) : Set _) := by
    ext φ; simp
  rw [hset, Finset.uniformOn_univ_real_finset]
  exact hbound hn hM hI h1 (by omega)

/-- Uniform random injection bound (reversed family): for $M \ge N$, the fraction of injections
$\varphi : V(R) \hookrightarrow \mathrm{Fin}\,M$ failing `IsRevGoodInjection` is at most
$\exp(-c_0 n^2)$. -/
theorem rem_random_rev_inj {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n M : ℕ⦄, n₀ ≤ n → auxN k n ≤ M →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          ∀ (hk1 : 1 ≤ k) [DecidablePred fun φ : AuxVertex k n I ↪ Fin M ↦
              ¬ IsRevGoodInjection hk1 hI φ],
            (#(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
                ¬ IsRevGoodInjection hk1 hI φ) : ℝ) /
              (Fintype.card (AuxVertex k n I ↪ Fin M) : ℝ) ≤
              Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := rem_random_rev hk
  refine ⟨c₀, max n₀ 1, hc₀, fun n M hn hM I hI h1 hk1 instDec ↦ ?_⟩
  classical
  have hcardV : Fintype.card (AuxVertex k n I) = auxN k n :=
    card_auxVertex (le_trans (le_max_right n₀ 1) hn) hI h1
  have hdecEq :
      (@Finset.filter _ (fun φ : AuxVertex k n I ↪ Fin M ↦
          ¬ IsRevGoodInjection hk1 hI φ) instDec Finset.univ) =
        Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
          ¬ ∃ G, G ∈ revGFamily.{0} k n I ∧ OrdEmbeds G (orderedAuxHypergraphEmb hk1 hI φ) := by
    ext φ; simp [isRevGoodInjection_iff]
  rw [hdecEq, card_not_isGoodInjection_ratio_eq (M := M) (hk := hk1) (hI := hI) hcardV hM
    (· ∈ revGFamily.{0} k n I)]
  have hdecEq2 :
      (Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ ∃ G, G ∈ revGFamily.{0} k n I ∧ OrdEmbeds G (orderedAuxHypergraph hk1 hI ψ)) =
        Finset.univ.filter fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
          ¬ IsRevGoodBijection hk1 hI ψ := by
    ext ψ; simp [isRevGoodBijection_iff]
  rw [hdecEq2]
  exact hbound (le_trans (le_max_left n₀ 1) hn) hI h1 hk1

/-- Uniform-measure form of `rem_random_rev_inj`. -/
theorem rem_random_rev_inj_uniformOn {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ ⦃n M : ℕ⦄, n₀ ≤ n → auxN k n ≤ M →
        ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)), 1 ∈ I →
          let _ : MeasurableSpace (AuxVertex k n I ↪ Fin M) := ⊤
          (uniformOn (Set.univ : Set (AuxVertex k n I ↪ Fin M))).real
              {φ | ¬ IsRevGoodInjection (by omega) hI φ} ≤
            Real.exp (-c₀ * (n : ℝ) ^ 2) := by
  obtain ⟨c₀, n₀, hc₀, hbound⟩ := rem_random_rev_inj hk
  refine ⟨c₀, n₀, hc₀, fun n M hn hM I hI h1 ↦ ?_⟩
  classical
  dsimp only
  let _ : MeasurableSpace (AuxVertex k n I ↪ Fin M) := ⊤
  have _ : MeasurableSingletonClass (AuxVertex k n I ↪ Fin M) := ⟨fun _ ↦ trivial⟩
  have hset : ({φ : AuxVertex k n I ↪ Fin M | ¬ IsRevGoodInjection (by omega) hI φ} : Set _) =
      ((Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin M ↦
        ¬ IsRevGoodInjection (by omega) hI φ : Finset _) : Set _) := by
    ext φ; simp
  rw [hset, Finset.uniformOn_univ_real_finset]
  exact hbound hn hM hI h1 (by omega)

end RandomBijections

end Papers.arxiv_2603_06799
