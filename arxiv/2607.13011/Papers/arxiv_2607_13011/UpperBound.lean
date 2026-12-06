module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13011.Defs
import Papers.arxiv_2607_13011.ContainerLemma
import Papers.arxiv_2607_13011.HypergeometricBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on Sample Complexity (Theorem 1)

Proof of **Theorem 1** (`thm1`, `main.tex:158-161, 511-543`) of Grigorescu–Nasa–Seth
(`arXiv:2607.13011`): the natural vertex-sampling tester that draws a uniform random sample
`S ⊆ V` of size `s` without replacement and tests whether `H[S]` contains a `ρ`-independent set
is a bounded-error `ε`-tester for the `ρ`-independent set property in `q`-uniform hypergraphs
(`q ≥ 2`) with sample complexity
`O((q ρ^(2q-3) / (ε^2 (q-2)!^2)) * ln^3(e^9 ρ^(q-1) / (ε (q-1)!)))`.

## Main definitions

* `Papers.arxiv_2607_13011.coreSampleSize`: exact sample size
  `⌈4096 * (q ρ^(2q-3) / (ε^2 (q-2)!^2)) * ln^3(ρ^(q-1) / (ε (q-1)!))⌉₊` in the non-trivial
  small-`ε` regime (`main.tex:514`).
* `Papers.arxiv_2607_13011.testerSampleSize`: universal sample size handling all `ε > 0`
  (reducing to `ε' = e^{-9} ε` per `main.tex:461` and capping at `|V|` per Footnote 3).

## Main results

* `Papers.arxiv_2607_13011.naturalTester_completeness`: acceptance probability `≥ 1 / 16`
  whenever `H` has a `ρ n`-independent set (`main.tex:516`).
* `Papers.arxiv_2607_13011.naturalTester_soundness_core`: acceptance probability `≤ 1 / 32`
  (and `< 1 / 3`) in the small-`ε` regime (`main.tex:518-542`).
* `Papers.arxiv_2607_13011.sampleComplexity_upperBound`: Theorem 1 (`thm1`, `main.tex:158-161`)
  for all `q ≥ 2`, `ρ ∈ (0, 1)`, `ε > 0`, and finite nonempty vertex types `V`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2607_13011

/-! ### Subset-Intersection Hypergeometric Bridge and Double-Counting Union Bound -/

/-- Exact bridge from uniform `s`-subset intersection counts to `hypergeometricMeasure`. -/
theorem card_filter_powersetCard_inter_ge_div {V : Type*} [DecidableEq V]
    (U A : Finset V) (s ϑ : ℕ) :
    (((U.powersetCard s).filter fun S ↦ ϑ ≤ (S ∩ A).card).card : ℝ) /
        (U.card.choose s : ℝ) =
      (hypergeometricMeasure U.card (U ∩ A).card s).real {k : ℕ | (ϑ : ℝ) ≤ (k : ℝ)} := by
  let _ : MeasurableSpace (Finset V) := ⊤
  have _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  have hmap := Finset.map_card_inter_uniformOn_powersetCard U A s
  rw [← hmap]
  have hmeas : MeasurableSet {k : ℕ | (ϑ : ℝ) ≤ (k : ℝ)} := MeasurableSet.of_discrete
  rw [Finset.measureReal_map_uniformOn_finset_apply (U.powersetCard s) (fun S ↦ (S ∩ A).card)
    hmeas, Finset.card_powersetCard]
  have hfilt : (U.powersetCard s).filter (fun S ↦ ϑ ≤ (S ∩ A).card) =
      (U.powersetCard s).filter (fun S ↦ (S ∩ A).card ∈ {k : ℕ | (ϑ : ℝ) ≤ (k : ℝ)}) := by
    ext S
    simp
  rw [hfilt]

/-- Double-counting union bound for the event that a uniform `s`-subset `S ⊆ V` contains a
`t'`-subset `F ⊆ S` satisfying `good F` together with at least `ϑ` additional vertices in `C F`. -/
theorem sampleProb_exists_fingerprint_le {V : Type*} [Fintype V] [DecidableEq V]
    {t' s : ℕ} (ht's : t' ≤ s) (hsn : s ≤ Fintype.card V)
    (good : Finset V → Prop) (C : Finset V → Finset V) (ϑ : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    [DecidablePred fun S : Finset V ↦
      ∃ F ∈ S.powersetCard t', good F ∧ ϑ ≤ ((S \ F) ∩ C F).card]
    (hp : ∀ F ∈ (Finset.univ : Finset V).powersetCard t', good F →
      (hypergeometricMeasure (Fintype.card V - t')
        (((Finset.univ : Finset V) \ F) ∩ C F).card (s - t')).real
        {k : ℕ | (ϑ : ℝ) ≤ (k : ℝ)} ≤ p) :
    ((((Finset.univ : Finset V).powersetCard s).filter fun S ↦
        ∃ F ∈ S.powersetCard t', good F ∧ ϑ ≤ ((S \ F) ∩ C F).card).card : ℝ) /
      ((Fintype.card V).choose s : ℝ) ≤
      (s.choose t' : ℝ) * p := by
  classical
  set n := Fintype.card V
  set BadS := ((Finset.univ : Finset V).powersetCard s).filter fun S ↦
    ∃ F ∈ S.powersetCard t', good F ∧ ϑ ≤ ((S \ F) ∩ C F).card
  set GoodF := ((Finset.univ : Finset V).powersetCard t').filter good
  have hcover : BadS ⊆ GoodF.biUnion fun F ↦
      ((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
        fun S' ↦ ϑ ≤ (S' ∩ C F).card).image (· ∪ F) := by
    intro S hS
    obtain ⟨hSpow, F, hFpow, hgoodF, hcard⟩ := mem_filter.mp hS
    obtain ⟨hFS, hFcard⟩ := mem_powersetCard.mp hFpow
    obtain ⟨_, hScard⟩ := mem_powersetCard.mp hSpow
    rw [mem_biUnion]
    refine ⟨F, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ F, hFcard⟩, hgoodF⟩, ?_⟩
    rw [mem_image]
    refine ⟨S \ F, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, hcard⟩, sdiff_union_of_subset hFS⟩
    · intro x hx
      rw [mem_sdiff] at hx ⊢
      exact ⟨mem_univ x, hx.2⟩
    · rw [card_sdiff_of_subset hFS, hScard, hFcard]
  have hcard_le : (BadS.card : ℝ) ≤
      ∑ F ∈ GoodF,
        (((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
          fun S' ↦ ϑ ≤ (S' ∩ C F).card).card : ℝ) := by
    have hnat : BadS.card ≤ ∑ F ∈ GoodF,
        ((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
          fun S' ↦ ϑ ≤ (S' ∩ C F).card).card := by
      calc
        BadS.card
            ≤ (GoodF.biUnion fun F ↦
                ((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
                  fun S' ↦ ϑ ≤ (S' ∩ C F).card).image (· ∪ F)).card := card_le_card hcover
        _ ≤ ∑ F ∈ GoodF,
              (((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
                fun S' ↦ ϑ ≤ (S' ∩ C F).card).image (· ∪ F)).card := card_biUnion_le
        _ ≤ ∑ F ∈ GoodF,
              ((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
                fun S' ↦ ϑ ≤ (S' ∩ C F).card).card :=
          Finset.sum_le_sum fun _ _ ↦ card_image_le
    exact_mod_cast hnat
  have hterm : ∀ F ∈ GoodF,
      (((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
        fun S' ↦ ϑ ≤ (S' ∩ C F).card).card : ℝ) ≤
      ((n - t').choose (s - t') : ℝ) * p := by
    intro F hF
    obtain ⟨hFpow, hgoodF⟩ := mem_filter.mp hF
    have hFcard : F.card = t' := (mem_powersetCard.mp hFpow).2
    have hUcard : ((Finset.univ : Finset V) \ F).card = n - t' := by
      rw [card_sdiff_of_subset (subset_univ F), card_univ, hFcard]
    have hbridge := card_filter_powersetCard_inter_ge_div ((Finset.univ : Finset V) \ F) (C F)
      (s - t') ϑ
    rw [hUcard] at hbridge
    have hch_pos : (0 : ℝ) < ((n - t').choose (s - t') : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hle : (((((Finset.univ : Finset V) \ F).powersetCard (s - t')).filter
        fun S' ↦ ϑ ≤ (S' ∩ C F).card).card : ℝ) / ((n - t').choose (s - t') : ℝ) ≤ p := by
      rw [hbridge]
      exact hp F hFpow hgoodF
    rw [mul_comm]
    exact (div_le_iff₀ hch_pos).mp hle
  have hsum_le : (BadS.card : ℝ) ≤ (n.choose t' : ℝ) * ((n - t').choose (s - t') : ℝ) * p := by
    have h1 : (BadS.card : ℝ) ≤ ∑ _F ∈ GoodF, ((n - t').choose (s - t') : ℝ) * p :=
      hcard_le.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hG_le : (GoodF.card : ℝ) ≤ (n.choose t' : ℝ) := by
      have : GoodF.card ≤ ((Finset.univ : Finset V).powersetCard t').card :=
        card_le_card (filter_subset _ _)
      rw [card_powersetCard, card_univ] at this
      exact_mod_cast this
    calc
      (BadS.card : ℝ) ≤ (GoodF.card : ℝ) * (((n - t').choose (s - t') : ℝ) * p) := h1
      _ ≤ (n.choose t' : ℝ) * (((n - t').choose (s - t') : ℝ) * p) :=
        mul_le_mul_of_nonneg_right hG_le (by positivity)
      _ = (n.choose t' : ℝ) * ((n - t').choose (s - t') : ℝ) * p := by ring
  have hchoose_id : (n.choose s : ℝ) * (s.choose t' : ℝ) =
      (n.choose t' : ℝ) * ((n - t').choose (s - t') : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) ht's)
  have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  rw [div_le_iff₀ hns_pos]
  calc
    (BadS.card : ℝ) ≤ (n.choose t' : ℝ) * ((n - t').choose (s - t') : ℝ) * p := hsum_le
    _ = (s.choose t' : ℝ) * p * (n.choose s : ℝ) := by
      rw [← hchoose_id]; ring

/-! ### Completeness of the Natural Tester (`main.tex:516`) -/

/-- **Completeness of the natural tester** (`main.tex:516`): if `H` has an independent set of size
at least `ρ n`, then for any sample size `s ≤ n`, the natural tester `naturalIndepAccept ρ`
accepts with probability at least `1 / 16` (and `1` when `s = n`). -/
theorem naturalTester_completeness {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) {ρ : ℝ} {s : ℕ} (hs : s ≤ Fintype.card V)
    (hH : HasRhoIndepSet H ρ) :
    (1 / 16 : ℝ) ≤ sampleAcceptProb H s (naturalIndepAccept ρ) := by
  classical
  set n := Fintype.card V
  by_cases hsn : s = n
  · subst hsn
    have huniv_only : ((Finset.univ : Finset V).powersetCard n).filter
        (fun S ↦ naturalIndepAccept ρ S (H.induce S)) = {Finset.univ} := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
      constructor
      · intro h; exact Finset.eq_univ_of_card S h.1
      · rintro rfl
        exact ⟨card_univ, by
          simpa [naturalIndepAccept_univ, UniformHypergraph.induce_univ] using hH⟩
    have hprob1 : sampleAcceptProb H n (naturalIndepAccept ρ) = 1 := by
      rw [sampleAcceptProb_eq_card_div, huniv_only, card_singleton, Nat.choose_self,
        Nat.cast_one, div_one]
    linarith
  · have hlt : s < n := lt_of_le_of_ne hs hsn
    obtain ⟨I, hI, hIcard⟩ := hasRhoIndepSet_iff.mp hH
    have hmono : sampleAcceptProb H s (fun S _ ↦ ⌊ρ * (s : ℝ)⌋₊ ≤ (S ∩ I).card) ≤
        sampleAcceptProb H s (naturalIndepAccept ρ) := by
      apply sampleAcceptProb_mono
      intro S hS hcap
      have hScard : S.card = s := (mem_powersetCard.mp hS).2
      rw [naturalIndepAccept_of_lt (by omega : S.card < Fintype.card V), hScard]
      refine ⟨S ∩ I, inter_subset_left, ?_, hcap⟩
      rw [UniformHypergraph.isStrongIndep_iff] at hI ⊢
      intro e he hsub
      exact hI e (UniformHypergraph.mem_induce_edges_iff.mp he).1 (hsub.trans inter_subset_right)
    have hbridge := card_filter_powersetCard_inter_ge_div (Finset.univ : Finset V) I s
      ⌊ρ * (s : ℝ)⌋₊
    have hprob_eq : sampleAcceptProb H s (fun S _ ↦ ⌊ρ * (s : ℝ)⌋₊ ≤ (S ∩ I).card) =
        (hypergeometricMeasure n I.card s).real {k : ℕ | (⌊ρ * (s : ℝ)⌋₊ : ℝ) ≤ (k : ℝ)} := by
      rw [sampleAcceptProb_eq_card_div]
      simpa [n, card_univ, univ_inter] using hbridge
    have hI_le_n : I.card ≤ n := card_le_univ I
    have hmean_ge : ρ * (s : ℝ) ≤ (s : ℝ) * (I.card : ℝ) / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [le_div_iff₀ hn_pos]
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
      nlinarith
    have hfloor_le : ⌊ρ * (s : ℝ)⌋₊ ≤ ⌊(s : ℝ) * (I.card : ℝ) / (n : ℝ)⌋₊ :=
      Nat.floor_mono hmean_ge
    have hsub : {k : ℕ | (⌊(s : ℝ) * (I.card : ℝ) / (n : ℝ)⌋₊ : ℝ) ≤ (k : ℝ)} ⊆
        {k : ℕ | (⌊ρ * (s : ℝ)⌋₊ : ℝ) ≤ (k : ℝ)} := by
      intro k hk
      have hcast : (⌊ρ * (s : ℝ)⌋₊ : ℝ) ≤ (⌊(s : ℝ) * (I.card : ℝ) / (n : ℝ)⌋₊ : ℝ) :=
        Nat.cast_le.mpr hfloor_le
      exact hcast.trans hk
    let _ : IsProbabilityMeasure (hypergeometricMeasure n I.card s) :=
      isProbabilityMeasure_hypergeometricMeasure hI_le_n hs
    have h16 := hypergeometric_ge_floor_mean_ge_one_sixteenth hI_le_n hs
    have htail_ge : (1 / 16 : ℝ) ≤
        (hypergeometricMeasure n I.card s).real {k : ℕ | (⌊ρ * (s : ℝ)⌋₊ : ℝ) ≤ (k : ℝ)} :=
      h16.trans (measureReal_mono hsub)
    linarith

/-! ### Sample Size Definitions and Soundness of the Natural Tester (`main.tex:518-542`) -/

/-- Exact sample complexity in the small-`ε` regime (`main.tex:514`) with explicit universal
constant `4096`:
`⌈4096 * (q * ρ^(2q-3) / (ε^2 * (q-2)!^2)) * ln^3(ρ^(q-1) / (ε * (q-1)!))⌉₊`
written in terms of `r = q - 1` (`q = r + 1 ≥ 2`). -/
noncomputable def coreSampleSize (r : ℕ) (ρ ε : ℝ) : ℕ :=
  ⌈4096 * (((r + 1 : ℕ) : ℝ) * ρ ^ (2 * r - 1) / (ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2)) *
    (Real.log (ρ ^ r / (ε * (r.factorial : ℝ)))) ^ 3⌉₊

/-- Universal sample complexity handling all `ε > 0` by applying the `ε' = e^{-9} ε` reduction
from `main.tex:461` and capping at `n = |V|` (Footnote 3). -/
noncomputable def testerSampleSize (r : ℕ) (ρ ε : ℝ) (n : ℕ) : ℕ :=
  min n (coreSampleSize r ρ (Real.exp (-9) * ε))

/-- **Soundness of the natural tester in the small-`ε` regime** (`main.tex:518-542`):
for `q = r + 1 ≥ 2`, `0 < ρ < 1`, `0 < ε < exp (-8) * ρ^r / r!`, and any `ε`-far hypergraph `H`
on `n` vertices, taking `s = min n (coreSampleSize r ρ ε)` guarantees acceptance probability
`≤ 1 / 32` (and `< 1 / 3`). -/
theorem naturalTester_soundness_core {r : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hV : 0 < Fintype.card V)
    (hε_small : ε < Real.exp (-8) * ρ ^ r / (r.factorial : ℝ))
    (hfar : IsFarFromRhoIndep H ρ ε) :
    sampleAcceptProb H (min (Fintype.card V) (coreSampleSize r ρ ε)) (naturalIndepAccept ρ) ≤
      1 / 32 := by
  classical
  set n := Fintype.card V
  let q := r + 1
  set s₀ := coreSampleSize r ρ ε
  set s := min n s₀
  by_cases hns : n ≤ s₀
  · -- Full inspection s = n: since H is ε-far, ¬ HasRhoIndepSet H ρ, so acceptance prob is 0!
    have hs_eq : s = n := min_eq_left hns
    rw [hs_eq]
    have hnot : ¬ HasRhoIndepSet H ρ :=
      fun h ↦ not_isFarFromRhoIndep_of_hasRhoIndepSet hV hε0 h hfar
    have hemp : ((Finset.univ : Finset V).powersetCard n).filter
        (fun S ↦ naturalIndepAccept ρ S (H.induce S)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨hSpow, hacc⟩ := mem_filter.mp hS
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (mem_powersetCard.mp hSpow).2
      subst hSuniv
      rw [naturalIndepAccept_univ, UniformHypergraph.induce_univ] at hacc
      exact hnot hacc
    have hprob0 : sampleAcceptProb H n (naturalIndepAccept ρ) = 0 := by
      rw [sampleAcceptProb_eq_card_div, hemp, card_empty, Nat.cast_zero, zero_div]
    linarith
  have hs_lt_n : s₀ < n := lt_of_not_ge hns
  have hs_eq : s = s₀ := min_eq_right hs_lt_n.le
  rw [hs_eq]
  set R : ℝ := ρ ^ r / (ε * (r.factorial : ℝ))
  set L : ℝ := Real.log R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hrm1_fac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by positivity
  have hq_fac_pos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have hr_fac_eq : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm 1 k, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  -- Core inequalities on R and L
  have hR_gt : Real.exp 8 < R := by
    have h1 : ε * (r.factorial : ℝ) < Real.exp (-8) * ρ ^ r :=
      (lt_div_iff₀ hr_fac_pos).mp hε_small
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp 8 := Real.exp_pos 8
    have h2 : Real.exp 8 * (ε * (r.factorial : ℝ)) < ρ ^ r := by
      have hmul := mul_lt_mul_of_pos_left h1 hexp_pos
      have hcancel : Real.exp 8 * ((Real.exp 8)⁻¹ * ρ ^ r) = ρ ^ r := by
        rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul]
      linarith
    exact (lt_div_iff₀ (by positivity)).mpr h2
  have hR_pos : 0 < R := (Real.exp_pos 8).trans hR_gt
  have hL_gt8 : 8 < L := by
    have := Real.log_lt_log (Real.exp_pos 8) hR_gt
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have he8_gt : (256 : ℝ) ≤ Real.exp 8 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
      rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h1 8
    norm_num at h2
    exact h2
  have hR_gt256 : 256 < R := he8_gt.trans_lt hR_gt
  have hR2_ge : (256 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR_gt256.le 2
  have hL2_ge : (8 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_gt8.le 2
  have hL3_ge : (8 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL_gt8.le 3
  -- Non-triviality bound: ε < 2 ρ^q / q!, giving q / (2 ρ) < R
  have hε_nontriv : ε < 2 * ρ ^ q / (q.factorial : ℝ) :=
    eps_lt_two_mul_rho_pow_div_factorial (by omega : 2 ≤ q) hρ0 hρ1 hV hfar
  have hq_div_2ρ_lt_R : (q : ℝ) / (2 * ρ) < R := by
    have hq_fac : (q.factorial : ℝ) = (q : ℝ) * (r.factorial : ℝ) := by
      simp only [q, Nat.factorial_succ, Nat.cast_mul]
    have hpow : ρ ^ q = ρ ^ r * ρ := by rw [show q = r + 1 from rfl, pow_succ]
    have h1 : ε * (q.factorial : ℝ) < 2 * ρ ^ q := (lt_div_iff₀ hq_fac_pos).mp hε_nontriv
    rw [hq_fac, hpow] at h1
    dsimp [R]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hrew1 : (q : ℝ) * (ε * (r.factorial : ℝ)) = ε * ((q : ℝ) * (r.factorial : ℝ)) := by ring
    have hrew2 : ρ ^ r * (2 * ρ) = 2 * (ρ ^ r * ρ) := by ring
    linarith
  -- Algebraic form of the target real sample size X
  set X : ℝ := 4096 * ((q : ℝ) * ρ ^ (2 * r - 1) / (ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2)) * L ^ 3
  have hX_eq : X = 4096 * ((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2 * L ^ 3 := by
    dsimp [X, R]
    have hpow : ρ ^ (2 * r - 1) * ρ = (ρ ^ r) ^ 2 := by
      rw [← pow_succ, ← pow_mul]
      congr 1; omega
    rw [div_pow, mul_pow, hr_fac_eq, mul_pow]
    field_simp [hρ0.ne', hε0.ne', hr_pos.ne', hrm1_fac_pos.ne']
    exact hpow
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr1]
  have hX_ge : (1 : ℝ) ≤ X := by
    rw [hX_eq]
    have h3 : (2 : ℝ) ≤ (q : ℝ) * (r : ℝ) ^ 2 / ρ := by
      rw [le_div_iff₀ hρ0]; nlinarith only [hq2, hr2, hρ0, hρ1]
    have hprod1 : (2 : ℝ) * (256 : ℝ) ^ 2 ≤ ((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2 :=
      mul_le_mul h3 hR2_ge (by positivity) (by positivity)
    have hprod2 : (2 : ℝ) * (256 : ℝ) ^ 2 * (8 : ℝ) ^ 3 ≤
        (((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2) * L ^ 3 :=
      mul_le_mul hprod1 hL3_ge (by positivity) (by positivity)
    linarith [show 4096 * ((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2 * L ^ 3 =
      4096 * ((((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2) * L ^ 3) by ring]
  have hs₀_ge_X : X ≤ (s₀ : ℝ) := Nat.le_ceil X
  have hs₀_le_2X : (s₀ : ℝ) ≤ 2 * X := by
    have h1 : (s₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hs₀_pos : 0 < (s₀ : ℝ) := by linarith
  -- Verify the side conditions for newContainerLemma (Lemma 1)
  have hρs₀_eq : ρ * X = 4096 * (q : ℝ) * (r : ℝ) ^ 2 * R ^ 2 * L ^ 3 := by
    rw [hX_eq]; field_simp [hρ0.ne']
  have hq_small : 100 * (q : ℝ) ≤ ρ * (n : ℝ) := by
    have hsn_r : (s₀ : ℝ) < (n : ℝ) := by exact_mod_cast hs_lt_n
    have hρn : ρ * X < ρ * (n : ℝ) := mul_lt_mul_of_pos_left (hs₀_ge_X.trans_lt hsn_r) hρ0
    rw [hρs₀_eq] at hρn
    have h1 : (1 : ℝ) * (256 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 * R ^ 2 :=
      mul_le_mul hr2 hR2_ge (by positivity) (by positivity)
    have h2 : (1 : ℝ) * (256 : ℝ) ^ 2 * (8 : ℝ) ^ 3 ≤ ((r : ℝ) ^ 2 * R ^ 2) * L ^ 3 :=
      mul_le_mul h1 hL3_ge (by positivity) (by positivity)
    have h3 : 100 * (q : ℝ) ≤ (q : ℝ) * (4096 * (((r : ℝ) ^ 2 * R ^ 2) * L ^ 3)) := by
      have : (100 : ℝ) ≤ 4096 * (((r : ℝ) ^ 2 * R ^ 2) * L ^ 3) := by linarith
      nlinarith only [hq_pos, this]
    linarith [show 4096 * (q : ℝ) * (r : ℝ) ^ 2 * R ^ 2 * L ^ 3 =
      (q : ℝ) * (4096 * (((r : ℝ) ^ 2 * R ^ 2) * L ^ 3)) by ring]
  have hn_large : 400 * ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ)) ≤ (n : ℝ) := by
    have hsn_r : (s₀ : ℝ) < (n : ℝ) := by exact_mod_cast hs_lt_n
    have hX_factor : X = (ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ))) *
        (4096 * (q : ℝ) * (r : ℝ) * R * L ^ 3) := by
      rw [hX_eq]
      dsimp [R]
      have hpow : ρ ^ r = ρ ^ (r - 1) * ρ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
        rw [add_comm 1 k, Nat.add_sub_cancel, pow_succ]
      rw [hpow, hr_fac_eq]
      field_simp [hρ0.ne', hε0.ne', hr_pos.ne', hrm1_fac_pos.ne']
    have hbig : 400 ≤ 4096 * (q : ℝ) * (r : ℝ) * R * L ^ 3 := by
      have h1 : (2 : ℝ) * 1 ≤ (q : ℝ) * (r : ℝ) :=
        mul_le_mul hq2 hr1 (by positivity) (by positivity)
      have h2 : (2 : ℝ) * 256 ≤ ((q : ℝ) * (r : ℝ)) * R :=
        mul_le_mul (by linarith) hR_gt256.le (by positivity) (by positivity)
      have h3 : (2 : ℝ) * 256 * (8 : ℝ) ^ 3 ≤ (((q : ℝ) * (r : ℝ)) * R) * L ^ 3 :=
        mul_le_mul h2 hL3_ge (by positivity) (by positivity)
      linarith [show 4096 * (q : ℝ) * (r : ℝ) * R * L ^ 3 =
        4096 * ((((q : ℝ) * (r : ℝ)) * R) * L ^ 3) by ring]
    have hpos_f : 0 ≤ ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ)) := by positivity
    have h400_le_X : 400 * ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ)) ≤ X := by
      rw [hX_factor]
      calc
        400 * ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ))
            = (ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ))) * 400 := by ring
        _ ≤ (ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ))) *
              (4096 * (q : ℝ) * (r : ℝ) * R * L ^ 3) :=
          mul_le_mul_of_nonneg_left hbig hpos_f
    linarith
  -- Set up container parameters
  set cap := ⌈ρ * (n : ℝ)⌉₊
  set t₁ := ⌊8 * R⌋₊
  set B : ℝ := ε * ((r - 1).factorial : ℝ) / (4 * ρ ^ (r - 1) * L)
  have hB_pos : 0 < B := by positivity
  -- Key bound: (r * t₁) ≤ ⌊ρ * s₀⌋₊
  have hrt₁_le_floor : r * t₁ ≤ ⌊ρ * (s₀ : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h1 : (r * t₁ : ℝ) ≤ 8 * (r : ℝ) * R := by
      have ht₁_le : (t₁ : ℝ) ≤ 8 * R := Nat.floor_le (by positivity)
      nlinarith only [hr_pos, ht₁_le]
    have h2 : 8 * (r : ℝ) * R ≤ ρ * X := by
      rw [hρs₀_eq]
      have h1a : (2 : ℝ) * (1 : ℝ) ≤ (q : ℝ) * (r : ℝ) :=
        mul_le_mul hq2 hr1 (by positivity) (by positivity)
      have h2a : (2 : ℝ) * 256 ≤ ((q : ℝ) * (r : ℝ)) * R :=
        mul_le_mul (by linarith) hR_gt256.le (by positivity) (by positivity)
      have h3a : (2 : ℝ) * 256 * (8 : ℝ) ^ 3 ≤ (((q : ℝ) * (r : ℝ)) * R) * L ^ 3 :=
        mul_le_mul h2a hL3_ge (by positivity) (by positivity)
      have h4a : (8 : ℝ) ≤ 4096 * ((((q : ℝ) * (r : ℝ)) * R) * L ^ 3) := by linarith
      have h5a := mul_le_mul_of_nonneg_right h4a (show 0 ≤ (r : ℝ) * R by positivity)
      linarith [show 4096 * (q : ℝ) * (r : ℝ) ^ 2 * R ^ 2 * L ^ 3 =
        4096 * ((((q : ℝ) * (r : ℝ)) * R) * L ^ 3) * ((r : ℝ) * R) by ring]
    have h3 : ρ * X ≤ ρ * (s₀ : ℝ) := mul_le_mul_of_nonneg_left hs₀_ge_X hρ0.le
    push_cast
    linarith
  -- Show that acceptance by naturalIndepAccept implies the union-bound bad event over t ∈ Icc 1 t₁
  let smallC : ℕ → Finset V → Prop := fun t F ↦
    ((containerSet H cap F t).card : ℝ) ≤ (ρ - (t : ℝ) * B) * (n : ℝ)
  have haccept_imp : ∀ S ∈ (Finset.univ : Finset V).powersetCard s₀,
      naturalIndepAccept ρ S (H.induce S) →
      ∃ t ∈ Finset.Icc 1 t₁, ∃ F ∈ S.powersetCard (r * t),
        smallC t F ∧ ⌊ρ * (s₀ : ℝ)⌋₊ - r * t ≤ ((S \ F) ∩ containerSet H cap F t).card := by
    intro S hS hacc
    have hScard : S.card = s₀ := (mem_powersetCard.mp hS).2
    rw [naturalIndepAccept_of_lt (by omega : S.card < Fintype.card V), hScard] at hacc
    obtain ⟨I, hIS, hIind, hIcard⟩ := hacc
    have hI_H : H.IsStrongIndep I := by
      rw [UniformHypergraph.isStrongIndep_iff] at hIind ⊢
      intro e he heI
      exact hIind e (UniformHypergraph.mem_induce_edges_iff.mpr ⟨he, heI.trans hIS⟩) heI
    obtain ⟨t, ht1, ht_le, hC_small⟩ := newContainerLemma hr H hρ0 hρ1 hε0 hV hq_small hn_large
      hε_small hfar I hI_H
    have ht_le_t₁ : t ≤ t₁ := by
      apply Nat.le_floor
      dsimp [R]
      linarith [mul_div_assoc' (8 : ℝ) (ρ ^ r) (ε * (r.factorial : ℝ))]
    have hrt_le_I : r * t ≤ I.card :=
      (Nat.mul_le_mul_left r ht_le_t₁).trans (hrt₁_le_floor.trans hIcard)
    have hinv := containerState_invariants hr H cap hI_H t
    set F := containerFingerprint H cap I t
    have hFI : F ⊆ I := hinv.1
    have hFcard : F.card = r * t := hinv.2.2.2.1 hrt_le_I
    have huniq : containerSet H cap F t = containerSet H cap I t :=
      containerSet_containerFingerprint_eq hr H cap hI_H t
    refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le_t₁⟩, F,
      mem_powersetCard.mpr ⟨hFI.trans hIS, hFcard⟩, ?_, ?_⟩
    · dsimp only [smallC]
      rw [huniq]
      exact hC_small
    · rw [huniq]
      have hsub : I \ F ⊆ (S \ F) ∩ containerSet H cap I t :=
        subset_inter (sdiff_subset_sdiff hIS Subset.rfl) hinv.2.1
      have h1 : I.card - r * t ≤ ((S \ F) ∩ containerSet H cap I t).card := by
        rw [← hFcard, ← card_sdiff_of_subset hFI]
        exact card_le_card hsub
      omega
  -- Union bound over t ∈ Icc 1 t₁
  have hunion : sampleAcceptProb H s₀ (naturalIndepAccept ρ) ≤
      ∑ t ∈ Finset.Icc 1 t₁,
        ((((Finset.univ : Finset V).powersetCard s₀).filter fun S ↦
          ∃ F ∈ S.powersetCard (r * t),
            smallC t F ∧
              ⌊ρ * (s₀ : ℝ)⌋₊ - r * t ≤ ((S \ F) ∩ containerSet H cap F t).card).card : ℝ) /
          (n.choose s₀ : ℝ) := by
    rw [sampleAcceptProb_eq_card_div, ← Finset.sum_div]
    gcongr
    have hsub : ((Finset.univ : Finset V).powersetCard s₀).filter
          (fun S ↦ naturalIndepAccept ρ S (H.induce S)) ⊆
        (Finset.Icc 1 t₁).biUnion fun t ↦
          ((Finset.univ : Finset V).powersetCard s₀).filter fun S ↦
            ∃ F ∈ S.powersetCard (r * t),
              smallC t F ∧ ⌊ρ * (s₀ : ℝ)⌋₊ - r * t ≤ ((S \ F) ∩ containerSet H cap F t).card := by
      intro S hS
      obtain ⟨hSpow, hacc⟩ := mem_filter.mp hS
      obtain ⟨t, ht, hrest⟩ := haccept_imp S hSpow hacc
      exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hSpow, hrest⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  -- Bound each summand t ∈ Icc 1 t₁ via sampleProb_exists_fingerprint_le + Lemma 2 (Chernoff)
  have hterm_bound : ∀ t ∈ Finset.Icc 1 t₁,
      ((((Finset.univ : Finset V).powersetCard s₀).filter fun S ↦
        ∃ F ∈ S.powersetCard (r * t),
          smallC t F ∧
            ⌊ρ * (s₀ : ℝ)⌋₊ - r * t ≤ ((S \ F) ∩ containerSet H cap F t).card).card : ℝ) /
        (n.choose s₀ : ℝ) ≤
      (1 / 64 : ℝ) ^ t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    set t' := r * t
    have ht'_le_floor : t' ≤ ⌊ρ * (s₀ : ℝ)⌋₊ :=
      (Nat.mul_le_mul_left r ht.2).trans hrt₁_le_floor
    have hfloor_le_s₀ : ⌊ρ * (s₀ : ℝ)⌋₊ ≤ s₀ := by
      apply Nat.floor_le_of_le
      nlinarith only [hρ1, hs₀_pos]
    have ht's : t' ≤ s₀ := ht'_le_floor.trans hfloor_le_s₀
    set p_t : ℝ := Real.exp (-(((t : ℝ) ^ 2 * ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2 * (s₀ : ℝ)) /
      (128 * ρ ^ (2 * r - 1) * L ^ 2)))
    have hstep_dc := sampleProb_exists_fingerprint_le (p := p_t) ht's hs_lt_n.le (smallC t)
      (fun F ↦ containerSet H cap F t) (⌊ρ * (s₀ : ℝ)⌋₊ - t') (Real.exp_pos _).le (by
      intro F hFpow hsmallF
      set K := (((Finset.univ : Finset V) \ F) ∩ containerSet H cap F t).card
      set N' := n - t'
      set m' := s₀ - t'
      have hK_le_N' : K ≤ N' := by
        have hFcard : F.card = t' := (mem_powersetCard.mp hFpow).2
        have h1 : K ≤ ((Finset.univ : Finset V) \ F).card := card_le_card inter_subset_left
        rw [card_sdiff_of_subset (subset_univ F), card_univ, hFcard] at h1
        exact h1
      have hm'_le_N' : m' ≤ N' := by omega
      have hK_le_C : (K : ℝ) ≤ (ρ - (t : ℝ) * B) * (n : ℝ) := by
        have h1 : (K : ℝ) ≤ ((containerSet H cap F t).card : ℝ) := by
          exact_mod_cast card_le_card inter_subset_right
        exact h1.trans hsmallF
      -- Mean bound: E[X] = m' * K / N' ≤ (ρ - t * B) * s₀
      set μ : ℝ := (m' : ℝ) * (K : ℝ) / (N' : ℝ)
      have ht_le_8R : (t : ℝ) ≤ 8 * R := (Nat.cast_le.mpr ht.2).trans (Nat.floor_le (by positivity))
      have hρ_sub_pos : 0 < ρ - (t : ℝ) * B := by
        have h1 : (t : ℝ) * B ≤ (8 * R) * B := mul_le_mul_of_nonneg_right ht_le_8R hB_pos.le
        have h2 : (8 * R) * B = 2 * ρ / ((r : ℝ) * L) := by
          dsimp [R, B]
          have hpow : ρ ^ r = ρ ^ (r - 1) * ρ := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
            rw [add_comm 1 k, Nat.add_sub_cancel, pow_succ]
          rw [hpow, hr_fac_eq]
          have hρpow : ρ ^ (r - 1) ≠ 0 := (pow_pos hρ0 (r - 1)).ne'
          field_simp [hε0.ne', hr_pos.ne', hrm1_fac_pos.ne', hρpow, hL_pos.ne']
          ring
        have h3 : 2 * ρ / ((r : ℝ) * L) ≤ ρ / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 : (8 : ℝ) ≤ (r : ℝ) * L := by nlinarith only [hr1, hL_gt8]
          nlinarith only [hρ0, h1]
        linarith
      have hμ_le_base : μ ≤ (ρ - (t : ℝ) * B) * (s₀ : ℝ) := by
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (show 0 < N' by omega)
        have hfrac : (n : ℝ) * (m' : ℝ) / (N' : ℝ) ≤ (s₀ : ℝ) := by
          rw [div_le_iff₀ hN'_pos]
          have hm'_r : (m' : ℝ) = (s₀ : ℝ) - (t' : ℝ) := Nat.cast_sub ht's
          have hN'_r : (N' : ℝ) = (n : ℝ) - (t' : ℝ) := Nat.cast_sub (ht's.trans hs_lt_n.le)
          rw [hm'_r, hN'_r]
          have hsn_r : (s₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_lt_n.le
          have ht'_nn : (0 : ℝ) ≤ (t' : ℝ) := by positivity
          nlinarith only [hsn_r, ht'_nn]
        dsimp [μ]
        calc
          (m' : ℝ) * (K : ℝ) / (N' : ℝ)
              ≤ (m' : ℝ) * ((ρ - (t : ℝ) * B) * (n : ℝ)) / (N' : ℝ) := by gcongr
          _ = (ρ - (t : ℝ) * B) * ((n : ℝ) * (m' : ℝ) / (N' : ℝ)) := by ring
          _ ≤ (ρ - (t : ℝ) * B) * (s₀ : ℝ) := mul_le_mul_of_nonneg_left hfrac hρ_sub_pos.le
      -- Line 526: t' + 1 ≤ t * B * s₀ / 2, so ϑ - μ ≥ t * B * s₀ / 2
      set ϑ : ℝ := ((⌊ρ * (s₀ : ℝ)⌋₊ - t' : ℕ) : ℝ)
      have hϑ_gt : ρ * (s₀ : ℝ) - 1 - (t' : ℝ) < ϑ := by
        dsimp [ϑ]
        rw [Nat.cast_sub ht'_le_floor]
        have hfl : ρ * (s₀ : ℝ) - 1 < (⌊ρ * (s₀ : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
        linarith
      have hϑ_le : ϑ ≤ ρ * (s₀ : ℝ) := by
        dsimp [ϑ]
        rw [Nat.cast_sub ht'_le_floor]
        have hfl : (⌊ρ * (s₀ : ℝ)⌋₊ : ℝ) ≤ ρ * (s₀ : ℝ) := Nat.floor_le (by positivity)
        have ht'_nn : (0 : ℝ) ≤ (t' : ℝ) := by positivity
        linarith
      have hslack_gap : (t' : ℝ) + 1 ≤ (t : ℝ) * B * (s₀ : ℝ) / 2 := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
        have hq_ge : (t' : ℝ) + 1 ≤ (q : ℝ) * (t : ℝ) := by
          have ht'r : (t' : ℝ) = (r : ℝ) * (t : ℝ) := by simp [t']
          have hqr : (q : ℝ) = (r : ℝ) + 1 := by simp [q]
          nlinarith only [ht1, ht'r, hqr]
        have hBs_ge : 2 * (q : ℝ) ≤ B * (s₀ : ℝ) := by
          have h1 : B * X = 1024 * (q : ℝ) * (r : ℝ) * R * L ^ 2 := by
            dsimp [B]
            rw [hX_eq]
            dsimp [R]
            have hpow : ρ ^ r = ρ ^ (r - 1) * ρ := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
              rw [add_comm 1 k, Nat.add_sub_cancel, pow_succ]
            rw [hpow, hr_fac_eq]
            have hρpow : ρ ^ (r - 1) ≠ 0 := (pow_pos hρ0 (r - 1)).ne'
            field_simp [hρ0.ne', hε0.ne', hr_pos.ne', hrm1_fac_pos.ne', hρpow, hL_pos.ne']
            ring
          have h2 : 2 * (q : ℝ) ≤ B * X := by
            rw [h1]
            have h1a : (1 : ℝ) * 256 ≤ (r : ℝ) * R :=
              mul_le_mul hr1 hR_gt256.le (by positivity) (by positivity)
            have h2a : (1 : ℝ) * 256 * (8 : ℝ) ^ 2 ≤ ((r : ℝ) * R) * L ^ 2 :=
              mul_le_mul h1a hL2_ge (by positivity) (by positivity)
            have h3a : (2 : ℝ) ≤ 1024 * (((r : ℝ) * R) * L ^ 2) := by linarith
            nlinarith only [hq_pos, h3a,
              show 1024 * (q : ℝ) * (r : ℝ) * R * L ^ 2 =
                (q : ℝ) * (1024 * (((r : ℝ) * R) * L ^ 2)) by ring]
          exact h2.trans (mul_le_mul_of_nonneg_left hs₀_ge_X hB_pos.le)
        nlinarith only [ht1, hq_ge, hBs_ge]
      have hgap : (t : ℝ) * B * (s₀ : ℝ) / 2 ≤ ϑ - μ := by linarith
      have hμ_le_ϑ : μ ≤ ϑ := by
        have : 0 ≤ (t : ℝ) * B * (s₀ : ℝ) / 2 := by positivity
        linarith
      -- Apply Lemma 2 (Chernoff bound)
      have hchern := hypergeometric_chernoff_upper hK_le_N' hm'_le_N' hμ_le_ϑ
      refine hchern.trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hsum_le : ϑ + μ ≤ 2 * ρ * (s₀ : ℝ) := by linarith
      have hden_pos : 0 < ϑ + μ := by
        have hμ_nn : 0 ≤ μ := by positivity
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have : 0 < (t : ℝ) * B * (s₀ : ℝ) / 2 := by positivity
        linarith
      have hnum_ge : ((t : ℝ) * B * (s₀ : ℝ) / 2) ^ 2 ≤ (ϑ - μ) ^ 2 := by
        have hnn : 0 ≤ (t : ℝ) * B * (s₀ : ℝ) / 2 := by positivity
        nlinarith only [hgap, hnn]
      have hstep1 : ((t : ℝ) * B * (s₀ : ℝ) / 2) ^ 2 / (2 * ρ * (s₀ : ℝ)) ≤
          (ϑ - μ) ^ 2 / (ϑ + μ) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hsum_le).trans
          (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
      have halg : ((t : ℝ) * B * (s₀ : ℝ) / 2) ^ 2 / (2 * ρ * (s₀ : ℝ)) =
          ((t : ℝ) ^ 2 * ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2 * (s₀ : ℝ)) /
            (128 * ρ ^ (2 * r - 1) * L ^ 2) := by
        dsimp [B]
        have hpow : ρ ^ (2 * r - 1) = (ρ ^ (r - 1)) ^ 2 * ρ := by
          rw [← pow_mul, ← pow_succ]
          congr 1; omega
        rw [hpow]
        have hρpow : ρ ^ (r - 1) ≠ 0 := (pow_pos hρ0 (r - 1)).ne'
        field_simp [hρ0.ne', hρpow, hL_pos.ne', hs₀_pos.ne']
        ring
      linarith)
    -- Bound (s₀.choose t') * p_t ≤ (1 / 64)^t
    have hch_le : (s₀.choose t' : ℝ) ≤ (s₀ : ℝ) ^ t' :=
      (choose_le_pow_div_factorial s₀ t').trans
        (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos t'))
    have hpow_exp : (s₀ : ℝ) ^ t' = Real.exp ((t' : ℝ) * Real.log (s₀ : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hs₀_pos]
    -- Bound log s₀ ≤ 13 * L
    have hlog_s₀ : Real.log (s₀ : ℝ) ≤ 13 * L := by
      have h1 : Real.log (s₀ : ℝ) ≤ Real.log (2 * X) := Real.log_le_log hs₀_pos hs₀_le_2X
      have h2X_eq : 2 * X = 8192 * ((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2 * L ^ 3 := by
        rw [hX_eq]; ring
      rw [h2X_eq] at h1
      have hlog_expand : Real.log (8192 * ((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2 * L ^ 3) =
          Real.log 8192 + Real.log ((q : ℝ) / ρ) + 2 * Real.log (r : ℝ) +
          2 * L + 3 * Real.log L := by
        have hrew : 8192 * ((q : ℝ) * (r : ℝ) ^ 2 / ρ) * R ^ 2 * L ^ 3 =
            (((8192 * ((q : ℝ) / ρ)) * ((r : ℝ) ^ 2)) * (R ^ 2)) * (L ^ 3) := by ring
        rw [hrew, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        norm_num [L]
      rw [hlog_expand] at h1
      have hlog8192 : Real.log 8192 ≤ 2 * L := by
        have h213 : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
          rw [show (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) by norm_num, Real.log_pow]
          norm_num
        have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        linarith
      have hlog_qρ : Real.log ((q : ℝ) / ρ) ≤ 2 * L := by
        have h2R : (q : ℝ) / ρ < 2 * R := by
          have := mul_lt_mul_of_pos_left hq_div_2ρ_lt_R two_pos
          have halg : 2 * ((q : ℝ) / (2 * ρ)) = (q : ℝ) / ρ := by field_simp [hρ0.ne']
          linarith
        have hlt := Real.log_lt_log (by positivity) h2R
        rw [Real.log_mul (by norm_num) hR_pos.ne'] at hlt
        have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        linarith
      have hlog_r : Real.log (r : ℝ) ≤ 2 * L := by
        have hr_lt : (r : ℝ) ≤ (q : ℝ) / ρ := by
          rw [le_div_iff₀ hρ0]
          have hrq : (r : ℝ) < (q : ℝ) := by simp [q]
          nlinarith only [hr_pos, hrq, hρ0, hρ1]
        exact (Real.log_le_log hr_pos hr_lt).trans hlog_qρ
      have hlog_L : Real.log L ≤ L := by
        linarith [Real.log_le_sub_one_of_pos hL_pos]
      linarith
    -- Negative exponent ≥ 32 * q * L * t^2
    have hneg_ge : 32 * (q : ℝ) * L * (t : ℝ) ^ 2 ≤
        ((t : ℝ) ^ 2 * ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2 * (s₀ : ℝ)) /
          (128 * ρ ^ (2 * r - 1) * L ^ 2) := by
      have h1 : ((t : ℝ) ^ 2 * ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2 * X) /
          (128 * ρ ^ (2 * r - 1) * L ^ 2) = 32 * (q : ℝ) * L * (t : ℝ) ^ 2 := by
        dsimp [X]
        have hρpow : ρ ^ (2 * r - 1) ≠ 0 := (pow_pos hρ0 (2 * r - 1)).ne'
        field_simp [hε0.ne', hrm1_fac_pos.ne', hρpow, hL_pos.ne']
        ring
      rw [← h1]
      gcongr
    have hexp_bound : (s₀.choose t' : ℝ) * p_t ≤ (1 / 64 : ℝ) ^ t := by
      have h1 : (s₀.choose t' : ℝ) * p_t ≤ Real.exp (-(6 * (t : ℝ))) := by
        calc
          (s₀.choose t' : ℝ) * p_t ≤ (s₀ : ℝ) ^ t' * p_t :=
            mul_le_mul_of_nonneg_right hch_le (Real.exp_pos _).le
          _ = Real.exp ((t' : ℝ) * Real.log (s₀ : ℝ) -
                ((t : ℝ) ^ 2 * ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2 * (s₀ : ℝ)) /
                  (128 * ρ ^ (2 * r - 1) * L ^ 2)) := by
            dsimp [p_t]; rw [hpow_exp, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-(6 * (t : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
            have ht2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [ht1]
            have hr_lt_q : (r : ℝ) ≤ (q : ℝ) := by simp [q]
            have ht'_eq : (t' : ℝ) = (r : ℝ) * (t : ℝ) := by simp [t']
            have hpos_part : (t' : ℝ) * Real.log (s₀ : ℝ) ≤ 13 * (q : ℝ) * L * (t : ℝ) := by
              rw [ht'_eq]
              have h1 : (r : ℝ) * (t : ℝ) * Real.log (s₀ : ℝ) ≤ (r : ℝ) * (t : ℝ) * (13 * L) :=
                mul_le_mul_of_nonneg_left hlog_s₀ (by positivity)
              have h2 : (r : ℝ) * (t : ℝ) * (13 * L) ≤ (q : ℝ) * (t : ℝ) * (13 * L) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_lt_q (by positivity))
                  (by positivity)
              linarith
            have hqL : (16 : ℝ) ≤ (q : ℝ) * L := by nlinarith only [hq2, hL_gt8]
            have hqLt : 32 * (q : ℝ) * L * (t : ℝ) ≤ 32 * (q : ℝ) * L * (t : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left ht2 (by positivity)
            nlinarith only [ht1, hqL, hqLt, hpos_part, hneg_ge]
      have h2 : Real.exp (-(6 * (t : ℝ))) ≤ (1 / 64 : ℝ) ^ t := by
        have he6 : (64 : ℝ) ≤ Real.exp 6 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
            rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) h1 6
          norm_num at h2
          exact h2
        have hinv : Real.exp (-6) ≤ (1 / 64 : ℝ) := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) he6
        have hpow : Real.exp (-(6 * (t : ℝ))) = (Real.exp (-6)) ^ t := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
        rw [hpow]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hinv t
      exact h1.trans h2
    exact hstep_dc.trans hexp_bound
  -- Sum the geometric series ∑_{t=1}^{t₁} (1/64)^t ≤ 1/63 ≤ 1/32
  have hgeom : ∑ t ∈ Finset.Icc 1 t₁, (1 / 64 : ℝ) ^ t ≤ 1 / 32 := by
    have hsum_formula : ∀ m : ℕ, ∑ t ∈ Finset.Icc 1 m, (1 / 64 : ℝ) ^ t ≤ 1 / 63 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        -- Prove exact identity ∑_{t=1}^m (1/64)^t = (1 - (1/64)^m) / 63
        have hexact : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (1 / 64 : ℝ) ^ t =
            (1 - (1 / 64 : ℝ) ^ k) / 63 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp), ihk, pow_succ]
            ring
        rw [hexact (m + 1)]
        have hnn : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ (m + 1) := by positivity
        linarith
    exact (hsum_formula t₁).trans (by norm_num)
  exact hunion.trans ((Finset.sum_le_sum hterm_bound).trans hgeom)

/-! ### Theorem 1: Upper Bound on Sample Complexity (`thm1`, `main.tex:158-161`) -/

/-- **Theorem 1 (Upper Bound on Sample Complexity)** (`thm1`, `main.tex:158-161, 511-543`):
for every `q = r + 1 ≥ 2`, `ρ ∈ (0, 1)`, `ε > 0`, and finite nonempty vertex set `V` with
`n = |V|`, the natural sample-based algorithm `naturalIndepAccept ρ` with sample size
`s = testerSampleSize r ρ ε n = min n (coreSampleSize r ρ (e^{-9} ε))` is a valid
bounded-error `ε`-tester for the `ρ`-independent set property (with completeness `≥ 1 / 16`
and soundness `≤ 1 / 32`, hence `< 1 / 3`), and its sample complexity satisfies the explicit
`widetilde{O}(q ρ^(2q-3) / (ε^2 (q-2)!^2))` upper bound. -/
theorem sampleComplexity_upperBound {r : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (hr : 1 ≤ r) {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hV : 0 < Fintype.card V) :
    let s := testerSampleSize r ρ ε (Fintype.card V)
    IsRhoIndepTester (r + 1) V ρ ε (1 / 16) (1 / 32) s (naturalIndepAccept ρ) ∧
      (s : ℝ) ≤ ⌈(4096 * Real.exp 18) *
        (((r + 1 : ℕ) : ℝ) * ρ ^ (2 * r - 1) / (ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2)) *
        (Real.log (Real.exp 9 * ρ ^ r / (ε * (r.factorial : ℝ)))) ^ 3⌉₊ := by
  set n := Fintype.card V
  set ε' : ℝ := Real.exp (-9) * ε
  have hε'0 : 0 < ε' := mul_pos (Real.exp_pos _) hε0
  have hε'_le : ε' ≤ ε := by
    have h1 : Real.exp (-9) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith
  have hs_le_n : testerSampleSize r ρ ε n ≤ n := Nat.min_le_left _ _
  have hs_bound : (testerSampleSize r ρ ε n : ℝ) ≤
      ⌈(4096 * Real.exp 18) *
        (((r + 1 : ℕ) : ℝ) * ρ ^ (2 * r - 1) / (ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2)) *
        (Real.log (Real.exp 9 * ρ ^ r / (ε * (r.factorial : ℝ)))) ^ 3⌉₊ := by
    have h1 : testerSampleSize r ρ ε n ≤ coreSampleSize r ρ ε' := Nat.min_le_right _ _
    have h2 : coreSampleSize r ρ ε' =
        ⌈(4096 * Real.exp 18) *
          (((r + 1 : ℕ) : ℝ) * ρ ^ (2 * r - 1) / (ε ^ 2 * ((r - 1).factorial : ℝ) ^ 2)) *
          (Real.log (Real.exp 9 * ρ ^ r / (ε * (r.factorial : ℝ)))) ^ 3⌉₊ := by
      dsimp [coreSampleSize, ε']
      congr 1
      have hexp18 : (Real.exp (-9)) ^ 2 = (Real.exp 18)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; norm_num
      have hlog_eq : ρ ^ r / (Real.exp (-9) * ε * (r.factorial : ℝ)) =
          Real.exp 9 * ρ ^ r / (ε * (r.factorial : ℝ)) := by
        rw [Real.exp_neg]
        have hpos : Real.exp 9 ≠ 0 := (Real.exp_pos 9).ne'
        field_simp [hpos]
      rw [hlog_eq, mul_pow, hexp18]
      have hpos : Real.exp 18 ≠ 0 := (Real.exp_pos 18).ne'
      field_simp [hpos]
    rw [← h2]
    exact_mod_cast h1
  refine ⟨⟨hs_le_n, by norm_num, by norm_num, ?_, ?_⟩, hs_bound⟩
  · intro H hH
    exact naturalTester_completeness H hs_le_n hH
  · intro H hfar
    have hε_nontriv : ε < 2 * ρ ^ (r + 1) / ((r + 1).factorial : ℝ) :=
      eps_lt_two_mul_rho_pow_div_factorial (by omega : 2 ≤ r + 1) hρ0 hρ1 hV hfar
    have hε'_small : ε' < Real.exp (-8) * ρ ^ r / (r.factorial : ℝ) := by
      dsimp [ε']
      have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hpow : ρ ^ (r + 1) = ρ ^ r * ρ := pow_succ ρ r
      have h1 : 2 * ρ ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ ρ ^ r / (r.factorial : ℝ) := by
        rw [hfac, hpow]
        have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
        have hrfac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hrfac]
        have hrpow : 0 < ρ ^ r := pow_pos hρ0 r
        have hmul1 : 2 * (ρ ^ r * ρ) ≤ ρ ^ r * ((r + 1 : ℕ) : ℝ) := by
          nlinarith only [hρ0, hρ1, hq2, hrpow]
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 hrfac.le
        linarith [show ρ ^ r * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) =
          ρ ^ r * ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) by ring]
      have h2 : ε < ρ ^ r / (r.factorial : ℝ) := hε_nontriv.trans_le h1
      have h3 : Real.exp (-9) * ε < Real.exp (-8) * (ρ ^ r / (r.factorial : ℝ)) := by
        have he : Real.exp (-9) < Real.exp (-8) := Real.exp_lt_exp.mpr (by norm_num)
        exact mul_lt_mul he h2.le hε0 (Real.exp_pos _).le
      linarith [show Real.exp (-8) * (ρ ^ r / (r.factorial : ℝ)) =
        Real.exp (-8) * ρ ^ r / (r.factorial : ℝ) by ring]
    exact naturalTester_soundness_core hr H hρ0 hρ1 hε'0 hV hε'_small (hfar.mono_eps hε'_le)

end Papers.arxiv_2607_13011
