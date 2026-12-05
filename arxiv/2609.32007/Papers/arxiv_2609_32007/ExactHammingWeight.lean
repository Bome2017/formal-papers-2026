module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Tolerant Exact Hamming-Weight IPP Subprotocols (`arXiv:2609.32007`, Sections 3 & 4.1)

This module constructs and verifies under standard Lean axioms the two
non-tolerant exact Hamming-weight IPP subprotocols invoked by Sample-And-Verify in Sections 3 and
4.1 of `arXiv:2609.32007`:

1. `exactHWLogIPP`: a logarithmic-round (`⌈log₂ m⌉`-round) parallel binary-splitting IPP for
   `HW_m(W)` with perfect completeness (`1`), soundness `(1 - |wt(y) - W / m|) ^ q` (hence `≤ δ`
   for `q = ⌈ln(1 / δ) / ε⌉₊` queries whenever `|wt(y) - W / m| > ε`), prover query complexity
   `m`, and communication `⌈log₂ m⌉ · q · (1 + ⌈log₂(m + 1)⌉)` bits (instantiating Corollary 3.2,
   Theorem 4.4, Theorem 4.10, and Proposition 4.11).
2. `oneRoundBlockCheckProg` / `exactHWOneRoundIPP`: a multi-scale block-partition one-round IPP
   checker for `HW_m(W)` achieving verifier queries and communication `Õ(m / (ε m)^{2/3})`
   (`= Õ(m^{1/3} / ε^{2/3})`, and `Õ(1 / g^{4/3})` inside one-round Sample-And-Verify), proving
   both the one-round exact-HW bound (`hamming_weight.tex:191-212`) and Theorem 3.4
   (`\label{thm:one-round-hw}`, `hamming_weight.tex:214-273`).

## Main definitions

* `intervalHW`: exact Hamming weight of a slice `[lo, lo + len)` inside `Fin m`.
* `exactHWLogIPP`: `⌈log₂ m⌉`-round parallel binary-splitting IPP for `HW_m(W)`.
* `numBlocks`, `blockLo`, `blockLen`, `numScales`, `scaleBlocks`, `scaleSamples`, `oneRoundQueries`,
  `oneRoundCoinsPMF`, `oneRoundCheckProg`: multi-scale block-partition one-round exact-HW verifier.
* `exactHWOneRoundIPP`: standalone `1`-round non-tolerant IPP for `HW_m(W)`.

## Main results

* `exactHWLogIPP_spec`: perfect completeness, `(1 - Δ_HW)^q` soundness against arbitrary adaptive
  cheating provers, and exact round, query, sample, and communication bounds for `exactHWLogIPP`.
* `exactHWLogIPP_sound_of_dist_gt`: exponential soundness `≤ δ` for `q = ⌈ln(1 / δ) / ε⌉₊`.
* `oneRoundCheck_complete`, `oneRoundCheck_sound`, `oneRoundCheck_queryBudget`: completeness
  `≥ 1 - δ_sub`, soundness `≤ δ_sub`, and exact query count `oneRoundQueries m ℓ d δ_sub`.
* `oneRound_complexity_bounds`: explicit `Õ(m / d^{2/3})` communication and query bounds for
  `ℓ = max 1 ⌈d ^ (2 / 3)⌉₊`.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-! ### Interval Hamming weights and balanced binary splitting -/

/-- Exact Hamming weight `|{j ∈ Fin m : lo ≤ j < lo + len ∧ y j = true}|` of an interval
`[lo, lo + len)` in `y : Fin m → Bool`. -/
@[expose]
def intervalHW {m : ℕ} (y : Fin m → Bool) (lo len : ℕ) : ℕ :=
  #(univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + len ∧ y j = true)

/-- The interval Hamming weight of `[lo, lo + len)` is at most `len`. -/
theorem intervalHW_le {m : ℕ} (y : Fin m → Bool) (lo len : ℕ) :
    intervalHW y lo len ≤ len := by
  calc
    intervalHW y lo len
      ≤ #(univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + len) :=
        card_le_card fun j hj ↦ by
          have h := (mem_filter.mp hj).2
          exact mem_filter.mpr ⟨mem_univ j, h.1, h.2.1⟩
    _ ≤ #(Finset.Ico lo (lo + len)) := by
        refine card_le_card_of_injOn Fin.val
          (fun j hj ↦ mem_Ico.mpr (mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
    _ = len := by simp

/-- On `[0, m)`, `intervalHW y 0 m` equals `absHammingWeight y`. -/
@[simp]
theorem intervalHW_full {m : ℕ} (y : Fin m → Bool) :
    intervalHW y 0 m = absHammingWeight y := by
  unfold intervalHW
  exact (absHammingWeight_eq_of_filter_card (by congr 1; ext j; simp)).symm

/-- Indicator-sum formula for `intervalHW` in `ℕ`. -/
theorem intervalHW_eq_sum_nat {m : ℕ} (y : Fin m → Bool) (lo len : ℕ) :
    intervalHW y lo len =
      ∑ j : Fin m, if lo ≤ j.1 ∧ j.1 < lo + len ∧ y j = true then 1 else 0 := by
  simp [intervalHW, sum_boole]

/-- Shifted-index cardinality formula for `intervalHW y lo b` when `lo + b ≤ m`. -/
theorem intervalHW_eq_card_shift {m lo b : ℕ} (h : lo + b ≤ m) (y : Fin m → Bool) :
    intervalHW y lo b = #(univ.filter fun j : Fin b ↦ y ⟨lo + j.1, by omega⟩ = true) := by
  unfold intervalHW
  symm
  exact card_bij (fun j _ ↦ ⟨lo + j.1, by omega⟩)
    (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega,
      (mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h' ↦ by have := congrArg Fin.val h'; dsimp at this; ext; omega)
    (fun k hk ↦ by
      obtain ⟨h1, h2, hyk⟩ := (mem_filter.mp hk).2
      refine ⟨⟨k.1 - lo, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext; dsimp; omega⟩
      have heq : (⟨lo + (k.1 - lo), by omega⟩ : Fin m) = k := by ext; dsimp; omega
      rwa [heq])

/-- On a singleton `[lo, lo + 1)` with `lo < m`, `intervalHW y lo 1` is the indicator of `y lo`. -/
theorem intervalHW_one {m : ℕ} (y : Fin m → Bool) {lo : ℕ} (hlo : lo < m) :
    intervalHW y lo 1 = if y ⟨lo, hlo⟩ = true then 1 else 0 := by
  unfold intervalHW
  by_cases hy : y ⟨lo, hlo⟩ = true
  · have hfilt : (univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + 1 ∧ y j = true) =
        {⟨lo, hlo⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h2, _⟩; ext; dsimp; omega
      · rintro rfl; exact ⟨le_rfl, Nat.lt_succ_self lo, hy⟩
    simp only [hfilt, card_singleton, hy, ↓reduceIte]
  · have hfilt : (univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + 1 ∧ y j = true) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro h1 h2 hj
      have heq : j = ⟨lo, hlo⟩ := by ext; dsimp; omega
      rw [heq] at hj; exact hy hj
    rw [hfilt, card_empty, ite_eq_right_iff.mpr fun hc ↦ absurd hc hy]

/-- Splitting `[lo, lo + len)` into `[lo, lo + split)` and `[lo + split, lo + len)` adds weights. -/
theorem intervalHW_split {m : ℕ} (y : Fin m → Bool) (lo len split : ℕ) (hs : split ≤ len) :
    intervalHW y lo len = intervalHW y lo split + intervalHW y (lo + split) (len - split) := by
  unfold intervalHW
  have hdisj : Disjoint
      (univ.filter fun j : Fin m ↦ lo ≤ j.1 ∧ j.1 < lo + split ∧ y j = true)
      (univ.filter fun j : Fin m ↦
        lo + split ≤ j.1 ∧ j.1 < lo + split + (len - split) ∧ y j = true) :=
    disjoint_left.mpr fun j h1 h2 ↦ by
      have a := (mem_filter.mp h1).2
      have b := (mem_filter.mp h2).2
      omega
  rw [← card_union_of_disjoint hdisj]
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨h1, h2, hj⟩
    by_cases hlt : j.1 < lo + split
    · exact Or.inl ⟨h1, hlt, hj⟩
    · exact Or.inr ⟨by omega, by omega, hj⟩
  · rintro (⟨h1, h2, hj⟩ | ⟨h1, h2, hj⟩) <;> exact ⟨by omega, by omega, hj⟩

/-- One step of weighted binary interval splitting preserves the multiplicative agreement factor
`1 - |c - a| / len` in expectation when choosing left with probability `half / len` and right with
probability `(len - half) / len`. -/
private lemma binary_split_step_le {len cL c aL aR : ℕ} (hlen : 2 ≤ len)
    (_hcL : cL ≤ len / 2) (_hcR_le : c ≤ cL + (len - len / 2)) (hccL : cL ≤ c) :
    let half := len / 2
    let rlen := len - half
    let cR := c - cL
    (half : ℝ) / (len : ℝ) * (1 - |(cL : ℝ) - (aL : ℝ)| / (half : ℝ)) +
      (rlen : ℝ) / (len : ℝ) * (1 - |(cR : ℝ) - (aR : ℝ)| / (rlen : ℝ)) ≤
      1 - |(c : ℝ) - ((aL + aR : ℕ) : ℝ)| / (len : ℝ) := by
  intro half rlen cR
  have hhalf_pos : (0 : ℝ) < (half : ℝ) := Nat.cast_pos.mpr (by dsimp [half]; omega)
  have hrlen_pos : (0 : ℝ) < (rlen : ℝ) := Nat.cast_pos.mpr (by dsimp [rlen, half]; omega)
  have hlen_pos : (0 : ℝ) < (len : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlen_eq : (half : ℝ) + (rlen : ℝ) = (len : ℝ) := by
    exact_mod_cast (show half + rlen = len by omega)
  have hc_eq : (cL : ℝ) + (cR : ℝ) = (c : ℝ) := by exact_mod_cast (show cL + cR = c by omega)
  have htri : |(c : ℝ) - ((aL + aR : ℕ) : ℝ)| ≤ |(cL : ℝ) - (aL : ℝ)| + |(cR : ℝ) - (aR : ℝ)| := by
    have hdiff : (c : ℝ) - ((aL + aR : ℕ) : ℝ) = ((cL : ℝ) - (aL : ℝ)) + ((cR : ℝ) - (aR : ℝ)) := by
      rw [Nat.cast_add, ← hc_eq]; ring
    rw [hdiff]
    exact abs_add_le _ _
  have hlhs : (half : ℝ) / (len : ℝ) * (1 - |(cL : ℝ) - (aL : ℝ)| / (half : ℝ)) +
      (rlen : ℝ) / (len : ℝ) * (1 - |(cR : ℝ) - (aR : ℝ)| / (rlen : ℝ)) =
      1 - (|(cL : ℝ) - (aL : ℝ)| + |(cR : ℝ) - (aR : ℝ)|) / (len : ℝ) := by
    have hhne : (half : ℝ) ≠ 0 := hhalf_pos.ne'
    have hrne : (rlen : ℝ) ≠ 0 := hrlen_pos.ne'
    have hlne : (len : ℝ) ≠ 0 := hlen_pos.ne'
    field_simp
    linarith
  rw [hlhs]
  have hdiv : |(c : ℝ) - ((aL + aR : ℕ) : ℝ)| / (len : ℝ) ≤
      (|(cL : ℝ) - (aL : ℝ)| + |(cR : ℝ) - (aR : ℝ)|) / (len : ℝ) :=
    div_le_div_of_nonneg_right htri hlen_pos.le
  linarith

/-! ### Part 1: Parallel logarithmic-round exact Hamming-weight IPP (`exactHWLogIPP`) -/

/-- Fresh per-round random choice table giving a uniform element of `Fin (s.1 + 1)` for every
interval size `s.1 + 1 ∈ {1, ..., m}`. -/
private abbrev SizeCoin (m : ℕ) : Type :=
  ∀ s : Fin m, Fin (s.1 + 1)

private noncomputable def sizeCoinPMF : ∀ m : ℕ, PMF (SizeCoin m)
  | 0 => PMF.pure fun s ↦ s.elim0
  | m + 1 =>
    (sizeCoinPMF m).bind fun prev ↦
      let _ : Nonempty (Fin (m + 1)) := ⟨⟨0, Nat.succ_pos m⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).map fun last s ↦
        Fin.lastCases last (fun j ↦ prev j) s

private lemma sizeCoinPMF_prob_lt :
    ∀ {m : ℕ} (s : Fin m) (cut : ℕ), cut ≤ s.1 + 1 →
      ((sizeCoinPMF m).toOuterMeasure {u : SizeCoin m | (u s).1 < cut}).toReal =
        (cut : ℝ) / ((s.1 + 1 : ℕ) : ℝ)
  | 0, s, _, _ => s.elim0
  | m + 1, s, cut, hcut => by
    have hunif_lt : ∀ (N c : ℕ) (hN : 0 < N), c ≤ N →
        let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).toOuterMeasure
          {x : Fin N | x.1 < c}).toReal = (c : ℝ) / (N : ℝ) := by
      intro N c hN hc _
      rw [pmf_prob_eq_sum]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Set.mem_ofPred_eq, inv_mul_eq_div]
      rw [← sum_div]; congr 1
      refine ((sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < c <;> simp [hi]).trans
        ((sum_filter (s := univ) (p := fun x : Fin N ↦ x.1 < c)
          (fun _ ↦ (1 : ℝ))).symm.trans (by rw [sum_const, nsmul_eq_mul, mul_one]))).trans ?_
      norm_cast
      calc
        #(univ.filter fun x : Fin N ↦ x.1 < c) = #(Finset.range c) :=
          card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) hc⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)
        _ = c := card_range c
    let _ : Nonempty (Fin (m + 1)) := ⟨⟨0, Nat.succ_pos m⟩⟩
    have hmap : ∀ (s₀ : Fin (m + 1)),
        ((sizeCoinPMF (m + 1)).map (fun u ↦ u s₀)) =
          let _ : Nonempty (Fin (s₀.1 + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
          Cslib.Probability.PMF.uniformOfFintype (Fin (s₀.1 + 1)) := by
      intro s₀
      refine Fin.lastCases ?_ (fun j ↦ ?_) s₀
      · rw [sizeCoinPMF, PMF.map_bind]
        let mkCoin (prev : SizeCoin m) (last : Fin (m + 1)) : SizeCoin (m + 1) :=
          fun s ↦ Fin.lastCases (motive := fun i ↦ Fin (i.1 + 1)) last (fun j ↦ prev j) s
        have hid : ∀ prev : SizeCoin m,
            ((Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).map (mkCoin prev)).map
              (fun u : SizeCoin (m + 1) ↦ u (Fin.last m)) =
              Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1)) := fun prev ↦ by
          rw [PMF.map_comp]
          have hfn : ((fun u : SizeCoin (m + 1) ↦ u (Fin.last m)) ∘ mkCoin prev) = id := by
            ext a; simp [mkCoin]
          rw [hfn, PMF.map_id]
        refine (pmf_bind_congr _ fun prev _ ↦ hid prev).trans ?_
        ext x; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (sizeCoinPMF m).tsum_coe, one_mul]
        simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      · simp only [sizeCoinPMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
          Fin.lastCases_castSucc]
        have hconst : ∀ prev : SizeCoin m,
            (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).map (fun _ ↦ prev j) =
              PMF.pure (prev j) := by
          intro prev; ext x; rw [PMF.map_apply, PMF.pure_apply]
          by_cases hx : x = prev j
          · subst hx; simp only [↓reduceIte]; exact PMF.tsum_coe _
          · simp [hx]
        simp_rw [hconst]
        have hprev : (sizeCoinPMF m).map (fun prev ↦ prev j) =
            let _ : Nonempty (Fin (j.1 + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
            Cslib.Probability.PMF.uniformOfFintype (Fin (j.1 + 1)) := by
          ext x
          have h1 := sizeCoinPMF_prob_lt j (x.1 + 1) x.2
          have h2 := sizeCoinPMF_prob_lt j x.1 x.2.le
          have hdiff : (((sizeCoinPMF m).map (fun prev ↦ prev j)) x).toReal =
              ((sizeCoinPMF m).toOuterMeasure {u | (u j).1 < x.1 + 1}).toReal -
                ((sizeCoinPMF m).toOuterMeasure {u | (u j).1 < x.1}).toReal := by
            rw [pmf_prob_eq_sum, pmf_prob_eq_sum, ← sum_sub_distrib, PMF.map_apply,
              tsum_fintype (L := .unconditional _),
              ENNReal.toReal_sum fun u _ ↦ by split_ifs <;> simp [(sizeCoinPMF m).apply_ne_top u]]
            refine sum_congr rfl fun u _ ↦ ?_
            simp only [Set.mem_ofPred_eq]
            split_ifs with hux h1' h2' h2' h1' h2' h2'
            · exfalso; subst hux; omega
            · ring
            · exfalso; subst hux; omega
            · exfalso; subst hux; omega
            · simp
            · exfalso; omega
            · exfalso; exact hux (Fin.ext (by omega))
            · simp
          have hval : (((sizeCoinPMF m).map (fun prev ↦ prev j)) x).toReal =
              ((j.1 + 1 : ℕ) : ℝ)⁻¹ := by
            rw [hdiff, h1, h2, ← sub_div, Nat.cast_add, Nat.cast_one]
            ring
          have hnt := ((sizeCoinPMF m).map (fun prev ↦ prev j)).apply_ne_top x
          rw [← ENNReal.ofReal_toReal hnt, hval, Cslib.Probability.PMF.uniformOfFintype_apply,
            Fintype.card_fin, ← ENNReal.toReal_natCast (j.1 + 1),
            ← ENNReal.toReal_inv, ENNReal.ofReal_toReal]
          simp
        exact hprev
    have hpre : {u : SizeCoin (m + 1) | (u s).1 < cut} =
        (fun u : SizeCoin (m + 1) ↦ u s) ⁻¹' {x : Fin (s.1 + 1) | x.1 < cut} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap s]
    exact hunif_lt (s.1 + 1) cut (Nat.succ_pos _) hcut

/-- Expectation of `if (u s).1 < cut then A else B` under `sizeCoinPMF m`. -/
private lemma sizeCoinPMF_expect_ite {m : ℕ} (s : Fin m) {cut : ℕ} (hcut : cut ≤ s.1 + 1)
    (A B : ℝ) :
    ∑ u : SizeCoin m, (sizeCoinPMF m u).toReal * (if (u s).1 < cut then A else B) =
      (cut : ℝ) / ((s.1 + 1 : ℕ) : ℝ) * A +
        (((s.1 + 1 - cut : ℕ) : ℝ) / ((s.1 + 1 : ℕ) : ℝ)) * B := by
  classical
  have hp := sizeCoinPMF_prob_lt s cut hcut
  have htot := pmf_sum_toReal (sizeCoinPMF m)
  have hsplit : ∀ u : SizeCoin m,
      (sizeCoinPMF m u).toReal * (if (u s).1 < cut then A else B) =
        (sizeCoinPMF m u).toReal * B +
          ((sizeCoinPMF m u).toReal *
            if u ∈ {u : SizeCoin m | (u s).1 < cut} then (1 : ℝ) else 0) * (A - B) := by
    intro u
    by_cases h : (u s).1 < cut
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn : u ∉ {u : SizeCoin m | (u s).1 < cut} ↦ False.elim (hn h)]
      ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc : u ∈ {u : SizeCoin m | (u s).1 < cut} ↦ absurd hc h]
      ring
  simp_rw [hsplit]
  have hpeq : (∑ i : SizeCoin m, (sizeCoinPMF m i).toReal *
      if i ∈ {u : SizeCoin m | (u s).1 < cut} then (1 : ℝ) else 0) =
      ((sizeCoinPMF m).toOuterMeasure {u : SizeCoin m | (u s).1 < cut}).toReal := by
    rw [pmf_prob_eq_sum]
    exact sum_congr rfl fun i _ ↦ by by_cases hi : (i s).1 < cut <;> simp [hi]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, htot, hpeq, hp, Nat.cast_sub hcut]
  have hne : ((s.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Product expectation factorization over `iidSamples μ q`. -/
private lemma iidSamples_expect_prod {α : Type*} [Fintype α] (μ : PMF α) :
    ∀ (q : ℕ) (g : Fin q → α → ℝ),
      ∑ v : Fin q → α, (iidSamples μ q v).toReal * (∏ t : Fin q, g t (v t)) =
        ∏ t : Fin q, ∑ a : α, (μ a).toReal * g t a
  | 0, _ => by
    rw [iidSamples_zero, Fintype.sum_unique]
    have hdef : (default : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
    simp [PMF.pure_apply, hdef]
  | q + 1, g => by
    classical
    have hbind : ∀ (ν : PMF (Fin q → α)) (κ : (Fin q → α) → PMF (Fin (q + 1) → α))
        (F : (Fin (q + 1) → α) → ℝ),
        ∑ w, ((ν.bind κ) w).toReal * F w =
          ∑ h, (ν h).toReal * ∑ w, (κ h w).toReal * F w := by
      intro ν κ F
      have h1 : ∀ w, ((ν.bind κ) w).toReal = ∑ h, (ν h).toReal * (κ h w).toReal := fun w ↦ by
        rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
          ENNReal.toReal_sum fun h _ ↦ ENNReal.mul_ne_top (ν.apply_ne_top h) ((κ h).apply_ne_top w)]
        exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
      simp_rw [h1, sum_mul, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    have hmap : ∀ (h : Fin q → α) (F : (Fin (q + 1) → α) → ℝ),
        ∑ w, ((μ.map (Fin.snoc h)) w).toReal * F w = ∑ a, (μ a).toReal * F (Fin.snoc h a) := by
      intro h F
      have h1 : ∀ w : Fin (q + 1) → α,
          ((μ.map (Fin.snoc (α := fun _ ↦ α) h)) w).toReal =
            ∑ a : α, if w = Fin.snoc (α := fun _ ↦ α) h a then (μ a).toReal else 0 := fun w ↦ by
        rw [PMF.map_apply, tsum_fintype (L := .unconditional _),
          ENNReal.toReal_sum (s := univ) fun a _ ↦ by
            by_cases hw : w = Fin.snoc (α := fun _ ↦ α) h a <;> simp [hw, μ.apply_ne_top a]]
        exact sum_congr rfl fun a _ ↦ by
          by_cases hw : w = Fin.snoc (α := fun _ ↦ α) h a <;> simp [hw]
      simp_rw [h1, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_eq_single (Fin.snoc h a)]
      · simp
      · intro w _ hw; simp [hw]
      · intro hm; exact absurd (mem_univ _) hm
    rw [iidSamples_succ, hbind]
    simp_rw [hmap, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hpull : ∀ h : Fin q → α,
        (∑ a : α, (μ a).toReal * ((∏ i : Fin q, g i.castSucc (h i)) * g (Fin.last q) a)) =
          (∏ i : Fin q, g i.castSucc (h i)) *
            ∑ a : α, (μ a).toReal * g (Fin.last q) a := fun h ↦ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpull, ← mul_assoc, ← sum_mul,
      iidSamples_expect_prod μ q (fun i ↦ g i.castSucc)]

/-- Active interval tracker for `q` parallel binary-splitting descents on `Fin m`. -/
private structure LogTrack (q : ℕ) where
  /-- Whether all prover messages received so far have been well-formed and consistent. -/
  ok : Bool
  /-- Left endpoints of the `q` active intervals. -/
  lo : Fin q → ℕ
  /-- Lengths of the `q` active intervals. -/
  len : Fin q → ℕ
  /-- Claimed Hamming weights of the `q` active intervals. -/
  c : Fin q → ℕ
  /-- Branch directions chosen at the end of the previous round (`true` = left, `false` = right). -/
  lastDir : Fin q → Bool

/-- Advance one round of `q` parallel binary splits given prover left-claims `cL` and fresh coins
`coins : Fin q → SizeCoin m`. -/
private def stepLogTrack {m q : ℕ} (tr : LogTrack q) (cL : Fin q → Fin (m + 1))
    (coins : Fin q → SizeCoin m) : LogTrack q :=
  let valid : Bool :=
    tr.ok && decide (∀ t : Fin q, 2 ≤ tr.len t →
      let half := tr.len t / 2
      let rlen := tr.len t - half
      (cL t).1 ≤ half ∧ (cL t).1 ≤ tr.c t ∧ tr.c t ≤ (cL t).1 + rlen)
  if valid then
    let dir : Fin q → Bool := fun t ↦
      if h : 2 ≤ tr.len t ∧ tr.len t ≤ m then
        let s : Fin m := ⟨tr.len t - 1, by omega⟩
        decide ((coins t s).1 < tr.len t / 2)
      else true
    { ok := true
      lo := fun t ↦ if 2 ≤ tr.len t then (if dir t then tr.lo t else tr.lo t + tr.len t / 2)
                    else tr.lo t
      len := fun t ↦ if 2 ≤ tr.len t then
          (if dir t then tr.len t / 2 else tr.len t - tr.len t / 2) else tr.len t
      c := fun t ↦ if 2 ≤ tr.len t then (if dir t then (cL t).1 else tr.c t - (cL t).1)
                   else tr.c t
      lastDir := dir }
  else
    { tr with ok := false }

private def logTrackInv (m q rem : ℕ) (tr : LogTrack q) : Prop :=
  ∀ t : Fin q, 0 < tr.len t ∧ tr.lo t + tr.len t ≤ m ∧ tr.len t ≤ 2 ^ rem ∧
    (tr.ok = true → tr.c t ≤ tr.len t)

private def logTrackGood (m q rem : ℕ) (tr : LogTrack q) : Prop :=
  tr.ok = true → logTrackInv m q rem tr

private lemma stepLogTrack_good {m q rem : ℕ} {tr : LogTrack q}
    (hg : logTrackGood m q (rem + 1) tr) (cL : Fin q → Fin (m + 1))
    (coins : Fin q → SizeCoin m) :
    logTrackGood m q rem (stepLogTrack tr cL coins) := by
  unfold stepLogTrack
  dsimp only
  split_ifs with hgood
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
    intro _ t
    obtain ⟨hpos, hhi, hpow, hc⟩ := hg hgood.1 t
    by_cases h2 : 2 ≤ tr.len t
    · obtain ⟨hcL, hccL, hcR⟩ := hgood.2 t h2
      have : tr.len t / 2 ≤ 2 ^ rem := by rw [pow_succ] at hpow; omega
      have : tr.len t - tr.len t / 2 ≤ 2 ^ rem := by rw [pow_succ] at hpow; omega
      simp only [h2, ↓reduceIte]
      split_ifs <;> exact ⟨by omega, by omega, by omega, fun _ ↦ by omega⟩
    · have h1 : 1 ≤ 2 ^ rem := Nat.one_le_pow rem 2 (by norm_num)
      simp only [h2, ↓reduceIte]
      exact ⟨hpos, hhi, by omega, fun _ ↦ hc hgood.1⟩
  · intro hok; cases hok

private noncomputable def logPotential {m q : ℕ} (y : Fin m → Bool) (tr : LogTrack q) : ℝ :=
  if tr.ok then
    ∏ t : Fin q, (1 - |(tr.c t : ℝ) - (intervalHW y (tr.lo t) (tr.len t) : ℝ)| / (tr.len t : ℝ))
  else 0

private lemma logPotential_factor_mem_Icc {m : ℕ} (y : Fin m → Bool) {lo len c : ℕ}
    (hlen : 0 < len) (hc : c ≤ len) :
    1 - |(c : ℝ) - (intervalHW y lo len : ℝ)| / (len : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlen_r : (0 : ℝ) < (len : ℝ) := Nat.cast_pos.mpr hlen
  have ha : (intervalHW y lo len : ℝ) ≤ (len : ℝ) := Nat.cast_le.mpr (intervalHW_le y lo len)
  have ha0 : (0 : ℝ) ≤ (intervalHW y lo len : ℝ) := Nat.cast_nonneg _
  have hc_r : (c : ℝ) ≤ (len : ℝ) := Nat.cast_le.mpr hc
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have habs : |(c : ℝ) - (intervalHW y lo len : ℝ)| ≤ (len : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv1 : |(c : ℝ) - (intervalHW y lo len : ℝ)| / (len : ℝ) ≤ 1 :=
    (div_le_one hlen_r).mpr habs
  have hdiv0 : 0 ≤ |(c : ℝ) - (intervalHW y lo len : ℝ)| / (len : ℝ) :=
    div_nonneg (abs_nonneg _) hlen_r.le
  exact ⟨by linarith, by linarith⟩

private lemma stepLogTrack_potential_le {m q rem : ℕ} (y : Fin m → Bool) {tr : LogTrack q}
    (hg : logTrackGood m q (rem + 1) tr) (cL : Fin q → Fin (m + 1)) :
    ∑ coins : Fin q → SizeCoin m,
      (iidSamples (sizeCoinPMF m) q coins).toReal *
        logPotential y (stepLogTrack tr cL coins) ≤
      logPotential y tr := by
  have hpot_nonneg : 0 ≤ logPotential y tr := by
    unfold logPotential
    by_cases hok : tr.ok = true
    · simp only [hok, ↓reduceIte]
      exact prod_nonneg fun t _ ↦
        (logPotential_factor_mem_Icc y (hg hok t).1 ((hg hok t).2.2.2 hok)).1
    · simp [hok]
  unfold stepLogTrack
  dsimp only
  split_ifs with hgood
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
    obtain ⟨hok, hvalid⟩ := hgood
    have hinv := hg hok
    let fac : Fin q → SizeCoin m → ℝ := fun t u ↦
      if h2 : 2 ≤ tr.len t then
        let hlm : tr.len t ≤ m := by have := (hinv t).2.1; omega
        let s : Fin m := ⟨tr.len t - 1, by omega⟩
        let half := tr.len t / 2
        let rlen := tr.len t - half
        if (u s).1 < half then
          1 - |((cL t).1 : ℝ) - (intervalHW y (tr.lo t) half : ℝ)| / (half : ℝ)
        else
          1 - |((tr.c t - (cL t).1 : ℕ) : ℝ) - (intervalHW y (tr.lo t + half) rlen : ℝ)| /
            (rlen : ℝ)
      else
        1 - |(tr.c t : ℝ) - (intervalHW y (tr.lo t) (tr.len t) : ℝ)| / (tr.len t : ℝ)
    have hrew : ∀ (coins : Fin q → SizeCoin m) (dir0 : Fin q → Bool),
        logPotential y
          { ok := true
            lo := fun t ↦ if 2 ≤ tr.len t then
                (if (if h : 2 ≤ tr.len t ∧ tr.len t ≤ m then
                    decide ((coins t ⟨tr.len t - 1, by omega⟩).1 < tr.len t / 2) else true)
                  then tr.lo t else tr.lo t + tr.len t / 2) else tr.lo t
            len := fun t ↦ if 2 ≤ tr.len t then
                (if (if h : 2 ≤ tr.len t ∧ tr.len t ≤ m then
                    decide ((coins t ⟨tr.len t - 1, by omega⟩).1 < tr.len t / 2) else true)
                  then tr.len t / 2 else tr.len t - tr.len t / 2) else tr.len t
            c := fun t ↦ if 2 ≤ tr.len t then
                (if (if h : 2 ≤ tr.len t ∧ tr.len t ≤ m then
                    decide ((coins t ⟨tr.len t - 1, by omega⟩).1 < tr.len t / 2) else true)
                  then (cL t).1 else tr.c t - (cL t).1) else tr.c t
            lastDir := dir0 } = ∏ t : Fin q, fac t (coins t) := by
      intro coins dir0
      simp only [logPotential, ↓reduceIte]
      refine prod_congr rfl fun t _ ↦ ?_
      dsimp only [fac]
      by_cases h2 : 2 ≤ tr.len t
      · have hlm : tr.len t ≤ m := by have := (hinv t).2.1; omega
        have hboth : 2 ≤ tr.len t ∧ tr.len t ≤ m := ⟨h2, hlm⟩
        simp only [h2, hboth, ↓reduceDIte, ↓reduceIte]
        by_cases hlt : (coins t ⟨tr.len t - 1, by omega⟩).1 < tr.len t / 2 <;> simp [hlt]
      · simp [h2]
    refine (le_of_eq (sum_congr rfl fun coins _ ↦
      congrArg (fun z ↦ (iidSamples (sizeCoinPMF m) q coins).toReal * z)
        (hrew coins _))).trans ?_
    rw [iidSamples_expect_prod, logPotential]
    simp only [hok, ↓reduceIte]
    have hplp : ∀ (s : Finset (Fin q)) (f g : Fin q → ℝ),
        (∀ t ∈ s, 0 ≤ f t) → (∀ t ∈ s, f t ≤ g t) → ∏ t ∈ s, f t ≤ ∏ t ∈ s, g t := by
      classical
      intro s f g; refine Finset.induction_on s (by simp) fun a s ha ih h0 h1 ↦ ?_
      rw [prod_insert ha, prod_insert ha]
      have ha0 := h0 a (mem_insert_self a s)
      have ha1 := h1 a (mem_insert_self a s)
      have hs0 : ∀ t ∈ s, 0 ≤ f t := fun t ht ↦ h0 t (mem_insert_of_mem ht)
      exact mul_le_mul ha1 (ih hs0 fun t ht ↦ h1 t (mem_insert_of_mem ht))
        (prod_nonneg hs0) (ha0.trans ha1)
    refine hplp univ _ _ (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    · refine sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      dsimp only [fac]
      by_cases h2 : 2 ≤ tr.len t
      · obtain ⟨hcL, hccL, hcR⟩ := hvalid t h2
        simp only [h2, ↓reduceDIte]
        split_ifs
        · exact (logPotential_factor_mem_Icc y (by omega) hcL).1
        · exact (logPotential_factor_mem_Icc y (by omega) (by omega)).1
      · simp only [h2, ↓reduceDIte]
        exact (logPotential_factor_mem_Icc y (hinv t).1 ((hinv t).2.2.2 hok)).1
    · dsimp only [fac]
      by_cases h2 : 2 ≤ tr.len t
      · have hlm : tr.len t ≤ m := by have := (hinv t).2.1; omega
        obtain ⟨hcL, hccL, hcR⟩ := hvalid t h2
        simp only [h2, ↓reduceDIte]
        let s : Fin m := ⟨tr.len t - 1, by omega⟩
        have hs1 : s.1 + 1 = tr.len t := by dsimp [s]; omega
        have hcut : tr.len t / 2 ≤ s.1 + 1 := by omega
        rw [sizeCoinPMF_expect_ite s hcut, hs1,
          intervalHW_split y (tr.lo t) (tr.len t) (tr.len t / 2) (by omega)]
        exact binary_split_step_le h2 hcL hcR hccL
      · simp only [h2, ↓reduceDIte, ← sum_mul, pmf_sum_toReal, one_mul]
        exact le_rfl
  · simpa [logPotential] using hpot_nonneg

/-- Encode `dir : Fin q → Bool` as a length-`q` bit list. -/
private def encodeDirs {q : ℕ} (dir : Fin q → Bool) : List Bool :=
  encodeVec (fun b : Bool ↦ [b]) dir

/-- Decode a length-`q` bit list into `Option (Fin q → Bool)`. -/
private def decodeDirs (q : ℕ) (bs : List Bool) : Option (Fin q → Bool) :=
  decodeVec 1 (fun l ↦ match l with | [b] => some b | _ => none) q bs

private lemma length_encodeDirs {q : ℕ} (dir : Fin q → Bool) :
    (encodeDirs dir).length = q := by
  unfold encodeDirs
  simpa using length_encodeVec (ℓ := 1) (fun _ : Bool ↦ rfl) dir

private lemma decodeDirs_encodeDirs {q : ℕ} (dir : Fin q → Bool) :
    decodeDirs q (encodeDirs dir) = some dir :=
  decodeVec_encodeVec (ℓ := 1) (fun _ : Bool ↦ rfl) (fun _ : Bool ↦ rfl) dir

/-- Encode `q` left-half weight claims `Fin q → Fin (m + 1)`. -/
private def encodeClaims {m q : ℕ} (v : Fin q → Fin (m + 1)) : List Bool :=
  encodeVec encodeFin v

/-- Decode `q` left-half weight claims. -/
private def decodeClaims (m q : ℕ) (bs : List Bool) : Option (Fin q → Fin (m + 1)) :=
  decodeVec (Nat.clog 2 (m + 1)) (decodeFin (m + 1)) q bs

private lemma length_encodeClaims {m q : ℕ} (v : Fin q → Fin (m + 1)) :
    (encodeClaims v).length = q * Nat.clog 2 (m + 1) :=
  length_encodeVec (fun i : Fin (m + 1) ↦ length_encodeFin i) v

private lemma decodeClaims_encodeClaims {m q : ℕ} (v : Fin q → Fin (m + 1)) :
    decodeClaims m q (encodeClaims v) = some v :=
  decodeVec_encodeVec (fun i : Fin (m + 1) ↦ length_encodeFin i)
    (fun i : Fin (m + 1) ↦ decodeFin_encodeFin i) v

/-- Parallel logarithmic-round (`⌈log₂ m⌉`-round) non-tolerant IPP for exact Hamming weight
`HW_m(W)` with repetition count `q` (instantiating Corollary 3.2, Theorem 4.4, Theorem 4.10, and
Proposition 4.11 under pure standard Lean axioms). -/
noncomputable def exactHWLogIPP (m W q : ℕ) :
    OracleProtocol (Fin m) Bool (Fin m) Bool PUnit :=
  let d := Nat.clog 2 m
  let initTrack : LogTrack q :=
    { ok := decide (0 < m ∧ W ≤ m)
      lo := fun _ ↦ 0
      len := fun _ ↦ m
      c := fun _ ↦ W
      lastDir := fun _ ↦ true }
  { rounds := d
    VState := LogTrack q × (Fin d → Fin q → SizeCoin m)
    PState := Option (Fin m → Bool) × (Fin q → ℕ) × (Fin q → ℕ)
    vInit := (iidSamples (iidSamples (sizeCoinPMF m) q) d).map fun allCoins ↦ (initTrack, allCoins)
    pInit := PMF.pure (none, fun _ ↦ 0, fun _ ↦ m)
    vSend := fun k sv ↦
      let msg := if k.1 = 0 then [] else encodeDirs sv.1.lastDir
      .ret (msg, sv)
    vRecv := fun k sv mp ↦
      match decodeClaims m q mp with
      | none => ({ sv.1 with ok := false }, sv.2)
      | some cL => (stepLogTrack sv.1 cL (sv.2 k), sv.2)
    pRespond := fun k sp mv ↦
      let upd : (Fin q → ℕ) × (Fin q → ℕ) :=
        if k.1 = 0 then (sp.2.1, sp.2.2)
        else match decodeDirs q mv with
          | none => (sp.2.1, sp.2.2)
          | some dir =>
            (fun t ↦ if 2 ≤ sp.2.2 t then
                (if dir t then sp.2.1 t else sp.2.1 t + sp.2.2 t / 2) else sp.2.1 t,
             fun t ↦ if 2 ≤ sp.2.2 t then
                (if dir t then sp.2.2 t / 2 else sp.2.2 t - sp.2.2 t / 2) else sp.2.2 t)
      let replyWith (y : Fin m → Bool) : List Bool ×
          (Option (Fin m → Bool) × (Fin q → ℕ) × (Fin q → ℕ)) :=
        let cL : Fin q → Fin (m + 1) := fun t ↦
          if 2 ≤ upd.2 t then
            let w := intervalHW y (upd.1 t) (upd.2 t / 2)
            if hw : w < m + 1 then ⟨w, hw⟩ else ⟨0, Nat.succ_pos m⟩
          else ⟨0, Nat.succ_pos m⟩
        (encodeClaims cL, (some y, upd))
      match sp.1 with
      | some y => .ret (replyWith y)
      | none => (OracleProg.queryVec (fun j : Fin m ↦ j)).andThen fun y ↦ .ret (replyWith y)
    vDecide := fun sv ↦
      if h : sv.1.ok = true ∧ (∀ t : Fin q, sv.1.lo t < m) then
        (OracleProg.queryVec (fun t : Fin q ↦ (⟨sv.1.lo t, h.2 t⟩ : Fin m))).andThen fun ans ↦
          .ret (decide (∀ t : Fin q, sv.1.c t = if ans t = true then 1 else 0))
      else
        .ret false }

/-- Convert a length-`d` `iidSamples μ d` index from front to back: splitting off coordinate `idx`
for `idx < d`. -/
private lemma iidSamples_expect_coord {α : Type*} [Fintype α] (μ : PMF α) {d : ℕ}
    (k : Fin d) (F : (Fin d → α) → ℝ) (G : (Fin d → α) → ℝ)
    (hind : ∀ v : Fin d → α,
      ∑ a : α, (μ a).toReal * F (Function.update v k a) ≤ G v) :
    ∑ v : Fin d → α, (iidSamples μ d v).toReal * F v ≤
      ∑ v : Fin d → α, (iidSamples μ d v).toReal * G v := by
  have hprod : ∀ r : ℕ, ∀ v : Fin r →
    α, (iidSamples μ r v).toReal = ∏ i : Fin r, (μ (v i)).toReal := by
    intro r
    induction r with
    | zero =>
      intro v; have : v = Fin.elim0 := Subsingleton.elim _ _; subst this; simp
    | succ r ih =>
      intro v
      rw [iidSamples_succ, PMF.bind_apply, tsum_fintype (L := .unconditional _),
        sum_eq_single (Fin.init v)]
      · rw [ENNReal.toReal_mul, ih, PMF.map_apply, tsum_fintype (L := .unconditional _),
          sum_eq_single (v (Fin.last r))]
        · simp [Fin.snoc_init_self v, Fin.prod_univ_castSucc, Fin.init]
        · intro a _ ha
          have hne : v ≠ Fin.snoc (Fin.init v) a := fun heq ↦
            ha (by simpa using (congrFun heq (Fin.last r)).symm)
          simp [hne]
        · intro hm; exact absurd (mem_univ _) hm
      · intro h _ hh
        have h0 : (μ.map (Fin.snoc h)) v = 0 := by
          rw [PMF.map_apply, tsum_fintype (L := .unconditional _)]
          refine sum_eq_zero fun a _ ↦ ?_
          have hne : v ≠ Fin.snoc h a := fun heq ↦
            hh (funext fun i ↦ by simpa [Fin.init] using (congrFun heq i.castSucc).symm)
          simp [hne]
        simp [h0]
      · intro hm; exact absurd (mem_univ _) hm
  -- Average LHS over a fresh `a : α` replacing `v k` (which preserves `iidSamples μ d`).
  have hinv : ∑ v : Fin d → α, (iidSamples μ d v).toReal * F v =
      ∑ v : Fin d → α, (iidSamples μ d v).toReal *
        ∑ a : α, (μ a).toReal * F (Function.update v k a) := by
    classical
    simp_rw [mul_sum]
    rw [sum_comm]
    have hswap : ∀ a : α,
        ∑ v : Fin d → α, (iidSamples μ d v).toReal * ((μ a).toReal * F (Function.update v k a)) =
          ∑ w : Fin d → α, (iidSamples μ d w).toReal * (if w k = a then F w else 0) := by
      intro a
      classical
      rw [← sum_fiberwise_of_maps_to (g := fun v : Fin d → α ↦ Function.update v k a)
        (fun v _ ↦ mem_univ _)]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases hwk : w k = a
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hwk hn]
        have hfib : (univ.filter fun v : Fin d → α ↦ Function.update v k a = w) =
            univ.image (fun b : α ↦ Function.update w k b) := by
          ext v
          simp only [mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hvw
            refine ⟨v k, ?_⟩
            funext i
            by_cases hik : i = k
            · subst hik; simp
            · have := congrFun hvw i; simpa [hik] using this.symm
          · rintro ⟨b, rfl⟩
            funext i
            by_cases hik : i = k
            · subst hik; simp [hwk]
            · simp [hik]
        have hinj : Function.Injective (fun b : α ↦ Function.update w k b) := fun b₁ b₂ hb ↦ by
          have := congrFun hb k; simpa using this
        rw [hfib, sum_image (fun b₁ _ b₂ _ hb ↦ hinj hb)]
        have hterm : ∀ b : α,
            (iidSamples μ d (Function.update w k b)).toReal *
              ((μ a).toReal * F (Function.update (Function.update w k b) k a)) =
            (μ b).toReal * ((μ a).toReal *
              ((∏ i ∈ univ.erase k, (μ (w i)).toReal) * F w)) := by
          intro b
          have hupd : Function.update (Function.update w k b) k a = w := by
            rw [Function.update_idem, ← hwk, Function.update_eq_self]
          rw [hupd, hprod d (Function.update w k b), ← mul_prod_erase univ _ (mem_univ k)]
          have herase : ∏ i ∈ univ.erase k, (μ (Function.update w k b i)).toReal =
              ∏ i ∈ univ.erase k, (μ (w i)).toReal :=
            prod_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]
          rw [Function.update_self, herase]; ring
        simp_rw [hterm]
        rw [← sum_mul, pmf_sum_toReal, one_mul, hprod d w,
          ← mul_prod_erase univ (fun i ↦ (μ (w i)).toReal) (mem_univ k), hwk]
        ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hwk, mul_zero]
        refine sum_eq_zero fun v hv ↦ ?_
        have := congrFun (mem_filter.mp hv).2 k
        simp only [Function.update_self] at this
        exact absurd this.symm hwk
    simp_rw [hswap]
    rw [sum_comm]
    refine (sum_congr rfl fun w _ ↦ ?_).symm
    rw [sum_eq_single (w k)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro a _ ha; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm ha, mul_zero]
    · intro hm; exact absurd (mem_univ _) hm
  rw [hinv]
  exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hind v) ENNReal.toReal_nonneg

/-- **Full specification of `exactHWLogIPP m W q`** (`0 < m`, `W ≤ m`):
1. `rounds = Nat.clog 2 m`,
2. worst-case verifier queries `≤ q` and verifier samples `0`,
3. worst-case honest-prover distinct queries `≤ m` and prover samples `0`,
4. worst-case total communication `≤ Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1))` bits,
5. **perfect completeness**: `absHammingWeight y = W → honestAcceptProb y y unitPMF = 1`,
6. **universal soundness**: against *every* adaptive cheating prover `C`,
   `acceptProbAgainst y unitPMF C ≤ (1 - hwDist y (W / m)) ^ q`. -/
theorem exactHWLogIPP_spec {m W : ℕ} (hm : 0 < m) (hW : W ≤ m) (q : ℕ) :
    let P := exactHWLogIPP m W q
    P.rounds = Nat.clog 2 m ∧
      (∀ y, P.VerifierQueriesAtMost y q) ∧
      (∀ y, P.VerifierSamplesAtMost y 0) ∧
      (∀ y, P.ProverDistinctQueriesAtMost y y m) ∧
      (∀ y, P.ProverSamplesAtMost y y 0) ∧
      (∀ y, P.CommBitsAtMost y y (Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1)))) ∧
      (∀ y, absHammingWeight y = W → P.honestAcceptProb y y unitPMF = 1) ∧
      (∀ y (C : CheatingProver P.rounds),
        P.acceptProbAgainst y unitPMF C ≤ (1 - hwDist y ((W : ℝ) / (m : ℝ))) ^ q) := by
  intro P
  let d := Nat.clog 2 m
  have hPr : P.rounds = d := rfl
  refine ⟨rfl, fun y sv _ ↦ ?_, fun y sv _ ↦ ?_, fun y sv _ sp hsp ↦ ?_, fun y sv _ sp _ ↦ ?_,
    fun y sv _ sp _ ↦ ?_, fun y hy ↦ ?_, fun y C ↦ ?_⟩
  · -- Verifier query complexity ≤ q (0 during rounds, ≤ q in vDecide).
    have haux : ∀ idx (s : P.VState), P.vQueryFrom (fun _ ↦ true) y idx s q := by
      intro idx s
      induction hrem : d - idx using Nat.strong_induction_on generalizing idx s with
      | _ _ ih =>
        refine (P.vQueryFrom_iff (fun _ ↦ true) y idx s q).mpr ?_
        by_cases hlt : idx < d
        · simp only [hPr, hlt, ↓reduceDIte]
          exact fun mp ↦ ih (d - (idx + 1)) (by omega) (idx + 1) _ rfl
        · simp only [hPr, hlt, ↓reduceDIte]; dsimp only [P, exactHWLogIPP]
          split_ifs with hok
          · have hqv := OracleProg.queryBudget_queryVec (X := PUnit) (fun _ ↦ true) y
              (fun t : Fin q ↦ (⟨s.1.lo t, hok.2 t⟩ : Fin m)) 0
              (post := fun ans r ↦ (OracleProg.ret (X := PUnit)
                (decide (∀ t : Fin q, s.1.c t = if ans t = true then 1 else 0))).QueryBudget
                (fun _ ↦ true) y r (fun _ _ ↦ True)) (fun _ _ ↦ trivial)
            exact (OracleProg.queryBudget_andThen hqv).mono (by omega) fun _ _ _ _ _ ↦ trivial
          · trivial
    exact haux 0 sv
  · -- Verifier sample complexity ≤ 0.
    have haux : ∀ idx (s : P.VState), P.vSampleFrom y idx s 0 := by
      intro idx s
      induction hrem : d - idx using Nat.strong_induction_on generalizing idx s with
      | _ _ ih =>
        refine (P.vSampleFrom_iff y idx s 0).mpr ?_
        by_cases hlt : idx < d
        · simp only [hPr, hlt, ↓reduceDIte]
          exact fun mp ↦ ih (d - (idx + 1)) (by omega) (idx + 1) _ rfl
        · simp only [hPr, hlt, ↓reduceDIte]; dsimp only [P, exactHWLogIPP]
          split_ifs with hok
          · exact OracleProg.sampleBudget_andThen
              (OracleProg.sampleBudget_queryVec y _ 0 trivial)
          · trivial
    exact haux 0 sv
  · -- Prover distinct query complexity ≤ m (queries all m coords once in round 0, cached after).
    have haux : ∀ idx (s : P.VState) (p : P.PState) (seen : Finset (Fin m)),
        (p.1.isSome → #seen ≤ m) → P.pDistinctFrom y y m idx s p seen := by
      intro idx s p seen hseen
      induction hrem : d - idx using Nat.strong_induction_on generalizing idx s p seen with
      | _ _ ih =>
        refine (P.pDistinctFrom_iff y y m idx s p seen).mpr ?_
        by_cases hlt : idx < d
        · simp only [hPr, hlt, ↓reduceDIte]; dsimp only [P, exactHWLogIPP]
          cases hp1 : p.1 with
          | some y' =>
            exact ih (d - (idx + 1)) (by omega) (idx + 1) _ _ seen
              (fun _ ↦ hseen (by simp [hp1])) rfl
          | none =>
            exact OracleProg.distinctQueryPost_andThen
              (OracleProg.distinctQueryPost_queryVec y (fun j : Fin m ↦ j) seen
                (ih (d - (idx + 1)) (by omega) (idx + 1) _ _ _
                  (fun _ ↦ (card_le_card (subset_univ _)).trans (by simp)) rfl))
        · simp only [hPr, hlt, ↓reduceDIte]
          exact (card_le_card (subset_univ seen)).trans (by simp)
    exact haux 0 sv sp ∅ fun _ ↦ by simp
  · -- Prover sample complexity ≤ 0.
    have haux : ∀ idx (s : P.VState) (p : P.PState), P.pSampleFrom y y idx s p 0 := by
      intro idx s p
      induction hrem : d - idx using Nat.strong_induction_on generalizing idx s p with
      | _ _ ih =>
        refine (P.pSampleFrom_iff y y idx s p 0).mpr ?_
        by_cases hlt : idx < d
        · simp only [hPr, hlt, ↓reduceDIte]; dsimp only [P, exactHWLogIPP]
          cases p.1 with
          | some _ => exact ih (d - (idx + 1)) (by omega) (idx + 1) _ _ rfl
          | none =>
            exact OracleProg.sampleBudget_andThen
              (OracleProg.sampleBudget_queryVec y (fun j : Fin m ↦ j) 0
                (ih (d - (idx + 1)) (by omega) (idx + 1) _ _ rfl))
        · simp only [hPr, hlt, ↓reduceDIte]
    exact haux 0 sv sp
  · -- Communication ≤ d * (q + q * clog 2 (m + 1)).
    let perRound := q + q * Nat.clog 2 (m + 1)
    have haux : ∀ idx (s : P.VState) (p : P.PState) (b : ℕ),
        (d - idx) * perRound ≤ b → P.commFrom y y idx s p b := by
      intro idx s p b hb
      induction hrem : d - idx using Nat.strong_induction_on generalizing idx s p b with
      | _ _ ih =>
        refine (P.commFrom_iff y y idx s p b).mpr ?_
        by_cases hlt : idx < d
        · simp only [hPr, hlt, ↓reduceDIte]; dsimp only [P, exactHWLogIPP]
          have hmv : (if idx = 0 then ([] : List Bool) else encodeDirs s.1.lastDir).length ≤ q := by
            split_ifs <;> simp [length_encodeDirs]
          have hstep : ∀ cL : Fin q → Fin (m + 1),
              (if idx = 0 then ([] : List Bool) else encodeDirs s.1.lastDir).length +
                (encodeClaims cL).length ≤ perRound := fun cL ↦ by
            rw [length_encodeClaims]; dsimp [perRound]; omega
          have hsub : ∀ len ≤ perRound, len ≤ b ∧ (d - (idx + 1)) * perRound ≤ b - len := by
            intro len hlen
            have hmul : (d - idx) * perRound = perRound + (d - (idx + 1)) * perRound := by
              rw [show d - idx = (d - (idx + 1)) + 1 by omega, Nat.add_mul, one_mul, add_comm]
            exact ⟨by omega, by omega⟩
          cases p.1 with
          | some _ =>
            obtain ⟨h1, h2⟩ := hsub _ (hstep _)
            exact ⟨h1, ih (d - (idx + 1)) (by omega) (idx + 1) _ _ _ h2 rfl⟩
          | none =>
            refine OracleProg.forallOutcomes_andThen
              (OracleProg.forallOutcomes_queryVec y (fun j : Fin m ↦ j) ?_)
            obtain ⟨h1, h2⟩ := hsub _ (hstep _)
            exact ⟨h1, ih (d - (idx + 1)) (by omega) (idx + 1) _ _ _ h2 rfl⟩
        · simp only [hPr, hlt, ↓reduceDIte]
    simpa using haux 0 sv sp (d * perRound) (by simp)
  · -- Perfect completeness: when `absHammingWeight y = W`, every coin vector accepts with prob 1.
    have hrun : ∀ (allCoins : Fin d → Fin q → SizeCoin m) (idx : ℕ) (tr : LogTrack q)
        (optY : Option (Fin m → Bool)) (pLo pLen : Fin q → ℕ),
        idx ≤ d →
        (optY = none ∨ optY = some y) →
        (if idx = 0 then pLo = tr.lo ∧ pLen = tr.len
         else
           (∀ t, tr.lo t = if 2 ≤ pLen t then
              (if tr.lastDir t then pLo t else pLo t + pLen t / 2) else pLo t) ∧
           (∀ t, tr.len t = if 2 ≤ pLen t then
              (if tr.lastDir t then pLen t / 2 else pLen t - pLen t / 2) else pLen t)) →
        tr.ok = true →
        logTrackInv m q (d - idx) tr →
        (∀ t : Fin q, tr.c t = intervalHW y (tr.lo t) (tr.len t)) →
        P.runFrom y unitPMF (P.honestStrategy y unitPMF) idx
          (tr, allCoins) (optY, pLo, pLen) = PMF.pure true := by
      intro allCoins idx tr optY pLo pLen hle hopt hsync hok hinv hce
      induction hrem : d - idx using Nat.strong_induction_on
        generalizing idx tr optY pLo pLen with
      | _ _ ih =>
        by_cases hlt : idx < d
        · refine (P.runFrom_lt y unitPMF (P.honestStrategy y unitPMF) hlt
            (tr, allCoins) (optY, pLo, pLen)).trans ?_
          let cL : Fin q → Fin (m + 1) := fun t ↦
            if 2 ≤ tr.len t then
              let w := intervalHW y (tr.lo t) (tr.len t / 2)
              if hw : w < m + 1 then ⟨w, hw⟩ else ⟨0, Nat.succ_pos m⟩
            else ⟨0, Nat.succ_pos m⟩
          have hcL_val : ∀ t : Fin q, 2 ≤ tr.len t →
              (cL t).1 = intervalHW y (tr.lo t) (tr.len t / 2) := by
            intro t h2
            have hwle := intervalHW_le y (tr.lo t) (tr.len t / 2)
            have hhi := (hinv t).2.1
            have hwlt : intervalHW y (tr.lo t) (tr.len t / 2) < m + 1 := by omega
            dsimp only [cL]; simp only [h2, ↓reduceIte, hwlt, ↓reduceDIte]
          have hvalid : ∀ t : Fin q, 2 ≤ tr.len t →
              (cL t).1 ≤ tr.len t / 2 ∧ (cL t).1 ≤ tr.c t ∧
                tr.c t ≤ (cL t).1 + (tr.len t - tr.len t / 2) := by
            intro t h2
            rw [hcL_val t h2, hce t,
              intervalHW_split y (tr.lo t) (tr.len t) (tr.len t / 2) (by omega)]
            exact ⟨intervalHW_le y _ _, by omega,
              by have := intervalHW_le y (tr.lo t + tr.len t / 2) (tr.len t - tr.len t / 2); omega⟩
          have hv : (tr.ok && decide (∀ t : Fin q, 2 ≤ tr.len t →
              (cL t).1 ≤ tr.len t / 2 ∧ (cL t).1 ≤ tr.c t ∧
                tr.c t ≤ (cL t).1 + (tr.len t - tr.len t / 2))) = true := by
            rw [Bool.and_eq_true, decide_eq_true_iff]; exact ⟨hok, hvalid⟩
          let tr' := stepLogTrack tr cL (allCoins ⟨idx, hlt⟩)
          have htr'_ok : tr'.ok = true := by dsimp [tr', stepLogTrack]; simp [hv]
          have htr'_inv : logTrackInv m q (d - (idx + 1)) tr' := by
            have hgd : logTrackGood m q ((d - (idx + 1)) + 1) tr := by
              rw [show d - (idx + 1) + 1 = d - idx by omega]
              exact fun _ ↦ hinv
            exact stepLogTrack_good hgd cL (allCoins ⟨idx, hlt⟩) htr'_ok
          have htr'_eq : tr' =
              let dir : Fin q → Bool := fun t ↦
                if h : 2 ≤ tr.len t ∧ tr.len t ≤ m then
                  decide ((allCoins ⟨idx, hlt⟩ t ⟨tr.len t - 1, by omega⟩).1 < tr.len t / 2)
                else true
              { ok := true
                lo := fun t ↦ if 2 ≤ tr.len t then
                    (if dir t then tr.lo t else tr.lo t + tr.len t / 2) else tr.lo t
                len := fun t ↦ if 2 ≤ tr.len t then
                    (if dir t then tr.len t / 2 else tr.len t - tr.len t / 2) else tr.len t
                c := fun t ↦ if 2 ≤ tr.len t then
                    (if dir t then (cL t).1 else tr.c t - (cL t).1) else tr.c t
                lastDir := dir } := by
            dsimp only [tr', stepLogTrack]
            exact ite_eq_left_iff.mpr fun hn ↦ absurd hv hn
          have htr'_ce : ∀ t : Fin q, tr'.c t = intervalHW y (tr'.lo t) (tr'.len t) := by
            intro t; rw [htr'_eq]; dsimp only
            by_cases h2 : 2 ≤ tr.len t
            · simp only [h2, ↓reduceIte]
              by_cases hlm : 2 ≤ tr.len t ∧ tr.len t ≤ m
              · simp only [hlm, and_self, ↓reduceDIte]
                by_cases hlt2 : (allCoins ⟨idx, hlt⟩ t ⟨tr.len t - 1, by omega⟩).1 < tr.len t / 2
                · simp only [decide_eq_true hlt2, ↓reduceIte]; exact hcL_val t h2
                · simp only [decide_eq_false hlt2, Bool.false_eq_true, ↓reduceIte, hce t,
                    hcL_val t h2,
                    intervalHW_split y (tr.lo t) (tr.len t) (tr.len t / 2) (by omega)]
                  omega
              · have := (hinv t).2.1; exact absurd ⟨h2, by omega⟩ hlm
            · simp only [h2, ↓reduceIte, hce t]
          have htr'_sync : (∀ t, tr'.lo t = if 2 ≤ tr.len t then
                (if tr'.lastDir t then tr.lo t else tr.lo t + tr.len t / 2) else tr.lo t) ∧
              (∀ t, tr'.len t = if 2 ≤ tr.len t then
                (if tr'.lastDir t then tr.len t / 2 else tr.len t - tr.len t / 2)
                else tr.len t) := by
            rw [htr'_eq]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
          let mv := if idx = 0 then ([] : List Bool) else encodeDirs tr.lastDir
          have hsend : (P.vSend ⟨idx, hlt⟩ (tr, allCoins)).eval y unitPMF =
              PMF.pure (mv, (tr, allCoins)) := rfl
          have hresp : (P.pRespond ⟨idx, hlt⟩ (optY, pLo, pLen) mv).eval y unitPMF =
              PMF.pure (encodeClaims cL, (some y, tr.lo, tr.len)) := by
            have hupd : (if idx = 0 then (pLo, pLen)
                else match decodeDirs q mv with
                  | none => (pLo, pLen)
                  | some dir =>
                    (fun t ↦ if 2 ≤ pLen t then
                        (if dir t then pLo t else pLo t + pLen t / 2) else pLo t,
                     fun t ↦ if 2 ≤ pLen t then
                        (if dir t then pLen t / 2 else pLen t - pLen t / 2) else pLen t)) =
                (tr.lo, tr.len) := by
              by_cases h0 : idx = 0
              · simp only [h0, ↓reduceIte] at hsync ⊢
                exact Prod.ext hsync.1 hsync.2
              · simp only [h0, ↓reduceIte, mv, decodeDirs_encodeDirs] at hsync ⊢
                exact Prod.ext (funext fun t ↦ (hsync.1 t).symm)
                  (funext fun t ↦ (hsync.2 t).symm)
            rcases hopt with rfl | rfl
            · dsimp only [P, exactHWLogIPP]
              rw [hupd, OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind,
                OracleProg.eval_ret]
            · dsimp only [P, exactHWLogIPP]
              rw [hupd, OracleProg.eval_ret]
          have hrecv : P.vRecv ⟨idx, hlt⟩ (tr, allCoins) (encodeClaims cL) = (tr', allCoins) := by
            simp [P, exactHWLogIPP, decodeClaims_encodeClaims, tr']
          refine (PMF.pure_bind (mv, (tr, allCoins)) _).trans ?_
          dsimp only
          refine (congrArg (fun μ ↦ PMF.bind μ _)
            ((P.honestStrategy_respond y unitPMF ⟨idx, hlt⟩ (optY, pLo, pLen) mv).trans
              hresp)).trans ?_
          refine (PMF.pure_bind _ _).trans ?_
          rw [hrecv]
          exact ih (d - (idx + 1)) (by omega) (idx + 1) tr' (some y) tr.lo tr.len (by omega)
            (Or.inr rfl) (by simp [htr'_sync]) htr'_ok htr'_inv htr'_ce rfl
        · have hd_eq : d - idx = 0 := by omega
          refine (P.runFrom_ge y unitPMF (P.honestStrategy y unitPMF) hlt
            (tr, allCoins) (optY, pLo, pLen)).trans ?_
          have hlo : ∀ t : Fin q, tr.lo t < m := fun t ↦ by
            have := (hinv t).1; have := (hinv t).2.1; omega
          have hcond : tr.ok = true ∧ ∀ t : Fin q, tr.lo t < m := ⟨hok, hlo⟩
          have hvdec : P.vDecide (tr, allCoins) =
              (OracleProg.queryVec (fun t : Fin q ↦ (⟨tr.lo t, hlo t⟩ : Fin m))).andThen fun ans ↦
                .ret (decide (∀ t : Fin q, tr.c t = if ans t = true then 1 else 0)) := by
            dsimp only [P, exactHWLogIPP]
            split_ifs; rfl
          rw [hvdec, OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind,
            OracleProg.eval_ret]
          congr 1; rw [decide_eq_true_iff]; intro t
          have hlen1 : tr.len t = 1 := by
            have h1 := (hinv t).1; have h2 := (hinv t).2.2.1
            rw [hd_eq, pow_zero] at h2; omega
          rw [hce t, hlen1, intervalHW_one y (hlo t)]
    have hinit_inv : logTrackInv m q d
        { ok := decide (0 < m ∧ W ≤ m), lo := fun _ ↦ 0, len := fun _ ↦ m, c := fun _ ↦ W,
          lastDir := fun _ ↦ true } := fun _ ↦
      ⟨hm, by dsimp; omega, Nat.le_pow_clog Nat.one_lt_two m, fun _ ↦ hW⟩
    have hall : P.runAgainst y unitPMF (P.honestStrategy y unitPMF) = PMF.pure true := by
      rw [P.runAgainst_honestStrategy_eq_bind]
      dsimp only [P, exactHWLogIPP]
      rw [PMF.bind_map]
      have hbody : ∀ allCoins : Fin d → Fin q → SizeCoin m,
          (PMF.pure (none, (fun _ : Fin q ↦ 0), fun _ : Fin q ↦ m)).bind
            (fun sc ↦ P.runFrom y unitPMF (P.honestStrategy y unitPMF) 0
              ({ ok := decide (0 < m ∧ W ≤ m), lo := fun _ ↦ 0, len := fun _ ↦ m, c := fun _ ↦ W,
                 lastDir := fun _ ↦ true }, allCoins) sc) = PMF.pure true := fun allCoins ↦ by
        rw [PMF.pure_bind]
        exact hrun allCoins 0 _ none _ _ (Nat.zero_le d) (Or.inl rfl) (by simp)
          (decide_eq_true ⟨hm, hW⟩) hinit_inv (fun _ ↦ by dsimp; rw [intervalHW_full, hy])
      refine (pmf_bind_congr _ fun allCoins _ ↦ hbody allCoins).trans ?_
      ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact P.honestAcceptProb_eq_one_of_pure y y unitPMF hall
  · -- Soundness: backward supermartingale induction over `idx = d, d - 1, ..., 0`.
    let coinLaw := iidSamples (sizeCoinPMF m) q
    have hpt : ∀ (j : ℕ), j ≤ d → ∀ (tr₀ : LogTrack q) (sc : C.State),
        logTrackGood m q (d - j) tr₀ →
        ∑ v : Fin d → Fin q → SizeCoin m, (iidSamples coinLaw d v).toReal *
          ((P.runFrom y unitPMF C j (tr₀, v) sc) true).toReal ≤
        logPotential y tr₀ := by
      intro j hjd
      induction hrj : d - j using Nat.strong_induction_on generalizing j with
      | _ _ ihj =>
        intro tr₀ sc hgd₀
        have hpot0 : 0 ≤ logPotential y tr₀ := by
          unfold logPotential
          split_ifs with hok
          · exact prod_nonneg fun t _ ↦
              (logPotential_factor_mem_Icc y (hgd₀ hok t).1 ((hgd₀ hok t).2.2.2 hok)).1
          · exact le_rfl
        by_cases hj : j < d
        · let kj : Fin d := ⟨j, hj⟩
          let respPMF : PMF (List Bool × C.State) :=
            C.respond kj sc (if j = 0 then [] else encodeDirs tr₀.lastDir)
          let nextTr : List Bool → (Fin q → SizeCoin m) → LogTrack q := fun mp u ↦
            match decodeClaims m q mp with
            | none => { tr₀ with ok := false }
            | some cL => stepLogTrack tr₀ cL u
          have hgd_next : ∀ mp u, logTrackGood m q (d - (j + 1)) (nextTr mp u) := by
            intro mp u
            dsimp only [nextTr]
            cases decodeClaims m q mp with
            | none => intro hok; cases hok
            | some cL =>
              have hgd' : logTrackGood m q ((d - (j + 1)) + 1) tr₀ := by
                rwa [show d - (j + 1) + 1 = d - j by omega, hrj]
              exact stepLogTrack_good hgd' cL u
          have hno_kj : ∀ (i : ℕ), j < i → ∀ (tr₁ : LogTrack q) (sc₁ : C.State)
              (v : Fin d → Fin q → SizeCoin m) (u : Fin q → SizeCoin m),
              P.runFrom y unitPMF C i (tr₁, Function.update v kj u) sc₁ =
                P.runFrom y unitPMF C i (tr₁, v) sc₁ := by
            intro i hji
            induction hri : d - i using Nat.strong_induction_on generalizing i with
            | _ _ ihi =>
              intro tr₁ sc₁ v u
              by_cases hi : i < d
              · have hi' : i < P.rounds := hi
                refine (P.runFrom_lt y unitPMF C hi' _ _).trans
                  (Eq.trans ?_ (P.runFrom_lt y unitPMF C hi' _ _).symm)
                have hne : (⟨i, hi⟩ : Fin d) ≠ kj := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [kj] at this; omega
                simp only [P, exactHWLogIPP, OracleProg.eval_ret, PMF.pure_bind]
                congr 1; funext resP
                cases decodeClaims m q resP.1 with
                | none => exact ihi (d - (i + 1)) (by omega) (i + 1) (by omega) rfl _ _ v u
                | some cL =>
                  simp only [Function.update_of_ne hne]
                  exact ihi (d - (i + 1)) (by omega) (i + 1) (by omega) rfl _ _ v u
              · have hi' : ¬ i < P.rounds := hi
                refine (P.runFrom_ge y unitPMF C hi' _ _).trans
                  (Eq.trans rfl (P.runFrom_ge y unitPMF C hi' (tr₁, v) sc₁).symm)
          have hresP_bound : ∀ resP : List Bool × C.State,
              ∑ v : Fin d → Fin q → SizeCoin m, (iidSamples coinLaw d v).toReal *
                ((P.runFrom y unitPMF C (j + 1) (nextTr resP.1 (v kj), v) resP.2) true).toReal ≤
              logPotential y tr₀ := by
            intro resP
            refine (iidSamples_expect_coord coinLaw kj
              (fun v ↦ ((P.runFrom y unitPMF C (j + 1)
                (nextTr resP.1 (v kj), v) resP.2) true).toReal)
              (fun v ↦ ∑ u, (coinLaw u).toReal *
                ((P.runFrom y unitPMF C (j + 1) (nextTr resP.1 u, v) resP.2) true).toReal)
              (fun v ↦ le_of_eq <| sum_congr rfl fun u _ ↦ by
                simp only [Function.update_self, hno_kj (j + 1) (by omega)])).trans ?_
            simp_rw [mul_sum]
            rw [sum_comm]
            refine (sum_le_sum
              (g := fun u ↦ (coinLaw u).toReal * logPotential y (nextTr resP.1 u))
              fun u _ ↦ ?_).trans ?_
            · have heq : ∑ v, (iidSamples coinLaw d v).toReal *
                  ((coinLaw u).toReal *
                    ((P.runFrom y unitPMF C (j + 1) (nextTr resP.1 u, v) resP.2) true).toReal) =
                (coinLaw u).toReal * ∑ v, (iidSamples coinLaw d v).toReal *
                  ((P.runFrom y unitPMF C (j + 1) (nextTr resP.1 u, v) resP.2) true).toReal := by
                rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left
                (ihj (d - (j + 1)) (by omega) (j + 1) (by omega) rfl
                  (nextTr resP.1 u) resP.2 (hgd_next resP.1 u))
                ENNReal.toReal_nonneg
            · dsimp only [nextTr]
              cases decodeClaims m q resP.1 with
              | none =>
                simpa [logPotential] using hpot0
              | some cL =>
                have hgd' : logTrackGood m q ((d - (j + 1)) + 1) tr₀ := by
                  rwa [show d - (j + 1) + 1 = d - j by omega, hrj]
                exact stepLogTrack_potential_le y hgd' cL
          have hmix : ((iidSamples coinLaw d).bind
              (fun v ↦ P.runFrom y unitPMF C j (tr₀, v) sc)) =
            respPMF.bind fun resP ↦ (iidSamples coinLaw d).bind fun v ↦
              P.runFrom y unitPMF C (j + 1) (nextTr resP.1 (v kj), v) resP.2 := by
            have h1 : ∀ v, P.runFrom y unitPMF C j (tr₀, v) sc =
                respPMF.bind fun resP ↦
                  P.runFrom y unitPMF C (j + 1) (nextTr resP.1 (v kj), v) resP.2 := fun v ↦ by
              have hj' : j < P.rounds := hj
              refine (P.runFrom_lt y unitPMF C hj' _ _).trans ?_
              dsimp only [P, exactHWLogIPP]
              rw [OracleProg.eval_ret, PMF.pure_bind]
              congr 1; funext resP; dsimp only [nextTr]
              cases decodeClaims m q resP.1 <;> rfl
            simp_rw [h1]; exact PMF.bind_comm _ _ _
          have hfin_sum : ∀ F : (Fin d → Fin q → SizeCoin m) → PMF Bool,
              (((iidSamples coinLaw d).bind F) true).toReal =
                ∑ v, (iidSamples coinLaw d v).toReal * ((F v) true).toReal := fun F ↦ by
            rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
              ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top
                ((iidSamples coinLaw d).apply_ne_top v) ((F v).apply_ne_top _)]
            exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
          rw [← hfin_sum, hmix, pmf_bool_true_eq_outerMeasure]
          refine pmf_bind_prob_le respPMF _ {true} hpot0 fun resP _ ↦ ?_
          rw [← pmf_bool_true_eq_outerMeasure, hfin_sum]
          exact hresP_bound resP
        · have hdj : d - j = 0 := by omega
          have hleaf : ∀ v, ((P.runFrom y unitPMF C j (tr₀, v) sc) true).toReal ≤
              logPotential y tr₀ := fun v ↦ by
            have hj' : ¬ j < P.rounds := hj
            have hge_eq := P.runFrom_ge y unitPMF C hj' (tr₀, v) sc; rw [hge_eq]
            by_cases hok : tr₀.ok = true
            · have hinv := hgd₀ hok
              have hlo : ∀ t : Fin q, tr₀.lo t < m := fun t ↦ by
                have := (hinv t).1; have := (hinv t).2.1; omega
              have hcond : tr₀.ok = true ∧ ∀ t : Fin q, tr₀.lo t < m := ⟨hok, hlo⟩
              have hvdec : P.vDecide (tr₀, v) =
                  (OracleProg.queryVec (fun t : Fin q ↦ (⟨tr₀.lo t, hlo t⟩ : Fin m))).andThen
                    fun ans ↦
                      .ret (decide (∀ t : Fin q, tr₀.c t = if ans t = true then 1 else 0)) := by
                dsimp only [P, exactHWLogIPP]
                split_ifs; rfl
              have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
              rw [hvdec, OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind,
                OracleProg.eval_ret, logPotential, ite_eq_left_iff.mpr fun hn ↦ absurd hok hn]
              by_cases hall : ∀ t : Fin q, tr₀.c t =
                  if y ⟨tr₀.lo t, hlo t⟩ = true then 1 else 0
              · rw [decide_eq_true hall, PMF.pure_apply_self, ENNReal.toReal_one]
                have hprod1 : (∏ t : Fin q,
                    (1 - |(tr₀.c t : ℝ) - (intervalHW y (tr₀.lo t) (tr₀.len t) : ℝ)| /
                      (tr₀.len t : ℝ))) = 1 := prod_eq_one fun t _ ↦ by
                  have hlen1 : tr₀.len t = 1 := by
                    have h1 := (hinv t).1; have h2 := (hinv t).2.2.1
                    rw [← hrj, hdj, pow_zero] at h2; omega
                  rw [hlen1, intervalHW_one y (hlo t), hall t]; simp
                linarith
              · rw [decide_eq_false hall, hpf, ENNReal.toReal_zero]
                exact prod_nonneg fun t _ ↦
                  (logPotential_factor_mem_Icc y (hinv t).1 ((hinv t).2.2.2 hok)).1
            · have hnc : ¬(tr₀.ok = true ∧ ∀ t : Fin q, tr₀.lo t < m) := fun h ↦ hok h.1
              have hvdec : P.vDecide (tr₀, v) = .ret false := by
                change (if h : tr₀.ok = true ∧ ∀ t : Fin q, tr₀.lo t < m then _ else _) = _
                exact dite_eq_right_iff.mpr fun hc ↦ absurd hc hnc
              have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
              rw [hvdec, OracleProg.eval_ret, hpf, ENNReal.toReal_zero,
                logPotential, ite_eq_right_iff.mpr fun hc ↦ absurd hc hok]
          calc
            ∑ v, (iidSamples coinLaw d v).toReal *
                ((P.runFrom y unitPMF C j (tr₀, v) sc) true).toReal
              ≤ ∑ v, (iidSamples coinLaw d v).toReal * logPotential y tr₀ :=
                sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hleaf v) ENNReal.toReal_nonneg
            _ = logPotential y tr₀ := by rw [← sum_mul, pmf_sum_toReal, one_mul]
    -- Apply `hpt` at `j = 0` and integrate over `sc ~ C.init`.
    let initTr : LogTrack q :=
      { ok := decide (0 < m ∧ W ≤ m), lo := fun _ ↦ 0, len := fun _ ↦ m, c := fun _ ↦ W,
        lastDir := fun _ ↦ true }
    have hinit_gd : logTrackGood m q (d - 0) initTr := fun _ _ ↦
      ⟨hm, by change 0 + m ≤ m; omega, Nat.le_pow_clog Nat.one_lt_two m, fun _ ↦ hW⟩
    have hinit_pot : logPotential y initTr = (1 - hwDist y ((W : ℝ) / (m : ℝ))) ^ q := by
      simp only [logPotential, initTr, hm, hW, and_self, decide_true, ↓reduceIte, intervalHW_full,
        prod_const, card_univ, Fintype.card_fin, hwDist_div_natCast hm y (W : ℝ)]
      congr 2
      rw [abs_sub_comm]
    have hpot_nn : 0 ≤ (1 - hwDist y ((W : ℝ) / (m : ℝ))) ^ q := by
      rw [← hinit_pot]
      simp only [logPotential, initTr, hm, hW, and_self, decide_true, ↓reduceIte]
      exact prod_nonneg fun _ _ ↦ (logPotential_factor_mem_Icc y hm hW).1
    have hcomm : P.runAgainst y unitPMF C =
        C.init.bind fun sc ↦ (iidSamples coinLaw d).bind fun v ↦
          P.runFrom y unitPMF C 0 (initTr, v) sc := by
      rw [P.runAgainst_eq_bind]
      dsimp only [P, exactHWLogIPP]
      rw [PMF.bind_map, PMF.bind_comm]
      rfl
    rw [P.acceptProbAgainst_eq_outerMeasure, hcomm]
    refine pmf_bind_prob_le C.init _ {true} hpot_nn fun sc _ ↦ ?_
    rw [← pmf_bool_true_eq_outerMeasure, ← hinit_pot, PMF.bind_apply,
      tsum_fintype (L := .unconditional _)]
    have hts : (∑ v : Fin d → Fin q → SizeCoin m,
        iidSamples coinLaw d v * (P.runFrom y unitPMF C 0 (initTr, v) sc) true).toReal =
        ∑ v : Fin d → Fin q → SizeCoin m,
          (iidSamples coinLaw d v).toReal *
            ((P.runFrom y unitPMF C 0 (initTr, v) sc) true).toReal := by
      let G : (Fin d → Fin q → SizeCoin m) → ℝ≥0∞ := fun v ↦
        (P.runFrom y unitPMF C 0 (initTr, v) sc) true
      change (∑ v, iidSamples coinLaw d v * G v).toReal =
        ∑ v, (iidSamples coinLaw d v).toReal * (G v).toReal
      rw [ENNReal.toReal_sum fun v _ ↦
        ENNReal.mul_ne_top ((iidSamples coinLaw d).apply_ne_top v) (PMF.apply_ne_top _ _)]
      exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    rw [hts]
    exact hpt 0 (Nat.zero_le d) initTr sc hinit_gd

/-- Exponential soundness corollary for `exactHWLogIPP`: whenever `hwDist y (W / m) ≥ ε > 0` and
`⌈log (1 / δ) / ε⌉₊ ≤ q` (`0 < δ`), every cheating prover is accepted with probability at most `δ`.
-/
theorem exactHWLogIPP_sound_of_dist_ge {m W q : ℕ} (hm : 0 < m) (hW : W ≤ m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hq : ⌈Real.log (1 / δ) / ε⌉₊ ≤ q)
    {y : Fin m → Bool} (hfar : ε ≤ hwDist y ((W : ℝ) / (m : ℝ)))
    (C : CheatingProver (exactHWLogIPP m W q).rounds) :
    (exactHWLogIPP m W q).acceptProbAgainst y unitPMF C ≤ δ := by
  have hbase := (exactHWLogIPP_spec hm hW q).2.2.2.2.2.2.2 y C
  have hd_le1 : hwDist y ((W : ℝ) / (m : ℝ)) ≤ 1 := by
    have hy := relHammingWeight_mem_Icc hm y
    have hWm0 : 0 ≤ (W : ℝ) / (m : ℝ) := by positivity
    have hWm1 : (W : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hW)
    rw [hwDist_le_iff]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1d0 : 0 ≤ 1 - hwDist y ((W : ℝ) / (m : ℝ)) := by linarith
  have hexp_q : Real.log (1 / δ) ≤ ε * (q : ℝ) := by
    have h1 : Real.log (1 / δ) / ε ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
    rw [div_le_iff₀ hε] at h1
    linarith
  calc
    (exactHWLogIPP m W q).acceptProbAgainst y unitPMF C
      ≤ (1 - hwDist y ((W : ℝ) / (m : ℝ))) ^ q := hbase
    _ ≤ (1 - ε) ^ q := pow_le_pow_left₀ h1d0 (by linarith) q
    _ ≤ Real.exp (-ε) ^ q :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ε)]) q
    _ = Real.exp (-(ε * (q : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]

end Papers.arxiv_2609_32007
