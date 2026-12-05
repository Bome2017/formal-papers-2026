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

public import Papers.arxiv_2609_32007.EvaluatorDisagreement
public import Papers.arxiv_2609_32007.HammingWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Binary-Tree Score-Descent Subprotocol Core (`arXiv:2609.32007`, §4.2.3 & Appendix A)

This module constructs the unified sequential binary-tree partial-sum checking subprotocol
`seqDescentFixed` on a fixed `m`-point discrete score vector `Fin m → ScoreGrid K` with arbitrary
leaf-flag mechanism `(leafLaw, leafCmp)` and acceptance threshold `θ`, together with bounded
Hoeffding/Chernoff concentration lemmas, pair-encoding utilities, and exact round, query, sample,
and communication complexity bounds (`seqDescentFixed_complexity`).

## Main definitions

* `encodeScorePair`, `decodeScorePair`: fixed-length binary encoding of child partial-sum claims.
* `SeqDescTrack`, `stepSeqDesc`, `OneDescCoins`: verifier tracking state and per-descent coins.
* `seqDescentFixed`: unified `(1 + q ⌈log₂ m⌉)`-round sequential tree-descent protocol.

## Main results

* `iidSamples_bounded_hoeffding_ge`, `iidSamples_bounded_hoeffding_abs`, `chernoff_lower_of_mgf`:
  bounded Hoeffding and multiplicative Chernoff lower-tail inequalities on finite `PMF`s.
* `sizeCoinPMF_map_splitDir`, `iidSamples_bind_coord`: coin-projection and coordinate-splitting
  identities for coupling sequential descents with `descentFrom`.
* `seqDescentFixed_complexity`: exact round count, verifier/prover query and sample bounds, and
  communication bit bound for `seqDescentFixed`.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-- One-sided upper Hoeffding inequality `Pr[avg ≥ μ + a] ≤ exp(-2 m a²)` for `[0, 1]`-valued
functions under `iidSamples D m`, obtained from `iidSamples_hoeffding_gt` by letting `τ ↑ a`. -/
theorem iidSamples_bounded_hoeffding_ge {X : Type*} [Fintype X] (D : PMF X) (g : X → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    let μ := ∑ x : X, (D x).toReal * g x
    ((iidSamples D m).toOuterMeasure
      {s : Fin m → X | μ + a ≤ (∑ j : Fin m, g (s j)) / (m : ℝ)}).toReal ≤
      Real.exp (-2 * (m : ℝ) * a ^ 2) := by
  intro μ
  have hle_seq : ∀ k : ℕ,
      ((iidSamples D m).toOuterMeasure
        {s : Fin m → X | μ + a ≤ (∑ j : Fin m, g (s j)) / (m : ℝ)}).toReal ≤
        Real.exp (-2 * (m : ℝ) * (a * ((k + 1 : ℝ) / (k + 2 : ℝ))) ^ 2) := fun k ↦ by
    have hfrac0 : 0 ≤ (k + 1 : ℝ) / (k + 2 : ℝ) := by positivity
    have hfrac1 : (k + 1 : ℝ) / (k + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine (pmf_prob_mono _ fun s hs ↦ ?_).trans
      (iidSamples_hoeffding_gt D g hg hm (le_refl μ) (mul_nonneg ha.le hfrac0))
    simp only [Set.mem_ofPred_eq] at hs ⊢
    nlinarith
  have hlim : Filter.Tendsto (fun k : ℕ ↦
      Real.exp (-2 * (m : ℝ) * (a * ((k + 1 : ℝ) / (k + 2 : ℝ))) ^ 2))
      Filter.atTop (nhds (Real.exp (-2 * (m : ℝ) * a ^ 2))) := by
    have hrat : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2))
          Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      rw [sub_zero] at h1
      exact h1.congr fun k ↦ by
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        rw [one_sub_div hk2]; ring
    have hmul := ((hrat.const_mul a).pow 2).const_mul (-2 * (m : ℝ))
    rw [mul_one] at hmul
    exact (Real.continuous_exp.tendsto _).comp hmul
  exact ge_of_tendsto' hlim hle_seq

/-- Two-sided Hoeffding inequality `Pr[|avg - μ| > a] ≤ 2 exp(-2 m a²)` for `[0, 1]`-valued
functions under `iidSamples D m`. -/
theorem iidSamples_bounded_hoeffding_abs {X : Type*} [Fintype X] (D : PMF X) (g : X → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    let μ := ∑ x : X, (D x).toReal * g x
    ((iidSamples D m).toOuterMeasure
      {s : Fin m → X | a < |(∑ j : Fin m, g (s j)) / (m : ℝ) - μ|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * a ^ 2) :=
  iidSamples_hoeffding_abs_gt D g hg hm ha.le

/-- Helper lemma `chernoff_lower_of_mgf` for sequential score-tree descent analysis. -/
theorem chernoff_lower_of_mgf {r θ p τ : ℝ} {q : ℕ} (hp : 0 < p) (hτ : 0 < τ) (hτp : τ ≤ p)
    (hθ : θ ≤ (q : ℝ) * (p - τ))
    (hmgf : ∀ lam : ℝ, 0 < lam → r ≤ Real.exp (lam * θ - (q : ℝ) * p * (1 - Real.exp (-lam)))) :
    r ≤ Real.exp (-((q : ℝ) * τ ^ 2) / (2 * p)) := by
  have hmgf' : ∀ lam : ℝ, 0 < lam →
      r ≤ Real.exp (lam * ((q : ℝ) * (p - τ)) - (q : ℝ) * p * (1 - Real.exp (-lam))) :=
    fun lam hlam ↦ (hmgf lam hlam).trans (Real.exp_le_exp.mpr (by nlinarith))
  rcases eq_or_lt_of_le hτp with rfl | hτ_lt
  · refine (hmgf' 1 zero_lt_one).trans (Real.exp_le_exp.mpr ?_)
    have he : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hqτ : 0 ≤ (q : ℝ) * τ := by positivity
    have hhalf : -((q : ℝ) * τ ^ 2) / (2 * τ) = -((q : ℝ) * τ * (1 / 2)) := by
      have : τ ≠ 0 := hτ.ne'; field_simp
    rw [sub_self, mul_zero, mul_zero, zero_sub, hhalf]; nlinarith
  · set x : ℝ := τ / p
    have hx0 : 0 < x := div_pos hτ hp
    have hx1 : x < 1 := (div_lt_one hp).mpr hτ_lt
    have hkl : x ^ 2 / 2 ≤ (1 - x) * Real.log (1 - x) + x := by
      let g1 : ℝ → ℝ := fun u ↦ -Real.log (1 - u) - u
      have hdg1 : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g1 (u / (1 - u)) u := fun u hu ↦ by
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
        have hlog := hsub.log h1u.ne'
        convert hlog.neg.sub (hasDerivAt_id' u) using 1
        have hne : 1 - u ≠ 0 := h1u.ne'
        field_simp [hne]; ring
      have hg1_mono : MonotoneOn g1 (Set.Ico 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
          (fun u hu ↦ (hdg1 u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hdg1 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            have hu' := interior_subset hu
            rw [(hdg1 u hu').deriv]; exact div_nonneg hu'.1 (by linarith [hu'.2]))
      let g0 : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) + u - u ^ 2 / 2
      have hdg0 : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g0 (g1 u) u := fun u hu ↦ by
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
        have hlog := hsub.log h1u.ne'
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) u u := by
          have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
          convert hp.div_const (2 : ℝ) using 1; ring
        convert ((hsub.mul hlog).add (hasDerivAt_id' u)).sub hsq using 1
        have hne : 1 - u ≠ 0 := h1u.ne'
        change -Real.log (1 - u) - u =
          -1 * Real.log (1 - u) + (1 - u) * (-1 / (1 - u)) + 1 - u
        field_simp [hne]; ring
      have hg0_mono : MonotoneOn g0 (Set.Ico 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
          (fun u hu ↦ (hdg0 u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hdg0 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            have hu' := interior_subset hu
            rw [(hdg0 u hu').deriv]
            exact (show (0 : ℝ) = g1 0 by simp [g1]).trans_le
              (hg1_mono ⟨le_rfl, zero_lt_one⟩ hu' hu'.1))
      have h0x := hg0_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx0.le, hx1⟩ hx0.le
      have hg00 : g0 0 = 0 := by simp [g0]
      rw [hg00] at h0x
      change 0 ≤ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2 at h0x
      linarith
    let lam : ℝ := -Real.log (1 - x)
    have hlam : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    refine (hmgf' lam hlam).trans (Real.exp_le_exp.mpr ?_)
    have hexp : 1 - Real.exp (-lam) = x := by
      simp only [lam, neg_neg, Real.exp_log (show 0 < 1 - x by linarith)]; ring
    have hpx : p * x = τ := mul_div_cancel₀ τ hp.ne'
    have hlhs : lam * ((q : ℝ) * (p - τ)) - (q : ℝ) * p * (1 - Real.exp (-lam)) =
        -((q : ℝ) * p * ((1 - x) * Real.log (1 - x) + x)) := by
      rw [hexp, ← hpx]; dsimp [lam]; ring
    have hrhs : -((q : ℝ) * τ ^ 2) / (2 * p) = -((q : ℝ) * p * (x ^ 2 / 2)) := by
      rw [← hpx]; have : p ≠ 0 := hp.ne'; field_simp
    rw [hlhs, hrhs]
    linarith [mul_le_mul_of_nonneg_left hkl (show 0 ≤ (q : ℝ) * p by positivity)]

/-- Fixed-length bit encoding of child partial-sum claims `(cL, cR) ∈ {0, ..., K m}²`. -/
def encodeScorePair (K m : ℕ) (pr : Fin (K * m + 1) × Fin (K * m + 1)) : List Bool :=
  encodeFin pr.1 ++ encodeFin pr.2

/-- Inverse decoder for `encodeScorePair K m`. -/
def decodeScorePair (K m : ℕ) (bits : List Bool) :
    Option (Fin (K * m + 1) × Fin (K * m + 1)) :=
  let b := Nat.clog 2 (K * m + 1)
  if bits.length = 2 * b then
    match decodeFin (K * m + 1) (bits.take b), decodeFin (K * m + 1) (bits.drop b) with
    | some cL, some cR => some (cL, cR)
    | _, _ => none
  else none

/-- Helper lemma `encodeScorePair_spec` for sequential score-tree descent analysis. -/
theorem encodeScorePair_spec (K m : ℕ) (pr : Fin (K * m + 1) × Fin (K * m + 1)) :
    (encodeScorePair K m pr).length = 2 * Nat.clog 2 (K * m + 1) ∧
      decodeScorePair K m (encodeScorePair K m pr) = some pr := by
  have h1 := length_encodeFin pr.1
  have h2 := length_encodeFin pr.2
  have hlen : (encodeScorePair K m pr).length = 2 * Nat.clog 2 (K * m + 1) := by
    simp only [encodeScorePair, List.length_append, h1, h2]; ring
  refine ⟨hlen, ?_⟩
  unfold decodeScorePair encodeScorePair
  rw [show (encodeFin pr.1 ++ encodeFin pr.2).length = 2 * Nat.clog 2 (K * m + 1) from hlen,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    List.take_append_of_le_length h1.ge, List.take_of_length_le h1.le,
    List.drop_append_of_le_length h1.ge, List.drop_eq_nil_of_le h1.le, List.nil_append,
    decodeFin_encodeFin, decodeFin_encodeFin]

/-- Per-level size-indexed random coin table giving a uniform element of `Fin (s.1 + 1)` for every
interval size `s.1 + 1 ∈ {1, ..., m}`. -/
abbrev SizeCoin (m : ℕ) : Type :=
  ∀ s : Fin m, Fin (s.1 + 1)

/-- Product of uniform distributions over `Fin (s.1 + 1)` for `s : Fin m`. -/
noncomputable def sizeCoinPMF (m : ℕ) : PMF (SizeCoin m) :=
  depFinPMF fun s : Fin m ↦
    let _ : Nonempty (Fin (s.1 + 1)) := ⟨⟨0, Nat.succ_pos s.1⟩⟩
    Cslib.Probability.PMF.uniformOfFintype (Fin (s.1 + 1))

/-- Each coordinate `u s` of `sizeCoinPMF m` puts mass `cut / (s.1 + 1)` on `{< cut}`. -/
theorem sizeCoinPMF_prob_lt (m : ℕ) (s : Fin m) (cut : ℕ) (hcut : cut ≤ s.1 + 1) :
    ((sizeCoinPMF m).toOuterMeasure {u : SizeCoin m | (u s).1 < cut}).toReal =
      (cut : ℝ) / ((s.1 + 1 : ℕ) : ℝ) := by
  let _ : Nonempty (Fin (s.1 + 1)) := ⟨⟨0, Nat.succ_pos s.1⟩⟩
  have hpre : {u : SizeCoin m | (u s).1 < cut} =
      (fun u : SizeCoin m ↦ u s) ⁻¹' {x : Fin (s.1 + 1) | x.1 < cut} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, sizeCoinPMF, (depFinPMF_map_and_support _).1 s,
    pmf_prob_eq_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Set.mem_ofPred_eq, inv_mul_eq_div, ← sum_div]
  congr 1
  refine ((sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < cut <;> simp [hi]).trans
    ((sum_filter (s := univ) (p := fun x : Fin (s.1 + 1) ↦ x.1 < cut)
      (fun _ ↦ (1 : ℝ))).symm.trans (by rw [sum_const, nsmul_eq_mul, mul_one]))).trans ?_
  norm_cast
  refine (card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) hcut⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)).trans (card_range cut)

/-- Helper lemma `sizeCoinPMF_map_splitDir` for sequential score-tree descent analysis. -/
theorem sizeCoinPMF_map_splitDir {m len : ℕ} (hlen : 0 < len) (hle : len ≤ m) :
    (sizeCoinPMF m).map (fun u : SizeCoin m ↦
      decide ((u ⟨len - 1, by omega⟩).1 < len / 2)) = splitDirPMF len hlen := by
  have htr : (((sizeCoinPMF m).map (fun u : SizeCoin m ↦
      decide ((u ⟨len - 1, by omega⟩).1 < len / 2))) true).toReal =
      ((splitDirPMF len hlen) true).toReal := by
    rw [pmf_bool_true_eq_outerMeasure, PMF.toOuterMeasure_map_apply, (splitDirPMF_apply len hlen).1]
    have hsub : (⟨len - 1, by omega⟩ : Fin m).1 + 1 = len := by dsimp; omega
    have hpr := sizeCoinPMF_prob_lt m ⟨len - 1, by omega⟩ (len / 2) (by rw [hsub]; omega)
    simpa [Set.preimage, hsub] using hpr
  let p1 := (sizeCoinPMF m).map (fun u : SizeCoin m ↦
    decide ((u ⟨len - 1, by omega⟩).1 < len / 2))
  have htr' : (p1 true).toReal = ((splitDirPMF len hlen) true).toReal := htr
  have hsum1 := pmf_sum_toReal p1
  have hsum2 := pmf_sum_toReal (splitDirPMF len hlen)
  rw [Fintype.sum_bool] at hsum1 hsum2
  have h1t : (p1 true).toReal + (p1 false).toReal = 1 := hsum1
  have h2t : ((splitDirPMF len hlen) true).toReal + ((splitDirPMF len hlen) false).toReal = 1 :=
    hsum2
  ext b
  change p1 b = (splitDirPMF len hlen) b
  rw [← ENNReal.ofReal_toReal (p1.apply_ne_top b),
    ← ENNReal.ofReal_toReal ((splitDirPMF len hlen).apply_ne_top b)]
  congr 1; cases b <;> linarith

/-- Helper lemma `iidSamples_bind_coord` for sequential score-tree descent analysis. -/
theorem iidSamples_bind_coord {α β : Type*} [Finite α] (μ : PMF α) {n : ℕ} (k : Fin n)
    (F : (Fin n → α) → PMF β) :
    (iidSamples μ n).bind F =
      (iidSamples μ n).bind fun v ↦ μ.bind fun a ↦ F (Function.update v k a) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hprod : ∀ (r : ℕ) (w : Fin r → α),
      (iidSamples μ r w).toReal = ∏ i : Fin r, (μ (w i)).toReal := by
    intro r; induction r with
    | zero =>
      intro w
      have hw : w = Fin.elim0 := funext fun i ↦ i.elim0
      subst hw; simp [iidSamples_zero]
    | succ r ih =>
      intro w
      rw [iidSamples_succ, PMF.bind_apply, tsum_fintype (L := .unconditional _),
        sum_eq_single (Fin.init w)]
      · rw [PMF.map_apply, tsum_fintype (L := .unconditional _),
          sum_eq_single (w (Fin.last r))]
        · simp [Fin.snoc_init_self, ENNReal.toReal_mul, ih (Fin.init w), Fin.prod_univ_castSucc,
            Fin.init]
        · intro a _ ha
          have : w ≠ Fin.snoc (Fin.init w) a := fun h ↦
            ha (by have := congrFun h (Fin.last r); simpa using this.symm)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      · intro h _ hh
        have h0 : (μ.map (Fin.snoc h)) w = 0 := by
          rw [PMF.map_apply, tsum_fintype (L := .unconditional _)]
          refine sum_eq_zero fun a _ ↦ ?_
          have : w ≠ Fin.snoc h a := fun he ↦ hh (by rw [he, Fin.init_snoc])
          simp [this]
        simp [h0]
      · intro h; exact absurd (mem_univ _) h
  ext b
  have h1t := PMF.apply_ne_top ((iidSamples μ n).bind F) b
  have h2t := PMF.apply_ne_top
    ((iidSamples μ n).bind fun v ↦ μ.bind fun a ↦ F (Function.update v k a)) b
  rw [← ENNReal.ofReal_toReal h1t, ← ENNReal.ofReal_toReal h2t]
  congr 1
  have hts : ∀ G : (Fin n → α) → PMF β,
      (((iidSamples μ n).bind G) b).toReal =
        ∑ v : Fin n → α, (iidSamples μ n v).toReal * ((G v) b).toReal := fun G ↦ by
    rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  have hts1 : ∀ v : Fin n → α,
      ((μ.bind fun a ↦ F (Function.update v k a)) b).toReal =
        ∑ a : α, (μ a).toReal * ((F (Function.update v k a)) b).toReal := fun v ↦ by
    rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  rw [hts F, hts _]; simp_rw [hts1, mul_sum]; rw [sum_comm]
  have hswap : ∀ a : α,
      ∑ v : Fin n → α, (iidSamples μ n v).toReal *
        ((μ a).toReal * ((F (Function.update v k a)) b).toReal) =
        ∑ w : Fin n → α, (iidSamples μ n w).toReal *
          (if w k = a then ((F w) b).toReal else 0) := fun a ↦ by
    rw [← sum_fiberwise_of_maps_to (g := fun v : Fin n → α ↦ Function.update v k a)
      (fun v _ ↦ mem_univ _)]
    refine sum_congr rfl fun w _ ↦ ?_
    by_cases hwk : w k = a
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hwk hn]
      have hfib : (univ.filter fun v : Fin n → α ↦ Function.update v k a = w) =
          univ.image (fun c : α ↦ Function.update w k c) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
        refine ⟨fun hvw ↦ ⟨v k, funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ by
          rw [← hc, Function.update_idem, ← hwk, Function.update_eq_self]⟩
        by_cases hik : i = k; · subst hik; simp
        · have := congrFun hvw i; simpa [hik] using this.symm
      rw [hfib, sum_image (fun c₁ _ c₂ _ hc ↦ by have := congrFun hc k; simpa using this)]
      have hterm : ∀ c : α,
          (iidSamples μ n (Function.update w k c)).toReal *
            ((μ a).toReal * ((F (Function.update (Function.update w k c) k a)) b).toReal) =
          (μ c).toReal * ((μ a).toReal *
            ((∏ i ∈ univ.erase k, (μ (w i)).toReal) * ((F w) b).toReal)) := fun c ↦ by
        have hu : Function.update (Function.update w k c) k a = w := by
          rw [Function.update_idem, ← hwk, Function.update_eq_self]
        rw [hu, hprod n (Function.update w k c), ← mul_prod_erase univ _ (mem_univ k),
          Function.update_self,
          show ∏ i ∈ univ.erase k, (μ (Function.update w k c i)).toReal =
            ∏ i ∈ univ.erase k, (μ (w i)).toReal from
            prod_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]]
        ring
      simp_rw [hterm]
      rw [← sum_mul, pmf_sum_toReal, one_mul, hprod n w,
        ← mul_prod_erase univ (fun i ↦ (μ (w i)).toReal) (mem_univ k), hwk]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hwk, mul_zero]
      refine sum_eq_zero fun v hv ↦ ?_
      have := congrFun (mem_filter.mp hv).2 k; simp only [Function.update_self] at this
      exact absurd this.symm hwk
  simp_rw [hswap]; rw [sum_comm]
  refine (sum_congr rfl fun w _ ↦ ?_).symm
  rw [sum_eq_single (w k)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro a _ ha; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm ha, mul_zero]
  · intro hm; exact absurd (mem_univ _) hm

/-! ### Unified sequential binary-tree score-checking subprotocol `seqDescentFixed` -/

/-- Verifier tracking state across `q` sequential binary-tree score descents on `Fin m`. -/
structure SeqDescTrack where
  /-- Whether the global sum check and all split-consistency checks so far succeeded. -/
  ok : Bool
  /-- Global integer score-sum claim `W ∈ {0, ..., K m}` sent by the prover. -/
  W : ℕ
  /-- Left endpoint of the current active interval `[lo, lo + len)`. -/
  lo : ℕ
  /-- Length of the current active interval (`1 ≤ len ≤ m`). -/
  len : ℕ
  /-- Claimed integer score sum on `[lo, lo + len)`. -/
  c : ℕ
  /-- Branch bit selected at the previous split (`true` = left child, `false` = right child). -/
  prevDir : Bool
  /-- Number of completed descents whose leaf check flagged disagreement. -/
  flags : ℕ

/-- One-level verifier state update upon receiving prover child-sum message `mp` and applying
size-indexed branch coin `coin : SizeCoin m`. -/
@[expose] def stepSeqDesc (K m : ℕ) (tr : SeqDescTrack) (mp : List Bool) (coin : SizeCoin m) :
    SeqDescTrack :=
  if !tr.ok then tr
  else if h2 : 2 ≤ tr.len ∧ tr.len ≤ m then
    match decodeScorePair K m mp with
    | none => { tr with ok := false }
    | some (cL, cR) =>
      if validScoreSplit K tr.len tr.c cL.1 cR.1 then
        if decide ((coin ⟨tr.len - 1, by omega⟩).1 < tr.len / 2) then
          { tr with len := tr.len / 2, c := cL.1, prevDir := true }
        else
          { tr with lo := tr.lo + tr.len / 2, len := tr.len - tr.len / 2, c := cR.1,
                    prevDir := false }
      else { tr with ok := false }
  else { tr with prevDir := true }

/-- Pre-sampled verifier randomness for one depth-`⌈log₂ m⌉` descent and its leaf comparison. -/
abbrev OneDescCoins (m : ℕ) (LeafCoin : Type) : Type :=
  (Fin (Nat.clog 2 m) → SizeCoin m) × LeafCoin

/-- Initial verifier coin-sampling distribution for `seqDescentFixed`. -/
noncomputable def seqDescentVInit (m q : ℕ) {LeafCoin : Type} (leafLaw : PMF LeafCoin) :
    PMF (SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) :=
  let oneLaw : PMF (OneDescCoins m LeafCoin) :=
    (iidSamples (sizeCoinPMF m) (Nat.clog 2 m)).bind fun tc ↦ leafLaw.map fun lc ↦ (tc, lc)
  let initTr : SeqDescTrack :=
    { ok := false, W := 0, lo := 0, len := m, c := 0, prevDir := true, flags := 0 }
  (iidSamples oneLaw q).map fun coins ↦ (initTr, coins)

/-- Verifier message-generation and leaf-query step for `seqDescentFixed`. -/
def seqDescentVSend (m K q : ℕ) {LeafCoin : Type}
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool)
    (r : Fin (1 + q * Nat.clog 2 m)) (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) :
    OracleProg (Fin m) (ScoreGrid K) PUnit
      (List Bool × (SeqDescTrack × (Fin q → OneDescCoins m LeafCoin))) :=
  let d := Nat.clog 2 m
  if r.1 = 0 then .ret ([], st)
  else
    let tr := st.1
    if !tr.ok then .ret ([], st)
    else if _hd : 0 < d then
      let u := r.1 - 1
      let t := u / d
      let k := u % d
      if k = 0 then
        if ht : 0 < t ∧ t ≤ q then
          if hleaf : tr.lo < m ∧ tr.c ≤ K then
            .query ⟨tr.lo, hleaf.1⟩ fun vj ↦
              let z := leafCmp ⟨tr.c, Nat.lt_succ_of_le hleaf.2⟩ vj
                (st.2 ⟨t - 1, by omega⟩).2
              let fl' := tr.flags + if z then 1 else 0
              .ret ([], ({ tr with lo := 0, len := m, c := tr.W, prevDir := true,
                                   flags := fl' }, st.2))
          else .ret ([], ({ tr with ok := false }, st.2))
        else .ret ([], st)
      else .ret ([tr.prevDir], st)
    else .ret ([], st)

/-- Verifier state-transition function upon receiving a prover reply in `seqDescentFixed`. -/
noncomputable def seqDescentVRecv (m K q : ℕ) (σ ε_c a : ℝ) {LeafCoin : Type}
    (r : Fin (1 + q * Nat.clog 2 m)) (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin))
    (mp : List Bool) : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin) :=
  let d := Nat.clog 2 m
  if hr0 : r.1 = 0 then
    match decodeFin (K * m + 1) mp with
    | none => ({ st.1 with ok := false }, st.2)
    | some W =>
      if |(W.1 : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a then
        ({ ok := true, W := W.1, lo := 0, len := m, c := W.1, prevDir := true, flags := 0 },
          st.2)
      else ({ st.1 with ok := false }, st.2)
  else if hd : 0 < d then
    let u := r.1 - 1
    have ht : u / d < q := by
      have hr : r.1 < 1 + q * d := r.2
      have hu : u < q * d := by have := hr0; dsimp [u, d] at hr ⊢; omega
      rw [mul_comm] at hu
      exact Nat.div_lt_of_lt_mul hu
    have hk : u % d < d := Nat.mod_lt u hd
    (stepSeqDesc K m st.1 mp ((st.2 ⟨u / d, ht⟩).1 ⟨u % d, hk⟩), st.2)
  else st

/-- Honest prover response program for `seqDescentFixed`. -/
def seqDescentPRespond (m K q : ℕ) (r : Fin (1 + q * Nat.clog 2 m))
    (sp : Option (Fin m → ScoreGrid K) × (ℕ × ℕ)) (mv : List Bool) :
    OracleProg (Fin m) (ScoreGrid K) PUnit
      (List Bool × (Option (Fin m → ScoreGrid K) × (ℕ × ℕ))) :=
  let d := Nat.clog 2 m
  if r.1 = 0 then
    (OracleProg.queryVec (fun j : Fin m ↦ j)).andThen fun p ↦
      let W := ∑ j : Fin m, (p j).1
      if hW : W ≤ K * m then
        .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)), (some p, (0, m)))
      else .ret ([], (none, (0, m)))
  else
    match sp.1 with
    | none => .ret ([], sp)
    | some p =>
      let cur : ℕ × ℕ :=
        if (r.1 - 1) % d = 0 then (0, m)
        else match mv with
          | [dir] =>
            if 2 ≤ sp.2.2 then
              if dir then (sp.2.1, sp.2.2 / 2)
              else (sp.2.1 + sp.2.2 / 2, sp.2.2 - sp.2.2 / 2)
            else sp.2
          | _ => sp.2
      let cL := intervalScoreSum p cur.1 (cur.2 / 2)
      let cR := intervalScoreSum p (cur.1 + cur.2 / 2) (cur.2 - cur.2 / 2)
      if hc : cL ≤ K * m ∧ cR ≤ K * m then
        .ret (encodeScorePair K m
          (⟨cL, Nat.lt_succ_of_le hc.1⟩, ⟨cR, Nat.lt_succ_of_le hc.2⟩), (some p, cur))
      else .ret ([], (some p, cur))

/-- Final verifier decision and last-leaf query program for `seqDescentFixed`. -/
noncomputable def seqDescentVDecide (m K q : ℕ) (θ : ℝ) {LeafCoin : Type}
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool)
    (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) :
    OracleProg (Fin m) (ScoreGrid K) PUnit Bool :=
  let tr := st.1
  if !tr.ok then .ret false
  else if hq : 0 < q then
    if hleaf : tr.lo < m ∧ tr.c ≤ K then
      .query ⟨tr.lo, hleaf.1⟩ fun vj ↦
        let z := leafCmp ⟨tr.c, Nat.lt_succ_of_le hleaf.2⟩ vj (st.2 ⟨q - 1, by omega⟩).2
        let fl' := tr.flags + if z then 1 else 0
        .ret (decide ((fl' : ℝ) ≤ θ))
    else .ret false
  else .ret (decide ((tr.flags : ℝ) ≤ θ))

/-- Unified sequential binary-tree score-checking subprotocol on a fixed `m`-point sample:
round `0` receives `W = ∑_j (p j).1` and checks `|W / (K m) - σ| ≤ ε_c + a`; rounds
`1 .. q ⌈log₂ m⌉` perform `q` sequential depth-`⌈log₂ m⌉` descents of `T_m` rooted at `W` (checking
each leaf with `leafCmp A_t (v J_t) U_t` for fresh `U_t ~ leafLaw`), accepting iff every split is
range- and sum-consistent and the total flag count satisfies `flags ≤ θ`. -/
@[expose, reducible] noncomputable def seqDescentFixed (m K q : ℕ) (σ ε_c a θ : ℝ)
    {LeafCoin : Type} (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    OracleProtocol (Fin m) (ScoreGrid K) (Fin m) (ScoreGrid K) PUnit :=
  { rounds := 1 + q * Nat.clog 2 m
    VState := SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)
    PState := Option (Fin m → ScoreGrid K) × (ℕ × ℕ)
    vInit := seqDescentVInit m q leafLaw
    pInit := PMF.pure (none, (0, m))
    vSend := seqDescentVSend m K q leafCmp
    vRecv := seqDescentVRecv m K q σ ε_c a
    pRespond := seqDescentPRespond m K q
    vDecide := seqDescentVDecide m K q θ leafCmp }

/-- Monotonicity of `OracleProtocol.commFrom` in the remaining communication bit budget. -/
theorem OracleProtocol.commFrom_mono {QV AV QP AP X : Type}
    {P : OracleProtocol QV AV QP AP X} {orcV : QV → AV} {orcP : QP → AP}
    {idx : ℕ} {sv : P.VState} {sp : P.PState} {b b' : ℕ} (hle : b ≤ b')
    (h : P.commFrom orcV orcP idx sv sp b) :
    P.commFrom orcV orcP idx sv sp b' := by
  induction hrem : P.rounds - idx using Nat.strong_induction_on
    generalizing idx sv sp b b' with
  | _ _ ih =>
    rw [P.commFrom_iff] at h ⊢
    by_cases hlt : idx < P.rounds
    · simp only [hlt, ↓reduceDIte] at h ⊢
      exact OracleProg.forallOutcomes_mono h fun resV hr ↦
        OracleProg.forallOutcomes_mono hr fun resP ⟨h1, h2⟩ ↦
          ⟨h1.trans hle,
            ih (P.rounds - (idx + 1)) (by omega) (Nat.sub_le_sub_right hle _) h2 rfl⟩
    · simp only [hlt, ↓reduceDIte]

/-- Exact round, query, sample, and communication bounds for `seqDescentFixed`. -/
theorem seqDescentFixed_complexity {m K q : ℕ} (hm2 : 2 ≤ m)
    (σ ε_c a θ : ℝ) {LeafCoin : Type} (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    let P := seqDescentFixed m K q σ ε_c a θ leafLaw leafCmp
    let d := Nat.clog 2 m
    P.rounds = 1 + q * d ∧
      0 < d ∧
      (∀ v, P.VerifierQueriesAtMost v q) ∧
      (∀ v, P.VerifierSamplesAtMost v 0) ∧
      (∀ v p, P.ProverQueriesFilteredAtMost (fun _ ↦ true) v p m) ∧
      (∀ v p, P.ProverSamplesAtMost v p 0) ∧
      (∀ v p, P.CommBitsAtMost v p
        (Nat.clog 2 (K * m + 1) + q * d * (1 + 2 * Nat.clog 2 (K * m + 1)))) := by
  intro P d
  have hm : 0 < m := by omega
  have hd : 0 < d := Nat.clog_pos Nat.one_lt_two (by omega)
  have hPr : P.rounds = 1 + q * d := rfl
  have hdiv_mod : ∀ t k : ℕ, k < d → (t * d + k) / d = t ∧ (t * d + k) % d = k := fun t k hk ↦ by
    have h1 : (k + t * d) / d = k / d + t := Nat.add_mul_div_right k t hd
    have h2 : (k + t * d) % d = k % d := Nat.add_mul_mod_self_right k t d
    rw [Nat.div_eq_of_lt hk, zero_add, add_comm] at h1
    rw [Nat.mod_eq_of_lt hk, add_comm] at h2
    exact ⟨h1, h2⟩
  refine ⟨rfl, hd, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Verifier queries ≤ q.
    intro v sv _
    by_cases hq0 : q = 0
    · subst hq0
      refine (P.vQueryFrom_iff (fun _ ↦ true) v 0 sv 0).mpr ?_
      have h0 : 0 < P.rounds := by rw [hPr]; omega
      have h1 : ¬(1 < P.rounds) := by rw [hPr]; omega
      simp only [h0, ↓reduceDIte]; dsimp only [P, seqDescentFixed, seqDescentVSend]
      simp only [↓reduceIte, OracleProg.queryBudget_ret]
      intro mp; refine (P.vQueryFrom_iff (fun _ ↦ true) v 1 _ 0).mpr ?_
      simp only [h1, ↓reduceDIte]; dsimp only [P, seqDescentFixed, seqDescentVDecide]
      split_ifs <;> trivial
    · have hqp : 0 < q := by omega
      -- Budget at step `idx`: `q` at `idx = 0, 1`, and `q - ((idx - 2) / d)` for `idx ≥ 2`
      -- (at `idx = 1 + t * d` with `t ≥ 1`, `(t * d - 1) / d = t - 1`, budget `q - t + 1`,
      -- `vSend` uses 1 query leaving `q - t`; at `idx = 1 + q * d`, budget `1`, `vDecide` uses 1!).
      let bud : ℕ → ℕ := fun idx ↦ if idx ≤ 1 then q else q - (idx - 2) / d
      have hbud_eq : ∀ t k : ℕ, t < q → k < d →
          bud (1 + (t * d + k)) = if k = 0 then (if t = 0 then q else q - t + 1) else q - t := by
        intro t k ht hk
        by_cases hk0 : k = 0
        · subst hk0; rw [add_zero]
          by_cases ht0 : t = 0
          · subst ht0; simp [bud]
          · have hge : ¬(1 + t * d ≤ 1) := by
              have : 1 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            have hdv : (1 + t * d - 2) / d = t - 1 := by
              have : 1 + t * d - 2 = (t - 1) * d + (d - 1) := by
                have : t * d = (t - 1) * d + d := by
                  simpa [add_mul] using congrArg (· * d) (Nat.sub_add_cancel (by omega : 1 ≤
                    t)).symm
                omega
              rw [this]; exact (hdiv_mod (t - 1) (d - 1) (by omega)).1
            simp only [bud, hge, ↓reduceIte, hdv, ht0]; omega
        · have hge : ¬(1 + (t * d + k) ≤ 1) := by omega
          have hdv : (1 + (t * d + k) - 2) / d = t := by
            rw [show 1 + (t * d + k) - 2 = t * d + (k - 1) by omega]
            exact (hdiv_mod t (k - 1) (by omega)).1
          simp [bud, hge, hdv, hk0]
      have hbud_end : bud (1 + q * d) = 1 := by
        have hge : ¬(1 + q * d ≤ 1) := by
          have : 1 * d ≤ q * d := Nat.mul_le_mul_right d hqp; omega
        have hdv : (1 + q * d - 2) / d = q - 1 := by
          have : 1 + q * d - 2 = (q - 1) * d + (d - 1) := by
            have : q * d = (q - 1) * d + d := by
              simpa [add_mul] using congrArg (· * d) (Nat.sub_add_cancel hqp).symm
            omega
          rw [this]; exact (hdiv_mod (q - 1) (d - 1) (by omega)).1
        simp only [bud, hge, ↓reduceIte, hdv]; omega
      have hbud_next : ∀ t k : ℕ, t < q → k < d →
          bud (1 + (t * d + k) + 1) = q - t := by
        intro t k ht hk
        by_cases hlast : k + 1 = d
        · have hidx : 1 + (t * d + k) + 1 = 1 + (t + 1) * d := by
            rw [add_mul, one_mul]; omega
          rw [hidx]
          by_cases htn : t + 1 < q
          · have := hbud_eq (t + 1) 0 htn hd
            rw [add_zero] at this; simp only [↓reduceIte, Nat.succ_ne_zero] at this
            rw [this]; omega
          · rw [show t + 1 = q by omega, hbud_end]; omega
        · have hidx : 1 + (t * d + k) + 1 = 1 + (t * d + (k + 1)) := by omega
          rw [hidx, hbud_eq t (k + 1) ht (by omega)]
          simp
      have haux : ∀ idx (st : P.VState), idx ≤ 1 + q * d →
          P.vQueryFrom (fun _ ↦ true) v idx st (bud idx) := by
        intro idx
        induction hrem : (1 + q * d) - idx using Nat.strong_induction_on generalizing idx with
        | _ _ ih =>
          intro st hle
          refine (P.vQueryFrom_iff (fun _ ↦ true) v idx st (bud idx)).mpr ?_
          by_cases hlt : idx < P.rounds
          · simp only [hlt, ↓reduceDIte]
            by_cases h0 : idx = 0
            · subst h0; dsimp only [P, seqDescentFixed, seqDescentVSend]
              simp only [↓reduceIte, OracleProg.queryBudget_ret]
              exact fun _ ↦ ih _ (by omega) 1 rfl _ (by omega)
            · set u := idx - 1
              have hu : u < q * d := by rw [hPr] at hlt; omega
              set t := u / d; set k := u % d
              have ht : t < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
              have hk : k < d := Nat.mod_lt u hd
              have hidx : idx = 1 + (t * d + k) := by
                have hdm := Nat.div_add_mod u d; rw [mul_comm] at hdm; dsimp [t, k]; omega
              have hbe := hbud_eq t k ht hk
              have hbn := hbud_next t k ht hk
              have hle_b : bud (idx + 1) ≤ bud idx := by
                rw [hidx, hbe, hbn]; split_ifs <;> omega
              have h0q : ∀ st', P.vQueryFrom (fun _ ↦ true) v (idx + 1) st' (bud idx) :=
                fun st' ↦ P.vQueryFrom_mono (fun _ ↦ true) v (idx + 1) st'
                  (ih _ (by omega) (idx + 1) rfl st' (by omega)) hle_b
              have hvs : P.vSend ⟨idx, hlt⟩ st =
                  if !st.1.ok then .ret ([], st)
                  else if k = 0 then
                    if ht' : 0 < t ∧ t ≤ q then
                      if hleaf : st.1.lo < m ∧ st.1.c ≤ K then
                        .query ⟨st.1.lo, hleaf.1⟩ fun vj ↦
                          let z := leafCmp ⟨st.1.c, Nat.lt_succ_of_le hleaf.2⟩ vj
                            (st.2 ⟨t - 1, by omega⟩).2
                          let fl' := st.1.flags + if z then 1 else 0
                          .ret ([], ({ st.1 with lo := 0, len := m, c := st.1.W, prevDir := true,
                                                 flags := fl' }, st.2))
                      else .ret ([], ({ st.1 with ok := false }, st.2))
                    else .ret ([], st)
                  else .ret ([st.1.prevDir], st) := by
                dsimp only [P, seqDescentFixed, seqDescentVSend, t, k, u]
                simp only [h0, ↓reduceIte, show 0 < Nat.clog 2 m from hd, ↓reduceDIte]
                rfl
              rw [hvs]
              by_cases hnok : (!st.1.ok) = true
              · simp only [hnok, ↓reduceIte, OracleProg.queryBudget_ret]; exact fun _ ↦ h0q _
              · simp only [hnok, Bool.false_eq_true, ↓reduceIte]
                by_cases hk0 : k = 0
                · simp only [hk0, ↓reduceIte]
                  by_cases htb : 0 < t ∧ t ≤ q
                  · simp only [htb, and_self, ↓reduceDIte]
                    by_cases hl : st.1.lo < m ∧ st.1.c ≤ K
                    · have htne : t ≠ 0 := by omega
                      have hb_succ : bud idx = (q - t) + 1 := by
                        rw [hidx, hbe]; simp [hk0, htne]
                      rw [hb_succ]
                      simp only [hl, and_self, ↓reduceDIte, OracleProg.queryBudget_query,
                        ↓reduceIte, OracleProg.queryBudget_ret]
                      intro mp
                      have hnx : ∀ st', P.vQueryFrom (fun _ ↦ true) v (idx + 1) st' (q - t) :=
                        fun st' ↦ hbn ▸ hidx ▸ ih _ (by omega) (idx + 1) rfl st' (by omega)
                      exact hnx _
                    · simp only [hl, ↓reduceDIte, OracleProg.queryBudget_ret]; exact fun _ ↦ h0q _
                  · simp only [htb, ↓reduceDIte, OracleProg.queryBudget_ret]; exact fun _ ↦ h0q _
                · simp only [hk0, ↓reduceIte, OracleProg.queryBudget_ret]; exact fun _ ↦ h0q _
          · have heq : idx = 1 + q * d := by rw [hPr] at hlt; omega
            simp only [hlt, ↓reduceDIte]; rw [heq, hbud_end]
            dsimp only [P, seqDescentFixed, seqDescentVDecide]
            by_cases hnok : (!st.1.ok) = true
            · simp only [hnok, ↓reduceIte]; trivial
            · simp only [hnok, Bool.false_eq_true, ↓reduceIte, hqp, ↓reduceDIte]
              by_cases hl : st.1.lo < m ∧ st.1.c ≤ K
              · simp only [hl, and_self, ↓reduceDIte, OracleProg.queryBudget_query, ↓reduceIte,
                  OracleProg.queryBudget_ret]
              · simp only [hl, ↓reduceDIte]; trivial
      simpa [bud] using haux 0 sv (Nat.zero_le _)
  · -- 2. Verifier samples ≤ 0.
    have hvsend_sf : ∀ (v : Fin m → ScoreGrid K) (r : Fin P.rounds) (st : P.VState)
        (post : List Bool × P.VState → ℕ → Prop),
        (∀ res, res.1.length ≤ 1 → post res 0) →
        (P.vSend r st).SampleBudget v 0 post := fun v r st post hpost ↦ by
      dsimp only [P, seqDescentFixed, seqDescentVSend]
      by_cases h0 : r.1 = 0
      · simp only [h0, ↓reduceIte]; exact hpost _ (by simp)
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (!st.1.ok) = true
        · simp only [h1, ↓reduceIte]; exact hpost _ (by simp)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte,
            show 0 < Nat.clog 2 m from hd, ↓reduceDIte]
          by_cases h2 : (r.1 - 1) % Nat.clog 2 m = 0
          · simp only [h2, ↓reduceIte]
            by_cases h3 : 0 < (r.1 - 1) / Nat.clog 2 m ∧ (r.1 - 1) / Nat.clog 2 m ≤ q
            · simp only [h3, and_self, ↓reduceDIte]
              by_cases h4 : st.1.lo < m ∧ st.1.c ≤ K
              · simp only [h4, and_self, ↓reduceDIte]
                exact hpost _ (by simp)
              · simp only [h4, ↓reduceDIte]; exact hpost _ (by simp)
            · simp only [h3, ↓reduceDIte]; exact hpost _ (by simp)
          · simp only [h2, ↓reduceIte]; exact hpost _ (by simp)
    intro v sv _
    have haux : ∀ idx (st : P.VState), P.vSampleFrom v idx st 0 := by
      intro idx
      induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st; refine (P.vSampleFrom_iff v idx st 0).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [hlt, ↓reduceDIte]
          exact hvsend_sf v ⟨idx, hlt⟩ st _ fun _ _ _ ↦ ih _ (by omega) (idx + 1) rfl _
        · simp only [hlt, ↓reduceDIte]; dsimp only [P, seqDescentFixed, seqDescentVDecide]
          by_cases h1 : (!st.1.ok) = true
          · simp only [h1, ↓reduceIte]; trivial
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : 0 < q
            · simp only [h2, ↓reduceDIte]
              by_cases h3 : st.1.lo < m ∧ st.1.c ≤ K
              · simp only [h3, and_self, ↓reduceDIte]; trivial
              · simp only [h3, ↓reduceDIte]; trivial
            · simp only [h2, ↓reduceDIte]; trivial
    exact haux 0 sv
  · -- 3. Prover queries ≤ m.
    have hvsend_fo : ∀ (v : Fin m → ScoreGrid K) (r : Fin P.rounds) (st : P.VState)
        (post : List Bool × P.VState → Prop),
        (∀ res, res.1.length ≤ 1 → post res) →
        (P.vSend r st).ForallOutcomes v post := fun v r st post hpost ↦ by
      dsimp only [P, seqDescentFixed, seqDescentVSend]
      by_cases h0 : r.1 = 0
      · simp only [h0, ↓reduceIte]; exact hpost _ (by simp)
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (!st.1.ok) = true
        · simp only [h1, ↓reduceIte]; exact hpost _ (by simp)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte,
            show 0 < Nat.clog 2 m from hd, ↓reduceDIte]
          by_cases h2 : (r.1 - 1) % Nat.clog 2 m = 0
          · simp only [h2, ↓reduceIte]
            by_cases h3 : 0 < (r.1 - 1) / Nat.clog 2 m ∧ (r.1 - 1) / Nat.clog 2 m ≤ q
            · simp only [h3, and_self, ↓reduceDIte]
              by_cases h4 : st.1.lo < m ∧ st.1.c ≤ K
              · simp only [h4, and_self, ↓reduceDIte]; exact hpost _ (by simp)
              · simp only [h4, ↓reduceDIte]; exact hpost _ (by simp)
            · simp only [h3, ↓reduceDIte]; exact hpost _ (by simp)
          · simp only [h2, ↓reduceIte]; exact hpost _ (by simp)
    intro v p sv _ sp _
    have htail : ∀ idx (st : P.VState) (sp' : P.PState) (rem : ℕ), 0 < idx →
        P.pQueryFilteredFrom (fun _ ↦ true) v p idx st sp' rem := by
      intro idx
      induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st sp' rem hpos
        refine (P.pQueryFilteredFrom_iff _ v p idx st sp' rem).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]
          refine hvsend_fo v ⟨idx, hlt⟩ st _ fun resV _ ↦ ?_
          have hpr_fo : ∃ resP, P.pRespond ⟨idx, hlt⟩ sp' resV.1 = .ret resP := by
            dsimp only [P, seqDescentFixed, seqDescentPRespond]; simp only [hne, ↓reduceIte]
            cases sp'.1 with
            | none => exact ⟨_, rfl⟩
            | some p' =>
              dsimp only
              split_ifs <;> exact ⟨_, rfl⟩
          obtain ⟨resP, hpr⟩ := hpr_fo
          rw [hpr]; exact ih _ (by omega) (idx + 1) rfl _ _ rem (by omega)
        · simp [hlt]
    refine (P.pQueryFilteredFrom_iff _ v p 0 sv sp m).mpr ?_
    have h0 : 0 < P.rounds := by rw [hPr]; omega
    have hvs0 : P.vSend ⟨0, h0⟩ sv = .ret ([], sv) := rfl
    have hpr0 : P.pRespond ⟨0, h0⟩ sp [] =
        (OracleProg.queryVec (fun j : Fin m ↦ j)).andThen fun p' ↦
          let W := ∑ j : Fin m, (p' j).1
          if hW : W ≤ K * m then
            .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)), (some p', (0, m)))
          else .ret ([], (none, (0, m))) := rfl
    simp only [h0, ↓reduceDIte, hvs0, OracleProg.forallOutcomes_ret, hpr0]
    let cont : (Fin m → ScoreGrid K) → OracleProg (Fin m) (ScoreGrid K) PUnit
        (List Bool × P.PState) := fun p' ↦
      let W := ∑ j : Fin m, (p' j).1
      if hW : W ≤ K * m then
        .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)), (some p', (0, m)))
      else .ret ([], (none, (0, m)))
    refine (OracleProg.queryBudget_andThen (k := cont) (q := m + 0)
      (post := fun (resP : List Bool × P.PState) _ ↦ ∀ r,
        P.pQueryFilteredFrom (fun _ ↦ true) v p 1 (P.vRecv ⟨0, h0⟩ sv resP.1) resP.2 r)
      (OracleProg.queryBudget_queryVec (X := PUnit) (fun _ ↦ true) p (fun j : Fin m ↦ j) 0
        fun _ _ ↦ by
          dsimp only [cont]
          by_cases hW : (∑ j : Fin m, (p j).1) ≤ K * m
          · simp only [hW, ↓reduceDIte]; exact fun r ↦ htail 1 _ _ r Nat.one_pos
          · simp only [hW, ↓reduceDIte]; exact fun r ↦ htail 1 _ _ r Nat.one_pos)).mono
      (by omega) fun _ _ r₂ h _ ↦ h r₂
  · -- 4. Prover samples ≤ 0.
    have hvsend_fo : ∀ (v : Fin m → ScoreGrid K) (r : Fin P.rounds) (st : P.VState)
        (post : List Bool × P.VState → Prop),
        (∀ res, post res) → (P.vSend r st).ForallOutcomes v post := fun v r st post hpost ↦ by
      dsimp only [P, seqDescentFixed, seqDescentVSend]
      by_cases h0 : r.1 = 0
      · simp only [h0, ↓reduceIte]; exact hpost _
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (!st.1.ok) = true
        · simp only [h1, ↓reduceIte]; exact hpost _
        · simp only [h1, Bool.false_eq_true, ↓reduceIte,
            show 0 < Nat.clog 2 m from hd, ↓reduceDIte]
          by_cases h2 : (r.1 - 1) % Nat.clog 2 m = 0
          · simp only [h2, ↓reduceIte]
            by_cases h3 : 0 < (r.1 - 1) / Nat.clog 2 m ∧ (r.1 - 1) / Nat.clog 2 m ≤ q
            · simp only [h3, and_self, ↓reduceDIte]
              by_cases h4 : st.1.lo < m ∧ st.1.c ≤ K
              · simp only [h4, and_self, ↓reduceDIte]; exact hpost _
              · simp only [h4, ↓reduceDIte]; exact hpost _
            · simp only [h3, ↓reduceDIte]; exact hpost _
          · simp only [h2, ↓reduceIte]; exact hpost _
    intro v p sv _ sp _
    have haux : ∀ idx (st : P.VState) (sp' : P.PState), P.pSampleFrom v p idx st sp' 0 := by
      intro idx
      induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st sp'; refine (P.pSampleFrom_iff v p idx st sp' 0).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [hlt, ↓reduceDIte]
          refine hvsend_fo v ⟨idx, hlt⟩ st _ fun resV ↦ ?_
          by_cases h0 : idx = 0
          · have hpr0 : P.pRespond ⟨idx, hlt⟩ sp' resV.1 =
                (OracleProg.queryVec (fun j : Fin m ↦ j)).andThen fun p' ↦
                  let W := ∑ j : Fin m, (p' j).1
                  if hW : W ≤ K * m then
                    .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)),
                      (some p', (0, m)))
                  else .ret ([], (none, (0, m))) := by
              dsimp only [P, seqDescentFixed, seqDescentPRespond]; simp only [h0, ↓reduceIte]
            rw [hpr0]
            refine OracleProg.sampleBudget_andThen
              (OracleProg.sampleBudget_queryVec (X := PUnit) p (fun j : Fin m ↦ j) 0 ?_)
            by_cases hW : (∑ j : Fin m, (p j).1) ≤ K * m
            · simp only [hW, ↓reduceDIte]; exact ih _ (by omega) (idx + 1) rfl _ _
            · simp only [hW, ↓reduceDIte]; exact ih _ (by omega) (idx + 1) rfl _ _
          · have hpr_ret : ∃ resP, P.pRespond ⟨idx, hlt⟩ sp' resV.1 = .ret resP := by
              dsimp only [P, seqDescentFixed, seqDescentPRespond]; simp only [h0, ↓reduceIte]
              cases sp'.1 with
              | none => exact ⟨_, rfl⟩
              | some _ => dsimp only; split_ifs <;> exact ⟨_, rfl⟩
            obtain ⟨resP, hpr⟩ := hpr_ret
            rw [hpr]; exact ih _ (by omega) (idx + 1) rfl _ _
        · simp [hlt]
    exact haux 0 sv sp
  · -- 5. Communication ≤ clog(K*m+1) + q * d * (1 + 2 * clog(K*m+1)).
    intro v p sv _ sp _
    let b := Nat.clog 2 (K * m + 1)
    have hvsend_len : ∀ (r : Fin P.rounds) (st : P.VState)
        (post : List Bool × P.VState → Prop),
        (∀ res, res.1.length ≤ 1 → post res) →
        (P.vSend r st).ForallOutcomes v post := fun r st post hpost ↦ by
      dsimp only [P, seqDescentFixed, seqDescentVSend]
      by_cases h0 : r.1 = 0
      · simp only [h0, ↓reduceIte]; exact hpost _ (by simp)
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (!st.1.ok) = true
        · simp only [h1, ↓reduceIte]; exact hpost _ (by simp)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte,
            show 0 < Nat.clog 2 m from hd, ↓reduceDIte]
          by_cases h2 : (r.1 - 1) % Nat.clog 2 m = 0
          · simp only [h2, ↓reduceIte]
            by_cases h3 : 0 < (r.1 - 1) / Nat.clog 2 m ∧ (r.1 - 1) / Nat.clog 2 m ≤ q
            · simp only [h3, and_self, ↓reduceDIte]
              by_cases h4 : st.1.lo < m ∧ st.1.c ≤ K
              · simp only [h4, and_self, ↓reduceDIte]; exact hpost _ (by simp)
              · simp only [h4, ↓reduceDIte]; exact hpost _ (by simp)
            · simp only [h3, ↓reduceDIte]; exact hpost _ (by simp)
          · simp only [h2, ↓reduceIte]; exact hpost _ (by simp)
    have htail : ∀ idx (st : P.VState) (sp' : P.PState), 1 ≤ idx → idx ≤ 1 + q * d →
        P.commFrom v p idx st sp' ((1 + q * d - idx) * (1 + 2 * b)) := by
      intro idx
      induction hrem : (1 + q * d) - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st sp' h1 hle
        refine (P.commFrom_iff v p idx st sp' _).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne : idx ≠ 0 := by omega
          have hsplit : (1 + q * d - idx) * (1 + 2 * b) =
              (1 + 2 * b) + (1 + q * d - (idx + 1)) * (1 + 2 * b) := by
            rw [show 1 + q * d - idx = 1 + (1 + q * d - (idx + 1)) by omega, add_mul, one_mul]
          simp only [hlt, ↓reduceDIte]
          refine hvsend_len ⟨idx, hlt⟩ st _ fun resV hmv ↦ ?_
          have hpr_len : ∃ resP, P.pRespond ⟨idx, hlt⟩ sp' resV.1 = .ret resP ∧
              resP.1.length ≤ 2 * b := by
            dsimp only [P, seqDescentFixed, seqDescentPRespond]; simp only [hne, ↓reduceIte]
            cases sp'.1 with
            | none => exact ⟨_, rfl, by simp⟩
            | some p' =>
              have hif : ∀ {Q : Prop} [Decidable Q] (m₁ : Q → List Bool) (m₂ : List Bool)
                  (s : P.PState), (∀ h, (m₁ h).length ≤ 2 * b) → m₂.length ≤ 2 * b →
                  ∃ resP, (if h : Q then
                    (OracleProg.ret (m₁ h, s) : OracleProg (Fin m) (ScoreGrid K) PUnit _)
                  else .ret (m₂, s)) = .ret resP ∧ resP.1.length ≤ 2 * b := by
                intro Q _ m₁ m₂ s h1 h2
                by_cases hQ : Q
                · simp only [hQ, ↓reduceDIte]; exact ⟨_, rfl, h1 hQ⟩
                · simp only [hQ, ↓reduceDIte]; exact ⟨_, rfl, h2⟩
              dsimp only; apply hif
              · exact fun _ ↦ (encodeScorePair_spec K m _).1.le
              · exact Nat.zero_le _
          obtain ⟨resP, hpr, hmp⟩ := hpr_len
          rw [hpr, ← hrem]
          have h12 : resV.1.length + resP.1.length ≤ (1 + q * d - idx) * (1 + 2 * b) := by
            rw [hsplit]; omega
          have hsub : (1 + q * d - (idx + 1)) * (1 + 2 * b) ≤
              (1 + q * d - idx) * (1 + 2 * b) - (resV.1.length + resP.1.length) := by
            rw [hsplit]; omega
          exact ⟨h12, P.commFrom_mono hsub
            (ih _ (by omega) (idx + 1) rfl _ _ (by omega) (by omega))⟩
        · simp [hlt]
    refine (P.commFrom_iff v p 0 sv sp (b + q * d * (1 + 2 * b))).mpr ?_
    have h0 : 0 < P.rounds := by rw [hPr]; omega
    have hvs0 : P.vSend ⟨0, h0⟩ sv = .ret ([], sv) := rfl
    have hpr0 : P.pRespond ⟨0, h0⟩ sp [] =
        (OracleProg.queryVec (fun j : Fin m ↦ j)).andThen fun p' ↦
          let W := ∑ j : Fin m, (p' j).1
          if hW : W ≤ K * m then
            .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)), (some p', (0, m)))
          else .ret ([], (none, (0, m))) := rfl
    simp only [h0, ↓reduceDIte, hvs0, OracleProg.forallOutcomes_ret, hpr0]
    refine OracleProg.forallOutcomes_andThen
      (OracleProg.forallOutcomes_queryVec (X := PUnit) p (fun j : Fin m ↦ j) ?_)
    by_cases hW : (∑ j : Fin m, (p j).1) ≤ K * m
    · simp only [hW, ↓reduceDIte]
      have hl := length_encodeFin (⟨∑ j, (p j).1, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1))
      exact ⟨by simp [hl, b], P.commFrom_mono (by simp [hl, b]) (htail 1 _ _ le_rfl (by omega))⟩
    · simp only [hW, ↓reduceDIte]
      exact ⟨by simp, P.commFrom_mono (by simp) (htail 1 _ _ le_rfl (by omega))⟩

/-! ### Semantic transition and projection lemmas for `stepSeqDesc` and `seqDescentFixed` -/

@[simp]
theorem stepSeqDesc_of_not_ok (K m : ℕ) {tr : SeqDescTrack} (h : tr.ok = false)
    (mp : List Bool) (coin : SizeCoin m) :
    stepSeqDesc K m tr mp coin = tr := by
  simp [stepSeqDesc, h]

theorem stepSeqDesc_of_ok_not_ge (K m : ℕ) {tr : SeqDescTrack} (hok : tr.ok = true)
    (hge : ¬(2 ≤ tr.len ∧ tr.len ≤ m)) (mp : List Bool) (coin : SizeCoin m) :
    stepSeqDesc K m tr mp coin = { tr with prevDir := true } := by
  simp [stepSeqDesc, hok, hge]

theorem stepSeqDesc_of_ok_ge (K m : ℕ) {tr : SeqDescTrack} (hok : tr.ok = true)
    (h2 : 2 ≤ tr.len ∧ tr.len ≤ m) (mp : List Bool) (coin : SizeCoin m) :
    stepSeqDesc K m tr mp coin =
      match decodeScorePair K m mp with
      | none => { tr with ok := false }
      | some (cL, cR) =>
        if validScoreSplit K tr.len tr.c cL.1 cR.1 then
          if decide ((coin ⟨tr.len - 1, by omega⟩).1 < tr.len / 2) then
            { tr with len := tr.len / 2, c := cL.1, prevDir := true }
          else
            { tr with lo := tr.lo + tr.len / 2, len := tr.len - tr.len / 2, c := cR.1,
                      prevDir := false }
        else { tr with ok := false } := by
  simp [stepSeqDesc, hok, h2]

theorem seqDescentFixed_rounds (m K q : ℕ) (σ ε_c a θ : ℝ)
    {LeafCoin : Type} (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    (seqDescentFixed m K q σ ε_c a θ leafLaw leafCmp).rounds = 1 + q * Nat.clog 2 m := rfl

theorem seqDescentFixed_pInit (m K q : ℕ) (σ ε_c a θ : ℝ)
    {LeafCoin : Type} (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    (seqDescentFixed m K q σ ε_c a θ leafLaw leafCmp).pInit =
      PMF.pure ((none, (0, m)) : Option (Fin m → ScoreGrid K) × (ℕ × ℕ)) := rfl

theorem seqDescentFixed_vInit (m q : ℕ) {LeafCoin : Type} (leafLaw : PMF LeafCoin) :
    seqDescentVInit m q leafLaw =
      let oneLaw : PMF (OneDescCoins m LeafCoin) :=
        (iidSamples (sizeCoinPMF m) (Nat.clog 2 m)).bind fun tc ↦ leafLaw.map fun lc ↦ (tc, lc)
      let initTr : SeqDescTrack :=
        { ok := false, W := 0, lo := 0, len := m, c := 0, prevDir := true, flags := 0 }
      (iidSamples oneLaw q).map fun coins ↦ (initTr, coins) := by
  unfold seqDescentVInit; rfl

theorem seqDescentFixed_vSend_zero {m K q : ℕ} {LeafCoin : Type}
    {leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool}
    {idx : ℕ} {hlt : idx < 1 + q * Nat.clog 2 m} (hr : idx = 0)
    (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) :
    seqDescentVSend m K q leafCmp ⟨idx, hlt⟩ st = .ret ([], st) := by
  unfold seqDescentVSend; exact ite_eq_left_of_eq_true _ _ (eq_true hr)

theorem seqDescentFixed_vSend_ne_zero {m K q : ℕ} {LeafCoin : Type}
    {leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool}
    {idx : ℕ} {hlt : idx < 1 + q * Nat.clog 2 m} (hr : idx ≠ 0)
    (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) :
    seqDescentVSend m K q leafCmp ⟨idx, hlt⟩ st =
      let d := Nat.clog 2 m
      let tr := st.1
      if !tr.ok then .ret ([], st)
      else if _hd : 0 < d then
        let u := idx - 1
        let t := u / d
        let k := u % d
        if k = 0 then
          if ht : 0 < t ∧ t ≤ q then
            if hleaf : tr.lo < m ∧ tr.c ≤ K then
              .query ⟨tr.lo, hleaf.1⟩ fun vj ↦
                let z := leafCmp ⟨tr.c, Nat.lt_succ_of_le hleaf.2⟩ vj (st.2 ⟨t - 1, by omega⟩).2
                let fl' := tr.flags + if z then 1 else 0
                .ret ([], ({ tr with lo := 0, len := m, c := tr.W, prevDir := true,
                                     flags := fl' }, st.2))
            else .ret ([], ({ tr with ok := false }, st.2))
          else .ret ([], st)
        else .ret ([tr.prevDir], st)
      else .ret ([], st) := by
  unfold seqDescentVSend; exact ite_eq_right_of_eq_false _ _ (eq_false hr)

theorem seqDescentFixed_vRecv_zero {m K q : ℕ} {σ ε_c a : ℝ} {LeafCoin : Type}
    {idx : ℕ} {hlt : idx < 1 + q * Nat.clog 2 m} (hr : idx = 0)
    (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) (mp : List Bool) :
    seqDescentVRecv m K q σ ε_c a ⟨idx, hlt⟩ st mp =
      match decodeFin (K * m + 1) mp with
      | none => ({ st.1 with ok := false }, st.2)
      | some W =>
        if |(W.1 : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a then
          ({ ok := true, W := W.1, lo := 0, len := m, c := W.1, prevDir := true, flags := 0 },
            st.2)
        else ({ st.1 with ok := false }, st.2) := by
  unfold seqDescentVRecv; exact dite_eq_left_iff.mpr fun hn ↦ absurd hr hn

theorem seqDescentFixed_vRecv_ne_zero {m K q : ℕ} {σ ε_c a : ℝ} {LeafCoin : Type}
    {idx : ℕ} {hlt : idx < 1 + q * Nat.clog 2 m} (hr : idx ≠ 0)
    (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) (mp : List Bool) :
    seqDescentVRecv m K q σ ε_c a ⟨idx, hlt⟩ st mp =
      let d := Nat.clog 2 m
      if hd : 0 < d then
        let u := idx - 1
        have ht : u / d < q := by
          have hr2 : idx < 1 + q * d := hlt
          have hu : u < q * d := by have := hr; dsimp [u, d] at hr2 ⊢; omega
          rw [mul_comm] at hu; exact Nat.div_lt_of_lt_mul hu
        have hk : u % d < d := Nat.mod_lt u hd
        (stepSeqDesc K m st.1 mp ((st.2 ⟨u / d, ht⟩).1 ⟨u % d, hk⟩), st.2)
      else st := by
  dsimp only [seqDescentVRecv]; simp only [hr, ↓reduceDIte]

theorem seqDescentFixed_pRespond_zero {m K q : ℕ}
    {idx : ℕ} {hlt : idx < 1 + q * Nat.clog 2 m} (hr : idx = 0)
    (sp : Option (Fin m → ScoreGrid K) × (ℕ × ℕ)) (mv : List Bool) :
    seqDescentPRespond m K q ⟨idx, hlt⟩ sp mv =
      (OracleProg.queryVec (fun j : Fin m ↦ j)).andThen fun p ↦
        let W := ∑ j : Fin m, (p j).1
        if hW : W ≤ K * m then
          .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)), (some p, (0, m)))
        else .ret ([], (none, (0, m))) := by
  unfold seqDescentPRespond; exact ite_eq_left_of_eq_true _ _ (eq_true hr)

theorem seqDescentFixed_pRespond_ne_zero {m K q : ℕ}
    {idx : ℕ} {hlt : idx < 1 + q * Nat.clog 2 m} (hr : idx ≠ 0)
    (sp : Option (Fin m → ScoreGrid K) × (ℕ × ℕ)) (mv : List Bool) :
    seqDescentPRespond m K q ⟨idx, hlt⟩ sp mv =
      match sp.1 with
      | none => .ret ([], sp)
      | some p =>
        let cur : ℕ × ℕ :=
          if (idx - 1) % Nat.clog 2 m = 0 then (0, m)
          else match mv with
            | [dir] =>
              if 2 ≤ sp.2.2 then
                if dir then (sp.2.1, sp.2.2 / 2)
                else (sp.2.1 + sp.2.2 / 2, sp.2.2 - sp.2.2 / 2)
              else sp.2
            | _ => sp.2
        let cL := intervalScoreSum p cur.1 (cur.2 / 2)
        let cR := intervalScoreSum p (cur.1 + cur.2 / 2) (cur.2 - cur.2 / 2)
        if hc : cL ≤ K * m ∧ cR ≤ K * m then
          .ret (encodeScorePair K m
            (⟨cL, Nat.lt_succ_of_le hc.1⟩, ⟨cR, Nat.lt_succ_of_le hc.2⟩), (some p, cur))
        else .ret ([], (some p, cur)) := by
  unfold seqDescentPRespond; exact ite_eq_right_of_eq_false _ _ (eq_false hr)

theorem seqDescentFixed_vDecide (m K q : ℕ) (θ : ℝ) {LeafCoin : Type}
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool)
    (st : SeqDescTrack × (Fin q → OneDescCoins m LeafCoin)) :
    seqDescentVDecide m K q θ leafCmp st =
      let tr := st.1
      if !tr.ok then .ret false
      else if hq : 0 < q then
        if hleaf : tr.lo < m ∧ tr.c ≤ K then
          .query ⟨tr.lo, hleaf.1⟩ fun vj ↦
            let z := leafCmp ⟨tr.c, Nat.lt_succ_of_le hleaf.2⟩ vj (st.2 ⟨q - 1, by omega⟩).2
            let fl' := tr.flags + if z then 1 else 0
            .ret (decide ((fl' : ℝ) ≤ θ))
        else .ret false
      else .ret (decide ((tr.flags : ℝ) ≤ θ)) := by
  unfold seqDescentVDecide; rfl

end Papers.arxiv_2609_32007
