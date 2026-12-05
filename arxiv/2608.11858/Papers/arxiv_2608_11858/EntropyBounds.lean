module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Properties and One-Scale Information Lower Bound

Formalizes Section 3.1 (entropy properties and binary entropy estimate
`\eqref{eq:binary-entropy-bound}`) and Section 3.2 (Lemma 4) of
`arXiv:2608.11858`.

## Main results

- `Papers.arxiv_2608_11858.entropy_le_log_card_of_support_subset`: maximum entropy bound on a
  finite support subset.
- `Papers.arxiv_2608_11858.entropy_pi_le_sum`: subadditivity of entropy for vector-valued random
  variables (`\ref{SOE}`).
- `Papers.arxiv_2608_11858.binEntropyBits_le_three_mul_logb`: binary entropy upper bound
  `h(p) ≤ 3 p log₂(1/p)` for `0 < p ≤ 1/2` (`\eqref{eq:binary-entropy-bound}`).
- `Papers.arxiv_2608_11858.lemma_one_scale_of_card_and_subset` and
  `Papers.arxiv_2608_11858.lemma_one_scale`: information needed at one fixed scale
  `H(I) - H(I | Z) ≥ (1/6) ℓ log₂(n/d)`.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

/-! ### Entropy utilities (`Section 3.1`) -/

/-- If the support of a discrete distribution `p` is contained in a finset `S`, then
`entropy p ≤ log₂ |S|`. -/
theorem entropy_le_log_card_of_support_subset {α : Type*} [Finite α]
    (p : PMF α) (S : Finset α) (hS : ∀ a ∈ p.support, a ∈ S) :
    entropy p ≤ Real.logb 2 S.card := by
  classical
  have hsum : HasSum (fun x : S ↦ p x.1) 1 := by
    suffices h : ∑ x : S, p x.1 = 1 from h ▸ hasSum_fintype _
    have htsum := p.tsum_coe
    rw [← htsum, tsum_eq_sum (s := S) (fun a ha ↦ by
      by_contra hne
      exact ha (hS a ((PMF.mem_support_iff p a).mpr hne)))]
    exact Finset.sum_coe_sort S (fun a ↦ p a)
  let q : PMF S := ⟨fun x ↦ p x.1, hsum⟩
  have hmap : q.map Subtype.val = p := by
    ext a
    rw [PMF.map_apply]
    by_cases ha : a ∈ S
    · rw [tsum_eq_single (⟨a, ha⟩ : S)]
      · simp only [↓reduceIte]; rfl
      · intro b hb
        have hne : a ≠ b.1 := fun heq ↦ hb (Subtype.ext heq.symm)
        simp [hne]
    · have hzero : p a = 0 := by
        by_contra hne
        exact ha (hS a ((PMF.mem_support_iff p a).mpr hne))
      rw [hzero]
      rw [tsum_eq_zero_iff (f := fun b : S ↦ if a = b.1 then q b else 0)]
      intro b
      have hne : a ≠ b.1 := fun heq ↦ ha (heq ▸ b.2)
      simp [hne]
  have hle := entropy_le_log_card q
  rw [← hmap, entropy_map_of_injective q Subtype.val_injective]
  simpa [Fintype.card_coe] using hle

/-- Joint entropy is at most the sum of marginal entropies. -/
theorem entropy_pair_le_add {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    entropy joint ≤ entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) := by
  have hmi := mutualInfo_nonneg joint
  have hdef := mutualInfo_map joint Prod.fst Prod.snd
  have hid : (joint.map fun ω ↦ (ω.1, ω.2)) = joint := PMF.map_id joint
  rw [hid] at hdef
  linarith

/-- Subadditivity of entropy (`\ref{SOE}`): the entropy of a `q`-tuple of discrete random variables
is at most the sum of the coordinate entropies. -/
theorem entropy_pi_le_sum {β : Type*} [Finite β] :
    ∀ {q : ℕ} (p : PMF (Fin q → β)),
      entropy p ≤ ∑ i : Fin q, entropy (p.map fun f ↦ f i)
  | 0, p => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hsub : p.support.Subsingleton := fun a _ b _ ↦ Subsingleton.elim a b
    rw [entropy_eq_zero_of_subsingleton_support p hsub]
  | q + 1, p => by
    let e : (Fin (q + 1) → β) → β × (Fin q → β) := fun f ↦ (f 0, fun i ↦ f i.succ)
    have he : Function.Injective e := by
      intro f g hfg
      have h0 : f 0 = g 0 := congrArg Prod.fst hfg
      have hs : (fun i : Fin q ↦ f i.succ) = fun i ↦ g i.succ := congrArg Prod.snd hfg
      ext i
      refine Fin.cases h0 (fun j ↦ congrFun hs j) i
    have hstep : entropy p ≤
        entropy ((p.map e).map Prod.fst) + entropy ((p.map e).map Prod.snd) := by
      rw [← entropy_map_of_injective p he]
      exact entropy_pair_le_add (p.map e)
    have hfst : (p.map e).map Prod.fst = p.map (fun f ↦ f 0) := by
      simp [PMF.map_comp, Function.comp_def, e]
    have hsnd : (p.map e).map Prod.snd = p.map (fun f i ↦ f i.succ) := by
      simp [PMF.map_comp, Function.comp_def, e]
    rw [hfst, hsnd] at hstep
    have ih := entropy_pi_le_sum (p.map (fun f i ↦ f i.succ))
    have hsum :
        (∑ i : Fin q, entropy ((p.map fun f i ↦ f i.succ).map fun g ↦ g i)) =
          ∑ i : Fin q, entropy (p.map fun f ↦ f i.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [PMF.map_comp, Function.comp_def]
    rw [Fin.sum_univ_succ]
    linarith

/-- Natural-logarithm binary entropy upper bound `binEntropy p ≤ p (1 - log p)` on `(-∞, 1)`. -/
theorem binEntropy_le_mul_one_sub_log {p : ℝ} (hp1 : p < 1) :
    Real.binEntropy p ≤ p * (1 - Real.log p) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog : Real.log (1 - p)⁻¹ ≤ (1 - p)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
  have hmul : (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog h1p.le
  have hrhs : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
    field_simp [h1p.ne']
    ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at hmul
  linarith

/-- Binary entropy estimate `\eqref{eq:binary-entropy-bound}` in base-2 bits:
`h(p) ≤ 3 p log₂(1 / p)` for `0 < p ≤ 1 / 2`. -/
theorem binEntropyBits_le_three_mul_logb {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    Real.binEntropy p / Real.log 2 ≤ 3 * p * Real.logb 2 (1 / p) := by
  have hp1 : p < 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hbase := binEntropy_le_mul_one_sub_log hp1
  have hdiv : Real.binEntropy p / Real.log 2 ≤ p * (1 - Real.log p) / Real.log 2 :=
    div_le_div_of_nonneg_right hbase hlog2_pos.le
  have hlog_inv : Real.logb 2 (1 / p) = -Real.log p / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv]
  have hlog_ge_one : 1 ≤ Real.logb 2 (1 / p) := by
    have h2le : (2 : ℝ) ≤ 1 / p := by
      rw [le_div_iff₀ hp0]
      linarith
    have hlog2_le : Real.log 2 ≤ Real.log (1 / p) := Real.log_le_log (by norm_num) h2le
    rw [Real.logb, one_le_div hlog2_pos]
    exact hlog2_le
  have hinv_log2 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have hsplit : p * (1 - Real.log p) / Real.log 2 =
      p * (1 / Real.log 2) + p * Real.logb 2 (1 / p) := by
    rw [hlog_inv]
    ring
  have hterm : p * (1 / Real.log 2) ≤ 2 * p * Real.logb 2 (1 / p) := by
    calc p * (1 / Real.log 2) ≤ p * 2 := mul_le_mul_of_nonneg_left hinv_log2 hp0.le
      _ = 2 * p * 1 := by ring
      _ ≤ 2 * p * Real.logb 2 (1 / p) :=
        mul_le_mul_of_nonneg_left hlog_ge_one (by positivity)
  linarith

/-! ### Combinatorial identities for one fixed scale -/

/-- Exact ratio identity `choose n d / choose (n - ℓ) (d - ℓ) = choose n ℓ / choose d ℓ`. -/
theorem choose_div_choose_sub_eq {n d ℓ : ℕ} (hℓd : ℓ ≤ d) (hdn : d ≤ n) :
    (n.choose d : ℝ) / ((n - ℓ).choose (d - ℓ) : ℝ) =
      (n.choose ℓ : ℝ) / (d.choose ℓ : ℝ) := by
  have hnat : n.choose d * d.choose ℓ = n.choose ℓ * (n - ℓ).choose (d - ℓ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hdn
    have h2 := Nat.choose_mul_factorial_mul_factorial hℓd
    have h3 := Nat.choose_mul_factorial_mul_factorial (hℓd.trans hdn)
    have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hdn ℓ)
    have hsub : n - ℓ - (d - ℓ) = n - d := by omega
    rw [hsub] at h4
    have hfac_pos : 0 < ℓ.factorial * (d - ℓ).factorial * (n - d).factorial * d.factorial := by
      positivity
    have hmul :
        (n.choose d * d.choose ℓ) *
            (ℓ.factorial * (d - ℓ).factorial * (n - d).factorial * d.factorial) =
          (n.choose ℓ * (n - ℓ).choose (d - ℓ)) *
            (ℓ.factorial * (d - ℓ).factorial * (n - d).factorial * d.factorial) := by
      calc (n.choose d * d.choose ℓ) *
              (ℓ.factorial * (d - ℓ).factorial * (n - d).factorial * d.factorial)
          = (n.choose d * d.factorial * (n - d).factorial) *
              (d.choose ℓ * ℓ.factorial * (d - ℓ).factorial) := by ring
        _ = n.factorial * d.factorial := by rw [h1, h2]
        _ = (n.choose ℓ * ℓ.factorial * (n - ℓ).factorial) * d.factorial := by rw [h3]
        _ = (n.choose ℓ * ℓ.factorial *
              ((n - ℓ).choose (d - ℓ) * (d - ℓ).factorial * (n - d).factorial)) *
              d.factorial := by rw [h4]
        _ = (n.choose ℓ * (n - ℓ).choose (d - ℓ)) *
              (ℓ.factorial * (d - ℓ).factorial * (n - d).factorial * d.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
  have hreal : (n.choose d : ℝ) * (d.choose ℓ : ℝ) =
      (n.choose ℓ : ℝ) * ((n - ℓ).choose (d - ℓ) : ℝ) := by
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((n - ℓ).choose (d - ℓ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hdn ℓ))
  have hpos2 : (0 : ℝ) < (d.choose ℓ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hℓd)
  rw [div_eq_div_iff hpos1.ne' hpos2.ne']
  exact hreal

/-- Binomial ratio lower bound `(n / d)^ℓ ≤ choose n ℓ / choose d ℓ` for `ℓ ≤ d ≤ n`. -/
theorem pow_div_le_choose_div_choose {n d : ℕ} (hdpos : 0 < d) (hdn : d ≤ n) :
    ∀ {ℓ : ℕ}, ℓ ≤ d → ((n : ℝ) / (d : ℝ)) ^ ℓ ≤ (n.choose ℓ : ℝ) / (d.choose ℓ : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_le : k ≤ d := Nat.le_of_succ_le hk
    have ih := pow_div_le_choose_div_choose hdpos hdn hk_le
    have hdk_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
    have hdk_choose : (0 : ℝ) < (d.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
    have hd_succ_choose : (0 : ℝ) < (d.choose (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
    have hstep_n : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      have h := Nat.choose_succ_right_eq n k
      exact_mod_cast (by linarith : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
    have hstep_d : ((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ) =
        ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) := by
      have h := Nat.choose_succ_right_eq d k
      exact_mod_cast (by linarith : (k + 1) * d.choose (k + 1) = (d - k) * d.choose k)
    have hratio : (n.choose (k + 1) : ℝ) / (d.choose (k + 1) : ℝ) =
        (((n - k : ℕ) : ℝ) / ((d - k : ℕ) : ℝ)) * ((n.choose k : ℝ) / (d.choose k : ℝ)) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hd_succ_choose.ne', hdk_pos.ne', hdk_choose.ne']
      calc (n.choose (k + 1) : ℝ) * ((d - k : ℕ) : ℝ) * (d.choose k : ℝ)
          = (n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ)) := by
              rw [mul_assoc, hstep_d]
        _ = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) * (d.choose (k + 1) : ℝ) := by ring
        _ = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * (d.choose (k + 1) : ℝ) := by rw [hstep_n]
        _ = (d.choose (k + 1) : ℝ) * ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by ring
    have hfrac : (n : ℝ) / (d : ℝ) ≤ ((n - k : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hd_posR hdk_pos]
      have hsub_n : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (hk_le.trans hdn)
      have hsub_d : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      rw [hsub_n, hsub_d]
      have hdnR : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
      nlinarith
    rw [pow_succ, hratio, mul_comm (((n - k : ℕ) : ℝ) / ((d - k : ℕ) : ℝ))]
    exact mul_le_mul ih hfrac (by positivity) (by positivity)

/-- The number of `d`-subsets of `Fin n` containing a fixed `ℓ`-subset `L` equals
`choose (n - ℓ) (d - ℓ)`. -/
theorem card_powersetCard_filter_superset {n d ℓ : ℕ} (hℓd : ℓ ≤ d)
    (L : Finset (Fin n)) (hL : L.card = ℓ) :
    (((Finset.univ : Finset (Fin n)).powersetCard d).filter (L ⊆ ·)).card =
      (n - ℓ).choose (d - ℓ) := by
  classical
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard d).filter (L ⊆ ·)).card =
        (((Finset.univ : Finset (Fin n)) \ L).powersetCard (d - ℓ)).card := by
    refine Finset.card_bij (fun I _ ↦ I \ L) ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
      simp only [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · rw [Finset.card_sdiff_of_subset hI.2, hI.1, hL]
    · intro I₁ hI₁ I₂ hI₂ heq
      simp only [Finset.mem_filter] at hI₁ hI₂
      rw [← Finset.sdiff_union_of_subset hI₁.2, ← Finset.sdiff_union_of_subset hI₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint L T := Finset.disjoint_left.mpr fun x hxL hxT ↦
        (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxL
      refine ⟨L ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hL, hT.2, Nat.add_sub_cancel' hℓd]
      · rw [Finset.union_sdiff_cancel_left hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ L),
    Finset.card_univ, Fintype.card_fin, hL]

/-! ### Lemma 4 (`lem:one-scale`): Information needed at one scale -/

/-- Conditional entropy upper bound given the output set `L` (`Section 3.2`):
`H(I | L) ≤ 1 + Pr[G] log₂ choose (n - ℓ) (d - ℓ) + (1 - Pr[G]) log₂ choose n d`,
where `G = { |L(Z)| = ℓ ∧ L(Z) ⊆ I }`. -/
private theorem conditionalEntropy_output_le {τ : Type*} [Finite τ] {n d ℓ : ℕ}
    (hℓd : ℓ ≤ d) (hdn : d ≤ n) (joint : PMF (τ × Finset (Fin n)))
    (hI : joint.map Prod.snd = uniformSubset n d hdn) (L : τ → Finset (Fin n)) :
    let pG : ℝ := (joint.toOuterMeasure {p | (L p.1).card = ℓ ∧ L p.1 ⊆ p.2}).toReal
    conditionalEntropy (joint.map fun p ↦ (L p.1, p.2)) ≤
      1 + pG * Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ) +
        (1 - pG) * Real.logb 2 (n.choose d : ℝ) := by
  classical
  intro pG
  let G : τ × Finset (Fin n) → Bool := fun p ↦ decide ((L p.1).card = ℓ ∧ L p.1 ⊆ p.2)
  have hsub := conditionalEntropy_le_add_conditionalEntropy joint (fun p ↦ L p.1) G Prod.snd
  have hbool : conditionalEntropy (joint.map fun p ↦ (L p.1, G p)) ≤ 1 :=
    conditionalEntropy_bool_le_one _
  set J : PMF ((Finset (Fin n) × Bool) × Finset (Fin n)) :=
    joint.map fun p ↦ ((L p.1, G p), p.2)
  have hJ_sum : conditionalEntropy J =
      ∑ a : Finset (Fin n) × Bool, ((J.map Prod.fst) a).toReal *
        entropy (conditionalSnd J a) :=
    conditionalEntropy_eq_sum J
  have hbound_each : ∀ a : Finset (Fin n) × Bool,
      ((J.map Prod.fst) a).toReal * entropy (conditionalSnd J a) ≤
        ((J.map Prod.fst) a).toReal *
          (if a.2 = true then Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ)
           else Real.logb 2 (n.choose d : ℝ)) := by
    intro a
    by_cases ha : a ∈ (J.map Prod.fst).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hb : a.2 = true
      · simp only [hb]
        have hcard_a : a.1.card = ℓ := by
          have ha' : a ∈ (joint.map fun p ↦ (L p.1, G p)).support := by
            simpa [J, PMF.map_comp, Function.comp_def] using ha
          obtain ⟨p, _, hpa⟩ := (PMF.mem_support_map_iff _ _ _).mp ha'
          have hp1 : a.1 = L p.1 := (congrArg Prod.fst hpa).symm
          have hp2 : a.2 = G p := (congrArg Prod.snd hpa).symm
          have hGp : G p = true := hp2.symm.trans hb
          rw [hp1]
          exact (decide_eq_true_eq.mp hGp).1
        let S : Finset (Finset (Fin n)) :=
          ((Finset.univ : Finset (Fin n)).powersetCard d).filter (a.1 ⊆ ·)
        have hS : ∀ I ∈ (conditionalSnd J a).support, I ∈ S := by
          intro I hI_supp
          have hpair : (a, I) ∈ J.support := (mem_support_conditionalSnd_iff J a ha I).mp hI_supp
          obtain ⟨p, hp, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp hpair
          have hI_eq : p.2 = I := congrArg Prod.snd hpeq
          have ha_eq : (L p.1, G p) = a := congrArg Prod.fst hpeq
          have hI_card : I.card = d := by
            have hmem : I ∈ (joint.map Prod.snd).support := by
              rw [PMF.mem_support_map_iff]
              exact ⟨p, hp, hI_eq⟩
            rw [hI, mem_support_uniformSubset_iff] at hmem
            exact hmem
          have hGp : G p = true := (congrArg Prod.snd ha_eq).trans hb
          have hsub_I : a.1 ⊆ I := by
            rw [← congrArg Prod.fst ha_eq, ← hI_eq]
            exact (decide_eq_true_eq.mp hGp).2
          simp [S, hI_card, hsub_I]
        have hle := entropy_le_log_card_of_support_subset (conditionalSnd J a) S hS
        rwa [card_powersetCard_filter_superset hℓd a.1 hcard_a] at hle
      · simp only [hb]
        let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
        have hS : ∀ I ∈ (conditionalSnd J a).support, I ∈ S := by
          intro I hI_supp
          have hpair : (a, I) ∈ J.support := (mem_support_conditionalSnd_iff J a ha I).mp hI_supp
          obtain ⟨p, hp, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp hpair
          have hmem : I ∈ (joint.map Prod.snd).support := by
            rw [PMF.mem_support_map_iff]
            exact ⟨p, hp, congrArg Prod.snd hpeq⟩
          rw [hI, mem_support_uniformSubset_iff] at hmem
          simp [S, hmem]
        have hle := entropy_le_log_card_of_support_subset (conditionalSnd J a) S hS
        simpa [S, Finset.card_powersetCard] using hle
    · have hzero : (J.map Prod.fst) a = 0 := (PMF.apply_eq_zero_iff _ _).mpr ha
      simp [hzero]
  have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hbound_each a
  have hJ_fst : J.map Prod.fst = joint.map (fun p ↦ (L p.1, G p)) := by
    simp [J, PMF.map_comp, Function.comp_def]
  have hsum_eval :
      (∑ a : Finset (Fin n) × Bool, ((J.map Prod.fst) a).toReal *
          (if a.2 = true then Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ)
           else Real.logb 2 (n.choose d : ℝ))) =
        pG * Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ) +
          (1 - pG) * Real.logb 2 (n.choose d : ℝ) := by
    let := Fintype.ofFinite τ
    rw [hJ_fst, sum_map_mul]
    have hsplit_sum :
        (∑ x : τ × Finset (Fin n), (joint x).toReal *
            (if G x = true then Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ)
             else Real.logb 2 (n.choose d : ℝ))) =
          (∑ x : τ × Finset (Fin n), (joint x).toReal * if G x = true then 1 else 0) *
              Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ) +
            (∑ x : τ × Finset (Fin n), (joint x).toReal * if G x = false then 1 else 0) *
              Real.logb 2 (n.choose d : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases G x <;> simp
    rw [hsplit_sum]
    have hpG_eq :
        (∑ x : τ × Finset (Fin n), (joint x).toReal * if G x = true then 1 else 0) = pG := by
      rw [show pG = (joint.toOuterMeasure {p | G p = true}).toReal by
        simp [pG, G]]
      rw [toOuterMeasure_toReal_eq_sum_ite]
      rfl
    have h1pG_eq :
        (∑ x : τ × Finset (Fin n), (joint x).toReal * if G x = false then 1 else 0) = 1 - pG := by
      have htot : (∑ x : τ × Finset (Fin n), (joint x).toReal) = 1 := sum_toReal joint
      have hadd :
          (∑ x : τ × Finset (Fin n), (joint x).toReal * if G x = true then 1 else 0) +
            (∑ x : τ × Finset (Fin n), (joint x).toReal * if G x = false then 1 else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ x : τ × Finset (Fin n),
                ((joint x).toReal * (if G x = true then 1 else 0) +
                  (joint x).toReal * (if G x = false then 1 else 0))
            = ∑ x : τ × Finset (Fin n), (joint x).toReal := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                cases G x <;> simp
          _ = 1 := htot
      linarith
    rw [hpG_eq, h1pG_eq]
  linarith

/-- **Lemma 4 (`lem:one-scale`, general form)**: if `ℓ ≤ d ≤ n / 4` and from a transcript `Z` one
can compute a set `L(Z)` such that `Pr[|L(Z)| = ℓ ∧ L(Z) ⊆ I] ≥ 2 / 3` when `I` is uniform on
`d`-subsets of `Fin n`, then `H(I) - H(I | Z) ≥ (1 / 6) * ℓ * log₂(n / d)`. -/
theorem lemma_one_scale_of_card_and_subset {τ : Type*} [Finite τ] {n d ℓ : ℕ}
    (hℓd : ℓ ≤ d) (hd4 : 4 * d ≤ n) (joint : PMF (τ × Finset (Fin n)))
    (hI : joint.map Prod.snd = uniformSubset n d (by omega))
    (L : τ → Finset (Fin n))
    (hsucc : (2 / 3 : ℝ) ≤
      (joint.toOuterMeasure {p | (L p.1).card = ℓ ∧ L p.1 ⊆ p.2}).toReal) :
    (1 / 6 : ℝ) * (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤
      entropy (joint.map Prod.snd) - conditionalEntropy joint := by
  have hdn : d ≤ n := by omega
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp only [Nat.cast_zero, mul_zero, zero_mul]
    rw [← mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
    exact mutualInfo_nonneg joint
  have hdpos : 0 < d := lt_of_lt_of_le hℓpos hℓd
  have hdp : conditionalEntropy joint ≤ conditionalEntropy (joint.map fun p ↦ (L p.1, p.2)) :=
    conditionalEntropy_map_fst_ge joint L
  have hbound := conditionalEntropy_output_le hℓd hdn joint hI L
  set pG : ℝ := (joint.toOuterMeasure {p | (L p.1).card = ℓ ∧ L p.1 ⊆ p.2}).toReal
  have hHI : entropy (joint.map Prod.snd) = Real.logb 2 (n.choose d : ℝ) := by
    rw [hI, entropy_uniformSubset]
  have hdiff :
      pG * (Real.logb 2 (n.choose d : ℝ) - Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ)) - 1 ≤
        entropy (joint.map Prod.snd) - conditionalEntropy joint := by
    linarith
  have hpos_nd : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hpos_sub : (0 : ℝ) < ((n - ℓ).choose (d - ℓ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hdn ℓ))
  have hlog_sub :
      Real.logb 2 (n.choose d : ℝ) - Real.logb 2 ((n - ℓ).choose (d - ℓ) : ℝ) =
        Real.logb 2 ((n.choose ℓ : ℝ) / (d.choose ℓ : ℝ)) := by
    rw [← Real.logb_div hpos_nd.ne' hpos_sub.ne', choose_div_choose_sub_eq hℓd hdn]
  have hpow_le := pow_div_le_choose_div_choose hdpos hdn hℓd
  have hn_pos : 0 < n := by omega
  have hnd_pos : (0 : ℝ) < (n : ℝ) / (d : ℝ) :=
    div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hdpos)
  have hlog_pow :
      (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤
        Real.logb 2 ((n.choose ℓ : ℝ) / (d.choose ℓ : ℝ)) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (pow_pos hnd_pos ℓ) hpow_le
  have hlog_ge_two : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (d : ℝ)) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hdpos)]
      exact_mod_cast hd4
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ = Real.logb 2 4 := by norm_num
      _ ≤ Real.logb 2 ((n : ℝ) / (d : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) h4
  have hℓlog_ge_two : (2 : ℝ) ≤ (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓpos
    nlinarith
  have hpG_nonneg : 0 ≤ pG := ENNReal.toReal_nonneg
  have hmul_le :
      (2 / 3 : ℝ) * ((ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ))) ≤
        pG * Real.logb 2 ((n.choose ℓ : ℝ) / (d.choose ℓ : ℝ)) := by
    calc (2 / 3 : ℝ) * ((ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)))
        ≤ pG * ((ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hsucc (by linarith)
      _ ≤ pG * Real.logb 2 ((n.choose ℓ : ℝ) / (d.choose ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow hpG_nonneg
  rw [hlog_sub] at hdiff
  linarith

/-- **Lemma 4 (`lem:one-scale`)**: if `ℓ ≤ d ≤ n / 4` and from a transcript `Z` one can compute an
`ℓ`-set `L = L(Z)` with `Pr[L ⊆ I] ≥ 2 / 3`, then `H(I) - H(I | Z) ≥ (1 / 6) ℓ log₂(n / d)`. -/
theorem lemma_one_scale {τ : Type*} [Finite τ] {n d ℓ : ℕ}
    (hℓd : ℓ ≤ d) (hd4 : 4 * d ≤ n) (joint : PMF (τ × Finset (Fin n)))
    (hI : joint.map Prod.snd = uniformSubset n d (by omega))
    (L : τ → Finset (Fin n)) (hLcard : ∀ z, (L z).card = ℓ)
    (hsucc : (2 / 3 : ℝ) ≤ (joint.toOuterMeasure {p | L p.1 ⊆ p.2}).toReal) :
    (1 / 6 : ℝ) * (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤
      entropy (joint.map Prod.snd) - conditionalEntropy joint := by
  refine lemma_one_scale_of_card_and_subset hℓd hd4 joint hI L ?_
  have heq : {p : τ × Finset (Fin n) | (L p.1).card = ℓ ∧ L p.1 ⊆ p.2} =
      {p : τ × Finset (Fin n) | L p.1 ⊆ p.2} := by
    ext p
    simp [hLcard p.1]
  rwa [heq]

end Papers.arxiv_2608_11858
