module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.MutualInformation.DataProcessing
public import PaperLib.InformationTheory.Entropy.AverageMinEntropy
public import Papers.arxiv_2603_25914.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Preliminaries and Combinatorial Impossibility (Section 2 & Appendix A)

Formalizes every information-theoretic preliminary from Section 2 and the omitted proofs from
Appendix A (`main.tex` lines 615–801 and 1299–1411) of `arXiv:2603.25914`:

* `fact_conditioning_decreases_entropy` (`fact:conditioningentropy`)
* `fact_kl_mutual_info` (`fact:KL_Mutual`) and `condMutualInfo_eq_sum_mutualInfo`
* `fact_pinsker_l1` (`fact:pinsker`) and `l1_dist_le_two_sqrt_klDivBits`
* `fact_chain_rule`, `fact_chain_rule_one`, `fact_chain_rule_two` (`fact:chainrule`,
  `fact:chainrule1`, `fact:chainrule2`)
* `fact_chernoff` (`fact:chernoff`)
* `fact_renyi` (`fact:renyi`)
* `lemma_dors` (`lem:dors`)
* `claim_conditioning_infty` (`cl:conditioning_infty`)
* `claim_lowL2` (`cl:lowL2`, Claim 2.12 of Ko 2025)
* `claim_lindsey_hadamard` (`cl:hadamard`, Lindsey's Lemma)
* `prop_l2_min_entropy` (`prop:l-2-min`)
* `lemma_combinatorial_impossibility` (`lem:comb`, Lemma 3.10 of Ko 2025)
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal

/-! ### Section 2.1: Entropy, KL-Divergence, Pinsker, Mutual Information, and Chernoff -/

/-- **Fact 2.2 (`fact:conditioningentropy`)**: Conditioning decreases Shannon entropy. -/
theorem fact_conditioning_decreases_entropy {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (β × α)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) :=
  conditionalEntropy_le_entropy_map_snd joint

/-- Mutual information equals KL divergence (in bits) between the joint distribution and the
product of its marginals. -/
theorem mutualInfo_eq_klDivBits_prod {α β : Type*} [Fintype α] [Fintype β]
    (joint : PMF (α × β)) :
    mutualInfo joint =
      klDivBits joint
        ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have h1 := entropy_map_fst_add_entropy_map_snd_sub_entropy joint
  have hmi : mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
    have hm := mutualInfo_map joint Prod.fst Prod.snd
    have hid : (joint.map fun x => (x.1, x.2)) = joint := PMF.map_id joint
    rwa [hid] at hm
  rw [hmi, h1, ← toMeasure_bind_pair,
    toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint),
    klDivBits_eq_sum_div_log_two]

/-- Mutual information equals expected KL divergence of the conditional distribution from the
marginal: `I(A; B) = 𝔼_{b ~ B}[D_2(A|_{B=b} ‖ A)]`. -/
theorem mutualInfo_eq_sum_klDivBits {Ω α β : Type*} [Fintype α] [Fintype β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo (ν.map fun ω => (A ω, B ω)) =
      ∑ b : β, ((ν.map B) b).toReal *
        klDivBits (conditionalSnd (ν.map fun ω => (B ω, A ω)) b) (ν.map A) := by
  classical
  set J := ν.map fun ω => (B ω, A ω)
  have hswap : mutualInfo (ν.map fun ω => (A ω, B ω)) = mutualInfo J := by
    rw [← mutualInfo_map_swap J, PMF.map_comp]
    rfl
  rw [hswap, mutualInfo_eq_klDivBits_prod]
  have hfst : J.map Prod.fst = ν.map B := by rw [PMF.map_comp]; rfl
  have hsnd : J.map Prod.snd = ν.map A := by rw [PMF.map_comp]; rfl
  rw [hfst, hsnd, klDivBits_eq_sum_div_log_two, Fintype.sum_prod_type]
  simp_rw [klDivBits_eq_sum_div_log_two, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : (ν.map B) b = 0
  · have hJ0 : J (b, a) = 0 := by
      have hle := apply_le_map_fst J b a
      rw [hfst, hb] at hle
      exact le_antisymm hle bot_le
    simp [hb, hJ0]
  · have hmul : (J (b, a)).toReal = ((ν.map B) b).toReal * (conditionalSnd J b a).toReal := by
      rw [← ENNReal.toReal_mul, ← hfst, marginal_mul_conditionalSnd]
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, hmul]
    by_cases hc : (conditionalSnd J b a).toReal = 0
    · simp [hc]
    · have hb_pos : ((ν.map B) b).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hb, PMF.apply_ne_top _ _⟩
      rw [show ((ν.map B) b).toReal * (conditionalSnd J b a).toReal /
            (((ν.map B) b).toReal * ((ν.map A) a).toReal) =
          (conditionalSnd J b a).toReal / ((ν.map A) a).toReal by
        field_simp]
      ring

/-- Conditional mutual information equals the average of unconditional mutual informations
conditioned on `C = c`: `I(A; B | C) = 𝔼_{c ~ C}[I(A; B | C = c)]`. -/
theorem condMutualInfo_eq_sum_mutualInfo {Ω γ α β : Type*}
    [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map
          fun ω => (A ω, B ω)) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [condMutualInfo_map]
  have h1 := entropy_map_prodMk_eq_add_sum ν C A
  have h2 := entropy_map_prodMk_eq_add_sum ν C B
  have h3 := entropy_map_prodMk_eq_add_sum ν C (fun ω => (A ω, B ω))
  simp_rw [mutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Match the `map` compositions inside `h1`, `h2`, `h3`.
  have hm1 : ∀ c, ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (A ω, B ω)).map
      Prod.fst = (conditionalSnd (ν.map fun ω => (C ω, ω)) c).map A := fun _ => by
    rw [PMF.map_comp]; rfl
  have hm2 : ∀ c, ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (A ω, B ω)).map
      Prod.snd = (conditionalSnd (ν.map fun ω => (C ω, ω)) c).map B := fun _ => by
    rw [PMF.map_comp]; rfl
  linarith

/-- **Fact 2.5 (`fact:KL_Mutual`)**: Conditional mutual information as expected KL divergence:
`I(A; B | C) = 𝔼_{b, c ~ (B, C)}[D_2(A|_{B=b, C=c} ‖ A|_{C=c})]`. -/
theorem fact_kl_mutual_info {Ω γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        ∑ b : β, (((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map B) b).toReal *
          klDivBits
            (conditionalSnd ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map
              fun ω => (B ω, A ω)) b)
            ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map A) := by
  rw [condMutualInfo_eq_sum_mutualInfo]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mutualInfo_eq_sum_klDivBits]

/-- **Fact 2.6 (`fact:pinsker`)**: Pinsker's inequality in `ℓ₁` / total-variation form (with KL
divergence in bits): `‖P - Q‖_TV = (1/2) ‖P - Q‖_1 ≤ √(D_2(P ‖ Q) / (2 log₂ e))`. -/
theorem fact_pinsker_l1 {α : Type*} [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    (1 / 2 : ℝ) * ∑ a : α, |(p a).toReal - (q a).toReal| ≤
      Real.sqrt (klDivBits p q / (2 * Real.logb 2 (Real.exp 1))) := by
  let _ : MeasurableSpace α := ⊤
  have hp := dist_le_sqrt_toReal_klDiv_div_two h
  rw [dist_eq, toReal_klDiv_toMeasure h] at hp
  have hlog2 : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  have heq : (∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 =
      klDivBits p q / (2 * Real.logb 2 (Real.exp 1)) := by
    rw [klDivBits_eq_sum_div_log_two, hlog2]
    have hpos : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  rw [heq] at hp
  linarith

/-- Convenient corollary of Pinsker's inequality: `‖P - Q‖_1 ≤ 2 √(D_2(P ‖ Q))`. -/
theorem l1_dist_le_two_sqrt_klDivBits {α : Type*} [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    ∑ a : α, |(p a).toReal - (q a).toReal| ≤ 2 * Real.sqrt (klDivBits p q) := by
  have hp := fact_pinsker_l1 h
  have hlog2 : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  have hden : 1 ≤ 2 * Real.logb 2 (Real.exp 1) := by
    rw [hlog2]
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln2_lt : Real.log 2 < 2 := by
      have := Real.log_two_lt_d9
      linarith
    rw [show 2 * (1 / Real.log 2) = 2 / Real.log 2 by ring]
    exact (one_le_div hln2_pos).mpr hln2_lt.le
  have hkl_nonneg : 0 ≤ klDivBits p q := klDivBits_nonneg h
  have hdiv_le : klDivBits p q / (2 * Real.logb 2 (Real.exp 1)) ≤ klDivBits p q :=
    div_le_self hkl_nonneg hden
  have hsq := Real.sqrt_le_sqrt hdiv_le
  linarith

/-- **Fact 2.7 (`fact:chainrule`)**: Chain rule for conditional mutual information:
`I((A, D); B | C) = I(D; B | C) + I(A; B | C, D)`. -/
theorem fact_chain_rule {Ω γ δ α β : Type*} [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, (D ω, A ω), B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, D ω, B ω)) +
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) :=
  condMutualInfo_map_prodMk_left_eq_add ν C D A B

/-- **Fact 2.8 (`fact:chainrule1`)**: If `I(B; D | C) = 0`, then `I(A; B | C) ≤ I(A; B | C, D)`. -/
theorem fact_chain_rule_one {Ω γ δ α β : Type*} [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (A : Ω → α) (B : Ω → β)
    (h0 : condMutualInfo (ν.map fun ω => (C ω, B ω, D ω)) = 0) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) := by
  have hchain := condMutualInfo_map_prodMk_left_eq_add ν C D A B
  have hchain2 := condMutualInfo_map_prodMk_left_eq_add ν C A D B
  have hswap : condMutualInfo (ν.map fun ω => (C ω, (D ω, A ω), B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, (A ω, D ω), B ω)) := by
    rw [condMutualInfo_map, condMutualInfo_map,
      entropy_map_eq_of_comp ν (F := fun ω => (C ω, (A ω, D ω)))
        (G := fun ω => (C ω, (D ω, A ω))) (e := Prod.map id Prod.swap)
        (Function.injective_id.prodMap Prod.swap_injective) (fun _ _ => rfl),
      entropy_map_eq_of_comp ν (F := fun ω => (C ω, (A ω, D ω), B ω))
        (G := fun ω => (C ω, (D ω, A ω), B ω)) (e := Prod.map id (Prod.map Prod.swap id))
        (Function.injective_id.prodMap (Prod.swap_injective.prodMap Function.injective_id))
        (fun _ _ => rfl)]
  have hDB : condMutualInfo (ν.map fun ω => (C ω, D ω, B ω)) = 0 := by
    rwa [condMutualInfo_map_swap]
  have hnonneg := condMutualInfo_nonneg (ν.map fun ω => ((C ω, A ω), D ω, B ω))
  linarith

/-- **Fact 2.9 (`fact:chainrule2`)**: If `I(B; D | A, C) = 0`, then
`I(A; B | C, D) ≤ I(A; B | C)`. -/
theorem fact_chain_rule_two {Ω γ δ α β : Type*} [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (A : Ω → α) (B : Ω → β)
    (h0 : condMutualInfo (ν.map fun ω => ((C ω, A ω), D ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) :=
  condMutualInfo_map_pair_fst_le_of_eq_zero ν C D A B h0

/-- **Fact 2.10 (`fact:chernoff`)**: KL-form Chernoff bound for `n` i.i.d. `Ber(p)` variables. -/
theorem fact_chernoff {n : ℕ} {p ε : ℝ} (hp0 : 0 < p) (hε0 : 0 < ε) (hpε : p + ε < 1) :
    ((pi fun _ : Fin n => bernoulliPMF p hp0.le (by linarith)).toOuterMeasure
      {x : Fin n → Bool | (p + ε) * n ≤ (Finset.univ.filter fun i => x i = true).card}).toReal ≤
      Real.exp (-(n : ℝ) * bernoulliKL (p + ε) p) :=
  bernoulli_chernoff_kl_le hp0 hε0 hpε

/-! ### Section 2.2: Rényi Entropy, Average Min-Entropy, and Claim 2.16 -/

/-- **Fact 2.12 (`fact:renyi`)**: `H_∞(A) ≤ H₂(A) ≤ H(A)`. -/
theorem fact_renyi {α : Type*} [Finite α] (p : PMF α) :
    minEntropy p ≤ renyiTwoEntropy p ∧ renyiTwoEntropy p ≤ entropy p :=
  ⟨minEntropy_le_renyiTwoEntropy p, renyiTwoEntropy_le_entropy p⟩

/-- **Lemma 2.14 (`lem:dors`, Lemma 2.2 of DORS 2008)**:
`H̃_∞(A | B, C) ≥ H̃_∞(A, B | C) - log₂ |B| ≥ H̃_∞(A | C) - log₂ |B|`. -/
theorem lemma_dors {α β γ : Type*} [Fintype β] [Finite γ] [Finite α]
    (joint : PMF ((β × γ) × α)) :
    avgMinEntropy (joint.map (fun t => (t.1.2, t.2))) - Real.logb 2 (Fintype.card β) ≤
      avgMinEntropy (joint.map (fun t => (t.1.2, (t.1.1, t.2)))) -
        Real.logb 2 (Fintype.card β) ∧
    avgMinEntropy (joint.map (fun t => (t.1.2, (t.1.1, t.2)))) - Real.logb 2 (Fintype.card β) ≤
      avgMinEntropy joint := by
  refine ⟨?_, avgMinEntropy_dors_ge joint⟩
  have h := avgMinEntropy_fst_le_pair (joint.map fun t => (t.1.2, t.1.1, t.2))
  simp only [PMF.map_comp, Function.comp_def] at h
  linarith

/-- **Claim 2.15 (`cl:conditioning_infty`)**: `H̃_∞(A | B, C) ≤ H̃_∞(A | B)`. -/
theorem claim_conditioning_infty {α β γ : Type*} [Finite β] [Finite γ] [Finite α]
    (joint : PMF ((β × γ) × α)) :
    avgMinEntropy joint ≤ avgMinEntropy (joint.map (fun t => (t.1.1, t.2))) :=
  avgMinEntropy_conditioning_le joint

/-- **Claim 2.16 (`cl:lowL2`, Claim 2.12 of Ko 2025)**:
If `D_2(D ‖ U) ≤ t` with `t > 1` where `U` is uniform on a nonempty subset `S ⊆ {0,1}^n`, then
for every `α' > 2` there exists an event `E` with `D(E) ≥ 1 - 1/α'` and
`H_∞(D|_E) ≥ log₂ |S| - 2 α' t`. -/
theorem claim_lowL2 {n : ℕ} (D : PMF (BitString n)) (S : Finset (BitString n)) (hS : S.Nonempty)
    {t α' : ℝ} (ht : 1 < t) (hα : 2 < α')
    (hsupp : D.support ⊆ (uniformOfFinset S hS).support)
    (hkl : klDivBits D (uniformOfFinset S hS) ≤ t) :
    ∃ E : Set (BitString n), ∃ hE : ∃ x ∈ E, x ∈ D.support,
      1 - 1 / α' ≤ (D.toOuterMeasure E).toReal ∧
      Real.logb 2 S.card - 2 * α' * t ≤ minEntropy (D.filter E hE) := by
  obtain ⟨E, hE, hprob, hmin⟩ :=
    exists_event_minEntropy_of_klDivBits_le D (uniformOfFinset S hS) ht hα hsupp hkl
  rw [minEntropy_uniformOfFinset S hS] at hmin
  exact ⟨E, hE, hprob, hmin⟩

/-! ### Appendix A: Lindsey's Lemma, `ℓ₂` Min-Entropy Bound, and Combinatorial Impossibility -/

/-- **Claim A.1 (`cl:hadamard`, Lindsey's Lemma)**:
For distributions `μ, ν` on `{0, 1}^n`,
`|μᵀ H ν| ≤ ‖μ‖₂ ‖ν‖₂ · 2^(n/2)` where `H_{s,x} = (-1)^{⟨s, x⟩}`. -/
theorem claim_lindsey_hadamard {n : ℕ} (μ ν : PMF (BitString n)) :
    |∑ s : BitString n, ∑ x : BitString n,
        (μ s).toReal * (ν x).toReal * innerProductSign s x| ≤
      Real.sqrt (collisionProbability μ) * Real.sqrt (collisionProbability ν) *
        (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have h := BitString.sq_sum_mul_signVal_dotProduct_le
    (fun s : BitString n => (μ s).toReal) (fun x : BitString n => (ν x).toReal)
  rw [Fintype.card_fin, ← collisionProbability_eq_sum μ, ← collisionProbability_eq_sum ν] at h
  have hcolμ : 0 ≤ collisionProbability μ := collisionProbability_nonneg μ
  have hcolν : 0 ≤ collisionProbability ν := collisionProbability_nonneg ν
  have hpow : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    simp
  have hrhs_sq : (Real.sqrt (collisionProbability μ) * Real.sqrt (collisionProbability ν) *
      (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 =
      (2 : ℝ) ^ n * collisionProbability μ * collisionProbability ν := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hcolμ, Real.sq_sqrt hcolν, hpow]
    ring
  rw [← sq_abs] at h
  rw [← hrhs_sq] at h
  exact le_of_sq_le_sq h (by positivity)

/-- **Proposition A.2 (`prop:l-2-min`)**:
`𝔼_{b ~ B}[∑_a Pr[A = a | B = b]²] ≤ 2^(-H̃_∞(A | B))`. -/
theorem prop_l2_min_entropy {α β : Type*} [Fintype β] (joint : PMF (β × α)) :
    ∑ b : β, ((joint.map Prod.fst) b).toReal * collisionProbability (conditionalSnd joint b) ≤
      (2 : ℝ) ^ (-avgMinEntropy joint) :=
  expected_collisionProbability_le_rpow_neg_avgMinEntropy joint

/-- **Lemma 3.9 (`lem:comb`, Lemma 3.10 of Ko 2025)**:
Combinatorial impossibility for the Inner Product over `𝔽₂`. If a joint distribution of
`(A, Y, X)` over `A × {0,1}^n × {0,1}^n` satisfies
* `H̃_∞(Y | A) + H̃_∞(X | A) ≥ n + 2 γ`, and
* `I(Y; X | A) ≤ 2^(-2 γ)`,
then for any `±1`-valued function `z_out` of `A`,
`𝔼_A [|𝔼_{(Y, X) | A} [χ_Y(X) · z_out(A)]|] ≤ 3 · 2^(-γ) < 2^(-γ + 2)`. -/
theorem lemma_combinatorial_impossibility {n : ℕ} {A : Type*} [Fintype A]
    (ν : PMF (A × BitString n × BitString n)) (zOut : A → Bool) {γ : ℝ}
    (hmin : (n : ℝ) + 2 * γ ≤
      avgMinEntropy (ν.map fun t => (t.1, t.2.1)) +
        avgMinEntropy (ν.map fun t => (t.1, t.2.2)))
    (hmi : condMutualInfo ν ≤ (2 : ℝ) ^ (-2 * γ)) :
    ∑ a : A, ((ν.map Prod.fst) a).toReal *
      |∑ yx : BitString n × BitString n,
        (conditionalSnd ν a yx).toReal * (innerProductSign yx.1 yx.2 * signVal (zOut a))| ≤
      3 * (2 : ℝ) ^ (-γ) := by
  classical
  -- Step 1: Strip `signVal (zOut a)` (which has absolute value 1) and split into
  -- product-distribution term (Hadamard / Lindsey) plus `ℓ₁` correlation term (Pinsker).
  have hstrip : ∀ a : A,
      |∑ yx : BitString n × BitString n,
        (conditionalSnd ν a yx).toReal * (innerProductSign yx.1 yx.2 * signVal (zOut a))| =
      |∑ yx : BitString n × BitString n,
        (conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2| := by
    intro a
    have hmul : ∑ yx : BitString n × BitString n,
        (conditionalSnd ν a yx).toReal * (innerProductSign yx.1 yx.2 * signVal (zOut a)) =
        signVal (zOut a) * ∑ yx : BitString n × BitString n,
          (conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yx _ => by ring
    rw [hmul, abs_mul, abs_signVal, one_mul]
  simp_rw [hstrip]
  -- Define product conditional distributions `prod_a = (Y|_a) × (X|_a)`.
  let prodDist : A → PMF (BitString n × BitString n) := fun a =>
    ((conditionalSnd ν a).map Prod.fst).bind fun y =>
      ((conditionalSnd ν a).map Prod.snd).map (y, ·)
  have hsplit : ∀ a : A,
      |∑ yx : BitString n × BitString n,
        (conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2| ≤
      |∑ y : BitString n, ∑ x : BitString n,
        (((conditionalSnd ν a).map Prod.fst) y).toReal *
          (((conditionalSnd ν a).map Prod.snd) x).toReal * innerProductSign y x| +
      ∑ yx : BitString n × BitString n,
        |(conditionalSnd ν a yx).toReal - (prodDist a yx).toReal| := by
    intro a
    have hprod_eq : ∑ yx : BitString n × BitString n,
        (prodDist a yx).toReal * innerProductSign yx.1 yx.2 =
        ∑ y : BitString n, ∑ x : BitString n,
          (((conditionalSnd ν a).map Prod.fst) y).toReal *
            (((conditionalSnd ν a).map Prod.snd) x).toReal * innerProductSign y x := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [bind_map_prodMk_apply, ENNReal.toReal_mul]
    rw [← hprod_eq]
    have hdiff : |(∑ yx, (conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2) -
        (∑ yx, (prodDist a yx).toReal * innerProductSign yx.1 yx.2)| ≤
        ∑ yx, |(conditionalSnd ν a yx).toReal - (prodDist a yx).toReal| := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ yx, ((conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2 -
              (prodDist a yx).toReal * innerProductSign yx.1 yx.2)|
          ≤ ∑ yx, |(conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2 -
              (prodDist a yx).toReal * innerProductSign yx.1 yx.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ yx, |(conditionalSnd ν a yx).toReal - (prodDist a yx).toReal| := by
            refine Finset.sum_congr rfl fun yx _ => ?_
            rw [← sub_mul, abs_mul, abs_signVal, mul_one]
    linarith [abs_sub_abs_le_abs_sub
      (∑ yx, (conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2)
      (∑ yx, (prodDist a yx).toReal * innerProductSign yx.1 yx.2)]
  -- Step 2: Bound the Hadamard term via Lindsey's Lemma + Cauchy-Schwarz + Prop A.2.
  set hadTerm : ℝ := ∑ a : A, ((ν.map Prod.fst) a).toReal *
    |∑ y : BitString n, ∑ x : BitString n,
      (((conditionalSnd ν a).map Prod.fst) y).toReal *
        (((conditionalSnd ν a).map Prod.snd) x).toReal * innerProductSign y x|
  have hite_mul : ∀ {P : Prop} [Decidable P] (u v : ℝ≥0∞),
      (if P then u * v else 0) = (if P then u else 0) * v := by
    intro P _ u v; split_ifs <;> simp
  have hcondY : ∀ a : A, conditionalSnd (ν.map fun t => (t.1, t.2.1)) a =
      (conditionalSnd ν a).map Prod.fst := by
    intro a
    have hfst_eq : (ν.map fun t => (t.1, t.2.1)).map Prod.fst = ν.map Prod.fst := by
      rw [PMF.map_comp]; rfl
    by_cases ha : a ∈ (ν.map Prod.fst).support
    · have ha' : a ∈ ((ν.map fun t => (t.1, t.2.1)).map Prod.fst).support := by
        rwa [hfst_eq]
      ext y
      rw [conditionalSnd_apply _ _ ha', hfst_eq]
      have hpull : ((conditionalSnd ν a).map Prod.fst) y =
          (∑' p : BitString n × BitString n, if y = p.1 then ν (a, p) else 0) /
            (ν.map Prod.fst) a := by
        rw [PMF.map_apply]
        simp_rw [conditionalSnd_apply ν a ha, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun p => by split_ifs <;> simp
      rw [hpull]
      conv_lhs => arg 1; rw [PMF.map_apply]
      congr 1
      rw [tsum_prod', tsum_eq_single a]
      · exact tsum_congr fun p => by simp
      · intro a' ha'
        exact tsum_eq_zero_iff.mpr fun p => by simp [Ne.symm ha']
    · have h1 : a ∉ ((ν.map fun t => (t.1, t.2.1)).bind fun pair => PMF.pure pair.1).support := by
        change a ∉ ((ν.map fun t => (t.1, t.2.1)).map Prod.fst).support
        rwa [hfst_eq]
      have h2 : a ∉ (ν.bind fun pair => PMF.pure pair.1).support := ha
      simp only [conditionalSnd, h1, h2, ↓reduceDIte, PMF.map_comp]
      rfl
  have hcondX : ∀ a : A, conditionalSnd (ν.map fun t => (t.1, t.2.2)) a =
      (conditionalSnd ν a).map Prod.snd := by
    intro a
    have hfst_eq : (ν.map fun t => (t.1, t.2.2)).map Prod.fst = ν.map Prod.fst := by
      rw [PMF.map_comp]; rfl
    by_cases ha : a ∈ (ν.map Prod.fst).support
    · have ha' : a ∈ ((ν.map fun t => (t.1, t.2.2)).map Prod.fst).support := by
        rwa [hfst_eq]
      ext x
      rw [conditionalSnd_apply _ _ ha', hfst_eq]
      have hpull : ((conditionalSnd ν a).map Prod.snd) x =
          (∑' p : BitString n × BitString n, if x = p.2 then ν (a, p) else 0) /
            (ν.map Prod.fst) a := by
        rw [PMF.map_apply]
        simp_rw [conditionalSnd_apply ν a ha, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun p => by split_ifs <;> simp
      rw [hpull]
      conv_lhs => arg 1; rw [PMF.map_apply]
      congr 1
      rw [tsum_prod', tsum_eq_single a]
      · exact tsum_congr fun p => by simp
      · intro a' ha'
        exact tsum_eq_zero_iff.mpr fun p => by simp [Ne.symm ha']
    · have h1 : a ∉ ((ν.map fun t => (t.1, t.2.2)).bind fun pair => PMF.pure pair.1).support := by
        change a ∉ ((ν.map fun t => (t.1, t.2.2)).map Prod.fst).support
        rwa [hfst_eq]
      have h2 : a ∉ (ν.bind fun pair => PMF.pure pair.1).support := ha
      simp only [conditionalSnd, h1, h2, ↓reduceDIte, PMF.map_comp]
      rfl
  have hhad_bound : hadTerm ≤ (2 : ℝ) ^ (-γ) := by
    have h1 : hadTerm ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
        ∑ a : A, (((ν.map Prod.fst) a).toReal *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.fst))) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.snd)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hL := claim_lindsey_hadamard
        ((conditionalSnd ν a).map Prod.fst) ((conditionalSnd ν a).map Prod.snd)
      have hmul := mul_le_mul_of_nonneg_left hL (ENNReal.toReal_nonneg (a := (ν.map Prod.fst) a))
      linarith
    have hcs : (∑ a : A, (Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.fst))) *
          (Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.snd)))) ^ 2 ≤
        (∑ a : A, ((ν.map Prod.fst) a).toReal *
          collisionProbability ((conditionalSnd ν a).map Prod.fst)) *
        (∑ a : A, ((ν.map Prod.fst) a).toReal *
          collisionProbability ((conditionalSnd ν a).map Prod.snd)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a : A => Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.fst)))
        (fun a : A => Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.snd)))
      refine h.trans_eq ?_
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;>
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
          Real.sq_sqrt (collisionProbability_nonneg _)]
    have hrewrite_cs : ∑ a : A, (((ν.map Prod.fst) a).toReal *
        Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.fst))) *
        Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.snd)) =
        ∑ a : A, (Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.fst))) *
          (Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.snd))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (((ν.map Prod.fst) a).toReal) = ((ν.map Prod.fst) a).toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      conv_lhs => rw [← hsq]
      ring
    have hY := prop_l2_min_entropy (ν.map fun t => (t.1, t.2.1))
    have hX := prop_l2_min_entropy (ν.map fun t => (t.1, t.2.2))
    have hfstY : (ν.map fun t => (t.1, t.2.1)).map Prod.fst = ν.map Prod.fst := by
      rw [PMF.map_comp]; rfl
    have hfstX : (ν.map fun t => (t.1, t.2.2)).map Prod.fst = ν.map Prod.fst := by
      rw [PMF.map_comp]; rfl
    simp_rw [hfstY, hcondY] at hY
    simp_rw [hfstX, hcondX] at hX
    have hprod_le : (∑ a : A, ((ν.map Prod.fst) a).toReal *
          collisionProbability ((conditionalSnd ν a).map Prod.fst)) *
        (∑ a : A, ((ν.map Prod.fst) a).toReal *
          collisionProbability ((conditionalSnd ν a).map Prod.snd)) ≤
        (2 : ℝ) ^ (-((n : ℝ) + 2 * γ)) := by
      calc _ ≤ (2 : ℝ) ^ (-avgMinEntropy (ν.map fun t => (t.1, t.2.1))) *
              (2 : ℝ) ^ (-avgMinEntropy (ν.map fun t => (t.1, t.2.2))) :=
            mul_le_mul hY hX
              (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                (collisionProbability_nonneg _))
              (by positivity)
        _ = (2 : ℝ) ^ (-(avgMinEntropy (ν.map fun t => (t.1, t.2.1)) +
              avgMinEntropy (ν.map fun t => (t.1, t.2.2)))) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) + 2 * γ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hmin)
    have hcs_sqrt : ∑ a : A, (((ν.map Prod.fst) a).toReal *
        Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.fst))) *
        Real.sqrt (collisionProbability ((conditionalSnd ν a).map Prod.snd)) ≤
        (2 : ℝ) ^ (-((n : ℝ) / 2) - γ) := by
      rw [hrewrite_cs]
      have hsq_le := hcs.trans hprod_le
      have hrhs_eq : ((2 : ℝ) ^ (-((n : ℝ) / 2) - γ)) ^ 2 = (2 : ℝ) ^ (-((n : ℝ) + 2 * γ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [← hrhs_eq] at hsq_le
      exact le_of_sq_le_sq hsq_le (by positivity)
    calc hadTerm
        ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-((n : ℝ) / 2) - γ) :=
          h1.trans (mul_le_mul_of_nonneg_left hcs_sqrt (by positivity))
      _ = (2 : ℝ) ^ (-γ) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
  -- Step 3: Bound the `ℓ₁` correlation term via Pinsker + Jensen + `I(Y; X | A) ≤ 2^(-2 γ)`.
  set l1Term : ℝ := ∑ a : A, ((ν.map Prod.fst) a).toReal *
    ∑ yx : BitString n × BitString n,
      |(conditionalSnd ν a yx).toReal - (prodDist a yx).toReal|
  have hl1_bound : l1Term ≤ 2 * (2 : ℝ) ^ (-γ) := by
    have hpt : ∀ a : A,
        ∑ yx : BitString n × BitString n,
          |(conditionalSnd ν a yx).toReal - (prodDist a yx).toReal| ≤
          2 * Real.sqrt (mutualInfo (conditionalSnd ν a)) := by
      intro a
      rw [mutualInfo_eq_klDivBits_prod]
      exact l1_dist_le_two_sqrt_klDivBits (support_subset_bind_map_prodMk _)
    have h1 : l1Term ≤ 2 * ∑ a : A, ((ν.map Prod.fst) a).toReal *
        Real.sqrt (mutualInfo (conditionalSnd ν a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hpt a)
        (ENNReal.toReal_nonneg (a := (ν.map Prod.fst) a))
      linarith
    have hjensen : (∑ a : A, ((ν.map Prod.fst) a).toReal *
        Real.sqrt (mutualInfo (conditionalSnd ν a))) ^ 2 ≤
        ∑ a : A, ((ν.map Prod.fst) a).toReal * mutualInfo (conditionalSnd ν a) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a : A => Real.sqrt (((ν.map Prod.fst) a).toReal))
        (fun a : A => Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (mutualInfo (conditionalSnd ν a)))
      have hlhs : ∑ a : A, Real.sqrt (((ν.map Prod.fst) a).toReal) *
          (Real.sqrt (((ν.map Prod.fst) a).toReal) *
            Real.sqrt (mutualInfo (conditionalSnd ν a))) =
          ∑ a : A, ((ν.map Prod.fst) a).toReal *
            Real.sqrt (mutualInfo (conditionalSnd ν a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hrhs1 : ∑ a : A, Real.sqrt (((ν.map Prod.fst) a).toReal) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        exact sum_toReal _
      have hrhs2 : ∑ a : A, (Real.sqrt (((ν.map Prod.fst) a).toReal) *
          Real.sqrt (mutualInfo (conditionalSnd ν a))) ^ 2 =
          ∑ a : A, ((ν.map Prod.fst) a).toReal * mutualInfo (conditionalSnd ν a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
          Real.sq_sqrt (mutualInfo_nonneg _)]
      rw [hlhs, hrhs1, one_mul, hrhs2] at h
      exact h
    have hmi_eq : ∑ a : A, ((ν.map Prod.fst) a).toReal * mutualInfo (conditionalSnd ν a) =
        condMutualInfo ν := by
      have hc := condMutualInfo_eq_sum_mutualInfo ν Prod.fst (fun t => t.2.1) (fun t => t.2.2)
      have hmap : (ν.map fun ω => (ω.1, ω.2.1, ω.2.2)) = ν := PMF.map_id ν
      rw [hmap] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hcond_id : (conditionalSnd (ν.map fun ω => (ω.1, ω)) a).map
          (fun ω => (ω.2.1, ω.2.2)) = conditionalSnd ν a := by
        by_cases ha : a ∈ (ν.map Prod.fst).support
        · have ha' : a ∈ ((ν.map fun ω => (ω.1, ω)).map Prod.fst).support := by
            simpa [PMF.map_comp] using ha
          ext ⟨y, x⟩
          rw [PMF.map_apply, conditionalSnd_apply ν a ha]
          simp_rw [conditionalSnd_apply _ _ ha', map_fst_map_prodMk, div_eq_mul_inv, hite_mul]
          rw [ENNReal.tsum_mul_right]
          congr 1
          rw [tsum_eq_single (a, y, x)]
          · simp only [↓reduceIte, PMF.map_apply]
            rw [tsum_eq_single (a, y, x)]
            · simp
            · intro t ht
              split_ifs with h
              · exact absurd (Prod.mk.inj h).2.symm ht
              · rfl
          · intro t ht
            refine ite_eq_right_iff.mpr fun h => ?_
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun t' => ?_
            split_ifs with h'
            · exfalso
              have h1 : t'.1 = a := (Prod.mk.inj h').1.symm
              have h2 : t' = t := (Prod.mk.inj h').2.symm
              have h3 : t.2.1 = y := (Prod.mk.inj h).1.symm
              have h4 : t.2.2 = x := (Prod.mk.inj h).2.symm
              exact ht (Prod.ext (h2 ▸ h1) (Prod.ext h3 h4))
            · rfl
        · have hfst : (ν.map fun ω => (ω.1, ω)).map Prod.fst = ν.map Prod.fst := by
            rw [PMF.map_comp]; rfl
          have h1 : a ∉ ((ν.map fun ω => (ω.1, ω)).bind fun pair => PMF.pure pair.1).support := by
            change a ∉ ((ν.map fun ω => (ω.1, ω)).map Prod.fst).support
            rwa [hfst]
          have h2 : a ∉ (ν.bind fun pair => PMF.pure pair.1).support := ha
          simp only [conditionalSnd, h1, h2, ↓reduceDIte, PMF.map_comp]
          rfl
      rw [hcond_id]
    have hsqrt_le : ∑ a : A, ((ν.map Prod.fst) a).toReal *
        Real.sqrt (mutualInfo (conditionalSnd ν a)) ≤ (2 : ℝ) ^ (-γ) := by
      have hsq := hjensen.trans (hmi_eq.le.trans hmi)
      have hrhs_eq : ((2 : ℝ) ^ (-γ)) ^ 2 = (2 : ℝ) ^ (-2 * γ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [← hrhs_eq] at hsq
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  -- Step 4: Combine the Hadamard and `ℓ₁` bounds.
  have hcomb : ∑ a : A, ((ν.map Prod.fst) a).toReal *
      |∑ yx : BitString n × BitString n,
        (conditionalSnd ν a yx).toReal * innerProductSign yx.1 yx.2| ≤ hadTerm + l1Term := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hsplit a) ENNReal.toReal_nonneg
  linarith

end Papers.arxiv_2603_25914
