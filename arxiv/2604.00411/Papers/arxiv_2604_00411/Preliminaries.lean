module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for DPF-Based Error-Detecting Private Information Retrieval

This module formalizes the foundational cryptographic and information-theoretic definitions
from Section 2 of Ke, Zhang, Wang, and Wang (`arXiv:2604.00411v1`):

1. **Point functions** `pointFunction n α β : Fin n → G` taking value `β` at `α` and `0` elsewhere.
2. **Information-theoretic Distributed Point Functions (itDPF)** `ItDPFScheme`: key generation
   `gen`, deterministic per-server evaluation `eval`, correctness, perfect `t`-privacy,
   negligible-distance statistical `t`-privacy, and the implication from perfect to statistical
   `t`-privacy.
3. **Information-theoretic Error-Detecting Private Information Retrieval (itED-PIR)**
   `ItEDPIRScheme`: randomized query generation `que`, deterministic answering `ans`,
   deterministic reconstruction `reconstruct` returning `Option Data` (`none` representing `⊥`),
   correctness, perfect and statistical `t`-privacy, the verification experiment
   `ItEDPIRScheme.verExperiment` and `(v, ε)`-verifiability, and communication complexity.
4. **Information-theoretic Authenticated PIR (itAPIR)** `apirScheme`: the dual-DPF-key reference
   construction over `ZMod p`.

## Main declarations

- `Papers.arxiv_2604_00411.pointFunction`
- `Papers.arxiv_2604_00411.IsNegligible`
- `Papers.arxiv_2604_00411.ItDPFScheme`, `ItDPFScheme.IsCorrect`,
  `ItDPFScheme.IsPerfectPrivate`, `ItDPFScheme.IsStatisticallyPrivateWith`,
  `ItDPFScheme.IsStatisticallyPrivate`, `ItDPFScheme.IsPerfectPrivate.isStatisticallyPrivate`
- `Papers.arxiv_2604_00411.ItEDPIRScheme`, `ItEDPIRScheme.IsCorrect`,
  `ItEDPIRScheme.IsPerfectPrivate`, `ItEDPIRScheme.IsStatisticallyPrivateWith`,
  `ItEDPIRScheme.IsStatisticallyPrivate`, `ItEDPIRScheme.IsPerfectPrivate.isStatisticallyPrivate`,
  `ItEDPIRScheme.verExperiment`, `ItEDPIRScheme.IsVerifiable`,
  `ItEDPIRScheme.queryAnswerBits`, `ItEDPIRScheme.commComplexity`
- `Papers.arxiv_2604_00411.apirScheme`

## Source correspondence

- `arxiv_ver.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2604_00411

/-! ### Point Functions and Negligible Functions -/

section PointFunction

variable {G : Type*} [Zero G]

/-- The point function `f_{α, β} : Fin n → G` that evaluates to `β` at `α` and `0` elsewhere. -/
def pointFunction (n : ℕ) (α : Fin n) (β : G) : Fin n → G :=
  fun i ↦ if i = α then β else 0

/-- Unfolding lemma for `pointFunction`. -/
theorem pointFunction_def (n : ℕ) (α : Fin n) (β : G) (i : Fin n) :
    pointFunction n α β i = if i = α then β else 0 := rfl

/-- Evaluating `pointFunction n α β` at the target index `α` yields `β`. -/
@[simp]
theorem pointFunction_self (n : ℕ) (α : Fin n) (β : G) :
    pointFunction n α β α = β := by
  simp [pointFunction]

/-- Evaluating `pointFunction n α β` at any index `i ≠ α` yields `0`. -/
@[simp]
theorem pointFunction_of_ne (n : ℕ) {α i : Fin n} (β : G) (h : i ≠ α) :
    pointFunction n α β i = 0 := by
  simp [pointFunction, h]

end PointFunction

/-- A nonnegative real-valued function `δ : ℕ → ℝ` is negligible in the security parameter `λ` if
for every polynomial degree `c : ℕ`, `δ λ * λ ^ c = O(1)` as `λ → ∞`. -/
def IsNegligible (δ : ℕ → ℝ) : Prop :=
  (∀ lam : ℕ, 0 ≤ δ lam) ∧
    ∀ c : ℕ, (fun lam : ℕ ↦ δ lam * (lam : ℝ) ^ c) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))

/-- The identically zero function is negligible. -/
theorem isNegligible_zero : IsNegligible (fun _ : ℕ ↦ (0 : ℝ)) := by
  refine ⟨fun _ ↦ le_refl 0, fun c ↦ ?_⟩
  simp only [zero_mul]
  exact Asymptotics.isBigO_zero _ _

/-! ### Information-Theoretic Distributed Point Function (itDPF) -/

/-- An `ℓ`-server information-theoretic Distributed Point Function (itDPF) scheme over domain
`Fin n` with output additive group `G` and key space `Key`. -/
structure ItDPFScheme (ℓ n : ℕ) (G Key : Type*) where
  /-- Randomized key generation algorithm `Gen(1^λ, f)` producing one key per server. -/
  gen : ℕ → (Fin n → G) → PMF (Fin ℓ → Key)
  /-- Deterministic evaluation algorithm `Eval_j(k_j, i)` for server `j`. -/
  eval : Fin ℓ → Key → Fin n → G
  /-- Bit-length `L_DPF(λ)` of each server's key at security parameter `λ`. -/
  keyBitLen : ℕ → ℕ

namespace ItDPFScheme

variable {ℓ n : ℕ} {G Key : Type*}

/-- Marginal key distribution visible to a coalition `T : Finset (Fin ℓ)` of servers. -/
noncomputable def genMarginal (dpf : ItDPFScheme ℓ n G Key) (T : Finset (Fin ℓ)) (lam : ℕ)
    (f : Fin n → G) : PMF (T → Key) :=
  (dpf.gen lam f).map (fun k (j : T) ↦ k j.1)

/-- Definitional unfolding of `ItDPFScheme.genMarginal`. -/
@[simp]
theorem genMarginal_def (dpf : ItDPFScheme ℓ n G Key) (T : Finset (Fin ℓ)) (lam : ℕ)
    (f : Fin n → G) :
    dpf.genMarginal T lam f = (dpf.gen lam f).map (fun k (j : T) ↦ k j.1) := rfl

/-- An itDPF scheme `dpf` is correct if for every security parameter `λ`, target index `α`, and
payload `β`, every key tuple in the support of `gen(1^λ, f_{α, β})` sums to `f_{α, β}(i)` at
every index `i` (equivalently, holds with probability `1`). -/
def IsCorrect [AddCommMonoid G] (dpf : ItDPFScheme ℓ n G Key) : Prop :=
  ∀ (lam : ℕ) (α : Fin n) (β : G) (k : Fin ℓ → Key),
    k ∈ (dpf.gen lam (pointFunction n α β)).support →
      ∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i

/-- Equivalent probability-`1` formulation of itDPF correctness (Definition 2). -/
theorem isCorrect_iff_prob_one [AddCommMonoid G] [DecidableEq G] (dpf : ItDPFScheme ℓ n G Key) :
    dpf.IsCorrect ↔
      ∀ (lam : ℕ) (α : Fin n) (β : G),
        ((dpf.gen lam (pointFunction n α β)).bind fun k ↦
          PMF.pure (decide (∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i)))
          true = 1 := by
  constructor
  · intro hcorr lam α β
    rw [PMF.bind_apply]
    have heq : (fun k ↦ dpf.gen lam (pointFunction n α β) k *
        PMF.pure (decide (∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i))
          true) = fun k ↦ dpf.gen lam (pointFunction n α β) k := by
      ext k
      by_cases hk : k ∈ (dpf.gen lam (pointFunction n α β)).support
      · simp [decide_eq_true (hcorr lam α β k hk)]
      · rw [PMF.mem_support_iff, not_not] at hk
        simp [hk]
    rw [heq]
    exact (dpf.gen lam (pointFunction n α β)).tsum_coe
  · classical
    intro hprob lam α β k hk i
    have h1 := hprob lam α β
    rw [PMF.bind_apply] at h1
    by_contra hne
    have hnot : ¬ ∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k j) i = pointFunction n α β i :=
      fun hall ↦ hne (hall i)
    have hle : ∑' k', (dpf.gen lam (pointFunction n α β) k') *
        PMF.pure (decide (∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k' j) i = pointFunction n α β i))
          true ≤ ∑' k', if k' = k then 0 else dpf.gen lam (pointFunction n α β) k' := by
      refine tsum_le_tsum fun k' ↦ ?_
      by_cases hkk' : k' = k
      · subst hkk'
        simp [decide_eq_false hnot]
      · simp only [hkk', ↓reduceIte]
        by_cases hdec : ∀ i : Fin n, ∑ j : Fin ℓ, dpf.eval j (k' j) i = pointFunction n α β i
        · simp [decide_eq_true hdec]
        · simp [decide_eq_false hdec]
    rw [h1] at hle
    have hsum_lt : (∑' k', if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') +
        dpf.gen lam (pointFunction n α β) k = 1 := by
      have heq : (fun k' ↦ (if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') +
          if k' = k then dpf.gen lam (pointFunction n α β) k else 0) =
          fun k' ↦ dpf.gen lam (pointFunction n α β) k' := by
        ext k'
        split_ifs with h <;> simp [h]
      rw [← tsum_ite_eq k (fun _ ↦ dpf.gen lam (pointFunction n α β) k), ← tsum_add, heq]
      exact (dpf.gen lam (pointFunction n α β)).tsum_coe
    have hpos : 0 < dpf.gen lam (pointFunction n α β) k :=
      pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hk)
    have hlt1 :
        (∑' k', if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') < 1 := by
      by_contra hge
      push Not at hge
      have htop : (1 : ℝ≥0∞) < 1 := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) + 0 := (add_zero 1).symm
          _ < (∑' k', if k' = k then (0 : ℝ≥0∞) else dpf.gen lam (pointFunction n α β) k') +
              dpf.gen lam (pointFunction n α β) k :=
            ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hpos
          _ = 1 := hsum_lt
      exact lt_irrefl 1 htop
    exact not_le_of_gt hlt1 hle

/-- An itDPF scheme `dpf` is perfectly `t`-private if for every coalition `T` of at most `t`
servers, the marginal key distribution `genMarginal T lam (pointFunction n α β)` is independent
of `(α, β)`. -/
def IsPerfectPrivate [Zero G] (dpf : ItDPFScheme ℓ n G Key) (t : ℕ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (β₀ β₁ : G) (T : Finset (Fin ℓ)),
    T.card ≤ t →
      dpf.genMarginal T lam (pointFunction n α₀ β₀) =
        dpf.genMarginal T lam (pointFunction n α₁ β₁)

/-- Quantitative statistical `t`-privacy with explicit statistical distance bound `δ(λ)`. -/
def IsStatisticallyPrivateWith [Zero G] [Fintype Key] (dpf : ItDPFScheme ℓ n G Key) (t : ℕ)
    (δ : ℕ → ℝ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (β₀ β₁ : G) (T : Finset (Fin ℓ)),
    T.card ≤ t →
      Computability.statisticalDistance
        (dpf.genMarginal T lam (pointFunction n α₀ β₀))
        (dpf.genMarginal T lam (pointFunction n α₁ β₁)) ≤ δ lam

/-- An itDPF scheme `dpf` is statistically `t`-private if there exists a negligible function `δ`
bounding the statistical distance between `T`-coalition key marginals for all `|T| ≤ t`. -/
def IsStatisticallyPrivate [Zero G] [Fintype Key] (dpf : ItDPFScheme ℓ n G Key) (t : ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, IsNegligible δ ∧ dpf.IsStatisticallyPrivateWith t δ

/-- Perfect `t`-privacy implies quantitative statistical `t`-privacy with bound `0`. -/
theorem IsPerfectPrivate.isStatisticallyPrivateWith [Zero G] [Fintype Key]
    {dpf : ItDPFScheme ℓ n G Key} {t : ℕ} (h : dpf.IsPerfectPrivate t) :
    dpf.IsStatisticallyPrivateWith t (fun _ ↦ 0) := by
  intro lam α₀ α₁ β₀ β₁ T hT
  rw [h lam α₀ α₁ β₀ β₁ T hT, Computability.statisticalDistance_self]

/-- Perfect `t`-privacy is strictly stronger than statistical `t`-privacy (Remark 1). -/
theorem IsPerfectPrivate.isStatisticallyPrivate [Zero G] [Fintype Key]
    {dpf : ItDPFScheme ℓ n G Key} {t : ℕ} (h : dpf.IsPerfectPrivate t) :
    dpf.IsStatisticallyPrivate t :=
  ⟨fun _ ↦ 0, isNegligible_zero, h.isStatisticallyPrivateWith⟩

end ItDPFScheme

/-! ### Information-Theoretic Error-Detecting PIR (itED-PIR) -/

/-- An `ℓ`-server information-theoretic error-detecting Private Information Retrieval (itED-PIR)
scheme for `n`-entry databases over `Data`, with reconstruction outputting `Option Data`
(`some d` for a recovered block `d` and `none` for the error symbol `⊥`). -/
structure ItEDPIRScheme (ℓ n : ℕ) (Data Query Ans Aux : Type*) where
  /-- Randomized client query generation `Que(1^λ, n, α)` returning server queries and `aux`. -/
  que : ℕ → Fin n → PMF ((Fin ℓ → Query) × Aux)
  /-- Deterministic server answering algorithm `Ans(x, q_j, j)`. -/
  ans : (Fin n → Data) → Query → Fin ℓ → Ans
  /-- Deterministic client reconstruction `Rec({a_j}, aux)` returning `some x_α` or `none` (`⊥`). -/
  reconstruct : (Fin ℓ → Ans) → Aux → Option Data
  /-- Bit-length `|q_j|` of the query sent to server `j`. -/
  queryBitLen : ℕ → (Fin n → Data) → Fin n → Fin ℓ → ℕ
  /-- Bit-length `|a_j|` of the response returned by server `j`. -/
  ansBitLen : ℕ → (Fin n → Data) → Fin n → Fin ℓ → ℕ

namespace ItEDPIRScheme

variable {ℓ n : ℕ} {Data Query Ans Aux : Type*}

/-- Marginal query distribution visible to a coalition `T : Finset (Fin ℓ)` of servers. -/
noncomputable def queMarginal (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (T : Finset (Fin ℓ))
    (lam : ℕ) (α : Fin n) : PMF (T → Query) :=
  (pir.que lam α).map (fun p (j : T) ↦ p.1 j.1)

/-- Definitional unfolding of `ItEDPIRScheme.queMarginal`. -/
@[simp]
theorem queMarginal_def (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (T : Finset (Fin ℓ))
    (lam : ℕ) (α : Fin n) :
    pir.queMarginal T lam α = (pir.que lam α).map (fun p (j : T) ↦ p.1 j.1) := rfl

/-- An itED-PIR scheme `pir` is correct if honest responses from all `ℓ` servers cause
`reconstruct` to output `some (x α)` on every `(q, aux)` in the support of `que`. -/
def IsCorrect (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) : Prop :=
  ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n) (p : (Fin ℓ → Query) × Aux),
    p ∈ (pir.que lam α).support →
      pir.reconstruct (fun j ↦ pir.ans x (p.1 j) j) p.2 = some (x α)

/-- Equivalent probability-`1` formulation of itED-PIR correctness (Definition 6). -/
theorem isCorrect_iff_prob_one [DecidableEq Data] (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) :
    pir.IsCorrect ↔
      ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n),
        ((pir.que lam α).bind fun p ↦
          PMF.pure (decide (pir.reconstruct (fun j ↦ pir.ans x (p.1 j) j) p.2 = some (x α))))
          true = 1 := by
  constructor
  · intro hcorr lam x α
    rw [PMF.bind_apply]
    have heq : (fun p ↦ pir.que lam α p *
        PMF.pure (decide (pir.reconstruct (fun j ↦ pir.ans x (p.1 j) j) p.2 = some (x α)))
          true) = fun p ↦ pir.que lam α p := by
      ext p
      by_cases hp : p ∈ (pir.que lam α).support
      · simp [decide_eq_true (hcorr lam x α p hp)]
      · rw [PMF.mem_support_iff, not_not] at hp
        simp [hp]
    rw [heq]
    exact (pir.que lam α).tsum_coe
  · classical
    intro hprob lam x α p hp
    have h1 := hprob lam x α
    rw [PMF.bind_apply] at h1
    by_contra hne
    have hle : ∑' p', (pir.que lam α p') *
        PMF.pure (decide (pir.reconstruct (fun j ↦ pir.ans x (p'.1 j) j) p'.2 = some (x α)))
          true ≤ ∑' p', if p' = p then 0 else pir.que lam α p' := by
      refine tsum_le_tsum fun p' ↦ ?_
      by_cases hpp' : p' = p
      · subst hpp'
        simp [decide_eq_false hne]
      · simp only [hpp', ↓reduceIte]
        by_cases hdec : pir.reconstruct (fun j ↦ pir.ans x (p'.1 j) j) p'.2 = some (x α)
        · simp [decide_eq_true hdec]
        · simp [decide_eq_false hdec]
    rw [h1] at hle
    have hsum_lt : (∑' p', if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') +
        pir.que lam α p = 1 := by
      have heq : (fun p' ↦ (if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') +
          if p' = p then pir.que lam α p else 0) = fun p' ↦ pir.que lam α p' := by
        ext p'
        split_ifs with h <;> simp [h]
      rw [← tsum_ite_eq p (fun _ ↦ pir.que lam α p), ← tsum_add, heq]
      exact (pir.que lam α).tsum_coe
    have hpos : 0 < pir.que lam α p :=
      pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hp)
    have hlt1 : (∑' p', if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') < 1 := by
      by_contra hge
      push Not at hge
      have htop : (1 : ℝ≥0∞) < 1 := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) + 0 := (add_zero 1).symm
          _ < (∑' p', if p' = p then (0 : ℝ≥0∞) else pir.que lam α p') + pir.que lam α p :=
            ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hpos
          _ = 1 := hsum_lt
      exact lt_irrefl 1 htop
    exact not_le_of_gt hlt1 hle

/-- An itED-PIR scheme `pir` is perfectly `t`-private if for every coalition `T` with `|T| ≤ t`,
the query marginal `queMarginal T lam α` is independent of the target index `α`. -/
def IsPerfectPrivate (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (t : ℕ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (T : Finset (Fin ℓ)),
    T.card ≤ t → pir.queMarginal T lam α₀ = pir.queMarginal T lam α₁

/-- Quantitative statistical `t`-privacy with explicit statistical distance bound `δ(λ)`. -/
def IsStatisticallyPrivateWith [Fintype Query] (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (t : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (lam : ℕ) (α₀ α₁ : Fin n) (T : Finset (Fin ℓ)),
    T.card ≤ t →
      Computability.statisticalDistance (pir.queMarginal T lam α₀) (pir.queMarginal T lam α₁) ≤
        δ lam

/-- An itED-PIR scheme `pir` is statistically `t`-private if there exists a negligible function `δ`
bounding the statistical distance between `T`-coalition query marginals for all `|T| ≤ t`. -/
def IsStatisticallyPrivate [Fintype Query] (pir : ItEDPIRScheme ℓ n Data Query Ans Aux)
    (t : ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, IsNegligible δ ∧ pir.IsStatisticallyPrivateWith t δ

/-- Perfect `t`-privacy implies quantitative statistical `t`-privacy with bound `0`. -/
theorem IsPerfectPrivate.isStatisticallyPrivateWith [Fintype Query]
    {pir : ItEDPIRScheme ℓ n Data Query Ans Aux} {t : ℕ} (h : pir.IsPerfectPrivate t) :
    pir.IsStatisticallyPrivateWith t (fun _ ↦ 0) := by
  intro lam α₀ α₁ T hT
  rw [h lam α₀ α₁ T hT, Computability.statisticalDistance_self]

/-- Perfect `t`-privacy is strictly stronger than statistical `t`-privacy (Remark 2). -/
theorem IsPerfectPrivate.isStatisticallyPrivate [Fintype Query]
    {pir : ItEDPIRScheme ℓ n Data Query Ans Aux} {t : ℕ} (h : pir.IsPerfectPrivate t) :
    pir.IsStatisticallyPrivate t :=
  ⟨fun _ ↦ 0, isNegligible_zero, h.isStatisticallyPrivateWith⟩

/-- The verification security experiment `EXP^{Ver}_{A, Γ}(n, x, α, V)` (Fig. 1).
Given a randomized adversary `adv : (V → Query) → PMF (V → Ans)` controlling coalition `V`,
the experiment returns `true` (`1`) iff the reconstructed output lies outside
`{some (x α), none}`. -/
noncomputable def verExperiment [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ) (x : Fin n → Data) (α : Fin n)
    (V : Finset (Fin ℓ)) (adv : (V → Query) → PMF (V → Ans)) : PMF Bool :=
  (pir.que lam α).bind fun p ↦
    (adv (fun j : V ↦ p.1 j.1)).bind fun aHat ↦
      let a' : Fin ℓ → Ans := fun j ↦
        if hj : j ∈ V then aHat ⟨j, hj⟩ else pir.ans x (p.1 j) j
      let res := pir.reconstruct a' p.2
      PMF.pure (decide (res ≠ some (x α) ∧ res ≠ none))

/-- Definitional unfolding of `ItEDPIRScheme.verExperiment`. -/
@[simp]
theorem verExperiment_def [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ) (x : Fin n → Data) (α : Fin n)
    (V : Finset (Fin ℓ)) (adv : (V → Query) → PMF (V → Ans)) :
    pir.verExperiment lam x α V adv =
      (pir.que lam α).bind fun p ↦
        (adv (fun j : V ↦ p.1 j.1)).bind fun aHat ↦
          let a' : Fin ℓ → Ans := fun j ↦
            if hj : j ∈ V then aHat ⟨j, hj⟩ else pir.ans x (p.1 j) j
          let res := pir.reconstruct a' p.2
          PMF.pure (decide (res ≠ some (x α) ∧ res ≠ none)) := rfl

/-- An itED-PIR scheme `pir` is `(v, ε)`-verifiable if for every coalition `V` with `|V| ≤ v`,
every database `x`, every target index `α`, and every adversary `adv`, the probability that
`verExperiment` outputs `true` is at most `ε`. -/
def IsVerifiable [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (v : ℕ) (eps : ℝ) : Prop :=
  ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Query) → PMF (V → Ans)),
      V.card ≤ v → ((pir.verExperiment lam x α V adv) true).toReal ≤ eps

/-- Quantitative verifiability with a security-parameter-dependent error bound `eps : ℕ → ℝ`. -/
def IsStatisticallyVerifiable [DecidableEq (Fin ℓ)] [DecidableEq Data]
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (v : ℕ) (eps : ℕ → ℝ) : Prop :=
  ∀ (lam : ℕ) (x : Fin n → Data) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Query) → PMF (V → Ans)),
      V.card ≤ v → ((pir.verExperiment lam x α V adv) true).toReal ≤ eps lam

/-- Total query and answer bits exchanged for a fixed database `x` and index `α`. -/
def queryAnswerBits (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ)
    (x : Fin n → Data) (α : Fin n) : ℕ :=
  ∑ j : Fin ℓ, (pir.queryBitLen lam x α j + pir.ansBitLen lam x α j)

/-- Definitional unfolding of `ItEDPIRScheme.queryAnswerBits`. -/
@[simp]
theorem queryAnswerBits_def (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ)
    (x : Fin n → Data) (α : Fin n) :
    pir.queryAnswerBits lam x α =
      ∑ j : Fin ℓ, (pir.queryBitLen lam x α j + pir.ansBitLen lam x α j) := rfl

/-- Worst-case communication complexity `CC_Γ(n)` over all databases `x` and indices `α`
(Definition 10). -/
noncomputable def commComplexity (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam : ℕ) : ℕ :=
  sSup (Set.range fun p : (Fin n → Data) × Fin n ↦ pir.queryAnswerBits lam p.1 p.2)

/-- When `0 < n` and `Data` is nonempty, if `queryAnswerBits lam x α = c` for every database `x`
and target index `α`, then `commComplexity lam = c`. -/
theorem commComplexity_eq_of_const [Nonempty Data] (hn : 0 < n)
    (pir : ItEDPIRScheme ℓ n Data Query Ans Aux) (lam c : ℕ)
    (hconst : ∀ (x : Fin n → Data) (α : Fin n), pir.queryAnswerBits lam x α = c) :
    pir.commComplexity lam = c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrange : (Set.range fun p : (Fin n → Data) × Fin n ↦ pir.queryAnswerBits lam p.1 p.2) =
      {c} := by
    ext y
    simp only [Set.mem_range, Prod.exists, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, α, rfl⟩
      exact hconst x α
    · rintro rfl
      exact ⟨Classical.arbitrary _, ⟨0, hn⟩, hconst _ _⟩
  rw [commComplexity, hrange, csSup_singleton]

end ItEDPIRScheme

/-! ### Information-Theoretic Authenticated PIR (itAPIR, Fig. 2) -/

section APIR

/-- Dual-key itAPIR scheme over the prime field `ZMod p` constructed from an itDPF scheme `dpf`
with output group `(ZMod p, +)` (Fig. 2). Each query consists of two itDPF keys `(k_{j,1}, k_{j,2})`
for `f_{α, 1}` and `f_{α, β}` respectively. -/
noncomputable def apirScheme {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) :
    ItEDPIRScheme ℓ n Bool (Key × Key) (ZMod p × ZMod p) (ZMod p)ˣ where
  que lam α :=
    (PMF.uniformFintype (ZMod p)ˣ).bind fun β ↦
      (dpf.gen lam (pointFunction n α 1)).bind fun k₁ ↦
        (dpf.gen lam (pointFunction n α (β : ZMod p))).bind fun k₂ ↦
          PMF.pure (fun j ↦ (k₁ j, k₂ j), β)
  ans x q j :=
    (∑ i : Fin n, (if x i then (1 : ZMod p) else 0) * dpf.eval j q.1 i,
     ∑ i : Fin n, (if x i then (1 : ZMod p) else 0) * dpf.eval j q.2 i)
  reconstruct a β :=
    let r₁ : ZMod p := ∑ j : Fin ℓ, (a j).1
    let r₂ : ZMod p := ∑ j : Fin ℓ, (a j).2
    if (β : ZMod p) * r₁ = r₂ then
      if r₁ = 0 then some false else if r₁ = 1 then some true else none
    else
      none
  queryBitLen lam _ _ _ := 2 * dpf.keyBitLen lam
  ansBitLen _ _ _ _ := 2 * Nat.clog 2 p

/-- The query bit-length per server in `apirScheme` is twice the underlying itDPF key length. -/
@[simp]
theorem apirScheme_queryBitLen {ℓ n p : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod p) Key) (lam : ℕ) (x : Fin n → Bool) (α : Fin n) (j : Fin ℓ) :
    (apirScheme dpf).queryBitLen lam x α j = 2 * dpf.keyBitLen lam := rfl

end APIR

end Papers.arxiv_2604_00411
