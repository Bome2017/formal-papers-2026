module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Yinjun-Wang, Madeleine Udell,
   "Battery Bidding under Price Uncertainty in Wholesale Electricity Markets", arXiv:2606.14050,
   https://arxiv.org/abs/2606.14050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14050.KKTSystem
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear Programming Strong Duality and KKT Necessity for the Exact LP

This module proves KKT necessity for the exact linear programming reformulation `\eqref{eq:lp}` of
`arXiv:2606.14050` by encoding `\eqref{eq:lp}` in standard inequality form `A v ≥ b` and invoking
linear programming strong duality
(`LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal`).

## Main declarations

- `Papers.arxiv_2606_14050.exists_isExactLPKKT_of_isExactLPOptimal`: LP strong duality
  guaranteeing that every primal optimal solution of `\eqref{eq:lp}` admits KKT dual multipliers
  `(κ⋆, γ⋆, δ⋆, λ^{opp}⋆, μ̲⋆, μ̄⋆, ν̄^{sell}⋆, ν̄^{buy}⋆, ν̲^{sell}⋆, ν̲^{buy}⋆)` satisfying
  `IsExactLPKKT`.

## Source correspondence

Compiled source in `Introduction.tex` and
`Appendix.tex` (`arXiv:2606.14050`):
- `\label{eq:lp}` (`Introduction.tex:291-338`): primal constraints and dual variable pairing.
- Proof of `\label{thm:kkt_bangbang}` (`Appendix.tex:118-153`): LP strong duality justifying
  necessity of the KKT conditions.

## Formalization Notes

See `README.md#formalization-notes`: the dual opportunity-cost multiplier extracted from LP
strong duality satisfies `-\lambda_t^{\mathrm{opp}\star} + \lambda_{t+1}^{\mathrm{opp}\star} -
\overline{\mu}_t^\star + \underline{\mu}_t^\star = 0` (`t < T`) and
`-\lambda_T^{\mathrm{opp}\star} - \overline{\mu}_T^\star + \underline{\mu}_T^\star = 0`, matching
the sell/buy stationarity equations in `Appendix.tex:245-340`.
-/

public section

namespace Papers.arxiv_2606_14050

open scoped Matrix

/-! ### Private LP matrix encoding helpers -/

section PrivateHelpers

private inductive ExactLPVar {T : ℕ} (nSell nBuy : Fin T → ℕ) (Ω : Type*)
  | sell (t : Fin T) (n : Fin (nSell t))
  | buy (t : Fin T) (n : Fin (nBuy t))
  | soc (t : Fin T)
  | tau
  | zVar (ω : Ω)
  deriving DecidableEq

private def equivExactLPVar {T : ℕ} (nSell nBuy : Fin T → ℕ) (Ω : Type*) :
    (((Σ t : Fin T, Fin (nSell t)) ⊕ (Σ t : Fin T, Fin (nBuy t))) ⊕
      (Fin T ⊕ (Unit ⊕ Ω))) ≃ ExactLPVar nSell nBuy Ω where
  toFun s := match s with
    | .inl (.inl ⟨t, n⟩) => .sell t n
    | .inl (.inr ⟨t, n⟩) => .buy t n
    | .inr (.inl t) => .soc t
    | .inr (.inr (.inl _)) => .tau
    | .inr (.inr (.inr ω)) => .zVar ω
  invFun v := match v with
    | .sell t n => .inl (.inl ⟨t, n⟩)
    | .buy t n => .inl (.inr ⟨t, n⟩)
    | .soc t => .inr (.inl t)
    | .tau => .inr (.inr (.inl ()))
    | .zVar ω => .inr (.inr (.inr ω))
  left_inv s := by
    rcases s with (⟨t, n⟩ | ⟨t, n⟩) | (t | (u | ω))
    · rfl
    · rfl
    · rfl
    · cases u; rfl
    · rfl
  right_inv v := by
    cases v <;> rfl

private instance instFintypeExactLPVar {T : ℕ} (nSell nBuy : Fin T → ℕ) (Ω : Type*) [Fintype Ω] :
    Fintype (ExactLPVar nSell nBuy Ω) :=
  Fintype.ofEquiv _ (equivExactLPVar nSell nBuy Ω)

private inductive ExactLPCon {T : ℕ} (nSell nBuy : Fin T → ℕ) (Ω : Type*)
  | socGe (t : Fin T)
  | socLe (t : Fin T)
  | sMinBnd (t : Fin T)
  | sMaxBnd (t : Fin T)
  | sellCap (t : Fin T)
  | buyCap (t : Fin T)
  | sellNonneg (t : Fin T) (n : Fin (nSell t))
  | buyNonneg (t : Fin T) (n : Fin (nBuy t))
  | cvarEpi (ω : Ω)
  | zNonneg (ω : Ω)
  deriving DecidableEq

private def equivExactLPCon {T : ℕ} (nSell nBuy : Fin T → ℕ) (Ω : Type*) :
    (((Fin T ⊕ Fin T) ⊕ (Fin T ⊕ Fin T)) ⊕
      (((Fin T ⊕ Fin T) ⊕ ((Σ t : Fin T, Fin (nSell t)) ⊕ (Σ t : Fin T, Fin (nBuy t)))) ⊕
        (Ω ⊕ Ω))) ≃ ExactLPCon nSell nBuy Ω where
  toFun s := match s with
    | .inl (.inl (.inl t)) => .socGe t
    | .inl (.inl (.inr t)) => .socLe t
    | .inl (.inr (.inl t)) => .sMinBnd t
    | .inl (.inr (.inr t)) => .sMaxBnd t
    | .inr (.inl (.inl (.inl t))) => .sellCap t
    | .inr (.inl (.inl (.inr t))) => .buyCap t
    | .inr (.inl (.inr (.inl ⟨t, n⟩))) => .sellNonneg t n
    | .inr (.inl (.inr (.inr ⟨t, n⟩))) => .buyNonneg t n
    | .inr (.inr (.inl ω)) => .cvarEpi ω
    | .inr (.inr (.inr ω)) => .zNonneg ω
  invFun c := match c with
    | .socGe t => .inl (.inl (.inl t))
    | .socLe t => .inl (.inl (.inr t))
    | .sMinBnd t => .inl (.inr (.inl t))
    | .sMaxBnd t => .inl (.inr (.inr t))
    | .sellCap t => .inr (.inl (.inl (.inl t)))
    | .buyCap t => .inr (.inl (.inl (.inr t)))
    | .sellNonneg t n => .inr (.inl (.inr (.inl ⟨t, n⟩)))
    | .buyNonneg t n => .inr (.inl (.inr (.inr ⟨t, n⟩)))
    | .cvarEpi ω => .inr (.inr (.inl ω))
    | .zNonneg ω => .inr (.inr (.inr ω))
  left_inv s := by
    rcases s with ((t | t) | (t | t)) | (((t | t) | (⟨t, n⟩ | ⟨t, n⟩)) | (ω | ω)) <;> rfl
  right_inv c := by
    cases c <;> rfl

private instance instFintypeExactLPCon {T : ℕ} (nSell nBuy : Fin T → ℕ) (Ω : Type*) [Fintype Ω] :
    Fintype (ExactLPCon nSell nBuy Ω) :=
  Fintype.ofEquiv _ (equivExactLPCon nSell nBuy Ω)

private noncomputable def exactLPMatrix {T : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η : ℝ) :
    Matrix (ExactLPCon nSell nBuy Ω) (ExactLPVar nSell nBuy Ω) ℝ :=
  Matrix.of fun c v ↦ match c, v with
    | .socGe t, .sell t' n => if t' = t then (1 / η) * ∑ ω : Ω, π ω * bSell t' ω n else 0
    | .socGe t, .buy t' n => if t' = t then -η * ∑ ω : Ω, π ω * bBuy t' ω n else 0
    | .socGe t, .soc t' =>
        (if t' = t then 1 else 0) - (if t'.1 + 1 = t.1 then 1 else 0)
    | .socLe t, .sell t' n => if t' = t then -(1 / η) * ∑ ω : Ω, π ω * bSell t' ω n else 0
    | .socLe t, .buy t' n => if t' = t then η * ∑ ω : Ω, π ω * bBuy t' ω n else 0
    | .socLe t, .soc t' =>
        -(if t' = t then 1 else 0) + (if t'.1 + 1 = t.1 then 1 else 0)
    | .sMinBnd t, .soc t' => if t' = t then 1 else 0
    | .sMaxBnd t, .soc t' => if t' = t then -1 else 0
    | .sellCap t, .sell t' _ => if t' = t then -1 else 0
    | .buyCap t, .buy t' _ => if t' = t then -1 else 0
    | .sellNonneg t n, .sell t' n' => if h : t' = t then if h ▸ n' = n then 1 else 0 else 0
    | .buyNonneg t n, .buy t' n' => if h : t' = t then if h ▸ n' = n then 1 else 0 else 0
    | .cvarEpi ω, .sell t n => lambdaDA t ω * bSell t ω n
    | .cvarEpi ω, .buy t n => -lambdaDA t ω * bBuy t ω n
    | .cvarEpi _, .tau => 1
    | .cvarEpi ω, .zVar ω' => if ω' = ω then 1 else 0
    | .zNonneg ω, .zVar ω' => if ω' = ω then 1 else 0
    | _, _ => 0

private noncomputable def exactLPRHS {T : ℕ} {Ω : Type*}
    {nSell nBuy : Fin T → ℕ}
    (s₀ sMin sMax xMax : ℝ) : ExactLPCon nSell nBuy Ω → ℝ
  | .socGe t => if t.1 = 0 then s₀ else 0
  | .socLe t => if t.1 = 0 then -s₀ else 0
  | .sMinBnd _ => sMin
  | .sMaxBnd _ => -sMax
  | .sellCap _ => -xMax
  | .buyCap _ => -xMax
  | .sellNonneg _ _ => 0
  | .buyNonneg _ _ => 0
  | .cvarEpi _ => 0
  | .zNonneg _ => 0

private noncomputable def exactLPCost {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (α θ : ℝ) : ExactLPVar nSell nBuy Ω → ℝ
  | .sell t n => -θ * ∑ ω : Ω, π ω * lambdaDA t ω * bSell t ω n
  | .buy t n => θ * ∑ ω : Ω, π ω * lambdaDA t ω * bBuy t ω n
  | .soc _ => 0
  | .tau => 1 - θ
  | .zVar ω => ((1 - θ) / (1 - α)) * π ω

private def encodeExactLPVar {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    ExactLPVar nSell nBuy Ω → ℝ
  | .sell t n => xSell t n
  | .buy t n => xBuy t n
  | .soc t => s t.succ
  | .tau => τ
  | .zVar ω => z ω

private def decodeExactLPSoc {T : ℕ} (s₀ : ℝ) (v : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  Fin.cases s₀ v

private lemma exactLPVar_sum_eq {T : ℕ} {Ω : Type*} [Fintype Ω] {nSell nBuy : Fin T → ℕ}
    (f : ExactLPVar nSell nBuy Ω → ℝ) :
    (∑ v : ExactLPVar nSell nBuy Ω, f v) =
      (∑ t : Fin T, ∑ n : Fin (nSell t), f (.sell t n)) +
      (∑ t : Fin T, ∑ n : Fin (nBuy t), f (.buy t n)) +
      (∑ t : Fin T, f (.soc t)) +
      f .tau +
      (∑ ω : Ω, f (.zVar ω)) := by
  rw [← Equiv.sum_comp (equivExactLPVar nSell nBuy Ω)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, equivExactLPVar,
    Equiv.coe_fn_mk]
  ring

private lemma exactLPCon_sum_eq {T : ℕ} {Ω : Type*} [Fintype Ω] {nSell nBuy : Fin T → ℕ}
    (f : ExactLPCon nSell nBuy Ω → ℝ) :
    (∑ c : ExactLPCon nSell nBuy Ω, f c) =
      (∑ t : Fin T, f (.socGe t)) +
      (∑ t : Fin T, f (.socLe t)) +
      (∑ t : Fin T, f (.sMinBnd t)) +
      (∑ t : Fin T, f (.sMaxBnd t)) +
      (∑ t : Fin T, f (.sellCap t)) +
      (∑ t : Fin T, f (.buyCap t)) +
      (∑ t : Fin T, ∑ n : Fin (nSell t), f (.sellNonneg t n)) +
      (∑ t : Fin T, ∑ n : Fin (nBuy t), f (.buyNonneg t n)) +
      (∑ ω : Ω, f (.cvarEpi ω)) +
      (∑ ω : Ω, f (.zNonneg ω)) := by
  rw [← Equiv.sum_comp (equivExactLPCon nSell nBuy Ω)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, equivExactLPCon, Equiv.coe_fn_mk]
  ring

private lemma sum_dep_ite_eq {T : ℕ} {m : Fin T → ℕ} (t : Fin T) (n : Fin (m t))
    (f : ∀ t' : Fin T, Fin (m t') → ℝ) :
    (∑ t' : Fin T, ∑ n' : Fin (m t'),
      (if h : t' = t then if h ▸ n' = n then (1 : ℝ) else 0 else 0) * f t' n') = f t n := by
  have hinner : ∀ t' : Fin T,
      (∑ n' : Fin (m t'),
        (if h : t' = t then if h ▸ n' = n then (1 : ℝ) else 0 else 0) * f t' n') =
      if h : t' = t then f t' (h.symm ▸ n) else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp
    · simp [h]
  simp_rw [hinner]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ hne
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ t) habs

private lemma sum_dep_ite_eq_symm {T : ℕ} {m : Fin T → ℕ} (t : Fin T) (n : Fin (m t))
    (f : ∀ t' : Fin T, Fin (m t') → ℝ) :
    (∑ t' : Fin T, ∑ n' : Fin (m t'),
      (if h : t = t' then if h ▸ n = n' then (1 : ℝ) else 0 else 0) * f t' n') = f t n := by
  have hinner : ∀ t' : Fin T,
      (∑ n' : Fin (m t'),
        (if h : t = t' then if h ▸ n = n' then (1 : ℝ) else 0 else 0) * f t' n') =
      if h : t = t' then f t' (h ▸ n) else 0 := by
    intro t'
    by_cases h : t = t'
    · subst h
      simp
    · simp [h]
  simp_rw [hinner]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ hne
    simp [Ne.symm hne]
  · intro habs
    exact absurd (Finset.mem_univ t) habs

private lemma exactLPCost_dotProduct_encode {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (α θ : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    exactLPCost π lambdaDA bSell bBuy α θ ⬝ᵥ encodeExactLPVar xSell xBuy s τ z =
      -meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy) τ z := by
  rw [dotProduct, exactLPVar_sum_eq]
  simp only [exactLPCost, encodeExactLPVar, zero_mul, Finset.sum_const_zero, add_zero,
    meanCVaRObjective_def, cvarLoss_def, lpScenarioRevenue_def]
  have hSell :
      (∑ t : Fin T, ∑ n : Fin (nSell t),
        (-θ * ∑ ω : Ω, π ω * lambdaDA t ω * bSell t ω n) * xSell t n) =
      -θ * (∑ ω : Ω, π ω * ∑ t : Fin T, lambdaDA t ω *
        ∑ n : Fin (nSell t), bSell t ω n * xSell t n) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hBuy :
      (∑ t : Fin T, ∑ n : Fin (nBuy t),
        (θ * ∑ ω : Ω, π ω * lambdaDA t ω * bBuy t ω n) * xBuy t n) =
      θ * (∑ ω : Ω, π ω * ∑ t : Fin T, lambdaDA t ω *
        ∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hZ :
      (∑ ω : Ω, ((1 - θ) / (1 - α)) * π ω * z ω) =
      (1 - θ) * ((1 / (1 - α)) * ∑ ω : Ω, π ω * z ω) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hSell, hBuy, hZ]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma soc_forward_step {T : ℕ} (s : Fin (T + 1) → ℝ) (s₀ : ℝ) (hs0 : s 0 = s₀) (t : Fin T) :
    (∑ t' : Fin T, ((if t' = t then (1 : ℝ) else 0) - (if t'.1 + 1 = t.1 then 1 else 0)) *
      s t'.succ) =
      s t.succ - s t.castSucc + (if t.1 = 0 then s₀ else 0) := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases ht0 : t.1 = 0
  · have hcast0 : t.castSucc = (0 : Fin (T + 1)) := by ext; simp [ht0]
    simp [ht0, hcast0, hs0]
  · have hprev_lt : t.1 - 1 < T := Nat.lt_of_lt_of_le (Nat.pred_lt ht0) (Nat.le_of_lt t.2)
    let tprev : Fin T := ⟨t.1 - 1, hprev_lt⟩
    have huniq : ∀ t' : Fin T, (t'.1 + 1 = t.1) ↔ t' = tprev := by
      intro t'
      constructor
      · intro h; ext; simp [tprev]; omega
      · intro h; subst h; simp [tprev]; omega
    have hsum_prev :
        (∑ t' : Fin T, if t'.1 + 1 = t.1 then s t'.succ else 0) = s tprev.succ := by
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcast : tprev.succ = t.castSucc := by ext; simp [tprev]; omega
    simp [ht0, hsum_prev, hcast]

private lemma exactLPMatrix_mulVec_cvarEpi {T : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) (ω : Ω) :
    (exactLPMatrix π lambdaDA bSell bBuy η *ᵥ encodeExactLPVar xSell xBuy s τ z) (.cvarEpi ω) =
      z ω + lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω + τ := by
  rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
  simp only [exactLPMatrix, Matrix.of_apply, encodeExactLPVar, zero_mul,
    Finset.sum_const_zero, add_zero, one_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, lpScenarioRevenue_def]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hS :
      (∑ t : Fin T, ∑ n : Fin (nSell t), lambdaDA t ω * bSell t ω n * xSell t n) =
      ∑ t : Fin T, ∑ n : Fin (nSell t), lambdaDA t ω * (bSell t ω n * xSell t n) :=
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hB :
      (∑ t : Fin T, ∑ n : Fin (nBuy t), -lambdaDA t ω * bBuy t ω n * xBuy t n) =
      -(∑ t : Fin T, ∑ n : Fin (nBuy t), lambdaDA t ω * (bBuy t ω n * xBuy t n)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hS, hB]
  ring

private lemma encode_isUnrestrictedIneqPrimalFeasible_iff {T : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η s₀ sMin sMax xMax : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (hs0 : s 0 = s₀) (τ : ℝ) (z : Ω → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (exactLPMatrix π lambdaDA bSell bBuy η) (exactLPRHS s₀ sMin sMax xMax)
        (encodeExactLPVar xSell xBuy s τ z) ↔
      IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isExactLPFeasible_iff]
  have hrow_socGe : ∀ t : Fin T,
      (exactLPMatrix π lambdaDA bSell bBuy η *ᵥ encodeExactLPVar xSell xBuy s τ z) (.socGe t) =
        s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
          (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
            (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n)) +
        (if t.1 = 0 then s₀ else 0) := by
    intro t
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
    simp only [exactLPMatrix, Matrix.of_apply, encodeExactLPVar, zero_mul, Finset.sum_const_zero,
      add_zero, ite_mul]
    have hS_ite :
        (∑ t' : Fin T, ∑ n : Fin (nSell t'),
          if t' = t then ((1 / η) * ∑ ω : Ω, π ω * bSell t' ω n) * xSell t' n else 0) =
        ∑ n : Fin (nSell t), ((1 / η) * ∑ ω : Ω, π ω * bSell t ω n) * xSell t n := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hB_ite :
        (∑ t' : Fin T, ∑ n : Fin (nBuy t'),
          if t' = t then (-η * ∑ ω : Ω, π ω * bBuy t' ω n) * xBuy t' n else 0) =
        ∑ n : Fin (nBuy t), (-η * ∑ ω : Ω, π ω * bBuy t ω n) * xBuy t n := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hSellTerm :
        (∑ n : Fin (nSell t), ((1 / η) * ∑ ω : Ω, π ω * bSell t ω n) * xSell t n) =
        ∑ ω : Ω, π ω * ((1 / η) * ∑ n : Fin (nSell t), bSell t ω n * xSell t n) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    have hBuyTerm :
        (∑ n : Fin (nBuy t), (-η * ∑ ω : Ω, π ω * bBuy t ω n) * xBuy t n) =
        -(∑ ω : Ω, π ω * (η * ∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hS_ite, hB_ite, soc_forward_step s s₀ hs0 t, hSellTerm, hBuyTerm]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hrow_socLe : ∀ t : Fin T,
      (exactLPMatrix π lambdaDA bSell bBuy η *ᵥ encodeExactLPVar xSell xBuy s τ z) (.socLe t) =
        -(s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
          (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
            (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n))) +
        (if t.1 = 0 then -s₀ else 0) := by
    intro t
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
    simp only [exactLPMatrix, Matrix.of_apply, encodeExactLPVar, zero_mul, Finset.sum_const_zero,
      add_zero, ite_mul]
    have hS_ite :
        (∑ t' : Fin T, ∑ n : Fin (nSell t'),
          if t' = t then (-(1 / η) * ∑ ω : Ω, π ω * bSell t' ω n) * xSell t' n else 0) =
        ∑ n : Fin (nSell t), (-(1 / η) * ∑ ω : Ω, π ω * bSell t ω n) * xSell t n := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hB_ite :
        (∑ t' : Fin T, ∑ n : Fin (nBuy t'),
          if t' = t then (η * ∑ ω : Ω, π ω * bBuy t' ω n) * xBuy t' n else 0) =
        ∑ n : Fin (nBuy t), (η * ∑ ω : Ω, π ω * bBuy t ω n) * xBuy t n := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hsNeg :
        (∑ t' : Fin T, (-(if t' = t then (1 : ℝ) else 0) + (if t'.1 + 1 = t.1 then 1 else 0)) *
          s t'.succ) =
        -(∑ t' : Fin T, ((if t' = t then (1 : ℝ) else 0) - (if t'.1 + 1 = t.1 then 1 else 0)) *
          s t'.succ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t' _ ↦ by ring
    have hSellTerm :
        (∑ n : Fin (nSell t), (-(1 / η) * ∑ ω : Ω, π ω * bSell t ω n) * xSell t n) =
        -(∑ ω : Ω, π ω * ((1 / η) * ∑ n : Fin (nSell t), bSell t ω n * xSell t n)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hBuyTerm :
        (∑ n : Fin (nBuy t), (η * ∑ ω : Ω, π ω * bBuy t ω n) * xBuy t n) =
        ∑ ω : Ω, π ω * (η * ∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hS_ite, hB_ite, hsNeg, soc_forward_step s s₀ hs0 t, hSellTerm, hBuyTerm]
    simp only [mul_sub, Finset.sum_sub_distrib]
    split_ifs <;> ring
  have hrow_other : ∀ c : ExactLPCon nSell nBuy Ω,
      (exactLPRHS s₀ sMin sMax xMax c ≤
        (exactLPMatrix π lambdaDA bSell bBuy η *ᵥ encodeExactLPVar xSell xBuy s τ z) c) ↔
      match c with
      | .socGe t =>
          0 ≤ s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
            (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
              (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n))
      | .socLe t =>
          s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
            (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
              (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n)) ≤ 0
      | .sMinBnd t => sMin ≤ s t.succ
      | .sMaxBnd t => s t.succ ≤ sMax
      | .sellCap t => ∑ n : Fin (nSell t), xSell t n ≤ xMax
      | .buyCap t => ∑ n : Fin (nBuy t), xBuy t n ≤ xMax
      | .sellNonneg t n => 0 ≤ xSell t n
      | .buyNonneg t n => 0 ≤ xBuy t n
      | .cvarEpi ω => -lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω - τ ≤ z ω
      | .zNonneg ω => 0 ≤ z ω := by
    intro c
    cases c with
    | socGe t =>
      rw [hrow_socGe]; simp only [exactLPRHS]; constructor <;> intro h <;> linarith
    | socLe t =>
      rw [hrow_socLe]; simp only [exactLPRHS]; constructor <;> intro h <;> linarith
    | sMinBnd t =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp [exactLPMatrix, exactLPRHS, encodeExactLPVar]
    | sMaxBnd t =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp [exactLPMatrix, exactLPRHS, encodeExactLPVar]
    | sellCap t =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp [exactLPMatrix, exactLPRHS, encodeExactLPVar]
    | buyCap t =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp [exactLPMatrix, exactLPRHS, encodeExactLPVar]
    | sellNonneg t n =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp only [exactLPMatrix, Matrix.of_apply, exactLPRHS, encodeExactLPVar, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [sum_dep_ite_eq t n xSell]
    | buyNonneg t n =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp only [exactLPMatrix, Matrix.of_apply, exactLPRHS, encodeExactLPVar, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [sum_dep_ite_eq t n xBuy]
    | cvarEpi ω =>
      rw [exactLPMatrix_mulVec_cvarEpi]
      simp only [exactLPRHS]; constructor <;> intro h <;> linarith
    | zNonneg ω =>
      rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq]
      simp [exactLPMatrix, exactLPRHS, encodeExactLPVar]
  constructor
  · intro h
    refine ⟨hs0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have h1 := (hrow_other (.socGe t)).mp (h (.socGe t))
      have h2 := (hrow_other (.socLe t)).mp (h (.socLe t))
      linarith
    · intro t
      exact ⟨(hrow_other (.sMinBnd t)).mp (h (.sMinBnd t)),
        (hrow_other (.sMaxBnd t)).mp (h (.sMaxBnd t))⟩
    · intro t; exact (hrow_other (.sellCap t)).mp (h (.sellCap t))
    · intro t; exact (hrow_other (.buyCap t)).mp (h (.buyCap t))
    · intro t n; exact (hrow_other (.sellNonneg t n)).mp (h (.sellNonneg t n))
    · intro t n; exact (hrow_other (.buyNonneg t n)).mp (h (.buyNonneg t n))
    · intro ω
      exact ⟨(hrow_other (.cvarEpi ω)).mp (h (.cvarEpi ω)),
        (hrow_other (.zNonneg ω)).mp (h (.zNonneg ω))⟩
  · intro ⟨_, hsoc, hsbnd, hxSellSum, hxBuySum, hxSell0, hxBuy0, hcvar⟩ c
    apply (hrow_other c).mpr
    cases c with
    | socGe t => linarith [hsoc t]
    | socLe t => linarith [hsoc t]
    | sMinBnd t => exact (hsbnd t).1
    | sMaxBnd t => exact (hsbnd t).2
    | sellCap t => exact hxSellSum t
    | buyCap t => exact hxBuySum t
    | sellNonneg t n => exact hxSell0 t n
    | buyNonneg t n => exact hxBuy0 t n
    | cvarEpi ω => exact (hcvar ω).1
    | zNonneg ω => exact (hcvar ω).2

end PrivateHelpers

/-! ### Strong-duality KKT necessity theorem -/

section ExactLPKKTNecessity

/-- **KKT necessity for the exact LP reformulation (LP strong duality)**: every primal optimal
solution `(xSell, xBuy, s, τ, z)` of `\eqref{eq:lp}` admits KKT dual multipliers
`(κ⋆, γ⋆, δ⋆, λ^{opp}⋆, μ̲⋆, μ̄⋆, ν̄^{sell}⋆, ν̄^{buy}⋆, ν̲^{sell}⋆, ν̲^{buy}⋆)` satisfying the
complete sign-consistent KKT system `IsExactLPKKT`. -/
theorem exists_isExactLPKKT_of_isExactLPOptimal {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ}
    {bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ}
    {η s₀ sMin sMax xMax α θ : ℝ}
    {xSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hopt : IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z) :
    ∃ (κ γ δ : Ω → ℝ)
      (lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin T → ℝ)
      (nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ)
      (nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ),
      IsExactLPKKT π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ
        xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin := by
  classical
  let A := exactLPMatrix π lambdaDA bSell bBuy η
  let b := exactLPRHS (nSell := nSell) (nBuy := nBuy) (Ω := Ω) s₀ sMin sMax xMax
  let c := exactLPCost π lambdaDA bSell bBuy α θ
  let v₀ := encodeExactLPVar xSell xBuy s τ z
  have hv₀_opt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal A b c v₀ := by
    refine ⟨(encode_isUnrestrictedIneqPrimalFeasible_iff π lambdaDA bSell bBuy η s₀ sMin sMax xMax
        xSell xBuy s hopt.1.1 τ z).mpr hopt.1, fun v' hv' ↦ ?_⟩
    let xSell' : ∀ t : Fin T, Fin (nSell t) → ℝ := fun t n ↦ v' (.sell t n)
    let xBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ := fun t n ↦ v' (.buy t n)
    let s' : Fin (T + 1) → ℝ := decodeExactLPSoc s₀ (fun t ↦ v' (.soc t))
    let τ' : ℝ := v' .tau
    let z' : Ω → ℝ := fun ω ↦ v' (.zVar ω)
    have hv'_eq : encodeExactLPVar xSell' xBuy' s' τ' z' = v' := by
      ext w
      cases w <;> rfl
    have hs'0 : s' 0 = s₀ := rfl
    have hfeas' : IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax
        xSell' xBuy' s' τ' z' :=
      (encode_isUnrestrictedIneqPrimalFeasible_iff π lambdaDA bSell bBuy η s₀ sMin sMax xMax
        xSell' xBuy' s' hs'0 τ' z').mp (hv'_eq ▸ hv')
    have hle := hopt.2 xSell' xBuy' s' τ' z' hfeas'
    have hc0 := exactLPCost_dotProduct_encode π lambdaDA bSell bBuy α θ xSell xBuy s τ z
    have hc' := exactLPCost_dotProduct_encode π lambdaDA bSell bBuy α θ xSell' xBuy' s' τ' z'
    change c ⬝ᵥ v₀ ≤ c ⬝ᵥ v'
    rw [← hv'_eq, hc', hc0]
    linarith
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      hv₀_opt
  have hcs : ∀ i : ExactLPCon nSell nBuy Ω, ((A *ᵥ v₀) i - b i) * y i = 0 :=
    (LinearProgramming.unrestrictedIneq_complementary_slackness_iff hv₀_opt.1 hy).mp hEq.symm
  let γ : Ω → ℝ := fun ω ↦ y (.cvarEpi ω)
  let δ : Ω → ℝ := fun ω ↦ y (.zNonneg ω)
  let κ : Ω → ℝ := fun ω ↦ θ * π ω + γ ω
  let lambdaOpp : Fin T → ℝ := fun t ↦ y (.socLe t) - y (.socGe t)
  let muMin : Fin T → ℝ := fun t ↦ y (.sMinBnd t)
  let muMax : Fin T → ℝ := fun t ↦ y (.sMaxBnd t)
  let nuSellMax : Fin T → ℝ := fun t ↦ y (.sellCap t)
  let nuBuyMax : Fin T → ℝ := fun t ↦ y (.buyCap t)
  let nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ := fun t n ↦ y (.sellNonneg t n)
  let nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ := fun t n ↦ y (.buyNonneg t n)
  have hAT : ∀ w : ExactLPVar nSell nBuy Ω, (Aᵀ *ᵥ y) w = c w :=
    fun w ↦ congrFun hy.transpose_mulVec_eq w
  refine ⟨κ, γ, δ, lambdaOpp, muMin, muMax, nuSellMax, nuBuyMax, nuSellMin, nuBuyMin,
    hopt.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; exact ⟨hy.nonneg (.cvarEpi ω), hy.nonneg (.zNonneg ω)⟩
  · intro t
    exact ⟨hy.nonneg (.sMinBnd t), hy.nonneg (.sMaxBnd t),
      hy.nonneg (.sellCap t), hy.nonneg (.buyCap t),
      fun n ↦ hy.nonneg (.sellNonneg t n), fun n ↦ hy.nonneg (.buyNonneg t n)⟩
  · intro ω
    have h := hAT (.zVar ω)
    rw [Matrix.mulVec, dotProduct, exactLPCon_sum_eq] at h
    simp [A, exactLPMatrix, c, exactLPCost] at h
    dsimp [γ, δ]; linarith
  · have h := hAT .tau
    rw [Matrix.mulVec, dotProduct, exactLPCon_sum_eq] at h
    simp [A, exactLPMatrix, c, exactLPCost] at h
    dsimp [γ]; linarith
  · intro ω; dsimp [κ]; ring
  · intro t hlt
    have h := hAT (.soc t)
    rw [Matrix.mulVec, dotProduct, exactLPCon_sum_eq] at h
    simp [A, exactLPMatrix, c, exactLPCost, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib] at h
    have hnext : ∀ t' : Fin T, (t.1 + 1 = t'.1) ↔ t' = ⟨t.1 + 1, hlt⟩ := by
      intro t'
      exact ⟨fun heq ↦ Fin.ext heq.symm, fun heq ↦ by subst heq; rfl⟩
    simp only [hnext, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    dsimp [lambdaOpp, muMax, muMin]; linarith
  · intro t heq
    have h := hAT (.soc t)
    rw [Matrix.mulVec, dotProduct, exactLPCon_sum_eq] at h
    simp [A, exactLPMatrix, c, exactLPCost, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib] at h
    have hnone : ∀ t' : Fin T, ¬ (t.1 + 1 = t'.1) := fun t' h' ↦ by omega
    simp only [hnone, ↓reduceIte, Finset.sum_const_zero] at h
    dsimp [lambdaOpp, muMax, muMin]; linarith
  · intro t n
    have h := hAT (.sell t n)
    rw [Matrix.mulVec, dotProduct, exactLPCon_sum_eq] at h
    simp only [A, Matrix.transpose_apply, exactLPMatrix, Matrix.of_apply, c, exactLPCost,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul] at h
    rw [sum_dep_ite_eq_symm t n (fun t' n' ↦ y (.sellNonneg t' n'))] at h
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    have hkSum :
        (∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) =
        θ * (∑ ω : Ω, π ω * lambdaDA t ω * bSell t ω n) +
        ∑ ω : Ω, lambdaDA t ω * bSell t ω n * γ ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp [κ]; ring
    rw [hkSum]
    dsimp [lambdaOpp, nuSellMin, nuSellMax, γ]
    linear_combination h
  · intro t n
    have h := hAT (.buy t n)
    rw [Matrix.mulVec, dotProduct, exactLPCon_sum_eq] at h
    simp only [A, Matrix.transpose_apply, exactLPMatrix, Matrix.of_apply, c, exactLPCost,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul] at h
    rw [sum_dep_ite_eq_symm t n (fun t' n' ↦ y (.buyNonneg t' n'))] at h
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at h
    have hkSum :
        (∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) =
        θ * (∑ ω : Ω, π ω * lambdaDA t ω * bBuy t ω n) +
        ∑ ω : Ω, lambdaDA t ω * bBuy t ω n * γ ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp [κ]; ring
    rw [hkSum]
    dsimp [lambdaOpp, nuBuyMin, nuBuyMax, γ]
    linear_combination h
  · intro ω
    have h := hcs (.cvarEpi ω)
    dsimp [A, b, v₀] at h
    rw [exactLPMatrix_mulVec_cvarEpi] at h
    simp only [exactLPRHS, sub_zero] at h
    dsimp [γ]
    linarith
  · intro ω
    have h := hcs (.zNonneg ω)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero] at h
    dsimp [δ]
    linarith
  · intro t
    have h := hcs (.sMaxBnd t)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, neg_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    dsimp [muMax]
    linarith
  · intro t
    have h := hcs (.sMinBnd t)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    dsimp [muMin]
    linarith
  · intro t
    have h := hcs (.sellCap t)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul] at h
    have hcap :
        (∑ t' : Fin T, ∑ n : Fin (nSell t'), if t' = t then -xSell t' n else 0) =
        -∑ n : Fin (nSell t), xSell t n := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro habs; exact absurd (Finset.mem_univ t) habs
    rw [hcap] at h
    dsimp [nuSellMax]
    linarith
  · intro t
    have h := hcs (.buyCap t)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, neg_mul, one_mul] at h
    have hcap :
        (∑ t' : Fin T, ∑ n : Fin (nBuy t'), if t' = t then -xBuy t' n else 0) =
        -∑ n : Fin (nBuy t), xBuy t n := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro habs; exact absurd (Finset.mem_univ t) habs
    rw [hcap] at h
    dsimp [nuBuyMax]
    linarith
  · intro t n
    have h := hcs (.sellNonneg t n)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at h
    rw [sum_dep_ite_eq t n xSell] at h
    dsimp [nuSellMin]
    linarith
  · intro t n
    have h := hcs (.buyNonneg t n)
    rw [Matrix.mulVec, dotProduct, exactLPVar_sum_eq] at h
    simp only [A, exactLPMatrix, Matrix.of_apply, b, exactLPRHS, v₀, encodeExactLPVar,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero] at h
    rw [sum_dep_ite_eq t n xBuy] at h
    dsimp [nuBuyMin]
    linarith

end ExactLPKKTNecessity

end Papers.arxiv_2606_14050

end
