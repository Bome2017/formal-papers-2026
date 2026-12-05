module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Cao, Ruyong Feng, Yunfei Li, and
   Ruichen Qiu, "The Equivalence Problem for Generalized Airy Operators", arXiv:2607.00359 (v1),
   https://arxiv.org/abs/2607.00359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00359.DifferentialAction
public import Papers.arxiv_2607_00359.PuiseuxSolutions

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Formal Exponential-Puiseux Solutions, Wronskian Independence, and Solution Bases

This module formalizes the formal solution theory at infinity $x = \infty$ ($t = 1 / x$) for
generalized Airy operators $\mathcal{L} = P(\partial) + Q(x)$ of type $(n, m)$ with $nm \ne 0$
from `arXiv:2607.00359v1`:

1. **Transport recursion and existence of formal Puiseux factors (Lemma 2.3,
   `\label{LM:transport_recursion}`)**:
   `exists_twistedAiryEnd_eq_zero` proves that for every root $\eta \in \bigcup_{r \ge 1}
   k((t^{1/r}))$ of $P(Y) + Q(x) = 0$, setting $e = n / \gcd(n, m)$ and
   $\tau = \frac{(n - 1) m}{2 n}$, there exists a nonzero Puiseux series
   $h \in k((t^{1/(2e)}))$ of $t$-adic valuation $\mathrm{ord}_t(h) = \tau$ solving the twisted
   Airy equation $(P(\partial + \eta) + Q(x))(h) = 0$.
2. **Wronskian linear independence (Lemma 2.4, `\label{LM:linearlyindependent}`)**:
   `linearIndependent_expInt_mul_of_roots` proves that for pairwise distinct roots
   $\eta_1, \dots, \eta_n$ of $P(Y) + Q(x) = 0$ and nonzero solutions $h_1, \dots, h_n$ of
   $(P(\partial + \eta_i) + Q(x))(h_i) = 0$, the formal solutions
   $z_i = \exp(\int \eta_i\,dx)\, h_i \in \mathrm{ExpDiffExt}\; k$ are $k$-linearly independent
   by computing the leading $t$-adic asymptotics of the Bell-type logarithmic-derivative jets
   $\delta^r(z_i) / z_i$ and reducing the Wronskian determinant to a nonvanishing Vandermonde
   determinant.
3. **Basis of the solution space (Theorem 2.5, `\label{THM:basisofsolutions}`)**:
   `basisOfAiryRoots`, `coe_basisOfAiryRoots_apply`, and
   `exists_basis_solutionSubmodule_of_isGeneralizedAiryOfType` construct an explicit $k$-basis of
   `ExpDiffExt.solutionSubmodule L` of the form
   $z_i = \exp(\int \eta_i\,dx)\, h_i$ with $\eta_i \in k((t^{1/e}))$ and
   $h_i \in k((t^{1/(2e)}))$.

## Main declarations

- `exists_twistedAiryEnd_eq_zero`: existence of a nonzero solution $h \in k((t^{1/(2e)}))$ of
  $(P(\partial + \eta) + Q(x))(h) = 0$ with $\mathrm{ord}_t(h) = \frac{(n - 1) m}{2 n}$.
- `linearIndependent_expInt_mul_of_roots`: $k$-linear independence of
  $\exp(\int \eta_i\,dx)\, h_i$ via Wronskian and Vandermonde determinants.
- `basisOfAiryRoots`, `coe_basisOfAiryRoots_apply`,
  `exists_basis_solutionSubmodule_of_isGeneralizedAiryOfType`: explicit $k$-basis of
  `ExpDiffExt.solutionSubmodule L` for any generalized Airy operator $L$ of type $(n, m)$ with
  $nm \ne 0$.

## Source correspondence

In `equivalenceofAiryoperators.tex` (`arXiv:2607.00359v1`):

- Lemma 2.3, `\label{LM:transport_recursion}` (lines 297--406):
  `exists_twistedAiryEnd_eq_zero`.
- Lemma 2.4, `\label{LM:linearlyindependent}` (lines 408--497):
  `linearIndependent_expInt_mul_of_roots`.
- Theorem 2.5, `\label{THM:basisofsolutions}` (lines 500--509):
  `basisOfAiryRoots`, `coe_basisOfAiryRoots_apply`,
  `exists_basis_solutionSubmodule_of_isGeneralizedAiryOfType`.
-/

public section

noncomputable section

open scoped Polynomial LaurentSeries

namespace Papers.arxiv_2607_00359

open RatFunc TauCeti.puiseuxField

/-! ### 1. Valuation arithmetic helpers on `TauCeti.puiseuxField` -/

section ValuationHelpers

variable {k : Type*} [Field k]

private theorem withTop_coe_lt_add_of_lt_of_le {a b : ℚ} {x y : WithTop ℚ}
    (hx : (a : WithTop ℚ) < x) (hy : (b : WithTop ℚ) ≤ y) :
    ((a + b : ℚ) : WithTop ℚ) < x + y := by
  cases x with
  | top => simp
  | coe rx =>
    cases y with
    | top => simp
    | coe ry =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hx) (WithTop.coe_le_coe.mp hy)

private theorem single_zero_eq_algebraMap (a : k) :
    single k 0 a = algebraMap k (TauCeti.puiseuxField k) a := by
  have h1 : single k 0 (1 : k) = 1 := by
    apply Subtype.ext
    simp [coe_single]
  conv_lhs => rw [← mul_one a]
  rw [← algebraMap_mul_single, h1, mul_one]

private theorem addVal_single_ge (q : ℚ) (a : k) :
    (q : WithTop ℚ) ≤ addVal k (single k q a) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [addVal_single q ha]

private theorem addVal_mul_ge {a b : ℚ} {x y : TauCeti.puiseuxField k}
    (hx : (a : WithTop ℚ) ≤ addVal k x) (hy : (b : WithTop ℚ) ≤ addVal k y) :
    ((a + b : ℚ) : WithTop ℚ) ≤ addVal k (x * y) := by
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add hx hy

private theorem addVal_add_ge {c : ℚ} {x y : TauCeti.puiseuxField k}
    (hx : (c : WithTop ℚ) ≤ addVal k x) (hy : (c : WithTop ℚ) ≤ addVal k y) :
    (c : WithTop ℚ) ≤ addVal k (x + y) :=
  (le_min hx hy).trans ((addVal k).map_add x y)

private theorem addVal_sub_ge {c : ℚ} {x y : TauCeti.puiseuxField k}
    (hx : (c : WithTop ℚ) ≤ addVal k x) (hy : (c : WithTop ℚ) ≤ addVal k y) :
    (c : WithTop ℚ) ≤ addVal k (x - y) := by
  rw [sub_eq_add_neg]
  exact addVal_add_ge hx (by rwa [AddValuation.map_neg])

private theorem addVal_smul_ge {c : ℚ} (a : k) {x : TauCeti.puiseuxField k}
    (hx : (c : WithTop ℚ) ≤ addVal k x) :
    (c : WithTop ℚ) ≤ addVal k (a • x) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [Algebra.smul_def, AddValuation.map_mul, ← single_zero_eq_algebraMap, addVal_single 0 ha,
      WithTop.coe_zero, zero_add]
    exact hx

private theorem single_add (q : ℚ) (a b : k) :
    single k q (a + b) = single k q a + single k q b := by
  apply Subtype.ext
  simp [coe_single, HahnSeries.single_add]

private theorem single_mul_single (q₁ q₂ : ℚ) (a₁ a₂ : k) :
    single k q₁ a₁ * single k q₂ a₂ = single k (q₁ + q₂) (a₁ * a₂) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_single, coe_single, coe_single, HahnSeries.single_mul_single]

private theorem two_mul_sum_range_nat (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i : ℚ) = (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_sub_one, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Nat.cast_succ]
      ring

end ValuationHelpers

/-! ### 2. Transport equation and existence of formal Puiseux solutions (Lemma 2.3) -/

section TransportRecursion

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
private theorem exists_twistedAiryEnd_mul_single_mem_range_levelEmbedding {P Q : k[X]} {e : ℕ+}
    {η : TauCeti.puiseuxField k} (hη : η ∈ (levelEmbedding k e).range) (τ : ℚ)
    {v : TauCeti.puiseuxField k} (hv : v ∈ (levelEmbedding k e).range) :
    ∃ w ∈ (levelEmbedding k e).range,
      twistedAiryEnd P Q η (single k τ 1 * v) = single k τ 1 * w := by
  set S : Subalgebra k (TauCeti.puiseuxField k) := (levelEmbedding k e).range
  have hQ_mem : toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) ∈ S :=
    range_levelEmbedding_le_of_dvd (K := k) (one_dvd e)
      ⟨toLaurentInf k (algebraMap k[X] (RatFunc k) Q), by rw [toPuiseuxInf_def]; rfl⟩
  have h1_mem : single k 1 (algebraMap ℚ k (-τ)) ∈ S := by
    refine ⟨HahnSeries.single (e : ℤ) (algebraMap ℚ k (-τ)), ?_⟩
    apply Subtype.ext
    change
      (levelEmbedding k e (HahnSeries.single (e : ℤ) (algebraMap ℚ k (-τ))) : HahnSeries ℚ k) = _
    rw [coe_levelEmbedding, LaurentSeries.ramifiedEmbedding_single, coe_single]
    congr 1
    simp
  have hdx_mul : ∀ x ∈ S,
      dxDerivation k (single k τ 1 * x) =
        single k τ 1 * (single k 1 (algebraMap ℚ k (-τ)) * x + dxDerivation k x) := by
    intro x _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dxDerivation_single, Algebra.smul_def,
      mul_one]
    have hsplit : single k (τ + 1) (algebraMap ℚ k (-τ)) =
        single k τ 1 * single k 1 (algebraMap ℚ k (-τ)) := by
      rw [single_mul_single, one_mul]
    rw [hsplit]
    ring
  let D : Module.End k (TauCeti.puiseuxField k) :=
    (dxDerivation k).toLinearMap + LinearMap.mulLeft k η
  have hD_step : ∀ x ∈ S, ∃ y ∈ S, D (single k τ 1 * x) = single k τ 1 * y := by
    intro x hx
    refine ⟨single k 1 (algebraMap ℚ k (-τ)) * x + dxDerivation k x + η * x,
      S.add_mem (S.add_mem (S.mul_mem h1_mem hx) (dxDerivation_mem_range_levelEmbedding hx))
        (S.mul_mem hη hx), ?_⟩
    simp only [D, LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply, hdx_mul x hx]
    ring
  have hDpow : ∀ (j : ℕ) (x : TauCeti.puiseuxField k),
      x ∈ S → ∃ y ∈ S, (D ^ j) (single k τ 1 * x) = single k τ 1 * y := fun j ↦ by
    induction j with
    | zero =>
      intro x hx
      exact ⟨x, hx, by simp [one_apply_eq_self]⟩
    | succ j ih =>
      intro x hx
      obtain ⟨y, hy, hy_eq⟩ := ih x hx
      obtain ⟨z, hz, hz_eq⟩ := hD_step y hy
      refine ⟨z, hz, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hy_eq, hz_eq]
  have hP_step : ∃ wP ∈ S, (Polynomial.aeval D P) (single k τ 1 * v) = single k τ 1 * wP := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := ih₁
      obtain ⟨w₂, hw₂, hw₂_eq⟩ := ih₂
      refine ⟨w₁ + w₂, S.add_mem hw₁ hw₂, ?_⟩
      rw [map_add, LinearMap.add_apply, hw₁_eq, hw₂_eq, mul_add]
    | monomial j c =>
      obtain ⟨w_j, hw_j, hw_j_eq⟩ := hDpow j v hv
      refine ⟨c • w_j, S.smul_mem hw_j c, ?_⟩
      rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, hw_j_eq,
        mul_smul_comm]
  obtain ⟨wP, hwP, hwP_eq⟩ := hP_step
  refine ⟨wP + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) * v,
    S.add_mem hwP (S.mul_mem hQ_mem hv), ?_⟩
  rw [twistedAiryEnd_apply, hwP_eq]
  ring

omit [IsAlgClosed k] in
private theorem twistedAiryEnd_single_leading {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) {η : TauCeti.puiseuxField k}
    (hη : Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0)
    {c₀ : k}
    (hη_rem :
      ((-(m : ℚ) / (n : ℚ) + 1 / ((n / Nat.gcd n m : ℕ) : ℚ) : ℚ) : WithTop ℚ) ≤
        addVal k (η - single k (-(m : ℚ) / (n : ℚ)) c₀))
    (ρ : ℚ) (a : k) :
    let e : ℕ := n / Nat.gcd n m
    let τ : ℚ := ((n - 1 : ℕ) : ℚ) * (m : ℚ) / (2 * (n : ℚ))
    ((ρ - ((n - 1 : ℕ) : ℚ) * ((m : ℚ) / (n : ℚ)) + 1 + 1 / (e : ℚ) : ℚ) : WithTop ℚ) ≤
      addVal k (twistedAiryEnd P Q η (single k ρ a) -
        single k (ρ - ((n - 1 : ℕ) : ℚ) * ((m : ℚ) / (n : ℚ)) + 1)
          (algebraMap ℚ k (-(n : ℚ) * (ρ - τ)) * c₀ ^ (n - 1) * a)) := by
  intro e τ
  set q : ℕ := m / Nat.gcd n m
  have he : 0 < e :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
  have hq : 0 < q :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) (Nat.gcd_pos_of_pos_right n hm)
  have he_ne_rat : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)
  have hn_ne_rat : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hqn_eq : (q : ℚ) * (n : ℚ) = (m : ℚ) * (e : ℚ) := by
    have hnat : q * n = m * e := by
      calc
        q * n = q * (e * Nat.gcd n m) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n m)]
        _ = (q * Nat.gcd n m) * e := by ring
        _ = m * e := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n m)]
    exact_mod_cast hnat
  set μ : ℚ := (m : ℚ) / (n : ℚ)
  set δ : ℚ := 1 / (e : ℚ)
  have hμ_eq_div : μ = (q : ℚ) / (e : ℚ) := by
    rw [div_eq_div_iff hn_ne_rat he_ne_rat]
    linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_μ : δ ≤ μ := by
    rw [hμ_eq_div]
    have hq_ge : (1 : ℚ) ≤ (q : ℚ) := Nat.one_le_cast.mpr hq
    exact div_le_div_of_nonneg_right hq_ge (by positivity)
  have hη_rem_ge : ((-μ + δ : ℚ) : WithTop ℚ) ≤ addVal k (η - single k (-μ) c₀) := by
    simpa [μ, δ, neg_div] using hη_rem
  let D : Module.End k (TauCeti.puiseuxField k) :=
    (dxDerivation k).toLinearMap + LinearMap.mulLeft k η
  have hD_pow_succ : ∀ (j : ℕ) (x : TauCeti.puiseuxField k),
      (D ^ (j + 1)) x = dxDerivation k ((D ^ j) x) + η * (D ^ j) x := fun j x ↦ by
    rw [pow_succ', mul_apply_eq_comp]
    rfl
  have hD_lead : ∀ (j : ℕ) (σ : ℚ) (b : k),
      ((σ - (j : ℚ) * μ + δ : ℚ) : WithTop ℚ) ≤
        addVal k ((D ^ j) (single k σ b) - single k (σ - (j : ℚ) * μ) (c₀ ^ j * b)) := by
    intro j
    induction j with
    | zero =>
      intro σ b
      simp [one_apply_eq_self]
    | succ j ih =>
      intro σ b
      set α : ℚ := σ - (j : ℚ) * μ
      set d : k := c₀ ^ j * b
      set rem : TauCeti.puiseuxField k := (D ^ j) (single k σ b) - single k α d
      have hrem_ge : ((α + δ : ℚ) : WithTop ℚ) ≤ addVal k rem := ih σ b
      have hDj_eq : (D ^ j) (single k σ b) = single k α d + rem := by simp [rem]
      have hη_split : η = single k (-μ) c₀ + (η - single k (-μ) c₀) := by abel
      have hmul_lead :
          single k (-μ) c₀ * single k α d =
            single k (σ - ((j + 1 : ℕ) : ℚ) * μ) (c₀ ^ (j + 1) * b) := by
        rw [single_mul_single]
        congr 1
        · simp only [α, Nat.cast_succ]
          ring
        · simp only [d, pow_succ']
          ring
      have hdiff_eq :
          (D ^ (j + 1)) (single k σ b) -
              single k (σ - ((j + 1 : ℕ) : ℚ) * μ) (c₀ ^ (j + 1) * b) =
            dxDerivation k (single k α d) + dxDerivation k rem +
              single k (-μ) c₀ * rem + (η - single k (-μ) c₀) * single k α d +
              (η - single k (-μ) c₀) * rem := by
        rw [hD_pow_succ, hDj_eq, map_add]
        conv_lhs => rw [hη_split]
        rw [← hmul_lead]
        ring
      have hbase : σ - ((j + 1 : ℕ) : ℚ) * μ + δ = α - μ + δ := by
        simp only [α, Nat.cast_succ]
        ring
      rw [hdiff_eq, hbase]
      refine addVal_add_ge (addVal_add_ge (addVal_add_ge (addVal_add_ge ?_ ?_) ?_) ?_) ?_
      · rw [dxDerivation_single]
        refine le_trans ?_ (addVal_single_ge (α + 1) ((-α) • d))
        rw [WithTop.coe_le_coe]
        linarith
      · refine le_trans ?_ (addVal_add_one_le_addVal_dxDerivation rem)
        have h1 : ((α - μ + δ : ℚ) : WithTop ℚ) ≤ ((α + δ : ℚ) : WithTop ℚ) + 1 := by
          have hle : ((α - μ + δ : ℚ) : WithTop ℚ) ≤ ((α + δ : ℚ) : WithTop ℚ) :=
            WithTop.coe_le_coe.mpr (by linarith)
          exact le_add_of_le_of_nonneg hle zero_le_one
        exact le_trans h1 (add_le_add_left hrem_ge 1)
      · have h := addVal_mul_ge (addVal_single_ge (-μ) c₀) hrem_ge
        refine le_trans ?_ h
        exact WithTop.coe_le_coe.mpr (by linarith)
      · have h := addVal_mul_ge hη_rem_ge (addVal_single_ge α d)
        refine le_trans ?_ h
        exact WithTop.coe_le_coe.mpr (by linarith)
      · refine le_trans ?_ (addVal_mul_ge hη_rem_ge hrem_ge)
        rw [WithTop.coe_le_coe]
        linarith
  let S : ℕ → ℚ → k := fun j σ ↦ ∑ i ∈ Finset.range j, algebraMap ℚ k (-(σ - (i : ℚ) * μ))
  have hΔ_lead : ∀ (j : ℕ) (σ : ℚ) (b : k),
      ((σ - ((j - 1 : ℕ) : ℚ) * μ + 1 + δ : ℚ) : WithTop ℚ) ≤
        addVal k (((D ^ j) (single k σ b) - η ^ j * single k σ b) -
          single k (σ - ((j - 1 : ℕ) : ℚ) * μ + 1) (c₀ ^ (j - 1) * S j σ * b)) := by
    intro j
    induction j with
    | zero =>
      intro σ b
      simp [S, one_apply_eq_self]
    | succ j ih =>
      intro σ b
      have hrec :
          (D ^ (j + 1)) (single k σ b) - η ^ (j + 1) * single k σ b =
            dxDerivation k ((D ^ j) (single k σ b)) +
              η * ((D ^ j) (single k σ b) - η ^ j * single k σ b) := by
        rw [hD_pow_succ, pow_succ']
        ring
      have hS_succ : S (j + 1) σ = S j σ + algebraMap ℚ k (-(σ - (j : ℚ) * μ)) :=
        Finset.sum_range_succ _ j
      set r_j : TauCeti.puiseuxField k :=
        (D ^ j) (single k σ b) - single k (σ - (j : ℚ) * μ) (c₀ ^ j * b)
      have hdx_split :
          dxDerivation k ((D ^ j) (single k σ b)) =
            single k (σ - (j : ℚ) * μ + 1) (c₀ ^ j * algebraMap ℚ k (-(σ - (j : ℚ) * μ)) * b) +
              dxDerivation k r_j := by
        have hDj_eq : (D ^ j) (single k σ b) =
            single k (σ - (j : ℚ) * μ) (c₀ ^ j * b) + r_j := by simp [r_j]
        rw [hDj_eq, map_add, dxDerivation_single]
        congr 1
        · congr 1
          rw [Algebra.smul_def]
          ring
      have hdx_rem_ge :
          ((σ - (j : ℚ) * μ + 1 + δ : ℚ) : WithTop ℚ) ≤ addVal k (dxDerivation k r_j) := by
        refine le_trans ?_ (addVal_add_one_le_addVal_dxDerivation r_j)
        have h1 : ((σ - (j : ℚ) * μ + 1 + δ : ℚ) : WithTop ℚ) ≤
            ((σ - (j : ℚ) * μ + δ : ℚ) : WithTop ℚ) + 1 := by
          rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
          linarith
        exact le_trans h1 (add_le_add_left (hD_lead j σ b) 1)
      cases j with
      | zero =>
        rw [hrec, hdx_split, hS_succ]
        simp only [S, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
          Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul, one_apply_eq_self]
        rw [sub_self, mul_zero, add_zero, add_sub_cancel_left]
        rw [Nat.cast_zero, zero_mul, sub_zero] at hdx_rem_ge
        exact hdx_rem_ge
      | succ r =>
        set E_r : TauCeti.puiseuxField k :=
          ((D ^ (r + 1)) (single k σ b) - η ^ (r + 1) * single k σ b) -
            single k (σ - (r : ℚ) * μ + 1) (c₀ ^ r * S (r + 1) σ * b)
        have hEr_ge :
            ((σ - (r : ℚ) * μ + 1 + δ : ℚ) : WithTop ℚ) ≤ addVal k E_r := by
          have h_ih := ih σ b
          rw [Nat.add_sub_cancel] at h_ih
          exact h_ih
        have hΔ_eq :
            (D ^ (r + 1)) (single k σ b) - η ^ (r + 1) * single k σ b =
              single k (σ - (r : ℚ) * μ + 1) (c₀ ^ r * S (r + 1) σ * b) + E_r := by
          simp [E_r]
        have hη_split : η = single k (-μ) c₀ + (η - single k (-μ) c₀) := by abel
        have hmul_lead :
            single k (-μ) c₀ *
                single k (σ - (r : ℚ) * μ + 1) (c₀ ^ r * S (r + 1) σ * b) =
              single k (σ - ((r + 1 : ℕ) : ℚ) * μ + 1)
                (c₀ ^ (r + 1) * S (r + 1) σ * b) := by
          rw [single_mul_single]
          congr 1
          · simp only [Nat.cast_succ]
            ring
          · rw [pow_succ']
            ring
        have htot_eq :
            ((D ^ (r + 2)) (single k σ b) - η ^ (r + 2) * single k σ b) -
                single k (σ - ((r + 1 : ℕ) : ℚ) * μ + 1)
                  (c₀ ^ (r + 1) * S (r + 2) σ * b) =
              dxDerivation k r_j + single k (-μ) c₀ * E_r +
                (η - single k (-μ) c₀) *
                  single k (σ - (r : ℚ) * μ + 1) (c₀ ^ r * S (r + 1) σ * b) +
                (η - single k (-μ) c₀) * E_r := by
          rw [hrec, hdx_split, hΔ_eq, hS_succ]
          conv_lhs => rw [hη_split]
          rw [mul_add, add_mul, hmul_lead, mul_add, add_mul, add_mul, single_add]
          abel
        rw [Nat.add_sub_cancel, htot_eq]
        refine addVal_add_ge (addVal_add_ge (addVal_add_ge hdx_rem_ge ?_) ?_) ?_
        · refine le_trans ?_ (addVal_mul_ge (addVal_single_ge (-μ) c₀) hEr_ge)
          rw [WithTop.coe_le_coe, Nat.cast_succ]
          linarith
        · refine le_trans ?_ (addVal_mul_ge hη_rem_ge (addVal_single_ge _ _))
          rw [WithTop.coe_le_coe, Nat.cast_succ]
          linarith
        · refine le_trans ?_ (addVal_mul_ge hη_rem_ge hEr_ge)
          rw [WithTop.coe_le_coe, Nat.cast_succ]
          linarith
  have hΔ_lt_n : ∀ {j : ℕ}, j < n → ∀ (σ : ℚ) (b : k),
      ((σ - ((n - 1 : ℕ) : ℚ) * μ + 1 + δ : ℚ) : WithTop ℚ) ≤
        addVal k ((D ^ j) (single k σ b) - η ^ j * single k σ b) := by
    intro j hj σ b
    cases j with
    | zero => simp [one_apply_eq_self]
    | succ r =>
      have hsplit :
          (D ^ (r + 1)) (single k σ b) - η ^ (r + 1) * single k σ b =
            single k (σ - (r : ℚ) * μ + 1) (c₀ ^ r * S (r + 1) σ * b) +
              (((D ^ (r + 1)) (single k σ b) - η ^ (r + 1) * single k σ b) -
                single k (σ - (r : ℚ) * μ + 1) (c₀ ^ r * S (r + 1) σ * b)) := by abel
      have hr_le : (r : ℚ) + 1 ≤ ((n - 1 : ℕ) : ℚ) := by
        have hnat : r + 1 ≤ n - 1 := by omega
        exact_mod_cast hnat
      have hbound : σ - ((n - 1 : ℕ) : ℚ) * μ + 1 + δ ≤ σ - (r : ℚ) * μ + 1 := by
        have hmul : ((r : ℚ) + 1) * μ ≤ ((n - 1 : ℕ) : ℚ) * μ :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
        linarith
      have h_lead := hΔ_lead (r + 1) σ b
      rw [Nat.add_sub_cancel] at h_lead
      rw [hsplit]
      refine addVal_add_ge ?_ ?_
      · exact (WithTop.coe_le_coe.mpr hbound).trans (addVal_single_ge _ _)
      · exact (WithTop.coe_le_coe.mpr (by linarith)).trans h_lead
  have hSn_eval : S n ρ = algebraMap ℚ k (-(n : ℚ) * (ρ - τ)) := by
    dsimp only [S]
    rw [← map_sum]
    congr 1
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hsum := two_mul_sum_range_nat n
    have hτ_mul : (n : ℚ) * τ = ((n - 1 : ℕ) : ℚ) * (m : ℚ) / 2 := by
      dsimp only [τ]
      field_simp
    have hμ_mul : ((n - 1 : ℕ) : ℚ) * (m : ℚ) / 2 =
        (∑ i ∈ Finset.range n, (i : ℚ)) * μ := by
      calc
        ((n - 1 : ℕ) : ℚ) * (m : ℚ) / 2 =
            ((n : ℚ) * ((n - 1 : ℕ) : ℚ)) * ((m : ℚ) / (n : ℚ)) / 2 := by
          field_simp
        _ = (2 * ∑ i ∈ Finset.range n, (i : ℚ)) * μ / 2 := by
          rw [hsum]
        _ = (∑ i ∈ Finset.range n, (i : ℚ)) * μ := by ring
    linarith
  have hPnat : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
  have hP_split :
      P = Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    conv_lhs =>
      rw [P.as_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
        hP.leadingCoeff, add_comm]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
      rw [hPnat]
  have hP_D :
      (Polynomial.aeval D P) (single k ρ a) =
        (D ^ n) (single k ρ a) +
          ∑ j ∈ Finset.range n, P.coeff j • (D ^ j) (single k ρ a) := by
    conv_lhs => rw [hP_split]
    simp [map_add, map_sum, Polynomial.aeval_C, Module.algebraMap_end_apply]
  have hP_η :
      Polynomial.aeval η P =
        η ^ n + ∑ j ∈ Finset.range n, P.coeff j • η ^ j := by
    conv_lhs => rw [hP_split]
    simp [map_add, map_sum, Polynomial.aeval_C, Algebra.smul_def]
  have hcancel :
      (η ^ n + ∑ j ∈ Finset.range n, P.coeff j • η ^ j +
        toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q)) * single k ρ a = 0 := by
    rw [← hP_η, hη, zero_mul]
  have htot :
      twistedAiryEnd P Q η (single k ρ a) =
        ((D ^ n) (single k ρ a) - η ^ n * single k ρ a) +
          ∑ j ∈ Finset.range n, P.coeff j • ((D ^ j) (single k ρ a) - η ^ j * single k ρ a) := by
    have hsum_sub :
        ∑ j ∈ Finset.range n, P.coeff j • ((D ^ j) (single k ρ a) - η ^ j * single k ρ a) =
          (∑ j ∈ Finset.range n, P.coeff j • (D ^ j) (single k ρ a)) -
            (∑ j ∈ Finset.range n, P.coeff j • η ^ j) * single k ρ a := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc]
    rw [twistedAiryEnd_apply, hP_D, hsum_sub, ← sub_zero (_ + _), ← hcancel]
    ring
  change ((ρ - ((n - 1 : ℕ) : ℚ) * μ + 1 + δ : ℚ) : WithTop ℚ) ≤
    addVal k (twistedAiryEnd P Q η (single k ρ a) -
      single k (ρ - ((n - 1 : ℕ) : ℚ) * μ + 1)
        (algebraMap ℚ k (-(n : ℚ) * (ρ - τ)) * c₀ ^ (n - 1) * a))
  rw [htot, add_sub_right_comm]
  refine addVal_add_ge ?_ (AddValuation.map_le_sum (addVal k) fun j hj ↦ ?_)
  · have h := hΔ_lead n ρ a
    rw [hSn_eval, mul_comm (c₀ ^ (n - 1))] at h
    exact h
  · exact addVal_smul_ge (P.coeff j) (hΔ_lt_n (Finset.mem_range.mp hj) ρ a)

private noncomputable def transportPartialCoeffs (P Q : k[X]) (n m : ℕ)
    (η : TauCeti.puiseuxField k) (c₀ : k) : ℕ → ℕ → k :=
  let e : ℕ := n / Nat.gcd n m
  let τ : ℚ := ((n - 1 : ℕ) : ℚ) * (m : ℚ) / (2 * (n : ℚ))
  let expH : ℕ → ℚ := fun j ↦ τ + (j : ℚ) / (e : ℚ)
  let expR : ℕ → ℚ := fun j ↦ -τ + 1 + (j : ℚ) / (e : ℚ)
  let κ : ℕ → k := fun j ↦ algebraMap ℚ k (-(n : ℚ) * (((j + 1 : ℕ) : ℚ) / (e : ℚ))) * c₀ ^ (n - 1)
  Nat.rec
    (fun j ↦ if j = 0 then 1 else 0)
    (fun N prev j ↦
      if j = N + 1 then
        -((twistedAiryEnd P Q η
            (∑ i ∈ Finset.range (N + 1), single k (expH i) (prev i)) :
              HahnSeries ℚ k).coeff (expR (N + 1))) / κ N
      else prev j)

omit [IsAlgClosed k] in
private theorem transportPartialCoeffs_of_le (P Q : k[X]) (n m : ℕ)
    (η : TauCeti.puiseuxField k) (c₀ : k) {N j : ℕ} (hj : j ≤ N) :
    transportPartialCoeffs P Q n m η c₀ N j = transportPartialCoeffs P Q n m η c₀ j j := by
  induction N with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rfl
    · have hne : j ≠ N + 1 := by omega
      simp only [transportPartialCoeffs, hne, ↓reduceIte]
      exact ih (by omega)

omit [IsAlgClosed k] in
private theorem tendsto_twistedAiryEnd_eq_zero (P Q : k[X]) (η : TauCeti.puiseuxField k)
    (approx : ℕ → TauCeti.puiseuxField k) (h : TauCeti.puiseuxField k)
    (τ : ℚ) (e : ℕ) (he : 0 < e) (mR_e : ℕ → ℤ)
    (hmR : ∀ N : ℕ, -τ + 1 + ((N : ℚ) / (e : ℚ)) ≤ τ + ((mR_e (N + 1) : ℚ) / (e : ℚ)))
    (hh_sub_approx : ∀ N : ℕ,
      ((τ + ((N + 1 : ℕ) : ℚ) / (e : ℚ) : ℚ) : WithTop ℚ) ≤ addVal k (h - approx N))
    (happrox_val : ∀ N : ℕ,
      ((τ + ((mR_e (N + 1) : ℚ) / (e : ℚ)) : ℚ) : WithTop ℚ) ≤
        addVal k (twistedAiryEnd P Q η (approx N))) :
    twistedAiryEnd P Q η h = 0 := by
  have he_pos_rat : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr he
  have h_tendsto_h : Filter.Tendsto approx Filter.atTop (nhds h) := by
    rw [tendsto_iff_addVal_sub]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((B - τ) * (e : ℚ))
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [show approx N - h = -(h - approx N) from (neg_sub h (approx N)).symm,
      AddValuation.map_neg]
    have hN_cast : (N₀ : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hN
    have hB_lt : B < τ + ((N + 1 : ℕ) : ℚ) / (e : ℚ) := by
      have h1 : B - τ < (N₀ : ℚ) / (e : ℚ) := (lt_div_iff₀ he_pos_rat).mpr hN₀
      have h2 : (N₀ : ℚ) / (e : ℚ) ≤ ((N + 1 : ℕ) : ℚ) / (e : ℚ) := by
        apply div_le_div_of_nonneg_right _ he_pos_rat.le
        push_cast
        linarith
      linarith
    exact le_trans (WithTop.coe_le_coe.mpr hB_lt.le) (hh_sub_approx N)
  have h_tendsto_y :
      Filter.Tendsto (fun N ↦ twistedAiryEnd P Q η (approx N)) Filter.atTop
        (nhds (twistedAiryEnd P Q η h)) :=
    (continuous_twistedAiryEnd P Q η).continuousAt.tendsto.comp h_tendsto_h
  have h_tendsto_zero :
      Filter.Tendsto (fun N ↦ twistedAiryEnd P Q η (approx N)) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_addVal_sub]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((B + τ - 1) * (e : ℚ))
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [sub_zero]
    have hN_cast : (N₀ : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hN
    have hB_lt : B < τ + ((mR_e (N + 1) : ℚ) / (e : ℚ)) := by
      have h1 : B + τ - 1 < (N₀ : ℚ) / (e : ℚ) := (lt_div_iff₀ he_pos_rat).mpr hN₀
      have h2 : (N₀ : ℚ) / (e : ℚ) ≤ (N : ℚ) / (e : ℚ) :=
        div_le_div_of_nonneg_right hN_cast he_pos_rat.le
      have h3 := hmR N
      linarith
    exact le_trans (WithTop.coe_le_coe.mpr hB_lt.le) (happrox_val N)
  exact tendsto_nhds_unique h_tendsto_y h_tendsto_zero

private theorem exists_twistedAiryEnd_eq_zero_aux {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) {η : TauCeti.puiseuxField k}
    (hη : Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0) :
    let e : ℕ := n / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
    let τ : ℚ := ((n - 1 : ℕ) : ℚ) * (m : ℚ) / (2 * (n : ℚ))
    ∃ h : TauCeti.puiseuxField k,
      h ≠ 0 ∧ h ∈ (levelEmbedding k ⟨2 * e, by omega⟩).range ∧
        addVal k h = (τ : WithTop ℚ) ∧ twistedAiryEnd P Q η h = 0 := by
  intro e he τ
  set q : ℕ := m / Nat.gcd n m
  set ep : ℕ+ := ⟨e, he⟩
  set e2 : ℕ+ := ⟨2 * e, by omega⟩
  have he_ne_rat : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)
  have hn_ne_rat : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have he2_val : ((e2 : ℕ) : ℚ) = 2 * (e : ℚ) := by
    have hval : (e2 : ℕ) = 2 * e := rfl
    rw [hval]
    push_cast
    ring
  have he2_ne_rat : ((e2 : ℕ) : ℚ) ≠ 0 := by
    rw [he2_val]
    exact mul_ne_zero two_ne_zero he_ne_rat
  have hqn_eq : (q : ℚ) * (n : ℚ) = (m : ℚ) * (e : ℚ) := by
    have hnat : q * n = m * e := by
      calc
        q * n = q * (e * Nat.gcd n m) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n m)]
        _ = (q * Nat.gcd n m) * e := by ring
        _ = m * e := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n m)]
    exact_mod_cast hnat
  set μ : ℚ := (m : ℚ) / (n : ℚ)
  set δ : ℚ := 1 / (e : ℚ)
  obtain ⟨w, ⟨_, hη_eq⟩, -⟩ := existsUnique_puiseuxUnit_of_isRoot hP hPn hQm hn hm hη
  set c₀ : k := PowerSeries.constantCoeff (w : PowerSeries k)
  have hc₀_ne : c₀ ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mp w.isUnit).ne_zero
  have hη_lead := addVal_sub_single_ge_of_puiseuxUnit (k := k) hn hm w
  dsimp only at hη_lead
  have hη_fold :
      single k (-(q : ℚ) / (e : ℚ)) 1 *
        levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)) = η :=
    hη_eq.symm
  rw [hη_fold] at hη_lead
  have hη_ep : η ∈ (levelEmbedding k ep).range := by
    refine ⟨HahnSeries.single (-(q : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k), ?_⟩
    rw [hη_eq, map_mul]
    congr 1
    apply Subtype.ext
    change (levelEmbedding k ep (HahnSeries.single (-(q : ℤ)) 1) : HahnSeries ℚ k) = _
    rw [coe_levelEmbedding, LaurentSeries.ramifiedEmbedding_single, coe_single]
    simp only [ep, neg_div, Int.cast_neg, Int.cast_natCast]
    rfl
  have hτ_double : ((n - 1 : ℕ) : ℚ) * μ = 2 * τ := by
    dsimp only [μ, τ]
    field_simp
  have hn_sub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
  have hτ_z : τ = (((n - 1) * q : ℤ) : ℚ) / (e2 : ℕ) := by
    dsimp only [τ]
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hn_ne_rat) he2_ne_rat, he2_val]
    push_cast
    rw [hn_sub]
    nlinarith
  let expH : ℕ → ℚ := fun j ↦ τ + (j : ℚ) / (e : ℚ)
  let expR : ℕ → ℚ := fun j ↦ -τ + 1 + (j : ℚ) / (e : ℚ)
  let mR_e : ℕ → ℤ := fun j ↦ -((n - 1) * q : ℤ) + (e : ℤ) + (j : ℤ)
  have hexp_shift : ∀ j : ℕ, expH j - ((n - 1 : ℕ) : ℚ) * μ + 1 = expR j := fun j ↦ by
    dsimp only [expH, expR]
    linarith
  have hexpR_e : ∀ j : ℕ, expR j = τ + ((mR_e j : ℚ) / (e : ℚ)) := fun j ↦ by
    dsimp only [expR, mR_e]
    rw [hτ_z, he2_val]
    push_cast
    field_simp
    ring
  let κ : ℕ → k := fun j ↦ algebraMap ℚ k (-(n : ℚ) * (((j + 1 : ℕ) : ℚ) / (e : ℚ))) * c₀ ^ (n - 1)
  have hκ_ne : ∀ j : ℕ, κ j ≠ 0 := fun j ↦
    mul_ne_zero
      ((map_ne_zero_iff _ (algebraMap ℚ k).injective).mpr
        (mul_ne_zero (neg_ne_zero.mpr hn_ne_rat) (div_ne_zero (by positivity) he_ne_rat)))
      (pow_ne_zero _ hc₀_ne)
  let b : ℕ → k := fun j ↦ transportPartialCoeffs P Q n m η c₀ j j
  have hb_zero : b 0 = 1 := rfl
  let approx : ℕ → TauCeti.puiseuxField k := fun N ↦
    ∑ j ∈ Finset.range (N + 1), single k (expH j) (b j)
  have happrox_zero : approx 0 = single k τ 1 := by
    simp [approx, expH, hb_zero]
  have happrox_succ : ∀ N : ℕ,
      approx (N + 1) = approx N + single k (expH (N + 1)) (b (N + 1)) := fun N ↦ by
    simp [approx, Finset.sum_range_succ]
  have hb_succ_eq : ∀ N : ℕ,
      b (N + 1) =
        -((twistedAiryEnd P Q η (approx N) : HahnSeries ℚ k).coeff (expR (N + 1))) / κ N := by
    intro N
    have hsum_eq :
        ∑ i ∈ Finset.range (N + 1), single k (expH i) (transportPartialCoeffs P Q n m η c₀ N i) =
          approx N := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [transportPartialCoeffs_of_le P Q n m η c₀
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    dsimp only [b]
    simp only [transportPartialCoeffs, ↓reduceIte]
    exact congrArg (fun x ↦ -((twistedAiryEnd P Q η x : HahnSeries ℚ k).coeff (expR (N + 1))) / κ N)
      hsum_eq
  let U_N : ℕ → LaurentSeries k := fun N ↦
    ∑ j ∈ Finset.range (N + 1), HahnSeries.single (j : ℤ) (b j)
  let uApprox : ℕ → TauCeti.puiseuxField k := fun N ↦ levelEmbedding k ep (U_N N)
  have happrox_eq_mul : ∀ N : ℕ, approx N = single k τ 1 * uApprox N := by
    intro N
    dsimp only [approx, uApprox, U_N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_single, coe_levelEmbedding,
      LaurentSeries.ramifiedEmbedding_single, coe_single, HahnSeries.single_mul_single, one_mul]
    congr 1
  have happrox_val : ∀ N : ℕ,
      ((τ + ((mR_e (N + 1) : ℚ) / (e : ℚ)) : ℚ) : WithTop ℚ) ≤
        addVal k (twistedAiryEnd P Q η (approx N)) := by
    intro N
    induction N with
    | zero =>
      rw [happrox_zero]
      have h0 := twistedAiryEnd_single_leading hP hPn hn hm hη hη_lead.2 τ 1
      dsimp only at h0
      have hcoef0 : algebraMap ℚ k (-(n : ℚ) * (τ - τ)) * c₀ ^ (n - 1) * (1 : k) = 0 := by simp
      have hsing0 :
          single k (τ - ((n - 1 : ℕ) : ℚ) * ((m : ℚ) / (n : ℚ)) + 1) (0 : k) = 0 := by
        apply Subtype.ext
        rw [coe_single, map_zero]
        rfl
      rw [hcoef0, hsing0, sub_zero] at h0
      refine le_trans ?_ h0
      rw [WithTop.coe_le_coe]
      dsimp only [mR_e]
      have heq_0 : τ + (((-((n - 1) * q : ℤ) + (e : ℤ) + ((0 + 1 : ℕ) : ℤ) : ℤ) : ℚ) / (e : ℚ)) =
          τ - ((n - 1 : ℕ) : ℚ) * ((m : ℚ) / (n : ℚ)) + 1 + 1 / (e : ℚ) := by
        rw [hτ_z, he2_val]
        push_cast
        rw [hn_sub]
        field_simp
        nlinarith
      linarith
    | succ N ih =>
      rw [happrox_eq_mul N] at ih
      obtain ⟨wN, hwN_mem, hyN_eq⟩ :=
        exists_twistedAiryEnd_mul_single_mem_range_levelEmbedding (P := P) (Q := Q)
          hη_ep τ ⟨U_N N, rfl⟩
      obtain ⟨fN, hfN⟩ := hwN_mem
      change levelEmbedding k ep fN = wN at hfN
      change twistedAiryEnd P Q η (single k τ 1 * uApprox N) = single k τ 1 * wN at hyN_eq
      rw [hyN_eq] at ih
      have hwN_val :
          ((((mR_e (N + 1) : ℤ) : ℚ) / ((ep : ℕ) : ℚ) : ℚ) : WithTop ℚ) ≤
            addVal k (levelEmbedding k ep fN) := by
        rw [hfN]
        have hmul_val :
            addVal k (single k τ 1 * wN) = (τ : WithTop ℚ) + addVal k wN := by
          rw [AddValuation.map_mul, addVal_single τ one_ne_zero]
        rw [hmul_val] at ih
        cases hq : addVal k wN with
        | top => simp
        | coe q =>
          rw [hq, ← WithTop.coe_add, WithTop.coe_le_coe] at ih
          rw [WithTop.coe_le_coe]
          have hep_val : ((ep : ℕ) : ℚ) = (e : ℚ) := rfl
          rw [hep_val]
          linarith
      have hfN_ord : ((mR_e (N + 1) : ℤ) : WithTop ℤ) ≤ fN.orderTop :=
        (div_le_addVal_levelEmbedding_iff ep fN (mR_e (N + 1))).mp hwN_val
      have hlead_N1 :=
        twistedAiryEnd_single_leading hP hPn hn hm hη hη_lead.2 (expH (N + 1)) (b (N + 1))
      dsimp only at hlead_N1
      have hexp_diff : expH (N + 1) - τ = ((N + 1 : ℕ) : ℚ) / (e : ℚ) := by
        dsimp only [expH]
        ring
      rw [hexp_shift (N + 1), hexp_diff] at hlead_N1
      set tailN : TauCeti.puiseuxField k :=
        twistedAiryEnd P Q η (single k (expH (N + 1)) (b (N + 1))) -
          single k (expR (N + 1)) (κ N * b (N + 1))
      have htailN_ge : ((expR (N + 1) + δ : ℚ) : WithTop ℚ) ≤ addVal k tailN := hlead_N1
      let gN : LaurentSeries k := fN + HahnSeries.single (mR_e (N + 1)) (κ N * b (N + 1))
      have hgN_single :
          single k τ 1 * levelEmbedding k ep gN =
            twistedAiryEnd P Q η (approx N) + single k (expR (N + 1)) (κ N * b (N + 1)) := by
        rw [happrox_eq_mul N, hyN_eq, ← hfN]
        dsimp only [gN]
        rw [map_add, mul_add]
        congr 1
        apply Subtype.ext
        rw [Subalgebra.coe_mul, coe_single, coe_levelEmbedding,
          LaurentSeries.ramifiedEmbedding_single, HahnSeries.single_mul_single, one_mul,
          coe_single, hexpR_e (N + 1)]
        rfl
      have hcancel_gN : gN.coeff (mR_e (N + 1)) = 0 := by
        have hcoeff_eq :
            ((twistedAiryEnd P Q η (approx N) +
              single k (expR (N + 1)) (κ N * b (N + 1)) : TauCeti.puiseuxField k) :
                HahnSeries ℚ k).coeff (expR (N + 1)) = 0 := by
          rw [Subalgebra.coe_add, HahnSeries.coeff_add, coe_single, HahnSeries.coeff_single_same,
            hb_succ_eq N, mul_div_cancel₀ _ (hκ_ne N), add_neg_cancel]
        have hcoeff_gN :
            ((single k τ 1 * levelEmbedding k ep gN : TauCeti.puiseuxField k) :
              HahnSeries ℚ k).coeff (expR (N + 1)) = gN.coeff (mR_e (N + 1)) := by
          have hep_val : ((ep : ℕ) : ℚ) = (e : ℚ) := rfl
          rw [Subalgebra.coe_mul, coe_single, HahnSeries.coeff_single_mul, one_mul,
            hexpR_e (N + 1), add_sub_cancel_left, coe_levelEmbedding, ← hep_val,
            LaurentSeries.coeff_ramifiedEmbedding_intCast_div]
        have hcongr :=
          congrArg (fun x : TauCeti.puiseuxField k ↦ (x : HahnSeries ℚ k).coeff (expR (N + 1)))
            hgN_single
        rw [← hcoeff_gN, hcongr, hcoeff_eq]
      have hgN_ord : ((mR_e (N + 2) : ℤ) : WithTop ℤ) ≤ gN.orderTop := by
        by_contra! hlt
        obtain ⟨z, hz_eq⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        have hz_lt : z < mR_e (N + 2) := by
          rw [← hz_eq, WithTop.coe_lt_coe] at hlt
          exact hlt
        have hg_ne : gN ≠ 0 := fun h0 ↦ by simp [h0] at hz_eq
        have hlc : gN.coeff z ≠ 0 := by
          have hord_eq : gN.order = z := by
            rw [← WithTop.coe_inj, HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, hz_eq]
          rw [← hord_eq, ← HahnSeries.leadingCoeff_eq]
          exact HahnSeries.leadingCoeff_ne_zero.mpr hg_ne
        apply hlc
        have hz_le : z ≤ mR_e (N + 1) := by
          dsimp only [mR_e] at hz_lt ⊢
          omega
        rcases lt_or_eq_of_le hz_le with hlt' | hzeq
        · dsimp only [gN]
          rw [HahnSeries.coeff_add,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt') hfN_ord),
            HahnSeries.coeff_single_of_ne (ne_of_lt hlt'), add_zero]
        · rw [hzeq]
          exact hcancel_gN
      have hgN_val :
          ((τ + ((mR_e (N + 2) : ℚ) / (e : ℚ)) : ℚ) : WithTop ℚ) ≤
            addVal k (twistedAiryEnd P Q η (approx N) +
              single k (expR (N + 1)) (κ N * b (N + 1))) := by
        rw [← hgN_single, AddValuation.map_mul, addVal_single τ one_ne_zero, WithTop.coe_add]
        have hval := (div_le_addVal_levelEmbedding_iff ep gN (mR_e (N + 2))).mpr hgN_ord
        dsimp only [ep] at hval
        exact add_le_add_right hval _
      have hsplit_next :
          twistedAiryEnd P Q η (approx (N + 1)) =
            (twistedAiryEnd P Q η (approx N) +
              single k (expR (N + 1)) (κ N * b (N + 1))) + tailN := by
        rw [happrox_succ, map_add]
        dsimp only [tailN]
        ring
      rw [hsplit_next]
      refine addVal_add_ge hgN_val (le_trans ?_ htailN_ge)
      rw [WithTop.coe_le_coe, hexpR_e (N + 1)]
      dsimp only [mR_e, δ]
      push_cast
      field_simp
      linarith
  let U : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk b)
  let H : LaurentSeries k :=
    HahnSeries.single ((n - 1) * q : ℤ) 1 * LaurentSeries.expand k 2 U
  let h : TauCeti.puiseuxField k := levelEmbedding k e2 H
  have hh_eq_mul : h = single k τ 1 * levelEmbedding k ep U := by
    apply Subtype.ext
    have he2_eq : e2 = ep * 2 := Subtype.ext (by change 2 * e = e * 2; ring)
    dsimp only [h, H]
    rw [coe_levelEmbedding, map_mul, LaurentSeries.ramifiedEmbedding_single, Subalgebra.coe_mul,
      coe_single, coe_levelEmbedding, he2_eq, LaurentSeries.ramifiedEmbedding_expand,
      ← he2_eq, hτ_z]
  have hh_sub_approx : ∀ N : ℕ,
      ((τ + ((N + 1 : ℕ) : ℚ) / (e : ℚ) : ℚ) : WithTop ℚ) ≤ addVal k (h - approx N) := by
    intro N
    have hdiff_ord : (((N + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (U - U_N N).orderTop := by
      by_contra! hlt
      obtain ⟨z, hz_eq⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hz_lt : z < (N + 1 : ℕ) := by
        rw [← hz_eq, WithTop.coe_lt_coe] at hlt
        exact hlt
      have hne0 : U - U_N N ≠ 0 := fun h0 ↦ by simp [h0] at hz_eq
      have hlc : (U - U_N N).coeff z ≠ 0 := by
        have hord_eq : (U - U_N N).order = z := by
          rw [← WithTop.coe_inj, HahnSeries.order_eq_orderTop_of_ne_zero hne0, hz_eq]
        rw [← hord_eq, ← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hne0
      apply hlc
      rw [HahnSeries.coeff_sub, sub_eq_zero]
      by_cases hz_nonneg : 0 ≤ z
      · lift z to ℕ using hz_nonneg
        have hj_lt : z < N + 1 := Int.ofNat_lt.mp hz_lt
        dsimp only [U, U_N]
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, HahnSeries.coeff_sum,
          Finset.sum_eq_single z]
        · rw [HahnSeries.coeff_single_same]
        · intro i _ hij
          rw [HahnSeries.coeff_single_of_ne (by omega)]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hj_lt))
      · push Not at hz_nonneg
        have hU_zero : U.coeff z = 0 := by
          dsimp only [U]
          rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
          rintro ⟨j, hj⟩
          have hj_eq : (j : ℤ) = z := hj
          omega
        rw [hU_zero]
        dsimp only [U_N]
        rw [HahnSeries.coeff_sum, Finset.sum_eq_zero]
        intro i _
        rw [HahnSeries.coeff_single_of_ne (by omega)]
    rw [hh_eq_mul, happrox_eq_mul N, ← mul_sub, AddValuation.map_mul,
      addVal_single τ one_ne_zero, WithTop.coe_add, ← map_sub]
    have hval := (div_le_addVal_levelEmbedding_iff ep (U - U_N N) ((N + 1 : ℕ) : ℤ)).mpr hdiff_ord
    dsimp only [ep] at hval
    exact add_le_add_right hval _
  have hh_val : addVal k h = (τ : WithTop ℚ) := by
    have hsplit : h = single k τ 1 + (h - approx 0) := by
      rw [happrox_zero, add_sub_cancel]
    have hlt : addVal k (single k τ 1) < addVal k (h - approx 0) := by
      rw [addVal_single τ one_ne_zero]
      refine lt_of_lt_of_le ?_ (hh_sub_approx 0)
      rw [WithTop.coe_lt_coe]
      norm_num
      exact he
    rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) hlt, addVal_single τ one_ne_zero]
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hh_val
    exact WithTop.top_ne_coe hh_val
  have hmR_bound : ∀ N : ℕ,
      -τ + 1 + ((N : ℚ) / (e : ℚ)) ≤ τ + ((mR_e (N + 1) : ℚ) / (e : ℚ)) := by
    intro N
    rw [← hexpR_e]
    dsimp only [expR]
    have he_pos_rat : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr he
    have h1 : (N : ℚ) / (e : ℚ) ≤ ((N + 1 : ℕ) : ℚ) / (e : ℚ) := by
      apply div_le_div_of_nonneg_right _ he_pos_rat.le
      push_cast
      linarith
    linarith
  have hh_twisted : twistedAiryEnd P Q η h = 0 :=
    tendsto_twistedAiryEnd_eq_zero P Q η approx h τ e he mR_e hmR_bound hh_sub_approx happrox_val
  exact ⟨h, hh_ne, ⟨H, rfl⟩, hh_val, hh_twisted⟩

/-- Existence of a nonzero formal Puiseux factor $h \in k((t^{1/(2e)}))$ of valuation
$\mathrm{ord}_t(h) = \frac{(n - 1) m}{2 n}$ solving the twisted Airy equation
$(P(\partial + \eta) + Q(x))(h) = 0$ (Lemma 2.3, `\label{LM:transport_recursion}`). -/
theorem exists_twistedAiryEnd_eq_zero {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : n ≠ 0) (hm : m ≠ 0) {η : TauCeti.puiseuxField k}
    (hη : Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0) :
    let e : ℕ := n / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_left n m))
        (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn))
    let τ : ℚ := ((n - 1 : ℕ) : ℚ) * (m : ℚ) / (2 * (n : ℚ))
    ∃ h : TauCeti.puiseuxField k,
      h ≠ 0 ∧ h ∈ (levelEmbedding k ⟨2 * e, by omega⟩).range ∧
        addVal k h = (τ : WithTop ℚ) ∧ twistedAiryEnd P Q η h = 0 :=
  exists_twistedAiryEnd_eq_zero_aux hP hPn hQm (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) hη

end TransportRecursion

/-! ### 3. Wronskian linear independence of formal exponential-Puiseux solutions (Lemma 2.4) -/

section WronskianIndependence

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
private theorem one_le_addVal_dxDerivation_div {u : TauCeti.puiseuxField k} (hu : u ≠ 0) :
    (1 : WithTop ℚ) ≤ addVal k (dxDerivation k u / u) := by
  have hu_ne_top : addVal k u ≠ ⊤ := (AddValuation.ne_top_iff (addVal k)).mpr hu
  obtain ⟨r, hr'⟩ := WithTop.ne_top_iff_exists.mp hu_ne_top
  have hr : addVal k u = (r : WithTop ℚ) := hr'.symm
  have hmul : dxDerivation k u = (dxDerivation k u / u) * u := (div_mul_cancel₀ _ hu).symm
  have hle : ((r + 1 : ℚ) : WithTop ℚ) ≤ addVal k (dxDerivation k u / u) + (r : WithTop ℚ) := by
    calc
      ((r + 1 : ℚ) : WithTop ℚ) = (r : WithTop ℚ) + 1 := by
        rw [WithTop.coe_add, WithTop.coe_one]
      _ = addVal k u + 1 := by rw [hr]
      _ ≤ addVal k (dxDerivation k u) := addVal_add_one_le_addVal_dxDerivation u
      _ = addVal k (dxDerivation k u / u) + addVal k u := by
        conv_lhs => rw [hmul]
        rw [AddValuation.map_mul]
      _ = addVal k (dxDerivation k u / u) + (r : WithTop ℚ) := by rw [hr]
  cases hq : addVal k (dxDerivation k u / u) with
  | top => simp
  | coe q =>
    rw [hq, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    rw [← WithTop.coe_one, WithTop.coe_le_coe]
    linarith

omit [IsAlgClosed k] [CharZero k] in
private theorem zero_le_addVal_prod {ι : Type*} (s : Finset ι)
    {f : ι → TauCeti.puiseuxField k} (hf : ∀ x ∈ s, (0 : WithTop ℚ) ≤ addVal k (f x)) :
    (0 : WithTop ℚ) ≤ addVal k (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, AddValuation.map_mul]
    exact add_nonneg (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

omit [IsAlgClosed k] [CharZero k] in
private theorem zero_lt_addVal_prod_sub_prod {ι : Type*} (s : Finset ι)
    {f g : ι → TauCeti.puiseuxField k}
    (hf : ∀ x ∈ s, (0 : WithTop ℚ) ≤ addVal k (f x))
    (hg : ∀ x ∈ s, (0 : WithTop ℚ) ≤ addVal k (g x))
    (hdiff : ∀ x ∈ s, (0 : WithTop ℚ) < addVal k (f x - g x)) :
    (0 : WithTop ℚ) < addVal k (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit :
        f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
          (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
    have hprod_f := zero_le_addVal_prod s (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    have h1 : (0 : WithTop ℚ) < addVal k ((f a - g a) * ∏ x ∈ s, f x) := by
      rw [AddValuation.map_mul]
      simpa using withTop_coe_lt_add_of_lt_of_le
        (hdiff a (Finset.mem_insert_self a s)) hprod_f
    have h2 : (0 : WithTop ℚ) < addVal k (g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)) := by
      rw [AddValuation.map_mul, add_comm]
      simpa using withTop_coe_lt_add_of_lt_of_le
        (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hdiff x (Finset.mem_insert_of_mem hx)))
        (hg a (Finset.mem_insert_self a s))
    rw [hsplit]
    exact lt_of_lt_of_le (lt_min h1 h2) ((addVal k).map_add _ _)

/-- Linear independence over $k$ of formal solutions $z_i = \exp(\int \eta_i\,dx)\, h_i$
($1 \le i \le n$) associated to pairwise distinct Puiseux roots $\eta_1, \dots, \eta_n$ of
$P(Y) + Q(x) = 0$ and nonzero solutions $h_1, \dots, h_n$ of
$(P(\partial + \eta_i) + Q(x))(h_i) = 0$ (Lemma 2.4, `\label{LM:linearlyindependent}`). -/
theorem linearIndependent_expInt_mul_of_roots {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : n ≠ 0) (hm : m ≠ 0) {η : Fin n → TauCeti.puiseuxField k}
    (hη_inj : Function.Injective η)
    (hη_root : ∀ i : Fin n,
      Polynomial.aeval (η i) P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0)
    {h : Fin n → TauCeti.puiseuxField k} (hh_ne : ∀ i : Fin n, h i ≠ 0)
    (hh_sol : ∀ i : Fin n, twistedAiryEnd P Q (η i) (h i) = 0) :
    LinearIndependent k (fun i : Fin n ↦
      ExpDiffExt.expInt (η i) * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (h i)) := by
  have _ := hh_sol
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set e : ℕ := n / Nat.gcd n m
  set q : ℕ := m / Nat.gcd n m
  have he : 0 < e :=
    Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn_pos)
  set μ : ℚ := (m : ℚ) / (n : ℚ)
  set δ : ℚ := 1 / (e : ℚ)
  have hμ_pos : 0 < μ := by positivity
  have hδ_pos : 0 < δ := by positivity
  choose w hw hw_uniq using fun i : Fin n ↦
    existsUnique_puiseuxUnit_of_isRoot hP hPn hQm hn_pos hm_pos (hη_root i)
  let c : Fin n → k := fun i ↦ PowerSeries.constantCoeff (w i : PowerSeries k)
  have hc_ne : ∀ i : Fin n, c i ≠ 0 := fun i ↦
    (PowerSeries.isUnit_iff_constantCoeff.mp (w i).isUnit).ne_zero
  have hc_inj : Function.Injective c := by
    intro i j hij
    have huniq :=
      existsUnique_puiseuxUnit_of_root hP hPn hQm hn_pos hm_pos (hw i).1
    have hwi : (PowerSeries.constantCoeff (w i : PowerSeries k) = c i) ∧
        Polynomial.aeval
          (single k (-(q : ℚ) / (e : ℚ)) 1 *
            levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k))) P +
          toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 :=
      ⟨rfl, by rw [← (hw i).2]; exact hη_root i⟩
    have hwj : (PowerSeries.constantCoeff (w j : PowerSeries k) = c i) ∧
        Polynomial.aeval
          (single k (-(q : ℚ) / (e : ℚ)) 1 *
            levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w j : PowerSeries k))) P +
          toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 :=
      ⟨hij.symm, by rw [← (hw j).2]; exact hη_root j⟩
    have hw_eq : w i = w j := huniq.unique hwi hwj
    apply hη_inj
    rw [(hw i).2, (hw j).2, hw_eq]
  have hη_lead : ∀ i : Fin n,
      ((-μ : ℚ) : WithTop ℚ) < addVal k (η i - single k (-μ) (c i)) := by
    intro i
    have hlead := addVal_sub_single_ge_of_puiseuxUnit (k := k) hn_pos hm_pos (w i)
    dsimp only at hlead
    have hfold :
        single k (-(q : ℚ) / (e : ℚ)) 1 *
          levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k)) = η i :=
      (hw i).2.symm
    rw [hfold] at hlead
    have hrem : ((-μ + δ : ℚ) : WithTop ℚ) ≤ addVal k (η i - single k (-μ) (c i)) := by
      simpa [μ, δ, c, neg_div] using hlead.2
    exact (WithTop.coe_lt_coe.mpr (by linarith)).trans_le hrem
  let α : Fin n → TauCeti.puiseuxField k := fun i ↦ η i + dxDerivation k (h i) / h i
  have hα_lead : ∀ i : Fin n,
      ((-μ : ℚ) : WithTop ℚ) < addVal k (α i - single k (-μ) (c i)) := by
    intro i
    have hsplit : α i - single k (-μ) (c i) =
        (η i - single k (-μ) (c i)) + dxDerivation k (h i) / h i := by
      dsimp only [α]
      abel
    rw [hsplit]
    refine lt_of_lt_of_le (lt_min (hη_lead i) ?_) ((addVal k).map_add _ _)
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by linarith))
      (one_le_addVal_dxDerivation_div (hh_ne i))
  have hα_val : ∀ i : Fin n, addVal k (α i) = ((-μ : ℚ) : WithTop ℚ) := by
    intro i
    have hsplit : α i = single k (-μ) (c i) + (α i - single k (-μ) (c i)) := by abel
    have hlt : addVal k (single k (-μ) (c i)) < addVal k (α i - single k (-μ) (c i)) := by
      rw [addVal_single (-μ) (hc_ne i)]
      exact hα_lead i
    rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) hlt, addVal_single (-μ) (hc_ne i)]
  let B : ℕ → Fin n → TauCeti.puiseuxField k := Nat.rec
    (fun _ ↦ 1)
    (fun _ prev i ↦ dxDerivation k (prev i) + α i * prev i)
  let z : Fin n → ExpDiffExt k := fun i ↦
    ExpDiffExt.expInt (η i) * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (h i)
  have hz_ne : ∀ i : Fin n, z i ≠ 0 := fun i ↦
    mul_ne_zero (ExpDiffExt.expInt_ne_zero (η i))
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr
        (hh_ne i))
  have hdz : ∀ i : Fin n,
      ExpDiffExt.derivation k (z i) =
        z i * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (α i) := fun i ↦
    ((div_eq_iff (hz_ne i)).mp (ExpDiffExt.logDeriv_expInt_mul (hh_ne i))).trans (mul_comm _ _)
  have hiter_z : ∀ (r : ℕ) (i : Fin n),
      (ExpDiffExt.derivation k)^[r] (z i) =
        z i * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (B r i) := by
    intro r
    induction r with
    | zero =>
      intro i
      simp [B]
    | succ r ih =>
      intro i
      have hB_succ : B (r + 1) i = dxDerivation k (B r i) + α i * B r i := rfl
      calc
        (ExpDiffExt.derivation k)^[r + 1] (z i)
            = ExpDiffExt.derivation k ((ExpDiffExt.derivation k)^[r] (z i)) :=
              Function.iterate_succ_apply' _ _ _
        _ = ExpDiffExt.derivation k
              (z i * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (B r i)) := by
            rw [ih i]
        _ = ExpDiffExt.derivation k (z i) *
              algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (B r i) +
            z i * ExpDiffExt.derivation k
              (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (B r i)) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm,
              mul_comm (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (B r i))]
        _ = z i * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (B (r + 1) i) := by
            rw [ExpDiffExt.derivation_algebraMap_puiseux, hB_succ, map_add,
              map_mul (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)), hdz i]
            ring
  have hB_lead : ∀ (r : ℕ) (i : Fin n),
      ((-(r : ℚ) * μ : ℚ) : WithTop ℚ) <
        addVal k (B r i - single k (-(r : ℚ) * μ) (c i ^ r)) := by
    intro r
    induction r with
    | zero =>
      intro i
      have h1 : single k (0 : ℚ) (1 : k) = 1 := by
        rw [single_zero_eq_algebraMap, map_one]
      simp [B, h1]
    | succ r ih =>
      intro i
      have hB_succ : B (r + 1) i = dxDerivation k (B r i) + α i * B r i := rfl
      set E_r : TauCeti.puiseuxField k := B r i - single k (-(r : ℚ) * μ) (c i ^ r)
      set E_α : TauCeti.puiseuxField k := α i - single k (-μ) (c i)
      have hEr_gt : ((-(r : ℚ) * μ : ℚ) : WithTop ℚ) < addVal k E_r := ih i
      have hBr_val : addVal k (B r i) = ((-(r : ℚ) * μ : ℚ) : WithTop ℚ) := by
        have hsplit : B r i = single k (-(r : ℚ) * μ) (c i ^ r) + E_r := by simp [E_r]
        have hlt : addVal k (single k (-(r : ℚ) * μ) (c i ^ r)) < addVal k E_r := by
          rw [addVal_single _ (pow_ne_zero r (hc_ne i))]
          exact hEr_gt
        rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) hlt,
          addVal_single _ (pow_ne_zero r (hc_ne i))]
      have hBr_eq : B r i = single k (-(r : ℚ) * μ) (c i ^ r) + E_r := by simp [E_r]
      have hα_eq : α i = single k (-μ) (c i) + E_α := by simp [E_α]
      have hmul_lead :
          single k (-μ) (c i) * single k (-(r : ℚ) * μ) (c i ^ r) =
            single k (-((r + 1 : ℕ) : ℚ) * μ) (c i ^ (r + 1)) := by
        rw [single_mul_single]
        congr 1
        · simp only [Nat.cast_succ]
          ring
        · rw [pow_succ']
      have hmul_expand :
          α i * B r i =
            single k (-((r + 1 : ℕ) : ℚ) * μ) (c i ^ (r + 1)) +
              single k (-μ) (c i) * E_r +
              E_α * single k (-(r : ℚ) * μ) (c i ^ r) + E_α * E_r := by
        rw [hα_eq, hBr_eq, ← hmul_lead]
        ring
      have hsplit_next :
          B (r + 1) i - single k (-((r + 1 : ℕ) : ℚ) * μ) (c i ^ (r + 1)) =
            dxDerivation k (B r i) + single k (-μ) (c i) * E_r +
              E_α * single k (-(r : ℚ) * μ) (c i ^ r) + E_α * E_r := by
        rw [hB_succ, hmul_expand]
        ring
      have h1 :
          ((-((r + 1 : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) < addVal k (dxDerivation k (B r i)) := by
        refine lt_of_lt_of_le ?_ (addVal_add_one_le_addVal_dxDerivation (B r i))
        rw [hBr_val, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_lt_coe, Nat.cast_succ]
        linarith
      have h2 :
          ((-((r + 1 : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) <
            addVal k (single k (-μ) (c i) * E_r) := by
        rw [AddValuation.map_mul, addVal_single (-μ) (hc_ne i)]
        have h := withTop_coe_lt_add_of_lt_of_le hEr_gt (le_rfl : ((-μ : ℚ) : WithTop ℚ) ≤ _)
        have heq : (-(r : ℚ) * μ + -μ : ℚ) = -((r + 1 : ℕ) : ℚ) * μ := by
          simp only [Nat.cast_succ]
          ring
        rw [heq] at h
        exact lt_of_lt_of_eq h (add_comm _ _)
      have h3 :
          ((-((r + 1 : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) <
            addVal k (E_α * single k (-(r : ℚ) * μ) (c i ^ r)) := by
        rw [AddValuation.map_mul, addVal_single _ (pow_ne_zero r (hc_ne i))]
        have h := withTop_coe_lt_add_of_lt_of_le (hα_lead i)
          (le_rfl : ((-(r : ℚ) * μ : ℚ) : WithTop ℚ) ≤ _)
        rwa [show (-μ + -(r : ℚ) * μ : ℚ) = -((r + 1 : ℕ) : ℚ) * μ by
          simp only [Nat.cast_succ]; ring] at h
      have h4 :
          ((-((r + 1 : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) < addVal k (E_α * E_r) := by
        rw [AddValuation.map_mul]
        have h := withTop_coe_lt_add_of_lt_of_le (hα_lead i) hEr_gt.le
        rwa [show (-μ + -(r : ℚ) * μ : ℚ) = -((r + 1 : ℕ) : ℚ) * μ by
          simp only [Nat.cast_succ]; ring] at h
      rw [hsplit_next]
      exact lt_of_lt_of_le
        (lt_min (lt_of_lt_of_le (lt_min (lt_of_lt_of_le (lt_min h1 h2) ((addVal k).map_add _ _)) h3)
          ((addVal k).map_add _ _)) h4)
        ((addVal k).map_add _ _)
  let M : Matrix (Fin n) (Fin n) (TauCeti.puiseuxField k) :=
    Matrix.of fun r i ↦ single k ((r.val : ℚ) * μ) 1 * B r.val i
  let V : Matrix (Fin n) (Fin n) k := (Matrix.vandermonde c).transpose
  have hM_lead : ∀ r i : Fin n,
      (0 : WithTop ℚ) < addVal k (M r i - algebraMap k (TauCeti.puiseuxField k) (V r i)) := by
    intro r i
    have hV_eq : algebraMap k (TauCeti.puiseuxField k) (V r i) =
        single k ((r.val : ℚ) * μ) 1 * single k (-(r.val : ℚ) * μ) (c i ^ r.val) := by
      rw [single_mul_single, neg_mul, add_neg_cancel, one_mul, single_zero_eq_algebraMap]
      simp [V, Matrix.vandermonde_apply]
    have hdiff :
        M r i - algebraMap k (TauCeti.puiseuxField k) (V r i) =
          single k ((r.val : ℚ) * μ) 1 *
            (B r.val i - single k (-(r.val : ℚ) * μ) (c i ^ r.val)) := by
      dsimp only [M]
      rw [Matrix.of_apply, hV_eq, mul_sub]
    rw [hdiff, AddValuation.map_mul, addVal_single _ one_ne_zero, add_comm]
    have h := withTop_coe_lt_add_of_lt_of_le (hB_lead r.val i)
      (le_rfl : (((r.val : ℚ) * μ : ℚ) : WithTop ℚ) ≤ _)
    simpa using h
  have hM_nonneg : ∀ r i : Fin n, (0 : WithTop ℚ) ≤ addVal k (M r i) := by
    intro r i
    have hsplit : M r i =
        algebraMap k (TauCeti.puiseuxField k) (V r i) +
          (M r i - algebraMap k (TauCeti.puiseuxField k) (V r i)) := by abel
    rw [hsplit]
    refine addVal_add_ge ?_ (hM_lead r i).le
    rw [← single_zero_eq_algebraMap]
    exact addVal_single_ge 0 (V r i)
  have hV_nonneg : ∀ r i : Fin n,
      (0 : WithTop ℚ) ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) (V r i)) := by
    intro r i
    rw [← single_zero_eq_algebraMap]
    exact addVal_single_ge 0 (V r i)
  have hdet_lead :
      (0 : WithTop ℚ) <
        addVal k (M.det - algebraMap k (TauCeti.puiseuxField k) V.det) := by
    rw [Matrix.det_apply, Matrix.det_apply, map_sum, ← Finset.sum_sub_distrib]
    refine AddValuation.map_lt_sum (addVal k) WithTop.coe_ne_top fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, ← smul_sub, zsmul_eq_mul,
      AddValuation.map_mul, map_prod]
    have hsign_val :
        addVal k ((Equiv.Perm.sign σ : ℤ) : TauCeti.puiseuxField k) = 0 := by
      have hcast : ((Equiv.Perm.sign σ : ℤ) : TauCeti.puiseuxField k) =
          algebraMap k (TauCeti.puiseuxField k) (Equiv.Perm.sign σ : k) := by
        simp
      have hne : (Equiv.Perm.sign σ : k) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hcast, ← single_zero_eq_algebraMap, addVal_single 0 hne, WithTop.coe_zero]
    rw [hsign_val, zero_add]
    exact zero_lt_addVal_prod_sub_prod Finset.univ
      (fun r _ ↦ hM_nonneg (σ r) r) (fun r _ ↦ hV_nonneg (σ r) r) (fun r _ ↦ hM_lead (σ r) r)
  have hV_det_ne : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hc_inj
  have hM_det_val : addVal k M.det = 0 := by
    have hsplit : M.det =
        algebraMap k (TauCeti.puiseuxField k) V.det +
          (M.det - algebraMap k (TauCeti.puiseuxField k) V.det) := by abel
    have hV_val : addVal k (algebraMap k (TauCeti.puiseuxField k) V.det) = 0 := by
      rw [← single_zero_eq_algebraMap, addVal_single 0 hV_det_ne, WithTop.coe_zero]
    have hlt : addVal k (algebraMap k (TauCeti.puiseuxField k) V.det) <
        addVal k (M.det - algebraMap k (TauCeti.puiseuxField k) V.det) := by
      rw [hV_val]
      exact hdet_lead
    rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) hlt, hV_val]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hM_det_val
    exact WithTop.top_ne_coe hM_det_val
  let rowScale : Fin n → ExpDiffExt k := fun r ↦
    algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (single k (-(r.val : ℚ) * μ) 1)
  have hrowScale_ne : ∀ r : Fin n, rowScale r ≠ 0 := fun r ↦
    (map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr
      (mt single_eq_zero_iff.mp one_ne_zero)
  have hW_mat :
      (Matrix.of fun r i : Fin n ↦ (ExpDiffExt.derivation k)^[r.val] (z i)) =
        Matrix.diagonal rowScale *
          ((algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).mapMatrix M *
            Matrix.diagonal z) := by
    ext r i
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq,
      RingHom.mapMatrix_apply, Matrix.map_apply, rowScale, M]
    have hcancel_single :
        single k (-(r.val : ℚ) * μ) 1 * (single k ((r.val : ℚ) * μ) 1 * B r.val i) = B r.val i := by
      rw [← mul_assoc, single_mul_single, neg_mul, neg_add_cancel, mul_one,
        single_zero_eq_algebraMap, map_one, one_mul]
    rw [← mul_assoc, ← map_mul, hcancel_single, hiter_z]
    ring
  have hW_ne : (ExpDiffExt.derivation k).wronskian z ≠ 0 := by
    rw [Derivation.wronskian_def, hW_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, ← RingHom.map_det]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hrowScale_ne r)
      (mul_ne_zero
        ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr
          hM_det_ne)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz_ne i))
  exact (ExpDiffExt.derivation k).linearIndependent_of_wronskian_ne_zero hW_ne

end WronskianIndependence

/-! ### 4. Basis of formal solutions for generalized Airy operators (Theorem 2.5) -/

section SolutionBasis

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- Explicit $k$-basis of `ExpDiffExt.solutionSubmodule (airyOp P Q)` formed by the $n$
exponential-Puiseux solutions $z_i = \exp(\int \eta_i\,dx)\, h_i$ associated to pairwise distinct
roots $\eta_1, \dots, \eta_n$ of $P(Y) + Q(x) = 0$ and nonzero solutions $h_1, \dots, h_n$ of
$(P(\partial + \eta_i) + Q(x))(h_i) = 0$ (Theorem 2.5, `\label{THM:basisofsolutions}`). -/
noncomputable def basisOfAiryRoots {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hQ0 : Q.eval 0 = 0) (hn : n ≠ 0) (hm : m ≠ 0)
    {η : Fin n → TauCeti.puiseuxField k} (hη_inj : Function.Injective η)
    (hη_root : ∀ i : Fin n,
      Polynomial.aeval (η i) P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0)
    {h : Fin n → TauCeti.puiseuxField k} (hh_ne : ∀ i : Fin n, h i ≠ 0)
    (hh_sol : ∀ i : Fin n, twistedAiryEnd P Q (η i) (h i) = 0) :
    Module.Basis (Fin n) k (ExpDiffExt.solutionSubmodule (airyOp P Q)) :=
  ExpDiffExt.basisOfLinearIndependentSolutions
    (airyOp_ne_zero hP hQ0)
    (diffOpOrder_airyOp hPn)
    (linearIndependent_expInt_mul_of_roots hP hPn hQm hn hm hη_inj hη_root hh_ne hh_sol)
    (fun i ↦ (ExpDiffExt.act_airyOp_expInt_mul_eq_zero_iff P Q (η i) (h i)).mpr (hh_sol i))

/-- Evaluation of the basis `basisOfAiryRoots` on index `i : Fin n`. -/
@[simp, grind =]
theorem coe_basisOfAiryRoots_apply {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hQ0 : Q.eval 0 = 0) (hn : n ≠ 0) (hm : m ≠ 0)
    {η : Fin n → TauCeti.puiseuxField k} (hη_inj : Function.Injective η)
    (hη_root : ∀ i : Fin n,
      Polynomial.aeval (η i) P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0)
    {h : Fin n → TauCeti.puiseuxField k} (hh_ne : ∀ i : Fin n, h i ≠ 0)
    (hh_sol : ∀ i : Fin n, twistedAiryEnd P Q (η i) (h i) = 0) (i : Fin n) :
    ((basisOfAiryRoots hP hPn hQm hQ0 hn hm hη_inj hη_root hh_ne hh_sol i :
        ExpDiffExt.solutionSubmodule (airyOp P Q)) : ExpDiffExt k) =
      ExpDiffExt.expInt (η i) * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (h i) := by
  simp [basisOfAiryRoots]

/-- Every generalized Airy operator $L = P(\partial) + Q(x)$ of type $(n, m)$ with $n \ne 0$
admits a $k$-basis of `ExpDiffExt.solutionSubmodule L` of the form
$z_i = \exp(\int \eta_i\,dx)\, h_i$ ($0 \le i < n$), where $\eta_i \in k((t^{1/e}))$ are the $n$
pairwise distinct roots of $P(Y) + Q(x) = 0$ and $h_i \in k((t^{1/(2e)}))$ are nonzero Puiseux
solutions of $(P(\partial + \eta_i) + Q(x))(h_i) = 0$ with
$\mathrm{ord}_t(h_i) = \frac{(n - 1) m}{2 n}$ (Theorem 2.5, `\label{THM:basisofsolutions}`). -/
theorem exists_basis_solutionSubmodule_of_isGeneralizedAiryOfType {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) (hn : n ≠ 0) :
    let e : ℕ := n / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_left n m))
        (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn))
    let τ : ℚ := ((n - 1 : ℕ) : ℚ) * (m : ℚ) / (2 * (n : ℚ))
    ∃ (P Q : k[X]) (η h : Fin n → TauCeti.puiseuxField k)
      (B : Module.Basis (Fin n) k (ExpDiffExt.solutionSubmodule L)),
      P.Monic ∧ P.degree = (n : WithBot ℕ) ∧ Q.degree = (m : WithBot ℕ) ∧
        Q.eval 0 = 0 ∧ L = airyOp P Q ∧
        Function.Injective η ∧
        (∀ i : Fin n, η i ∈ (levelEmbedding k ⟨e, he⟩).range) ∧
        (∀ i : Fin n,
          Polynomial.aeval (η i) P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0) ∧
        (∀ i : Fin n, h i ≠ 0) ∧
        (∀ i : Fin n, h i ∈ (levelEmbedding k ⟨2 * e, by omega⟩).range) ∧
        (∀ i : Fin n, addVal k (h i) = (τ : WithTop ℚ)) ∧
        (∀ i : Fin n, twistedAiryEnd P Q (η i) (h i) = 0) ∧
        (∀ i : Fin n, ((B i : ExpDiffExt.solutionSubmodule L) : ExpDiffExt k) =
          ExpDiffExt.expInt (η i) * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (h i)) := by
  intro e he τ
  have hm : m ≠ 0 := hL.ne_zero_right
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨P, Q, hP, hPn, hQm, hQ0, rfl, c, w, -, -, -, hη_inj, hη_range, hall⟩ :=
    exists_fin_roots_of_isGeneralizedAiryOfType hL hn_pos
  set η : Fin n → TauCeti.puiseuxField k := fun i ↦
    single k (-((m / Nat.gcd n m : ℕ) : ℚ) / (e : ℚ)) 1 *
      levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k))
  have hη_root : ∀ i : Fin n,
      Polynomial.aeval (η i) P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 :=
    fun i ↦ (hall (η i)).mpr ⟨i, rfl⟩
  choose h hh_ne hh_range hh_val hh_sol using fun i : Fin n ↦
    exists_twistedAiryEnd_eq_zero hP hPn hQm hn hm (hη_root i)
  refine ⟨P, Q, η, h,
    basisOfAiryRoots hP hPn hQm hQ0 hn hm hη_inj hη_root hh_ne hh_sol,
    hP, hPn, hQm, hQ0, rfl, hη_inj, hη_range, hη_root, hh_ne, hh_range, hh_val, hh_sol,
    fun i ↦ coe_basisOfAiryRoots_apply hP hPn hQm hQ0 hn hm hη_inj hη_root hh_ne hh_sol i⟩

end SolutionBasis

end Papers.arxiv_2607_00359
