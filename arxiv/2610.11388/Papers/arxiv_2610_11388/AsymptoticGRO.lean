module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2610_11388.GROHierarchy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Limiting GRO E-Variable for Conditional Exchangeability

This module formalizes the limiting GRO e-variable for conditional exchangeability from Appendix
B.4 of Reyero-Lobo, Meziu, Arias, and Grünwald,
*Sequential Conditional Independence Testing with Machine Learning Models* (`arXiv:2610.11388v1`),
using standard Lean axioms. Companion results on the e-power sequence
(`Proposition \ref{prop:cond_exch_e_power_seq}`) and the marginal exchangeability limit
(`Proposition \ref{prop:gro_for_exch_limit}`) live in `CondExchEPowerSeq.lean` and
`ExchangeabilityLimit.lean`.

## Main declarations

- `condLikRatio`, `condExchProdDensity`, `sum_perm_prod_collapse_of_absCont`,
  `condExchGROEVal_prod_eq_ratio`, `condExchGROEVal_prod_le_succ`: factorial collapse of the
  conditional-exchangeability GRO e-variable under conditionally i.i.d. resampling.
- `infiniteResampleKernel`, `condExchProj`, `ae_tendsto_condExchGROEVal_pfxCIGRO_of_ae`,
  `ae_tendsto_condExchGROEVal_pfxCIGRO`: countable i.i.d. resampling kernel and almost-sure
  convergence of `E_B^{cond exch}` to `E^{PFX-CI}`.

## Source correspondence

- Appendix B.4: `condExchProdDensity`,
  `condExchGROEVal_prod_eq_ratio`, `ae_tendsto_condExchGROEVal_pfxCIGRO`.

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. Limiting GRO e-variable for conditional exchangeability -/

section LimitingCondExch

/-- Conditional likelihood ratio `f_T t yz / f_Ttilde t yz` with the `0 / 0 = 0` convention. -/
@[expose] noncomputable def condLikRatio {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 → P → ℝ)
    (t : 𝓣) (yz : P) : ℝ :=
  if f_Ttilde t yz = 0 then 0 else f_T t yz / f_Ttilde t yz

/-- Definitional expansion of `condLikRatio`. -/
lemma condLikRatio_def {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 → P → ℝ) (t : 𝓣) (yz : P) :
    condLikRatio f_T f_Ttilde t yz =
      if f_Ttilde t yz = 0 then 0 else f_T t yz / f_Ttilde t yz := rfl

/-- Pointwise evaluation of `condLikRatio`. -/
@[simp, grind =]
lemma condLikRatio_apply {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 → P → ℝ) (t : 𝓣) (yz : P) :
    condLikRatio f_T f_Ttilde t yz =
      if f_Ttilde t yz = 0 then 0 else f_T t yz / f_Ttilde t yz := rfl

/-- `condLikRatio` agrees everywhere with division in `ℝ` (since `x / 0 = 0`). -/
lemma condLikRatio_eq_div {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 → P → ℝ) (t : 𝓣) (yz : P) :
    condLikRatio f_T f_Ttilde t yz = f_T t yz / f_Ttilde t yz := by
  rw [condLikRatio_def]; split_ifs with h
  · rw [h, div_zero]
  · rfl

/-- Nonnegativity of `condLikRatio` for nonnegative densities. -/
lemma condLikRatio_nonneg {𝓣 P : Type*} {f_T f_Ttilde : 𝓣 → P → ℝ}
    (hf_T : ∀ t yz, 0 ≤ f_T t yz) (hf_Ttilde : ∀ t yz, 0 ≤ f_Ttilde t yz)
    (t : 𝓣) (yz : P) : 0 ≤ condLikRatio f_T f_Ttilde t yz := by
  rw [condLikRatio_eq_div]; exact div_nonneg (hf_T t yz) (hf_Ttilde t yz)

/-- Conditionally i.i.d. product density on `(Fin (B + 1) → 𝓣) × 𝓨 × 𝓩` pairing `f_T` at the
realized statistic `p.1 0` with `f_Ttilde` on the `B` resamples `p.1 i.succ`. -/
@[expose] noncomputable def condExchProdDensity {𝓣 𝓨 𝓩 : Type*} (f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ)
    (B : ℕ) (p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) : ℝ :=
  f_T (p.1 0, p.2.1, p.2.2) * ∏ i : Fin B, f_Ttilde (p.1 i.succ, p.2.1, p.2.2)

/-- Definitional expansion of `condExchProdDensity`. -/
lemma condExchProdDensity_def {𝓣 𝓨 𝓩 : Type*} (f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ)
    (B : ℕ) (p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) :
    condExchProdDensity f_T f_Ttilde B p =
      f_T (p.1 0, p.2.1, p.2.2) * ∏ i : Fin B, f_Ttilde (p.1 i.succ, p.2.1, p.2.2) := rfl

/-- Pointwise evaluation of `condExchProdDensity`. -/
@[simp, grind =]
lemma condExchProdDensity_apply {𝓣 𝓨 𝓩 : Type*} (f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ)
    (B : ℕ) (v : Fin (B + 1) → 𝓣) (y : 𝓨) (z : 𝓩) :
    condExchProdDensity f_T f_Ttilde B (v, (y, z)) =
      f_T (v 0, y, z) * ∏ i : Fin B, f_Ttilde (v i.succ, y, z) := rfl

/-- Nonnegativity of `condExchProdDensity` for nonnegative densities. -/
lemma condExchProdDensity_nonneg {𝓣 𝓨 𝓩 : Type*} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : ∀ r, 0 ≤ f_T r) (hf2 : ∀ r, 0 ≤ f_Ttilde r) (B : ℕ)
    (p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) : 0 ≤ condExchProdDensity f_T f_Ttilde B p := by
  rw [condExchProdDensity_def]
  exact mul_nonneg (hf1 _) (Finset.prod_nonneg fun _ _ ↦ hf2 _)

/-- Measurability of `condExchProdDensity` for measurable densities. -/
lemma measurable_condExchProdDensity {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : Measurable f_T) (hf2 : Measurable f_Ttilde) (B : ℕ) :
    Measurable (condExchProdDensity f_T f_Ttilde B) := by
  have heval : ∀ k : Fin (B + 1),
      Measurable (fun p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ (p.1 k, p.2.1, p.2.2)) :=
    fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
  exact (hf1.comp (heval 0)).mul
    (Finset.measurable_prod (Finset.univ : Finset (Fin B)) fun i _ ↦ hf2.comp (heval i.succ))

private lemma sum_perm_prod_collapse {B : ℕ} (a b : Fin (B + 1) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (B + 1)), a (σ 0) * ∏ i : Fin B, b (σ i.succ) =
      (Nat.factorial B : ℝ) * (a 0 * ∏ i : Fin B, b i.succ +
        b 0 * ∑ j : Fin B, a j.succ * ∏ i ∈ Finset.univ.erase j, b i.succ) := by
  rw [Fintype.sum_equiv Equiv.Perm.decomposeFin _
    (fun q : Fin (B + 1) × Equiv.Perm (Fin B) ↦
      a q.1 * ∏ i : Fin B, b (Equiv.swap 0 q.1 (q.2 i).succ))
    (fun σ ↦ by
      have h0 : σ 0 = (Equiv.Perm.decomposeFin σ).1 := by
        conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
        exact Equiv.Perm.decomposeFin_symm_apply_zero _ _
      have hs : ∀ i : Fin B, σ i.succ =
          Equiv.swap 0 (Equiv.Perm.decomposeFin σ).1 ((Equiv.Perm.decomposeFin σ).2 i).succ :=
        fun i ↦ by
          conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
          exact Equiv.Perm.decomposeFin_symm_apply_succ _ _ i
      simp only [h0, hs])]
  have hperm : ∀ p : Fin (B + 1), ∀ e : Equiv.Perm (Fin B),
      (∏ i : Fin B, b (Equiv.swap 0 p (e i).succ)) = ∏ i : Fin B, b (Equiv.swap 0 p i.succ) :=
    fun p e ↦ Fintype.prod_equiv e _ (fun i ↦ b (Equiv.swap 0 p i.succ)) (fun _ ↦ rfl)
  simp_rw [hperm, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1; rw [Fin.sum_univ_succ]; simp only [Equiv.swap_self, Equiv.refl_apply, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (∏ i : Fin B, b (Equiv.swap 0 j.succ i.succ)) =
      b 0 * ∏ i ∈ Finset.univ.erase j, b i.succ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin B ↦ b (Equiv.swap 0 j.succ i.succ))
      (Finset.mem_univ j), Equiv.swap_apply_right]
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
      ((Fin.succ_injective _).ne (Finset.ne_of_mem_erase hi))]
  rw [hj]; ring

/-- Factorial collapse of the permutation sum of product densities under pointwise absolute
continuity `b i = 0 → a i = 0`. -/
lemma sum_perm_prod_collapse_of_absCont {B : ℕ} {a b : Fin (B + 1) → ℝ}
    (hac : ∀ i, b i = 0 → a i = 0) :
    ∑ σ : Equiv.Perm (Fin (B + 1)), a (σ 0) * ∏ i : Fin B, b (σ i.succ) =
      (Nat.factorial B : ℝ) * (∏ i : Fin B, b i.succ) *
        (a 0 + b 0 * ∑ j : Fin B, if b j.succ = 0 then 0 else a j.succ / b j.succ) := by
  rw [sum_perm_prod_collapse]
  have hterm : ∀ j : Fin B, a j.succ * ∏ i ∈ Finset.univ.erase j, b i.succ =
      (if b j.succ = 0 then 0 else a j.succ / b j.succ) * ∏ i : Fin B, b i.succ := fun j ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ b i.succ) (Finset.mem_univ j)]
    by_cases hbj : b j.succ = 0
    · rw [ite_eq_left hbj, hac j.succ hbj, zero_mul, zero_mul]
    · rw [ite_eq_right hbj, ← mul_assoc, div_mul_cancel₀ _ hbj]
  simp_rw [hterm, ← Finset.sum_mul]; ring

/-- Exact algebraic factorial collapse of `condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)`
into the `(B + 1)`-term likelihood-ratio quotient (`L2283-2285`). -/
theorem condExchGROEVal_prod_eq_ratio {𝓣 𝓨 𝓩 : Type*} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    {B : ℕ} {v : Fin (B + 1) → 𝓣} {y : 𝓨} {z : 𝓩}
    (hf_pos : ∀ i : Fin (B + 1), 0 < f_Ttilde (v i, y, z)) :
    condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) (v, (y, z)) =
      (f_T (v 0, y, z) / f_Ttilde (v 0, y, z)) /
        ((1 / (B + 1 : ℝ)) * (f_T (v 0, y, z) / f_Ttilde (v 0, y, z) +
          ∑ j : Fin B, f_T (v j.succ, y, z) / f_Ttilde (v j.succ, y, z))) := by
  rw [condExchGROEVal_apply, condExchProdDensity_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin (B + 1)), condExchProdDensity f_T f_Ttilde B (v ∘ σ, (y, z)) =
      (Nat.factorial B : ℝ) * (∏ i : Fin B, f_Ttilde (v i.succ, y, z)) *
        (f_T (v 0, y, z) + f_Ttilde (v 0, y, z) *
          ∑ j : Fin B, f_T (v j.succ, y, z) / f_Ttilde (v j.succ, y, z)) := by
    have h := sum_perm_prod_collapse_of_absCont
      (a := fun i ↦ f_T (v i, y, z)) (b := fun i ↦ f_Ttilde (v i, y, z))
      (fun i hi ↦ absurd hi (hf_pos i).ne')
    simp only [condExchProdDensity_apply, Function.comp_apply]
    rw [h]; congr 3
    refine Finset.sum_congr rfl fun j _ ↦ ite_eq_right (hf_pos j.succ).ne'
  rw [hsum]
  let P : ℝ := f_Ttilde (v 0, y, z) * ∏ i : Fin B, f_Ttilde (v i.succ, y, z)
  have hP_pos : 0 < P := mul_pos (hf_pos 0) (Finset.prod_pos fun i _ ↦ hf_pos i.succ)
  have hnum : f_T (v 0, y, z) * ∏ i : Fin B, f_Ttilde (v i.succ, y, z) =
      (f_T (v 0, y, z) / f_Ttilde (v 0, y, z)) * P := by
    dsimp only [P]; rw [← mul_assoc, div_mul_cancel₀ _ (hf_pos 0).ne']
  have hden : (1 / (Nat.factorial (B + 1) : ℝ)) *
      ((Nat.factorial B : ℝ) * (∏ i : Fin B, f_Ttilde (v i.succ, y, z)) *
        (f_T (v 0, y, z) + f_Ttilde (v 0, y, z) *
          ∑ j : Fin B, f_T (v j.succ, y, z) / f_Ttilde (v j.succ, y, z))) =
      ((1 / (B + 1 : ℝ)) * (f_T (v 0, y, z) / f_Ttilde (v 0, y, z) +
        ∑ j : Fin B, f_T (v j.succ, y, z) / f_Ttilde (v j.succ, y, z))) * P := by
    have hfact : (Nat.factorial (B + 1) : ℝ) = (B + 1 : ℝ) * (Nat.factorial B : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hBfac : (Nat.factorial B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
    have hB1 : (B + 1 : ℝ) ≠ 0 := by positivity
    rw [hfact]; dsimp only [P]; field_simp [hBfac, hB1, (hf_pos 0).ne']
  rw [hnum, hden, mul_div_mul_right _ _ hP_pos.ne']

/-- Pointwise upper bound `condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) p ≤ B + 1`
for nonnegative densities. -/
theorem condExchGROEVal_prod_le_succ {𝓣 𝓨 𝓩 : Type*} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : ∀ r, 0 ≤ f_T r) (hf2 : ∀ r, 0 ≤ f_Ttilde r) (B : ℕ)
    (p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) :
    condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) p ≤ (B + 1 : ℝ) := by
  rcases p with ⟨v, y, z⟩
  rw [condExchGROEVal_apply]
  set f := condExchProdDensity f_T f_Ttilde B
  by_cases hnum : f (v, (y, z)) = 0
  · rw [hnum, zero_div]; positivity
  · have hnum_pos : 0 < f (v, (y, z)) :=
      lt_of_le_of_ne (condExchProdDensity_nonneg hf1 hf2 B _) (Ne.symm hnum)
    have hterm2 : 0 ≤ f_Ttilde (v 0, y, z) * ∑ j : Fin B,
        f_T (v j.succ, y, z) * ∏ i ∈ Finset.univ.erase j, f_Ttilde (v i.succ, y, z) :=
      mul_nonneg (hf2 _) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hf1 _) (Finset.prod_nonneg fun _ _ ↦ hf2 _))
    have hsum_ge : (Nat.factorial B : ℝ) * f (v, (y, z)) ≤
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ, (y, z)) := by
      simp only [f, condExchProdDensity_apply, Function.comp_apply]
      rw [sum_perm_prod_collapse (a := fun i ↦ f_T (v i, y, z))
        (b := fun i ↦ f_Ttilde (v i, y, z))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hterm2) (Nat.cast_nonneg B.factorial)
    have hBfac : (0 : ℝ) < (Nat.factorial B : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos B)
    have hfact : (Nat.factorial (B + 1) : ℝ) = (B + 1 : ℝ) * (Nat.factorial B : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [div_le_iff₀ (mul_pos (by positivity) (lt_of_lt_of_le (mul_pos hBfac hnum_pos) hsum_ge))]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge
      (by positivity : (0 : ℝ) ≤ (B + 1 : ℝ) / (Nat.factorial (B + 1) : ℝ))
    have hlhs : (B + 1 : ℝ) / (Nat.factorial (B + 1) : ℝ) *
        ((Nat.factorial B : ℝ) * f (v, (y, z))) = f (v, (y, z)) := by
      rw [hfact]; field_simp [hBfac.ne', (by positivity : (B + 1 : ℝ) ≠ 0)]
    have hrhs : (B + 1 : ℝ) / (Nat.factorial (B + 1) : ℝ) *
          ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ, (y, z)) =
        (B + 1 : ℝ) * ((1 / (Nat.factorial (B + 1) : ℝ)) *
          ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ, (y, z))) := by ring
    rwa [hlhs, hrhs] at hmul

/-- Deterministic fiber convergence for `condExchGROEVal` along an infinite sequence `ttilde`
whose likelihood-ratio averages converge to `1`. -/
theorem tendsto_condExchGROEVal_prod_of_tendsto_avg {𝓣 𝓨 𝓩 : Type*}
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} {t : 𝓣} {ttilde : ℕ → 𝓣} {y : 𝓨} {z : 𝓩}
    (ht : 0 < f_Ttilde (t, y, z)) (httilde : ∀ i, 0 < f_Ttilde (ttilde i, y, z))
    (havg : Tendsto (fun B : ℕ ↦
      (∑ j ∈ Finset.range B, f_T (ttilde j, y, z) / f_Ttilde (ttilde j, y, z)) / (B : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
      (Fin.cons t (fun i : Fin B ↦ ttilde i), (y, z))) atTop
      (𝓝 (pfxCIGROEVal f_T f_Ttilde (t, t, y, z))) := by
  let w : 𝓣 → ℝ := fun s ↦ f_T (s, y, z) / f_Ttilde (s, y, z)
  have heq : ∀ B : ℕ, condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
      (Fin.cons t (fun i : Fin B ↦ ttilde i), (y, z)) = w t / ((1 / (B + 1 : ℝ)) * w t +
        ((B : ℝ) / (B + 1 : ℝ)) * ((∑ j ∈ Finset.range B, w (ttilde j)) / (B : ℝ))) := fun B ↦ by
    have hpos : ∀ i : Fin (B + 1),
        0 < f_Ttilde (@Fin.cons B (fun _ ↦ 𝓣) t (fun j : Fin B ↦ ttilde j) i, y, z) :=
      Fin.cases ht (fun j ↦ httilde j)
    rw [condExchGROEVal_prod_eq_ratio hpos, Fin.cons_zero]
    simp only [Fin.cons_succ]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f_T (ttilde j, y, z) / f_Ttilde (ttilde j, y, z))]
    rcases eq_or_ne B 0 with rfl | hB
    · simp [w]
    · have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB
      dsimp only [w]; field_simp [hB_ne, (by positivity : (B + 1 : ℝ) ≠ 0)]
  simp_rw [heq]
  have h1 : Tendsto (fun B : ℕ ↦ (1 / (B + 1 : ℝ)) * w t) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (w t)
  have hratio : Tendsto (fun B : ℕ ↦ (B : ℝ) / (B + 1 : ℝ)) atTop (𝓝 1) := by
    have hrew : (fun B : ℕ ↦ (B : ℝ) / (B + 1 : ℝ)) = fun B : ℕ ↦ 1 - 1 / ((B : ℝ) + 1) := by
      ext B
      have hB1 : (B : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hB1]; ring
    rw [hrew]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hden : Tendsto (fun B : ℕ ↦ (1 / (B + 1 : ℝ)) * w t +
      ((B : ℝ) / (B + 1 : ℝ)) * ((∑ j ∈ Finset.range B, w (ttilde j)) / (B : ℝ)))
      atTop (𝓝 1) := by simpa only [zero_add, mul_one] using h1.add (hratio.mul havg)
  rw [pfxCIGROEVal_apply]
  convert (tendsto_const_nhds (x := w t)).div hden one_ne_zero using 1
  rw [div_one]

/-- Markov kernel sending `a : α` to the countable i.i.d. product measure `(K a)^{⊗ ℕ}` on
`ℕ → 𝓣`. -/
noncomputable def infiniteResampleKernel {α 𝓣 : Type*} [MeasurableSpace α] [MeasurableSpace 𝓣]
    (K : Kernel α 𝓣) [IsMarkovKernel K] : Kernel α (ℕ → 𝓣) where
  toFun a := Measure.infinitePi fun _ : ℕ ↦ K a
  measurable' := TauCeti.MeasureTheory.measurable_infinitePi.comp
    (Measurable.of_eval (f := fun a (_ : ℕ) ↦ (⟨K a, inferInstance⟩ : ProbabilityMeasure 𝓣))
      fun _ ↦ K.measurable.subtype_mk)

/-- Evaluation of `infiniteResampleKernel` at `a`. -/
@[simp, grind =]
lemma infiniteResampleKernel_apply {α 𝓣 : Type*} [MeasurableSpace α] [MeasurableSpace 𝓣]
    (K : Kernel α 𝓣) [IsMarkovKernel K] (a : α) :
    infiniteResampleKernel K a = Measure.infinitePi fun _ : ℕ ↦ K a := by rfl

/-- `infiniteResampleKernel` of a Markov kernel is a Markov kernel. -/
instance isMarkovKernel_infiniteResampleKernel {α 𝓣 : Type*} [MeasurableSpace α]
    [MeasurableSpace 𝓣] (K : Kernel α 𝓣) [IsMarkovKernel K] :
    IsMarkovKernel (infiniteResampleKernel K) :=
  ⟨fun a ↦ by rw [infiniteResampleKernel_apply]; infer_instance⟩

/-- Canonical projection from `((Y, Z), T, T̃^∞)` to `((T, T̃_0, …, T̃_{B-1}), (Y, Z))`. -/
def condExchProj {𝓣 𝓨 𝓩 : Type*} (B : ℕ)
    (x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣)) : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 :=
  (@Fin.cons B (fun _ ↦ 𝓣) x.2.1 (fun i : Fin B ↦ x.2.2 i.val), x.1)

/-- Definitional expansion of `condExchProj`. -/
lemma condExchProj_def {𝓣 𝓨 𝓩 : Type*} (B : ℕ) (x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣)) :
    condExchProj B x = (@Fin.cons B (fun _ ↦ 𝓣) x.2.1 (fun i : Fin B ↦ x.2.2 i.val), x.1) := by
  rfl

/-- Evaluation of `condExchProj`. -/
@[simp]
lemma condExchProj_apply {𝓣 𝓨 𝓩 : Type*} (B : ℕ) (yz : 𝓨 × 𝓩) (t : 𝓣) (v : ℕ → 𝓣) :
    condExchProj B (yz, t, v) = (@Fin.cons B (fun _ ↦ 𝓣) t (fun i : Fin B ↦ v i.val), yz) := by
  rfl

/-- Measurability of `condExchProj`. -/
lemma measurable_condExchProj {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] (B : ℕ) :
    Measurable (condExchProj (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B) :=
  ((Measurable.comp_finCons (β := 𝓣) (n := B) (F := id) measurable_id).comp
    (measurable_snd.fst.prodMk
      ((Measurable.of_eval fun i : Fin B ↦ measurable_pi_apply i.val).comp
        measurable_snd.snd))).prodMk measurable_fst

/-- Measurability of `condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)`. -/
lemma measurable_condExchGROEVal_prod {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : Measurable f_T) (hf2 : Measurable f_Ttilde) (B : ℕ) :
    Measurable (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)) :=
  (measurable_condExchProdDensity hf1 hf2 B).div (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun σ _ ↦
      (measurable_condExchProdDensity hf1 hf2 B).comp
        ((Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst).prodMk
          measurable_snd)))

/-- General `(T, Ttilde, Y, Z)` almost-sure limit of `condExchGROEVal` assuming almost-sure
denominator positivity and almost-sure strong-law convergence of the likelihood-ratio averages. -/
theorem ae_tendsto_condExchGROEVal_pfxCIGRO_of_ae {Ω 𝓣 𝓨 𝓩 : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (ht : ∀ᵐ ω ∂Q, 0 < f_Ttilde (T ω, Y ω, Z ω))
    (httilde : ∀ᵐ ω ∂Q, ∀ i : ℕ, 0 < f_Ttilde (Ttilde i ω, Y ω, Z ω))
    (havg : ∀ᵐ ω ∂Q, Tendsto (fun B : ℕ ↦
      (∑ j ∈ Finset.range B, f_T (Ttilde j ω, Y ω, Z ω) / f_Ttilde (Ttilde j ω, Y ω, Z ω)) /
        (B : ℝ)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂Q, Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
      (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω), (Y ω, Z ω))) atTop
      (𝓝 (pfxCIGROEVal f_T f_Ttilde (T ω, T ω, Y ω, Z ω))) := by
  filter_upwards [ht, httilde, havg] with ω hωt hωtt hωavg
  exact tendsto_condExchGROEVal_prod_of_tendsto_avg
    (f_T := f_T) (f_Ttilde := f_Ttilde) (t := T ω)
    (ttilde := fun i ↦ Ttilde i ω) (y := Y ω) (z := Z ω) hωt hωtt hωavg

private lemma kernel_withDensity_pos_ae {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {ν : Measure 𝓣} {f : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf_meas : Measurable f) (yz : 𝓨 × 𝓩) :
    ∀ᵐ t ∂(ν.withDensity (fun t ↦ ENNReal.ofReal (f (t, yz.1, yz.2)))), 0 < f (t, yz.1, yz.2) := by
  have hm : AEMeasurable (fun t ↦ ENNReal.ofReal (f (t, yz.1, yz.2))) ν :=
    (hf_meas.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))).ennreal_ofReal.aemeasurable
  rw [ae_withDensity_iff' hm]
  exact Eventually.of_forall fun _ hne ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)

/-- Fiberwise integrability and unit expectation of the conditional likelihood ratio under
`ν.withDensity f_Ttilde`. -/
lemma integral_likRatio_withDensity_eq_one {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0) (yz : 𝓨 × 𝓩)
    (hprob1 : IsProbabilityMeasure (ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))) :
    Integrable (fun t ↦ f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))
        (ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) ∧
      ∫ t, f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)
          ∂(ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) = 1 := by
  have hm_pair : Measurable (fun t : 𝓣 ↦ (t, yz.1, yz.2)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hm1 : Measurable (fun t ↦ f_T (t, yz.1, yz.2)) := hf1_meas.comp hm_pair
  have h2_aem : AEMeasurable (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))) ν :=
    (hf2_meas.comp hm_pair).ennreal_ofReal.aemeasurable
  have h2_lt : ∀ᵐ t ∂ν, ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hprod_eq : (fun t ↦ (ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))).toReal •
      (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))) = fun t ↦ f_T (t, yz.1, yz.2) := by
    ext t; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf2_nn _)]
    by_cases h0 : f_Ttilde (t, yz.1, yz.2) = 0
    · rw [h0, zero_mul, hac t yz.1 yz.2 h0]
    · exact mul_div_cancel₀ _ h0
  have hlint1 : ∫⁻ t, ENNReal.ofReal (f_T (t, yz.1, yz.2)) ∂ν = 1 := by
    have h := hprob1.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  have hint1 : Integrable (fun t ↦ f_T (t, yz.1, yz.2)) ν :=
    ⟨hm1.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ hf1_nn _), hlint1]
      exact ENNReal.one_lt_top⟩
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀' h2_aem h2_lt, hprod_eq]; exact hint1
  · rw [integral_withDensity_eq_integral_toReal_smul₀ h2_aem h2_lt, hprod_eq,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hf1_nn _)
        hm1.aestronglyMeasurable, hlint1, ENNReal.toReal_one]

private lemma ae_slln_infinitePi_of_integrable {𝓣 : Type*} [MeasurableSpace 𝓣]
    (κ : Measure 𝓣) [IsProbabilityMeasure κ] {w : 𝓣 → ℝ} (hw_meas : Measurable w)
    (hw_int : Integrable w κ) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ κ),
      Tendsto (fun B : ℕ ↦ (∑ j ∈ Finset.range B, w (v j)) / (B : ℝ)) atTop
        (𝓝 (∫ t, w t ∂κ)) := by
  let μ := Measure.infinitePi fun _ : ℕ ↦ κ
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ κ) 0
  have hint0 : Integrable (fun v : ℕ → 𝓣 ↦ w (v 0)) μ := hmp0.integrable_comp_of_integrable hw_int
  have hindep : Pairwise ((· ⟂ᵢ[μ] ·) on fun k (v : ℕ → 𝓣) ↦ w (v k)) := fun i j hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ κ) (X := fun _ t ↦ w t) (fun _ ↦ hw_meas)).indepFun
      hij
  have hident : ∀ i : ℕ,
      IdentDistrib (fun v : ℕ → 𝓣 ↦ w (v i)) (fun v : ℕ → 𝓣 ↦ w (v 0)) μ μ := fun i ↦
    ⟨(hw_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hw_meas.comp (measurable_pi_apply 0)).aemeasurable, by
      change Measure.map (w ∘ Function.eval i) μ = Measure.map (w ∘ Function.eval 0) μ
      rw [← Measure.map_map hw_meas (measurable_pi_apply i),
        ← Measure.map_map hw_meas (measurable_pi_apply 0),
        (measurePreserving_eval_infinitePi _ i).map_eq, hmp0.map_eq]⟩
  have hslln := ProbabilityTheory.strong_law_ae_real (fun k (v : ℕ → 𝓣) ↦ w (v k))
    hint0 hindep hident
  have hmean : μ[fun v : ℕ → 𝓣 ↦ w (v 0)] = ∫ t, w t ∂κ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hw_meas.aestronglyMeasurable,
      hmp0.map_eq]
  rwa [hmean] at hslln

/-- Almost-sure positivity of `f_T(T, Y, Z)` and `f_Ttilde(T̃_i, Y, Z)` under the canonical
product law `Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)`. -/
lemma ae_pos_canonical {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (hf1_meas : Measurable f_T)
    (hf2_meas : Measurable f_Ttilde) (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) :
    ∀ᵐ ω ∂(Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)),
      0 < f_T (ω.2.1, ω.1.1, ω.1.2) ∧ 0 < f_Ttilde (ω.2.1, ω.1.1, ω.1.2) ∧
        ∀ i : ℕ, 0 < f_Ttilde (ω.2.2 i, ω.1.1, ω.1.2) := by
  have hm1 : MeasurableSet {ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) | 0 < f_T (ω.2.1, ω.1.1, ω.1.2)} :=
    measurableSet_lt measurable_const (hf1_meas.comp (measurable_snd.fst.prodMk measurable_fst))
  have hm2 : MeasurableSet {ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) |
      0 < f_Ttilde (ω.2.1, ω.1.1, ω.1.2)} :=
    measurableSet_lt measurable_const (hf2_meas.comp (measurable_snd.fst.prodMk measurable_fst))
  have hm3 : MeasurableSet {ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) |
      ∀ i : ℕ, 0 < f_Ttilde (ω.2.2 i, ω.1.1, ω.1.2)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (hf2_meas.comp (((measurable_pi_apply i).comp measurable_snd.snd).prodMk measurable_fst))
  refine Measure.ae_compProd_of_ae_ae (hm1.inter (hm2.inter hm3)) (Eventually.of_forall fun yz ↦ ?_)
  rw [Kernel.prod_apply]
  have hT_pos : ∀ᵐ t ∂(K_T yz), 0 < f_T (t, yz.1, yz.2) := by
    rw [hK_T yz]; exact kernel_withDensity_pos_ae hf1_meas yz
  have h1_pos : ∀ᵐ t ∂(K_T yz), 0 < f_Ttilde (t, yz.1, yz.2) := by
    filter_upwards [hT_pos] with t ht
    exact lt_of_le_of_ne (hf2_nn _) fun h0 ↦ ht.ne' (hac t yz.1 yz.2 h0.symm)
  have hK_pos : ∀ᵐ t ∂(Ksharp yz), 0 < f_Ttilde (t, yz.1, yz.2) := by
    rw [hKsharp yz]; exact kernel_withDensity_pos_ae hf2_meas yz
  have h2_pos : ∀ᵐ v ∂(infiniteResampleKernel Ksharp yz),
      ∀ i : ℕ, 0 < f_Ttilde (v i, yz.1, yz.2) := by
    rw [ae_all_iff, infiniteResampleKernel_apply]
    exact fun i ↦
      (measurePreserving_eval_infinitePi (fun _ ↦ Ksharp yz) i).quasiMeasurePreserving.ae hK_pos
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hT_pos.and h1_pos),
    Measure.quasiMeasurePreserving_snd.ae h2_pos] with p hp1 hp2
  exact ⟨hp1.1, hp1.2, hp2⟩

private lemma ae_slln_canonical {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) :
    ∀ᵐ ω ∂(Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)), Tendsto (fun B : ℕ ↦
      (∑ j ∈ Finset.range B, f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2)) /
        (B : ℝ)) atTop (𝓝 1) := by
  have hm : MeasurableSet {ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) | Tendsto (fun B : ℕ ↦
      (∑ j ∈ Finset.range B, f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2)) /
        (B : ℝ)) atTop (𝓝 1)} :=
    measurableSet_tendsto (𝓝 1) fun B ↦ (Finset.measurable_sum (Finset.range B) fun j _ ↦
      (hf1_meas.comp (((measurable_pi_apply j).comp measurable_snd.snd).prodMk
        measurable_fst)).div (hf2_meas.comp (((measurable_pi_apply j).comp
        measurable_snd.snd).prodMk measurable_fst))).div_const (B : ℝ)
  refine Measure.ae_compProd_of_ae_ae hm (Eventually.of_forall fun yz ↦ ?_)
  rw [Kernel.prod_apply]
  have hw_meas : Measurable (fun t ↦ f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)) :=
    (hf1_meas.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).div
      (hf2_meas.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  have hK_int := integral_likRatio_withDensity_eq_one (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas
    hac yz (by rw [← hK_T yz]; infer_instance)
  rw [← hKsharp yz] at hK_int
  have hslln := ae_slln_infinitePi_of_integrable (Ksharp yz) hw_meas hK_int.1
  rw [hK_int.2] at hslln
  exact Measure.quasiMeasurePreserving_snd.ae hslln

/-- Canonical-space almost-sure convergence of `condExchGROEVal B` to `pfxCIGROEVal`. -/
lemma ae_tendsto_condExchGROEVal_pfxCIGRO_canonical {𝓣 𝓨 𝓩 : Type*}
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {Q_YZ : Measure (𝓨 × 𝓩)} {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) :
    ∀ᵐ ω ∂(Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)),
      Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (condExchProj B ω)) atTop
        (𝓝 (pfxCIGROEVal f_T f_Ttilde (ω.2.1, ω.2.1, ω.1.1, ω.1.2))) := by
  filter_upwards [ae_pos_canonical (Q_YZ := Q_YZ) (ν := ν) hf2_nn hf1_meas hf2_meas hac K_T
    Ksharp hK_T hKsharp, ae_slln_canonical (Q_YZ := Q_YZ) (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas
    hac K_T Ksharp hK_T hKsharp] with ω hωp hωs
  exact tendsto_condExchGROEVal_prod_of_tendsto_avg
    (f_T := f_T) (f_Ttilde := f_Ttilde) (t := ω.2.1) (ttilde := ω.2.2)
    (y := ω.1.1) (z := ω.1.2) hωp.2.1 hωp.2.2 hωs

/-- **Limiting GRO e-variable for conditional exchangeability**: on any probability space `(Ω,
Q)` where `(T, T̃^∞)` are
conditionally independent given `(Y, Z)` with `T | (Y, Z) ~ K_T (Y, Z)` (density `f_T`) and
`T̃_i | (Y, Z) ~ Ksharp (Y, Z)` i.i.d. (density `f_Ttilde`),
`condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)` evaluated at
`(Fin.cons (T ω) T̃^B ω, (Y ω, Z ω))` converges `Q`-almost surely as `B → ∞` to
`pfxCIGROEVal f_T f_Ttilde (T ω, T ω, Y ω, Z ω)`. -/
theorem ae_tendsto_condExchGROEVal_pfxCIGRO {Ω 𝓣 𝓨 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {Q : Measure Ω} {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hT : Measurable T) (hTtilde : ∀ i, Measurable (Ttilde i))
    (hY : Measurable Y) (hZ : Measurable Z)
    (hjoint : Q.map (fun ω ↦ ((Y ω, Z ω), (T ω, fun i ↦ Ttilde i ω))) =
      (Q.map (fun ω ↦ (Y ω, Z ω))) ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) :
    ∀ᵐ ω ∂Q, Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
      (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω), (Y ω, Z ω))) atTop
      (𝓝 (pfxCIGROEVal f_T f_Ttilde (T ω, T ω, Y ω, Z ω))) := by
  let Φ : Ω → (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) := fun ω ↦ ((Y ω, Z ω), (T ω, fun i ↦ Ttilde i ω))
  have hΦ : Measurable Φ := (hY.prodMk hZ).prodMk (hT.prodMk (Measurable.of_eval hTtilde))
  have hcan := ae_tendsto_condExchGROEVal_pfxCIGRO_canonical (Q_YZ := Q.map (fun ω ↦ (Y ω, Z ω)))
    (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp
  rw [← hjoint] at hcan
  have hmeas_lhs : ∀ B : ℕ, Measurable (fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) (condExchProj B x)) := fun B ↦
    (measurable_condExchGROEVal_prod hf1_meas hf2_meas B).comp (measurable_condExchProj B)
  have hmeas_rhs : Measurable (fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      pfxCIGROEVal f_T f_Ttilde (x.2.1, x.2.1, x.1.1, x.1.2)) :=
    (hf1_meas.comp (measurable_snd.fst.prodMk measurable_fst)).div
      (hf2_meas.comp (measurable_snd.fst.prodMk measurable_fst))
  have hset : MeasurableSet {x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) |
      Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (condExchProj B x)) atTop
        (𝓝 (pfxCIGROEVal f_T f_Ttilde (x.2.1, x.2.1, x.1.1, x.1.2)))} := by
    have hset_eq : {x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) |
        Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
          (condExchProj B x)) atTop
          (𝓝 (pfxCIGROEVal f_T f_Ttilde (x.2.1, x.2.1, x.1.1, x.1.2)))} =
        {x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) |
          Tendsto (fun B ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
            (condExchProj B x) -
            pfxCIGROEVal f_T f_Ttilde (x.2.1, x.2.1, x.1.1, x.1.2)) atTop (𝓝 0)} := by
      ext x; exact tendsto_sub_nhds_zero_iff.symm
    rw [hset_eq]
    exact measurableSet_tendsto (𝓝 0) fun B ↦ (hmeas_lhs B).sub hmeas_rhs
  exact (ae_map_iff hΦ.aemeasurable hset).mp hcan

end LimitingCondExch


end Papers.arxiv_2610_11388
