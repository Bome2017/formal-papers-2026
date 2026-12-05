module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.FiniteType
public import Papers.arxiv_2602_05039.Defs
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Examples of Amenable Algebras and Non-Amenability Counter-Witness

This module formalizes the examples of amenable algebras from Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`), together with an
explicit zero-divisor discrepancy witness on `ℚ × ℚ` and a non-amenability witness on the free
algebra `FreeAlgebra ℚ (Fin 2)` under standard Lean axioms:

1. **Algebras of subexponential growth**: `HasSubexponentialGrowth`, independence of the finite
   generating set (`hasSubexponentialGrowth_iff_of_adjoin_eq_top`), polynomial growth implies
   subexponential growth (`hasSubexponentialGrowth_of_finrank_le_pow`), and subexponential growth
   implies amenability (`isAmenableAlgebra_of_hasSubexponentialGrowth`).
2. **Finitely generated commutative algebras**: polynomial word-filtration bound
   `finrank K ↥(wordSubmodule K S r) ≤ (r + 1) ^ S.card`, `hasSubexponentialGrowth_of_comm`,
   `isAmenableAlgebra_of_comm`, and an explicit zero-divisor witness showing `ℚ × ℚ` is amenable
   while `dim(V * W n) / dim(W n)` does not tend to `1` on `V = {(x, 0) | x : ℚ}`.
3. **Universal enveloping algebras of finite-dimensional Lie algebras**: Poincaré–Birkhoff–Witt
   filtration dimension bound, `hasSubexponentialGrowth_universalEnvelopingAlgebra`, and
   `isAmenableAlgebra_universalEnvelopingAlgebra`.
4. **Group algebras of finitely generated amenable groups**: monotone exhausting Følner sequence
   construction (`exists_monotone_exhausting_foelner`) and `isAmenableAlgebra_monoidAlgebra`.
5. **Non-amenability witness**: `not_isAmenableAlgebra_freeAlgebra` proving that
   `FreeAlgebra ℚ (Fin 2)` is not amenable.

## Main declarations

- `Papers.«arxiv-2602.05039».HasSubexponentialGrowth`,
  `Papers.«arxiv-2602.05039».hasSubexponentialGrowth_iff_of_adjoin_eq_top`,
  `Papers.«arxiv-2602.05039».isAmenableAlgebra_of_hasSubexponentialGrowth`
- `Papers.«arxiv-2602.05039».finrank_wordSubmodule_le_pow_of_comm`,
  `Papers.«arxiv-2602.05039».isAmenableAlgebra_of_comm`,
  `Papers.«arxiv-2602.05039».not_exists_forall_mul_ratio`,
  `Papers.«arxiv-2602.05039».prod_rat_amenable_and_not_forall_ne_bot_mul_ratio`
- `Papers.«arxiv-2602.05039».hasSubexponentialGrowth_universalEnvelopingAlgebra`,
  `Papers.«arxiv-2602.05039».isAmenableAlgebra_universalEnvelopingAlgebra`
- `Papers.«arxiv-2602.05039».exists_monotone_exhausting_foelner`,
  `Papers.«arxiv-2602.05039».isAmenableAlgebra_monoidAlgebra`
- `Papers.«arxiv-2602.05039».not_isAmenableAlgebra_freeAlgebra_field`,
  `Papers.«arxiv-2602.05039».not_isAmenableAlgebra_freeAlgebra`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Subsection 2.1 (`Example`, lines 208–222): `HasSubexponentialGrowth`,
  `hasSubexponentialGrowth_iff_of_adjoin_eq_top`, `isAmenableAlgebra_of_hasSubexponentialGrowth`,
  `isAmenableAlgebra_of_comm`, `isAmenableAlgebra_universalEnvelopingAlgebra`,
  `isAmenableAlgebra_monoidAlgebra`.
-/

public section

namespace Papers.arxiv_2602_05039

open Filter
open scoped Pointwise symmDiff Topology

/-! ### 1. Algebras of Subexponential Growth -/

section SubexponentialGrowth

/-- A finite subset `S : Finset A` of a `K`-algebra `A` has *subexponential growth* if the root
growth sequence `(dim_K A_{≤ r})^(1 / r)` tends to `1` as `r → ∞`. -/
def HasSubexponentialGrowth (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) : Prop :=
  Tendsto (fun r : ℕ ↦ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ)))
    atTop (𝓝 1)

/-- Definitional unfolding of `HasSubexponentialGrowth`. -/
theorem hasSubexponentialGrowth_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) :
    HasSubexponentialGrowth K S =
      Tendsto (fun r : ℕ ↦ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ)))
        atTop (𝓝 1) :=
  (rfl)

/-- Logical characterization of `HasSubexponentialGrowth`. -/
@[simp]
theorem hasSubexponentialGrowth_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) :
    HasSubexponentialGrowth K S ↔
      Tendsto (fun r : ℕ ↦ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ)))
        atTop (𝓝 1) :=
  Iff.rfl

/-- In a nontrivial `K`-algebra `A`, every word subspace `wordSubmodule K S r` has positive
dimension. -/
theorem finrank_wordSubmodule_pos (K : Type*) [Field K] {A : Type*} [Ring A] [Nontrivial A]
    [Algebra K A] (S : Finset A) (r : ℕ) :
    0 < Module.finrank K ↥(wordSubmodule K S r) := by
  by_contra h0
  have hbot : wordSubmodule K S r = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have h1 : (1 : A) ∈ wordSubmodule K S r := one_mem_wordSubmodule K S r
  rw [hbot, Submodule.mem_bot] at h1
  exact one_ne_zero h1

private lemma wordSubmodule_le_mul_of_le_one {K : Type*} [Field K] {A : Type*} [Ring A]
    [Algebra K A] {S S' : Finset A} {c : ℕ}
    (h1 : wordSubmodule K S 1 ≤ wordSubmodule K S' c) :
    ∀ r : ℕ, wordSubmodule K S r ≤ wordSubmodule K S' (c * r)
  | 0 => by
    rw [Nat.mul_zero, wordSubmodule_def, wordFinset_zero, Finset.coe_singleton,
      Submodule.span_singleton_le_iff_mem]
    exact one_mem_wordSubmodule K S' 0
  | r + 1 => by
    rw [wordSubmodule_def]
    refine Submodule.span_le.mpr fun a ha ↦ ?_
    rcases (mem_wordFinset_succ S r).mp ha with ha' | ⟨s, hs, w, hw, rfl⟩
    · exact wordSubmodule_mono K S' (Nat.mul_le_mul_left c (Nat.le_succ r))
        (wordSubmodule_le_mul_of_le_one h1 r (mem_wordSubmodule_of_mem_wordFinset K S ha'))
    · have hs' : s ∈ wordSubmodule K S' c :=
        h1 (mem_wordSubmodule_of_mem K S hs le_rfl)
      have hw' : w ∈ wordSubmodule K S' (c * r) :=
        wordSubmodule_le_mul_of_le_one h1 r (mem_wordSubmodule_of_mem_wordFinset K S hw)
      simpa [Nat.mul_succ, add_comm] using mul_mem_wordSubmodule K hs' hw'

private lemma hasSubexponentialGrowth_of_adjoin_eq_top_aux {K : Type*} [Field K] {A : Type*}
    [Ring A] [Algebra K A] {S S' : Finset A} (hS' : Algebra.adjoin K (S' : Set A) = ⊤)
    (hgrow : HasSubexponentialGrowth K S') :
    HasSubexponentialGrowth K S := by
  rcases subsingleton_or_nontrivial A with hsub | hnon
  · rw [hasSubexponentialGrowth_iff]
    have h0 : ∀ᶠ r : ℕ in atTop,
        (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ)) = 0 := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have _ : Subsingleton ↥(wordSubmodule K S r) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, Real.zero_rpow]
      positivity
    have h0' : ∀ᶠ r : ℕ in atTop,
        (Module.finrank K ↥(wordSubmodule K S' r) : ℝ) ^ (1 / (r : ℝ)) = 0 := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have _ : Subsingleton ↥(wordSubmodule K S' r) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, Real.zero_rpow]
      positivity
    exact hgrow.congr' (h0'.mp (h0.mono fun r hr hr' ↦ hr'.trans hr.symm))
  · obtain ⟨c0, hc0⟩ := exists_le_wordSubmodule_of_finite K hS' (wordSubmodule K S 1)
    let c : ℕ := c0 + 1
    have hc_pos : 0 < c := Nat.succ_pos c0
    have h1 : wordSubmodule K S 1 ≤ wordSubmodule K S' c :=
      hc0.trans (wordSubmodule_mono K S' (Nat.le_succ c0))
    have hle : ∀ r : ℕ, wordSubmodule K S r ≤ wordSubmodule K S' (c * r) :=
      wordSubmodule_le_mul_of_le_one h1
    have hsubseq : Tendsto (fun r : ℕ ↦ c * r) atTop atTop :=
      tendsto_atTop_mono (fun r ↦ Nat.le_mul_of_pos_left r hc_pos) tendsto_id
    have hcomp := (hgrow.comp hsubseq).rpow_const (Or.inr (Nat.cast_nonneg c))
    rw [Real.one_rpow] at hcomp
    rw [hasSubexponentialGrowth_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hdim_pos : 1 ≤ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) := by
        exact_mod_cast finrank_wordSubmodule_pos K S r
      calc (1 : ℝ) = 1 ^ (1 / (r : ℝ)) := (Real.one_rpow _).symm
        _ ≤ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ)) :=
          Real.rpow_le_rpow zero_le_one hdim_pos (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hc_pos' : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
      have hdim_le : (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ≤
          (Module.finrank K ↥(wordSubmodule K S' (c * r)) : ℝ) :=
        Nat.cast_le.mpr (Submodule.finrank_mono (hle r))
      have hexp : 1 / (r : ℝ) = (1 / ((c * r : ℕ) : ℝ)) * (c : ℝ) := by
        push_cast
        field_simp
      calc (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ))
        _ ≤ (Module.finrank K ↥(wordSubmodule K S' (c * r)) : ℝ) ^ (1 / (r : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hdim_le (by positivity)
        _ = ((Module.finrank K ↥(wordSubmodule K S' (c * r)) : ℝ) ^
              (1 / ((c * r : ℕ) : ℝ))) ^ (c : ℝ) := by
          rw [hexp, Real.rpow_mul (Nat.cast_nonneg _)]

/-- Subexponential growth is independent of the choice of finite generating set of `A`. -/
theorem hasSubexponentialGrowth_iff_of_adjoin_eq_top {K : Type*} [Field K] {A : Type*} [Ring A]
    [Algebra K A] {S S' : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hS' : Algebra.adjoin K (S' : Set A) = ⊤) :
    HasSubexponentialGrowth K S ↔ HasSubexponentialGrowth K S' :=
  ⟨hasSubexponentialGrowth_of_adjoin_eq_top_aux hS,
    hasSubexponentialGrowth_of_adjoin_eq_top_aux hS'⟩

/-- Polynomial word-filtration growth `finrank K (wordSubmodule K S r) ≤ (r + 1) ^ d` implies
subexponential growth for any nontrivial `K`-algebra. -/
theorem hasSubexponentialGrowth_of_finrank_le_pow {K : Type*} [Field K] {A : Type*} [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} {d : ℕ}
    (hle : ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ (r + 1) ^ d) :
    HasSubexponentialGrowth K S := by
  rw [hasSubexponentialGrowth_iff]
  have hshift : Tendsto (fun r : ℕ ↦ (r : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hbase : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1) ^ ((d : ℝ) / ((r : ℝ) + 1))) atTop (𝓝 1) := by
    have h1 := (tendsto_rpow_div.comp hshift).rpow_const (Or.inr (Nat.cast_nonneg d))
    rw [Real.one_rpow] at h1
    refine h1.congr' ?_
    filter_upwards with r
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hmul : Tendsto (fun r : ℕ ↦ (((r : ℝ) + 1) / (r : ℝ))) atTop (𝓝 1) := by
    have hrew : ∀ᶠ r : ℕ in atTop, ((r : ℝ) + 1) / (r : ℝ) = 1 + 1 / (r : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    simpa using (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).congr'
      (hrew.mono fun _ h ↦ h.symm)
  have hupper := hbase.rpow hmul (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r _
    have hpos : 1 ≤ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) := by
      exact_mod_cast finrank_wordSubmodule_pos K S r
    calc (1 : ℝ) = 1 ^ (1 / (r : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ)) :=
        Real.rpow_le_rpow zero_le_one hpos (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hcast : (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ≤ ((r : ℝ) + 1) ^ d := by
      exact_mod_cast hle r
    calc (Module.finrank K ↥(wordSubmodule K S r) : ℝ) ^ (1 / (r : ℝ))
      _ ≤ (((r : ℝ) + 1) ^ d) ^ (1 / (r : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
      _ = ((r : ℝ) + 1) ^ ((d : ℝ) * (1 / (r : ℝ))) := by
        rw [← Real.rpow_natCast ((r : ℝ) + 1) d, ← Real.rpow_mul (by positivity)]
      _ = (((r : ℝ) + 1) ^ ((d : ℝ) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp

private lemma exists_step_ratio_lt_of_hasSubexponentialGrowth {K : Type*} [Field K] {A : Type*}
    [Ring A] [Nontrivial A] [Algebra K A] {S : Finset A} (hgrow : HasSubexponentialGrowth K S)
    (k R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, R ≤ r ∧
      (Module.finrank K ↥(wordSubmodule K S (r + k)) : ℝ) /
        (Module.finrank K ↥(wordSubmodule K S r) : ℝ) < 1 + ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨R, le_rfl, ?_⟩
    have hpos : (0 : ℝ) < Module.finrank K ↥(wordSubmodule K S R) :=
      Nat.cast_pos.mpr (finrank_wordSubmodule_pos K S R)
    rw [Nat.add_zero, div_self hpos.ne']
    linarith
  by_contra! hcontra
  let R0 : ℕ := max R 1
  have hR0_ge : R ≤ R0 := le_max_left R 1
  have hR0_pos : 1 ≤ R0 := le_max_right R 1
  have hiter : ∀ m : ℕ, (1 + ε) ^ m ≤
      (Module.finrank K ↥(wordSubmodule K S (R0 + m * k)) : ℝ) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Nat.zero_mul, Nat.add_zero]
      exact Nat.one_le_cast.mpr (finrank_wordSubmodule_pos K S R0)
    | succ m ih =>
      have hstep := hcontra (R0 + m * k) (hR0_ge.trans (Nat.le_add_right R0 (m * k)))
      have hpos : (0 : ℝ) < Module.finrank K ↥(wordSubmodule K S (R0 + m * k)) :=
        Nat.cast_pos.mpr (finrank_wordSubmodule_pos K S (R0 + m * k))
      have hmul := (le_div_iff₀ hpos).mp hstep
      rw [pow_succ', show R0 + (m + 1) * k = R0 + m * k + k by ring]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hmul
  let δ : ℝ := (1 + ε) ^ (1 / (2 * (k : ℝ))) - 1
  have hδ_pos : 0 < δ := by
    have h1lt : (1 : ℝ) < (1 + ε) ^ (1 / (2 * (k : ℝ))) :=
      Real.one_lt_rpow (by linarith) (by positivity)
    linarith
  have hsubseq : Tendsto (fun m : ℕ ↦ R0 + m * k) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ ?_⟩
    have hmk : b ≤ m * k := le_trans hm (Nat.le_mul_of_pos_right m hk)
    omega
  have htend := hgrow.comp hsubseq
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by linarith : 1 < 1 + δ)))
  let m : ℕ := max M R0
  have hmM : M ≤ m := le_max_left M R0
  have hmR0 : R0 ≤ m := le_max_right M R0
  have hlt : (Module.finrank K ↥(wordSubmodule K S (R0 + m * k)) : ℝ) ^
      (1 / ((R0 + m * k : ℕ) : ℝ)) < 1 + δ := hM m hmM
  have hm_pos : 1 ≤ m := hR0_pos.trans hmR0
  have hden : ((R0 + m * k : ℕ) : ℝ) ≤ 2 * (m : ℝ) * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR0' : (R0 : ℝ) ≤ m := by exact_mod_cast hmR0
    have hmk : (m : ℝ) ≤ (m : ℝ) * (k : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg m) hk1
    push_cast
    linarith
  have hexp_ge : 1 / (2 * (k : ℝ)) ≤ (m : ℝ) / ((R0 + m * k : ℕ) : ℝ) := by
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((R0 + m * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_pos_left hR0_pos (m * k)
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    nlinarith
  have hlow : 1 + δ ≤ (Module.finrank K ↥(wordSubmodule K S (R0 + m * k)) : ℝ) ^
      (1 / ((R0 + m * k : ℕ) : ℝ)) := by
    calc 1 + δ = (1 + ε) ^ (1 / (2 * (k : ℝ))) := by ring
      _ ≤ (1 + ε) ^ ((m : ℝ) / ((R0 + m * k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
      _ = ((1 + ε) ^ m) ^ (1 / ((R0 + m * k : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ε) m, ← Real.rpow_mul (by positivity), mul_one_div]
      _ ≤ (Module.finrank K ↥(wordSubmodule K S (R0 + m * k)) : ℝ) ^
            (1 / ((R0 + m * k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (hiter m) (by positivity)
  linarith

/-- Every finitely generated nontrivial `K`-algebra of subexponential growth is amenable. -/
theorem isAmenableAlgebra_of_hasSubexponentialGrowth {K : Type*} [Field K] {A : Type*} [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hgrow : HasSubexponentialGrowth K S) :
    IsAmenableAlgebra K A := by
  have hex : ∀ n R : ℕ, ∃ r : ℕ, R ≤ r ∧
      (Module.finrank K ↥(wordSubmodule K S (r + n)) : ℝ) /
        (Module.finrank K ↥(wordSubmodule K S r) : ℝ) < 1 + 1 / ((n : ℝ) + 1) :=
    fun n R ↦ exists_step_ratio_lt_of_hasSubexponentialGrowth hgrow n R (by positivity)
  choose rStep hrStep_ge hrStep_lt using hex
  let rSeq : ℕ → ℕ := fun n ↦ Nat.rec (rStep 0 0) (fun k rk ↦ rStep (k + 1) (rk + 1)) n
  have hrSeq_lt : ∀ n : ℕ,
      (Module.finrank K ↥(wordSubmodule K S (rSeq n + n)) : ℝ) /
        (Module.finrank K ↥(wordSubmodule K S (rSeq n)) : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact hrStep_lt 0 0
    | succ k => exact hrStep_lt (k + 1) (rSeq k + 1)
  have hrSeq_strict : StrictMono rSeq :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hrStep_ge (k + 1) (rSeq k + 1))
  let W : ℕ → Submodule K A := fun n ↦ wordSubmodule K S (rSeq n)
  have hWfin : ∀ n, Module.Finite K ↥(W n) := fun n ↦
    wordSubmodule.instModuleFinite K S (rSeq n)
  rw [isAmenableAlgebra_iff]
  refine ⟨W, (wordSubmodule_mono K S).comp hrSeq_strict.monotone, hWfin, ?_, ?_⟩
  · refine top_unique ?_
    rw [← iSup_wordSubmodule_eq_top K hS]
    exact iSup_le fun r ↦ le_iSup_of_le r
      (wordSubmodule_mono K S (hrSeq_strict.id_le r))
  · intro V hV
    let _ := hV
    obtain ⟨k, hk⟩ := exists_le_wordSubmodule_of_finite K hS V
    have hupper : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with n
      have hpos : (0 : ℝ) < Module.finrank K ↥(W n) :=
        Nat.cast_pos.mpr (finrank_wordSubmodule_pos K S (rSeq n))
      rw [le_div_iff₀ hpos, one_mul]
      let _ := hWfin n
      let hVW_fin : Module.Finite K ↥(V * W n) :=
        @finite_mul_submodule K A _ _ _ V (W n) hV (hWfin n)
      let _ : Module.Finite K ↥(W n ⊔ V * W n) :=
        Module.Finite.iff_fg.mpr
          ((Module.Finite.iff_fg.mp (hWfin n)).sup (Module.Finite.iff_fg.mp hVW_fin))
      exact Nat.cast_le.mpr (Submodule.finrank_mono le_sup_left)
    · filter_upwards [eventually_ge_atTop k] with n hn
      have hsup_le : W n ⊔ V * W n ≤ wordSubmodule K S (rSeq n + n) := by
        refine sup_le (wordSubmodule_mono K S (Nat.le_add_right _ _)) ?_
        calc V * W n
          _ ≤ wordSubmodule K S k * W n := mul_le_mul_left hk (W n)
          _ ≤ wordSubmodule K S (k + rSeq n) := wordSubmodule_mul_le K S k (rSeq n)
          _ ≤ wordSubmodule K S (rSeq n + n) := wordSubmodule_mono K S (by omega)
      have hdim_le : (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) ≤
          (Module.finrank K ↥(wordSubmodule K S (rSeq n + n)) : ℝ) :=
        Nat.cast_le.mpr (Submodule.finrank_mono hsup_le)
      exact (div_le_div_of_nonneg_right hdim_le (Nat.cast_nonneg _)).trans (hrSeq_lt n).le

end SubexponentialGrowth

/-! ### 2. Finitely Generated Commutative Algebras and Zero-Divisor Witness -/

section CommutativeAlgebras

private lemma list_prod_eq_finset_prod_count {A : Type*} [CommMonoid A] [DecidableEq A]
    (S : Finset A) :
    ∀ {l : List A}, (∀ x ∈ l, x ∈ S) → ∏ s : S, s.1 ^ l.count s.1 = l.prod
  | [], _ => by simp
  | x :: xs, hlS => by
    have hxS : x ∈ S := hlS x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ S := fun y hy ↦ hlS y (List.mem_cons_of_mem x hy)
    have hfactor : ∀ s : S, s.1 ^ List.count s.1 (x :: xs) =
        (if s.1 = x then x else 1) * s.1 ^ List.count s.1 xs := by
      intro s
      rw [List.count_cons]
      by_cases h : s.1 = x
      · subst h
        simp [pow_succ']
      · have hbeq : (x == s.1) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hbeq]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    rw [list_prod_eq_finset_prod_count S hxs, List.prod_cons]
    congr 1
    have hmem : (⟨x, hxS⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hmem]
    simp only [ite_true]
    have h1 : ∏ s ∈ Finset.univ.erase (⟨x, hxS⟩ : S), (if s.1 = x then x else 1) = 1 := by
      refine Finset.prod_eq_one fun s hs ↦ ?_
      have hne : s.1 ≠ x := fun heq ↦ (Finset.ne_of_mem_erase hs) (Subtype.ext heq)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [h1, mul_one]

private lemma wordFinset_subset_image_comm {A : Type*} [CommMonoid A] [DecidableEq A]
    (S : Finset A) (r : ℕ) :
    wordFinset S r ⊆ Finset.univ.image (fun f : S → Fin (r + 1) ↦ ∏ s : S, s.1 ^ (f s).1) := by
  intro a ha
  obtain ⟨l, hl, hlS, rfl⟩ := (mem_wordFinset_iff_exists_list S).mp ha
  refine Finset.mem_image.mpr ⟨fun s ↦ ⟨l.count s.1, Nat.lt_succ_of_le
    (List.count_le_length.trans hl)⟩, Finset.mem_univ _, ?_⟩
  exact list_prod_eq_finset_prod_count S hlS

/-- Polynomial growth bound for commutative `K`-algebras: words of length at most `r` in a finite
subset `S` span a subspace of dimension at most `(r + 1) ^ S.card`. -/
theorem finrank_wordSubmodule_le_pow_of_comm (K : Type*) [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (S : Finset A) (r : ℕ) :
    Module.finrank K ↥(wordSubmodule K S r) ≤ (r + 1) ^ S.card := by
  classical
  calc Module.finrank K ↥(wordSubmodule K S r)
    _ ≤ (wordFinset S r).card := finrank_wordSubmodule_le_card K S r
    _ ≤ (Finset.univ.image (fun f : S → Fin (r + 1) ↦ ∏ s : S, s.1 ^ (f s).1)).card :=
      Finset.card_le_card (wordFinset_subset_image_comm S r)
    _ ≤ (Finset.univ : Finset (S → Fin (r + 1))).card := Finset.card_image_le
    _ = (r + 1) ^ S.card := by simp

/-- Every finite subset of a nontrivial commutative `K`-algebra has subexponential growth. -/
theorem hasSubexponentialGrowth_of_comm (K : Type*) [Field K] {A : Type*} [CommRing A]
    [Nontrivial A] [Algebra K A] (S : Finset A) :
    HasSubexponentialGrowth K S :=
  hasSubexponentialGrowth_of_finrank_le_pow (finrank_wordSubmodule_le_pow_of_comm K S)

/-- Every finitely generated nontrivial commutative `K`-algebra is amenable. -/
theorem isAmenableAlgebra_of_comm (K A : Type*) [Field K] [CommRing A] [Nontrivial A]
    [Algebra K A] [Algebra.FiniteType K A] :
    IsAmenableAlgebra K A := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  exact isAmenableAlgebra_of_hasSubexponentialGrowth hS (hasSubexponentialGrowth_of_comm K S)

/-- Any associative `K`-algebra `A` fails the literal Følner ratio
`dim(V * W n) / dim(W n) → 1` when quantified over all finite-dimensional subspaces including
`V = ⊥`. -/
theorem not_exists_forall_mul_ratio (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    ¬ ∃ W : ℕ → Submodule K A, Monotone W ∧ (∀ n, Module.Finite K ↥(W n)) ∧
        (⨆ n, W n = ⊤) ∧
        ∀ V : Submodule K A, Module.Finite K ↥V →
          Tendsto (fun n ↦ (Module.finrank K ↥(V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ))
            atTop (𝓝 1) := by
  rintro ⟨W, _, _, _, hlim⟩
  have hbot : Module.Finite K ↥(⊥ : Submodule K A) := inferInstance
  have htend := hlim ⊥ hbot
  have hzero : (fun n ↦ (Module.finrank K ↥((⊥ : Submodule K A) * W n) : ℝ) /
      (Module.finrank K ↥(W n) : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext n
    rw [Submodule.bot_mul, finrank_bot, Nat.cast_zero, zero_div]
  rw [hzero] at htend
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) htend)

/-- Discrepancy witness for zero divisors: `ℚ × ℚ` is an amenable `ℚ`-algebra, yet for the nonzero
ideal `V = {(x, 0) | x : ℚ}` there is no exhausting sequence `W : ℕ → Submodule ℚ (ℚ × ℚ)` with
`dim(V * W n) / dim(W n) → 1`. -/
theorem prod_rat_amenable_and_not_forall_ne_bot_mul_ratio :
    IsAmenableAlgebra ℚ (ℚ × ℚ) ∧
      ¬ ∃ W : ℕ → Submodule ℚ (ℚ × ℚ), Monotone W ∧ (∀ n, Module.Finite ℚ ↥(W n)) ∧
          (⨆ n, W n = ⊤) ∧
          ∀ V : Submodule ℚ (ℚ × ℚ), Module.Finite ℚ ↥V → V ≠ ⊥ →
            Tendsto (fun n ↦ (Module.finrank ℚ ↥(V * W n) : ℝ) / (Module.finrank ℚ ↥(W n) : ℝ))
              atTop (𝓝 1) := by
  let S : Finset (ℚ × ℚ) := {(1, 0), (0, 1)}
  have hfg : Algebra.FiniteType ℚ (ℚ × ℚ) := by
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    let A₀ : Subalgebra ℚ (ℚ × ℚ) := Algebra.adjoin ℚ (S : Set (ℚ × ℚ))
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ A₀ := Algebra.subset_adjoin (by simp [S])
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ A₀ := Algebra.subset_adjoin (by simp [S])
    have eq_ab : (a, b) = a • ((1 : ℚ), (0 : ℚ)) + b • ((0 : ℚ), (1 : ℚ)) := by
      ext <;> simp
    rw [eq_ab]
    exact A₀.add_mem (A₀.smul_mem h10 a) (A₀.smul_mem h01 b)
  refine ⟨isAmenableAlgebra_of_comm ℚ (ℚ × ℚ), ?_⟩
  rintro ⟨W, hmono, _, hsup, hlim⟩
  let V : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  have hVfin : Module.Finite ℚ ↥V := inferInstance
  have hVne : V ≠ ⊥ := by
    intro hbot
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ V := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hdir : Directed (· ≤ ·) W := hmono.directed_le
  have h10_top : ((1 : ℚ), (0 : ℚ)) ∈ ⨆ n, W n := by rw [hsup]; trivial
  have h01_top : ((0 : ℚ), (1 : ℚ)) ∈ ⨆ n, W n := by rw [hsup]; trivial
  obtain ⟨n₁, hn₁⟩ := (Submodule.mem_iSup_of_directed W hdir).mp h10_top
  obtain ⟨n₂, hn₂⟩ := (Submodule.mem_iSup_of_directed W hdir).mp h01_top
  let N : ℕ := max n₁ n₂
  have hW_top : ∀ n ≥ N, W n = ⊤ := by
    intro n hn
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have h1 : ((1 : ℚ), (0 : ℚ)) ∈ W n := hmono ((le_max_left n₁ n₂).trans hn) hn₁
    have h2 : ((0 : ℚ), (1 : ℚ)) ∈ W n := hmono ((le_max_right n₁ n₂).trans hn) hn₂
    have eq_ab : (a, b) = a • ((1 : ℚ), (0 : ℚ)) + b • ((0 : ℚ), (1 : ℚ)) := by
      ext <;> simp
    rw [eq_ab]
    exact (W n).add_mem ((W n).smul_mem a h1) ((W n).smul_mem b h2)
  have hVW_le : ∀ n, V * W n ≤ V := by
    intro n
    rw [Submodule.mul_le]
    rintro _ ⟨x, rfl⟩ ⟨y₁, y₂⟩ _
    exact ⟨x * y₁, by ext <;> simp⟩
  have hfinrank_V : Module.finrank ℚ ↥V = 1 := by
    have hinj : Function.Injective (LinearMap.inl ℚ ℚ ℚ) := fun x y hxy ↦
      congrArg Prod.fst hxy
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have hfinrank_top : Module.finrank ℚ ↥(⊤ : Submodule ℚ (ℚ × ℚ)) = 2 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_self]
  have hle_half : ∀ᶠ n in atTop,
      (Module.finrank ℚ ↥(V * W n) : ℝ) / (Module.finrank ℚ ↥(W n) : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdimVW : Module.finrank ℚ ↥(V * W n) ≤ 1 :=
      (Submodule.finrank_mono (hVW_le n)).trans_eq hfinrank_V
    have hdimVW' : (Module.finrank ℚ ↥(V * W n) : ℝ) ≤ 1 := by exact_mod_cast hdimVW
    have hdimW' : (Module.finrank ℚ ↥(W n) : ℝ) = 2 := by
      rw [hW_top n hn, hfinrank_top]
      norm_num
    rw [hdimW']
    linarith
  have htend := hlim V hVfin hVne
  have hgt : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) < (Module.finrank ℚ ↥(V * W n) : ℝ) / (Module.finrank ℚ ↥(W n) : ℝ) :=
    htend.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hle, hlt⟩ := (hle_half.and hgt).exists
  linarith

end CommutativeAlgebras

/-! ### 3. Universal Enveloping Algebras of Finite-Dimensional Lie Algebras -/

section UniversalEnveloping

/-- The universal enveloping algebra of any Lie algebra over a field `K` is nontrivial. -/
local instance instNontrivialUniversalEnvelopingAlgebra (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] : Nontrivial (UniversalEnvelopingAlgebra K L) := by
  let ε : UniversalEnvelopingAlgebra K L →ₐ[K] K := UniversalEnvelopingAlgebra.lift K 0
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have hε : ε 1 = ε 0 := congrArg ε h10
  rw [map_one, map_zero] at hε
  exact one_ne_zero hε

private lemma finrank_pbwFiltration_le_pow (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (r : ℕ) :
    Module.finrank K ↥(TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L r) ≤
      (r + 1) ^ Module.finrank K L := by
  classical
  let n : ℕ := Module.finrank K L
  let b : Module.Basis (Fin n) K L := Module.finBasis K L
  rw [← b.span_image_pbwBasis_eq_pbwFiltration r]
  let E : Finset (Fin n →₀ ℕ) :=
    (Finset.univ : Finset (Fin n → Fin (r + 1))).image
      (fun f ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1))
  have hsub : {d : Fin n →₀ ℕ | d.degree ≤ r} ⊆ (E : Set (Fin n →₀ ℕ)) := by
    intro d hd
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun i ↦ ⟨d i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · by_cases hi : i ∈ d.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hd
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le r
    · ext i; simp
  have himg : b.pbwBasis '' {d : Fin n →₀ ℕ | d.degree ≤ r} ⊆
      ((E.image b.pbwBasis : Finset (UniversalEnvelopingAlgebra K L)) :
        Set (UniversalEnvelopingAlgebra K L)) := by
    rw [Finset.coe_image]
    exact Set.image_mono hsub
  calc Module.finrank K ↥(Submodule.span K (b.pbwBasis '' {d : Fin n →₀ ℕ | d.degree ≤ r}))
    _ ≤ Module.finrank K ↥(Submodule.span K
          ((E.image b.pbwBasis : Finset (UniversalEnvelopingAlgebra K L)) :
            Set (UniversalEnvelopingAlgebra K L))) := by
      have _ : Module.Finite K ↥(Submodule.span K
          ((E.image b.pbwBasis : Finset (UniversalEnvelopingAlgebra K L)) :
            Set (UniversalEnvelopingAlgebra K L))) :=
        FiniteDimensional.span_of_finite K (E.image b.pbwBasis).finite_toSet
      exact Submodule.finrank_mono (Submodule.span_mono himg)
    _ ≤ (E.image b.pbwBasis).card :=
      (finrank_span_le_card _).trans_eq (by simp)
    _ ≤ E.card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin n → Fin (r + 1))).card := Finset.card_image_le
    _ = (r + 1) ^ n := by simp

/-- For a finite-dimensional Lie algebra `L` over `K`, any finite generating set of
`UniversalEnvelopingAlgebra K L` has subexponential growth. -/
theorem hasSubexponentialGrowth_universalEnvelopingAlgebra (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] {S : Finset (UniversalEnvelopingAlgebra K L)}
    (hS : Algebra.adjoin K (S : Set (UniversalEnvelopingAlgebra K L)) = ⊤) :
    HasSubexponentialGrowth K S := by
  classical
  let b : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L
  let S₀ : Finset (UniversalEnvelopingAlgebra K L) :=
    Finset.univ.image (fun i ↦ UniversalEnvelopingAlgebra.ι K (b i))
  have hlieSpan : LieSubalgebra.lieSpan K L (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    exact Submodule.span_le.mpr LieSubalgebra.subset_lieSpan hx
  have hS₀ : Algebra.adjoin K (S₀ : Set (UniversalEnvelopingAlgebra K L)) = ⊤ := by
    have himg : (S₀ : Set (UniversalEnvelopingAlgebra K L)) =
        UniversalEnvelopingAlgebra.ι K '' Set.range b := by
      ext u
      simp [S₀]
    rw [himg]
    exact TauCeti.UniversalEnvelopingAlgebra.adjoin_image_ι_eq_top K L hlieSpan
  have hle_pbw : ∀ r : ℕ, wordSubmodule K S₀ r ≤
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L r := by
    intro r
    rw [wordSubmodule_def]
    refine Submodule.span_le.mpr fun u hu ↦ ?_
    obtain ⟨l, hl, hlS₀, rfl⟩ := (mem_wordFinset_iff_exists_list S₀).mp hu
    have hex : ∀ x ∈ l, ∃ y : L, UniversalEnvelopingAlgebra.ι K y = x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hlS₀ x hx)
      exact ⟨b i, rfl⟩
    choose f hf using hex
    let lL : List L := l.attach.map fun x ↦ f x.1 x.2
    have hmap : lL.map (UniversalEnvelopingAlgebra.ι K) = l := by
      simp only [lL, List.map_map, Function.comp_def]
      conv_rhs => rw [← List.attach_map_subtype_val l]
      exact List.map_congr_left fun x _ ↦ hf x.1 x.2
    have hlen : lL.length ≤ r := by simpa [lL] using hl
    rw [← hmap]
    exact TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration K L hlen
  have hdim_le : ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S₀ r) ≤
      (r + 1) ^ Module.finrank K L := by
    intro r
    have _ : Module.Finite K ↥(TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L r) := by
      rw [← b.span_image_pbwBasis_eq_pbwFiltration r]
      let E : Finset (Fin (Module.finrank K L) →₀ ℕ) :=
        (Finset.univ : Finset (Fin (Module.finrank K L) → Fin (r + 1))).image
          (fun f ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1))
      have hsub : {d : Fin (Module.finrank K L) →₀ ℕ | d.degree ≤ r} ⊆ E := by
        intro d hd
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨fun i ↦ ⟨d i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, by ext i; simp⟩
        by_cases hi : i ∈ d.support
        · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hd
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le r
      exact FiniteDimensional.span_of_finite K ((E.finite_toSet.subset hsub).image b.pbwBasis)
    exact (Submodule.finrank_mono (hle_pbw r)).trans (finrank_pbwFiltration_le_pow K L r)
  have hgrow₀ : HasSubexponentialGrowth K S₀ :=
    hasSubexponentialGrowth_of_finrank_le_pow hdim_le
  exact (hasSubexponentialGrowth_iff_of_adjoin_eq_top hS hS₀).mpr hgrow₀

/-- The universal enveloping algebra of any finite-dimensional Lie algebra over `K` is amenable. -/
theorem isAmenableAlgebra_universalEnvelopingAlgebra (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] :
    IsAmenableAlgebra K (UniversalEnvelopingAlgebra K L) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := UniversalEnvelopingAlgebra K L)
  exact isAmenableAlgebra_of_hasSubexponentialGrowth hS
    (hasSubexponentialGrowth_universalEnvelopingAlgebra K L hS)

end UniversalEnveloping

/-! ### 4. Group Algebras of Finitely Generated Amenable Groups -/

section GroupAlgebras

private lemma countable_of_group_fg (Γ : Type*) [Group Γ] [Group.FG Γ] : Countable Γ := by
  classical
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp ‹Group.FG Γ›
  let T : Finset Γ := S ∪ S.image (·⁻¹)
  have hT : Submonoid.closure (T : Set Γ) = ⊤ := by
    have hcoe : (T : Set Γ) = (S : Set Γ) ∪ (S : Set Γ)⁻¹ := by
      ext x
      simp [T, Set.mem_inv]
    rw [hcoe, ← Subgroup.closure_toSubmonoid, hS]
    rfl
  have hsurj : Function.Surjective (fun l : List T ↦ (l.map Subtype.val).prod) := by
    intro g
    have hg : g ∈ Submonoid.closure (T : Set Γ) := by rw [hT]; trivial
    obtain ⟨r, hr⟩ := (mem_submonoid_closure_iff_exists_wordFinset T).mp hg
    obtain ⟨l, _, hlT, rfl⟩ := (mem_wordFinset_iff_exists_list T).mp hr
    refine ⟨l.attach.map (fun x ↦ ⟨x.1, hlT x.1 x.2⟩), ?_⟩
    simp [List.map_map, Function.comp_def]
  have _ : Finite T := T.finite_toSet
  exact Function.Surjective.countable hsurj

private lemma exists_large_foelner_finset {Γ : Type*} [Group Γ] [Infinite Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ] [TauCeti.Amenable Γ]
    (K₀ : Finset Γ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset Γ, M ≤ E.card ∧ ∀ g ∈ K₀, (((g • E) ∆ E).card : ℝ) < ε * (E.card : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain ⟨E, _, hE⟩ := (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable Γ›) K₀ ε hε
    exact ⟨E, Nat.zero_le _, hE⟩
  obtain ⟨T, hTcard⟩ := Infinite.exists_subset_card_eq Γ M
  let δ : ℝ := min ε (1 / (M : ℝ))
  have hδ_pos : 0 < δ := lt_min hε (by positivity)
  obtain ⟨E, hEne, hE⟩ :=
    (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable Γ›) (K₀ ∪ T) δ hδ_pos
  refine ⟨E, ?_, fun g hg ↦ ?_⟩
  · by_contra hlt
    have hEcard_lt : E.card < M := Nat.lt_of_not_ge hlt
    obtain ⟨e₀, he₀⟩ := hEne
    let bad : Finset Γ := E.image (fun x ↦ x * e₀⁻¹)
    have hbad_card : bad.card < M :=
      lt_of_le_of_lt Finset.card_image_le hEcard_lt
    have hex_good : (T \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : T ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨t, ht⟩ := hex_good
    have htT : t ∈ T := (Finset.mem_sdiff.mp ht).1
    have ht_not_bad : t ∉ bad := (Finset.mem_sdiff.mp ht).2
    have hte₀_not : t * e₀ ∉ E := by
      intro hmem
      apply ht_not_bad
      refine Finset.mem_image.mpr ⟨t * e₀, hmem, ?_⟩
      group
    have hte₀_smul : t * e₀ ∈ t • E := Finset.mem_smul_finset.mpr ⟨e₀, he₀, rfl⟩
    have hsymm_pos : 1 ≤ (((t • E) ∆ E).card : ℝ) := by
      have hne : ((t • E) ∆ E).Nonempty :=
        ⟨t * e₀, Finset.mem_symmDiff.mpr (Or.inl ⟨hte₀_smul, hte₀_not⟩)⟩
      exact_mod_cast hne.card_pos
    have hlt_δ := hE t (Finset.mem_union_right K₀ htT)
    have hδ_le : δ * (E.card : ℝ) < 1 := by
      have h1 : δ ≤ 1 / (M : ℝ) := min_le_right ε _
      have h2 : (E.card : ℝ) < (M : ℝ) := by exact_mod_cast hEcard_lt
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      calc δ * (E.card : ℝ) ≤ (1 / (M : ℝ)) * (E.card : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ < (1 / (M : ℝ)) * (M : ℝ) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 1 := one_div_mul_cancel hM_pos.ne'
    linarith
  · exact (hE g (Finset.mem_union_left T hg)).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left ε _) (Nat.cast_nonneg _))

/-- Every finitely generated discrete amenable group admits a monotone, exhausting Følner sequence
`F : ℕ → Finset Γ` of nonempty finite subsets such that `|(g • F n) \ F n| / |F n| → 0` for all
`g ∈ Γ`. -/
theorem exists_monotone_exhausting_foelner (Γ : Type*) [Group Γ] [Group.FG Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ] [TauCeti.Amenable Γ] :
    ∃ F : ℕ → Finset Γ, Monotone F ∧ (∀ n, (F n).Nonempty) ∧ (∀ g : Γ, ∃ n, g ∈ F n) ∧
      ∀ g : Γ, Tendsto (fun n ↦ (((g • F n) \ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0) := by
  rcases finite_or_infinite Γ with hfin | hinf
  · let _ : Fintype Γ := Fintype.ofFinite Γ
    refine ⟨fun _ ↦ Finset.univ, monotone_const, fun _ ↦ Finset.univ_nonempty,
      fun g ↦ ⟨0, Finset.mem_univ g⟩, fun g ↦ ?_⟩
    have hzero : (fun _ : ℕ ↦ (((g • (Finset.univ : Finset Γ)) \ Finset.univ).card : ℝ) /
        ((Finset.univ : Finset Γ).card : ℝ)) = fun _ ↦ 0 := by
      ext n
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · have _ : Countable Γ := countable_of_group_fg Γ
    obtain ⟨enum, henum⟩ := exists_surjective_nat Γ
    let Kseq : ℕ → Finset Γ := fun n ↦ (Finset.range (n + 1)).image enum
    have hexStep : ∀ (n : ℕ) (P : Finset Γ), ∃ E : Finset Γ,
        (n + 1) * (P.card + 1) ≤ E.card ∧
        ∀ g ∈ Kseq n, (((g • E) ∆ E).card : ℝ) < (1 / ((n : ℝ) + 1)) * (E.card : ℝ) :=
      fun n P ↦ exists_large_foelner_finset (Kseq n) ((n + 1) * (P.card + 1)) (by positivity)
    choose Estep hEstep_card hEstep_foelner using hexStep
    let F : ℕ → Finset Γ := fun n ↦
      Nat.rec ({enum 0} ∪ Estep 0 {enum 0})
        (fun k Fk ↦ insert (enum (k + 1)) Fk ∪ Estep (k + 1) (insert (enum (k + 1)) Fk)) n
    have hmono : Monotone F := monotone_nat_of_le_succ fun k ↦
      (Finset.subset_insert _ _).trans Finset.subset_union_left
    have hne : ∀ n, (F n).Nonempty := by
      intro n
      have h0 : enum 0 ∈ F 0 := Finset.mem_union_left _ (Finset.mem_singleton_self _)
      exact ⟨enum 0, hmono (Nat.zero_le n) h0⟩
    have hexh : ∀ g : Γ, ∃ n, g ∈ F n := by
      intro g
      obtain ⟨n, rfl⟩ := henum g
      refine ⟨n, ?_⟩
      cases n with
      | zero => exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      | succ k => exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    refine ⟨F, hmono, hne, hexh, fun g ↦ ?_⟩
    obtain ⟨n₀, rfl⟩ := henum g
    have hbound : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [mul_zero] at h1
      simpa [div_eq_mul_inv] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards with n
      positivity
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      let P : Finset Γ :=
        match n with
        | 0 => {enum 0}
        | k + 1 => insert (enum (k + 1)) (F k)
      let E : Finset Γ := Estep n P
      have hFn_eq : F n = P ∪ E := by
        cases n <;> rfl
      have hE_card : (n + 1) * (P.card + 1) ≤ E.card := hEstep_card n P
      have hgK : enum n₀ ∈ Kseq n :=
        Finset.mem_image.mpr ⟨n₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
      have hE_foel : (((enum n₀ • E) ∆ E).card : ℝ) < (1 / ((n : ℝ) + 1)) * (E.card : ℝ) :=
        hEstep_foelner n P (enum n₀) hgK
      have hsdiff_sub : (enum n₀ • (P ∪ E)) \ (P ∪ E) ⊆
          (enum n₀ • P) ∪ ((enum n₀ • E) ∆ E) := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.smul_finset_union] at hx
        rcases Finset.mem_union.mp hx.1 with hxP | hxE
        · exact Finset.mem_union_left _ hxP
        · refine Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hxE, ?_⟩))
          exact fun hmem ↦ hx.2 (Finset.mem_union_right _ hmem)
      have hsdiff_card : (((enum n₀ • F n) \ F n).card : ℝ) ≤
          (P.card : ℝ) + (((enum n₀ • E) ∆ E).card : ℝ) := by
        rw [hFn_eq]
        have h1 : ((enum n₀ • (P ∪ E)) \ (P ∪ E)).card ≤
            (enum n₀ • P).card + ((enum n₀ • E) ∆ E).card :=
          (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
        rw [Finset.card_smul_finset] at h1
        exact_mod_cast h1
      have hE_le_F : (E.card : ℝ) ≤ ((F n).card : ℝ) := by
        rw [hFn_eq]
        exact_mod_cast Finset.card_le_card Finset.subset_union_right
      have hP_le : (P.card : ℝ) ≤ (1 / ((n : ℝ) + 1)) * (E.card : ℝ) := by
        have hcast : (((n + 1) * P.card : ℕ) : ℝ) ≤ (E.card : ℝ) := by
          have hnat : (n + 1) * P.card ≤ E.card :=
            (Nat.mul_le_mul_left (n + 1) (Nat.le_succ P.card)).trans hE_card
          exact_mod_cast hnat
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        push_cast at hcast
        linarith
      have hF_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hne n).card_pos
      rw [div_le_iff₀ hF_pos]
      calc (((enum n₀ • F n) \ F n).card : ℝ)
        _ ≤ (P.card : ℝ) + (((enum n₀ • E) ∆ E).card : ℝ) := hsdiff_card
        _ ≤ (1 / ((n : ℝ) + 1)) * (E.card : ℝ) + (1 / ((n : ℝ) + 1)) * (E.card : ℝ) :=
          add_le_add hP_le hE_foel.le
        _ = (2 / ((n : ℝ) + 1)) * (E.card : ℝ) := by ring
        _ ≤ (2 / ((n : ℝ) + 1)) * ((F n).card : ℝ) :=
          mul_le_mul_of_nonneg_left hE_le_F (by positivity)

private lemma finrank_span_image_basis_monoidAlgebra (K : Type*) [Field K] {Γ : Type*}
    (S : Finset Γ) :
    Module.finrank K ↥(Submodule.span K ((MonoidAlgebra.basis Γ K) '' (S : Set Γ))) = S.card := by
  classical
  have hinj : Function.Injective (MonoidAlgebra.basis Γ K) :=
    (MonoidAlgebra.basis Γ K).injective
  have hcoe : (MonoidAlgebra.basis Γ K) '' (S : Set Γ) =
      ((S.image (MonoidAlgebra.basis Γ K) : Finset (MonoidAlgebra K Γ)) :
        Set (MonoidAlgebra K Γ)) := (Finset.coe_image).symm
  have hli : LinearIndepOn K id
      ((S.image (MonoidAlgebra.basis Γ K) : Finset (MonoidAlgebra K Γ)) :
        Set (MonoidAlgebra K Γ)) := by
    have hli_all : LinearIndepOn K id (Set.range (MonoidAlgebra.basis Γ K)) := by
      simpa using (MonoidAlgebra.basis Γ K).linearIndependent.linearIndepOn_id
    refine hli_all.mono ?_
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨g, _, rfl⟩ := hx
    exact ⟨g, rfl⟩
  rw [hcoe, finrank_span_finset_eq_card hli, Finset.card_image_of_injective S hinj]

/-- The group algebra `MonoidAlgebra K Γ` of any finitely generated discrete amenable group `Γ`
over a field `K` is an amenable `K`-algebra. -/
theorem isAmenableAlgebra_monoidAlgebra (K Γ : Type*) [Field K] [Group Γ] [Group.FG Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ] [TauCeti.Amenable Γ] :
    IsAmenableAlgebra K (MonoidAlgebra K Γ) := by
  classical
  obtain ⟨F, hFmono, hFne, hFexh, hFfoel⟩ := exists_monotone_exhausting_foelner Γ
  let b : Module.Basis Γ K (MonoidAlgebra K Γ) := MonoidAlgebra.basis Γ K
  let spanSet : Finset Γ → Submodule K (MonoidAlgebra K Γ) := fun S ↦
    Submodule.span K (b '' (S : Set Γ))
  let W : ℕ → Submodule K (MonoidAlgebra K Γ) := fun n ↦ spanSet (F n)
  have hWmono : Monotone W := fun m n hmn ↦
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (hFmono hmn)))
  have hWfin : ∀ n, Module.Finite K ↥(W n) := fun n ↦
    FiniteDimensional.span_of_finite K ((F n).finite_toSet.image b)
  have hWdim : ∀ n, Module.finrank K ↥(W n) = (F n).card :=
    fun n ↦ finrank_span_image_basis_monoidAlgebra K (F n)
  have hWsup : ⨆ n, W n = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨n, hn⟩ := hFexh g
    exact Submodule.mem_iSup_of_mem n
      (Submodule.subset_span ⟨g, hn, rfl⟩)
  rw [isAmenableAlgebra_iff]
  refine ⟨W, hWmono, hWfin, hWsup, fun V hV ↦ ?_⟩
  obtain ⟨B, hB⟩ := Module.finite_def.mp hV
  let suppV : Finset Γ := B.biUnion fun v ↦ v.1.coeff.support
  have hV_le : V ≤ spanSet suppV := by
    intro x hx
    have hxB : (⟨x, hx⟩ : V) ∈ Submodule.span K (B : Set V) := by rw [hB]; trivial
    have himg : x ∈ Submodule.span K (Subtype.val '' (B : Set V)) := by
      simpa [Submodule.map_span] using Submodule.mem_map_of_mem (f := V.subtype) hxB
    refine Submodule.span_le.mpr ?_ himg
    rintro y ⟨v, hvB, rfl⟩
    rw [← MonoidAlgebra.sum_coeff_single v.1, Finsupp.sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hg_supp : g ∈ suppV := Finset.mem_biUnion.mpr ⟨v, hvB, hg⟩
    have hsingle : MonoidAlgebra.single g (v.1.coeff g) = v.1.coeff g • b g := by
      simp [b]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg_supp, rfl⟩)
  have hmul_le : ∀ n, W n ⊔ V * W n ≤
      spanSet (F n ∪ suppV.biUnion (fun g ↦ g • F n)) := by
    intro n
    refine sup_le ?_ ?_
    · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    · calc V * W n ≤ spanSet suppV * spanSet (F n) := mul_le_mul_left hV_le (W n)
        _ ≤ spanSet (F n ∪ suppV.biUnion (fun g ↦ g • F n)) := by
          rw [Submodule.span_mul_span, Submodule.span_le]
          rintro z ⟨x, ⟨g, hg, rfl⟩, y, ⟨h, hh, rfl⟩, rfl⟩
          change b g * b h ∈ spanSet (F n ∪ suppV.biUnion (fun g ↦ g • F n))
          have hb_mul : b g * b h = b (g * h) := by
            simp [b, MonoidAlgebra.single_mul_single]
          rw [hb_mul]
          refine Submodule.subset_span ⟨g * h, ?_, rfl⟩
          rw [Finset.mem_coe]
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
          exact Finset.mem_smul_finset.mpr ⟨h, hh, rfl⟩
  have hsum_tendsto : Tendsto
      (fun n ↦ 1 + ∑ g ∈ suppV, (((g • F n) \ F n).card : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 1) := by
    have hsum0 : ∀ S : Finset Γ,
        Tendsto (fun n ↦ ∑ g ∈ S, (((g • F n) \ F n).card : ℝ) / ((F n).card : ℝ))
          atTop (𝓝 0) := by
      intro S
      refine Finset.induction_on S (by simp) ?_
      intro a s has ih
      simp_rw [Finset.sum_insert has]
      simpa using (hFfoel a).add ih
    simpa using tendsto_const_nhds.add (hsum0 suppV)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto ?_ ?_
  · filter_upwards with n
    have hpos : (0 : ℝ) < Module.finrank K ↥(W n) := by
      rw [hWdim n]
      exact Nat.cast_pos.mpr (hFne n).card_pos
    rw [le_div_iff₀ hpos, one_mul]
    let _ := hV
    let _ := hWfin n
    let _ := finite_mul_submodule V (W n)
    let _ : Module.Finite K ↥(W n ⊔ V * W n) :=
      Module.Finite.iff_fg.mpr
        ((Module.Finite.iff_fg.mp ‹Module.Finite K ↥(W n)›).sup
          (Module.Finite.iff_fg.mp ‹Module.Finite K ↥(V * W n)›))
    exact Nat.cast_le.mpr (Submodule.finrank_mono le_sup_left)
  · filter_upwards with n
    let U : Finset Γ := F n ∪ suppV.biUnion (fun g ↦ g • F n)
    have _ : Module.Finite K ↥(spanSet U) :=
      FiniteDimensional.span_of_finite K (U.finite_toSet.image b)
    have hdim_sup : Module.finrank K ↥(W n ⊔ V * W n) ≤ U.card :=
      (Submodule.finrank_mono (hmul_le n)).trans_eq (finrank_span_image_basis_monoidAlgebra K U)
    have hU_eq : U = F n ∪ suppV.biUnion (fun g ↦ (g • F n) \ F n) := by
      ext x
      simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro (hxF | ⟨g, hg, hxg⟩)
        · exact Or.inl hxF
        · by_cases hxF : x ∈ F n
          · exact Or.inl hxF
          · exact Or.inr ⟨g, hg, hxg, hxF⟩
      · rintro (hxF | ⟨g, hg, hxg, _⟩)
        · exact Or.inl hxF
        · exact Or.inr ⟨g, hg, hxg⟩
    have hU_card : U.card ≤ (F n).card + ∑ g ∈ suppV, ((g • F n) \ F n).card := by
      rw [hU_eq]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hF_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hFne n).card_pos
    rw [hWdim n, div_le_iff₀ hF_pos]
    have hcast : (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) ≤
        ((F n).card : ℝ) + ∑ g ∈ suppV, (((g • F n) \ F n).card : ℝ) := by
      exact_mod_cast hdim_sup.trans hU_card
    have hrhs : (1 + ∑ g ∈ suppV, (((g • F n) \ F n).card : ℝ) / ((F n).card : ℝ)) *
        ((F n).card : ℝ) =
        ((F n).card : ℝ) + ∑ g ∈ suppV, (((g • F n) \ F n).card : ℝ) := by
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ div_mul_cancel₀ _ hF_pos.ne'
    linarith

end GroupAlgebras

/-! ### 5. Non-Amenability Witness: Free Algebra on Two Generators -/

section NonAmenabilityWitness

private lemma disjoint_smul_iotas_freeAlgebra (K : Type*) [Field K]
    (W : Submodule K (FreeAlgebra K (Fin 2))) :
    Submodule.span K {FreeAlgebra.ι K (0 : Fin 2)} * W ⊓
      Submodule.span K {FreeAlgebra.ι K (1 : Fin 2)} * W = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz0, hz1⟩
  have hmem_span_mul : ∀ (i : Fin 2) {x : FreeAlgebra K (Fin 2)},
      x ∈ Submodule.span K {FreeAlgebra.ι K i} * W →
      ∃ w ∈ W, FreeAlgebra.ι K i * w = x := by
    intro i x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      refine ⟨c • w, W.smul_mem c hw, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
        Algebra.commutes c (FreeAlgebra.ι K i), mul_assoc]
    · rintro x₁ x₂ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
      exact ⟨w₁ + w₂, W.add_mem hw₁ hw₂, mul_add _ _ _⟩
  obtain ⟨w₀, _, hw₀⟩ := hmem_span_mul 0 hz0
  obtain ⟨w₁, _, hw₁⟩ := hmem_span_mul 1 hz1
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin 2)
  have he_ι : ∀ i : Fin 2, e (FreeAlgebra.ι K i) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
    intro i
    change FreeAlgebra.lift K (fun x ↦ MonoidAlgebra.of K (FreeMonoid (Fin 2)) (FreeMonoid.of x))
      (FreeAlgebra.ι K i) = _
    rw [FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]
  have h0_eq : e z = MonoidAlgebra.single (FreeMonoid.of 0) 1 * e w₀ := by
    rw [← hw₀, map_mul, he_ι 0]
  have h1_eq : e z = MonoidAlgebra.single (FreeMonoid.of 1) 1 * e w₁ := by
    rw [← hw₁, map_mul, he_ι 1]
  suffices hez : e z = 0 by
    exact e.injective (hez.trans (map_zero e).symm)
  rw [MonoidAlgebra.ext_iff]
  ext m
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  cases hm : m.toList with
  | nil =>
    rw [h0_eq]
    refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 (e w₀) fun d hd ↦ ?_
    have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length) hd
    rw [hm, FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlen
    simp at hlen
  | cons head tail =>
    fin_cases head
    · rw [h1_eq]
      refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 (e w₁) fun d hd ↦ ?_
      have hlist := congrArg FreeMonoid.toList hd
      rw [hm, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hlist
      exact absurd hlist.1 (by decide)
    · rw [h0_eq]
      refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 (e w₀) fun d hd ↦ ?_
      have hlist := congrArg FreeMonoid.toList hd
      rw [hm, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hlist
      exact absurd hlist.1 (by decide)

private lemma finrank_le_finrank_span_singleton_mul {K A : Type*} [Field K] [Ring A]
    [NoZeroDivisors A] [Algebra K A] {x : A} (hx : x ≠ 0) (W : Submodule K A) [Module.Finite K ↥W] :
    Module.finrank K ↥W ≤ Module.finrank K ↥(Submodule.span K {x} * W) := by
  have _ : Module.Finite K ↥(Submodule.span K {x}) :=
    FiniteDimensional.span_of_finite K (Set.finite_singleton x)
  have _ : Module.Finite K ↥(Submodule.span K {x} * W) := finite_mul_submodule _ W
  let f : W →ₗ[K] ↥(Submodule.span K {x} * W) :=
    { toFun := fun w ↦ ⟨x * w.1,
        Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton x)) w.2⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add x a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (mul_smul_comm c x a.1) }
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (mul_left_cancel₀ hx (congrArg Subtype.val hab))
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- The free algebra `FreeAlgebra K (Fin 2)` on two noncommuting generators over any field `K` is
not amenable. -/
theorem not_isAmenableAlgebra_freeAlgebra_field (K : Type*) [Field K] :
    ¬ IsAmenableAlgebra K (FreeAlgebra K (Fin 2)) := by
  intro hAmen
  obtain ⟨W, _, hWfin, _, hlim⟩ := (isAmenableAlgebra_iff K (FreeAlgebra K (Fin 2))).mp hAmen
  let X₀ : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
  let X₁ : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
  let V : Submodule K (FreeAlgebra K (Fin 2)) := Submodule.span K ({X₀, X₁} : Set _)
  have hVfin : Module.Finite K ↥V := FiniteDimensional.span_of_finite K (by simp)
  have htend := hlim V hVfin
  have hposW : ∀ᶠ n in atTop, 0 < Module.finrank K ↥(W n) := by
    filter_upwards [htend.eventually (lt_mem_nhds zero_lt_one)] with n hn
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, div_zero] at hn
    exact lt_irrefl 0 hn
  have hge_two : ∀ᶠ n in atTop,
      (2 : ℝ) ≤ (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ) := by
    filter_upwards [hposW] with n hn
    let _ := hWfin n
    let _ := finite_mul_submodule V (W n)
    let _ : Module.Finite K ↥(W n ⊔ V * W n) :=
      Module.Finite.iff_fg.mpr
        ((Module.Finite.iff_fg.mp ‹Module.Finite K ↥(W n)›).sup
          (Module.Finite.iff_fg.mp ‹Module.Finite K ↥(V * W n)›))
    let S₀ : Submodule K (FreeAlgebra K (Fin 2)) := Submodule.span K {X₀} * W n
    let S₁ : Submodule K (FreeAlgebra K (Fin 2)) := Submodule.span K {X₁} * W n
    have _ : Module.Finite K ↥(Submodule.span K {X₀}) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton X₀)
    have _ : Module.Finite K ↥(Submodule.span K {X₁}) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton X₁)
    have _ : Module.Finite K ↥S₀ := finite_mul_submodule _ (W n)
    have _ : Module.Finite K ↥S₁ := finite_mul_submodule _ (W n)
    have hS₀_le : S₀ ≤ V * W n :=
      mul_le_mul_left (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))) (W n)
    have hS₁_le : S₁ ≤ V * W n :=
      mul_le_mul_left (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))) (W n)
    have hsup_le : S₀ ⊔ S₁ ≤ W n ⊔ V * W n := (sup_le hS₀_le hS₁_le).trans le_sup_right
    have hdim_S₀ : Module.finrank K ↥(W n) ≤ Module.finrank K ↥S₀ :=
      finrank_le_finrank_span_singleton_mul (FreeAlgebra.ι_ne_zero (R := K) 0) (W n)
    have hdim_S₁ : Module.finrank K ↥(W n) ≤ Module.finrank K ↥S₁ :=
      finrank_le_finrank_span_singleton_mul (FreeAlgebra.ι_ne_zero (R := K) 1) (W n)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₀ S₁
    rw [disjoint_smul_iotas_freeAlgebra K (W n), finrank_bot, Nat.add_zero] at hadd
    have htwo_le : 2 * Module.finrank K ↥(W n) ≤ Module.finrank K ↥(W n ⊔ V * W n) := by
      have hsup_dim := Submodule.finrank_mono hsup_le
      omega
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
    exact_mod_cast htwo_le
  obtain ⟨n, hge, hlt⟩ :=
    (hge_two.and (htend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  linarith

/-- Concrete non-amenability witness: `FreeAlgebra ℚ (Fin 2)` is not an amenable `ℚ`-algebra. -/
theorem not_isAmenableAlgebra_freeAlgebra :
    ¬ IsAmenableAlgebra ℚ (FreeAlgebra ℚ (Fin 2)) :=
  not_isAmenableAlgebra_freeAlgebra_field ℚ

end NonAmenabilityWitness

end Papers.arxiv_2602_05039
