module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Papers.arxiv_2605_26482.Defs
public import Papers.arxiv_2605_26482.FinitenessSetup
public import Papers.arxiv_2605_26482.PrimePower
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Tail endpoints and threshold interval closure

This module defines the tail interval endpoints `finitenessLowerEndpoint` and
`finitenessUpperEndpoint` and proves Lemma 2.5 (`closure_coprimeFromIdeals_threshold`;
extending `[S17, Lemma 2.3]`) from Sophie Zhu's paper *Connected components of the ranges of
twisted divisor functions on number fields*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26482.finitenessLowerEndpoint` and
  `Papers.arxiv_2605_26482.finitenessUpperEndpoint`: tail interval endpoints `[c, d]` with
  explicit evaluations for the trivial character `χ = 1`.
* `Papers.arxiv_2605_26482.closure_coprimeFromIdeals_threshold`: characterization of
  `\overline{\sigma_{r,K,\chi}(\mathcal{N}_{j_{K,\chi}(r)})}` as `[c, d]`.

## Source correspondence

* Section 2 (`arXiv:2605.26482`, Lemma 2.5; cf. `[S17, Lemma 2.3]`): `finitenessLowerEndpoint`,
  `finitenessUpperEndpoint`, and `closure_coprimeFromIdeals_threshold`.
-/

@[expose] public section

open Filter Topology IsDedekindDomain
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Tail endpoints and Lemma 2.5 (`closure_coprimeFromIdeals_threshold`) -/

private noncomputable def lowerFactor (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (k : ℕ+) : ℝ :=
  if (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = -1 then
    1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r)
  else 1

private noncomputable def upperFactor (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (k : ℕ+) : ℝ :=
  if (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = 1 then
    (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹
  else 1

/-- Left endpoint of `\overline{\sigma_{r,K,\chi}(\mathcal{N}_j)}`. -/
noncomputable def finitenessLowerEndpoint (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) : ℝ :=
  ∏' k : {k : ℕ+ // j < (k : ℕ)},
    if (χ (Ideal.absNorm (primeOrder K k.1).asIdeal)).re = -1 then
      1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r)
    else 1

theorem finitenessLowerEndpoint_def (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    finitenessLowerEndpoint r K χ j =
      ∏' k : {k : ℕ+ // j < (k : ℕ)},
        if (χ (Ideal.absNorm (primeOrder K k.1).asIdeal)).re = -1 then
          1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r)
        else 1 :=
  rfl

/-- Right endpoint of `\overline{\sigma_{r,K,\chi}(\mathcal{N}_j)}`. -/
noncomputable def finitenessUpperEndpoint (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) : ℝ :=
  ∏' k : {k : ℕ+ // j < (k : ℕ)},
    if (χ (Ideal.absNorm (primeOrder K k.1).asIdeal)).re = 1 then
      (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹
    else 1

theorem finitenessUpperEndpoint_def (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    finitenessUpperEndpoint r K χ j =
      ∏' k : {k : ℕ+ // j < (k : ℕ)},
        if (χ (Ideal.absNorm (primeOrder K k.1).asIdeal)).re = 1 then
          (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹
        else 1 :=
  rfl

private theorem finitenessLowerEndpoint_eq_lowerFactor (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    finitenessLowerEndpoint r K χ j = ∏' k : {k : ℕ+ // j < (k : ℕ)}, lowerFactor r K χ k.1 :=
  rfl

private theorem finitenessUpperEndpoint_eq_upperFactor (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    finitenessUpperEndpoint r K χ j = ∏' k : {k : ℕ+ // j < (k : ℕ)}, upperFactor r K χ k.1 :=
  rfl

@[simp]
theorem finitenessLowerEndpoint_chi_one (r : ℝ) (K : Type*) [Field K] [NumberField K]
    (j : ℕ) :
    finitenessLowerEndpoint r K (1 : DirichletCharacter ℂ 1) j = 1 := by
  rw [finitenessLowerEndpoint_def]
  have heq : (fun k : {k : ℕ+ // j < (k : ℕ)} ↦
      if ((1 : DirichletCharacter ℂ 1)
          (Ideal.absNorm (primeOrder K k.1).asIdeal)).re = -1 then
        1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r)
      else 1) = fun _ ↦ 1 := by
    ext k
    have h1 : (1 : DirichletCharacter ℂ 1) (Ideal.absNorm (primeOrder K k.1).asIdeal) = 1 := by
      simp [Subsingleton.elim ((Ideal.absNorm (primeOrder K k.1).asIdeal : ℕ) : ZMod 1) 1]
    rw [h1, Complex.one_re, ite_eq_right_iff]
    intro h
    norm_num at h
  rw [heq, tprod_one]

@[simp]
theorem finitenessUpperEndpoint_chi_one (r : ℝ) (K : Type*) [Field K] [NumberField K]
    (j : ℕ) :
    finitenessUpperEndpoint r K (1 : DirichletCharacter ℂ 1) j = coprimeTailZeta K j 1 r := by
  rw [finitenessUpperEndpoint_def, coprimeTailZeta_def]
  have heq : (fun k : {k : ℕ+ // j < (k : ℕ)} ↦
      if ((1 : DirichletCharacter ℂ 1)
          (Ideal.absNorm (primeOrder K k.1).asIdeal)).re = 1 then
        (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹
      else 1) =
      fun k : {k : ℕ+ // j < (k : ℕ)} ↦
        (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹ := by
    ext k
    have h1 : (1 : DirichletCharacter ℂ 1) (Ideal.absNorm (primeOrder K k.1).asIdeal) = 1 := by
      simp [Subsingleton.elim ((Ideal.absNorm (primeOrder K k.1).asIdeal : ℕ) : ZMod 1) 1]
    rw [h1, Complex.one_re, ite_eq_left_iff]
    intro h
    exact absurd rfl h
  rw [heq]
  exact tprod_congr_subtype
    (fun k : ℕ+ ↦ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹)
    fun k ↦ by rw [badPrimeIndices_one]; simp

private theorem lowerFactor_pos {r : ℝ} (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (k : ℕ+) :
    0 < lowerFactor r K χ k := by
  rw [lowerFactor]; split_ifs
  · exact sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K hr k)
  · exact zero_lt_one

private theorem upperFactor_pos {r : ℝ} (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (k : ℕ+) :
    0 < upperFactor r K χ k := by
  rw [upperFactor]; split_ifs
  · exact inv_pos.mpr (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K hr k))
  · exact zero_lt_one

private theorem summable_log_lowerFactor {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) :
    Summable fun k : ℕ+ ↦ Real.log (lowerFactor r K χ k) := by
  refine (summable_log_one_sub_absNorm_rpow K hr).norm.of_norm_bounded fun k ↦ ?_
  rw [lowerFactor]
  split_ifs
  · exact le_rfl
  · simp [Real.log_one]

private theorem summable_log_upperFactor {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) :
    Summable fun k : ℕ+ ↦ Real.log (upperFactor r K χ k) := by
  refine (summable_log_inv_one_sub_absNorm_rpow K hr).norm.of_norm_bounded fun k ↦ ?_
  rw [upperFactor]
  split_ifs
  · exact le_rfl
  · simp [Real.log_one]

theorem finitenessLowerEndpoint_pos {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    0 < finitenessLowerEndpoint r K χ j := by
  have hrexp := Real.rexp_tsum_eq_tprod
    (f := fun k : {k : ℕ+ // j < (k : ℕ)} ↦ lowerFactor r K χ k.1)
    (fun k ↦ lowerFactor_pos (zero_lt_one.trans hr) K χ k.1)
    ((summable_log_lowerFactor hr K χ).subtype (fun k : ℕ+ ↦ j < (k : ℕ)))
  rw [finitenessLowerEndpoint_eq_lowerFactor, ← hrexp]
  exact Real.exp_pos _

theorem finitenessLowerEndpoint_le_one {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    finitenessLowerEndpoint r K χ j ≤ 1 := by
  rw [finitenessLowerEndpoint_eq_lowerFactor]
  refine tprod_le_one_real fun k ↦ ⟨(lowerFactor_pos (zero_lt_one.trans hr) K χ k.1).le, ?_⟩
  rw [lowerFactor]; split_ifs
  · have : 0 ≤ (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r) := by positivity
    linarith
  · exact le_rfl

theorem one_lt_finitenessUpperEndpoint {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (j : ℕ) :
    1 < finitenessUpperEndpoint r K χ j := by
  let bound : ℕ := Ideal.absNorm (primeOrder K ⟨max j 1, by positivity⟩).asIdeal
  have hfin : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ bound}.Finite := by
    refine (TauCeti.primesLE K bound).finite_toSet.subset fun v hv ↦ ?_
    rw [Finset.mem_coe, TauCeti.mem_normLE]; exact_mod_cast hv
  obtain ⟨𝔭, h𝔭1, h𝔭gt⟩ := ((adj_ideal_infinite K hm χ).sdiff hfin).nonempty
  simp only [Set.mem_ofPred_eq, not_le] at h𝔭gt
  let k₀ : ℕ+ := (primeOrder K).symm 𝔭
  have hk₀_gt : j < (k₀ : ℕ) := by
    by_contra hle
    have hle' := primeOrder_monotone K (show k₀ ≤ ⟨max j 1, by positivity⟩ from by
      change (k₀ : ℕ) ≤ max j 1; omega)
    simp only [k₀, Equiv.apply_symm_apply] at hle'
    exact h𝔭gt.not_ge hle'
  have hk₀_chi : (χ (Ideal.absNorm (primeOrder K k₀).asIdeal)).re = 1 := by
    rw [show primeOrder K k₀ = 𝔭 from Equiv.apply_symm_apply _ _,
      mem_chiOnePrimes_iff.mp h𝔭1, Complex.one_re]
  have hmult : Multipliable fun k : {k : ℕ+ // j < (k : ℕ)} ↦ upperFactor r K χ k.1 :=
    Real.multipliable_of_summable_log
      (fun k ↦ upperFactor_pos (zero_lt_one.trans hr) K χ k.1)
      ((summable_log_upperFactor hr K χ).subtype (fun k : ℕ+ ↦ j < (k : ℕ)))
  let ksub : {k : ℕ+ // j < (k : ℕ)} := ⟨k₀, hk₀_gt⟩
  have hprod := hmult.prod_le_tprod_of_nonneg (s := {ksub})
    (fun k _ ↦ (upperFactor_pos (zero_lt_one.trans hr) K χ k.1).le)
    fun k _ ↦ by
      rw [upperFactor]; split_ifs
      · have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k.1
        have hnn : 0 ≤ (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r) := by positivity
        exact one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩
      · exact le_rfl
  rw [Finset.prod_singleton, ← finitenessUpperEndpoint_eq_upperFactor] at hprod
  have hgt1 : 1 < upperFactor r K χ k₀ := by
    rw [upperFactor, ite_eq_left_iff.mpr fun h ↦ absurd hk₀_chi h]
    have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k₀
    have hpos : 0 < (Ideal.absNorm (primeOrder K k₀).asIdeal : ℝ) ^ (-r) :=
      Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
    exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  exact hgt1.trans_le hprod

private theorem finitenessLowerEndpoint_mul_coprimeTailZeta {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (j : ℕ) :
    finitenessLowerEndpoint r K χ j * coprimeTailZeta K j m r =
      finitenessUpperEndpoint r K χ j := by
  let U : Set ℕ+ := {k : ℕ+ | j < (k : ℕ)}
  let T : Set ℕ+ := {k : ℕ+ | j < (k : ℕ) ∧ k ∉ badPrimeIndices K m}
  let fTail : ℕ+ → ℝ := (badPrimeIndices K m)ᶜ.mulIndicator
    (fun k ↦ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹)
  have hfTail_pos : ∀ k : ℕ+, 0 < fTail k := fun k ↦ by
    classical
    dsimp only [fTail]; rw [Set.mulIndicator_apply]
    split_ifs
    · exact inv_pos.mpr (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k))
    · exact zero_lt_one
  have hfTail_log : Summable fun k : ℕ+ ↦ Real.log (fTail k) := by
    classical
    refine (summable_log_inv_one_sub_absNorm_rpow K hr).norm.of_norm_bounded fun k ↦ ?_
    dsimp only [fTail]; rw [Set.mulIndicator_apply]
    split_ifs
    · exact le_rfl
    · simp [Real.log_one]
  let g : U → ℝ := fun k ↦ Real.log (fTail k.1)
  have hg_supp : Function.support g ⊆ {k : U | k.1 ∉ badPrimeIndices K m} := fun k hk hbad ↦
    hk (by dsimp only [g, fTail]; rw [Set.mulIndicator_of_notMem (not_not.mpr hbad), Real.log_one])
  let eqv : {k : U | k.1 ∉ badPrimeIndices K m} ≃ T :=
    { toFun := fun k ↦ ⟨k.1.1, k.1.2, k.2⟩
      invFun := fun k ↦ ⟨⟨k.1, k.2.1⟩, k.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htsum_tail : ∑' k : U, Real.log (fTail k.1) =
      ∑' k : T, Real.log ((1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹) := by
    rw [← tsum_subtype_eq_of_support_subset hg_supp]
    have h1 : (∑' k : {k : U | k.1 ∉ badPrimeIndices K m}, Real.log (fTail k.1.1)) =
        ∑' k : {k : U | k.1 ∉ badPrimeIndices K m},
          Real.log ((1 - (Ideal.absNorm (primeOrder K k.1.1).asIdeal : ℝ) ^ (-r))⁻¹) :=
      tsum_congr fun k ↦ by
        change Real.log ((badPrimeIndices K m)ᶜ.mulIndicator _ k.1.1) = _
        rw [Set.mulIndicator_of_mem (show k.1.1 ∈ (badPrimeIndices K m)ᶜ from k.2)]
    rw [h1]
    exact eqv.tsum_eq fun k : T ↦
      Real.log ((1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹)
  have hsum_add := ((summable_log_lowerFactor hr K χ).subtype (· ∈ U)).tsum_add
    (hfTail_log.subtype (· ∈ U))
  dsimp only [Function.comp_apply] at hsum_add
  rw [finitenessLowerEndpoint_eq_lowerFactor, coprimeTailZeta_def,
    finitenessUpperEndpoint_eq_upperFactor]
  change (∏' k : U, lowerFactor r K χ k.1) *
      (∏' k : T, (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹) =
    ∏' k : U, upperFactor r K χ k.1
  rw [← Real.rexp_tsum_eq_tprod (f := fun k : U ↦ lowerFactor r K χ k.1)
      (fun k ↦ lowerFactor_pos (zero_lt_one.trans hr) K χ k.1)
      ((summable_log_lowerFactor hr K χ).subtype (· ∈ U)),
    ← Real.rexp_tsum_eq_tprod
      (f := fun k : T ↦ (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹)
      (fun k ↦ inv_pos.mpr (sub_pos.mpr
        (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k.1)))
      ((summable_log_inv_one_sub_absNorm_rpow K hr).subtype (· ∈ T)),
    ← Real.rexp_tsum_eq_tprod (f := fun k : U ↦ upperFactor r K χ k.1)
      (fun k ↦ upperFactor_pos (zero_lt_one.trans hr) K χ k.1)
      ((summable_log_upperFactor hr K χ).subtype (· ∈ U)),
    ← Real.exp_add, ← htsum_tail, ← hsum_add]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← Real.log_mul (lowerFactor_pos (zero_lt_one.trans hr) K χ k.1).ne'
    (hfTail_pos k.1).ne']
  congr 1
  classical
  dsimp only [lowerFactor, fTail, upperFactor]
  by_cases hbad : k.1 ∈ badPrimeIndices K m
  · have h0 : χ (Ideal.absNorm (primeOrder K k.1).asIdeal) = 0 := by
      refine χ.map_nonunit ?_
      rw [ZMod.isUnit_iff_coprime]
      simpa using hbad
    rw [Set.mulIndicator_of_notMem (not_not.mpr hbad), h0, Complex.zero_re,
      ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num), one_mul]
  · rw [Set.mulIndicator_of_mem hbad]
    have hne0 : (χ (Ideal.absNorm (primeOrder K k.1).asIdeal)).re ≠ 0 := by
      intro h0
      rcases hχ (Ideal.absNorm (primeOrder K k.1).asIdeal) with hc | hc | hc
      · rw [hc, Complex.neg_re] at h0; norm_num at h0
      · rw [mem_badPrimeIndices_iff, not_not] at hbad
        exact MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime _ _).mpr hbad) hc
      · rw [hc, Complex.one_re] at h0; norm_num at h0
    rcases hχ.re_mem (Ideal.absNorm (primeOrder K k.1).asIdeal) with h | h | h
    · rw [h, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), ite_eq_right_iff.mpr (by norm_num)]
      have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k.1
      exact mul_inv_cancel₀ (by linarith)
    · exact absurd h hne0
    · rw [h, ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        one_mul]

private theorem finitenessLowerEndpoint_step {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ) :
    finitenessLowerEndpoint r K χ j =
      lowerFactor r K χ j.succPNat * finitenessLowerEndpoint r K χ (j + 1) := by
  let U : Set ℕ+ := {k : ℕ+ | j < (k : ℕ)}
  let S : Finset U := {⟨j.succPNat, by change j < j + 1; omega⟩}
  have hsum : Summable fun k : U ↦ Real.log (lowerFactor r K χ k.1) :=
    (summable_log_lowerFactor hr K χ).subtype (· ∈ U)
  have hsplit := hsum.sum_add_tsum_subtype_compl S
  let V : Set ℕ+ := {k : ℕ+ | j + 1 < (k : ℕ)}
  let eqv : {k : U // k ∉ S} ≃ V :=
    { toFun := fun k ↦ ⟨k.1.1, by
        have hk1 : j < (k.1.1 : ℕ) := k.1.2
        have hne : k.1 ≠ ⟨j.succPNat, by change j < j + 1; omega⟩ := by simpa [S] using k.2
        have hne_val : (k.1.1 : ℕ) ≠ j + 1 := fun h ↦
          hne (Subtype.ext (PNat.coe_injective (by simpa [Nat.succPNat] using h)))
        change j + 1 < (k.1.1 : ℕ); omega⟩
      invFun := fun k ↦ ⟨⟨k.1, Nat.lt_of_succ_lt k.2⟩, by
        intro hmem
        simp only [S, Finset.mem_singleton] at hmem
        have := congrArg (fun t : U ↦ (t.1 : ℕ)) hmem
        simp only [Nat.succPNat, PNat.mk_coe] at this
        have hk2 : j + 1 < (k.1 : ℕ) := k.2
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcompl : ∑' k : {k : U // k ∉ S}, Real.log (lowerFactor r K χ k.1.1) =
      ∑' k : V, Real.log (lowerFactor r K χ k.1) :=
    eqv.tsum_eq fun k : V ↦ Real.log (lowerFactor r K χ k.1)
  have hrexp_U : Real.exp (∑' k : U, Real.log (lowerFactor r K χ k.1)) =
      ∏' k : U, lowerFactor r K χ k.1 :=
    Real.rexp_tsum_eq_tprod (fun k ↦ lowerFactor_pos (zero_lt_one.trans hr) K χ k.1) hsum
  have hrexp_V : Real.exp (∑' k : V, Real.log (lowerFactor r K χ k.1)) =
      ∏' k : V, lowerFactor r K χ k.1 :=
    Real.rexp_tsum_eq_tprod (fun k ↦ lowerFactor_pos (zero_lt_one.trans hr) K χ k.1)
      ((summable_log_lowerFactor hr K χ).subtype (· ∈ V))
  rw [finitenessLowerEndpoint_eq_lowerFactor, finitenessLowerEndpoint_eq_lowerFactor]
  change (∏' k : U, lowerFactor r K χ k.1) = lowerFactor r K χ j.succPNat *
    ∏' k : V, lowerFactor r K χ k.1
  rw [← hrexp_U, ← hrexp_V, ← hsplit, hcompl, Real.exp_add, Finset.sum_singleton,
    Real.exp_log (lowerFactor_pos (zero_lt_one.trans hr) K χ j.succPNat)]

private theorem tendsto_finitenessLowerEndpoint_atTop {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) :
    Tendsto (finitenessLowerEndpoint r K χ) atTop (𝓝 1) := by
  classical
  let g : ℕ → ℝ := fun n ↦ Real.log (lowerFactor r K χ n.succPNat)
  have hinj : Function.Injective (fun n : ℕ ↦ n.succPNat) := fun a b h ↦ by
    have := congrArg PNat.val h
    simp only [Nat.succPNat, PNat.mk_coe] at this
    omega
  have hg_sum : Summable g := (summable_log_lowerFactor hr K χ).comp_injective hinj
  have htsum : ∀ i : ℕ, ∑' k : {k : ℕ+ // i < (k : ℕ)}, Real.log (lowerFactor r K χ k.1) =
      ∑' n : ℕ, g (n + i) := fun i ↦ by
    let eqv : ℕ ≃ {k : ℕ+ // i < (k : ℕ)} :=
      { toFun := fun n ↦ ⟨(n + i).succPNat, by change i < n + i + 1; omega⟩
        invFun := fun k ↦ (k.1 : ℕ) - (i + 1)
        left_inv := fun n ↦ by simp [Nat.succPNat]
        right_inv := fun k ↦ Subtype.ext (PNat.coe_injective (by
          have := k.2; simp only [Nat.succPNat, PNat.mk_coe]; omega)) }
    exact (eqv.tsum_eq fun k : {k : ℕ+ // i < (k : ℕ)} ↦
      Real.log (lowerFactor r K χ k.1)).symm
  have hlim : Tendsto (fun i : ℕ ↦ ∑' n : ℕ, g (n + i)) atTop (𝓝 0) :=
    tendsto_sum_nat_add g
  have hexp := (Real.continuous_exp.tendsto 0).comp hlim
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun i ↦ ?_
  have hrexp := Real.rexp_tsum_eq_tprod
    (f := fun k : {k : ℕ+ // i < (k : ℕ)} ↦ lowerFactor r K χ k.1)
    (fun k ↦ lowerFactor_pos (zero_lt_one.trans hr) K χ k.1)
    ((summable_log_lowerFactor hr K χ).subtype (fun k : ℕ+ ↦ i < (k : ℕ)))
  rw [finitenessLowerEndpoint_eq_lowerFactor, ← hrexp, htsum i]; rfl

private theorem exists_primeFactors_prod_primePowerSum {r : ℝ}
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m)
    (hχ : IsRealCharacter χ) (j : ℕ) {I : (Ideal (𝓞 K))⁰} (hI : I ∈ coprimeFromIdeals K j) :
    let S : Finset ℕ+ :=
      ((Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp I.2)).toFinset).image
        (primeOrder K).symm
    (∀ k ∈ S, j < (k : ℕ)) ∧
      ∃ e : ℕ+ → ℕ,
        idealDivisorSumReal r K χ I =
          ∏ k ∈ S, primePowerSum r K χ (primeOrder K k) (e k) := by
  classical
  let P : (Ideal (𝓞 K))⁰ → Finset (HeightOneSpectrum (𝓞 K)) := fun J ↦
    (Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp J.2)).toFinset
  suffices h : ∀ n : ℕ, ∀ J : (Ideal (𝓞 K))⁰, (P J).card = n →
      J ∈ coprimeFromIdeals K j →
      (∀ k ∈ (P J).image (primeOrder K).symm, j < (k : ℕ)) ∧
        ∃ e : ℕ+ → ℕ, idealDivisorSumReal r K χ J =
          ∏ k ∈ (P J).image (primeOrder K).symm,
            primePowerSum r K χ (primeOrder K k) (e k) from
    h (P I).card I rfl hI
  intro n
  induction n with
  | zero =>
      intro J hcard _
      have hJ1 : J = 1 := by
        apply Subtype.ext
        by_contra hne
        have hne_top : (J : Ideal (𝓞 K)) ≠ ⊤ := fun h ↦
          hne (by rw [h, Submonoid.coe_one, Ideal.one_eq_top])
        obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal (J : Ideal (𝓞 K)) hne_top
        have h𝔭_ne : 𝔭 ≠ ⊥ := fun hb ↦
          mem_nonZeroDivisors_iff_ne_zero.mp J.2 (le_bot_iff.mp (hb ▸ h𝔭_le))
        let v : HeightOneSpectrum (𝓞 K) := ⟨𝔭, h𝔭_max.isPrime, h𝔭_ne⟩
        have hv_mem : v ∈ P J := (Ideal.finite_factors
          (mem_nonZeroDivisors_iff_ne_zero.mp J.2)).mem_toFinset.mpr
          (Ideal.dvd_iff_le.mpr h𝔭_le)
        rw [Finset.card_eq_zero.mp hcard] at hv_mem
        exact absurd hv_mem (Finset.notMem_empty _)
      subst hJ1
      have hP1 : P 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Submonoid.coe_one, Ideal.one_eq_top,
          Ideal.dvd_iff_le, top_le_iff] at hv
        exact v.isMaximal.ne_top hv
      rw [hP1, Finset.image_empty]
      exact ⟨by simp, fun _ ↦ 0, by simp⟩
  | succ n ih =>
      intro J hcard hJ
      obtain ⟨𝔭, h𝔭_mem⟩ := Finset.card_pos.mp (by omega : 0 < (P J).card)
      have h𝔭_dvd : 𝔭.asIdeal ∣ (J : Ideal (𝓞 K)) :=
        (Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp J.2)).mem_toFinset.mp h𝔭_mem
      have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
      obtain ⟨Q, hsup, hJeq⟩ := Ideal.eq_prime_pow_mul_coprime
        (mem_nonZeroDivisors_iff_ne_zero.mp J.2) 𝔭.asIdeal
      have hQne : Q ≠ ⊥ := fun hQ ↦
        mem_nonZeroDivisors_iff_ne_zero.mp J.2 (by rw [hQ, Ideal.mul_bot] at hJeq; exact hJeq)
      let J' : (Ideal (𝓞 K))⁰ := ⟨Q, mem_nonZeroDivisors_of_ne_zero hQne⟩
      have hJ'_not_dvd : ¬ 𝔭.asIdeal ∣ (J' : Ideal (𝓞 K)) := fun hdvd ↦
        𝔭.isMaximal.ne_top (by rwa [sup_eq_left.mpr (Ideal.dvd_iff_le.mp hdvd)] at hsup)
      let a := Multiset.count 𝔭.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 K)))
      have hJ_mul : J = 𝔭.primeIdealPow a * J' := by
        apply Subtype.ext; rw [Submonoid.coe_mul, HeightOneSpectrum.coe_primeIdealPow]; exact hJeq
      have hP_erase : P J' = (P J).erase 𝔭 := by
        ext 𝔮
        simp only [P, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · intro h𝔮; exact ⟨fun heq ↦ hJ'_not_dvd (heq ▸ h𝔮), hJeq ▸ h𝔮.mul_left _⟩
        · rintro ⟨hne, h𝔮J⟩
          rw [hJeq] at h𝔮J
          rcases 𝔮.prime.dvd_mul.mp h𝔮J with hpow | hQ
          · exact absurd (HeightOneSpectrum.asIdeal_injective (𝔭.isMaximal.eq_of_le
              𝔮.isPrime.ne_top (Ideal.dvd_iff_le.mp (𝔮.prime.dvd_of_dvd_pow hpow)))) hne.symm
          · exact hQ
      have hJ'_card : (P J').card = n := by
        rw [hP_erase, Finset.card_erase_of_mem h𝔭_mem, hcard, Nat.add_sub_cancel]
      have hJ'_cop : J' ∈ coprimeFromIdeals K j := by
        rw [mem_coprimeFromIdeals_iff]
        intro i hi hdvd
        exact mem_coprimeFromIdeals_iff.mp hJ i hi (hJeq ▸ hdvd.mul_left _)
      obtain ⟨hS'_gt, e', he'_eq⟩ := ih J' hJ'_card hJ'_cop
      let k₀ : ℕ+ := (primeOrder K).symm 𝔭
      have hk₀_gt : j < (k₀ : ℕ) := by
        by_contra hle
        exact mem_coprimeFromIdeals_iff.mp hJ k₀ (not_lt.mp hle) (by simpa [k₀] using h𝔭_dvd)
      have hk₀_nmem : k₀ ∉ (P J').image (primeOrder K).symm := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨𝔮, h𝔮_mem, h𝔮_eq⟩
        rw [hP_erase, Finset.mem_erase] at h𝔮_mem
        exact h𝔮_mem.1 ((primeOrder K).symm.injective h𝔮_eq)
      have hS_eq : (P J).image (primeOrder K).symm =
          insert k₀ ((P J').image (primeOrder K).symm) := by
        rw [← Finset.insert_erase h𝔭_mem, Finset.image_insert, ← hP_erase]
      refine ⟨?_, Function.update e' k₀ a, ?_⟩
      · intro k hk
        rw [hS_eq, Finset.mem_insert] at hk
        rcases hk with rfl | hk'
        · exact hk₀_gt
        · exact hS'_gt k hk'
      · have hcop : IsCoprime ((𝔭.primeIdealPow a : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
            (J' : Ideal (𝓞 K)) := by
          rw [HeightOneSpectrum.coe_primeIdealPow, Ideal.isCoprime_iff_sup_eq]
          exact (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow_left.sup_eq
        have hmul_sum : idealDivisorSumReal r K χ J =
            primePowerSum r K χ 𝔭 a * idealDivisorSumReal r K χ J' := by
          rw [hJ_mul, idealDivisorSumReal_mul_of_isCoprime r K χ hχ hcop,
            idealDivisorSumReal_primeIdealPow]
        rw [hS_eq, Finset.prod_insert hk₀_nmem, Function.update_self,
          show primeOrder K k₀ = 𝔭 from Equiv.apply_symm_apply _ _, hmul_sum, he'_eq]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne fun (h : k = k₀) ↦ hk₀_nmem (h ▸ hk)]

private theorem idealDivisorSumReal_mem_Icc_of_coprimeFromIdeals {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m)
    (hχ : IsRealCharacter χ) (j : ℕ) {I : (Ideal (𝓞 K))⁰} (hI : I ∈ coprimeFromIdeals K j) :
    idealDivisorSumReal r K χ I ∈
      Set.Icc (finitenessLowerEndpoint r K χ j) (finitenessUpperEndpoint r K χ j) := by
  classical
  have hr0 := zero_lt_one.trans hr
  obtain ⟨hS_gt, e, he_eq⟩ := exists_primeFactors_prod_primePowerSum K χ hχ j hI
  let S := ((Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp I.2)).toFinset).image
    (primeOrder K).symm
  let U : Set ℕ+ := {k : ℕ+ | j < (k : ℕ)}
  let SU : Finset U := S.subtype (· ∈ U)
  have hsum_eq_fin : ∀ g : ℕ+ → ℝ,
      ∑ k ∈ SU, Real.log (g k.1) = ∑ k ∈ S, Real.log (g k) := fun g ↦
    Finset.sum_bij (fun k _ ↦ k.1) (fun _ hk ↦ Finset.mem_subtype.mp hk)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, hS_gt k hk⟩, Finset.mem_subtype.mpr hk, rfl⟩) (fun _ _ ↦ rfl)
  have hprod_low : ∏ k ∈ S, lowerFactor r K χ k ≤ idealDivisorSumReal r K χ I := by
    rw [he_eq]
    refine Finset.prod_le_prod₀ (fun k _ ↦ (lowerFactor_pos hr0 K χ k).le) fun k _ ↦ ?_
    dsimp only [lowerFactor]
    rcases hχ.re_mem (Ideal.absNorm (primeOrder K k).asIdeal) with h | h | h
    · rw [h, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
      exact one_sub_le_primePowerSum_of_chi_re_eq_neg_one hr0 K hχ h (e k)
    · rw [h, ite_eq_right_iff.mpr (by norm_num), primePowerSum_of_chi_re_eq_zero r K hχ h]
    · rw [h, ite_eq_right_iff.mpr (by norm_num)]
      exact one_le_primePowerSum_of_chi_re_eq_one hr0 K hχ h (e k)
  have hprod_up : idealDivisorSumReal r K χ I ≤ ∏ k ∈ S, upperFactor r K χ k := by
    rw [he_eq]
    refine Finset.prod_le_prod₀ (fun k _ ↦ (primePowerSum_pos hr0 K hχ _ _).le) fun k _ ↦ ?_
    dsimp only [upperFactor]
    rcases hχ.re_mem (Ideal.absNorm (primeOrder K k).asIdeal) with h | h | h
    · rw [h, ite_eq_right_iff.mpr (by norm_num)]
      exact primePowerSum_le_one_of_chi_re_eq_neg_one hr0 K hχ h (e k)
    · rw [h, ite_eq_right_iff.mpr (by norm_num), primePowerSum_of_chi_re_eq_zero r K hχ h]
    · rw [h, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
      exact (primePowerSum_lt_primePowerLimit_of_chi_re_eq_one hr0 K hχ h (e k)).le.trans_eq
        (by rw [primePowerLimit_def, h, one_mul])
  have hlow_le : finitenessLowerEndpoint r K χ j ≤ ∏ k ∈ S, lowerFactor r K χ k := by
    have hsum := (summable_log_lowerFactor hr K χ).subtype (· ∈ U)
    have hsplit := hsum.sum_add_tsum_subtype_compl SU
    dsimp only [Function.comp_apply] at hsplit; rw [hsum_eq_fin (lowerFactor r K χ)] at hsplit
    change ∑ k ∈ S, Real.log (lowerFactor r K χ k) +
      ∑' k : {k : U // k ∉ SU}, Real.log (lowerFactor r K χ k.1.1) =
      ∑' i : {k : ℕ+ // j < (k : ℕ)}, Real.log (lowerFactor r K χ i.1) at hsplit
    have htsum_nonpos : ∑' k : {k : U // k ∉ SU}, Real.log (lowerFactor r K χ k.1.1) ≤ 0 := by
      refine tsum_nonpos fun k ↦ Real.log_nonpos (lowerFactor_pos hr0 K χ k.1.1).le ?_
      dsimp only [lowerFactor]; split_ifs
      · have : 0 ≤ (Ideal.absNorm (primeOrder K k.1.1).asIdeal : ℝ) ^ (-r) := by positivity
        linarith
      · exact le_rfl
    have hrexp_prod : Real.exp (∑ k ∈ S, Real.log (lowerFactor r K χ k)) =
        ∏ k ∈ S, lowerFactor r K χ k := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (lowerFactor_pos hr0 K χ k)
    have hrexp_tprod := Real.rexp_tsum_eq_tprod
      (f := fun k : {k : ℕ+ // j < (k : ℕ)} ↦ lowerFactor r K χ k.1)
      (fun k ↦ lowerFactor_pos hr0 K χ k.1) hsum
    rw [finitenessLowerEndpoint_eq_lowerFactor, ← hrexp_tprod, ← hrexp_prod]
    exact Real.exp_le_exp.mpr (by linarith)
  have hup_le : ∏ k ∈ S, upperFactor r K χ k ≤ finitenessUpperEndpoint r K χ j := by
    have hsum := (summable_log_upperFactor hr K χ).subtype (· ∈ U)
    have hsplit := hsum.sum_add_tsum_subtype_compl SU
    dsimp only [Function.comp_apply] at hsplit; rw [hsum_eq_fin (upperFactor r K χ)] at hsplit
    change ∑ k ∈ S, Real.log (upperFactor r K χ k) +
      ∑' k : {k : U // k ∉ SU}, Real.log (upperFactor r K χ k.1.1) =
      ∑' i : {k : ℕ+ // j < (k : ℕ)}, Real.log (upperFactor r K χ i.1) at hsplit
    have htsum_nonneg : 0 ≤ ∑' k : {k : U // k ∉ SU}, Real.log (upperFactor r K χ k.1.1) := by
      refine tsum_nonneg fun k ↦ Real.log_nonneg ?_
      dsimp only [upperFactor]; split_ifs
      · have hlt := absNorm_primeOrder_rpow_lt_one K hr0 k.1.1
        have hnn : 0 ≤ (Ideal.absNorm (primeOrder K k.1.1).asIdeal : ℝ) ^ (-r) := by positivity
        exact one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩
      · exact le_rfl
    have hrexp_prod : Real.exp (∑ k ∈ S, Real.log (upperFactor r K χ k)) =
        ∏ k ∈ S, upperFactor r K χ k := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (upperFactor_pos hr0 K χ k)
    have hrexp_tprod := Real.rexp_tsum_eq_tprod
      (f := fun k : {k : ℕ+ // j < (k : ℕ)} ↦ upperFactor r K χ k.1)
      (fun k ↦ upperFactor_pos hr0 K χ k.1) hsum
    rw [finitenessUpperEndpoint_eq_upperFactor, ← hrexp_tprod, ← hrexp_prod]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hlow_le.trans hprod_low, hprod_up.trans hup_le⟩

private theorem idealDivisorSumReal_prod_primeIdealPow_range {r : ℝ} (K : Type*)
    [Field K] [NumberField K] {m : ℕ} (χ : DirichletCharacter ℂ m) (hχ : IsRealCharacter χ)
    (j₀ N : ℕ) (e : ℕ → ℕ) :
    (∏ t ∈ Finset.range N, (primeOrder K ⟨j₀ + t + 1, Nat.succ_pos _⟩).primeIdealPow (e t)) ∈
        coprimeFromIdeals K j₀ ∧
      idealDivisorSumReal r K χ
          (∏ t ∈ Finset.range N, (primeOrder K ⟨j₀ + t + 1, Nat.succ_pos _⟩).primeIdealPow (e t)) =
        ∏ t ∈ Finset.range N,
          primePowerSum r K χ (primeOrder K ⟨j₀ + t + 1, Nat.succ_pos _⟩) (e t) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, idealDivisorSumReal_one, and_true]
      rw [mem_coprimeFromIdeals_iff]
      intro i _ hdvd
      rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.dvd_iff_le, top_le_iff] at hdvd
      exact (primeOrder K i).isMaximal.ne_top hdvd
  | succ N ih =>
      let p : HeightOneSpectrum (𝓞 K) := primeOrder K ⟨j₀ + N + 1, Nat.succ_pos _⟩
      let B := p.primeIdealPow (e N)
      have hcop_range : ∀ s : Finset ℕ, (∀ t ∈ s, t ≠ N) →
          IsCoprime (((∏ t ∈ s,
            (primeOrder K ⟨j₀ + t + 1, Nat.succ_pos _⟩).primeIdealPow (e t) :
              (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) (B : Ideal (𝓞 K)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
            rw [Finset.prod_empty, Submonoid.coe_one, Ideal.one_eq_top,
              Ideal.isCoprime_iff_sup_eq, top_sup_eq]
        | @insert a s has ihs =>
            have haN : a ≠ N := hs a (Finset.mem_insert_self a s)
            have hne : primeOrder K ⟨j₀ + a + 1, Nat.succ_pos _⟩ ≠ p := by
              intro heq
              have := congrArg PNat.val ((primeOrder K).injective heq)
              simp at this; omega
            rw [Finset.prod_insert has, Submonoid.coe_mul]
            refine IsCoprime.mul_left ?_ (ihs fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))
            rw [HeightOneSpectrum.coe_primeIdealPow, HeightOneSpectrum.coe_primeIdealPow]
            exact HeightOneSpectrum.isCoprime_pow_of_ne _ p hne (e a) (e N)
      have hcop_AB := hcop_range (Finset.range N) fun t ht ↦ (Finset.mem_range.mp ht).ne
      have hB_cop : B ∈ coprimeFromIdeals K j₀ := by
        rw [mem_coprimeFromIdeals_iff]
        intro i hi hdvd
        rw [HeightOneSpectrum.coe_primeIdealPow] at hdvd
        have hle := Ideal.dvd_iff_le.mp ((primeOrder K i).prime.dvd_of_dvd_pow hdvd)
        have heq := (primeOrder K).injective (HeightOneSpectrum.asIdeal_injective
          (p.isMaximal.eq_of_le (primeOrder K i).isPrime.ne_top hle).symm)
        have := congrArg PNat.val heq
        simp at this; omega
      rw [Finset.prod_range_succ]
      refine ⟨?_, ?_⟩
      · rw [mem_coprimeFromIdeals_iff]
        intro i hi hdvd
        rw [Submonoid.coe_mul] at hdvd
        rcases (primeOrder K i).prime.dvd_mul.mp hdvd with hA | hB
        · exact mem_coprimeFromIdeals_iff.mp ih.1 i hi hA
        · exact mem_coprimeFromIdeals_iff.mp hB_cop i hi hB
      · rw [idealDivisorSumReal_mul_of_isCoprime r K χ hχ hcop_AB, ih.2,
          idealDivisorSumReal_primeIdealPow, Finset.prod_range_succ]

private noncomputable def stepPair (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ℝ) (k : ℕ+) (prev : ℝ) : ℝ × ℕ∞ := by
  classical
  let 𝔭 := primeOrder K k
  exact if (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1 then
    if h : ∀ a : ℕ, prev * primePowerSum r K χ 𝔭 a ≤ x then
      (prev * primePowerLimit r K χ 𝔭, ⊤)
    else
      let a₁ := Nat.find (not_forall.mp h)
      (prev * primePowerSum r K χ 𝔭 (a₁ - 1), ((a₁ - 1 : ℕ) : ℕ∞))
  else if (χ (Ideal.absNorm 𝔭.asIdeal)).re = -1 then
    if prev * (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹ ≤ x then
      (prev * (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹, 0)
    else (prev, 1)
  else (prev, 0)

private theorem stepPair_re_one_forall {r : ℝ} (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ℝ) (k : ℕ+) (prev : ℝ)
    (h1 : (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = 1)
    (hfor : ∀ a : ℕ, prev * primePowerSum r K χ (primeOrder K k) a ≤ x) :
    stepPair r K χ x k prev = (prev * primePowerLimit r K χ (primeOrder K k), ⊤) := by
  classical
  simp only [stepPair]
  split_ifs
  rfl

private theorem stepPair_re_one_not_forall {r : ℝ} (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ℝ) (k : ℕ+) (prev : ℝ)
    (h1 : (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = 1)
    (hfor : ¬ ∀ a : ℕ, prev * primePowerSum r K χ (primeOrder K k) a ≤ x) :
    let a₁ := Nat.find (not_forall.mp hfor)
    stepPair r K χ x k prev =
      (prev * primePowerSum r K χ (primeOrder K k) (a₁ - 1), ((a₁ - 1 : ℕ) : ℕ∞)) := by
  classical
  simp only [stepPair]
  split_ifs
  congr!

private theorem stepPair_re_neg_one_le {r : ℝ} (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ℝ) (k : ℕ+) (prev : ℝ)
    (hm1 : (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = -1)
    (hle : prev * (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹ ≤ x) :
    stepPair r K χ x k prev =
      (prev * (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹, 0) := by
  classical
  simp only [stepPair]; split_ifs <;> first | rfl | linarith

private theorem stepPair_re_neg_one_gt {r : ℝ} (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ℝ) (k : ℕ+) (prev : ℝ)
    (hm1 : (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = -1)
    (hle : ¬ prev * (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹ ≤ x) :
    stepPair r K χ x k prev = (prev, 1) := by
  classical
  simp only [stepPair]; split_ifs <;> first | rfl | linarith

private theorem stepPair_re_zero {r : ℝ} (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ℝ) (k : ℕ+) (prev : ℝ)
    (h0 : (χ (Ideal.absNorm (primeOrder K k).asIdeal)).re = 0) :
    stepPair r K χ x k prev = (prev, 0) := by
  classical
  simp only [stepPair]; split_ifs <;> first | rfl | linarith

private theorem stepPair_le_and_mono {r : ℝ} (hr0 : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {x : ℝ} (k : ℕ+) {prev : ℝ} (hpos : 0 < prev) (hprev : prev ≤ x) :
    (stepPair r K χ x k prev).1 ≤ x ∧ prev ≤ (stepPair r K χ x k prev).1 := by
  classical
  let p := primeOrder K k
  rcases hχ.re_mem (Ideal.absNorm p.asIdeal) with hm1 | h0 | h1
  · by_cases hcond : prev * (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ ≤ x
    · rw [stepPair_re_neg_one_le K χ x k prev hm1 hcond]
      have hlt := absNorm_primeOrder_rpow_lt_one K hr0 k
      have hnn : 0 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := by positivity
      exact ⟨hcond, le_mul_of_one_le_right hpos.le (one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩)⟩
    · rw [stepPair_re_neg_one_gt K χ x k prev hm1 hcond]; exact ⟨hprev, le_rfl⟩
  · rw [stepPair_re_zero K χ x k prev h0]; exact ⟨hprev, le_rfl⟩
  · by_cases hfor : ∀ a : ℕ, prev * primePowerSum r K χ p a ≤ x
    · rw [stepPair_re_one_forall K χ x k prev h1 hfor]
      refine ⟨le_of_tendsto ((tendsto_const_nhds (x := prev)).mul
        (tendsto_primePowerSum_atTop hr0 K hχ p)) (Eventually.of_forall hfor), ?_⟩
      exact le_mul_of_one_le_right hpos.le (ge_of_tendsto (tendsto_primePowerSum_atTop hr0 K hχ p)
        (Eventually.of_forall (one_le_primePowerSum_of_chi_re_eq_one hr0 K hχ h1)))
    · rw [stepPair_re_one_not_forall K χ x k prev h1 hfor]
      have hex := not_forall.mp hfor
      let a₁ := Nat.find hex
      have ha₁_pos : 0 < a₁ := by
        by_contra h0
        have hz : a₁ = 0 := by omega
        have hs : ¬ prev * primePowerSum r K χ p 0 ≤ x := hz ▸ Nat.find_spec hex
        rw [primePowerSum_zero, mul_one] at hs
        exact hs hprev
      have hmin : ¬ (a₁ - 1 < a₁ ∧ ¬ prev * primePowerSum r K χ p (a₁ - 1) ≤ x) := fun hlt ↦
        Nat.find_min hex hlt.1 hlt.2
      push Not at hmin
      exact ⟨hmin (Nat.sub_lt ha₁_pos zero_lt_one),
        le_mul_of_one_le_right hpos.le (one_le_primePowerSum_of_chi_re_eq_one hr0 K hχ h1 _)⟩

/-- For `1 < r`, `0 < m`, and a real character `χ : DirichletCharacter ℂ m`, the closure of
`idealDivisorSumReal r K χ '' coprimeFromIdeals K (finitenessThreshold K χ r)` is `[c, d]`. -/
theorem closure_coprimeFromIdeals_threshold {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ) :
    closure (idealDivisorSumReal r K χ '' coprimeFromIdeals K (finitenessThreshold K χ r)) =
      Set.Icc (finitenessLowerEndpoint r K χ (finitenessThreshold K χ r))
        (finitenessUpperEndpoint r K χ (finitenessThreshold K χ r)) := by
  classical
  let j₀ := finitenessThreshold K χ r
  let c := finitenessLowerEndpoint r K χ j₀
  let d := finitenessUpperEndpoint r K χ j₀
  refine subset_antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨I, hI, rfl⟩
    exact idealDivisorSumReal_mem_Icc_of_coprimeFromIdeals hr K χ hχ j₀ hI
  · intro x hx
    have hcx : c ≤ x := hx.1
    have hxd : x ≤ d := hx.2
    have hr0 := zero_lt_one.trans hr
    have hc_pos : 0 < c := finitenessLowerEndpoint_pos hr K χ j₀
    let seq : ℕ → ℝ × ℕ∞ := Nat.rec (c, 0) fun n prev ↦
      stepPair r K χ x ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ prev.1
    let xSeq : ℕ → ℝ := fun n ↦ (seq n).1
    let expSeq : ℕ → ℕ∞ := fun n ↦ (seq (n + 1)).2
    have hstep_all : ∀ n : ℕ, 0 < xSeq n ∧ xSeq n ≤ x ∧ xSeq n ≤ xSeq (n + 1) := by
      intro n
      induction n with
      | zero =>
          exact ⟨hc_pos, hcx,
            (stepPair_le_and_mono hr0 K hχ ⟨(j₀ : ℕ) + 0 + 1, Nat.succ_pos _⟩ hc_pos hcx).2⟩
      | succ n ih =>
          have h1 := stepPair_le_and_mono hr0 K hχ ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ ih.1 ih.2.1
          have hpos_n1 : 0 < xSeq (n + 1) := ih.1.trans_le h1.2
          have h2 := stepPair_le_and_mono hr0 K hχ ⟨(j₀ : ℕ) + (n + 1) + 1, Nat.succ_pos _⟩
            hpos_n1 h1.1
          exact ⟨hpos_n1, h1.1, h2.2⟩
    have hprod_seq : ∀ n : ℕ, xSeq n = (∏ t ∈ Finset.range n,
        primePowerValue r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩) (expSeq t)) *
        finitenessLowerEndpoint r K χ ((j₀ : ℕ) + n) := by
      intro n
      induction n with
      | zero => simp [xSeq, seq, c]
      | succ n ih =>
          rw [Finset.prod_range_succ, mul_assoc]
          have hstep := finitenessLowerEndpoint_step hr K χ ((j₀ : ℕ) + n)
          have hsucc_eq : ((j₀ : ℕ) + n).succPNat = ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ := rfl
          rw [hsucc_eq] at hstep
          have ih_mul : xSeq n =
              (∏ t ∈ Finset.range n,
                primePowerValue r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩)
                  (expSeq t)) *
                (lowerFactor r K χ ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ *
                  finitenessLowerEndpoint r K χ ((j₀ : ℕ) + (n + 1))) := by
            simpa only [Nat.add_assoc, hstep] using ih
          let k : ℕ+ := ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩
          let p := primeOrder K k
          have hlo1 : ∀ (_ : (χ (Ideal.absNorm p.asIdeal)).re ≠ -1),
              lowerFactor r K χ k = 1 := fun h1 ↦ by
            dsimp only [lowerFactor]; rw [ite_eq_right_iff]; exact fun hn ↦ absurd hn h1
          have hlo2 : (χ (Ideal.absNorm p.asIdeal)).re = -1 →
              lowerFactor r K χ k = 1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := fun hm1 ↦ by
            dsimp only [lowerFactor]; rw [ite_eq_left_iff]; exact fun hn ↦ absurd hm1 hn
          have hp0 : primePowerValue r K χ p 0 = 1 := by
            rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, primePowerValue_coe, primePowerSum_zero]
          change (stepPair r K χ x k (xSeq n)).1 = _
          rcases hχ.re_mem (Ideal.absNorm p.asIdeal) with hm1 | h0 | h1
          · by_cases hcond : xSeq n * (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ ≤ x
            · have hsp := stepPair_re_neg_one_le K χ x k (xSeq n) hm1 hcond
              have hexp : expSeq n = 0 := congrArg Prod.snd hsp
              have hlt := absNorm_primeOrder_rpow_lt_one K hr0 k
              have hne : 1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) ≠ 0 := by linarith
              rw [hlo2 hm1] at ih_mul
              rw [congrArg Prod.fst hsp, hexp,
                show (⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ : ℕ+) = k from rfl, hp0, one_mul,
                ih_mul]
              dsimp only [p]; field_simp [hne]
            · have hsp := stepPair_re_neg_one_gt K χ x k (xSeq n) hm1 hcond
              have hexp : expSeq n = 1 := congrArg Prod.snd hsp
              have hp1 : primePowerValue r K χ p 1 = 1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := by
                rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, primePowerValue_coe,
                  primePowerSum_def, Finset.sum_range_succ, Finset.sum_range_one]
                simp [hm1, ← sub_eq_add_neg]
              rw [hlo2 hm1] at ih_mul
              rw [congrArg Prod.fst hsp, hexp,
                show (⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ : ℕ+) = k from rfl, hp1, ih_mul]
          · have hsp := stepPair_re_zero (r := r) K χ x k (xSeq n) h0
            have hexp : expSeq n = 0 := congrArg Prod.snd hsp
            rw [hlo1 (by linarith), one_mul] at ih_mul
            rw [congrArg Prod.fst hsp, hexp,
              show (⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ : ℕ+) = k from rfl, hp0, one_mul, ih_mul]
          · by_cases hfor : ∀ a : ℕ, xSeq n * primePowerSum r K χ p a ≤ x
            · have hsp := stepPair_re_one_forall K χ x k (xSeq n) h1 hfor
              have hexp : expSeq n = ⊤ := congrArg Prod.snd hsp
              rw [hlo1 (by linarith), one_mul] at ih_mul
              rw [congrArg Prod.fst hsp, hexp,
                show (⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ : ℕ+) = k from rfl,
                primePowerValue_top, ih_mul]; ring
            · have hsp := stepPair_re_one_not_forall K χ x k (xSeq n) h1 hfor
              have hexp : expSeq n =
                  ((Nat.find (not_forall.mp hfor) - 1 : ℕ) : ℕ∞) := congrArg Prod.snd hsp
              rw [hlo1 (by linarith), one_mul] at ih_mul
              rw [congrArg Prod.fst hsp, hexp,
                show (⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ : ℕ+) = k from rfl,
                primePowerValue_coe]
              nth_rw 1 [ih_mul]; ring
    have hx_mono : Monotone xSeq := monotone_nat_of_le_succ fun n ↦ (hstep_all n).2.2
    have hx_bdd : BddAbove (Set.range xSeq) := ⟨x, by rintro _ ⟨n, rfl⟩; exact (hstep_all n).2.1⟩
    let ℓ := ⨆ n, xSeq n
    have hℓ_lim : Tendsto xSeq atTop (𝓝 ℓ) := tendsto_atTop_ciSup hx_mono hx_bdd
    have hℓ_le_x : ℓ ≤ x := le_of_tendsto hℓ_lim (Eventually.of_forall fun n ↦ (hstep_all n).2.1)
    have hx_le_ℓ : ∀ n : ℕ, xSeq n ≤ ℓ := fun n ↦ le_ciSup hx_bdd n
    have hℓ_pos : 0 < ℓ := hc_pos.trans_le (hx_le_ℓ 0)
    have hx_eq_ℓ : x = ℓ := by
      by_contra hne
      have hlt_x : ℓ < x := lt_of_le_of_ne hℓ_le_x (Ne.symm hne)
      have hpow0 : Tendsto (fun n : ℕ ↦ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + n + 1,
          Nat.succ_pos _⟩).asIdeal : ℝ) ^ (-r)) atTop (𝓝 0) := by
        have hinj : Function.Injective (fun n : ℕ ↦ (⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩ : ℕ+)) :=
          fun a b h ↦ by have := congrArg PNat.val h; simp at this; omega
        exact (summable_absNorm_primeOrder_rpow K hr).tendsto_cofinite_zero.comp
          (hinj.tendsto_cofinite.mono_left atTop_le_cofinite)
      have hbad1_fin : {n : ℕ | (χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + n + 1,
          Nat.succ_pos _⟩).asIdeal)).re = 1 ∧ expSeq n ≠ ⊤}.Finite := by
        by_contra hinf
        have htend_norm : Tendsto (fun n : ℕ ↦ 1 + (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + n + 1,
            Nat.succ_pos _⟩).asIdeal : ℝ) ^ (-r)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hpow0
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (htend_norm.eventually_lt_const ((one_lt_div hℓ_pos).mpr hlt_x))
        obtain ⟨n, hn_mem, hn_gt⟩ := Set.Infinite.exists_gt hinf N
        let k : ℕ+ := ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩
        let p := primeOrder K k
        have h1 := hn_mem.1
        have hfor : ¬ ∀ a, xSeq n * primePowerSum r K χ p a ≤ x := fun hf ↦
          hn_mem.2 (congrArg Prod.snd (stepPair_re_one_forall K χ x k (xSeq n) h1 hf))
        let a₁ := Nat.find (not_forall.mp hfor)
        have ha₁_pos : 0 < a₁ := by
          by_contra h0
          have hs : ¬ xSeq n * primePowerSum r K χ p 0 ≤ x :=
            (show a₁ = 0 by omega) ▸ Nat.find_spec (not_forall.mp hfor)
          rw [primePowerSum_zero, mul_one] at hs; exact hs (hstep_all n).2.1
        have hx_next : xSeq (n + 1) = xSeq n * primePowerSum r K χ p (a₁ - 1) :=
          congrArg Prod.fst (stepPair_re_one_not_forall K χ x k (xSeq n) h1 hfor)
        have hratio := primePowerSum_ratio_le_one_add hr0 K hχ h1 (a₁ - 1)
        rw [Nat.sub_add_cancel ha₁_pos] at hratio
        have hpos_s := primePowerSum_pos hr0 K hχ p (a₁ - 1)
        have hbound : x < xSeq (n + 1) * (1 + (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)) := by
          calc x < xSeq n * primePowerSum r K χ p a₁ :=
                not_le.mp (Nat.find_spec (not_forall.mp hfor))
            _ = (xSeq n * primePowerSum r K χ p (a₁ - 1)) *
                  (primePowerSum r K χ p a₁ / primePowerSum r K χ p (a₁ - 1)) := by
                field_simp [hpos_s.ne']
            _ ≤ xSeq (n + 1) * (1 + (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)) := by
                rw [← hx_next]; exact mul_le_mul_of_nonneg_left hratio (hstep_all (n + 1)).1.le
        have hcontra : x < ℓ * (x / ℓ) :=
          hbound.trans_le
            (mul_le_mul (hx_le_ℓ (n + 1)) (hN n hn_gt.le).le (by positivity) hℓ_pos.le)
        rw [mul_div_cancel₀ _ hℓ_pos.ne'] at hcontra; exact hcontra.false
      have hbad2_fin : {n : ℕ | (χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + n + 1,
          Nat.succ_pos _⟩).asIdeal)).re = -1 ∧ expSeq n ≠ 0}.Finite := by
        by_contra hinf
        have htend_inv : Tendsto (fun n : ℕ ↦ (1 - (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + n + 1,
            Nat.succ_pos _⟩).asIdeal : ℝ) ^ (-r))⁻¹) atTop (𝓝 1) := by
          simpa only [sub_zero, inv_one] using
            (tendsto_const_nhds.sub hpow0).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (htend_inv.eventually_lt_const ((one_lt_div hℓ_pos).mpr hlt_x))
        obtain ⟨n, hn_mem, hn_gt⟩ := Set.Infinite.exists_gt hinf N
        let k : ℕ+ := ⟨(j₀ : ℕ) + n + 1, Nat.succ_pos _⟩
        have hnot : ¬ xSeq n * (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹ ≤ x :=
          fun hcond ↦
            hn_mem.2 (congrArg Prod.snd (stepPair_re_neg_one_le K χ x k (xSeq n) hn_mem.1 hcond))
        have hinv_nn : 0 ≤ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹ :=
          (inv_pos.mpr (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K hr0 k))).le
        have hcontra : x < ℓ * (x / ℓ) :=
          (not_le.mp hnot).trans_le (mul_le_mul (hx_le_ℓ n) (hN n hn_gt.le).le hinv_nn hℓ_pos.le)
        rw [mul_div_cancel₀ _ hℓ_pos.ne'] at hcontra; exact hcontra.false
      have hex_tail : ∃ n' : ℕ, ∀ k ≥ n',
          ((χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + k + 1, Nat.succ_pos _⟩).asIdeal)).re = 1 →
            expSeq k = ⊤) ∧
          ((χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + k + 1, Nat.succ_pos _⟩).asIdeal)).re = -1 →
            expSeq k = 0) := by
        let B := hbad1_fin.toFinset ∪ hbad2_fin.toFinset
        refine ⟨if hB : B.Nonempty then B.max' hB + 1 else 0, fun k hk ↦ ⟨fun h1 ↦ ?_, ?_⟩⟩
        · by_contra hne
          have hmem : k ∈ B := Finset.mem_union_left _ (hbad1_fin.mem_toFinset.mpr ⟨h1, hne⟩)
          split_ifs at hk with hB
          · exact absurd (Finset.le_max' B k hmem) (by omega)
          · exact hB ⟨k, hmem⟩
        · intro hm1; by_contra hne
          have hmem : k ∈ B := Finset.mem_union_right _ (hbad2_fin.mem_toFinset.mpr ⟨hm1, hne⟩)
          split_ifs at hk with hB
          · exact absurd (Finset.le_max' B k hmem) (by omega)
          · exact hB ⟨k, hmem⟩
      let n' := Nat.find hex_tail
      have hn'_spec := Nat.find_spec hex_tail
      let natFac : ℕ → ℝ := fun n ↦ (badPrimeIndices K m)ᶜ.mulIndicator
        (fun t ↦ (1 - (Ideal.absNorm (primeOrder K t).asIdeal : ℝ) ^ (-r))⁻¹) n.succPNat
      have htail_prod : ∀ t : ℕ, xSeq (n' + t) =
          xSeq n' * ∏ i ∈ Finset.range t, natFac ((j₀ : ℕ) + n' + i) := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
            rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc]
            let k : ℕ+ := ⟨(j₀ : ℕ) + (n' + t) + 1, Nat.succ_pos _⟩
            let p := primeOrder K k
            have hspec := hn'_spec (n' + t) (Nat.le_add_right n' t)
            have hsucc_eq : ((j₀ : ℕ) + n' + t).succPNat = k :=
              PNat.coe_injective (by simp [Nat.succPNat, k]; omega)
            rcases hχ.re_mem (Ideal.absNorm p.asIdeal) with hm1 | h0 | h1
            · have hcond : xSeq (n' + t) * (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ ≤ x := by
                by_contra hnf
                exact one_ne_zero ((congrArg Prod.snd
                  (stepPair_re_neg_one_gt K χ x k (xSeq (n' + t)) hm1 hnf)).symm.trans
                    (hspec.2 hm1))
              have hnotBad : ((j₀ : ℕ) + n' + t).succPNat ∉ badPrimeIndices K m :=
                notMem_badPrimeIndices_of_chi_ne_zero (by
                  intro hc; rw [hsucc_eq] at hc; change χ (Ideal.absNorm p.asIdeal) = 0 at hc
                  rw [hc, Complex.zero_re] at hm1; norm_num at hm1)
              rw [show xSeq (n' + t + 1) = (stepPair r K χ x k (xSeq (n' + t))).1 from rfl,
                stepPair_re_neg_one_le K χ x k (xSeq (n' + t)) hm1 hcond]
              dsimp only [natFac]; rw [Set.mulIndicator_of_mem hnotBad, hsucc_eq]
            · have hbad : ((j₀ : ℕ) + n' + t).succPNat ∈ badPrimeIndices K m := by
                rw [hsucc_eq]; by_contra hnb
                rw [mem_badPrimeIndices_iff, not_not] at hnb
                have hnz : χ (Ideal.absNorm p.asIdeal) ≠ 0 :=
                  MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime _ _).mpr hnb)
                rcases hχ (Ideal.absNorm p.asIdeal) with hc | hc | hc
                · rw [hc, Complex.neg_re] at h0; norm_num at h0
                · exact hnz hc
                · rw [hc, Complex.one_re] at h0; norm_num at h0
              rw [show xSeq (n' + t + 1) = (stepPair r K χ x k (xSeq (n' + t))).1 from rfl,
                stepPair_re_zero K χ x k (xSeq (n' + t)) h0]
              dsimp only [natFac]; rw [Set.mulIndicator_of_notMem (not_not.mpr hbad), mul_one]
            · have hfor : ∀ a, xSeq (n' + t) * primePowerSum r K χ p a ≤ x := by
                by_contra hnf
                exact ENat.natCast_ne_top _ ((congrArg Prod.snd
                  (stepPair_re_one_not_forall K χ x k (xSeq (n' + t)) h1 hnf)).symm.trans
                    (hspec.1 h1))
              have hnotBad : ((j₀ : ℕ) + n' + t).succPNat ∉ badPrimeIndices K m :=
                notMem_badPrimeIndices_of_chi_ne_zero (by
                  intro hc; rw [hsucc_eq] at hc; change χ (Ideal.absNorm p.asIdeal) = 0 at hc
                  rw [hc, Complex.zero_re] at h1; norm_num at h1)
              rw [show xSeq (n' + t + 1) = (stepPair r K χ x k (xSeq (n' + t))).1 from rfl,
                stepPair_re_one_forall K χ x k (xSeq (n' + t)) h1 hfor, primePowerLimit_def, h1,
                one_mul]
              dsimp only [natFac]; rw [Set.mulIndicator_of_mem hnotBad, hsucc_eq]
      have hℓ_eq_tail : ℓ = xSeq n' * coprimeTailZeta K ((j₀ : ℕ) + n') m r := by
        have hhas_tail : HasProd (fun i : ℕ ↦ natFac (i + ((j₀ : ℕ) + n')))
            (coprimeTailZeta K ((j₀ : ℕ) + n') m r) := by
          rw [coprimeTailZeta_def]
          exact hasProd_subtype_nat_add _ (fun k ↦ inv_pos.mpr (sub_pos.mpr
            (absNorm_primeOrder_rpow_lt_one K hr0 k)))
            (summable_log_inv_one_sub_absNorm_rpow K hr) (badPrimeIndices K m)ᶜ ((j₀ : ℕ) + n')
        have hmul_lim : Tendsto (fun t : ℕ ↦ xSeq (n' + t)) atTop
            (𝓝 (xSeq n' * coprimeTailZeta K ((j₀ : ℕ) + n') m r)) := by
          refine (tendsto_const_nhds.mul hhas_tail.tendsto_prod_nat).congr fun t ↦ ?_
          rw [htail_prod t]; congr 2; ext i; rw [add_comm i ((j₀ : ℕ) + n')]
        exact tendsto_nhds_unique (hℓ_lim.comp (tendsto_add_atTop_nat n'))
          (hmul_lim.congr fun t ↦ by simp [add_comm t n'])
      rcases Nat.eq_zero_or_pos n' with hn0 | hn_pos
      · have hd_eq : ℓ = d := by
          rw [hn0, add_zero] at hℓ_eq_tail
          simpa [xSeq, seq, c, d,
            finitenessLowerEndpoint_mul_coprimeTailZeta hr K hχ j₀] using hℓ_eq_tail
        exact absurd (le_antisymm hℓ_le_x (hd_eq ▸ hxd)).symm hne
      · have hmin : ¬ (∀ k ≥ n' - 1,
            ((χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + k + 1, Nat.succ_pos _⟩).asIdeal)).re = 1 →
              expSeq k = ⊤) ∧
            ((χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + k + 1, Nat.succ_pos _⟩).asIdeal)).re = -1 →
              expSeq k = 0)) := Nat.find_min hex_tail (Nat.sub_lt hn_pos zero_lt_one)
        obtain ⟨k, hk_ge, hfail⟩ : ∃ k ≥ n' - 1,
            ((χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + k + 1, Nat.succ_pos _⟩).asIdeal)).re = 1 ∧
              expSeq k ≠ ⊤) ∨
            ((χ (Ideal.absNorm (primeOrder K ⟨(j₀ : ℕ) + k + 1, Nat.succ_pos _⟩).asIdeal)).re = -1 ∧
              expSeq k ≠ 0) := by
          simpa only [not_forall, exists_prop, not_and_or, not_imp] using hmin
        have hk_eq : k = n' - 1 := by
          by_contra hne_k
          have hgt : n' ≤ k := by omega
          rcases hfail with ⟨h1', hne_top⟩ | ⟨hm1', hne0⟩
          · exact hne_top ((hn'_spec k hgt).1 h1')
          · exact hne0 ((hn'_spec k hgt).2 hm1')
        subst hk_eq
        let j' : ℕ+ := ⟨(j₀ : ℕ) + n', by omega⟩
        have hj'_gt : j₀ < j' := by change (j₀ : ℕ) < (j₀ : ℕ) + n'; omega
        have hn'_succ : n' - 1 + 1 = n' := Nat.sub_add_cancel hn_pos
        have hj'_eq : (⟨(j₀ : ℕ) + (n' - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = j' :=
          PNat.coe_injective (by simp [j']; omega)
        have hstep_n' : xSeq n' = (stepPair r K χ x j' (xSeq (n' - 1))).1 := by
          conv_lhs => rw [← hn'_succ]
          change (stepPair r K χ x ⟨(j₀ : ℕ) + (n' - 1) + 1, Nat.succ_pos _⟩ (xSeq (n' - 1))).1 = _
          rw [hj'_eq]
        have hx_pos' : 0 < xSeq n' := (hstep_all n').1
        rcases hfail with ⟨h1, hne_top⟩ | ⟨hm1, hne0⟩
        · have h1' : (χ (Ideal.absNorm (primeOrder K j').asIdeal)).re = 1 := hj'_eq ▸ h1
          have hfor : ¬ ∀ a, xSeq (n' - 1) * primePowerSum r K χ (primeOrder K j') a ≤ x := fun hf ↦
            hne_top (by
              change (stepPair r K χ x ⟨(j₀ : ℕ) + (n' - 1) + 1, Nat.succ_pos _⟩
                (xSeq (n' - 1))).2 = ⊤
              rw [hj'_eq, stepPair_re_one_forall K χ x j' (xSeq (n' - 1)) h1' hf])
          let a₁ := Nat.find (not_forall.mp hfor)
          have ha₁_pos : 0 < a₁ := by
            by_contra h0
            have hs : ¬ xSeq (n' - 1) * primePowerSum r K χ (primeOrder K j') 0 ≤ x :=
              (show a₁ = 0 by omega) ▸ Nat.find_spec (not_forall.mp hfor)
            rw [primePowerSum_zero, mul_one] at hs; exact hs (hstep_all (n' - 1)).2.1
          have hx_n' :
              xSeq n' = xSeq (n' - 1) * primePowerSum r K χ (primeOrder K j') (a₁ - 1) := by
            rw [hstep_n']
            exact congrArg Prod.fst (stepPair_re_one_not_forall K χ x j' (xSeq (n' - 1)) h1' hfor)
          have hratio := primePowerSum_ratio_le_one_add hr0 K hχ h1' (a₁ - 1)
          rw [Nat.sub_add_cancel ha₁_pos] at hratio
          have hpos_s := primePowerSum_pos hr0 K hχ (primeOrder K j') (a₁ - 1)
          have hlt_tail : coprimeTailZeta K (j' : ℕ) m r <
              1 + (Ideal.absNorm (primeOrder K j').asIdeal : ℝ) ^ (-r) := lt_of_mul_lt_mul_left (by
            calc xSeq n' * coprimeTailZeta K (j' : ℕ) m r = ℓ := by simpa [j'] using hℓ_eq_tail.symm
              _ ≤ x := hℓ_le_x
              _ < xSeq (n' - 1) * primePowerSum r K χ (primeOrder K j') a₁ :=
                  not_le.mp (Nat.find_spec (not_forall.mp hfor))
              _ = xSeq n' * (primePowerSum r K χ (primeOrder K j') a₁ /
                    primePowerSum r K χ (primeOrder K j') (a₁ - 1)) := by
                  rw [hx_n']; field_simp [hpos_s.ne']
              _ ≤ xSeq n' * (1 + (Ideal.absNorm (primeOrder K j').asIdeal : ℝ) ^ (-r)) :=
                  mul_le_mul_of_nonneg_left hratio hx_pos'.le) hx_pos'.le
          have hchi_eq : χ (Ideal.absNorm (primeOrder K j').asIdeal) = 1 := by
            rcases hχ (Ideal.absNorm (primeOrder K j').asIdeal) with hc | hc | hc
            · rw [hc, Complex.neg_re] at h1'; norm_num at h1'
            · rw [hc, Complex.zero_re] at h1'; norm_num at h1'
            · exact hc
          have hcond1 := finitenessThreshold_cond1 hr K hm χ
            (notMem_badPrimeIndices_of_chi_ne_zero (by rw [hchi_eq]; exact one_ne_zero)) hj'_gt
          rw [maxGoodNormBelow_eq_self_of_chi_eq_one hchi_eq] at hcond1; linarith
        · have hm1' : (χ (Ideal.absNorm (primeOrder K j').asIdeal)).re = -1 := hj'_eq ▸ hm1
          have hnot : ¬ xSeq (n' - 1) *
              (1 - (Ideal.absNorm (primeOrder K j').asIdeal : ℝ) ^ (-r))⁻¹ ≤ x := fun hcond ↦
            hne0 (by
              change (stepPair r K χ x ⟨(j₀ : ℕ) + (n' - 1) + 1, Nat.succ_pos _⟩
                (xSeq (n' - 1))).2 = 0
              rw [hj'_eq, stepPair_re_neg_one_le K χ x j' (xSeq (n' - 1)) hm1' hcond])
          have hx_n' : xSeq n' = xSeq (n' - 1) := by
            rw [hstep_n', stepPair_re_neg_one_gt K χ x j' (xSeq (n' - 1)) hm1' hnot]
          have hlt_inv : coprimeTailZeta K (j' : ℕ) m r <
              (1 - (Ideal.absNorm (primeOrder K j').asIdeal : ℝ) ^ (-r))⁻¹ :=
            lt_of_mul_lt_mul_left (by
              calc xSeq n' * coprimeTailZeta K (j' : ℕ) m r = ℓ := by
                    simpa [j'] using hℓ_eq_tail.symm
                _ ≤ x := hℓ_le_x
                _ < xSeq (n' - 1) * (1 - (Ideal.absNorm (primeOrder K j').asIdeal : ℝ) ^ (-r))⁻¹ :=
                    not_le.mp hnot
                _ = xSeq n' * (1 - (Ideal.absNorm (primeOrder K j').asIdeal : ℝ) ^ (-r))⁻¹ := by
                    rw [hx_n']) hx_pos'.le
          have hchi_eq : χ (Ideal.absNorm (primeOrder K j').asIdeal) = -1 := by
            rcases hχ (Ideal.absNorm (primeOrder K j').asIdeal) with hc | hc | hc
            · exact hc
            · rw [hc, Complex.zero_re] at hm1'; norm_num at hm1'
            · rw [hc, Complex.one_re] at hm1'; norm_num at hm1'
          have hcond1 := finitenessThreshold_cond1 hr K hm χ
            (notMem_badPrimeIndices_of_chi_ne_zero (by rw [hchi_eq]; norm_num)) hj'_gt
          have hcond2 := finitenessThreshold_cond2 hr K hm χ hj'_gt hchi_eq
          linarith
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hd_pos : 0 < d := zero_lt_one.trans (one_lt_finitenessUpperEndpoint hr K hm χ j₀)
    have htend_inv : Tendsto (fun n : ℕ ↦ (finitenessLowerEndpoint r K χ ((j₀ : ℕ) + n))⁻¹ - 1)
        atTop (𝓝 0) := by
      have hc_lim :=
        (tendsto_finitenessLowerEndpoint_atTop hr K χ).comp (tendsto_add_atTop_nat (j₀ : ℕ))
      have hlim' : Tendsto (fun n : ℕ ↦ (finitenessLowerEndpoint r K χ (n + (j₀ : ℕ)))⁻¹ - 1)
          atTop (𝓝 0) := by
        simpa only [Function.comp_apply, inv_one, sub_self] using
          (hc_lim.inv₀ one_ne_zero).sub_const 1
      exact hlim'.congr fun n ↦ by simp [add_comm]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (htend_inv.eventually_lt_const (div_pos (div_pos hε zero_lt_three) hd_pos))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hℓ_lim (ε / 3) (by positivity)
    let N := max N₁ N₂
    have hPN_eq : ∏ t ∈ Finset.range N,
        primePowerValue r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩) (expSeq t) =
        xSeq N / finitenessLowerEndpoint r K χ ((j₀ : ℕ) + N) := by
      rw [eq_div_iff (finitenessLowerEndpoint_pos hr K χ ((j₀ : ℕ) + N)).ne']
      exact (hprod_seq N).symm
    have htend_P : ∀ K₁ : ℕ, Tendsto (fun M : ℕ ↦ ∏ t ∈ Finset.range K₁,
        primePowerSum r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩)
          (if expSeq t = ⊤ then M else (expSeq t).toNat))
        atTop (𝓝 (∏ t ∈ Finset.range K₁,
          primePowerValue r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩) (expSeq t))) := by
      intro K₁; induction K₁ with
      | zero => simp
      | succ K₁ ih =>
          simp only [Finset.prod_range_succ]; refine ih.mul ?_
          rcases eq_or_ne (expSeq K₁) ⊤ with htop | hne
          · simp only [htop, ↓reduceIte, primePowerValue_top]
            exact tendsto_primePowerSum_atTop hr0 K hχ _
          · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hne
            simp only [← ha, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast,
              primePowerValue_coe]; exact tendsto_const_nhds
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (htend_P N) (ε / 3) (by positivity)
    let eFin : ℕ → ℕ := fun t ↦ if expSeq t = ⊤ then M else (expSeq t).toNat
    obtain ⟨hI_mem, hI_eq⟩ := idealDivisorSumReal_prod_primeIdealPow_range (r := r) K χ hχ j₀ N eFin
    let I := ∏ t ∈ Finset.range N,
      (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩).primeIdealPow (eFin t)
    refine ⟨idealDivisorSumReal r K χ I, ⟨I, hI_mem, rfl⟩, ?_⟩
    have hd1 : dist (xSeq N) x < ε / 3 := by rw [hx_eq_ℓ]; exact hN₂ N (le_max_right N₁ N₂)
    have hd2 : dist (∏ t ∈ Finset.range N,
        primePowerValue r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩) (expSeq t))
        (xSeq N) < ε / 3 := by
      rw [hPN_eq, Real.dist_eq, div_eq_mul_inv, show xSeq N *
          (finitenessLowerEndpoint r K χ ((j₀ : ℕ) + N))⁻¹ - xSeq N =
        xSeq N * ((finitenessLowerEndpoint r K χ ((j₀ : ℕ) + N))⁻¹ - 1) by ring, abs_mul]
      have hle1 : 1 ≤ (finitenessLowerEndpoint r K χ ((j₀ : ℕ) + N))⁻¹ :=
        one_le_inv_iff₀.mpr
          ⟨finitenessLowerEndpoint_pos hr K χ _, finitenessLowerEndpoint_le_one hr K χ _⟩
      rw [abs_of_nonneg (hstep_all N).1.le, abs_of_nonneg (sub_nonneg.mpr hle1)]
      calc xSeq N * ((finitenessLowerEndpoint r K χ ((j₀ : ℕ) + N))⁻¹ - 1)
          ≤ d * ((finitenessLowerEndpoint r K χ ((j₀ : ℕ) + N))⁻¹ - 1) :=
            mul_le_mul_of_nonneg_right ((hstep_all N).2.1.trans hxd) (sub_nonneg.mpr hle1)
        _ < d * ((ε / 3) / d) := mul_lt_mul_of_pos_left (hN₁ N (le_max_left N₁ N₂)) hd_pos
        _ = ε / 3 := mul_div_cancel₀ _ hd_pos.ne'
    have hd3 : dist (idealDivisorSumReal r K χ I) (∏ t ∈ Finset.range N,
        primePowerValue r K χ (primeOrder K ⟨(j₀ : ℕ) + t + 1, Nat.succ_pos _⟩)
          (expSeq t)) < ε / 3 := by
      rw [hI_eq]; exact hM M le_rfl
    have htri := (dist_triangle _ _ _).trans_lt (add_lt_add
      ((dist_triangle _ _ _).trans_lt (add_lt_add hd3 hd2)) hd1)
    rw [dist_comm]; linarith

end Papers.arxiv_2605_26482
