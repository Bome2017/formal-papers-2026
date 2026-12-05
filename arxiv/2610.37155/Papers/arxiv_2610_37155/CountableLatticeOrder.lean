module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengmao He, "The existence of the
   compatible lattice order on the complex field $\mathbb{C}$", arXiv:2610.37155,
   https://arxiv.org/abs/2610.37155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37155.ConeBasis
public import Papers.arxiv_2610_37155.ValuationDegree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

/-!
# Positive Multiplicative Basis and Coordinate Lattice Order on the Countable Subfield

This module formalizes Sections 5 and 6 of Zhengmao He, *The existence of the compatible lattice
order on the complex field $\mathbb{C}$* (`arXiv:2610.37155`).

For a fixed real number $t$ transcendental over $\mathbb{Q}$, let $K \subseteq \mathbb{C}$ be
`algSubfield t`, equipped with `degMap t ht` and `resLinearMap t ht n`.

## Main declarations

* `uK`, `vK`, `vK_eq`, `tAlg_sq_eq`, `tAlg_mul_tAlg_sub_iAlg_eq`, `tAlg_sub_iAlg_sq_eq`: the
  explicit second-layer generators $u = t^2 + it - 1$, $v = (t - i)^2$ and their positive
  expansions.
* `posBasisLayer`, `posBasis`, `posBasis_linearIndependent`, `posBasis_span`,
  `degMap_posBasisLayer`, `resLinearMap_posBasisLayer`, `mul_mem_ratCone_posBasis`,
  `posBasisLayer_disjoint`, `exists_positive_multiplicative_basis`: the layered positive
  multiplicative $\mathbb{Q}$-basis of $K$ (Theorem 5.1).
* `posLayerUnion`, `posSubspace`, `ratCone_posBasis_inter_posSubspace`,
  `coordK_eq_zero_of_notMem_posLayerUnion`: finite-stage cone contraction (Corollary 5.2).
* `posConeK`, `partialOrderK`, `latticeK`, `coordK`, `isOrderedRingK`, `le_K_iff_coord`,
  `coordK_sup`, `coordK_inf`, `sup_K_eq_sum`, `inf_K_eq_sum`, `rat_le_K_iff`, `zero_lt_one_K`,
  `coordinate_latticeOrder_of_layerBasis`: coordinate lattice-ordered ring structure on $K$
  (Proposition 6.1).
* `zero_sup_iAlg_eq`, `zero_inf_iAlg_eq`, `one_inf_tAlg_eq`: explicit lattice identities in
  `latticeK t ht` (Proposition 6.2).
* `exists_max_layer_degMap_posConeK`, `degMap_nonneg_int_of_mem_posConeK`, `tAlg_mem_posConeK`,
  `tAlg_inv_notMem_posConeK`, `neg_tAlg_inv_notMem_posConeK`, `iAlg_notMem_posConeK`,
  `neg_iAlg_notMem_posConeK`: degree positivity and cone exclusions (Proposition 6.3).

## Source correspondence

* `ordered_filed.tex`: Section 5 (Theorem 5.1, Corollary 5.2) and
  Section 6 (Propositions 6.1, 6.2, 6.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37155

open Module

section InitialElements

/-- The first explicit second-layer basis element `u = t^2 + i * t - 1` in `algSubfield t`. -/
@[expose] noncomputable def uK (t : ℝ) : algSubfield t :=
  tAlg t ^ 2 + iAlg t * tAlg t - 1

/-- The second explicit second-layer basis element `v = (t - i)^2` in `algSubfield t`. -/
@[expose] noncomputable def vK (t : ℝ) : algSubfield t :=
  (tAlg t - iAlg t) ^ 2

/-- Expanded polynomial form `vK t = t^2 - 2 * i * t - 1`. -/
theorem vK_eq (t : ℝ) : vK t = tAlg t ^ 2 - 2 * iAlg t * tAlg t - 1 := by
  rw [vK, sub_sq, iAlg_sq]; ring

/-- Positive basis expansion `t^2 = 1 + (2 / 3) • u + (1 / 3) • v`. -/
theorem tAlg_sq_eq (t : ℝ) :
    tAlg t ^ 2 = 1 + (2 / 3 : ℚ) • uK t + (1 / 3 : ℚ) • vK t := by
  rw [uK, vK_eq, Algebra.smul_def, Algebra.smul_def]
  simp only [map_div₀, map_one, map_ofNat]; ring

/-- Positive basis expansion `t * (t - i) = 1 + (1 / 3) • u + (2 / 3) • v`. -/
theorem tAlg_mul_tAlg_sub_iAlg_eq (t : ℝ) :
    tAlg t * (tAlg t - iAlg t) = 1 + (1 / 3 : ℚ) • uK t + (2 / 3 : ℚ) • vK t := by
  rw [uK, vK_eq, Algebra.smul_def, Algebra.smul_def]
  simp only [map_div₀, map_one, map_ofNat]; ring

/-- Positive basis expansion `(t - i)^2 = v`. -/
theorem tAlg_sub_iAlg_sq_eq (t : ℝ) : (tAlg t - iAlg t) ^ 2 = vK t :=
  rfl

private theorem coe_initialFive_comb (t : ℝ) (c : Fin 5 → ℚ) :
    ((∑ j : Fin 5, c j •
      (![1, tAlg t, tAlg t - iAlg t, uK t, vK t] : Fin 5 → algSubfield t) j :
      algSubfield t) : ℂ) =
    (((c 3 + c 4 : ℚ) : ℝ) * t ^ 2 + ((c 1 + c 2 : ℚ) : ℝ) * t +
      ((c 0 - c 3 - c 4 : ℚ) : ℝ) : ℝ) +
    (((c 3 - 2 * c 4 : ℚ) : ℝ) * t + ((-c 2 : ℚ) : ℝ) : ℝ) * Complex.I := by
  let v : Fin 5 → algSubfield t := ![1, tAlg t, tAlg t - iAlg t, uK t, vK t]
  change ((∑ j : Fin 5, c j • v j : algSubfield t) : ℂ) = _
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = tAlg t := rfl
  have hv2 : v 2 = tAlg t - iAlg t := rfl
  have hv3 : v 3 = uK t := rfl
  have hv4 : v 4 = vK t := rfl
  rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4]
  simp only [Algebra.smul_def, eq_ratCast, uK, vK]; push_cast
  simp only [coe_tAlg, coe_iAlg]; ring_nf; simp only [Complex.I_sq]; ring

private theorem initialFive_linearIndependent (t : ℝ) (ht : Transcendental ℚ t) :
    LinearIndependent ℚ
      (![1, tAlg t, tAlg t - iAlg t, uK t, vK t] : Fin 5 → algSubfield t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcC : ((∑ j : Fin 5, c j •
      (![1, tAlg t, tAlg t - iAlg t, uK t, vK t] : Fin 5 → algSubfield t) j :
      algSubfield t) : ℂ) = 0 := by rw [hc, ZeroMemClass.coe_zero]
  rw [coe_initialFive_comb] at hcC
  have hre : ((c 3 + c 4 : ℚ) : ℝ) * t ^ 2 + ((c 1 + c 2 : ℚ) : ℝ) * t +
      ((c 0 - c 3 - c 4 : ℚ) : ℝ) = 0 := by
    have h0 := congrArg Complex.re hcC
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at h0
    linarith
  have him : ((c 3 - 2 * c 4 : ℚ) : ℝ) * t + ((-c 2 : ℚ) : ℝ) = 0 := by
    have h0 := congrArg Complex.im hcC
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at h0
    linarith
  push_cast at hre him
  let pRe : Polynomial ℚ :=
    Polynomial.C (c 3 + c 4) * Polynomial.X ^ 2 +
      Polynomial.C (c 1 + c 2) * Polynomial.X + Polynomial.C (c 0 - c 3 - c 4)
  let pIm : Polynomial ℚ :=
    Polynomial.C (c 3 - 2 * c 4) * Polynomial.X + Polynomial.C (-c 2)
  have hpRe0 : pRe = 0 := by
    by_contra hne
    exact ht ⟨pRe, hne, by
      simp only [pRe, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        eq_ratCast]
      push_cast; exact hre⟩
  have hpIm0 : pIm = 0 := by
    by_contra hne
    exact ht ⟨pIm, hne, by
      simp only [pIm, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      push_cast; exact him⟩
  have h34 : c 3 + c 4 = 0 := by
    have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) hpRe0
    simp only [pRe, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at h
    norm_num at h; exact h
  have h12 : c 1 + c 2 = 0 := by
    have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hpRe0
    simp only [pRe, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at h
    norm_num at h; exact h
  have h034 : c 0 - c 3 - c 4 = 0 := by
    have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hpRe0
    simp only [pRe, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at h
    norm_num at h; exact h
  have h324 : c 3 - 2 * c 4 = 0 := by
    have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hpIm0
    simp only [pIm, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have hc2 : c 2 = 0 := by
    have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hpIm0
    simp only [pIm, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have hc1 : c 1 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  intro j; fin_cases j <;> assumption

private theorem linearIndependent_set_of_eq_range {t : ℝ} {k : ℕ}
    {f : Fin 5 → algSubfield t} (hf : LinearIndependent ℚ f)
    (g : Fin k → Fin 5) (hg : Function.Injective g)
    {S : Set (algSubfield t)} (hS : S = Set.range (f ∘ g)) :
    LinearIndependent ℚ ((↑) : S → algSubfield t) := by
  subst hS
  let e : Fin k ≃ Set.range (f ∘ g) := Equiv.ofInjective (f ∘ g) (hf.injective.comp hg)
  have hcomp : ((↑) : Set.range (f ∘ g) → algSubfield t) = (f ∘ g) ∘ e.symm := by
    funext x; exact (Equiv.apply_ofInjective_symm (hf.injective.comp hg) x).symm
  rw [hcomp]; exact (hf.comp g hg).comp e.symm e.symm.injective

/-- Degree of the imaginary unit `iAlg t` is `0`. -/
theorem degMap_iAlg (t : ℝ) (ht : Transcendental ℚ t) :
    degMap t ht (iAlg t) = (0 : ℚ) := by
  have h2 : (2 : ℕ) • degMap t ht (iAlg t) = ((0 : ℚ) : WithBot ℚ) := by
    rw [← degMap_pow, iAlg_sq, degMap_neg, degMap_one]
  rcases eq_or_ne (degMap t ht (iAlg t)) ⊥ with hbot | hne
  · rw [hbot] at h2; exact absurd h2 (by decide)
  · obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hq, ← WithBot.coe_nsmul, WithBot.coe_eq_coe, nsmul_eq_mul] at h2
    norm_num at h2
    have hq0 : q = 0 := by linarith
    rw [← hq, hq0]

theorem degMap_of_resLinearMap_eq_one (t : ℝ) (ht : Transcendental ℚ t)
    {n : ℕ} {x : algSubfield t} (hx : x ∈ degSubspace t ht n)
    (hres : resLinearMap t ht n ⟨x, hx⟩ = 1) :
    degMap t ht x = (n : ℚ) := by
  have hle : degMap t ht x ≤ (n : ℚ) := (mem_degSubspace_iff t ht n x).mp hx
  have hnlt : ¬ degMap t ht x < (n : ℚ) := by
    rw [← resLinearMap_eq_zero_iff t ht ⟨x, hx⟩, hres]; exact one_ne_zero
  exact le_antisymm hle (not_lt.mp hnlt)

theorem res_eq_initial (t : ℝ) (ht : Transcendental ℚ t) :
    (∀ b ∈ ({1} : Finset (algSubfield t)),
      ∃ h : b ∈ degSubspace t ht 0, resLinearMap t ht 0 ⟨b, h⟩ = 1) ∧
    (∀ b ∈ ({tAlg t, tAlg t - iAlg t} : Finset (algSubfield t)),
      ∃ h : b ∈ degSubspace t ht 1, resLinearMap t ht 1 ⟨b, h⟩ = 1) ∧
    (∀ b ∈ ({uK t, vK t} : Finset (algSubfield t)),
      ∃ h : b ∈ degSubspace t ht 2, resLinearMap t ht 2 ⟨b, h⟩ = 1) := by
  have h1_mem : (1 : algSubfield t) ∈ degSubspace t ht 0 := by simp
  have h1_res : resLinearMap t ht 0 ⟨1, h1_mem⟩ = 1 := by
    rw [show (⟨1, h1_mem⟩ : degSubspace t ht 0) =
      ⟨tAlg t ^ 0, tAlg_pow_mem_degSubspace t ht 0⟩ from by ext; simp]
    exact resLinearMap_tAlg_pow t ht 0
  have ht_mem : tAlg t ∈ degSubspace t ht 1 := by simp
  have ht_res : resLinearMap t ht 1 ⟨tAlg t, ht_mem⟩ = 1 := by
    rw [show (⟨tAlg t, ht_mem⟩ : degSubspace t ht 1) =
      ⟨tAlg t ^ 1, tAlg_pow_mem_degSubspace t ht 1⟩ from by ext; simp]
    exact resLinearMap_tAlg_pow t ht 1
  have hti : ∃ h : tAlg t - iAlg t ∈ degSubspace t ht 1,
      resLinearMap t ht 1 ⟨tAlg t - iAlg t, h⟩ = 1 := by
    have hi_lt : degMap t ht (iAlg t) < ((1 : ℕ) : ℚ) := by
      rw [degMap_iAlg t ht, Nat.cast_one, WithBot.coe_lt_coe]; exact zero_lt_one
    have hi_mem : iAlg t ∈ degSubspace t ht 1 := (mem_degSubspace_iff t ht 1 _).mpr hi_lt.le
    have hsub : tAlg t - iAlg t ∈ degSubspace t ht 1 := Submodule.sub_mem _ ht_mem hi_mem
    refine ⟨hsub, ?_⟩
    rw [show (⟨tAlg t - iAlg t, hsub⟩ : degSubspace t ht 1) =
      ⟨tAlg t, ht_mem⟩ - ⟨iAlg t, hi_mem⟩ from rfl, map_sub, ht_res,
      (resLinearMap_eq_zero_iff t ht ⟨iAlg t, hi_mem⟩).mpr hi_lt, sub_zero]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain rfl := Finset.mem_singleton.mp hb; exact ⟨h1_mem, h1_res⟩
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ⟨ht_mem, ht_res⟩
    · obtain rfl := Finset.mem_singleton.mp hb'; exact hti
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · have ht2_mem : tAlg t ^ 2 ∈ degSubspace t ht 2 := tAlg_pow_mem_degSubspace t ht 2
      have hit_lt : degMap t ht (iAlg t * tAlg t) < ((2 : ℕ) : ℚ) := by
        rw [degMap_mul, degMap_iAlg t ht, degMap_tAlg t ht, ← WithBot.coe_add,
          WithBot.coe_lt_coe]; norm_num
      have hit_mem : iAlg t * tAlg t ∈ degSubspace t ht 2 :=
        (mem_degSubspace_iff t ht 2 _).mpr hit_lt.le
      have h1_lt : degMap t ht (1 : algSubfield t) < ((2 : ℕ) : ℚ) := by
        rw [degMap_one, WithBot.coe_lt_coe]; norm_num
      have h1_mem2 : (1 : algSubfield t) ∈ degSubspace t ht 2 :=
        (mem_degSubspace_iff t ht 2 _).mpr h1_lt.le
      have hu_mem : uK t ∈ degSubspace t ht 2 :=
        Submodule.sub_mem _ (Submodule.add_mem _ ht2_mem hit_mem) h1_mem2
      refine ⟨hu_mem, ?_⟩
      rw [show (⟨uK t, hu_mem⟩ : degSubspace t ht 2) =
        ⟨tAlg t ^ 2, ht2_mem⟩ + ⟨iAlg t * tAlg t, hit_mem⟩ - ⟨1, h1_mem2⟩ from rfl, map_sub,
        map_add, resLinearMap_tAlg_pow t ht 2,
        (resLinearMap_eq_zero_iff t ht ⟨iAlg t * tAlg t, hit_mem⟩).mpr hit_lt,
        (resLinearMap_eq_zero_iff t ht ⟨1, h1_mem2⟩).mpr h1_lt, add_zero, sub_zero]
    · obtain rfl := Finset.mem_singleton.mp hb'
      obtain ⟨hsub, hres⟩ := hti
      have hv_mem : vK t ∈ degSubspace t ht (1 + 1) := by
        simpa [vK, sq] using mul_mem_degSubspace t ht hsub hsub
      refine ⟨hv_mem, ?_⟩
      have hmul := resLinearMap_mul t ht ⟨tAlg t - iAlg t, hsub⟩ ⟨tAlg t - iAlg t, hsub⟩
      rw [hres, mul_one] at hmul
      rw [show (⟨vK t, hv_mem⟩ : degSubspace t ht 2) =
        ⟨(tAlg t - iAlg t) * (tAlg t - iAlg t), mul_mem_degSubspace t ht hsub hsub⟩ from by
          ext; simp [vK, sq]]
      exact hmul

end InitialElements

section BasisConstruction

private noncomputable def rawEnumK (t : ℝ) : ℕ → algSubfield t :=
  let _ : Encodable (algSubfield t) := Encodable.ofCountable (algSubfield t)
  fun n ↦ (Encodable.decode₂ (algSubfield t) n).getD (iAlg t)

private theorem rawEnumK_surjective (t : ℝ) : Function.Surjective (rawEnumK t) := by
  intro x
  let _ : Encodable (algSubfield t) := Encodable.ofCountable (algSubfield t)
  exact ⟨Encodable.encode x, by simp [rawEnumK]⟩

attribute [irreducible] rawEnumK

/-- Surjective enumeration of `algSubfield t` starting at `enumK t 0 = iAlg t`. -/
noncomputable def enumK (t : ℝ) : ℕ → algSubfield t
  | 0 => iAlg t
  | n + 1 => rawEnumK t n

@[simp]
theorem enumK_zero (t : ℝ) : enumK t 0 = iAlg t := by rw [enumK]

theorem enumK_surjective (t : ℝ) : Function.Surjective (enumK t) := by
  intro x; obtain ⟨n, rfl⟩ := rawEnumK_surjective t x; exact ⟨n + 1, rfl⟩

private noncomputable def degUpperBound (t : ℝ) (ht : Transcendental ℚ t) (x : algSubfield t) :
    ℕ :=
  WithBot.recBotCoe 0 Nat.ceil (degMap t ht x)

private theorem degMap_lt_of_degUpperBound_lt (t : ℝ) (ht : Transcendental ℚ t)
    (x : algSubfield t) {N : ℕ} (hN : degUpperBound t ht x + 1 ≤ N) :
    degMap t ht x < (N : ℚ) := by
  rcases eq_or_ne (degMap t ht x) ⊥ with hbot | hne
  · rw [hbot]; exact WithBot.bot_lt_coe _
  · obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hq, WithBot.coe_lt_coe]
    have hceil : Nat.ceil q + 1 ≤ N := by simpa [degUpperBound, ← hq] using hN
    have hq1 : q < (Nat.ceil q : ℚ) + 1 := lt_of_le_of_lt (Nat.le_ceil q) (lt_add_one _)
    have hq2 : ((Nat.ceil q + 1 : ℕ) : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hceil
    push_cast at hq2; linarith

attribute [irreducible] degUpperBound

/-- Strictly increasing stage schedule `targetStage t ht : ℕ → ℕ` with `targetStage t ht 0 = 1`,
`targetStage t ht 1 ≥ 3`, and `degMap t ht (enumK t j) < targetStage t ht j`. -/
noncomputable def targetStage (t : ℝ) (ht : Transcendental ℚ t) : ℕ → ℕ
  | 0 => 1
  | 1 => max 3 (degUpperBound t ht (enumK t 1) + 1)
  | j + 2 => max (targetStage t ht (j + 1) + 1) (degUpperBound t ht (enumK t (j + 2)) + 1)

@[simp]
theorem targetStage_zero (t : ℝ) (ht : Transcendental ℚ t) : targetStage t ht 0 = 1 := by
  rw [targetStage]

theorem three_le_targetStage_one (t : ℝ) (ht : Transcendental ℚ t) : 3 ≤ targetStage t ht 1 :=
  le_max_left 3 _

theorem targetStage_strictMono (t : ℝ) (ht : Transcendental ℚ t) :
    StrictMono (targetStage t ht) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  cases j with
  | zero =>
    rw [targetStage_zero]; exact lt_of_lt_of_le (by norm_num) (three_le_targetStage_one t ht)
  | succ k =>
    change targetStage t ht (k + 1) < targetStage t ht (k + 2)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem targetStage_ne_two (t : ℝ) (ht : Transcendental ℚ t) (j : ℕ) :
    targetStage t ht j ≠ 2 := by
  cases j with
  | zero => simp
  | succ k =>
    have h1 : 3 ≤ targetStage t ht 1 := three_le_targetStage_one t ht
    have hle : targetStage t ht 1 ≤ targetStage t ht (k + 1) :=
      (targetStage_strictMono t ht).monotone (Nat.succ_le_succ (Nat.zero_le k))
    omega

theorem degMap_enumK_lt_targetStage (t : ℝ) (ht : Transcendental ℚ t) (j : ℕ) :
    degMap t ht (enumK t j) < (targetStage t ht j : ℚ) := by
  cases j with
  | zero =>
    rw [enumK_zero, targetStage_zero, degMap_iAlg t ht, Nat.cast_one, WithBot.coe_lt_coe]
    exact zero_lt_one
  | succ k =>
    cases k with
    | zero => exact degMap_lt_of_degUpperBound_lt t ht (enumK t 1) (le_max_right 3 _)
    | succ m =>
      change degMap t ht (enumK t (m + 2)) < (targetStage t ht (m + 2) : ℚ)
      exact degMap_lt_of_degUpperBound_lt t ht (enumK t (m + 2)) (le_max_right _ _)

private noncomputable def layer0Fin (t : ℝ) : Fin 1 → Finset (algSubfield t) := ![{1}]

private noncomputable def layer1Fin (t : ℝ) : Fin 2 → Finset (algSubfield t) :=
  ![{1}, {tAlg t, tAlg t - iAlg t}]

private noncomputable def layer2Fin (t : ℝ) : Fin 3 → Finset (algSubfield t) :=
  ![{1}, {tAlg t, tAlg t - iAlg t}, {uK t, vK t}]

private structure LayerState (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) where
  layers : Fin (n + 1) → Finset (algSubfield t)
  h0 : layers ⟨0, Nat.zero_lt_succ n⟩ = {1}
  h1 : ∀ hn : 1 ≤ n, layers ⟨1, Nat.lt_succ_of_le hn⟩ = {tAlg t, tAlg t - iAlg t}
  h2 : ∀ hn : 2 ≤ n, layers ⟨2, Nat.lt_succ_of_le hn⟩ = {uK t, vK t}
  ind : LinearIndependent ℚ
    ((↑) : (⋃ r : Fin (n + 1), (layers r : Set (algSubfield t))) → algSubfield t)
  deg_eq : ∀ (r : Fin (n + 1)) {b : algSubfield t},
    b ∈ layers r → degMap t ht b = (r.1 : ℚ)
  res_eq : ∀ (r : Fin (n + 1)) {b : algSubfield t}, b ∈ layers r →
    ∃ h : b ∈ degSubspace t ht r.1, resLinearMap t ht r.1 ⟨b, h⟩ = 1
  mul_mem : ∀ (r s : Fin (n + 1)), r.1 + s.1 ≤ n →
    ∀ b ∈ layers r, ∀ c ∈ layers s,
      b * c ∈ ratCone (⋃ k : Fin (n + 1), (layers k : Set (algSubfield t)))
  enum_mem : ∀ j : ℕ, targetStage t ht j ≤ n →
    enumK t j ∈ Submodule.span ℚ (⋃ k : Fin (n + 1), (layers k : Set (algSubfield t)))

private theorem iAlg_mem_span_of_layer1 {t : ℝ} {n : ℕ}
    (layers : Fin (n + 1) → Finset (algSubfield t)) (hn : 1 ≤ n)
    (h1 : layers ⟨1, Nat.lt_succ_of_le hn⟩ = {tAlg t, tAlg t - iAlg t}) :
    iAlg t ∈ Submodule.span ℚ (⋃ k : Fin (n + 1), (layers k : Set (algSubfield t))) := by
  have ht_mem : tAlg t ∈ Submodule.span ℚ
      (⋃ k : Fin (n + 1), (layers k : Set (algSubfield t))) :=
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨1, Nat.lt_succ_of_le hn⟩, by rw [h1]; simp⟩)
  have hti_mem : tAlg t - iAlg t ∈ Submodule.span ℚ
      (⋃ k : Fin (n + 1), (layers k : Set (algSubfield t))) :=
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨1, Nat.lt_succ_of_le hn⟩, by rw [h1]; simp⟩)
  rw [show iAlg t = tAlg t - (tAlg t - iAlg t) by ring]
  exact Submodule.sub_mem _ ht_mem hti_mem

private theorem resLinearMap_eq_of_deg_eq {t : ℝ} {ht : Transcendental ℚ t}
    {k m : ℕ} (hkm : k = m) {x : algSubfield t}
    (hxk : x ∈ degSubspace t ht k) (hxm : x ∈ degSubspace t ht m) :
    resLinearMap t ht m ⟨x, hxm⟩ = resLinearMap t ht k ⟨x, hxk⟩ := by
  subst hkm; rfl

private noncomputable def layerState0 (t : ℝ) (ht : Transcendental ℚ t) : LayerState t ht 0 where
  layers := layer0Fin t
  h0 := rfl
  h1 hn := by omega
  h2 hn := by omega
  ind := by
    refine linearIndependent_set_of_eq_range (initialFive_linearIndependent t ht)
      (fun _ : Fin 1 ↦ 0) (Function.injective_of_subsingleton _) ?_
    ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, layer0Fin]
    simp [eq_comm]
  res_eq r b hb := by fin_cases r; exact (res_eq_initial t ht).1 b hb
  deg_eq r b hb := by
    fin_cases r; obtain ⟨h, hres⟩ := (res_eq_initial t ht).1 b hb
    exact degMap_of_resLinearMap_eq_one t ht h hres
  mul_mem r s _ b hb c hc := by
    fin_cases r; fin_cases s
    obtain rfl := Finset.mem_singleton.mp hb; obtain rfl := Finset.mem_singleton.mp hc
    rw [mul_one]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨0, Finset.mem_singleton_self 1⟩)
  enum_mem j hj := by
    have h1 : 1 ≤ targetStage t ht j :=
      targetStage_zero t ht ▸ (targetStage_strictMono t ht).monotone (Nat.zero_le j)
    omega

private noncomputable def layerState1 (t : ℝ) (ht : Transcendental ℚ t) : LayerState t ht 1 where
  layers := layer1Fin t
  h0 := rfl
  h1 _ := rfl
  h2 hn := by omega
  ind := by
    refine linearIndependent_set_of_eq_range (initialFive_linearIndependent t ht)
      (![0, 1, 2] : Fin 3 → Fin 5) (by decide) ?_
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_range, Function.comp_apply]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · fin_cases i
      · obtain rfl := Finset.mem_singleton.mp hi; exact ⟨0, rfl⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨1, rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hi'; exact ⟨2, rfl⟩
    · fin_cases i <;> rw [← hi] <;>
        [exact ⟨0, by simp [layer1Fin]⟩; exact ⟨1, by simp [layer1Fin]⟩;
          exact ⟨1, by simp [layer1Fin]⟩]
  res_eq r b hb := by
    fin_cases r
    · exact (res_eq_initial t ht).1 b hb
    · exact (res_eq_initial t ht).2.1 b hb
  deg_eq r b hb := by
    fin_cases r <;> [obtain ⟨h, hres⟩ := (res_eq_initial t ht).1 b hb;
      obtain ⟨h, hres⟩ := (res_eq_initial t ht).2.1 b hb] <;>
    exact degMap_of_resLinearMap_eq_one t ht h hres
  mul_mem r s hrs b hb c hc := by
    have hr0 : r.1 = 0 ∨ s.1 = 0 := by omega
    rcases hr0 with hr | hs
    · obtain rfl : r = 0 := Fin.ext hr; obtain rfl : b = 1 := Finset.mem_singleton.mp hb
      rw [one_mul]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨s, hc⟩)
    · obtain rfl : s = 0 := Fin.ext hs; obtain rfl : c = 1 := Finset.mem_singleton.mp hc
      rw [mul_one]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨r, hb⟩)
  enum_mem j hj := by
    have hj0 : j = 0 := by
      by_contra hne
      have hlt : targetStage t ht 0 < targetStage t ht j :=
        targetStage_strictMono t ht (Nat.pos_of_ne_zero hne)
      rw [targetStage_zero] at hlt; omega
    subst hj0; rw [enumK_zero]; exact iAlg_mem_span_of_layer1 (layer1Fin t) le_rfl rfl

private noncomputable def layerState2 (t : ℝ) (ht : Transcendental ℚ t) : LayerState t ht 2 where
  layers := layer2Fin t
  h0 := rfl
  h1 _ := rfl
  h2 _ := rfl
  ind := by
    refine linearIndependent_set_of_eq_range (initialFive_linearIndependent t ht)
      id Function.injective_id ?_
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Function.comp_id, Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · fin_cases i
      · obtain rfl := Finset.mem_singleton.mp hi; exact ⟨0, rfl⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨1, rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hi'; exact ⟨2, rfl⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨3, rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hi'; exact ⟨4, rfl⟩
    · fin_cases i <;> rw [← hi] <;>
        [exact ⟨0, by simp [layer2Fin]⟩; exact ⟨1, by simp [layer2Fin]⟩;
          exact ⟨1, by simp [layer2Fin]⟩; exact ⟨2, by simp [layer2Fin]⟩;
          exact ⟨2, by simp [layer2Fin]⟩]
  res_eq r b hb := by
    fin_cases r
    · exact (res_eq_initial t ht).1 b hb
    · exact (res_eq_initial t ht).2.1 b hb
    · exact (res_eq_initial t ht).2.2 b hb
  deg_eq r b hb := by
    fin_cases r <;> [obtain ⟨h, hres⟩ := (res_eq_initial t ht).1 b hb;
      obtain ⟨h, hres⟩ := (res_eq_initial t ht).2.1 b hb;
      obtain ⟨h, hres⟩ := (res_eq_initial t ht).2.2 b hb] <;>
    exact degMap_of_resLinearMap_eq_one t ht h hres
  mul_mem r s hrs b hb c hc := by
    let B₂ : Set (algSubfield t) := ⋃ k : Fin 3, (layer2Fin t k : Set (algSubfield t))
    have h1B : (1 : algSubfield t) ∈ ratCone B₂ :=
      subset_ratCone (Set.mem_iUnion.mpr ⟨0, by simp [layer2Fin]⟩)
    have huB : uK t ∈ ratCone B₂ := subset_ratCone (Set.mem_iUnion.mpr ⟨2, by simp [layer2Fin]⟩)
    have hvB : vK t ∈ ratCone B₂ := subset_ratCone (Set.mem_iUnion.mpr ⟨2, by simp [layer2Fin]⟩)
    have hcomb : ∀ p q : ℚ, 0 ≤ p → 0 ≤ q → 1 + p • uK t + q • vK t ∈ ratCone B₂ :=
      fun p q hp hq ↦ add_mem_ratCone _ (add_mem_ratCone _ h1B (smul_mem_ratCone _ hp huB))
        (smul_mem_ratCone _ hq hvB)
    fin_cases r <;> fin_cases s
    · obtain rfl := Finset.mem_singleton.mp hb; obtain rfl := Finset.mem_singleton.mp hc
      simpa using h1B
    · obtain rfl := Finset.mem_singleton.mp hb
      rw [one_mul]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨1, hc⟩)
    · obtain rfl := Finset.mem_singleton.mp hb
      rw [one_mul]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨2, hc⟩)
    · obtain rfl := Finset.mem_singleton.mp hc
      rw [mul_one]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨1, hb⟩)
    · change b ∈ ({tAlg t, tAlg t - iAlg t} : Finset (algSubfield t)) at hb
      change c ∈ ({tAlg t, tAlg t - iAlg t} : Finset (algSubfield t)) at hc
      rw [Finset.mem_insert, Finset.mem_singleton] at hb hc
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · rw [← sq, tAlg_sq_eq]; exact hcomb (2 / 3) (1 / 3) (by norm_num) (by norm_num)
      · rw [tAlg_mul_tAlg_sub_iAlg_eq]; exact hcomb (1 / 3) (2 / 3) (by norm_num) (by norm_num)
      · rw [mul_comm, tAlg_mul_tAlg_sub_iAlg_eq]
        exact hcomb (1 / 3) (2 / 3) (by norm_num) (by norm_num)
      · rw [← sq, tAlg_sub_iAlg_sq_eq]; exact hvB
    · simp at hrs
    · obtain rfl := Finset.mem_singleton.mp hc
      rw [mul_one]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨2, hb⟩)
    · simp at hrs
    · simp at hrs
  enum_mem j hj := by
    have hj0 : j = 0 := by
      by_contra hne
      have h1 : 3 ≤ targetStage t ht 1 := three_le_targetStage_one t ht
      have hle : targetStage t ht 1 ≤ targetStage t ht j :=
        (targetStage_strictMono t ht).monotone (Nat.pos_of_ne_zero hne)
      omega
    subst hj0; rw [enumK_zero]; exact iAlg_mem_span_of_layer1 (layer2Fin t) (by omega) rfl

private noncomputable def layerStateSucc (t : ℝ) (ht : Transcendental ℚ t)
    (n : ℕ) (hn : 2 ≤ n) (st : LayerState t ht n) :
    LayerState t ht (n + 1) := by
  classical
  let B : Set (algSubfield t) := ⋃ r : Fin (n + 1), (st.layers r : Set (algSubfield t))
  let V : Submodule ℚ (algSubfield t) := Submodule.span ℚ B
  let prodFinset : Finset (algSubfield t) :=
    (Finset.univ ×ˢ (Finset.univ : Finset (Fin (n + 1)))).biUnion fun rs ↦
      if 1 ≤ rs.1.1 ∧ 1 ≤ rs.2.1 ∧ rs.1.1 + rs.2.1 = n + 1 then
        (st.layers rs.1 ×ˢ st.layers rs.2).image (fun bc ↦ bc.1 * bc.2)
      else ∅
  let enumFinset : Finset (algSubfield t) :=
    ((Finset.range (n + 2)).filter (fun j ↦ targetStage t ht j = n + 1)).image
      (fun j ↦ tAlg t ^ (n + 1) - enumK t j)
  let F : Finset (algSubfield t) := insert (tAlg t ^ (n + 1)) (prodFinset ∪ enumFinset)
  let W : Submodule ℚ (algSubfield t) := V ⊔ Submodule.span ℚ (F : Set (algSubfield t))
  have hV_res : ∀ v ∈ V, ∃ hv : v ∈ degSubspace t ht (n + 1),
      resLinearMap t ht (n + 1) ⟨v, hv⟩ = 0 := by
    intro v hv
    have hv_deg : v ∈ degSubspace t ht n := (Submodule.span_le.mpr fun b hb ↦ by
      rcases Set.mem_iUnion.mp hb with ⟨r, hr⟩
      change degMap t ht b ≤ (n : ℚ)
      rw [st.deg_eq r hr, WithBot.coe_le_coe]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.2)) hv
    have hlt : degMap t ht v < ((n + 1 : ℕ) : ℚ) :=
      lt_of_le_of_lt ((mem_degSubspace_iff t ht n v).mp hv_deg)
        (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
    exact ⟨(mem_degSubspace_iff t ht (n + 1) v).mpr hlt.le,
      (resLinearMap_eq_zero_iff t ht ⟨v, hlt.le⟩).mpr hlt⟩
  have hF_res : ∀ a ∈ F, ∃ ha : a ∈ degSubspace t ht (n + 1),
      resLinearMap t ht (n + 1) ⟨a, ha⟩ = 1 := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨tAlg_pow_mem_degSubspace t ht (n + 1), resLinearMap_tAlg_pow t ht (n + 1)⟩
    · rcases Finset.mem_union.mp ha' with ha_prod | ha_enum
      · rcases Finset.mem_biUnion.mp ha_prod with ⟨⟨r, s⟩, _, ha_rs⟩
        split_ifs at ha_rs with hrs
        · rcases Finset.mem_image.mp ha_rs with ⟨⟨b, c⟩, hbc, rfl⟩
          rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
          obtain ⟨hb_sub, hb_res⟩ := st.res_eq r hb
          obtain ⟨hc_sub, hc_res⟩ := st.res_eq s hc
          have hbc_sub : b * c ∈ degSubspace t ht (n + 1) :=
            hrs.2.2 ▸ mul_mem_degSubspace t ht hb_sub hc_sub
          refine ⟨hbc_sub, ?_⟩
          rw [resLinearMap_eq_of_deg_eq hrs.2.2 (mul_mem_degSubspace t ht hb_sub hc_sub) hbc_sub,
            resLinearMap_mul t ht ⟨b, hb_sub⟩ ⟨c, hc_sub⟩, hb_res, hc_res, mul_one]
        · exact False.elim (Finset.notMem_empty _ ha_rs)
      · rcases Finset.mem_image.mp ha_enum with ⟨j, hj, rfl⟩
        have hx_lt : degMap t ht (enumK t j) < ((n + 1 : ℕ) : ℚ) := by
          simpa [(Finset.mem_filter.mp hj).2] using degMap_enumK_lt_targetStage t ht j
        have hx_sub : enumK t j ∈ degSubspace t ht (n + 1) :=
          (mem_degSubspace_iff t ht (n + 1) _).mpr hx_lt.le
        have hsub : tAlg t ^ (n + 1) - enumK t j ∈ degSubspace t ht (n + 1) :=
          Submodule.sub_mem _ (tAlg_pow_mem_degSubspace t ht (n + 1)) hx_sub
        refine ⟨hsub, ?_⟩
        rw [show (⟨tAlg t ^ (n + 1) - enumK t j, hsub⟩ : degSubspace t ht (n + 1)) =
          ⟨tAlg t ^ (n + 1), tAlg_pow_mem_degSubspace t ht (n + 1)⟩ - ⟨enumK t j, hx_sub⟩ from rfl,
          map_sub, resLinearMap_tAlg_pow t ht (n + 1),
          (resLinearMap_eq_zero_iff t ht ⟨enumK t j, hx_sub⟩).mpr hx_lt, sub_zero]
  let M : Submodule ℚ (algSubfield t) :=
    { carrier := {x | ∃ hx : x ∈ degSubspace t ht (n + 1),
        ∃ q : ℚ, algebraMap ℚ (resField t ht) q = resLinearMap t ht (n + 1) ⟨x, hx⟩}
      zero_mem' := ⟨zero_mem _, 0, by rw [map_zero]; exact (map_zero _).symm⟩
      add_mem' := fun {x y} ⟨hx, qx, hqx⟩ ⟨hy, qy, hqy⟩ ↦
        ⟨add_mem hx hy, qx + qy, by rw [map_add, hqx, hqy, ← map_add]; rfl⟩
      smul_mem' := fun r {x} ⟨hx, qx, hqx⟩ ↦ ⟨Submodule.smul_mem _ r hx, r * qx, by
        rw [map_mul, hqx, ← Algebra.smul_def, ← map_smul]; rfl⟩ }
  have hWM : W ≤ M := sup_le
    (fun v hv ↦ let ⟨hv_sub, hv_res⟩ := hV_res v hv; ⟨hv_sub, 0, by simp [hv_res]⟩)
    (Submodule.span_le.mpr fun a ha ↦
      let ⟨ha_sub, ha_res⟩ := hF_res a ha; ⟨ha_sub, 1, by simp [ha_res]⟩)
  have hW_deg : ∀ w ∈ W, w ∈ degSubspace t ht (n + 1) := fun w hw ↦ (hWM hw).1
  have hW_range : ∀ w : W, ∃ q : ℚ,
      algebraMap ℚ (resField t ht) q = resLinearMap t ht (n + 1) ⟨w.1, hW_deg w.1 w.2⟩ :=
    fun w ↦ (hWM w.2).2
  let lam : W →ₗ[ℚ] ℚ :=
    { toFun := fun w ↦ Classical.choose (hW_range w)
      map_add' := fun x y ↦ algebraMap_rat_resField_injective t ht (by
        rw [map_add, Classical.choose_spec (hW_range x), Classical.choose_spec (hW_range y),
          Classical.choose_spec (hW_range (x + y)), ← map_add]; rfl)
      map_smul' := fun r x ↦ algebraMap_rat_resField_injective t ht (by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, Classical.choose_spec (hW_range x),
          Classical.choose_spec (hW_range (r • x)), ← Algebra.smul_def, ← map_smul]; rfl) }
  have hlamV : ∀ v : V, lam ⟨v.1, Submodule.mem_sup_left v.2⟩ = 0 := fun v ↦
    algebraMap_rat_resField_injective t ht (by
      simpa [lam] using (Classical.choose_spec (hW_range ⟨v.1, Submodule.mem_sup_left v.2⟩)).trans
        (hV_res v.1 v.2).2)
  have hlamF : ∀ (a : algSubfield t) (ha : a ∈ F),
      lam ⟨a, Submodule.mem_sup_right (Submodule.subset_span ha)⟩ = 1 := fun a ha ↦
    algebraMap_rat_resField_injective t ht (by
      simpa [lam] using (Classical.choose_spec
        (hW_range ⟨a, Submodule.mem_sup_right (Submodule.subset_span ha)⟩)).trans (hF_res a ha).2)
  have hex := exists_finite_positive_basis_extension V B Submodule.subset_span st.ind le_rfl
    F (Finset.insert_nonempty _ _) W rfl lam hlamV hlamF
  let B' : Finset (algSubfield t) := Classical.choose hex
  have hB'W : (B' : Set (algSubfield t)) ⊆ (W : Set (algSubfield t)) :=
    (Classical.choose_spec hex).choose
  have hB'_rest := (Classical.choose_spec hex).choose_spec
  let layers' : Fin (n + 2) → Finset (algSubfield t) := fun r ↦
    if h : r.1 < n + 1 then st.layers ⟨r.1, h⟩ else B'
  have h_union : (⋃ r : Fin (n + 2), (layers' r : Set (algSubfield t))) =
      B ∪ (B' : Set (algSubfield t)) := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_union, B, layers']
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ ?_⟩
    · split_ifs at hr with h
      · exact Or.inl ⟨⟨r.1, h⟩, hr⟩
      · exact Or.inr hr
    · rcases h with ⟨r, hr⟩ | hx
      · exact ⟨⟨r.1, Nat.lt_succ_of_lt r.2⟩, by rw [dite_eq_left r.2]; exact hr⟩
      · exact ⟨⟨n + 1, Nat.lt_succ_self _⟩, by rw [dite_eq_right (lt_irrefl _)]; exact hx⟩
  have hB'_res : ∀ b ∈ B', ∃ hb_sub : b ∈ degSubspace t ht (n + 1),
      resLinearMap t ht (n + 1) ⟨b, hb_sub⟩ = 1 := fun b hb ↦ ⟨hW_deg b (hB'W hb), by
    have h1 := hB'_rest.2.1 ⟨b, hb⟩
    have h2 := Classical.choose_spec (hW_range ⟨b, hB'W hb⟩)
    change algebraMap ℚ (resField t ht) (lam ⟨b, hB'W hb⟩) =
      resLinearMap t ht (n + 1) ⟨b, hW_deg b (hB'W hb)⟩ at h2
    rw [h1, map_one] at h2; exact h2.symm⟩
  refine
    { layers := layers'
      h0 := by dsimp only [layers']; rw [dite_eq_left (Nat.zero_lt_succ n)]; exact st.h0
      h1 := fun _ ↦ by
        dsimp only [layers']; rw [dite_eq_left (by omega : 1 < n + 1)]; exact st.h1 (by omega)
      h2 := fun _ ↦ by
        dsimp only [layers']; rw [dite_eq_left (by omega : 2 < n + 1)]; exact st.h2 hn
      ind := by rw [h_union]; exact hB'_rest.1.2.1
      deg_eq := fun r b hb ↦ by
        dsimp only [layers'] at hb; split_ifs at hb with hlt
        · exact st.deg_eq ⟨r.1, hlt⟩ hb
        · obtain ⟨hb_sub, hres⟩ := hB'_res b hb
          rw [show r.1 = n + 1 by omega]; exact degMap_of_resLinearMap_eq_one t ht hb_sub hres
      res_eq := fun r b hb ↦ by
        dsimp only [layers'] at hb; split_ifs at hb with hlt
        · exact st.res_eq ⟨r.1, hlt⟩ hb
        · rw [show r.1 = n + 1 by omega]; exact hB'_res b hb
      mul_mem := fun r s hrs b hb c hc ↦ by
        rw [h_union]; dsimp only [layers'] at hb hc
        by_cases hle : r.1 + s.1 ≤ n
        · rw [dite_eq_left (by omega : r.1 < n + 1)] at hb
          rw [dite_eq_left (by omega : s.1 < n + 1)] at hc
          exact ratCone_mono Set.subset_union_left
            (st.mul_mem ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ hle b hb c hc)
        · have heq : r.1 + s.1 = n + 1 := by omega
          rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
          · rw [dite_eq_left (by omega : r.1 < n + 1)] at hb
            rw [show (⟨r.1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ from Fin.ext hr0,
              st.h0, Finset.mem_singleton] at hb
            subst hb; rw [one_mul, ← h_union]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨s, hc⟩)
          · rcases Nat.eq_zero_or_pos s.1 with hs0 | hs_pos
            · rw [dite_eq_left (by omega : s.1 < n + 1)] at hc
              rw [show (⟨s.1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ from Fin.ext hs0,
                st.h0, Finset.mem_singleton] at hc
              subst hc; rw [mul_one, ← h_union]; exact subset_ratCone (Set.mem_iUnion.mpr ⟨r, hb⟩)
            · rw [dite_eq_left (by omega : r.1 < n + 1)] at hb
              rw [dite_eq_left (by omega : s.1 < n + 1)] at hc
              refine hB'_rest.2.2.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨(⟨r.1, by omega⟩, ⟨s.1, by omega⟩), Finset.mem_univ _,
                  by rw [ite_eq_left ⟨hr_pos, hs_pos, heq⟩]
                     exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_product.mpr ⟨hb, hc⟩, rfl⟩⟩)))
      enum_mem := fun j hj ↦ by
        rw [h_union]
        by_cases hj_le : targetStage t ht j ≤ n
        · exact Submodule.span_mono Set.subset_union_left (st.enum_mem j hj_le)
        · have hj_eq : targetStage t ht j = n + 1 := by omega
          have hid : j ≤ n + 1 := hj_eq ▸ (targetStage_strictMono t ht).id_le j
          have hj_range : j ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
          rw [show enumK t j = tAlg t ^ (n + 1) - (tAlg t ^ (n + 1) - enumK t j) by ring]
          exact Submodule.sub_mem _
            (ratCone_subset_span _ (hB'_rest.2.2.1 (Finset.mem_insert_self _ _)))
            (ratCone_subset_span _ (hB'_rest.2.2.1 (Finset.mem_insert_of_mem (Finset.mem_union_right
              _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj_range, hj_eq⟩)))))) }

private noncomputable def layerRec (t : ℝ) (ht : Transcendental ℚ t) :
    ∀ n : ℕ, LayerState t ht n
  | 0 => layerState0 t ht
  | 1 => layerState1 t ht
  | 2 => layerState2 t ht
  | k + 3 => layerStateSucc t ht (k + 2) (by omega) (layerRec t ht (k + 2))

/-- Explicit sequence of finite layers `B_n ⊆ algSubfield t` constructed in Theorem 5.1. -/
noncomputable def posBasisLayer (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    Finset (algSubfield t) :=
  (layerRec t ht n).layers ⟨n, Nat.lt_succ_self n⟩

/-- The union `B = ⋃ n : ℕ, B_n` forming a positive multiplicative `ℚ`-basis of `algSubfield t`. -/
noncomputable def posBasis (t : ℝ) (ht : Transcendental ℚ t) : Set (algSubfield t) :=
  ⋃ n : ℕ, (posBasisLayer t ht n : Set (algSubfield t))

@[simp]
theorem posBasisLayer_zero (t : ℝ) (ht : Transcendental ℚ t) : posBasisLayer t ht 0 = {1} := by
  rw [posBasisLayer]; rfl

@[simp]
theorem posBasisLayer_one (t : ℝ) (ht : Transcendental ℚ t) :
    posBasisLayer t ht 1 = {tAlg t, tAlg t - iAlg t} := by rw [posBasisLayer]; rfl

@[simp]
theorem posBasisLayer_two (t : ℝ) (ht : Transcendental ℚ t) :
    posBasisLayer t ht 2 = {tAlg t ^ 2 + iAlg t * tAlg t - 1, (tAlg t - iAlg t) ^ 2} := by
  rw [posBasisLayer]; rfl

theorem posBasisLayer_two_eq (t : ℝ) (ht : Transcendental ℚ t) :
    posBasisLayer t ht 2 = {uK t, vK t} := by rw [posBasisLayer]; rfl

private theorem layerRec_layers_eq (t : ℝ) (ht : Transcendental ℚ t) :
    ∀ (n : ℕ) (r : Fin (n + 1)), (layerRec t ht n).layers r = posBasisLayer t ht r.1
  | 0, r => by fin_cases r; rfl
  | 1, r => by fin_cases r <;> rfl
  | 2, r => by fin_cases r <;> rfl
  | k + 3, r => by
    by_cases hr : r.1 = k + 3
    · obtain rfl : r = ⟨k + 3, Nat.lt_succ_self (k + 3)⟩ := Fin.ext hr; rfl
    · have hlt : r.1 < k + 3 := by omega
      have hstep : (layerRec t ht (k + 3)).layers r =
          (layerRec t ht (k + 2)).layers ⟨r.1, hlt⟩ := by
        dsimp only [layerRec, layerStateSucc]; exact dite_eq_left hlt
      rw [hstep]; exact layerRec_layers_eq t ht (k + 2) ⟨r.1, hlt⟩

attribute [irreducible] layerRec

theorem posBasisLayer_subset_posBasis (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    (posBasisLayer t ht n : Set (algSubfield t)) ⊆ posBasis t ht :=
  Set.subset_iUnion (fun k ↦ (posBasisLayer t ht k : Set (algSubfield t))) n

theorem one_mem_posBasis (t : ℝ) (ht : Transcendental ℚ t) : (1 : algSubfield t) ∈ posBasis t ht :=
  posBasisLayer_subset_posBasis t ht 0 (by simp)

theorem tAlg_mem_posBasis (t : ℝ) (ht : Transcendental ℚ t) : tAlg t ∈ posBasis t ht :=
  posBasisLayer_subset_posBasis t ht 1 (by simp)

theorem tAlg_sub_iAlg_mem_posBasis (t : ℝ) (ht : Transcendental ℚ t) :
    tAlg t - iAlg t ∈ posBasis t ht :=
  posBasisLayer_subset_posBasis t ht 1 (by simp)

theorem uK_mem_posBasis (t : ℝ) (ht : Transcendental ℚ t) : uK t ∈ posBasis t ht :=
  posBasisLayer_subset_posBasis t ht 2 (by rw [posBasisLayer_two_eq]; simp)

theorem vK_mem_posBasis (t : ℝ) (ht : Transcendental ℚ t) : vK t ∈ posBasis t ht :=
  posBasisLayer_subset_posBasis t ht 2 (by rw [posBasisLayer_two_eq]; simp)

/-- **Theorem 5.1 (degree property)**: every element of `posBasisLayer t ht n` has `degMap`
equal to `n`. -/
theorem degMap_posBasisLayer (t : ℝ) (ht : Transcendental ℚ t) :
    ∀ {n : ℕ} {b : algSubfield t}, b ∈ posBasisLayer t ht n → degMap t ht b = (n : ℚ) :=
  fun {n} {_} hb ↦ (layerRec t ht n).deg_eq ⟨n, Nat.lt_succ_self n⟩ hb

/-- **Theorem 5.1 (residue normalization)**: every element `b ∈ posBasisLayer t ht n` lies in
`degSubspace t ht n` and satisfies `resLinearMap t ht n ⟨b, h⟩ = 1`. -/
theorem resLinearMap_posBasisLayer (t : ℝ) (ht : Transcendental ℚ t) :
    ∀ {n : ℕ} {b : algSubfield t}, b ∈ posBasisLayer t ht n →
      ∃ h : b ∈ degSubspace t ht n, resLinearMap t ht n ⟨b, h⟩ = 1 :=
  fun {n} {_} hb ↦ (layerRec t ht n).res_eq ⟨n, Nat.lt_succ_self n⟩ hb

attribute [irreducible] posBasisLayer

/-- Distinct layers `posBasisLayer t ht r` and `posBasisLayer t ht s` are disjoint. -/
theorem posBasisLayer_disjoint (t : ℝ) (ht : Transcendental ℚ t) :
    ∀ {r s : ℕ}, r ≠ s → Disjoint (posBasisLayer t ht r) (posBasisLayer t ht s) := by
  intro r s hrs; rw [Finset.disjoint_left]; intro x hxr hxs
  have hr : degMap t ht x = (r : ℚ) := degMap_posBasisLayer t ht hxr
  have hs : degMap t ht x = (s : ℚ) := degMap_posBasisLayer t ht hxs
  exact hrs (Nat.cast_injective (WithBot.coe_injective (hr.symm.trans hs)))

end BasisConstruction

section LayerUnionsAndConeOrder

/-- Finite union `B_{\le n} = ⋃ r ≤ n, B_r` of the first `n + 1` layers. -/
noncomputable def posLayerUnion (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    Set (algSubfield t) :=
  ⋃ r ≤ n, (posBasisLayer t ht r : Set (algSubfield t))

/-- Finite-stage subspace `V_n = span_ℚ(B_{\le n})`. -/
@[expose] noncomputable def posSubspace (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    Submodule ℚ (algSubfield t) :=
  Submodule.span ℚ (posLayerUnion t ht n)

private theorem posLayerUnion_eq_layerRec_union (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    posLayerUnion t ht n =
      ⋃ r : Fin (n + 1), ((layerRec t ht n).layers r : Set (algSubfield t)) := by
  ext x; simp only [posLayerUnion, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  constructor
  · rintro ⟨r, hrn, hxr⟩
    refine ⟨⟨r, Nat.lt_succ_of_le hrn⟩, ?_⟩; rw [layerRec_layers_eq]; exact hxr
  · rintro ⟨r, hxr⟩
    rw [layerRec_layers_eq] at hxr; exact ⟨r.1, Nat.lt_succ_iff.mp r.2, hxr⟩

theorem posLayerUnion_subset_posBasis (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    posLayerUnion t ht n ⊆ posBasis t ht := by
  intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨r, _, hxr⟩
  exact posBasisLayer_subset_posBasis t ht r hxr

theorem posLayerUnion_linearIndependent (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    LinearIndependent ℚ ((↑) : posLayerUnion t ht n → algSubfield t) := by
  have h := (layerRec t ht n).ind; rwa [← posLayerUnion_eq_layerRec_union t ht n] at h

/-- **Theorem 5.1 (linear independence)**: `posBasis t ht` is `ℚ`-linearly independent. -/
theorem posBasis_linearIndependent (t : ℝ) (ht : Transcendental ℚ t) :
    LinearIndependent ℚ ((↑) : posBasis t ht → algSubfield t) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg b hb
  let layerIdx : posBasis t ht → ℕ := fun x ↦ Classical.choose (Set.mem_iUnion.mp x.2)
  let N : ℕ := s.sup layerIdx
  let toN : {x : posBasis t ht // x ∈ s} → posLayerUnion t ht N := fun x ↦
    ⟨x.1.1, Set.mem_iUnion₂.mpr
      ⟨layerIdx x.1, Finset.le_sup x.2, Classical.choose_spec (Set.mem_iUnion.mp x.1.2)⟩⟩
  have htoN_inj : Function.Injective toN := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy; exact Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
  let sN : Finset (posLayerUnion t ht N) := s.attach.image toN
  let gN : posLayerUnion t ht N → ℚ := fun x ↦
    if hx : (x : algSubfield t) ∈ posBasis t ht then g ⟨x.1, hx⟩ else 0
  have hsumN : ∑ x ∈ sN, gN x • (x : algSubfield t) = 0 := by
    rw [Finset.sum_image (fun x _ y _ h ↦ htoN_inj h)]
    have hcongr : ∑ x ∈ s.attach, gN (toN x) • ((toN x : posLayerUnion t ht N) : algSubfield t) =
        ∑ x ∈ s.attach, g x.1 • (x.1 : algSubfield t) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [gN]; rw [dite_eq_left x.1.2]
    rw [hcongr, Finset.sum_attach s (fun x ↦ g x • (x : algSubfield t))]; exact hg
  have hzero := (linearIndependent_iff'.mp (posLayerUnion_linearIndependent t ht N)) sN gN hsumN
  have hgb := hzero (toN ⟨b, hb⟩) (Finset.mem_image_of_mem toN (Finset.mem_attach s ⟨b, hb⟩))
  dsimp only [gN] at hgb; rwa [dite_eq_left b.2] at hgb

/-- **Theorem 5.1 (spanning)**: `posBasis t ht` spans `algSubfield t` over `ℚ`. -/
theorem posBasis_span (t : ℝ) (ht : Transcendental ℚ t) :
    ⊤ ≤ Submodule.span ℚ (posBasis t ht) := by
  intro x _; obtain ⟨j, rfl⟩ := enumK_surjective t x; set n := targetStage t ht j
  have hx := (layerRec t ht n).enum_mem j le_rfl
  rw [← posLayerUnion_eq_layerRec_union t ht n] at hx
  exact Submodule.span_mono (posLayerUnion_subset_posBasis t ht n) hx

/-- **Theorem 5.1 (multiplicative closure)**: pairwise products of elements of `posBasis t ht`
belong to `ratCone (posBasis t ht)`. -/
theorem mul_mem_ratCone_posBasis (t : ℝ) (ht : Transcendental ℚ t) :
    ∀ {b c : algSubfield t},
      b ∈ posBasis t ht → c ∈ posBasis t ht → b * c ∈ ratCone (posBasis t ht) := by
  intro b c hb hc
  rcases Set.mem_iUnion.mp hb with ⟨r, hbr⟩
  rcases Set.mem_iUnion.mp hc with ⟨s, hcs⟩
  set n := r + s
  have hbr' : b ∈ (layerRec t ht n).layers ⟨r, by omega⟩ := by rw [layerRec_layers_eq]; exact hbr
  have hcs' : c ∈ (layerRec t ht n).layers ⟨s, by omega⟩ := by rw [layerRec_layers_eq]; exact hcs
  have hmul := (layerRec t ht n).mul_mem ⟨r, by omega⟩ ⟨s, by omega⟩ le_rfl b hbr' c hcs'
  rw [← posLayerUnion_eq_layerRec_union t ht n] at hmul
  exact ratCone_mono (posLayerUnion_subset_posBasis t ht n) hmul

/-- **Theorem 5.1**: Existence of a layered positive multiplicative `ℚ`-basis of `algSubfield t`.
-/
theorem exists_positive_multiplicative_basis (t : ℝ) (ht : Transcendental ℚ t) :
    ∃ B : ℕ → Finset (algSubfield t),
      B 0 = {1} ∧
      B 1 = {tAlg t, tAlg t - iAlg t} ∧
      LinearIndependent ℚ
        ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t) ∧
      ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t))) ∧
      (∀ (n : ℕ) {b : algSubfield t}, b ∈ B n →
        degMap t ht b = (n : ℚ) ∧
        ∃ h : b ∈ degSubspace t ht n, resLinearMap t ht n ⟨b, h⟩ = 1) ∧
      (∀ b ∈ ⋃ n : ℕ, (B n : Set (algSubfield t)),
        ∀ c ∈ ⋃ n : ℕ, (B n : Set (algSubfield t)),
          b * c ∈ ratCone (⋃ n : ℕ, (B n : Set (algSubfield t)))) :=
  ⟨posBasisLayer t ht, posBasisLayer_zero t ht, posBasisLayer_one t ht,
    posBasis_linearIndependent t ht, posBasis_span t ht,
    fun _ _ hb ↦ ⟨degMap_posBasisLayer t ht hb, resLinearMap_posBasisLayer t ht hb⟩,
    fun _ hb _ hc ↦ mul_mem_ratCone_posBasis t ht hb hc⟩

/-- The positive cone `P_K = Cone_ℚ(B)` on `algSubfield t`. -/
noncomputable def posConeK (t : ℝ) (ht : Transcendental ℚ t) : Set (algSubfield t) :=
  ratCone (posBasis t ht)

/-- The partial order on `algSubfield t` induced by `posConeK t ht`. -/
@[expose, instance_reducible]
noncomputable def partialOrderK (t : ℝ) (ht : Transcendental ℚ t) :
    PartialOrder (algSubfield t) :=
  basisPartialOrder (posBasis_linearIndependent t ht)

/-- The coordinate lattice structure on `algSubfield t` induced by `posBasis t ht`. -/
@[expose, instance_reducible]
noncomputable def latticeK (t : ℝ) (ht : Transcendental ℚ t) : Lattice (algSubfield t) :=
  basisLattice (posBasis_linearIndependent t ht) (posBasis_span t ht)

/-- Finitely supported `posBasis t ht`-coordinate function on `algSubfield t`. -/
@[expose] noncomputable def coordK (t : ℝ) (ht : Transcendental ℚ t) (x : algSubfield t) :
    posBasis t ht →₀ ℚ :=
  basisCoord (posBasis_linearIndependent t ht) ⟨x, posBasis_span t ht trivial⟩

theorem coordK_apply (t : ℝ) (ht : Transcendental ℚ t) (x : algSubfield t) (b : posBasis t ht) :
    coordK t ht x b =
      basisCoord (posBasis_linearIndependent t ht) ⟨x, posBasis_span t ht trivial⟩ b :=
  rfl

@[simp]
theorem coordK_zero (t : ℝ) (ht : Transcendental ℚ t) : coordK t ht 0 = 0 :=
  map_zero (basisCoord (posBasis_linearIndependent t ht))

theorem coordK_add (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) :
    coordK t ht (x + y) = coordK t ht x + coordK t ht y :=
  (basisCoord (posBasis_linearIndependent t ht)).map_add'
    ⟨x, posBasis_span t ht trivial⟩ ⟨y, posBasis_span t ht trivial⟩

@[simp]
theorem coordK_neg (t : ℝ) (ht : Transcendental ℚ t) (x : algSubfield t) :
    coordK t ht (-x) = -coordK t ht x :=
  map_neg (basisCoord (posBasis_linearIndependent t ht)) ⟨x, posBasis_span t ht trivial⟩

theorem coordK_sub (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) :
    coordK t ht (x - y) = coordK t ht x - coordK t ht y := by
  rw [sub_eq_add_neg, coordK_add, coordK_neg, sub_eq_add_neg]

theorem coordK_smul (t : ℝ) (ht : Transcendental ℚ t) (q : ℚ) (x : algSubfield t) :
    coordK t ht (q • x) = q • coordK t ht x :=
  (basisCoord (posBasis_linearIndependent t ht)).map_smul' q ⟨x, posBasis_span t ht trivial⟩

@[simp]
theorem coordK_self (t : ℝ) (ht : Transcendental ℚ t) (b : posBasis t ht) :
    coordK t ht b.1 b = 1 :=
  basisCoord_self (posBasis_linearIndependent t ht) b (posBasis_span t ht trivial)

@[simp]
theorem coordK_ne (t : ℝ) (ht : Transcendental ℚ t) {b₁ b₂ : posBasis t ht} (hne : b₁ ≠ b₂) :
    coordK t ht b₁.1 b₂ = 0 :=
  basisCoord_ne (posBasis_linearIndependent t ht) hne (posBasis_span t ht trivial)

theorem mem_posConeK_iff_coordK_nonneg (t : ℝ) (ht : Transcendental ℚ t) (x : algSubfield t) :
    x ∈ posConeK t ht ↔ ∀ b : posBasis t ht, 0 ≤ coordK t ht x b :=
  mem_ratCone_iff_coord_nonneg (posBasis_linearIndependent t ht) ⟨x, posBasis_span t ht trivial⟩

theorem eq_of_coordK_eq (t : ℝ) (ht : Transcendental ℚ t) {x y : algSubfield t}
    (h : ∀ b : posBasis t ht, coordK t ht x b = coordK t ht y b) : x = y := by
  let e := LinearEquiv.ofEq
    (Submodule.span ℚ (Set.range ((↑) : posBasis t ht → algSubfield t)))
    (Submodule.span ℚ (posBasis t ht)) (by rw [Subtype.range_coe])
  exact Subtype.mk.inj (e.symm.injective
    ((Basis.span (posBasis_linearIndependent t ht)).repr.injective (by ext b; exact h b)))

private theorem sum_basisCoord_eq {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) (x : Submodule.span ℚ B) :
    ∑ b ∈ (basisCoord hB x).support, basisCoord hB x b • (b : V) = x := by
  let e := LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V)))
    (Submodule.span ℚ B) (by rw [Subtype.range_coe])
  have hrepr := congr_arg Subtype.val ((Basis.span hB).linearCombination_repr (e.symm x))
  rw [Finsupp.linearCombination_apply] at hrepr
  simpa [basisCoord_def, e, Finsupp.sum, Basis.span_apply] using hrepr

theorem sum_coordK_eq (t : ℝ) (ht : Transcendental ℚ t) (x : algSubfield t) :
    ∑ b ∈ (coordK t ht x).support, coordK t ht x b • (b : algSubfield t) = x :=
  sum_basisCoord_eq (posBasis_linearIndependent t ht) ⟨x, posBasis_span t ht trivial⟩

private theorem posSubspace_expansion_exists (t : ℝ) (ht : Transcendental ℚ t) {n : ℕ}
    {v : algSubfield t} (hv : v ∈ posSubspace t ht n) :
    ∃ (s : Finset (posBasis t ht)) (q : posBasis t ht → ℚ),
      (∀ x ∈ s, (x : algSubfield t) ∈ posLayerUnion t ht n) ∧
      (∀ b : posLayerUnion t ht n,
        (if ⟨b.1, posLayerUnion_subset_posBasis t ht n b.2⟩ ∈ s then
          q ⟨b.1, posLayerUnion_subset_posBasis t ht n b.2⟩ else 0) =
          basisCoord (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩ b) ∧
      (⟨v, posBasis_span t ht trivial⟩ : Submodule.span ℚ (posBasis t ht)) =
        ⟨∑ x ∈ s, q x • (x : algSubfield t),
          Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span x.2)⟩ := by
  classical
  let cN := basisCoord (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩
  have hv_sum : v = ∑ x ∈ cN.support, cN x • (x : algSubfield t) :=
    (sum_basisCoord_eq (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩).symm
  let inc : posLayerUnion t ht n ↪ posBasis t ht :=
    ⟨Set.inclusion (posLayerUnion_subset_posBasis t ht n),
      Set.inclusion_injective (posLayerUnion_subset_posBasis t ht n)⟩
  let q : posBasis t ht → ℚ := fun x ↦
    if hx : (x : algSubfield t) ∈ posLayerUnion t ht n then cN ⟨x.1, hx⟩ else 0
  refine ⟨cN.support.map inc, q, fun x hx ↦ ?_, fun b ↦ ?_, Subtype.ext ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  · change (if inc b ∈ cN.support.map inc then q (inc b) else 0) = cN b
    by_cases hb : b ∈ cN.support
    · rw [ite_eq_left (Finset.mem_map_of_mem inc hb)]
      change (if hx : (b : algSubfield t) ∈ posLayerUnion t ht n then cN ⟨b.1, hx⟩ else 0) = cN b
      rw [dite_eq_left b.2]
    · have hb' : inc b ∉ cN.support.map inc := fun hmem ↦ by
        rcases Finset.mem_map.mp hmem with ⟨y, hy, hyb⟩; exact hb (inc.injective hyb ▸ hy)
      rw [ite_eq_right hb']; exact (Finsupp.notMem_support_iff.mp hb).symm
  · dsimp only; rw [hv_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change cN x • (x : algSubfield t) =
      (if hx : (x : algSubfield t) ∈ posLayerUnion t ht n then cN ⟨x.1, hx⟩ else 0) •
        (x : algSubfield t)
    rw [dite_eq_left x.2]

/-- **Corollary 5.2 (coordinate agreement on `posSubspace`)**: for `v ∈ posSubspace t ht n`, its
`posBasis t ht`-coordinates on `posLayerUnion t ht n` agree with its `posLayerUnion t ht n`
basis coordinates. -/
theorem coordK_eq_basisCoord_posLayerUnion (t : ℝ) (ht : Transcendental ℚ t) {n : ℕ}
    {v : algSubfield t} (hv : v ∈ posSubspace t ht n) (b : posLayerUnion t ht n) :
    coordK t ht v ⟨b.1, posLayerUnion_subset_posBasis t ht n b.2⟩ =
      basisCoord (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩ b := by
  classical
  obtain ⟨s, q, _, hcoord, hsub⟩ := posSubspace_expansion_exists t ht hv
  rw [coordK_apply, hsub, basisCoord_sum (posBasis_linearIndependent t ht) s q]; exact hcoord b

/-- **Corollary 5.2 (vanishing of exterior coordinates)**: for `v ∈ posSubspace t ht n` and
`b ∉ posLayerUnion t ht n`, `coordK t ht v b = 0`. -/
theorem coordK_eq_zero_of_notMem_posLayerUnion (t : ℝ) (ht : Transcendental ℚ t) {n : ℕ}
    {v : algSubfield t} (hv : v ∈ posSubspace t ht n) {b : posBasis t ht}
    (hb : (b : algSubfield t) ∉ posLayerUnion t ht n) :
    coordK t ht v b = 0 := by
  obtain ⟨s, q, hs_sub, _, hsub⟩ := posSubspace_expansion_exists t ht hv
  rw [coordK_apply, hsub]
  exact basisCoord_eq_zero_of_notMem (posBasis_linearIndependent t ht) q (fun h ↦ hb (hs_sub b h))

/-- **Corollary 5.2 (expansion coincidence)**: for `v ∈ posSubspace t ht n`, its `posBasis t ht`
expansion coincides with its `posLayerUnion t ht n` expansion. -/
theorem sum_coordK_eq_sum_posLayerUnion (t : ℝ) (ht : Transcendental ℚ t) {n : ℕ}
    {v : algSubfield t} (hv : v ∈ posSubspace t ht n) :
    ∑ b ∈ (coordK t ht v).support, coordK t ht v b • (b : algSubfield t) =
      ∑ b ∈ (basisCoord (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩).support,
        basisCoord (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩ b •
          (b : algSubfield t) :=
  (sum_coordK_eq t ht v).trans
    (sum_basisCoord_eq (posLayerUnion_linearIndependent t ht n) ⟨v, hv⟩).symm

/-- **Corollary 5.2 (cone contraction)**: `ratCone (posBasis t ht) ∩ posSubspace t ht n =
ratCone (posLayerUnion t ht n)`. -/
theorem ratCone_posBasis_inter_posSubspace (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    ratCone (posBasis t ht) ∩ (posSubspace t ht n : Set (algSubfield t)) =
      ratCone (posLayerUnion t ht n) := by
  apply Set.Subset.antisymm
  · rintro v ⟨hv_cone, hv_sub⟩
    rw [mem_ratCone_iff_coord_nonneg (posLayerUnion_linearIndependent t ht n) ⟨v, hv_sub⟩]
    intro b; rw [← coordK_eq_basisCoord_posLayerUnion t ht hv_sub b]
    exact (mem_posConeK_iff_coordK_nonneg t ht v).mp hv_cone
      ⟨b.1, posLayerUnion_subset_posBasis t ht n b.2⟩
  · exact Set.subset_inter (ratCone_mono (posLayerUnion_subset_posBasis t ht n))
      (ratCone_subset_span (posLayerUnion t ht n))

end LayerUnionsAndConeOrder

section CoordinateLatticeOrder

/-- General Proposition 6.1 (ring compatibility) for any layered basis
`B : ℕ → Finset (algSubfield t)` satisfying Theorem 5.1. -/
theorem layerBasis_isOrderedRing (t : ℝ) (B : ℕ → Finset (algSubfield t)) (hB0 : B 0 = {1})
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_mul : ∀ b ∈ ⋃ n : ℕ, (B n : Set (algSubfield t)),
      ∀ c ∈ ⋃ n : ℕ, (B n : Set (algSubfield t)),
        b * c ∈ ratCone (⋃ n : ℕ, (B n : Set (algSubfield t)))) :
    let _ := basisPartialOrder hB_ind; IsOrderedRing (algSubfield t) :=
  basisIsOrderedRing hB_ind
    (Set.subset_iUnion (fun n ↦ (B n : Set (algSubfield t))) 0 (by rw [hB0]; simp)) hB_mul

theorem layerBasis_le_iff_coord (t : ℝ) (B : ℕ → Finset (algSubfield t))
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_span : ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t)))) (x y : algSubfield t) :
    (let _ := basisPartialOrder hB_ind; x ≤ y) ↔
      ∀ b : ↥(⋃ n : ℕ, (B n : Set (algSubfield t))),
        basisCoord hB_ind ⟨x, hB_span trivial⟩ b ≤ basisCoord hB_ind ⟨y, hB_span trivial⟩ b :=
  basis_le_iff_coord hB_ind hB_span x y

theorem layerBasis_coord_sup (t : ℝ) (B : ℕ → Finset (algSubfield t))
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_span : ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t))))
    (x y : algSubfield t) (b : ↥(⋃ n : ℕ, (B n : Set (algSubfield t)))) :
    basisCoord hB_ind ⟨(let _ := basisLattice hB_ind hB_span; x ⊔ y), hB_span trivial⟩ b =
      max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b) (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) :=
  basisCoord_sup hB_ind hB_span x y b

theorem layerBasis_coord_inf (t : ℝ) (B : ℕ → Finset (algSubfield t))
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_span : ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t))))
    (x y : algSubfield t) (b : ↥(⋃ n : ℕ, (B n : Set (algSubfield t)))) :
    basisCoord hB_ind ⟨(let _ := basisLattice hB_ind hB_span; x ⊓ y), hB_span trivial⟩ b =
      min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b) (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) :=
  basisCoord_inf hB_ind hB_span x y b

theorem layerBasis_sup_eq_sum (t : ℝ) (B : ℕ → Finset (algSubfield t))
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_span : ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t)))) (x y : algSubfield t) :
    (let _ := basisLattice hB_ind hB_span; x ⊔ y) =
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊔
          basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : algSubfield t) :=
  basis_sup_eq_sum hB_ind hB_span x y

theorem layerBasis_inf_eq_sum (t : ℝ) (B : ℕ → Finset (algSubfield t))
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_span : ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t)))) (x y : algSubfield t) :
    (let _ := basisLattice hB_ind hB_span; x ⊓ y) =
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊓
          basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : algSubfield t) :=
  basis_inf_eq_sum hB_ind hB_span x y

theorem layerBasis_rat_le_iff (t : ℝ) (B : ℕ → Finset (algSubfield t)) (hB0 : B 0 = {1})
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (p q : ℚ) :
    (let _ := basisPartialOrder hB_ind; (p : algSubfield t) ≤ (q : algSubfield t)) ↔ p ≤ q :=
  rat_le_iff_of_one_mem hB_ind
    (Set.subset_iUnion (fun n ↦ (B n : Set (algSubfield t))) 0 (by rw [hB0]; simp)) p q

theorem layerBasis_zero_lt_one (t : ℝ) (B : ℕ → Finset (algSubfield t)) (hB0 : B 0 = {1})
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t)) :
    let _ := basisPartialOrder hB_ind; (0 : algSubfield t) < 1 :=
  zero_lt_one_of_one_mem hB_ind
    (Set.subset_iUnion (fun n ↦ (B n : Set (algSubfield t))) 0 (by rw [hB0]; simp))

/-- **Proposition 6.1 (general layered-basis statement)**: for any `B : ℕ → Finset (algSubfield t)`
with `1 ∈ ⋃ n, B n`, linear independence, spanning, and multiplicative cone closure, the induced
cone order is a compatible lattice order with coordinatewise joins and meets extending `ℚ`. -/
theorem coordinate_latticeOrder_of_layerBasis (t : ℝ) (B : ℕ → Finset (algSubfield t))
    (hB0 : B 0 = {1})
    (hB_ind : LinearIndependent ℚ ((↑) : (⋃ n : ℕ, (B n : Set (algSubfield t))) → algSubfield t))
    (hB_span : ⊤ ≤ Submodule.span ℚ (⋃ n : ℕ, (B n : Set (algSubfield t))))
    (hB_mul : ∀ b ∈ ⋃ n : ℕ, (B n : Set (algSubfield t)),
      ∀ c ∈ ⋃ n : ℕ, (B n : Set (algSubfield t)),
        b * c ∈ ratCone (⋃ n : ℕ, (B n : Set (algSubfield t)))) :
    (let _ := basisPartialOrder hB_ind; IsOrderedRing (algSubfield t)) ∧
      (∀ x y : algSubfield t, (let _ := basisPartialOrder hB_ind; x ≤ y) ↔
        ∀ b : ↥(⋃ n : ℕ, (B n : Set (algSubfield t))),
          basisCoord hB_ind ⟨x, hB_span trivial⟩ b ≤ basisCoord hB_ind ⟨y, hB_span trivial⟩ b) ∧
      (∀ x y : algSubfield t, (let _ := basisLattice hB_ind hB_span; x ⊔ y) =
        ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊔
            basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
          max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
            (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : algSubfield t)) ∧
      (∀ x y : algSubfield t, (let _ := basisLattice hB_ind hB_span; x ⊓ y) =
        ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊓
            basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
          min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
            (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : algSubfield t)) ∧
      (∀ p q : ℚ,
        (let _ := basisPartialOrder hB_ind; (p : algSubfield t) ≤ (q : algSubfield t)) ↔ p ≤ q) ∧
      (let _ := basisPartialOrder hB_ind; (0 : algSubfield t) < 1) :=
  ⟨layerBasis_isOrderedRing t B hB0 hB_ind hB_mul, layerBasis_le_iff_coord t B hB_ind hB_span,
    layerBasis_sup_eq_sum t B hB_ind hB_span, layerBasis_inf_eq_sum t B hB_ind hB_span,
    layerBasis_rat_le_iff t B hB0 hB_ind, layerBasis_zero_lt_one t B hB0 hB_ind⟩

/-- **Proposition 6.1 (ring order compatibility)**: `partialOrderK t ht` makes `algSubfield t`
an ordered ring. -/
theorem isOrderedRingK (t : ℝ) (ht : Transcendental ℚ t) :
    let _ := partialOrderK t ht; IsOrderedRing (algSubfield t) :=
  layerBasis_isOrderedRing t (posBasisLayer t ht) (posBasisLayer_zero t ht)
    (posBasis_linearIndependent t ht) (fun _ hb _ hc ↦ mul_mem_ratCone_posBasis t ht hb hc)

/-- **Proposition 6.1 (1)**: `x ≤ y` in `partialOrderK t ht` if and only if
`coordK t ht x b ≤ coordK t ht y b` for every `b : posBasis t ht`. -/
theorem le_K_iff_coord (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) :
    (let _ := partialOrderK t ht; x ≤ y) ↔
      ∀ b : posBasis t ht, coordK t ht x b ≤ coordK t ht y b :=
  basis_le_iff_coord (posBasis_linearIndependent t ht) (posBasis_span t ht) x y

/-- **Proposition 6.1 (2, coordinate form)**: coordinate formula for binary joins `x ⊔ y` in
`latticeK t ht`. -/
@[simp]
theorem coordK_sup (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) (b : posBasis t ht) :
    coordK t ht (let _ := latticeK t ht; x ⊔ y) b = max (coordK t ht x b) (coordK t ht y b) :=
  basisCoord_sup (posBasis_linearIndependent t ht) (posBasis_span t ht) x y b

/-- **Proposition 6.1 (3, coordinate form)**: coordinate formula for binary meets `x ⊓ y` in
`latticeK t ht`. -/
@[simp]
theorem coordK_inf (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) (b : posBasis t ht) :
    coordK t ht (let _ := latticeK t ht; x ⊓ y) b = min (coordK t ht x b) (coordK t ht y b) :=
  basisCoord_inf (posBasis_linearIndependent t ht) (posBasis_span t ht) x y b

/-- **Proposition 6.1 (2, sum form)**: basis expansion for `x ⊔ y` in `latticeK t ht`. -/
theorem sup_K_eq_sum (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) :
    (let _ := latticeK t ht; x ⊔ y) =
      ∑ b ∈ (coordK t ht x ⊔ coordK t ht y).support,
        max (coordK t ht x b) (coordK t ht y b) • (b : algSubfield t) :=
  basis_sup_eq_sum (posBasis_linearIndependent t ht) (posBasis_span t ht) x y

/-- **Proposition 6.1 (3, sum form)**: basis expansion for `x ⊓ y` in `latticeK t ht`. -/
theorem inf_K_eq_sum (t : ℝ) (ht : Transcendental ℚ t) (x y : algSubfield t) :
    (let _ := latticeK t ht; x ⊓ y) =
      ∑ b ∈ (coordK t ht x ⊓ coordK t ht y).support,
        min (coordK t ht x b) (coordK t ht y b) • (b : algSubfield t) :=
  basis_inf_eq_sum (posBasis_linearIndependent t ht) (posBasis_span t ht) x y

/-- **Proposition 6.1 (rational order restriction)**: `partialOrderK t ht` restricts to the usual
order on `ℚ`. -/
theorem rat_le_K_iff (t : ℝ) (ht : Transcendental ℚ t) (p q : ℚ) :
    (let _ := partialOrderK t ht; (p : algSubfield t) ≤ (q : algSubfield t)) ↔ p ≤ q :=
  rat_le_iff_of_one_mem (posBasis_linearIndependent t ht) (one_mem_posBasis t ht) p q

/-- **Proposition 6.1 (`0 < 1`)**: `0 < 1` in `partialOrderK t ht`. -/
theorem zero_lt_one_K (t : ℝ) (ht : Transcendental ℚ t) :
    let _ := partialOrderK t ht; (0 : algSubfield t) < 1 :=
  zero_lt_one_of_one_mem (posBasis_linearIndependent t ht) (one_mem_posBasis t ht)

end CoordinateLatticeOrder

section LatticeIdentitiesAndDegreePositivity

private theorem coordK_iAlg (t : ℝ) (ht : Transcendental ℚ t) (b : posBasis t ht) :
    coordK t ht (iAlg t) b = coordK t ht (tAlg t) b - coordK t ht (tAlg t - iAlg t) b := by
  have hi : iAlg t = tAlg t - (tAlg t - iAlg t) := by ring
  conv_lhs => rw [hi, coordK_sub]
  rfl

private theorem bt_ne_bti (t : ℝ) (ht : Transcendental ℚ t) :
    (⟨tAlg t, tAlg_mem_posBasis t ht⟩ : posBasis t ht) ≠
      ⟨tAlg t - iAlg t, tAlg_sub_iAlg_mem_posBasis t ht⟩ := by
  intro h
  have heq : tAlg t = tAlg t - iAlg t := congrArg Subtype.val h
  exact iAlg_ne_zero t (by simpa using (by rw [← heq, sub_self] : tAlg t - (tAlg t - iAlg t) = 0))

/-- **Proposition 6.2 (`0 ⊔ i = t`)**: in `latticeK t ht`, the join of `0` and `iAlg t` is
`tAlg t`. -/
theorem zero_sup_iAlg_eq (t : ℝ) (ht : Transcendental ℚ t) :
    (let _ := latticeK t ht; 0 ⊔ iAlg t) = tAlg t := by
  apply eq_of_coordK_eq t ht; intro b
  let bt : posBasis t ht := ⟨tAlg t, tAlg_mem_posBasis t ht⟩
  let bti : posBasis t ht := ⟨tAlg t - iAlg t, tAlg_sub_iAlg_mem_posBasis t ht⟩
  rw [coordK_sup, coordK_zero, Finsupp.coe_zero, Pi.zero_apply, coordK_iAlg t ht b]
  change max 0 (coordK t ht bt.1 b - coordK t ht bti.1 b) = coordK t ht bt.1 b
  rcases eq_or_ne bt b with rfl | hbt
  · rw [coordK_self, coordK_ne t ht (bt_ne_bti t ht).symm]; norm_num
  · rcases eq_or_ne bti b with rfl | hbti
    · rw [coordK_ne t ht hbt, coordK_self]; norm_num
    · rw [coordK_ne t ht hbt, coordK_ne t ht hbti]; norm_num

/-- **Proposition 6.2 (`0 ⊓ i = i - t`)**: in `latticeK t ht`, the meet of `0` and `iAlg t` is
`iAlg t - tAlg t`. -/
theorem zero_inf_iAlg_eq (t : ℝ) (ht : Transcendental ℚ t) :
    (let _ := latticeK t ht; 0 ⊓ iAlg t) = iAlg t - tAlg t := by
  apply eq_of_coordK_eq t ht; intro b
  let bt : posBasis t ht := ⟨tAlg t, tAlg_mem_posBasis t ht⟩
  let bti : posBasis t ht := ⟨tAlg t - iAlg t, tAlg_sub_iAlg_mem_posBasis t ht⟩
  have hit_eq : iAlg t - tAlg t = -(tAlg t - iAlg t) := by ring
  rw [coordK_inf, coordK_zero, Finsupp.coe_zero, Pi.zero_apply, coordK_iAlg t ht b,
    hit_eq, coordK_neg, Finsupp.coe_neg, Pi.neg_apply]
  change min 0 (coordK t ht bt.1 b - coordK t ht bti.1 b) = -coordK t ht bti.1 b
  rcases eq_or_ne bt b with rfl | hbt
  · rw [coordK_self, coordK_ne t ht (bt_ne_bti t ht).symm]; norm_num
  · rcases eq_or_ne bti b with rfl | hbti
    · rw [coordK_ne t ht hbt, coordK_self]; norm_num
    · rw [coordK_ne t ht hbt, coordK_ne t ht hbti]; norm_num

/-- **Proposition 6.2 (`1 ⊓ t = 0`)**: in `latticeK t ht`, the meet of `1` and `tAlg t` is `0`. -/
theorem one_inf_tAlg_eq (t : ℝ) (ht : Transcendental ℚ t) :
    (let _ := latticeK t ht; 1 ⊓ tAlg t) = 0 := by
  apply eq_of_coordK_eq t ht; intro b
  let b1 : posBasis t ht := ⟨1, one_mem_posBasis t ht⟩
  let bt : posBasis t ht := ⟨tAlg t, tAlg_mem_posBasis t ht⟩
  have hne_1t : b1 ≠ bt := fun h ↦ by
    have hdeg := congrArg (degMap t ht) (congrArg Subtype.val h)
    rw [degMap_one, degMap_tAlg, WithBot.coe_eq_coe] at hdeg; norm_num at hdeg
  rw [coordK_inf, coordK_zero, Finsupp.coe_zero, Pi.zero_apply]
  change min (coordK t ht b1.1 b) (coordK t ht bt.1 b) = 0
  rcases eq_or_ne b1 b with rfl | hb1
  · rw [coordK_self, coordK_ne t ht hne_1t.symm]; norm_num
  · rcases eq_or_ne bt b with rfl | hbt
    · rw [coordK_ne t ht hb1, coordK_self]; norm_num
    · rw [coordK_ne t ht hb1, coordK_ne t ht hbt]; norm_num

/-- **Proposition 6.3 (highest layer degree & residue formula)**: every nonzero `p ∈ posConeK t ht`
has a maximum layer index `m : ℕ` with a positive `posBasis t ht`-coordinate, satisfies
`degMap t ht p = m`, and has positive leading residue
`resLinearMap t ht m ⟨p, hp⟩ = algebraMap ℚ (resField t ht) c` where `c` is the sum of the
`m`-th layer coordinates of `p`. -/
theorem exists_max_layer_degMap_posConeK (t : ℝ) (ht : Transcendental ℚ t)
    {p : algSubfield t} (hp : p ∈ posConeK t ht) (hp0 : p ≠ 0) :
    ∃ m : ℕ,
      (∃ (b : algSubfield t) (hb : b ∈ posBasisLayer t ht m),
        0 < coordK t ht p ⟨b, posBasisLayer_subset_posBasis t ht m hb⟩) ∧
      (∀ n : ℕ, (∃ (b : algSubfield t) (hb : b ∈ posBasisLayer t ht n),
        0 < coordK t ht p ⟨b, posBasisLayer_subset_posBasis t ht n hb⟩) → n ≤ m) ∧
      degMap t ht p = (m : ℚ) ∧
      ∃ (hp_sub : p ∈ degSubspace t ht m) (c : ℚ),
        0 < c ∧
        resLinearMap t ht m ⟨p, hp_sub⟩ = algebraMap ℚ (resField t ht) c ∧
        c = ∑ b ∈ (posBasisLayer t ht m).attach,
          coordK t ht p ⟨b.1, posBasisLayer_subset_posBasis t ht m b.2⟩ := by
  classical
  have hnonneg : ∀ b : posBasis t ht, 0 ≤ coordK t ht p b :=
    (mem_posConeK_iff_coordK_nonneg t ht p).mp hp
  set S : Finset (posBasis t ht) := (coordK t ht p).support
  have hS_ne : S.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hp_sum := sum_coordK_eq t ht p
    rw [show (coordK t ht p).support = ∅ from h_empty, Finset.sum_empty] at hp_sum
    exact hp0 hp_sum.symm
  let layerIdx : posBasis t ht → ℕ := fun b ↦ Classical.choose (Set.mem_iUnion.mp b.2)
  have hlayer_mem : ∀ b : posBasis t ht, (b : algSubfield t) ∈ posBasisLayer t ht (layerIdx b) :=
    fun b ↦ Classical.choose_spec (Set.mem_iUnion.mp b.2)
  have hlayer_uniq : ∀ (b : posBasis t ht) (n : ℕ),
      (b : algSubfield t) ∈ posBasisLayer t ht n → n = layerIdx b := fun b n hbn ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (posBasisLayer_disjoint t ht hne) hbn (hlayer_mem b)
  let I : Finset ℕ := S.image layerIdx
  have hI_ne : I.Nonempty := Finset.Nonempty.image hS_ne layerIdx
  let m : ℕ := I.max' hI_ne
  obtain ⟨b₀, hb₀S, hm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem I hI_ne)
  have hb₀_layer : (b₀ : algSubfield t) ∈ posBasisLayer t ht m := by
    dsimp only [m]; rw [← hm_eq]; exact hlayer_mem b₀
  have hb₀_pos : 0 < coordK t ht p ⟨b₀.1, posBasisLayer_subset_posBasis t ht m hb₀_layer⟩ :=
    lt_of_le_of_ne (hnonneg b₀) (Finsupp.mem_support_iff.mp hb₀S).symm
  have hm_max : ∀ n : ℕ, (∃ (b : algSubfield t) (hb : b ∈ posBasisLayer t ht n),
      0 < coordK t ht p ⟨b, posBasisLayer_subset_posBasis t ht n hb⟩) → n ≤ m := by
    rintro n ⟨b, hb, hb_pos⟩
    rw [hlayer_uniq ⟨b, posBasisLayer_subset_posBasis t ht n hb⟩ n hb]
    exact Finset.le_max' I _
      (Finset.mem_image_of_mem layerIdx (Finsupp.mem_support_iff.mpr hb_pos.ne'))
  have hle_m : ∀ b ∈ S, layerIdx b ≤ m :=
    fun b hb ↦ Finset.le_max' I (layerIdx b) (Finset.mem_image_of_mem layerIdx hb)
  have hterm_sub : ∀ b ∈ S, coordK t ht p b • (b : algSubfield t) ∈ degSubspace t ht m := by
    intro b hb
    rw [mem_degSubspace_iff, Algebra.smul_def, eq_ratCast, degMap_mul,
      degMap_ratCast t ht _ (Finsupp.mem_support_iff.mp hb),
      degMap_posBasisLayer t ht (hlayer_mem b), ← WithBot.coe_add, zero_add, WithBot.coe_le_coe]
    exact Nat.cast_le.mpr (hle_m b hb)
  have hp_sub : p ∈ degSubspace t ht m := by
    rw [← sum_coordK_eq t ht p]; exact Submodule.sum_mem _ hterm_sub
  let c : ℚ := ∑ b ∈ (posBasisLayer t ht m).attach,
    coordK t ht p ⟨b.1, posBasisLayer_subset_posBasis t ht m b.2⟩
  have hc_pos : 0 < c := lt_of_lt_of_le hb₀_pos (Finset.single_le_sum
    (fun (x : {x : algSubfield t // x ∈ posBasisLayer t ht m}) _ ↦
      hnonneg ⟨x.1, posBasisLayer_subset_posBasis t ht m x.2⟩)
    (Finset.mem_attach _ (⟨b₀.1, hb₀_layer⟩ : {x : algSubfield t // x ∈ posBasisLayer t ht m})))
  have hp_decomp : (⟨p, hp_sub⟩ : degSubspace t ht m) =
      ∑ b ∈ S.attach, ⟨coordK t ht p b.1 • (b.1 : algSubfield t), hterm_sub b.1 b.2⟩ := by
    apply Subtype.ext; dsimp only
    have hsum_val : ((∑ b ∈ S.attach,
        (⟨coordK t ht p b.1 • (b.1 : algSubfield t), hterm_sub b.1 b.2⟩ :
          degSubspace t ht m) : degSubspace t ht m) : algSubfield t) =
        ∑ b ∈ S.attach, coordK t ht p b.1 • (b.1 : algSubfield t) := by simp
    rw [hsum_val, Finset.sum_attach S (fun b ↦ coordK t ht p b • (b : algSubfield t))]
    exact (sum_coordK_eq t ht p).symm
  have hterm_res : ∀ b : {x : posBasis t ht // x ∈ S},
      resLinearMap t ht m ⟨coordK t ht p b.1 • (b.1 : algSubfield t), hterm_sub b.1 b.2⟩ =
        if layerIdx b.1 = m then algebraMap ℚ (resField t ht) (coordK t ht p b.1) else 0 := by
    intro ⟨b, hb⟩
    have hb_sub : (b : algSubfield t) ∈ degSubspace t ht m := by
      rw [mem_degSubspace_iff, degMap_posBasisLayer t ht (hlayer_mem b), WithBot.coe_le_coe]
      exact Nat.cast_le.mpr (hle_m b hb)
    rw [show (⟨coordK t ht p b • (b : algSubfield t), hterm_sub b hb⟩ : degSubspace t ht m) =
      coordK t ht p b • ⟨(b : algSubfield t), hb_sub⟩ from rfl, map_smul]
    split_ifs with hbm
    · have hbm_mem : (b : algSubfield t) ∈ posBasisLayer t ht m := hbm ▸ hlayer_mem b
      obtain ⟨hb_sub', hb_res⟩ := resLinearMap_posBasisLayer t ht hbm_mem
      rw [show (⟨(b : algSubfield t), hb_sub⟩ : degSubspace t ht m) = ⟨b.1, hb_sub'⟩ from rfl,
        hb_res, Algebra.smul_def, mul_one]
    · have hlt : degMap t ht (b : algSubfield t) < (m : ℚ) := by
        rw [degMap_posBasisLayer t ht (hlayer_mem b), WithBot.coe_lt_coe]
        exact Nat.cast_lt.mpr (lt_of_le_of_ne (hle_m b hb) hbm)
      rw [(resLinearMap_eq_zero_iff t ht ⟨(b : algSubfield t), hb_sub⟩).mpr hlt, smul_zero]
  have hsum_c : (∑ b ∈ S.attach, if layerIdx b.1 = m then coordK t ht p b.1 else 0) = c := by
    rw [Finset.sum_attach S (fun b ↦ if layerIdx b = m then coordK t ht p b else 0),
      ← Finset.sum_filter]
    let gLayer : algSubfield t → ℚ := fun x ↦
      if hx : x ∈ posBasis t ht then coordK t ht p ⟨x, hx⟩ else 0
    have hc_eq : c = ∑ x ∈ posBasisLayer t ht m, gLayer x := by
      dsimp only [c]; rw [← Finset.sum_attach (posBasisLayer t ht m) gLayer]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [gLayer]; rw [dite_eq_left (posBasisLayer_subset_posBasis t ht m x.2)]
    have hS_eq : (∑ b ∈ S.filter (fun b ↦ layerIdx b = m), coordK t ht p b) =
        ∑ x ∈ (S.filter (fun b ↦ layerIdx b = m)).image Subtype.val, gLayer x := by
      rw [Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only [gLayer]; rw [dite_eq_left b.2]
    rw [hc_eq, hS_eq]
    refine Finset.sum_subset
      (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
                     rw [← (Finset.mem_filter.mp hb).2]; exact hlayer_mem b)
      (fun x hxm hx_not ↦ by
        dsimp only [gLayer]; rw [dite_eq_left (posBasisLayer_subset_posBasis t ht m hxm)]
        by_contra hne0
        exact hx_not (Finset.mem_image.mpr ⟨⟨x, posBasisLayer_subset_posBasis t ht m hxm⟩,
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne0,
            (hlayer_uniq ⟨x, posBasisLayer_subset_posBasis t ht m hxm⟩ m hxm).symm⟩, rfl⟩))
  have hres_p : resLinearMap t ht m ⟨p, hp_sub⟩ = algebraMap ℚ (resField t ht) c := by
    rw [hp_decomp, map_sum]; simp_rw [hterm_res]
    rw [show (∑ b ∈ S.attach,
        if layerIdx b.1 = m then algebraMap ℚ (resField t ht) (coordK t ht p b.1) else 0) =
        algebraMap ℚ (resField t ht)
          (∑ b ∈ S.attach, if layerIdx b.1 = m then coordK t ht p b.1 else 0) from by
        rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> simp, hsum_c]
  have hdeg_p : degMap t ht p = (m : ℚ) := le_antisymm ((mem_degSubspace_iff t ht m p).mp hp_sub)
    (not_lt.mp (by rw [← resLinearMap_eq_zero_iff t ht ⟨p, hp_sub⟩, hres_p]; intro h0
                   exact hc_pos.ne' (algebraMap_rat_resField_injective t ht
                     (h0.trans (map_zero _).symm))))
  exact ⟨m, ⟨b₀.1, hb₀_layer, hb₀_pos⟩, hm_max, hdeg_p, hp_sub, c, hc_pos, hres_p, rfl⟩

/-- **Proposition 6.3 (degree positivity)**: every nonzero element of `posConeK t ht` has
nonnegative integral degree `degMap t ht p = m` for some `m : ℕ`. -/
theorem degMap_nonneg_int_of_mem_posConeK (t : ℝ) (ht : Transcendental ℚ t)
    {p : algSubfield t} (hp : p ∈ posConeK t ht) (hp0 : p ≠ 0) :
    ∃ m : ℕ, degMap t ht p = (m : ℚ) :=
  let ⟨m, _, _, hdeg, _⟩ := exists_max_layer_degMap_posConeK t ht hp hp0; ⟨m, hdeg⟩

/-- **Proposition 6.3 (`t ∈ P_K`)**: `tAlg t ∈ posConeK t ht`. -/
theorem tAlg_mem_posConeK (t : ℝ) (ht : Transcendental ℚ t) : tAlg t ∈ posConeK t ht :=
  subset_ratCone (tAlg_mem_posBasis t ht)

/-- **Proposition 6.3 (`t⁻¹ ∉ P_K`)**: `(tAlg t)⁻¹ ∉ posConeK t ht`. -/
theorem tAlg_inv_notMem_posConeK (t : ℝ) (ht : Transcendental ℚ t) :
    (tAlg t)⁻¹ ∉ posConeK t ht := by
  intro hmem
  obtain ⟨m, hm⟩ := degMap_nonneg_int_of_mem_posConeK t ht hmem (inv_ne_zero (tAlg_ne_zero t ht))
  have hinv : degMap t ht (tAlg t)⁻¹ = ((-1 : ℚ) : WithBot ℚ) := by
    rw [degMap_inv t ht (tAlg_ne_zero t ht), degMap_tAlg t ht]; rfl
  rw [hinv, WithBot.coe_eq_coe] at hm
  exact (Nat.cast_nonneg (α := ℚ) m).not_gt (by linarith)

/-- **Proposition 6.3 (`-t⁻¹ ∉ P_K`)**: `-(tAlg t)⁻¹ ∉ posConeK t ht`. -/
theorem neg_tAlg_inv_notMem_posConeK (t : ℝ) (ht : Transcendental ℚ t) :
    -(tAlg t)⁻¹ ∉ posConeK t ht := by
  intro hmem
  obtain ⟨m, hm⟩ := degMap_nonneg_int_of_mem_posConeK t ht hmem
    (neg_ne_zero.mpr (inv_ne_zero (tAlg_ne_zero t ht)))
  have hinv : degMap t ht (-(tAlg t)⁻¹) = ((-1 : ℚ) : WithBot ℚ) := by
    rw [degMap_neg, degMap_inv t ht (tAlg_ne_zero t ht), degMap_tAlg t ht]; rfl
  rw [hinv, WithBot.coe_eq_coe] at hm
  exact (Nat.cast_nonneg (α := ℚ) m).not_gt (by linarith)

/-- **Proposition 6.3 (`i ∉ P_K`)**: `iAlg t ∉ posConeK t ht`. -/
theorem iAlg_notMem_posConeK (t : ℝ) (ht : Transcendental ℚ t) : iAlg t ∉ posConeK t ht := by
  intro hmem
  let bt : posBasis t ht := ⟨tAlg t, tAlg_mem_posBasis t ht⟩
  let bti : posBasis t ht := ⟨tAlg t - iAlg t, tAlg_sub_iAlg_mem_posBasis t ht⟩
  have hnonneg := (mem_posConeK_iff_coordK_nonneg t ht (iAlg t)).mp hmem bti
  rw [coordK_iAlg t ht bti] at hnonneg
  change 0 ≤ coordK t ht bt.1 bti - coordK t ht bti.1 bti at hnonneg
  rw [coordK_ne t ht (bt_ne_bti t ht), coordK_self] at hnonneg; norm_num at hnonneg

/-- **Proposition 6.3 (`-i ∉ P_K`)**: `-iAlg t ∉ posConeK t ht`. -/
theorem neg_iAlg_notMem_posConeK (t : ℝ) (ht : Transcendental ℚ t) : -iAlg t ∉ posConeK t ht := by
  intro hmem
  let bt : posBasis t ht := ⟨tAlg t, tAlg_mem_posBasis t ht⟩
  let bti : posBasis t ht := ⟨tAlg t - iAlg t, tAlg_sub_iAlg_mem_posBasis t ht⟩
  have hnonneg := (mem_posConeK_iff_coordK_nonneg t ht (-iAlg t)).mp hmem bt
  rw [coordK_neg, Finsupp.coe_neg, Pi.neg_apply, coordK_iAlg t ht bt] at hnonneg
  change 0 ≤ -(coordK t ht bt.1 bt - coordK t ht bti.1 bt) at hnonneg
  rw [coordK_self, coordK_ne t ht (bt_ne_bti t ht).symm] at hnonneg; norm_num at hnonneg

end LatticeIdentitiesAndDegreePositivity

end Papers.arxiv_2610_37155
