module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Diversity, equity,
   and inclusion for problems in additive number theory", arXiv:2603.15556,
   https://arxiv.org/abs/2603.15556, DOI: https://doi.org/10.1007/s11139-026-01469-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetRaces
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Computational Complexity, Sumset Races, and Lebesgue Sumset Differences

Formalization of Sections 7, 8, and 9 of Melvyn B. Nathanson, *Diversity, equity, and inclusion
for problems in additive number theory* (`arXiv:2603.15556`, compiled LaTeX lines 596–840):
minimal realizing box bounds for unrestricted and restricted integer sumset sizes via polyhedral
vertex compression and Cramer's rule, discrete and Haar-measure sumset size races, exact
prescribed iterated sumset differences in `ℤ` and non-torsion abelian groups, and prescribed
commensurable Lebesgue-measure sumset differences in `ℝ` with telescoping pairwise sums.

## Main declarations

* Section 7 (Computational complexity & minimal realizing bounds): `minRealizingBound`,
  `minRealizingBound_def`, `minRealizingBound_le`, `minRealizingBound_spec`,
  `minRealizingBound_le_iff`, `minRealizingBoundRestricted`, `minRealizingBoundRestricted_def`,
  `minRealizingBoundRestricted_le`, `minRealizingBoundRestricted_spec`,
  `minRealizingBoundRestricted_le_iff`, `compression_multiplicity_vectors`,
  `exists_bounded_sumset_realization`, `exists_bounded_restrictedSumset_realization`,
  `theorem9_kravitz_nathanson_bound`, `theorem9_restricted_bound`, `theorem9_example_k4`,
  `theorem9_example_h4`.
* Section 8 (Sumset races & exact differences): `orderTypeRank_eq_iff_hasSameOrderType`,
  `theorem10_kravitz_sumset_race`, `corollary1_sign_sumset_race`,
  `theorem11_lca_haar_sumset_race`, `theorem12_fox_kravitz_zhang`,
  `theorem12_fox_kravitz_zhang_group`.
* Section 9 (Lebesgue measurable sets): `theorem13_lebesgue_sumset_differences`,
  `theorem13_telescoping_differences`.

## Source correspondence

Corresponds to compiled lines 596–840 of `arXiv:2603.15556` (source file
`Diversity,_equity,_and_inclusion_for_problems_in_additive_number_theory.tex`):
* Section 7 (lines 596–637): minimal box bounds `N(h, k)` for `\mcr(h, k)` and
  `\widehat{\mcr}(h, k)`, Theorem 9 [Nathanson 2026a] (`N(h, k) < 4 (4h)^{k - 1}`, lines 627–632),
  and the specializations `N(h, 4) < 256 h^3` (line 634) and `N(4, k) < 4^{2k - 1}` (line 636).
* Section 8 (lines 663–790): Theorem 10 [Kravitz 2025] (`\label{DEI:theorem:Kravitz2}`,
  lines 719–728), Corollary 1 (lines 733–740), Theorem 11 [Nathanson 2026d] (lines 748–761), and
  Theorem 12 [Fox–Kravitz–Zhang 2025] (lines 772–780) with its non-torsion abelian group
  extension (line 784).
* Section 9 (lines 794–815): Theorem 13 [Nathanson] (lines 796–805) and the telescoping identity
  for pairwise differences (lines 808–814).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15556

open scoped BigOperators Pointwise ENNReal Finset Matrix
open PaperLib

/-! ### 1. Computational complexity and minimal realizing bounds -/

section ComplexityBounds

/-- Minimal nonnegative integer `N` such that every sumset size `t ∈ Finset.sumsetSizeSet ℤ h k`
is attained by a `k`-element subset `A ⊆ [0, N]`. -/
noncomputable def minRealizingBound (h : ℕ+) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.pnatSumset h A) = t}

/-- Definitional unfolding of `minRealizingBound`. -/
theorem minRealizingBound_def (h : ℕ+) (k : ℕ) :
    minRealizingBound h k = sInf {N : ℕ | ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.pnatSumset h A) = t} := rfl

/-- Any box bound realizing all `h`-fold sumset sizes of `k`-element integer sets upper bounds
`minRealizingBound h k`. -/
theorem minRealizingBound_le {h : ℕ+} {k N : ℕ}
    (hN : ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.pnatSumset h A) = t) :
    minRealizingBound h k ≤ N :=
  Nat.sInf_le hN

/-- Minimal nonnegative integer `N` such that every restricted sumset cardinality
`t ∈ Finset.restrictedSumsetSizeSet ℤ h k` is attained by a `k`-element subset `A ⊆ [0, N]`. -/
noncomputable def minRealizingBoundRestricted (h : ℕ+) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.restrictedSumset h A) = t}

/-- Definitional unfolding of `minRealizingBoundRestricted`. -/
theorem minRealizingBoundRestricted_def (h : ℕ+) (k : ℕ) :
    minRealizingBoundRestricted h k = sInf {N : ℕ | ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧
        #(Finset.restrictedSumset h A) = t} := rfl

/-- Any box bound realizing all `h`-fold restricted sumset sizes of `k`-element integer sets upper
bounds `minRealizingBoundRestricted h k`. -/
theorem minRealizingBoundRestricted_le {h : ℕ+} {k N : ℕ}
    (hN : ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.restrictedSumset h A) = t) :
    minRealizingBoundRestricted h k ≤ N :=
  Nat.sInf_le hN

private def castVec {m : ℕ} (u : Fin m → ℤ) : Fin m → ℝ := fun j ↦ (u j : ℝ)

private noncomputable def activeSet {m : ℕ} (E I : Finset (Fin m → ℤ)) (x : Fin m → ℝ) :
    Finset (Fin m → ℤ) := by
  classical
  exact E ∪ I.filter (fun w ↦ dotProduct (castVec w) x = 1)

private lemma strictMono_of_lt_succ {n : ℕ} {f : Fin n → ℤ}
    (hstep : ∀ j : Fin (n - 1), f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩) : StrictMono f := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i < j := hij
  clear hij
  induction j with
  | zero => omega
  | succ k ih =>
    rcases (by omega : i = k ∨ i < k) with rfl | hik
    · exact hstep ⟨i, by omega⟩
    · exact (ih (by omega) hik).trans (hstep ⟨k, by omega⟩)

private lemma exists_full_rank_polyhedron_point {m : ℕ} (E I : Finset (Fin m → ℤ))
    (hPne : ∃ x : Fin m → ℝ, (∀ u ∈ E, dotProduct (castVec u) x = 0) ∧
      (∀ w ∈ I, 1 ≤ dotProduct (castVec w) x))
    (hcone : ∀ d : Fin m → ℝ, (∀ w ∈ I, 0 ≤ dotProduct (castVec w) d) → ∀ j, 0 ≤ d j) :
    ∃ x : Fin m → ℝ, (∀ u ∈ E, dotProduct (castVec u) x = 0) ∧
      (∀ w ∈ I, 1 ≤ dotProduct (castVec w) x) ∧
      Module.finrank ℝ (Submodule.span ℝ (castVec '' (activeSet E I x : Set (Fin m → ℤ)))) = m := by
  classical
  let P : Set (Fin m → ℝ) :=
    {x | (∀ u ∈ E, dotProduct (castVec u) x = 0) ∧ (∀ w ∈ I, 1 ≤ dotProduct (castVec w) x)}
  let rnk : (Fin m → ℝ) → ℕ :=
    fun x ↦ Module.finrank ℝ (Submodule.span ℝ (castVec '' (activeSet E I x : Set (Fin m → ℤ))))
  have hrnk_le : ∀ x, rnk x ≤ m := fun x ↦ by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le
      (Submodule.span ℝ (castVec '' (activeSet E I x : Set (Fin m → ℤ))))
  let R : Finset ℕ := (Finset.range (m + 1)).filter (fun r ↦ ∃ x ∈ P, rnk x = r)
  have hRne : R.Nonempty := by
    obtain ⟨x₀, hx₀E, hx₀I⟩ := hPne
    exact ⟨rnk x₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrnk_le x₀)), x₀, ⟨hx₀E, hx₀I⟩, rfl⟩⟩
  set rmax := R.max' hRne
  obtain ⟨x, hxP, hxr⟩ := (Finset.mem_filter.mp (Finset.max'_mem R hRne)).2
  refine ⟨x, hxP.1, hxP.2, ?_⟩
  change rnk x = m
  by_contra hne
  have hlt : rnk x < m := lt_of_le_of_ne (hrnk_le x) hne
  let S : Submodule ℝ (Fin m → ℝ) :=
    Submodule.span ℝ (castVec '' (activeSet E I x : Set (Fin m → ℤ)))
  let b := Module.finBasis ℝ S
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ S) → ℝ) :=
    { toFun := fun d i ↦ dotProduct (b i : Fin m → ℝ) d
      map_add' := fun d₁ d₂ ↦ funext fun i ↦ dotProduct_add _ _ _
      map_smul' := fun c d ↦ funext fun i ↦ by
        simp only [dotProduct_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simpa [Module.finrank_fin_fun] using hlt))
  have hd₀_orth : ∀ y ∈ S, dotProduct y d₀ = 0 := fun y hy ↦ by
    have hy_eq : y = ∑ i, (b.repr ⟨y, hy⟩ i) • (b i : Fin m → ℝ) := by
      have h1 := congrArg S.subtype (b.sum_repr ⟨y, hy⟩).symm
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using h1
    rw [hy_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : dotProduct (b i : Fin m → ℝ) d₀ = 0 := congrFun (LinearMap.mem_ker.mp hd₀_mem) i
    rw [smul_dotProduct, smul_eq_mul, hi, mul_zero]
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, d₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hd₀_ne (funext h)
  let d : Fin m → ℝ := if d₀ j₀ < 0 then d₀ else -d₀
  have hd_neg : d j₀ < 0 := by
    dsimp only [d]; split_ifs with hneg
    · exact hneg
    · have : 0 < d₀ j₀ := lt_of_le_of_ne (not_lt.mp hneg) hj₀.symm
      simp only [Pi.neg_apply]; linarith
  have hd_orth : ∀ y ∈ S, dotProduct y d = 0 := fun y hy ↦ by
    dsimp only [d]; split_ifs
    · exact hd₀_orth y hy
    · rw [dotProduct_neg, hd₀_orth y hy, neg_zero]
  have hd_act : ∀ u ∈ activeSet E I x, dotProduct (castVec u) d = 0 := fun u hu ↦
    hd_orth (castVec u) (Submodule.subset_span ⟨u, Finset.mem_coe.mpr hu, rfl⟩)
  let J : Finset (Fin m → ℤ) :=
    I.filter (fun w ↦ 1 < dotProduct (castVec w) x ∧ dotProduct (castVec w) d < 0)
  have hJne : J.Nonempty := by
    by_contra hJempty
    rw [Finset.not_nonempty_iff_eq_empty] at hJempty
    have hall : ∀ w ∈ I, 0 ≤ dotProduct (castVec w) d := fun w hw ↦ by
      by_cases h1 : dotProduct (castVec w) x = 1
      · exact (hd_act w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h1⟩))).ge
      · by_contra hlt'
        have hwJ : w ∈ J := Finset.mem_filter.mpr
          ⟨hw, lt_of_le_of_ne (hxP.2 w hw) (Ne.symm h1), not_le.mp hlt'⟩
        rw [hJempty] at hwJ; exact Finset.notMem_empty w hwJ
    linarith [hcone d hall j₀]
  let step : (Fin m → ℤ) → ℝ :=
    fun w ↦ (dotProduct (castVec w) x - 1) / (-dotProduct (castVec w) d)
  obtain ⟨wstar, hwstarJ, hwstar_min⟩ := Finset.exists_min_image J step hJne
  have hwstar_spec := Finset.mem_filter.mp hwstarJ
  have ht_pos : 0 < step wstar :=
    div_pos (by linarith [hwstar_spec.2.1]) (by linarith [hwstar_spec.2.2])
  let x' : Fin m → ℝ := x + step wstar • d
  have hdot' : ∀ u : Fin m → ℤ,
      dotProduct (castVec u) x' =
        dotProduct (castVec u) x + step wstar * dotProduct (castVec u) d := fun u ↦ by
    simp only [x', dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hx'P : x' ∈ P := by
    refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hdot', hxP.1 u hu, hd_act u (Finset.mem_union_left _ hu), mul_zero, add_zero]
    · rw [hdot']; by_cases hwd : 0 ≤ dotProduct (castVec w) d
      · nlinarith [hxP.2 w hw]
      · have hwx_gt : 1 < dotProduct (castVec w) x := lt_of_le_of_ne (hxP.2 w hw) fun heq ↦ by
          linarith [hd_act w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, heq.symm⟩))]
        have hle : step wstar ≤ (dotProduct (castVec w) x - 1) / (-dotProduct (castVec w) d) :=
          hwstar_min w (Finset.mem_filter.mpr ⟨hw, hwx_gt, not_le.mp hwd⟩)
        have hmul := (le_div_iff₀ (by linarith : 0 < -dotProduct (castVec w) d)).mp hle
        linarith
  have hact_sub : activeSet E I x ⊆ activeSet E I x' := fun u hu ↦ by
    have hEq : dotProduct (castVec u) x' = dotProduct (castVec u) x := by
      rw [hdot', hd_act u hu, mul_zero, add_zero]
    rcases Finset.mem_union.mp hu with hE | hI
    · exact Finset.mem_union_left _ hE
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hI).1, hEq.trans (Finset.mem_filter.mp hI).2⟩)
  have hwstar_act' : wstar ∈ activeSet E I x' := by
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwstar_spec.1, ?_⟩)
    rw [hdot']; have hne0 : dotProduct (castVec wstar) d ≠ 0 := ne_of_lt hwstar_spec.2.2
    dsimp only [step]; field_simp [hne0]; ring
  have hS_lt : S < Submodule.span ℝ (castVec '' (activeSet E I x' : Set (Fin m → ℤ))) :=
    lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hact_sub)))
      fun hEq ↦ by
        have hwS : castVec wstar ∈ S :=
          hEq.symm ▸ Submodule.subset_span ⟨wstar, Finset.mem_coe.mpr hwstar_act', rfl⟩
        linarith [hd_orth (castVec wstar) hwS, hwstar_spec.2.2]
  have hrnk_lt : rnk x < rnk x' := Submodule.finrank_lt_finrank_of_lt hS_lt
  have hle_max : rnk x' ≤ rmax := Finset.le_max' R (rnk x') (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrnk_le x')), x', hx'P, rfl⟩)
  omega

private lemma exists_compressed_int_point {m : ℕ} {h : ℕ+} (E I : Finset (Fin m → ℤ))
    (hnorm : ∀ u ∈ E ∪ I, ∑ j, |u j| ≤ 2 * (h : ℤ))
    (x : Fin m → ℝ) (hxE : ∀ u ∈ E, dotProduct (castVec u) x = 0)
    (hxI : ∀ w ∈ I, 1 ≤ dotProduct (castVec w) x)
    (hfull : Module.finrank ℝ (Submodule.span ℝ (castVec ''
      (activeSet E I x : Set (Fin m → ℤ)))) = m) :
    ∃ a : Fin m → ℤ, (∀ u ∈ E, dotProduct (castVec u) (castVec a) = 0) ∧
      (∀ w ∈ I, 1 ≤ dotProduct (castVec w) (castVec a)) ∧
      (∀ j : Fin m, |a j| ≤ (2 * (h : ℤ) + 1) ^ m) := by
  classical
  let s : Set (Fin m → ℝ) := castVec '' (activeSet E I x : Set (Fin m → ℤ))
  have hs_rank : Module.finrank ℝ (Submodule.span ℝ s) = m := hfull
  have hspan_top : Submodule.span ℝ s = ⊤ := by
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    simp only [finrank_top, Module.finrank_fin_fun] at hlt; omega
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ s
  have ht_fin : t.Finite := ((activeSet E I x).finite_toSet.image castVec).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have ht_span_top : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : t → Fin m → ℝ)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span, hspan_top]
  let B : Module.Basis t ℝ (Fin m → ℝ) := Module.Basis.mk ht_li ht_span_top
  have hcard : Fintype.card t = m := by
    simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis B).symm
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin m → (Fin m → ℝ) := fun i ↦ (e i : Fin m → ℝ)
  have hf_li : LinearIndependent ℝ f := ht_li.comp e e.injective
  have hf_mem : ∀ i, ∃ u ∈ activeSet E I x, castVec u = f i := fun i ↦ ht_sub (e i).2
  let u : Fin m → (Fin m → ℤ) := fun i ↦ (hf_mem i).choose
  have hu_act : ∀ i, u i ∈ activeSet E I x := fun i ↦ (hf_mem i).choose_spec.1
  have hu_cast : ∀ i, castVec (u i) = f i := fun i ↦ (hf_mem i).choose_spec.2
  let M : Matrix (Fin m) (Fin m) ℤ := fun i j ↦ u i j
  let MR : Matrix (Fin m) (Fin m) ℝ := M.map Int.cast
  have hMR_det : MR.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rwa [Matrix.det_transpose] : MRᵀ.det = 0)
    have hsum0 : ∑ i : Fin m, v i • f i = 0 := funext fun j ↦ by
      have hj := congrFun hv_zero j
      have hMR_ij : ∀ i, MR i j = (u i j : ℝ) := fun _ ↦ rfl
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hMR_ij] at hj ⊢
      simpa [← hu_cast, castVec, mul_comm] using hj
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hf_li v hsum0))
  have hM_det_cast : (M.det : ℝ) = MR.det := by simpa [MR] using (Int.castRingHom ℝ).map_det M
  have hM_det_ne : M.det ≠ 0 := fun h0 ↦ hMR_det (by rw [← hM_det_cast, h0, Int.cast_zero])
  let b : Fin m → ℤ := fun i ↦ if u i ∈ E then 0 else 1
  have hbx : MR *ᵥ x = castVec b := funext fun i ↦ by
    change dotProduct (castVec (u i)) x = castVec b i
    dsimp only [castVec, b]; split_ifs with hE
    · rw [hxE (u i) hE, Int.cast_zero]
    · rw [(Finset.mem_filter.mp ((Finset.mem_union.mp (hu_act i)).resolve_left hE)).2,
        Int.cast_one]
  have hcramer_eq : MR.cramer (castVec b) = MR.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hbx, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcramer_cast : ∀ j : Fin m, ((M.cramer b j : ℤ) : ℝ) = MR.cramer (castVec b) j := fun j ↦ by
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    have hup : MR.updateCol j (castVec b) = (M.updateCol j b).map Int.cast := by
      ext i r; by_cases hr : r = j <;> simp [MR, Matrix.updateCol, castVec, hr]
    rw [hup]; simpa using (Int.castRingHom ℝ).map_det (M.updateCol j b)
  let sgn : ℤ := if 0 < M.det then 1 else -1
  let a : Fin m → ℤ := fun j ↦ sgn * M.cramer b j
  have hsgn_mul : sgn * M.det = |M.det| := by
    dsimp only [sgn]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp hpos)]
  have ha_eq : castVec a = ((|M.det| : ℤ) : ℝ) • x := funext fun j ↦ by
    dsimp only [castVec, a]
    rw [Int.cast_mul, hcramer_cast j, hcramer_eq, Pi.smul_apply, smul_eq_mul, ← hM_det_cast,
      ← mul_assoc, ← Int.cast_mul, hsgn_mul]; rfl
  have hD_ge : (1 : ℝ) ≤ ((|M.det| : ℤ) : ℝ) := by exact_mod_cast (Int.one_le_abs hM_det_ne)
  refine ⟨a, fun u' hu' ↦ by rw [ha_eq, dotProduct_smul, hxE u' hu', smul_zero],
    fun w hw ↦ by rw [ha_eq, dotProduct_smul, smul_eq_mul]; nlinarith [hxI w hw], fun j ↦ ?_⟩
  have habs_a : |a j| = |(M.updateCol j b).det| := by
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [show a j = sgn * M.cramer b j from rfl, abs_mul, hsgn_abs, one_mul, Matrix.cramer_apply]
  rw [habs_a]
  calc |(M.updateCol j b).det|
      ≤ ∏ i : Fin m, ∑ r : Fin m, |(M.updateCol j b) i r| :=
        Matrix.abs_det_le_prod_sum_abs (M.updateCol j b)
    _ ≤ ∏ _i : Fin m, (2 * (h : ℤ) + 1) := by
        refine Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        have hu_sub : u i ∈ E ∪ I := (Finset.mem_union.mp (hu_act i)).elim
          (Finset.mem_union_left _)
          (fun hI ↦ Finset.mem_union_right _ (Finset.mem_filter.mp hI).1)
        have hrow_sum :
            ∑ r : Fin m, |(M.updateCol j b) i r| ≤ (∑ r : Fin m, |u i r|) + |b i| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Matrix.updateCol_self]
          have herase : ∑ r ∈ Finset.univ.erase j, |(M.updateCol j b) i r| =
              ∑ r ∈ Finset.univ.erase j, |u i r| :=
            Finset.sum_congr rfl fun r hr ↦ by
              simp [M, Matrix.updateCol, (Finset.mem_erase.mp hr).1]
          rw [herase]; linarith [abs_nonneg (u i j)]
        have hb_le : |b i| ≤ 1 := by dsimp only [b]; split_ifs <;> norm_num
        linarith [hnorm (u i) hu_sub]
    _ = (2 * (h : ℤ) + 1) ^ m := by simp

/-- **Polyhedral compression theorem for multiplicity vectors**: given `m ≥ 1`, `h : ℕ+`, a finite
set `S` of multiplicity vectors `v : Fin m → ℕ` with `∑ j, v j ≤ h`, and a strictly increasing
positive integer vector `a : Fin m → ℤ`, there exists a strictly increasing positive integer vector
`a' : Fin m → ℤ` bounded entrywise by `(2 * h + 1) ^ m` whose inner products with `S` induce the
exact same equivalence relation as `a`. -/
theorem compression_multiplicity_vectors {m : ℕ} (hm : 1 ≤ m) (h : ℕ+)
    (S : Finset (Fin m → ℕ)) (hS : ∀ v ∈ S, ∑ j, v j ≤ (h : ℕ))
    (a : Fin m → ℤ) (ha0 : 0 < a ⟨0, hm⟩) (ha_mono : StrictMono a) :
    ∃ a' : Fin m → ℤ, 0 < a' ⟨0, hm⟩ ∧ StrictMono a' ∧
      (∀ j : Fin m, a' j ≤ (((2 * (h : ℕ) + 1) ^ m : ℕ) : ℤ)) ∧
      ∀ v ∈ S, ∀ v' ∈ S,
        (∑ j, (v j : ℤ) * a' j = ∑ j, (v' j : ℤ) * a' j) ↔
          (∑ j, (v j : ℤ) * a j = ∑ j, (v' j : ℤ) * a j) := by
  classical
  let dotN : (Fin m → ℤ) → (Fin m → ℕ) → ℤ := fun c v ↦ ∑ j, (v j : ℤ) * c j
  let diffN : (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℤ) := fun u v j ↦ (u j : ℤ) - (v j : ℤ)
  have hdiff_dot : ∀ (u v : Fin m → ℕ) (c : Fin m → ℤ),
      dotProduct (castVec (diffN u v)) (castVec c) = ((dotN c u - dotN c v : ℤ) : ℝ) := by
    intro u v c
    simp only [dotProduct, castVec, diffN, dotN, Int.cast_sub, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
  have hdiff_norm : ∀ u ∈ S, ∀ v ∈ S, ∑ j, |diffN u v j| ≤ 2 * (h : ℤ) := fun u hu v hv ↦ by
    calc ∑ j, |diffN u v j|
        ≤ ∑ j, ((u j : ℤ) + (v j : ℤ)) := Finset.sum_le_sum fun j _ ↦ by
          calc |(u j : ℤ) - (v j : ℤ)| ≤ |(u j : ℤ)| + |(v j : ℤ)| := abs_sub _ _
            _ = (u j : ℤ) + (v j : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg _),
                abs_of_nonneg (Int.natCast_nonneg _)]
      _ = ((∑ j, u j : ℕ) : ℤ) + ((∑ j, v j : ℕ) : ℤ) := by
          rw [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
      _ ≤ (h : ℤ) + (h : ℤ) := by exact_mod_cast Nat.add_le_add (hS u hu) (hS v hv)
      _ = 2 * (h : ℤ) := by ring
  let vals : Finset ℤ := S.image (dotN a)
  let L : List ℤ := vals.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    ((vals.pairwise_sort (· ≤ ·)).and (vals.sort_nodup (· ≤ ·))).imp
      fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  have hL_mem : ∀ z, z ∈ L ↔ z ∈ vals := fun _ ↦ Finset.mem_sort (· ≤ ·)
  have hrep_ex : ∀ r : Fin L.length, ∃ v ∈ S, dotN a v = L[r.1] := fun r ↦
    Finset.mem_image.mp ((hL_mem _).mp (List.getElem_mem r.2))
  let rep : Fin L.length → (Fin m → ℕ) := fun r ↦ (hrep_ex r).choose
  have hrep_mem : ∀ r, rep r ∈ S := fun r ↦ (hrep_ex r).choose_spec.1
  have hrep_val : ∀ r, dotN a (rep r) = L[r.1] := fun r ↦ (hrep_ex r).choose_spec.2
  let e0 : Fin m → ℤ := Pi.single ⟨0, hm⟩ 1
  let stepVec : Fin (m - 1) → (Fin m → ℤ) := fun j ↦
    Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨j.1, by omega⟩ 1
  let gapVec : Fin (L.length - 1) → (Fin m → ℤ) := fun r ↦
    diffN (rep ⟨r.1 + 1, by omega⟩) (rep ⟨r.1, by omega⟩)
  let E : Finset (Fin m → ℤ) :=
    ((S ×ˢ S).filter (fun p ↦ dotN a p.1 = dotN a p.2)).image (fun p ↦ diffN p.1 p.2)
  let I : Finset (Fin m → ℤ) :=
    insert e0 ((Finset.univ.image stepVec) ∪ (Finset.univ.image gapVec))
  have he0_dot : ∀ x : Fin m → ℝ, dotProduct (castVec e0) x = x ⟨0, hm⟩ := fun x ↦ by
    simp only [dotProduct, castVec, e0, Pi.single_apply, apply_ite Int.cast, Int.cast_one,
      Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hstep_dot : ∀ (j : Fin (m - 1)) (x : Fin m → ℝ),
      dotProduct (castVec (stepVec j)) x =
        x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩ := fun j x ↦ by
    simp only [dotProduct, castVec, stepVec, Pi.sub_apply, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib, Pi.single_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hPne : ∃ x : Fin m → ℝ, (∀ u ∈ E, dotProduct (castVec u) x = 0) ∧
      (∀ w ∈ I, 1 ≤ dotProduct (castVec w) x) := by
    refine ⟨castVec a, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      rw [hdiff_dot, (Finset.mem_filter.mp hp).2, sub_self, Int.cast_zero]
    · rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [he0_dot]; dsimp only [castVec]; exact_mod_cast (show (1 : ℤ) ≤ a ⟨0, hm⟩ by omega)
      · rcases Finset.mem_union.mp hw' with hst | hgp
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hst
          rw [hstep_dot]; dsimp only [castVec]
          have hlt := ha_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1) :
            (⟨j.1, by omega⟩ : Fin m) < ⟨j.1 + 1, by omega⟩)
          exact_mod_cast (show (1 : ℤ) ≤ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ by omega)
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hgp
          rw [hdiff_dot, hrep_val ⟨r.1 + 1, by omega⟩, hrep_val ⟨r.1, by omega⟩]
          have hlt : L[r.1]'(by omega) < L[r.1 + 1]'(by omega) :=
            List.pairwise_iff_getElem.mp hL_sorted r.1 (r.1 + 1) (by omega) (by omega) (by omega)
          exact_mod_cast (show (1 : ℤ) ≤ L[r.1 + 1]'(by omega) - L[r.1]'(by omega) by omega)
  have hcone : ∀ d : Fin m → ℝ, (∀ w ∈ I, 0 ≤ dotProduct (castVec w) d) → ∀ j, 0 ≤ d j := by
    intro d hd ⟨j, hj⟩
    induction j with
    | zero => simpa [he0_dot] using hd e0 (Finset.mem_insert_self _ _)
    | succ i ih =>
      have hst := hd (stepVec ⟨i, by omega⟩) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩)))
      rw [hstep_dot] at hst; linarith [ih (by omega)]
  have hnorm : ∀ u ∈ E ∪ I, ∑ j, |u j| ≤ 2 * (h : ℤ) := by
    have hh1 : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast h.pos
    intro u hu
    rcases Finset.mem_union.mp hu with hE | hI
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hE
      have hpS := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact hdiff_norm p.1 hpS.1 p.2 hpS.2
    · rcases Finset.mem_insert.mp hI with rfl | hI'
      · have h1 : ∑ j : Fin m, |e0 j| = 1 := by simp [e0, Pi.single_apply, apply_ite abs]
        linarith
      · rcases Finset.mem_union.mp hI' with hst | hgp
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hst
          have h2 : ∑ i : Fin m, |stepVec j i| ≤ 2 := by
            let p₁ : Fin m → ℤ := Pi.single ⟨j.1 + 1, by omega⟩ 1
            let p₀ : Fin m → ℤ := Pi.single ⟨j.1, by omega⟩ 1
            calc ∑ i : Fin m, |stepVec j i|
                ≤ ∑ i : Fin m, (|p₁ i| + |p₀ i|) := Finset.sum_le_sum fun _ _ ↦ abs_sub _ _
              _ = 2 := by rw [Finset.sum_add_distrib]; simp [p₁, p₀, Pi.single_apply, apply_ite abs]
          linarith
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hgp
          exact hdiff_norm _ (hrep_mem _) _ (hrep_mem _)
  obtain ⟨x, hxE, hxI, hfull⟩ := exists_full_rank_polyhedron_point E I hPne hcone
  obtain ⟨a', ha'E, ha'I, ha'bd⟩ := exists_compressed_int_point E I hnorm x hxE hxI hfull
  have ha'0 : 0 < a' ⟨0, hm⟩ := by
    have h1 := ha'I e0 (Finset.mem_insert_self _ _); rw [he0_dot] at h1
    exact_mod_cast (by dsimp only [castVec] at h1; linarith : (0 : ℝ) < (a' ⟨0, hm⟩ : ℝ))
  have ha'_mono : StrictMono a' := strictMono_of_lt_succ fun j ↦ by
    have h1 := ha'I (stepVec j) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
    rw [hstep_dot] at h1; dsimp only [castVec] at h1
    exact_mod_cast (by linarith : (a' ⟨j.1, by omega⟩ : ℝ) < (a' ⟨j.1 + 1, by omega⟩ : ℝ))
  have hrep_mono : StrictMono (fun r : Fin L.length ↦ dotN a' (rep r)) :=
    strictMono_of_lt_succ fun r ↦ by
      have h1 := ha'I (gapVec r) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))
      rw [hdiff_dot, Int.cast_sub] at h1
      exact_mod_cast (by linarith : (dotN a' (rep ⟨r.1, by omega⟩) : ℝ) <
        (dotN a' (rep ⟨r.1 + 1, by omega⟩) : ℝ))
  have hEq_imp : ∀ v ∈ S, ∀ v' ∈ S, dotN a v = dotN a v' → dotN a' v = dotN a' v' := by
    intro v hv v' hv' hEq
    have h0 := ha'E (diffN v v') (Finset.mem_image.mpr ⟨(v, v'),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv'⟩, hEq⟩, rfl⟩)
    rw [hdiff_dot] at h0; exact sub_eq_zero.mp (by exact_mod_cast h0)
  refine ⟨a', ha'0, ha'_mono, fun j ↦ ?_, fun v hv v' hv' ↦ ⟨fun hEq' ↦ ?_, hEq_imp v hv v' hv'⟩⟩
  · have hcast : (2 * (h : ℤ) + 1) ^ m = (((2 * (h : ℕ) + 1) ^ m : ℕ) : ℤ) := by push_cast; rfl
    linarith [le_abs_self (a' j), ha'bd j]
  · by_contra hne
    obtain ⟨r₁, hr₁⟩ :=
      List.getElem_of_mem ((hL_mem (dotN a v)).mpr (Finset.mem_image_of_mem _ hv))
    obtain ⟨r₂, hr₂⟩ :=
      List.getElem_of_mem ((hL_mem (dotN a v')).mpr (Finset.mem_image_of_mem _ hv'))
    have hv1 : dotN a' v = dotN a' (rep ⟨r₁, hr₁.1⟩) :=
      hEq_imp v hv _ (hrep_mem _) (hr₁.2.symm.trans (hrep_val ⟨r₁, hr₁.1⟩).symm)
    have hv2 : dotN a' v' = dotN a' (rep ⟨r₂, hr₂.1⟩) :=
      hEq_imp v' hv' _ (hrep_mem _) (hr₂.2.symm.trans (hrep_val ⟨r₂, hr₂.1⟩).symm)
    have hrne : (⟨r₁, hr₁.1⟩ : Fin L.length) ≠ ⟨r₂, hr₂.1⟩ := fun hEq ↦ by
      have : r₁ = r₂ := congrArg Fin.val hEq; subst this; exact hne (hr₁.2.symm.trans hr₂.2)
    rcases lt_or_gt_of_ne hrne with hlt | hlt
    · exact ne_of_lt (hrep_mono hlt) (hv1.symm.trans (hEq'.trans hv2))
    · exact ne_of_gt (hrep_mono hlt) (hv1.symm.trans (hEq'.trans hv2))

private lemma card_image_eq_of_eq_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {S : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    #(S.image f) = #(S.image g) := by
  classical
  refine Finset.card_bij (fun b hb ↦ g (Finset.mem_image.mp hb).choose)
    (fun _ hb ↦ Finset.mem_image_of_mem g (Finset.mem_image.mp hb).choose_spec.1)
    (fun b₁ hb₁ b₂ hb₂ hEq ↦ ?_) (fun c hc ↦ ?_)
  · have h1 := (Finset.mem_image.mp hb₁).choose_spec
    have h2 := (Finset.mem_image.mp hb₂).choose_spec
    rw [← h1.2, ← h2.2]; exact (h _ h1.1 _ h2.1).mpr hEq
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    have h1 := (Finset.mem_image.mp (Finset.mem_image_of_mem f hx)).choose_spec
    exact (h _ h1.1 _ hx).mp h1.2

private lemma pnatSumset_image_add_int (h : ℕ+) (A : Finset ℤ) (c : ℤ) :
    Finset.pnatSumset h (A.image (· + c)) = (Finset.pnatSumset h A).image (· + (h : ℤ) * c) := by
  induction h using PNat.recOn with
  | one => simp
  | succ n ih =>
    rw [Finset.pnatSumset_succ, Finset.pnatSumset_succ, ih]
    ext z; simp only [Finset.mem_add, Finset.mem_image, PNat.add_coe, PNat.one_coe, Nat.cast_add,
      Nat.cast_one]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x + (n : ℤ) * c, ⟨x, hx, rfl⟩, y + c, ⟨y, hy, rfl⟩, by ring⟩

private lemma restrictedSumset_image_add_int (h : ℕ+) (A : Finset ℤ) (c : ℤ) :
    Finset.restrictedSumset h (A.image (· + c)) =
      (Finset.restrictedSumset h A).image (· + (h : ℤ) * c) := by
  rw [Finset.restrictedSumset_eq_image_sum, Finset.restrictedSumset_eq_image_sum]
  ext z; simp only [Finset.mem_image, Finset.mem_powersetCard]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
    let S := T.image (· - c)
    have hSsub : S ⊆ A := fun x hx ↦ by
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hTsub hyT); simpa using ha
    have hScard : #S = (h : ℕ) := by
      rw [Finset.card_image_of_injective _ sub_left_injective, hTcard]
    refine ⟨∑ a ∈ S, a, ⟨S, ⟨hSsub, hScard⟩, rfl⟩, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ hEq ↦ sub_left_injective hEq), Finset.sum_sub_distrib,
      Finset.sum_const, hTcard, nsmul_eq_mul]; ring
  · rintro ⟨_, ⟨S, ⟨hSsub, hScard⟩, rfl⟩, rfl⟩
    refine ⟨S.image (· + c), ⟨Finset.image_subset_image hSsub,
      by rw [Finset.card_image_of_injective _ (add_left_injective c), hScard]⟩, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ hEq ↦ add_left_injective c hEq), Finset.sum_add_distrib,
      Finset.sum_const, hScard, nsmul_eq_mul]

private lemma mem_nsmul_insert_zero_iff {m : ℕ} (a : Fin m → ℤ) :
    ∀ (n : ℕ) (z : ℤ),
      z ∈ n • insert (0 : ℤ) (Finset.univ.image a) ↔
        ∃ v : Fin m → ℕ, ∑ j, v j ≤ n ∧ ∑ j, (v j : ℤ) * a j = z := by
  intro n; induction n with
  | zero =>
    intro z; simp only [zero_nsmul, Finset.mem_zero]
    refine ⟨fun hz ↦ ⟨0, by simp, by simp [hz]⟩, fun ⟨v, hv0, hsum⟩ ↦ ?_⟩
    have hv : ∀ j, v j = 0 := fun j ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hv0)
    simpa [hv] using hsum.symm
  | succ n ih =>
    intro z; rw [succ_nsmul, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, b, hb, rfl⟩
      obtain ⟨v, hv_le, rfl⟩ := (ih y).mp hy
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact ⟨v, Nat.le_succ_of_le hv_le, by simp⟩
      · obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hb'
        let v' : Fin m → ℕ := fun j ↦ v j + if j = j₀ then 1 else 0
        exact ⟨v', by have : ∑ j, v' j = (∑ j, v j) + 1 := by simp [v', Finset.sum_add_distrib]
                      omega, by simp [v', add_mul, Finset.sum_add_distrib]⟩
    · rintro ⟨v, hv_le, rfl⟩
      by_cases hlt : ∑ j, v j ≤ n
      · exact ⟨∑ j, (v j : ℤ) * a j, (ih _).mpr ⟨v, hlt, rfl⟩, 0, Finset.mem_insert_self _ _,
          add_zero _⟩
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, v j ≠ 0)
        let v' : Fin m → ℕ := fun j ↦ if j = j₀ then v j - 1 else v j
        have hsum_v' : ∑ j, v' j + 1 = ∑ j, v j := by
          have herase : ∑ j ∈ Finset.univ.erase j₀, v' j = ∑ j ∈ Finset.univ.erase j₀, v j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [v', (Finset.mem_erase.mp hj).1]
          rw [← Finset.add_sum_erase _ v' (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ v (Finset.mem_univ j₀), herase]
          dsimp only [v']; simp only [↓reduceIte]; omega
        have hdot_v' : (∑ j, (v' j : ℤ) * a j) + a j₀ = ∑ j, (v j : ℤ) * a j := by
          have herase : ∑ j ∈ Finset.univ.erase j₀, (v' j : ℤ) * a j =
              ∑ j ∈ Finset.univ.erase j₀, (v j : ℤ) * a j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [v', (Finset.mem_erase.mp hj).1]
          rw [← Finset.add_sum_erase _ (fun j ↦ (v' j : ℤ) * a j) (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ (fun j ↦ (v j : ℤ) * a j) (Finset.mem_univ j₀), herase]
          dsimp only [v']; simp only [↓reduceIte]
          have h1 : ((v j₀ - 1 : ℕ) : ℤ) = (v j₀ : ℤ) - 1 := by omega
          rw [h1]; ring
        exact ⟨∑ j, (v' j : ℤ) * a j, (ih _).mpr ⟨v', by omega, rfl⟩, a j₀,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ j₀)), hdot_v'⟩

private lemma pnatSumset_insert_zero_eq_image {m : ℕ} (h : ℕ+) (a : Fin m → ℤ) :
    Finset.pnatSumset h (insert (0 : ℤ) (Finset.univ.image a)) =
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 (h : ℕ)).filter
        (fun v ↦ ∑ j, v j ≤ (h : ℕ))).image (fun v ↦ ∑ j, (v j : ℤ) * a j) := by
  rw [Finset.pnatSumset_eq_nsmul]
  ext z; rw [mem_nsmul_insert_zero_iff, Finset.mem_image]
  refine ⟨fun ⟨v, hv, hsum⟩ ↦ ⟨v, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hv⟩, hv⟩, hsum⟩,
    fun ⟨v, hv, hsum⟩ ↦ ⟨v, (Finset.mem_filter.mp hv).2, hsum⟩⟩

private lemma restrictedSumset_insert_zero_eq_image {m : ℕ} (h : ℕ+) {a : Fin m → ℤ}
    (ha_inj : Function.Injective a) (ha_ne0 : ∀ j, a j ≠ 0) :
    Finset.restrictedSumset h (insert (0 : ℤ) (Finset.univ.image a)) =
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 (h : ℕ)).filter
        (fun v ↦ (∀ j, v j ≤ 1) ∧ (∑ j, v j = (h : ℕ) - 1 ∨ ∑ j, v j = (h : ℕ)))).image
          (fun v ↦ ∑ j, (v j : ℤ) * a j) := by
  classical
  rw [Finset.restrictedSumset_eq_image_sum]
  ext z; simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
    let J : Finset (Fin m) := Finset.univ.filter (fun j ↦ a j ∈ T)
    let v : Fin m → ℕ := fun j ↦ if j ∈ J then 1 else 0
    have hT_erase : T.erase 0 = J.image a := by
      ext y; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, J]
      refine ⟨fun ⟨hy0, hyT⟩ ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp (hTsub hyT) with rfl | hyim
        · exact (hy0 rfl).elim
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyim; exact ⟨j, hyT, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨ha_ne0 j, hj⟩
    have hv_sum : ∑ j, v j = #J := by simp [v]
    have hJ_card : #J = #(T.erase 0) := by
      rw [hT_erase, Finset.card_image_of_injective _ ha_inj]
    have hsum_eq : ∑ j, (v j : ℤ) * a j = ∑ x ∈ T, x := by
      have h1 : ∑ j, (v j : ℤ) * a j = ∑ j ∈ J, a j := by simp [v]
      have h2 : ∑ x ∈ J.image a, x = ∑ j ∈ J, a j :=
        Finset.sum_image (fun _ _ _ _ hEq ↦ ha_inj hEq)
      rw [h1, ← h2, ← hT_erase]
      by_cases h0 : (0 : ℤ) ∈ T
      · rw [← Finset.add_sum_erase _ _ h0, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    refine ⟨v, ⟨fun j ↦ ⟨Nat.zero_le _, by dsimp only [v]; split_ifs <;> [exact h.pos; omega]⟩,
      fun j ↦ by dsimp only [v]; split_ifs <;> omega, ?_⟩, hsum_eq⟩
    by_cases h0 : (0 : ℤ) ∈ T
    · left; rw [hv_sum, hJ_card, Finset.card_erase_of_mem h0, hTcard]
    · right; rw [hv_sum, hJ_card, Finset.erase_eq_of_notMem h0, hTcard]
  · rintro ⟨v, ⟨_, hv1, hvc⟩, rfl⟩
    let J : Finset (Fin m) := Finset.univ.filter (fun j ↦ v j = 1)
    have hv_char : ∀ j, v j = if j ∈ J then 1 else 0 := fun j ↦ by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hv1 j; split_ifs <;> omega
    have hJ_card : #J = ∑ j, v j := by
      conv_rhs => arg 2; ext j; rw [hv_char j]
      simp
    have hsum_J : ∑ j, (v j : ℤ) * a j = ∑ x ∈ J.image a, x := by
      rw [Finset.sum_image (fun _ _ _ _ hEq ↦ ha_inj hEq)]
      conv_lhs => arg 2; ext j; rw [hv_char j]
      simp
    have h0_not : (0 : ℤ) ∉ J.image a := fun h0 ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h0; exact ha_ne0 j hj
    rcases hvc with hlo | hhi
    · refine ⟨insert 0 (J.image a), ⟨Finset.insert_subset_insert 0
        (Finset.image_subset_image (Finset.subset_univ J)), ?_⟩,
        by rw [Finset.sum_insert h0_not, zero_add, hsum_J]⟩
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ ha_inj,
        hJ_card, hlo]
      have := h.pos; omega
    · refine ⟨J.image a, ⟨(Finset.image_subset_image (Finset.subset_univ J)).trans
        (Finset.subset_insert _ _), by rw [Finset.card_image_of_injective _ ha_inj, hJ_card, hhi]⟩,
        hsum_J.symm⟩

private lemma translate_to_insert_zero {k : ℕ} (hk : 2 ≤ k) {A : Finset ℤ} (hAcard : #A = k) :
    ∃ (c : ℤ) (a : Fin (k - 1) → ℤ),
      0 < a ⟨0, by omega⟩ ∧ StrictMono a ∧
      A.image (· + c) = insert 0 (Finset.univ.image a) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ := A.min' hAne
  let B := A.image (· + (-x₀))
  have hBcard : #B = (k - 1) + 1 := by
    rw [Finset.card_image_of_injective _ (add_left_injective (-x₀)), hAcard]; omega
  have h0B : (0 : ℤ) ∈ B := Finset.mem_image.mpr ⟨x₀, Finset.min'_mem A hAne, by ring⟩
  have hBnonneg : ∀ y ∈ B, 0 ≤ y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; have := Finset.min'_le A x hx; omega
  let e : Fin ((k - 1) + 1) ↪o ℤ := B.orderEmbOfFin hBcard
  have he0 : e 0 = 0 := by
    obtain ⟨i, hi⟩ : (0 : ℤ) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin B hBcard]; exact h0B
    have h0le : 0 ≤ e 0 := hBnonneg _ (Finset.orderEmbOfFin_mem B hBcard 0)
    have hle : e 0 ≤ e i := e.monotone (Fin.zero_le i)
    omega
  let a : Fin (k - 1) → ℤ := fun j ↦ e j.succ
  refine ⟨-x₀, a, by dsimp only [a]; rw [← he0]; exact e.strictMono (Fin.succ_pos _),
    fun i j hij ↦ e.strictMono (Fin.succ_lt_succ_iff.mpr hij), ?_⟩
  ext z
  rw [show z ∈ A.image (· + (-x₀)) ↔ z ∈ Set.range e from by
    change z ∈ B ↔ z ∈ Set.range e; rw [Finset.range_orderEmbOfFin B hBcard]; rfl]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact Fin.cases (Or.inl he0) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, he0⟩
    · exact ⟨j.succ, rfl⟩

private lemma compress_finset_of_multiplicity (h : ℕ+) {k : ℕ} (hk : 1 ≤ k)
    (F : Finset ℤ → Finset ℤ)
    (htrans : ∀ (A : Finset ℤ) (c : ℤ), #(F (A.image (· + c))) = #(F A))
    (S : Finset (Fin (k - 1) → ℕ)) (hS : ∀ v ∈ S, ∑ j, v j ≤ (h : ℕ))
    (hrep : ∀ a : Fin (k - 1) → ℤ, (∀ j, 0 < a j) → StrictMono a →
      F (insert 0 (Finset.univ.image a)) = S.image (fun v ↦ ∑ j, (v j : ℤ) * a j))
    {A : Finset ℤ} (hAcard : #A = k) :
    ∃ A' : Finset ℤ, A' ⊆ Finset.Icc 0 (((2 * (h : ℕ) + 1) ^ (k - 1) : ℕ) : ℤ) ∧
      #A' = k ∧ #(F A') = #(F A) := by
  by_cases hk1 : k = 1
  · subst hk1; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hAcard
    refine ⟨{0}, by simp, by simp, ?_⟩
    have h0 : ({x} : Finset ℤ).image (· + (-x)) = {0} := by simp
    rw [← h0, htrans]
  · obtain ⟨c, a, ha0, ha_mono, hAc⟩ := translate_to_insert_zero (by omega) hAcard
    obtain ⟨a', ha'0, ha'_mono, ha'_bd, ha'_eq⟩ :=
      compression_multiplicity_vectors (by omega) h S hS a ha0 ha_mono
    have ha_pos : ∀ j : Fin (k - 1), 0 < a j := fun j ↦
      lt_of_lt_of_le ha0 (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
    have ha'_pos : ∀ j : Fin (k - 1), 0 < a' j := fun j ↦
      lt_of_lt_of_le ha'0 (ha'_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
    let A' : Finset ℤ := insert 0 (Finset.univ.image a')
    have h0_not : (0 : ℤ) ∉ Finset.univ.image a' := fun h0 ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h0; linarith [ha'_pos j]
    refine ⟨A', ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzim
      · exact Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg _⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzim
        exact Finset.mem_Icc.mpr ⟨(ha'_pos j).le, ha'_bd j⟩
    · rw [Finset.card_insert_of_notMem h0_not,
        Finset.card_image_of_injective _ ha'_mono.injective, Finset.card_univ, Fintype.card_fin]
      omega
    · rw [← htrans A c, hAc, hrep a' ha'_pos ha'_mono, hrep a ha_pos ha_mono]
      exact card_image_eq_of_eq_iff ha'_eq

/-- Every `h`-fold sumset size `t ∈ Finset.sumsetSizeSet ℤ h k` (`k ≥ 1`) is realized by a
`k`-element subset of `[0, (2 * h + 1) ^ (k - 1)]`. -/
theorem exists_bounded_sumset_realization (h : ℕ+) {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ∈ Finset.sumsetSizeSet ℤ h k) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (((2 * (h : ℕ) + 1) ^ (k - 1) : ℕ) : ℤ) ∧
      #A = k ∧ #(Finset.pnatSumset h A) = t := by
  obtain ⟨A, hAcard, rfl⟩ := Finset.mem_sumsetSizeSet_iff.mp ht
  exact compress_finset_of_multiplicity h hk (Finset.pnatSumset h)
    (fun B c ↦ by rw [pnatSumset_image_add_int,
      Finset.card_image_of_injective _ (add_left_injective _)])
    ((Fintype.piFinset fun _ : Fin (k - 1) ↦ Finset.Icc 0 (h : ℕ)).filter
      (fun v ↦ ∑ j, v j ≤ (h : ℕ)))
    (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
    (fun a _ _ ↦ pnatSumset_insert_zero_eq_image h a) hAcard

/-- Every `h`-fold restricted sumset size `t ∈ Finset.restrictedSumsetSizeSet ℤ h k` (`k ≥ 1`) is
realized by a `k`-element subset of `[0, (2 * h + 1) ^ (k - 1)]`. -/
theorem exists_bounded_restrictedSumset_realization (h : ℕ+) {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ∈ Finset.restrictedSumsetSizeSet ℤ h k) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (((2 * (h : ℕ) + 1) ^ (k - 1) : ℕ) : ℤ) ∧
      #A = k ∧ #(Finset.restrictedSumset h A) = t := by
  obtain ⟨A, hAcard, rfl⟩ := Finset.mem_restrictedSumsetSizeSet_iff.mp ht
  exact compress_finset_of_multiplicity h hk (Finset.restrictedSumset h)
    (fun B c ↦ by rw [restrictedSumset_image_add_int,
      Finset.card_image_of_injective _ (add_left_injective _)])
    ((Fintype.piFinset fun _ : Fin (k - 1) ↦ Finset.Icc 0 (h : ℕ)).filter
      (fun v ↦ (∀ j, v j ≤ 1) ∧ (∑ j, v j = (h : ℕ) - 1 ∨ ∑ j, v j = (h : ℕ))))
    (fun _ hv ↦ by rcases (Finset.mem_filter.mp hv).2.2 with h1 | h2 <;> omega)
    (fun a hap ham ↦ restrictedSumset_insert_zero_eq_image h ham.injective fun j ↦ (hap j).ne')
    hAcard

/-- Every `t ∈ Finset.sumsetSizeSet ℤ h k` is realized by a `k`-element subset of
`[0, minRealizingBound h k]`. -/
theorem minRealizingBound_spec (h : ℕ+) (k : ℕ) :
    ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (minRealizingBound h k : ℤ) ∧
        #A = k ∧ #(Finset.pnatSumset h A) = t := by
  let S : Set ℕ := {N : ℕ | ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.pnatSumset h A) = t}
  change sInf S ∈ S
  refine Nat.sInf_mem ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun t ht ↦ ?_⟩
    obtain ⟨A, hA0, rfl⟩ := Finset.mem_sumsetSizeSet_iff.mp ht
    exact ⟨∅, Finset.empty_subset _, rfl, by rw [Finset.card_eq_zero.mp hA0]⟩
  · exact ⟨(2 * (h : ℕ) + 1) ^ (k - 1), fun _ ht ↦ exists_bounded_sumset_realization h hk ht⟩

/-- Characterization of upper bounds on `minRealizingBound h k`. -/
@[simp, grind =]
theorem minRealizingBound_le_iff {h : ℕ+} {k N : ℕ} :
    minRealizingBound h k ≤ N ↔
      ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
        ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.pnatSumset h A) = t :=
  ⟨fun hle t ht ↦
    let ⟨A, hsub, hcard, hsum⟩ := minRealizingBound_spec h k t ht
    ⟨A, hsub.trans (Finset.Icc_subset_Icc_right (Int.ofNat_le.mpr hle)), hcard, hsum⟩,
   minRealizingBound_le⟩

/-- Every `t ∈ Finset.restrictedSumsetSizeSet ℤ h k` is realized by a `k`-element subset of
`[0, minRealizingBoundRestricted h k]`. -/
theorem minRealizingBoundRestricted_spec (h : ℕ+) (k : ℕ) :
    ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (minRealizingBoundRestricted h k : ℤ) ∧
        #A = k ∧ #(Finset.restrictedSumset h A) = t := by
  let S : Set ℕ := {N : ℕ | ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧ #(Finset.restrictedSumset h A) = t}
  change sInf S ∈ S
  refine Nat.sInf_mem ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun t ht ↦ ?_⟩
    obtain ⟨A, hA0, rfl⟩ := Finset.mem_restrictedSumsetSizeSet_iff.mp ht
    exact ⟨∅, Finset.empty_subset _, rfl, by rw [Finset.card_eq_zero.mp hA0]⟩
  · exact ⟨(2 * (h : ℕ) + 1) ^ (k - 1),
      fun _ ht ↦ exists_bounded_restrictedSumset_realization h hk ht⟩

/-- Characterization of upper bounds on `minRealizingBoundRestricted h k`. -/
@[simp, grind =]
theorem minRealizingBoundRestricted_le_iff {h : ℕ+} {k N : ℕ} :
    minRealizingBoundRestricted h k ≤ N ↔
      ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ h k,
        ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ #A = k ∧
          #(Finset.restrictedSumset h A) = t :=
  ⟨fun hle t ht ↦
    let ⟨A, hsub, hcard, hsum⟩ := minRealizingBoundRestricted_spec h k t ht
    ⟨A, hsub.trans (Finset.Icc_subset_Icc_right (Int.ofNat_le.mpr hle)), hcard, hsum⟩,
   minRealizingBoundRestricted_le⟩

private lemma two_mul_add_one_pow_lt (h : ℕ+) (m : ℕ) :
    (2 * (h : ℕ) + 1) ^ m < 4 * (4 * (h : ℕ)) ^ m := by
  have hle : (2 * (h : ℕ) + 1) ^ m ≤ (4 * (h : ℕ)) ^ m :=
    Nat.pow_le_pow_left (by have := h.pos; omega) m
  have hpos : 0 < (4 * (h : ℕ)) ^ m := Nat.pow_pos (by have := h.pos; omega)
  omega

/-- **Kravitz–Nathanson upper bound on minimal realizing boxes**: for all `h : ℕ+` and `k ≥ 1`,
`minRealizingBound h k < 4 * (4 * h) ^ (k - 1)`. -/
theorem theorem9_kravitz_nathanson_bound (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    minRealizingBound h k < 4 * (4 * (h : ℕ)) ^ (k - 1) :=
  lt_of_le_of_lt (minRealizingBound_le fun _ ht ↦ exists_bounded_sumset_realization h hk ht)
    (two_mul_add_one_pow_lt h (k - 1))

/-- **Kravitz–Nathanson upper bound for restricted sumsets**: for all `h : ℕ+` and `k ≥ 1`,
`minRealizingBoundRestricted h k < 4 * (4 * h) ^ (k - 1)`. -/
theorem theorem9_restricted_bound (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    minRealizingBoundRestricted h k < 4 * (4 * (h : ℕ)) ^ (k - 1) :=
  lt_of_le_of_lt
    (minRealizingBoundRestricted_le fun _ ht ↦ exists_bounded_restrictedSumset_realization h hk ht)
    (two_mul_add_one_pow_lt h (k - 1))

/-- Specialization of the minimal realizing box bound at `k = 4`:
`minRealizingBound h 4 < 256 * h ^ 3` for all `h : ℕ+`. -/
theorem theorem9_example_k4 (h : ℕ+) : minRealizingBound h 4 < 256 * (h : ℕ) ^ 3 := by
  have hbd := theorem9_kravitz_nathanson_bound h (k := 4) (by omega)
  rwa [show 4 * (4 * (h : ℕ)) ^ (4 - 1) = 256 * (h : ℕ) ^ 3 by ring] at hbd

/-- Specialization of the minimal realizing box bound at `h = 4`:
`minRealizingBound 4 k < 4 ^ (2 * k - 1)` for all `k ≥ 1`. -/
theorem theorem9_example_h4 {k : ℕ} (hk : 1 ≤ k) : minRealizingBound 4 k < 4 ^ (2 * k - 1) := by
  have hbd := theorem9_kravitz_nathanson_bound 4 hk
  have heq : 4 * (4 * ((4 : ℕ+) : ℕ)) ^ (k - 1) = 4 ^ (2 * k - 1) := by
    calc 4 * (4 * ((4 : ℕ+) : ℕ)) ^ (k - 1)
        = 4 ^ 1 * (4 ^ 2) ^ (k - 1) := by norm_num
      _ = 4 ^ (1 + 2 * (k - 1)) := by rw [← pow_mul, ← pow_add]
      _ = 4 ^ (2 * k - 1) := by congr 1; omega
  rwa [heq] at hbd

end ComplexityBounds

/-! ### 2. Sumset size races and exact sumset differences -/

section SumsetRaces

/-- Two tuples in linear orders have identical canonical order-type rank tuples if and only if they
have the same relative order type. -/
theorem orderTypeRank_eq_iff_hasSameOrderType {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} {u : Fin n → α} {v : Fin n → β} :
    Fin.orderTypeRank u = Fin.orderTypeRank v ↔ Fin.HasSameOrderType u v := by
  refine ⟨fun hEq ↦ (Fin.hasSameOrderType_orderTypeRank u).symm.trans
      (hEq ▸ Fin.hasSameOrderType_orderTypeRank v), fun hord ↦ funext fun i ↦ ?_⟩
  rw [Fin.orderTypeRank_def, Fin.orderTypeRank_def]
  congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hord.lt_iff j i

private lemma pnatSumset_succ_eq_nsmul {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (n : ℕ) (A : Finset X) :
    Finset.pnatSumset ⟨n + 1, Nat.succ_pos _⟩ A = (n + 1) • A :=
  Finset.pnatSumset_eq_nsmul ⟨n + 1, Nat.succ_pos _⟩ A

private lemma set_pnatSumset_succ_eq_sumsetNsmul {X : Type*} [AddCommMonoid X]
    (n : ℕ) (S : Set X) :
    Set.pnatSumset ⟨n + 1, Nat.succ_pos _⟩ S = Set.sumsetNsmul (n + 1) S :=
  Set.pnatSumset_eq_sumsetNsmul ⟨n + 1, Nat.succ_pos _⟩ S

/-- **Kravitz all-horizon sumset size race theorem**: for any `n, H : ℕ`, any finite sequence of
positive-integer `n`-tuples `τ : Fin H → Fin n → ℕ+`, and any asymptotic tuple `τ_inf : Fin n → ℕ+`,
there exist nonempty finite sets `A : Fin n → Finset ℤ` whose `h`-fold sumset size tuples match
the relative order type and rank tuple of `τ h` for `1 ≤ h ≤ H` and of `τ_inf` for all `h > H`. -/
theorem theorem10_kravitz_sumset_race {n H : ℕ} (τ : Fin H → Fin n → ℕ+) (τ_inf : Fin n → ℕ+) :
    ∃ A : Fin n → Finset ℤ, (∀ i, (A i).Nonempty) ∧
      (∀ h : Fin H,
        Fin.HasSameOrderType
          (fun i ↦ #(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i))) (τ h) ∧
        Fin.orderTypeRank
          (fun i ↦ #(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i))) =
            Fin.orderTypeRank (τ h)) ∧
      (∀ h : ℕ+, H < (h : ℕ) →
        Fin.HasSameOrderType (fun i ↦ #(Finset.pnatSumset h (A i))) τ_inf ∧
        Fin.orderTypeRank (fun i ↦ #(Finset.pnatSumset h (A i))) = Fin.orderTypeRank τ_inf) := by
  obtain ⟨A, hne, hfin, hinf⟩ := Finset.kravitz_sumset_race τ τ_inf
  refine ⟨A, hne, fun h ↦ ?_, fun h hh ↦ ?_⟩
  · have hord : Fin.HasSameOrderType
        (fun i ↦ #(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i))) (τ h) := by
      simpa only [pnatSumset_succ_eq_nsmul] using hfin h
    exact ⟨hord, orderTypeRank_eq_iff_hasSameOrderType.mpr hord⟩
  · have hord : Fin.HasSameOrderType (fun i ↦ #(Finset.pnatSumset h (A i))) τ_inf := by
      simpa only [Finset.pnatSumset_eq_nsmul] using hinf (h : ℕ) hh
    exact ⟨hord, orderTypeRank_eq_iff_hasSameOrderType.mpr hord⟩

/-- **Sign-prescribed two-set sumset race**: for any finite sequence `ε : Fin H → ℤ`, there exist
nonempty finite sets `A, B : Finset ℤ` such that `|hA| - |hB|` has the same sign as `ε h` for all
`h : Fin H`. -/
theorem corollary1_sign_sumset_race {H : ℕ} (ε : Fin H → ℤ) :
    ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧
      ∀ h : Fin H,
        Int.sign ((#(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ A) : ℤ) -
          (#(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ B) : ℤ)) = Int.sign (ε h) := by
  let τ : Fin H → Fin 2 → ℕ+ := fun h ↦
    ![⟨(Int.sign (ε h) + 2).toNat, by
        rcases lt_trichotomy (ε h) 0 with h1 | h1 | h1
        · rw [Int.sign_eq_neg_one_of_neg h1]; norm_num
        · rw [h1]; decide
        · rw [Int.sign_eq_one_of_pos h1]; norm_num⟩, ⟨2, by norm_num⟩]
  obtain ⟨C, hne, hfin, _⟩ := theorem10_kravitz_sumset_race τ (fun _ ↦ 1)
  refine ⟨C 0, C 1, hne 0, hne 1, fun h ↦ ?_⟩
  have hord := (hfin h).1
  set a : ℕ := #(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (C 0))
  set b : ℕ := #(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (C 1))
  have hle : a ≤ b ↔ τ h 0 ≤ τ h 1 := hord 0 1
  have hge : b ≤ a ↔ τ h 1 ≤ τ h 0 := hord 1 0
  rcases lt_trichotomy (ε h) 0 with hneg | hzero | hpos
  · have hsign : Int.sign (ε h) = -1 := Int.sign_eq_neg_one_of_neg hneg
    have hab : a ≤ b := hle.mpr (by simp [τ, hsign])
    have hba : ¬ (b ≤ a) := mt hge.mp (by simp [τ, hsign])
    rw [hsign, Int.sign_eq_neg_one_of_neg (by omega)]
  · have hsign : Int.sign (ε h) = 0 := by rw [hzero]; rfl
    have hab : a ≤ b := hle.mpr (by simp [τ, hsign])
    have hba : b ≤ a := hge.mpr (by simp [τ, hsign])
    rw [hsign, show a = b by omega, sub_self]; rfl
  · have hsign : Int.sign (ε h) = 1 := Int.sign_eq_one_of_pos hpos
    have hab : ¬ (a ≤ b) := mt hle.mp (by simp [τ, hsign])
    have hba : b ≤ a := hge.mpr (by simp [τ, hsign])
    rw [hsign, Int.sign_eq_one_of_pos (by omega)]

/-- **Haar-measure sumset race in non-torsion LCA groups**: in any locally compact Hausdorff
topological abelian group `G` containing an element of infinite order with Haar measure `μ`, any
finite sequence of positive-integer `n`-tuples `u : Fin H → Fin n → ℕ+` is realized by the order
type ranks of `(μ (h A_1), …, μ (h A_n))` for open, measurable, nonempty, finite-measure subsets
`A i ⊆ G`. -/
theorem theorem11_lca_haar_sumset_race {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsAddHaarMeasure]
    (hnt : ∃ g : G, addOrderOf g = 0) {n H : ℕ} (u : Fin H → Fin n → ℕ+) :
    ∃ A : Fin n → Set G, (∀ i, MeasurableSet (A i)) ∧ (∀ i, IsOpen (A i)) ∧
      (∀ i, (A i).Nonempty) ∧ (∀ i, μ (A i) < ⊤) ∧
      ∀ h : Fin H,
        Fin.orderTypeRank (fun i ↦ μ (Set.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i))) =
          Fin.orderTypeRank (u h) := by
  obtain ⟨A, hopen, hmeas, hne, hfin, hrace⟩ :=
    MeasureTheory.lca_nonTorsion_haar_sumset_race μ hnt u
  refine ⟨A, hmeas, hopen, hne, hfin, fun h ↦ ?_⟩
  exact orderTypeRank_eq_iff_hasSameOrderType.mpr <| by
    simpa only [set_pnatSumset_succ_eq_sumsetNsmul] using hrace h

/-- **Fox–Kravitz–Zhang exact integer sumset difference theorem**: for any finite integer sequence
`t : Fin H → ℤ`, there exist nonempty finite sets `A, B : Finset ℤ` such that
`|hA| - |hB| = t h` for all `h : Fin H`. -/
theorem theorem12_fox_kravitz_zhang {H : ℕ} (t : Fin H → ℤ) :
    ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧
      ∀ h : Fin H,
        (#(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ A) : ℤ) -
          (#(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ B) : ℤ) = t h := by
  obtain ⟨A, B, hA, hB, hdiff⟩ := Finset.fox_kravitz_zhang t
  exact ⟨A, B, hA, hB, fun h ↦ by simpa only [pnatSumset_succ_eq_nsmul] using hdiff h⟩

private lemma pnatSumset_image_zsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    (h : ℕ+) (g : G) (A : Finset ℤ) :
    Finset.pnatSumset h (A.image (fun k : ℤ ↦ k • g)) =
      (Finset.pnatSumset h A).image (fun k : ℤ ↦ k • g) := by
  induction h using PNat.recOn with
  | one => simp
  | succ n ih =>
    rw [Finset.pnatSumset_succ, Finset.pnatSumset_succ, ih]
    ext z; simp only [Finset.mem_add, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, add_zsmul g x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x • g, ⟨x, hx, rfl⟩, y • g, ⟨y, hy, rfl⟩, (add_zsmul g x y).symm⟩

private lemma zsmul_injective_of_addOrderOf_zero {G : Type*} [AddCommGroup G] {g : G}
    (hg : addOrderOf g = 0) : Function.Injective (fun k : ℤ ↦ k • g) := by
  intro k₁ k₂ hEq; dsimp only at hEq
  by_contra hne
  have hsub : (k₁ - k₂) • g = 0 := by rw [sub_zsmul, hEq, add_neg_cancel]
  have hnat : (k₁ - k₂).natAbs • g = 0 := by
    rcases Int.natAbs_eq (k₁ - k₂) with h | h
    · simpa [← natCast_zsmul, ← h] using hsub
    · have : -(((k₁ - k₂).natAbs : ℤ) • g) = 0 := by rw [← neg_zsmul, ← h]; exact hsub
      simpa [← natCast_zsmul] using neg_eq_zero.mp this
  exact addOrderOf_eq_zero_iff'.mp hg _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hnat

/-- **Fox–Kravitz–Zhang exact sumset differences in non-torsion abelian groups**: in any additive
abelian group `G` containing an element of infinite order, every finite integer sequence
`t : Fin H → ℤ` is realized as `|hA| - |hB| = t h` by nonempty finite subsets `A, B : Finset G`. -/
theorem theorem12_fox_kravitz_zhang_group {G : Type*} [AddCommGroup G] [DecidableEq G]
    (hnt : ∃ g : G, addOrderOf g = 0) {H : ℕ} (t : Fin H → ℤ) :
    ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧
      ∀ h : Fin H,
        (#(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ A) : ℤ) -
          (#(Finset.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ B) : ℤ) = t h := by
  obtain ⟨g, hg⟩ := hnt
  have hinj := zsmul_injective_of_addOrderOf_zero hg
  obtain ⟨A₀, B₀, hA₀, hB₀, hdiff⟩ := theorem12_fox_kravitz_zhang t
  refine ⟨A₀.image (· • g), B₀.image (· • g), hA₀.image _, hB₀.image _, fun h ↦ ?_⟩
  let hp : ℕ+ := ⟨h.1 + 1, Nat.succ_pos _⟩
  change (#(Finset.pnatSumset hp (A₀.image (· • g))) : ℤ) -
    (#(Finset.pnatSumset hp (B₀.image (· • g))) : ℤ) = t h
  rw [pnatSumset_image_zsmul hp g A₀, pnatSumset_image_zsmul hp g B₀,
    Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  exact hdiff h

end SumsetRaces

/-! ### 3. Lebesgue measurable sets and telescoping differences -/

section LebesgueDifferences

private lemma Icc_add_Icc_real {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d) := by
  ext z; simp only [Set.mem_add, Set.mem_Icc]
  refine ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, h⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ?_⟩
  by_cases hz : z ≤ b + c
  · exact ⟨z - c, ⟨by linarith, by linarith⟩, c, ⟨le_rfl, hcd⟩, by ring⟩
  · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by linarith, by linarith⟩, by ring⟩

private lemma sumsetNsmul_biUnion_Icc {L ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℤ) :
    ∀ k : ℕ, 1 ≤ k →
      Set.sumsetNsmul k (⋃ b ∈ S, Set.Icc (L * (b : ℝ)) (L * (b : ℝ) + ε)) =
        ⋃ s ∈ k • S, Set.Icc (L * (s : ℝ)) (L * (s : ℝ) + (k : ℝ) * ε) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Set.sumsetNsmul_succ, ih, succ_nsmul]
    ext z; simp only [Set.mem_add, Set.mem_iUnion, exists_prop, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨s, hs, hx⟩, y, ⟨b, hb, hy⟩, rfl⟩
      refine ⟨s + b, ⟨s, hs, b, hb, rfl⟩, ?_⟩
      have hxy : x + y ∈ Set.Icc (L * (s : ℝ) + L * (b : ℝ))
          (L * (s : ℝ) + (n : ℝ) * ε + (L * (b : ℝ) + ε)) := by
        rw [← Icc_add_Icc_real (by nlinarith) (by linarith)]; exact Set.add_mem_add hx hy
      simpa only [Int.cast_add, Nat.cast_add, Nat.cast_one, mul_add, add_mul, one_mul,
        show L * (s : ℝ) + (n : ℝ) * ε + (L * (b : ℝ) + ε) =
          L * (s : ℝ) + L * (b : ℝ) + ((n : ℝ) * ε + ε) by ring] using hxy
    · rintro ⟨_, ⟨s, hs, b, hb, rfl⟩, hz⟩
      have hz' : z ∈ Set.Icc (L * (s : ℝ)) (L * (s : ℝ) + (n : ℝ) * ε) +
          Set.Icc (L * (b : ℝ)) (L * (b : ℝ) + ε) := by
        rw [Icc_add_Icc_real (by nlinarith) (by linarith)]
        simpa only [Int.cast_add, Nat.cast_add, Nat.cast_one, mul_add, add_mul, one_mul,
          show L * (s : ℝ) + (n : ℝ) * ε + (L * (b : ℝ) + ε) =
            L * (s : ℝ) + L * (b : ℝ) + ((n : ℝ) * ε + ε) by ring] using hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz'
      exact ⟨x, ⟨s, hs, hx⟩, y, ⟨b, hb, hy⟩, rfl⟩

/-- **Prescribed commensurable Lebesgue-measure sumset differences**: for any `n, H : ℕ`, any
integer table `m : Fin H → Fin n → ℤ`, and any `θ > 0`, there exist Lebesgue-measurable subsets
`A : Fin (n + 1) → Set ℝ` whose `h`-fold sumsets all have finite Lebesgue measure and satisfy
`volume.real (h A_i) - volume.real (h A_{i + 1}) = θ * m h i` for all `h : Fin H` and `i : Fin n`.
-/
theorem theorem13_lebesgue_sumset_differences {n H : ℕ} (m : Fin H → Fin n → ℤ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : Fin (n + 1) → Set ℝ,
      (∀ i, MeasurableSet (A i)) ∧
      (∀ i, ∀ h : Fin H,
        MeasureTheory.volume (Set.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i)) ≠ ⊤) ∧
      ∀ (h : Fin H) (i : Fin n),
        MeasureTheory.volume.real (Set.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i.castSucc)) -
          MeasureTheory.volume.real (Set.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i.succ)) =
            θ * (m h i : ℝ) := by
  let F : ℕ := H.factorial
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos H)
  let ε : ℝ := θ / (F : ℝ)
  have hε_pos : 0 < ε := div_pos hθ hF_pos
  let L : ℝ := ((H + 1 : ℕ) : ℝ) * ε
  have hL_pos : 0 < L := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos H)) hε_pos
  let t : Fin H → Fin n → ℤ := fun h i ↦ ((F / (h.1 + 1) : ℕ) : ℤ) * m h i
  obtain ⟨B, _, hBdiff⟩ := Finset.fox_kravitz_zhang_n t
  let A : Fin (n + 1) → Set ℝ :=
    fun i ↦ ⋃ b ∈ B i, Set.Icc (L * (b : ℝ)) (L * (b : ℝ) + ε)
  have hvol : ∀ (i : Fin (n + 1)) (h : Fin H),
      MeasureTheory.volume (Set.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A i)) =
        (#((h.1 + 1) • B i) : ℝ≥0∞) * ENNReal.ofReal (((h.1 + 1 : ℕ) : ℝ) * ε) := fun i h ↦ by
    rw [set_pnatSumset_succ_eq_sumsetNsmul,
      sumsetNsmul_biUnion_Icc hε_pos.le (B i) (h.1 + 1) (Nat.succ_pos h.1)]
    have hdisj : Set.PairwiseDisjoint (↑((h.1 + 1) • B i) : Set ℤ)
        (fun s ↦ Set.Icc (L * (s : ℝ)) (L * (s : ℝ) + ((h.1 + 1 : ℕ) : ℝ) * ε)) := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro z ⟨hz1l, hz1r⟩ ⟨hz2l, hz2r⟩
      have hlen_lt : ((h.1 + 1 : ℕ) : ℝ) * ε < L :=
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ h.2)) hε_pos
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (s₁ : ℝ) + 1 ≤ (s₂ : ℝ) := by exact_mod_cast (show s₁ + 1 ≤ s₂ by omega)
        nlinarith
      · have hle : (s₂ : ℝ) + 1 ≤ (s₁ : ℝ) := by exact_mod_cast (show s₂ + 1 ≤ s₁ by omega)
        nlinarith
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Icc)]
    simp [Real.volume_Icc]
  refine ⟨A, fun i ↦ MeasurableSet.biUnion (B i).countable_toSet fun _ _ ↦ measurableSet_Icc,
    fun i h ↦ by rw [hvol i h]
                 exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
    fun h i ↦ ?_⟩
  have hreal : ∀ j : Fin (n + 1),
      MeasureTheory.volume.real (Set.pnatSumset ⟨h.1 + 1, Nat.succ_pos _⟩ (A j)) =
        (#((h.1 + 1) • B j) : ℝ) * (((h.1 + 1 : ℕ) : ℝ) * ε) := fun j ↦ by
    rw [MeasureTheory.Measure.real, hvol j h, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hε_pos.le)]
  rw [hreal i.castSucc, hreal i.succ, ← sub_mul,
    show (#((h.1 + 1) • B i.castSucc) : ℝ) - (#((h.1 + 1) • B i.succ) : ℝ) = (t h i : ℝ) by
      exact_mod_cast hBdiff h i]
  have hdvd : (h.1 + 1) ∣ F := Nat.dvd_factorial (Nat.succ_pos h.1) (Nat.succ_le_of_lt h.2)
  have hmulF : ((h.1 + 1 : ℕ) : ℝ) * ((F / (h.1 + 1) : ℕ) : ℝ) = (F : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hF_ne : (F : ℝ) ≠ 0 := hF_pos.ne'
  dsimp only [t, ε]; rw [Int.cast_mul, Int.cast_natCast]
  calc ((F / (h.1 + 1) : ℕ) : ℝ) * (m h i : ℝ) * (((h.1 + 1 : ℕ) : ℝ) * (θ / (F : ℝ)))
      = (((h.1 + 1 : ℕ) : ℝ) * ((F / (h.1 + 1) : ℕ) : ℝ)) * (θ / (F : ℝ)) * (m h i : ℝ) := by ring
    _ = (F : ℝ) * (θ / (F : ℝ)) * (m h i : ℝ) := by rw [hmulF]
    _ = θ * (m h i : ℝ) := by field_simp [hF_ne]

/-- **Telescoping identity for pairwise differences**: for any real sequence `f : Fin (n + 1) → ℝ`
and indices `j ≤ k`, `f j - f k` equals the sum of successive differences
`f i.castSucc - f i.succ` over all `i : Fin n` with `j ≤ i < k`. -/
theorem theorem13_telescoping_differences {n : ℕ} (f : Fin (n + 1) → ℝ)
    {j k : Fin (n + 1)} (hjk : j ≤ k) :
    f j - f k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 < k.1),
        (f i.castSucc - f i.succ) := by
  obtain ⟨kval, hk_lt⟩ := k
  have hjk' : j.1 ≤ kval := hjk
  clear hjk
  induction kval, hjk' using Nat.le_induction with
  | base =>
    rw [show (⟨j.1, hk_lt⟩ : Fin (n + 1)) = j from Fin.ext rfl, sub_self]
    have hempty : Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 < j.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hempty, Finset.sum_empty]
  | succ r hr ih =>
    let i₀ : Fin n := ⟨r, by omega⟩
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 < r + 1) =
        insert i₀ (Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 < r)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]; omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 < r) := by simp [i₀]
    rw [hfilt, Finset.sum_insert hi₀_not, ← ih (by omega)]
    rw [show i₀.castSucc = ⟨r, by omega⟩ from Fin.ext rfl,
      show i₀.succ = ⟨r + 1, hk_lt⟩ from Fin.ext rfl]; ring

end LebesgueDifferences

end Papers.arxiv_2603_15556
