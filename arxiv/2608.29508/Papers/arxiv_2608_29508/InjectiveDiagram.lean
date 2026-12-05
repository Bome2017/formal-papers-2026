module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.Defs
public import PaperLib.FieldTheory.FunctionField.HigherGonality

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Injective Zero Diagram for AJ-Gorenstein One-Point Codes

Formalization of Sections 4.1–4.3 of `arXiv:2608.29508v1` on the injective zero diagram
`(M_{j, s})_{λ_j < n, 1 ≤ s ≤ j + 1}` of an AJ-Gorenstein triple `(F / k, Q, P)`: zero rows,
coweight–weight complementarity `d_s(C_j) = |ι| - M_{j, s}`, vanishing sets, point separation,
Cartesian affine profiles, and higher-gonality bounds.

## Main declarations

* `Papers.arxiv_2608_29508.zeroRow`, `Papers.arxiv_2608_29508.injectiveZeroDiagramCells`,
  `Papers.arxiv_2608_29508.fullZeroDiagramCells`,
  `Papers.arxiv_2608_29508.generalizedHammingWeight_nongapCode_eq_card_sub`,
  `Papers.arxiv_2608_29508.vanishingSet`,
  `Papers.arxiv_2608_29508.zeroRowEntry_eq_sSup_ncard_vanishingSet`,
  `Papers.arxiv_2608_29508.exists_subspace_ncard_vanishingSet_eq_zeroRowEntry`: zero rows,
  diagram cells, and the geometric vanishing-set characterization.
* `Papers.arxiv_2608_29508.SeparatesPoints`, `Papers.arxiv_2608_29508.coordMap`,
  `Papers.arxiv_2608_29508.zeroRowEntry_diag_eq_zero`,
  `Papers.arxiv_2608_29508.zeroRowEntry_sub_diag_eq_one_of_separatesPoints`,
  `Papers.arxiv_2608_29508.sub_le_zeroRowEntry`,
  `Papers.arxiv_2608_29508.zeroRowEntry_eq_mul_pow_of_surjective_coordMap`,
  `Papers.arxiv_2608_29508.zeroRowEntry_le_sub_higherGonality`,
  `Papers.arxiv_2608_29508.higherGonality_sub_one_le_sub_zeroRowEntry`: point separation,
  boundary entries, row-minimum bound, Cartesian affine profile, and higher-gonality bounds.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Sections 4.1–4.3):
  `\label{def:maximum-zero-numbers}`, `\eqref{eq:lower-zero-identity}`,
  `\eqref{eq:row-minimum}`,
  `\label{thm:higher-rational-gonality}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory

section Helpers

private lemma sum_smul_add_sum_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {s t : ℕ} (w : Fin s → k) (c : Fin s → k) (A : Fin s → Fin t → k) (u₀ : V) (f : Fin t → V) :
    ∑ m : Fin s, w m • (c m • u₀ + ∑ l : Fin t, A m l • f l) =
      (∑ m : Fin s, w m * c m) • u₀ + ∑ l : Fin t, (∑ m : Fin s, w m * A m l) • f l := by
  simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]; congr 1
  · rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ (mul_smul _ _ _).symm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ (mul_smul _ _ _).symm

private lemma surjective_mulVecLin_of_transpose_injective {k : Type*} [Field k] {s t : ℕ}
    (A : Fin s → Fin t → k)
    (hAT : ∀ w : Fin s → k, (∀ l : Fin t, ∑ m : Fin s, w m * A m l = 0) → w = 0) :
    Function.Surjective (Matrix.of A).mulVecLin := by
  refine LinearIndependent.mulVec_surjective ?_
  rw [Fintype.linearIndependent_iff]; intro w hw
  exact funext_iff.mp (hAT w fun l ↦ by
    have hwl := congrFun hw l; simpa [Matrix.row, Finset.sum_apply, mul_comm] using hwl)

private lemma card_preimage_affine_eq_mul_pow {ι k : Type*} [Fintype ι] [Field k] [Fintype k]
    [DecidableEq k] {s t ρ : ℕ} (hst : s ≤ t) (ψ : ι → (Fin t → k))
    (hfib : ∀ y : Fin t → k, (Finset.univ.filter fun i ↦ ψ i = y).card = ρ)
    (L : (Fin t → k) →ₗ[k] (Fin s → k)) (hL_surj : Function.Surjective L) (c : Fin s → k) :
    (Finset.univ.filter fun i : ι ↦ ∀ m : Fin s, L (ψ i) m + c m = 0).card =
      ρ * (Fintype.card k) ^ (t - s) := by
  have hker_dim : Module.finrank k (LinearMap.ker L) = t - s := by
    have hrn := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn; omega
  obtain ⟨y₀, hy₀⟩ := hL_surj (-c)
  let Sol : Finset (Fin t → k) :=
    Finset.univ.filter fun y : Fin t → k ↦ ∀ m : Fin s, L y m + c m = 0
  let e : LinearMap.ker L ≃ Sol :=
    { toFun := fun z ↦ ⟨y₀ + z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ by
        have hy₀m := congrFun hy₀ m; simp only [Pi.neg_apply] at hy₀m
        rw [map_add, Pi.add_apply, hy₀m, LinearMap.mem_ker.mp z.2, Pi.zero_apply,
          add_zero, neg_add_cancel]⟩⟩
      invFun := fun y ↦ ⟨y.1 - y₀, LinearMap.mem_ker.mpr (funext fun m ↦ by
        have hy₀m := congrFun hy₀ m; simp only [Pi.neg_apply] at hy₀m
        rw [map_sub, Pi.sub_apply, hy₀m, sub_neg_eq_add]; exact (Finset.mem_filter.mp y.2).2 m)⟩
      left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left y₀ z.1),
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel y₀ y.1) }
  have hSol_card : Sol.card = (Fintype.card k) ^ (t - s) := by
    let eK := (Module.finBasisOfFinrankEq k (LinearMap.ker L) hker_dim).repr.trans
      (Finsupp.linearEquivFunOnFinite k k (Fin (t - s)))
    rw [← Fintype.card_coe Sol, Fintype.card_congr (e.symm.trans eK.toEquiv),
      Fintype.card_pi]; simp
  let S_i := Finset.univ.filter fun i : ι ↦ ∀ m : Fin s, L (ψ i) m + c m = 0
  rw [Finset.card_eq_sum_card_fiberwise (s := S_i) (t := Sol) (f := ψ)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)]
  have hterm : ∀ y ∈ Sol, (S_i.filter fun i ↦ ψ i = y).card = ρ := fun y hy ↦ by
    have heq : S_i.filter (fun i ↦ ψ i = y) = Finset.univ.filter (fun i ↦ ψ i = y) := by
      ext i; simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩⟩
    rw [heq, hfib y]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hSol_card, mul_comm]

end Helpers

/-! ### Coweights, zero rows, and geometric characterization -/

section ZeroRowsAndVanishing

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- The range of `onePointEvalLinearMap` at the `j`-th nongap `λ_j` equals `nongapCode`. -/
theorem range_onePointEvalLinearMap_nongap (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (j : ℕ) :
    LinearMap.range (onePointEvalLinearMap Q P hP hPQ (Q.weierstrassNongap j)) =
      nongapCode Q P hP hPQ j := by
  rw [nongapCode_def, onePointCode_def, Divisor.goppaEvalCode_def, onePointEvalLinearMap_def]

/-- Evaluating the constant function `1 ∈ L(h Q)` (`0 ≤ h`) at any evaluation point gives `1`. -/
theorem onePointEvalLinearMap_one (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) {h : ℤ} (hh : 0 ≤ h) (i : ι) :
    onePointEvalLinearMap Q P hP hPQ h ⟨1, one_mem_riemannRochSpace_onePointDivisor Q hh⟩ i =
      1 := by
  rw [onePointEvalLinearMap_apply]
  have hone : (⟨(1 : F), Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_onePointDivisor_of_ne (hPQ i) h)
      (one_mem_riemannRochSpace_onePointDivisor Q hh)⟩ : (P i).integers) =
      algebraMap k (P i).integers 1 := Subtype.ext (by simp)
  rw [hone, Place.evalAtRational_algebraMap]

/-- The `j`-th zero row `M_j = (M_{j, 1}, ..., M_{j, k_j})` of the zero diagram. -/
noncomputable def zeroRow (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (j : ℕ) :
    Fin (Module.finrank k (nongapCode Q P hP hPQ j)) → ℕ :=
  fun s ↦ zeroRowEntry Q P hP hPQ j (s.1 + 1)

/-- Definitional formula for `zeroRow`. -/
theorem zeroRow_def (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (j : ℕ) :
    zeroRow Q P hP hPQ j = fun s ↦ zeroRowEntry Q P hP hPQ j (s.1 + 1) := rfl

/-- Coordinatewise application formula for `zeroRow`. -/
@[simp, grind =]
theorem zeroRow_apply (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (j : ℕ) (s : Fin (Module.finrank k (nongapCode Q P hP hPQ j))) :
    zeroRow Q P hP hPQ j s = zeroRowEntry Q P hP hPQ j (s.1 + 1) := rfl

/-- Complementarity between generalized Hamming weights and zero-row entries along every nongap
code `C_j = C_X(λ_j Q)`: `d_s(C_j) = |ι| - M_{j, s}` for `s ≤ dim C_j`. -/
theorem generalizedHammingWeight_nongapCode_eq_card_sub [Fintype ι] (Q : Place k F)
    (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (j s : ℕ)
    (hs : s ≤ Module.finrank k (nongapCode Q P hP hPQ j)) :
    generalizedHammingWeight (nongapCode Q P hP hPQ j) s =
      Fintype.card ι - zeroRowEntry Q P hP hPQ j s := by
  have h := generalizedHammingWeight_add_generalizedCoweight (nongapCode Q P hP hPQ j) hs
  rw [zeroRowEntry_def]; omega

/-- The index set `{(j, s) ∈ ℕ × ℕ | λ_j < n ∧ 1 ≤ s ≤ j + 1}` of the injective zero diagram. -/
def injectiveZeroDiagramCells (Q : Place k F) (n : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | Q.weierstrassNongap p.1 < n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 + 1}

/-- Definitional formula for `injectiveZeroDiagramCells`. -/
theorem injectiveZeroDiagramCells_def (Q : Place k F) (n : ℕ) :
    injectiveZeroDiagramCells Q n =
      {p : ℕ × ℕ | Q.weierstrassNongap p.1 < n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 + 1} := rfl

/-- Membership characterization for `injectiveZeroDiagramCells`. -/
@[simp, grind =]
theorem mem_injectiveZeroDiagramCells_iff (Q : Place k F) (n : ℕ) (p : ℕ × ℕ) :
    p ∈ injectiveZeroDiagramCells Q n ↔
      Q.weierstrassNongap p.1 < n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 + 1 := Iff.rfl

/-- The index set `{(j, s) ∈ ℕ × ℕ | λ_j ≤ N ∧ 1 ≤ s ≤ dim C_j}` of the full zero diagram. -/
def fullZeroDiagramCells (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (N : ℕ) : Set (ℕ × ℕ) := {p : ℕ × ℕ |
  Q.weierstrassNongap p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ Module.finrank k (nongapCode Q P hP hPQ p.1)}

/-- Definitional formula for `fullZeroDiagramCells`. -/
theorem fullZeroDiagramCells_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (N : ℕ) :
    fullZeroDiagramCells Q P hP hPQ N = {p : ℕ × ℕ | Q.weierstrassNongap p.1 ≤ N ∧ 1 ≤ p.2 ∧
      p.2 ≤ Module.finrank k (nongapCode Q P hP hPQ p.1)} := rfl

/-- Membership characterization for `fullZeroDiagramCells`. -/
@[simp, grind =]
theorem mem_fullZeroDiagramCells_iff (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (N : ℕ) (p : ℕ × ℕ) :
    p ∈ fullZeroDiagramCells Q P hP hPQ N ↔ Q.weierstrassNongap p.1 ≤ N ∧ 1 ≤ p.2 ∧
      p.2 ≤ Module.finrank k (nongapCode Q P hP hPQ p.1) := Iff.rfl

/-- In an AJ-Gorenstein triple, the injective zero diagram embeds into the full zero diagram
truncated at `N = ajThreshold k F |ι|`. -/
theorem injectiveZeroDiagramCells_subset_fullZeroDiagramCells [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) :
    injectiveZeroDiagramCells Q (Fintype.card ι) ⊆
      fullZeroDiagramCells Q P hAJ.degree_eval hAJ.ne_point (ajThreshold k F (Fintype.card ι)) := by
  rintro ⟨j, s⟩ ⟨hj, hs1, _⟩; have hg := hAJ.one_le_genus
  exact ⟨by rw [ajThreshold_def]; omega, hs1, by rwa [finrank_nongapCode_of_lt_card hAJ hj]⟩

/-- The vanishing set `van(S) = {i : ι | ∀ f ∈ S, ev_X(f)_i = 0}` of a subspace `S ≤ L(h Q)`. -/
def vanishingSet (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) {h : ℤ}
    (S : Submodule k (riemannRochSpace (onePointDivisor Q h))) : Set ι :=
  {i : ι | ∀ f ∈ S, onePointEvalLinearMap Q P hP hPQ h f i = 0}

/-- Definitional formula for `vanishingSet`. -/
theorem vanishingSet_def (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) {h : ℤ} (S : Submodule k (riemannRochSpace (onePointDivisor Q h))) :
    vanishingSet Q P hP hPQ S =
      {i : ι | ∀ f ∈ S, onePointEvalLinearMap Q P hP hPQ h f i = 0} := rfl

/-- Membership characterization for `vanishingSet`. -/
@[simp, grind =]
theorem mem_vanishingSet_iff (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) {h : ℤ} (S : Submodule k (riemannRochSpace (onePointDivisor Q h)))
    (i : ι) :
    i ∈ vanishingSet Q P hP hPQ S ↔
      ∀ f ∈ S, onePointEvalLinearMap Q P hP hPQ h f i = 0 := Iff.rfl

/-- `van(S) = Cosupp(ev_X(S))` for every subspace `S ≤ L(h Q)`. -/
theorem vanishingSet_eq_subcodeCosupport_map (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) {h : ℤ}
    (S : Submodule k (riemannRochSpace (onePointDivisor Q h))) :
    vanishingSet Q P hP hPQ S = subcodeCosupport (S.map (onePointEvalLinearMap Q P hP hPQ h)) := by
  ext i; simp only [mem_vanishingSet_iff, mem_subcodeCosupport, Submodule.mem_map]
  exact ⟨fun h c ⟨f, hf, hfc⟩ ↦ hfc ▸ h f hf, fun h f hf ↦ h _ ⟨f, hf, rfl⟩⟩

/-- Vanishing set of a spanned subspace `span k (range g)`. -/
theorem vanishingSet_span_range (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) {h : ℤ} {α : Type*}
    (g : α → riemannRochSpace (onePointDivisor Q h)) :
    vanishingSet Q P hP hPQ (Submodule.span k (Set.range g)) =
      {i : ι | ∀ a : α, onePointEvalLinearMap Q P hP hPQ h (g a) i = 0} := by
  ext i; simp only [mem_vanishingSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hi a ↦ hi (g a) (Submodule.subset_span ⟨a, rfl⟩), fun hi u hu ↦ ?_⟩
  exact (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hi a) :
    Submodule.span k (Set.range g) ≤
      LinearMap.ker ((LinearMap.proj i).comp (onePointEvalLinearMap Q P hP hPQ h))) hu

private lemma comap_onePointEvalLinearMap_props [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) {D : LinearCode k ι}
    (hDC : D ≤ nongapCode Q P hAJ.degree_eval hAJ.ne_point j) :
    let S := D.comap
      (onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap j))
    Module.finrank k S = Module.finrank k D ∧
      vanishingSet Q P hAJ.degree_eval hAJ.ne_point S = subcodeCosupport D := by
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap j)
  have hinj := onePointEvalLinearMap_injective_of_lt_card hAJ (h := Q.weierstrassNongap j)
    (by exact_mod_cast hj)
  have hrange := range_onePointEvalLinearMap_nongap Q P hAJ.degree_eval hAJ.ne_point j
  have hmap : (D.comap ev).map ev = D := Submodule.map_comap_eq_of_le (hrange ▸ hDC)
  exact ⟨by rw [(Submodule.equivMapOfInjective ev hinj (D.comap ev)).finrank_eq, hmap],
    by rw [vanishingSet_eq_subcodeCosupport_map, hmap]⟩

/-- Geometric characterization of the injective zero diagram: for `λ_j < |ι|`, `M_{j, s}` equals
the supremum of `|van(S)|` over `s`-dimensional subspaces `S ≤ L(λ_j Q)`. -/
theorem zeroRowEntry_eq_sSup_ncard_vanishingSet [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P)
    {j : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι) (s : ℕ) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s =
      sSup {m : ℕ |
        ∃ S : Submodule k (riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))),
          Module.finrank k S = s ∧
            (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S).ncard = m} := by
  rw [zeroRowEntry_def, generalizedCoweight_def]; congr 1; ext m
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap j)
  have hinj := onePointEvalLinearMap_injective_of_lt_card hAJ (h := Q.weierstrassNongap j)
    (by exact_mod_cast hj)
  constructor
  · rintro ⟨D, hDC, hdim, rfl⟩
    obtain ⟨h1, h2⟩ := comap_onePointEvalLinearMap_props hAJ hj hDC
    exact ⟨D.comap ev, h1.trans hdim, congrArg Set.ncard h2⟩
  · rintro ⟨S, hdim, rfl⟩
    exact ⟨S.map ev, (range_onePointEvalLinearMap_nongap Q P hAJ.degree_eval hAJ.ne_point j) ▸
      LinearMap.map_le_range, by rw [← (Submodule.equivMapOfInjective ev hinj S).finrank_eq, hdim],
      congrArg Set.ncard (vanishingSet_eq_subcodeCosupport_map _ _ _ _ S).symm⟩

/-- Attainment of the maximum vanishing number on the injective zero diagram: for `λ_j < |ι|`
and `s ≤ j + 1`, there exists an `s`-dimensional subspace `S ≤ L(λ_j Q)` with
`|van(S)| = M_{j, s}`. -/
theorem exists_subspace_ncard_vanishingSet_eq_zeroRowEntry [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {j s : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) (hs : s ≤ j + 1) :
    ∃ S : Submodule k (riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))),
      Module.finrank k S = s ∧
        (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S).ncard =
          zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s := by
  have hs_le : s ≤ Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) := by
    rwa [finrank_nongapCode_of_lt_card hAJ hj]
  obtain ⟨D, hDC, hdim, hcosupp⟩ := exists_subcode_ncard_subcodeCosupport_eq
    (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) hs_le
  obtain ⟨h1, h2⟩ := comap_onePointEvalLinearMap_props hAJ hj hDC
  exact ⟨D.comap (onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap j)),
    h1.trans hdim, by rw [h2, hcosupp, zeroRowEntry_def]⟩

/-- Every subspace `S ≤ L(λ_j Q)` on the injective range `λ_j < |ι|` satisfies
`|van(S)| ≤ M_{j, dim S}`. -/
theorem ncard_vanishingSet_le_zeroRowEntry [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P)
    {j : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι)
    (S : Submodule k (riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)))) :
    (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S).ncard ≤
      zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (Module.finrank k S) := by
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap j)
  have hinj := onePointEvalLinearMap_injective_of_lt_card hAJ (h := Q.weierstrassNongap j)
    (by exact_mod_cast hj)
  rw [vanishingSet_eq_subcodeCosupport_map, zeroRowEntry_def]
  exact ncard_subcodeCosupport_le_generalizedCoweight
    ((range_onePointEvalLinearMap_nongap Q P hAJ.degree_eval hAJ.ne_point j) ▸
      LinearMap.map_le_range) (Submodule.equivMapOfInjective ev hinj S).finrank_eq.symm

/-- A map `ψ : ι → α` separates the evaluation points if it is injective. -/
def SeparatesPoints {α : Type*} (ψ : ι → α) : Prop := Function.Injective ψ

/-- Definitional formula for `SeparatesPoints`. -/
theorem separatesPoints_def {α : Type*} (ψ : ι → α) :
    SeparatesPoints ψ = Function.Injective ψ := rfl

/-- Characterization of `SeparatesPoints` as injectivity. -/
@[simp, grind =]
theorem separatesPoints_iff {α : Type*} (ψ : ι → α) :
    SeparatesPoints ψ ↔ Function.Injective ψ := Iff.rfl

/-- The coordinate map `φ_j : ι → (Fin j → k)` attached to a `j`-tuple of sections
`f : Fin j → L(λ_j Q)`, sending `i ↦ (f_0(P_i), ..., f_{j - 1}(P_i))`. -/
noncomputable def coordMap (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) {j : ℕ}
    (f : Fin j → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))) :
    ι → (Fin j → k) :=
  fun i l ↦ onePointEvalLinearMap Q P hP hPQ (Q.weierstrassNongap j) (f l) i

/-- Definitional formula for `coordMap`. -/
theorem coordMap_def (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) {j : ℕ}
    (f : Fin j → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))) :
    coordMap Q P hP hPQ f =
      fun i l ↦ onePointEvalLinearMap Q P hP hPQ (Q.weierstrassNongap j) (f l) i := rfl

/-- Coordinatewise application formula for `coordMap`. -/
@[simp, grind =]
theorem coordMap_apply (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) {j : ℕ}
    (f : Fin j → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)))
    (i : ι) (l : Fin j) :
    coordMap Q P hP hPQ f i l =
      onePointEvalLinearMap Q P hP hPQ (Q.weierstrassNongap j) (f l) i := rfl

/-- Diagonal vanishing of the injective zero diagram: for `λ_j < |ι|`, `M_{j, j + 1} = 0`. -/
theorem zeroRowEntry_diag_eq_zero [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (j + 1) = 0 := by
  rw [zeroRowEntry_def, ← finrank_nongapCode_of_lt_card hAJ hj]
  exact generalizedCoweight_finrank_eq_zero_of_one_mem
    (one_mem_onePointCode Q P hAJ.degree_eval hAJ.ne_point (Nat.cast_nonneg _))

/-- Subdiagonal entry of the injective zero diagram under point separation: for `λ_j < |ι|`
and `1 ≤ j`, if the coordinate map `coordMap ... f` separates points, then `M_{j, j} = 1`. -/
theorem zeroRowEntry_sub_diag_eq_one_of_separatesPoints [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) (hj1 : 1 ≤ j)
    (f : Fin j → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)))
    (hsep : SeparatesPoints (coordMap Q P hAJ.degree_eval hAJ.ne_point f)) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j j = 1 := by
  let C := nongapCode Q P hAJ.degree_eval hAJ.ne_point j
  have hdim : Module.finrank k C = j + 1 := finrank_nongapCode_of_lt_card hAJ hj
  have h1 : (fun _ : ι ↦ (1 : k)) ∈ C :=
    one_mem_onePointCode Q P hAJ.degree_eval hAJ.ne_point (Nat.cast_nonneg _)
  have hsub : Module.finrank k C - 1 = j := by omega
  calc
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j j =
        generalizedCoweight C (Module.finrank k C - 1) := by rw [zeroRowEntry_def, hsub]
    _ = 1 := ?_
  refine generalizedCoweight_finrank_sub_one_eq_one h1 (by omega) fun i₁ i₂ hi ↦ ?_
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hval1 := LinearMap.congr_fun hg ⟨fun _ ↦ 1, h1⟩; rw [Fin.sum_univ_two] at hval1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, ↓reduceIte, one_ne_zero, Submodule.coe_subtype,
    LinearMap.zero_apply, mul_one] at hval1
  obtain ⟨l, hl⟩ := Function.ne_iff.mp fun heq ↦ hi (hsep heq)
  have hfl_mem : onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point
      (Q.weierstrassNongap j) (f l) ∈ C := by
    dsimp only [C]; rw [nongapCode_def, mem_onePointCode_iff]; exact ⟨f l, rfl⟩
  have hval2 := LinearMap.congr_fun hg ⟨_, hfl_mem⟩; rw [Fin.sum_univ_two] at hval2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, ↓reduceIte, one_ne_zero, Submodule.coe_subtype,
    LinearMap.zero_apply] at hval2
  rw [coordMap_apply, coordMap_apply] at hl
  have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right hval1
  rw [hg1, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hval2
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hval2).resolve_right (sub_ne_zero.mpr hl)
  intro b
  fin_cases b
  · exact hg0
  · simp [hg1, hg0]

/-- Row-minimum lower bound on the injective zero diagram: for `λ_j < |ι|` and `s ≤ j + 1`,
`j + 1 - s ≤ M_{j, s}`. -/
theorem sub_le_zeroRowEntry [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j s : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) (hs : s ≤ j + 1) :
    j + 1 - s ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s := by
  have hdim : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj
  suffices h : ∀ d : ℕ, d ≤ j + 1 →
      d ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (j + 1 - d) by
    simpa [Nat.sub_sub_self hs] using h (j + 1 - s) (by omega)
  intro d hd; induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have hstep := generalizedCoweight_succ_add_one_le
      (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (s := j + 1 - (d + 1)) (by omega)
    have hidx : j + 1 - (d + 1) + 1 = j + 1 - d := by omega
    rw [hidx, ← zeroRowEntry_def, ← zeroRowEntry_def] at hstep
    have hprev := ih (by omega); omega

end ZeroRowsAndVanishing

/-! ### Cartesian profiles -/

section CartesianBlocks

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Cartesian affine profile: if the coordinate map `φ_t : ι → (Fin t → k)` on `L(λ_t Q)`
(`λ_t < |ι|`) is surjective with constant fiber size `ρ`, then `|ι| = ρ |k|^t` and
`M_{t, s} = ρ |k|^{t - s}` for all `s ≤ t`. -/
theorem zeroRowEntry_eq_mul_pow_of_surjective_coordMap [Fintype ι] [Fintype k] [DecidableEq k]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {t : ℕ}
    (ht : Q.weierstrassNongap t < Fintype.card ι)
    (f : Fin t → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap t)))
    (hsurj : Function.Surjective (coordMap Q P hAJ.degree_eval hAJ.ne_point f)) (ρ : ℕ)
    (hfib : ∀ y : Fin t → k,
      (Finset.univ.filter fun i ↦ coordMap Q P hAJ.degree_eval hAJ.ne_point f i = y).card = ρ)
    {s : ℕ} (hst : s ≤ t) :
    Fintype.card ι = ρ * (Fintype.card k) ^ t ∧
      zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point t s = ρ * (Fintype.card k) ^ (t - s) := by
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField
    (onePointDivisor Q (Q.weierstrassNongap t))
  let ψ := coordMap Q P hAJ.degree_eval hAJ.ne_point f
  change Function.Surjective ψ at hsurj
  have hcard : Fintype.card ι = ρ * (Fintype.card k) ^ t := by
    simpa using card_preimage_affine_eq_mul_pow (s := 0) (Nat.zero_le t) ψ hfib
      (0 : (Fin t → k) →ₗ[k] (Fin 0 → k)) (Function.surjective_to_subsingleton _) 0
  refine ⟨hcard, ?_⟩
  let V := riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap t))
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap t)
  let u₀ : V := ⟨1, one_mem_riemannRochSpace_onePointDivisor Q (Nat.cast_nonneg _)⟩
  have hev_u₀ : ∀ i : ι, ev u₀ i = 1 :=
    onePointEvalLinearMap_one Q P hAJ.degree_eval hAJ.ne_point (Nat.cast_nonneg _)
  have hli : LinearIndependent k (Fin.cons u₀ f) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hev_c := congrArg ev hc; rw [map_sum, map_zero, Fin.sum_univ_succ] at hev_c
    simp only [Fin.cons_zero, Fin.cons_succ, map_smul] at hev_c
    obtain ⟨i₀, hi₀⟩ := hsurj 0
    have hc0 : c 0 = 0 := by
      have h0 : ∑ l : Fin t, c l.succ * ev (f l) i₀ = 0 := Finset.sum_eq_zero fun l _ ↦ by
        change c l.succ * ψ i₀ l = 0; rw [hi₀, Pi.zero_apply, mul_zero]
      simpa [hev_u₀, h0] using congrFun hev_c i₀
    refine Fin.cases hc0 fun l₀ ↦ ?_
    obtain ⟨i₁, hi₁⟩ := hsurj (Pi.single l₀ 1)
    have h1 : ∑ l : Fin t, c l.succ * ev (f l) i₁ = c l₀.succ := by
      rw [Finset.sum_eq_single l₀]
      · change c l₀.succ * ψ i₁ l₀ = c l₀.succ; rw [hi₁, Pi.single_eq_same, mul_one]
      · intro l _ hne; change c l.succ * ψ i₁ l = 0; rw [hi₁, Pi.single_eq_of_ne hne, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ l₀) h
    simpa [hc0, h1] using congrFun hev_c i₁
  have hV_dim : Module.finrank k V = t + 1 := by
    rw [← Divisor.dim_def, onePointDivisor_def]
    exact Q.dim_weierstrassNongap hAJ.isFunctionField hAJ.degree_point t
  let B : Module.Basis (Fin (t + 1)) k V := Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hV_dim])).ge
  apply le_antisymm
  · obtain ⟨S, hSdim, hSvan⟩ := exists_subspace_ncard_vanishingSet_eq_zeroRowEntry hAJ ht
      (by omega : s ≤ t + 1)
    rw [← hSvan]
    by_cases hu₀ : u₀ ∈ S
    · have hemp : vanishingSet Q P hAJ.degree_eval hAJ.ne_point S = ∅ := by
        ext i; simp only [mem_vanishingSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨u₀, hu₀, by change ev u₀ i ≠ 0; rw [hev_u₀]; exact one_ne_zero⟩
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
    · let bS : Module.Basis (Fin s) k S := Module.finBasisOfFinrankEq k S hSdim
      let c : Fin s → k := fun m ↦ B.repr (bS m) 0
      let A : Fin s → Fin t → k := fun m l ↦ B.repr (bS m) l.succ
      have hbS_eq : ∀ m : Fin s, (bS m : V) = c m • u₀ + ∑ l : Fin t, A m l • f l := fun m ↦ by
        have hrepr := (B.sum_repr (bS m)).symm; rw [Fin.sum_univ_succ] at hrepr
        simpa only [B, c, A, Module.Basis.mk_apply, Fin.cons_zero, Fin.cons_succ] using hrepr
      let L : (Fin t → k) →ₗ[k] (Fin s → k) := (Matrix.of A).mulVecLin
      have hL_surj : Function.Surjective L :=
        surjective_mulVecLin_of_transpose_injective A fun w hAT ↦ by
          have hw_comb : ∑ m : Fin s, w m • (bS m : V) = (∑ m : Fin s, w m * c m) • u₀ := by
            simp_rw [hbS_eq]; rw [sum_smul_add_sum_smul]
            have h0 : ∑ l : Fin t, (∑ m : Fin s, w m * A m l) • f l = 0 :=
              Finset.sum_eq_zero fun l _ ↦ by rw [hAT l, zero_smul]
            rw [h0, add_zero]
          have hwc0 : ∑ m : Fin s, w m * c m = 0 := by
            by_contra hwc
            have hmemS : (∑ m : Fin s, w m • (bS m : V)) ∈ S :=
              S.sum_mem fun m _ ↦ S.smul_mem (w m) (bS m).2
            rw [hw_comb] at hmemS
            have := S.smul_mem (∑ m : Fin s, w m * c m)⁻¹ hmemS
            rw [inv_smul_smul₀ hwc] at this; exact hu₀ this
          rw [hwc0, zero_smul] at hw_comb
          exact funext (Fintype.linearIndependent_iff.mp bS.linearIndependent w
            (Subtype.ext (by simpa using hw_comb)))
      have hvan_eq : vanishingSet Q P hAJ.degree_eval hAJ.ne_point S =
          ((Finset.univ.filter fun i : ι ↦ ∀ m : Fin s, L (ψ i) m + c m = 0) : Set ι) := by
        ext i; simp only [mem_vanishingSet_iff, Finset.coe_filter, Set.mem_ofPred_eq,
          Finset.mem_univ, true_and]
        have hev_bS : ∀ m : Fin s, ev (bS m) i = L (ψ i) m + c m := fun m ↦ by
          have hexp := congrFun (congrArg ev (hbS_eq m)) i
          rw [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, hev_u₀, smul_eq_mul,
            mul_one, Finset.sum_apply, add_comm] at hexp
          refine hexp.trans (congrArg (· + c m) ?_)
          simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
        refine ⟨fun hi m ↦ by rw [← hev_bS m]; exact hi (bS m) (bS m).2, fun hi u hu ↦ ?_⟩
        have hcoe : (↑(∑ m : Fin s, bS.repr ⟨u, hu⟩ m • bS m) : V) = u :=
          congrArg Subtype.val (bS.sum_repr ⟨u, hu⟩)
        rw [← hcoe, Submodule.coe_sum]
        change (ev (∑ m : Fin s, bS.repr ⟨u, hu⟩ m • (bS m : V))) i = 0
        rw [map_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun m _ ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, hev_bS m, hi m, mul_zero]
      rw [hvan_eq, Set.ncard_coe_finset]
      exact (card_preimage_affine_eq_mul_pow hst ψ hfib L hL_surj c).le
  · let g : Fin s → V := fun l ↦ f ⟨l.1, by omega⟩
    let S₀ : Submodule k V := Submodule.span k (Set.range g)
    have hgli : LinearIndependent k g := hli.comp (fun l : Fin s ↦ (⟨l.1, by omega⟩ : Fin t).succ)
      fun l₁ l₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
    let L₀ : (Fin t → k) →ₗ[k] (Fin s → k) :=
      { toFun := fun y l ↦ y ⟨l.1, by omega⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hvan₀ : vanishingSet Q P hAJ.degree_eval hAJ.ne_point S₀ =
        ((Finset.univ.filter fun i : ι ↦ ∀ l : Fin s, L₀ (ψ i) l + 0 = 0) : Set ι) := by
      rw [vanishingSet_span_range]; ext i
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun l ↦ by change ψ i ⟨l.1, by omega⟩ = 0 ↔ _; simp [L₀]
    calc
      ρ * (Fintype.card k) ^ (t - s) =
          (Finset.univ.filter fun i : ι ↦ ∀ l : Fin s, L₀ (ψ i) l + 0 = 0).card :=
        (card_preimage_affine_eq_mul_pow hst ψ hfib L₀ (fun z ↦
          ⟨fun m : Fin t ↦ if hm : m.1 < s then z ⟨m.1, hm⟩ else 0,
            funext fun l ↦ by simp [L₀, l.2]⟩) 0).symm
      _ = (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S₀).ncard := by
        rw [hvan₀, Set.ncard_coe_finset]
      _ ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point t (Module.finrank k S₀) :=
        ncard_vanishingSet_le_zeroRowEntry hAJ ht S₀
      _ = zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point t s := by
        rw [finrank_span_eq_card hgli, Fintype.card_fin]

end CartesianBlocks

/-! ### Gonality bounds -/

section GonalityBounds

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Coefficient of `evalSubdivisor P U` at `P i` for `i ∈ U` when `P` is injective. -/
theorem coeff_evalSubdivisor_of_mem {P : ι → Place k F} (hPinj : Function.Injective P)
    {U : Finset ι} {i : ι} (hi : i ∈ U) : (evalSubdivisor P U).coeff (P i) = 1 := by
  rw [evalSubdivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact WeilDivisor.coeff_ofPoint_self (P i)
  · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
  · exact fun h ↦ absurd hi h

/-- Coefficient of `evalSubdivisor P U` at a place `R` outside `{P i | i ∈ U}`. -/
theorem coeff_evalSubdivisor_of_notMem {P : ι → Place k F} {U : Finset ι} {R : Place k F}
    (hR : ∀ i ∈ U, R ≠ P i) : (evalSubdivisor P U).coeff R = 0 := by
  rw [evalSubdivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne (hR i hi)

/-- Any section `f ∈ S` of `L(h Q)` vanishing on `Z ⊆ van(S)` belongs to `L(h Q - D_Z)`. -/
theorem mem_riemannRochSpace_sub_evalSubdivisor_of_vanishingSet
    {Q : Place k F} {P : ι → Place k F} {hP : ∀ i, (P i).degree = 1}
    (hPinj : Function.Injective P) {hPQ : ∀ i, P i ≠ Q} {h : ℤ}
    {S : Submodule k (riemannRochSpace (onePointDivisor Q h))} {Z : Finset ι}
    (hZ : ∀ i ∈ Z, i ∈ vanishingSet Q P hP hPQ S) {f : riemannRochSpace (onePointDivisor Q h)}
    (hfS : f ∈ S) :
    f.1 ∈ riemannRochSpace (onePointDivisor Q h - evalSubdivisor P Z) := by
  rcases eq_or_ne f.1 0 with hf0 | hf0
  · rw [hf0]; exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord hf0]; intro R
  by_cases hR : ∃ i ∈ Z, P i = R
  · obtain ⟨i, hiZ, rfl⟩ := hR
    rw [WeilDivisor.coeff_sub, coeff_onePointDivisor_of_ne (hPQ i) h,
      coeff_evalSubdivisor_of_mem hPinj hiZ, zero_sub, neg_neg]
    have hev0 := hZ i hiZ f hfS
    rw [onePointEvalLinearMap_apply, (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i),
      (P i).valuation_lt_one_iff_ord_pos hf0] at hev0; omega
  · push Not at hR; rw [WeilDivisor.coeff_sub,
      coeff_evalSubdivisor_of_notMem fun i hiZ ↦ (hR i hiZ).symm, sub_zero]
    exact (mem_riemannRochSpace_iff_neg_le_ord hf0).mp f.2 R

/-- Additive form of the higher-gonality bound on the injective zero diagram: for `λ_j < |ι|`
and `1 ≤ s ≤ j + 1`, `γ_{s - 1}(F / k) + M_{j, s} ≤ λ_j`. -/
theorem higherGonality_sub_one_add_zeroRowEntry_le [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P)
    {j s : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι) (hs1 : 1 ≤ s) (hs : s ≤ j + 1) :
    higherGonality k F (s - 1) + zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s ≤
      Q.weierstrassNongap j := by
  classical
  obtain ⟨S, hSdim, hSvan⟩ := exists_subspace_ncard_vanishingSet_eq_zeroRowEntry hAJ hj hs
  let Z : Finset ι := (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S).toFinset
  have hZcard : Z.card = zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s := by
    rw [← Set.ncard_eq_toFinset_card' _, hSvan]
  let D : Divisor k F := onePointDivisor Q (Q.weierstrassNongap j) - evalSubdivisor P Z
  let φ : S →ₗ[k] riemannRochSpace D :=
    { toFun := fun u ↦ ⟨u.1.1, mem_riemannRochSpace_sub_evalSubdivisor_of_vanishingSet
        hAJ.injective_eval (fun i hiZ ↦ Set.mem_toFinset.mp hiZ) u.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField D
  have hφ_inj : Function.Injective φ := fun u v huv ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : riemannRochSpace D ↦ x.1) huv))
  have hs_le_dim : s ≤ D.dim := by
    rw [← hSdim, Divisor.dim_def]; exact LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hD_deg : Divisor.degree D = (Q.weierstrassNongap j : ℤ) - (Z.card : ℤ) := by
    rw [Divisor.degree_sub, degree_onePointDivisor hAJ.degree_point,
      degree_evalSubdivisor hAJ.degree_eval]
  have hD_nonneg : 0 ≤ Divisor.degree D := by
    by_contra hneg; push Not at hneg
    have h0 := Divisor.dim_eq_zero_of_degree_neg hAJ.isFunctionField hneg; omega
  have hgon := (higherGonality_le_iff_exists_divisor hAJ.isFunctionField hAJ.isIntegrallyClosedIn
    (s - 1) (Q.weierstrassNongap j - Z.card)).mpr ⟨D, by omega, by omega⟩; omega

/-- Higher-gonality upper bound on the injective zero diagram: for `λ_j < |ι|` and
`1 ≤ s ≤ j + 1`, `M_{j, s} ≤ λ_j - γ_{s - 1}(F / k)`. -/
theorem zeroRowEntry_le_sub_higherGonality [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j s : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hs1 : 1 ≤ s) (hs : s ≤ j + 1) : zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s ≤
      Q.weierstrassNongap j - higherGonality k F (s - 1) := by
  have h := higherGonality_sub_one_add_zeroRowEntry_le hAJ hj hs1 hs; omega

/-- Rearranged higher-gonality bound on the injective zero diagram: for `λ_j < |ι|` and
`1 ≤ s ≤ j + 1`, `γ_{s - 1}(F / k) ≤ λ_j - M_{j, s}`. -/
theorem higherGonality_sub_one_le_sub_zeroRowEntry [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j s : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hs1 : 1 ≤ s) (hs : s ≤ j + 1) : higherGonality k F (s - 1) ≤
      Q.weierstrassNongap j - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s := by
  have h := higherGonality_sub_one_add_zeroRowEntry_le hAJ hj hs1 hs; omega

end GonalityBounds

end Papers.arxiv_2608_29508
