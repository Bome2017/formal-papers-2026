module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16334.AssociatedPolymatroid
public import PaperLib.Combinatorics.Polymatroid.DeletionContraction
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing `T_HG` and the Polymatroid Tutte Polynomial `𝓣_P`

This module formalizes Section 6 (`sec: comparison`, Figures 1–2, Tables 1–2) of Berrekkal,
Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`) under standard Lean axioms.

## Main declarations
- `bkpTutte`, `bkpHyperTutte`, `polyAlpha`, `polyBeta`, `polySlice`,
  `polySlice_alpha_eq_delete`, `polySlice_beta_eq_contract`: the Bernardi–Kálmán–Postnikov
  polymatroid Tutte polynomial `𝓣_P(x, y)` (bridged to `BasePolymatroid.tuttePoly`), slice bounds
  `α_e` and `β_e`, slice operation `S(P, e, j)` (bridged to `BasePolymatroid.eraseSlice`), and
  endpoint deletion/contraction agreements.
- `bkpTutte_of_ground_eq_empty`, `bkpTutte_of_alpha_eq_beta`, `bkpTutte_of_alpha_lt_beta`,
  `aeval_matroid_tuttePoly_eq_bkpTutte`: slice recursion (`def:TP-rec`) and matroid Tutte
  specialization.
- `compH1` .. `compH4`, `table1_bkpHyperTutte_compH1_compH2`,
  `table2_hyperTuttePoly_compH3_compH4`,
  `incomparableOn_isUniform_four_hyperTuttePoly_bkpHyperTutte`: `4`-uniform hypergraphs `H₁..H₄`
  from Figures 1–2 (`fig:h1h2`, `fig:h3h4`), Tables 1–2 (`tab:pair1-tp`, `tab:pair2-thg`), and
  distinguishing-power incomparability between `T_HG` and `𝓣_P` on `4`-uniform hypergraphs.
- `polyCharPoly_compH3`, `polyCharPoly_compH4`,
  `not_lessDistinguishingOn_polyCharPoly_bkpTutte`,
  `polyCharPoly_not_specialization_of_bkpTutte`: separation of `χ(P; x)` on `(P_{H₃}, P_{H₄})` and
  proof that the characteristic polynomial is not a specialization of `𝓣_P`.

## Source correspondence
- `def:TP-rec` and matroid remark (`paper_axv.tex`, Section 6.1, lines 2204–2241): `bkpTutte`,
  `bkpHyperTutte`, `polyAlpha`, `polyBeta`, `polySlice`, `polySlice_alpha_eq_delete`,
  `polySlice_beta_eq_contract`, `bkpTutte_of_ground_eq_empty`, `bkpTutte_of_alpha_eq_beta`,
  `bkpTutte_of_alpha_lt_beta`, `aeval_matroid_tuttePoly_eq_bkpTutte`.
- `prop:thg-tp-incomparable`, `fig:h1h2`, `fig:h3h4`, `tab:pair1-tp`, `tab:pair2-thg`
  (`paper_axv.tex`, Section 6.2, lines 2249–2582): `compH1` .. `compH4`,
  `table1_bkpHyperTutte_compH1_compH2`, `table2_hyperTuttePoly_compH3_compH4`,
  `incomparableOn_isUniform_four_hyperTuttePoly_bkpHyperTutte`.
- `cor:char-not-specialization` (`paper_axv.tex`, Section 6.2, lines 2350–2375):
  `polyCharPoly_compH3`, `polyCharPoly_compH4`,
  `not_lessDistinguishingOn_polyCharPoly_bkpTutte`,
  `polyCharPoly_not_specialization_of_bkpTutte`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2607_16334
open scoped BigOperators Finset

/-! ### 1. The Polymatroid Tutte Polynomial `𝓣_P` and Slice Recursion -/

section PolymatroidTutteSlice
universe u v
variable {α : Type*} {V : Type u} {E : Type v}

/-- The Bernardi–Kálmán–Postnikov polymatroid Tutte polynomial `𝓣_P(x, y) ∈ ℤ[x, y]`. -/
noncomputable def bkpTutte (P : Polymatroid α) : MvPolynomial (Fin 2) ℤ :=
  P.toBasePolymatroid.tuttePoly
lemma bkpTutte_def (P : Polymatroid α) : bkpTutte P = P.toBasePolymatroid.tuttePoly := by rfl
/-- The polymatroid Tutte polynomial `𝓣_P(H) := 𝓣_{P_H}(x, y)` of a hypergraph `H`. -/
noncomputable def bkpHyperTutte (H : Hypergraph V E) : MvPolynomial (Fin 2) ℤ :=
  bkpTutte H.associatedPolymatroid
lemma bkpHyperTutte_def (H : Hypergraph V E) :
    bkpHyperTutte H = bkpTutte H.associatedPolymatroid := by rfl
/-- Lower slice-coordinate bound `α_e := r(E) - r(E \ {e})` of `e` in `P`. -/
def polyAlpha (P : Polymatroid α) (e : α) : ℕ := P.r - P.rk (P.E \ {e})
lemma polyAlpha_def (P : Polymatroid α) (e : α) : polyAlpha P e = P.r - P.rk (P.E \ {e}) := by rfl
lemma polyAlpha_eq_polyDelta (P : Polymatroid α) (e : α) : polyAlpha P e = polyDelta P e := by
  rw [polyAlpha_def, polyDelta_eq]
/-- Upper slice-coordinate bound `β_e := r({e})` of `e` in `P`. -/
def polyBeta (P : Polymatroid α) (e : α) : ℕ := P.rk {e}
lemma polyBeta_def (P : Polymatroid α) (e : α) : polyBeta P e = P.rk {e} := by rfl
/-- `(polyAlpha P e : ℤ)` agrees with `P.toBasePolymatroid.minCoord e`. -/
theorem polyAlpha_cast_eq_minCoord (P : Polymatroid α) (e : α) :
    (polyAlpha P e : ℤ) = P.toBasePolymatroid.minCoord e := by
  classical
  rw [polyAlpha_def, BasePolymatroid.minCoord_eq, Polymatroid.toBasePolymatroid_E,
    Polymatroid.toBasePolymatroid_rk, Polymatroid.toBasePolymatroid_rk,
    P.finite_ground.coe_toFinset,
    show ((P.finite_ground.toFinset.erase e : Finset α) : Set α) = P.E \ {e} by ext x; simp,
    Polymatroid.rk_ground]
  have hle : P.rk (P.E \ {e}) ≤ P.r := P.rk_le_r _; omega
/-- `(polyBeta P e : ℤ)` agrees with `P.toBasePolymatroid.maxCoord e`. -/
theorem polyBeta_cast_eq_maxCoord (P : Polymatroid α) (e : α) :
    (polyBeta P e : ℤ) = P.toBasePolymatroid.maxCoord e := by
  rw [polyBeta_def, BasePolymatroid.maxCoord_def, Polymatroid.toBasePolymatroid_rk,
    Finset.coe_singleton]
/-- Submodular bound `α_e ≤ β_e` for `e ∈ P.E`. -/
theorem polyAlpha_le_polyBeta (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    polyAlpha P e ≤ polyBeta P e := by
  have hle := P.toBasePolymatroid.minCoord_le_maxCoord (t := e) (by simpa using he)
  rw [← polyAlpha_cast_eq_minCoord, ← polyBeta_cast_eq_maxCoord] at hle
  exact Int.ofNat_le.mp hle
lemma cast_mem_coordRange (P : Polymatroid α) {e : α} {j : ℕ} (hj₁ : polyAlpha P e ≤ j)
    (hj₂ : j ≤ polyBeta P e) : (j : ℤ) ∈ P.toBasePolymatroid.coordRange e := by
  rw [BasePolymatroid.mem_coordRange_iff, ← polyAlpha_cast_eq_minCoord,
    ← polyBeta_cast_eq_maxCoord]; exact ⟨Int.ofNat_le.mpr hj₁, Int.ofNat_le.mpr hj₂⟩
private lemma eraseSlice_rk_coe (P : Polymatroid α) {e : α} (he : e ∈ P.E)
    (j : ℕ) (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) {I : Finset α}
    (hI : (I : Set α) ⊆ P.E \ {e}) :
    (P.toBasePolymatroid.eraseSlice (by simpa using he) (cast_mem_coordRange P hj₁ hj₂)).rk I =
      ((min (P.rk (I : Set α)) (P.rk ((I : Set α) ∪ {e}) - j) : ℕ) : ℤ) := by
  classical
  have hIE : I ⊆ P.toBasePolymatroid.E.erase e := fun x hx ↦
    Finset.mem_erase.mpr ⟨(hI hx).2, P.finite_ground.mem_toFinset.mpr (hI hx).1⟩
  rw [BasePolymatroid.eraseSlice_rk_of_subset _ _ _ hIE, Polymatroid.toBasePolymatroid_rk,
    Polymatroid.toBasePolymatroid_rk, Finset.coe_insert, Set.insert_eq, Set.union_comm {e}]
  have hle := (polyBeta_def P e ▸ hj₂).trans (P.rk_mono (Set.subset_union_right (s := ↑I))); omega
private lemma sliceRank_submod (P : Polymatroid α) {e : α} (he : e ∈ P.E) (j : ℕ)
    (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) {X Y : Set α} (hX : X ⊆ P.E \ {e})
    (hY : Y ⊆ P.E \ {e}) :
    min (P.rk (X ∩ Y)) (P.rk ((X ∩ Y) ∪ {e}) - j) +
        min (P.rk (X ∪ Y)) (P.rk ((X ∪ Y) ∪ {e}) - j) ≤
      min (P.rk X) (P.rk (X ∪ {e}) - j) + min (P.rk Y) (P.rk (Y ∪ {e}) - j) := by
  classical
  have hfin : (P.E \ {e}).Finite := P.finite_ground.sdiff
  let FX := (hfin.subset hX).toFinset; let FY := (hfin.subset hY).toFinset
  have hsub := (P.toBasePolymatroid.eraseSlice (by simpa using he)
    (cast_mem_coordRange P hj₁ hj₂)).rk_submod FX FY
  have hI : ((FX ∩ FY : Finset α) : Set α) = X ∩ Y := by
    simp [FX, FY, (hfin.subset hX).coe_toFinset, (hfin.subset hY).coe_toFinset]
  have hU : ((FX ∪ FY : Finset α) : Set α) = X ∪ Y := by
    simp [FX, FY, (hfin.subset hX).coe_toFinset, (hfin.subset hY).coe_toFinset]
  rw [eraseSlice_rk_coe P he j hj₁ hj₂ (hI ▸ Set.inter_subset_left.trans hX),
    eraseSlice_rk_coe P he j hj₁ hj₂ (hU ▸ Set.union_subset hX hY),
    eraseSlice_rk_coe P he j hj₁ hj₂ (by simpa [FX] using hX),
    eraseSlice_rk_coe P he j hj₁ hj₂ (by simpa [FY] using hY), hI, hU,
    (hfin.subset hX).coe_toFinset, (hfin.subset hY).coe_toFinset] at hsub; omega

/-- Coordinate-slice polymatroid `P_{e, j}` on `P.E \ {e}` (`def:TP-rec`, lines 2213–2216). -/
def polySlice (P : Polymatroid α) {e : α} (he : e ∈ P.E) (j : ℕ)
    (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) : Polymatroid α :=
  Polymatroid.ofSetRank (P.E \ {e}) P.finite_ground.sdiff
    (fun A ↦ min (P.rk A) (P.rk (A ∪ {e}) - j)) (by simp)
    (fun A B hAB _ ↦ min_le_min (P.rk_mono hAB)
      (Nat.sub_le_sub_right (P.rk_mono (Set.union_subset_union_left {e} hAB)) j))
    (fun A B hA hB ↦ sliceRank_submod P he j hj₁ hj₂ hA hB)
@[simp] theorem polySlice_ground (P : Polymatroid α) {e : α} (he : e ∈ P.E) (j : ℕ)
    (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) :
    (polySlice P he j hj₁ hj₂).E = P.E \ {e} := by rfl
@[simp] theorem polySlice_rk (P : Polymatroid α) {e : α} (he : e ∈ P.E) (j : ℕ)
    (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) (A : Set α) :
    (polySlice P he j hj₁ hj₂).rk A =
      min (P.rk (A ∩ (P.E \ {e}))) (P.rk ((A ∩ (P.E \ {e})) ∪ {e}) - j) := by rfl
theorem polySlice_rk_of_subset (P : Polymatroid α) {e : α} (he : e ∈ P.E) (j : ℕ)
    (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) {A : Set α} (hA : A ⊆ P.E \ {e}) :
    (polySlice P he j hj₁ hj₂).rk A = min (P.rk A) (P.rk (A ∪ {e}) - j) := by
  rw [polySlice_rk, Set.inter_eq_self_of_subset_left hA]

/-- `Polymatroid.toBasePolymatroid` maps `polySlice` to `BasePolymatroid.eraseSlice`. -/
theorem toBasePolymatroid_polySlice (P : Polymatroid α) {e : α} (he : e ∈ P.E) (j : ℕ)
    (hj₁ : polyAlpha P e ≤ j) (hj₂ : j ≤ polyBeta P e) :
    (polySlice P he j hj₁ hj₂).toBasePolymatroid =
      P.toBasePolymatroid.eraseSlice (by simpa using he) (cast_mem_coordRange P hj₁ hj₂) := by
  classical
  refine BasePolymatroid.ext (by ext x; simp [Finset.mem_erase, and_comm]) fun I hI ↦ ?_
  have hIset : (I : Set α) ⊆ P.E \ {e} := fun x hx ↦ by simpa using hI hx
  rw [Polymatroid.toBasePolymatroid_rk, polySlice_rk_of_subset P he j hj₁ hj₂ hIset,
    eraseSlice_rk_coe P he j hj₁ hj₂ hIset]

/-- Lower-endpoint slice identity: `P_{e, α_e} = P \ {e}`. -/
theorem polySlice_alpha_eq_delete (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    polySlice P he (polyAlpha P e) le_rfl (polyAlpha_le_polyBeta P he) = P.delete {e} := by
  apply Polymatroid.toBasePolymatroid_injective
  rw [toBasePolymatroid_polySlice, ← Finset.coe_singleton, Polymatroid.toBasePolymatroid_delete]
  convert P.toBasePolymatroid.eraseSlice_minCoord_eq_delete (t := e) (by simpa using he) using 2
  exact polyAlpha_cast_eq_minCoord P e
/-- Upper-endpoint slice identity: `P_{e, β_e} = P / {e}`. -/
theorem polySlice_beta_eq_contract (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    polySlice P he (polyBeta P e) (polyAlpha_le_polyBeta P he) le_rfl = P.contract {e} := by
  apply Polymatroid.toBasePolymatroid_injective
  rw [toBasePolymatroid_polySlice, ← Finset.coe_singleton, Polymatroid.toBasePolymatroid_contract]
  convert P.toBasePolymatroid.eraseSlice_maxCoord_eq_contract (t := e) (by simpa using he) using 2
  exact polyBeta_cast_eq_maxCoord P e

/-- Base case of `def:TP-rec`: if `P.E = ∅`, then `𝓣_P(x, y) = 1`. -/
theorem bkpTutte_of_ground_eq_empty {P : Polymatroid α} (hE : P.E = ∅) : bkpTutte P = 1 := by
  rw [bkpTutte_def]; exact BasePolymatroid.tuttePoly_of_E_eq_empty (by ext x; simp [hE])
@[simp] theorem bkpTutte_emptyOn : bkpTutte (Polymatroid.emptyOn α) = 1 :=
  bkpTutte_of_ground_eq_empty Polymatroid.emptyOn_ground
/-- Degenerate recursive step (`α_e = β_e`): `𝓣_P = (x + y - 1) * 𝓣_{P \ e}`. -/
theorem bkpTutte_of_alpha_eq_beta {P : Polymatroid α} {e : α} (he : e ∈ P.E)
    (h : polyAlpha P e = polyBeta P e) :
    bkpTutte P = (X₂ + Y₂ - 1) * bkpTutte (P.delete {e}) := by
  have hdeg : P.toBasePolymatroid.maxCoord e = P.toBasePolymatroid.minCoord e := by
    rw [← polyBeta_cast_eq_maxCoord, ← polyAlpha_cast_eq_minCoord, h]
  rw [bkpTutte_def, bkpTutte_def, ← Finset.coe_singleton, Polymatroid.toBasePolymatroid_delete]
  exact BasePolymatroid.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord (by simpa using he) hdeg
/-- Non-degenerate recursive slice step (`α_e < β_e`) for `𝓣_P`. -/
theorem bkpTutte_of_alpha_lt_beta {P : Polymatroid α} {e : α} (he : e ∈ P.E)
    (h : polyAlpha P e < polyBeta P e) :
    bkpTutte P = X₂ * bkpTutte (P.delete {e}) + Y₂ * bkpTutte (P.contract {e}) +
      ∑ j ∈ (Finset.Ioo (polyAlpha P e) (polyBeta P e)).attach,
        bkpTutte (polySlice P he j.1 (Finset.mem_Ioo.mp j.2).1.le
          (Finset.mem_Ioo.mp j.2).2.le) := by
  have hlt : P.toBasePolymatroid.minCoord e < P.toBasePolymatroid.maxCoord e := by
    rw [← polyAlpha_cast_eq_minCoord, ← polyBeta_cast_eq_maxCoord]; exact Int.ofNat_lt.mpr h
  rw [bkpTutte_def, BasePolymatroid.tuttePoly_eq_of_minCoord_lt_maxCoord (by simpa using he) hlt,
    bkpTutte_def, bkpTutte_def, ← Finset.coe_singleton, Polymatroid.toBasePolymatroid_delete,
    Polymatroid.toBasePolymatroid_contract]; congr 1; symm
  refine Finset.sum_bij (fun j _ ↦ ⟨(j.1 : ℤ), by
      rw [Finset.mem_Ioo, ← polyAlpha_cast_eq_minCoord, ← polyBeta_cast_eq_maxCoord]
      exact ⟨Int.ofNat_lt.mpr (Finset.mem_Ioo.mp j.2).1,
        Int.ofNat_lt.mpr (Finset.mem_Ioo.mp j.2).2⟩⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ hEq ↦ Subtype.ext (Int.ofNat.inj (congrArg Subtype.val hEq)))
    (fun ⟨z, hzMem⟩ _ ↦ by
      have hz := Finset.mem_Ioo.mp hzMem
      rw [← polyAlpha_cast_eq_minCoord, ← polyBeta_cast_eq_maxCoord] at hz
      exact ⟨⟨z.toNat, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _,
        Subtype.ext (Int.toNat_of_nonneg (by omega))⟩)
    (fun _ _ ↦ by rw [bkpTutte_def, toBasePolymatroid_polySlice])

/-- In the matroid (`1`-polymatroid) case, `β_e - α_e ≤ 1` for every `e`. -/
theorem polyBeta_sub_polyAlpha_le_one_of_isKPolymatroid_one {P : Polymatroid α}
    (hP : P.IsKPolymatroid 1) (e : α) : polyBeta P e - polyAlpha P e ≤ 1 := by
  have h1 : P.rk {e} ≤ 1 := (Polymatroid.isKPolymatroid_iff 1 P).mp hP e; rw [polyBeta_def]; omega
theorem slice_Ioo_eq_empty_of_isKPolymatroid_one {P : Polymatroid α}
    (hP : P.IsKPolymatroid 1) (e : α) : Finset.Ioo (polyAlpha P e) (polyBeta P e) = ∅ := by
  have hle := polyBeta_sub_polyAlpha_le_one_of_isKPolymatroid_one hP e
  ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
theorem bkpTutte_of_isKPolymatroid_one_of_alpha_lt_beta {P : Polymatroid α}
    (hP : P.IsKPolymatroid 1) {e : α} (he : e ∈ P.E) (h : polyAlpha P e < polyBeta P e) :
    bkpTutte P = X₂ * bkpTutte (P.delete {e}) + Y₂ * bkpTutte (P.contract {e}) := by
  rw [bkpTutte_of_alpha_lt_beta he h, Finset.attach_eq_empty_iff.mpr
    (slice_Ioo_eq_empty_of_isKPolymatroid_one hP e), Finset.sum_empty, add_zero]
/-- Inverse change of variables expressing `T_M(x, y)` from `𝓣_{P(M)}` over any field `K`. -/
theorem aeval_matroid_tuttePoly_eq_bkpTutte {K : Type*} [Field K] (M : Matroid α) [M.Finite]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y - x * y ≠ 0) :
    MvPolynomial.aeval ![x, y] M.tuttePoly =
      (x + y - x * y) ^ M.E.ncard / (x ^ (M.E.ncard - M.rank) * y ^ M.rank) *
        MvPolynomial.aeval ![x / (x + y - x * y), y / (x + y - x * y)]
          (bkpTutte (Polymatroid.ofMatroid M)) := by
  rw [bkpTutte_def, ← Matroid.toBasePolymatroid_def]
  exact Matroid.aeval_tuttePoly_eq_toBasePolymatroid M hx hy hxy
/-- Bernardi–Kálmán–Postnikov change of variables relating `𝓣_{P(M)}(x, y)` to `T_M`. -/
theorem aeval_bkpTutte_ofMatroid {K : Type*} [Field K] (M : Matroid α) [M.Finite]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    MvPolynomial.aeval ![x, y] (bkpTutte (Polymatroid.ofMatroid M)) =
      x ^ (M.E.ncard - M.rank) * y ^ M.rank *
        MvPolynomial.aeval ![(x + y - 1) / y, (x + y - 1) / x] M.tuttePoly := by
  by_cases hxy : x + y - 1 = 0
  · rcases M.E.eq_empty_or_nonempty with hE | hE
    · obtain rfl : M = Matroid.emptyOn α := Matroid.ground_eq_empty_iff.mp hE
      have hPE : (Polymatroid.ofMatroid (Matroid.emptyOn α)).E = ∅ := by simp
      have hrank : (Matroid.emptyOn α).rank = 0 := by rw [← Matroid.rk_ground]; simp
      simp [bkpTutte_of_ground_eq_empty hPE, Matroid.emptyOn_tuttePoly, hrank]
    · obtain ⟨q, hq⟩ := BasePolymatroid.dvd_tuttePoly_of_nonempty
        (P := (Polymatroid.ofMatroid M).toBasePolymatroid) (let ⟨e, he⟩ := hE; ⟨e, by simp [he]⟩)
      have hhom : (MvPolynomial.aeval ![(0 : K), 0]).toRingHom =
          (algebraMap ℤ K).comp (MvPolynomial.eval ![0, 0]) := by
        refine MvPolynomial.ringHom_ext' (by ext n; simp) fun i ↦ ?_; fin_cases i <;> simp
      have heval0 : MvPolynomial.aeval ![(0 : K), 0] M.tuttePoly = 0 := by
        change (MvPolynomial.aeval ![(0 : K), 0]).toRingHom M.tuttePoly = 0
        rw [hhom, RingHom.comp_apply, @Matroid.eval_zero_zero_tuttePoly_of_nonempty α M _ ⟨hE⟩,
          map_zero]
      rw [bkpTutte_def, hq, map_mul, show (MvPolynomial.aeval ![x, y]) (X₂ + Y₂ - 1) = 0 by
        simp [hxy], zero_mul, show ![(x + y - 1) / y, (x + y - 1) / x] = ![(0 : K), 0] by
        ext i; fin_cases i <;> simp [hxy], heval0, mul_zero]
  · let u : K := (x + y - 1) / y; let v : K := (x + y - 1) / x
    have huv : u + v - u * v = (x + y - 1) / (x * y) := by dsimp [u, v]; field_simp [hx, hy]; ring
    have hinv := aeval_matroid_tuttePoly_eq_bkpTutte M (div_ne_zero hxy hy) (div_ne_zero hxy hx)
      (huv ▸ div_ne_zero hxy (mul_ne_zero hx hy))
    have h0 : u / (u + v - u * v) = x := by rw [huv]; dsimp [u]; field_simp [hx, hy, hxy]
    have h1 : v / (u + v - u * v) = y := by rw [huv]; dsimp [v]; field_simp [hx, hy, hxy]
    rw [show ![u / (u + v - u * v), v / (u + v - u * v)] = ![x, y] by
      ext i; fin_cases i <;> simp [h0, h1]] at hinv
    have hdn : M.rank ≤ M.E.ncard := M.rk_ground ▸ M.rk_le_ncard M.ground_finite
    let c := M.E.ncard - M.rank
    have hfac :
        x ^ c * y ^ M.rank * ((u + v - u * v) ^ M.E.ncard / (u ^ c * v ^ M.rank)) = 1 := by
      rw [(Nat.sub_add_cancel hdn).symm, huv]; dsimp only [u, v, c]
      rw [pow_add, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow]
      field_simp [pow_ne_zero (M.E.ncard - M.rank) hx, pow_ne_zero (M.E.ncard - M.rank) hy,
        pow_ne_zero M.rank hx, pow_ne_zero M.rank hy, pow_ne_zero (M.E.ncard - M.rank) hxy,
        pow_ne_zero M.rank hxy]
    have hmul : x ^ c * y ^ M.rank * MvPolynomial.aeval ![u, v] M.tuttePoly =
        (x ^ c * y ^ M.rank * ((u + v - u * v) ^ M.E.ncard / (u ^ c * v ^ M.rank))) *
          MvPolynomial.aeval ![x, y] (bkpTutte (Polymatroid.ofMatroid M)) := by rw [hinv]; ring
    rw [hfac, one_mul] at hmul; exact hmul.symm
end PolymatroidTutteSlice

/-! ### 2. Hub-Hypergraph Rank Formula and Verified Computable Polynomial Evaluator -/
section ComputableEvaluator
/-- Bivariate monomial exponent `i • e₀ + j • e₁` for `x^i y^j` in `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def xyDeg (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
lemma xyDeg_def (i j : ℕ) : xyDeg i j = Finsupp.single 0 i + Finsupp.single 1 j := by rfl
@[simp] lemma xyDeg_apply_zero (i j : ℕ) : xyDeg i j 0 = i := by simp [xyDeg_def]
@[simp] lemma xyDeg_apply_one (i j : ℕ) : xyDeg i j 1 = j := by simp [xyDeg_def]
@[simp] lemma monomial_xyDeg_one (i j : ℕ) :
    MvPolynomial.monomial (xyDeg i j) (1 : ℤ) = X₂ ^ i * Y₂ ^ j := by
  rw [xyDeg_def, ← mul_one (1 : ℤ), ← MvPolynomial.monomial_mul_monomial,
    ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
section HubRank
variable {V E : Type*}
private lemma reflTransGen_adj_biUnion [DecidableEq V] {H : Hypergraph V E} {A : Finset E}
    (hA : A ⊆ H.edges) {x y : V}
    (h : Relation.ReflTransGen (H.toMultiHypergraph.edgeSub (A : Set E)).Adj x y) :
    (x ∈ A.biUnion H.support → y ∈ A.biUnion H.support) ∧
      (x ∉ A.biUnion H.support → y = x) := by
  induction h with
  | refl => exact ⟨id, fun _ ↦ rfl⟩
  | @tail _ _ _ hbc ih =>
    rcases hbc with ⟨s, hs, hx, hy⟩
    rw [MultiHypergraph.edgeSub_edgeSet, Hypergraph.toMultiHypergraph_edges,
      Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hA)] at hs
    obtain ⟨e, heA, rfl⟩ := hs
    dsimp only at hx hy; rw [Hypergraph.toMultiHypergraph_inc] at hx hy
    exact ⟨fun _ ↦ Finset.mem_biUnion.mpr ⟨e, heA, hy⟩,
      fun hx0 ↦ (hx0 (ih.2 hx0 ▸ Finset.mem_biUnion.mpr ⟨e, heA, hx⟩)).elim⟩

/-- If all active hyperedges share `v₀ ∈ H.verts`, then `κ_H(A) = v(H) + 1 - |⋃_{e ∈ A} supp(e)|`
for nonempty `A ⊆ H.edges`. -/
theorem compCount_of_hub [DecidableEq V] {H : Hypergraph V E} {v₀ : V} (hv₀ : v₀ ∈ H.verts)
    (hhub : ∀ e ∈ H.edges, v₀ ∈ H.support e) {A : Finset E} (hA : A ⊆ H.edges)
    (hAne : A.Nonempty) : H.compCount A = H.order + 1 - #(A.biUnion H.support) := by
  set U : Finset V := A.biUnion H.support
  set G : _root_.Hypergraph V := H.toMultiHypergraph.edgeSub (A : Set E)
  have hUV : U ⊆ H.verts := fun u hu ↦ by
    obtain ⟨e, heA, huE⟩ := Finset.mem_biUnion.mp hu; exact H.support_subset_verts (hA heA) huE
  obtain ⟨e₀, he₀⟩ := hAne
  have hv₀U : v₀ ∈ U := Finset.mem_biUnion.mpr ⟨e₀, he₀, hhub e₀ (hA he₀)⟩
  have hGV : G.vertexSet = (H.verts : Set V) := MultiHypergraph.edgeSub_vertexSet _ _
  have hGE : G.edgeSet = (fun e : E ↦ (H.support e : Set V)) '' (A : Set E) := by
    rw [MultiHypergraph.edgeSub_edgeSet, Hypergraph.toMultiHypergraph_edges,
      Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hA)]; rfl
  have hreach_v₀ : ∀ {u : V}, u ∈ U → G.VertReachable v₀ u := fun hu ↦ by
    obtain ⟨e, heA, hue⟩ := Finset.mem_biUnion.mp hu
    exact _root_.Hypergraph.VertReachable.of_mem_edgeSet (by rw [hGE]; exact ⟨e, heA, rfl⟩)
      (hhub e (hA heA)) hue
  have hcomp_v₀ : G.componentOf v₀ = (U : Set V) := by
    ext w; rw [_root_.Hypergraph.mem_componentOf_iff]
    exact ⟨fun hw ↦ (reflTransGen_adj_biUnion hA hw.2.2).1 hv₀U, fun hw ↦ hreach_v₀ hw⟩
  have hcomp_out : ∀ {w : V}, w ∈ H.verts \ U → G.componentOf w = {w} := fun hw ↦ by
    obtain ⟨hwV, hwU⟩ := Finset.mem_sdiff.mp hw; ext y
    rw [_root_.Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ (reflTransGen_adj_biUnion hA hy.2.2).2 hwU, ?_⟩
    rintro rfl; exact _root_.Hypergraph.VertReachable.refl (hGV ▸ hwV)
  classical
  let CF : Finset (Set V) := insert (U : Set V) ((H.verts \ U).image fun w : V ↦ ({w} : Set V))
  have hCF_coe : (CF : Set (Set V)) = G.components := by
    ext C; simp only [CF, Finset.coe_insert, Finset.coe_image, Finset.coe_sdiff,
      Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Finset.mem_coe,
      _root_.Hypergraph.mem_components_iff, hGV]
    refine ⟨?_, fun ⟨u, huV, hC⟩ ↦ ?_⟩
    · rintro (rfl | ⟨w, ⟨hwV, hwU⟩, rfl⟩)
      · exact ⟨v₀, hv₀, hcomp_v₀⟩
      · exact ⟨w, hwV, hcomp_out (Finset.mem_sdiff.mpr ⟨hwV, hwU⟩)⟩
    · subst hC; by_cases huU : u ∈ U
      · exact Or.inl ((_root_.Hypergraph.componentOf_eq_componentOf_iff (hGV ▸ hUV huU)).mpr
          (hreach_v₀ huU).symm ▸ hcomp_v₀)
      · exact Or.inr ⟨u, ⟨huV, huU⟩, (hcomp_out (Finset.mem_sdiff.mpr ⟨huV, huU⟩)).symm⟩
  have hnotMem : (U : Set V) ∉ (H.verts \ U).image (fun w : V ↦ ({w} : Set V)) := fun hmem ↦ by
    obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_coe.mp (hEq ▸ Set.mem_singleton w))
  rw [Hypergraph.compCount_def, MultiHypergraph.edgeCompCount_def,
    _root_.Hypergraph.componentCount_def, ← hCF_coe, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ Set.singleton_injective h,
    Finset.card_sdiff_of_subset hUV, Hypergraph.order_def]
  have hpos := Finset.card_pos.mpr ⟨v₀, hv₀U⟩; have hle := Finset.card_le_card hUV; omega
/-- Associated polymatroid rank when all active hyperedges share `v₀ ∈ H.verts`. -/
theorem associatedPolymatroid_rk_of_hub [DecidableEq V] {H : Hypergraph V E} {v₀ : V}
    (hv₀ : v₀ ∈ H.verts) (hhub : ∀ e ∈ H.edges, v₀ ∈ H.support e) {A : Finset E}
    (hA : A ⊆ H.edges) :
    H.associatedPolymatroid.rk (A : Set E) = #(A.biUnion H.support) - 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hAne; · simp
  rw [H.associatedPolymatroid_rk A, compCount_of_hub hv₀ hhub hA hAne, Hypergraph.order_def]
  have hUV : A.biUnion H.support ⊆ H.verts := fun u hu ↦ by
    obtain ⟨e, heA, hue⟩ := Finset.mem_biUnion.mp hu; exact H.support_subset_verts (hA heA) hue
  obtain ⟨e₀, he₀⟩ := hAne
  have hpos := Finset.card_pos.mpr ⟨v₀, Finset.mem_biUnion.mpr ⟨e₀, he₀, hhub e₀ (hA he₀)⟩⟩
  have hle := Finset.card_le_card hUV; omega
end HubRank

private abbrev UniPoly := List ℤ
private abbrev BiPoly := List UniPoly
private def uniAdd : UniPoly → UniPoly → UniPoly
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: uniAdd p q
private def biAdd : BiPoly → BiPoly → BiPoly
  | [], Q => Q | P, [] => P | p :: P, q :: Q => uniAdd p q :: biAdd P Q
private def biSub (P Q : BiPoly) : BiPoly := biAdd P (Q.map fun p ↦ p.map (- ·))
private def biMulX (P : BiPoly) : BiPoly := [] :: P
private def biMulY (P : BiPoly) : BiPoly := P.map (0 :: ·)
private def biMulXSubOne (P : BiPoly) : BiPoly := biSub (biMulX P) P
private def biMulYSubOne (P : BiPoly) : BiPoly := biSub (biMulY P) P
private def biCoeff (P : BiPoly) (i j : ℕ) : ℤ := (P.getD i []).getD j 0
private noncomputable def uniToMv : UniPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0 | c :: cs => MvPolynomial.C c + Y₂ * uniToMv cs
private noncomputable def biToMv : BiPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0 | p :: ps => uniToMv p + X₂ * biToMv ps
private lemma uniToMv_add : ∀ p q : UniPoly, uniToMv (uniAdd p q) = uniToMv p + uniToMv q
  | [], q => by simp [uniAdd, uniToMv]
  | p, [] => by cases p <;> simp [uniAdd, uniToMv]
  | a :: p, b :: q => by simp only [uniAdd, uniToMv, map_add, uniToMv_add p q]; ring
private lemma uniToMv_neg : ∀ p : UniPoly, uniToMv (p.map (- ·)) = -uniToMv p
  | [] => by simp [uniToMv]
  | _ :: p => by simp only [List.map_cons, uniToMv, map_neg, uniToMv_neg p]; ring
private lemma biToMv_add : ∀ P Q : BiPoly, biToMv (biAdd P Q) = biToMv P + biToMv Q
  | [], Q => by simp [biAdd, biToMv]
  | P, [] => by cases P <;> simp [biAdd, biToMv]
  | p :: P, q :: Q => by simp only [biAdd, biToMv, uniToMv_add, biToMv_add P Q]; ring
private lemma biToMv_neg : ∀ P : BiPoly, biToMv (P.map fun p ↦ p.map (- ·)) = -biToMv P
  | [] => by simp [biToMv]
  | _ :: P => by simp only [List.map_cons, biToMv, uniToMv_neg, biToMv_neg P]; ring
private lemma biToMv_sub (P Q : BiPoly) : biToMv (biSub P Q) = biToMv P - biToMv Q := by
  rw [biSub, biToMv_add, biToMv_neg, sub_eq_add_neg]
private lemma biToMv_mulX (P : BiPoly) : biToMv (biMulX P) = X₂ * biToMv P := by
  simp [biMulX, biToMv, uniToMv]
private lemma biToMv_mulY : ∀ P : BiPoly, biToMv (biMulY P) = Y₂ * biToMv P
  | [] => by simp [biMulY, biToMv]
  | _ :: P => by
    rw [biMulY, List.map_cons]; simp only [biToMv, uniToMv, map_zero, zero_add]
    rw [← biMulY, biToMv_mulY P]; ring
private lemma biToMv_iterate {f : BiPoly → BiPoly} {q : MvPolynomial (Fin 2) ℤ}
    (hf : ∀ P, biToMv (f P) = q * biToMv P) : ∀ n P, biToMv (f^[n] P) = q ^ n * biToMv P
  | 0, P => by simp
  | n + 1, P => by rw [Function.iterate_succ_apply', hf, biToMv_iterate hf n P]; ring
private lemma coeff_uniToMv :
    ∀ (p : UniPoly) (i j : ℕ), (uniToMv p).coeff (xyDeg i j) = if i = 0 then p.getD j 0 else 0
  | [], _, _ => by simp [uniToMv]
  | c :: cs, i, j => by
    rw [uniToMv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
    cases j with
    | zero =>
      change _ + (MvPolynomial.X 1 * uniToMv cs).coeff (xyDeg i 0) = _
      rw [MvPolynomial.coeff_X_mul']; simp only [Finsupp.mem_support_iff, xyDeg_apply_one, ne_eq,
        not_true_eq_false, ↓reduceIte, add_zero]
      cases i with
      | zero => simp [← show (0 : Fin 2 →₀ ℕ) = xyDeg 0 0 by ext k; fin_cases k <;> simp]
      | succ i' => simp [show (0 : Fin 2 →₀ ℕ) ≠ xyDeg (i' + 1) 0 from fun h ↦ by
          have hs := DFunLike.congr_fun h 0; simp at hs]
    | succ j' =>
      have hne : (0 : Fin 2 →₀ ℕ) ≠ xyDeg i (j' + 1) := fun h ↦ by
        have hs := DFunLike.congr_fun h 1; simp at hs
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add, show xyDeg i (j' + 1) =
        Finsupp.single 1 1 + xyDeg i j' by ext k; fin_cases k <;> simp [Nat.add_comm]]
      change (MvPolynomial.X 1 * uniToMv cs).coeff (Finsupp.single 1 1 + xyDeg i j') = _
      rw [MvPolynomial.coeff_X_mul, coeff_uniToMv cs i j']; simp
private lemma coeff_biToMv : ∀ P i j, (biToMv P).coeff (xyDeg i j) = biCoeff P i j
  | [], _, _ => by simp [biToMv, biCoeff]
  | p :: ps, i, j => by
    rw [biToMv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_uniToMv]
    cases i with
    | zero =>
      change _ + (MvPolynomial.X 0 * biToMv ps).coeff (xyDeg 0 j) = _
      rw [MvPolynomial.coeff_X_mul']; simp [biCoeff]
    | succ i' =>
      rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero i' h).elim, zero_add,
        show xyDeg (i' + 1) j = Finsupp.single 0 1 + xyDeg i' j by
          ext k; fin_cases k <;> simp [Nat.add_comm]]
      change (MvPolynomial.X 0 * biToMv ps).coeff (Finsupp.single 0 1 + xyDeg i' j) = _
      rw [MvPolynomial.coeff_X_mul, coeff_biToMv ps i' j]; simp [biCoeff]

private def RkAgrees (n : ℕ) (r : List ℕ → ℕ) (P : Polymatroid ℕ) : Prop :=
  P.E = (Finset.range n : Set ℕ) ∧ ∀ l : List ℕ, (∀ x ∈ l, x < n) → r l = P.rk {x | x ∈ l}
private def sumRange (f : ℕ → BiPoly) : ℕ → ℕ → BiPoly
  | _, 0 => [] | s, k + 1 => biAdd (f s) (sumRange f (s + 1) k)
private lemma biToMv_sumRange (f : ℕ → BiPoly) :
    ∀ k s, biToMv (sumRange f s k) = ∑ j ∈ Finset.Ico s (s + k), biToMv (f j)
  | 0, _ => by simp [sumRange, biToMv]
  | k + 1, s => by
    rw [sumRange, biToMv_add, biToMv_sumRange f k (s + 1),
      show Finset.Ico s (s + (k + 1)) = insert s (Finset.Ico (s + 1) (s + 1 + k)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
private def evalBkp : ℕ → (List ℕ → ℕ) → BiPoly
  | 0, _ => [[1]]
  | n + 1, r =>
    let α := r (List.range (n + 1)) - r (List.range n); let β := r [n]; let p₀ := evalBkp n r
    if α = β then biSub (biAdd (biMulX p₀) (biMulY p₀)) p₀
    else biAdd (biAdd (biMulX p₀) (biMulY (evalBkp n fun l ↦ r (n :: l) - β)))
      (sumRange (fun j ↦ evalBkp n fun l ↦ min (r l) (r (n :: l) - j)) (α + 1) (β - 1 - α))
private lemma sdiff_range_succ (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ) \ {n} = (Finset.range n : Set ℕ) := by
  ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]; omega
private lemma setOf_mem_range (n : ℕ) :
    {x : ℕ | x ∈ List.range n} = (Finset.range n : Set ℕ) := by ext x; simp
private theorem biToMv_evalBkp :
    ∀ n r {P : Polymatroid ℕ}, RkAgrees n r P → biToMv (evalBkp n r) = bkpTutte P
  | 0, _, P, ⟨hE, _⟩ => by
    simp [evalBkp, biToMv, uniToMv, bkpTutte_of_ground_eq_empty (by simpa using hE)]
  | n + 1, r, P, ⟨hE, hrk⟩ => by
    have hnE : n ∈ P.E := by rw [hE]; exact Finset.mem_range.mpr (Nat.lt_succ_self n)
    have htop1 : r (List.range (n + 1)) = P.r := by
      rw [hrk _ (fun _ hx ↦ List.mem_range.mp hx), setOf_mem_range, ← hE, Polymatroid.rk_ground]
    have htop0 : r (List.range n) = P.rk (P.E \ {n}) := by
      rw [hrk _ (fun _ hx ↦ Nat.lt_succ_of_lt (List.mem_range.mp hx)), setOf_mem_range, hE,
        sdiff_range_succ]
    have hbot1 : r [n] = polyBeta P n := by
      rw [hrk [n] (by simp), show {x : ℕ | x ∈ [n]} = {n} by ext x; simp, polyBeta_def]
    have hα : r (List.range (n + 1)) - r (List.range n) = polyAlpha P n := by
      rw [htop1, htop0, polyAlpha_def]
    have hcons : ∀ {l : List ℕ}, (∀ x ∈ l, x < n) →
        (∀ x ∈ n :: l, x < n + 1) ∧ {x : ℕ | x ∈ n :: l} = {x : ℕ | x ∈ l} ∪ {n} ∧
          {x : ℕ | x ∈ l} ⊆ P.E \ {n} := fun {l} hl ↦
      ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Nat.lt_succ_self n)
        fun hxl ↦ Nat.lt_succ_of_lt (hl x hxl), by ext x; simp, fun x hx ↦ by
        rw [hE, sdiff_range_succ]; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hl x hx))⟩
    have hdel : RkAgrees n r (P.delete {n}) :=
      ⟨by rw [Polymatroid.delete_ground, hE, sdiff_range_succ], fun l hl ↦ by
        rw [hrk l fun x hx ↦ Nat.lt_succ_of_lt (hl x hx),
          Polymatroid.delete_rk_of_subset P (hcons hl).2.2]⟩
    have hcon : RkAgrees n (fun l ↦ r (n :: l) - polyBeta P n) (P.contract {n}) :=
      ⟨by rw [Polymatroid.contract_ground, hE, sdiff_range_succ], fun l hl ↦ by
        obtain ⟨hc1, hc2, _⟩ := hcons hl; dsimp only; rw [hrk (n :: l) hc1, hc2, polyBeta_def]
        have hadd := P.contract_rk_add_rk {n} {x | x ∈ l}; omega⟩
    simp only [evalBkp, hα, hbot1]
    by_cases hEq : polyAlpha P n = polyBeta P n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hEq).elim, biToMv_sub, biToMv_add, biToMv_mulX,
        biToMv_mulY, biToMv_evalBkp n r hdel, bkpTutte_of_alpha_eq_beta hnE hEq]; ring
    · have hlt := Nat.lt_of_le_of_ne (polyAlpha_le_polyBeta P hnE) hEq
      rw [ite_eq_right_iff.mpr fun h ↦ (hEq h).elim, biToMv_add, biToMv_add, biToMv_mulX,
        biToMv_mulY, biToMv_evalBkp n r hdel, biToMv_evalBkp n _ hcon,
        bkpTutte_of_alpha_lt_beta hnE hlt]; congr 1
      have hIoo : Finset.Ioo (polyAlpha P n) (polyBeta P n) = Finset.Ico (polyAlpha P n + 1)
          ((polyAlpha P n + 1) + (polyBeta P n - 1 - polyAlpha P n)) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      rw [biToMv_sumRange, ← hIoo, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun j _ ↦ biToMv_evalBkp n _
        ⟨by rw [polySlice_ground, hE, sdiff_range_succ], fun l hl ↦ ?_⟩
      obtain ⟨hc1, hc2, hc3⟩ := hcons hl; dsimp only
      rw [hrk l fun x hx ↦ Nat.lt_succ_of_lt (hl x hx), hrk (n :: l) hc1, hc2,
        polySlice_rk_of_subset P hnE j.1 (Finset.mem_Ioo.mp j.2).1.le
          (Finset.mem_Ioo.mp j.2).2.le hc3]

private def evalKPolyAux (k rTotal : ℕ) (r : List ℕ → ℕ) : ℕ → List ℕ → BiPoly
  | 0, acc =>
    let rk := r acc; biMulXSubOne^[rTotal - rk] (biMulYSubOne^[k * acc.length - rk] [[1]])
  | n + 1, acc => biAdd (evalKPolyAux k rTotal r n acc) (evalKPolyAux k rTotal r n (n :: acc))
private def evalKPoly (k m : ℕ) (r : List ℕ → ℕ) : BiPoly :=
  evalKPolyAux k (r (List.range m)) r m []
private lemma biToMv_evalKPolyAux (k rTotal m : ℕ) (r : List ℕ → ℕ) {P : Polymatroid ℕ}
    (hr : RkAgrees m r P) : ∀ n ≤ m, ∀ acc : List ℕ, (∀ x ∈ acc, n ≤ x ∧ x < m) →
      biToMv (evalKPolyAux k rTotal r n acc) = ∑ A ∈ (Finset.range n).powerset,
        (X₂ - 1) ^ (rTotal - P.rk ((A : Set ℕ) ∪ {x | x ∈ acc})) *
          (Y₂ - 1) ^ (k * (A.card + acc.length) - P.rk ((A : Set ℕ) ∪ {x | x ∈ acc}))
  | 0, _, acc, hacc => by
    have hx : ∀ Q, biToMv (biMulXSubOne Q) = (X₂ - 1) * biToMv Q := fun Q ↦ by
      rw [biMulXSubOne, biToMv_sub, biToMv_mulX]; ring
    have hy : ∀ Q, biToMv (biMulYSubOne Q) = (Y₂ - 1) * biToMv Q := fun Q ↦ by
      rw [biMulYSubOne, biToMv_sub, biToMv_mulY]; ring
    simp [evalKPolyAux, biToMv_iterate hx, biToMv_iterate hy, biToMv, uniToMv,
      hr.2 acc fun x h ↦ (hacc x h).2]
  | n + 1, hnm, acc, hacc => by
    have hacc0 : ∀ x ∈ acc, n ≤ x ∧ x < m :=
      fun x hx ↦ ⟨(Nat.le_succ n).trans (hacc x hx).1, (hacc x hx).2⟩
    have hacc1 : ∀ x ∈ n :: acc, n ≤ x ∧ x < m := fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ ⟨h ▸ le_rfl, h ▸ hnm⟩) (hacc0 x)
    rw [evalKPolyAux, biToMv_add, biToMv_evalKPolyAux k rTotal m r hr n (Nat.le_of_lt hnm) acc
        hacc0, biToMv_evalKPolyAux k rTotal m r hr n (Nat.le_of_lt hnm) (n :: acc) hacc1,
      Finset.range_add_one, Finset.powerset_insert, Finset.sum_union]
    · congr 1; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hnA : n ∉ A := fun h ↦ (Finset.mem_range.mp (Finset.mem_powerset.mp hA h)).ne rfl
        rw [show (A : Set ℕ) ∪ {x | x ∈ n :: acc} = ((insert n A : Finset ℕ) : Set ℕ) ∪
            {x | x ∈ acc} by ext x; simp; tauto, Finset.card_insert_of_notMem hnA,
          List.length_cons, show A.card + (acc.length + 1) = A.card + 1 + acc.length by omega]
      · intro A₁ hA₁ A₂ hA₂ hEq
        have h1 : n ∉ A₁ := fun h ↦ (Finset.mem_range.mp (Finset.mem_powerset.mp hA₁ h)).ne rfl
        have h2 : n ∉ A₂ := fun h ↦ (Finset.mem_range.mp (Finset.mem_powerset.mp hA₂ h)).ne rfl
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun S : Finset ℕ ↦ S.erase n) hEq
    · rw [Finset.disjoint_left]; intro A hA hAim; obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAim
      exact (Finset.mem_range.mp (Finset.mem_powerset.mp hA (Finset.mem_insert_self n B))).ne rfl
private theorem biToMv_evalKPoly (k m : ℕ) (r : List ℕ → ℕ) {P : Polymatroid ℕ}
    (h : RkAgrees m r P) : biToMv (evalKPoly k m r) = kPolyTutte k P := by
  have hg : groundFinset P = Finset.range m := by ext x; simp [h.1]
  have htop : r (List.range m) = P.r := by
    rw [h.2 _ (fun _ hx ↦ List.mem_range.mp hx), setOf_mem_range, ← h.1, Polymatroid.rk_ground]
  rw [evalKPoly, htop, biToMv_evalKPolyAux k P.r m r h m le_rfl [] (by simp), kPolyTutte_def, hg]
  exact Finset.sum_congr rfl fun A _ ↦ by simp

private def maskPopCount (vCount mask : ℕ) : ℕ :=
  (List.range vCount).countP (fun v ↦ mask.testBit v)
private def hubRk (vCount : ℕ) (masks : List ℕ) (l : List ℕ) : ℕ :=
  maskPopCount vCount (l.foldl (fun u i ↦ u ||| masks.getD i 0) 0) - 1
private lemma testBit_foldl_or (l : List ℕ) (f : ℕ → ℕ) (init v : ℕ) :
    (l.foldl (fun acc i ↦ acc ||| f i) init).testBit v =
      (init.testBit v || l.any (fun i ↦ (f i).testBit v)) := by
  induction l generalizing init with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.testBit_or, Bool.or_assoc]
private lemma length_filter_range (p : ℕ → Bool) :
    ∀ n : ℕ, ((List.range n).filter p).length = #((Finset.range n).filter (fun v ↦ p v = true))
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range p n,
      Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n = true <;> simp [hp, Nat.add_comm]
private lemma rkAgrees_hubRk {vCount : ℕ} (hv : 0 < vCount) (masks : List ℕ)
    {H : Hypergraph ℕ ℕ} (hV : H.verts = Finset.range vCount)
    (hE : H.edges = Finset.range masks.length)
    (hinc : ∀ e ∈ Finset.range masks.length, ∀ v ∈ Finset.range vCount,
      (v ∈ H.inc e ↔ (masks.getD e 0).testBit v = true))
    (hhub : ∀ e ∈ Finset.range masks.length, (masks.getD e 0).testBit 0 = true) :
    RkAgrees masks.length (hubRk vCount masks) H.associatedPolymatroid := by
  refine ⟨by rw [H.associatedPolymatroid_ground, hE], fun l hl ↦ ?_⟩
  have hA : l.toFinset ⊆ H.edges := fun e he ↦
    hE ▸ Finset.mem_range.mpr (hl e (List.mem_toFinset.mp he))
  have hv₀ : (0 : ℕ) ∈ H.verts := hV ▸ Finset.mem_range.mpr hv
  have hhubH : ∀ e ∈ H.edges, (0 : ℕ) ∈ H.support e := fun e he ↦ (H.mem_support_iff e 0).mpr
    ((hinc e (hE ▸ he) 0 (Finset.mem_range.mpr hv)).mpr (hhub e (hE ▸ he)))
  rw [show {x : ℕ | x ∈ l} = (l.toFinset : Set ℕ) by ext x; simp,
    associatedPolymatroid_rk_of_hub hv₀ hhubH hA, hubRk]
  set m := l.foldl (fun u i ↦ u ||| masks.getD i 0) 0
  have hm : ∀ v ∈ Finset.range vCount,
      (m.testBit v = true ↔ v ∈ l.toFinset.biUnion H.support) := fun v hvR ↦ by
    rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or, List.any_eq_true, Finset.mem_biUnion]
    refine ⟨fun ⟨e, heL, hbit⟩ ↦ ⟨e, List.mem_toFinset.mpr heL, (H.mem_support_iff e v).mpr
      ((hinc e (Finset.mem_range.mpr (hl e heL)) v hvR).mpr hbit)⟩, fun ⟨e, heA, hvS⟩ ↦ ?_⟩
    have heL := List.mem_toFinset.mp heA
    exact ⟨e, heL, (hinc e (Finset.mem_range.mpr (hl e heL)) v hvR).mp
      ((H.mem_support_iff e v).mp hvS)⟩
  have hsub : l.toFinset.biUnion H.support ⊆ Finset.range vCount := fun v hvU ↦ by
    obtain ⟨e, heA, hve⟩ := Finset.mem_biUnion.mp hvU
    exact hV ▸ H.support_subset_verts (hA heA) hve
  have hfilt : (Finset.range vCount).filter (fun v ↦ m.testBit v = true) =
      l.toFinset.biUnion H.support := by
    ext v; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hvR, hb⟩ ↦ (hm v hvR).mp hb, fun hvU ↦ ⟨hsub hvU, (hm v (hsub hvU)).mpr hvU⟩⟩
  rw [← hfilt, maskPopCount, List.countP_eq_length_filter, length_filter_range]
end ComputableEvaluator

/-! ### 3. Explicit `4`-Uniform Hypergraphs `H₁ .. H₄` and Incomparability Results -/

section ComparisonExamples
private def mkHypergraph (vCount : ℕ) (edgeLists : List (List ℕ))
    (hsub : (edgeLists.all fun l ↦ l.all (· < vCount)) = true) : Hypergraph ℕ ℕ where
  verts := Finset.range vCount
  edges := Finset.range edgeLists.length
  inc e := if e < edgeLists.length then Multiset.ofList (edgeLists.getD e []) else 0
  inc_subset_verts e he v hv := by
    have he' : e < edgeLists.length := Finset.mem_range.mp he
    rw [ite_eq_left_iff.mpr fun h ↦ (h he').elim, Multiset.mem_coe] at hv
    have hmem : edgeLists.getD e [] ∈ edgeLists := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he']; exact List.getElem_mem he'
    exact Finset.mem_range.mpr
      (by simpa using List.all_eq_true.mp (List.all_eq_true.mp hsub _ hmem) v hv)
  inc_eq_zero_of_notMem _ he := ite_eq_right_iff.mpr fun h ↦ (he (Finset.mem_range.mpr h)).elim
private def listMask (l : List ℕ) : ℕ := l.foldl (fun acc v ↦ acc ||| (1 <<< v)) 0

/-- First `4`-uniform hypergraph `H₁` on `{0..6}` (`fig:h1h2`, `a = 0 .. g = 6`). -/
def compH1 : Hypergraph ℕ ℕ :=
  mkHypergraph 7 [[0,1,2,3], [0,1,2,4], [0,1,3,5], [0,2,5,6]] (by decide)
/-- Second `4`-uniform hypergraph `H₂` on `{0..6}` (`fig:h1h2`, `a = 0 .. g = 6`). -/
def compH2 : Hypergraph ℕ ℕ :=
  mkHypergraph 7 [[0,1,2,3], [0,1,2,4], [0,1,5,6], [0,2,5,6]] (by decide)
/-- Third `4`-uniform hypergraph `H₃` on `{0..7}` (`fig:h3h4`, `a = 0 .. h = 7`). -/
def compH3 : Hypergraph ℕ ℕ :=
  mkHypergraph 8 [[0,1,2,7], [0,1,3,7], [0,1,4,7], [0,2,5,7], [0,3,6,7]] (by decide)
/-- Fourth `4`-uniform hypergraph `H₄` on `{0..7}` (`fig:h3h4`, `a = 0 .. h = 7`). -/
def compH4 : Hypergraph ℕ ℕ :=
  mkHypergraph 8 [[0,1,2,7], [0,1,3,7], [0,1,4,7], [0,2,5,7], [0,5,6,7]] (by decide)
@[simp] lemma compH1_verts : compH1.verts = Finset.range 7 := by rfl
@[simp] lemma compH1_edges : compH1.edges = Finset.range 4 := by rfl
@[simp] lemma compH2_verts : compH2.verts = Finset.range 7 := by rfl
@[simp] lemma compH2_edges : compH2.edges = Finset.range 4 := by rfl
@[simp] lemma compH3_verts : compH3.verts = Finset.range 8 := by rfl
@[simp] lemma compH3_edges : compH3.edges = Finset.range 5 := by rfl
@[simp] lemma compH4_verts : compH4.verts = Finset.range 8 := by rfl
@[simp] lemma compH4_edges : compH4.edges = Finset.range 5 := by rfl
theorem compH1_inc_spec :
    compH1.inc 0 = ↑[0, 1, 2, 3] ∧ compH1.inc 1 = ↑[0, 1, 2, 4] ∧
      compH1.inc 2 = ↑[0, 1, 3, 5] ∧ compH1.inc 3 = ↑[0, 2, 5, 6] := ⟨rfl, rfl, rfl, rfl⟩
theorem compH2_inc_spec :
    compH2.inc 0 = ↑[0, 1, 2, 3] ∧ compH2.inc 1 = ↑[0, 1, 2, 4] ∧
      compH2.inc 2 = ↑[0, 1, 5, 6] ∧ compH2.inc 3 = ↑[0, 2, 5, 6] := ⟨rfl, rfl, rfl, rfl⟩
theorem compH3_inc_spec :
    compH3.inc 0 = ↑[0, 1, 2, 7] ∧ compH3.inc 1 = ↑[0, 1, 3, 7] ∧ compH3.inc 2 = ↑[0, 1, 4, 7] ∧
      compH3.inc 3 = ↑[0, 2, 5, 7] ∧ compH3.inc 4 = ↑[0, 3, 6, 7] := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem compH4_inc_spec :
    compH4.inc 0 = ↑[0, 1, 2, 7] ∧ compH4.inc 1 = ↑[0, 1, 3, 7] ∧ compH4.inc 2 = ↑[0, 1, 4, 7] ∧
      compH4.inc 3 = ↑[0, 2, 5, 7] ∧ compH4.inc 4 = ↑[0, 5, 6, 7] := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma mk_isUniform {v : ℕ} {ls : List (List ℕ)} {hs}
    (hu : (ls.all fun l ↦ decide (l.length = 4)) = true) :
    (mkHypergraph v ls hs).IsUniform 4 := by
  rw [Hypergraph.isUniform_iff]; intro e he; have he' : e < ls.length := Finset.mem_range.mp he
  have hmem : ls.getD e [] ∈ ls := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he']; exact List.getElem_mem he'
  rw [Hypergraph.edgeDeg_def]; dsimp only [mkHypergraph]
  rw [ite_eq_left_iff.mpr fun h ↦ (h he').elim, Multiset.coe_card]
  exact of_decide_eq_true (List.all_eq_true.mp hu _ hmem)
private lemma hasDegGtOne_of_isUniform_four {H : Hypergraph ℕ ℕ} (h : H.IsUniform 4) :
    H.HasDegGtOne := by rw [Hypergraph.hasDegGtOne_iff]; intro e he; rw [h e he]; omega
theorem compH1_isUniform : compH1.IsUniform 4 := mk_isUniform (by decide)
theorem compH2_isUniform : compH2.IsUniform 4 := mk_isUniform (by decide)
theorem compH3_isUniform : compH3.IsUniform 4 := mk_isUniform (by decide)
theorem compH4_isUniform : compH4.IsUniform 4 := mk_isUniform (by decide)
theorem compH1_hasDegGtOne : compH1.HasDegGtOne := hasDegGtOne_of_isUniform_four compH1_isUniform
theorem compH2_hasDegGtOne : compH2.HasDegGtOne := hasDegGtOne_of_isUniform_four compH2_isUniform
theorem compH3_hasDegGtOne : compH3.HasDegGtOne := hasDegGtOne_of_isUniform_four compH3_isUniform
theorem compH4_hasDegGtOne : compH4.HasDegGtOne := hasDegGtOne_of_isUniform_four compH4_isUniform

private def h1Masks : List ℕ := [[0,1,2,3],[0,1,2,4],[0,1,3,5],[0,2,5,6]].map listMask
private def h2Masks : List ℕ := [[0,1,2,3],[0,1,2,4],[0,1,5,6],[0,2,5,6]].map listMask
private def h3Masks : List ℕ := [[0,1,2,7],[0,1,3,7],[0,1,4,7],[0,2,5,7],[0,3,6,7]].map listMask
private def h4Masks : List ℕ := [[0,1,2,7],[0,1,3,7],[0,1,4,7],[0,2,5,7],[0,5,6,7]].map listMask
private lemma rkAgrees_compH1 : RkAgrees 4 (hubRk 7 h1Masks) compH1.associatedPolymatroid :=
  rkAgrees_hubRk (by omega) h1Masks rfl rfl (by simp only [compH1, mkHypergraph, h1Masks]; decide)
    (by decide)
private lemma rkAgrees_compH2 : RkAgrees 4 (hubRk 7 h2Masks) compH2.associatedPolymatroid :=
  rkAgrees_hubRk (by omega) h2Masks rfl rfl (by simp only [compH2, mkHypergraph, h2Masks]; decide)
    (by decide)
private lemma rkAgrees_compH3 : RkAgrees 5 (hubRk 8 h3Masks) compH3.associatedPolymatroid :=
  rkAgrees_hubRk (by omega) h3Masks rfl rfl (by simp only [compH3, mkHypergraph, h3Masks]; decide)
    (by decide)
private lemma rkAgrees_compH4 : RkAgrees 5 (hubRk 8 h4Masks) compH4.associatedPolymatroid :=
  rkAgrees_hubRk (by omega) h4Masks rfl rfl (by simp only [compH4, mkHypergraph, h4Masks]; decide)
    (by decide)
private lemma r_of_rkAgrees {n : ℕ} {r : List ℕ → ℕ} {P : Polymatroid ℕ} (h : RkAgrees n r P) :
    P.r = r (List.range n) := by
  rw [← Polymatroid.rk_ground, h.1, ← setOf_mem_range, ← h.2 _ fun _ hx ↦ List.mem_range.mp hx]
lemma associatedPolymatroid_r_compH1 : compH1.associatedPolymatroid.r = 6 :=
  (r_of_rkAgrees rkAgrees_compH1).trans rfl
lemma associatedPolymatroid_r_compH2 : compH2.associatedPolymatroid.r = 6 :=
  (r_of_rkAgrees rkAgrees_compH2).trans rfl
lemma associatedPolymatroid_r_compH3 : compH3.associatedPolymatroid.r = 7 :=
  (r_of_rkAgrees rkAgrees_compH3).trans rfl
lemma associatedPolymatroid_r_compH4 : compH4.associatedPolymatroid.r = 7 :=
  (r_of_rkAgrees rkAgrees_compH4).trans rfl

private lemma mk_globalParams {H : Hypergraph ℕ ℕ} {v e : ℕ} (hV : H.verts = Finset.range v)
    (hv : 2 ≤ v) (hE : H.edges = Finset.range e) (hU : H.IsUniform 4)
    (hr : H.associatedPolymatroid.r = v - 1) : H.globalParams = (v, 1, e, 4 * e) := by
  have hord : H.order = v := by rw [Hypergraph.order_def, hV, Finset.card_range]
  have hsz : H.size = e := by rw [Hypergraph.size_def, hE, Finset.card_range]
  have hdeg : H.totalDeg = 4 * e := by
    rw [Hypergraph.totalDeg_def, H.subDeg_eq_mul_card_of_isUniform hU Finset.Subset.rfl, hE,
      Finset.card_range]
  have hpos : 1 ≤ H.totalCompCount := by
    rw [Hypergraph.totalCompCount_def, Hypergraph.compCount_def]
    exact H.toMultiHypergraph.one_le_edgeCompCount_of_nonempty
      ⟨0, by rw [Hypergraph.toMultiHypergraph_verts, hV]; exact Finset.mem_range.mpr (by omega)⟩ _
  have hr' := H.associatedPolymatroid_r; rw [hr, hord] at hr'
  rw [Hypergraph.globalParams_def, hord, show H.totalCompCount = 1 by omega, hsz, hdeg]
private lemma sameGlobalParams_of_eq {H₁ H₂ : Hypergraph ℕ ℕ}
    (h : H₁.globalParams = H₂.globalParams) : H₁.SameGlobalParams H₂ := by
  rw [Hypergraph.globalParams_def, Hypergraph.globalParams_def] at h
  rw [Hypergraph.sameGlobalParams_iff]; simpa using h
theorem globalParams_compH1 : compH1.globalParams = (7, 1, 4, 16) :=
  mk_globalParams rfl (by omega) rfl compH1_isUniform associatedPolymatroid_r_compH1
theorem globalParams_compH2 : compH2.globalParams = (7, 1, 4, 16) :=
  mk_globalParams rfl (by omega) rfl compH2_isUniform associatedPolymatroid_r_compH2
theorem globalParams_compH3 : compH3.globalParams = (8, 1, 5, 20) :=
  mk_globalParams rfl (by omega) rfl compH3_isUniform associatedPolymatroid_r_compH3
theorem globalParams_compH4 : compH4.globalParams = (8, 1, 5, 20) :=
  mk_globalParams rfl (by omega) rfl compH4_isUniform associatedPolymatroid_r_compH4
theorem sameGlobalParams_compH1_compH2 : compH1.SameGlobalParams compH2 :=
  sameGlobalParams_of_eq (globalParams_compH1.trans globalParams_compH2.symm)
theorem sameGlobalParams_compH3_compH4 : compH3.SameGlobalParams compH4 :=
  sameGlobalParams_of_eq (globalParams_compH3.trans globalParams_compH4.symm)
private lemma bkp_eq_biToMv {n : ℕ} {r : List ℕ → ℕ} {H : Hypergraph ℕ ℕ}
    (h : RkAgrees n r H.associatedPolymatroid) : bkpHyperTutte H = biToMv (evalBkp n r) := by
  rw [bkpHyperTutte_def, biToMv_evalBkp n r h]
private lemma thg_eq_biToMv {n : ℕ} {r : List ℕ → ℕ} {H : Hypergraph ℕ ℕ} (hU : H.IsUniform 4)
    (h : RkAgrees n r H.associatedPolymatroid) : hyperTuttePoly H = biToMv (evalKPoly 3 n r) := by
  rw [hyperTuttePoly_eq_kPolyTutte_of_isUniform hU, biToMv_evalKPoly 3 n r h]

/-- `T_HG(H₁) = T_HG(H₂)` on the first `4`-uniform comparison pair. -/
theorem hyperTuttePoly_compH1_eq_compH2 : hyperTuttePoly compH1 = hyperTuttePoly compH2 := by
  rw [thg_eq_biToMv compH1_isUniform rkAgrees_compH1,
    thg_eq_biToMv compH2_isUniform rkAgrees_compH2]; exact congrArg biToMv rfl
/-- Explicit bivariate formula for `𝓣_P(H₁)`. -/
theorem bkpHyperTutte_compH1 :
    bkpHyperTutte compH1 = X₂ ^ 4 + 4 * X₂ ^ 3 * Y₂ + 2 * X₂ ^ 3 + 6 * X₂ ^ 2 * Y₂ ^ 2 +
      4 * X₂ ^ 2 * Y₂ + X₂ ^ 2 + 4 * X₂ * Y₂ ^ 3 + 2 * X₂ * Y₂ ^ 2 + X₂ * Y₂ - 3 * X₂ +
      Y₂ ^ 4 - 1 := by
  have hval : evalBkp 4 (hubRk 7 h1Masks) =
      [[-1, 0, 0, 0, 1], [-3, 1, 2, 4], [1, 4, 6], [2, 4], [1]] := rfl
  rw [bkp_eq_biToMv rkAgrees_compH1, hval]
  simp only [biToMv, uniToMv, map_neg, map_one, map_zero, map_ofNat]; ring
/-- Explicit bivariate formula for `𝓣_P(H₂)`. -/
theorem bkpHyperTutte_compH2 :
    bkpHyperTutte compH2 = X₂ ^ 4 + 4 * X₂ ^ 3 * Y₂ + 2 * X₂ ^ 3 + 6 * X₂ ^ 2 * Y₂ ^ 2 +
      4 * X₂ ^ 2 * Y₂ + X₂ ^ 2 + 4 * X₂ * Y₂ ^ 3 + 2 * X₂ * Y₂ ^ 2 - 4 * X₂ + Y₂ ^ 4 -
      Y₂ ^ 2 := by
  have hval : evalBkp 4 (hubRk 7 h2Masks) =
      [[0, 0, -1, 0, 1], [-4, 0, 2, 4], [1, 4, 6], [2, 4], [1]] := rfl
  rw [bkp_eq_biToMv rkAgrees_compH2, hval]
  simp only [biToMv, uniToMv, map_neg, map_one, map_zero, map_ofNat]; ring
/-- Differing monomial coefficients of `𝓣_P(H₁)` and `𝓣_P(H₂)` (`tab:pair1-tp`). -/
theorem table1_bkpHyperTutte_compH1_compH2 :
    ∀ row ∈ [((1, 1), (1, 0)), ((1, 0), (-3, -4)), ((0, 2), (0, -1)), ((0, 0), (-1, 0))],
      ((bkpHyperTutte compH1).coeff (xyDeg row.1.1 row.1.2),
       (bkpHyperTutte compH2).coeff (xyDeg row.1.1 row.1.2)) = row.2 := by
  simp only [bkp_eq_biToMv rkAgrees_compH1, bkp_eq_biToMv rkAgrees_compH2, coeff_biToMv]; decide
/-- `𝓣_P(H₁) ≠ 𝓣_P(H₂)` on the first `4`-uniform comparison pair. -/
theorem bkpHyperTutte_compH1_ne_compH2 : bkpHyperTutte compH1 ≠ bkpHyperTutte compH2 := by
  intro h; have h1 := table1_bkpHyperTutte_compH1_compH2 ((1, 1), (1, 0)) (by simp)
  rw [h] at h1; simp at h1; omega
/-- `𝓣_P(H₃) = 𝓣_P(H₄)` on the second `4`-uniform comparison pair. -/
theorem bkpHyperTutte_compH3_eq_compH4 : bkpHyperTutte compH3 = bkpHyperTutte compH4 := by
  rw [bkp_eq_biToMv rkAgrees_compH3, bkp_eq_biToMv rkAgrees_compH4]; exact congrArg biToMv rfl
/-- Full bivariate polynomial formula for `T_HG(H₃; x, y)` (lines 2296–2300). -/
theorem hyperTuttePoly_compH3 :
    hyperTuttePoly compH3 = X₂ ^ 7 - 7 * X₂ ^ 6 + 21 * X₂ ^ 5 - 30 * X₂ ^ 4 +
      5 * X₂ ^ 3 * Y₂ ^ 2 - 10 * X₂ ^ 3 * Y₂ + 20 * X₂ ^ 3 + 5 * X₂ ^ 2 * Y₂ ^ 4 -
      20 * X₂ ^ 2 * Y₂ ^ 3 + 15 * X₂ ^ 2 * Y₂ ^ 2 + 15 * X₂ ^ 2 * Y₂ - 6 * X₂ ^ 2 +
      3 * X₂ * Y₂ ^ 6 - 18 * X₂ * Y₂ ^ 5 + 35 * X₂ * Y₂ ^ 4 - 16 * X₂ * Y₂ ^ 3 -
      12 * X₂ * Y₂ ^ 2 - 6 * X₂ * Y₂ + X₂ + Y₂ ^ 8 - 8 * Y₂ ^ 7 + 25 * Y₂ ^ 6 -
      36 * Y₂ ^ 5 + 20 * Y₂ ^ 4 + Y₂ ^ 2 + Y₂ := by
  have hval : evalKPoly 3 5 (hubRk 8 h3Masks) =
      [[0, 1, 1, 0, 20, -36, 25, -8, 1], [1, -6, -12, -16, 35, -18, 3], [-6, 15, 15, -20, 5],
       [20, -10, 5], [-30], [21], [-7], [1]] := rfl
  rw [thg_eq_biToMv compH3_isUniform rkAgrees_compH3, hval]
  simp only [biToMv, uniToMv, map_neg, map_one, map_zero, map_ofNat]; ring
/-- Full bivariate polynomial formula for `T_HG(H₄; x, y)` (lines 2304–2308). -/
theorem hyperTuttePoly_compH4 :
    hyperTuttePoly compH4 = X₂ ^ 7 - 7 * X₂ ^ 6 + 21 * X₂ ^ 5 - 30 * X₂ ^ 4 +
      5 * X₂ ^ 3 * Y₂ ^ 2 - 10 * X₂ ^ 3 * Y₂ + 20 * X₂ ^ 3 + 4 * X₂ ^ 2 * Y₂ ^ 4 -
      16 * X₂ ^ 2 * Y₂ ^ 3 + 9 * X₂ ^ 2 * Y₂ ^ 2 + 19 * X₂ ^ 2 * Y₂ - 7 * X₂ ^ 2 +
      3 * X₂ * Y₂ ^ 6 - 18 * X₂ * Y₂ ^ 5 + 37 * X₂ * Y₂ ^ 4 - 22 * X₂ * Y₂ ^ 3 -
      6 * X₂ * Y₂ ^ 2 - 8 * X₂ * Y₂ + X₂ + Y₂ ^ 8 - 8 * Y₂ ^ 7 + 25 * Y₂ ^ 6 -
      36 * Y₂ ^ 5 + 19 * Y₂ ^ 4 + 2 * Y₂ ^ 3 + Y₂ := by
  have hval : evalKPoly 3 5 (hubRk 8 h4Masks) =
      [[0, 1, 0, 2, 19, -36, 25, -8, 1], [1, -8, -6, -22, 37, -18, 3], [-7, 19, 9, -16, 4],
       [20, -10, 5], [-30], [21], [-7], [1]] := rfl
  rw [thg_eq_biToMv compH4_isUniform rkAgrees_compH4, hval]
  simp only [biToMv, uniToMv, map_neg, map_one, map_zero, map_ofNat]; ring
/-- Differing monomial coefficients of `T_HG(H₃)` and `T_HG(H₄)` (`tab:pair2-thg`). -/
theorem table2_hyperTuttePoly_compH3_compH4 :
    ∀ row ∈ [((2, 4), (5, 4)), ((2, 3), (-20, -16)), ((2, 2), (15, 9)), ((2, 1), (15, 19)),
        ((2, 0), (-6, -7)), ((1, 4), (35, 37)), ((1, 3), (-16, -22)), ((1, 2), (-12, -6)),
        ((1, 1), (-6, -8)), ((0, 4), (20, 19)), ((0, 3), (0, 2)), ((0, 2), (1, 0))],
      ((hyperTuttePoly compH3).coeff (xyDeg row.1.1 row.1.2),
       (hyperTuttePoly compH4).coeff (xyDeg row.1.1 row.1.2)) = row.2 := by
  simp only [thg_eq_biToMv compH3_isUniform rkAgrees_compH3,
    thg_eq_biToMv compH4_isUniform rkAgrees_compH4, coeff_biToMv]; decide
/-- `T_HG(H₃) ≠ T_HG(H₄)` on the second `4`-uniform comparison pair. -/
theorem hyperTuttePoly_compH3_ne_compH4 : hyperTuttePoly compH3 ≠ hyperTuttePoly compH4 := by
  intro h; have h1 := table2_hyperTuttePoly_compH3_compH4 ((2, 4), (5, 4)) (by simp)
  rw [h] at h1; simp at h1; omega

/-- Explicit `4`-uniform hypergraph pairs `(H₁, H₂)` and `(H₃, H₄)`, each sharing identical
global parameters, witnessing that neither `T_HG` nor `𝓣_P` determines the other. -/
theorem exists_isUniform_four_sameGlobalParams_incomparable_hyperTutte_bkpHyperTutte :
    ∃ H₁ H₂ H₃ H₄ : Hypergraph ℕ ℕ,
      H₁.IsUniform 4 ∧ H₂.IsUniform 4 ∧ H₃.IsUniform 4 ∧ H₄.IsUniform 4 ∧
      H₁.SameGlobalParams H₂ ∧ H₃.SameGlobalParams H₄ ∧
      hyperTuttePoly H₁ = hyperTuttePoly H₂ ∧ bkpHyperTutte H₁ ≠ bkpHyperTutte H₂ ∧
      bkpHyperTutte H₃ = bkpHyperTutte H₄ ∧ hyperTuttePoly H₃ ≠ hyperTuttePoly H₄ :=
  ⟨compH1, compH2, compH3, compH4, compH1_isUniform, compH2_isUniform, compH3_isUniform,
    compH4_isUniform, sameGlobalParams_compH1_compH2, sameGlobalParams_compH3_compH4,
    hyperTuttePoly_compH1_eq_compH2, bkpHyperTutte_compH1_ne_compH2,
    bkpHyperTutte_compH3_eq_compH4, hyperTuttePoly_compH3_ne_compH4⟩
/-- `T_HG` and `𝓣_P` are incomparable in distinguishing power on `{H | H.IsUniform 4}`. -/
theorem incomparableOn_isUniform_four_hyperTuttePoly_bkpHyperTutte :
    IncomparableOn {H : Hypergraph ℕ ℕ | H.IsUniform 4} hyperTuttePoly bkpHyperTutte := by
  rw [incomparableOn_iff]
  exact ⟨⟨compH1, compH1_isUniform, compH2, compH2_isUniform, hyperTuttePoly_compH1_eq_compH2,
      bkpHyperTutte_compH1_ne_compH2⟩, ⟨compH3, compH3_isUniform, compH4, compH4_isUniform,
      bkpHyperTutte_compH3_eq_compH4, hyperTuttePoly_compH3_ne_compH4⟩⟩
theorem incomparableOn_hasDegGtOne_hyperTuttePoly_bkpHyperTutte :
    IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperTuttePoly bkpHyperTutte :=
  incomparableOn_isUniform_four_hyperTuttePoly_bkpHyperTutte.mono
    fun _ hH ↦ hasDegGtOne_of_isUniform_four hH
theorem incomparable_hyperTuttePoly_bkpHyperTutte :
    Incomparable (hyperTuttePoly : Hypergraph ℕ ℕ → MvPolynomial (Fin 2) ℤ) bkpHyperTutte :=
  incomparableOn_isUniform_four_hyperTuttePoly_bkpHyperTutte.incomparable

/-! ### 4. Characteristic Polynomial is Not a Specialization of `𝓣_P` -/
/-- On any `(k + 1)`-uniform hypergraph `H` with `k` odd,
`χ(P_H; x) = (-1)^{r(P_H)} T_HG(H; 1 - x, 0)`. -/
theorem polyCharPoly_associatedPolymatroid_of_isUniform_even {V E : Type*} {k : ℕ} (hk : Odd k)
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) :
    polyCharPoly H.associatedPolymatroid = (-1 : Polynomial ℤ) ^ H.associatedPolymatroid.r *
      MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1 - Polynomial.X, 0]
        (hyperTuttePoly H) := by
  have hchar := charPoly_eq_kPolyTutte_odd hk (H.isKPolymatroid_associatedPolymatroid hH)
    (-Polynomial.X : Polynomial ℤ)
  have hid : Polynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) Polynomial.X
      (polyCharPoly H.associatedPolymatroid) = polyCharPoly H.associatedPolymatroid := by
    rw [show Int.castRingHom (Polynomial ℤ) = Polynomial.C by ext n; simp, Polynomial.eval₂_C_X]
  rw [neg_neg, hid, ← hyperTuttePoly_eq_kPolyTutte_of_isUniform hH,
    show (-Polynomial.X : Polynomial ℤ) + 1 = 1 - Polynomial.X by ring] at hchar; exact hchar.symm
private lemma eval_charPoly_r7 {H : Hypergraph ℕ ℕ} (hU : H.IsUniform 4)
    (hr : H.associatedPolymatroid.r = 7) {q : MvPolynomial (Fin 2) ℤ}
    (hq : hyperTuttePoly H = q) :
    polyCharPoly H.associatedPolymatroid = (-1 : Polynomial ℤ) ^ 7 *
      (MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1 - Polynomial.X, 0]) q := by
  rw [polyCharPoly_associatedPolymatroid_of_isUniform_even (k := 3) ⟨1, rfl⟩ hU, hr, hq]; rfl
/-- Explicit characteristic polynomial `χ(P_{H₃}; x) = x^7 - 5 x^4 + 5 x^3 - x`. -/
theorem polyCharPoly_compH3 : polyCharPoly compH3.associatedPolymatroid =
    Polynomial.X ^ 7 - 5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 - Polynomial.X := by
  rw [eval_charPoly_r7 compH3_isUniform associatedPolymatroid_r_compH3 hyperTuttePoly_compH3]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
/-- Explicit characteristic polynomial `χ(P_{H₄}; x) = x^7 - 5 x^4 + 5 x^3 + x^2 - 3 x + 1`. -/
theorem polyCharPoly_compH4 : polyCharPoly compH4.associatedPolymatroid =
    Polynomial.X ^ 7 - 5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 + Polynomial.X ^ 2 -
      3 * Polynomial.X + 1 := by
  rw [eval_charPoly_r7 compH4_isUniform associatedPolymatroid_r_compH4 hyperTuttePoly_compH4]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
/-- `χ(P_{H₃}; x) ≠ χ(P_{H₄}; x)`. -/
theorem polyCharPoly_compH3_ne_compH4 :
    polyCharPoly compH3.associatedPolymatroid ≠ polyCharPoly compH4.associatedPolymatroid := by
  intro h; have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  rw [polyCharPoly_compH3, polyCharPoly_compH4] at hc; simp at hc
/-- Explicit `3`-polymatroids associated to `H₃, H₄` with ground size `5` and total rank `7`
sharing `𝓣_P` while having distinct characteristic polynomials `χ`. -/
theorem exists_three_polymatroid_bkpTutte_eq_polyCharPoly_ne :
    ∃ P₁ P₂ : Polymatroid ℕ, P₁.IsKPolymatroid 3 ∧ P₂.IsKPolymatroid 3 ∧
      (∃ H₁ : Hypergraph ℕ ℕ, H₁.IsUniform 4 ∧ H₁.associatedPolymatroid = P₁) ∧
      (∃ H₂ : Hypergraph ℕ ℕ, H₂.IsUniform 4 ∧ H₂.associatedPolymatroid = P₂) ∧
      P₁.E.ncard = 5 ∧ P₂.E.ncard = 5 ∧ P₁.r = 7 ∧ P₂.r = 7 ∧
      bkpTutte P₁ = bkpTutte P₂ ∧ polyCharPoly P₁ ≠ polyCharPoly P₂ := by
  refine ⟨compH3.associatedPolymatroid, compH4.associatedPolymatroid,
    compH3.isKPolymatroid_associatedPolymatroid compH3_isUniform,
    compH4.isKPolymatroid_associatedPolymatroid compH4_isUniform,
    ⟨compH3, compH3_isUniform, rfl⟩, ⟨compH4, compH4_isUniform, rfl⟩, ?_, ?_,
    associatedPolymatroid_r_compH3, associatedPolymatroid_r_compH4,
    by simpa only [bkpHyperTutte_def] using bkpHyperTutte_compH3_eq_compH4,
    polyCharPoly_compH3_ne_compH4⟩
  · rw [compH3.card_ground_associatedPolymatroid, Hypergraph.size_def, compH3_edges]; rfl
  · rw [compH4.card_ground_associatedPolymatroid, Hypergraph.size_def, compH4_edges]; rfl
/-- `polyCharPoly` is not determined by `bkpTutte` on `3`-polymatroids of `4`-uniform
hypergraphs. -/
theorem not_lessDistinguishingOn_polyCharPoly_bkpTutte :
    ¬ LessDistinguishingOn
      {P : Polymatroid ℕ | ∃ H : Hypergraph ℕ ℕ, H.IsUniform 4 ∧ H.associatedPolymatroid = P}
      polyCharPoly bkpTutte := by
  rw [lessDistinguishingOn_iff]; intro h
  have hEq : bkpTutte compH3.associatedPolymatroid = bkpTutte compH4.associatedPolymatroid := by
    simpa only [bkpHyperTutte_def] using bkpHyperTutte_compH3_eq_compH4
  exact polyCharPoly_compH3_ne_compH4
    (h ⟨compH3, compH3_isUniform, rfl⟩ ⟨compH4, compH4_isUniform, rfl⟩ hEq)
theorem not_lessDistinguishing_polyCharPoly_bkpTutte :
    ¬ LessDistinguishing (polyCharPoly : Polymatroid ℕ → Polynomial ℤ) bkpTutte := fun h ↦
  not_lessDistinguishingOn_polyCharPoly_bkpTutte <|
    (lessDistinguishingOn_iff _ _ _).mpr fun _ _ _ _ hEq ↦ (lessDistinguishing_iff _ _).mp h hEq
/-- Over any commutative ring `R` admitting an injective `ι : Polynomial ℤ →+* R`, no prefactor
`c (|E(P)|, r(P))` and evaluation point `(u, v)` recover `χ(P)` from `𝓣_P(u, v)`, even on
`3`-polymatroids associated to `4`-uniform hypergraphs. -/
theorem polyCharPoly_not_specialization_of_bkpTutte_on_uniformFour {R : Type*} [CommRing R]
    {ι : Polynomial ℤ →+* R} (hι : Function.Injective ι) (c : ℕ × ℕ → R) (u v : R) :
    ¬ ∀ P ∈ {P : Polymatroid ℕ |
          ∃ H : Hypergraph ℕ ℕ, H.IsUniform 4 ∧ H.associatedPolymatroid = P},
        ι (polyCharPoly P) =
          c (P.E.ncard, P.r) * MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (bkpTutte P) := by
  intro h
  have h3 := h compH3.associatedPolymatroid ⟨compH3, compH3_isUniform, rfl⟩
  have h4 := h compH4.associatedPolymatroid ⟨compH4, compH4_isUniform, rfl⟩
  have hcard : compH3.associatedPolymatroid.E.ncard = compH4.associatedPolymatroid.E.ncard := by
    rw [compH3.card_ground_associatedPolymatroid, compH4.card_ground_associatedPolymatroid,
      Hypergraph.size_def, Hypergraph.size_def, compH3_edges, compH4_edges]
  have hr : compH3.associatedPolymatroid.r = compH4.associatedPolymatroid.r := by
    rw [associatedPolymatroid_r_compH3, associatedPolymatroid_r_compH4]
  have hbkp : bkpTutte compH3.associatedPolymatroid = bkpTutte compH4.associatedPolymatroid := by
    simpa only [bkpHyperTutte_def] using bkpHyperTutte_compH3_eq_compH4
  rw [hcard, hr, hbkp, ← h4] at h3; exact polyCharPoly_compH3_ne_compH4 (hι h3)
/-- `polyCharPoly` cannot be obtained as any ring-evaluation specialization of `bkpTutte` up to a
prefactor depending on `(|E(P)|, r(P))`. -/
theorem polyCharPoly_not_specialization_of_bkpTutte {R : Type*} [CommRing R]
    {ι : Polynomial ℤ →+* R} (hι : Function.Injective ι) (c : ℕ × ℕ → R) (u v : R) :
    ¬ ∀ P : Polymatroid ℕ, ι (polyCharPoly P) =
        c (P.E.ncard, P.r) * MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (bkpTutte P) :=
  fun h ↦ polyCharPoly_not_specialization_of_bkpTutte_on_uniformFour hι c u v fun P _ ↦ h P
end ComparisonExamples
end Papers.arxiv_2607_16334
