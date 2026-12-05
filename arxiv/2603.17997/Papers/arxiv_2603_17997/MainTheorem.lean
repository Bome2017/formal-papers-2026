module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "The Ferrers bound for
   spanning trees in bipartite graphs", arXiv:2603.17997, https://arxiv.org/abs/2603.17997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17997.DeterminantReduction
public import Papers.arxiv_2603_17997.SpectralIngredients

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ehrenborg's Ferrers Bound and Equality Characterization

Formalizes the projection decomposition of the reduced matrix `M`, the eigenvalue majorization
property via Ky Fan's maximum principle, Ehrenborg's spanning-tree bound for connected bipartite
graphs, the complete characterization of equality via Ferrers graphs, and non-degenerate concrete
witnesses (`arXiv:2603.17997`).

## Main declarations

* Projection decomposition and trace identities: `reducedMatrix_eq_sum_projQ`,
  `trace_projQ_mul_reducedMatrix_inter`, `trace_projQ_mul_reducedMatrix`.
* Initial segments and eigenvalue majorization: `initSeg`, `initSeg_def`, `mem_initSeg`,
  `card_initSeg`, `initSeg_nonempty`, `initSeg_subset_of_le`, `sum_initSeg`,
  `isOrthProjection_projQ`, `partial_sum_eigenvalues₀_reducedMatrix_ge`,
  `sum_eigenvalues₀_reducedMatrix_eq`, `majorizes_eigenvalues₀_reducedMatrix_deg`.
* Main theorem and variants: `ferrers_bound`, `ferrers_bound_eq_iff_isFerrers`,
  `ferrers_bound_and_eq_iff`, `ferrers_bound_prod_degree`.
* Concrete non-degenerate witnesses on `Fin 5`: `ferrers32Graph`, `ferrers32X`, `ferrers32Y`,
  `isFerrers_ferrers32`, `ferrersInvariant_ferrers32`, `spanningTreeCount_ferrers32`,
  `spanningTreeCount_eq_ferrersInvariant_ferrers32`, `path5Graph`, `path5X`, `path5Y`,
  `isBipartiteWith_path5`, `connected_path5`, `not_isFerrers_path5`, `ferrersInvariant_path5`,
  `spanningTreeCount_path5`, `spanningTreeCount_lt_ferrersInvariant_path5`.

## Source correspondence

`ferrers.tex`:
* Section 3, `\label{lem:M-sumQ}`: `reducedMatrix_eq_sum_projQ`,
  `trace_projQ_mul_reducedMatrix_inter`, `trace_projQ_mul_reducedMatrix`.
* Section 3, `\label{prop:majorization}`: `initSeg`,
  `isOrthProjection_projQ`, `partial_sum_eigenvalues₀_reducedMatrix_ge`,
  `sum_eigenvalues₀_reducedMatrix_eq`, `majorizes_eigenvalues₀_reducedMatrix_deg`.
* Section 1 & Section 4, `\label{thm:main}`: `ferrers_bound`, `ferrers_bound_eq_iff_isFerrers`,
  `ferrers_bound_and_eq_iff`, `ferrers_bound_prod_degree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17997

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Projection decomposition of `M` and trace identities -/

section SumProjQ

/-- Decomposition of the reduced matrix `M = L_X + (|Y| / |X|) J` as the sum over `y ∈ Y` of the
neighborhood orthogonal projections `projQ (nbhdLeft G X y)`. -/
theorem reducedMatrix_eq_sum_projQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty) :
    reducedMatrix G X Y = ∑ y : Y, projQ (nbhdLeft G X y.1) := by
  rw [reducedMatrix_def, schurLaplacian_eq_sum_projDiff hbip hconn hX]
  simp_rw [projQ_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_coe, div_eq_mul_inv]

/-- Trace of `projQ I * reducedMatrix G X Y` expressed via neighborhood intersections and the
overlap defect. -/
theorem trace_projQ_mul_reducedMatrix_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty)
    {I : Finset X} (hI : I.Nonempty) :
    (projQ I * reducedMatrix G X Y).trace =
      ∑ y : Y, ((I ∩ nbhdLeft G X y.1).card : ℝ) +
        ∑ y : Y, overlapDefect I (nbhdLeft G X y.1) := by
  rw [reducedMatrix_eq_sum_projQ hbip hconn hX, Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ y : Y,
      (projQ I * projQ (nbhdLeft G X y.1)).trace =
        ((I ∩ nbhdLeft G X y.1).card : ℝ) + overlapDefect I (nbhdLeft G X y.1) :=
    fun y ↦ trace_projQ_mul_projQ hI (nbhdLeft_nonempty_of_connected hbip hconn hX y.2)
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib]

/-- Trace of `projQ I * reducedMatrix G X Y` expressed as the sum of vertex degrees over `I` plus
the total overlap defect. -/
theorem trace_projQ_mul_reducedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty)
    {I : Finset X} (hI : I.Nonempty) :
    (projQ I * reducedMatrix G X Y).trace =
      (∑ x ∈ I, (G.degree x.1 : ℝ)) + ∑ y : Y, overlapDefect I (nbhdLeft G X y.1) := by
  rw [trace_projQ_mul_reducedMatrix_inter hbip hconn hX hI]
  have hdeg : (∑ x ∈ I, (G.degree x.1 : ℝ)) = ∑ y : Y, ((I ∩ nbhdLeft G X y.1).card : ℝ) := by
    have hnat := sum_degree_eq_sum_card_inter hbip I
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
    simpa only [Nat.cast_sum] using hcast
  rw [hdeg]

end SumProjQ

/-! ### 2. Initial segments and eigenvalue majorization -/

section InitSegAndMajorization

/-- Initial segment `[k] = {eX 0, ..., eX (k - 1)}` of `X` under a linear ordering `eX`. -/
def initSeg {X : Type*} [Fintype X] [DecidableEq X] (eX : Fin (Fintype.card X) ≃ X)
    (k : ℕ) : Finset X :=
  (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i.val < k).image eX

/-- Definitional formula for `initSeg`. -/
theorem initSeg_def {X : Type*} [Fintype X] [DecidableEq X] (eX : Fin (Fintype.card X) ≃ X)
    (k : ℕ) :
    initSeg eX k = (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i.val < k).image eX := rfl

/-- Membership criterion for `initSeg`. -/
@[simp, grind =]
theorem mem_initSeg {X : Type*} [Fintype X] [DecidableEq X] (eX : Fin (Fintype.card X) ≃ X)
    (k : ℕ) (x : X) :
    x ∈ initSeg eX k ↔ (eX.symm x).val < k := by
  rw [initSeg_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    refine ⟨eX.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, eX.apply_symm_apply x⟩

/-- Cardinality of `initSeg eX k` when `k ≤ Fintype.card X`. -/
theorem card_initSeg {X : Type*} [Fintype X] [DecidableEq X] (eX : Fin (Fintype.card X) ≃ X)
    {k : ℕ} (hk : k ≤ Fintype.card X) :
    (initSeg eX k).card = k := by
  rw [initSeg_def, Finset.card_image_of_injective _ eX.injective]
  have hbij : (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- `initSeg eX k` is nonempty whenever `1 ≤ k` and `0 < Fintype.card X`. -/
theorem initSeg_nonempty {X : Type*} [Fintype X] [DecidableEq X] (eX : Fin (Fintype.card X) ≃ X)
    {k : ℕ} (hk : 1 ≤ k) (hX : 0 < Fintype.card X) :
    (initSeg eX k).Nonempty :=
  ⟨eX ⟨0, hX⟩, (mem_initSeg eX k _).mpr (by rw [Equiv.symm_apply_apply]; exact hk)⟩

/-- Monotonicity of `initSeg` in `k`. -/
theorem initSeg_subset_of_le {X : Type*} [Fintype X] [DecidableEq X]
    (eX : Fin (Fintype.card X) ≃ X) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    initSeg eX k₁ ⊆ initSeg eX k₂ := by
  intro x hx
  rw [mem_initSeg] at hx ⊢
  exact lt_of_lt_of_le hx h

/-- Sum over `initSeg eX k` expressed as a filtered sum over `Fin (Fintype.card X)`. -/
theorem sum_initSeg {X M : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid M]
    (eX : Fin (Fintype.card X) ≃ X) (k : ℕ) (f : X → M) :
    ∑ x ∈ initSeg eX k, f x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i.val < k), f (eX i) := by
  rw [initSeg_def, Finset.sum_image fun _ _ _ _ h ↦ eX.injective h]

/-- For every nonempty `T : Finset X`, `projQ T` is an orthogonal projection matrix. -/
theorem isOrthProjection_projQ {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    IsOrthProjection (projQ T) :=
  isOrthProjection_iff.mpr ⟨isSymm_projQ T, projQ_mul_projQ hT⟩

/-- Prefix-sum inequality from Ky Fan's maximum principle, retaining the nonnegative overlap
defect sum. -/
theorem partial_sum_eigenvalues₀_reducedMatrix_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected)
    (eX : Fin (Fintype.card X) ≃ X) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < Fintype.card X) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i.val < k),
        (G.degree (eX i).1 : ℝ) +
      ∑ y : Y, overlapDefect (initSeg eX k) (nbhdLeft G X y.1) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i.val < k),
        (isHermitian_reducedMatrix G X Y).eigenvalues₀ i := by
  have hXpos : 0 < Fintype.card X := lt_of_lt_of_le hk1 hkm.le
  have hX : X.Nonempty := Finset.card_pos.mp (by simpa only [Fintype.card_coe] using hXpos)
  have hI : (initSeg eX k).Nonempty := initSeg_nonempty eX hk1 hXpos
  have hP : IsOrthProjection (projQ (initSeg eX k)) := isOrthProjection_projQ hI
  have hrank : (projQ (initSeg eX k)).rank = k := by
    rw [rank_projQ hI, card_initSeg eX hkm.le]
  have hky := kyFan_trace_le (isHermitian_reducedMatrix G X Y) hP hrank
  rw [trace_projQ_mul_reducedMatrix hbip hconn hX hI,
    sum_initSeg eX k (fun x : X ↦ (G.degree x.1 : ℝ))] at hky
  exact hky

/-- The sum of the eigenvalues of `reducedMatrix G X Y` equals the sum of the degrees of `X`. -/
theorem sum_eigenvalues₀_reducedMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty)
    (eX : Fin (Fintype.card X) ≃ X) :
    ∑ i : Fin (Fintype.card X), (isHermitian_reducedMatrix G X Y).eigenvalues₀ i =
      ∑ i : Fin (Fintype.card X), (G.degree (eX i).1 : ℝ) := by
  let hM := isHermitian_reducedMatrix G X Y
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
  have hsum_eig : ∑ i : Fin (Fintype.card X), hM.eigenvalues₀ i = (reducedMatrix G X Y).trace := by
    have hcomp : ∑ i : Fin (Fintype.card X), hM.eigenvalues₀ i = ∑ x : X, hM.eigenvalues x := by
      rw [← Equiv.sum_comp e fun x : X ↦ hM.eigenvalues x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.IsHermitian.eigenvalues, e]
    simpa only [RCLike.ofReal_real_eq_id] using hcomp.trans hM.trace_eq_sum_eigenvalues.symm
  have htrace : (reducedMatrix G X Y).trace = ∑ y : Y, ((nbhdLeft G X y.1).card : ℝ) := by
    rw [reducedMatrix_eq_sum_projQ hbip hconn hX, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact trace_projQ (nbhdLeft_nonempty_of_connected hbip hconn hX y.2)
  have hdeg_nat : ∑ x : X, G.degree x.1 = ∑ y : Y, (nbhdLeft G X y.1).card := by
    simpa only [Finset.univ_inter] using sum_degree_eq_sum_card_inter hbip Finset.univ
  have hdeg : ∑ i : Fin (Fintype.card X), (G.degree (eX i).1 : ℝ) =
      ∑ y : Y, ((nbhdLeft G X y.1).card : ℝ) := by
    rw [Equiv.sum_comp eX fun x : X ↦ (G.degree x.1 : ℝ)]
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hdeg_nat
    simpa only [Nat.cast_sum] using hcast
  rw [hsum_eig, htrace, hdeg]

/-- **Majorization step:** if `eX` orders `X` in weakly decreasing degree order, then the
eigenvalues of `reducedMatrix G X Y` majorize the degree sequence `(G.degree (eX i).1 : ℝ)`. -/
theorem majorizes_eigenvalues₀_reducedMatrix_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected) (hX : X.Nonempty)
    (eX : Fin (Fintype.card X) ≃ X)
    (hanti : Antitone fun i : Fin (Fintype.card X) ↦ (G.degree (eX i).1 : ℝ)) :
    Majorizes (isHermitian_reducedMatrix G X Y).eigenvalues₀
      (fun i ↦ (G.degree (eX i).1 : ℝ)) := by
  refine majorizes_of_antitone (isHermitian_reducedMatrix G X Y).eigenvalues₀_antitone hanti
    (fun k hk1 hkm ↦ ?_) (sum_eigenvalues₀_reducedMatrix_eq hbip hconn hX eX)
  have hge := partial_sum_eigenvalues₀_reducedMatrix_ge hbip hconn eX hk1 hkm
  have hnonneg : 0 ≤ ∑ y : Y, overlapDefect (initSeg eX k) (nbhdLeft G X y.1) :=
    Finset.sum_nonneg fun y _ ↦ overlapDefect_nonneg _ _
  linarith

end InitSegAndMajorization

/-! ### 3. Main Theorem: Ehrenborg's Ferrers bound and equality characterization -/

section MainTheorem

private noncomputable def helmertScale (r : ℕ) : ℝ :=
  (((r : ℝ) * ((r : ℝ) + 1))⁻¹).sqrt

private noncomputable def helmertCoord (m : ℕ) (r i : Fin m) : ℝ :=
  if r.val = 0 then ((m : ℝ)⁻¹).sqrt
  else
    if i.val < r.val then helmertScale r.val
    else if i.val = r.val then -(r.val : ℝ) * helmertScale r.val else 0

private lemma helmertCoord_eq_split {m : ℕ} {r i : Fin m} (hr : 0 < r.val) :
    helmertCoord m r i =
      (if i.val < r.val then helmertScale r.val else 0) +
        (if i = r then -(r.val : ℝ) * helmertScale r.val else 0) := by
  simp only [helmertCoord, hr.ne', ↓reduceIte]
  rcases lt_trichotomy i.val r.val with hlt | heq | hgt
  · have hne : i ≠ r := fun h ↦ by subst h; omega
    simp [hlt, hne]
  · have hir : i = r := Fin.ext heq
    simp [hir]
  · have hnlt : ¬i.val < r.val := by omega
    have hne_val : i.val ≠ r.val := by omega
    have hne : i ≠ r := fun h ↦ by subst h; omega
    simp [hnlt, hne_val, hne]

private lemma card_fin_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma sum_helmertCoord_eq_zero {m : ℕ} {r : Fin m} (hr : 0 < r.val) :
    ∑ i : Fin m, helmertCoord m r i = 0 := by
  simp_rw [helmertCoord_eq_split hr]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have h1 : (∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < r.val), helmertScale r.val) =
      (r.val : ℝ) * helmertScale r.val := by
    rw [Finset.sum_const, card_fin_filter_lt r.isLt.le, nsmul_eq_mul]
  have h2 : (∑ i : Fin m, if i = r then -(r.val : ℝ) * helmertScale r.val else 0) =
      -(r.val : ℝ) * helmertScale r.val := by
    rw [Finset.sum_ite_eq' Finset.univ r]
    simp
  rw [h1, h2]
  ring

private lemma sum_sq_helmertCoord {m : ℕ} (r : Fin m) :
    ∑ i : Fin m, helmertCoord m r i * helmertCoord m r i = 1 := by
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsq : (((m : ℝ)⁻¹).sqrt) * (((m : ℝ)⁻¹).sqrt) = (m : ℝ)⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg m))
    simp only [helmertCoord, hr0, ↓reduceIte, hsq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hmR]
  · have hc_sq : helmertScale r.val * helmertScale r.val =
        ((r.val : ℝ) * ((r.val : ℝ) + 1))⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr (by positivity))
    have hterm : ∀ i : Fin m, helmertCoord m r i * helmertCoord m r i =
        (if i.val < r.val then helmertScale r.val * helmertScale r.val else 0) +
          (if i = r then
            ((r.val : ℝ) * (r.val : ℝ)) * (helmertScale r.val * helmertScale r.val) else 0) := by
      intro i
      rw [helmertCoord_eq_split hrpos]
      rcases lt_trichotomy i.val r.val with hlt | heq | hgt
      · have hne : i ≠ r := fun h ↦ by subst h; omega
        simp [hlt, hne]
      · have hir : i = r := Fin.ext heq
        simp only [hir, lt_self_iff_false, ↓reduceIte, zero_add]
        ring
      · have hnlt : ¬i.val < r.val := by omega
        have hne : i ≠ r := fun h ↦ by subst h; omega
        simp [hnlt, hne]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      card_fin_filter_lt r.isLt.le, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ r]
    simp only [Finset.mem_univ, ↓reduceIte, hc_sq]
    have hrR : (r.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
    have hr1 : (r.val : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hrR, hr1]
    ring

private lemma sum_mul_helmertCoord_of_lt {m : ℕ} {r s : Fin m} (hrs : r < s) :
    ∑ i : Fin m, helmertCoord m r i * helmertCoord m s i = 0 := by
  have hspos : 0 < s.val := lt_of_le_of_lt (Nat.zero_le _) hrs
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have hr_const : ∀ i : Fin m, helmertCoord m r i = ((m : ℝ)⁻¹).sqrt := fun i ↦ by
      simp [helmertCoord, hr0]
    simp_rw [hr_const, ← Finset.mul_sum, sum_helmertCoord_eq_zero hspos, mul_zero]
  · have hterm : ∀ i : Fin m,
        helmertCoord m r i * helmertCoord m s i = helmertCoord m r i * helmertScale s.val := by
      intro i
      rcases le_or_gt i.val r.val with hir | hri
      · have his : i.val < s.val := lt_of_le_of_lt hir hrs
        simp [helmertCoord, hspos.ne', his]
      · have hzero : helmertCoord m r i = 0 := by
          simp only [helmertCoord, hrpos.ne', ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [hzero, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, sum_helmertCoord_eq_zero hrpos, zero_mul]

private noncomputable def helmertVec {X : Type*} [Fintype X] (eX : Fin (Fintype.card X) ≃ X)
    (r : Fin (Fintype.card X)) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x ↦ helmertCoord (Fintype.card X) r (eX.symm x)

private lemma orthonormal_helmertVec {X : Type*} [Fintype X] (eX : Fin (Fintype.card X) ≃ X) :
    Orthonormal ℝ (helmertVec eX) := by
  rw [orthonormal_iff_ite]
  intro r s
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, helmertVec, WithLp.ofLp_toLp]
  rw [← Equiv.sum_comp eX fun x : X ↦
    helmertCoord (Fintype.card X) s (eX.symm x) *
      helmertCoord (Fintype.card X) r (eX.symm x)]
  simp only [Equiv.symm_apply_apply]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · simp only [hrs.ne, ↓reduceIte]
    have hcomm : (∑ i : Fin (Fintype.card X),
        helmertCoord (Fintype.card X) s i * helmertCoord (Fintype.card X) r i) =
        ∑ i : Fin (Fintype.card X),
        helmertCoord (Fintype.card X) r i * helmertCoord (Fintype.card X) s i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, sum_mul_helmertCoord_of_lt hrs]
  · simp [sum_sq_helmertCoord r]
  · simp [hsr.ne', sum_mul_helmertCoord_of_lt hsr]

private lemma projQ_initSeg_mulVec_helmertVec {X : Type*} [Fintype X] [DecidableEq X]
    (eX : Fin (Fintype.card X) ≃ X) {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ Fintype.card X)
    (r : Fin (Fintype.card X)) :
    projQ (initSeg eX t) *ᵥ (helmertVec eX r).ofLp =
      (if r.val < t then (1 : ℝ) else 0) • (helmertVec eX r).ofLp := by
  let T : Finset X := initSeg eX t
  have hXpos : 0 < Fintype.card X := lt_of_lt_of_le ht1 htm
  have hT : T.Nonempty := initSeg_nonempty eX ht1 hXpos
  have hTcard : T.card = t := card_initSeg eX htm
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have hrt : r.val < t := hr0.symm ▸ ht1
    simp only [hrt, ↓reduceIte, one_smul]
    have hu_eq : (helmertVec eX r).ofLp =
        ((Fintype.card X : ℝ)⁻¹).sqrt • onesVec X := by
      ext x
      simp [helmertVec, helmertCoord, hr0]
    rw [hu_eq, projQ_def, Matrix.add_mulVec, Matrix.mulVec_smul, projDiff_mulVec_ones hT,
      smul_zero, zero_add, Matrix.smul_mulVec, Matrix.mulVec_smul, allOnesMatrix_mulVec]
    have hsum1 : ∑ _x : X, onesVec X _x = (Fintype.card X : ℝ) := by
      simp [onesVec_apply]
    have hmR : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hXpos.ne'
    rw [hsum1, smul_smul, smul_smul, mul_assoc, mul_comm ((Fintype.card X : ℝ)⁻¹).sqrt _,
      ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]
  · have hsum_u : ∑ x : X, (helmertVec eX r).ofLp x = 0 := by
      simp only [helmertVec, WithLp.ofLp_toLp]
      rw [← Equiv.sum_comp eX fun x : X ↦ helmertCoord (Fintype.card X) r (eX.symm x)]
      simp only [Equiv.symm_apply_apply]
      exact sum_helmertCoord_eq_zero hrpos
    have hJ : allOnesMatrix X *ᵥ (helmertVec eX r).ofLp = 0 := by
      rw [allOnesMatrix_mulVec, hsum_u, zero_smul]
    rw [projQ_def, Matrix.add_mulVec, Matrix.smul_mulVec, hJ, smul_zero, add_zero]
    by_cases hrt : r.val < t
    · simp only [hrt, ↓reduceIte, one_smul]
      have hmem : helmertVec eX r ∈ zeroSumSubspace T := by
        rw [mem_zeroSumSubspace_iff]
        have hzero_out : ∀ x ∉ T, (helmertVec eX r).ofLp x = 0 := by
          intro x hx
          rw [mem_initSeg] at hx
          simp only [helmertVec, helmertCoord, WithLp.ofLp_toLp, hrpos.ne', ↓reduceIte]
          split_ifs <;> first | rfl | omega
        refine ⟨hzero_out, ?_⟩
        rw [Finset.sum_subset (Finset.subset_univ T) fun x _ hx ↦ hzero_out x hx]
        exact hsum_u
      exact projDiff_mulVec_eq_self_of_mem hmem
    · simp only [hrt, ↓reduceIte, zero_smul]
      ext x
      rw [projDiff_mulVec, Pi.zero_apply]
      dsimp only
      split_ifs with hx
      · have htR : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hconst : ∀ z ∈ T, (helmertVec eX r).ofLp z = helmertScale r.val := fun z hz ↦ by
          rw [mem_initSeg] at hz
          simp only [helmertVec, helmertCoord, WithLp.ofLp_toLp, hrpos.ne', ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [hconst x hx, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ htR, one_mul, sub_self]
      · rfl

private lemma reducedMatrix_mulVec_helmertVec_of_isFerrers {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hF : IsFerrers G X Y) :
    ∃ (eX' : Fin (Fintype.card X) ≃ X),
      ∀ r : Fin (Fintype.card X),
        reducedMatrix G X Y *ᵥ (helmertVec eX' r).ofLp =
          (G.degree (eX' r).1 : ℝ) • (helmertVec eX' r).ofLp := by
  have ⟨hX, _⟩ := nonempty_of_isFerrers hF
  have hconn := connected_of_isFerrers hF
  rw [isFerrers_def] at hF
  rcases hF with ⟨hbip, _, eX, eY, t, ht_bounds, _, _, hadj⟩
  let eX' : Fin (Fintype.card X) ≃ X := (finCongr (Fintype.card_coe X)).trans eX
  refine ⟨eX', fun r ↦ ?_⟩
  have hnbhd : ∀ j : Fin Y.card, nbhdLeft G X (eY j).1 = initSeg eX' (t j) := by
    intro j
    ext x
    rw [mem_nbhdLeft, mem_initSeg]
    let i : Fin X.card := eX.symm x
    have hi : eX i = x := eX.apply_symm_apply x
    have hisymm : (eX'.symm x).val = i.val := by
      simp [eX', i]
    rw [hisymm, ← hi]
    exact hadj j i
  have hmul : reducedMatrix G X Y *ᵥ (helmertVec eX' r).ofLp =
      (∑ j : Fin Y.card, if r.val < t j then (1 : ℝ) else 0) • (helmertVec eX' r).ofLp := by
    rw [reducedMatrix_eq_sum_projQ hbip hconn hX, ← Equiv.sum_comp eY, Matrix.sum_mulVec]
    have hterm : ∀ j : Fin Y.card,
        projQ (nbhdLeft G X (eY j).1) *ᵥ (helmertVec eX' r).ofLp =
          (if r.val < t j then (1 : ℝ) else 0) • (helmertVec eX' r).ofLp := by
      intro j
      rw [hnbhd j]
      have ht1 : 1 ≤ t j := (ht_bounds j).1
      have htm : t j ≤ Fintype.card X := by simpa only [Fintype.card_coe] using (ht_bounds j).2
      exact projQ_initSeg_mulVec_helmertVec eX' ht1 htm r
    simp_rw [hterm, ← Finset.sum_smul]
  have hdeg_nat : G.degree (eX' r).1 =
      (Finset.univ.filter fun j : Fin Y.card ↦ r.val < t j).card := by
    rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset hbip (eX' r).2]
    let r₀ : Fin X.card := ⟨r.val, by simpa only [Fintype.card_coe] using r.isLt⟩
    have hr₀ : (eX r₀).1 = (eX' r).1 := rfl
    refine Finset.card_bij (fun w hw ↦ eY.symm ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hadj_w : G.Adj (eX r₀).1 (eY (eY.symm ⟨w, hw.1⟩)).1 := by
        simpa [hr₀] using hw.2
      exact (hadj (eY.symm ⟨w, hw.1⟩) r₀).mp hadj_w
    · intro w₁ hw₁ w₂ hw₂ h
      have h1 := eY.symm.injective h
      exact congrArg Subtype.val h1
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hadj_j : G.Adj (eX' r).1 (eY j).1 := hr₀ ▸ (hadj j r₀).mpr hj
      exact ⟨(eY j).1, ⟨(eY j).2, hadj_j⟩, eY.symm_apply_apply j⟩
  have hdeg : (∑ j : Fin Y.card, if r.val < t j then (1 : ℝ) else 0) =
      (G.degree (eX' r).1 : ℝ) := by
    rw [hdeg_nat, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hmul, hdeg]

private lemma det_reducedMatrix_eq_prod_degree_of_isFerrers {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} (hF : IsFerrers G X Y) :
    (reducedMatrix G X Y).det = ∏ x : X, (G.degree x.1 : ℝ) := by
  obtain ⟨eX', hmul⟩ := reducedMatrix_mulVec_helmertVec_of_isFerrers hF
  have horth := orthonormal_helmertVec eX'
  let U : Matrix X X ℝ := Matrix.of fun x z ↦ (helmertVec eX' (eX'.symm z)).ofLp x
  have hUTU : Uᵀ * U = 1 := by
    ext z₁ z₂
    rw [Matrix.mul_apply]
    have hdot : (∑ x : X, Uᵀ z₁ x * U x z₂) =
        ⟪helmertVec eX' (eX'.symm z₂), helmertVec eX' (eX'.symm z₁)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply]
    rw [hdot, orthonormal_iff_ite.mp horth]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · have hsymm : eX'.symm z₂ ≠ eX'.symm z₁ := fun h ↦ hz (eX'.symm.injective h).symm
      simp [hz, hsymm]
  have hdetU_sq : U.det * U.det = 1 := by
    calc
      U.det * U.det = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
      _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = (1 : Matrix X X ℝ).det := by rw [hUTU]
      _ = 1 := Matrix.det_one
  have hdetU : U.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdetU_sq
    exact zero_ne_one hdetU_sq
  let D : Matrix X X ℝ := Matrix.diagonal fun z : X ↦ (G.degree z.1 : ℝ)
  have hMU : reducedMatrix G X Y * U = U * D := by
    ext x z
    have hmulz := congrFun (hmul (eX'.symm z)) x
    simp only [Pi.smul_apply, smul_eq_mul] at hmulz
    have hlhs : (reducedMatrix G X Y * U) x z =
        (reducedMatrix G X Y *ᵥ (helmertVec eX' (eX'.symm z)).ofLp) x := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U]
    have hrhs : (U * D) x z = (G.degree z.1 : ℝ) * (helmertVec eX' (eX'.symm z)).ofLp x := by
      simp [D, Matrix.mul_diagonal, U, mul_comm]
    rw [hlhs, hrhs, hmulz, eX'.apply_symm_apply]
  have hdet_eq : (reducedMatrix G X Y).det * U.det = (∏ z : X, (G.degree z.1 : ℝ)) * U.det := by
    calc
      (reducedMatrix G X Y).det * U.det = (reducedMatrix G X Y * U).det :=
        (Matrix.det_mul _ _).symm
      _ = (U * D).det := by rw [hMU]
      _ = U.det * D.det := Matrix.det_mul U D
      _ = D.det * U.det := mul_comm _ _
      _ = (∏ z : X, (G.degree z.1 : ℝ)) * U.det := by rw [Matrix.det_diagonal]
  exact mul_right_cancel₀ hdetU hdet_eq

/-- **Ehrenborg's Ferrers bound:** every connected bipartite graph `G` with nonempty parts `X`,
`Y` satisfies `spanningTreeCount G ≤ ferrersInvariant G X Y`. -/
theorem ferrers_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) ≤ ferrersInvariant G X Y := by
  classical
  let eX₀ : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
  let deg₀ : Fin (Fintype.card X) → ℝ := fun i ↦ (G.degree (eX₀ i).1 : ℝ)
  let eX : Fin (Fintype.card X) ≃ X := (Tuple.sortDesc deg₀).trans eX₀
  have hanti : Antitone fun i : Fin (Fintype.card X) ↦ (G.degree (eX i).1 : ℝ) :=
    Tuple.antitone_sortDesc deg₀
  have hmaj := majorizes_eigenvalues₀_reducedMatrix_deg hbip hconn hX eX hanti
  have hnt := nontrivial_of_isBipartiteWith_nonempty hbip hX hY
  have heig_pos : ∀ i : Fin (Fintype.card X),
      0 < (isHermitian_reducedMatrix G X Y).eigenvalues₀ i :=
    eigenvalues₀_reducedMatrix_pos hbip huniv hconn hX hY
  have hdeg_pos : ∀ i : Fin (Fintype.card X), 0 < (G.degree (eX i).1 : ℝ) := fun i ↦
    Nat.cast_pos.mpr (degree_pos_of_connected hconn hnt (eX i).1)
  have hprod := prod_le_of_majorizes heig_pos hdeg_pos hmaj
  have hdet : (reducedMatrix G X Y).det =
      ∏ i : Fin (Fintype.card X), (isHermitian_reducedMatrix G X Y).eigenvalues₀ i := by
    have hdet0 : (reducedMatrix G X Y).det =
        ∏ x : X, (isHermitian_reducedMatrix G X Y).eigenvalues x := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        (isHermitian_reducedMatrix G X Y).det_eq_prod_eigenvalues
    rw [hdet0, ← Equiv.prod_comp eX₀ fun x : X ↦ (isHermitian_reducedMatrix G X Y).eigenvalues x]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.IsHermitian.eigenvalues, eX₀]
  have hdeg_prod : ∏ i : Fin (Fintype.card X), (G.degree (eX i).1 : ℝ) =
      ∏ x : X, (G.degree x.1 : ℝ) :=
    Equiv.prod_comp eX fun x : X ↦ (G.degree x.1 : ℝ)
  rw [← hdet, hdeg_prod] at hprod
  exact (ferrers_bound_iff_det_reducedMatrix_le hbip huniv hconn hX hY).mpr hprod

/-- **Equality characterization for Ehrenborg's bound:** equality holds in `ferrers_bound` if
and only if `G` is a Ferrers graph with parts `X` and `Y`. -/
theorem ferrers_bound_eq_iff_isFerrers {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) = ferrersInvariant G X Y ↔ IsFerrers G X Y := by
  classical
  constructor
  · intro heq
    have hdet_eq := (ferrers_bound_eq_iff_det_reducedMatrix_eq hbip huniv hconn hX hY).mp heq
    let eX₀ : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
    let deg₀ : Fin (Fintype.card X) → ℝ := fun i ↦ (G.degree (eX₀ i).1 : ℝ)
    let eX : Fin (Fintype.card X) ≃ X := (Tuple.sortDesc deg₀).trans eX₀
    let a : Fin (Fintype.card X) → ℝ := fun i ↦ (G.degree (eX i).1 : ℝ)
    have hanti : Antitone a := Tuple.antitone_sortDesc deg₀
    let hM := isHermitian_reducedMatrix G X Y
    have hmaj := majorizes_eigenvalues₀_reducedMatrix_deg hbip hconn hX eX hanti
    have hnt := nontrivial_of_isBipartiteWith_nonempty hbip hX hY
    have heig_pos : ∀ i : Fin (Fintype.card X), 0 < hM.eigenvalues₀ i :=
      eigenvalues₀_reducedMatrix_pos hbip huniv hconn hX hY
    have hdeg_pos : ∀ i : Fin (Fintype.card X), 0 < a i := fun i ↦
      Nat.cast_pos.mpr (degree_pos_of_connected hconn hnt (eX i).1)
    have hdet_prod : ∏ i : Fin (Fintype.card X), hM.eigenvalues₀ i =
        ∏ i : Fin (Fintype.card X), a i := by
      have hdet : (reducedMatrix G X Y).det = ∏ i : Fin (Fintype.card X), hM.eigenvalues₀ i := by
        have hdet0 : (reducedMatrix G X Y).det = ∏ x : X, hM.eigenvalues x := by
          simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.det_eq_prod_eigenvalues
        rw [hdet0, ← Equiv.prod_comp eX₀ fun x : X ↦ hM.eigenvalues x]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Matrix.IsHermitian.eigenvalues, eX₀]
      have hdeg : ∏ i : Fin (Fintype.card X), a i = ∏ x : X, (G.degree x.1 : ℝ) :=
        Equiv.prod_comp eX fun x : X ↦ (G.degree x.1 : ℝ)
      rw [← hdet, hdeg, hdet_eq]
    have heig_eq : hM.eigenvalues₀ = a :=
      (prod_eq_iff_of_antitone_majorizes heig_pos hdeg_pos hmaj hM.eigenvalues₀_antitone hanti).mp
        hdet_prod
    have hcomp_init : ∀ {k : ℕ}, 1 ≤ k → k < Fintype.card X → ∀ y ∈ Y,
        initSeg eX k ⊆ nbhdLeft G X y ∨ nbhdLeft G X y ⊆ initSeg eX k := by
      intro k hk1 hkm y hy
      have hge := partial_sum_eigenvalues₀_reducedMatrix_ge hbip hconn eX hk1 hkm
      change ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i.val < k), a i +
          ∑ y' : Y, overlapDefect (initSeg eX k) (nbhdLeft G X y'.1) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i.val < k),
            hM.eigenvalues₀ i at hge
      rw [heig_eq] at hge
      have hsum0 : ∑ y' : Y, overlapDefect (initSeg eX k) (nbhdLeft G X y'.1) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun y' _ ↦ overlapDefect_nonneg _ _)
      have hzero_y : overlapDefect (initSeg eX k) (nbhdLeft G X y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ overlapDefect_nonneg _ _).mp hsum0
          ⟨y, hy⟩ (Finset.mem_univ _)
      have hXpos : 0 < Fintype.card X := lt_of_lt_of_le hk1 hkm.le
      have hI : (initSeg eX k).Nonempty := initSeg_nonempty eX hk1 hXpos
      have hT : (nbhdLeft G X y).Nonempty := nbhdLeft_nonempty_of_connected hbip hconn hX hy
      exact (overlapDefect_eq_zero_iff hI hT).mp hzero_y
    have hnbhd_init : ∀ y ∈ Y, ∃ t : ℕ, nbhdLeft G X y = initSeg eX t := by
      intro y hy
      let T : Finset X := nbhdLeft G X y
      have hT : T.Nonempty := nbhdLeft_nonempty_of_connected hbip hconn hX hy
      let S : Finset (Fin (Fintype.card X)) := T.image eX.symm
      have hS : S.Nonempty := hT.image eX.symm
      let m₀ : Fin (Fintype.card X) := S.max' hS
      refine ⟨m₀.val + 1, ?_⟩
      have hm₀_mem : eX m₀ ∈ T := by
        obtain ⟨x₀, hx₀, hx₀eq⟩ := Finset.mem_image.mp (show m₀ ∈ S from S.max'_mem hS)
        rwa [← hx₀eq, eX.apply_symm_apply]
      have hsub1 : T ⊆ initSeg eX (m₀.val + 1) := by
        intro x hx
        rw [mem_initSeg]
        have hle : eX.symm x ≤ m₀ := Finset.le_max' S _ (Finset.mem_image_of_mem _ hx)
        exact Nat.lt_succ_of_le hle
      have hsub2 : initSeg eX (m₀.val + 1) ⊆ T := by
        rcases Nat.eq_zero_or_pos m₀.val with hm0 | hmpos
        · intro x hx
          rw [mem_initSeg] at hx
          have hxm : eX.symm x = m₀ := Fin.ext (by omega)
          have hxeq : x = eX m₀ := by rw [← hxm, eX.apply_symm_apply]
          exact hxeq ▸ hm₀_mem
        · have hkm : m₀.val < Fintype.card X := m₀.isLt
          have hinit_sub : initSeg eX m₀.val ⊆ T := by
            rcases hcomp_init hmpos hkm y hy with hleft | hright
            · exact hleft
            · exfalso
              have hin := hright hm₀_mem
              rw [mem_initSeg, Equiv.symm_apply_apply] at hin
              exact Nat.lt_irrefl _ hin
          intro x hx
          rw [mem_initSeg] at hx
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hlt | heq_val
          · exact hinit_sub ((mem_initSeg eX m₀.val x).mpr hlt)
          · have hxm : eX.symm x = m₀ := Fin.ext heq_val
            have hxeq : x = eX m₀ := by rw [← hxm, eX.apply_symm_apply]
            exact hxeq ▸ hm₀_mem
      exact Finset.Subset.antisymm hsub1 hsub2
    refine (isFerrers_iff_neighbor_linear hbip huniv hconn hX hY).mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨t₁, ht₁⟩ := hnbhd_init y₁ hy₁
    obtain ⟨t₂, ht₂⟩ := hnbhd_init y₂ hy₂
    rcases le_total t₁ t₂ with hle | hle
    · refine Or.inl fun v hv ↦ ?_
      rw [G.mem_neighborSet] at hv ⊢
      have hvX : v ∈ X := hbip.mem_of_mem_adj' hy₁ hv.symm
      have hv_nbhd : (⟨v, hvX⟩ : X) ∈ nbhdLeft G X y₁ := mem_nbhdLeft.mpr hv.symm
      rw [ht₁] at hv_nbhd
      have hv_nbhd2 : (⟨v, hvX⟩ : X) ∈ nbhdLeft G X y₂ := by
        rw [ht₂]
        exact initSeg_subset_of_le eX hle hv_nbhd
      exact (mem_nbhdLeft.mp hv_nbhd2).symm
    · refine Or.inr fun v hv ↦ ?_
      rw [G.mem_neighborSet] at hv ⊢
      have hvX : v ∈ X := hbip.mem_of_mem_adj' hy₂ hv.symm
      have hv_nbhd : (⟨v, hvX⟩ : X) ∈ nbhdLeft G X y₂ := mem_nbhdLeft.mpr hv.symm
      rw [ht₂] at hv_nbhd
      have hv_nbhd1 : (⟨v, hvX⟩ : X) ∈ nbhdLeft G X y₁ := by
        rw [ht₁]
        exact initSeg_subset_of_le eX hle hv_nbhd
      exact (mem_nbhdLeft.mp hv_nbhd1).symm
  · intro hF
    exact (ferrers_bound_eq_iff_det_reducedMatrix_eq hbip huniv hconn hX hY).mpr
      (det_reducedMatrix_eq_prod_degree_of_isFerrers hF)

/-- Combined statement of Ehrenborg's Ferrers bound and its equality characterization. -/
theorem ferrers_bound_and_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) ≤ ferrersInvariant G X Y ∧
      ((spanningTreeCount G : ℝ) = ferrersInvariant G X Y ↔ IsFerrers G X Y) :=
  ⟨ferrers_bound hbip huniv hconn hX hY,
    ferrers_bound_eq_iff_isFerrers hbip huniv hconn hX hY⟩

/-- Product-of-degrees formulation of Ehrenborg's bound:
`spanningTreeCount G ≤ (∏ v, G.degree v) / (X.card * Y.card)`. -/
theorem ferrers_bound_prod_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ v, Fintype ↑(G.neighborSet v)] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ)
    (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (spanningTreeCount G : ℝ) ≤
      (∏ v : V, (G.degree v : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ)) := by
  have hle := ferrers_bound hbip huniv hconn hX hY
  rw [ferrersInvariant_def, degProd_eq_prod_degree] at hle
  simpa only [Nat.cast_prod, Nat.cast_mul] using hle

end MainTheorem

/-! ### 4. Concrete non-degenerate witnesses on `Fin 5` -/

section ConcreteWitnesses

/-- A `3 × 2` Ferrers graph on `Fin 5` with column heights `3, 2` (parts `{0, 1, 2}` and
`{3, 4}`), which is not complete bipartite since vertex `2` is not adjacent to vertex `4`. -/
def ferrers32Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val < 3 ∧ 3 ≤ v.val ∧ (v.val = 3 ∨ u.val < 2)) ∨
      (v.val < 3 ∧ 3 ≤ u.val ∧ (u.val = 3 ∨ v.val < 2))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency relation for `ferrers32Graph`. -/
instance instDecidableRelFerrers32GraphAdj : DecidableRel ferrers32Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.val < 3 ∧ 3 ≤ v.val ∧ (v.val = 3 ∨ u.val < 2)) ∨
      (v.val < 3 ∧ 3 ≤ u.val ∧ (u.val = 3 ∨ v.val < 2))))

/-- Left part `X = {0, 1, 2}` of `ferrers32Graph`. -/
def ferrers32X : Finset (Fin 5) := {0, 1, 2}

/-- Right part `Y = {3, 4}` of `ferrers32Graph`. -/
def ferrers32Y : Finset (Fin 5) := {3, 4}

/-- `ferrers32Graph` is a Ferrers graph with bipartition `(ferrers32X, ferrers32Y)` and is not
complete bipartite (`¬ferrers32Graph.Adj 2 4`). -/
theorem isFerrers_ferrers32 :
    IsFerrers ferrers32Graph ferrers32X ferrers32Y ∧ ¬ferrers32Graph.Adj 2 4 := by
  have hnot_adj : ¬ferrers32Graph.Adj 2 4 := by decide
  refine ⟨?_, hnot_adj⟩
  have hdisj : Disjoint ferrers32X ferrers32Y := by decide
  have hbip_adj : ∀ ⦃u v : Fin 5⦄, ferrers32Graph.Adj u v →
      (u ∈ ferrers32X ∧ v ∈ ferrers32Y) ∨ (u ∈ ferrers32Y ∧ v ∈ ferrers32X) := by
    decide
  have hbip : ferrers32Graph.IsBipartiteWith ferrers32X ferrers32Y :=
    ⟨Finset.disjoint_coe.mpr hdisj, fun _ _ hadj ↦ hbip_adj hadj⟩
  have huniv : ferrers32X ∪ ferrers32Y = Finset.univ := by decide
  have hXcard : ferrers32X.card = 3 := by decide
  have hYcard : ferrers32Y.card = 2 := by decide
  have hmX : ∀ i : Fin 3, (⟨i.val, by omega⟩ : Fin 5) ∈ ferrers32X := by decide
  have hmX' : ∀ x ∈ ferrers32X, x.val < 3 := by decide
  have hmY : ∀ j : Fin 2, (⟨j.val + 3, by omega⟩ : Fin 5) ∈ ferrers32Y := by decide
  have hmY' : ∀ y ∈ ferrers32Y, 3 ≤ y.val ∧ y.val - 3 < 2 := by decide
  let eX₀ : Fin 3 ≃ ferrers32X :=
    { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, hmX i⟩
      invFun := fun x ↦ ⟨x.1.val, hmX' x.1 x.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  let eY₀ : Fin 2 ≃ ferrers32Y :=
    { toFun := fun j ↦ ⟨⟨j.val + 3, by omega⟩, hmY j⟩
      invFun := fun y ↦ ⟨y.1.val - 3, (hmY' y.1 y.2).2⟩
      left_inv := fun _ ↦ Fin.ext (by simp)
      right_inv := fun y ↦ by
        apply Subtype.ext
        apply Fin.ext
        have hy := (hmY' y.1 y.2).1
        dsimp only
        omega }
  let eX : Fin ferrers32X.card ≃ ferrers32X := (finCongr hXcard).trans eX₀
  let eY : Fin ferrers32Y.card ≃ ferrers32Y := (finCongr hYcard).trans eY₀
  let t : Fin ferrers32Y.card → ℕ := fun j ↦ if j.val = 0 then 3 else 2
  rw [isFerrers_def]
  refine ⟨hbip, huniv, eX, eY, t, ?_, ?_, ⟨by omega, ?_⟩, ?_⟩
  · intro j
    dsimp [t]
    split_ifs <;> omega
  · intro j₁ j₂ hj
    dsimp [t]
    split_ifs <;> omega
  · simp [t, hXcard]
  · intro j i
    have hj_val : (eY j).1.val = j.val + 3 := rfl
    have hi_val : (eX i).1.val = i.val := rfl
    change ((eX i).1.val < 3 ∧ 3 ≤ (eY j).1.val ∧ ((eY j).1.val = 3 ∨ (eX i).1.val < 2)) ∨
        ((eY j).1.val < 3 ∧ 3 ≤ (eX i).1.val ∧ ((eX i).1.val = 3 ∨ (eY j).1.val < 2)) ↔
      i.val < t j
    rw [hi_val, hj_val]
    dsimp only [t]
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hj with hj | hj <;> rcases hi with hi | hi | hi <;> simp [hj, hi]

/-- The Ferrers invariant of `ferrers32Graph` is `4`. -/
theorem ferrersInvariant_ferrers32 :
    ferrersInvariant ferrers32Graph ferrers32X ferrers32Y = 4 := by
  rw [ferrersInvariant_def, degProd_eq_prod_degree]
  have hprod : ∏ v : Fin 5, ferrers32Graph.degree v = 24 := by decide
  have hXcard : ferrers32X.card = 3 := by decide
  have hYcard : ferrers32Y.card = 2 := by decide
  rw [hprod, hXcard, hYcard]
  norm_num

/-- `ferrers32Graph` achieves equality in Ehrenborg's bound:
`spanningTreeCount ferrers32Graph = ferrersInvariant ferrers32Graph ferrers32X ferrers32Y`. -/
theorem spanningTreeCount_eq_ferrersInvariant_ferrers32 :
    (spanningTreeCount ferrers32Graph : ℝ) =
      ferrersInvariant ferrers32Graph ferrers32X ferrers32Y := by
  have hF := isFerrers_ferrers32.1
  obtain ⟨hX, hY⟩ := nonempty_of_isFerrers hF
  have hconn := connected_of_isFerrers hF
  exact (ferrers_bound_eq_iff_isFerrers hF.1 hF.2.1 hconn hX hY).mpr hF

/-- The `3 × 2` Ferrers graph `ferrers32Graph` has `4` spanning trees. -/
theorem spanningTreeCount_ferrers32 : spanningTreeCount ferrers32Graph = 4 := by
  have h := spanningTreeCount_eq_ferrersInvariant_ferrers32
  rw [ferrersInvariant_ferrers32] at h
  exact_mod_cast h

/-- Path graph `P_5` on `Fin 5`: `0 — 1 — 2 — 3 — 4`. -/
def path5Graph : SimpleGraph (Fin 5) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency relation for `path5Graph`. -/
instance instDecidableRelPath5GraphAdj : DecidableRel path5Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

/-- Even-vertex part `X = {0, 2, 4}` of `path5Graph`. -/
def path5X : Finset (Fin 5) := {0, 2, 4}

/-- Odd-vertex part `Y = {1, 3}` of `path5Graph`. -/
def path5Y : Finset (Fin 5) := {1, 3}

/-- `(path5X, path5Y)` is a bipartition of `path5Graph` covering `Finset.univ`. -/
theorem isBipartiteWith_path5 :
    path5Graph.IsBipartiteWith path5X path5Y ∧ path5X ∪ path5Y = Finset.univ := by
  have hdisj : Disjoint path5X path5Y := by decide
  have hadj : ∀ ⦃u v : Fin 5⦄, path5Graph.Adj u v →
      (u ∈ path5X ∧ v ∈ path5Y) ∨ (u ∈ path5Y ∧ v ∈ path5X) := by decide
  exact ⟨⟨Finset.disjoint_coe.mpr hdisj, fun _ _ h ↦ hadj h⟩, by decide⟩

/-- `path5Graph` is connected. -/
theorem connected_path5 : path5Graph.Connected := by
  have h01 : path5Graph.Adj 0 1 := Or.inl rfl
  have h12 : path5Graph.Adj 1 2 := Or.inl rfl
  have h23 : path5Graph.Adj 2 3 := Or.inl rfl
  have h34 : path5Graph.Adj 3 4 := Or.inl rfl
  have hreach : ∀ v : Fin 5, path5Graph.Reachable 0 v := fun v ↦ by
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `path5Graph` is not a Ferrers graph with parts `(path5X, path5Y)`. -/
theorem not_isFerrers_path5 : ¬IsFerrers path5Graph path5X path5Y := by
  intro hF
  have hbip := isBipartiteWith_path5.1
  have huniv := isBipartiteWith_path5.2
  have hX : path5X.Nonempty := by decide
  have hY : path5Y.Nonempty := by decide
  have hlin := (isFerrers_iff_neighbor_linear hbip huniv connected_path5 hX hY).mp hF
  rcases hlin 1 (by decide) 3 (by decide) with h13 | h31
  · have h30 : path5Graph.Adj 3 0 := h13 (show (0 : Fin 5) ∈ path5Graph.neighborSet 1 from
      Or.inr rfl)
    exact absurd h30 (by decide)
  · have h14 : path5Graph.Adj 1 4 := h31 (show (4 : Fin 5) ∈ path5Graph.neighborSet 3 from
      Or.inl rfl)
    exact absurd h14 (by decide)

/-- The Ferrers invariant of `path5Graph` with parts `path5X` and `path5Y` is `4 / 3`. -/
theorem ferrersInvariant_path5 : ferrersInvariant path5Graph path5X path5Y = 4 / 3 := by
  rw [ferrersInvariant_def, degProd_eq_prod_degree]
  have hprod : ∏ v : Fin 5, path5Graph.degree v = 8 := by decide
  have hXcard : path5X.card = 3 := by decide
  have hYcard : path5Y.card = 2 := by decide
  rw [hprod, hXcard, hYcard]
  norm_num

/-- Strict inequality holds for the connected non-Ferrers bipartite graph `path5Graph`:
`spanningTreeCount path5Graph < ferrersInvariant path5Graph path5X path5Y`. -/
theorem spanningTreeCount_lt_ferrersInvariant_path5 :
    (spanningTreeCount path5Graph : ℝ) < ferrersInvariant path5Graph path5X path5Y := by
  have hbip := isBipartiteWith_path5.1
  have huniv := isBipartiteWith_path5.2
  have hX : path5X.Nonempty := by decide
  have hY : path5Y.Nonempty := by decide
  have hle := ferrers_bound hbip huniv connected_path5 hX hY
  have hne : (spanningTreeCount path5Graph : ℝ) ≠ ferrersInvariant path5Graph path5X path5Y :=
    (ferrers_bound_eq_iff_isFerrers hbip huniv connected_path5 hX hY).not.mpr not_isFerrers_path5
  exact lt_of_le_of_ne hle hne

/-- `path5Graph` has `1` spanning tree. -/
theorem spanningTreeCount_path5 : spanningTreeCount path5Graph = 1 := by
  have hlt := spanningTreeCount_lt_ferrersInvariant_path5
  rw [ferrersInvariant_path5] at hlt
  have hpos : 0 < spanningTreeCount path5Graph := by
    obtain ⟨T⟩ := connected_path5.nonempty_spanningTree
    rw [spanningTreeCount_def]
    exact Fintype.card_pos_iff.mpr ⟨T⟩
  have hle1 : spanningTreeCount path5Graph ≤ 1 := by
    have hlt' : (spanningTreeCount path5Graph : ℝ) < 2 := lt_trans hlt (by norm_num)
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt')
  omega

end ConcreteWitnesses

end Papers.arxiv_2603_17997
