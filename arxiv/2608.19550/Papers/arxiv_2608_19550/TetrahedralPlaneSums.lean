module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.TetrahedralFormulas

import Papers.arxiv_2608_19550.TetrahedralConstructions
import Papers.arxiv_2608_19550.TetrahedralCountsBase

/-!
# Plane Incidence Sums Avoiding $P_0$ for Weighted Tetrahedral Multisets

This module evaluates the plane binomial-ratio incidence sums
$\sum_{\Pi \not\ni P_0} T_n(c_\Pi)$ for both the weighted full tetrahedron
`weightedFullTetraMultiset F` and any weighted balanced quasi-arc `weightedQuasiArcMultiset a S`
in $\mathrm{PG}(3, F)$ for Van de Voorde and Zullo (`arXiv:2608.19550v1`), by stratifying all
$q^3$ planes avoiding $P_0$ according to the number of nonzero coefficients in `planeOfVec`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.edgePt`, `Papers.arxiv_2608_19550.edgePt_def`,
  `Papers.arxiv_2608_19550.pointSupport_edgePt`,
  `Papers.arxiv_2608_19550.edgePt_mem_edgeInterior`,
  `Papers.arxiv_2608_19550.edgePt_injective`,
  `Papers.arxiv_2608_19550.exists_edgePt_of_mem_edgeInterior`: $F^\times$-parametrization of
  open edges `edgeInterior (fundamentalPoint 3 F) i j`.
* `Papers.arxiv_2608_19550.finsum_planes_fullTetra`: exact evaluation of the plane incidence
  sum avoiding $P_0$ for `weightedFullTetraMultiset F`.
* `Papers.arxiv_2608_19550.finsum_planes_weakArc`: exact evaluation of the plane incidence sum
  avoiding $P_0$ for `weightedQuasiArcMultiset a S` when $a \ge 1$ and $S$ is a balanced quasi-arc.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):
Sections 4.1 and 4.2, plane incidence strata
$\Pi \not\ni P_0$.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### Open-Edge Parametrization and Plane Incidence Sums Avoiding $P_0$ -/

section PlaneIncidenceSums

/-- Standard $F^\times$-parametrization $[e_i + x e_j] \in \mathrm{PG}(3, F)$ of the open edge
`edgeInterior (fundamentalPoint 3 F) i j` for distinct indices $i \ne j$. -/
@[expose] def edgePt {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j) (x : Fˣ) : PG 3 F :=
  Projectivization.mk F (Pi.single i (1 : F) + (x : F) • Pi.single j (1 : F))
    (fun h ↦ one_ne_zero (α := F) (by simpa [Pi.single_eq_of_ne hij] using congr_fun h i))

/-- Explicit homogeneous-coordinate unfolding of `edgePt`. -/
theorem edgePt_def {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j) (x : Fˣ) :
    edgePt hij x =
      Projectivization.mk F (Pi.single i (1 : F) + (x : F) • Pi.single j (1 : F))
        (fun h ↦ one_ne_zero (α := F) (by simpa [Pi.single_eq_of_ne hij] using congr_fun h i)) :=
  rfl

/-- The coordinate support of `edgePt hij x` equals $\{i, j\}$. -/
theorem pointSupport_edgePt {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j) (x : Fˣ) :
    pointSupport (edgePt hij x) = {i, j} := by
  ext k; rw [edgePt_def, mem_pointSupport_mk_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Pi.single_eq_of_ne hij.symm, x.ne_zero]
    · simp [hki, hkj]

/-- Every point `edgePt hij x` lies in `edgeInterior (fundamentalPoint 3 F) i j`. -/
theorem edgePt_mem_edgeInterior {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j) (x : Fˣ) :
    edgePt hij x ∈ edgeInterior (fundamentalPoint 3 F) i j :=
  (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij).mpr (pointSupport_edgePt hij x)

/-- The edge parametrization `edgePt hij` is injective. -/
theorem edgePt_injective {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (edgePt (F := F) hij) := fun _ _ hxy ↦ by
  rw [edgePt_def, edgePt_def] at hxy
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hxy
  have hc1 : c = 1 := by simpa [Pi.single_eq_of_ne hij] using congr_fun hc i
  ext; simpa [hc1, Pi.single_eq_of_ne hij.symm] using (congr_fun hc j).symm

/-- Every point on the open edge `edgeInterior (fundamentalPoint 3 F) i j` is of the form
`edgePt hij x` for some $x \in F^\times$. -/
theorem exists_edgePt_of_mem_edgeInterior {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j)
    {Q : PG 3 F} (hQ : Q ∈ edgeInterior (fundamentalPoint 3 F) i j) :
    ∃ x : Fˣ, Q = edgePt hij x := by
  have hsupp := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij).mp hQ
  have hQi : Q.rep i ≠ 0 := mem_pointSupport_iff.mp (hsupp ▸ Finset.mem_insert_self i {j})
  have hQj : Q.rep j ≠ 0 :=
    mem_pointSupport_iff.mp (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  let x : Fˣ := Units.mk0 (Q.rep j * (Q.rep i)⁻¹) (mul_ne_zero hQj (inv_ne_zero hQi))
  refine ⟨x, ?_⟩
  rw [edgePt_def, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨Q.rep i, funext fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm,
        Pi.single_eq_same, zero_add, mul_one, x, Units.val_mk0]
      rw [mul_left_comm, mul_inv_cancel₀ hQi, mul_one]
    · have hk0 : Q.rep k = 0 := by
        by_contra hne
        have hmem : k ∈ ({i, j} : Finset (Fin 4)) := hsupp ▸ mem_pointSupport_iff.mpr hne
        simp [hki, hkj] at hmem
      simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hk0]

private lemma edgePt_mem_coordHyperplane_iff {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j)
    (c : Fin 4 → F) (x : Fˣ) :
    edgePt hij x ∈ coordHyperplane c ↔ c i + c j * (x : F) = 0 := by
  rw [edgePt_def, mem_coordHyperplane_mk_iff]
  have hsum : (∑ k : Fin 4,
      c k * ((Pi.single i (1 : F) + (x : F) • Pi.single j (1 : F) : Fin 4 → F) k)) =
      c i + c j * (x : F) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]

private lemma edgePt_mem_planeOfVec_iff {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j)
    (b : Fin 3 → F) (x : Fˣ) :
    edgePt hij x ∈ planeOfVec b ↔
      (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i +
        (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j * (x : F) = 0 := by
  rw [planeOfVec_def]
  exact edgePt_mem_coordHyperplane_iff hij _ x

private lemma edgeInterior_inter_planeOfVec_eq {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j)
    (b : Fin 3 → F) :
    let c : Fin 4 → F := ![(1 : F), b 0, b 1, b 2]
    (c i = 0 ∧ c j = 0 →
      (planeOfVec b : Set (PG 3 F)) ∩ edgeInterior (fundamentalPoint 3 F) i j =
        edgeInterior (fundamentalPoint 3 F) i j) ∧
    ((c i = 0 ∧ c j ≠ 0) ∨ (c i ≠ 0 ∧ c j = 0) →
      (planeOfVec b : Set (PG 3 F)) ∩ edgeInterior (fundamentalPoint 3 F) i j = ∅) ∧
    (∀ (hi : c i ≠ 0) (hj : c j ≠ 0),
      (planeOfVec b : Set (PG 3 F)) ∩ edgeInterior (fundamentalPoint 3 F) i j =
        {edgePt hij (Units.mk0 (-(c i * (c j)⁻¹))
          (neg_ne_zero.mpr (mul_ne_zero hi (inv_ne_zero hj))))}) := by
  intro c
  refine ⟨fun ⟨hci, hcj⟩ ↦ Set.inter_eq_right.mpr fun Q hQ ↦ ?_,
    fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun Q ⟨hQP, hQE⟩ ↦ ?_,
    fun hi hj ↦ Set.ext fun Q ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_edgePt_of_mem_edgeInterior hij hQ
    exact (edgePt_mem_planeOfVec_iff hij b x).mpr (by simp [c, hci, hcj])
  · obtain ⟨x, rfl⟩ := exists_edgePt_of_mem_edgeInterior hij hQE
    have h0 : c i + c j * (x : F) = 0 := (edgePt_mem_planeOfVec_iff hij b x).mp hQP
    rcases h with ⟨hci, hcj⟩ | ⟨hci, hcj⟩
    · rw [hci, zero_add, mul_eq_zero] at h0; exact h0.elim hcj x.ne_zero
    · rw [hcj, zero_mul, add_zero] at h0; exact hci h0
  · refine ⟨fun ⟨hQP, hQE⟩ ↦ ?_, fun hQ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := exists_edgePt_of_mem_edgeInterior hij hQE
      have h0 : c i + c j * (x : F) = 0 := (edgePt_mem_planeOfVec_iff hij b x).mp hQP
      rw [Set.mem_singleton_iff]; congr 1; ext
      have hmul : c j * (x : F) = -c i := eq_neg_of_add_eq_zero_right h0
      calc (x : F) = (c j)⁻¹ * (c j * (x : F)) := by rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
        _ = -(c i * (c j)⁻¹) := by rw [hmul]; ring
    · rw [Set.mem_singleton_iff] at hQ; subst hQ
      refine ⟨(edgePt_mem_planeOfVec_iff hij b _).mpr ?_, edgePt_mem_edgeInterior hij _⟩
      change c i + c j * -(c i * (c j)⁻¹) = 0
      rw [mul_neg, ← mul_assoc, mul_comm (c j), mul_assoc, mul_inv_cancel₀ hj, mul_one,
        add_neg_cancel]

private lemma inter_sdiff_decomp_six {F : Type*} [Field F] [Finite F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (W : Projectivization.Subspace F (Fin 4 → F)) :
    Set.ncard ((W : Set (PG 3 F)) ∩ (S \ Set.range (fundamentalPoint 3 F))) =
      Set.ncard ((W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) 0 1)) +
      Set.ncard ((W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) 0 2)) +
      Set.ncard ((W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) 0 3)) +
      Set.ncard ((W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) 1 2)) +
      Set.ncard ((W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) 1 3)) +
      Set.ncard ((W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) 2 3)) := by
  classical
  have _ : Finite (Fin 4 → F) := Pi.finite
  rcases isBalancedTetraEdgeSet_iff.mp hB with ⟨_, hBE, _⟩
  let E : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hElt : ∀ k : Fin 6, (E k).1 < (E k).2 := by decide
  let piece (k : Fin 6) : Set (PG 3 F) :=
    (W : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) (E k).1 (E k).2)
  have hpart : (W : Set (PG 3 F)) ∩ (S \ Set.range (fundamentalPoint 3 F)) =
      ⋃ k ∈ (Finset.univ : Finset (Fin 6)), piece k := by
    ext Q; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_univ, piece]
    refine ⟨fun ⟨hQW, hQS, hnotP⟩ ↦ ?_, fun ⟨k, _, hQW, hQS, hQE⟩ ↦ ⟨hQW, hQS, fun hP ↦
      Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint 3 F)) hQE hP⟩⟩
    have hle2 := mem_simplexEdges_fundamentalPoint_iff.mp (hBE hQS)
    have hge1 := one_le_supportSize Q
    have hne1 : supportSize Q ≠ 1 := fun h1 ↦ hnotP (supportSize_eq_one_iff.mp h1)
    have hcard2 : (pointSupport Q).card = 2 := by rw [← supportSize_def]; omega
    obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hcard2
    have hE_ij : Q ∈ edgeInterior (fundamentalPoint 3 F) i j :=
      (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij).mpr hsupp
    have hE_ji : Q ∈ edgeInterior (fundamentalPoint 3 F) j i :=
      edgeInterior_comm (fundamentalPoint 3 F) i j ▸ hE_ij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    · exact ⟨0, trivial, hQW, hQS, hE_ij⟩
    · exact ⟨1, trivial, hQW, hQS, hE_ij⟩
    · exact ⟨2, trivial, hQW, hQS, hE_ij⟩
    · exact ⟨0, trivial, hQW, hQS, hE_ji⟩
    · exact ⟨3, trivial, hQW, hQS, hE_ij⟩
    · exact ⟨4, trivial, hQW, hQS, hE_ij⟩
    · exact ⟨1, trivial, hQW, hQS, hE_ji⟩
    · exact ⟨3, trivial, hQW, hQS, hE_ji⟩
    · exact ⟨5, trivial, hQW, hQS, hE_ij⟩
    · exact ⟨2, trivial, hQW, hQS, hE_ji⟩
    · exact ⟨4, trivial, hQW, hQS, hE_ji⟩
    · exact ⟨5, trivial, hQW, hQS, hE_ji⟩
  have hdisj : ∀ {k₁ k₂ : Fin 6}, k₁ ≠ k₂ → Disjoint (piece k₁) (piece k₂) := by
    intro k₁ k₂ hne
    have hpair_ne : ({(E k₁).1, (E k₁).2} : Set (Fin 4)) ≠ {(E k₂).1, (E k₂).2} := by
      have hfin : ({(E k₁).1, (E k₁).2} : Finset (Fin 4)) ≠ {(E k₂).1, (E k₂).2} := by
        revert k₁ k₂ hne; decide
      intro h; apply hfin; exact Finset.coe_injective (by simpa using h)
    exact ((disjoint_edgeInterior_of_ne (independent_fundamentalPoint 3 F)
      (hElt k₁).ne (hElt k₂).ne hpair_ne).inter_left' S |>.inter_right' S).inter_left'
      (W : Set (PG 3 F)) |>.inter_right' (W : Set (PG 3 F))
  have hbiU : ∀ s : Finset (Fin 6),
      Set.ncard (⋃ k ∈ s, piece k) = ∑ k ∈ s, Set.ncard (piece k) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.set_biUnion_insert, Set.ncard_union_eq
        (Set.disjoint_iUnion₂_right.mpr fun k' hk' ↦
          hdisj (fun h : k = k' ↦ hks (h ▸ hk')))
        (Set.toFinite _) (Set.toFinite _), Finset.sum_insert hks, ih]
  rw [hpart, hbiU, Fin.sum_univ_six]; rfl

private lemma ncard_inter_singleton_edge {F : Type*} [Field F] {S : Set (PG 3 F)} {i j : Fin 4}
    (hij : i ≠ j) {b : Fin 3 → F}
    (hi : (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i ≠ 0)
    (hj : (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j ≠ 0)
    [Decidable (edgePt hij (Units.mk0
      (-((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i *
        ((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j)⁻¹))
      (neg_ne_zero.mpr (mul_ne_zero hi (inv_ne_zero hj)))) ∈ S)] :
    Set.ncard ((planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j)) =
      if edgePt hij (Units.mk0
        (-((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i *
          ((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j)⁻¹))
        (neg_ne_zero.mpr (mul_ne_zero hi (inv_ne_zero hj)))) ∈ S then 1 else 0 := by
  have h := (edgeInterior_inter_planeOfVec_eq hij b).2.2 hi hj
  rw [show (planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j) =
      ((planeOfVec b : Set (PG 3 F)) ∩ edgeInterior (fundamentalPoint 3 F) i j) ∩ S by
        ext; simp [and_left_comm, and_comm], h]
  split_ifs with hmem
  · rw [Set.singleton_inter_of_mem hmem, Set.ncard_singleton]
  · rw [Set.singleton_inter_of_notMem hmem, Set.ncard_empty]

private lemma ncard_inter_singleton_edge_eq {F : Type*} [Field F] {S : Set (PG 3 F)} {i j : Fin 4}
    (hij : i ≠ j) {b : Fin 3 → F} (x : Fˣ)
    (hi : (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i ≠ 0)
    (hj : (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j ≠ 0)
    (hx : (x : F) = -((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i *
      ((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j)⁻¹))
    [Decidable (edgePt hij x ∈ S)] :
    Set.ncard ((planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j)) =
      if edgePt hij x ∈ S then 1 else 0 := by
  classical
  have hu : Units.mk0 (-((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i *
      ((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j)⁻¹))
      (neg_ne_zero.mpr (mul_ne_zero hi (inv_ne_zero hj))) = x := Units.ext hx.symm
  rw [ncard_inter_singleton_edge hij hi hj, hu]; split_ifs <;> rfl

private lemma ncard_inter_empty_edge {F : Type*} [Field F] {S : Set (PG 3 F)} {i j : Fin 4}
    (hij : i ≠ j) {b : Fin 3 → F}
    (h : ((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i = 0 ∧
        (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j ≠ 0) ∨
      ((![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i ≠ 0 ∧
        (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j = 0)) :
    Set.ncard
        ((planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j)) = 0 := by
  rw [show (planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j) =
      ((planeOfVec b : Set (PG 3 F)) ∩ edgeInterior (fundamentalPoint 3 F) i j) ∩ S by
        ext; simp [and_left_comm, and_comm],
    (edgeInterior_inter_planeOfVec_eq hij b).2.1 h, Set.empty_inter, Set.ncard_empty]

private lemma ncard_inter_full_edge {F : Type*} [Field F] {a : ℕ} {S : Set (PG 3 F)}
    (hB : IsBalancedTetraEdgeSet a S) {i j : Fin 4} (hij : i ≠ j) {b : Fin 3 → F}
    (hi : (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i = 0)
    (hj : (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) j = 0) :
    Set.ncard
        ((planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j)) = a := by
  rw [show (planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i j) =
      S ∩ ((planeOfVec b : Set (PG 3 F)) ∩ edgeInterior (fundamentalPoint 3 F) i j) by
        ext; simp [and_left_comm],
    (edgeInterior_inter_planeOfVec_eq hij b).1 ⟨hi, hj⟩]
  exact ((isBalancedTetraEdgeSet_iff.mp hB).2.2 i j hij).2

private lemma multisetSubspaceCount_planeOfVec_zero {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec 0) = 6 * a := by
  rw [multisetSubspaceCount_weightedQuasiArcMultiset, inter_sdiff_decomp_six hB]
  have hverts : {i : Fin 4 | fundamentalPoint 3 F i ∈ planeOfVec (0 : Fin 3 → F)} = {1, 2, 3} := by
    ext i; rw [Set.mem_ofPred_eq, planeOfVec_def, fundamentalPoint_mem_coordHyperplane_iff]
    fin_cases i <;> simp
  have hncv : Set.ncard ({1, 2, 3} : Set (Fin 4)) = 3 := by
    rw [← Finset.coe_pair, ← Finset.coe_insert, Set.ncard_coe_finset]; decide
  rw [hverts, hncv,
    ncard_inter_empty_edge (by decide : (0 : Fin 4) ≠ 1) (Or.inr ⟨one_ne_zero, rfl⟩),
    ncard_inter_empty_edge (by decide : (0 : Fin 4) ≠ 2) (Or.inr ⟨one_ne_zero, rfl⟩),
    ncard_inter_empty_edge (by decide : (0 : Fin 4) ≠ 3) (Or.inr ⟨one_ne_zero, rfl⟩),
    ncard_inter_full_edge hB (by decide : (1 : Fin 4) ≠ 2) rfl rfl,
    ncard_inter_full_edge hB (by decide : (1 : Fin 4) ≠ 3) rfl rfl,
    ncard_inter_full_edge hB (by decide : (2 : Fin 4) ≠ 3) rfl rfl]
  ring

private lemma card_edgeParam_of_balanced {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) {i j : Fin 4} (hij : i ≠ j)
    [DecidablePred fun x : Fˣ ↦ edgePt hij x ∈ S] :
    (Finset.univ.filter (fun x : Fˣ ↦ edgePt hij x ∈ S)).card = a := by
  classical
  rw [Finset.filter_congr_decidable, ← Set.ncard_coe_finset]
  have himg : edgePt hij '' ((Finset.univ.filter (fun x : Fˣ ↦ edgePt hij x ∈ S) : Finset Fˣ) :
      Set Fˣ) = S ∩ edgeInterior (fundamentalPoint 3 F) i j := by
    ext Q; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff]
    refine ⟨fun ⟨x, hxS, hxQ⟩ ↦ ⟨hxQ ▸ hxS, hxQ ▸ edgePt_mem_edgeInterior hij x⟩,
      fun ⟨hQS, hQE⟩ ↦ ?_⟩
    obtain ⟨x, hQx⟩ := exists_edgePt_of_mem_edgeInterior hij hQE
    exact ⟨x, hQx ▸ hQS, hQx.symm⟩
  rw [← Set.ncard_image_of_injective _ (edgePt_injective hij), himg]
  exact ((isBalancedTetraEdgeSet_iff.mp hB).2.2 i j hij).2

private lemma sum_planeOfVec_by_support {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : (Fin 3 → F) → ℝ) :
    (∑ b : Fin 3 → F, g b) =
      g 0 +
      ((∑ u : Fˣ, g ![(u : F), 0, 0]) + (∑ u : Fˣ, g ![0, (u : F), 0]) +
        (∑ u : Fˣ, g ![0, 0, (u : F)])) +
      ((∑ p : Fˣ × Fˣ, g ![0, (p.1 : F), (p.2 : F)]) +
        (∑ p : Fˣ × Fˣ, g ![(p.1 : F), 0, (p.2 : F)]) +
        (∑ p : Fˣ × Fˣ, g ![(p.1 : F), (p.2 : F), 0])) +
      ∑ u : Fin 3 → Fˣ, g (fun r ↦ (u r : F)) := by
  have h1 : ∀ h : F → ℝ, (∑ x : F, h x) = h 0 + ∑ u : Fˣ, h (u : F) := fun h ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    congr 1
    exact Finset.sum_bij (fun (x : F) hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congr_arg Units.val heq)
      (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  let e3 : F × F × F ≃ (Fin 3 → F) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun b ↦ (b 0, b 1, b 2)
      left_inv := fun _ ↦ rfl, right_inv := fun b ↦ funext fun r ↦ by fin_cases r <;> rfl }
  let e3u : Fˣ × Fˣ × Fˣ ≃ (Fin 3 → Fˣ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun u ↦ (u 0, u 1, u 2)
      left_inv := fun _ ↦ rfl, right_inv := fun u ↦ funext fun r ↦ by fin_cases r <;> rfl }
  have h3 : (∑ b : Fin 3 → F, g b) = ∑ x0 : F, ∑ x1 : F, ∑ x2 : F, g ![x0, x1, x2] := by
    rw [← Equiv.sum_comp e3 g, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]; rfl
  have h3u : (∑ u0 : Fˣ, ∑ u1 : Fˣ, ∑ u2 : Fˣ, g ![(u0 : F), (u1 : F), (u2 : F)]) =
      ∑ u : Fin 3 → Fˣ, g (fun r ↦ (u r : F)) := by
    rw [← Equiv.sum_comp e3u (fun u : Fin 3 → Fˣ ↦ g (fun r ↦ (u r : F))), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u0 _ ↦ Finset.sum_congr rfl fun u1 _ ↦
      Finset.sum_congr rfl fun u2 _ ↦ congr_arg g (funext fun r ↦ by fin_cases r <;> rfl)
  have hprod : ∀ h : Fˣ → Fˣ → ℝ, (∑ u : Fˣ, ∑ v : Fˣ, h u v) = ∑ p : Fˣ × Fˣ, h p.1 p.2 :=
    fun h ↦ (Fintype.sum_prod_type (fun p : Fˣ × Fˣ ↦ h p.1 p.2)).symm
  have h0eq : (![(0 : F), 0, 0] : Fin 3 → F) = 0 := funext fun r ↦ by fin_cases r <;> rfl
  rw [h3, h1]; simp_rw [h1, Finset.sum_add_distrib]
  rw [h0eq, h3u, hprod, hprod, hprod]; ring

private lemma multisetSubspaceCount_planeOfVec_perm {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (σ : Equiv.Perm (Fin 4)) (hσ0 : σ 0 = 0) (b : Fin 3 → F) :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec b) =
      multisetSubspaceCount (weightedQuasiArcMultiset a
          (Projectivization.mapEquiv (coordPermEquiv F σ) '' S))
        (planeOfVec (fun r : Fin 3 ↦ (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) (σ.symm r.succ))) := by
  rw [← map_weightedQuasiArcMultiset_coordPermEquiv σ a S]
  have hmap : Projectivization.Subspace.map (coordPermEquiv F σ).toLinearMap
      (coordPermEquiv F σ).injective (planeOfVec b) =
      planeOfVec (fun r : Fin 3 ↦ (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) (σ.symm r.succ)) := by
    rw [planeOfVec_def, map_coordHyperplane_coordPermEquiv, planeOfVec_def]
    congr 1; ext i; fin_cases i
    · simp [σ.symm_apply_eq.mpr hσ0.symm]
    · rfl
    · rfl
    · rfl
  rw [← hmap, multisetSubspaceCount_mapEquiv]

private lemma image_simplexEdges_coordPermEquiv {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4)) :
    Projectivization.mapEquiv (coordPermEquiv F σ) '' simplexEdges (fundamentalPoint 3 F) =
      simplexEdges (fundamentalPoint 3 F) := by
  ext Q; rw [Set.mem_image_equiv, Projectivization.mapEquiv_symm, coordPermEquiv_symm,
    mem_simplexEdges_fundamentalPoint_iff, mem_simplexEdges_fundamentalPoint_iff,
    supportSize_mapEquiv_coordPermEquiv]

private lemma ne01 : (0 : Fin 4) ≠ 1 := by decide
private lemma ne02 : (0 : Fin 4) ≠ 2 := by decide
private lemma ne03 : (0 : Fin 4) ≠ 3 := by decide
private lemma ne12 : (1 : Fin 4) ≠ 2 := by decide
private lemma ne13 : (1 : Fin 4) ≠ 3 := by decide
private lemma ne23 : (2 : Fin 4) ≠ 3 := by decide

private lemma multisetSubspaceCount_planeOfVec_one_nonzero {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (u : Fˣ)
    [Decidable (edgePt ne01 (-u⁻¹) ∈ S)] :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec ![(u : F), 0, 0]) =
      3 * a + if edgePt ne01 (-u⁻¹) ∈ S then 1 else 0 := by
  rw [multisetSubspaceCount_weightedQuasiArcMultiset, inter_sdiff_decomp_six hB]
  have hverts : {i : Fin 4 | fundamentalPoint 3 F i ∈ planeOfVec ![(u : F), 0, 0]} = {2, 3} := by
    ext i; rw [Set.mem_ofPred_eq, planeOfVec_def, fundamentalPoint_mem_coordHyperplane_iff]
    fin_cases i <;> simp [u.ne_zero]
  rw [hverts, Set.ncard_pair ne23,
    ncard_inter_singleton_edge_eq ne01 (b := ![(u : F), 0, 0]) (-u⁻¹)
      (by simp) (by simp [u.ne_zero]) (by simp),
    ncard_inter_empty_edge ne02 (b := ![(u : F), 0, 0]) (Or.inr ⟨by simp, by simp⟩),
    ncard_inter_empty_edge ne03 (b := ![(u : F), 0, 0]) (Or.inr ⟨by simp, by simp⟩),
    ncard_inter_empty_edge ne12 (b := ![(u : F), 0, 0]) (Or.inr ⟨by simp [u.ne_zero], by simp⟩),
    ncard_inter_empty_edge ne13 (b := ![(u : F), 0, 0]) (Or.inr ⟨by simp [u.ne_zero], by simp⟩),
    ncard_inter_full_edge hB ne23 (b := ![(u : F), 0, 0]) (by simp) (by simp)]
  ring

private lemma sum_planeOfVec_one_nonzero_axis0 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (f : ℕ → ℝ) :
    (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![(u : F), 0, 0]))) =
      (a : ℝ) * f (3 * a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f (3 * a) := by
  classical
  simp_rw [multisetSubspaceCount_planeOfVec_one_nonzero hB]
  let P (u : Fˣ) : Prop := edgePt ne01 (-u⁻¹) ∈ S
  have hA_card : (Finset.univ.filter P).card = a := by
    have hbij : (Finset.univ.filter P).card =
        (Finset.univ.filter (fun x : Fˣ ↦ edgePt ne01 x ∈ S)).card :=
      Finset.card_bij (fun u _ ↦ -u⁻¹)
        (fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ inv_injective (neg_injective h))
        (fun x hx ↦ ⟨-x⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [P] using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
    rw [hbij, card_edgeParam_of_balanced hB]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h1 : (∑ u ∈ Finset.univ.filter P,
      f (3 * a + if edgePt ne01 (-u⁻¹) ∈ S then 1 else 0)) =
      (a : ℝ) * f (3 * a + 1) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f (3 * a + 1)) fun u hu ↦ by
        have h : edgePt ne01 (-u⁻¹) ∈ S := (Finset.mem_filter.mp hu).2
        simp [h],
      Finset.sum_const, nsmul_eq_mul, hA_card]
  have h2 : (∑ u ∈ Finset.univ.filter (fun u ↦ ¬ P u),
      f (3 * a + if edgePt ne01 (-u⁻¹) ∈ S then 1 else 0)) =
      ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f (3 * a) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f (3 * a)) fun u hu ↦ by
        have h : edgePt ne01 (-u⁻¹) ∉ S := (Finset.mem_filter.mp hu).2
        simp [h],
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Fˣ)) P
    rw [hA_card, Finset.card_univ, Fintype.card_units] at hcomp
    have hr := congr_arg (Nat.cast (R := ℝ)) hcomp
    rw [Nat.cast_add, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one] at hr
    linarith
  exact congr_arg₂ (· + ·) h1 h2

private lemma sum_planeOfVec_one_nonzero_all {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (f : ℕ → ℝ) :
    (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![(u : F), 0, 0]))) +
    (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![0, (u : F), 0]))) +
    (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![0, 0, (u : F)]))) =
      3 * (a : ℝ) * f (3 * a + 1) + 3 * ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f (3 * a) := by
  have h0 := sum_planeOfVec_one_nonzero_axis0 hB f
  have h1 : (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (planeOfVec ![0, (u : F), 0]))) =
      (a : ℝ) * f (3 * a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f (3 * a) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    rw [← sum_planeOfVec_one_nonzero_axis0 (hB.image_coordPermEquiv σ) f]
    refine Finset.sum_congr rfl fun u _ ↦ congr_arg f ?_
    rw [multisetSubspaceCount_planeOfVec_perm σ (by decide)]
    congr 2; ext r; fin_cases r <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have h2 : (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (planeOfVec ![0, 0, (u : F)]))) =
      (a : ℝ) * f (3 * a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f (3 * a) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    rw [← sum_planeOfVec_one_nonzero_axis0 (hB.image_coordPermEquiv σ) f]
    refine Finset.sum_congr rfl fun u _ ↦ congr_arg f ?_
    rw [multisetSubspaceCount_planeOfVec_perm σ (by decide)]
    congr 2; ext r; fin_cases r <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  rw [h0, h1, h2]; ring

private lemma multisetSubspaceCount_planeOfVec_two_nonzero {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (u v : Fˣ)
    [Decidable (edgePt ne02 (-u⁻¹) ∈ S)]
    [Decidable (edgePt ne03 (-v⁻¹) ∈ S)]
    [Decidable (edgePt ne23 (-(u * v⁻¹)) ∈ S)] :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec ![0, (u : F), (v : F)]) =
      a +
      (if edgePt ne02 (-u⁻¹) ∈ S then 1 else 0) +
      (if edgePt ne03 (-v⁻¹) ∈ S then 1 else 0) +
      (if edgePt ne23 (-(u * v⁻¹)) ∈ S then 1 else 0) := by
  rw [multisetSubspaceCount_weightedQuasiArcMultiset, inter_sdiff_decomp_six hB]
  have hverts :
      {i : Fin 4 | fundamentalPoint 3 F i ∈ planeOfVec ![0, (u : F), (v : F)]} = {1} := by
    ext i; rw [Set.mem_ofPred_eq, planeOfVec_def, fundamentalPoint_mem_coordHyperplane_iff]
    fin_cases i <;> simp [u.ne_zero, v.ne_zero]
  rw [hverts, Set.ncard_singleton, mul_one,
    ncard_inter_empty_edge ne01 (b := ![0, (u : F), (v : F)]) (Or.inr ⟨by simp, by simp⟩),
    ncard_inter_singleton_edge_eq ne02 (b := ![0, (u : F), (v : F)]) (-u⁻¹)
      (by simp) (by simp [u.ne_zero]) (by simp),
    ncard_inter_singleton_edge_eq ne03 (b := ![0, (u : F), (v : F)]) (-v⁻¹)
      (by simp) (by simp [v.ne_zero]) (by simp),
    ncard_inter_empty_edge ne12 (b := ![0, (u : F), (v : F)])
      (Or.inl ⟨by simp, by simp [u.ne_zero]⟩),
    ncard_inter_empty_edge ne13 (b := ![0, (u : F), (v : F)])
      (Or.inl ⟨by simp, by simp [v.ne_zero]⟩),
    ncard_inter_singleton_edge_eq ne23 (b := ![0, (u : F), (v : F)]) (-(u * v⁻¹))
      (by simp [u.ne_zero]) (by simp [v.ne_zero]) (by simp)]
  ring

private lemma not_all_three_on_face_of_isWeakCap {F : Type*} [Field F] [Finite F]
    {S : Set (PG 3 F)} (hcap : IsWeakCap (fundamentalPoint 3 F) S) {b : Fin 3 → F} (r : Fin 4)
    (hcnz : ∀ i : Fin 4, i ≠ r → (![(1 : F), b 0, b 1, b 2] : Fin 4 → F) i ≠ 0)
    {p₁ p₂ p₃ : PG 3 F} {i₁ j₁ i₂ j₂ i₃ j₃ : Fin 4}
    (h1 : p₁ ∈ (planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i₁ j₁))
    (h2 : p₂ ∈ (planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i₂ j₂))
    (h3 : p₃ ∈ (planeOfVec b : Set (PG 3 F)) ∩ (S ∩ edgeInterior (fundamentalPoint 3 F) i₃ j₃))
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂) (hij₃ : i₃ ≠ j₃)
    (hr₁ : i₁ ≠ r ∧ j₁ ≠ r) (hr₂ : i₂ ≠ r ∧ j₂ ≠ r) (hr₃ : i₃ ≠ r ∧ j₃ ≠ r)
    (hd12 : ({i₁, j₁} : Finset (Fin 4)) ≠ {i₂, j₂})
    (hd13 : ({i₁, j₁} : Finset (Fin 4)) ≠ {i₃, j₃})
    (hd23 : ({i₂, j₂} : Finset (Fin 4)) ≠ {i₃, j₃}) : False := by
  classical
  have _ : Finite (Fin 4 → F) := Pi.finite
  let H₁ : Projectivization.Subspace F (Fin 4 → F) := planeOfVec b
  let H₂ : Projectivization.Subspace F (Fin 4 → F) :=
    coordHyperplane (Pi.single r (1 : F) : Fin 4 → F)
  let L := H₁ ⊓ H₂
  have hL_dim : Module.finrank F L.submodule = 2 := by
    have hH1 : Module.finrank F H₁.submodule = 3 := (finrank_and_notMem_planeOfVec b).1
    have hH2 : Module.finrank F H₂.submodule = 3 := by
      have hh : IsHyperplane H₂ := isHyperplane_coordHyperplane_iff.mpr (pi_single_one_ne_zero r)
      rw [isHyperplane_iff, Module.finrank_fin_fun] at hh; omega
    obtain ⟨m, hmr⟩ : ∃ m : Fin 4, m ≠ r := by fin_cases r <;> [exact ⟨1, by decide⟩;
      exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hne : H₁.submodule ≠ H₂.submodule := fun heq ↦ by
      have hm2 : fundamentalPoint 3 F m ∈ H₂ := by
        rw [fundamentalPoint_mem_coordHyperplane_iff, Pi.single_eq_of_ne hmr]
      have hm1 : fundamentalPoint 3 F m ∈ H₁ :=
        Projectivization.Subspace.submodule.injective heq ▸ hm2
      have hm1' : fundamentalPoint 3 F m ∈ coordHyperplane ![(1 : F), b 0, b 1, b 2] := by
        rwa [← planeOfVec_def]
      rw [fundamentalPoint_mem_coordHyperplane_iff] at hm1'; exact hcnz m hmr hm1'
    have hsup : H₁.submodule ⊔ H₂.submodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hlt : H₁.submodule < H₁.submodule ⊔ H₂.submodule :=
        lt_of_le_of_ne le_sup_left fun heq ↦ hne <|
          (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (hH2.trans hH1.symm)).symm
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      have hle : Module.finrank F ↥(H₁.submodule ⊔ H₂.submodule) ≤ 4 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (H₁.submodule ⊔ H₂.submodule)
      rw [Module.finrank_fin_fun]; omega
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H₁.submodule H₂.submodule
    rw [hsup, finrank_top, Module.finrank_fin_fun, hH1, hH2] at hmod
    rw [show L.submodule = H₁.submodule ⊓ H₂.submodule from
      Projectivization.Subspace.submodule_inf H₁ H₂]; omega
  have hL_gen : IsGeneralLine (fundamentalPoint 3 F) L := by
    refine isGeneralLine_iff.mpr ⟨hL_dim, fun i hi ↦ ?_⟩
    by_cases hir : i = r
    · subst hir; have hi2 : fundamentalPoint 3 F i ∈ H₂ := hi.2
      rw [fundamentalPoint_mem_coordHyperplane_iff, Pi.single_eq_same] at hi2; exact one_ne_zero hi2
    · have hi1 : fundamentalPoint 3 F i ∈ coordHyperplane ![(1 : F), b 0, b 1, b 2] := by
        have := hi.1; rwa [← planeOfVec_def]
      rw [fundamentalPoint_mem_coordHyperplane_iff] at hi1; exact hcnz i hir hi1
  have hmemH2 : ∀ {Q : PG 3 F} {u v : Fin 4}, u ≠ v → u ≠ r → v ≠ r →
      Q ∈ edgeInterior (fundamentalPoint 3 F) u v → Q ∈ H₂ := fun {Q u v} huv hur hvr hQE ↦ by
    rw [mem_coordHyperplane_iff_sum_pointSupport,
      (mem_edgeInterior_fundamentalPoint_iff_pointSupport huv).mp hQE]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [Pi.single_eq_of_ne hur, zero_mul]
      · rw [Finset.mem_singleton.mp hk', Pi.single_eq_of_ne hvr, zero_mul]
  have hs1 := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij₁).mp h1.2.2
  have hs2 := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij₂).mp h2.2.2
  have hs3 := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij₃).mp h3.2.2
  have h12 : p₁ ≠ p₂ := fun h ↦ hd12 (hs1.symm.trans ((congr_arg pointSupport h).trans hs2))
  have h13 : p₁ ≠ p₃ := fun h ↦ hd13 (hs1.symm.trans ((congr_arg pointSupport h).trans hs3))
  have h23 : p₂ ≠ p₃ := fun h ↦ hd23 (hs2.symm.trans ((congr_arg pointSupport h).trans hs3))
  have hsub : (({p₁, p₂, p₃} : Finset (PG 3 F)) : Set (PG 3 F)) ⊆ (L : Set (PG 3 F)) ∩ S := by
    intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨h1.1, hmemH2 hij₁ hr₁.1 hr₁.2 h1.2.2⟩, h1.2.1⟩
    · exact ⟨⟨h2.1, hmemH2 hij₂ hr₂.1 hr₂.2 h2.2.2⟩, h2.2.1⟩
    · exact ⟨⟨h3.1, hmemH2 hij₃ hr₃.1 hr₃.2 h3.2.2⟩, h3.2.1⟩
  have h3le : 3 ≤ Set.ncard ((L : Set (PG 3 F)) ∩ S) := by
    have hc : ({p₁, p₂, p₃} : Finset (PG 3 F)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hc] at hle
  have hle2 := ((isWeakCap_iff.mp hcap) L hL_gen).2; omega

private lemma card_filter_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (p : β → Prop) (q : γ → Prop)
    [DecidablePred fun x ↦ p (e x).1 ∧ q (e x).2] [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (fun x : α ↦ p (e x).1 ∧ q (e x).2)).card =
      (Finset.univ.filter p).card * (Finset.univ.filter q).card := by
  rw [← Finset.card_product]
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2.2⟩⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := Finset.mem_product.mp hy
      simpa using And.intro (Finset.mem_filter.mp h.1).2 (Finset.mem_filter.mp h.2).2⟩,
      e.apply_symm_apply y⟩)

private lemma sum_planeOfVec_two_nonzero_axis0_weakCap {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) (f : ℕ → ℝ) :
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![0, (p.1 : F), (p.2 : F)]))) =
      3 * (a : ℝ) ^ 2 * f (a + 2) +
        (3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) - 6 * (a : ℝ) ^ 2) * f (a + 1) +
        (((Fintype.card F : ℝ) - 1) ^ 2 - 3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) +
          3 * (a : ℝ) ^ 2) * f a := by
  classical
  let P1 (p : Fˣ × Fˣ) : Prop := edgePt (by decide : (0 : Fin 4) ≠ 2) (-p.1⁻¹) ∈ S
  let P2 (p : Fˣ × Fˣ) : Prop := edgePt (by decide : (0 : Fin 4) ≠ 3) (-p.2⁻¹) ∈ S
  let P3 (p : Fˣ × Fˣ) : Prop := edgePt (by decide : (2 : Fin 4) ≠ 3) (-(p.1 * p.2⁻¹)) ∈ S
  let I (p : Fˣ × Fˣ) : ℕ :=
    (if P1 p then 1 else 0) + (if P2 p then 1 else 0) + (if P3 p then 1 else 0)
  have hcnt : ∀ p : Fˣ × Fˣ,
      multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![0, (p.1 : F), (p.2 : F)]) = a + I p := fun p ↦ by
    rw [multisetSubspaceCount_planeOfVec_two_nonzero hB p.1 p.2]; dsimp only [I, P1, P2, P3]; omega
  have hno3 : ∀ p : Fˣ × Fˣ, ¬ (P1 p ∧ P2 p ∧ P3 p) := fun p ⟨h1, h2, h3⟩ ↦
    not_all_three_on_face_of_isWeakCap hcap (b := ![0, (p.1 : F), (p.2 : F)]) 1
      (fun i hi ↦ by fin_cases i <;> simp [p.1.ne_zero, p.2.ne_zero] at hi ⊢)
      ⟨(edgePt_mem_planeOfVec_iff _ _ _).mpr (by simp), h1, edgePt_mem_edgeInterior _ _⟩
      ⟨(edgePt_mem_planeOfVec_iff _ _ _).mpr (by simp), h2, edgePt_mem_edgeInterior _ _⟩
      ⟨(edgePt_mem_planeOfVec_iff _ _ _).mpr (by
          have h0 : (p.1 : F) + (p.2 : F) * -((p.1 : F) * (p.2 : F)⁻¹) = 0 := by
            rw [mul_neg, mul_left_comm, mul_inv_cancel₀ p.2.ne_zero, mul_one, add_neg_cancel]
          simpa using h0), h3,
        edgePt_mem_edgeInterior _ _⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let N (k : ℕ) : Finset (Fˣ × Fˣ) := Finset.univ.filter (fun p ↦ I p = k)
  have hI_le2 : ∀ p : Fˣ × Fˣ, I p ≤ 2 := fun p ↦ by
    have := hno3 p; dsimp only [I]; split_ifs <;> tauto
  have hdisj01 : Disjoint (N 0) (N 1) := Finset.disjoint_left.mpr fun p h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2; omega
  have hdisj2 : Disjoint (N 2) (N 0 ∪ N 1) := Finset.disjoint_left.mpr fun p h2 h01 ↦ by
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2; omega
  have huniv : (Finset.univ : Finset (Fˣ × Fˣ)) = N 2 ∪ (N 0 ∪ N 1) := by
    ext p; simp only [Finset.mem_univ, Finset.mem_union, N, Finset.mem_filter, true_and, true_iff]
    have := hI_le2 p; omega
  have hcard_P1 : (Finset.univ.filter P1).card = a * (Fintype.card F - 1) := by
    let e : Fˣ × Fˣ ≃ Fˣ × Fˣ :=
      { toFun := fun p ↦ (-p.1⁻¹, p.2), invFun := fun q ↦ (-q.1⁻¹, q.2)
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
    have hc := card_filter_equiv_prod e (fun x ↦ edgePt (by decide : (0 : Fin 4) ≠ 2) x ∈ S)
      (fun _ ↦ True)
    rw [card_edgeParam_of_balanced hB, Finset.filter_true, Finset.card_univ,
      Fintype.card_units] at hc
    simpa [e, P1] using hc
  have hcard_P2 : (Finset.univ.filter P2).card = a * (Fintype.card F - 1) := by
    let e : Fˣ × Fˣ ≃ Fˣ × Fˣ :=
      { toFun := fun p ↦ (-p.2⁻¹, p.1), invFun := fun q ↦ (q.2, -q.1⁻¹)
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
    have hc := card_filter_equiv_prod e (fun x ↦ edgePt (by decide : (0 : Fin 4) ≠ 3) x ∈ S)
      (fun _ ↦ True)
    rw [card_edgeParam_of_balanced hB, Finset.filter_true, Finset.card_univ,
      Fintype.card_units] at hc
    simpa [e, P2] using hc
  have hcard_P3 : (Finset.univ.filter P3).card = a * (Fintype.card F - 1) := by
    let e : Fˣ × Fˣ ≃ Fˣ × Fˣ :=
      { toFun := fun p ↦ (-(p.1 * p.2⁻¹), p.2), invFun := fun q ↦ (-(q.1 * q.2), q.2)
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
    have hc := card_filter_equiv_prod e (fun x ↦ edgePt (by decide : (2 : Fin 4) ≠ 3) x ∈ S)
      (fun _ ↦ True)
    rw [card_edgeParam_of_balanced hB, Finset.filter_true, Finset.card_univ,
      Fintype.card_units] at hc
    simpa [e, P3] using hc
  have hcard_P12 : (Finset.univ.filter (fun p ↦ P1 p ∧ P2 p)).card = a ^ 2 := by
    let e : Fˣ × Fˣ ≃ Fˣ × Fˣ :=
      { toFun := fun p ↦ (-p.1⁻¹, -p.2⁻¹), invFun := fun q ↦ (-q.1⁻¹, -q.2⁻¹)
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
    have hc := card_filter_equiv_prod e (fun x ↦ edgePt (by decide : (0 : Fin 4) ≠ 2) x ∈ S)
      (fun y ↦ edgePt (by decide : (0 : Fin 4) ≠ 3) y ∈ S)
    rw [card_edgeParam_of_balanced hB, card_edgeParam_of_balanced hB, ← sq] at hc
    simpa [e, P1, P2] using hc
  have hcard_P13 : (Finset.univ.filter (fun p ↦ P1 p ∧ P3 p)).card = a ^ 2 := by
    let e : Fˣ × Fˣ ≃ Fˣ × Fˣ :=
      { toFun := fun p ↦ (-p.1⁻¹, -(p.1 * p.2⁻¹)), invFun := fun q ↦ (-q.1⁻¹, q.1⁻¹ * q.2⁻¹)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp [mul_inv_rev] }
    have hc := card_filter_equiv_prod e (fun x ↦ edgePt (by decide : (0 : Fin 4) ≠ 2) x ∈ S)
      (fun y ↦ edgePt (by decide : (2 : Fin 4) ≠ 3) y ∈ S)
    rw [card_edgeParam_of_balanced hB, card_edgeParam_of_balanced hB, ← sq] at hc
    simpa [e, P1, P3] using hc
  have hcard_P23 : (Finset.univ.filter (fun p ↦ P2 p ∧ P3 p)).card = a ^ 2 := by
    let e : Fˣ × Fˣ ≃ Fˣ × Fˣ :=
      { toFun := fun p ↦ (-p.2⁻¹, -(p.1 * p.2⁻¹)), invFun := fun q ↦ (q.1⁻¹ * q.2, -q.1⁻¹)
        left_inv := fun p ↦ by ext <;> simp [mul_left_comm]
        right_inv := fun q ↦ by ext <;> simp [mul_assoc, mul_left_comm] }
    have hc := card_filter_equiv_prod e (fun x ↦ edgePt (by decide : (0 : Fin 4) ≠ 3) x ∈ S)
      (fun y ↦ edgePt (by decide : (2 : Fin 4) ≠ 3) y ∈ S)
    rw [card_edgeParam_of_balanced hB, card_edgeParam_of_balanced hB, ← sq] at hc
    simpa [e, P2, P3] using hc
  have hN2 : (N 2).card = 3 * a ^ 2 := by
    have hsplit : N 2 = Finset.univ.filter (fun p ↦ P1 p ∧ P2 p) ∪
        (Finset.univ.filter (fun p ↦ P1 p ∧ P3 p) ∪ Finset.univ.filter (fun p ↦ P2 p ∧ P3 p)) := by
      ext p; simp only [N, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, I]
      have := hno3 p; split_ifs <;> simp_all
    have hd1 : Disjoint (Finset.univ.filter (fun p ↦ P1 p ∧ P3 p))
        (Finset.univ.filter (fun p ↦ P2 p ∧ P3 p)) := Finset.disjoint_left.mpr fun p h1 h2 ↦
      hno3 p ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1,
        (Finset.mem_filter.mp h1).2.2⟩
    have hd0 : Disjoint (Finset.univ.filter (fun p ↦ P1 p ∧ P2 p))
        (Finset.univ.filter (fun p ↦ P1 p ∧ P3 p) ∪ Finset.univ.filter (fun p ↦ P2 p ∧ P3 p)) :=
      Finset.disjoint_left.mpr fun p h12 hrest ↦ by
        rcases Finset.mem_union.mp hrest with h13 | h23
        · exact hno3 p ⟨(Finset.mem_filter.mp h12).2.1, (Finset.mem_filter.mp h12).2.2,
            (Finset.mem_filter.mp h13).2.2⟩
        · exact hno3 p ⟨(Finset.mem_filter.mp h12).2.1, (Finset.mem_filter.mp h12).2.2,
            (Finset.mem_filter.mp h23).2.2⟩
    rw [hsplit, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1, hcard_P12,
      hcard_P13, hcard_P23]; ring
  have hsumI : 2 * (N 2).card + (N 1).card = 3 * a * (Fintype.card F - 1) := by
    have h1 : (∑ p : Fˣ × Fˣ, I p) = 2 * (N 2).card + (N 1).card := by
      rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj01]
      have hc : ∀ k, (∑ p ∈ N k, I p) = (N k).card * k := fun k ↦ by
        rw [Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2, Finset.sum_const,
          smul_eq_mul]
      rw [hc 2, hc 1, hc 0]; ring
    have h2 : (∑ p : Fˣ × Fˣ, I p) = (Finset.univ.filter P1).card +
        (Finset.univ.filter P2).card + (Finset.univ.filter P3).card := by
      simp only [I, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [← h1, h2, hcard_P1, hcard_P2, hcard_P3]; ring
  have htot : (N 2).card + (N 1).card + (N 0).card = (Fintype.card F - 1) ^ 2 := by
    have hc := congr_arg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units, ← sq,
      Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj01] at hc; omega
  have hsum_split : (∑ p : Fˣ × Fˣ, f (a + I p)) =
      ((N 2).card : ℝ) * f (a + 2) + ((N 1).card : ℝ) * f (a + 1) + ((N 0).card : ℝ) * f a := by
    rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj01]
    have hc : ∀ k, (∑ p ∈ N k, f (a + I p)) = ((N k).card : ℝ) * f (a + k) := fun k ↦ by
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hc 2, hc 1, hc 0, add_zero]; ring
  have hF1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hN2_r : ((N 2).card : ℝ) = 3 * (a : ℝ) ^ 2 := by exact_mod_cast hN2
  have hsumI_r : 2 * ((N 2).card : ℝ) + ((N 1).card : ℝ) =
      3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) := by
    have hr := congr_arg (Nat.cast (R := ℝ)) hsumI; push_cast [Nat.cast_sub hF1] at hr; exact hr
  have htot_r : ((N 2).card : ℝ) + ((N 1).card : ℝ) + ((N 0).card : ℝ) =
      ((Fintype.card F : ℝ) - 1) ^ 2 := by
    have hr := congr_arg (Nat.cast (R := ℝ)) htot; push_cast [Nat.cast_sub hF1] at hr; exact hr
  simp_rw [hcnt]; rw [hsum_split, hN2_r,
    show ((N 1).card : ℝ) = 3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) - 6 * (a : ℝ) ^ 2 by linarith,
    show ((N 0).card : ℝ) = ((Fintype.card F : ℝ) - 1) ^ 2 -
      3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) + 3 * (a : ℝ) ^ 2 by linarith]

private lemma IsWeakCap.image_coordPermEquiv {F : Type*} [Field F] {S : Set (PG 3 F)}
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) (σ : Equiv.Perm (Fin 4)) :
    IsWeakCap (fundamentalPoint 3 F) (Projectivization.mapEquiv (coordPermEquiv F σ) '' S) := by
  intro L hL
  let f := coordPermEquiv F σ; let e := Projectivization.mapEquiv f
  let L' := Projectivization.Subspace.comap f.toLinearMap f.injective L
  have hL' : IsGeneralLine (fundamentalPoint 3 F) L' := by
    rw [isGeneralLine_iff] at hL ⊢
    refine ⟨(isProjectiveLine_comap_iff f).mpr hL.1, fun i ↦ ?_⟩
    rw [Projectivization.Subspace.mem_comap_iff, map_coordPermEquiv_fundamentalPoint]
    exact hL.2 (σ i)
  have himg : e '' ((L' : Set (PG 3 F)) ∩ S) = (L : Set (PG 3 F)) ∩ (e '' S) := by
    ext Q; rw [Set.mem_image_equiv, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_image_equiv]
    refine and_congr_left fun _ ↦ ?_
    rw [SetLike.mem_coe, SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff,
      ← Projectivization.mapEquiv_apply, e.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]
  exact ⟨(hcap L' hL').1.image _, (hcap L' hL').2⟩

private lemma sum_planeOfVec_two_nonzero_all_weakCap {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) (f : ℕ → ℝ) :
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![0, (p.1 : F), (p.2 : F)]))) +
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![(p.1 : F), 0, (p.2 : F)]))) +
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (planeOfVec ![(p.1 : F), (p.2 : F), 0]))) =
      9 * (a : ℝ) ^ 2 * f (a + 2) +
        (9 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) - 18 * (a : ℝ) ^ 2) * f (a + 1) +
        (3 * ((Fintype.card F : ℝ) - 1) ^ 2 - 9 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) +
          9 * (a : ℝ) ^ 2) * f a := by
  have h0 := sum_planeOfVec_two_nonzero_axis0_weakCap hB hcap f
  have h1 : (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (planeOfVec ![(p.1 : F), 0, (p.2 : F)]))) =
      3 * (a : ℝ) ^ 2 * f (a + 2) +
        (3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) - 6 * (a : ℝ) ^ 2) * f (a + 1) +
        (((Fintype.card F : ℝ) - 1) ^ 2 - 3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) +
          3 * (a : ℝ) ^ 2) * f a := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    rw [← sum_planeOfVec_two_nonzero_axis0_weakCap (hB.image_coordPermEquiv σ)
      (hcap.image_coordPermEquiv σ) f]
    refine Finset.sum_congr rfl fun p _ ↦ congr_arg f ?_
    rw [multisetSubspaceCount_planeOfVec_perm σ (by decide)]
    congr 2; ext r; fin_cases r <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have h2 : (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (planeOfVec ![(p.1 : F), (p.2 : F), 0]))) =
      3 * (a : ℝ) ^ 2 * f (a + 2) +
        (3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) - 6 * (a : ℝ) ^ 2) * f (a + 1) +
        (((Fintype.card F : ℝ) - 1) ^ 2 - 3 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) +
          3 * (a : ℝ) ^ 2) * f a := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    rw [← sum_planeOfVec_two_nonzero_axis0_weakCap (hB.image_coordPermEquiv σ)
      (hcap.image_coordPermEquiv σ) f]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
      (fun q _ ↦ ⟨(q.2, q.1), Finset.mem_univ _, rfl⟩) fun p _ ↦ congr_arg f ?_
    rw [multisetSubspaceCount_planeOfVec_perm σ (by decide)]
    congr 2; ext r; fin_cases r <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  rw [h0, h1, h2]; ring

private lemma sum_planeOfVec_two_nonzero_all_fullTetra (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (f : ℕ → ℝ) :
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
        (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![0, (p.1 : F), (p.2 : F)]))) +
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
        (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![(p.1 : F), 0, (p.2 : F)]))) +
    (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
        (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![(p.1 : F), (p.2 : F), 0]))) =
      3 * ((Fintype.card F : ℝ) - 1) ^ 2 * f (Fintype.card F + 2) := by
  classical
  have hB := isBalancedTetraEdgeSet_simplexEdges F
  have hF1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmem : ∀ {i j : Fin 4} (hij : i ≠ j) (x : Fˣ),
      edgePt hij x ∈ simplexEdges (fundamentalPoint 3 F) := fun {i j} hij x ↦
    mem_simplexEdges_iff.mpr
      ⟨i, j, hij, (mem_edgeInterior_iff.mp (edgePt_mem_edgeInterior hij x)).1⟩
  have hcard : (Fintype.card (Fˣ × Fˣ) : ℝ) = ((Fintype.card F : ℝ) - 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_units, Nat.cast_mul, Nat.cast_sub hF1, Nat.cast_one, sq]
  have h0 : (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
      (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![0, (p.1 : F), (p.2 : F)]))) =
      ((Fintype.card F : ℝ) - 1) ^ 2 * f (Fintype.card F + 2) := by
    have hval : ∀ p : Fˣ × Fˣ, multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
        (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![0, (p.1 : F), (p.2 : F)]) =
        Fintype.card F + 2 := fun p ↦ by
      rw [multisetSubspaceCount_planeOfVec_two_nonzero hB p.1 p.2]
      simp [hmem]; omega
    simp_rw [hval]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h1 : (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
      (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![(p.1 : F), 0, (p.2 : F)]))) =
      ((Fintype.card F : ℝ) - 1) ^ 2 * f (Fintype.card F + 2) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    rw [← h0]; refine Finset.sum_congr rfl fun p _ ↦ congr_arg f ?_
    rw [multisetSubspaceCount_planeOfVec_perm σ (by decide), image_simplexEdges_coordPermEquiv]
    congr 2; ext r; fin_cases r <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have h2 : (∑ p : Fˣ × Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
      (simplexEdges (fundamentalPoint 3 F))) (planeOfVec ![(p.1 : F), (p.2 : F), 0]))) =
      ((Fintype.card F : ℝ) - 1) ^ 2 * f (Fintype.card F + 2) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    rw [← h0]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
      (fun q _ ↦ ⟨(q.2, q.1), Finset.mem_univ _, rfl⟩) fun p _ ↦ congr_arg f ?_
    rw [multisetSubspaceCount_planeOfVec_perm σ (by decide), image_simplexEdges_coordPermEquiv]
    congr 2; ext r; fin_cases r <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  rw [h0, h1, h2]; ring

private def genEdgeParam {F : Type*} [Field F] (u : Fin 3 → Fˣ) : Fin 6 → Fˣ
  | 0 => -(u 0)⁻¹ | 1 => -(u 1)⁻¹ | 2 => -(u 2)⁻¹
  | 3 => -(u 0 * (u 1)⁻¹) | 4 => -(u 0 * (u 2)⁻¹) | 5 => -(u 1 * (u 2)⁻¹)

private def genEdgePt {F : Type*} [Field F] (u : Fin 3 → Fˣ) : Fin 6 → PG 3 F
  | 0 => edgePt (by decide : (0 : Fin 4) ≠ 1) (genEdgeParam u 0)
  | 1 => edgePt (by decide : (0 : Fin 4) ≠ 2) (genEdgeParam u 1)
  | 2 => edgePt (by decide : (0 : Fin 4) ≠ 3) (genEdgeParam u 2)
  | 3 => edgePt (by decide : (1 : Fin 4) ≠ 2) (genEdgeParam u 3)
  | 4 => edgePt (by decide : (1 : Fin 4) ≠ 3) (genEdgeParam u 4)
  | 5 => edgePt (by decide : (2 : Fin 4) ≠ 3) (genEdgeParam u 5)

private lemma multisetSubspaceCount_planeOfVec_general {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (u : Fin 3 → Fˣ)
    [DecidablePred fun k : Fin 6 ↦ genEdgePt u k ∈ S] :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec (fun r ↦ (u r : F))) =
      (Finset.univ.filter (fun k : Fin 6 ↦ genEdgePt u k ∈ S)).card := by
  classical
  rw [Finset.filter_congr_decidable, multisetSubspaceCount_weightedQuasiArcMultiset,
    inter_sdiff_decomp_six hB]
  have hverts : {i : Fin 4 | fundamentalPoint 3 F i ∈ planeOfVec (fun r ↦ (u r : F))} = ∅ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, planeOfVec_def,
      fundamentalPoint_mem_coordHyperplane_iff]
    fin_cases i <;> simp [(u _).ne_zero]
  rw [hverts, Set.ncard_empty, mul_zero, zero_add,
    ncard_inter_singleton_edge_eq (by decide : (0 : Fin 4) ≠ 1) (genEdgeParam u 0)
      (by simp) (by simp [(u 0).ne_zero]) (by simp [genEdgeParam]),
    ncard_inter_singleton_edge_eq (by decide : (0 : Fin 4) ≠ 2) (genEdgeParam u 1)
      (by simp) (by simp [(u 1).ne_zero]) (by simp [genEdgeParam]),
    ncard_inter_singleton_edge_eq (by decide : (0 : Fin 4) ≠ 3) (genEdgeParam u 2)
      (by simp) (by simp [(u 2).ne_zero]) (by simp [genEdgeParam]),
    ncard_inter_singleton_edge_eq (by decide : (1 : Fin 4) ≠ 2) (genEdgeParam u 3)
      (by simp [(u 0).ne_zero]) (by simp [(u 1).ne_zero]) (by simp [genEdgeParam]),
    ncard_inter_singleton_edge_eq (by decide : (1 : Fin 4) ≠ 3) (genEdgeParam u 4)
      (by simp [(u 0).ne_zero]) (by simp [(u 2).ne_zero]) (by simp [genEdgeParam]),
    ncard_inter_singleton_edge_eq (by decide : (2 : Fin 4) ≠ 3) (genEdgeParam u 5)
      (by simp [(u 1).ne_zero]) (by simp [(u 2).ne_zero]) (by simp [genEdgeParam])]
  rw [Finset.card_filter, Fin.sum_univ_six]
  simp only [genEdgePt]
  convert rfl
  all_goals exact congrArg (fun d ↦ @ite ℕ _ d 1 0) (Subsingleton.elim _ _)

private lemma sum_planeOfVec_general_fullTetra (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : ℕ → ℝ) :
    (∑ u : Fin 3 → Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
        (simplexEdges (fundamentalPoint 3 F))) (planeOfVec (fun r ↦ (u r : F))))) =
      ((Fintype.card F : ℝ) - 1) ^ 3 * f 6 := by
  classical
  have hB := isBalancedTetraEdgeSet_simplexEdges F
  have hmem : ∀ {i j : Fin 4} (hij : i ≠ j) (x : Fˣ),
      edgePt hij x ∈ simplexEdges (fundamentalPoint 3 F) := fun {i j} hij x ↦
    mem_simplexEdges_iff.mpr
      ⟨i, j, hij, (mem_edgeInterior_iff.mp (edgePt_mem_edgeInterior hij x)).1⟩
  have h6 : ∀ u : Fin 3 → Fˣ,
      multisetSubspaceCount (weightedQuasiArcMultiset (Fintype.card F - 1)
        (simplexEdges (fundamentalPoint 3 F))) (planeOfVec (fun r ↦ (u r : F))) = 6 := fun u ↦ by
    rw [multisetSubspaceCount_planeOfVec_general hB u]
    have hall : ∀ k : Fin 6, genEdgePt u k ∈ simplexEdges (fundamentalPoint 3 F) := fun k ↦ by
      fin_cases k <;> exact hmem (by decide) _
    rw [Finset.filter_true_of_mem fun k _ ↦ hall k, Finset.card_univ, Fintype.card_fin]
  simp_rw [h6]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_units, Nat.cast_pow, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F),
    Nat.cast_one]

private lemma card_filter_triple_of_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (k₁ k₂ k₃ : Fin 6)
    (inv : Fˣ × Fˣ × Fˣ → (Fin 3 → Fˣ))
    (hleft : ∀ u : Fin 3 → Fˣ, inv (genEdgeParam u k₁, genEdgeParam u k₂, genEdgeParam u k₃) = u)
    (hright : ∀ q : Fˣ × Fˣ × Fˣ,
      (genEdgeParam (inv q) k₁, genEdgeParam (inv q) k₂, genEdgeParam (inv q) k₃) = q)
    [DecidablePred fun u : Fin 3 → Fˣ ↦
      genEdgePt u k₁ ∈ S ∧ genEdgePt u k₂ ∈ S ∧ genEdgePt u k₃ ∈ S] :
    (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦
        genEdgePt u k₁ ∈ S ∧ genEdgePt u k₂ ∈ S ∧ genEdgePt u k₃ ∈ S)).card = a ^ 3 := by
  classical
  rw [Finset.filter_congr_decidable]
  let A (k : Fin 6) : Finset Fˣ := Finset.univ.filter (fun x : Fˣ ↦
    match k with
    | 0 => edgePt (by decide : (0 : Fin 4) ≠ 1) x ∈ S
    | 1 => edgePt (by decide : (0 : Fin 4) ≠ 2) x ∈ S
    | 2 => edgePt (by decide : (0 : Fin 4) ≠ 3) x ∈ S
    | 3 => edgePt (by decide : (1 : Fin 4) ≠ 2) x ∈ S
    | 4 => edgePt (by decide : (1 : Fin 4) ≠ 3) x ∈ S
    | 5 => edgePt (by decide : (2 : Fin 4) ≠ 3) x ∈ S)
  have hA_card : ∀ k : Fin 6, (A k).card = a := fun k ↦ by
    fin_cases k <;> exact card_edgeParam_of_balanced hB _
  have hmemA : ∀ (u : Fin 3 → Fˣ) (k : Fin 6), genEdgeParam u k ∈ A k ↔ genEdgePt u k ∈ S :=
    fun u k ↦ by fin_cases k <;> simp [A, genEdgePt]
  have hbij : (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦
      genEdgePt u k₁ ∈ S ∧ genEdgePt u k₂ ∈ S ∧ genEdgePt u k₃ ∈ S)).card =
      (A k₁ ×ˢ (A k₂ ×ˢ A k₃)).card :=
    Finset.card_bij (fun u _ ↦ (genEdgeParam u k₁, genEdgeParam u k₂, genEdgeParam u k₃))
      (fun u hu ↦ by
        rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_product.mpr ⟨(hmemA u k₁).mpr h1,
          Finset.mem_product.mpr ⟨(hmemA u k₂).mpr h2, (hmemA u k₃).mpr h3⟩⟩)
      (fun u₁ _ u₂ _ h ↦ by rw [← hleft u₁, h, hleft u₂])
      (fun q hq ↦ ⟨inv q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases Finset.mem_product.mp hq with ⟨hq1, hq23⟩
        rcases Finset.mem_product.mp hq23 with ⟨hq2, hq3⟩
        have hr := hright q
        have hr1 : genEdgeParam (inv q) k₁ = q.1 := congr_arg Prod.fst hr
        have hr2 : genEdgeParam (inv q) k₂ = q.2.1 := congr_arg (Prod.fst ∘ Prod.snd) hr
        have hr3 : genEdgeParam (inv q) k₃ = q.2.2 := congr_arg (Prod.snd ∘ Prod.snd) hr
        exact ⟨(hmemA _ k₁).mp (hr1 ▸ hq1), (hmemA _ k₂).mp (hr2 ▸ hq2),
          (hmemA _ k₃).mp (hr3 ▸ hq3)⟩⟩, hright q⟩)
  rw [hbij, Finset.card_product, Finset.card_product, hA_card, hA_card, hA_card]; ring

private def isFaceTriple (k₁ k₂ k₃ : Fin 6) : Bool :=
  (k₁ == 0 && k₂ == 1 && k₃ == 3) || (k₁ == 0 && k₂ == 2 && k₃ == 4) ||
  (k₁ == 1 && k₂ == 2 && k₃ == 5) || (k₁ == 3 && k₂ == 4 && k₃ == 5)

private lemma card_filter_general_triple {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) {k₁ k₂ k₃ : Fin 6}
    (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    [DecidablePred fun u : Fin 3 → Fˣ ↦
      genEdgePt u k₁ ∈ S ∧ genEdgePt u k₂ ∈ S ∧ genEdgePt u k₃ ∈ S] :
    (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦
        genEdgePt u k₁ ∈ S ∧ genEdgePt u k₂ ∈ S ∧ genEdgePt u k₃ ∈ S)).card =
      if isFaceTriple k₁ k₂ k₃ then 0 else a ^ 3 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hmemP : ∀ (u : Fin 3 → Fˣ) (k : Fin 6), genEdgePt u k ∈ planeOfVec (fun r ↦ (u r : F)) :=
    fun u k ↦ by
      fin_cases k
      · exact (edgePt_mem_planeOfVec_iff (by decide : (0 : Fin 4) ≠ 1) _ _).mpr
          (by simp [genEdgeParam])
      · exact (edgePt_mem_planeOfVec_iff (by decide : (0 : Fin 4) ≠ 2) _ _).mpr
          (by simp [genEdgeParam])
      · exact (edgePt_mem_planeOfVec_iff (by decide : (0 : Fin 4) ≠ 3) _ _).mpr
          (by simp [genEdgeParam])
      · exact (edgePt_mem_planeOfVec_iff (by decide : (1 : Fin 4) ≠ 2) _ _).mpr (by
          have h0 : (u 0 : F) + (u 1 : F) * -((u 0 : F) * (u 1 : F)⁻¹) = 0 := by
            rw [mul_neg, mul_left_comm, mul_inv_cancel₀ (u 1).ne_zero, mul_one, add_neg_cancel]
          simpa [genEdgeParam] using h0)
      · exact (edgePt_mem_planeOfVec_iff (by decide : (1 : Fin 4) ≠ 3) _ _).mpr (by
          have h0 : (u 0 : F) + (u 2 : F) * -((u 0 : F) * (u 2 : F)⁻¹) = 0 := by
            rw [mul_neg, mul_left_comm, mul_inv_cancel₀ (u 2).ne_zero, mul_one, add_neg_cancel]
          simpa [genEdgeParam] using h0)
      · exact (edgePt_mem_planeOfVec_iff (by decide : (2 : Fin 4) ≠ 3) _ _).mpr (by
          have h0 : (u 1 : F) + (u 2 : F) * -((u 1 : F) * (u 2 : F)⁻¹) = 0 := by
            rw [mul_neg, mul_left_comm, mul_inv_cancel₀ (u 2).ne_zero, mul_one, add_neg_cancel]
          simpa [genEdgeParam] using h0)
  have hface (r : Fin 4) {i₁ j₁ i₂ j₂ i₃ j₃ : Fin 4} {m₁ m₂ m₃ : Fin 6}
      (he1 : ∀ u : Fin 3 → Fˣ, genEdgePt u m₁ ∈ edgeInterior (fundamentalPoint 3 F) i₁ j₁)
      (he2 : ∀ u : Fin 3 → Fˣ, genEdgePt u m₂ ∈ edgeInterior (fundamentalPoint 3 F) i₂ j₂)
      (he3 : ∀ u : Fin 3 → Fˣ, genEdgePt u m₃ ∈ edgeInterior (fundamentalPoint 3 F) i₃ j₃)
      (hij1 : i₁ ≠ j₁) (hij2 : i₂ ≠ j₂) (hij3 : i₃ ≠ j₃)
      (hr1 : i₁ ≠ r ∧ j₁ ≠ r) (hr2 : i₂ ≠ r ∧ j₂ ≠ r) (hr3 : i₃ ≠ r ∧ j₃ ≠ r)
      (hd12 : ({i₁, j₁} : Finset (Fin 4)) ≠ {i₂, j₂})
      (hd13 : ({i₁, j₁} : Finset (Fin 4)) ≠ {i₃, j₃})
      (hd23 : ({i₂, j₂} : Finset (Fin 4)) ≠ {i₃, j₃}) :
      (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦
        genEdgePt u m₁ ∈ S ∧ genEdgePt u m₂ ∈ S ∧ genEdgePt u m₃ ∈ S)).card = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun u _ ⟨hs1, hs2, hs3⟩ ↦
      not_all_three_on_face_of_isWeakCap hcap r
        (fun i _ ↦ by fin_cases i <;> simp [(u _).ne_zero])
        ⟨hmemP u _, hs1, he1 u⟩ ⟨hmemP u _, hs2, he2 u⟩ ⟨hmemP u _, hs3, he3 u⟩
        hij1 hij2 hij3 hr1 hr2 hr3 hd12 hd13 hd23
  fin_cases k₁ <;> fin_cases k₂
  all_goals try exact absurd h12 (by decide)
  all_goals fin_cases k₃; all_goals try exact absurd h23 (by decide)
  all_goals simp only [isFaceTriple, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
    beq_self_eq_true, Fin.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  · exact card_filter_triple_of_inv hB 0 1 2 (fun q ↦ ![-q.1⁻¹, -q.2.1⁻¹, -q.2.2⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam])
      (fun q ↦ by simp [genEdgeParam])
  · exact hface 3 (m₁ := 0) (m₂ := 1) (m₃ := 3)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_filter_triple_of_inv hB 0 1 4 (fun q ↦ ![-q.1⁻¹, -q.2.1⁻¹, q.1⁻¹ * q.2.2⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam])
      (fun q ↦ by simp [genEdgeParam])
  · exact card_filter_triple_of_inv hB 0 1 5 (fun q ↦ ![-q.1⁻¹, -q.2.1⁻¹, q.2.1⁻¹ * q.2.2⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam])
      (fun q ↦ by simp [genEdgeParam])
  · exact card_filter_triple_of_inv hB 0 2 3 (fun q ↦ ![-q.1⁻¹, q.1⁻¹ * q.2.2⁻¹, -q.2.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam])
      (fun q ↦ by simp [genEdgeParam])
  · exact hface 2 (m₁ := 0) (m₂ := 2) (m₃ := 4)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_filter_triple_of_inv hB 0 2 5 (fun q ↦ ![-q.1⁻¹, q.2.1⁻¹ * q.2.2, -q.2.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 0 3 4 (fun q ↦ ![-q.1⁻¹, q.1⁻¹ * q.2.1⁻¹, q.1⁻¹ * q.2.2⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam])
      (fun q ↦ by simp [genEdgeParam])
  · exact card_filter_triple_of_inv hB 0 3 5
      (fun q ↦ ![-q.1⁻¹, q.1⁻¹ * q.2.1⁻¹, -(q.1⁻¹ * q.2.1⁻¹ * q.2.2⁻¹)])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 0 4 5
      (fun q ↦ ![-q.1⁻¹, -(q.1⁻¹ * q.2.1⁻¹ * q.2.2), q.1⁻¹ * q.2.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 1 2 3 (fun q ↦ ![q.1⁻¹ * q.2.2, -q.1⁻¹, -q.2.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 1 2 4 (fun q ↦ ![q.2.1⁻¹ * q.2.2, -q.1⁻¹, -q.2.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact hface 1 (m₁ := 1) (m₂ := 2) (m₃ := 5)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_filter_triple_of_inv hB 1 3 4
      (fun q ↦ ![q.1⁻¹ * q.2.1, -q.1⁻¹, -(q.1⁻¹ * q.2.1 * q.2.2⁻¹)])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 1 3 5 (fun q ↦ ![q.1⁻¹ * q.2.1, -q.1⁻¹, q.1⁻¹ * q.2.2⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 1 4 5
      (fun q ↦ ![-(q.1⁻¹ * q.2.1 * q.2.2⁻¹), -q.1⁻¹, q.1⁻¹ * q.2.2⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_assoc, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 2 3 4
      (fun q ↦ ![q.1⁻¹ * q.2.2, -(q.1⁻¹ * q.2.1⁻¹ * q.2.2), -q.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_assoc, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 2 3 5
      (fun q ↦ ![-(q.1⁻¹ * q.2.1 * q.2.2), q.1⁻¹ * q.2.2, -q.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_assoc, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact card_filter_triple_of_inv hB 2 4 5 (fun q ↦ ![q.1⁻¹ * q.2.1, q.1⁻¹ * q.2.2, -q.1⁻¹])
      (fun u ↦ funext fun r ↦ by fin_cases r <;> simp [genEdgeParam, mul_left_comm])
      (fun q ↦ by simp [genEdgeParam, mul_assoc, mul_left_comm])
  · exact hface 0 (m₁ := 3) (m₂ := 4) (m₃ := 5)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _)
      (fun _ ↦ edgePt_mem_edgeInterior (by decide) _) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma sum_planeOfVec_general_weakArc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} {S : Set (PG 3 F)} (ha : 1 ≤ a)
    (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    (∑ u : Fin 3 → Fˣ, binomialRatioSum (10 * a)
        (multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec (fun r ↦ (u r : F))))) =
      16 * (a : ℝ) ^ 3 * binomialRatioSum (10 * a) 3 := by
  classical
  have hB : IsBalancedTetraEdgeSet a S := hQ.isBalancedTetraEdgeSet
  have hcap : IsWeakCap (fundamentalPoint 3 F) S := hQ.isWeakCap_pg_three ha
  have hwa : IsWeakArc (fundamentalPoint 3 F) S := (isBalancedQuasiArc_iff.mp hQ).1
  let M (u : Fin 3 → Fˣ) : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 ↦ genEdgePt u k ∈ S)
  have hM_le3 : ∀ u : Fin 3 → Fˣ, (M u).card ≤ 3 := fun u ↦ by
    have hH : IsGeneralHyperplane (fundamentalPoint 3 F) (planeOfVec (fun r ↦ (u r : F))) :=
      (isGeneralHyperplane_fundamentalPoint_iff _).mpr
        ⟨![1, u 0, u 1, u 2], by
          rw [planeOfVec_def]
          exact congr_arg coordHyperplane (funext fun i ↦ by fin_cases i <;> rfl)⟩
    have hnc := ((isWeakArc_iff.mp hwa) _ hH).2; rw [Fintype.card_fin] at hnc
    have hc_eq := multisetSubspaceCount_planeOfVec_general hB u
    rw [multisetSubspaceCount_weightedQuasiArcMultiset] at hc_eq
    have hverts : {i : Fin 4 | fundamentalPoint 3 F i ∈ planeOfVec (fun r ↦ (u r : F))} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (isGeneralHyperplane_iff.mp hH).2 i
    have hsdiff : (planeOfVec (fun r ↦ (u r : F)) : Set (PG 3 F)) ∩
        (S \ Set.range (fundamentalPoint 3 F)) =
        (planeOfVec (fun r ↦ (u r : F)) : Set (PG 3 F)) ∩ S := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_range]
      exact ⟨fun ⟨hxH, hxS, _⟩ ↦ ⟨hxH, hxS⟩,
        fun ⟨hxH, hxS⟩ ↦ ⟨hxH, hxS, fun ⟨i, hi⟩ ↦ (isGeneralHyperplane_iff.mp hH).2 i (hi ▸ hxH)⟩⟩
    rw [hverts, Set.ncard_empty, mul_zero, zero_add, hsdiff] at hc_eq; dsimp only [M]; omega
  have hterm : ∀ u : Fin 3 → Fˣ,
      binomialRatioSum (10 * a)
          (multisetSubspaceCount (weightedQuasiArcMultiset a S) (planeOfVec (fun r ↦ (u r : F)))) =
        if (M u).card = 3 then binomialRatioSum (10 * a) 3 else 0 := fun u ↦ by
    rw [multisetSubspaceCount_planeOfVec_general hB u]
    change binomialRatioSum (10 * a) (M u).card = _
    split_ifs with h3
    · rw [h3]
    · exact binomialRatioSum_eq_zero_of_le_two (by have := hM_le3 u; omega)
  simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  let T3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
  have hcount : (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦ (M u).card = 3)).card =
      ∑ T ∈ T3, (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦ T ⊆ M u)).card := by
    have h1 : ∀ u : Fin 3 → Fˣ,
        (if (M u).card = 3 then 1 else 0) = ∑ T ∈ T3, if T ⊆ M u then 1 else 0 := fun u ↦ by
      split_ifs with h3
      · rw [Finset.sum_eq_single (M u)]
        · symm; rw [ite_eq_left_iff]; exact fun h ↦ (h Finset.Subset.rfl).elim
        · intro T hT hne
          rw [ite_eq_right_iff]; exact fun hsub ↦ (hne (Finset.eq_of_subset_of_card_le hsub
            (by rw [h3, (Finset.mem_powersetCard.mp hT).2]))).elim
        · intro hnot
          exact (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h3⟩)).elim
      · symm; refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [ite_eq_right_iff]; exact fun hsub ↦ by
          have := Finset.card_le_card hsub; have := (Finset.mem_powersetCard.mp hT).2
          have := hM_le3 u; omega
    calc (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦ (M u).card = 3)).card
        = ∑ u : Fin 3 → Fˣ, if (M u).card = 3 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ u : Fin 3 → Fˣ, ∑ T ∈ T3, if T ⊆ M u then 1 else 0 :=
            Finset.sum_congr rfl fun u _ ↦ h1 u
      _ = ∑ T ∈ T3, ∑ u : Fin 3 → Fˣ, if T ⊆ M u then 1 else 0 := Finset.sum_comm
      _ = ∑ T ∈ T3, (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦ T ⊆ M u)).card :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
  have hT3_sum : (∑ T ∈ T3, (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦ T ⊆ M u)).card) =
      16 * a ^ 3 := by
    let faces : Finset (Finset (Fin 6)) := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}}
    have htermT : ∀ T ∈ T3, (Finset.univ.filter (fun u : Fin 3 → Fˣ ↦ T ⊆ M u)).card =
        if T ∈ faces then 0 else a ^ 3 := fun T hT ↦ by
      have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
      let e : Fin 3 ↪o Fin 6 := T.orderEmbOfFin hcard3
      have hT_eq : T = {e 0, e 1, e 2} := by
        ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ T.orderEmbOfFin_mem hcard3 0)
          (fun h ↦ h.elim (fun h ↦ h ▸ T.orderEmbOfFin_mem hcard3 1)
            (fun h ↦ h ▸ T.orderEmbOfFin_mem hcard3 2))⟩
        have hmem_rng : k ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hk
        obtain ⟨r, rfl⟩ := hmem_rng; fin_cases r <;> simp
      have hsub_iff : ∀ u : Fin 3 → Fˣ,
          T ⊆ M u ↔ genEdgePt u (e 0) ∈ S ∧ genEdgePt u (e 1) ∈ S ∧ genEdgePt u (e 2) ∈ S :=
        fun u ↦ by
          rw [hT_eq]; simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, M,
            Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hsub_iff]
      rw [card_filter_general_triple hB hcap (e.strictMono (by decide)) (e.strictMono (by decide))]
      have hface_iff : (isFaceTriple (e 0) (e 1) (e 2) = true) ↔ T ∈ faces := by
        have h01 : e 0 < e 1 := e.strictMono (by decide)
        have h12 : e 1 < e 2 := e.strictMono (by decide)
        rw [hT_eq]; generalize e 0 = x₀, e 1 = x₁, e 2 = x₂ at h01 h12 ⊢
        fin_cases x₀ <;> fin_cases x₁
        all_goals try exact absurd h01 (by decide)
        all_goals fin_cases x₂; all_goals try exact absurd h12 (by decide)
        all_goals decide
      rw [if_congr hface_iff rfl rfl]
    rw [Finset.sum_congr rfl htermT, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul, show (T3.filter (fun T ↦ T ∉ faces)).card = 16 by decide]
  exact_mod_cast hcount.trans hT3_sum

/-- Plane binomial-ratio incidence sum $\sum_{\Pi \not\ni P_0} T_{10(q-1)}(c_\Pi)$ for
`weightedFullTetraMultiset F`. -/
theorem finsum_planes_fullTetra (F : Type*) [Field F] [Fintype F] :
    (∑ᶠ W ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W},
        binomialRatioSum (10 * (Fintype.card F - 1))
          (multisetSubspaceCount (weightedFullTetraMultiset F) W)) =
      binomialRatioSum (10 * (Fintype.card F - 1)) (6 * (Fintype.card F - 1)) +
        3 * ((Fintype.card F : ℝ) - 1) *
          binomialRatioSum (10 * (Fintype.card F - 1)) (3 * (Fintype.card F - 1) + 1) +
        3 * ((Fintype.card F : ℝ) - 1) ^ 2 *
          binomialRatioSum (10 * (Fintype.card F - 1)) (Fintype.card F + 2) +
        ((Fintype.card F : ℝ) - 1) ^ 3 *
          binomialRatioSum (10 * (Fintype.card F - 1)) 6 := by
  classical
  have hB := isBalancedTetraEdgeSet_simplexEdges F
  have hqm1 : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one]
  rw [finsum_planes_eq_sum_planeOfVec, weightedFullTetraMultiset_eq_weightedQuasiArcMultiset,
    sum_planeOfVec_by_support, multisetSubspaceCount_planeOfVec_zero hB,
    sum_planeOfVec_one_nonzero_all hB, sum_planeOfVec_two_nonzero_all_fullTetra,
    sum_planeOfVec_general_fullTetra, hqm1]
  ring

/-- Plane binomial-ratio incidence sum $\sum_{\Pi \not\ni P_0} T_{10a}(c_\Pi)$ for any weighted
balanced quasi-arc `weightedQuasiArcMultiset a S` with $a \ge 1$. -/
theorem finsum_planes_weakArc {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (ha : 1 ≤ a) (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    (∑ᶠ W ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W},
        binomialRatioSum (10 * a) (multisetSubspaceCount (weightedQuasiArcMultiset a S) W)) =
      binomialRatioSum (10 * a) (6 * a) +
        (3 * (a : ℝ) * binomialRatioSum (10 * a) (3 * a + 1) +
          3 * ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * binomialRatioSum (10 * a) (3 * a)) +
        (9 * (a : ℝ) ^ 2 * binomialRatioSum (10 * a) (a + 2) +
          (9 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) - 18 * (a : ℝ) ^ 2) *
            binomialRatioSum (10 * a) (a + 1) +
          (3 * ((Fintype.card F : ℝ) - 1) ^ 2 - 9 * (a : ℝ) * ((Fintype.card F : ℝ) - 1) +
            9 * (a : ℝ) ^ 2) * binomialRatioSum (10 * a) a) +
        16 * (a : ℝ) ^ 3 * binomialRatioSum (10 * a) 3 := by
  classical
  have hB : IsBalancedTetraEdgeSet a S := hQ.isBalancedTetraEdgeSet
  have hcap : IsWeakCap (fundamentalPoint 3 F) S := hQ.isWeakCap_pg_three ha
  rw [finsum_planes_eq_sum_planeOfVec, sum_planeOfVec_by_support,
    multisetSubspaceCount_planeOfVec_zero hB, sum_planeOfVec_one_nonzero_all hB,
    sum_planeOfVec_two_nonzero_all_weakCap hB hcap, sum_planeOfVec_general_weakArc ha hQ]

end PlaneIncidenceSums

end Papers.arxiv_2608_19550
