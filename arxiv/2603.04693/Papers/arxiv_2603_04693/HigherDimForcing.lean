module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_04693.BorelBoundaries
public import Papers.arxiv_2603_04693.HigherDimVms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Boundary Segments and Alternate Forcing Proof

This module formalizes the concluding results of Section 9 of Su Gao and
Steve Jackson, *On regulated partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms:

- Lemma `\label{lem:segrespects}` (`exists_boundary_segment_of_isMinimalLocallyRegulated`): in any
  minimal locally regulated partition $\mathcal{P}$ with discreteness constant $d > 0$ of an
  $n$-dimensional rectangle $R$ ($n \ge 3$) of side lengths at least $b > d$ satisfying
  $\mathrm{Int}(R) \cap \partial\mathcal{P} \ne \emptyset$, there exist distinct coordinate
  directions $e_i \ne e_j$ and a line segment $s \subseteq R$ parallel to $e_j$ of length
  $\sqrt{bd}/(n - 1)$ contained in $\partial_{e_i}\mathcal{P}$ (with normal coordinate strictly
  inside $R$).
- Section 9 alternate Cohen-forcing proof of Theorem `\label{thm:hrp}`
  (`no_borel_nondegenerate_minimal_regulated_freeSpace_via_segrespects`): using the diagonal
  hyperplanes $H_m : \sum_r x_r = m$ spaced by $2 C d_0$, shifted periodic
  tilings $T_k$ of copies of the initial condition $p_0$, and Lemma `\label{lem:segrespects}`,
  for every $n \ge 3$ the Bernoulli free part $F(2^{\mathbb{Z}^n})$ admits no Borel nondegenerate
  minimal regulated partition.

## Main declarations

- `Papers.arxiv_2603_04693.exists_boundary_segment_of_isMinimalLocallyRegulated`.
- `Papers.arxiv_2603_04693.no_borel_nondegenerate_minimal_regulated_freeSpace_via_segrespects`
  (Section 9 alternate forcing proof of `\label{thm:hrp}`).

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 9 (`\label{sec:9}`, lines 2985–3169): `\label{lem:segrespects}`,
  hyperplane condition $q$, and alternate forcing proof of `\label{thm:hrp}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Filter Set TopologicalSpace
open Combinatorics.Grid (GenIntRect stdBasisVec)
open scoped Topology

local notation "FreeSpace " n:max => Descriptive.addFreePart Bool (Fin n → ℤ)

/-! ### 1. Boundary-Face Density for Virtual Maximal Surfaces -/

section VmsBoundaryFace

private lemma mem_union_frontier_of_isBoundaryVec {n : ℕ} {P : Finset (Box (Fin n))}
    {x : Fin n → ℝ} {i : Fin n} (h : IsBoundaryVec (P : Set (Box (Fin n))) x i) :
    x ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) := by
  obtain ⟨Q, hQP, hxQ, hinc⟩ := isBoundaryVec_def _ _ _ ▸ h
  refine Set.mem_biUnion hQP (mem_frontier_boxIcc_iff.mpr ⟨hxQ, i, ?_⟩)
  rcases boundaryIncidence_mem_sign Q x i with h0 | h1 | hm1
  · exact absurd h0 hinc
  · exact Or.inl (boundaryIncidence_eq_one_iff.mp h1)
  · exact Or.inr (boundaryIncidence_eq_neg_one_iff.mp hm1)

private lemma isClosed_boxFace {n : ℕ} (Q : Box (Fin n)) (i : Fin n) (b : Bool) :
    IsClosed (boxFace Q i b) := by
  rw [boxFace_def]
  exact (Box.isCompact_Icc Q).isClosed.inter
    (isClosed_eq (continuous_apply i) continuous_const)

private lemma isClosed_isBoundaryVec {n : ℕ} (P : Finset (Box (Fin n))) (i : Fin n) :
    IsClosed {x : Fin n → ℝ | IsBoundaryVec (P : Set (Box (Fin n))) x i} := by
  have heq : {x : Fin n → ℝ | IsBoundaryVec (P : Set (Box (Fin n))) x i} =
      ⋃ Q ∈ P, (boxFace Q i false ∪ boxFace Q i true) := by
    ext x
    simp only [Set.mem_ofPred_eq, isBoundaryVec_def, Set.mem_iUnion, Set.mem_union,
      mem_boxFace_iff, Bool.false_eq_true, ↓reduceIte, Finset.mem_coe, exists_prop]
    refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hxQ, hinc⟩
      rcases boundaryIncidence_mem_sign Q x i with h0 | h1 | hm1
      · exact absurd h0 hinc
      · exact Or.inl ⟨hxQ, boundaryIncidence_eq_one_iff.mp h1⟩
      · exact Or.inr ⟨hxQ, boundaryIncidence_eq_neg_one_iff.mp hm1⟩
    · rintro (⟨hxQ, hlo⟩ | ⟨hxQ, hup⟩)
      · exact ⟨hxQ, by rw [boundaryIncidence_eq_one_iff.mpr hlo]; norm_num⟩
      · exact ⟨hxQ, by rw [boundaryIncidence_eq_neg_one_iff.mpr hup]; norm_num⟩
  rw [heq]
  exact P.finite_toSet.isClosed_biUnion fun Q _ ↦
    (isClosed_boxFace Q i false).union (isClosed_boxFace Q i true)

private lemma exists_mem_Icc_notMem_finset_near (F : Finset ℝ) {a b x ε : ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b) (hε : 0 < ε) :
    ∃ y ∈ Set.Icc a b, |y - x| < ε ∧ y ∉ F := by
  let lo : ℝ := max a (x - ε / 2)
  let hi : ℝ := min b (x + ε / 2)
  have hlt : lo < hi := max_lt (lt_min hab (by linarith [hx.1]))
    (lt_min (by linarith [hx.2]) (by linarith))
  obtain ⟨y, hyIoo, hyF⟩ := ((Set.Ioo_infinite hlt).sdiff F.finite_toSet).nonempty
  refine ⟨y, ⟨(le_max_left _ _).trans hyIoo.1.le, hyIoo.2.le.trans (min_le_left _ _)⟩, ?_, hyF⟩
  rw [abs_lt]
  have h1 : x - ε / 2 < y := (le_max_right _ _).trans_lt hyIoo.1
  have h2 : y < x + ε / 2 := hyIoo.2.trans_le (min_le_right _ _)
  constructor <;> linarith

private lemma isBoundaryVec_of_isVirtualMaximalSurfaceN_face {m : ℕ}
    {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))} {d₁ d₂ : ℝ} {M : Box (Fin m)}
    (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M) {i : Fin m} {y : Fin m → ℝ}
    (hyM : y ∈ Box.Icc M) (hyface : y i = M.lower i ∨ y i = M.upper i)
    {z : ℝ} (hz : z ∈ Set.Icc d₁ d₂) :
    IsBoundaryVec (P : Set (Box (Fin (m + 1)))) (Fin.snoc y z) i.castSucc := by
  classical
  obtain ⟨_, hd₁lt, _, _, hFr⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂ M ▸ hVms
  let H : Fin (m + 1) → Finset ℝ := fun c ↦
    P.image (fun Q ↦ Q.lower c) ∪ P.image (fun Q ↦ Q.upper c)
  have hcl := isClosed_isBoundaryVec P i.castSucc
  change Fin.snoc y z ∈
    {x : Fin (m + 1) → ℝ | IsBoundaryVec (P : Set (Box (Fin (m + 1)))) x i.castSucc}
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hcoord : ∀ r : Fin m, ∃ t ∈ Set.Icc (M.lower r) (M.upper r),
      |t - y r| < ε ∧ (r ≠ i → t ∉ H r.castSucc) ∧ (r = i → t = y i) := by
    intro r
    by_cases hri : r = i
    · subst hri
      exact ⟨y r, mem_boxIcc_iff.mp hyM r, by simpa using hε, fun h ↦ absurd rfl h, fun _ ↦ rfl⟩
    · obtain ⟨t, htIcc, htnear, htH⟩ := exists_mem_Icc_notMem_finset_near (H r.castSucc)
        (M.lower_lt_upper r) (mem_boxIcc_iff.mp hyM r) hε
      exact ⟨t, htIcc, htnear, fun _ ↦ htH, fun h ↦ absurd h hri⟩
  choose y' hy' using hcoord
  obtain ⟨z', hz'Icc, hz'near, hz'H⟩ := exists_mem_Icc_notMem_finset_near
    (H (Fin.last m)) hd₁lt hz hε
  refine ⟨Fin.snoc y' z', ?_, ?_⟩
  · have hy'Fr : y' ∈ frontier (Box.Icc M) := mem_frontier_boxIcc_iff.mpr
      ⟨mem_boxIcc_iff.mpr fun r ↦ (hy' r).1, i, by rw [(hy' i).2.2.2 rfl]; exact hyface⟩
    obtain ⟨Q, hQP, hQfr⟩ := Set.mem_iUnion₂.mp (hFr y' hy'Fr z' hz'Icc)
    obtain ⟨hQicc, c, hc⟩ := mem_frontier_boxIcc_iff.mp hQfr
    have hceq : c = i.castSucc := by
      by_contra hne
      have hcH : (Fin.snoc y' z' : Fin (m + 1) → ℝ) c ∈ H c := by
        rcases hc with hlo | hup
        · rw [hlo]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQP)
        · rw [hup]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQP)
      refine Fin.lastCases ?_ (fun r ↦ ?_) c hne hcH
      · intro _ hmem; exact hz'H (by simpa [Fin.snoc_last] using hmem)
      · intro hne' hmem
        have hri : r ≠ i := fun h ↦ hne' (by rw [h])
        exact (hy' r).2.2.1 hri (by simpa [Fin.snoc_castSucc] using hmem)
    subst hceq
    refine (isBoundaryVec_def _ _ _).mpr ⟨Q, hQP, hQicc, ?_⟩
    rcases hc with hlo | hup
    · rw [boundaryIncidence_eq_one_iff.mpr hlo]; norm_num
    · rw [boundaryIncidence_eq_neg_one_iff.mpr hup]; norm_num
  · rw [dist_pi_lt_iff hε]
    refine Fin.lastCases ?_ (fun r ↦ ?_)
    · simpa [Fin.snoc_last, Real.dist_eq, abs_sub_comm] using hz'near
    · simpa [Fin.snoc_castSucc, Real.dist_eq, abs_sub_comm] using (hy' r).2.1

private lemma isVirtualMaximalSurfaceN_endpoints_mem {m : ℕ}
    {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))} {d₁ d₂ : ℝ} {M : Box (Fin m)}
    (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M) {D : Set ℝ}
    (hD : ∀ Q ∈ P, ∀ c : Fin (m + 1), Q.lower c ∈ D ∧ Q.upper c ∈ D) :
    ∀ i : Fin m, M.lower i ∈ D ∧ M.upper i ∈ D := by
  have hd₁lt := (isVirtualMaximalSurfaceN_def R P d₁ d₂ M ▸ hVms).2.1
  intro i
  constructor
  · obtain ⟨Q, hQP, _, hinc⟩ := isBoundaryVec_def _ _ _ ▸
      isBoundaryVec_of_isVirtualMaximalSurfaceN_face hVms (Box.lower_mem_Icc M)
        (Or.inl rfl) ⟨le_rfl, hd₁lt.le⟩
    rcases boundaryIncidence_mem_sign Q _ i.castSucc with h0 | h1 | hm1
    · exact absurd h0 hinc
    · have h := boundaryIncidence_eq_one_iff.mp h1
      simp only [Fin.snoc_castSucc] at h
      exact h ▸ (hD Q hQP i.castSucc).1
    · have h := boundaryIncidence_eq_neg_one_iff.mp hm1
      simp only [Fin.snoc_castSucc] at h
      exact h ▸ (hD Q hQP i.castSucc).2
  · obtain ⟨Q, hQP, _, hinc⟩ := isBoundaryVec_def _ _ _ ▸
      isBoundaryVec_of_isVirtualMaximalSurfaceN_face hVms (Box.upper_mem_Icc M)
        (Or.inr rfl) ⟨le_rfl, hd₁lt.le⟩
    rcases boundaryIncidence_mem_sign Q _ i.castSucc with h0 | h1 | hm1
    · exact absurd h0 hinc
    · have h := boundaryIncidence_eq_one_iff.mp h1
      simp only [Fin.snoc_castSucc] at h
      exact h ▸ (hD Q hQP i.castSucc).1
    · have h := boundaryIncidence_eq_neg_one_iff.mp hm1
      simp only [Fin.snoc_castSucc] at h
      exact h ▸ (hD Q hQP i.castSucc).2

end VmsBoundaryFace

/-! ### 2. Lemma `\label{lem:segrespects}` -/

section SegRespects

/-- A positive-thickness $(n - 1)$-dimensional interior boundary slab of `P` in `R` normal to `e_i`
and spanning at least `L` in a perpendicular direction `e_j`. -/
private def HasBoundarySlab {n : ℕ} (R : Box (Fin n)) (P : Finset (Box (Fin n))) (L : ℝ) : Prop :=
  ∃ (i j : Fin n) (c₀ : ℝ) (lo hi : Fin n → ℝ),
    i ≠ j ∧ R.lower i < c₀ ∧ c₀ < R.upper i ∧
    (∀ r : Fin n, R.lower r ≤ lo r ∧ lo r < hi r ∧ hi r ≤ R.upper r) ∧
    L ≤ hi j - lo j ∧
    ∀ x : Fin n → ℝ, x i = c₀ → (∀ r : Fin n, r ≠ i → x r ∈ Set.Icc (lo r) (hi r)) →
      x ∈ Box.Icc R ∧
      x ∈ (⋃ Q ∈ P, frontier (Box.Icc Q)) ∧
      IsBoundaryVec (P : Set (Box (Fin n))) x i

private lemma hasBoundarySlab_of_box_side_ge {n : ℕ} (hn : 3 ≤ n) {b c : ℝ} (hcb : c < b)
    {R : Box (Fin n)} (hR : ∀ r : Fin n, b ≤ R.upper r - R.lower r)
    {P : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R P)
    (hbd : (Box.Ioo R ∩ ⋃ Q ∈ P, frontier (Box.Icc Q)).Nonempty)
    {Q : Box (Fin n)} (hQP : Q ∈ P) {j : Fin n} (hj : c ≤ Q.upper j - Q.lower j) :
    HasBoundarySlab R P c := by
  have hQle := Box.le_iff_bounds.mp (hpart.isCover.le_of_mem hQP)
  have hQne : Q ≠ R := by
    intro hQR
    rw [← hQR] at hbd
    obtain ⟨x, hxIoo, hxFr⟩ := hbd
    obtain ⟨Q', hQ'P, hxQ'Fr⟩ := Set.mem_iUnion₂.mp hxFr
    have hQ'eq : Q' = Q := by
      by_contra hne
      obtain ⟨z, hzQ, hzQ'⟩ := mem_closure_iff.mp
        (closure_boxIoo Q' ▸ (Box.isCompact_Icc Q').isClosed.closure_eq ▸ hxQ'Fr.1)
        (Box.Ioo Q) (interior_boxIcc Q ▸ isOpen_interior) hxIoo
      exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ'P hQP hne) hzQ' hzQ
    rw [hQ'eq] at hxQ'Fr
    exact hxQ'Fr.2 (interior_boxIcc Q ▸ hxIoo)
  have hmk : ∀ (i₀ j₀ : Fin n) (c₀ : ℝ), i₀ ≠ j₀ →
      R.lower i₀ < c₀ → c₀ < R.upper i₀ →
      (c₀ = Q.lower i₀ ∨ c₀ = Q.upper i₀) →
      c ≤ Q.upper j₀ - Q.lower j₀ → HasBoundarySlab R P c := by
    intro i₀ j₀ c₀ hne hlo hhi hside hlen
    refine ⟨i₀, j₀, c₀, Q.lower, Q.upper, hne, hlo, hhi,
      fun r ↦ ⟨hQle.1 r, Q.lower_lt_upper r, hQle.2 r⟩, hlen, fun x hxi hxother ↦ ?_⟩
    have hxQ : x ∈ Box.Icc Q := mem_boxIcc_iff.mpr fun r ↦ by
      by_cases hr : r = i₀
      · subst hr; rw [hxi]
        rcases hside with rfl | rfl
        · exact ⟨le_rfl, (Q.lower_lt_upper r).le⟩
        · exact ⟨(Q.lower_lt_upper r).le, le_rfl⟩
      · exact hxother r hr
    have hbv : IsBoundaryVec (P : Set (Box (Fin n))) x i₀ := by
      refine (isBoundaryVec_def _ _ _).mpr ⟨Q, hQP, hxQ, ?_⟩
      rcases hside with h1 | h2
      · rw [boundaryIncidence_eq_one_iff.mpr (hxi.trans h1)]; norm_num
      · rw [boundaryIncidence_eq_neg_one_iff.mpr (hxi.trans h2)]; norm_num
    exact ⟨Box.le_iff_Icc.mp (hpart.isCover.le_of_mem hQP) hxQ,
      mem_union_frontier_of_isBoundaryVec hbv, hbv⟩
  by_cases hex : ∃ i : Fin n, i ≠ j ∧ (R.lower i < Q.lower i ∨ Q.upper i < R.upper i)
  · obtain ⟨i, hij, hlt | hlt⟩ := hex
    · exact hmk i j (Q.lower i) hij hlt ((Q.lower_lt_upper i).trans_le (hQle.2 i)) (Or.inl rfl) hj
    · exact hmk i j (Q.upper i) hij ((hQle.1 i).trans_lt (Q.lower_lt_upper i)) hlt (Or.inr rfl) hj
  · push Not at hex
    have hj_strict : R.lower j < Q.lower j ∨ Q.upper j < R.upper j := by
      by_contra hnot; push Not at hnot
      apply hQne
      have hlo : Q.lower = R.lower := funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; exact le_antisymm hnot.1 (hQle.1 r)
        · exact le_antisymm (hex r hr).1 (hQle.1 r)
      have hup : Q.upper = R.upper := funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; exact le_antisymm (hQle.2 r) hnot.2
        · exact le_antisymm (hQle.2 r) (hex r hr).2
      exact Box.ext_iff.mpr fun z ↦ by simp only [Box.mem_def, hlo, hup]
    have hex_i : ∃ i : Fin n, i ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        rw [hj0] at h
        simp [Fin.ext_iff] at h
      · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    obtain ⟨i, hij⟩ := hex_i
    have hQi_len : c ≤ Q.upper i - Q.lower i := by
      have h1 := le_antisymm (hex i hij).1 (hQle.1 i)
      have h2 := le_antisymm (hQle.2 i) (hex i hij).2
      linarith [hR i]
    rcases hj_strict with hlt | hlt
    · exact hmk j i (Q.lower j) hij.symm hlt ((Q.lower_lt_upper j).trans_le (hQle.2 j))
        (Or.inl rfl) hQi_len
    · exact hmk j i (Q.upper j) hij.symm ((hQle.1 j).trans_lt (Q.lower_lt_upper j)) hlt
        (Or.inr rfl) hQi_len

private lemma hasBoundarySlab_of_maximalSurfaceN_side_ge {m : ℕ} {c : ℝ}
    {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) {d : ℝ} {M : Box (Fin m)}
    (hM : IsMaximalSurfaceN R P d (Box.Icc M)) {j : Fin m} (hj : c ≤ M.upper j - M.lower j) :
    HasBoundarySlab R P c := by
  obtain ⟨hlev, hMsubU, _, _, _⟩ := isMaximalSurfaceN_def R P d (Box.Icc M) ▸ hM
  obtain ⟨hdlo, hdhi, _⟩ := isLevelN_def R P d ▸ hlev
  have hMsubR : Box.Icc M ⊆ Box.Icc (R.face (Fin.last m)) := hMsubU.trans (by
    rw [levelUnionN_def]
    exact Set.iUnion₂_subset fun Q hQ ↦ Box.le_iff_Icc.mp
      (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelowN_iff.mp hQ).1) (Fin.last m)))
  have hMbd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)
  refine ⟨Fin.last m, j.castSucc, d,
    Fin.snoc M.lower (R.lower (Fin.last m)), Fin.snoc M.upper (R.upper (Fin.last m)),
    (Fin.castSucc_lt_last j).ne', hdlo, hdhi, ?_, by simpa using hj, fun x hxd hxother ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun r ↦ ?_)
    · simp [R.lower_lt_upper (Fin.last m)]
    · simp only [Fin.snoc_castSucc]
      exact ⟨by simpa [box_face_last_lower] using hMbd.1 r, M.lower_lt_upper r,
        by simpa [box_face_last_upper] using hMbd.2 r⟩
  · let y : Fin m → ℝ := fun r ↦ x r.castSucc
    have hyM : y ∈ Box.Icc M := mem_boxIcc_iff.mpr fun r ↦ by
      simpa [y] using hxother r.castSucc (Fin.castSucc_lt_last r).ne
    have hxeq : x = Fin.snoc y d := by
      ext r; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simpa using hxd
      · simp [y]
    obtain ⟨Q, hQlb, hyQ⟩ := Set.mem_iUnion₂.mp (levelUnionN_def P d ▸ hMsubU hyM)
    obtain ⟨hQP, hQup⟩ := mem_levelBelowN_iff.mp hQlb
    have hxQ : x ∈ Box.Icc Q := by
      rw [hxeq]; exact snoc_mem_boxIcc_iff_last.mpr
        ⟨hyQ, hQup ▸ (Q.lower_lt_upper (Fin.last m)).le, hQup.ge⟩
    have hbv : IsBoundaryVec (P : Set (Box (Fin (m + 1)))) x (Fin.last m) :=
      (isBoundaryVec_def _ _ _).mpr ⟨Q, hQP, hxQ, by
        rw [boundaryIncidence_eq_neg_one_iff.mpr (hxd.trans hQup.symm)]; norm_num⟩
    exact ⟨Box.le_iff_Icc.mp (hpart.isCover.le_of_mem hQP) hxQ,
      mem_union_frontier_of_isBoundaryVec hbv, hbv⟩

private lemma hasBoundarySlab_of_vms_height_ge {m : ℕ} (hm : 2 ≤ m) {b c : ℝ}
    {R : Box (Fin (m + 1))} (hR : ∀ r : Fin (m + 1), b ≤ R.upper r - R.lower r)
    {P : Finset (Box (Fin (m + 1)))} {d₁ d₂ : ℝ} {M : Box (Fin m)}
    (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M) (hd : c ≤ d₂ - d₁)
    (hMsmall : ∀ r : Fin m, M.upper r - M.lower r < b) :
    HasBoundarySlab R P c := by
  obtain ⟨hd₁lo, hd₁lt, hd₂hi, hMsubR, _⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂ M ▸ hVms
  have hMbd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)
  let r₀ : Fin m := ⟨0, by omega⟩
  have hr₀_lo : R.lower r₀.castSucc ≤ M.lower r₀ := by simpa [box_face_last_lower] using hMbd.1 r₀
  have hr₀_hi : M.upper r₀ ≤ R.upper r₀.castSucc := by simpa [box_face_last_upper] using hMbd.2 r₀
  have hstrict : R.lower r₀.castSucc < M.lower r₀ ∨ M.upper r₀ < R.upper r₀.castSucc := by
    by_contra hnot; push Not at hnot
    linarith [hR r₀.castSucc, hMsmall r₀]
  have hmk : ∀ c₀ : ℝ, R.lower r₀.castSucc < c₀ → c₀ < R.upper r₀.castSucc →
      (c₀ = M.lower r₀ ∨ c₀ = M.upper r₀) → HasBoundarySlab R P c := by
    intro c₀ hlo hhi hside
    refine ⟨r₀.castSucc, Fin.last m, c₀, Fin.snoc M.lower d₁, Fin.snoc M.upper d₂,
      (Fin.castSucc_lt_last r₀).ne, hlo, hhi, ?_, by simpa using hd, fun x hxc hxother ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun r ↦ ?_)
      · simpa using ⟨hd₁lo, hd₁lt, hd₂hi⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨by simpa [box_face_last_lower] using hMbd.1 r, M.lower_lt_upper r,
          by simpa [box_face_last_upper] using hMbd.2 r⟩
    · let y : Fin m → ℝ := fun r ↦ x r.castSucc
      have hyM : y ∈ Box.Icc M := mem_boxIcc_iff.mpr fun r ↦ by
        by_cases hr : r = r₀
        · subst hr; dsimp [y]; rw [hxc]
          rcases hside with rfl | rfl
          · exact ⟨le_rfl, (M.lower_lt_upper r₀).le⟩
          · exact ⟨(M.lower_lt_upper r₀).le, le_rfl⟩
        · simpa [y] using hxother r.castSucc (fun h ↦ hr (Fin.castSucc_inj.mp h))
      have hz : x (Fin.last m) ∈ Set.Icc d₁ d₂ := by
        simpa using hxother (Fin.last m) (Fin.castSucc_lt_last r₀).ne'
      have hxeq : x = Fin.snoc y (x (Fin.last m)) := by
        ext r; refine Fin.lastCases (by simp) (fun r' ↦ by simp [y]) r
      have hbv : IsBoundaryVec (P : Set (Box (Fin (m + 1)))) x r₀.castSucc := by
        rw [hxeq]
        exact isBoundaryVec_of_isVirtualMaximalSurfaceN_face hVms hyM
          (by simpa [y, hxc] using hside) hz
      have hxR : x ∈ Box.Icc R := by
        rw [hxeq]
        exact snoc_mem_boxIcc_iff_last.mpr ⟨hMsubR hyM, hd₁lo.trans hz.1, hz.2.trans hd₂hi⟩
      exact ⟨hxR, mem_union_frontier_of_isBoundaryVec hbv, hbv⟩
  rcases hstrict with hlt | hlt
  · exact hmk (M.lower r₀) hlt ((M.lower_lt_upper r₀).trans_le hr₀_hi) (Or.inl rfl)
  · exact hmk (M.upper r₀) (hr₀_lo.trans_lt (M.lower_lt_upper r₀)) hlt (Or.inr rfl)

private lemma hasBoundarySlab_of_vms_side_ge {m : ℕ} {b c : ℝ}
    {R : Box (Fin (m + 1))} (hR : ∀ r : Fin (m + 1), b ≤ R.upper r - R.lower r)
    {P : Finset (Box (Fin (m + 1)))} {d₁ d₂ : ℝ} {M : Box (Fin m)}
    (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M) {j₀ r₀ : Fin m} (hne : r₀ ≠ j₀)
    (hj₀ : c ≤ M.upper j₀ - M.lower j₀) (hr₀_small : M.upper r₀ - M.lower r₀ < b) :
    HasBoundarySlab R P c := by
  obtain ⟨hd₁lo, hd₁lt, hd₂hi, hMsubR, _⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂ M ▸ hVms
  have hMbd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)
  have hr₀_lo : R.lower r₀.castSucc ≤ M.lower r₀ := by simpa [box_face_last_lower] using hMbd.1 r₀
  have hr₀_hi : M.upper r₀ ≤ R.upper r₀.castSucc := by simpa [box_face_last_upper] using hMbd.2 r₀
  have hstrict : R.lower r₀.castSucc < M.lower r₀ ∨ M.upper r₀ < R.upper r₀.castSucc := by
    by_contra hnot; push Not at hnot
    linarith [hR r₀.castSucc, hr₀_small]
  have hmk : ∀ c₀ : ℝ, R.lower r₀.castSucc < c₀ → c₀ < R.upper r₀.castSucc →
      (c₀ = M.lower r₀ ∨ c₀ = M.upper r₀) → HasBoundarySlab R P c := by
    intro c₀ hlo hhi hside
    refine ⟨r₀.castSucc, j₀.castSucc, c₀, Fin.snoc M.lower d₁, Fin.snoc M.upper d₂,
      fun h ↦ hne (Fin.castSucc_inj.mp h), hlo, hhi, ?_, by simpa using hj₀, fun x hxc hxother ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun r ↦ ?_)
      · simpa using ⟨hd₁lo, hd₁lt, hd₂hi⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨by simpa [box_face_last_lower] using hMbd.1 r, M.lower_lt_upper r,
          by simpa [box_face_last_upper] using hMbd.2 r⟩
    · let y : Fin m → ℝ := fun r ↦ x r.castSucc
      have hyM : y ∈ Box.Icc M := mem_boxIcc_iff.mpr fun r ↦ by
        by_cases hr : r = r₀
        · subst r; dsimp [y]; rw [hxc]
          rcases hside with rfl | rfl
          · exact ⟨le_rfl, (M.lower_lt_upper r₀).le⟩
          · exact ⟨(M.lower_lt_upper r₀).le, le_rfl⟩
        · simpa [y] using hxother r.castSucc (fun h ↦ hr (Fin.castSucc_inj.mp h))
      have hz : x (Fin.last m) ∈ Set.Icc d₁ d₂ := by
        simpa using hxother (Fin.last m) (Fin.castSucc_lt_last r₀).ne'
      have hxeq : x = Fin.snoc y (x (Fin.last m)) := by
        ext r; refine Fin.lastCases (by simp) (fun r' ↦ by simp [y]) r
      have hbv : IsBoundaryVec (P : Set (Box (Fin (m + 1)))) x r₀.castSucc := by
        rw [hxeq]
        exact isBoundaryVec_of_isVirtualMaximalSurfaceN_face hVms hyM
          (by simpa [y, hxc] using hside) hz
      have hxR : x ∈ Box.Icc R := by
        rw [hxeq]
        exact snoc_mem_boxIcc_iff_last.mpr ⟨hMsubR hyM, hd₁lo.trans hz.1, hz.2.trans hd₂hi⟩
      exact ⟨hxR, mem_union_frontier_of_isBoundaryVec hbv, hbv⟩
  rcases hstrict with hlt | hlt
  · exact hmk (M.lower r₀) hlt ((M.lower_lt_upper r₀).trans_le hr₀_hi) (Or.inl rfl)
  · exact hmk (M.upper r₀) (hr₀_lo.trans_lt (M.lower_lt_upper r₀)) hlt (Or.inr rfl)

private lemma sum_sideLen_add_lt_of_ssubset {m : ℕ} {d : ℝ} {D : Set ℝ}
    (hsep : ∀ r₁ ∈ D, ∀ r₂ ∈ D, r₁ ≠ r₂ → d < |r₁ - r₂|)
    {M₁ M₂ : Box (Fin m)} (hssub : Box.Icc M₁ ⊂ Box.Icc M₂)
    (hD₁ : ∀ r : Fin m, M₁.lower r ∈ D ∧ M₁.upper r ∈ D)
    (hD₂ : ∀ r : Fin m, M₂.lower r ∈ D ∧ M₂.upper r ∈ D) :
    (∑ r : Fin m, (M₁.upper r - M₁.lower r)) + d <
      ∑ r : Fin m, (M₂.upper r - M₂.lower r) := by
  have hle := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hssub.1)
  have hdiff : ∀ r : Fin m, M₁.upper r - M₁.lower r ≤ M₂.upper r - M₂.lower r := fun r ↦ by
    linarith [hle.1 r, hle.2 r]
  have hstrict : ∃ r₀ : Fin m, M₁.upper r₀ - M₁.lower r₀ + d < M₂.upper r₀ - M₂.lower r₀ := by
    have hne : M₁ ≠ M₂ := fun h ↦ hssub.2 (by rw [h])
    have hex : ∃ r₀ : Fin m, M₂.lower r₀ < M₁.lower r₀ ∨ M₁.upper r₀ < M₂.upper r₀ := by
      by_contra hnot; push Not at hnot
      apply hne
      have hlo : M₁.lower = M₂.lower := funext fun r ↦ le_antisymm (hnot r).1 (hle.1 r)
      have hup : M₁.upper = M₂.upper := funext fun r ↦ le_antisymm (hle.2 r) (hnot r).2
      exact Box.ext_iff.mpr fun z ↦ by simp only [Box.mem_def, hlo, hup]
    obtain ⟨r₀, hlt | hlt⟩ := hex
    · have hgap := hsep _ (hD₁ r₀).1 _ (hD₂ r₀).1 hlt.ne'
      rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
      exact ⟨r₀, by linarith [hle.2 r₀]⟩
    · have hgap := hsep _ (hD₂ r₀).2 _ (hD₁ r₀).2 hlt.ne'
      rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
      exact ⟨r₀, by linarith [hle.1 r₀]⟩
  obtain ⟨r₀, hr₀⟩ := hstrict
  have hsum_sub : ∑ r ∈ Finset.univ.erase r₀, (M₁.upper r - M₁.lower r) ≤
      ∑ r ∈ Finset.univ.erase r₀, (M₂.upper r - M₂.lower r) :=
    Finset.sum_le_sum fun r _ ↦ hdiff r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  linarith

private lemma exists_boundary_slab_succ {m : ℕ} (hm : 2 ≤ m) {b d : ℝ} (hd : 0 < d) (hdb : d < b)
    {R : Box (Fin (m + 1))} (hR : ∀ r : Fin (m + 1), b ≤ R.upper r - R.lower r)
    {P : Finset (Box (Fin (m + 1)))} (hmin : IsMinimalLocallyRegulated R P)
    (hdisc : HasDiscretenessConst (P : Set (Box (Fin (m + 1)))) d)
    (hbd : (Box.Ioo R ∩ ⋃ Q ∈ P, frontier (Box.Icc Q)).Nonempty) :
    HasBoundarySlab R P (Real.sqrt (b * d) / (m : ℝ)) := by
  by_contra hno
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨_, D, hsep, hmemD⟩ := hasDiscretenessConst_def _ d ▸ hdisc
  let c : ℝ := Real.sqrt (b * d) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb_pos : 0 < b := hd.trans hdb
  have hbd_pos : 0 < b * d := mul_pos hb_pos hd
  have hsqrt_pos : 0 < Real.sqrt (b * d) := Real.sqrt_pos.mpr hbd_pos
  have hc_pos : 0 < c := div_pos hsqrt_pos hm_pos
  have hsqrt_lt_b : Real.sqrt (b * d) < b := by
    rw [Real.sqrt_lt' hb_pos]; nlinarith
  have hcb : c < b := by
    dsimp [c]; rw [div_lt_iff₀ hm_pos]; nlinarith
  have hc_sq : (m : ℝ) * c ^ 2 = b * d / (m : ℝ) := by
    dsimp [c]
    have hsq : Real.sqrt (b * d) ^ 2 = b * d := Real.sq_sqrt hbd_pos.le
    field_simp
    nlinarith
  have hPsmall : ∀ Q ∈ P, ∀ r : Fin (m + 1), Q.upper r - Q.lower r < c := by
    intro Q hQP r; by_contra hge; push Not at hge
    exact hno (hasBoundarySlab_of_box_side_ge (by omega) hcb hR hpart hbd hQP hge)
  -- Initial maximal surface M₀ at level d₀ ∈ (R.lower last, R.lower last + c)
  obtain ⟨Q₀, hQ₀P, hloQ₀⟩ := Set.mem_iUnion₂.mp
    (hpart.isCover.biUnion_Icc.symm ▸ Box.lower_mem_Icc R)
  have hQ₀_lo : Q₀.lower (Fin.last m) = R.lower (Fin.last m) :=
    le_antisymm (mem_boxIcc_iff.mp hloQ₀ (Fin.last m)).1
      ((Box.le_iff_bounds.mp (hpart.isCover.le_of_mem hQ₀P)).1 (Fin.last m))
  let d₀ : ℝ := Q₀.upper (Fin.last m)
  have hd₀_gt : R.lower (Fin.last m) < d₀ := hQ₀_lo ▸ Q₀.lower_lt_upper (Fin.last m)
  have hd₀_gap : d₀ - R.lower (Fin.last m) < c := by
    dsimp [d₀]; rw [← hQ₀_lo]; exact hPsmall Q₀ hQ₀P (Fin.last m)
  have hd₀_lt : d₀ < R.upper (Fin.last m) := by linarith [hR (Fin.last m)]
  have hlev₀ : IsLevelN R P d₀ := (isLevelN_def R P d₀).mpr ⟨hd₀_gt, hd₀_lt, Q₀, hQ₀P, rfl⟩
  obtain ⟨S₀, hS₀surf, _⟩ := exists_isMaximalSurfaceN_of_mem_levelBelowN hlev₀
    (mem_levelBelowN_iff.mpr ⟨hQ₀P, rfl⟩)
  obtain ⟨M₀, hM₀eq⟩ := isBox_of_isMaximalSurfaceN hmin hS₀surf
  have hM₀surf : IsMaximalSurfaceN R P d₀ (Box.Icc M₀) := hM₀eq ▸ hS₀surf
  have hM₀small : ∀ r : Fin m, M₀.upper r - M₀.lower r < c := by
    intro r; by_contra hge; push Not at hge
    exact hno (hasBoundarySlab_of_maximalSurfaceN_side_ge hpart hM₀surf hge)
  obtain ⟨d₁₀, _, _, hVms₀₀⟩ := exists_isVirtualMaximalSurfaceN_of_isMaximalSurfaceN hpart hM₀surf
  obtain ⟨d₁, _, hVms₀, hmax₀⟩ := exists_maximal_vms_upper hVms₀₀
  have hM₀_sum : ((m : ℕ) : ℝ) * d < ∑ r : Fin m, (M₀.upper r - M₀.lower r) := by
    have hD₀ := isMaximalSurfaceN_endpoints_mem hM₀surf hmemD
    have hterm : ∀ r : Fin m, d < M₀.upper r - M₀.lower r := fun r ↦ by
      have hlt := M₀.lower_lt_upper r
      have hgap := hsep _ (hD₀ r).2 _ (hD₀ r).1 hlt.ne'
      rwa [abs_of_pos (sub_pos.mpr hlt)] at hgap
    have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r _ ↦ hterm r)
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  -- Inductive chain of maximally extended virtual maximal surfaces
  have hchain : ∀ k : ℕ, ∃ (dLo dHi : ℝ) (M : Box (Fin m)),
      IsVirtualMaximalSurfaceN R P dLo dHi M ∧
      (∀ d' : ℝ, dHi < d' → ¬ IsVirtualMaximalSurfaceN R P dLo d' M) ∧
      (∀ r : Fin m, M.upper r - M.lower r < c) ∧
      dLo - R.lower (Fin.last m) < ((k + 1 : ℕ) : ℝ) * c ∧
      ((m + k : ℕ) : ℝ) * d < ∑ r : Fin m, (M.upper r - M.lower r) := by
    intro k
    induction k with
    | zero =>
      exact ⟨d₀, d₁, M₀, hVms₀, hmax₀, hM₀small, by simpa using hd₀_gap, by simpa using hM₀_sum⟩
    | succ k ih =>
      obtain ⟨dLo, dHi, M, hVms, hmax, hMsmall, hdLo_bd, hMsum⟩ := ih
      have hMsmall_b : ∀ r : Fin m, M.upper r - M.lower r < b := fun r ↦ (hMsmall r).trans hcb
      have hd_step : dHi - dLo < c := by
        by_contra hge; push Not at hge
        exact hno (hasBoundarySlab_of_vms_height_ge hm hR hVms hge hMsmall_b)
      have hdHi_bd : dHi - R.lower (Fin.last m) < ((k + 2 : ℕ) : ℝ) * c := by
        push_cast at hdLo_bd ⊢; linarith
      have hMsum_lt : ∑ r : Fin m, (M.upper r - M.lower r) < (m : ℝ) * c := by
        have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r _ ↦ hMsmall r)
        simpa [Finset.sum_const, nsmul_eq_mul] using hlt
      have hdHi_lt : dHi < R.upper (Fin.last m) := by
        have hdHi_le := (isVirtualMaximalSurfaceN_def R P dLo dHi M ▸ hVms).2.2.1
        refine lt_of_le_of_ne hdHi_le fun hEq ↦ ?_
        have h1 : b < ((k + 2 : ℕ) : ℝ) * c := by
          have := hR (Fin.last m); linarith
        have h2 : ((k + 2 : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by
          exact_mod_cast (show k + 2 ≤ m + k by omega)
        have h3 : ((m + k : ℕ) : ℝ) * d < (m : ℝ) * c := hMsum.trans hMsum_lt
        have h4 : b * d < (m : ℝ) * c ^ 2 := calc
          b * d < (((k + 2 : ℕ) : ℝ) * c) * d := mul_lt_mul_of_pos_right h1 hd
          _ ≤ (((m + k : ℕ) : ℝ) * c) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hc_pos.le) hd.le
          _ = (((m + k : ℕ) : ℝ) * d) * c := by ring
          _ < ((m : ℝ) * c) * c := mul_lt_mul_of_pos_right h3 hc_pos
          _ = (m : ℝ) * c ^ 2 := by ring
        rw [hc_sq] at h4
        have h5 : b * d / (m : ℝ) < b * d := div_lt_self hbd_pos (by linarith)
        linarith
      have hDM := isVirtualMaximalSurfaceN_endpoints_mem hVms hmemD
      rcases exists_maximalSurface_or_virtualMaximalSurface_of_maximal_vms hmin hVms hdHi_lt hmax
        with ⟨M', ⟨hM'surf, hssub⟩, _⟩ | ⟨d₃, _, M', hVms', hssub, ⟨j₀, hj₀ne, hj₀uniq⟩, _⟩
      · have hM'small : ∀ r : Fin m, M'.upper r - M'.lower r < c := by
          intro r; by_contra hge; push Not at hge
          exact hno (hasBoundarySlab_of_maximalSurfaceN_side_ge hpart hM'surf hge)
        obtain ⟨dHi₀, _, _, hVms'₀⟩ :=
          exists_isVirtualMaximalSurfaceN_of_isMaximalSurfaceN hpart hM'surf
        obtain ⟨dHi', _, hVms', hmax'⟩ := exists_maximal_vms_upper hVms'₀
        have hDM' := isMaximalSurfaceN_endpoints_mem hM'surf hmemD
        have hM'sum : ((m + (k + 1) : ℕ) : ℝ) * d < ∑ r : Fin m, (M'.upper r - M'.lower r) := by
          have hinc := sum_sideLen_add_lt_of_ssubset hsep hssub hDM hDM'
          push_cast at hMsum ⊢; linarith
        exact ⟨dHi, dHi', M', hVms', hmax', hM'small, hdHi_bd, hM'sum⟩
      · have hM'small : ∀ r : Fin m, M'.upper r - M'.lower r < c := by
          intro r; by_contra hge; push Not at hge
          have hr_eq : r = j₀ := hj₀uniq r fun hEq ↦ by
            have hlo : M.lower r = M'.lower r := congr_arg Prod.fst hEq
            have hup : M.upper r = M'.upper r := congr_arg Prod.snd hEq
            linarith [hMsmall r]
          subst hr_eq
          have hex_r : ∃ r₀ : Fin m, r₀ ≠ r := by
            by_cases hr0 : r = ⟨0, by omega⟩
            · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
              rw [hr0] at h
              simp [Fin.ext_iff] at h
            · exact ⟨⟨0, by omega⟩, Ne.symm hr0⟩
          obtain ⟨r₀, hr₀ne⟩ := hex_r
          have hr₀_eq : (M.lower r₀, M.upper r₀) = (M'.lower r₀, M'.upper r₀) := by
            by_contra hne'; exact hr₀ne (hj₀uniq r₀ hne')
          have hr₀_sm : M'.upper r₀ - M'.lower r₀ < b := by
            have h1 : M.lower r₀ = M'.lower r₀ := congr_arg Prod.fst hr₀_eq
            have h2 : M.upper r₀ = M'.upper r₀ := congr_arg Prod.snd hr₀_eq
            linarith [hMsmall_b r₀]
          exact hno (hasBoundarySlab_of_vms_side_ge hR hVms' hr₀ne hge hr₀_sm)
        obtain ⟨dHi', _, hVms'max, hmax'⟩ := exists_maximal_vms_upper hVms'
        have hDM' := isVirtualMaximalSurfaceN_endpoints_mem hVms'max hmemD
        have hM'sum : ((m + (k + 1) : ℕ) : ℝ) * d < ∑ r : Fin m, (M'.upper r - M'.lower r) := by
          have hinc := sum_sideLen_add_lt_of_ssubset hsep hssub hDM hDM'
          push_cast at hMsum ⊢; linarith
        exact ⟨dHi, dHi', M', hVms'max, hmax', hM'small, hdHi_bd, hM'sum⟩
  let K : ℕ := Nat.ceil ((m : ℝ) * c / d)
  obtain ⟨_, _, M, _, _, hMsmall, _, hMsum⟩ := hchain K
  have hMsum_lt : ∑ r : Fin m, (M.upper r - M.lower r) < (m : ℝ) * c := by
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r _ ↦ hMsmall r)
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hK : (m : ℝ) * c / d ≤ (K : ℝ) := Nat.le_ceil _
  have hKd : (m : ℝ) * c ≤ (K : ℝ) * d := (div_le_iff₀ hd).mp hK
  have hmk_le : (K : ℝ) * d ≤ ((m + K : ℕ) : ℝ) * d := by
    push_cast; nlinarith
  linarith

/-- Lemma `\label{lem:segrespects}`: let $n \ge 3$ and $b > d > 0$, let $R$ be an $n$-dimensional
rectangle in $\mathbb{R}^n$ with all side lengths at least $b$, and let $\mathcal{P}$ be a minimal
locally regulated partition of $R$ with discreteness constant $d$ such that
$\mathrm{Int}(R) \cap \partial\mathcal{P} \ne \emptyset$. Then there exist distinct coordinate
directions $i \ne j$ and a line segment $s \subseteq R$ parallel to $e_j$ of length
$\sqrt{bd}/(n - 1)$ contained in $\partial\mathcal{P}$ and in $\partial_{e_i}\mathcal{P}$ (with its
constant $i$-th coordinate strictly inside $(R.\mathrm{lower}_i, R.\mathrm{upper}_i)$). -/
theorem exists_boundary_segment_of_isMinimalLocallyRegulated {n : ℕ} (hn : 3 ≤ n)
    {b d : ℝ} (hd : 0 < d) (hdb : d < b)
    {R : Box (Fin n)} (hR : ∀ r : Fin n, b ≤ R.upper r - R.lower r)
    {P : Finset (Box (Fin n))} (hmin : IsMinimalLocallyRegulated R P)
    (hdisc : HasDiscretenessConst (P : Set (Box (Fin n))) d)
    (hbd : (Box.Ioo R ∩ ⋃ Q ∈ P, frontier (Box.Icc Q)).Nonempty) :
    ∃ (i j : Fin n) (x₀ : Fin n → ℝ) (a : ℝ),
      i ≠ j ∧
      R.lower i < x₀ i ∧ x₀ i < R.upper i ∧
      ∀ t ∈ Set.Icc a (a + Real.sqrt (b * d) / ((n : ℝ) - 1)),
        Function.update x₀ j t ∈ Box.Icc R ∧
        Function.update x₀ j t ∈ (⋃ Q ∈ P, frontier (Box.Icc Q)) ∧
        IsBoundaryVec (P : Set (Box (Fin n))) (Function.update x₀ j t) i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨i, j, c₀, lo, hi, hij, hc₀lo, hc₀hi, hbox, hlen, hslab⟩ :=
    exists_boundary_slab_succ hm hd hdb hR hmin hdisc hbd
  let x₀ : Fin (m + 1) → ℝ := fun r ↦ if r = i then c₀ else (lo r + hi r) / 2
  refine ⟨i, j, x₀, lo j, hij, by simp [x₀, hc₀lo], by simp [x₀, hc₀hi], fun t ht ↦ ?_⟩
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast] at ht
  refine hslab (Function.update x₀ j t) ?_ ?_
  · rw [Function.update_of_ne hij]; simp [x₀]
  · intro r hri
    by_cases hrj : r = j
    · subst hrj
      rw [Function.update_self]
      exact ⟨ht.1, ht.2.trans (by linarith)⟩
    · rw [Function.update_of_ne hrj]
      simp only [x₀, hri, ↓reduceIte]
      have := (hbox r).2.1
      exact ⟨by linarith, by linarith⟩

end SegRespects

/-! ### 3. Diagonal Hyperplanes, Shifted Tilings, and Alternate Forcing Proof -/

section AlternateForcingProof

private lemma exists_cond_initial_with_boundary_dimN {n : ℕ} (hn : 3 ≤ n)
    {P : Set (Set (FreeSpace n))}
    (hP : IsBorelRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P) :
    ∃ (d₀ : ℕ) (p₀ : CohenCond n), 1 ≤ d₀ ∧
      p₀.dom = (GenIntRect.ofLInfBall 0 d₀).toFinset ∧
      Forces p₀ {x : FreeSpace n |
        (∀ i j : Fin n, i ≠ j →
          ∃ a : ℤ, -(d₀ : ℤ) ≤ a ∧ a ≤ (d₀ : ℤ) ∧
            (a • stdBasisVec n j) +ᵥ x ∈ partInteriorDir (stdBasisVec n i) P) ∧
        (∃ u : Fin n → ℤ, (∀ r : Fin n, -(d₀ : ℤ) ≤ u r ∧ u r ≤ (d₀ : ℤ)) ∧
          u +ᵥ x ∈ partBoundaryDir (stdBasisVec n ⟨0, by omega⟩) P)} := by
  classical
  obtain ⟨d₁, p₁, hd₁, hp₁dom, hp₁forces⟩ := exists_cond_initial_dimN hP hnd
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁, Fin.ext_iff] at h
  have hne : stdBasisVec n i₀ ≠ stdBasisVec n i₁ := fun h ↦ by
    have := congr_fun h i₀
    simp only [Combinatorics.Grid.stdBasisVec_self,
      Combinatorics.Grid.stdBasisVec_apply, hi₀₁, ↓reduceIte] at this
    omega
  have hne_neg : stdBasisVec n i₀ ≠ -stdBasisVec n i₁ := fun h ↦ by
    have := congr_fun h i₀
    simp only [Pi.neg_apply, Combinatorics.Grid.stdBasisVec_self,
      Combinatorics.Grid.stdBasisVec_apply, hi₀₁, ↓reduceIte, neg_zero] at this
    omega
  obtain ⟨q_bd, hq_bd⟩ := exists_forces_partBoundaryDirDiff hP hnd
    (stdBasisVec_mem_stdGen i₀) (stdBasisVec_mem_stdGen i₁) hne hne_neg
  have hinf : (Set.univ : Set (Fin n → ℤ)).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (k : ℤ) • stdBasisVec n i₀) (fun k₁ k₂ h ↦ ?_) (fun _ ↦ Set.mem_univ _)
    have := congr_fun h i₀
    simp only [Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_self, mul_one] at this
    exact_mod_cast this
  obtain ⟨g, -, hdisj⟩ := CohenCond.exists_disjoint_translate_of_infinite hinf q_bd p₁
  let r : CohenCond n := p₁.union (q_bd.translate g) hdisj
  let B : ℕ := max d₁ (Combinatorics.Grid.intLInfNorm g)
  obtain ⟨d₀, hBd₀, _, _, p₀, hp₀r, hp₀dom⟩ := r.exists_cube_extension_ge_and_dvd B Nat.one_pos
  have hd₁d₀ : d₁ ≤ d₀ := (le_max_left _ _).trans hBd₀
  have hgd₀ : Combinatorics.Grid.intLInfNorm g ≤ d₀ := (le_max_right _ _).trans hBd₀
  have hp₀p₁ : p₀.Extends p₁ := hp₀r.trans (CohenCond.extends_left p₁ (q_bd.translate g) hdisj)
  have hp₀q : p₀.Extends (q_bd.translate g) :=
    hp₀r.trans (CohenCond.extends_right p₁ (q_bd.translate g) hdisj)
  have hf1 : Forces p₀ {x : FreeSpace n |
      ∀ i j : Fin n, i ≠ j →
        ∃ a : ℤ, -(d₀ : ℤ) ≤ a ∧ a ≤ (d₀ : ℤ) ∧
          (a • stdBasisVec n j) +ᵥ x ∈ partInteriorDir (stdBasisVec n i) P} := by
    refine (hp₁forces.mono_cond hp₀p₁).mono_set fun x hx i j hij ↦ ?_
    obtain ⟨a, hamem, _, A, hAP, hax, haxei⟩ := hx i j hij
    rw [hp₁dom, GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.intLInfNorm_le_iff] at hamem
    have haj := hamem j
    simp only [Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_self, mul_one] at haj
    refine ⟨a, by omega, by omega, mem_partInteriorDir_iff.mpr ⟨A, hAP, hax, ?_⟩⟩
    rwa [← add_vadd, add_comm]
  have hf2 : Forces p₀ {x : FreeSpace n |
      ∃ u : Fin n → ℤ, (∀ r : Fin n, -(d₀ : ℤ) ≤ u r ∧ u r ≤ (d₀ : ℤ)) ∧
        u +ᵥ x ∈ partBoundaryDir (stdBasisVec n i₀) P} := by
    have hact := (isBorelRegulatedPartition_def n P ▸ hP).1
    refine ((hq_bd.translate g).mono_cond hp₀q).mono_set fun x hx ↦ ?_
    have hgb : g +ᵥ x ∈ partBoundaryDir (stdBasisVec n i₀) P := by
      have h1 : g +ᵥ x ∈ partBoundaryDirDiff (stdBasisVec n i₀) (stdBasisVec n i₁) P := by
        rwa [Descriptive.vadd_addFreePart_eq_freeShift]
      have hdisj := (isActionRegulatedPartition_def n P ▸ hact).2.1
      rw [partBoundaryDirDiff_eq_inter hdisj] at h1
      exact h1.1
    refine ⟨g, fun r ↦ ?_, hgb⟩
    have hr := (Combinatorics.Grid.intLInfNorm_le_iff.mp hgd₀) r
    omega
  exact ⟨d₀, p₀, hd₁.trans hd₁d₀, hp₀dom, (hf1.inter hf2).mono_set fun x ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Canonical enumeration of residue tuples on the $n - 1$ coordinates other than `k`
modulo `s₀`. -/
private noncomputable def residueTupleEquiv {n s₀ : ℕ} (k : Fin n) :
    ({r : Fin n // r ≠ k} → Fin s₀) ≃ Fin (s₀ ^ (n - 1)) :=
  Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hcard : Fintype.card {r : Fin n // r ≠ k} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hcard]

/-- Center predicate for the periodic shifted tiling $T_k$ with block side `s₀`:
$c_k$ is a multiple of $s_0$, and for $r \ne k$, $c_r \bmod s_0$ is the $r$-th entry of the
residue tuple indexed by $\lfloor c_k / s_0 \rfloor \bmod s_0^{n-1}$. -/
private def IsGridCenter {n : ℕ} (s₀ : ℕ) (hs₀ : 0 < s₀) (k : Fin n) (c : Fin n → ℤ) : Prop :=
  (s₀ : ℤ) ∣ c k ∧
  ∀ (r : Fin n) (hr : r ≠ k),
    let idx : ℕ := ((c k / (s₀ : ℤ)) % (s₀ ^ (n - 1) : ℤ)).toNat
    let hidx : idx < s₀ ^ (n - 1) := by
      have hpos : (0 : ℤ) < (s₀ ^ (n - 1) : ℤ) := by positivity
      have h1 := Int.emod_nonneg (c k / (s₀ : ℤ)) hpos.ne'
      have h2 := Int.emod_lt_of_pos (c k / (s₀ : ℤ)) hpos
      exact_mod_cast (show (idx : ℤ) < (s₀ ^ (n - 1) : ℤ) by omega)
    c r % (s₀ : ℤ) = (((residueTupleEquiv k).symm ⟨idx, hidx⟩ ⟨r, hr⟩).val : ℤ)

private lemma intLInfDist_ge_of_isGridCenter {n s₀ : ℕ} (hs₀ : 0 < s₀) {k : Fin n}
    {c₁ c₂ : Fin n → ℤ} (h₁ : IsGridCenter s₀ hs₀ k c₁) (h₂ : IsGridCenter s₀ hs₀ k c₂)
    (hne : c₁ ≠ c₂) :
    s₀ ≤ Combinatorics.Grid.intLInfDist c₁ c₂ := by
  by_cases hck : c₁ k = c₂ k
  · have hex : ∃ r : Fin n, r ≠ k ∧ c₁ r ≠ c₂ r := by
      by_contra hnot; push Not at hnot
      apply hne; ext r
      by_cases hr : r = k
      · exact hr ▸ hck
      · exact hnot r hr
    obtain ⟨r, hr, hcr⟩ := hex
    have hmod : c₁ r % (s₀ : ℤ) = c₂ r % (s₀ : ℤ) := by
      rw [h₁.2 r hr, h₂.2 r hr]; simp only [hck]
    have hdvd : (s₀ : ℤ) ∣ (c₁ r - c₂ r) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    have hnat : s₀ ≤ (c₁ r - c₂ r).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hcr)) (Int.ofNat_dvd_left.mp hdvd)
    have hcoord : (c₁ r - c₂ r).natAbs ≤ Combinatorics.Grid.intLInfDist c₁ c₂ := by
      rw [Combinatorics.Grid.intLInfDist_def]
      exact Combinatorics.Grid.natAbs_le_intLInfNorm (c₁ - c₂) r
    exact hnat.trans hcoord
  · have hdvd : (s₀ : ℤ) ∣ (c₁ k - c₂ k) := dvd_sub h₁.1 h₂.1
    have hnat : s₀ ≤ (c₁ k - c₂ k).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hck)) (Int.ofNat_dvd_left.mp hdvd)
    have hcoord : (c₁ k - c₂ k).natAbs ≤ Combinatorics.Grid.intLInfDist c₁ c₂ := by
      rw [Combinatorics.Grid.intLInfDist_def]
      exact Combinatorics.Grid.natAbs_le_intLInfNorm (c₁ - c₂) k
    exact hnat.trans hcoord

private lemma exists_shift_isGridCenter {n s₀ : ℕ} (hn : 1 ≤ n) (hs₀ : 0 < s₀) (k : Fin n)
    (z : Fin n → ℤ) :
    ∃ a : ℕ, a < s₀ ^ n ∧ IsGridCenter s₀ hs₀ k (z + (a : ℤ) • stdBasisVec n k) := by
  let N : ℕ := s₀ ^ (n - 1)
  have hN_pos : 0 < N := pow_pos hs₀ (n - 1)
  have hpow : s₀ * N = s₀ ^ n := by
    dsimp [N]
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  let tup : {r : Fin n // r ≠ k} → Fin s₀ := fun r ↦
    ⟨(z r.1 % (s₀ : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (z r.1) (Nat.cast_ne_zero.mpr hs₀.ne')
      have h2 := Int.emod_lt_of_pos (z r.1) (Nat.cast_pos.mpr hs₀)
      omega⟩
  let ℓ : Fin N := residueTupleEquiv k tup
  let M : ℤ := (s₀ : ℤ) * (N : ℤ)
  have hM_pos : 0 < M := by positivity
  let aZ : ℤ := ((ℓ.val : ℤ) * (s₀ : ℤ) - z k) % M
  have haZ_nonneg : 0 ≤ aZ := Int.emod_nonneg _ hM_pos.ne'
  have haZ_lt : aZ < M := Int.emod_lt_of_pos _ hM_pos
  let a : ℕ := aZ.toNat
  have ha_eq : (a : ℤ) = aZ := Int.toNat_of_nonneg haZ_nonneg
  have ha_lt : a < s₀ ^ n := by
    rw [← hpow]
    have : (a : ℤ) < (s₀ : ℤ) * (N : ℤ) := ha_eq ▸ haZ_lt
    exact_mod_cast this
  refine ⟨a, ha_lt, ?_⟩
  let c : Fin n → ℤ := z + (a : ℤ) • stdBasisVec n k
  have hck_mod : c k % M = (ℓ.val : ℤ) * (s₀ : ℤ) := by
    have hck_val : c k = z k + aZ := by
      simp [c, Combinatorics.Grid.stdBasisVec_self, ha_eq]
    rw [hck_val]
    have h1 : (z k + ((ℓ.val : ℤ) * (s₀ : ℤ) - z k) % M) % M =
        ((ℓ.val : ℤ) * (s₀ : ℤ)) % M := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; ring_nf
    rw [h1, Int.emod_eq_of_lt (by positivity)]
    have hℓ_lt : (ℓ.val : ℤ) < (N : ℤ) := Nat.cast_lt.mpr ℓ.isLt
    have hs₀_posZ : (0 : ℤ) < (s₀ : ℤ) := Nat.cast_pos.mpr hs₀
    dsimp [M]; nlinarith
  have hck_eq : c k = (c k / M * (N : ℤ) + (ℓ.val : ℤ)) * (s₀ : ℤ) := by
    have hdiv := Int.ediv_mul_add_emod (c k) M
    rw [hck_mod] at hdiv
    calc c k = c k / M * M + (ℓ.val : ℤ) * (s₀ : ℤ) := hdiv.symm
      _ = (c k / M * (N : ℤ) + (ℓ.val : ℤ)) * (s₀ : ℤ) := by dsimp [M]; ring
  have hck_dvd : (s₀ : ℤ) ∣ c k := ⟨c k / M * (N : ℤ) + (ℓ.val : ℤ), hck_eq.trans (mul_comm _ _)⟩
  have hck_div : c k / (s₀ : ℤ) = c k / M * (N : ℤ) + (ℓ.val : ℤ) := by
    conv_lhs => rw [hck_eq, Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr hs₀.ne')]
  have hck_idx : (c k / (s₀ : ℤ)) % (N : ℤ) = (ℓ.val : ℤ) := by
    rw [hck_div, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by positivity)
      (Nat.cast_lt.mpr ℓ.isLt)]
  change IsGridCenter s₀ hs₀ k c
  refine ⟨hck_dvd, fun r hr ↦ ?_⟩
  have hcr : c r = z r := by
    simp [c, Combinatorics.Grid.stdBasisVec_apply, hr]
  rw [hcr]
  have hidx_eq : ((c k / (s₀ : ℤ)) % (s₀ ^ (n - 1) : ℤ)).toNat = ℓ.val := by
    have : (s₀ ^ (n - 1) : ℤ) = (N : ℤ) := by simp [N]
    rw [this, hck_idx]; exact Int.toNat_natCast ℓ.val
  have hfin : (⟨((c k / (s₀ : ℤ)) % (s₀ ^ (n - 1) : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (s₀ ^ (n - 1) : ℤ) := by positivity
      have h1 := Int.emod_nonneg (c k / (s₀ : ℤ)) hpos.ne'
      have h2 := Int.emod_lt_of_pos (c k / (s₀ : ℤ)) hpos
      exact_mod_cast (show (((c k / (s₀ : ℤ)) % (s₀ ^ (n - 1) : ℤ)).toNat : ℤ) <
        (s₀ ^ (n - 1) : ℤ) by omega)⟩ : Fin (s₀ ^ (n - 1))) = ℓ :=
    Fin.ext hidx_eq
  dsimp only
  rw [hfin, Equiv.symm_apply_apply]
  dsimp [tup]
  have h1 := Int.emod_nonneg (z r) (Nat.cast_ne_zero.mpr hs₀.ne')
  omega

private lemma exists_mem_Ioo_not_halfInt {u v : ℝ} (huv : u < v) :
    ∃ x : ℝ, u < x ∧ x < v ∧ ∀ k : ℤ, x ≠ (k : ℝ) - 1 / 2 := by
  let w : ℝ := min v (u + 1)
  have huw : u < w := lt_min huv (by linarith)
  have hwv : w ≤ v := min_le_left _ _
  have hwu : w ≤ u + 1 := min_le_right _ _
  let m₁ : ℝ := (2 * u + w) / 3
  let m₂ : ℝ := (u + 2 * w) / 3
  have hm₁ : u < m₁ ∧ m₁ < v := by dsimp [m₁]; exact ⟨by linarith, by linarith⟩
  have hm₂ : u < m₂ ∧ m₂ < v := by dsimp [m₂]; exact ⟨by linarith, by linarith⟩
  by_cases h1 : ∀ k : ℤ, m₁ ≠ (k : ℝ) - 1 / 2
  · exact ⟨m₁, hm₁.1, hm₁.2, h1⟩
  · push Not at h1
    obtain ⟨k₁, hk₁⟩ := h1
    refine ⟨m₂, hm₂.1, hm₂.2, fun k₂ hk₂ ↦ ?_⟩
    have hdiff : (k₂ : ℝ) - (k₁ : ℝ) = (w - u) / 3 := by dsimp [m₁, m₂] at hk₁ hk₂; linarith
    have hpos : (0 : ℝ) < (k₂ : ℝ) - (k₁ : ℝ) := by rw [hdiff]; linarith
    have hlt1 : (k₂ : ℝ) - (k₁ : ℝ) < 1 := by rw [hdiff]; linarith
    have h1Z : (0 : ℤ) < k₂ - k₁ := by exact_mod_cast hpos
    have h2Z : k₂ - k₁ < (1 : ℤ) := by exact_mod_cast hlt1
    omega

private lemma coordSum_sub_abs_le {n d₀ : ℕ} {w c : Fin n → ℤ}
    (hw : Combinatorics.Grid.intLInfDist w c ≤ d₀) :
    |(∑ r : Fin n, w r) - (∑ r : Fin n, c r)| ≤ (n : ℤ) * (d₀ : ℤ) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ r : Fin n, (w r - c r)|
      ≤ ∑ r : Fin n, |w r - c r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin n, (d₀ : ℤ) := Finset.sum_le_sum fun r _ ↦ by
        have h := Combinatorics.Grid.intLInfNorm_le_iff.mp
          (Combinatorics.Grid.intLInfDist_def w c ▸ hw) r
        simp only [Pi.sub_apply] at h
        exact Int.natCast_natAbs (w r - c r) ▸ Int.ofNat_le.mpr h
    _ = (n : ℤ) * (d₀ : ℤ) := by simp [Finset.sum_const]

private lemma restrictCube_hasDiscretenessConst {n : ℕ} (PZ : Set (GenIntRect n))
    (QZ : GenIntRect n) {PR : Finset (Box (Fin n))}
    (hPR_coe : (PR : Set (Box (Fin n))) = restrictSet (inducedRealPartition PZ) (intRectCube QZ)) :
    HasDiscretenessConst (PR : Set (Box (Fin n))) (1 / 2) := by
  rw [hasDiscretenessConst_def]
  refine ⟨by norm_num, {r : ℝ | ∃ k : ℤ, r = (k : ℝ) - 1 / 2}, ?_, ?_⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
    have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hk)
      exact_mod_cast this
    have hdiff : ((k₁ : ℝ) - 1 / 2) - ((k₂ : ℝ) - 1 / 2) = (k₁ : ℝ) - (k₂ : ℝ) := by ring
    rw [hdiff]; linarith
  · intro B hB r
    obtain ⟨Q, hQim, hIcc⟩ := mem_restrictSet_iff.mp (hPR_coe ▸ hB)
    rcases inducedRealPartition_def PZ ▸ hQim with ⟨A, -, rfl⟩
    let R := intRectCube QZ
    have hlo : B.lower r = max ((A.lower r : ℝ) - 1 / 2) ((QZ.lower r : ℝ) - 1 / 2) := by
      apply le_antisymm
      · let pt : Fin n → ℝ := fun k ↦ max ((intRectCube A).lower k) (R.lower k)
        have hm : B.upper ∈ Box.Icc (intRectCube A) ∩ Box.Icc R := hIcc ▸ Box.upper_mem_Icc B
        have hpt : pt ∈ Box.Icc B := by
          rw [hIcc]; refine ⟨mem_boxIcc_iff.mpr fun k ↦ ?_, mem_boxIcc_iff.mpr fun k ↦ ?_⟩
          · exact ⟨le_max_left _ _, max_le ((intRectCube A).lower_lt_upper k).le
              ((mem_boxIcc_iff.mp hm.2 k).1.trans (mem_boxIcc_iff.mp hm.1 k).2)⟩
          · exact ⟨le_max_right _ _, max_le
              ((mem_boxIcc_iff.mp hm.1 k).1.trans (mem_boxIcc_iff.mp hm.2 k).2)
              (R.lower_lt_upper k).le⟩
        simpa only [pt, R, intRectCube_lower] using (mem_boxIcc_iff.mp hpt r).1
      · have hm : B.lower ∈ Box.Icc (intRectCube A) ∩ Box.Icc R := hIcc ▸ Box.lower_mem_Icc B
        have hle := max_le (mem_boxIcc_iff.mp hm.1 r).1 (mem_boxIcc_iff.mp hm.2 r).1
        simpa only [R, intRectCube_lower] using hle
    have hup : B.upper r = min ((A.upper r : ℝ) + 1 / 2) ((QZ.upper r : ℝ) + 1 / 2) := by
      apply le_antisymm
      · have hm : B.upper ∈ Box.Icc (intRectCube A) ∩ Box.Icc R := hIcc ▸ Box.upper_mem_Icc B
        have hle := le_min (mem_boxIcc_iff.mp hm.1 r).2 (mem_boxIcc_iff.mp hm.2 r).2
        simpa only [R, intRectCube_upper] using hle
      · let pt : Fin n → ℝ := fun k ↦ min ((intRectCube A).upper k) (R.upper k)
        have hm : B.lower ∈ Box.Icc (intRectCube A) ∩ Box.Icc R := hIcc ▸ Box.lower_mem_Icc B
        have hpt : pt ∈ Box.Icc B := by
          rw [hIcc]; refine ⟨mem_boxIcc_iff.mpr fun k ↦ ?_, mem_boxIcc_iff.mpr fun k ↦ ?_⟩
          · exact ⟨le_min ((intRectCube A).lower_lt_upper k).le
              ((mem_boxIcc_iff.mp hm.1 k).1.trans (mem_boxIcc_iff.mp hm.2 k).2), min_le_left _ _⟩
          · exact ⟨le_min ((mem_boxIcc_iff.mp hm.2 k).1.trans (mem_boxIcc_iff.mp hm.1 k).2)
              (R.lower_lt_upper k).le, min_le_right _ _⟩
        simpa only [pt, R, intRectCube_upper] using (mem_boxIcc_iff.mp hpt r).2
    constructor
    · rcases max_choice ((A.lower r : ℝ) - 1 / 2) ((QZ.lower r : ℝ) - 1 / 2) with h | h <;>
        rw [hlo, h]
      · exact ⟨A.lower r, rfl⟩
      · exact ⟨QZ.lower r, rfl⟩
    · rcases min_choice ((A.upper r : ℝ) + 1 / 2) ((QZ.upper r : ℝ) + 1 / 2) with h | h <;>
        rw [hup, h]
      · exact ⟨A.upper r + 1, by push_cast; ring⟩
      · exact ⟨QZ.upper r + 1, by push_cast; ring⟩

private lemma exists_slabCenter_on_seg {n d₀ s₀ Mstep K b : ℕ} (hn : 3 ≤ n) (hs₀_pos : 0 < s₀)
    (hMstep_pos : 0 < Mstep) (hK : K = n * Mstep + s₀ ^ n + 2 * d₀ + 4)
    (hb_ge2 : 2 * ((n - 1) * K) ^ 2 ≤ b) (j : Fin n) {lo hi : ℝ}
    (hlen : Real.sqrt ((b : ℝ) * (1 / 2)) / ((n : ℝ) - 1) ≤ hi - lo)
    {u₀ : Fin n → ℤ} (hu₀_in : ∀ r : Fin n, 0 ≤ u₀ r ∧ u₀ r ≤ (b : ℤ))
    (hseg_bd : ∀ z : ℤ, lo ≤ (z : ℝ) → (z : ℝ) ≤ hi → 0 ≤ z ∧ z ≤ (b : ℤ)) :
    ∃ (z₁ : ℤ) (a : ℕ) (t : ℕ),
      a < s₀ ^ n ∧
      lo ≤ (((z₁ + (a : ℤ) - (d₀ : ℤ) : ℤ)) : ℝ) ∧
      (((z₁ + (a : ℤ) + (d₀ : ℤ) : ℤ)) : ℝ) ≤ hi ∧
      (∀ r : Fin n, 0 ≤ Function.update u₀ j (z₁ + (a : ℤ)) r ∧
        Function.update u₀ j (z₁ + (a : ℤ)) r ≤ (b : ℤ)) ∧
      t ≤ n * b ∧
      IsGridCenter s₀ hs₀_pos ⟨t % n, Nat.mod_lt t (by omega)⟩
        (Function.update u₀ j (z₁ + (a : ℤ))) ∧
      (t : ℤ) * (Mstep : ℤ) ≤ ∑ r : Fin n, Function.update u₀ j (z₁ + (a : ℤ)) r ∧
      ∑ r : Fin n, Function.update u₀ j (z₁ + (a : ℤ)) r <
        (t : ℤ) * (Mstep : ℤ) + (s₀ ^ n : ℤ) := by
  have hL_ge : (K : ℝ) ≤ hi - lo := by
    have hsq : ((((n - 1) * K : ℕ) : ℝ)) ^ 2 ≤ (b : ℝ) * (1 / 2) := by
      have h2b : (2 : ℝ) * (((n - 1) * K : ℕ) : ℝ) ^ 2 ≤ (b : ℝ) := by
        have hnat : ((2 * ((n - 1) * K) ^ 2 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb_ge2
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
      linarith
    have hsqrt : (((n - 1) * K : ℕ) : ℝ) ≤ Real.sqrt ((b : ℝ) * (1 / 2)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (((n - 1) * K : ℕ) : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hdiv : (K : ℝ) ≤ Real.sqrt ((b : ℝ) * (1 / 2)) / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hn1_pos]
      have : (((n - 1) * K : ℕ) : ℝ) = ((n : ℝ) - 1) * (K : ℝ) := by
        rw [Nat.cast_mul, hn1]
      linarith
    exact hdiv.trans hlen
  let zlo : ℤ := ⌈lo⌉
  let zhi : ℤ := ⌊hi⌋
  have hzlo_ge : lo ≤ (zlo : ℝ) := Int.le_ceil _
  have hzlo_lt : (zlo : ℝ) < lo + 1 := Int.ceil_lt_add_one _
  have hzhi_le : (zhi : ℝ) ≤ hi := Int.floor_le _
  have hzhi_gt : hi - 1 < (zhi : ℝ) := by linarith [Int.lt_floor_add_one hi]
  have hspan : (n : ℤ) * (Mstep : ℤ) + (s₀ ^ n : ℤ) + 2 * (d₀ : ℤ) + 1 ≤ zhi - zlo := by
    have hR : ((K : ℝ) - 2) < (zhi : ℝ) - (zlo : ℝ) := by linarith
    have hZ : (K : ℤ) - 2 < zhi - zlo := by exact_mod_cast hR
    have hKdef : (K : ℤ) = (n : ℤ) * (Mstep : ℤ) + (s₀ ^ n : ℤ) + 2 * (d₀ : ℤ) + 4 := by
      rw [hK]; push_cast; ring
    omega
  let base : ℤ := ∑ r ∈ Finset.univ.erase j, u₀ r
  let zStart : ℤ := zlo + (d₀ : ℤ)
  let modN : ℤ := (n : ℤ) * (Mstep : ℤ)
  have hmodN_pos : 0 < modN := by positivity
  let shift : ℤ := ((j.val : ℤ) * (Mstep : ℤ) - (base + zStart)) % modN
  have hshift_nonneg : 0 ≤ shift := Int.emod_nonneg _ hmodN_pos.ne'
  have hshift_lt : shift < modN := Int.emod_lt_of_pos _ hmodN_pos
  let z₁ : ℤ := zStart + shift
  have hz₁_lo : zlo + (d₀ : ℤ) ≤ z₁ := by dsimp [z₁, zStart]; omega
  have hz₁_hi : z₁ ≤ zhi - (s₀ ^ n : ℤ) - (d₀ : ℤ) := by
    dsimp [z₁, zStart, modN] at hshift_lt ⊢; omega
  have hsum_u : ∀ z : ℤ, ∑ r : Fin n, Function.update u₀ j z r = base + z := fun z ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hrest : ∑ r ∈ Finset.univ.erase j, Function.update u₀ j z r = base :=
      Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
    rw [hrest, add_comm]
  have hz₁_mod : (base + z₁) % modN = (j.val : ℤ) * (Mstep : ℤ) := by
    have h1 : base + z₁ = (base + zStart) + ((j.val : ℤ) * (Mstep : ℤ) - (base + zStart)) % modN :=
      by dsimp [z₁, shift]; ring
    rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have h2 : base + zStart + ((j.val : ℤ) * (Mstep : ℤ) - (base + zStart)) =
        (j.val : ℤ) * (Mstep : ℤ) := by ring
    rw [h2, Int.emod_eq_of_lt (by positivity)]
    have hjlt : (j.val : ℤ) < (n : ℤ) := Nat.cast_lt.mpr j.isLt
    dsimp [modN]; nlinarith
  have hs₀n_nonneg : (0 : ℤ) ≤ (s₀ ^ n : ℤ) := by positivity
  have hz₁_in : lo ≤ (z₁ : ℝ) ∧ (z₁ : ℝ) ≤ hi :=
    ⟨hzlo_ge.trans (Int.cast_le.mpr (by omega)), (Int.cast_le.mpr (by omega)).trans hzhi_le⟩
  have hz₁_bd : 0 ≤ z₁ ∧ z₁ ≤ (b : ℤ) := hseg_bd z₁ hz₁_in.1 hz₁_in.2
  have hsum_nonneg : 0 ≤ base + z₁ := by
    rw [← hsum_u z₁]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp [hz₁_bd.1]
    · rw [Function.update_of_ne hrj]; exact (hu₀_in r).1
  have hsum_le : base + z₁ ≤ (n : ℤ) * (b : ℤ) := by
    rw [← hsum_u z₁]
    calc ∑ r : Fin n, Function.update u₀ j z₁ r
        ≤ ∑ _r : Fin n, (b : ℤ) := Finset.sum_le_sum fun r _ ↦ by
          by_cases hrj : r = j
          · subst hrj; simp [hz₁_bd.2]
          · rw [Function.update_of_ne hrj]; exact (hu₀_in r).2
      _ = (n : ℤ) * (b : ℤ) := by simp [Finset.sum_const]
  let qN : ℤ := (base + z₁) / modN
  have hqN_nonneg : 0 ≤ qN := Int.ediv_nonneg hsum_nonneg hmodN_pos.le
  have hsum_eq : base + z₁ = (qN * (n : ℤ) + (j.val : ℤ)) * (Mstep : ℤ) := by
    have hdiv := Int.ediv_mul_add_emod (base + z₁) modN
    rw [hz₁_mod] at hdiv
    calc base + z₁ = (base + z₁) / modN * modN + (j.val : ℤ) * (Mstep : ℤ) := hdiv.symm
      _ = (qN * (n : ℤ) + (j.val : ℤ)) * (Mstep : ℤ) := by dsimp [qN, modN]; ring
  let t : ℕ := (qN * (n : ℤ) + (j.val : ℤ)).toNat
  have ht_eq : (t : ℤ) = qN * (n : ℤ) + (j.val : ℤ) := Int.toNat_of_nonneg (by positivity)
  have ht_sum : base + z₁ = (t : ℤ) * (Mstep : ℤ) := by rw [ht_eq, hsum_eq]
  have ht_mod : t % n = j.val := by
    have h1 : (t : ℤ) % (n : ℤ) = (j.val : ℤ) := by
      rw [ht_eq, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by positivity)
        (Nat.cast_lt.mpr j.isLt)]
    exact_mod_cast h1
  have ht_le : t ≤ n * b := by
    have h1 : (t : ℤ) ≤ (t : ℤ) * (Mstep : ℤ) := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hMstep_pos)
    have h2 : (t : ℤ) ≤ (n : ℤ) * (b : ℤ) := by linarith
    exact_mod_cast h2
  obtain ⟨a, ha_lt, hGc⟩ := exists_shift_isGridCenter (by omega) hs₀_pos j (Function.update u₀ j z₁)
  have hupd_eq : Function.update u₀ j z₁ + (a : ℤ) • stdBasisVec n j =
      Function.update u₀ j (z₁ + (a : ℤ)) := by
    ext r; by_cases hrj : r = j
    · subst hrj; simp [Combinatorics.Grid.stdBasisVec_self]
    · simp [hrj, Combinatorics.Grid.stdBasisVec_apply]
  rw [hupd_eq] at hGc
  have haZ : (a : ℤ) < (s₀ ^ n : ℤ) := by exact_mod_cast ha_lt
  have hc_lo_m : lo ≤ (((z₁ + (a : ℤ) - (d₀ : ℤ) : ℤ)) : ℝ) :=
    hzlo_ge.trans (Int.cast_le.mpr (by omega))
  have hc_hi_p : (((z₁ + (a : ℤ) + (d₀ : ℤ) : ℤ)) : ℝ) ≤ hi :=
    (Int.cast_le.mpr (by omega)).trans hzhi_le
  have hc_in_seg : lo ≤ (((z₁ + (a : ℤ) : ℤ)) : ℝ) ∧ (((z₁ + (a : ℤ) : ℤ)) : ℝ) ≤ hi :=
    ⟨hzlo_ge.trans (Int.cast_le.mpr (by omega)), (Int.cast_le.mpr (by omega)).trans hzhi_le⟩
  have hc_zbd : 0 ≤ z₁ + (a : ℤ) ∧ z₁ + (a : ℤ) ≤ (b : ℤ) :=
    hseg_bd (z₁ + (a : ℤ)) hc_in_seg.1 hc_in_seg.2
  refine ⟨z₁, a, t, ha_lt, hc_lo_m, hc_hi_p, fun r ↦ ?_, ht_le, ?_, ?_, ?_⟩
  · by_cases hrj : r = j
    · subst hrj; simp [hc_zbd.1, hc_zbd.2]
    · rw [Function.update_of_ne hrj]; exact hu₀_in r
  · have hj_eq : (⟨t % n, Nat.mod_lt t (by omega)⟩ : Fin n) = j := Fin.ext ht_mod
    rwa [hj_eq]
  · rw [hsum_u, show base + (z₁ + (a : ℤ)) = (base + z₁) + (a : ℤ) by ring, ht_sum]
    exact le_add_of_nonneg_right (Int.cast_nonneg (Int.natCast_nonneg a))
  · rw [hsum_u, show base + (z₁ + (a : ℤ)) = (base + z₁) + (a : ℤ) by ring, ht_sum]
    omega

/-- Alternate higher-dimensional Cohen-forcing proof of Theorem `\label{thm:hrp}` (Section 9):
for every $n \ge 3$, the Bernoulli free part $F(2^{\mathbb{Z}^n})$ admits no Borel nondegenerate
minimal regulated partition. Proved using the diagonal hyperplanes $H_m : \sum_r x_r = m$
spaced by $2 C d_0$, shifted periodic tilings of copies of $p_0$, and
Lemma `\label{lem:segrespects}`. -/
theorem no_borel_nondegenerate_minimal_regulated_freeSpace_via_segrespects {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ P : Set (Set (FreeSpace n)),
      IsBorelRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsMinimalActionPartition n P := by
  classical
  rintro ⟨P, hBorel, hnd, hmin⟩
  have hact : IsActionRegulatedPartition n P := (isBorelRegulatedPartition_def n P ▸ hBorel).1
  obtain ⟨d₀, p₀, hd₀1, hp₀dom, hp₀forces⟩ :=
    exists_cond_initial_with_boundary_dimN hn hBorel hnd
  let s₀ : ℕ := 2 * d₀ + 1
  have hs₀_pos : 0 < s₀ := by omega
  let C : ℕ := s₀ ^ n + 2 * n + 2
  let Mstep : ℕ := 2 * C * d₀
  have hMstep_pos : 0 < Mstep := by positivity
  have hMstep_ge : s₀ ^ n + 2 * n * d₀ + 2 ≤ Mstep := by
    have h1 : s₀ ^ n + 2 * n + 2 ≤ (s₀ ^ n + 2 * n + 2) * d₀ :=
      Nat.le_mul_of_pos_right _ hd₀1
    have h2 : 2 * n * d₀ ≤ (s₀ ^ n + 2 * n + 2) * d₀ :=
      Nat.mul_le_mul_right d₀ (by omega)
    dsimp [Mstep, C]; linarith
  have hMstep_nd : n * (d₀ + 1) ≤ Mstep := by
    have h1 : 2 * n * d₀ ≤ C * d₀ := Nat.mul_le_mul_right d₀ (by dsimp [C]; omega)
    dsimp [Mstep]; nlinarith
  let K : ℕ := n * Mstep + s₀ ^ n + 2 * d₀ + 4
  let b : ℕ := max (n * (d₀ + 1) + Mstep + s₀ ^ n + d₀ + 2) (2 * ((n - 1) * K) ^ 2)
  have hb_ge1 : n * (d₀ + 1) + Mstep + s₀ ^ n + d₀ + 2 ≤ b := le_max_left _ _
  have hb_ge2 : 2 * ((n - 1) * K) ^ 2 ≤ b := le_max_right _ _
  have hb_pos : 1 ≤ b := by omega
  let QZ : GenIntRect n := ⟨fun _ ↦ 0, fun _ ↦ (b : ℤ), fun _ ↦ by omega⟩
  -- Centers of shifted copies of p₀ along the diagonal hyperplanes H_{t · Mstep}
  let IsSlabCenter (t : ℕ) (c : Fin n → ℤ) : Prop :=
    t ≤ n * b ∧
    IsGridCenter s₀ hs₀_pos ⟨t % n, Nat.mod_lt t (by omega)⟩ c ∧
    (t : ℤ) * (Mstep : ℤ) ≤ ∑ r : Fin n, c r ∧
    ∑ r : Fin n, c r < (t : ℤ) * (Mstep : ℤ) + (s₀ ^ n : ℤ)
  let allCenters : Finset (Fin n → ℤ) := QZ.toFinset.filter fun c ↦ ∃ t : ℕ, IsSlabCenter t c
  -- Pairwise disjointness of translated p₀-domains over allCenters
  have hpair : (allCenters : Set (Fin n → ℤ)).Pairwise fun c₁ c₂ ↦
      Disjoint (p₀.translate c₁).dom (p₀.translate c₂).dom := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨t₁, _, hG₁, hlo₁, hhi₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
    obtain ⟨t₂, _, hG₂, hlo₂, hhi₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
    by_cases ht : t₁ = t₂
    · subst ht
      have hdist := intLInfDist_ge_of_isGridCenter hs₀_pos hG₁ hG₂ hne
      exact CohenCond.disjoint_translate_of_lt_intLInfDist hp₀dom.subset hp₀dom.subset (by omega)
    · rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hd₁ : Combinatorics.Grid.intLInfDist w c₁ ≤ d₀ := by
        have h := hp₀dom ▸ CohenCond.mem_translate_dom_iff.mp hw₁
        rw [GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left] at h
        rwa [Combinatorics.Grid.intLInfDist_def]
      have hd₂ : Combinatorics.Grid.intLInfDist w c₂ ≤ d₀ := by
        have h := hp₀dom ▸ CohenCond.mem_translate_dom_iff.mp hw₂
        rw [GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left] at h
        rwa [Combinatorics.Grid.intLInfDist_def]
      have hs₁ := abs_le.mp (coordSum_sub_abs_le hd₁)
      have hs₂ := abs_le.mp (coordSum_sub_abs_le hd₂)
      have hMstepZ : (s₀ ^ n : ℤ) + 2 * (n : ℤ) * (d₀ : ℤ) + 2 ≤ (Mstep : ℤ) := by
        exact_mod_cast hMstep_ge
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hle : ((t₁ : ℤ) + 1) * (Mstep : ℤ) ≤ (t₂ : ℤ) * (Mstep : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        linarith
      · have hle : ((t₂ : ℤ) + 1) * (Mstep : ℤ) ≤ (t₁ : ℤ) * (Mstep : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        linarith
  -- Construct the Cohen condition q and choose a generic-enough realization y ∈ FreeSpace n
  let q : CohenCond n := CohenCond.biUnion allCenters (fun c ↦ p₀.translate c) hpair
  let i₀ : Fin n := ⟨0, by omega⟩
  let Good₀ : Set (FreeSpace n) := {x : FreeSpace n |
    (∀ i j : Fin n, i ≠ j →
      ∃ a : ℤ, -(d₀ : ℤ) ≤ a ∧ a ≤ (d₀ : ℤ) ∧
        (a • stdBasisVec n j) +ᵥ x ∈ partInteriorDir (stdBasisVec n i) P) ∧
    (∃ u : Fin n → ℤ, (∀ r : Fin n, -(d₀ : ℤ) ≤ u r ∧ u r ≤ (d₀ : ℤ)) ∧
      u +ᵥ x ∈ partBoundaryDir (stdBasisVec n i₀) P)}
  have hq_forces : Forces q (⋂ c ∈ allCenters, Descriptive.freeShift c ⁻¹' Good₀) := by
    rw [forces_finset_biInter]
    intro c hc
    exact (hp₀forces.translate c).mono_cond (CohenCond.extends_biUnion hpair hc)
  obtain ⟨y, ⟨_, hyGood⟩, _⟩ := exists_mem_of_forces_and_mem_residual hq_forces Filter.univ_mem
  have hyAt : ∀ c ∈ allCenters, c +ᵥ y ∈ Good₀ := fun c hc ↦ by
    rw [Descriptive.vadd_addFreePart_eq_freeShift]
    exact Set.mem_iInter₂.mp hyGood c hc
  -- Restrict inducedRealPartition (orbitIntPartition n y P) to R = intRectCube QZ
  let PZ : Set (GenIntRect n) := orbitIntPartition n y P
  have hminZ : IsMinimalRegulatedInt PZ := by
    have h1 : IsGammaRegulatedAction n (n + 1) P := isMinimalActionPartition_def n P ▸ hmin
    exact (isMinimalRegulatedInt_def PZ).mpr
      ((isGammaRegulatedAction_def n (n + 1) P ▸ h1).2 y)
  have hminR : IsMinimalRegulated (inducedRealPartition PZ) :=
    (isMinimalRegulated_def (inducedRealPartition PZ)).mpr
      (isGammaRegulatedInt_def (n + 1) PZ ▸ (isMinimalRegulatedInt_def PZ ▸ hminZ)).2
  have hPreg : IsRegulatedPartition (inducedRealPartition PZ) :=
    (isGammaRegulated_def (n + 1) _ ▸ (isMinimalRegulated_def _ ▸ hminR)).1
  let R : Box (Fin n) := intRectCube QZ
  obtain ⟨PR, hPR_coe, hPR_part, hPR_stats⟩ := isLocallyRegulatedPartition_restrictSet hPreg R
  have hPR_min : IsMinimalLocallyRegulated R PR := (isMinimalLocallyRegulated_def R PR).mpr
    ⟨hPR_part, fun x hxR ↦ by
      obtain ⟨hPN, _, hBR⟩ := hPR_stats x hxR
      rw [hPN, hBR]
      exact partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated hminR x⟩
  have hPR_disc : HasDiscretenessConst (PR : Set (Box (Fin n))) (1 / 2) :=
    restrictCube_hasDiscretenessConst PZ QZ hPR_coe
  -- Show Box.Ioo R ∩ ∂PR ≠ ∅ via a center c₀ ∈ allCenters on slab t = 1
  have hbd_ne : (Box.Ioo R ∩ ⋃ Q ∈ PR, frontier (Box.Icc Q)).Nonempty := by
    let z₀ : Fin n → ℤ := fun r ↦
      if r = i₀ then (Mstep : ℤ) - ((n - 1 : ℕ) : ℤ) * (d₀ + 1 : ℤ)
      else (d₀ + 1 : ℤ)
    have hz₀_sum : ∑ r : Fin n, z₀ r = (Mstep : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ r ∈ Finset.univ.erase i₀, z₀ r =
          ((n - 1 : ℕ) : ℤ) * (d₀ + 1 : ℤ) := by
        have hcongr : ∑ r ∈ Finset.univ.erase i₀, z₀ r =
            ∑ _r ∈ Finset.univ.erase i₀, (d₀ + 1 : ℤ) :=
          Finset.sum_congr rfl fun r hr ↦ by simp [z₀, (Finset.mem_erase.mp hr).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul]
      simp only [z₀, ↓reduceIte, hrest]; ring
    obtain ⟨a₀, ha₀_lt, hG₀⟩ := exists_shift_isGridCenter (by omega) hs₀_pos
      ⟨1 % n, Nat.mod_lt 1 (by omega)⟩ z₀
    let c₀ : Fin n → ℤ := z₀ + (a₀ : ℤ) • stdBasisVec n ⟨1 % n, Nat.mod_lt 1 (by omega)⟩
    have hc₀_sum : ∑ r : Fin n, c₀ r = (Mstep : ℤ) + (a₀ : ℤ) := by
      dsimp [c₀]; rw [Finset.sum_add_distrib, hz₀_sum]
      simp [Combinatorics.Grid.stdBasisVec_apply]
    have hc₀_bounds : ∀ r : Fin n, (d₀ + 1 : ℤ) ≤ c₀ r ∧ c₀ r ≤ (b : ℤ) - (d₀ + 1 : ℤ) := by
      intro r
      have hz₀_r : (d₀ + 1 : ℤ) ≤ z₀ r ∧ z₀ r ≤ (Mstep : ℤ) := by
        dsimp [z₀]; split_ifs
        · have : ((n : ℤ) * ((d₀ : ℤ) + 1)) ≤ (Mstep : ℤ) := by exact_mod_cast hMstep_nd
          have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [hn1]; constructor <;> nlinarith
        · have : ((n : ℤ) * ((d₀ : ℤ) + 1)) ≤ (Mstep : ℤ) := by exact_mod_cast hMstep_nd
          constructor <;> nlinarith
      have hstep : 0 ≤ ((a₀ : ℤ) • stdBasisVec n ⟨1 % n, Nat.mod_lt 1 (by omega)⟩) r ∧
          ((a₀ : ℤ) • stdBasisVec n ⟨1 % n, Nat.mod_lt 1 (by omega)⟩) r ≤ (s₀ ^ n : ℤ) := by
        simp only [Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_apply]
        split_ifs
        · exact ⟨by omega, by simpa using (Int.ofNat_le.mpr ha₀_lt.le)⟩
        · exact ⟨le_rfl, by positivity⟩
      have hcr : c₀ r = z₀ r + ((a₀ : ℤ) • stdBasisVec n ⟨1 % n, Nat.mod_lt 1 (by omega)⟩) r := rfl
      have hble : (Mstep : ℤ) + (s₀ ^ n : ℤ) + (d₀ : ℤ) + 1 ≤ (b : ℤ) := by
        have : Mstep + s₀ ^ n + d₀ + 1 ≤ b := by omega
        exact_mod_cast this
      constructor <;> linarith
    have hc₀_mem : c₀ ∈ allCenters := by
      refine Finset.mem_filter.mpr ⟨GenIntRect.mem_toFinset.mpr fun r ↦ ?_,
        1, Nat.mul_pos (by omega) hb_pos, hG₀, ?_, ?_⟩
      · have := hc₀_bounds r; dsimp [QZ]; exact ⟨by omega, by omega⟩
      · rw [hc₀_sum]; simp only [Nat.cast_one, one_mul, le_add_iff_nonneg_right]; positivity
      · rw [hc₀_sum]; simp only [Nat.cast_one, one_mul, add_lt_add_iff_left]
        exact_mod_cast ha₀_lt
    obtain ⟨u, hu_bd, hu_bdDir⟩ := (hyAt c₀ hc₀_mem).2
    let w : Fin n → ℤ := u + c₀
    have hw_bdDir : w ∈ intPartBoundaryDir (stdBasisVec n i₀) PZ := by
      rw [mem_intPartBoundaryDir_orbitIntPartition_iff (isFreeAddAction_addFreePart n) hact y]
      simpa [w, add_vadd] using hu_bdDir
    obtain ⟨A, hAPZ, hwA, hw_out⟩ := mem_intPartBoundaryDir_iff.mp hw_bdDir
    have hAup : A.upper i₀ = w i₀ := by
      have h1 := (hwA i₀).2
      by_contra hne
      have hlt : w i₀ < A.upper i₀ := lt_of_le_of_ne h1 (Ne.symm hne)
      refine hw_out fun r ↦ ?_
      simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_apply]
      by_cases hr0 : r = i₀
      · subst hr0; simp only [↓reduceIte]; have := hwA i₀; omega
      · simp only [hr0, ↓reduceIte, zero_add]; exact hwA r
    let pt : Fin n → ℝ := Function.update (fun r ↦ (w r : ℝ)) i₀ ((w i₀ : ℝ) + 1 / 2)
    have hw_in : ∀ r : Fin n, (1 : ℤ) ≤ w r ∧ w r ≤ (b : ℤ) - 1 := fun r ↦ by
      have h1 := hu_bd r; have h2 := hc₀_bounds r
      change (1 : ℤ) ≤ u r + c₀ r ∧ u r + c₀ r ≤ (b : ℤ) - 1; omega
    have hptR : pt ∈ Box.Ioo R := mem_boxIoo_iff.mpr fun r ↦ by
      have hr := hw_in r
      simp only [R, intRectCube_lower, intRectCube_upper, QZ]
      push_cast
      by_cases hr0 : r = i₀
      · subst hr0; simp only [pt, Function.update_self]
        have h1 : (1 : ℝ) ≤ (w i₀ : ℝ) := by exact_mod_cast hr.1
        have h2 : (w i₀ : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast hr.2
        constructor <;> linarith
      · simp only [pt, Function.update_of_ne hr0]
        have h1 : (1 : ℝ) ≤ (w r : ℝ) := by exact_mod_cast hr.1
        have h2 : (w r : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast hr.2
        constructor <;> linarith
    have hptA : pt ∈ Box.Icc (intRectCube A) := mem_boxIcc_iff.mpr fun r ↦ by
      have hr := hwA r
      simp only [intRectCube_lower, intRectCube_upper]
      by_cases hr0 : r = i₀
      · subst hr0; simp only [pt, Function.update_self, hAup]
        have h1 : (A.lower i₀ : ℝ) ≤ (w i₀ : ℝ) := Int.cast_le.mpr hr.1
        constructor <;> linarith
      · simp only [pt, Function.update_of_ne hr0]
        have h1 : (A.lower r : ℝ) ≤ (w r : ℝ) := Int.cast_le.mpr hr.1
        have h2 : (w r : ℝ) ≤ (A.upper r : ℝ) := Int.cast_le.mpr hr.2
        constructor <;> linarith
    have hbv : IsBoundaryVec (inducedRealPartition PZ) pt i₀ := by
      refine (isBoundaryVec_def _ _ _).mpr
        ⟨intRectCube A, inducedRealPartition_def PZ ▸ ⟨A, hAPZ, rfl⟩, hptA, ?_⟩
      have hup : pt i₀ = (intRectCube A).upper i₀ := by simp [pt, hAup]
      rw [boundaryIncidence_eq_neg_one_iff.mpr hup]; norm_num
    have hbvPR : IsBoundaryVec (PR : Set (Box (Fin n))) pt i₀ := by
      have hEq := (hPR_stats pt hptR).2.1
      rw [← mem_boundaryVecs_iff, hEq, mem_boundaryVecs_iff]
      exact hbv
    exact ⟨pt, hptR, mem_union_frontier_of_isBoundaryVec hbvPR⟩
  -- Apply Lemma `lem:segrespects` (slab form) to PR on R with side length b and discreteness 1/2
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hR_side : ∀ r : Fin n, (b : ℝ) ≤ R.upper r - R.lower r := fun r ↦ by
    dsimp only [R, QZ]
    rw [intRectCube_lower, intRectCube_upper]
    push_cast
    linarith
  have hslab_ex : HasBoundarySlab R PR (Real.sqrt ((b : ℝ) * (1 / 2)) / ((n : ℝ) - 1)) := by
    subst hm_eq
    have hcast : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    have hb_half : (1 : ℝ) / 2 < (b : ℝ) := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      linarith
    rw [hcast]
    exact exists_boundary_slab_succ hm (by norm_num) hb_half hR_side hPR_min hPR_disc hbd_ne
  obtain ⟨i, j, c₀, lo, hi, hij, hc₀lo, hc₀hi, hbox, hlen, hslab⟩ := hslab_ex
  -- Extract half-integer coordinate c₀ = k_i + 1/2
  let xMid : Fin n → ℝ := fun r ↦ if r = i then c₀ else (lo r + hi r) / 2
  have hxMid_R : xMid ∈ Box.Ioo R := mem_boxIoo_iff.mpr fun r ↦ by
    by_cases hr : r = i
    · subst hr; simpa [xMid] using ⟨hc₀lo, hc₀hi⟩
    · simp only [xMid, hr, ↓reduceIte]
      have := hbox r; constructor <;> linarith
  have hxMid_bv : IsBoundaryVec (inducedRealPartition PZ) xMid i := by
    have h1 := (hslab xMid (by simp [xMid]) fun r hr ↦ by
      simp only [xMid, hr, ↓reduceIte]; have := (hbox r).2.1; exact ⟨by linarith, by linarith⟩).2.2
    have hEq := (hPR_stats xMid hxMid_R).2.1
    rw [← mem_boundaryVecs_iff, ← hEq, mem_boundaryVecs_iff]; exact h1
  obtain ⟨ki, hki_eq⟩ : ∃ ki : ℤ, c₀ = (ki : ℝ) + 1 / 2 := by
    obtain ⟨_, hQim, _, hinc⟩ := isBoundaryVec_def _ _ _ ▸ hxMid_bv
    obtain ⟨A, -, rfl⟩ := inducedRealPartition_def PZ ▸ hQim
    rcases boundaryIncidence_mem_sign (intRectCube A) xMid i with h0 | h1 | hm1
    · exact absurd h0 hinc
    · have h := boundaryIncidence_eq_one_iff.mp h1
      simp only [xMid, ↓reduceIte, intRectCube_lower] at h
      exact ⟨A.lower i - 1, by push_cast; linarith⟩
    · have h := boundaryIncidence_eq_neg_one_iff.mp hm1
      simp only [xMid, ↓reduceIte, intRectCube_upper] at h
      exact ⟨A.upper i, h⟩
  have hki_bd : 0 ≤ ki ∧ ki ≤ (b : ℤ) - 1 := by
    simp only [R, intRectCube_lower, intRectCube_upper, QZ] at hc₀lo hc₀hi
    push_cast at hc₀lo hc₀hi
    have h1 : (-1 : ℤ) < ki := by exact_mod_cast (show (-1 : ℝ) < (ki : ℝ) by linarith)
    have h2 : ki < (b : ℤ) := by exact_mod_cast (show (ki : ℝ) < (b : ℝ) by linarith)
    omega
  -- Choose non-half-integer coordinates x₀ r ∈ (lo r, hi r) for r ≠ i, j
  have hchoose : ∀ r : Fin n, ∃ t : ℝ,
      lo r < t ∧ t < hi r ∧ ∀ k : ℤ, t ≠ (k : ℝ) - 1 / 2 :=
    fun r ↦ exists_mem_Ioo_not_halfInt (hbox r).2.1
  choose x₀ hx₀ using hchoose
  let u₀ : Fin n → ℤ := fun r ↦ if r = i then ki else ⌊x₀ r + 1 / 2⌋
  have hu₀_in : ∀ r : Fin n, 0 ≤ u₀ r ∧ u₀ r ≤ (b : ℤ) := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp only [u₀, ↓reduceIte]; omega
    · simp only [u₀, hri, ↓reduceIte]
      have hloR : -(1 / 2 : ℝ) < x₀ r := by
        have := (hbox r).1; simp only [R, intRectCube_lower, QZ] at this; linarith [(hx₀ r).1]
      have hhiR : x₀ r < (b : ℝ) + 1 / 2 := by
        have := (hbox r).2.2; simp only [R, intRectCube_upper, QZ] at this
        push_cast at this; linarith [(hx₀ r).2.1]
      have hfl1 : (0 : ℤ) ≤ ⌊x₀ r + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
      have hfl2 : ⌊x₀ r + 1 / 2⌋ < (b : ℤ) + 1 := by
        have : (⌊x₀ r + 1 / 2⌋ : ℝ) < (b : ℝ) + 1 := (Int.floor_le _).trans_lt (by linarith)
        exact_mod_cast this
      omega
  have hx₀_strict : ∀ r : Fin n, r ≠ i →
      ((u₀ r : ℝ) - 1 / 2 < x₀ r ∧ x₀ r < (u₀ r : ℝ) + 1 / 2) := fun r hri ↦ by
    simp only [u₀, hri, ↓reduceIte]
    have hle := Int.floor_le (x₀ r + 1 / 2)
    have hlt := Int.lt_floor_add_one (x₀ r + 1 / 2)
    have hne : (⌊x₀ r + 1 / 2⌋ : ℝ) ≠ x₀ r + 1 / 2 := fun h ↦
      (hx₀ r).2.2 ⌊x₀ r + 1 / 2⌋ (by linarith)
    exact ⟨by linarith [lt_of_le_of_ne hle hne], by linarith⟩
  -- For every integer z ∈ [lo j, hi j], u(z) and u(z) + e_i lie in different pieces of P
  have hseg_not_int : ∀ z : ℤ, lo j ≤ (z : ℝ) → (z : ℝ) ≤ hi j →
      (0 ≤ z ∧ z ≤ (b : ℤ)) ∧
      (Function.update u₀ j z) +ᵥ y ∉ partInteriorDir (stdBasisVec n i) P := by
    intro z hloz hhiz
    have hz_bd : 0 ≤ z ∧ z ≤ (b : ℤ) := by
      have h1 := (hbox j).1; have h2 := (hbox j).2.2
      simp only [R, intRectCube_lower, intRectCube_upper, QZ] at h1 h2
      push_cast at h1 h2
      have h1Z : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < (z : ℝ) by linarith)
      have h2Z : z < (b : ℤ) + 1 := by exact_mod_cast (show (z : ℝ) < (b : ℝ) + 1 by linarith)
      omega
    refine ⟨hz_bd, fun hmem ↦ ?_⟩
    have hmemZ : Function.update u₀ j z ∈ intPartInteriorDir (stdBasisVec n i) PZ :=
      (mem_intPartInteriorDir_orbitIntPartition_iff (isFreeAddAction_addFreePart n) hact y _ _).mpr
        hmem
    obtain ⟨A, hAPZ, huA, hueiA⟩ := mem_intPartInteriorDir_iff.mp hmemZ
    let x : Fin n → ℝ := fun r ↦ if r = i then c₀ else if r = j then (z : ℝ) else x₀ r
    have hx_R : x ∈ Box.Ioo R := mem_boxIoo_iff.mpr fun r ↦ by
      by_cases hri : r = i
      · subst hri; simpa [x] using ⟨hc₀lo, hc₀hi⟩
      · by_cases hrj : r = j
        · subst hrj; simp only [x, hri, ↓reduceIte, R, intRectCube_lower, intRectCube_upper, QZ]
          push_cast
          have h1 : (0 : ℝ) ≤ (z : ℝ) := Int.cast_nonneg hz_bd.1
          have h2 : (z : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hz_bd.2
          constructor <;> linarith
        · simp only [x, hri, hrj, ↓reduceIte]
          have := hbox r; have := hx₀ r; constructor <;> linarith
    have hx_bv : IsBoundaryVec (inducedRealPartition PZ) x i := by
      have h1 := (hslab x (by simp [x]) fun r hri ↦ by
        by_cases hrj : r = j
        · subst hrj; simp only [x, hri, ↓reduceIte]; exact ⟨hloz, hhiz⟩
        · simp only [x, hri, hrj, ↓reduceIte]
          exact ⟨(hx₀ r).1.le, (hx₀ r).2.1.le⟩).2.2
      have hEq := (hPR_stats x hx_R).2.1
      rw [← mem_boundaryVecs_iff, ← hEq, mem_boundaryVecs_iff]; exact h1
    have hx_IooA : x ∈ Box.Ioo (intRectCube A) := mem_boxIoo_iff.mpr fun r ↦ by
      simp only [intRectCube_lower, intRectCube_upper]
      by_cases hri : r = i
      · subst hri; simp only [x, ↓reduceIte, hki_eq]
        have h1 := (huA r).1; have h2 := (hueiA r).2
        simp only [Function.update_of_ne hij, u₀, ↓reduceIte, Pi.add_apply,
          Combinatorics.Grid.stdBasisVec_self] at h1 h2
        have h1R : (A.lower r : ℝ) ≤ (ki : ℝ) := Int.cast_le.mpr h1
        have h2' : ki + 1 ≤ A.upper r := by omega
        have h2R : (ki : ℝ) + 1 ≤ (A.upper r : ℝ) := by exact_mod_cast h2'
        constructor <;> linarith
      · by_cases hrj : r = j
        · subst hrj; simp only [x, hri, ↓reduceIte]
          have h1 := huA r; simp only [Function.update_self] at h1
          have hloR : (A.lower r : ℝ) ≤ (z : ℝ) := Int.cast_le.mpr h1.1
          have hhiR : (z : ℝ) ≤ (A.upper r : ℝ) := Int.cast_le.mpr h1.2
          constructor <;> linarith
        · simp only [x, hri, hrj, ↓reduceIte]
          have h1 := huA r; simp only [Function.update_of_ne hrj] at h1
          have hloR : (A.lower r : ℝ) ≤ (u₀ r : ℝ) := Int.cast_le.mpr h1.1
          have hhiR : (u₀ r : ℝ) ≤ (A.upper r : ℝ) := Int.cast_le.mpr h1.2
          have hs := hx₀_strict r hri
          constructor <;> linarith
    obtain ⟨Q', hQ'P, hxQ', hinc⟩ := isBoundaryVec_def _ _ _ ▸ hx_bv
    have hQ'eq : Q' = intRectCube A := by
      by_contra hne
      obtain ⟨w, hwA, hwQ'⟩ := mem_closure_iff.mp (closure_boxIoo Q' ▸ hxQ')
        (Box.Ioo (intRectCube A)) (interior_boxIcc _ ▸ isOpen_interior) hx_IooA
      exact Set.disjoint_left.mp
        ((isRegulatedPartition_def _ ▸ hPreg).2 hQ'P
          (inducedRealPartition_def PZ ▸ ⟨A, hAPZ, rfl⟩) hne) hwQ' hwA
    subst hQ'eq
    have hxi := mem_boxIoo_iff.mp hx_IooA i
    rcases boundaryIncidence_mem_sign (intRectCube A) x i with h0 | h1 | hm1
    · exact hinc h0
    · linarith [boundaryIncidence_eq_one_iff.mp h1]
    · linarith [boundaryIncidence_eq_neg_one_iff.mp hm1]
  -- Locate an integer point u(z₁ + a) on the segment lying on a hyperplane H_{t · Mstep}
  obtain ⟨z₁, a, t, _, hc_lo_m, hc_hi_p, hc_bd, ht_le, hGc, hsum_lo, hsum_hi⟩ :=
    exists_slabCenter_on_seg hn hs₀_pos hMstep_pos rfl hb_ge2 j hlen hu₀_in
      (fun z h1 h2 ↦ (hseg_not_int z h1 h2).1)
  let c : Fin n → ℤ := Function.update u₀ j (z₁ + (a : ℤ))
  have hc_mem : c ∈ allCenters :=
    Finset.mem_filter.mpr ⟨GenIntRect.mem_toFinset.mpr hc_bd,
      t, ht_le, hGc, hsum_lo, hsum_hi⟩
  -- Good₀ at center c gives a' ∈ [-d₀, d₀] placing u(z₁ + a + a') in partInteriorDir e_i P
  obtain ⟨a', ha'lo, ha'hi, hInt⟩ := (hyAt c hc_mem).1 i j hij
  let zStar : ℤ := z₁ + (a : ℤ) + a'
  have hzStar_in : lo j ≤ (zStar : ℝ) ∧ (zStar : ℝ) ≤ hi j :=
    ⟨hc_lo_m.trans (Int.cast_le.mpr (by dsimp only [zStar]; omega)),
     (Int.cast_le.mpr (by dsimp only [zStar]; omega)).trans hc_hi_p⟩
  have hvec_eq : (a' • stdBasisVec n j) + c = Function.update u₀ j zStar := by
    ext r
    by_cases hrj : r = j
    · subst hrj
      simp only [c, zStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Combinatorics.Grid.stdBasisVec_self, mul_one, Function.update_self]
      ring
    · simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Combinatorics.Grid.stdBasisVec_apply, hrj, ↓reduceIte, mul_zero, zero_add,
        Function.update_of_ne hrj]
  have hmem_int : Function.update u₀ j zStar +ᵥ y ∈ partInteriorDir (stdBasisVec n i) P := by
    rw [← hvec_eq, add_vadd]; exact hInt
  exact (hseg_not_int zStar hzStar_in.1 hzStar_in.2).2 hmem_int

end AlternateForcingProof

end Papers.arxiv_2603_04693
