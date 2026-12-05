module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_23097.ProbeX14Cert
public import Papers.arxiv_2611_23097.ProbeX8

/-!
# 14-Point Planar Probe $X_{14}$ and Plane Upper Bound ($m_\Delta(\mathbb{R}^2) \le 9/16$)

Formalization of the 14-point planar probe $X_{14}$ (lines 1040–1149, Table 2
`\label{tab:tgfcn_14_coordinates}` of `main.tex`,
`arXiv:2611.23097v1`) and Theorem 2 (`\label{thm_plane}`: $m_\Delta(\mathbb{R}^2) \le 9/16$),
combining the Euclidean probe reduction `MeasureTheory.euclideanIndepDensity_le_probeLPVal`
with the dual bucket certificate verified in `Papers.«arxiv-2611.23097».ProbeX14Cert`.

## Main declarations

- **Planar probe $X_{14}$**: `EuclideanGeometry.pts14`, `EuclideanGeometry.pts14_injective`,
  `EuclideanGeometry.X14`, `EuclideanGeometry.X14_card`.
- **Forbidden triangles & congruence rows**: `EuclideanGeometry.tris14_mem_unitTriangleFamily`,
  `EuclideanGeometry.rows14_congr`.
- **LP bound & Theorem 2**: `EuclideanGeometry.probeLPVal_X14_le`,
  `EuclideanGeometry.thm_plane`.

## Source correspondence

- Section 6 (`Table 2`, `\label{tab:tgfcn_14_coordinates}`, lines 1040–1149):
  `EuclideanGeometry.pts14`, `EuclideanGeometry.X14`, `EuclideanGeometry.X14_card`,
  `EuclideanGeometry.probeLPVal_X14_le`.
- Theorem 2 (`\label{thm_plane}`): `EuclideanGeometry.thm_plane`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23097

namespace EuclideanGeometry

section ProbeX14

/-- Planar coordinates of the `i`-th point of the 14-point probe $X_{14}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pts14 (i : Fin 14) : EuclideanSpace ℝ (Fin 2) :=
  (pts14Moser i).toPlane

/-- Definitional formula for `pts14`. -/
theorem pts14_def (i : Fin 14) : pts14 i = (pts14Moser i).toPlane := rfl

/-- The 14 planar probe points `pts14 i` are pairwise distinct. -/
theorem pts14_injective : Function.Injective pts14 :=
  pts14Moser_toPlane_injective

/-- The 14-point planar probe $X_{14} \subseteq \mathbb{R}^2$ (Table 2). -/
noncomputable def X14 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image pts14

/-- Definitional formula for `X14`. -/
theorem X14_def : X14 = Finset.univ.image pts14 := rfl

/-- The probe $X_{14}$ has exact cardinality `14`. -/
theorem X14_card : X14.card = 14 := by
  rw [X14_def, Finset.card_image_of_injective Finset.univ pts14_injective, Finset.card_fin]

private lemma ne_of_dist_eq_one_plane {x y : EuclideanSpace ℝ (Fin 2)} (h : dist x y = 1) :
    x ≠ y := by
  rintro rfl
  rw [dist_self] at h
  norm_num at h

/-- Each of the 6 triples in `tris14` maps under `pts14` to a unit equilateral triangle in
`unitTriangleFamily`. -/
theorem tris14_mem_unitTriangleFamily :
    ∀ T ∈ tris14, ∃ P ∈ unitTriangleFamily,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < 14, pts14 ⟨i, h⟩ = x := by
  intro T hT
  obtain ⟨a, b, c, ha, hb, hc, rfl, hab, hac, hbc⟩ := mem_tris14_unit hT
  have hd_ab : dist (pts14 ⟨a, ha⟩) (pts14 ⟨b, hb⟩) = 1 :=
    moserPoint_dist_eq_one_of_distSqNum hab
  have hd_ac : dist (pts14 ⟨a, ha⟩) (pts14 ⟨c, hc⟩) = 1 :=
    moserPoint_dist_eq_one_of_distSqNum hac
  have hd_bc : dist (pts14 ⟨b, hb⟩) (pts14 ⟨c, hc⟩) = 1 :=
    moserPoint_dist_eq_one_of_distSqNum hbc
  have hne_ab : pts14 ⟨a, ha⟩ ≠ pts14 ⟨b, hb⟩ := ne_of_dist_eq_one_plane hd_ab
  have hne_ac : pts14 ⟨a, ha⟩ ≠ pts14 ⟨c, hc⟩ := ne_of_dist_eq_one_plane hd_ac
  have hne_bc : pts14 ⟨b, hb⟩ ≠ pts14 ⟨c, hc⟩ := ne_of_dist_eq_one_plane hd_bc
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {pts14 ⟨a, ha⟩, pts14 ⟨b, hb⟩, pts14 ⟨c, hc⟩}
  have hP : P ∈ unitTriangleFamily := by
    rw [mem_unitTriangleFamily_iff_dist_eq_one]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
    · intro x hx y hy hxy
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hd_ab
      · exact hd_ac
      · rw [dist_comm]; exact hd_ab
      · exact absurd rfl hxy
      · exact hd_bc
      · rw [dist_comm]; exact hd_ac
      · rw [dist_comm]; exact hd_bc
      · exact absurd rfl hxy
  refine ⟨P, hP, fun x hx ↦ ?_⟩
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨a, by simp, ha, rfl⟩
  · exact ⟨b, by simp, hb, rfl⟩
  · exact ⟨c, by simp, hc, rfl⟩

/-- Every dual congruence row in `rows14Chunks.flatten` corresponds to an $E(2)$-congruent
pair of subsets of $X_{14}$. -/
theorem rows14_congr :
    ∀ r ∈ rows14Chunks.flatten,
      ∃ h : EuclideanMotion 2,
        (pts14 '' (r.rhs.toFinset : Set (Fin 14))) =
          (h • ·) '' (pts14 '' (r.lhs.toFinset : Set (Fin 14))) := by
  intro r hr
  obtain ⟨hlen, hpairs⟩ := exists_congr_of_mem_rows14Chunks hr
  cases hk : r.lhs.length with
  | zero =>
    have hlhs_nil : r.lhs = [] := List.length_eq_zero_iff.mp hk
    have hrhs_nil : r.rhs = [] := List.length_eq_zero_iff.mp (hlen.symm.trans hk)
    refine ⟨1, ?_⟩
    simp [hlhs_nil, hrhs_nil]
  | succ k =>
    let a : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ pts14 (r.lhs[i.val]'(i.isLt.trans_eq hk.symm))
    let b : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ pts14 (r.rhs[i.val]'(i.isLt.trans_eq (hk.symm.trans hlen)))
    have hab : ∀ i j : Fin (k + 1), dist (a i) (a j) ^ 2 = dist (b i) (b j) ^ 2 := by
      intro i j
      exact moserPoint_dist_sq_eq_of_distSqNum_eq
        (hpairs i.val j.val (i.isLt.trans_eq hk.symm) (j.isLt.trans_eq hk.symm))
    obtain ⟨R, v, hRv⟩ := exists_euclidean_congruence_of_dist_sq_eq a b hab
    refine ⟨⟨R, v⟩, ?_⟩
    ext x
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hidx
      have hm_lt : m < k + 1 := hm.trans_eq (hk.symm.trans hlen).symm
      refine ⟨a ⟨m, hm_lt⟩,
        ⟨r.lhs[m]'(hm_lt.trans_eq hk.symm), List.getElem_mem _, rfl⟩, ?_⟩
      simpa [EuclideanMotion.smul_mk] using hRv ⟨m, hm_lt⟩
    · rintro ⟨_, ⟨idx, hidx, rfl⟩, rfl⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hidx
      have hm_lt : m < k + 1 := hm.trans_eq hk
      refine ⟨r.rhs[m]'(hm_lt.trans_eq (hk.symm.trans hlen)), List.getElem_mem _, ?_⟩
      simpa [EuclideanMotion.smul_mk] using (hRv ⟨m, hm_lt⟩).symm

/-- The finite Euclidean probe LP optimum on $X_{14}$ satisfies $\Gamma_\Delta(X_{14}) \le 9/16$. -/
theorem probeLPVal_X14_le :
    MeasureTheory.probeLPVal (EuclideanMotion 2) unitTriangleFamily X14 (pts14 0) ≤ 9 / 16 := by
  have hmem : ∀ i : Fin 14, pts14 i ∈ X14 :=
    fun i ↦ Finset.mem_image_of_mem pts14 (Finset.mem_univ i)
  have hbound : MeasureTheory.probeLPVal (EuclideanMotion 2)
      unitTriangleFamily X14 (pts14 0) ≤ (rhs14 : ℝ) / D14 :=
    MeasureTheory.probeLPVal_le_of_dualBuckets4 pts14 0 rfl
      (by rw [D14_def]; norm_num) (by rw [rhs14_def]; norm_num)
      rows14Chunks init14 init14_def
      (fun _ _ ↦ ⟨fun i _ ↦ hmem i, fun i _ ↦ hmem i⟩)
      rows14_congr tris14 tris14_mem_unitTriangleFamily
      checkBucketPrefix14_0000 checkBucketPrefix14_0001 checkBucketPrefix14_0010
      checkBucketPrefix14_0011 checkBucketPrefix14_0100 checkBucketPrefix14_0101
      checkBucketPrefix14_0110 checkBucketPrefix14_0111 checkBucketPrefix14_1000
      checkBucketPrefix14_1001 checkBucketPrefix14_1010 checkBucketPrefix14_1011
      checkBucketPrefix14_1100 checkBucketPrefix14_1101 checkBucketPrefix14_1110
      checkBucketPrefix14_1111
  have hratio : (rhs14 : ℝ) / D14 = 9 / 16 := by
    rw [rhs14_def, D14_def]
    norm_num
  linarith

/-- **Theorem 2** (`\label{thm_plane}`): $m_\Delta(\mathbb{R}^2) \le 9/16$. -/
theorem thm_plane : planarTriangleIndepDensity ≤ 9 / 16 := by
  rw [planarTriangleIndepDensity_def]
  have hx₀ : pts14 0 ∈ X14 := Finset.mem_image_of_mem pts14 (Finset.mem_univ 0)
  exact (MeasureTheory.euclideanIndepDensity_le_probeLPVal
    isGroupInvariantFamily_unitTriangleFamily bddAbove_diam_unitTriangleFamily hx₀).trans
    probeLPVal_X14_le

end ProbeX14

end EuclideanGeometry

end Papers.arxiv_2611_23097
