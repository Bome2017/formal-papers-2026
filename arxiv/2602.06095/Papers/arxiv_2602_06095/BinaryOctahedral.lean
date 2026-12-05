module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.BinaryTetrahedral

import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Octahedral Group $O^* = V_{48}$ and Cyclic Rotation Subgroups $C_n$

This module builds on `Papers.«arxiv-2602.06095».BinaryTetrahedral` to formalize the 3D rotational
octahedral group $O \le \mathrm{SO}(3)$ and its binary lift $O^* = V_{48}$ (`v48`), the
quarter-turn versus half-turn decomposition of `v24Dual` (Formalization Note Item 3), the
288-edge four-fold
rotation graph on `v48`, and cyclic 3D rotation groups $C_n$ and their binary lifts $C_n^*$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06095».cubeVertices`, `Papers.«arxiv-2602.06095».octahedralGroup3D`,
  `Papers.«arxiv-2602.06095».mem_binaryLift_octahedralGroup3D_iff`,
  `Papers.«arxiv-2602.06095».errata_v24_union_self_ne_v48`: identification $O^* = V_{48}$ with
  $|O| = 24$ and $|O^*| = 48$.
* `Papers.«arxiv-2602.06095».v24DualQuarterTurns`, `Papers.«arxiv-2602.06095».v24DualHalfTurns`,
  `Papers.«arxiv-2602.06095».errata_v24Dual_has_halfTurn_not_quarterTurn`,
  `Papers.«arxiv-2602.06095».fourFoldEdges48`,
  `Papers.«arxiv-2602.06095».directedFourFoldEdges48`: decomposition of `v24Dual` into 12
  quarter-turns and 12 half-turns, and the 288-edge four-fold rotation graph on `v48`.
* `Papers.«arxiv-2602.06095».cyclicGroup3DAxis`, `Papers.«arxiv-2602.06095».cyclicGroup3D`,
  `Papers.«arxiv-2602.06095».binaryLift_cyclicGroup3DAxis_eq_zpowers`: cyclic 3D rotation groups
  $C_n$ of order $n$ and their cyclic binary lifts $C_n^*$ of order $2n$.

## Source correspondence

* `4DLO_bridges.tex`, lines 100, 226–240, 247, Figure 7 in
  `arXiv:2602.06095v2`.
-/

public section

open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2602_06095

/-! ### Binary Octahedral Group $O^* = V_{48}$, Quarter-Turn/Half-Turn Split, Four-Fold Graph,
and $C_n$ -/

/-- The eight vertices $(\pm 1, \pm 1, \pm 1)$ of the cube $[-1, 1]^3 \subset \mathbb{R}^3$. -/
noncomputable def cubeVertices : Finset (EuclideanSpace ℝ (Fin 3)) :=
  by classical exact (Finset.univ : Finset (Fin 3 → Bool)).image fun f =>
    WithLp.toLp 2 ![if f 0 then -1 else 1, if f 1 then -1 else 1, if f 2 then -1 else 1]

theorem mem_cubeVertices_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ cubeVertices ↔ (v 0 = 1 ∨ v 0 = -1) ∧ (v 1 = 1 ∨ v 1 = -1) ∧ (v 2 = 1 ∨ v 2 = -1) := by
  classical
  simp only [cubeVertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    have hc (b : Bool) : (if b then (-1 : ℝ) else 1) = 1 ∨ (if b then (-1 : ℝ) else 1) = -1 := by
      cases b <;> simp
    exact ⟨hc (f 0), hc (f 1), hc (f 2)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![decide (v 0 = -1), decide (v 1 = -1), decide (v 2 = -1)], ?_⟩
    ext i; fin_cases i
    · rcases h0 with h | h
      · simp [h]; norm_num
      · simp [h]
    · rcases h1 with h | h
      · simp [h]; norm_num
      · simp [h]
    · rcases h2 with h | h
      · simp [h]; norm_num
      · simp [h]

@[simp, grind =] theorem card_cubeVertices : cubeVertices.card = 8 := by
  classical
  have hinj : Function.Injective (fun f : Fin 3 → Bool =>
      (WithLp.toLp 2 ![if f 0 then -1 else 1, if f 1 then -1 else 1, if f 2 then -1 else 1] :
        EuclideanSpace ℝ (Fin 3))) := by
    intro f g h; ext i; fin_cases i
    · have hc := congrFun (congrArg WithLp.ofLp h) 0
      cases h0 : f 0 <;> cases h0' : g 0 <;> simp [h0, h0'] at hc ⊢ <;> norm_num at hc
    · have hc := congrFun (congrArg WithLp.ofLp h) 1
      cases h1 : f 1 <;> cases h1' : g 1 <;> simp [h1, h1'] at hc ⊢ <;> norm_num at hc
    · have hc := congrFun (congrArg WithLp.ofLp h) 2
      cases h2 : f 2 <;> cases h2' : g 2 <;> simp [h2, h2'] at hc ⊢ <;> norm_num at hc
  rw [cubeVertices, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  norm_num

theorem tetrahedronVertices_subset_cubeVertices : tetrahedronVertices ⊆ cubeVertices := by
  intro v hv
  rcases (mem_tetrahedronVertices_iff v).mp hv with rfl | rfl | rfl | rfl <;>
    rw [mem_cubeVertices_iff] <;> norm_num

/-- The chiral octahedral rotational symmetry group $O \le \mathrm{SO}(3)$ preserving
`cubeVertices`. -/
noncomputable def octahedralGroup3D : Subgroup SO3 where
  carrier := {g : SO3 | ∀ v ∈ cubeVertices, g.1 v ∈ cubeVertices}
  one_mem' _ hv := hv
  mul_mem' {g₁ g₂} h₁ h₂ v hv := h₁ (g₂.1 v) (h₂ v hv)
  inv_mem' {g} h v hv := by
    classical
    have hinj : Function.Injective g.1 := g.1.injective
    have himg : cubeVertices.image g.1 = cubeVertices :=
      Finset.eq_of_subset_of_card_le
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact h x hx)
        (by rw [Finset.card_image_of_injective _ hinj])
    have hv' : v ∈ cubeVertices.image g.1 := himg.symm ▸ hv
    rcases Finset.mem_image.mp hv' with ⟨w, hw, hwg⟩
    have hw_eq : g.1.symm v = w := by rw [← hwg, g.1.symm_apply_apply]
    exact hw_eq ▸ hw

@[simp, grind =] theorem mem_octahedralGroup3D_iff {g : SO3} :
    g ∈ octahedralGroup3D ↔ ∀ v ∈ cubeVertices, g.1 v ∈ cubeVertices := by
  rfl

private lemma quatToSO3_dualShift_mem_oct :
    quatToSO3 ⟨dualShift, (mem_unitary_quaternion_iff dualShift).mpr norm_dualShift⟩ ∈
      octahedralGroup3D := by
  rw [mem_octahedralGroup3D_iff]
  intro v hv
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 * 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrot : (quatToSO3 ⟨dualShift, (mem_unitary_quaternion_iff _).mpr
      norm_dualShift⟩).1 v = !₂[v 0, -v 2, v 1] := by
    apply imToEuclidean3.symm.injective; apply Subtype.ext
    rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D,
      coe_imToEuclidean3_symm_apply, coe_imToEuclidean3_symm_apply]
    ext <;> simp [dualShift_eq_smul]
    · linear_combination v 0 * h2
    · linear_combination -v 2 * h2
    · linear_combination v 1 * h2
  rw [hrot, mem_cubeVertices_iff]
  rcases (mem_cubeVertices_iff v).mp hv with ⟨h0, h1, h2⟩
  refine ⟨h0, ?_, h1⟩
  rcases h2 with h2 | h2 <;> [right; left] <;> simp [h2]

theorem tetrahedralGroup3D_le_octahedralGroup3D : tetrahedralGroup3D ≤ octahedralGroup3D := by
  intro g hg
  rw [mem_octahedralGroup3D_iff]
  intro v hv
  have hneg_tet : v ∈ tetrahedronVertices ∨ -v ∈ tetrahedronVertices := by
    rcases (mem_cubeVertices_iff v).mp hv with ⟨h0, h1, h2⟩
    have hv_eq : v = !₂[v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      [left; right; right; left; right; left; left; right] <;>
      rw [mem_tetrahedronVertices_iff]
    · left; rw [hv_eq, h0, h1, h2]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; left; rw [hv_eq, h0, h1, h2]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; left; rw [hv_eq, h0, h1, h2]
    · right; right; right; rw [hv_eq, h0, h1, h2]
    · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  rcases hneg_tet with htet | hntet
  · exact tetrahedronVertices_subset_cubeVertices ((mem_tetrahedralGroup3D_iff.mp hg) v htet)
  · have hgv :=
      tetrahedronVertices_subset_cubeVertices ((mem_tetrahedralGroup3D_iff.mp hg) (-v) hntet)
    rw [map_neg] at hgv
    have hc : ∀ w : EuclideanSpace ℝ (Fin 3), -w ∈ cubeVertices → w ∈ cubeVertices := by
      intro w hw; rcases (mem_cubeVertices_iff (-w)).mp hw with ⟨hw0, hw1, hw2⟩
      rw [mem_cubeVertices_iff]
      refine ⟨?_, ?_, ?_⟩
      · rcases hw0 with h | h <;> [right; left] <;> (simp only [PiLp.neg_apply] at h; linarith)
      · rcases hw1 with h | h <;> [right; left] <;> (simp only [PiLp.neg_apply] at h; linarith)
      · rcases hw2 with h | h <;> [right; left] <;> (simp only [PiLp.neg_apply] at h; linarith)
    exact hc (g.1 v) hgv

private def cubeVertFun : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1],
    !₂[-1, 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-1, -1, -1]]

private lemma mem_cubeVertices_iff_exists_fin (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ cubeVertices ↔ ∃ i : Fin 8, cubeVertFun i = v := by
  rw [mem_cubeVertices_iff]
  have hv_eq : v = !₂[v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨1, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨2, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨3, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨4, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨5, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨6, by rw [hv_eq, h0, h1, h2]; rfl⟩
    · exact ⟨7, by rw [hv_eq, h0, h1, h2]; rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [cubeVertFun]

private lemma cubeVertFun_inj : Function.Injective cubeVertFun := by
  intro i j h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  fin_cases i <;> fin_cases j <;> dsimp [cubeVertFun] at h0 h1 h2 <;>
    solve | rfl | norm_num at h0 | norm_num at h1 | norm_num at h2

private lemma oct_stabilizer_eq_tet (g : SO3) (hg : g ∈ octahedralGroup3D)
    (hfix : g.1 !₂[1, 1, 1] ∈ tetrahedronVertices) : g ∈ tetrahedralGroup3D := by
  rw [mem_tetrahedralGroup3D_iff]
  intro v hv
  have h01 : ⟪(!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)), !₂[1, -1, -1]⟫_ℝ = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h02 : ⟪(!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)), !₂[-1, 1, -1]⟫_ℝ = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h03 : ⟪(!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)), !₂[-1, -1, 1]⟫_ℝ = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h_inner_tet (u w : EuclideanSpace ℝ (Fin 3)) (hu : u ∈ tetrahedronVertices)
      (hw : w ∈ cubeVertices) (hip : ⟪u, w⟫_ℝ = -1) : w ∈ tetrahedronVertices := by
    rcases (mem_tetrahedronVertices_iff u).mp hu with rfl | rfl | rfl | rfl <;>
      rcases (mem_cubeVertices_iff w).mp hw with ⟨w0, w1, w2⟩ <;>
      rcases w0 with w0 | w0 <;> rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2
    all_goals
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hip
      simp [w0, w1, w2] at hip
      try norm_num at hip
    all_goals
      have hw_eq : w = !₂[w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
      rw [mem_tetrahedronVertices_iff, hw_eq, w0, w1, w2]
      simp
  rcases (mem_tetrahedronVertices_iff v).mp hv with rfl | rfl | rfl | rfl
  · exact hfix
  · refine h_inner_tet (g.1 !₂[1, 1, 1]) (g.1 !₂[1, -1, -1]) hfix
      (hg _ (tetrahedronVertices_subset_cubeVertices hv)) ?_
    rw [g.1.inner_map_map]; exact h01
  · refine h_inner_tet (g.1 !₂[1, 1, 1]) (g.1 !₂[-1, 1, -1]) hfix
      (hg _ (tetrahedronVertices_subset_cubeVertices hv)) ?_
    rw [g.1.inner_map_map]; exact h02
  · refine h_inner_tet (g.1 !₂[1, 1, 1]) (g.1 !₂[-1, -1, 1]) hfix
      (hg _ (tetrahedronVertices_subset_cubeVertices hv)) ?_
    rw [g.1.inner_map_map]; exact h03

private lemma finite_octahedralGroup3D : Finite octahedralGroup3D := by
  let φ : octahedralGroup3D → Equiv.Perm (Fin 8) := fun g =>
    Equiv.ofBijective
      (fun i => Classical.choose ((mem_cubeVertices_iff_exists_fin _).mp
        (g.2 (cubeVertFun i) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨i, rfl⟩))))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
        have hi := Classical.choose_spec ((mem_cubeVertices_iff_exists_fin _).mp
          (g.2 (cubeVertFun i) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨i, rfl⟩)))
        have hj := Classical.choose_spec ((mem_cubeVertices_iff_exists_fin _).mp
          (g.2 (cubeVertFun j) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨j, rfl⟩)))
        dsimp at hij; rw [hij, hj] at hi
        exact cubeVertFun_inj (g.1.1.injective hi.symm), rfl⟩)
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext; apply Subtype.ext; apply LinearIsometryEquiv.ext; intro w
    have hspan : w = ((w 0 + w 1 + w 2) / 4) • cubeVertFun 0 +
        ((w 0 - w 1 - w 2) / 4) • cubeVertFun 3 +
        ((-w 0 + w 1 - w 2) / 4) • cubeVertFun 5 +
        ((-w 0 - w 1 + w 2) / 4) • cubeVertFun 6 := by
      ext i; fin_cases i <;> simp [cubeVertFun] <;> ring
    have hv (i : Fin 8) : g₁.1.1 (cubeVertFun i) = g₂.1.1 (cubeVertFun i) := by
      have h1 := Classical.choose_spec ((mem_cubeVertices_iff_exists_fin _).mp
        (g₁.2 (cubeVertFun i) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨i, rfl⟩)))
      have h2 := Classical.choose_spec ((mem_cubeVertices_iff_exists_fin _).mp
        (g₂.2 (cubeVertFun i) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨i, rfl⟩)))
      have hc : Classical.choose ((mem_cubeVertices_iff_exists_fin _).mp
          (g₁.2 (cubeVertFun i) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨i, rfl⟩))) =
          Classical.choose ((mem_cubeVertices_iff_exists_fin _).mp
          (g₂.2 (cubeVertFun i) ((mem_cubeVertices_iff_exists_fin _).mpr ⟨i, rfl⟩))) :=
        Equiv.congr_fun h i
      rw [← h1, ← h2, hc]
    rw [hspan]; simp only [map_add, map_smul, hv 0, hv 3, hv 5, hv 6]
  exact Finite.of_injective φ hφ_inj

private lemma card_octahedralGroup3D_le : Nat.card octahedralGroup3D ≤ 24 := by
  have hfin : Finite octahedralGroup3D := finite_octahedralGroup3D
  let d : octahedralGroup3D :=
    ⟨quatToSO3 ⟨dualShift, (mem_unitary_quaternion_iff _).mpr norm_dualShift⟩,
      quatToSO3_dualShift_mem_oct⟩
  let Tsub : Subgroup octahedralGroup3D :=
    tetrahedralGroup3D.subgroupOf octahedralGroup3D
  have htwo_cosets : ∀ g : octahedralGroup3D, g ∈ Tsub ∨ d⁻¹ * g ∈ Tsub := by
    intro g
    by_cases htet : g.1.1 !₂[1, 1, 1] ∈ tetrahedronVertices
    · left; exact oct_stabilizer_eq_tet g.1 g.2 htet
    · right
      have hneg_tet : (-g.1.1 !₂[1, 1, 1]) ∈ tetrahedronVertices := by
        have hcv := g.2 !₂[1, 1, 1] (tetrahedronVertices_subset_cubeVertices
          ((mem_tetrahedronVertices_iff _).mpr (Or.inl rfl)))
        rcases (mem_cubeVertices_iff (g.1.1 !₂[1, 1, 1])).mp hcv with ⟨h0, h1, h2⟩
        have hgeq : g.1.1 !₂[1, 1, 1] = !₂[g.1.1 !₂[1, 1, 1] 0, g.1.1 !₂[1, 1, 1] 1,
            g.1.1 !₂[1, 1, 1] 2] := by ext i; fin_cases i <;> rfl
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; exact htet ((mem_tetrahedronVertices_iff _).mpr
            (Or.inl (by rw [hgeq, h0, h1, h2])))
        · exact (mem_tetrahedronVertices_iff _).mpr
            (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2]))))
        · exact (mem_tetrahedronVertices_iff _).mpr
            (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))))
        · exfalso; exact htet ((mem_tetrahedronVertices_iff _).mpr
            (Or.inr (Or.inl (by rw [hgeq, h0, h1, h2]))))
        · exact (mem_tetrahedronVertices_iff _).mpr
            (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])))
        · exfalso; exact htet ((mem_tetrahedronVertices_iff _).mpr
            (Or.inr (Or.inr (Or.inl (by rw [hgeq, h0, h1, h2])))))
        · exfalso; exact htet ((mem_tetrahedronVertices_iff _).mpr
            (Or.inr (Or.inr (Or.inr (by rw [hgeq, h0, h1, h2])))))
        · exact (mem_tetrahedronVertices_iff _).mpr
            (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))
      have hd_inv_map (w : EuclideanSpace ℝ (Fin 3)) :
          (d⁻¹.1.1 w) = !₂[w 0, w 2, -w 1] := by
        have h2 : (Real.sqrt 2)⁻¹ ^ 2 * 2 = 1 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        apply imToEuclidean3.symm.injective; apply Subtype.ext
        have hd_eq : d⁻¹.1 = quatToSO3 (⟨dualShift,
            (mem_unitary_quaternion_iff _).mpr norm_dualShift⟩⁻¹) := by
          rw [map_inv]; rfl
        rw [hd_eq, coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D,
          coe_imToEuclidean3_symm_apply, coe_imToEuclidean3_symm_apply]
        ext <;> simp [coe_inv_unitary, dualShift_eq_smul]
        · linear_combination w 0 * h2
        · linear_combination w 2 * h2
        · linear_combination -w 1 * h2
      have hmap : (d⁻¹ * g).1.1 !₂[1, 1, 1] ∈ tetrahedronVertices := by
        change d⁻¹.1.1 (g.1.1 !₂[1, 1, 1]) ∈ tetrahedronVertices
        rw [hd_inv_map]
        rcases (mem_tetrahedronVertices_iff (-g.1.1 !₂[1, 1, 1])).mp hneg_tet with h | h | h | h
        · have h0 := congrFun (congrArg WithLp.ofLp h) 0
          have h1 := congrFun (congrArg WithLp.ofLp h) 1
          have h2 := congrFun (congrArg WithLp.ofLp h) 2
          simp only [PiLp.neg_apply] at h0 h1 h2
          dsimp at h0 h1 h2
          rw [mem_tetrahedronVertices_iff]
          exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> dsimp <;> linarith)))
        · have h0 := congrFun (congrArg WithLp.ofLp h) 0
          have h1 := congrFun (congrArg WithLp.ofLp h) 1
          have h2 := congrFun (congrArg WithLp.ofLp h) 2
          simp only [PiLp.neg_apply] at h0 h1 h2
          dsimp at h0 h1 h2
          rw [mem_tetrahedronVertices_iff]
          exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> dsimp <;> linarith)))
        · have h0 := congrFun (congrArg WithLp.ofLp h) 0
          have h1 := congrFun (congrArg WithLp.ofLp h) 1
          have h2 := congrFun (congrArg WithLp.ofLp h) 2
          simp only [PiLp.neg_apply] at h0 h1 h2
          dsimp at h0 h1 h2
          rw [mem_tetrahedronVertices_iff]
          exact Or.inl (by ext i; fin_cases i <;> dsimp <;> linarith)
        · have h0 := congrFun (congrArg WithLp.ofLp h) 0
          have h1 := congrFun (congrArg WithLp.ofLp h) 1
          have h2 := congrFun (congrArg WithLp.ofLp h) 2
          simp only [PiLp.neg_apply] at h0 h1 h2
          dsimp at h0 h1 h2
          rw [mem_tetrahedronVertices_iff]
          exact Or.inr (Or.inl (by ext i; fin_cases i <;> dsimp <;> linarith))
      exact oct_stabilizer_eq_tet (d⁻¹ * g).1 (d⁻¹ * g).2 hmap
  have hquot_le : Nat.card (octahedralGroup3D ⧸ Tsub) ≤ 2 := by
    let f : Bool → octahedralGroup3D ⧸ Tsub :=
      fun b => if b then QuotientGroup.mk 1 else QuotientGroup.mk d
    have hsurj : Function.Surjective f := by
      intro q
      induction q using QuotientGroup.induction_on with | _ g =>
      rcases htwo_cosets g with hg | hdg
      · refine ⟨true, ?_⟩
        change QuotientGroup.mk (1 : octahedralGroup3D) = QuotientGroup.mk g
        rw [QuotientGroup.eq]
        simpa using hg
      · refine ⟨false, ?_⟩
        change QuotientGroup.mk d = QuotientGroup.mk g
        rw [QuotientGroup.eq]
        exact hdg
    have hle := Nat.card_le_card_of_surjective f hsurj
    simpa using hle
  have hTsub_card : Nat.card Tsub = 12 := by
    have heqv : Tsub ≃ tetrahedralGroup3D :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, tetrahedralGroup3D_le_octahedralGroup3D x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heqv, card_tetrahedralGroup3D]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Tsub, hTsub_card]
  omega

/-- Formalization Note Item 3 (group statement): $V_{24} \cup V_{24} = V_{24}$ has 24 elements,
whereas $V_{48} = V_{24} \cup V_{24}'$ has 48 elements and equals $O^*$. -/
theorem errata_v24_union_self_ne_v48 :
    (by classical exact (v24 ∪ v24).card) = 24 ∧ v48.card = 48 ∧
      (by classical exact v24 ∪ v24) ≠ v48 := by
  classical
  refine ⟨by rw [Finset.union_self, card_v24], card_v48, fun h => ?_⟩
  have hc := congrArg Finset.card h
  rw [Finset.union_self, card_v24, card_v48] at hc
  omega

/-- The binary octahedral group $O^* = \mathrm{binaryLift}(\mathrm{octahedralGroup3D})$ coincides
as a set with `v48 = v24 ∪ v24Dual`, and $|O| = 24$, $|O^*| = 48$. -/
theorem mem_binaryLift_octahedralGroup3D_iff (r : unitary ℍ) :
    r ∈ binaryLift octahedralGroup3D ↔ (r : ℍ) ∈ v48 := by
  classical
  let toUnit : {q : ℍ // q ∈ v48} → unitary ℍ := fun q =>
    ⟨q.1, (mem_unitary_quaternion_iff q.1).mpr (norm_eq_one_of_mem_v48 q.2)⟩
  let v48Unit : Finset (unitary ℍ) :=
    v48.attach.map ⟨toUnit, fun _ _ h => Subtype.ext (congrArg (Subtype.val : unitary ℍ → ℍ) h)⟩
  have hv48Unit_card : v48Unit.card = 48 := by
    rw [Finset.card_map, Finset.card_attach, card_v48]
  let d : unitary ℍ := ⟨dualShift, (mem_unitary_quaternion_iff dualShift).mpr norm_dualShift⟩
  have hv48_mem (q : ℍ) (hq : q ∈ v48) :
      ⟨q, (mem_unitary_quaternion_iff q).mpr (norm_eq_one_of_mem_v48 hq)⟩ ∈
        binaryLift octahedralGroup3D := by
    rcases (mem_v48_iff q).mp hq with h24 | h24d
    · exact mem_binaryLift_iff.mpr (tetrahedralGroup3D_le_octahedralGroup3D
        (mem_binaryLift_iff.mp ((mem_binaryLift_tetrahedralGroup3D_iff _).mpr h24)))
    · have hr24 : star dualShift * q ∈ v24 :=
        mul_mem_v24_of_v24Dual (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) h24d
      let r' : unitary ℍ := ⟨star dualShift * q, (mem_unitary_quaternion_iff _).mpr
        (norm_eq_one_of_mem_v24 hr24)⟩
      have hmul : (⟨q, (mem_unitary_quaternion_iff q).mpr (norm_eq_one_of_mem_v48 hq)⟩ :
          unitary ℍ) = d * r' := by
        apply Subtype.ext
        change q = dualShift * (star dualShift * q)
        rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one, one_mul]
      rw [hmul]
      exact (binaryLift octahedralGroup3D).mul_mem
        (mem_binaryLift_iff.mpr quatToSO3_dualShift_mem_oct)
        (mem_binaryLift_iff.mpr (tetrahedralGroup3D_le_octahedralGroup3D
          (mem_binaryLift_iff.mp ((mem_binaryLift_tetrahedralGroup3D_iff _).mpr hr24))))
  have hsub : (v48Unit : Set (unitary ℍ)) ⊆ (binaryLift octahedralGroup3D : Set (unitary ℍ)) := by
    intro u hu
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨⟨q, hq⟩, _, rfl⟩
    exact hv48_mem q hq
  have hfinO : Finite octahedralGroup3D := finite_octahedralGroup3D
  have hfin : Finite (binaryLift octahedralGroup3D) := finite_binaryLift octahedralGroup3D
  let fset : Finset (unitary ℍ) := Set.Finite.toFinset (Set.toFinite (binaryLift octahedralGroup3D))
  have hfset_card : fset.card ≤ 48 := by
    have h48 : Nat.card (binaryLift octahedralGroup3D) ≤ 48 := by
      rw [card_binaryLift]; have := card_octahedralGroup3D_le; omega
    have hfset_eq : Nat.card fset = Nat.card (binaryLift octahedralGroup3D) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
          invFun := fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hfset_eq
    omega
  have heq_set : v48Unit = fset :=
    Finset.eq_of_subset_of_card_le (fun u hu => (Set.Finite.mem_toFinset _).mpr (hsub hu))
      (by omega)
  constructor
  · intro hr
    have hu : r ∈ v48Unit := heq_set ▸ (Set.Finite.mem_toFinset _).mpr hr
    rcases Finset.mem_map.mp hu with ⟨⟨q, hq⟩, _, hqr⟩
    exact (congrArg (Subtype.val : unitary ℍ → ℍ) hqr) ▸ hq
  · intro hr
    have hr' : (⟨(r : ℍ), (mem_unitary_quaternion_iff _).mpr (norm_eq_one_of_mem_v48 hr)⟩ :
        unitary ℍ) = r := Subtype.ext rfl
    exact hr' ▸ hv48_mem (r : ℍ) hr

theorem card_octahedralGroup3D : Nat.card octahedralGroup3D = 24 := by
  have hcard48 : Nat.card (binaryLift octahedralGroup3D) = 48 := by
    classical
    let toUnit : {q : ℍ // q ∈ v48} → unitary ℍ := fun q =>
      ⟨q.1, (mem_unitary_quaternion_iff q.1).mpr (norm_eq_one_of_mem_v48 q.2)⟩
    let v48Unit : Finset (unitary ℍ) :=
      v48.attach.map ⟨toUnit, fun _ _ h => Subtype.ext (congrArg (Subtype.val : unitary ℍ → ℍ) h)⟩
    have hmem (r : unitary ℍ) : r ∈ binaryLift octahedralGroup3D ↔ r ∈ v48Unit := by
      rw [mem_binaryLift_octahedralGroup3D_iff]
      constructor
      · intro hr
        exact Finset.mem_map.mpr ⟨⟨r.1, hr⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro hr
        rcases Finset.mem_map.mp hr with ⟨⟨q, hq⟩, _, hqr⟩
        exact (congrArg (Subtype.val : unitary ℍ → ℍ) hqr) ▸ hq
    have hbij : (binaryLift octahedralGroup3D) ≃ v48Unit :=
      { toFun := fun x => ⟨x.1, (hmem x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (hmem x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_map,
      Finset.card_attach, card_v48]
  have h2 := card_binaryLift octahedralGroup3D
  omega

theorem card_binaryLift_octahedralGroup3D :
    Nat.card (binaryLift octahedralGroup3D) = 48 := by
  rw [card_binaryLift, card_octahedralGroup3D]

/-- The 12 elements of `v24Dual` having nonzero real part ($|\mathrm{re}(q)| = 1/\sqrt{2}$, $q^4
= -1$), which lift the six 4-fold quarter-turn rotations in $O \setminus T$. -/
noncomputable def v24DualQuarterTurns : Finset ℍ :=
  by classical exact v24Dual.filter fun q => q.re ≠ 0

/-- The 12 purely imaginary elements of `v24Dual` ($\mathrm{re}(q) = 0$, $q^2 = -1$), which lift
the six diagonal 2-fold half-turn rotations in $O \setminus T$. -/
noncomputable def v24DualHalfTurns : Finset ℍ :=
  by classical exact v24Dual.filter fun q => q.re = 0

theorem v24DualQuarterTurns_partition :
    Disjoint v24DualQuarterTurns v24DualHalfTurns ∧
      (by classical exact v24DualQuarterTurns ∪ v24DualHalfTurns) = v24Dual := by
  classical
  refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2, ?_⟩
  ext q; simp only [v24DualQuarterTurns, v24DualHalfTurns, Finset.mem_union, Finset.mem_filter]
  tauto

/-- Formalization Note Item 3 (element-classification statement): exactly 12 elements of `v24Dual`
give quarter-turns (order 4 in $\mathrm{SO}(3)$) and the remaining 12 give half-turns (order 2 in
$\mathrm{SO}(3)$). -/
theorem errata_v24Dual_has_halfTurn_not_quarterTurn :
    v24DualQuarterTurns.card = 12 ∧ v24DualHalfTurns.card = 12 ∧
      (∀ q ∈ v24DualQuarterTurns,
        |q.re| = 1 / Real.sqrt 2 ∧ q ^ 4 = -1 ∧
        ∃ hq : q ∈ unitary ℍ, orderOf (quatConjRight ⟨q, hq⟩) = 4) ∧
      (∀ q ∈ v24DualHalfTurns,
        q.re = 0 ∧ q ^ 2 = -1 ∧
        ∃ hq : q ∈ unitary ℍ, orderOf (quatConjRight ⟨q, hq⟩) = 2) := by
  classical
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hqt_mem (q : ℍ) : q ∈ v24DualQuarterTurns ↔
      ∃ (c : Fin 3) (s₀ s₁ : ℝ), (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧
        q = (1 / Real.sqrt 2) • (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c) := by
    simp only [v24DualQuarterTurns, Finset.mem_filter, mem_v24Dual_iff]
    constructor
    · rintro ⟨⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩, hre_ne⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hne
      · exact ⟨0, s₁, s₂, hs₁, hs₂, by simp [quatBasis_def]⟩
      · exact ⟨1, s₁, s₂, hs₁, hs₂, by simp [quatBasis_def]⟩
      · exact ⟨2, s₁, s₂, hs₁, hs₂, by simp [quatBasis_def]⟩
      · exact ⟨0, s₂, s₁, hs₂, hs₁, by simp [quatBasis_def, add_comm]⟩
      · exact absurd rfl hne
      · exfalso; apply hre_ne; simp [quatBasis_def]
      · exfalso; apply hre_ne; simp [quatBasis_def]
      · exact ⟨1, s₂, s₁, hs₂, hs₁, by simp [quatBasis_def, add_comm]⟩
      · exfalso; apply hre_ne; simp [quatBasis_def]
      · exact absurd rfl hne
      · exfalso; apply hre_ne; simp [quatBasis_def]
      · exact ⟨2, s₂, s₁, hs₂, hs₁, by simp [quatBasis_def, add_comm]⟩
      · exfalso; apply hre_ne; simp [quatBasis_def]
      · exfalso; apply hre_ne; simp [quatBasis_def]
      · exact absurd rfl hne
    · rintro ⟨c, s₀, s₁, hs₀, hs₁, rfl⟩
      refine ⟨?_, ?_⟩
      · fin_cases c
        · exact ⟨0, 1, by decide, s₀, s₁, hs₀, hs₁, by simp [quatBasis_def]⟩
        · exact ⟨0, 2, by decide, s₀, s₁, hs₀, hs₁, by simp [quatBasis_def]⟩
        · exact ⟨0, 3, by decide, s₀, s₁, hs₀, hs₁, by simp [quatBasis_def]⟩
      · simp only [Quaternion.re_smul, smul_eq_mul, Quaternion.re_add, Quaternion.re_one,
          mul_one]
        have him : (![qi, qj, qk] c).re = 0 := by fin_cases c <;> simp
        rw [him, mul_zero, add_zero]
        apply mul_ne_zero (one_div_ne_zero hsqrt_ne)
        rcases hs₀ with rfl | rfl <;> norm_num
  let idxQT : Fin 3 × Bool × Bool → ℍ := fun ⟨c, b₀, b₁⟩ =>
    (1 / Real.sqrt 2) • ((if b₀ then (1 : ℝ) else -1) • (1 : ℍ) +
      (if b₁ then (1 : ℝ) else -1) • ![qi, qj, qk] c)
  have hqt_eq : v24DualQuarterTurns = (Finset.univ : Finset (Fin 3 × Bool × Bool)).image idxQT := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, hqt_mem]
    constructor
    · rintro ⟨c, s₀, s₁, hs₀, hs₁, rfl⟩
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
      · exact ⟨⟨c, true, true⟩, by simp [idxQT]⟩
      · exact ⟨⟨c, true, false⟩, by simp [idxQT]⟩
      · exact ⟨⟨c, false, true⟩, by simp [idxQT]⟩
      · exact ⟨⟨c, false, false⟩, by simp [idxQT]⟩
    · rintro ⟨⟨c, b₀, b₁⟩, rfl⟩
      exact ⟨c, _, _, by cases b₀ <;> simp, by cases b₁ <;> simp, rfl⟩
  have hqt_inj : Function.Injective idxQT := by
    rintro ⟨c, b₀, b₁⟩ ⟨c', b₀', b₁'⟩ h
    have hsmul : (if b₀ then (1 : ℝ) else -1) • (1 : ℍ) +
        (if b₁ then (1 : ℝ) else -1) • ![qi, qj, qk] c =
        (if b₀' then (1 : ℝ) else -1) • (1 : ℍ) +
        (if b₁' then (1 : ℝ) else -1) • ![qi, qj, qk] c' := by
      have := congrArg (Real.sqrt 2 • ·) h
      simpa [idxQT, smul_smul, mul_inv_cancel₀ hsqrt_ne] using this
    have hre := congrArg (fun x : ℍ => x.re) hsmul
    have h0 : (![qi, qj, qk] c).re = 0 := by fin_cases c <;> simp
    have h0' : (![qi, qj, qk] c').re = 0 := by fin_cases c' <;> simp
    simp only [Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, Quaternion.re_one, mul_one,
      h0, h0', mul_zero, add_zero] at hre
    have hb0 : b₀ = b₀' := by cases b₀ <;> cases b₀' <;> simp at hre ⊢ <;> norm_num at hre
    subst hb0
    have him : (if b₁ then (1 : ℝ) else -1) • ![qi, qj, qk] c =
        (if b₁' then (1 : ℝ) else -1) • ![qi, qj, qk] c' := by
      have := congrArg (· - (if b₀ then (1 : ℝ) else -1) • (1 : ℍ)) hsmul
      simpa using this
    have hI := congrArg (fun x : ℍ => x.imI) him
    have hJ := congrArg (fun x : ℍ => x.imJ) him
    have hK := congrArg (fun x : ℍ => x.imK) him
    rw [qi_def, qj_def, qk_def] at hI hJ hK
    fin_cases c <;> fin_cases c' <;> cases b₁ <;> cases b₁' <;>
      dsimp at hI hJ hK <;>
      first | rfl | (exfalso; linarith)
  have hqt_card : v24DualQuarterTurns.card = 12 := by
    rw [hqt_eq, Finset.card_image_of_injective _ hqt_inj, Finset.card_univ]
    decide
  have hht_card : v24DualHalfTurns.card = 12 := by
    have hu := congrArg Finset.card v24DualQuarterTurns_partition.2
    rw [Finset.card_union_of_disjoint v24DualQuarterTurns_partition.1, card_v24Dual,
      hqt_card] at hu
    omega
  have hqt_props : ∀ q ∈ v24DualQuarterTurns,
      |q.re| = 1 / Real.sqrt 2 ∧ q ^ 4 = -1 ∧
      ∃ hq : q ∈ unitary ℍ, orderOf (quatConjRight ⟨q, hq⟩) = 4 := by
    intro q hq
    obtain ⟨c, s₀, s₁, hs₀, hs₁, rfl⟩ := (hqt_mem q).mp hq
    have hq_mem : (1 / Real.sqrt 2) • (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c) ∈ v24Dual :=
      (Finset.mem_filter.mp hq).1
    have hq_unit : (1 / Real.sqrt 2) • (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c) ∈ unitary ℍ :=
      (mem_unitary_quaternion_iff _).mpr (norm_eq_one_of_mem_v24Dual hq_mem)
    have him_re : (![qi, qj, qk] c).re = 0 := by fin_cases c <;> simp
    have him_sq : (![qi, qj, qk] c) ^ 2 = -1 := by
      fin_cases c <;> (simp only [sq]; ext <;> simp)
    have hq_re_abs : |((1 / Real.sqrt 2) • (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c)).re| =
        1 / Real.sqrt 2 := by
      simp only [Quaternion.re_smul, smul_eq_mul, Quaternion.re_add, Quaternion.re_one, mul_one,
        him_re, mul_zero, add_zero, abs_mul, abs_one_div, abs_of_pos hsqrt_pos]
      rcases hs₀ with rfl | rfl <;> norm_num
    have hq_sq : ((1 / Real.sqrt 2) • (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c)) ^ 2 =
        (s₀ * s₁) • ![qi, qj, qk] c := by
      rw [sq, smul_mul_smul_comm, h2]
      have hs₀_sq : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
      have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have him_mul : ![qi, qj, qk] c * ![qi, qj, qk] c = -1 := by simpa [sq] using him_sq
      calc
        (1 / 2 : ℝ) • ((s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c) *
            (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c))
            = (1 / 2 : ℝ) • ((s₀ * s₀ - s₁ * s₁) • (1 : ℍ) +
                (2 * (s₀ * s₁)) • ![qi, qj, qk] c) := by
              congr 1
              rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
                smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul, mul_one, him_mul,
                smul_neg, sub_smul, two_mul, add_smul, mul_comm s₁ s₀, sub_eq_add_neg]
              abel
        _ = (s₀ * s₁) • ![qi, qj, qk] c := by
              rw [hs₀_sq, hs₁_sq, sub_self, zero_smul, zero_add, smul_smul]
              have hhalf : (1 / 2 : ℝ) * (2 * (s₀ * s₁)) = s₀ * s₁ := by ring
              rw [hhalf]
    have hq_four : ((1 / Real.sqrt 2) • (s₀ • (1 : ℍ) + s₁ • ![qi, qj, qk] c)) ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hq_sq, smul_pow, him_sq]
      have hsq : (s₀ * s₁) ^ 2 = 1 := by
        rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> norm_num
      rw [hsq, one_smul]
    refine ⟨hq_re_abs, hq_four, hq_unit, ?_⟩
    rw [orderOf_quatConjRight]
    set u : unitary ℍ := ⟨_, hq_unit⟩
    have hu4 : (quatToSO3 u) ^ 4 = 1 := by
      rw [← map_pow]
      have hu4_eq : u ^ 4 = -1 := Subtype.ext hq_four
      rw [hu4_eq]; exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
    have hu2_ne : (quatToSO3 u) ^ 2 ≠ 1 := by
      rw [← map_pow, ne_eq, quatToSO3_eq_one_iff (u ^ 2)]
      have hu2_eq : ((u ^ 2 : unitary ℍ) : ℍ) = (s₀ * s₁) • ![qi, qj, qk] c := hq_sq
      rw [hu2_eq]
      rintro (h1 | hm1)
      · have hre := congrArg (fun x : ℍ => x.re) h1; simp [him_re] at hre
      · have hre := congrArg (fun x : ℍ => x.re) hm1; simp [him_re] at hre
    have hdvd : orderOf (quatToSO3 u) ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hpos : 0 < orderOf (quatToSO3 u) := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf (quatToSO3 u) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hord : orderOf (quatToSO3 u)
    · exfalso; exact hu2_ne (by
        have h1 := orderOf_eq_one_iff.mp hord; rw [h1, one_pow])
    · exfalso; exact hu2_ne (orderOf_dvd_iff_pow_eq_one.mp (hord ▸ dvd_rfl))
    · exfalso; norm_num at hdvd
    · rfl
  have hht_props : ∀ q ∈ v24DualHalfTurns,
      q.re = 0 ∧ q ^ 2 = -1 ∧
      ∃ hq : q ∈ unitary ℍ, orderOf (quatConjRight ⟨q, hq⟩) = 2 := by
    intro q hq
    have hq_mem : q ∈ v24Dual := (Finset.mem_filter.mp hq).1
    have hq_re : q.re = 0 := (Finset.mem_filter.mp hq).2
    have hq_norm : ‖q‖ = 1 := norm_eq_one_of_mem_v24Dual hq_mem
    have hq_sq : q ^ 2 = -1 := (sq_eq_neg_one_iff_re_eq_zero_and_norm_eq_one q).mpr ⟨hq_re, hq_norm⟩
    have hq_unit : q ∈ unitary ℍ := (mem_unitary_quaternion_iff q).mpr hq_norm
    refine ⟨hq_re, hq_sq, hq_unit, ?_⟩
    rw [orderOf_quatConjRight]
    set u : unitary ℍ := ⟨q, hq_unit⟩
    have hu2 : (quatToSO3 u) ^ 2 = 1 := by
      rw [← map_pow]
      have hu2_eq : u ^ 2 = -1 := Subtype.ext hq_sq
      rw [hu2_eq]; exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
    have hu_ne : quatToSO3 u ≠ 1 := by
      rw [ne_eq, quatToSO3_eq_one_iff u]
      rintro (h1 | hm1)
      · have hre := congrArg (fun x : ℍ => x.re) h1; change q.re = 1 at hre; linarith
      · have hre := congrArg (fun x : ℍ => x.re) hm1; change q.re = -1 at hre; linarith
    have hdvd := orderOf_dvd_of_pow_eq_one hu2
    exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left
      (fun h => hu_ne (orderOf_eq_one_iff.mp h))
  exact ⟨hqt_card, hht_card, hqt_props, hht_props⟩

/-- The 288 undirected edges between `v48` vertices generated by left multiplication by the
12 quarter-turn generators in `v24DualQuarterTurns`, realizing the 4-fold rotation graph in
Figure 7 of `arXiv:2602.06095v2`. -/
noncomputable def fourFoldEdges48 : Finset (Sym2 ℍ) :=
  by classical exact (v48 ×ˢ v48).image (fun p => s(p.1, p.2)) |>.filter fun e =>
    ∃ p r : ℍ, e = s(p, r) ∧ p ∈ v48 ∧ r ∈ v48 ∧ p * r⁻¹ ∈ v24DualQuarterTurns

/-- The 576 directed four-fold edges `(p, r)` in `v48 × v48` with `p * r⁻¹ ∈ v24DualQuarterTurns`,
providing a canonical $O^*$-equivariant orientation on `fourFoldEdges48`. -/
noncomputable def directedFourFoldEdges48 : Finset (ℍ × ℍ) :=
  by classical exact (v48 ×ˢ v48).filter fun pr => pr.1 * pr.2⁻¹ ∈ v24DualQuarterTurns

theorem mem_directedFourFoldEdges48_iff {p r : ℍ} :
    (p, r) ∈ directedFourFoldEdges48 ↔ p ∈ v48 ∧ r ∈ v48 ∧ p * r⁻¹ ∈ v24DualQuarterTurns := by
  classical simp [directedFourFoldEdges48, and_assoc]

@[simp, grind =] theorem card_directedFourFoldEdges48 : directedFourFoldEdges48.card = 576 := by
  classical
  let f : ℍ × ℍ → ℍ × ℍ := fun pr => (pr.1 * pr.2, pr.2)
  have heq : (v24DualQuarterTurns ×ˢ v48).image f = directedFourFoldEdges48 := by
    ext ⟨p, r⟩
    simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_directedFourFoldEdges48_iff,
      f]
    constructor
    · rintro ⟨⟨g, y⟩, ⟨hg, hy⟩, h1, rfl⟩
      have h48 : g ∈ v48 := (mem_v48_iff _).mpr (Or.inr (Finset.mem_filter.mp hg).1)
      have hy0 : y ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v48 hy; simp [h0] at hn
      have hp_mem : g * y ∈ v48 := mul_mem_v48 h48 hy
      have hmul_inv : (g * y) * y⁻¹ = g := by rw [mul_assoc, mul_inv_cancel₀ hy0, mul_one]
      rw [← h1]; exact ⟨hp_mem, hy, by rw [hmul_inv]; exact hg⟩
    · rintro ⟨hp, hr, hqt⟩
      have hr0 : r ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v48 hr; simp [h0] at hn
      refine ⟨(p * r⁻¹, r), ⟨hqt, hr⟩, ?_, rfl⟩
      rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  have hinjOn : Set.InjOn f (v24DualQuarterTurns ×ˢ v48 : Finset (ℍ × ℍ)) := by
    rintro ⟨g₁, r₁⟩ h₁ ⟨g₂, r₂⟩ h₂ heq'
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
    simp only [Prod.mk.injEq, f] at heq'
    rcases heq' with ⟨hg_eq, rfl⟩
    have hr1 : r₁ ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v48 h₁.2; simp [h0] at hn
    exact Prod.ext (mul_right_cancel₀ hr1 hg_eq) rfl
  rw [← heq, Finset.card_image_of_injOn hinjOn, Finset.card_product,
    errata_v24Dual_has_halfTurn_not_quarterTurn.1, card_v48]

@[simp, grind =] theorem mem_fourFoldEdges48_iff {p r : ℍ} :
    s(p, r) ∈ fourFoldEdges48 ↔ p ∈ v48 ∧ r ∈ v48 ∧ p * r⁻¹ ∈ v24DualQuarterTurns := by
  classical
  simp only [fourFoldEdges48, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨_, a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hp, hr, hqt⟩
    · exact ⟨hp, hr, hqt⟩
    · refine ⟨hr, hp, ?_⟩
      have hp_inv : p⁻¹ = star p := inv_eq_star_of_mem_v48 hr
      have hr_inv : r⁻¹ = star r := inv_eq_star_of_mem_v48 hp
      have hst : p * r⁻¹ = star (r * p⁻¹) := by rw [hr_inv, hp_inv, star_mul, star_star]
      rw [hst]
      rw [v24DualQuarterTurns, Finset.mem_filter] at hqt ⊢
      have hre_eq : (star (r * p⁻¹)).re = (r * p⁻¹).re := by
        rw [star_eq_two_mul_re_sub]; simp; ring
      exact ⟨star_mem_v24Dual_iff.mpr hqt.1, hre_eq ▸ hqt.2⟩
  · rintro ⟨hp, hr, hqt⟩
    exact ⟨⟨p, r, ⟨hp, hr⟩, Or.inl ⟨rfl, rfl⟩⟩, p, r, Or.inl ⟨rfl, rfl⟩, hp, hr, hqt⟩

@[simp, grind =] theorem card_fourFoldEdges48 : fourFoldEdges48.card = 288 := by
  classical
  let proj : ℍ × ℍ → Sym2 ℍ := fun pr => s(pr.1, pr.2)
  have himg : directedFourFoldEdges48.image proj = fourFoldEdges48 := by
    ext e; induction e using Sym2.ind with | _ p r =>
    simp only [Finset.mem_image, mem_directedFourFoldEdges48_iff, mem_fourFoldEdges48_iff,
      Prod.exists, Sym2.eq_iff, proj]
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hqt⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨ha, hb, hqt⟩
      · exact mem_fourFoldEdges48_iff.mp
          (Sym2.eq_swap (a := a) (b := b) ▸ mem_fourFoldEdges48_iff.mpr ⟨ha, hb, hqt⟩)
    · intro h; exact ⟨p, r, h, Or.inl ⟨rfl, rfl⟩⟩
  have hfiber (e : Sym2 ℍ) (he : e ∈ fourFoldEdges48) :
      (directedFourFoldEdges48.filter fun pr => proj pr = e).card = 2 := by
    induction e using Sym2.ind with | _ p r =>
    obtain ⟨hp, hr, hqt⟩ := mem_fourFoldEdges48_iff.mp he
    have hswap : (r, p) ∈ directedFourFoldEdges48 :=
      mem_directedFourFoldEdges48_iff.mpr (mem_fourFoldEdges48_iff.mp
        (Sym2.eq_swap (a := p) (b := r) ▸ he))
    have hne : (p, r) ≠ (r, p) := by
      intro heq
      have hpr : p = r := (Prod.mk.inj heq).1
      rw [hpr] at hqt
      have hr0 : r ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v48 hr; simp [h0] at hn
      rw [mul_inv_cancel₀ hr0] at hqt
      have h24d := (Finset.mem_filter.mp hqt).1
      have h1_24 : (1 : ℍ) ∈ v24 := (mem_v24_iff _).mpr (Or.inr one_mem_v8)
      exact Finset.disjoint_left.mp disjoint_v24_v24Dual h1_24 h24d
    have hset : (directedFourFoldEdges48.filter fun pr => proj pr = s(p, r)) =
        {(p, r), (r, p)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
        Prod.mk.injEq, proj]
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨mem_directedFourFoldEdges48_iff.mpr ⟨hp, hr, hqt⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hswap, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair hne]
  have hsum : directedFourFoldEdges48.card =
      ∑ e ∈ fourFoldEdges48, (directedFourFoldEdges48.filter fun pr => proj pr = e).card := by
    rw [← himg, Finset.card_eq_sum_card_fiberwise
      (f := proj) (t := directedFourFoldEdges48.image proj)
      (fun x hx => Finset.mem_image_of_mem proj hx)]
  have hconst : ∑ e ∈ fourFoldEdges48,
      (directedFourFoldEdges48.filter fun pr => proj pr = e).card =
      fourFoldEdges48.card * 2 := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hconst, card_directedFourFoldEdges48] at hsum
  omega

/-- Each vertex $r \in V_{48}$ has degree $12$ in `fourFoldEdges48`, and right multiplication by
any $h \in O^*$ preserves `directedFourFoldEdges48` and `fourFoldEdges48`. -/
theorem fourFoldEdges48_degree_and_equivariance {h : ℍ} (hh : h ∈ v48) :
    (by classical exact (v48.filter fun p => s(p, h) ∈ fourFoldEdges48).card) = 12 ∧
    (∀ p r : ℍ, (p, r) ∈ directedFourFoldEdges48 ↔ (p * h, r * h) ∈ directedFourFoldEdges48) ∧
    (∀ p r : ℍ, s(p, r) ∈ fourFoldEdges48 ↔ s(p * h, r * h) ∈ fourFoldEdges48) := by
  classical
  have hh0 : h ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v48 hh; simp [h0] at hn
  have hdeg : (v48.filter fun p => s(p, h) ∈ fourFoldEdges48).card = 12 := by
    have heq : (v48.filter fun p => s(p, h) ∈ fourFoldEdges48) =
        v24DualQuarterTurns.image (· * h) := by
      ext p; simp only [Finset.mem_filter, mem_fourFoldEdges48_iff, Finset.mem_image]
      constructor
      · rintro ⟨hp, _, _, hqt⟩
        refine ⟨p * h⁻¹, hqt, ?_⟩
        rw [mul_assoc, inv_mul_cancel₀ hh0, mul_one]
      · rintro ⟨g, hg, rfl⟩
        have hg48 : g ∈ v48 := (mem_v48_iff _).mpr (Or.inr (Finset.mem_filter.mp hg).1)
        refine ⟨mul_mem_v48 hg48 hh, mul_mem_v48 hg48 hh, hh, ?_⟩
        rwa [mul_assoc, mul_inv_cancel₀ hh0, mul_one]
    rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ hh0),
      errata_v24Dual_has_halfTurn_not_quarterTurn.1]
  have hdir (p r : ℍ) :
      (p, r) ∈ directedFourFoldEdges48 ↔ (p * h, r * h) ∈ directedFourFoldEdges48 := by
    simp only [mem_directedFourFoldEdges48_iff]
    have hinv_h : (r * h)⁻¹ = h⁻¹ * r⁻¹ := mul_inv_rev r h
    have hq_eq : (p * h) * (r * h)⁻¹ = p * r⁻¹ := by
      rw [hinv_h, ← mul_assoc, mul_assoc p h h⁻¹, mul_inv_cancel₀ hh0, mul_one]
    rw [hq_eq]
    constructor
    · rintro ⟨hp, hr, hqt⟩; exact ⟨mul_mem_v48 hp hh, mul_mem_v48 hr hh, hqt⟩
    · rintro ⟨hph, hrh, hqt⟩
      have hh_inv : h⁻¹ ∈ v48 := by
        rw [inv_eq_star_of_mem_v48 hh]
        exact star_mem_v48_iff.mpr hh
      refine ⟨?_, ?_, hqt⟩
      · simpa [mul_assoc, mul_inv_cancel₀ hh0] using mul_mem_v48 hph hh_inv
      · simpa [mul_assoc, mul_inv_cancel₀ hh0] using mul_mem_v48 hrh hh_inv
  have hundir (p r : ℍ) :
      s(p, r) ∈ fourFoldEdges48 ↔ s(p * h, r * h) ∈ fourFoldEdges48 := by
    simp only [mem_fourFoldEdges48_iff, ← mem_directedFourFoldEdges48_iff]
    exact hdir p r
  exact ⟨hdeg, hdir, hundir⟩

/-- The cyclic 3D rotation subgroup $C_n \le \mathrm{SO}(3)$ of order `n` generated by a $2\pi/n$
rotation about a unit imaginary axis `u`. -/
noncomputable def cyclicGroup3DAxis (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (n : ℕ) :
    Subgroup SO3 :=
  Subgroup.zpowers (quatToSO3 (railQuat u hu_re hu_norm (Real.pi / n)))

/-- The standard cyclic 3D rotation subgroup $C_n \le \mathrm{SO}(3)$ about the
$\mathbf{i}$-axis. -/
noncomputable def cyclicGroup3D (n : ℕ) : Subgroup SO3 :=
  cyclicGroup3DAxis qi re_qi norm_qi n

@[simp, grind =] theorem card_cyclicGroup3DAxis {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    Nat.card (cyclicGroup3DAxis u hu_re hu_norm n) = n := by
  rw [cyclicGroup3DAxis, Nat.card_zpowers]
  set r := railQuat u hu_re hu_norm (Real.pi / n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hr_pow_n : r ^ n = -1 := by
    rw [← railQuat_natMul, mul_div_cancel₀ _ hn_ne, railQuat_pi]
  have hpow_n : (quatToSO3 r) ^ n = 1 := by
    rw [← map_pow, hr_pow_n]
    exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
  have hmin : ∀ m : ℕ, 0 < m → m < n → (quatToSO3 r) ^ m ≠ 1 := by
    intro m hm0 hmn h1
    rw [← map_pow, quatToSO3_eq_one_iff] at h1
    have hm_coe : ((r ^ m : unitary ℍ) : ℍ) =
        (railQuat u hu_re hu_norm (m * (Real.pi / n)) : ℍ) := by
      rw [railQuat_natMul]
    have hre : Real.cos ((m : ℝ) * (Real.pi / n)) = 1 ∨
        Real.cos ((m : ℝ) * (Real.pi / n)) = -1 := by
      rcases h1 with h | h <;> [left; right] <;>
        · have hc := congrArg (fun q : ℍ => q.re) (hm_coe.symm.trans h)
          rw [re_railQuat] at hc
          simpa using hc
    have h0_lt : 0 < (m : ℝ) * (Real.pi / n) := by positivity
    have h_lt_pi : (m : ℝ) * (Real.pi / n) < Real.pi := by
      rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hn)]
      have hm_lt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos ((m : ℝ) * (Real.pi / n)) < 1 := by
      have hle : Real.cos ((m : ℝ) * (Real.pi / n)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt h0_lt, le_of_lt h_lt_pi⟩ h0_lt
      simpa using hle
    have hcos_gt : -1 < Real.cos ((m : ℝ) * (Real.pi / n)) := by
      have hlt : Real.cos Real.pi < Real.cos ((m : ℝ) * (Real.pi / n)) :=
        Real.strictAntiOn_cos ⟨le_of_lt h0_lt, le_of_lt h_lt_pi⟩
          ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩ h_lt_pi
      simpa using hlt
    rcases hre with h | h <;> linarith
  exact (orderOf_eq_iff hn).mpr ⟨hpow_n, fun m hm hpos => hmin m hpos hm⟩

@[simp, grind =] theorem card_cyclicGroup3D {n : ℕ} (hn : 0 < n) :
    Nat.card (cyclicGroup3D n) = n :=
  card_cyclicGroup3DAxis re_qi norm_qi hn

theorem card_binaryLift_cyclicGroup3DAxis {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    Nat.card (binaryLift (cyclicGroup3DAxis u hu_re hu_norm n)) = 2 * n := by
  rw [card_binaryLift, card_cyclicGroup3DAxis hu_re hu_norm hn]

theorem binaryLift_cyclicGroup3DAxis_eq_zpowers {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    binaryLift (cyclicGroup3DAxis u hu_re hu_norm n) =
      Subgroup.zpowers (railQuat u hu_re hu_norm (Real.pi / n)) := by
  set r := railQuat u hu_re hu_norm (Real.pi / n)
  have hsub : Subgroup.zpowers r ≤ binaryLift (cyclicGroup3DAxis u hu_re hu_norm n) := by
    rw [Subgroup.zpowers_le, mem_binaryLift_iff]
    exact Subgroup.mem_zpowers (quatToSO3 r)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hr_pow_n : r ^ n = -1 := by
    rw [← railQuat_natMul, mul_div_cancel₀ _ hn_ne, railQuat_pi]
  have hr_pow_2n : r ^ (2 * n) = 1 := by
    rw [mul_comm 2 n, pow_mul, hr_pow_n, neg_one_sq]
  have hmin : ∀ m : ℕ, 0 < m → m < 2 * n → r ^ m ≠ 1 := by
    intro m hm0 hm2n hm1
    have hre : Real.cos ((m : ℝ) * (Real.pi / n)) = 1 := by
      have hc := congrArg (fun q : ℍ => q.re) (congrArg Subtype.val hm1)
      rw [← railQuat_natMul, re_railQuat] at hc
      simpa using hc
    have h0_lt : 0 < (m : ℝ) * (Real.pi / n) := by positivity
    rcases le_or_gt (m : ℝ) n with hmn | hmn
    · have hle_pi : (m : ℝ) * (Real.pi / n) ≤ Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [Real.pi_pos]
      have hlt : Real.cos ((m : ℝ) * (Real.pi / n)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt h0_lt, hle_pi⟩ h0_lt
      simp only [Real.cos_zero] at hlt
      linarith
    · have hgt_pi : Real.pi < (m : ℝ) * (Real.pi / n) := by
        rw [mul_div_assoc', lt_div_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [Real.pi_pos]
      have h_lt_2pi : (m : ℝ) * (Real.pi / n) < 2 * Real.pi := by
        rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hn)]
        have hm_lt : (m : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hm2n
        push_cast at hm_lt
        nlinarith [Real.pi_pos]
      have hneg_lt : Real.cos (2 * Real.pi - (m : ℝ) * (Real.pi / n)) =
          Real.cos ((m : ℝ) * (Real.pi / n)) := by
        rw [Real.cos_two_pi_sub]
      have hd0 : 0 < 2 * Real.pi - (m : ℝ) * (Real.pi / n) := by linarith
      have hdpi : 2 * Real.pi - (m : ℝ) * (Real.pi / n) < Real.pi := by linarith
      have hlt : Real.cos (2 * Real.pi - (m : ℝ) * (Real.pi / n)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hd0, le_of_lt hdpi⟩ hd0
      simp only [Real.cos_zero] at hlt
      linarith
  have hord : orderOf r = 2 * n := (orderOf_eq_iff (by omega)).mpr
    ⟨hr_pow_2n, fun m hm hpos => hmin m hpos hm⟩
  have hcard_z : Nat.card (Subgroup.zpowers r) = 2 * n := by
    rw [Nat.card_zpowers, hord]
  have hcard_b : Nat.card (binaryLift (cyclicGroup3DAxis u hu_re hu_norm n)) = 2 * n :=
    card_binaryLift_cyclicGroup3DAxis hu_re hu_norm hn
  have hfin_z : Finite (Subgroup.zpowers r) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_z]; omega)
  have hfin_b : Finite (binaryLift (cyclicGroup3DAxis u hu_re hu_norm n)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_b]; omega)
  exact (Subgroup.eq_of_le_of_card_ge (H := Subgroup.zpowers r) hsub
    (by rw [hcard_b, hcard_z])).symm

end Papers.arxiv_2602_06095
