module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Gerrity, Ivan Soprunov, "On the
   discrete Heine-Shephard problem for four lattice polygons", arXiv:2602.16104,
   https://arxiv.org/abs/2602.16104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16104.LatticeWidth
public import Papers.arxiv_2602_16104.QuadForms

/-!
# Triangle Mixed Area Formula, Example 2.1, and Proposition 2.2

This module proves the normalized outer-normal formula `normMixedArea_latticeTriangle` for any
positively oriented nondegenerate lattice triangle, Example 2.1 (`example_2_1`), and
Proposition 2.2 (`P:two-instances`) from Section 2 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `normMixedArea_latticeTriangle`: normalized outer-normal formula `(2.4)` on triangles.
- `example_2_1`: Section 2 Example (`V(unitSquare2, conv {(0,0),(0,2),(3,3)}) = 6`).
- `normMixedArea_latticePolygon_latticeSeg`: Proposition 2.2(1) (`V(P, I) = w_u(P) Vol_1(I)`).
- `stdSimplex2_eq_set`, `normMixedArea_stdSimplex2_eq_min_dilate`: Proposition 2.2(2)
  (`V(P, Δ_2) = min {δ | ∃ b, b + P ⊆ δ Δ_2}`).

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 2: `example_2_1`,
  `normMixedArea_latticePolygon_latticeSeg`, `normMixedArea_stdSimplex2_eq_min_dilate`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Triangle mixed area formula, Example 2.1, and Proposition 2.2 -/

private lemma triangle_edge_outer_normal_data (p q r : Fin 2 → ℤ)
    (hdet : 0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) :
    ∃ u : Fin 2 → ℤ, LatticePolytope.IsPrimitiveVec u ∧
      (p 0 * u 0 + p 1 * u 1 = q 0 * u 0 + q 1 * u 1) ∧
      (r 0 * u 0 + r 1 * u 1 < p 0 * u 0 + p 1 * u 1) ∧
      ((latticeSegLength (latticeSeg p q) : ℤ) • u = ![q 1 - p 1, p 0 - q 0]) ∧
      outerSupportFace (AlgebraicGeometry.latticePolytope ({p, q, r} : Finset _)) u =
        latticeSeg p q := by
  let n : Fin 2 → ℤ := ![q 1 - p 1, p 0 - q 0]
  have hn_ne : n ≠ 0 := by
    intro h0
    have h0' : q 1 - p 1 = 0 := congrFun h0 0
    have h1' : p 0 - q 0 = 0 := congrFun h0 1
    have hq0 : q 0 - p 0 = 0 := by omega
    rw [hq0, h0', zero_mul, zero_mul, sub_self] at hdet
    exact lt_irrefl 0 hdet
  obtain ⟨g, u, hg_pos, hu, hnu, _⟩ := LatticePolytope.exists_primitiveVec_direction hn_ne
  have hn0 : q 1 - p 1 = (g : ℤ) * u 0 := by
    simpa [n, Matrix.cons_val_zero] using congrFun hnu 0
  have hn1 : p 0 - q 0 = (g : ℤ) * u 1 := by
    simpa [n, Matrix.cons_val_one] using congrFun hnu 1
  have hpu_qu : p 0 * u 0 + p 1 * u 1 = q 0 * u 0 + q 1 * u 1 := by
    have hdiff : (g : ℤ) * ((q 0 - p 0) * u 0 + (q 1 - p 1) * u 1) = 0 := by
      calc (g : ℤ) * ((q 0 - p 0) * u 0 + (q 1 - p 1) * u 1)
          = (q 0 - p 0) * ((g : ℤ) * u 0) + (q 1 - p 1) * ((g : ℤ) * u 1) := by ring
        _ = (q 0 - p 0) * (q 1 - p 1) + (q 1 - p 1) * (p 0 - q 0) := by rw [← hn0, ← hn1]
        _ = 0 := by ring
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hg0
    linarith
  have hru_lt : r 0 * u 0 + r 1 * u 1 < p 0 * u 0 + p 1 * u 1 := by
    have hmul : (g : ℤ) * ((p 0 * u 0 + p 1 * u 1) - (r 0 * u 0 + r 1 * u 1)) =
        (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
      calc (g : ℤ) * ((p 0 * u 0 + p 1 * u 1) - (r 0 * u 0 + r 1 * u 1))
          = (p 0 - r 0) * ((g : ℤ) * u 0) + (p 1 - r 1) * ((g : ℤ) * u 1) := by ring
        _ = (p 0 - r 0) * (q 1 - p 1) + (p 1 - r 1) * (p 0 - q 0) := by rw [← hn0, ← hn1]
        _ = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by ring
    have hpos_g : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
    have hpos_mul : 0 < (g : ℤ) * ((p 0 * u 0 + p 1 * u 1) - (r 0 * u 0 + r 1 * u 1)) := by
      rw [hmul]; exact hdet
    nlinarith
  have hg_len : latticeSegLength (latticeSeg p q) = g := by
    rw [latticeSegLength_latticeSeg]
    have hg_n : Int.gcd (n 0) (n 1) = g := by
      have hn0' : n 0 = (g : ℤ) * u 0 := hn0
      have hn1' : n 1 = (g : ℤ) * u 1 := hn1
      rw [hn0', hn1', Int.gcd_mul_left, Int.natAbs_natCast, int_gcd_eq_of_isPrimitiveVec hu,
        mul_one]
    rw [← hg_n]
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Int.gcd_comm, ← Int.gcd_neg]
    congr 2; ring
  have hface : outerSupportFace (AlgebraicGeometry.latticePolytope ({p, q, r} : Finset _)) u =
      latticeSeg p q := by
    have hS : ({p, q, r} : Finset (Fin 2 → ℤ)).Nonempty := ⟨p, by simp⟩
    rw [outerSupportFace_latticePolytope_eq hS u, latticeSeg_eq_latticePolytope]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have hsup : ({p, q, r} : Finset (Fin 2 → ℤ)).sup' hS (fun w ↦ w 0 * u 0 + w 1 * u 1) =
        p 0 * u 0 + p 1 * u 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_)
        (Finset.le_sup' (fun w : Fin 2 → ℤ ↦ w 0 * u 0 + w 1 * u 1) (by simp))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> linarith
    rw [hsup]
    constructor
    · rintro ⟨rfl | rfl | rfl, _⟩
      · left; rfl
      · right; rfl
      · exfalso; linarith
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), hpu_qu.symm⟩
  exact ⟨u, hu, hpu_qu, hru_lt, by rw [hg_len]; exact hnu.symm, hface⟩

/-- Normalized outer-normal formula `(2.4)` for any positively oriented nondegenerate lattice
triangle `conv {a, b, c}`. -/
theorem normMixedArea_latticeTriangle {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P)
    {a b c : Fin 2 → ℤ} (hdet : 0 < Polygon.intDet2 (b - a) (c - a)) :
    normMixedArea P (AlgebraicGeometry.latticePolytope ({a, b, c} : Finset (Fin 2 → ℤ))) =
      supportVal P (AlgebraicGeometry.intToEuclidean 2 ![b 1 - a 1, a 0 - b 0]) +
        supportVal P (AlgebraicGeometry.intToEuclidean 2 ![c 1 - b 1, b 0 - c 0]) +
        supportVal P (AlgebraicGeometry.intToEuclidean 2 ![a 1 - c 1, c 0 - a 0]) := by
  classical
  have hdet1 : 0 < (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
    simpa [Polygon.intDet2_def] using hdet
  have hdet2 : 0 < (c 0 - b 0) * (a 1 - b 1) - (c 1 - b 1) * (a 0 - b 0) := by linarith
  have hdet3 : 0 < (a 0 - c 0) * (b 1 - c 1) - (a 1 - c 1) * (b 0 - c 0) := by linarith
  obtain ⟨u₁, hu₁, hu₁_eq, hu₁_lt, hu₁_n, hu₁_f⟩ := triangle_edge_outer_normal_data a b c hdet1
  obtain ⟨u₂, hu₂, hu₂_eq, hu₂_lt, hu₂_n, hu₂_f⟩ := triangle_edge_outer_normal_data b c a hdet2
  obtain ⟨u₃, hu₃, hu₃_eq, hu₃_lt, hu₃_n, hu₃_f⟩ := triangle_edge_outer_normal_data c a b hdet3
  have hab_ne : a ≠ b := fun h ↦ by subst h; simp at hdet1
  have hbc_ne : b ≠ c := fun h ↦ by subst h; simp at hdet2
  have hca_ne : c ≠ a := fun h ↦ by subst h; simp at hdet3
  have hS_eq2 : ({b, c, a} : Finset (Fin 2 → ℤ)) = {a, b, c} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hS_eq3 : ({c, a, b} : Finset (Fin 2 → ℤ)) = {a, b, c} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hS_eq2] at hu₂_f
  rw [hS_eq3] at hu₃_f
  let S : Finset (Fin 2 → ℤ) := {a, b, c}
  have hS : S.Nonempty := ⟨a, by simp [S]⟩
  let Q := AlgebraicGeometry.latticePolytope S
  have hQ : IsLatticePolygon Q := isLatticePolygon_latticePolytope hS
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    have hc_in : AlgebraicGeometry.intToEuclidean 2 c ∈ outerSupportFace Q u₁ := by
      rw [heq, hu₂_f, latticeSeg_eq_latticePolytope]
      exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp)
    rw [hu₁_f, latticeSeg_eq_latticePolytope] at hc_in
    have hsup : ∀ x ∈ convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' ({a, b} : Set _)),
        inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u₁) =
          ((a 0 * u₁ 0 + a 1 * u₁ 1 : ℤ) : ℝ) := by
      intro x hx
      change x ∈ {y : EuclideanSpace ℝ (Fin 2) |
        inner ℝ y (AlgebraicGeometry.intToEuclidean 2 u₁) =
          ((a 0 * u₁ 0 + a 1 * u₁ 1 : ℤ) : ℝ)}
      refine convexHull_min ?_ (fun p hp q hq s t _ _ hst ↦ ?_) hx
      · rintro _ ⟨z, hz, rfl⟩
        rw [Set.mem_ofPred_eq]
        rcases hz with hz_eq | hz_eq
        · rw [hz_eq, inner_intToEuclidean_fin2]
        · rw [hz_eq, inner_intToEuclidean_fin2, hu₁_eq]
      · simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hp hq ⊢
        rw [hp, hq, ← add_mul, hst, one_mul]
    have hc' : AlgebraicGeometry.intToEuclidean 2 c ∈
        convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' ({a, b} : Set (Fin 2 → ℤ))) := by
      simpa [AlgebraicGeometry.latticePolytope_def] using hc_in
    have hbad := hsup _ hc'
    rw [inner_intToEuclidean_fin2] at hbad
    have hbadZ : c 0 * u₁ 0 + c 1 * u₁ 1 = a 0 * u₁ 0 + a 1 * u₁ 1 := by exact_mod_cast hbad
    linarith
  have hu₁₃ : u₁ ≠ u₃ := by
    intro heq
    have hc_in : AlgebraicGeometry.intToEuclidean 2 c ∈ outerSupportFace Q u₁ := by
      rw [heq, hu₃_f, latticeSeg_eq_latticePolytope]
      exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp)
    rw [hu₁_f, latticeSeg_eq_latticePolytope] at hc_in
    have hsup : ∀ x ∈ convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' ({a, b} : Set _)),
        inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u₁) =
          ((a 0 * u₁ 0 + a 1 * u₁ 1 : ℤ) : ℝ) := by
      intro x hx
      change x ∈ {y : EuclideanSpace ℝ (Fin 2) |
        inner ℝ y (AlgebraicGeometry.intToEuclidean 2 u₁) =
          ((a 0 * u₁ 0 + a 1 * u₁ 1 : ℤ) : ℝ)}
      refine convexHull_min ?_ (fun p hp q hq s t _ _ hst ↦ ?_) hx
      · rintro _ ⟨z, hz, rfl⟩
        rw [Set.mem_ofPred_eq]
        rcases hz with hz_eq | hz_eq
        · rw [hz_eq, inner_intToEuclidean_fin2]
        · rw [hz_eq, inner_intToEuclidean_fin2, hu₁_eq]
      · simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hp hq ⊢
        rw [hp, hq, ← add_mul, hst, one_mul]
    have hc' : AlgebraicGeometry.intToEuclidean 2 c ∈
        convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' ({a, b} : Set (Fin 2 → ℤ))) := by
      simpa [AlgebraicGeometry.latticePolytope_def] using hc_in
    have hbad := hsup _ hc'
    rw [inner_intToEuclidean_fin2] at hbad
    have hbadZ : c 0 * u₁ 0 + c 1 * u₁ 1 = a 0 * u₁ 0 + a 1 * u₁ 1 := by exact_mod_cast hbad
    linarith
  have hu₂₃ : u₂ ≠ u₃ := by
    intro heq
    have ha_in : AlgebraicGeometry.intToEuclidean 2 a ∈ outerSupportFace Q u₂ := by
      rw [heq, hu₃_f, latticeSeg_eq_latticePolytope]
      exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp)
    rw [hu₂_f, latticeSeg_eq_latticePolytope] at ha_in
    have hsup : ∀ x ∈ convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' ({b, c} : Set _)),
        inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u₂) =
          ((b 0 * u₂ 0 + b 1 * u₂ 1 : ℤ) : ℝ) := by
      intro x hx
      change x ∈ {y : EuclideanSpace ℝ (Fin 2) |
        inner ℝ y (AlgebraicGeometry.intToEuclidean 2 u₂) =
          ((b 0 * u₂ 0 + b 1 * u₂ 1 : ℤ) : ℝ)}
      refine convexHull_min ?_ (fun p hp q hq s t _ _ hst ↦ ?_) hx
      · rintro _ ⟨z, hz, rfl⟩
        rw [Set.mem_ofPred_eq]
        rcases hz with hz_eq | hz_eq
        · rw [hz_eq, inner_intToEuclidean_fin2]
        · rw [hz_eq, inner_intToEuclidean_fin2, hu₂_eq]
      · simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hp hq ⊢
        rw [hp, hq, ← add_mul, hst, one_mul]
    have ha' : AlgebraicGeometry.intToEuclidean 2 a ∈
        convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' ({b, c} : Set (Fin 2 → ℤ))) := by
      simpa [AlgebraicGeometry.latticePolytope_def] using ha_in
    have hbad := hsup _ ha'
    rw [inner_intToEuclidean_fin2] at hbad
    have hbadZ : a 0 * u₂ 0 + a 1 * u₂ 1 = b 0 * u₂ 0 + b 1 * u₂ 1 := by exact_mod_cast hbad
    linarith
  have hU : primitiveOuterNormals Q = {u₁, u₂, u₃} := by
    ext v
    rw [mem_primitiveOuterNormals_iff hQ, outerSupportFace_latticePolytope_eq hS v,
      nontrivial_latticePolytope_iff]
    constructor
    · rintro ⟨hv, p, hp, q, hq, hpq⟩
      rw [Finset.mem_filter] at hp hq
      have hp_ge : ∀ w ∈ S, w 0 * v 0 + w 1 * v 1 ≤ p 0 * v 0 + p 1 * v 1 := fun w hw ↦
        hp.2.symm ▸ Finset.le_sup' (fun z ↦ z 0 * v 0 + z 1 * v 1) hw
      have heq_pq : p 0 * v 0 + p 1 * v 1 = q 0 * v 0 + q 1 * v 1 := hp.2.trans hq.2.symm
      have check_edge : ∀ x₁ x₂ x₃ : Fin 2 → ℤ, ∀ ux : Fin 2 → ℤ,
          x₁ ≠ x₂ → LatticePolytope.IsPrimitiveVec ux →
          (x₁ 0 * ux 0 + x₁ 1 * ux 1 = x₂ 0 * ux 0 + x₂ 1 * ux 1) →
          (x₃ 0 * ux 0 + x₃ 1 * ux 1 < x₁ 0 * ux 0 + x₁ 1 * ux 1) →
          x₁ 0 * v 0 + x₁ 1 * v 1 = x₂ 0 * v 0 + x₂ 1 * v 1 →
          x₃ 0 * v 0 + x₃ 1 * v 1 ≤ x₁ 0 * v 0 + x₁ 1 * v 1 → v = ux := by
        intro x₁ x₂ x₃ ux hx12 hux hux_eq hux_lt hv_eq hv_le
        have hdet_u : ux 0 * v 1 - ux 1 * v 0 = 0 := by
          have hdx : (x₂ 0 - x₁ 0) * ux 0 + (x₂ 1 - x₁ 1) * ux 1 = 0 := by linarith
          have hdv : (x₂ 0 - x₁ 0) * v 0 + (x₂ 1 - x₁ 1) * v 1 = 0 := by linarith
          have h1 : (x₂ 0 - x₁ 0) * (ux 0 * v 1 - ux 1 * v 0) = 0 := by
            linear_combination v 1 * hdx - ux 1 * hdv
          have h2 : (x₂ 1 - x₁ 1) * (ux 0 * v 1 - ux 1 * v 0) = 0 := by
            linear_combination -v 0 * hdx + ux 0 * hdv
          by_contra hne
          have h00 := (mul_eq_zero.mp h1).resolve_right hne
          have h11 := (mul_eq_zero.mp h2).resolve_right hne
          exact hx12 (funext fun i ↦ by fin_cases i <;> [exact (sub_eq_zero.mp h00).symm;
            exact (sub_eq_zero.mp h11).symm])
        rcases int_prim_eq_or_neg_of_det_zero hux hv hdet_u with rfl | rfl
        · rfl
        · exfalso
          simp only [Pi.neg_apply, mul_neg] at hv_le
          linarith
      have hpS := hp.1; have hqS := hq.1
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpS hqS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hpS with hp_eq | hp_eq | hp_eq <;> rcases hqS with hq_eq | hq_eq | hq_eq <;>
        (rw [hp_eq] at heq_pq hp_ge hpq; rw [hq_eq] at heq_pq hpq)
      · exact absurd rfl hpq
      · exact Or.inl (check_edge a b c u₁ hab_ne hu₁ hu₁_eq hu₁_lt heq_pq (hp_ge c (by simp [S])))
      · exact Or.inr (Or.inr (check_edge c a b u₃ hca_ne hu₃ hu₃_eq hu₃_lt heq_pq.symm
          (by linarith [hp_ge b (by simp [S])])))
      · exact Or.inl (check_edge a b c u₁ hab_ne hu₁ hu₁_eq hu₁_lt heq_pq.symm
          (by linarith [hp_ge c (by simp [S])]))
      · exact absurd rfl hpq
      · exact Or.inr (Or.inl (check_edge b c a u₂ hbc_ne hu₂ hu₂_eq hu₂_lt heq_pq
          (hp_ge a (by simp [S]))))
      · exact Or.inr (Or.inr (check_edge c a b u₃ hca_ne hu₃ hu₃_eq hu₃_lt heq_pq
          (hp_ge b (by simp [S]))))
      · exact Or.inr (Or.inl (check_edge b c a u₂ hbc_ne hu₂ hu₂_eq hu₂_lt heq_pq.symm
          (by linarith [hp_ge a (by simp [S])])))
      · exact absurd rfl hpq
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have mk_mem : ∀ x₁ x₂ x₃ ux : Fin 2 → ℤ, x₁ ∈ S → x₂ ∈ S → x₁ ≠ x₂ →
          LatticePolytope.IsPrimitiveVec ux →
          (x₁ 0 * ux 0 + x₁ 1 * ux 1 = x₂ 0 * ux 0 + x₂ 1 * ux 1) →
          (x₃ 0 * ux 0 + x₃ 1 * ux 1 < x₁ 0 * ux 0 + x₁ 1 * ux 1) →
          S = {x₁, x₂, x₃} →
          LatticePolytope.IsPrimitiveVec ux ∧
            ∃ p ∈ S.filter (fun z ↦ z 0 * ux 0 + z 1 * ux 1 =
              S.sup' hS (fun w : Fin 2 → ℤ ↦ w 0 * ux 0 + w 1 * ux 1)),
            ∃ q ∈ S.filter (fun z ↦ z 0 * ux 0 + z 1 * ux 1 =
              S.sup' hS (fun w : Fin 2 → ℤ ↦ w 0 * ux 0 + w 1 * ux 1)), p ≠ q := by
        intro x₁ x₂ x₃ ux hx1 hx2 hx12 hux hux_eq hux_lt hSxyz
        have hsup : S.sup' hS (fun z ↦ z 0 * ux 0 + z 1 * ux 1) = x₁ 0 * ux 0 + x₁ 1 * ux 1 := by
          refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_)
            (Finset.le_sup' (fun z : Fin 2 → ℤ ↦ z 0 * ux 0 + z 1 * ux 1) hx1)
          rw [hSxyz] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> linarith
        refine ⟨hux, x₁, Finset.mem_filter.mpr ⟨hx1, hsup.symm⟩,
          x₂, Finset.mem_filter.mpr ⟨hx2, hux_eq.symm.trans hsup.symm⟩, hx12⟩
      rcases hv with hv_eq | hv_eq | hv_eq
      · rw [hv_eq]
        exact mk_mem a b c u₁ (by simp [S]) (by simp [S]) hab_ne hu₁ hu₁_eq hu₁_lt rfl
      · rw [hv_eq]
        exact mk_mem b c a u₂ (by simp [S]) (by simp [S]) hbc_ne hu₂ hu₂_eq hu₂_lt hS_eq2.symm
      · rw [hv_eq]
        exact mk_mem c a b u₃ (by simp [S]) (by simp [S]) hca_ne hu₃ hu₃_eq hu₃_lt hS_eq3.symm
  rw [normMixedArea_eq_sum_supportVal_normalized_latticePolygon hP hQ, hU,
    Finset.sum_insert (by simp [hu₁₂, hu₁₃]), Finset.sum_insert (by simp [hu₂₃]),
    Finset.sum_singleton, hu₁_f, hu₂_f, hu₃_f, hu₁_n, hu₂_n, hu₃_n]
  ring

/-- Example 2.1: normalized mixed area of `unitSquare2` and
`conv {(0,0), (0,2), (3,3)}` equals `6`. -/
theorem example_2_1 :
    let Q := AlgebraicGeometry.latticePolytope ({![0, 0], ![0, 2], ![3, 3]} : Finset (Fin 2 → ℤ))
    normMixedArea unitSquare2 Q = 6 := by
  have heqS : ({![0, 0], ![0, 2], ![3, 3]} : Finset (Fin 2 → ℤ)) =
      {![0, 0], ![3, 3], ![0, 2]} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  dsimp only
  rw [heqS, normMixedArea_latticeTriangle isLatticePolygon_unitSquare2
    (by rw [Polygon.intDet2_def]; decide)]
  rw [unitSquare2_def, supportVal_latticePolytope ⟨![0, 0], by simp⟩,
    supportVal_latticePolytope ⟨![0, 0], by simp⟩,
    supportVal_latticePolytope ⟨![0, 0], by simp⟩]
  have h1 : Finset.sup' ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))
      ⟨![0, 0], by simp⟩ (fun z ↦ z 0 * ![3, -3] 0 + z 1 * ![3, -3] 1) = 3 := by decide
  have h2 : Finset.sup' ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))
      ⟨![0, 0], by simp⟩ (fun z ↦ z 0 * ![-1, 3] 0 + z 1 * ![-1, 3] 1) = 3 := by decide
  have h3 : Finset.sup' ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))
      ⟨![0, 0], by simp⟩ (fun z ↦ z 0 * ![-2, 0] 0 + z 1 * ![-2, 0] 1) = 0 := by decide
  norm_num [show ![(3 : ℤ) - 0, 0 - 3] = ![3, -3] by decide,
    show ![(2 : ℤ) - 3, 3 - 0] = ![-1, 3] by decide,
    show ![(0 : ℤ) - 2, 0 - 0] = ![-2, 0] by decide, h1, h2, h3]

/-- Proposition 2.2 (1): normalized mixed area with a lattice segment `I` equals
`dirLatticeWidth u P * latticeSegLength I` for any primitive `u` orthogonal to `I`. -/
theorem normMixedArea_latticePolygon_latticeSeg {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) {a b u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    (horth : (b 0 - a 0) * u 0 + (b 1 - a 1) * u 1 = 0) :
    normMixedArea P (latticeSeg a b) =
      dirLatticeWidth u P * (latticeSegLength (latticeSeg a b) : ℝ) := by
  by_cases hab : a = b
  · subst hab
    have hzero : normMixedArea P (latticeSeg a a) = 0 :=
      (normMixedArea_eq_zero_iff_latticePolygon hP (isLatticePolygon_latticeSeg a a)).mpr
        (Or.inr (Or.inl ⟨a, by rw [latticeSeg_def, segment_same]⟩))
    rw [hzero, latticeSegLength_latticeSeg]; simp
  · classical
    have hI := isLatticePolygon_latticeSeg a b
    have hS : ({a, b} : Finset (Fin 2 → ℤ)).Nonempty := ⟨a, Finset.mem_insert_self a {b}⟩
    have hU : primitiveOuterNormals (latticeSeg a b) = {u, -u} := by
      ext v
      rw [mem_primitiveOuterNormals_iff hI, latticeSeg_eq_latticePolytope,
        outerSupportFace_latticePolytope_eq hS v, nontrivial_latticePolytope_iff]
      constructor
      · rintro ⟨hv, p, hp, q, hq, hpq⟩
        rw [Finset.mem_filter] at hp hq
        have heq_pq : p 0 * v 0 + p 1 * v 1 = q 0 * v 0 + q 1 * v 1 := hp.2.trans hq.2.symm
        have hpS := hp.1; have hqS := hq.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS hqS
        have hv_orth : (b 0 - a 0) * v 0 + (b 1 - a 1) * v 1 = 0 := by
          rcases hpS with hp_eq | hp_eq <;> rcases hqS with hq_eq | hq_eq <;>
            rw [hp_eq, hq_eq] at heq_pq hpq
          · exact absurd rfl hpq
          · linarith
          · linarith
          · exact absurd rfl hpq
        have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by
          have h1 : (b 0 - a 0) * (u 0 * v 1 - u 1 * v 0) = 0 := by
            linear_combination v 1 * horth - u 1 * hv_orth
          have h2 : (b 1 - a 1) * (u 0 * v 1 - u 1 * v 0) = 0 := by
            linear_combination -v 0 * horth + u 0 * hv_orth
          by_contra hne
          have hb0 := (mul_eq_zero.mp h1).resolve_right hne
          have hb1 := (mul_eq_zero.mp h2).resolve_right hne
          exact hab (funext fun i ↦ by fin_cases i <;> [exact (sub_eq_zero.mp hb0).symm;
            exact (sub_eq_zero.mp hb1).symm])
        simpa [Finset.mem_insert, Finset.mem_singleton, or_comm] using
          int_prim_eq_or_neg_of_det_zero hu hv hdet
      · intro hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine ⟨hu, a, ?_, b, ?_, hab⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self a {b},
              (le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_)
                (Finset.le_sup' (fun w : Fin 2 → ℤ ↦ w 0 * v 0 + w 1 * v 1)
                  (Finset.mem_insert_self a {b}))).symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> linarith
          · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
              (le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_)
                (Finset.le_sup' (fun w : Fin 2 → ℤ ↦ w 0 * v 0 + w 1 * v 1)
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> linarith
        · refine ⟨LatticePolytope.isPrimitiveVec_neg_iff.mpr hu, a, ?_, b, ?_, hab⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self a {b},
              (le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_)
                (Finset.le_sup' (fun w : Fin 2 → ℤ ↦ w 0 * (-u) 0 + w 1 * (-u) 1)
                  (Finset.mem_insert_self a {b}))).symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp only [Pi.neg_apply] <;> linarith
          · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
              (le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_)
                (Finset.le_sup' (fun w : Fin 2 → ℤ ↦ w 0 * (-u) 0 + w 1 * (-u) 1)
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp only [Pi.neg_apply] <;> linarith
    have hu_ne_neg : u ≠ -u := fun heq ↦ hu.ne_zero (funext fun i ↦ by
      have h0 : u 0 = -u 0 := congrFun heq 0
      have h1 : u 1 = -u 1 := congrFun heq 1
      fin_cases i
      · change u 0 = 0; omega
      · change u 1 = 0; omega)
    have hface_eq : ∀ w : Fin 2 → ℤ,
        ((b 0 - a 0) * w 0 + (b 1 - a 1) * w 1 = 0) →
        outerSupportFace (latticeSeg a b) w = latticeSeg a b := fun w hw_orth ↦ by
      rw [latticeSeg_eq_latticePolytope, outerSupportFace_latticePolytope_eq hS w]
      congr 1
      refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun z hz ↦ ?_
      refine Finset.mem_filter.mpr ⟨hz, (le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_)
        (Finset.le_sup' (fun y : Fin 2 → ℤ ↦ y 0 * w 0 + y 1 * w 1) hz)).symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hy
      rcases hz with hz_eq | hz_eq <;> rcases hy with hy_eq | hy_eq <;> rw [hz_eq, hy_eq] <;>
        linarith
    rw [normMixedArea_eq_sum_supportVal_mul_latticeSegLength_latticePolygon hP hI, hU,
      Finset.sum_pair hu_ne_neg,
      hface_eq u horth, hface_eq (-u) (by simp only [Pi.neg_apply]; linarith),
      dirLatticeWidth_def, dirWidth_def, map_neg]
    ring

/-- Half-space description of `stdSimplex2`. -/
theorem stdSimplex2_eq_set :
    stdSimplex2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
  let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}
  rw [stdSimplex2_def]
  apply Set.Subset.antisymm
  · rw [AlgebraicGeometry.latticePolytope_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> simp [AlgebraicGeometry.intToEuclidean_apply]
    · intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      calc (s * a 0 + t * b 0) + (s * a 1 + t * b 1)
          = s * (a 0 + a 1) + t * (b 0 + b 1) := by ring
        _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left ha.2.2 hs)
            (mul_le_mul_of_nonneg_left hb.2.2 ht)
        _ = 1 := by linarith
  · intro x ⟨hx0, hx1, hx01⟩
    let p00 := AlgebraicGeometry.intToEuclidean 2 ![0, 0]
    let p10 := AlgebraicGeometry.intToEuclidean 2 ![1, 0]
    let p01 := AlgebraicGeometry.intToEuclidean 2 ![0, 1]
    have hp00 : p00 ∈ AlgebraicGeometry.latticePolytope S :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [S])
    have hp10 : p10 ∈ AlgebraicGeometry.latticePolytope S :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [S])
    have hp01 : p01 ∈ AlgebraicGeometry.latticePolytope S :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [S])
    by_cases hs0 : x 0 + x 1 = 0
    · have hx_eq : x = p00 := by
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · have hp0 : p00 0 = 0 := by simp [p00]
          linarith
        · have hp1 : p00 1 = 0 := by simp [p00]
          linarith
      exact hx_eq ▸ hp00
    · let s : ℝ := x 0 + x 1
      have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
      let t : ℝ := x 1 / s
      have ht0 : 0 ≤ t := div_nonneg hx1 hs_pos.le
      have ht1 : t ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
      have hhyp : (1 - t) • p10 + t • p01 ∈ AlgebraicGeometry.latticePolytope S :=
        (AlgebraicGeometry.convex_latticePolytope S) hp10 hp01 (sub_nonneg.mpr ht1) ht0 (by ring)
      have hfull : (1 - s) • p00 + s • ((1 - t) • p10 + t • p01) ∈
          AlgebraicGeometry.latticePolytope S :=
        (AlgebraicGeometry.convex_latticePolytope S) hp00 hhyp (sub_nonneg.mpr hx01)
          hs_pos.le (by ring)
      have hx_eq : x = (1 - s) • p00 + s • ((1 - t) • p10 + t • p01) := by
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p00, p10, p01,
            AlgebraicGeometry.intToEuclidean_apply]
          change x 0 = (1 - s) * (↑(![0, 0] 0 : ℤ)) +
            s * ((1 - t) * (↑(![1, 0] 0 : ℤ)) + t * (↑(![0, 1] 0 : ℤ)))
          norm_num [s, t]
          field_simp [hs_pos.ne']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p00, p10, p01,
            AlgebraicGeometry.intToEuclidean_apply]
          change x 1 = (1 - s) * (↑(![0, 0] 1 : ℤ)) +
            s * ((1 - t) * (↑(![1, 0] 1 : ℤ)) + t * (↑(![0, 1] 1 : ℤ)))
          norm_num [s, t]
          field_simp [hs_pos.ne']
      exact hx_eq ▸ hfull

private lemma smul_stdSimplex2_eq_set {d : ℝ} (hd : 0 ≤ d) :
    d • stdSimplex2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ d} := by
  by_cases hd0 : d = 0
  · subst hd0
    ext x
    simp only [Set.mem_smul_set, zero_smul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, _, rfl⟩; simp
    · intro ⟨h0, h1, h01⟩
      have hmem0 : AlgebraicGeometry.intToEuclidean 2 ![0, 0] ∈ stdSimplex2 := by
        rw [stdSimplex2_def]
        exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp)
      refine ⟨AlgebraicGeometry.intToEuclidean 2 ![0, 0], hmem0, ?_⟩
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp <;> linarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    ext x
    simp only [Set.mem_smul_set, stdSimplex2_eq_set, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy0, hy1, hy01⟩, rfl⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hd_pos.le hy0, mul_nonneg hd_pos.le hy1, by nlinarith⟩
    · intro ⟨hx0, hx1, hx01⟩
      refine ⟨d⁻¹ • x, ⟨mul_nonneg (inv_nonneg.mpr hd_pos.le) hx0,
        mul_nonneg (inv_nonneg.mpr hd_pos.le) hx1, ?_⟩, smul_inv_smul₀ hd_pos.ne' x⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      calc d⁻¹ * x 0 + d⁻¹ * x 1 = d⁻¹ * (x 0 + x 1) := by ring
        _ ≤ d⁻¹ * d := mul_le_mul_of_nonneg_left hx01 (inv_nonneg.mpr hd_pos.le)
        _ = 1 := inv_mul_cancel₀ hd_pos.ne'

/-- Proposition 2.2 (2): `normMixedArea P stdSimplex2` is the least `δ : ℕ` such that a lattice
translate of `P` is contained in `(δ : ℝ) • stdSimplex2`. -/
theorem normMixedArea_stdSimplex2_eq_min_dilate {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (δ : ℕ) (hδ : (δ : ℝ) = normMixedArea P stdSimplex2) :
    IsLeast {k : ℕ | ∃ b : Fin 2 → ℤ,
      AlgebraicGeometry.intToEuclidean 2 b +ᵥ P ⊆ (k : ℝ) • stdSimplex2} δ := by
  have hformula : normMixedArea P stdSimplex2 =
      supportVal P (AlgebraicGeometry.intToEuclidean 2 ![1, 1]) +
        supportVal P (AlgebraicGeometry.intToEuclidean 2 ![-1, 0]) +
        supportVal P (AlgebraicGeometry.intToEuclidean 2 ![0, -1]) := by
    rw [stdSimplex2_def, normMixedArea_latticeTriangle hP (by rw [Polygon.intDet2_def]; decide)]
    norm_num [show ![(0 : ℤ) - 0, 0 - 1] = ![0, -1] by decide,
      show ![(1 : ℤ) - 0, 1 - 0] = ![1, 1] by decide,
      show ![(0 : ℤ) - 1, 0 - 0] = ![-1, 0] by decide]
    ring
  obtain ⟨m₁, hm₁⟩ := hP.exists_int_eq_supportVal ![-1, 0]
  obtain ⟨m₂, hm₂⟩ := hP.exists_int_eq_supportVal ![0, -1]
  refine ⟨⟨![m₁, m₂], ?_⟩, ?_⟩
  · rw [smul_stdSimplex2_eq_set (Nat.cast_nonneg δ)]
    rintro _ ⟨x, hxP, rfl⟩
    simp only [vadd_eq_add, Set.mem_ofPred_eq, PiLp.add_apply,
      AlgebraicGeometry.intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : inner ℝ x (AlgebraicGeometry.intToEuclidean 2 ![-1, 0]) ≤ (m₁ : ℝ) := by
      rw [← hm₁, supportVal_def]
      exact le_csSup (bddAbove_inner_image hP.isBounded _) ⟨x, hxP, rfl⟩
    have h2 : inner ℝ x (AlgebraicGeometry.intToEuclidean 2 ![0, -1]) ≤ (m₂ : ℝ) := by
      rw [← hm₂, supportVal_def]
      exact le_csSup (bddAbove_inner_image hP.isBounded _) ⟨x, hxP, rfl⟩
    have h12 : inner ℝ x (AlgebraicGeometry.intToEuclidean 2 ![1, 1]) ≤
        supportVal P (AlgebraicGeometry.intToEuclidean 2 ![1, 1]) := by
      rw [supportVal_def]
      exact le_csSup (bddAbove_inner_image hP.isBounded _) ⟨x, hxP, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2 h12
    simp only [RCLike.inner_apply, conj_trivial,
      AlgebraicGeometry.intToEuclidean_apply] at h1 h2 h12
    norm_num at h1 h2 h12
    refine ⟨by linarith, by linarith, ?_⟩
    linarith [hδ, hformula, hm₁, hm₂]
  · rintro k ⟨b, hb⟩
    have hle : normMixedArea P stdSimplex2 ≤ (k : ℝ) := by
      calc normMixedArea P stdSimplex2
          = normMixedArea (AlgebraicGeometry.intToEuclidean 2 b +ᵥ P) stdSimplex2 := by
            have h := normMixedArea_vadd (AlgebraicGeometry.intToEuclidean 2 b) 0 P stdSimplex2
            simpa using h.symm
        _ ≤ normMixedArea ((k : ℝ) • stdSimplex2) stdSimplex2 := by
            have h_eq : (AlgebraicGeometry.intToEuclidean 2 b +ᵥ P) =
                (unimodularAffine 1 b '' P : Set _) := by
              ext y
              simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, unimodularAffine_apply,
                unimodularLinear_one]
              exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [add_comm] using hxy⟩,
                fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [add_comm] using hxy⟩⟩
            have hP_lat : IsLatticePolygon (AlgebraicGeometry.intToEuclidean 2 b +ᵥ P) := by
              rw [h_eq]; exact hP.image_unimodularAffine 1 b
            let kb : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
              (k : ℝ) • isLatticePolygon_stdSimplex2.toConvexBody
            have hkb_coe : (kb : Set (EuclideanSpace ℝ (Fin 2))) = (k : ℝ) • stdSimplex2 := by
              rw [ConvexBody.coe_smul, isLatticePolygon_stdSimplex2.coe_toConvexBody]
            rw [← hP_lat.coe_toConvexBody, ← hkb_coe,
              ← isLatticePolygon_stdSimplex2.coe_toConvexBody]
            exact normMixedArea_mono_left _ (by rw [hP_lat.coe_toConvexBody, hkb_coe]; exact hb)
        _ = (k : ℝ) * normMixedArea stdSimplex2 stdSimplex2 := by
            rw [← isLatticePolygon_stdSimplex2.coe_toConvexBody]
            exact normMixedArea_smul_left (Nat.cast_nonneg k)
              isLatticePolygon_stdSimplex2.toConvexBody isLatticePolygon_stdSimplex2.toConvexBody
        _ = (k : ℝ) := by
            rw [isLatticePolygon_stdSimplex2.normMixedArea_self, normVol2_stdSimplex2, mul_one]
    rw [← hδ] at hle
    exact_mod_cast hle

end Papers.arxiv_2602_16104
