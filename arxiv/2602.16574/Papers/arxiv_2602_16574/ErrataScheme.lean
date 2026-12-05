module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16574.DiscreteScheme
public import Papers.arxiv_2602_16574.ContinuousProblem
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformSimplicialComplex

/-!
# Formalization Notes: Discrete Scheme Discounting, Time-Step Bounds, and Convexity Assumptions

Shared unit-square and 1D-control witness toolkit plus formal counterexamples for:

1. **Witness toolkit (`WitnessToolkit`)**: Euclidean/unit-square helpers (`vec1`, `vec1_ofLp`,
   `norm_euc1`, `supNorm_vec2`, `norm_vec2_le`, `norm_vec2_x0`, `vec2_x0_sub`,
   `continuous_vec2_x0`, `abs_sub_le_norm_vec2`), clamping helpers (`unitClamp_mem_Icc`,
   `unitClamp_of_mem_Icc`, `continuous_unitClamp`, `abs_min_sub_min_le`, `abs_max_sub_max_le`,
   `abs_unitClamp_sub_le`, `unitClamp_cut_lip`), infimum helpers (`csInf_image_eq_of_min`,
   `csInf_image_eq_of_const`), mesh/interpolation helpers (`isCompact_Icc_euc1`, `convex_Icc_euc1`,
   `convex_closure_unitSquare`, `unitSquare_vec2_mem`, `gridPoint_mem_meshVertices`,
   `interpFinal_abs_sub_cut`, `p1NodalInterp_horiz_edge`, `scalarFE_horiz_mid`,
   `mid_gridPoint_01`), and standing-assumption builders (`discreteCost_zeroDyn_one`,
   `discreteCost_zeroDyn_two`, `discreteValueW_eq_zero_of_notMem_closure`,
   `standing_unitSquare_x0`).
2. **Erratum 1 (`\eqref{eq:funcional_fd}` vs Theorem 1 & `δ_h ≥ 0`)**:
   - `erratum_discreteValueWPaper_violates_dpp`: literal terminal factor `e^{-λ(T - t_n)}` violates
     Theorem 1 DPP under all standing assumptions.
   - `erratum_neg_deltaH_violates_dpp`: even for `λ ≥ 0`, `δ_h = 1 - λ h < 0` breaks Theorem 1 DPP.
3. **Erratum 5 (Necessity of tacit `Convex ℝ U` and `Convex ℝ (closure Ω)`)**:
   - `erratum_nonconvex_U`: non-convex `U` violates convexity of off-node nodal interpolants.
   - `erratum_nonconvex_Omega_inward`: on a non-convex L-shaped domain, `IsInwardDyn` can hold at
     step `h = 1` yet fail at smaller `h = 1/2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Shared Euclidean, Simplicial, and Standing-Assumption Witness Toolkit -/

section WitnessToolkit

/-- Canonical 1D control vector `![r]` in `EuclideanSpace ℝ (Fin 1)`. -/
def vec1 (r : ℝ) : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

/-- Coordinate evaluation `(vec1 r).ofLp 0 = r`. -/
theorem vec1_ofLp (r : ℝ) : (vec1 r).ofLp 0 = r := by simp [vec1]

private lemma euc1_ext {u v : Euc[1]} (h : u.ofLp 0 = v.ofLp 0) : u = v := by
  ext i; fin_cases i; exact h

theorem norm_euc1 (u : Euc[1]) : ‖u‖ = |u.ofLp 0| := by
  have hsq : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
  rw [← Real.sqrt_sq (norm_nonneg u), hsq, Real.sqrt_sq_eq_abs]

theorem supNorm_vec2 (a b : ℝ) : supNorm (TaylorHood.vec2 a b) = max |a| |b| := by
  refine le_antisymm ((supNorm_le_iff (le_max_of_le_left (abs_nonneg a))).mpr fun i ↦ ?_)
    (max_le (by simpa [TaylorHood.vec2_zero] using abs_ofLp_le_supNorm (TaylorHood.vec2 a b) 0)
      (by simpa [TaylorHood.vec2_one] using abs_ofLp_le_supNorm (TaylorHood.vec2 a b) 1))
  fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]

theorem norm_vec2_le (a b : ℝ) : ‖TaylorHood.vec2 a b‖ ≤ |a| + |b| := by
  refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg a) (abs_nonneg b))
  rw [TaylorHood.norm_vec2_sq]; nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]

theorem norm_vec2_x0 (r : ℝ) : ‖TaylorHood.vec2 r 0‖ = |r| := by
  rw [← Real.sqrt_sq (norm_nonneg _), TaylorHood.norm_vec2_sq]; simp [Real.sqrt_sq_eq_abs]

theorem vec2_x0_sub (a b : ℝ) :
    TaylorHood.vec2 a 0 - TaylorHood.vec2 b 0 = TaylorHood.vec2 (a - b) 0 := by
  ext i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]

theorem continuous_vec2_x0 {α : Type*} [TopologicalSpace α] {φ : α → ℝ}
    (hφ : Continuous φ) : Continuous (fun a ↦ TaylorHood.vec2 (φ a) 0) := by
  rw [show (fun a ↦ TaylorHood.vec2 (φ a) 0) = fun a ↦ φ a • TaylorHood.vec2 1 0 from by
    ext a i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]]
  exact hφ.smul continuous_const

theorem abs_sub_le_norm_vec2 (x y : Euc[2]) : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ :=
  (abs_ofLp_le_supNorm (x - y) 0).trans (supNorm_le_norm (x - y))

theorem unitClamp_mem_Icc (t : ℝ) : max (0 : ℝ) (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

theorem unitClamp_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    max (0 : ℝ) (min 1 t) = t := by
  simp [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_unitClamp : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h : ∀ x y : ℝ, min c x - min c y ≤ |x - y| := fun x y ↦ by
    have := min_le_min (by linarith [abs_nonneg (x - y)] : c ≤ c + |x - y|)
      (by linarith [le_abs_self (x - y)] : x ≤ y + |x - y|)
    linarith [min_add_add_right c y |x - y|]
  exact abs_le.mpr ⟨by linarith [h b a, abs_sub_comm a b], h a b⟩

theorem abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h : ∀ x y : ℝ, max c x - max c y ≤ |x - y| := fun x y ↦ by
    have := max_le_max (by linarith [abs_nonneg (x - y)] : c ≤ c + |x - y|)
      (by linarith [le_abs_self (x - y)] : x ≤ y + |x - y|)
    linarith [max_add_add_right c y |x - y|]
  exact abs_le.mpr ⟨by linarith [h b a, abs_sub_comm a b], h a b⟩

theorem abs_unitClamp_sub_le (s t : ℝ) :
    |max (0 : ℝ) (min 1 s) - max 0 (min 1 t)| ≤ |s - t| :=
  (abs_max_sub_max_le 0 (min 1 s) (min 1 t)).trans (abs_min_sub_min_le 1 s t)

theorem unitClamp_cut_lip (c : ℝ) :
    IsFinalCostLip (fun y : Euc[2] ↦ |max 0 (min 1 (y.ofLp 0)) - c|) 1 :=
  isFinalCostLip_iff.mpr fun y₁ y₂ ↦ by
    rw [one_mul]
    calc |(|max (0 : ℝ) (min 1 (y₁.ofLp 0)) - c|) - (|max 0 (min 1 (y₂.ofLp 0)) - c|)|
        ≤ |(max (0 : ℝ) (min 1 (y₁.ofLp 0)) - c) - (max 0 (min 1 (y₂.ofLp 0)) - c)| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |max (0 : ℝ) (min 1 (y₁.ofLp 0)) - max 0 (min 1 (y₂.ofLp 0))| := by ring_nf
      _ ≤ ‖y₁ - y₂‖ := (abs_unitClamp_sub_le _ _).trans (abs_sub_le_norm_vec2 y₁ y₂)

theorem csInf_image_eq_of_min {α : Type*} {f : α → ℝ} {S : Set α} {c : ℝ}
    (hge : ∀ a ∈ S, c ≤ f a) (a₀ : α) (ha₀ : a₀ ∈ S) (heq : f a₀ = c) : sInf (f '' S) = c :=
  le_antisymm (csInf_le ⟨c, fun _ ⟨a, ha, e⟩ ↦ e ▸ hge a ha⟩ ⟨a₀, ha₀, heq⟩)
    (le_csInf ⟨f a₀, a₀, ha₀, rfl⟩ fun _ ⟨a, ha, e⟩ ↦ e ▸ hge a ha)

theorem csInf_image_eq_of_const {α : Type*} {f : α → ℝ} {S : Set α} {c : ℝ}
    (hne : S.Nonempty) (h : ∀ a ∈ S, f a = c) : sInf (f '' S) = c :=
  let ⟨a, ha⟩ := hne; csInf_image_eq_of_min (fun b hb ↦ (h b hb).ge) a ha (h a ha)

private def euc1HomeoReal : Euc[1] ≃ₜ ℝ where
  toFun u := u.ofLp 0
  invFun r := vec1 r
  left_inv _ := euc1_ext rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ (0 : Fin 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

theorem isCompact_Icc_euc1 {a b : ℝ} : IsCompact {u : Euc[1] | u.ofLp 0 ∈ Set.Icc a b} := by
  have heq : {u : Euc[1] | u.ofLp 0 ∈ Set.Icc a b} = euc1HomeoReal.symm '' Set.Icc a b :=
    Set.ext fun u ↦ ⟨fun hu ↦ ⟨u.ofLp 0, hu, euc1HomeoReal.symm_apply_apply u⟩,
      by rintro ⟨r, hr, rfl⟩; exact hr⟩
  rw [heq]; exact isCompact_Icc.image euc1HomeoReal.symm.continuous

theorem convex_Icc_euc1 {a b : ℝ} : Convex ℝ {u : Euc[1] | u.ofLp 0 ∈ Set.Icc a b} :=
  fun _ hu _ hv _ _ hc hd hcd ↦ (convex_Icc a b) hu hv hc hd hcd

theorem convex_closure_unitSquare : Convex ℝ (closure TaylorHood.unitSquareOpen) := by
  rw [TaylorHood.closure_unitSquareOpen]
  exact fun _ hx _ hy _ _ ha hb hab ↦
    ⟨(convex_Icc 0 1) hx.1 hy.1 ha hb hab, (convex_Icc 0 1) hx.2 hy.2 ha hb hab⟩

theorem unitSquare_vec2_mem (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : TaylorHood.vec2 x y ∈ closure TaylorHood.unitSquareOpen := by
  rw [TaylorHood.closure_unitSquareOpen, TaylorHood.mem_unitSquareClosed_iff]
  simpa [TaylorHood.vec2_zero, TaylorHood.vec2_one] using ⟨hx, hy⟩

theorem gridPoint_mem_meshVertices {N : ℕ} (hN : 0 < N) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    TaylorHood.gridPoint N a b ∈ meshVertices (TaylorHood.uniformTriMesh N hN) := by
  by_cases haN : a < N <;> by_cases hbN : b < N
  · exact mem_meshVertices_of_point
      (TaylorHood.lowerTri_mem_uniformTriMesh hN ⟨a, haN⟩ ⟨b, hbN⟩) 0
  · have := mem_meshVertices_of_point (TaylorHood.upperTri_mem_uniformTriMesh hN ⟨a, haN⟩
      ⟨N - 1, Nat.sub_lt hN one_pos⟩) 2
    simpa [TaylorHood.upperTri_points_two, show b = N by omega, show N - 1 + 1 = N by omega]
  · have := mem_meshVertices_of_point (TaylorHood.lowerTri_mem_uniformTriMesh hN
      ⟨N - 1, Nat.sub_lt hN one_pos⟩ ⟨b, hbN⟩) 1
    simpa [TaylorHood.lowerTri_points_one, show a = N by omega, show N - 1 + 1 = N by omega]
  · have := mem_meshVertices_of_point (TaylorHood.lowerTri_mem_uniformTriMesh hN
      ⟨N - 1, Nat.sub_lt hN one_pos⟩ ⟨N - 1, Nat.sub_lt hN one_pos⟩) 2
    simpa [TaylorHood.lowerTri_points_two, show a = N by omega, show b = N by omega,
      show N - 1 + 1 = N by omega]

private lemma p1NodalInterp_eq_sum_bary {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (g : Euc[d] → G) {T : MeshSimplex[d]} (hT : T ∈ mesh) {w : Fin (d + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    p1NodalInterp hmesh htri g (∑ i, w i • T.points i) = ∑ i, w i • g (T.points i) := by
  have hx : ∑ i, w i • T.points i ∈ T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ (Set.range T.points)).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hcomb : Finset.univ.affineCombination ℝ (simplexAffineBasis T) w =
      ∑ i, w i • T.points i := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [simplexAffineBasis_apply]
  rw [p1NodalInterp_eq_sum_on_simplex g hT hx]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← hcomb, barycentricCoord_def,
      (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]

private lemma p1NodalInterp_affine_x0 {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {g : Euc[2] → ℝ} {T : MeshSimplex[2]} (hT : T ∈ mesh) {y : Euc[2]}
    (hyT : y ∈ T.closedInterior) (a b : ℝ)
    (hk : ∀ k : Fin 3, g (T.points k) = a * (T.points k).ofLp 0 + b)
    (hy : g y = a * y.ofLp 0 + b) : p1NodalInterp hmesh htri g y = g y := by
  rw [p1NodalInterp_eq_sum_on_simplex g hT hyT]
  have hsum1 := (simplexAffineBasis T).sum_coord_apply_eq_one y
  have hcomb := (simplexAffineBasis T).affineCombination_coord_eq_self y
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1] at hcomb
  simp only [← barycentricCoord_def] at hsum1
  have hy0 : y.ofLp 0 = ∑ k, barycentricCoord T k y * (T.points k).ofLp 0 := by
    simpa [barycentricCoord_def, simplexAffineBasis_apply] using
      (congrArg (fun z : Euc[2] ↦ z.ofLp 0) hcomb).symm
  calc ∑ k : Fin 3, barycentricCoord T k y • g (T.points k)
      = ∑ k : Fin 3, (a * (barycentricCoord T k y * (T.points k).ofLp 0) +
          b * barycentricCoord T k y) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul, hk k]; ring
    _ = a * (∑ k : Fin 3, barycentricCoord T k y * (T.points k).ofLp 0) +
          b * (∑ k : Fin 3, barycentricCoord T k y) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = g y := by rw [← hy0, hsum1, mul_one, hy]

theorem interpFinal_abs_sub_cut {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh TaylorHood.unitSquareOpen mesh σ Q)
    (htri : IsTriangulationSimplicialComplex TaylorHood.unitSquareOpen mesh)
    {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (hmem : ∀ T ∈ mesh, ∃ i j : Fin N,
      T = TaylorHood.lowerTri N hN i j ∨ T = TaylorHood.upperTri N hN i j)
    {y : Euc[2]} (hy : y ∈ closure TaylorHood.unitSquareOpen) :
    interpFinal (fun z : Euc[2] ↦ |max 0 (min 1 (z.ofLp 0)) - (k : ℝ) / N|) hmesh htri y =
      |max 0 (min 1 (y.ofLp 0)) - (k : ℝ) / N| := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcut : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNr).mpr (Nat.cast_le.mpr hkN)⟩
  rw [interpFinal_def]
  obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hy)
  obtain ⟨i, j, hTij⟩ := hmem T hT
  have hstep_le : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := div_le_div_of_nonneg_right (by linarith) hNr.le
  have hb : y.ofLp 0 ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∧
      ∀ r : Fin 3, (T.points r).ofLp 0 ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
    rcases hTij with rfl | rfl
    · have hm := (TaylorHood.mem_lowerTri_closedInterior_iff hN i j y).mp hyT
      exact ⟨⟨hm.1, hm.2.1⟩, fun r ↦ by fin_cases r <;> simp [TaylorHood.lowerTri_points_zero,
        TaylorHood.lowerTri_points_one, TaylorHood.lowerTri_points_two, TaylorHood.gridPoint_zero,
        hstep_le]⟩
    · have hm := (TaylorHood.mem_upperTri_closedInterior_iff hN i j y).mp hyT
      exact ⟨⟨hm.1, hm.2.1⟩, fun r ↦ by fin_cases r <;> simp [TaylorHood.upperTri_points_zero,
        TaylorHood.upperTri_points_one, TaylorHood.upperTri_points_two, TaylorHood.gridPoint_zero,
        hstep_le]⟩
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hi1 : ((i : ℝ) + 1) / N ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast i.isLt)
  by_cases hik : (i : ℕ) + 1 ≤ k
  · have hk : ((i : ℝ) + 1) / N ≤ (k : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hik) hNr.le
    have hf : ∀ {t}, t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) →
        |max (0 : ℝ) (min 1 t) - (k : ℝ) / N| = (-1) * t + (k : ℝ) / N := fun ht ↦ by
      rw [unitClamp_of_mem_Icc ⟨hi0.trans ht.1, (ht.2.trans hk).trans hcut.2⟩,
        abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hk))]; ring
    exact p1NodalInterp_affine_x0 hmesh htri hT hyT (-1) ((k : ℝ) / N)
      (fun r ↦ hf (hb.2 r)) (hf hb.1)
  · have hk : (k : ℝ) / N ≤ (i : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ i)) hNr.le
    have hf : ∀ {t}, t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) →
        |max (0 : ℝ) (min 1 t) - (k : ℝ) / N| = 1 * t + -((k : ℝ) / N) := fun ht ↦ by
      rw [unitClamp_of_mem_Icc ⟨hcut.1.trans (hk.trans ht.1), ht.2.trans hi1⟩,
        abs_of_nonneg (sub_nonneg.mpr (hk.trans ht.1))]; ring
    exact p1NodalInterp_affine_x0 hmesh htri hT hyT 1 (-((k : ℝ) / N))
      (fun r ↦ hf (hb.2 r)) (hf hb.1)

theorem discreteValueW_eq_zero_of_notMem_closure {d m : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ) {U : Set Euc[m]} (hU : U.Nonempty)
    (t₀ T lam : ℝ) {N n : ℕ} (hn : n ≤ N) {x : Euc[d]} (hx : x ∉ closure Ω) :
    discreteValueW f L g hmesh htri U t₀ T lam N n x = 0 := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hz : ∀ uArr, discreteCost f L g hmesh htri t₀ T lam N n x uArr = 0 := fun uArr ↦ by
    have htraj : ∀ k : ℕ, discreteTraj f hmesh htri t₀ T N n x uArr (n + k) = x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show n + (k + 1) = (n + k) + 1 by omega, discreteTraj_succ _ _ _ _ _ _ (by omega),
          ih, interpDyn_def, p1NodalInterp_eq_zero_of_notMem_closure _ hx, smul_zero, add_zero]
    rw [discreteCost_def, Finset.sum_eq_zero fun j hj ↦ ?_,
      show discreteTraj f hmesh htri t₀ T N n x uArr N = x by
        simpa [Nat.add_sub_of_le hn] using htraj (N - n),
      interpFinal_def, p1NodalInterp_eq_zero_of_notMem_closure _ hx, mul_zero, mul_zero, add_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
    rw [htraj k, interpCost_def, p1NodalInterp_eq_zero_of_notMem_closure _ hx, mul_zero]
  rw [discreteValueW_def]
  exact csInf_image_eq_of_const ⟨fun _ _ ↦ u₀, isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hu₀⟩
    fun uArr _ ↦ hz uArr

theorem isDynBounded_zero {d m : ℕ} (U : Set Euc[m]) (t₀ T : ℝ) :
    IsDynBounded (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : Euc[d])) U t₀ T 0 :=
  isDynBounded_iff.mpr ⟨continuousOn_const, fun _ _ _ _ _ ↦ by simp [supNorm_def]⟩

theorem isDynLip_zero {d m : ℕ} (U : Set Euc[m]) (t₀ T : ℝ) :
    IsDynStateLip (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : Euc[d])) U t₀ T 0 ∧
      IsDynTimeLip (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : Euc[d])) U t₀ T 0 ∧
      IsDynCtrlLip (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : Euc[d])) U t₀ T 0 :=
  ⟨isDynStateLip_iff.mpr fun _ _ _ _ _ _ ↦ by simp,
    isDynTimeLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp,
    isDynCtrlLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp⟩

theorem isCostBounded_zero_const {d m : ℕ} (U : Set Euc[m]) (t₀ T c : ℝ) :
    IsCostBounded (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : ℝ)) (fun _ : Euc[d] ↦ c)
      U t₀ T 0 |c| :=
  isCostBounded_iff.mpr ⟨continuousOn_const, continuous_const,
    fun _ _ _ _ _ ↦ by simp, fun _ ↦ le_rfl⟩

theorem isCostLip_zero_const {d m : ℕ} (U : Set Euc[m]) (t₀ T c : ℝ) :
    IsCostStateLip (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : ℝ)) U t₀ T 0 ∧
      IsCostTimeLip (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : ℝ)) U t₀ T 0 ∧
      IsCostCtrlLip (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : ℝ)) U t₀ T 0 ∧
      IsFinalCostLip (fun _ : Euc[d] ↦ c) 0 :=
  ⟨isCostStateLip_iff.mpr fun _ _ _ _ _ _ ↦ by simp,
    isCostTimeLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp,
    isCostCtrlLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp,
    isFinalCostLip_iff.mpr fun _ _ ↦ by simp⟩

theorem isInwardDyn_zero {d m : ℕ} (Ω : Set Euc[d]) (U : Set Euc[m]) (t₀ T h : ℝ) :
    IsInwardDyn (fun (_ : Euc[d]) (_ : Euc[m]) _ ↦ (0 : Euc[d])) Ω U t₀ T h :=
  isInwardDyn_iff.mpr fun y hy _ _ _ _ ↦ by simpa using hy

theorem hasConvexDynCostImage_of_affine {d m : ℕ}
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ}
    {U : Set Euc[m]} (hU : Convex ℝ U) (t₀ T : ℝ)
    (hf_aff : ∀ y u₁ u₂ s, ∀ a b : ℝ, a + b = 1 →
      f y (a • u₁ + b • u₂) s = a • f y u₁ s + b • f y u₂ s)
    (hL_aff : ∀ y u₁ u₂ s, ∀ a b : ℝ, a + b = 1 →
      L y (a • u₁ + b • u₂) s = a * L y u₁ s + b * L y u₂ s) :
    HasConvexDynCostImage f L U t₀ T := by
  rw [hasConvexDynCostImage_iff]
  rintro y s _ _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  exact ⟨a • u₁ + b • u₂, hU hu₁ hu₂ ha hb hab, Prod.ext (hf_aff y u₁ u₂ s a b hab)
    (by simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hL_aff y u₁ u₂ s a b hab)⟩

theorem p1NodalInterp_horiz_edge {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {N i j : ℕ} (hN : 0 < N) (hi : i < N) (hj : j < N)
    (hT : TaylorHood.lowerTri N hN ⟨i, hi⟩ ⟨j, hj⟩ ∈ mesh)
    {G : Type*} [AddCommGroup G] [Module ℝ G] (g : Euc[2] → G) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p1NodalInterp hmesh htri g
        ((1 - t) • TaylorHood.gridPoint N i j + t • TaylorHood.gridPoint N (i + 1) j) =
      (1 - t) • g (TaylorHood.gridPoint N i j) + t • g (TaylorHood.gridPoint N (i + 1) j) := by
  let w : Fin 3 → ℝ := ![1 - t, t, 0]
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by fin_cases k <;> simp [w] <;> linarith
  simpa [w, Fin.sum_univ_three, TaylorHood.lowerTri_points_zero, TaylorHood.lowerTri_points_one]
    using p1NodalInterp_eq_sum_bary hmesh htri g hT hw_nn (by simp [w, Fin.sum_univ_three])

theorem scalarFE_horiz_mid {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {N i j : ℕ} (hN : 0 < N) (hi : i < N) (hj : j < N)
    (hT : TaylorHood.lowerTri N hN ⟨i, hi⟩ ⟨j, hj⟩ ∈ mesh)
    (φ : ConformingScalarFE hmesh 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    φ ((1 - t) • TaylorHood.gridPoint N i j + t • TaylorHood.gridPoint N (i + 1) j) =
      (1 - t) * φ (TaylorHood.gridPoint N i j) + t * φ (TaylorHood.gridPoint N (i + 1) j) := by
  have he := congrArg (fun ψ : ConformingScalarFE hmesh 1 ↦
    ψ ((1 - t) • TaylorHood.gridPoint N i j + t • TaylorHood.gridPoint N (i + 1) j))
    (p1NodalScalarInterp_eq_self (htri := htri) φ)
  rw [p1NodalScalarInterp_apply] at he
  change p1NodalInterp hmesh htri (⇑φ) _ = _ at he
  rw [p1NodalInterp_horiz_edge hmesh htri hN hi hj hT (⇑φ) ht0 ht1] at he
  simpa [smul_eq_mul] using he.symm

theorem mid_gridPoint_01 :
    TaylorHood.vec2 (1 / 4) 0 =
      (1 - (1 / 2 : ℝ)) • TaylorHood.gridPoint 2 0 0 +
        (1 / 2 : ℝ) • TaylorHood.gridPoint 2 1 0 := by
  ext i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one,
    TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one]; norm_num

theorem discreteCost_zeroDyn_one {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (L : Euc[2] → Euc[1] → ℝ → ℝ) (t₀ T lam : ℝ) (x : Euc[2])
    (uArr : ℕ → Euc[2] → Euc[1]) :
    discreteCost (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh htri t₀ T lam 2 1 x uArr =
      hstep t₀ T 2 * interpCost L hmesh htri (uArr 1) (gridTime t₀ T 2 1) x := by
  rw [discreteCost_step _ _ _ _ _ _ _ _ (by omega), discreteCost_N, interpFinal_def,
    interpDyn_def, show (fun _ : Euc[2] ↦ (0 : Euc[2])) = 0 from rfl, p1NodalInterp_zero,
    smul_zero, add_zero, show (fun _ : Euc[2] ↦ (0 : ℝ)) = 0 from rfl, p1NodalInterp_zero,
    mul_zero, add_zero]

theorem discreteCost_zeroDyn_two {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (L : Euc[2] → Euc[1] → ℝ → ℝ) (t₀ T lam : ℝ) (x : Euc[2])
    (uArr : ℕ → Euc[2] → Euc[1]) :
    discreteCost (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh htri t₀ T lam 2 0 x uArr =
      hstep t₀ T 2 * (interpCost L hmesh htri (uArr 0) (gridTime t₀ T 2 0) x +
        deltaH t₀ T 2 lam * interpCost L hmesh htri (uArr 1) (gridTime t₀ T 2 1) x) := by
  rw [discreteCost_step _ _ _ _ _ _ _ _ (by omega), interpDyn_def,
    show (fun _ : Euc[2] ↦ (0 : Euc[2])) = 0 from rfl, p1NodalInterp_zero, smul_zero,
    add_zero, discreteCost_zeroDyn_one]; ring

theorem standing_unitSquare_x0 {U : Set Euc[1]} (hUc : IsCompact U) (hUne : U.Nonempty)
    (hUcv : Convex ℝ U) {fx : Euc[2] → Euc[1] → ℝ} {T h Mf Mg Lx Lu c : ℝ}
    (hMg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - c| ≤ Mg)
    (hfx_cont : Continuous (fun p : Euc[2] × Euc[1] ↦ fx p.1 p.2))
    (hfx_bd : ∀ y, ∀ u ∈ U, |fx y u| ≤ Mf)
    (hfx_lx : ∀ y₁ y₂, ∀ u ∈ U, |fx y₁ u - fx y₂ u| ≤ Lx * ‖y₁ - y₂‖)
    (hfx_lu : ∀ y, ∀ u₁ ∈ U, ∀ u₂ ∈ U, |fx y u₁ - fx y u₂| ≤ Lu * ‖u₁ - u₂‖)
    (hfx_aff : ∀ y u₁ u₂ (a b : ℝ), a + b = 1 →
      fx y (a • u₁ + b • u₂) = a * fx y u₁ + b * fx y u₂)
    (hinw : ∀ y ∈ closure TaylorHood.unitSquareOpen, ∀ u ∈ U,
      y.ofLp 0 + h * fx y u ∈ Set.Icc (0 : ℝ) 1) :
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y u _ ↦ TaylorHood.vec2 (fx y u) 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : Euc[2] → ℝ := fun y ↦ |max 0 (min 1 (y.ofLp 0)) - c|
    Convex ℝ (closure TaylorHood.unitSquareOpen) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧
      IsDynBounded f U 0 T Mf ∧ IsCostBounded L g U 0 T 0 Mg ∧
      IsDynStateLip f U 0 T Lx ∧ IsDynTimeLip f U 0 T 0 ∧ IsDynCtrlLip f U 0 T Lu ∧
      IsCostStateLip L U 0 T 0 ∧ IsCostTimeLip L U 0 T 0 ∧ IsCostCtrlLip L U 0 T 0 ∧
      IsFinalCostLip g 1 ∧ IsInwardDyn f TaylorHood.unitSquareOpen U 0 T h ∧
      HasConvexDynCostImage f L U 0 T := by
  have hf_cont : Continuous (fun p : Euc[2] × Euc[1] × ℝ ↦ TaylorHood.vec2 (fx p.1 p.2.1) 0) :=
    continuous_vec2_x0 (hfx_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hg_cont : Continuous (fun y : Euc[2] ↦ |max (0 : ℝ) (min 1 (y.ofLp 0)) - c|) :=
    ((continuous_unitClamp.comp (PiLp.continuous_apply 2 _ (0 : Fin 2))).sub continuous_const).abs
  have hcl := isCostLip_zero_const (d := 2) U 0 T 0
  refine ⟨convex_closure_unitSquare, hUc, hUne, hUcv,
    isDynBounded_iff.mpr ⟨hf_cont.continuousOn, fun y u hu _ _ ↦ by
      simpa [supNorm_vec2] using hfx_bd y u hu⟩,
    isCostBounded_iff.mpr ⟨continuousOn_const, hg_cont, fun _ _ _ _ _ ↦ by simp,
      fun y ↦ by rw [abs_abs]; exact hMg _ (unitClamp_mem_Icc (y.ofLp 0))⟩,
    isDynStateLip_iff.mpr fun y₁ y₂ u hu _ _ ↦ by
      rw [vec2_x0_sub, norm_vec2_x0]; exact hfx_lx y₁ y₂ u hu,
    isDynTimeLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp,
    isDynCtrlLip_iff.mpr fun y u₁ hu₁ u₂ hu₂ _ _ ↦ by
      rw [vec2_x0_sub, norm_vec2_x0]; exact hfx_lu y u₁ hu₁ u₂ hu₂,
    hcl.1, hcl.2.1, hcl.2.2.1, unitClamp_cut_lip c,
    isInwardDyn_iff.mpr fun y hy u hu _ _ ↦ ?_,
    hasConvexDynCostImage_of_affine hUcv 0 T (fun y u₁ u₂ _ a b hab ↦ ?_)
      (fun _ _ _ _ _ _ _ ↦ by ring)⟩
  · have hin := hinw y hy u hu
    rw [TaylorHood.closure_unitSquareOpen, TaylorHood.mem_unitSquareClosed_iff] at hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, TaylorHood.vec2_zero,
      TaylorHood.vec2_one, mul_zero, add_zero]
    exact ⟨hin, hy.2⟩
  · ext i; fin_cases i <;>
      simp [hfx_aff y u₁ u₂ a b hab, TaylorHood.vec2_zero, TaylorHood.vec2_one]

private abbrev mesh2 := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
private abbrev hmesh2 := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
private abbrev htri2 := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
private lemma mem_V2_10 : TaylorHood.gridPoint 2 1 0 ∈ meshVertices mesh2 :=
  gridPoint_mem_meshVertices Nat.zero_lt_two (by norm_num) (by norm_num)

end WitnessToolkit

/-! ### 2. Erratum 1: Terminal Discount Factor `\eqref{eq:funcional_fd}` and Negative `δ_h` -/

section Erratum1

/-- **Erratum 1a**: The literal paper cost `discreteValueWPaper` (`\eqref{eq:funcional_fd}` with
exponential terminal factor `e^{-λ (T - t_n)}`) violates the discrete DPP of Theorem 1 under all
standing assumptions (`e^{-1/2} ≠ 1/2`). -/
theorem erratum_discreteValueWPaper_violates_dpp :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let U : Set Euc[1] := {0}; let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0; let g : Euc[2] → ℝ := fun _ ↦ 1
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧ IsDynBounded f U 0 1 0 ∧
      IsCostBounded L g U 0 1 0 1 ∧ IsDynStateLip f U 0 1 0 ∧ IsDynTimeLip f U 0 1 0 ∧
      IsDynCtrlLip f U 0 1 0 ∧ IsCostStateLip L U 0 1 0 ∧ IsCostTimeLip L U 0 1 0 ∧
      IsCostCtrlLip L U 0 1 0 ∧ IsFinalCostLip g 0 ∧ IsInwardDyn f Ω U 0 1 (hstep 0 1 1) ∧
      HasConvexDynCostImage f L U 0 1 ∧ ∀ x ∈ closure Ω,
        discreteValueWPaper f L g hmesh htri U 0 1 (1 / 2) 1 0 x ≠
          sInf ((fun uNode : Euc[2] → Euc[1] ↦
            hstep 0 1 1 * interpCost L hmesh htri uNode (gridTime 0 1 1 0) x +
              deltaH 0 1 1 (1 / 2) * discreteValueWPaper f L g hmesh htri U 0 1 (1 / 2) 1 1
                (x + hstep 0 1 1 • interpDyn f hmesh htri uNode (gridTime 0 1 1 0) x)) ''
            {uNode | ∀ P ∈ meshVertices mesh, uNode P ∈ U}) := by
  have hdl := isDynLip_zero (d := 2) ({(0 : Euc[1])}) 0 1
  have hcl := isCostLip_zero_const (d := 2) ({(0 : Euc[1])}) 0 1 1
  have hcb := isCostBounded_zero_const (d := 2) ({(0 : Euc[1])}) 0 1 1; rw [abs_one] at hcb
  refine ⟨convex_closure_unitSquare, isCompact_singleton, ⟨0, rfl⟩, convex_singleton _,
    isDynBounded_zero _ 0 1, hcb, hdl.1, hdl.2.1, hdl.2.2, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2,
    isInwardDyn_zero _ _ 0 1 _, hasConvexDynCostImage_of_affine (convex_singleton _) 0 1
      (fun _ _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ _ ↦ by simp), fun x hx ↦ ?_⟩
  have hidyn : ∀ (uNode : Euc[2] → Euc[1]) t,
      interpDyn (fun _ _ _ ↦ 0) hmesh2 htri2 uNode t x = 0 :=
    fun _ _ ↦ by rw [interpDyn_def]; exact p1NodalInterp_zero x
  have hicost : ∀ (uNode : Euc[2] → Euc[1]) t,
      interpCost (fun _ _ _ ↦ 0) hmesh2 htri2 uNode t x = 0 :=
    fun _ _ ↦ by rw [interpCost_def]; exact p1NodalInterp_zero x
  have hfin : interpFinal (fun _ ↦ 1) hmesh2 htri2 x = 1 := by
    rw [interpFinal_def, p1NodalInterp_const 1 hx]
  have hw0 : discreteValueWPaper (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 1) hmesh2 htri2
      {(0 : Euc[1])} 0 1 (1 / 2) 1 0 x = Real.exp (-1 / 2) := by
    rw [discreteValueWPaper_def]
    refine csInf_image_eq_of_const ⟨0, isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ rfl⟩ fun u _ ↦ ?_
    rw [discreteCostPaper_def, discreteTraj_succ _ _ _ _ _ _ le_rfl, discreteTraj_self, hidyn,
      smul_zero, add_zero, hfin, gridTime_zero, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self,
      Finset.sum_empty, zero_add, discreteTraj_self, hicost]
    simp; ring_nf
  have hw1 : discreteValueWPaper (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 1) hmesh2 htri2
      {(0 : Euc[1])} 0 1 (1 / 2) 1 1 x = 1 := by
    rw [discreteValueWPaper_def]
    refine csInf_image_eq_of_const ⟨0, isDiscreteCtrl_iff.mpr fun _ h1 h2 ↦ by omega⟩ fun u _ ↦ ?_
    rw [discreteCostPaper_def, discreteTraj_self, hfin, gridTime_N (N := 1) Nat.zero_lt_one]; simp
  have hδ : deltaH 0 1 1 (1 / 2) = 1 / 2 := by simp [deltaH_def, hstep_def]; norm_num
  have hrhs : sInf ((fun uNode : Euc[2] → Euc[1] ↦
      hstep 0 1 1 * interpCost (fun _ _ _ ↦ 0) hmesh2 htri2 uNode (gridTime 0 1 1 0) x +
        deltaH 0 1 1 (1 / 2) * discreteValueWPaper (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 1)
          hmesh2 htri2 {(0 : Euc[1])} 0 1 (1 / 2) 1 1
            (x + hstep 0 1 1 • interpDyn (fun _ _ _ ↦ 0) hmesh2 htri2 uNode
              (gridTime 0 1 1 0) x)) ''
      {uNode | ∀ P ∈ meshVertices mesh2, uNode P ∈ ({0} : Set Euc[1])}) = 1 / 2 :=
    csInf_image_eq_of_const ⟨0, fun _ _ ↦ rfl⟩ fun _ _ ↦ by
      rw [hicost, hidyn, smul_zero, add_zero, hw1, hδ]; ring
  rw [hw0, hrhs]; linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]

/-- **Erratum 1b**: Even when `0 ≤ λ` (`λ = 1`), if `δ_h = 1 - λ h < 0` (`N = 2, T = 4, h = 2,
δ_h = -1`), all standing assumptions hold yet `discreteValueW` violates the discrete DPP of
Theorem 1 (`-2 ≠ 0`). -/
theorem erratum_neg_deltaH_violates_dpp :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let U : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc 0 1}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u _ ↦ u.ofLp 0; let g : Euc[2] → ℝ := fun _ ↦ 0
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧ IsDynBounded f U 0 4 0 ∧
      IsCostBounded L g U 0 4 1 0 ∧ IsDynStateLip f U 0 4 0 ∧ IsDynTimeLip f U 0 4 0 ∧
      IsDynCtrlLip f U 0 4 0 ∧ IsCostStateLip L U 0 4 0 ∧ IsCostTimeLip L U 0 4 0 ∧
      IsCostCtrlLip L U 0 4 1 ∧ IsFinalCostLip g 0 ∧ IsInwardDyn f Ω U 0 4 (hstep 0 4 2) ∧
      HasConvexDynCostImage f L U 0 4 ∧ ∀ x ∈ closure Ω,
        discreteValueW f L g hmesh htri U 0 4 1 2 0 x ≠
          sInf ((fun uNode : Euc[2] → Euc[1] ↦
            hstep 0 4 2 * interpCost L hmesh htri uNode (gridTime 0 4 2 0) x +
              deltaH 0 4 2 1 * discreteValueW f L g hmesh htri U 0 4 1 2 1
                (x + hstep 0 4 2 • interpDyn f hmesh htri uNode (gridTime 0 4 2 0) x)) ''
            {uNode | ∀ P ∈ meshVertices mesh, uNode P ∈ U}) := by
  let U : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc 0 1}
  let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u _ ↦ u.ofLp 0
  have hc_bdd : IsCostBounded L (fun _ ↦ 0) U 0 4 1 0 := isCostBounded_iff.mpr
    ⟨((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
        (continuous_fst.comp continuous_snd)).continuousOn,
      continuous_const, fun _ _ hu _ _ ↦ abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      fun _ ↦ by simp⟩
  have hdl := isDynLip_zero (d := 2) U 0 4
  have hU0 : (0 : Euc[1]) ∈ U := by change (0 : Euc[1]).ofLp 0 ∈ Set.Icc 0 1; norm_num
  have hU1 : vec1 1 ∈ U := by change (vec1 1).ofLp 0 ∈ Set.Icc 0 1; simp [vec1_ofLp]
  refine ⟨convex_closure_unitSquare, isCompact_Icc_euc1, ⟨0, hU0⟩, convex_Icc_euc1,
    isDynBounded_zero U 0 4, hc_bdd, hdl.1, hdl.2.1, hdl.2.2,
    isCostStateLip_iff.mpr fun _ _ _ _ _ _ ↦ by simp,
    isCostTimeLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp,
    isCostCtrlLip_iff.mpr fun _ u₁ _ u₂ _ _ _ ↦ by simp [one_mul, norm_euc1],
    (isCostLip_zero_const (d := 2) U 0 4 0).2.2.2, isInwardDyn_zero _ U 0 4 _,
    hasConvexDynCostImage_of_affine convex_Icc_euc1 0 4 (fun _ _ _ _ _ _ _ ↦ by simp)
      (fun _ _ _ _ _ _ _ ↦ by simp), fun x hx ↦ ?_⟩
  have hh : hstep 0 4 2 = 2 := by simp [hstep_def]; norm_num
  have hδ : deltaH 0 4 2 1 = -1 := by simp [deltaH_def, hstep_def]; norm_num
  have hidyn : ∀ (uNode : Euc[2] → Euc[1]) t,
      interpDyn (fun _ _ _ ↦ 0) hmesh2 htri2 uNode t x = 0 :=
    fun _ _ ↦ by rw [interpDyn_def]; exact p1NodalInterp_zero x
  have hicost_Icc : ∀ uNode s, (∀ P ∈ meshVertices mesh2, uNode P ∈ U) →
      interpCost L hmesh2 htri2 uNode s x ∈ Set.Icc (0 : ℝ) 1 := fun uNode s hu ↦ by
    rw [interpCost_def]; exact p1NodalInterp_mem_convex (convex_Icc 0 1) (fun P hP ↦ hu P hP) hx
  have hw0 : discreteValueW (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh2 htri2 U 0 4 1 2 0 x = -2 := by
    rw [discreteValueW_def]
    let uMin : ℕ → Euc[2] → Euc[1] := fun j _ ↦ if j = 0 then 0 else vec1 1
    refine csInf_image_eq_of_min (fun uArr huArr ↦ ?_) uMin
      (isDiscreteCtrl_iff.mpr fun j _ _ _ _ ↦ by dsimp [uMin]; split_ifs; exacts [hU0, hU1]) ?_
    · have hu' := isDiscreteCtrl_iff.mp huArr
      rw [discreteCost_zeroDyn_two, hh, hδ]
      linarith [
        (hicost_Icc (uArr 0) (gridTime 0 4 2 0) (fun P hP ↦ hu' 0 le_rfl (by omega) P hP)).1,
        (hicost_Icc (uArr 1) (gridTime 0 4 2 1) (fun P hP ↦ hu' 1 (by omega) (by omega) P hP)).2]
    · rw [discreteCost_zeroDyn_two, hh, hδ, interpCost_def, interpCost_def,
        (p1NodalInterp_congr (fun _ _ ↦ by simp [uMin, L]) x).trans (p1NodalInterp_zero x),
        (p1NodalInterp_congr (fun _ _ ↦ by simp [uMin, L, vec1_ofLp]) x).trans
          (p1NodalInterp_const 1 hx)]; norm_num
  have hw1 : discreteValueW (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh2 htri2 U 0 4 1 2 1 x = 0 := by
    rw [discreteValueW_def]
    refine csInf_image_eq_of_min (fun uArr huArr ↦ ?_) 0
      (isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hU0) ?_
    · rw [discreteCost_zeroDyn_one, hh]
      linarith [(hicost_Icc (uArr 1) (gridTime 0 4 2 1)
        (fun P hP ↦ (isDiscreteCtrl_iff.mp huArr) 1 le_rfl (by omega) P hP)).1]
    · rw [discreteCost_zeroDyn_one, interpCost_def,
        (p1NodalInterp_congr (fun _ _ ↦ by simp [L]) x).trans (p1NodalInterp_zero x), mul_zero]
  have hrhs_ge : (0 : ℝ) ≤ sInf ((fun uNode : Euc[2] → Euc[1] ↦
      hstep 0 4 2 * interpCost L hmesh2 htri2 uNode (gridTime 0 4 2 0) x +
        deltaH 0 4 2 1 * discreteValueW (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh2 htri2 U 0 4 1 2 1
          (x + hstep 0 4 2 • interpDyn (fun _ _ _ ↦ 0) hmesh2 htri2 uNode (gridTime 0 4 2 0) x))
      '' {uNode | ∀ P ∈ meshVertices mesh2, uNode P ∈ U}) := by
    refine le_csInf ⟨0, ⟨0, fun _ _ ↦ hU0, by
      dsimp only; rw [hidyn, smul_zero, add_zero, hw1, mul_zero, add_zero, interpCost_def,
        (p1NodalInterp_congr (fun _ _ ↦ by simp [L]) x).trans (p1NodalInterp_zero x), mul_zero]⟩⟩ ?_
    rintro _ ⟨uNode, huNode, rfl⟩; dsimp only
    rw [hidyn, smul_zero, add_zero, hw1, mul_zero, add_zero, hh]
    linarith [(hicost_Icc uNode (gridTime 0 4 2 0) huNode).1]
  linarith

end Erratum1

/-! ### 3. Erratum 5: Necessity of Tacit `Convex ℝ U` and `Convex ℝ (closure Ω)` -/

section Erratum5

/-- **Erratum 5a**: Without `Convex ℝ U` (`U = {vec1 (-1), vec1 1}`), an admissible nodal control
`uArr` can have off-node `P1` interpolant outside `U` (`0 ∉ U`). -/
theorem erratum_nonconvex_U :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let uMinus : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
    let uPlus : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let U : Set Euc[1] := {uMinus, uPlus}
    let uArr : ℕ → Euc[2] → Euc[1] := fun _ P ↦
      if P = TaylorHood.gridPoint 2 0 0 then uMinus else uPlus
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ ¬ Convex ℝ U ∧
      IsDiscreteCtrl mesh U 0 1 uArr ∧
      p1NodalInterp hmesh htri (uArr 0) (TaylorHood.vec2 (1 / 4) 0) ∉ U := by
  let uMinus : Euc[1] := vec1 (-1); let uPlus : Euc[1] := vec1 1
  let U : Set Euc[1] := {uMinus, uPlus}
  have hmid : (1 / 2 : ℝ) • uMinus + (1 / 2 : ℝ) • uPlus = 0 := by
    ext i; fin_cases i; simp [uMinus, uPlus, vec1_ofLp]
  have h0_not : (0 : Euc[1]) ∉ U := by
    rintro (h | h) <;> have h0 := congrArg (fun u : Euc[1] ↦ u.ofLp 0) h <;>
      simp [uMinus, uPlus, vec1_ofLp] at h0
  have hne : TaylorHood.gridPoint 2 1 0 ≠ TaylorHood.gridPoint 2 0 0 := fun h ↦ by
    have h0 := congrArg (fun x : Euc[2] ↦ x.ofLp 0) h; simp [TaylorHood.gridPoint_zero] at h0
  refine ⟨convex_closure_unitSquare, isCompact_singleton.insert _, ⟨uMinus, Or.inl rfl⟩,
    fun hc ↦ h0_not (hmid ▸ hc (Or.inl rfl : uMinus ∈ U) (Or.inr rfl : uPlus ∈ U)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)),
    isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ by dsimp; split_ifs <;> simp, ?_⟩
  rw [mid_gridPoint_01, p1NodalInterp_horiz_edge hmesh2 htri2 Nat.zero_lt_two
    (by norm_num) (by norm_num) (TaylorHood.lowerTri_mem_uniformTriMesh Nat.zero_lt_two 0 0)
    _ (by norm_num) (by norm_num)]
  simp only [↓reduceIte, hne, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num]
  change (1 / 2 : ℝ) • uMinus + (1 / 2 : ℝ) • uPlus ∉ U; rw [hmid]; exact h0_not

private lemma closure_rect_Ioo_eq {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure {x : Euc[2] | x.ofLp 0 ∈ Set.Ioo a b ∧ x.ofLp 1 ∈ Set.Ioo c d} =
      {x : Euc[2] | x.ofLp 0 ∈ Set.Icc a b ∧ x.ofLp 1 ∈ Set.Icc c d} := by
  let C : Set Euc[2] := {x | x.ofLp 0 ∈ Set.Icc a b ∧ x.ofLp 1 ∈ Set.Icc c d}
  have hC : IsClosed C :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))
  refine le_antisymm (closure_minimal (fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1,
    Ioo_subset_Icc_self hx.2⟩) hC) fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let m := TaylorHood.vec2 ((a + b) / 2) ((c + d) / 2)
  let t := min (1 / 2) (ε / (2 * (‖m - x‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  let y := (1 - t) • x + t • m
  have hm0 : m.ofLp 0 = (a + b) / 2 := TaylorHood.vec2_zero _ _
  have hm1 : m.ofLp 1 = (c + d) / 2 := TaylorHood.vec2_one _ _
  refine ⟨y, ⟨⟨by
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0]; nlinarith [hx.1.1],
      by simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0]; nlinarith [hx.1.2]⟩,
    ⟨by simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm1]; nlinarith [hx.2.1],
      by simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm1]; nlinarith [hx.2.2]⟩⟩,
    ?_⟩
  rw [dist_comm, dist_eq_norm, show y - x = t • (m - x) by dsimp [y]; module, norm_smul,
    Real.norm_of_nonneg ht0.le]
  calc t * ‖m - x‖ ≤ (ε / (2 * (‖m - x‖ + 1))) * ‖m - x‖ := by gcongr; exact min_le_right _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (m - x)]

/-- **Erratum 5b**: On the non-convex L-shaped domain `Ω_L` (`closure Ω_L` non-convex), all
standing regularity assumptions hold for `f(y, u, s) = (3/2 - clamp_[0,2] y_0,
1/2 - clamp_[0,2] y_1)` and `IsInwardDyn` holds at `h = 1`, yet fails at `h = 1/2`
(`(3/4, 7/4) ↦ (9/8, 9/8) ∉ closure Ω_L`). -/
theorem erratum_nonconvex_Omega_inward :
    let Ω_L : Set Euc[2] := {x | (x.ofLp 0 ∈ Set.Ioo 0 2 ∧ x.ofLp 1 ∈ Set.Ioo 0 1) ∨
      (x.ofLp 0 ∈ Set.Ioo 0 1 ∧ x.ofLp 1 ∈ Set.Ioo 0 2)}
    let U : Set Euc[1] := {0}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y _ _ ↦
      TaylorHood.vec2 (3 / 2 - max 0 (min 2 (y.ofLp 0))) (1 / 2 - max 0 (min 2 (y.ofLp 1)))
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0; let g : Euc[2] → ℝ := fun _ ↦ 0
    ¬ Convex ℝ (closure Ω_L) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧
      IsDynBounded f U 0 1 (3 / 2) ∧ IsCostBounded L g U 0 1 0 0 ∧ IsDynStateLip f U 0 1 2 ∧
      IsDynTimeLip f U 0 1 0 ∧ IsDynCtrlLip f U 0 1 0 ∧ IsCostStateLip L U 0 1 0 ∧
      IsCostTimeLip L U 0 1 0 ∧ IsCostCtrlLip L U 0 1 0 ∧ IsFinalCostLip g 0 ∧
      HasConvexDynCostImage f L U 0 1 ∧ IsInwardDyn f Ω_L U 0 1 1 ∧
      ¬ IsInwardDyn f Ω_L U 0 1 (1 / 2) := by
  let Ω_L : Set Euc[2] := {x | (x.ofLp 0 ∈ Set.Ioo 0 2 ∧ x.ofLp 1 ∈ Set.Ioo 0 1) ∨
    (x.ofLp 0 ∈ Set.Ioo 0 1 ∧ x.ofLp 1 ∈ Set.Ioo 0 2)}
  let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y _ _ ↦
    TaylorHood.vec2 (3 / 2 - max 0 (min 2 (y.ofLp 0))) (1 / 2 - max 0 (min 2 (y.ofLp 1)))
  have hcl : closure Ω_L =
      {x : Euc[2] | (x.ofLp 0 ∈ Set.Icc 0 2 ∧ x.ofLp 1 ∈ Set.Icc 0 1) ∨
        (x.ofLp 0 ∈ Set.Icc 0 1 ∧ x.ofLp 1 ∈ Set.Icc 0 2)} := by
    change closure ({x : Euc[2] | x.ofLp 0 ∈ Set.Ioo 0 2 ∧ x.ofLp 1 ∈ Set.Ioo 0 1} ∪
      {x : Euc[2] | x.ofLp 0 ∈ Set.Ioo 0 1 ∧ x.ofLp 1 ∈ Set.Ioo 0 2}) = _
    rw [closure_union, closure_rect_Ioo_eq (by norm_num) (by norm_num),
      closure_rect_Ioo_eq (by norm_num) (by norm_num)]; rfl
  have h98 : TaylorHood.vec2 (9 / 8) (9 / 8) ∉ closure Ω_L := by
    rw [hcl]
    rintro (⟨_, h1⟩ | ⟨h0, _⟩) <;> norm_num [TaylorHood.vec2_zero, TaylorHood.vec2_one] at *
  have hc2_cont : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 2 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hf_cont : Continuous (fun p : Euc[2] × Euc[1] × ℝ ↦ f p.1 p.2.1 p.2.2) := by
    rw [show (fun p : Euc[2] × Euc[1] × ℝ ↦ f p.1 p.2.1 p.2.2) = fun p ↦
        (3 / 2 - max 0 (min 2 (p.1.ofLp 0))) • TaylorHood.vec2 1 0 +
          (1 / 2 - max 0 (min 2 (p.1.ofLp 1))) • TaylorHood.vec2 0 1 from by
      ext p i; fin_cases i <;> simp [f, TaylorHood.vec2_zero, TaylorHood.vec2_one]]
    exact ((continuous_const.sub (hc2_cont.comp ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp
      continuous_fst))).smul continuous_const).add ((continuous_const.sub (hc2_cont.comp
      ((PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_fst))).smul continuous_const)
  have hc2_bdd : ∀ t : ℝ, 0 ≤ max (0 : ℝ) (min 2 t) ∧ max (0 : ℝ) (min 2 t) ≤ 2 := fun t ↦
    ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 2 t)⟩
  have hc_lip := isCostLip_zero_const (d := 2) ({(0 : Euc[1])}) 0 1 0
  refine ⟨fun hconv ↦ ?_, isCompact_singleton, ⟨0, rfl⟩, convex_singleton _,
    isDynBounded_iff.mpr ⟨hf_cont.continuousOn, fun y _ _ _ _ ↦ by
      rw [supNorm_vec2]
      exact max_le (abs_le.mpr ⟨by linarith [(hc2_bdd (y.ofLp 0)).2],
        by linarith [(hc2_bdd (y.ofLp 0)).1]⟩) (abs_le.mpr ⟨by linarith [(hc2_bdd (y.ofLp 1)).2],
        by linarith [(hc2_bdd (y.ofLp 1)).1]⟩)⟩,
    by simpa using isCostBounded_zero_const (d := 2) ({(0 : Euc[1])}) 0 1 0,
    isDynStateLip_iff.mpr fun y₁ y₂ _ _ _ _ ↦ ?_, isDynTimeLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp,
    isDynCtrlLip_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp, hc_lip.1, hc_lip.2.1, hc_lip.2.2.1,
    hc_lip.2.2.2, hasConvexDynCostImage_of_affine (convex_singleton _) 0 1
      (fun _ _ _ _ a b hab ↦ by rw [← add_smul, hab, one_smul]) (fun _ _ _ _ _ _ _ ↦ by ring),
    isInwardDyn_iff.mpr fun y hy _ _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · have ha : TaylorHood.vec2 (3 / 2) (3 / 4) ∈ closure Ω_L := by
      rw [hcl]; left; norm_num [TaylorHood.vec2_zero, TaylorHood.vec2_one]
    have hb : TaylorHood.vec2 (3 / 4) (3 / 2) ∈ closure Ω_L := by
      rw [hcl]; right; norm_num [TaylorHood.vec2_zero, TaylorHood.vec2_one]
    have hm := hconv ha hb (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • TaylorHood.vec2 (3 / 2) (3 / 4) +
        (1 / 2 : ℝ) • TaylorHood.vec2 (3 / 4) (3 / 2) = TaylorHood.vec2 (9 / 8) (9 / 8) by
      ext i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one] <;> norm_num] at hm
    exact h98 hm
  · have hc2 : ∀ s t : ℝ, |max (0 : ℝ) (min 2 s) - max 0 (min 2 t)| ≤ |s - t| := fun s t ↦
      (abs_max_sub_max_le 0 _ _).trans (abs_min_sub_min_le 2 s t)
    rw [show f y₁ 0 0 - f y₂ 0 0 = TaylorHood.vec2
        (max 0 (min 2 (y₂.ofLp 0)) - max 0 (min 2 (y₁.ofLp 0)))
        (max 0 (min 2 (y₂.ofLp 1)) - max 0 (min 2 (y₁.ofLp 1))) by
      ext i; fin_cases i <;> simp [f, TaylorHood.vec2_zero, TaylorHood.vec2_one]]
    have h0 := (hc2 (y₂.ofLp 0) (y₁.ofLp 0)).trans (abs_sub_le_norm_vec2 y₂ y₁)
    have h1 := (hc2 (y₂.ofLp 1) (y₁.ofLp 1)).trans
      ((abs_ofLp_le_supNorm (y₂ - y₁) 1).trans (supNorm_le_norm (y₂ - y₁)))
    rw [norm_sub_rev] at h0 h1
    exact (norm_vec2_le _ _).trans (by linarith)
  · rw [hcl] at hy
    have h0 : y.ofLp 0 ∈ Set.Icc (0 : ℝ) 2 := by
      rcases hy with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact ⟨h.1, h.2.trans (by norm_num)⟩
    have h1 : y.ofLp 1 ∈ Set.Icc (0 : ℝ) 2 := by
      rcases hy with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨h.1, h.2.trans (by norm_num)⟩
      · exact h
    rw [show y + (1 : ℝ) • f y 0 0 = TaylorHood.vec2 (3 / 2) (1 / 2) by
      ext i; fin_cases i
      · simp [f, TaylorHood.vec2_zero, min_eq_right h0.2, max_eq_right h0.1]
      · simp [f, TaylorHood.vec2_one, min_eq_right h1.2, max_eq_right h1.1], hcl]
    left; norm_num [TaylorHood.vec2_zero, TaylorHood.vec2_one]
  · have hy : TaylorHood.vec2 (3 / 4) (7 / 4) ∈ closure Ω_L := by
      rw [hcl]; right; norm_num [TaylorHood.vec2_zero, TaylorHood.vec2_one]
    have hm := (isInwardDyn_iff.mp h) _ hy 0 rfl 0 (left_mem_Icc.mpr zero_le_one)
    rw [show TaylorHood.vec2 (3 / 4) (7 / 4) + (1 / 2 : ℝ) • f (TaylorHood.vec2 (3 / 4) (7 / 4))
        0 0 = TaylorHood.vec2 (9 / 8) (9 / 8) by
      ext i; fin_cases i <;> simp [f, TaylorHood.vec2_zero, TaylorHood.vec2_one] <;> norm_num] at hm
    exact h98 hm

end Erratum5

end Papers.arxiv_2602_16574

end
