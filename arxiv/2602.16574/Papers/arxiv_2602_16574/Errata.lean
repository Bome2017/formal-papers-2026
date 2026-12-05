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
public import Papers.arxiv_2602_16574.ErrataScheme
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformSimplicialComplex

/-!
# Formalization Notes 2–4: Theorem 2, `V^k` Membership / `v_{h,k}^n` Convergence, and Appendix
Controls

Formal counterexamples and disproofs on `TaylorHood.unitSquareOpen` and
`TaylorHood.uniformTriMesh` verifying all standing assumptions of de Frutos and Novo
(`arXiv:2602.16574v1`) — see `Papers/arxiv_2602_16574/ErrataScheme.lean` for the shared witness
toolkit, Erratum 1, and Erratum 5:

1. **Erratum 2 (Theorem 2 `\label{th:acla}`)**:
   - `erratum_th2_zero_outside_support`: zeroing controls outside vertex support fails `U`
     admissibility when `0 ∉ U`.
   - `erratum_th2_frozen_time_index`: freezing step-`n` nodal minimizers fails optimality on
     non-autonomous problems (`cost - w^0 ≥ 2`).
   - `erratum_th2_fails_off_nodes`: nodal DPP minimizers fail optimality at off-node points.
2. **Erratum 3 (`w_{h,k}^n ∉ V^k`, `v_{h,k}^n ≠ w_{h,k}^n`, and `O(h+k)` failure)**:
   - `erratum_discreteValueW_not_in_Vk_and_ne_fullyDiscreteV`: `discreteValueW ... 2 1 ∉ V^1` and
     `discreteValueW ... 2 0 (0, 0) ≠ fullyDiscreteV ... 2 0 (0, 0)`.
   - `erratum_fullyDiscreteV_fails_linear_convergence`: `Ω(m^{-1/2})` error floor exceeding
     `C₁ h + C₂ k` under `(h, k)`-independent standing assumptions.
3. **Erratum 4 (Appendix Lemma 2 stationary nodal controls `u_n^j` and `\eqref{laLu}`)**:
   - `erratum_appendix_stationary_u`: stationary step-`0` nodal minimizer produces an `O(1)` gap
     `discreteCost - discreteValueW = 2` on every uniform mesh `m_mesh ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private abbrev mesh2 := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
private abbrev hmesh2 := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
private abbrev htri2 := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
private lemma mem_V2_00 : TaylorHood.gridPoint 2 0 0 ∈ meshVertices mesh2 :=
  gridPoint_mem_meshVertices Nat.zero_lt_two (by norm_num) (by norm_num)
private lemma mem_V2_10 : TaylorHood.gridPoint 2 1 0 ∈ meshVertices mesh2 :=
  gridPoint_mem_meshVertices Nat.zero_lt_two (by norm_num) (by norm_num)

/-! ### 2. Erratum 2: Theorem 2 Discrepancies -/

section Erratum2

/-- **Erratum 2a**: When `0 ∉ U` (e.g. `U = {WithLp.toLp 2 ![1]}`), all standing assumptions hold
and `uNode = ![1]` satisfies the nodal DPP equation, yet zeroing `u` outside vertex support breaks
`IsDiscreteCtrl`. -/
theorem erratum_th2_zero_outside_support :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let U : Set Euc[1] := {WithLp.toLp 2 ![1]}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : Euc[2] → ℝ := fun _ ↦ 0
    let uNode : Euc[2] → Euc[1] := fun _ ↦ WithLp.toLp 2 ![1]
    let uZeroPatch : ℕ → Euc[2] → Euc[1] := fun j P ↦
      if j = 0 ∧ P = TaylorHood.gridPoint 2 0 0 then WithLp.toLp 2 ![1] else 0
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧
      IsDynBounded f U 0 1 0 ∧ IsCostBounded L g U 0 1 0 0 ∧
      IsDynStateLip f U 0 1 0 ∧ IsDynTimeLip f U 0 1 0 ∧ IsDynCtrlLip f U 0 1 0 ∧
      IsCostStateLip L U 0 1 0 ∧ IsCostTimeLip L U 0 1 0 ∧ IsCostCtrlLip L U 0 1 0 ∧
      IsFinalCostLip g 0 ∧ IsInwardDyn f Ω U 0 1 (hstep 0 1 1) ∧
      HasConvexDynCostImage f L U 0 1 ∧ 0 ≤ deltaH 0 1 1 0 ∧
      (∀ P ∈ meshVertices mesh, uNode P ∈ U) ∧
      (∀ P ∈ meshVertices mesh,
        hstep 0 1 1 * L P (uNode P) (gridTime 0 1 1 0) +
          deltaH 0 1 1 0 * discreteValueW f L g hmesh htri U 0 1 0 1 1
            (P + hstep 0 1 1 • f P (uNode P) (gridTime 0 1 1 0)) =
          discreteValueW f L g hmesh htri U 0 1 0 1 0 P) ∧
      (0 : Euc[1]) ∉ U ∧ ¬ IsDiscreteCtrl mesh U 0 1 uZeroPatch := by
  let U : Set Euc[1] := {WithLp.toLp 2 ![1]}
  have hUne : U.Nonempty := ⟨WithLp.toLp 2 ![1], rfl⟩
  have hcb : IsCostBounded (fun (_ : Euc[2]) (_ : Euc[1]) _ ↦ (0 : ℝ)) (fun _ ↦ 0) U 0 1 0 0 :=
    by simpa using isCostBounded_zero_const (d := 2) U 0 1 0
  have hdl := isDynLip_zero (d := 2) U 0 1
  have hcl := isCostLip_zero_const (d := 2) U 0 1 0
  have hw0 : ∀ n z, discreteValueW (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) hmesh2 htri2
      U 0 1 0 1 n z = 0 := fun n z ↦ by
    have hle := abs_discreteValueW_le_uncond (f := fun _ _ _ ↦ 0) (lam := 0) hmesh2 htri2 hUne
      hcb zero_le_one Nat.zero_lt_one n z
    simpa [mul_zero, add_zero, abs_nonpos_iff] using hle
  refine ⟨convex_closure_unitSquare, isCompact_singleton, hUne, convex_singleton _,
    isDynBounded_zero _ 0 1, hcb, hdl.1, hdl.2.1, hdl.2.2, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2,
    isInwardDyn_zero _ _ 0 1 _, hasConvexDynCostImage_of_affine (convex_singleton _) 0 1
      (fun _ _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ _ ↦ by simp),
    by simp [deltaH_def], fun _ _ ↦ rfl, fun P _ ↦ ?_,
    fun h ↦ by have := congrArg (fun u : Euc[1] ↦ u.ofLp 0) h; simp at this, fun hadm ↦ ?_⟩
  · dsimp; rw [hw0 1 _, hw0 0 _]; ring
  · have hmem := isDiscreteCtrl_iff.mp hadm 0 le_rfl Nat.zero_lt_one (TaylorHood.gridPoint 2 1 0)
      mem_V2_10
    have hne : TaylorHood.gridPoint 2 1 0 ≠ TaylorHood.gridPoint 2 0 0 := fun h ↦ by
      have := congrArg (fun x : Euc[2] ↦ x 0) h; simp [TaylorHood.gridPoint_zero] at this
    simp only [Set.mem_singleton_iff, true_and, hne, ↓reduceIte] at hmem
    have h0 := congrArg (fun u : Euc[1] ↦ u.ofLp 0) hmem; norm_num at h0

private abbrev U11 : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc (-1) 1}
private lemma mem_U11_zero : (0 : Euc[1]) ∈ U11 := by
  change (0 : Euc[1]).ofLp 0 ∈ Set.Icc (-1) 1; norm_num
private lemma mem_U11_neg_one : vec1 (-1) ∈ U11 := by
  change (vec1 (-1)).ofLp 0 ∈ Set.Icc (-1) 1; simp [vec1_ofLp]
private lemma mem_U11_one : vec1 1 ∈ U11 := by
  change (vec1 1).ofLp 0 ∈ Set.Icc (-1) 1; simp [vec1_ofLp]

private lemma nonautonomous_standing (Ω : Set Euc[2]) (hconv : Convex ℝ (closure Ω)) :
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u s ↦ (1 - 2 * s) * u.ofLp 0
    let g : Euc[2] → ℝ := fun _ ↦ 0
    Convex ℝ (closure Ω) ∧ IsCompact U11 ∧ U11.Nonempty ∧ Convex ℝ U11 ∧
      IsDynBounded f U11 0 2 0 ∧ IsCostBounded L g U11 0 2 3 0 ∧
      IsDynStateLip f U11 0 2 0 ∧ IsDynTimeLip f U11 0 2 0 ∧ IsDynCtrlLip f U11 0 2 0 ∧
      IsCostStateLip L U11 0 2 0 ∧ IsCostTimeLip L U11 0 2 2 ∧ IsCostCtrlLip L U11 0 2 3 ∧
      IsFinalCostLip g 0 ∧ IsInwardDyn f Ω U11 0 2 (hstep 0 2 2) ∧
      HasConvexDynCostImage f L U11 0 2 := by
  let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u s ↦ (1 - 2 * s) * u.ofLp 0
  have hL_cont : ContinuousOn (fun p : Euc[2] × Euc[1] × ℝ ↦ L p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ U11 ×ˢ Set.Icc 0 2) :=
    ((continuous_const.sub (continuous_const.mul (continuous_snd.comp continuous_snd))).mul
      ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
        (continuous_fst.comp continuous_snd))).continuousOn
  have hc_bdd : IsCostBounded L (fun _ ↦ 0) U11 0 2 3 0 :=
    isCostBounded_iff.mpr ⟨hL_cont, continuous_const, fun _ u hu s hs ↦ by
      rw [abs_mul]; nlinarith [abs_nonneg (1 - 2 * s), abs_nonneg (u.ofLp 0),
        (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩ : |1 - 2 * s| ≤ 3),
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩ : |u.ofLp 0| ≤ 1)], fun _ ↦ by simp⟩
  have hdl := isDynLip_zero (d := 2) U11 0 2
  refine ⟨hconv, isCompact_Icc_euc1, ⟨0, mem_U11_zero⟩, convex_Icc_euc1,
    isDynBounded_zero U11 0 2, hc_bdd, hdl.1, hdl.2.1, hdl.2.2,
    isCostStateLip_iff.mpr fun _ _ _ _ _ _ ↦ by simp,
    isCostTimeLip_iff.mpr fun _ u hu s₁ _ s₂ _ ↦ ?_,
    isCostCtrlLip_iff.mpr fun _ u₁ _ u₂ _ s hs ↦ ?_,
    (isCostLip_zero_const (d := 2) U11 0 2 0).2.2.2, isInwardDyn_zero _ U11 0 2 _,
    hasConvexDynCostImage_of_affine convex_Icc_euc1 0 2 (fun _ _ _ _ _ _ _ ↦ by simp)
      (fun _ _ _ _ _ _ _ ↦ by dsimp; ring)⟩
  · have h2 : |u.ofLp 0| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    calc |L 0 u s₁ - L 0 u s₂| = 2 * |u.ofLp 0| * |s₁ - s₂| := by
          rw [show (1 - 2 * s₁) * u.ofLp 0 - (1 - 2 * s₂) * u.ofLp 0 =
            (-2 * u.ofLp 0) * (s₁ - s₂) by ring, abs_mul, abs_mul, abs_neg, abs_two]
      _ ≤ 2 * |s₁ - s₂| := by nlinarith [abs_nonneg (s₁ - s₂)]
  · have h1 : |1 - 2 * s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    calc |L 0 u₁ s - L 0 u₂ s| = |1 - 2 * s| * ‖u₁ - u₂‖ := by
          rw [show (1 - 2 * s) * u₁.ofLp 0 - (1 - 2 * s) * u₂.ofLp 0 =
            (1 - 2 * s) * (u₁ - u₂).ofLp 0 by simp; ring, abs_mul, norm_euc1]
      _ ≤ 3 * ‖u₁ - u₂‖ := by gcongr

private lemma nonautonomous_frozen_ineq {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh) :
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u s ↦ (1 - 2 * s) * u.ofLp 0
    let g : Euc[2] → ℝ := fun _ ↦ 0
    (∀ x ∈ closure Ω,
      discreteValueW f L g hmesh htri U11 0 2 0 2 1 x = -1 ∧
      discreteValueW f L g hmesh htri U11 0 2 0 2 0 x = -2) ∧
    (∀ uNode₀ : Euc[2] → Euc[1], (∀ R ∈ meshVertices mesh, uNode₀ R ∈ U11) →
      (∀ R ∈ meshVertices mesh,
        hstep 0 2 2 * L R (uNode₀ R) (gridTime 0 2 2 0) +
          deltaH 0 2 2 0 * discreteValueW f L g hmesh htri U11 0 2 0 2 1
            (R + hstep 0 2 2 • f R (uNode₀ R) (gridTime 0 2 2 0)) =
          discreteValueW f L g hmesh htri U11 0 2 0 2 0 R) →
      ∀ P ∈ meshVertices mesh, ∀ uArr, IsDiscreteCtrl mesh U11 0 2 uArr → uArr 1 P = uNode₀ P →
        discreteCost f L g hmesh htri 0 2 0 2 0 P uArr -
          discreteValueW f L g hmesh htri U11 0 2 0 2 0 P ≥ 2) := by
  let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u s ↦ (1 - 2 * s) * u.ofLp 0
  have hh : hstep 0 2 2 = 1 := by simp [hstep_def]
  have hδ : deltaH 0 2 2 0 = 1 := by simp [deltaH_def]
  have ht0 : gridTime 0 2 2 0 = 0 := gridTime_zero _ _ _
  have ht1 : gridTime 0 2 2 1 = 1 := by simp [gridTime_def, hstep_def]
  have hw_vals : ∀ x ∈ closure Ω,
      discreteValueW (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh htri U11 0 2 0 2 1 x = -1 ∧
      discreteValueW (fun _ _ _ ↦ 0) L (fun _ ↦ 0) hmesh htri U11 0 2 0 2 0 x = -2 := by
    intro x hx
    have hicost_bd : ∀ uNode s, (∀ R ∈ meshVertices mesh, uNode R ∈ U11) →
        (s = 0 ∨ s = 1) → interpCost L hmesh htri uNode s x ∈ Set.Icc (-1 : ℝ) 1 := by
      intro uNode s hu hs; rw [interpCost_def]
      refine p1NodalInterp_mem_convex (convex_Icc (-1) 1) (fun R hR ↦ ?_) hx
      have hm := hu R hR; rcases hs with rfl | rfl <;> dsimp [L]
      · simpa using hm
      · exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    refine ⟨?_, ?_⟩
    · rw [discreteValueW_def]
      refine csInf_image_eq_of_min (fun v hv ↦ ?_) (fun _ _ ↦ vec1 1)
        (isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ mem_U11_one) ?_
      · rw [discreteCost_zeroDyn_one, hh, ht1, one_mul]
        exact (hicost_bd (v 1) 1 (fun R hR ↦ (isDiscreteCtrl_iff.mp hv) 1 le_rfl (by omega) R hR)
          (Or.inr rfl)).1
      · rw [discreteCost_zeroDyn_one, hh, ht1, one_mul, interpCost_def]
        exact (p1NodalInterp_congr (fun _ _ ↦ by simp [L, vec1_ofLp]; norm_num) x).trans
          (p1NodalInterp_const (-1) hx)
    · rw [discreteValueW_def]
      let uOpt : ℕ → Euc[2] → Euc[1] := fun j _ ↦ if j = 0 then vec1 (-1) else vec1 1
      refine csInf_image_eq_of_min (fun v hv ↦ ?_) uOpt
        (isDiscreteCtrl_iff.mpr fun j _ _ _ _ ↦ by
          dsimp [uOpt]; split_ifs; exacts [mem_U11_neg_one, mem_U11_one]) ?_
      · have hv' := isDiscreteCtrl_iff.mp hv
        rw [discreteCost_zeroDyn_two, hh, hδ, ht0, ht1, one_mul, one_mul]
        linarith [(hicost_bd (v 0) 0 (fun R hR ↦ hv' 0 le_rfl (by omega) R hR) (Or.inl rfl)).1,
          (hicost_bd (v 1) 1 (fun R hR ↦ hv' 1 (by omega) (by omega) R hR) (Or.inr rfl)).1]
      · rw [discreteCost_zeroDyn_two, hh, hδ, ht0, ht1, one_mul, one_mul, interpCost_def,
          interpCost_def, (p1NodalInterp_congr (fun _ _ ↦ by simp [uOpt, L, vec1_ofLp]) x).trans
            (p1NodalInterp_const (-1) hx),
          (p1NodalInterp_congr (fun _ _ ↦ by simp [uOpt, L, vec1_ofLp]; norm_num) x).trans
            (p1NodalInterp_const (-1) hx)]; norm_num
  refine ⟨hw_vals, fun uNode₀ _ hopt P hP uArr huArr hu1 ↦ ?_⟩
  have huNode_eq : (uNode₀ P).ofLp 0 = -1 := by
    have hoptP := hopt P hP; obtain ⟨hw1P, hw0P⟩ := hw_vals P (meshVertices_subset_closure hmesh hP)
    rw [hh, hδ, ht0, smul_zero, add_zero, hw1P, hw0P] at hoptP; dsimp only [L] at hoptP; linarith
  have hc0 : -1 ≤ interpCost L hmesh htri (uArr 0) 0 P := by
    rw [interpCost_def, p1NodalInterp_apply_vertex _ hP]
    have hm := (isDiscreteCtrl_iff.mp huArr) 0 le_rfl (by omega) P hP
    dsimp [L]; simpa using hm.1
  have hc1 : interpCost L hmesh htri (uArr 1) 1 P = 1 := by
    rw [interpCost_def, p1NodalInterp_apply_vertex _ hP]
    dsimp [L]; rw [hu1, huNode_eq]; norm_num
  rw [discreteCost_zeroDyn_two, hh, hδ, ht0, ht1, one_mul, one_mul, hc1,
    (hw_vals P (meshVertices_subset_closure hmesh hP)).2]
  linarith

/-- **Erratum 2b**: On non-autonomous `L(x, u, s) = (1 - 2s) u_0` (`N = 2, t₀ = 0, T = 2`),
all standing assumptions hold and a nodal DPP minimizer `uNode₀` exists, yet reusing `uNode₀` at
step `1` fails optimality at every mesh node (`cost > -2 = w^0`). -/
theorem erratum_th2_frozen_time_index :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let U : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc (-1) 1}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u s ↦ (1 - 2 * s) * u.ofLp 0
    let g : Euc[2] → ℝ := fun _ ↦ 0
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧ IsDynBounded f U 0 2 0 ∧
      IsCostBounded L g U 0 2 3 0 ∧ IsDynStateLip f U 0 2 0 ∧ IsDynTimeLip f U 0 2 0 ∧
      IsDynCtrlLip f U 0 2 0 ∧ IsCostStateLip L U 0 2 0 ∧ IsCostTimeLip L U 0 2 2 ∧
      IsCostCtrlLip L U 0 2 3 ∧ IsFinalCostLip g 0 ∧ IsInwardDyn f Ω U 0 2 (hstep 0 2 2) ∧
      HasConvexDynCostImage f L U 0 2 ∧ 0 ≤ deltaH 0 2 2 0 ∧ (meshVertices mesh).Nonempty ∧
      (0 : Euc[1]) ∈ U ∧
      (∃ uNode₀ : Euc[2] → Euc[1], (∀ Q ∈ meshVertices mesh, uNode₀ Q ∈ U) ∧
        (∀ Q ∈ meshVertices mesh,
          hstep 0 2 2 * L Q (uNode₀ Q) (gridTime 0 2 2 0) +
            deltaH 0 2 2 0 * discreteValueW f L g hmesh htri U 0 2 0 2 1
              (Q + hstep 0 2 2 • f Q (uNode₀ Q) (gridTime 0 2 2 0)) =
            discreteValueW f L g hmesh htri U 0 2 0 2 0 Q)) ∧
      ∀ P ∈ meshVertices mesh, ∀ uNode₀ : Euc[2] → Euc[1], (∀ Q ∈ meshVertices mesh, uNode₀ Q ∈ U) →
        (∀ Q ∈ meshVertices mesh,
          hstep 0 2 2 * L Q (uNode₀ Q) (gridTime 0 2 2 0) +
            deltaH 0 2 2 0 * discreteValueW f L g hmesh htri U 0 2 0 2 1
              (Q + hstep 0 2 2 • f Q (uNode₀ Q) (gridTime 0 2 2 0)) =
            discreteValueW f L g hmesh htri U 0 2 0 2 0 Q) →
        ∀ uArr, IsDiscreteCtrl mesh U 0 2 uArr → uArr 1 P = uNode₀ P →
          discreteValueW f L g hmesh htri U 0 2 0 2 0 P <
            discreteCost f L g hmesh htri 0 2 0 2 0 P uArr := by
  rcases nonautonomous_standing TaylorHood.unitSquareOpen convex_closure_unitSquare with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hi := nonautonomous_frozen_ineq hmesh2 htri2
  have hδ : 0 ≤ deltaH 0 2 2 0 := by simp [deltaH_def]
  obtain ⟨uNodeOpt, hu_mem, hu_opt⟩ := exists_nodewise_dpp_minimizers hmesh2 htri2 h2 h3 h5 h6
    (by norm_num) (N := 2) hδ h1 h14 (lam := 0)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hδ,
    ⟨_, mem_V2_00⟩, mem_U11_zero, ⟨uNodeOpt 0, hu_mem 0 Nat.zero_lt_two, hu_opt 0 Nat.zero_lt_two⟩,
    fun P hP uNode₀ hu0 hopt uArr huArr hu1 ↦ by
      linarith [hi.2 uNode₀ hu0 hopt P hP uArr huArr hu1]⟩

private abbrev fx2c (y : Euc[2]) (u : Euc[1]) : ℝ :=
  4 * (3 / 8 + min (max 0 (min 1 (y.ofLp 0))) (1 / 2) -
    max 0 (min 1 (y.ofLp 0)) + u.ofLp 0 / 8)
private abbrev f2c (y : Euc[2]) (u : Euc[1]) (_ : ℝ) : Euc[2] := TaylorHood.vec2 (fx2c y u) 0
private abbrev g2c (y : Euc[2]) : ℝ := |max 0 (min 1 (y.ofLp 0)) - 1 / 2|

private lemma gridPoint_2_0_0 : TaylorHood.gridPoint 2 0 0 = TaylorHood.vec2 0 0 := by
  ext i; fin_cases i <;> simp [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one]

private lemma gridPoint_2_1_0 : TaylorHood.gridPoint 2 1 0 = TaylorHood.vec2 (1 / 2) 0 := by
  ext i; fin_cases i <;> simp [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one]

private lemma vec2_add_smul_x0 (x a r : ℝ) :
    TaylorHood.vec2 x 0 + a • TaylorHood.vec2 r 0 = TaylorHood.vec2 (x + a * r) 0 := by
  ext i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]

private lemma f2c_of_le_half {y : Euc[2]} (hy0 : 0 ≤ y.ofLp 0) (hy1 : y.ofLp 0 ≤ 1 / 2)
    (u : Euc[1]) (s : ℝ) : f2c y u s = TaylorHood.vec2 (3 / 2 + u.ofLp 0 / 2) 0 := by
  change TaylorHood.vec2 (fx2c y u) 0 = TaylorHood.vec2 (3 / 2 + u.ofLp 0 / 2) 0
  congr 1; dsimp only [fx2c]
  rw [unitClamp_of_mem_Icc ⟨hy0, by linarith⟩, min_eq_left hy1]; ring

private lemma interpDyn_f2c_mid (uNode : Euc[2] → Euc[1]) (t : ℝ) :
    interpDyn f2c hmesh2 htri2 uNode t (TaylorHood.vec2 (1 / 4) 0) =
      TaylorHood.vec2 (3 / 2 + ((uNode (TaylorHood.gridPoint 2 0 0)).ofLp 0 +
        (uNode (TaylorHood.gridPoint 2 1 0)).ofLp 0) / 4) 0 := by
  rw [interpDyn_def, mid_gridPoint_01, p1NodalInterp_horiz_edge hmesh2 htri2 Nat.zero_lt_two
    (by norm_num) (by norm_num) (TaylorHood.lowerTri_mem_uniformTriMesh Nat.zero_lt_two 0 0) _
    (by norm_num) (by norm_num),
    f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
      (by norm_num [TaylorHood.gridPoint_zero]),
    f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
      (by norm_num [TaylorHood.gridPoint_zero])]
  ext i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]; ring

private lemma standing_2c3a (T : ℝ) {N : ℕ} (_hN : 0 < N) (hh : hstep 0 T N = 1 / 4) :
    Convex ℝ (closure TaylorHood.unitSquareOpen) ∧ IsCompact U11 ∧ U11.Nonempty ∧
      Convex ℝ U11 ∧ IsDynBounded f2c U11 0 T 2 ∧
      IsCostBounded (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) g2c U11 0 T 0 (1 / 2) ∧
      IsDynStateLip f2c U11 0 T 8 ∧ IsDynTimeLip f2c U11 0 T 0 ∧
      IsDynCtrlLip f2c U11 0 T (1 / 2) ∧
      IsCostStateLip (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U11 0 T 0 ∧
      IsCostTimeLip (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U11 0 T 0 ∧
      IsCostCtrlLip (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U11 0 T 0 ∧
      IsFinalCostLip g2c 1 ∧ IsInwardDyn f2c TaylorHood.unitSquareOpen U11 0 T (hstep 0 T N) ∧
      HasConvexDynCostImage f2c (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U11 0 T := by
  refine standing_unitSquare_x0 isCompact_Icc_euc1 ⟨0, mem_U11_zero⟩ convex_Icc_euc1
    (fx := fx2c) (c := 1 / 2) (fun _ ht ↦ abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact continuous_const.mul (Continuous.add (Continuous.sub (Continuous.add continuous_const
      (Continuous.min (continuous_unitClamp.comp
        ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst)) continuous_const))
      (continuous_unitClamp.comp ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst)))
      (Continuous.div_const
        ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_snd) 8))
  · intro y u hu; dsimp only [fx2c]; have hcc := unitClamp_mem_Icc (y.ofLp 0)
    have hmin : max (0 : ℝ) (min 1 (y.ofLp 0)) - 1 / 2 ≤
        min (max (0 : ℝ) (min 1 (y.ofLp 0))) (1 / 2) :=
      le_min (by linarith) (by linarith [hcc.2])
    exact abs_le.mpr ⟨by linarith [hu.1, hmin],
      by linarith [hu.2, min_le_left (max (0 : ℝ) (min 1 (y.ofLp 0))) (1 / 2), hcc.1]⟩
  · intro y₁ y₂ u _; dsimp only [fx2c]
    have hm : |min (max (0 : ℝ) (min 1 (y₁.ofLp 0))) (1 / 2) -
          min (max 0 (min 1 (y₂.ofLp 0))) (1 / 2)| ≤
        |max (0 : ℝ) (min 1 (y₁.ofLp 0)) - max 0 (min 1 (y₂.ofLp 0))| := by
      rw [min_comm _ (1 / 2), min_comm _ (1 / 2)]
      exact abs_min_sub_min_le (1 / 2) _ _
    rw [show 4 * (3 / 8 + min (max 0 (min 1 (y₁.ofLp 0))) (1 / 2) -
          max 0 (min 1 (y₁.ofLp 0)) + u.ofLp 0 / 8) -
        4 * (3 / 8 + min (max 0 (min 1 (y₂.ofLp 0))) (1 / 2) -
          max 0 (min 1 (y₂.ofLp 0)) + u.ofLp 0 / 8) =
        4 * ((min (max 0 (min 1 (y₁.ofLp 0))) (1 / 2) -
            min (max 0 (min 1 (y₂.ofLp 0))) (1 / 2)) -
          (max 0 (min 1 (y₁.ofLp 0)) - max 0 (min 1 (y₂.ofLp 0)))) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have ht := (abs_sub _ (max (0 : ℝ) (min 1 (y₁.ofLp 0)) -
      max 0 (min 1 (y₂.ofLp 0)))).trans (add_le_add hm le_rfl)
    linarith [abs_unitClamp_sub_le (y₁.ofLp 0) (y₂.ofLp 0), abs_sub_le_norm_vec2 y₁ y₂]
  · intro y u₁ _ u₂ _
    rw [show fx2c y u₁ - fx2c y u₂ = (u₁ - u₂).ofLp 0 / 2 by
      dsimp only [fx2c]; simp only [PiLp.sub_apply]; ring,
      abs_div, abs_two, ← norm_euc1]; ring_nf; rfl
  · intro y u₁ u₂ a b hab
    dsimp only [fx2c]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc 4 * (3 / 8 + min (max 0 (min 1 (y.ofLp 0))) (1 / 2) - max 0 (min 1 (y.ofLp 0)) +
            (a * u₁.ofLp 0 + b * u₂.ofLp 0) / 8)
        = (a + b) * (4 * (3 / 8 + min (max 0 (min 1 (y.ofLp 0))) (1 / 2) -
            max 0 (min 1 (y.ofLp 0)))) + (a * u₁.ofLp 0 + b * u₂.ofLp 0) / 2 := by
          rw [hab]; ring
      _ = _ := by ring
  · intro y hy u hu; rw [TaylorHood.closure_unitSquareOpen] at hy; rw [hh]; dsimp only [fx2c]
    rw [show y.ofLp 0 + (1 / 4 : ℝ) * (4 * (3 / 8 + min (max 0 (min 1 (y.ofLp 0))) (1 / 2) -
          max 0 (min 1 (y.ofLp 0)) + u.ofLp 0 / 8)) =
        3 / 8 + min (y.ofLp 0) (1 / 2) + u.ofLp 0 / 8 by
      rw [unitClamp_of_mem_Icc hy.1]; ring]
    exact ⟨by linarith [hu.1, le_min hy.1.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)],
      by linarith [min_le_right (y.ofLp 0) (1 / 2), hu.2]⟩

private lemma interpFinal_g2c_eq {y : Euc[2]} (hy : y ∈ closure TaylorHood.unitSquareOpen) :
    interpFinal g2c hmesh2 htri2 y = g2c y := by
  have h := interpFinal_abs_sub_cut hmesh2 htri2 Nat.zero_lt_two (by omega : 1 ≤ 2)
    (fun _ hT ↦ (TaylorHood.mem_uniformTriMesh_iff Nat.zero_lt_two).mp hT) hy
  norm_num at h; exact h

private lemma interpFinal_g2c_nonneg (z : Euc[2]) : 0 ≤ interpFinal g2c hmesh2 htri2 z := by
  by_cases hz : z ∈ closure TaylorHood.unitSquareOpen
  · rw [interpFinal_g2c_eq hz]; exact abs_nonneg _
  · rw [interpFinal_def, p1NodalInterp_eq_zero_of_notMem_closure _ hz]

private lemma step_f2c_P1_eq {u : Euc[1]} (s : ℝ) :
    TaylorHood.gridPoint 2 1 0 + (1 / 4 : ℝ) • f2c (TaylorHood.gridPoint 2 1 0) u s =
      TaylorHood.vec2 (7 / 8 + u.ofLp 0 / 8) 0 := by
  rw [f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
    (by norm_num [TaylorHood.gridPoint_zero]), gridPoint_2_1_0, vec2_add_smul_x0]; congr 1; ring

private lemma step_f2c_P1_mem {u : Euc[1]} (hu : u ∈ U11) (s : ℝ) :
    TaylorHood.gridPoint 2 1 0 + (1 / 4 : ℝ) • f2c (TaylorHood.gridPoint 2 1 0) u s ∈
      closure TaylorHood.unitSquareOpen := by
  rw [step_f2c_P1_eq]
  exact unitSquare_vec2_mem _ 0 ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by norm_num)

private lemma g2c_step_P1_ge {u : Euc[1]} (hu : u ∈ U11) (s : ℝ) :
    1 / 4 ≤ g2c (TaylorHood.gridPoint 2 1 0 +
      (1 / 4 : ℝ) • f2c (TaylorHood.gridPoint 2 1 0) u s) := by
  rw [step_f2c_P1_eq]
  change (1 / 4 : ℝ) ≤ |max (0 : ℝ) (min 1 ((TaylorHood.vec2 (7 / 8 + u.ofLp 0 / 8) 0).ofLp 0)) -
    1 / 2|
  rw [TaylorHood.vec2_zero, unitClamp_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  linarith [hu.1, le_abs_self (7 / 8 + u.ofLp 0 / 8 - 1 / 2)]

private lemma w2c_oneStep_vals (T : ℝ) {N n : ℕ} (hn1 : n + 1 = N) (hh : hstep 0 T N = 1 / 4) :
    discreteValueW f2c (fun _ _ _ ↦ 0) g2c hmesh2 htri2 U11 0 T 0 N n (TaylorHood.vec2 (1 / 4) 0) =
        0 ∧
      discreteValueW f2c (fun _ _ _ ↦ 0) g2c hmesh2 htri2 U11 0 T 0 N n
        (TaylorHood.gridPoint 2 0 0) = 0 ∧
      discreteValueW f2c (fun _ _ _ ↦ 0) g2c hmesh2 htri2 U11 0 T 0 N n
        (TaylorHood.gridPoint 2 1 0) = 1 / 4 := by
  have hcost_eq : ∀ z uArr, discreteCost f2c (fun _ _ _ ↦ 0) g2c hmesh2 htri2 0 T 0 N n z uArr =
      interpFinal g2c hmesh2 htri2
        (z + (1 / 4 : ℝ) • interpDyn f2c hmesh2 htri2 (uArr n) (gridTime 0 T N n) z) :=
    fun z uArr ↦ by
      rw [discreteCost_step _ _ _ _ _ _ _ _ (by omega : n < N), hn1, discreteCost_N, hh,
        show deltaH 0 T N 0 = 1 by simp [deltaH_def], interpCost_def,
        show (fun (_ : Euc[2]) ↦ (0 : ℝ)) = 0 from rfl, p1NodalInterp_zero, mul_zero,
        zero_add, one_mul]
  have h0m := unitSquare_vec2_mem (1 / 2) 0 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteValueW_def]
    refine csInf_image_eq_of_min (fun uArr _ ↦ hcost_eq _ uArr ▸ interpFinal_g2c_nonneg _)
      (fun _ _ ↦ vec1 (-1)) (isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ mem_U11_neg_one) ?_
    rw [hcost_eq, interpDyn_f2c_mid, vec1_ofLp, show (3 / 2 + (-1 + -1) / 4 : ℝ) = 1 by norm_num,
      vec2_add_smul_x0, show (1 / 4 + 1 / 4 * 1 : ℝ) = 1 / 2 by norm_num, interpFinal_g2c_eq h0m]
    norm_num [g2c, TaylorHood.vec2_zero]
  · rw [discreteValueW_def]
    refine csInf_image_eq_of_min (fun uArr _ ↦ hcost_eq _ uArr ▸ interpFinal_g2c_nonneg _)
      (fun _ _ ↦ vec1 1) (isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ mem_U11_one) ?_
    rw [hcost_eq, interpDyn_def, p1NodalInterp_apply_vertex _ mem_V2_00,
      f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
        (by norm_num [TaylorHood.gridPoint_zero]),
      vec1_ofLp, show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num, gridPoint_2_0_0, vec2_add_smul_x0,
      show (0 + 1 / 4 * 2 : ℝ) = 1 / 2 by norm_num, interpFinal_g2c_eq h0m]
    norm_num [g2c, TaylorHood.vec2_zero]
  · rw [discreteValueW_def]
    refine csInf_image_eq_of_min (fun uArr huArr ↦ ?_) (fun _ _ ↦ vec1 (-1))
      (isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ mem_U11_neg_one) ?_
    · have hu' := (isDiscreteCtrl_iff.mp huArr) n le_rfl (by omega) _ mem_V2_10
      rw [hcost_eq, interpDyn_def, p1NodalInterp_apply_vertex _ mem_V2_10,
        interpFinal_g2c_eq (step_f2c_P1_mem hu' _)]
      exact g2c_step_P1_ge hu' _
    · rw [hcost_eq, interpDyn_def, p1NodalInterp_apply_vertex _ mem_V2_10, step_f2c_P1_eq,
        vec1_ofLp, show (7 / 8 + -1 / 8 : ℝ) = 3 / 4 by norm_num,
        interpFinal_g2c_eq (unitSquare_vec2_mem (3 / 4) 0 (by norm_num) (by norm_num))]
      norm_num [g2c, TaylorHood.vec2_zero]

/-- **Erratum 2c**: Even for `N = 1, n = 0, t₀ = 0, T = 1/4, λ = 0`, all standing assumptions hold
and a nodal DPP minimizer `uNode` exists, yet any control matching `uNode` on active nodes fails
optimality at off-node `x = (1/4, 0)` (`0 < 1/8`). -/
theorem erratum_th2_fails_off_nodes :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let U : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc (-1) 1}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y u _ ↦
      TaylorHood.vec2 (4 * (3 / 8 + min (max 0 (min 1 (y.ofLp 0))) (1 / 2) -
        max 0 (min 1 (y.ofLp 0)) + u.ofLp 0 / 8)) 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : Euc[2] → ℝ := fun y ↦ |max 0 (min 1 (y.ofLp 0)) - 1 / 2|
    let x := TaylorHood.vec2 (1 / 4) 0
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧
      IsDynBounded f U 0 (1 / 4) 2 ∧ IsCostBounded L g U 0 (1 / 4) 0 (1 / 2) ∧
      IsDynStateLip f U 0 (1 / 4) 8 ∧ IsDynTimeLip f U 0 (1 / 4) 0 ∧
      IsDynCtrlLip f U 0 (1 / 4) (1 / 2) ∧ IsCostStateLip L U 0 (1 / 4) 0 ∧
      IsCostTimeLip L U 0 (1 / 4) 0 ∧ IsCostCtrlLip L U 0 (1 / 4) 0 ∧
      IsFinalCostLip g 1 ∧ IsInwardDyn f Ω U 0 (1 / 4) (hstep 0 (1 / 4) 1) ∧
      HasConvexDynCostImage f L U 0 (1 / 4) ∧ 0 ≤ deltaH 0 (1 / 4) 1 0 ∧ x ∈ closure Ω ∧
      (0 : Euc[1]) ∈ U ∧
      (∃ uNode : Euc[2] → Euc[1], (∀ P ∈ meshVertices mesh, uNode P ∈ U) ∧
        (∀ P ∈ meshVertices mesh,
          hstep 0 (1 / 4) 1 * L P (uNode P) (gridTime 0 (1 / 4) 1 0) +
            deltaH 0 (1 / 4) 1 0 * discreteValueW f L g hmesh htri U 0 (1 / 4) 0 1 1
              (P + hstep 0 (1 / 4) 1 • f P (uNode P) (gridTime 0 (1 / 4) 1 0)) =
            discreteValueW f L g hmesh htri U 0 (1 / 4) 0 1 0 P)) ∧
      ∀ uNode : Euc[2] → Euc[1], (∀ P ∈ meshVertices mesh, uNode P ∈ U) →
        (∀ P ∈ meshVertices mesh,
          hstep 0 (1 / 4) 1 * L P (uNode P) (gridTime 0 (1 / 4) 1 0) +
            deltaH 0 (1 / 4) 1 0 * discreteValueW f L g hmesh htri U 0 (1 / 4) 0 1 1
              (P + hstep 0 (1 / 4) 1 • f P (uNode P) (gridTime 0 (1 / 4) 1 0)) =
            discreteValueW f L g hmesh htri U 0 (1 / 4) 0 1 0 P) →
        ∀ uArr, (∀ P ∈ meshVertices mesh, p1NodalHat hmesh htri P x ≠ 0 → uArr 0 P = uNode P) →
          discreteValueW f L g hmesh htri U 0 (1 / 4) 0 1 0 x <
            discreteCost f L g hmesh htri 0 (1 / 4) 0 1 0 x uArr := by
  have hh : hstep 0 (1 / 4) 1 = 1 / 4 := by simp [hstep_def]
  have hδ : deltaH 0 (1 / 4) 1 0 = 1 := by simp [deltaH_def]
  have hδ0 : 0 ≤ deltaH 0 (1 / 4) 1 0 := by simp [deltaH_def]
  rcases standing_2c3a (1 / 4) Nat.zero_lt_one hh with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hw := w2c_oneStep_vals (1 / 4) (N := 1) (n := 0) rfl hh
  obtain ⟨uNodeOpt, hu_mem, hu_opt⟩ := exists_nodewise_dpp_minimizers hmesh2 htri2 h2 h3 h5 h6
    (by norm_num) (N := 1) hδ0 h1 h14 (lam := 0)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hδ0,
    unitSquare_vec2_mem (1 / 4) 0 (by norm_num) (by norm_num), mem_U11_zero,
    ⟨uNodeOpt 0, hu_mem 0 Nat.zero_lt_one, hu_opt 0 Nat.zero_lt_one⟩,
    fun uNode huNode hopt uArr huArr ↦ ?_⟩
  have hu0 : (uNode (TaylorHood.gridPoint 2 0 0)).ofLp 0 = 1 := by
    have hopt0 := hopt _ mem_V2_00
    have hin := (isInwardDyn_iff.mp h14) _ (meshVertices_subset_closure hmesh2 mem_V2_00) _
      (huNode _ mem_V2_00) 0 (left_mem_Icc.mpr (by norm_num))
    rw [discreteValueW_N _ _ _ _ _ _ h3, hw.2.1, hh, hδ, gridTime_zero, mul_zero, zero_add,
      one_mul, interpFinal_g2c_eq (hh ▸ hin)] at hopt0
    change g2c (TaylorHood.gridPoint 2 0 0 +
      (1 / 4 : ℝ) • f2c (TaylorHood.gridPoint 2 0 0) (uNode (TaylorHood.gridPoint 2 0 0)) 0) =
      0 at hopt0
    rw [f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
      (by norm_num [TaylorHood.gridPoint_zero]), gridPoint_2_0_0, vec2_add_smul_x0] at hopt0
    change |max (0 : ℝ) (min 1 ((TaylorHood.vec2 (0 + 1 / 4 * (3 / 2 + _)) 0).ofLp 0)) -
      1 / 2| = 0 at hopt0
    have hu0_mem := huNode _ mem_V2_00
    rw [gridPoint_2_0_0] at hu0_mem
    rw [TaylorHood.vec2_zero, unitClamp_of_mem_Icc ⟨by linarith [hu0_mem.1],
      by linarith [hu0_mem.2]⟩, abs_eq_zero] at hopt0
    rw [gridPoint_2_0_0]; linarith
  have hu1 : (uNode (TaylorHood.gridPoint 2 1 0)).ofLp 0 = -1 := by
    have hopt1 := hopt _ mem_V2_10
    rw [discreteValueW_N _ _ _ _ _ _ h3, hw.2.2, hh, hδ, gridTime_zero, mul_zero, zero_add,
      one_mul, interpFinal_g2c_eq (step_f2c_P1_mem (huNode _ mem_V2_10) 0), step_f2c_P1_eq] at hopt1
    change |max (0 : ℝ) (min 1 ((TaylorHood.vec2 (7 / 8 + _) 0).ofLp 0)) - 1 / 2| = 1 / 4 at hopt1
    rw [TaylorHood.vec2_zero, unitClamp_of_mem_Icc ⟨by linarith [(huNode _ mem_V2_10).1],
      by linarith [(huNode _ mem_V2_10).2]⟩,
      abs_of_nonneg (by linarith [(huNode _ mem_V2_10).1])] at hopt1; linarith
  have hidyn_eq : interpDyn f2c hmesh2 htri2 (uArr 0) (gridTime 0 (1 / 4) 1 0)
        (TaylorHood.vec2 (1 / 4) 0) =
      interpDyn f2c hmesh2 htri2 uNode (gridTime 0 (1 / 4) 1 0) (TaylorHood.vec2 (1 / 4) 0) := by
    simp only [interpDyn_def, p1NodalInterp_def]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    by_cases hp : p1NodalHat hmesh2 htri2 P (TaylorHood.vec2 (1 / 4) 0) = 0
    · rw [hp, zero_smul, zero_smul]
    · rw [huArr P hP hp]
  rw [hw.1, discreteCost_step _ _ _ _ _ _ _ _ Nat.zero_lt_one, discreteCost_N, hh, hδ,
    interpCost_def, show (fun (_ : Euc[2]) ↦ (0 : ℝ)) = 0 from rfl, p1NodalInterp_zero,
    mul_zero, zero_add, one_mul, hidyn_eq, interpDyn_f2c_mid, hu0, hu1,
    show (3 / 2 + (1 + -1) / 4 : ℝ) = 3 / 2 by norm_num, vec2_add_smul_x0,
    show (1 / 4 + 1 / 4 * (3 / 2) : ℝ) = 5 / 8 by norm_num,
    interpFinal_g2c_eq (unitSquare_vec2_mem (5 / 8) 0 (by norm_num) (by norm_num))]
  norm_num [g2c, TaylorHood.vec2_zero]

end Erratum2

/-! ### 3. Erratum 3: `w_{h,k}^n ∉ V^k`, `v_{h,k}^n ≠ w_{h,k}^n`, and `O(h+k)` Failure -/

section Erratum3

/-- **Erratum 3a**: For `N = 2, t₀ = 0, T = 1/2, λ = 0`, all standing assumptions hold yet
`discreteValueW ... 2 1 ∉ lagrangeSimplexSubmodule Ω mesh 1` and
`discreteValueW ... 2 0 (0, 0) ≠ fullyDiscreteV ... 2 0 (0, 0)` (`0 ≠ 1/8`). -/
theorem erratum_discreteValueW_not_in_Vk_and_ne_fullyDiscreteV :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let U : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc (-1) 1}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y u _ ↦ TaylorHood.vec2 (4 * (3 / 8 +
      min (max 0 (min 1 (y.ofLp 0))) (1 / 2) - max 0 (min 1 (y.ofLp 0)) + u.ofLp 0 / 8)) 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : Euc[2] → ℝ := fun y ↦ |max 0 (min 1 (y.ofLp 0)) - 1 / 2|
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧ IsDynBounded f U 0 (1 / 2) 2 ∧
      IsCostBounded L g U 0 (1 / 2) 0 (1 / 2) ∧ IsDynStateLip f U 0 (1 / 2) 8 ∧
      IsDynTimeLip f U 0 (1 / 2) 0 ∧ IsDynCtrlLip f U 0 (1 / 2) (1 / 2) ∧
      IsCostStateLip L U 0 (1 / 2) 0 ∧ IsCostTimeLip L U 0 (1 / 2) 0 ∧
      IsCostCtrlLip L U 0 (1 / 2) 0 ∧ IsFinalCostLip g 1 ∧
      IsInwardDyn f Ω U 0 (1 / 2) (hstep 0 (1 / 2) 2) ∧ HasConvexDynCostImage f L U 0 (1 / 2) ∧
      0 ≤ deltaH 0 (1 / 2) 2 0 ∧
      discreteValueW f L g hmesh htri U 0 (1 / 2) 0 2 1 ∉
        lagrangeSimplexSubmodule Ω mesh 1 ∧
      discreteValueW f L g hmesh htri U 0 (1 / 2) 0 2 0 (TaylorHood.vec2 0 0) ≠
        fullyDiscreteV f L g hmesh htri U 0 (1 / 2) 0 2 0 (TaylorHood.vec2 0 0) := by
  have hh : hstep 0 (1 / 2) 2 = 1 / 4 := by simp [hstep_def]; norm_num
  have hδ : deltaH 0 (1 / 2) 2 0 = 1 := by simp [deltaH_def]
  rcases standing_2c3a (1 / 2) Nat.zero_lt_two hh with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
  let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
  have hP0 :=
    gridPoint_mem_meshVertices Nat.zero_lt_two (a := 0) (b := 0) (by norm_num) (by norm_num)
  have hP1 :=
    gridPoint_mem_meshVertices Nat.zero_lt_two (a := 1) (b := 0) (by norm_num) (by norm_num)
  have hT00 := TaylorHood.lowerTri_mem_uniformTriMesh Nat.zero_lt_two 0 0
  have hw := w2c_oneStep_vals (1 / 2) (N := 2) (n := 1) rfl hh
  have h0m := unitSquare_vec2_mem (1 / 2) 0 (by norm_num) (by norm_num)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    by simp [deltaH_def], fun hw_mem ↦ ?_, ?_⟩
  · let wFE : ConformingScalarFE hmesh 1 :=
      ⟨discreteValueW f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 1, hw_mem,
        fun _ hz ↦ discreteValueW_eq_zero_of_notMem_closure hmesh htri _ _ _ ⟨0, mem_U11_zero⟩
          0 (1 / 2) 0 (by omega) hz⟩
    have he := scalarFE_horiz_mid hmesh htri Nat.zero_lt_two (by norm_num) (by norm_num) hT00 wFE
      (t := 1 / 2) (by norm_num) (by norm_num)
    change wFE ((1 - (1 / 2 : ℝ)) • TaylorHood.gridPoint 2 0 0 +
        (1 / 2 : ℝ) • TaylorHood.gridPoint 2 1 0) = _ at he
    rw [← mid_gridPoint_01] at he
    have hcoe : ∀ z, wFE z =
        discreteValueW f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 1 z := fun _ ↦ rfl
    rw [hcoe, hcoe, hcoe, hw.1, hw.2.1, hw.2.2] at he; norm_num at he
  · have hcost_eq : ∀ z uArr,
        discreteCost f2c (fun _ _ _ ↦ 0) g2c hmesh htri 0 (1 / 2) 0 2 0 z uArr =
          interpFinal g2c hmesh htri
            ((z + (1 / 4 : ℝ) • interpDyn f2c hmesh htri (uArr 0) (gridTime 0 (1 / 2) 2 0) z) +
              (1 / 4 : ℝ) • interpDyn f2c hmesh htri (uArr 1) (gridTime 0 (1 / 2) 2 1)
                (z + (1 / 4 : ℝ) • interpDyn f2c hmesh htri (uArr 0) (gridTime 0 (1 / 2) 2 0) z)) :=
      fun z uArr ↦ by
        rw [discreteCost_step _ _ _ _ _ _ _ _ (by omega : 0 < 2),
          discreteCost_step _ _ _ _ _ _ _ _ (by omega : 1 < 2), discreteCost_N, hh, hδ]
        simp only [interpCost_def, show (fun _ : Euc[2] ↦ (0 : ℝ)) = 0 from rfl,
          p1NodalInterp_zero, mul_zero, zero_add, one_mul]
    have hw0 : discreteValueW f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 0
        (TaylorHood.vec2 0 0) = 0 := by
      rw [discreteValueW_def]
      refine csInf_image_eq_of_min (fun uArr _ ↦ hcost_eq _ uArr ▸ interpFinal_g2c_nonneg _)
        (fun _ _ ↦ vec1 (-1)) (isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ mem_U11_neg_one) ?_
      have hs0 : TaylorHood.vec2 0 0 + (1 / 4 : ℝ) • interpDyn f2c hmesh htri
          (fun _ ↦ vec1 (-1)) (gridTime 0 (1 / 2) 2 0) (TaylorHood.vec2 0 0) =
          TaylorHood.vec2 (1 / 4) 0 := by
        rw [← gridPoint_2_0_0, interpDyn_def, p1NodalInterp_apply_vertex _ hP0,
          f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
            (by norm_num [TaylorHood.gridPoint_zero]),
          gridPoint_2_0_0, vec1_ofLp, vec2_add_smul_x0]
        congr 1; ring
      rw [hcost_eq, hs0, interpDyn_f2c_mid, vec1_ofLp,
        show (3 / 2 + (-1 + -1) / 4 : ℝ) = 1 by norm_num, vec2_add_smul_x0,
        show (1 / 4 + 1 / 4 * 1 : ℝ) = 1 / 2 by norm_num, interpFinal_g2c_eq h0m]
      norm_num [g2c, TaylorHood.vec2_zero]
    have hv1_P0 : fullyDiscreteV f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 1
        (TaylorHood.gridPoint 2 0 0) = 0 := by
      rw [fullyDiscreteV_step_vertex _ _ _ _ _ _ _ _ _ (by omega : 1 < 2) hP0]
      refine csInf_image_eq_of_min (fun u _ ↦ ?_) (vec1 1) mem_U11_one ?_
      · simp only [Nat.reduceAdd, hh, mul_zero, zero_add, hδ, one_mul, fullyDiscreteV_apply_N]
        exact interpFinal_g2c_nonneg _
      · simp only [Nat.reduceAdd, hh, mul_zero, zero_add, hδ, one_mul, fullyDiscreteV_apply_N]
        rw [f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
            (by norm_num [TaylorHood.gridPoint_zero]),
          gridPoint_2_0_0, vec1_ofLp, vec2_add_smul_x0,
          show (0 + 1 / 4 * (3 / 2 + 1 / 2) : ℝ) = 1 / 2 by norm_num, interpFinal_g2c_eq h0m]
        norm_num [g2c, TaylorHood.vec2_zero]
    have hv1_P1 : fullyDiscreteV f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 1
        (TaylorHood.gridPoint 2 1 0) = 1 / 4 := by
      rw [fullyDiscreteV_step_vertex _ _ _ _ _ _ _ _ _ (by omega : 1 < 2) hP1]
      refine csInf_image_eq_of_min (fun u hu ↦ ?_) (vec1 (-1)) mem_U11_neg_one ?_
      · simp only [Nat.reduceAdd, hh, mul_zero, zero_add, hδ, one_mul, fullyDiscreteV_apply_N]
        rw [interpFinal_g2c_eq (step_f2c_P1_mem hu _)]; exact g2c_step_P1_ge hu _
      · simp only [Nat.reduceAdd, hh, mul_zero, zero_add, hδ, one_mul, fullyDiscreteV_apply_N]
        rw [step_f2c_P1_eq, vec1_ofLp, show (7 / 8 + -1 / 8 : ℝ) = 3 / 4 by norm_num,
          interpFinal_g2c_eq (unitSquare_vec2_mem (3 / 4) 0 (by norm_num) (by norm_num))]
        norm_num [g2c, TaylorHood.vec2_zero]
    have hv1_step : ∀ u ∈ U11, fullyDiscreteV f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 1
        (TaylorHood.gridPoint 2 0 0 + (1 / 4 : ℝ) • f2c (TaylorHood.gridPoint 2 0 0) u 0) =
        (3 + u.ofLp 0) / 16 := fun u hu ↦ by
      let v1FE := fullyDiscreteV f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 1
      have hpt : TaylorHood.gridPoint 2 0 0 + (1 / 4 : ℝ) • f2c (TaylorHood.gridPoint 2 0 0) u 0 =
          (1 - (3 / 4 + u.ofLp 0 / 4)) • TaylorHood.gridPoint 2 0 0 +
            (3 / 4 + u.ofLp 0 / 4) • TaylorHood.gridPoint 2 1 0 := by
        rw [f2c_of_le_half (by norm_num [TaylorHood.gridPoint_zero])
            (by norm_num [TaylorHood.gridPoint_zero]), gridPoint_2_0_0, gridPoint_2_1_0,
          vec2_add_smul_x0]
        ext i; fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]; ring
      have hse := scalarFE_horiz_mid hmesh htri Nat.zero_lt_two (by norm_num) (by norm_num) hT00
        v1FE (t := 3 / 4 + u.ofLp 0 / 4) (by linarith [hu.1]) (by linarith [hu.2])
      change v1FE (TaylorHood.gridPoint 2 0 0 + _) = _
      rw [hpt, hse]; dsimp only [v1FE]; rw [hv1_P0, hv1_P1]; ring
    have hv0 : fullyDiscreteV f2c (fun _ _ _ ↦ 0) g2c hmesh htri U11 0 (1 / 2) 0 2 0
        (TaylorHood.vec2 0 0) = 1 / 8 := by
      rw [← gridPoint_2_0_0, fullyDiscreteV_step_vertex _ _ _ _ _ _ _ _ _ (by omega : 0 < 2) hP0]
      refine csInf_image_eq_of_min (fun u hu ↦ ?_) (vec1 (-1)) mem_U11_neg_one ?_
      · simp only [hh, mul_zero, zero_add, hδ, one_mul, gridTime_zero, hv1_step u hu]
        linarith [hu.1]
      · simp only [hh, mul_zero, zero_add, hδ, one_mul, gridTime_zero,
          hv1_step _ mem_U11_neg_one, vec1_ofLp]; norm_num
    rw [hw0, hv0]; norm_num

private lemma sum_choose_mul_sub_two (n k : ℕ) (hk : k ≤ n) :
    ∑ r ∈ Finset.range (k + 1), (Nat.choose n r : ℤ) * ((n : ℤ) - 2 * r) =
      ((k : ℤ) + 1) * (Nat.choose n (k + 1) : ℤ) := by
  induction k with
  | zero => simp [Nat.choose_one_right]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
    have hnat := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n (k + 1))
    push_cast [Nat.cast_sub hk] at hnat; push_cast; linarith

private lemma sum_choose_abs_sub_half (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) r : ℝ) * |(r : ℝ) - m| =
      (m : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  have hsplit : ∑ r ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) r : ℝ) * |(r : ℝ) - m| =
      (∑ r ∈ Finset.range m, (Nat.choose (2 * m) r : ℝ) * ((m : ℝ) - r)) +
        ∑ r ∈ Finset.range (m + 1), (Nat.choose (2 * m) (m + r) : ℝ) * r := by
    rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hr ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (Finset.mem_range.mp hr).le))]; ring)
      (Finset.sum_congr rfl fun r _ ↦ by
        rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg r)])
  have hsecond : ∑ r ∈ Finset.range (m + 1), (Nat.choose (2 * m) (m + r) : ℝ) * r =
      ∑ r ∈ Finset.range m, (Nat.choose (2 * m) r : ℝ) * ((m : ℝ) - r) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, add_zero, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm := Finset.mem_range.mp hr
    rw [show m + (m - 1 - r + 1) = 2 * m - r by omega, Nat.choose_symm (by omega : r ≤ 2 * m)]
    congr 1; rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ m - 1), Nat.cast_sub hm]; push_cast
    ring
  have hid := congrArg (Int.cast : ℤ → ℝ) (sum_choose_mul_sub_two (2 * m) (m - 1) (by omega))
  rw [show m - 1 + 1 = m by omega, Nat.cast_sub hm, Nat.cast_one] at hid; push_cast at hid
  have hsum : (∑ r ∈ Finset.range m, (Nat.choose (2 * m) r : ℝ) * ((m : ℝ) - r)) +
      ∑ r ∈ Finset.range m, (Nat.choose (2 * m) r : ℝ) * ((m : ℝ) - r) =
      ∑ r ∈ Finset.range m, (Nat.choose (2 * m) r : ℝ) * ((2 * m : ℝ) - 2 * r) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsplit, hsecond, hsum]; linarith

private lemma four_m_add_one_mul_central_binom_sq (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * Nat.choose (2 * m) m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      simpa [show 2 * m + 1 - m = m + 1 by omega] using Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have h1 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      rw [Nat.choose_succ_succ (2 * m + 1) m, show m.succ = m + 1 from rfl, hsym]; omega
    have h2 := Nat.choose_mul_succ_eq (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at h2
    have hstep_ch : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        (4 * m + 2) * Nat.choose (2 * m) m := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, h1]; nlinarith
    have hpoly : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ (4 * m + 5) * (4 * m + 2) ^ 2 := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (m + 1) ^ 2)
    calc (m + 1) ^ 2 * 16 ^ (m + 1) = 16 * (m + 1) ^ 2 * 16 ^ m := by ring
      _ ≤ (16 * (m + 1) ^ 2 * (4 * m + 1)) * Nat.choose (2 * m) m ^ 2 := by nlinarith [ih]
      _ ≤ ((4 * m + 5) * (4 * m + 2) ^ 2) * Nat.choose (2 * m) m ^ 2 := by gcongr
      _ = (4 * (m + 1) + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by
          rw [hstep_ch]; ring
      _ = (m + 1) ^ 2 * ((4 * (m + 1) + 1) * Nat.choose (2 * (m + 1)) (m + 1) ^ 2) := by ring

private abbrev fx3b (y : Euc[2]) (_ : Euc[1]) : ℝ :=
  min 1 (4 * (1 - max 0 (min 1 (y.ofLp 0))))

private abbrev f3b (y : Euc[2]) (u : Euc[1]) (_ : ℝ) : Euc[2] := TaylorHood.vec2 (fx3b y u) 0

private abbrev g3b (y : Euc[2]) : ℝ := |max 0 (min 1 (y.ofLp 0)) - 1 / 4|

private lemma standing_3b (m : ℕ) (hm : 1 ≤ m) :
    let U : Set Euc[1] := {0}
    Convex ℝ (closure TaylorHood.unitSquareOpen) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧
      IsDynBounded f3b U 0 (1 / 4) 1 ∧
      IsCostBounded (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) g3b U 0 (1 / 4) 0 (3 / 4) ∧
      IsDynStateLip f3b U 0 (1 / 4) 4 ∧ IsDynTimeLip f3b U 0 (1 / 4) 0 ∧
      IsDynCtrlLip f3b U 0 (1 / 4) 0 ∧
      IsCostStateLip (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U 0 (1 / 4) 0 ∧
      IsCostTimeLip (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U 0 (1 / 4) 0 ∧
      IsCostCtrlLip (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U 0 (1 / 4) 0 ∧
      IsFinalCostLip g3b 1 ∧
      IsInwardDyn f3b TaylorHood.unitSquareOpen U 0 (1 / 4) (hstep 0 (1 / 4) (2 * m)) ∧
      HasConvexDynCostImage f3b (fun (_ : Euc[2]) (_ : Euc[1]) (_ : ℝ) ↦ 0) U 0 (1 / 4) := by
  refine standing_unitSquare_x0 isCompact_singleton ⟨0, rfl⟩ (convex_singleton (0 : Euc[1]))
    (fx := fx3b) (c := 1 / 4)
    (fun _ ht ↦ abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (continuous_const.min (continuous_const.mul (continuous_const.sub (continuous_unitClamp.comp
      ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst))))) ?_ ?_
    (fun _ _ _ _ _ ↦ by simp [fx3b]) (fun _ _ _ a b hab ↦ by dsimp [fx3b]; rw [← add_mul, hab,
      one_mul]) ?_
  · intro y _ _; dsimp only [fx3b]; have hcc := unitClamp_mem_Icc (y.ofLp 0)
    exact abs_le.mpr ⟨by linarith [le_min zero_le_one (by linarith [hcc.2] : (0 : ℝ) ≤
      4 * (1 - max 0 (min 1 (y.ofLp 0))))], min_le_left _ _⟩
  · intro y₁ y₂ _ _; dsimp only [fx3b]
    refine (abs_min_sub_min_le 1 _ _).trans ?_
    rw [show 4 * (1 - max (0 : ℝ) (min 1 (y₁.ofLp 0))) -
          4 * (1 - max (0 : ℝ) (min 1 (y₂.ofLp 0))) =
        (-4) * (max (0 : ℝ) (min 1 (y₁.ofLp 0)) - max 0 (min 1 (y₂.ofLp 0))) by ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr; exact (abs_unitClamp_sub_le _ _).trans (abs_sub_le_norm_vec2 y₁ y₂)
  · intro y hy _ _; rw [TaylorHood.closure_unitSquareOpen] at hy
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hh_eq : hstep 0 (1 / 4) (2 * m) = 1 / (8 * m) := by simp [hstep_def]; ring
    have hh0 : 0 ≤ hstep 0 (1 / 4) (2 * m) := by rw [hh_eq]; positivity
    have h4h : 4 * hstep 0 (1 / 4) (2 * m) ≤ 1 := by
      rw [hh_eq, show 4 * (1 / (8 * (m : ℝ))) = 1 / (2 * m) by ring]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hf0 : 0 ≤ fx3b y 0 := le_min zero_le_one (by
      dsimp only [fx3b]; rw [unitClamp_of_mem_Icc hy.1]; linarith [hy.1.2])
    have hf1 : fx3b y 0 ≤ 4 * (1 - y.ofLp 0) := by
      dsimp only [fx3b]; rw [unitClamp_of_mem_Icc hy.1]; exact min_le_right _ _
    have hprod : hstep 0 (1 / 4) (2 * m) * fx3b y 0 ≤
        hstep 0 (1 / 4) (2 * m) * (4 * (1 - y.ofLp 0)) := by gcongr
    exact ⟨by nlinarith [hy.1.1], by nlinarith [hy.1.2]⟩

private lemma contVal_3b :
    continuousValue f3b (fun _ _ _ ↦ 0) g3b {(0 : Euc[1])} 0 0 (1 / 4)
      (TaylorHood.vec2 0 (1 / 2)) = 0 := by
  have hst := standing_3b 1 le_rfl
  let y : ℝ → Euc[2] := fun s ↦ max 0 s • TaylorHood.vec2 1 0 + TaylorHood.vec2 0 (1 / 2)
  have hu0 : IsAdmissibleCtrl ({(0 : Euc[1])} : Set Euc[1]) 0 (1 / 4) (fun _ ↦ 0) :=
    isAdmissibleCtrl_const (rfl : (0 : Euc[1]) ∈ ({0} : Set Euc[1])) 0 (1 / 4)
  have hy_traj : IsStateTrajectory f3b 0 (1 / 4) (TaylorHood.vec2 0 (1 / 2)) (fun _ ↦ 0) y := by
    refine isStateTrajectory_iff.mpr ⟨(((continuous_const.max continuous_id).smul
      continuous_const).add continuous_const).continuousOn, fun s hs ↦ ?_⟩
    have hf_eq : ∀ τ ∈ Set.uIcc 0 s, f3b (y τ) 0 τ = TaylorHood.vec2 1 0 := fun τ hτ ↦ by
      rw [Set.uIcc_of_le hs.1] at hτ
      have h4 : 1 ≤ 4 * (1 - max (0 : ℝ) (min 1 ((y τ).ofLp 0))) := by
        rw [show (y τ).ofLp 0 = τ by simp [y, TaylorHood.vec2_zero, max_eq_right hτ.1],
          unitClamp_of_mem_Icc ⟨hτ.1, hτ.2.trans (hs.2.trans (by norm_num))⟩]; linarith [hτ.2, hs.2]
      ext i; fin_cases i <;>
        simp [f3b, fx3b, min_eq_left h4, TaylorHood.vec2_zero, TaylorHood.vec2_one]
    rw [intervalIntegral.integral_congr hf_eq, intervalIntegral.integral_const, sub_zero]
    dsimp [y]; rw [max_eq_right hs.1]; abel
  have hcost0 : continuousCost f3b (fun _ _ _ ↦ 0) g3b 0 0 (1 / 4)
      (TaylorHood.vec2 0 (1 / 2)) (fun _ ↦ 0) = 0 := by
    rw [continuousCost_eq_of_isStateTrajectory isCompact_singleton ⟨0, rfl⟩
      hst.2.2.2.2.1 hst.2.2.2.2.2.2.1 le_rfl (by norm_num) hu0 hy_traj, continuousCostOf_def]
    simp [y, g3b, TaylorHood.vec2_zero]; norm_num
  refine le_antisymm ((continuousValue_le_continuousCost hst.2.2.2.2.2.1 le_rfl (by norm_num)
    f3b 0 _ hu0).trans hcost0.le) ?_
  rw [continuousValue_def]
  refine le_csInf (nonempty_continuousCost_image ⟨0, rfl⟩ f3b _ g3b 0 0 (1 / 4) _) fun _ ⟨_, _, e⟩ ↦
    e ▸ ?_
  rw [continuousCost_def, continuousCostOf_def]
  simp only [zero_mul, intervalIntegral.integral_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
  exact abs_nonneg _

private lemma fullyDiscreteV_3b_eq {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh TaylorHood.unitSquareOpen mesh σ Q)
    (htri : IsTriangulationSimplicialComplex TaylorHood.unitSquareOpen mesh)
    (m : ℕ) (hm : 1 ≤ m)
    (hmem : ∀ T ∈ mesh, ∃ i j : Fin (4 * m),
      T = TaylorHood.lowerTri (4 * m) (by omega) i j ∨
        T = TaylorHood.upperTri (4 * m) (by omega) i j)
    (hvert : ∀ i j : ℕ, i ≤ 4 * m → j ≤ 4 * m →
      TaylorHood.gridPoint (4 * m) i j ∈ meshVertices mesh)
    (hlow : ∀ i j : Fin (4 * m), TaylorHood.lowerTri (4 * m) (by omega) i j ∈ mesh)
    (s : ℕ) (hs : s ≤ 2 * m) (i : ℕ) (hi : i + s ≤ 3 * m) :
    fullyDiscreteV f3b (fun _ _ _ ↦ 0) g3b hmesh htri {(0 : Euc[1])} 0 (1 / 4) 0 (2 * m)
        (2 * m - s) (TaylorHood.gridPoint (4 * m) i (2 * m)) =
      (1 / (((4 * m : ℕ) : ℝ) * 2 ^ s)) *
        ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * |((i + r : ℕ) : ℝ) - m| := by
  have hm4 : 0 < 4 * m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction s generalizing i with
  | zero =>
    rw [Nat.sub_zero, fullyDiscreteV_apply_N]
    have hfin := interpFinal_abs_sub_cut hmesh htri hm4 (by omega : m ≤ 4 * m) hmem
      (meshVertices_subset_closure hmesh (hvert i (2 * m) (by omega) (by omega)))
    have hcut : ((m : ℝ) / ((4 * m : ℕ) : ℝ)) = 1 / 4 := by
      push_cast; field_simp [hm_pos.ne']
    have hin : (TaylorHood.gridPoint (4 * m) i (2 * m)).ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [TaylorHood.gridPoint_zero]
      exact ⟨by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i ≤ 4 * m))⟩
    rw [show g3b = fun z : Euc[2] ↦ |max 0 (min 1 (z.ofLp 0)) - (m : ℝ) / ((4 * m : ℕ) : ℝ)| by
        ext z; dsimp [g3b]; rw [hcut],
      hfin, unitClamp_of_mem_Icc hin, TaylorHood.gridPoint_zero, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((4 * m : ℕ) : ℝ))]
    simp [pow_zero, mul_one, div_eq_mul_inv]; ring
  | succ s ih =>
    rw [fullyDiscreteV_step_vertex _ _ _ _ _ _ _ _ _ (by omega : 2 * m - (s + 1) < 2 * m)
      (hvert i (2 * m) (by omega) (by omega)), Set.image_singleton, csInf_singleton,
      show 2 * m - (s + 1) + 1 = 2 * m - s by omega,
      show deltaH 0 (1 / 4) (2 * m) 0 = 1 by simp [deltaH_def], mul_zero, zero_add, one_mul]
    have hh_eq : hstep 0 (1 / 4) (2 * m) = 1 / (8 * m) := by simp [hstep_def]; ring
    have hf_step : f3b (TaylorHood.gridPoint (4 * m) i (2 * m)) 0
        (gridTime 0 (1 / 4) (2 * m) (2 * m - (s + 1))) = TaylorHood.vec2 1 0 := by
      have hin0 : (i : ℝ) / (4 * m) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < 4 * m)).mpr
          (by exact_mod_cast (by omega : i ≤ 4 * m))⟩
      have h4 : 1 ≤ 4 * (1 - (i : ℝ) / (4 * m)) := by
        have hfrac : (i : ℝ) / (4 * m) ≤ 3 / 4 :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * m)).mpr
            (by linarith [show (i : ℝ) ≤ 3 * m from by exact_mod_cast (by omega : i ≤ 3 * m)])
        linarith
      ext r; fin_cases r
      · change min 1 (4 * (1 - max (0 : ℝ)
          (min 1 ((TaylorHood.gridPoint (4 * m) i (2 * m)).ofLp 0)))) = 1
        rw [show (TaylorHood.gridPoint (4 * m) i (2 * m)).ofLp 0 = (i : ℝ) / (4 * m) by
            rw [TaylorHood.gridPoint_zero]; push_cast; rfl,
          unitClamp_of_mem_Icc hin0, min_eq_left h4]
      · simp [f3b, TaylorHood.vec2_one]
    have hmid : TaylorHood.gridPoint (4 * m) i (2 * m) +
        hstep 0 (1 / 4) (2 * m) • f3b (TaylorHood.gridPoint (4 * m) i (2 * m)) 0
          (gridTime 0 (1 / 4) (2 * m) (2 * m - (s + 1))) =
        (1 - (1 / 2 : ℝ)) • TaylorHood.gridPoint (4 * m) i (2 * m) +
          (1 / 2 : ℝ) • TaylorHood.gridPoint (4 * m) (i + 1) (2 * m) := by
      rw [hf_step, hh_eq]
      ext r; fin_cases r
      · simp [TaylorHood.gridPoint_zero, TaylorHood.vec2_zero]; field_simp; ring
      · simp [TaylorHood.gridPoint_one, TaylorHood.vec2_one]; ring
    let vNext := fullyDiscreteV f3b (fun _ _ _ ↦ 0) g3b hmesh htri {(0 : Euc[1])} 0 (1 / 4) 0
      (2 * m) (2 * m - s)
    have hse := scalarFE_horiz_mid hmesh htri hm4 (by omega : i < 4 * m) (by omega : 2 * m < 4 * m)
      (hlow ⟨i, by omega⟩ ⟨2 * m, by omega⟩) vNext (t := 1 / 2) (by norm_num) (by norm_num)
    change vNext (TaylorHood.gridPoint (4 * m) i (2 * m) + _) = _
    rw [hmid, hse]; dsimp only [vNext]
    rw [ih (by omega) i (by omega), ih (by omega) (i + 1) (by omega)]
    let a : ℕ → ℝ := fun r ↦ |((i + r : ℕ) : ℝ) - m|
    have hshift : ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * |((i + 1 + r : ℕ) : ℝ) - m| =
        ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a (r + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp [a]; rw [show i + 1 + r = i + (r + 1) by omega]
    have hpascal : (∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a r) +
        (∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a (r + 1)) =
        ∑ r ∈ Finset.range (s + 2), (Nat.choose (s + 1) r : ℝ) * a r := by
      rw [Finset.sum_range_succ' (fun r ↦ (Nat.choose s r : ℝ) * a r),
        Finset.sum_range_succ (fun r ↦ (Nat.choose s r : ℝ) * a (r + 1)),
        Finset.sum_range_succ (fun r ↦ (Nat.choose (s + 1) r : ℝ) * a r),
        Finset.sum_range_succ' (fun r ↦ (Nat.choose (s + 1) r : ℝ) * a r)]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
      have hcomb : ∑ r ∈ Finset.range s, (Nat.choose s (r + 1) : ℝ) * a (r + 1) +
          ∑ r ∈ Finset.range s, (Nat.choose s r : ℝ) * a (r + 1) =
          ∑ r ∈ Finset.range s, (Nat.choose (s + 1) (r + 1) : ℝ) * a (r + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [show (Nat.choose (s + 1) (r + 1) : ℝ) =
            (Nat.choose s r : ℝ) + (Nat.choose s (r + 1) : ℝ) by
            exact_mod_cast Nat.choose_succ_succ s r]; ring
      linarith
    rw [show ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * |((i + r : ℕ) : ℝ) - m| =
        ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a r from rfl, hshift]
    calc (1 - (1 / 2 : ℝ)) * ((1 / (((4 * m : ℕ) : ℝ) * 2 ^ s)) *
            ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a r) +
          (1 / 2 : ℝ) * ((1 / (((4 * m : ℕ) : ℝ) * 2 ^ s)) *
            ∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a (r + 1))
        = (1 / (((4 * m : ℕ) : ℝ) * 2 ^ (s + 1))) *
            ((∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a r) +
              (∑ r ∈ Finset.range (s + 1), (Nat.choose s r : ℝ) * a (r + 1))) := by
          rw [pow_succ]; ring
      _ = _ := by rw [hpascal]

/-- **Erratum 3b**: Under all standing assumptions with constants `(1, 4, 0, 3/4, 0, 1)`
independent of `m`, `fullyDiscreteV` at `x = (0, 1/2)` fails `O(h + k)` linear convergence
(exhibiting an `Ω(m^{-1/2})` error floor `≥ 1 / (4 √(4m + 1))`). -/
theorem erratum_fullyDiscreteV_fails_linear_convergence :
    let Ω := TaylorHood.unitSquareOpen; let U : Set Euc[1] := {0}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y _ _ ↦
      TaylorHood.vec2 (min 1 (4 * (1 - max 0 (min 1 (y.ofLp 0))))) 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : Euc[2] → ℝ := fun y ↦ |max 0 (min 1 (y.ofLp 0)) - 1 / 4|
    let x := TaylorHood.vec2 0 (1 / 2)
    (∀ m : ℕ, 1 ≤ m → Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧
      IsDynBounded f U 0 (1 / 4) 1 ∧ IsCostBounded L g U 0 (1 / 4) 0 (3 / 4) ∧
      IsDynStateLip f U 0 (1 / 4) 4 ∧ IsDynTimeLip f U 0 (1 / 4) 0 ∧
      IsDynCtrlLip f U 0 (1 / 4) 0 ∧ IsCostStateLip L U 0 (1 / 4) 0 ∧
      IsCostTimeLip L U 0 (1 / 4) 0 ∧ IsCostCtrlLip L U 0 (1 / 4) 0 ∧ IsFinalCostLip g 1 ∧
      IsInwardDyn f Ω U 0 (1 / 4) (hstep 0 (1 / 4) (2 * m)) ∧
      HasConvexDynCostImage f L U 0 (1 / 4)) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ deltaH 0 (1 / 4) (2 * m) 0) ∧ x ∈ closure Ω ∧
      (∀ C₁ C₂ : ℝ, ∃ m : ℕ, ∃ hm : 1 ≤ m,
        let mesh := TaylorHood.uniformTriMesh (4 * m) (by omega)
        let hmesh := isConformingMesh_uniformTriMesh (4 * m) (by omega)
        let htri := isTriangulationSimplicialComplex_uniformTriMesh (4 * m) (by omega)
        C₁ * hstep 0 (1 / 4) (2 * m) + C₂ * simplexMeshDiam mesh <
          |fullyDiscreteV f L g hmesh htri U 0 (1 / 4) 0 (2 * m) 0 x -
            continuousValue f L g U 0 0 (1 / 4) x|) := by
  refine ⟨fun m hm ↦ standing_3b m hm, fun m _ ↦ by simp [deltaH_def],
    unitSquare_vec2_mem 0 (1 / 2) (by norm_num) (by norm_num), fun C₁ C₂ ↦ ?_⟩
  let K : ℝ := |C₁| / 8 + |C₂| * Real.sqrt 2 / 4
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max 1 (80 * K ^ 2))
  have hm : 1 ≤ m := by exact_mod_cast ((le_max_left (1 : ℝ) _).trans_lt hm_gt).le
  have hm4 : 0 < 4 * m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpt : TaylorHood.gridPoint (4 * m) 0 (2 * m) = TaylorHood.vec2 0 (1 / 2) := by
    ext i; fin_cases i <;> simp [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one,
      TaylorHood.vec2_zero, TaylorHood.vec2_one]; field_simp [hm_pos.ne']; ring
  have hv_eq := fullyDiscreteV_3b_eq (isConformingMesh_uniformTriMesh (4 * m) hm4)
    (isTriangulationSimplicialComplex_uniformTriMesh (4 * m) hm4) m hm
    (fun _ hT ↦ (TaylorHood.mem_uniformTriMesh_iff hm4).mp hT)
    (fun i j hi hj ↦ gridPoint_mem_meshVertices hm4 hi hj)
    (fun i j ↦ TaylorHood.lowerTri_mem_uniformTriMesh hm4 i j) (2 * m) le_rfl 0 (by omega)
  rw [Nat.sub_self, hpt, show ∑ r ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) r : ℝ) *
      |((0 + r : ℕ) : ℝ) - m| = (m : ℝ) * (Nat.choose (2 * m) m : ℝ) by
    simpa [Nat.zero_add] using sum_choose_abs_sub_half m] at hv_eq
  have hv_val : fullyDiscreteV f3b (fun _ _ _ ↦ 0) g3b
      (isConformingMesh_uniformTriMesh (4 * m) hm4)
      (isTriangulationSimplicialComplex_uniformTriMesh (4 * m) hm4)
      {(0 : Euc[1])} 0 (1 / 4) 0 (2 * m) 0 (TaylorHood.vec2 0 (1 / 2)) =
      (Nat.choose (2 * m) m : ℝ) / (4 * (4 : ℝ) ^ m) := by
    rw [hv_eq, show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num]
    push_cast; field_simp [hm_pos.ne']
  have hsqrt_lb : 1 / (4 * Real.sqrt (4 * m + 1)) ≤
      (Nat.choose (2 * m) m : ℝ) / (4 * (4 : ℝ) ^ m) := by
    have h4sq : (4 : ℝ) ^ m ≤ Real.sqrt (4 * m + 1) * (Nat.choose (2 * m) m : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), show ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m by
        rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num]
      exact_mod_cast four_m_add_one_mul_central_binom_sq m
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hgap : K / m < 1 / (4 * Real.sqrt (4 * m + 1)) := by
    rw [div_lt_div_iff₀ hm_pos (by positivity), one_mul]
    have h80 : 80 * K ^ 2 < m := (le_max_right _ _).trans_lt hm_gt
    have h4m1 : (4 * (m : ℝ) + 1) ≤ 5 * m := by
      linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]
    have hsq : (K * (4 * Real.sqrt (4 * m + 1))) ^ 2 < (m : ℝ) ^ 2 := by
      calc (K * (4 * Real.sqrt (4 * m + 1))) ^ 2
          = 16 * K ^ 2 * (4 * m + 1) := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ 16 * K ^ 2 * (5 * m) := by gcongr
        _ = (80 * K ^ 2) * m := by ring
        _ < (m : ℝ) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hm_pos.le hsq
  have hbound : C₁ * hstep 0 (1 / 4) (2 * m) +
      C₂ * simplexMeshDiam (TaylorHood.uniformTriMesh (4 * m) hm4) ≤ K / m := by
    rw [show hstep 0 (1 / 4) (2 * m) = 1 / (8 * m) by simp [hstep_def]; ring,
      show simplexMeshDiam (TaylorHood.uniformTriMesh (4 * m) hm4) = Real.sqrt 2 / (4 * m) by
        rw [simplexMeshDiam_uniformTriMesh (4 * m) hm4]; push_cast; rfl]
    calc C₁ * (1 / (8 * (m : ℝ))) + C₂ * (Real.sqrt 2 / (4 * (m : ℝ)))
        ≤ |C₁| * (1 / (8 * (m : ℝ))) + |C₂| * (Real.sqrt 2 / (4 * (m : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
            (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      _ = K / m := by dsimp [K]; ring
  refine ⟨m, hm, ?_⟩
  change C₁ * hstep 0 (1 / 4) (2 * m) +
      C₂ * simplexMeshDiam (TaylorHood.uniformTriMesh (4 * m) hm4) <
    |fullyDiscreteV f3b (fun _ _ _ ↦ 0) g3b (isConformingMesh_uniformTriMesh (4 * m) hm4)
      (isTriangulationSimplicialComplex_uniformTriMesh (4 * m) hm4)
      {(0 : Euc[1])} 0 (1 / 4) 0 (2 * m) 0 (TaylorHood.vec2 0 (1 / 2)) -
      continuousValue f3b (fun _ _ _ ↦ 0) g3b {(0 : Euc[1])} 0 0 (1 / 4)
        (TaylorHood.vec2 0 (1 / 2))|
  rw [hv_val, contVal_3b, sub_zero, abs_of_nonneg (by positivity)]; linarith

end Erratum3

/-! ### 4. Erratum 4: Appendix Lemma 2 Stationary Control `u_n^j` and `\eqref{laLu}` -/

section Erratum4

/-- **Erratum 4**: On the `N = 2` non-autonomous problem (`L(x, u, s) = (1 - 2s) u_0`), feeding a
step-`0` nodal DPP minimizer `uNode₀ = vec1 (-1)` (`L_u = 0`) at both steps gives an `O(1)` error
`discreteCost - discreteValueW = 2` on every uniform mesh `m_mesh ≥ 1`. -/
theorem erratum_appendix_stationary_u (m_mesh : ℕ) (hm : 0 < m_mesh) :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh m_mesh hm
    let hmesh := isConformingMesh_uniformTriMesh m_mesh hm
    let htri := isTriangulationSimplicialComplex_uniformTriMesh m_mesh hm
    let U : Set Euc[1] := {u | u.ofLp 0 ∈ Set.Icc (-1) 1}
    let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun _ _ _ ↦ 0
    let L : Euc[2] → Euc[1] → ℝ → ℝ := fun _ u s ↦ (1 - 2 * s) * u.ofLp 0
    let g : Euc[2] → ℝ := fun _ ↦ 0
    let uNode₀ : Euc[2] → Euc[1] := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
    let uStat : ℕ → Euc[2] → Euc[1] := fun _ ↦ uNode₀
    Convex ℝ (closure Ω) ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U ∧ IsDynBounded f U 0 2 0 ∧
      IsCostBounded L g U 0 2 3 0 ∧ IsDynStateLip f U 0 2 0 ∧ IsDynTimeLip f U 0 2 0 ∧
      IsDynCtrlLip f U 0 2 0 ∧ IsCostStateLip L U 0 2 0 ∧ IsCostTimeLip L U 0 2 2 ∧
      IsCostCtrlLip L U 0 2 3 ∧ IsFinalCostLip g 0 ∧ IsInwardDyn f Ω U 0 2 (hstep 0 2 2) ∧
      HasConvexDynCostImage f L U 0 2 ∧ 0 ≤ deltaH 0 2 2 0 ∧
      (∀ P ∈ meshVertices mesh, uNode₀ P ∈ U) ∧
      (∀ P ∈ meshVertices mesh,
        hstep 0 2 2 * L P (uNode₀ P) (gridTime 0 2 2 0) +
          deltaH 0 2 2 0 * discreteValueW f L g hmesh htri U 0 2 0 2 1
            (P + hstep 0 2 2 • f P (uNode₀ P) (gridTime 0 2 2 0)) =
          discreteValueW f L g hmesh htri U 0 2 0 2 0 P) ∧
      (∀ P₁ P₂, ‖uNode₀ P₁ - uNode₀ P₂‖ ≤ 0 * ‖P₁ - P₂‖) ∧ IsDiscreteCtrl mesh U 0 2 uStat ∧
      ∀ x ∈ closure Ω, discreteCost f L g hmesh htri 0 2 0 2 0 x uStat -
        discreteValueW f L g hmesh htri U 0 2 0 2 0 x = 2 := by
  let hmesh := isConformingMesh_uniformTriMesh m_mesh hm
  let htri := isTriangulationSimplicialComplex_uniformTriMesh m_mesh hm
  rcases nonautonomous_standing TaylorHood.unitSquareOpen convex_closure_unitSquare with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hi := nonautonomous_frozen_ineq hmesh htri
  have hvec1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) : Euc[1]) = vec1 (-1) := by
    ext i; fin_cases i; simp [vec1_ofLp]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, by simp [deltaH_def],
    fun _ _ ↦ hvec1.symm ▸ mem_U11_neg_one, fun P hP ↦ ?_, fun _ _ ↦ by simp,
    isDiscreteCtrl_iff.mpr fun _ _ _ _ _ ↦ hvec1.symm ▸ mem_U11_neg_one, fun x hx ↦ ?_⟩
  · obtain ⟨hw1, hw0⟩ := hi.1 P (meshVertices_subset_closure hmesh hP)
    rw [smul_zero, add_zero, hw1, hw0, gridTime_zero, show hstep 0 2 2 = 1 by simp [hstep_def],
      show deltaH 0 2 2 0 = 1 by simp [deltaH_def]]; dsimp; norm_num
  · have hcost : discreteCost (fun _ _ _ ↦ 0) (fun _ u s ↦ (1 - 2 * s) * u.ofLp 0) (fun _ ↦ 0)
        hmesh htri 0 2 0 2 0 x (fun _ _ ↦ vec1 (-1)) = 0 := by
      rw [discreteCost_zeroDyn_two, show hstep 0 2 2 = 1 by simp [hstep_def],
        show deltaH 0 2 2 0 = 1 by simp [deltaH_def], gridTime_zero,
        show gridTime 0 2 2 1 = 1 by simp [gridTime_def, hstep_def], interpCost_def,
        interpCost_def,
        (p1NodalInterp_congr (fun _ _ ↦ by simp [vec1_ofLp]) x).trans (p1NodalInterp_const (-1) hx),
        (p1NodalInterp_congr (fun _ _ ↦ by simp [vec1_ofLp]; norm_num) x).trans
          (p1NodalInterp_const 1 hx)]; norm_num
    change discreteCost (fun _ _ _ ↦ 0) (fun _ u s ↦ (1 - 2 * s) * u.ofLp 0) (fun _ ↦ 0)
        hmesh htri 0 2 0 2 0 x (fun _ _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) -
      discreteValueW (fun _ _ _ ↦ 0) (fun _ u s ↦ (1 - 2 * s) * u.ofLp 0) (fun _ ↦ 0)
        hmesh htri U11 0 2 0 2 0 x = 2
    rw [show (fun (_ : ℕ) (_ : Euc[2]) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) =
        fun _ _ ↦ vec1 (-1) from funext fun _ ↦ funext fun _ ↦ hvec1, hcost, (hi.1 x hx).2]
    norm_num

end Erratum4
end Papers.arxiv_2602_16574

end
