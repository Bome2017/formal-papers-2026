module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.AposterioriHelpers

import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Oswald `L^2` Stability and Nonconforming Energy Bounds

This module formalizes the Oswald interpolation bounds needed for the Section 4 a posteriori
reliability estimates on conforming face-to-face simplicial meshes
(`IsConformingMesh Ω mesh σ Q`, `IsFaceToFaceMesh mesh`), under standard Lean axioms:

1. **Oswald `L^2` stability** (`oswald_l2_stability`): uniform `L^2` boundedness of
   `oswaldDirichletAvg` with zero Dirichlet trace.
2. **Nonconforming energy bound** (`exists_oswald_nonconforming_energy_bound`, Eq. (4.3)):
   control of `‖v_h - w_os‖_{E,Ω}^2` by `C * χ_K * ∑_T (η_{i,T}^2 + η_{D,T}^2)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalDefAPI

variable {d : ℕ}

private lemma faceDiam_def (F : MeshSimplex[d] × Fin (d + 1)) :
    faceDiam F = Metric.diam (simplexFace F.1 F.2) := rfl

private lemma brokenContBilinear_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (u v : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh u v = ∑ T ∈ mesh.attach,
      ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (u.cell T) x * TauCeti.W1p.value (v.cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x),
          TauCeti.W1p.gradient (v.cell T) x⟫ := rfl

private lemma brokenEnergyNormSq_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) :
    brokenEnergyNormSq data hmesh v = brokenContBilinear data hmesh v v := rfl

private lemma alpha2CellSq_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha2CellSq data T =
      (data.kMaxCell T + data.μ * (cellDiam T) ^ 2) / data.kMinCell T := rfl

private lemma alpha4CellSq_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha4CellSq data T =
      (data.kMaxCell T / cellDiam T) * (alpha3Cell data T) ^ 2 := rfl

private lemma etaiCellSq_def [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaiCellSq data hmesh p v T =
      ((alpha2CellSq data T.1 + alpha4CellSq data T.1) / 2) *
        ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((v.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset
              hmesh (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1)).1⟩ :
              Euc[d] → ℝ) x -
              (v.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh (Iff.mp
                    (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1)).1).1⟩ :
                Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := rfl

private lemma etaDCellSq_def [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaDCellSq data hmesh hpart p v T =
      (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
        ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((v.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet
              (Iff.mp mem_cellDirichletFacets_iff F.2).1)).1⟩ : Euc[d] → ℝ) x -
              data.gD x) ^ 2 ∂μHE[d - 1] := rfl

end LocalDefAPI

/-! ### 1. Diameter Comparability Along Facet Chains and Oswald `L^2` Stability -/

section OswaldL2Stability

section ChainHelpers

variable {d : ℕ} [NeZero d]

theorem exists_nodup_chain_of_reflTransGen {α : Type*}
    {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.Nodup ∧ l.IsChain R ∧ l.head? = some a ∧ l.getLast? = some b := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], List.nodup_singleton b, List.isChain_singleton b, rfl, rfl⟩
  | @head a₀ _ hac _ ih =>
    obtain ⟨l, hl_nd, hl_ch, hl_hd, hl_lt⟩ := ih
    by_cases ha₀ : a₀ ∈ l
    · refine ⟨l.drop (l.idxOf a₀), hl_nd.sublist (List.drop_sublist _ _),
        hl_ch.drop _, ?_, ?_⟩
      · have hidx : l.idxOf a₀ < l.length := List.idxOf_lt_length_iff.mpr ha₀
        rw [List.head?_drop, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
      · have hidx : l.idxOf a₀ < l.length := List.idxOf_lt_length_iff.mpr ha₀
        rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt hidx)),
          hl_lt]
    · refine ⟨a₀ :: l, List.nodup_cons.mpr ⟨ha₀, hl_nd⟩, ?_, rfl, ?_⟩
      · cases l with
        | nil => simp at hl_hd
        | cons x xs =>
          simp only [List.head?, Option.some.injEq] at hl_hd
          exact List.isChain_cons_cons.mpr ⟨hl_hd ▸ hac, hl_ch⟩
      · cases l with
        | nil => simp at hl_lt
        | cons x xs => simpa [List.getLast?] using hl_lt

omit [NeZero d] in
theorem chain_mem_nodePatch {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {s : Euc[d]} : ∀ {l : List MeshSimplex[d]} {a : MeshSimplex[d]},
      l.IsChain (FacetStepAt Ω mesh s) → l.head? = some a → a ∈ nodePatch mesh s →
      ∀ T ∈ l, T ∈ nodePatch mesh s := by
  intro l
  induction l with
  | nil => intro _ _ hh _ _ h; simp at hh
  | cons x xs ih =>
    intro a hl_ch hh ha T hT
    simp only [List.head?, Option.some.injEq] at hh; subst hh
    rcases List.mem_cons.mp hT with rfl | hTxs
    · exact ha
    · cases xs with
      | nil => cases hTxs
      | cons y ys =>
        have hstep := (List.isChain_cons_cons.mp hl_ch).1
        have hy : y ∈ nodePatch mesh s := by
          obtain ⟨_, hy_m, i₁, i₂, _, hfeq, hs⟩ := hstep
          exact mem_nodePatch_iff.mpr ⟨hy_m, (hfeq ▸ hs).1⟩
        exact ih (List.isChain_cons_cons.mp hl_ch).2 rfl hy T hTxs

omit [NeZero d] in
theorem diam_ratio_of_chain {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q C_d : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hCd_ge : 1 ≤ C_d)
    (hCd : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      Metric.diam T.closedInterior ≤ C_d * Metric.diam (simplexFace T i))
    {s : Euc[d]} : ∀ (l : List MeshSimplex[d]) {T₁ T₂ : MeshSimplex[d]},
      l.IsChain (FacetStepAt Ω mesh s) → l.head? = some T₁ → l.getLast? = some T₂ →
      Metric.diam T₁.closedInterior ≤ C_d ^ l.length * Metric.diam T₂.closedInterior ∧
        Metric.diam T₂.closedInterior ≤ C_d ^ l.length * Metric.diam T₁.closedInterior := by
  intro l
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one hCd_ge
  induction l with
  | nil => intro _ _ _ hh _; simp at hh
  | cons x xs ih =>
    intro T₁ T₂ hl_ch hh hl
    simp only [List.head?, Option.some.injEq] at hh; subst hh
    cases xs with
    | nil =>
      rw [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      have h1 : 1 ≤ C_d ^ ([x] : List MeshSimplex[d]).length := by simp [hCd_ge]
      exact ⟨le_mul_of_one_le_left Metric.diam_nonneg h1,
        le_mul_of_one_le_left Metric.diam_nonneg h1⟩
    | cons y ys =>
      have hstep := (List.isChain_cons_cons.mp hl_ch).1
      have hch' := (List.isChain_cons_cons.mp hl_ch).2
      have hih := ih hch' rfl (by simpa [List.getLast?] using hl)
      obtain ⟨hx_m, hy_m, i₁, i₂, _, hface_eq, _⟩ := hstep
      have hxy : Metric.diam x.closedInterior ≤ C_d * Metric.diam y.closedInterior :=
        (hCd (hmesh.isShapeRegularSimplex hx_m) i₁).trans
          (mul_le_mul_of_nonneg_left (hface_eq ▸ diam_simplexFace_le_diam y i₂) hCd_pos.le)
      have hyx : Metric.diam y.closedInterior ≤ C_d * Metric.diam x.closedInterior :=
        (hCd (hmesh.isShapeRegularSimplex hy_m) i₂).trans
          (mul_le_mul_of_nonneg_left
            (hface_eq.symm ▸ diam_simplexFace_le_diam x i₁) hCd_pos.le)
      have hlen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
      rw [hlen, pow_succ']
      constructor
      · calc Metric.diam x.closedInterior
            ≤ C_d * Metric.diam y.closedInterior := hxy
          _ ≤ C_d * (C_d ^ (y :: ys).length * Metric.diam T₂.closedInterior) :=
              mul_le_mul_of_nonneg_left hih.1 hCd_pos.le
          _ = (C_d * C_d ^ (y :: ys).length) * Metric.diam T₂.closedInterior := by ring
      · calc Metric.diam T₂.closedInterior
            ≤ C_d ^ (y :: ys).length * Metric.diam y.closedInterior := hih.2
          _ ≤ C_d ^ (y :: ys).length * (C_d * Metric.diam x.closedInterior) :=
              mul_le_mul_of_nonneg_left hyx (pow_nonneg hCd_pos.le _)
          _ = (C_d * C_d ^ (y :: ys).length) * Metric.diam x.closedInterior := by ring

end ChainHelpers

/-- Uniform `L^2` stability of zero-Dirichlet Oswald nodal averaging `oswaldDirichletAvg ... 0`
on shape-regular conforming face-to-face meshes (`2 ≤ d`, `1 ≤ p`), with constant independent
of `h`, `Q`, `μ`, and `K`. -/
theorem oswald_l2_stability (d k : ℕ) [NeZero d] (hd : 2 ≤ d) (hk : 1 ≤ k) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
      (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k),
      (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d k,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      let w₀ : Euc[d] → ℝ := oswaldDirichletAvg hmesh hface hk Γ_D P 0
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ x) ^ 2 ≤
        C * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ((P T.1).1 x) ^ 2 := by
  classical
  obtain ⟨C_lh, hClh_pos, hClh⟩ := exists_poly_l2_h1_le_sum_principalNode_sq d k σ
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := exists_simplicial_poly_supNorm_le_l2 (d := d) k σ
  obtain ⟨C_d0, _, hCd0⟩ := diam_le_mul_diam_simplexFace hd σ
  let C_d : ℝ := max 1 C_d0
  have hCd_ge : 1 ≤ C_d := le_max_left 1 C_d0
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one hCd_ge
  have hCd : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      Metric.diam T.closedInterior ≤ C_d * Metric.diam (simplexFace T i) := fun hσ i ↦
    (hCd0 hσ i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_d0) Metric.diam_nonneg)
  let M : ℕ := Nat.floor ((2 * σ) ^ d)
  let N_nodes : ℕ := Fintype.card (MvPolynomial.PrincipalLattice d k)
  let C_mult : ℕ := max 1 (N_nodes * M)
  let C : ℝ := C_lh * (C_sup ^ 2 * (C_d ^ M) ^ d) * (N_nodes : ℝ) * (C_mult : ℝ)
  have hC_pos : 0 < C := by
    have h1 : 0 < N_nodes := Fintype.card_pos
    have h2 : 0 < C_mult := by omega
    positivity
  refine ⟨C, hC_pos, fun {Ω mesh Q} hmesh hface Γ_D P hconn ↦ ?_⟩
  let w₀ := oswaldDirichletAvg hmesh hface hk Γ_D P 0
  let val : Euc[d] → ℝ := fun s ↦
    @ite _ (∃ q ∈ Γ_D, s ∈ simplexFace q.1 q.2) (Classical.dec _) 0
      (((nodePatch mesh s).card : ℝ)⁻¹ * ∑ T' ∈ nodePatch mesh s, (P T').1 s)
  have hcell_bound : ∀ T ∈ mesh.attach,
      ∫ x in T.1.closedInterior, ((w₀ : Euc[d] → ℝ) x) ^ 2 ≤
        C_lh * (C_sup ^ 2 * (C_d ^ M) ^ d) * ∑ α : MvPolynomial.PrincipalLattice d k,
          ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
            ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := by
    intro T _
    let qT := localLagrangeInterp T.1 k val
    have hqT_eq : EqOn (w₀ : Euc[d] → ℝ) qT T.1.closedInterior :=
      assembleConformingLagrangeFE_eqOn_cell hmesh hface hk val T.2
    have heq_int : ∫ x in T.1.closedInterior, ((w₀ : Euc[d] → ℝ) x) ^ 2 =
        ∫ x in T.1.closedInterior, (qT x) ^ 2 :=
      setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet fun x hx ↦ by
        rw [hqT_eq hx]
    rw [heq_int]
    have hl2 := (hClh (hmesh.isShapeRegularSimplex T.2) qT (localLagrangeInterp_mem T.1 k val)).1
    have hnode_bnd : ∀ α : MvPolynomial.PrincipalLattice d k,
        (Metric.diam T.1.closedInterior) ^ d * (qT (T.1.principalNode α)) ^ 2 ≤
          C_sup ^ 2 * (C_d ^ M) ^ d *
            ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
              ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := by
      intro α
      let s := T.1.principalNode α
      dsimp only [qT]
      rw [localLagrangeInterp_apply_principalNode]
      by_cases hD : ∃ q ∈ Γ_D, s ∈ simplexFace q.1 q.2
      · have hval0 : val s = 0 := (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr
          fun h ↦ (h hD).elim
        rw [hval0, sq, mul_zero, mul_zero]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      · have hval_avg : val s =
            ((nodePatch mesh s).card : ℝ)⁻¹ * ∑ T' ∈ nodePatch mesh s, (P T').1 s :=
          (@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ (hD h).elim
        have hT_patch : T.1 ∈ nodePatch mesh s :=
          mem_nodePatch_iff.mpr ⟨T.2, T.1.principalNode_mem_closedInterior α⟩
        have hcard_pos : 0 < ((nodePatch mesh s).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨T.1, hT_patch⟩)
        have hsq_avg : (val s) ^ 2 ≤ ∑ T' ∈ nodePatch mesh s, ((P T').1 s) ^ 2 := by
          rw [hval_avg, mul_pow, inv_pow]
          have hcs := sq_sum_le_card_mul_sum_sq
            (s := nodePatch mesh s) (f := fun T' ↦ (P T').1 s)
          have h1 : (((nodePatch mesh s).card : ℝ) ^ 2)⁻¹ *
              (∑ T' ∈ nodePatch mesh s, (P T').1 s) ^ 2 ≤
              ((nodePatch mesh s).card : ℝ)⁻¹ *
                ∑ T' ∈ nodePatch mesh s, ((P T').1 s) ^ 2 := by
            calc (((nodePatch mesh s).card : ℝ) ^ 2)⁻¹ *
                  (∑ T' ∈ nodePatch mesh s, (P T').1 s) ^ 2
                ≤ (((nodePatch mesh s).card : ℝ) ^ 2)⁻¹ *
                    (((nodePatch mesh s).card : ℝ) *
                      ∑ T' ∈ nodePatch mesh s, ((P T').1 s) ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = ((nodePatch mesh s).card : ℝ)⁻¹ *
                    ∑ T' ∈ nodePatch mesh s, ((P T').1 s) ^ 2 := by
                  field_simp [hcard_pos.ne']
          refine h1.trans ?_
          exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (inv_le_one_of_one_le₀
              (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨T.1, hT_patch⟩)))
        have hterm : ∀ T' ∈ nodePatch mesh s,
            (Metric.diam T.1.closedInterior) ^ d * ((P T').1 s) ^ 2 ≤
              C_sup ^ 2 * (C_d ^ M) ^ d *
                ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := fun T' hT' ↦ by
          have hT'_m := (mem_nodePatch_iff.mp hT').1
          have hs_T' := (mem_nodePatch_iff.mp hT').2
          have hsup := hCsup T' (hmesh.isShapeRegularSimplex hT'_m) (P T').2
          have hbdd_pt : BddAbove ((fun x ↦ |(P T').1 x|) '' T'.closedInterior) :=
            ((isCompact_closedInterior T').image (continuous_abs.comp
              (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
                (P T').2).1.continuous)).bddAbove
          have hpt_le : |(P T').1 s| ≤ supNormOn T'.closedInterior (P T').1 :=
            abs_apply_le_supNormOn hbdd_pt hs_T'
          have hsq_pt : ((P T').1 s) ^ 2 ≤
              (C_sup * (Metric.diam T'.closedInterior) ^ (-(d : ℝ) / 2) *
                Real.sqrt (∫ x in T'.closedInterior, ((P T').1 x) ^ 2)) ^ 2 := by
            have hle := hpt_le.trans hsup
            rw [← sq_abs ((P T').1 s)]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          have hT'_diam : 0 < Metric.diam T'.closedInterior := diam_closedInterior_pos T'
          have hint_nn : 0 ≤ ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hpow_simp : ((Metric.diam T'.closedInterior) ^ (-(d : ℝ) / 2)) ^ 2 =
              ((Metric.diam T'.closedInterior) ^ d)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT'_diam.le]
            have hneg : (-(d : ℝ) / 2) * (2 : ℕ) = -((d : ℕ) : ℝ) := by norm_num
            rw [hneg, Real.rpow_neg hT'_diam.le, Real.rpow_natCast]
          have hsq_rhs : (C_sup * (Metric.diam T'.closedInterior) ^ (-(d : ℝ) / 2) *
                Real.sqrt (∫ x in T'.closedInterior, ((P T').1 x) ^ 2)) ^ 2 =
              C_sup ^ 2 * ((Metric.diam T'.closedInterior) ^ d)⁻¹ *
                ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := by
            rw [mul_pow, mul_pow, hpow_simp, Real.sq_sqrt hint_nn]
          rw [hsq_rhs] at hsq_pt
          obtain ⟨l, hl_nd, hl_ch, hl_hd, hl_lt⟩ :=
            exists_nodup_chain_of_reflTransGen (hconn T.1 T.2 α hT_patch hT')
          obtain ⟨hT_le, _⟩ := diam_ratio_of_chain hmesh hCd_ge hCd l hl_ch hl_hd hl_lt
          have hlen : l.length ≤ M := by
            have hmem : ∀ X ∈ l, X ∈ nodePatch mesh s :=
              chain_mem_nodePatch hl_ch hl_hd hT_patch
            have hsub : l.toFinset ⊆ nodePatch mesh s :=
              fun X hX ↦ hmem X (List.mem_toFinset.mp hX)
            calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl_nd).symm
              _ ≤ (nodePatch mesh s).card := Finset.card_le_card hsub
              _ ≤ M := card_nodePatch_le hmesh s
          have hdiam_le : Metric.diam T.1.closedInterior ≤
              C_d ^ M * Metric.diam T'.closedInterior :=
            hT_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCd_ge hlen)
              Metric.diam_nonneg)
          have hdiam_pow : (Metric.diam T.1.closedInterior) ^ d ≤
              (C_d ^ M) ^ d * (Metric.diam T'.closedInterior) ^ d := by
            simpa [mul_pow] using pow_le_pow_left₀ Metric.diam_nonneg hdiam_le d
          calc (Metric.diam T.1.closedInterior) ^ d * ((P T').1 s) ^ 2
              ≤ (Metric.diam T.1.closedInterior) ^ d *
                  (C_sup ^ 2 * ((Metric.diam T'.closedInterior) ^ d)⁻¹ *
                    ∫ x in T'.closedInterior, ((P T').1 x) ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq_pt (pow_nonneg Metric.diam_nonneg _)
            _ ≤ ((C_d ^ M) ^ d * (Metric.diam T'.closedInterior) ^ d) *
                  (C_sup ^ 2 * ((Metric.diam T'.closedInterior) ^ d)⁻¹ *
                    ∫ x in T'.closedInterior, ((P T').1 x) ^ 2) := by gcongr
            _ = C_sup ^ 2 * (C_d ^ M) ^ d * ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := by
                  have hd_ne : (Metric.diam T'.closedInterior) ^ d ≠ 0 :=
                    (pow_pos hT'_diam d).ne'
                  field_simp [hd_ne]
        calc (Metric.diam T.1.closedInterior) ^ d * (val s) ^ 2
            ≤ (Metric.diam T.1.closedInterior) ^ d *
                ∑ T' ∈ nodePatch mesh s, ((P T').1 s) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_avg (pow_nonneg Metric.diam_nonneg _)
          _ = ∑ T' ∈ nodePatch mesh s,
                (Metric.diam T.1.closedInterior) ^ d * ((P T').1 s) ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ T' ∈ nodePatch mesh s,
                C_sup ^ 2 * (C_d ^ M) ^ d * ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 :=
              Finset.sum_le_sum hterm
          _ = C_sup ^ 2 * (C_d ^ M) ^ d *
                ∑ T' ∈ nodePatch mesh s, ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
    calc ∫ x in T.1.closedInterior, (qT x) ^ 2
        ≤ C_lh * (Metric.diam T.1.closedInterior) ^ d *
            ∑ α : MvPolynomial.PrincipalLattice d k, (qT (T.1.principalNode α)) ^ 2 := hl2
      _ = C_lh * ∑ α : MvPolynomial.PrincipalLattice d k,
            (Metric.diam T.1.closedInterior) ^ d * (qT (T.1.principalNode α)) ^ 2 := by
          rw [mul_assoc, Finset.mul_sum]
      _ ≤ C_lh * ∑ α : MvPolynomial.PrincipalLattice d k,
            C_sup ^ 2 * (C_d ^ M) ^ d *
              ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
                ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hnode_bnd α) hClh_pos.le
      _ = C_lh * (C_sup ^ 2 * (C_d ^ M) ^ d) * ∑ α : MvPolynomial.PrincipalLattice d k,
            ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
              ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_assoc]
  have hsum_patch : ∀ α : MvPolynomial.PrincipalLattice d k,
      ∑ T ∈ mesh.attach, ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
          ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 ≤
        (C_mult : ℝ) *
          ∑ T' ∈ mesh.attach, ∫ x in T'.1.closedInterior, ((P T').1 x) ^ 2 := by
    intro α
    let ψ : MeshSimplex[d] → ℝ := fun T' ↦ ∫ x in T'.closedInterior, ((P T').1 x) ^ 2
    have h1 : ∀ T ∈ mesh.attach, ∑ T' ∈ nodePatch mesh (T.1.principalNode α), ψ T' =
        ∑ T' ∈ mesh,
          if T' ∈ nodePatch mesh (T.1.principalNode α) then ψ T' else 0 := fun T _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext T'; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨(mem_nodePatch_iff.mp h).1, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_attach (s := mesh)]
    have h2 : ∀ T' ∈ mesh.attach,
        (∑ T ∈ mesh.attach,
            if T'.1 ∈ nodePatch mesh (T.1.principalNode α) then ψ T'.1 else 0) ≤
          (C_mult : ℝ) * ψ T'.1 := fun T' _ ↦ by
      have hf : (mesh.attach.filter
            fun T ↦ T'.1 ∈ nodePatch mesh (T.1.principalNode α)).card ≤
          C_mult := by
        have hsub : (mesh.attach.filter
              fun T ↦ T'.1 ∈ nodePatch mesh (T.1.principalNode α)).image Subtype.val ⊆
            Finset.univ.biUnion fun β : MvPolynomial.PrincipalLattice d k ↦
              nodePatch mesh (T'.1.principalNode β) := by
          intro S hS
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
          have hTp := (Finset.mem_filter.mp hT).2
          obtain ⟨β, hβ⟩ := exists_principalNode_eq_of_mem_inter hface hk T.2 T'.2
            ⟨T.1.principalNode_mem_closedInterior α, (mem_nodePatch_iff.mp hTp).2⟩
          exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _,
            mem_nodePatch_iff.mpr ⟨T.2, hβ ▸ T.1.principalNode_mem_closedInterior α⟩⟩
        calc (mesh.attach.filter fun T ↦ T'.1 ∈ nodePatch mesh (T.1.principalNode α)).card
            = ((mesh.attach.filter fun T ↦
                T'.1 ∈ nodePatch mesh (T.1.principalNode α)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (Finset.univ.biUnion fun β : MvPolynomial.PrincipalLattice d k ↦
                nodePatch mesh (T'.1.principalNode β)).card := Finset.card_le_card hsub
          _ ≤ ∑ β : MvPolynomial.PrincipalLattice d k,
                (nodePatch mesh (T'.1.principalNode β)).card := Finset.card_biUnion_le
          _ ≤ ∑ _ : MvPolynomial.PrincipalLattice d k, M :=
                Finset.sum_le_sum fun β _ ↦ card_nodePatch_le hmesh _
          _ = N_nodes * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ C_mult := le_max_right _ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    calc ∑ T' ∈ mesh.attach, ∑ T ∈ mesh.attach,
            (if T'.1 ∈ nodePatch mesh (T.1.principalNode α) then ψ T'.1 else 0)
        ≤ ∑ T' ∈ mesh.attach, (C_mult : ℝ) * ψ T'.1 := Finset.sum_le_sum h2
      _ = (C_mult : ℝ) * ∑ T' ∈ mesh.attach, ψ T'.1 := (Finset.mul_sum _ _ _).symm
  calc ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ((w₀ : Euc[d] → ℝ) x) ^ 2
      ≤ ∑ T ∈ mesh.attach, C_lh * (C_sup ^ 2 * (C_d ^ M) ^ d) *
          ∑ α : MvPolynomial.PrincipalLattice d k,
            ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
              ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := Finset.sum_le_sum hcell_bound
    _ = C_lh * (C_sup ^ 2 * (C_d ^ M) ^ d) * ∑ α : MvPolynomial.PrincipalLattice d k,
          ∑ T ∈ mesh.attach, ∑ T' ∈ nodePatch mesh (T.1.principalNode α),
            ∫ x in T'.closedInterior, ((P T').1 x) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C_lh * (C_sup ^ 2 * (C_d ^ M) ^ d) * ∑ _ : MvPolynomial.PrincipalLattice d k,
          ((C_mult : ℝ) *
            ∑ T' ∈ mesh.attach, ∫ x in T'.1.closedInterior, ((P T').1 x) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hsum_patch α) (by positivity)
    _ = C * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ((P T.1).1 x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [C, N_nodes]; ring

end OswaldL2Stability

/-! ### 2. Nonconforming Energy Bound and Scaled Oswald dG Bounds -/

section NonconformingAndScaledBounds

section NonconformingHelpers

variable {d p : ℕ} [NeZero d]

private lemma brokenEnergyNormSq_dgSubScalarFE {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (v : BrokenDGSpace hmesh p) {k : ℕ} (w : ConformingScalarFE hmesh k) :
    brokenEnergyNormSq data hmesh
        (brokenDGToBrokenH1 hmesh p v - w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)) ≤
      ∑ T ∈ mesh.attach, (data.μ * (∫ x in T.1.closedInterior,
          ((v.cellPoly T : Euc[d] → ℝ) x - (w : Euc[d] → ℝ) x) ^ 2) +
        data.kMaxCell T.1 * (∫ x in T.1.closedInterior,
          ‖gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x‖ ^ 2)) := by
  rw [brokenEnergyNormSq_def, brokenContBilinear_def]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  let z := brokenDGToBrokenH1 hmesh p v - w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)
  have hval_ae : (TauCeti.W1p.value (z.cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      fun x ↦ (v.cellPoly T : Euc[d] → ℝ) x - (w : Euc[d] → ℝ) x := by
    have h1 := TauCeti.W1p.value_sub_ae ((brokenDGToBrokenH1 hmesh p v).cell T)
      ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T)
    have h2 := value_brokenDGToBrokenH1_ae v T
    have h3 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2)
      (scalarFEToW1p hmesh w)
    have h4 := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
      (value_scalarFEToW1p_ae hmesh w)
    simp only [coe_simplexOpen] at h1 h2 h3
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    change TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T -
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x = _
    rw [hx1, Pi.sub_apply, hx2]
    rw [show (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T =
      TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) (scalarFEToW1p hmesh w) from rfl,
      hx3, hx4]
  have hgrad_ae : (TauCeti.W1p.gradient (z.cell T) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) := by
    have h1 : ⇑(TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T -
        (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T)) =ᵐ[
          volume.restrict ↑(simplexOpen T.1)]
        ⇑(TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T)) -
          ⇑(TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T)) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T))
          (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T))
    have h2 := gradient_brokenDGToBrokenH1_ae v T
    have h3 := TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh T.2)
      (scalarFEToW1p hmesh w)
    have h4 := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
      (gradient_scalarFEToW1p_ae hmesh w)
    simp only [coe_simplexOpen] at h1 h2 h3
    filter_upwards [h1, h2, h3, h4, ae_restrict_mem isOpen_interior.measurableSet]
      with x hx1 hx2 hx3 hx4 hx_int
    change TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T -
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x = _
    rw [hx1, Pi.sub_apply, hx2]
    rw [show (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T =
      TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) (scalarFEToW1p hmesh w) from rfl,
      hx3, hx4]
    change v.cellGrad T x - piecewiseGrad w.toSubmoduleLM x = _
    rw [hmesh.piecewiseGrad_eq_of_mem_interior T.2 _ hx_int]
    have h_ev : (w : Euc[d] → ℝ) =ᶠ[𝓝 x]
        (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx_int)
        fun y hy ↦ eqOn_localPolyRep T.2 w.toSubmoduleLM (interior_subset hy)
    have hd_v := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (v.cellPoly T).2).1 x
    have hd_w : DifferentiableAt ℝ (w : Euc[d] → ℝ) x :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (localPolyRep T.2 w.toSubmoduleLM).2).1 x |>.congr_of_eventuallyEq h_ev
    apply ext_inner_right ℝ; intro u
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left]
    change _ = fderiv ℝ ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x u
    rw [(hd_v.hasFDerivAt.sub hd_w.hasFDerivAt).fderiv, sub_apply, h_ev.fderiv_eq]
    rw [show fderiv ℝ (v.cellPoly T : Euc[d] → ℝ) x u = ⟪v.cellGrad T x, u⟫ from by
      rw [← inner_gradient_left]; rfl]
  have hint_eq : ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (z.cell T) x * TauCeti.W1p.value (z.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
            TauCeti.W1p.gradient (z.cell T) x⟫ =
      ∫ x in interior T.1.closedInterior,
        data.μ * ((v.cellPoly T : Euc[d] → ℝ) x - (w : Euc[d] → ℝ) x) ^ 2 +
          ⟪data.cellK T.1 (gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x),
            gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae, hgrad_ae] with x hxv hxg
    rw [hxv, hxg, sq]
  have hgrad_eq : EqOn (gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)))
      (fun x ↦ v.cellGrad T x - gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x)
      (interior T.1.closedInterior) := fun x hx ↦ by
    have h_ev : (w : Euc[d] → ℝ) =ᶠ[𝓝 x]
        (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx)
        fun y hy ↦ eqOn_localPolyRep T.2 w.toSubmoduleLM (interior_subset hy)
    have hd_v :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (v.cellPoly T).2).1 x
    have hd_w : DifferentiableAt ℝ (w : Euc[d] → ℝ) x :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (localPolyRep T.2 w.toSubmoduleLM).2).1 x |>.congr_of_eventuallyEq h_ev
    apply ext_inner_right ℝ; intro u
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left]
    change fderiv ℝ ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x u = _
    rw [(hd_v.hasFDerivAt.sub hd_w.hasFDerivAt).fderiv, sub_apply, h_ev.fderiv_eq]
    rw [show fderiv ℝ (v.cellPoly T : Euc[d] → ℝ) x u = ⟪v.cellGrad T x, u⟫ from by
      rw [← inner_gradient_left]; rfl]
  have hcont1 :
      ContinuousOn (fun x ↦ ((v.cellPoly T : Euc[d] → ℝ) x - (w : Euc[d] → ℝ) x) ^ 2)
      T.1.closedInterior :=
    (((dg_poly_cont v T).continuousOn.sub
      ((ConformingFE.toSubmoduleLM w).2.1.mono (hmesh.closedInterior_subset_closure T.2))).pow 2)
  have hcont_g : ContinuousOn (fun x ↦
      ‖v.cellGrad T x - gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2)
      T.1.closedInterior :=
    (((dg_grad_cont v T).sub ((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (localPolyRep T.2 w.toSubmoduleLM).2).2)).norm.pow 2).continuousOn
  have hi_v : IntegrableOn (fun x ↦
      data.μ * ((v.cellPoly T : Euc[d] → ℝ) x - (w : Euc[d] → ℝ) x) ^ 2)
      (interior T.1.closedInterior) volume :=
    ((hcont1.const_mul data.μ).integrableOn_compact
      (isCompact_closedInterior T.1)).mono_set interior_subset
  have hi_g : IntegrableOn (fun x ↦
      data.kMaxCell T.1 *
        ‖gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x‖ ^ 2)
      (interior T.1.closedInterior) volume :=
    (((hcont_g.const_mul (data.kMaxCell T.1)).integrableOn_compact
      (isCompact_closedInterior T.1)).mono_set interior_subset).congr_fun
      (fun x hx ↦ by rw [hgrad_eq hx]) isOpen_interior.measurableSet
  have hi_K : IntegrableOn (fun x ↦
      ⟪data.cellK T.1 (gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x),
        gradient ((v.cellPoly T : Euc[d] → ℝ) - (w : Euc[d] → ℝ)) x⟫)
      (interior T.1.closedInterior) volume := by
    have hcont_k : ContinuousOn (fun x ↦
        ⟪data.cellK T.1 (v.cellGrad T x -
          gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x),
          v.cellGrad T x - gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x⟫)
        T.1.closedInterior := by
      have hc := (dg_grad_cont v T).sub
        ((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (localPolyRep T.2 w.toSubmoduleLM).2).2)
      exact (((data.cellK T.1).continuous.comp hc).inner hc).continuousOn
    exact ((hcont_k.integrableOn_compact (isCompact_closedInterior T.1)).mono_set
      interior_subset).congr_fun (fun x hx ↦ by rw [hgrad_eq hx]) isOpen_interior.measurableSet
  rw [hint_eq]
  refine (setIntegral_mono_on (hi_v.add hi_K) (hi_v.add hi_g) isOpen_interior.measurableSet
    fun x _ ↦ ?_).trans_eq ?_
  · exact add_le_add le_rfl (data.hk_bounds T.1 T.2 _).2
  · simp only [Pi.add_apply]
    rw [integral_add hi_v hi_g, integral_const_mul, integral_const_mul,
      setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
      setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]

private lemma interiorFacets_jump_sum_le_etai (hd : 2 ≤ d) {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (v : BrokenDGSpace hmesh p) :
    ∑ q ∈ interiorMeshFacets Ω mesh,
      (data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹) *
        ∫ x in simplexFace q.1 q.2,
          ((brokenDGCellPoly hmesh v q.1 : Euc[d] → ℝ) x -
            (brokenDGCellPoly hmesh v
              (hmesh.interiorPartner q).1 : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] ≤
      8 * data.chiK hmesh * ∑ T ∈ mesh.attach, etaiCellSq data hmesh p v T := by
  classical
  let term : (MeshSimplex[d] × Fin (d + 1)) → ℝ := fun q ↦
    if hq_int : q ∈ interiorMeshFacets Ω mesh then
      (data.sigmaF hmesh q / faceDiam q) * ∫ x in simplexFace q.1 q.2,
        ((v.cellPoly ⟨q.1, (mem_interiorMeshFacets_iff.mp hq_int).1⟩ : Euc[d] → ℝ) x -
          (v.cellPoly ⟨(hmesh.interiorPartner q).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hq_int).1).1⟩ :
            Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]
    else 0
  have hterm_partner :
      ∀ q ∈ interiorMeshFacets Ω mesh, term (hmesh.interiorPartner q) = term q := by
    intro q hq
    have hqp := (hmesh.interiorPartner_spec hq).1
    dsimp only [term]
    split_ifs
    rw [data.sigmaF_partner hmesh hq, faceDiam_partner hmesh hq]
    have hres : (μHE[d - 1]).restrict
          (simplexFace (hmesh.interiorPartner q).1 (hmesh.interiorPartner q).2) =
        (μHE[d - 1]).restrict (simplexFace q.1 q.2) :=
      congrArg (μHE[d - 1]).restrict (hmesh.interiorPartner_spec hq).2.1.symm
    congr 1
    rw [hres]
    refine setIntegral_congr_fun (isClosed_simplexFace q.1 q.2).measurableSet fun x _ ↦ ?_
    have hp1 : (hmesh.interiorPartner (hmesh.interiorPartner q)).1 = q.1 := by
      rw [hmesh.interiorPartner_interiorPartner hq]
    have hq₁ := (mem_interiorMeshFacets_iff.mp hq).1
    have hpp := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hqp).1).1
    have hpoly : (v.cellPoly ⟨(hmesh.interiorPartner (hmesh.interiorPartner q)).1, hpp⟩ :
          Euc[d] → ℝ) x = (v.cellPoly ⟨q.1, hq₁⟩ : Euc[d] → ℝ) x := by
      rw [← brokenDGCellPoly_of_mem hmesh v hpp, hp1, brokenDGCellPoly_of_mem hmesh v hq₁]
    rw [hpoly]; ring
  have hcell_coeff : ∀ q ∈ interiorMeshFacets Ω mesh,
      data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹ ≤
        4 * data.chiK hmesh * (alpha2CellSq data q.1 + alpha4CellSq data q.1) *
          (data.sigmaF hmesh q / faceDiam q) := fun q hq ↦ by
    have hqm : q.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hq).1
    have hkmin_pos := data.kMin_pos hmesh
    have hkmax_pos : 0 < data.kMax hmesh := hkmin_pos.trans_le (data.kMin_le_kMax hmesh)
    have hkmin_cell : data.kMin hmesh ≤ data.kMinCell q.1 := data.kMin_le_cell hmesh hqm
    have hkmax_cell : data.kMaxCell q.1 ≤ data.kMax hmesh := data.cell_le_kMax hmesh hqm
    have hkcell_le := data.kMinCell_le_kMaxCell hqm
    have hkminc_pos : 0 < data.kMinCell q.1 := lt_of_lt_of_le hkmin_pos hkmin_cell
    have hsig := data.half_kMin_le_sigmaF hmesh hqm
    have hfd_pos : 0 < faceDiam q := faceDiam_pos hd q
    have hfd_le : faceDiam q ≤ cellDiam q.1 := diam_simplexFace_le_diam q.1 q.2
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
    have hchi_sig : data.kMax hmesh / 2 ≤ data.chiK hmesh * data.sigmaF hmesh q := by
      calc data.kMax hmesh / 2
          = (data.kMax hmesh / data.kMin hmesh) * (data.kMin hmesh / 2) := by
              field_simp [hkmin_pos.ne']
        _ = data.chiK hmesh * (data.kMin hmesh / 2) := rfl
        _ ≤ data.chiK hmesh * data.sigmaF hmesh q :=
              mul_le_mul_of_nonneg_left hsig hchi_nn
    have ha2_ge1 : 1 ≤ alpha2CellSq data q.1 := by
      rw [alpha2CellSq_def, one_le_div hkminc_pos]
      linarith [mul_nonneg data.hμ.le (sq_nonneg (cellDiam q.1))]
    have ha2_ge_mu : data.μ * (faceDiam q) ^ 2 / data.kMax hmesh ≤ alpha2CellSq data q.1 := by
      rw [alpha2CellSq_def]
      have hnum : data.μ * (faceDiam q) ^ 2 ≤ data.μ * (cellDiam q.1) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (faceDiam_nonneg q) hfd_le 2) data.hμ.le
      calc data.μ * (faceDiam q) ^ 2 / data.kMax hmesh
          ≤ data.μ * (cellDiam q.1) ^ 2 / data.kMinCell q.1 :=
            div_le_div₀ (mul_nonneg data.hμ.le (sq_nonneg _)) hnum hkminc_pos
              (hkcell_le.trans hkmax_cell)
        _ ≤ (data.kMaxCell q.1 + data.μ * (cellDiam q.1) ^ 2) / data.kMinCell q.1 := by
            gcongr; linarith [hkminc_pos.trans_le hkcell_le]
    have ha4_nn : 0 ≤ alpha4CellSq data q.1 := by
      rw [alpha4CellSq_def]; exact mul_nonneg (div_nonneg (hkminc_pos.trans_le hkcell_le).le
        (diam_closedInterior_pos q.1).le) (sq_nonneg _)
    have hcs_nn : 0 ≤ data.chiK hmesh * data.sigmaF hmesh q :=
      mul_nonneg hchi_nn (data.sigmaF_pos hmesh hqm).le
    have h1 : data.kMax hmesh * (faceDiam q)⁻¹ ≤
        2 * data.chiK hmesh * alpha2CellSq data q.1 * (data.sigmaF hmesh q / faceDiam q) := by
      calc data.kMax hmesh * (faceDiam q)⁻¹
          = 2 * (data.kMax hmesh / 2) * (faceDiam q)⁻¹ := by ring
        _ ≤ 2 * (data.chiK hmesh * data.sigmaF hmesh q) * (faceDiam q)⁻¹ := by
            gcongr
        _ ≤ 2 * (data.chiK hmesh * data.sigmaF hmesh q) * alpha2CellSq data q.1 *
              (faceDiam q)⁻¹ := by
            rw [mul_assoc (2 * (data.chiK hmesh * data.sigmaF hmesh q)) (alpha2CellSq data q.1)]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hcs_nn)
            exact le_mul_of_one_le_left (inv_nonneg.mpr hfd_pos.le) ha2_ge1
        _ = 2 * data.chiK hmesh * alpha2CellSq data q.1 * (data.sigmaF hmesh q / faceDiam q) := by
            ring
    have h2 : data.μ * faceDiam q ≤
        2 * data.chiK hmesh * alpha2CellSq data q.1 * (data.sigmaF hmesh q / faceDiam q) := by
      calc data.μ * faceDiam q
          = 2 * (data.kMax hmesh / 2) * (data.μ * (faceDiam q) ^ 2 / data.kMax hmesh) *
              (faceDiam q)⁻¹ := by
            field_simp [hkmax_pos.ne', hfd_pos.ne']
        _ ≤ 2 * (data.chiK hmesh * data.sigmaF hmesh q) * alpha2CellSq data q.1 *
              (faceDiam q)⁻¹ := by
            have hmu_nn : 0 ≤ data.μ * (faceDiam q) ^ 2 / data.kMax hmesh := by
              have hmu := data.hμ.le; positivity
            gcongr
        _ = 2 * data.chiK hmesh * alpha2CellSq data q.1 * (data.sigmaF hmesh q / faceDiam q) := by
            ring
    calc data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹
        ≤ 4 * data.chiK hmesh * alpha2CellSq data q.1 * (data.sigmaF hmesh q / faceDiam q) := by
          linarith
      _ ≤ 4 * data.chiK hmesh * (alpha2CellSq data q.1 + alpha4CellSq data q.1) *
            (data.sigmaF hmesh q / faceDiam q) := by
          have hsf_nn : 0 ≤ data.sigmaF hmesh q / faceDiam q :=
            div_nonneg (data.sigmaF_pos hmesh hqm).le hfd_pos.le
          gcongr; linarith
  have hsum_eq_lhs :
      ∑ q ∈ interiorMeshFacets Ω mesh,
        (data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹) *
          ∫ x in simplexFace q.1 q.2,
            ((brokenDGCellPoly hmesh v q.1 : Euc[d] → ℝ) x -
              (brokenDGCellPoly hmesh v (hmesh.interiorPartner q).1 : Euc[d] → ℝ) x) ^ 2
              ∂μHE[d - 1] ≤
      4 * data.chiK hmesh * ∑ q ∈ interiorMeshFacets Ω mesh,
        (alpha2CellSq data q.1 + alpha4CellSq data q.1) * term q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq₁ := (mem_interiorMeshFacets_iff.mp hq).1
    have hq₂ := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hq).1).1
    have hj_eq : ∫ x in simplexFace q.1 q.2,
          ((brokenDGCellPoly hmesh v q.1 : Euc[d] → ℝ) x -
            (brokenDGCellPoly hmesh v
              (hmesh.interiorPartner q).1 : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] =
        ∫ x in simplexFace q.1 q.2,
          ((v.cellPoly ⟨q.1, hq₁⟩ : Euc[d] → ℝ) x -
            (v.cellPoly ⟨(hmesh.interiorPartner q).1, hq₂⟩ :
              Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := by
      refine setIntegral_congr_fun (isClosed_simplexFace q.1 q.2).measurableSet fun x _ ↦ ?_
      rw [brokenDGCellPoly_of_mem hmesh v hq₁, brokenDGCellPoly_of_mem hmesh v hq₂]
    rw [hj_eq]
    have hterm_q : term q = (data.sigmaF hmesh q / faceDiam q) * ∫ x in simplexFace q.1 q.2,
          ((v.cellPoly ⟨q.1, hq₁⟩ : Euc[d] → ℝ) x -
            (v.cellPoly ⟨(hmesh.interiorPartner q).1, hq₂⟩ :
              Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := by
      dsimp only [term]; split_ifs; rfl
    calc (data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹) *
            ∫ x in simplexFace q.1 q.2,
              ((v.cellPoly ⟨q.1, hq₁⟩ : Euc[d] → ℝ) x -
                (v.cellPoly ⟨(hmesh.interiorPartner q).1, hq₂⟩ :
                  Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]
        ≤ (4 * data.chiK hmesh * (alpha2CellSq data q.1 + alpha4CellSq data q.1) *
              (data.sigmaF hmesh q / faceDiam q)) *
            ∫ x in simplexFace q.1 q.2,
              ((v.cellPoly ⟨q.1, hq₁⟩ : Euc[d] → ℝ) x -
                (v.cellPoly ⟨(hmesh.interiorPartner q).1, hq₂⟩ :
                  Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_right (hcell_coeff q hq) (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = 4 * data.chiK hmesh * ((alpha2CellSq data q.1 + alpha4CellSq data q.1) * term q) := by
          rw [hterm_q]; ring
  have hsum_orient : ∑ q ∈ interiorMeshFacets Ω mesh,
        (alpha2CellSq data q.1 + alpha4CellSq data q.1) * term q =
      2 * ∑ T ∈ mesh.attach, etaiCellSq data hmesh p v T := by
    rw [← sum_orientedInteriorFacets_add_partner hmesh
      (fun q ↦ (alpha2CellSq data q.1 + alpha4CellSq data q.1) * term q)]
    have hrhs_eq : ∑ T ∈ mesh.attach, etaiCellSq data hmesh p v T =
        ∑ F ∈ orientedInteriorFacets hmesh,
          ((alpha2CellSq data F.1 + alpha4CellSq data F.1) / 2 +
            (alpha2CellSq data (hmesh.interiorPartner F).1 +
              alpha4CellSq data (hmesh.interiorPartner F).1) / 2) * term F := by
      have h1 : ∀ T ∈ mesh.attach, etaiCellSq data hmesh p v T =
          ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
            ((alpha2CellSq data T.1 + alpha4CellSq data T.1) / 2) * term F := fun T _ ↦ by
        rw [etaiCellSq_def, Finset.mul_sum,
          ← Finset.sum_attach (cellOrientedInteriorFacets hmesh T.1)]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        have hF := orientedInteriorFacets_subset hmesh
          (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
        dsimp only [term]; split_ifs; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_attach mesh fun T ↦
        ∑ F ∈ cellOrientedInteriorFacets hmesh T,
          ((alpha2CellSq data T + alpha4CellSq data T) / 2) * term F]
      have hswap : ∀ T ∈ mesh, ∑ F ∈ cellOrientedInteriorFacets hmesh T,
            ((alpha2CellSq data T + alpha4CellSq data T) / 2) * term F =
          ∑ F ∈ orientedInteriorFacets hmesh,
            if F.1 = T ∨ (hmesh.interiorPartner F).1 = T then
              ((alpha2CellSq data T + alpha4CellSq data T) / 2) * term F else 0 := fun T _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext F; simp [mem_cellOrientedInteriorFacets_iff]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      have hF_int := orientedInteriorFacets_subset hmesh hF
      have hT1 : F.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hF_int).1
      have hT2 : (hmesh.interiorPartner F).1 ∈ mesh :=
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF_int).1).1
      have hpair : mesh.filter (fun T ↦ F.1 = T ∨ (hmesh.interiorPartner F).1 = T) =
          {F.1, (hmesh.interiorPartner F).1} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.imp Eq.symm Eq.symm,
          fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hT1, Or.inl h1.symm⟩)
            (fun h2 ↦ ⟨h2 ▸ hT2, Or.inr h2.symm⟩)⟩
      rw [← Finset.sum_filter, hpair,
        Finset.sum_pair (interiorPartner_fst_ne hmesh hF_int).symm]
      ring
    rw [hrhs_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [hterm_partner F (orientedInteriorFacets_subset hmesh hF)]; ring
  calc ∑ q ∈ interiorMeshFacets Ω mesh,
        (data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹) *
          ∫ x in simplexFace q.1 q.2,
            ((brokenDGCellPoly hmesh v q.1 : Euc[d] → ℝ) x -
              (brokenDGCellPoly hmesh v (hmesh.interiorPartner q).1 : Euc[d] → ℝ) x) ^ 2
              ∂μHE[d - 1]
      ≤ 4 * data.chiK hmesh * ∑ q ∈ interiorMeshFacets Ω mesh,
          (alpha2CellSq data q.1 + alpha4CellSq data q.1) * term q := hsum_eq_lhs
    _ = 8 * data.chiK hmesh * ∑ T ∈ mesh.attach, etaiCellSq data hmesh p v T := by
        rw [hsum_orient]; ring

private lemma dirichletFacets_jump_sum_le_etaD (hd : 2 ≤ d) {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (v : BrokenDGSpace hmesh p) :
    ∑ b ∈ Γ_D,
      (data.μ * faceDiam b + data.kMax hmesh * (faceDiam b)⁻¹) *
        ∫ x in simplexFace b.1 b.2,
          ((brokenDGCellPoly hmesh v b.1 : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1] ≤
      4 * data.chiK hmesh * ∑ T ∈ mesh.attach, etaDCellSq data hmesh hpart p v T := by
  classical
  have hsum_D : ∑ T ∈ mesh.attach, etaDCellSq data hmesh hpart p v T =
      ∑ b ∈ Γ_D, (alpha2CellSq data b.1 + alpha4CellSq data b.1) *
        (data.sigmaF hmesh b / faceDiam b) * ∫ x in simplexFace b.1 b.2,
          ((brokenDGCellPoly hmesh v b.1 : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1] := by
    have h1 : ∀ T ∈ mesh.attach, etaDCellSq data hmesh hpart p v T =
        ∑ b ∈ Γ_D, if b.1 = T.1 then (alpha2CellSq data b.1 + alpha4CellSq data b.1) *
          (data.sigmaF hmesh b / faceDiam b) * ∫ x in simplexFace b.1 b.2,
            ((brokenDGCellPoly hmesh v b.1 : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1]
          else 0 := fun T _ ↦ by
      rw [etaDCellSq_def, Finset.mul_sum]
      have ha : ∑ b ∈ (cellDirichletFacets Γ_D T.1).attach,
            (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
              ((data.sigmaF hmesh b.1 / faceDiam b.1) * ∫ x in simplexFace b.1.1 b.1.2,
                ((v.cellPoly ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet
                  (Iff.mp mem_cellDirichletFacets_iff b.2).1)).1⟩ : Euc[d] → ℝ) x -
                  data.gD x) ^ 2 ∂μHE[d - 1]) =
          ∑ b ∈ cellDirichletFacets Γ_D T.1,
            (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
              ((data.sigmaF hmesh b / faceDiam b) * ∫ x in simplexFace b.1 b.2,
                ((brokenDGCellPoly hmesh v b.1 :
                  Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1]) := by
        rw [← Finset.sum_attach (cellDirichletFacets Γ_D T.1)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hbm := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet
          (Iff.mp mem_cellDirichletFacets_iff b.2).1)).1
        rw [brokenDGCellPoly_of_mem hmesh v hbm]
      rw [ha]
      have hf : cellDirichletFacets Γ_D T.1 = Γ_D.filter (fun b ↦ b.1 = T.1) := rfl
      rw [hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      split_ifs with hbT
      · rw [hbT]; ring
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbm : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).1
    rw [Finset.sum_eq_single ⟨b.1, hbm⟩]
    · exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    · intro T _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  rw [hsum_D, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hbm : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).1
  have hkmin_pos := data.kMin_pos hmesh
  have hkmax_pos : 0 < data.kMax hmesh := hkmin_pos.trans_le (data.kMin_le_kMax hmesh)
  have hkmin_cell : data.kMin hmesh ≤ data.kMinCell b.1 := data.kMin_le_cell hmesh hbm
  have hkmax_cell : data.kMaxCell b.1 ≤ data.kMax hmesh := data.cell_le_kMax hmesh hbm
  have hkcell_le := data.kMinCell_le_kMaxCell hbm
  have hkminc_pos : 0 < data.kMinCell b.1 := lt_of_lt_of_le hkmin_pos hkmin_cell
  have hsig := data.half_kMin_le_sigmaF hmesh hbm
  have hfd_pos : 0 < faceDiam b := faceDiam_pos hd b
  have hfd_le : faceDiam b ≤ cellDiam b.1 := diam_simplexFace_le_diam b.1 b.2
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
  have hchi_sig : data.kMax hmesh / 2 ≤ data.chiK hmesh * data.sigmaF hmesh b := by
    calc data.kMax hmesh / 2
        = (data.kMax hmesh / data.kMin hmesh) * (data.kMin hmesh / 2) := by
            field_simp [hkmin_pos.ne']
      _ = data.chiK hmesh * (data.kMin hmesh / 2) := rfl
      _ ≤ data.chiK hmesh * data.sigmaF hmesh b :=
            mul_le_mul_of_nonneg_left hsig hchi_nn
  have ha2_ge1 : 1 ≤ alpha2CellSq data b.1 := by
    rw [alpha2CellSq_def, one_le_div hkminc_pos]
    linarith [mul_nonneg data.hμ.le (sq_nonneg (cellDiam b.1))]
  have ha2_ge_mu : data.μ * (faceDiam b) ^ 2 / data.kMax hmesh ≤ alpha2CellSq data b.1 := by
    rw [alpha2CellSq_def]
    have hnum : data.μ * (faceDiam b) ^ 2 ≤ data.μ * (cellDiam b.1) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (faceDiam_nonneg b) hfd_le 2) data.hμ.le
    calc data.μ * (faceDiam b) ^ 2 / data.kMax hmesh
        ≤ data.μ * (cellDiam b.1) ^ 2 / data.kMinCell b.1 :=
          div_le_div₀ (mul_nonneg data.hμ.le (sq_nonneg _)) hnum hkminc_pos
            (hkcell_le.trans hkmax_cell)
      _ ≤ (data.kMaxCell b.1 + data.μ * (cellDiam b.1) ^ 2) / data.kMinCell b.1 := by
          gcongr; linarith [hkminc_pos.trans_le hkcell_le]
  have ha4_nn : 0 ≤ alpha4CellSq data b.1 := by
    rw [alpha4CellSq_def]; exact mul_nonneg (div_nonneg (hkminc_pos.trans_le hkcell_le).le
      (diam_closedInterior_pos b.1).le) (sq_nonneg _)
  have hcs_nn : 0 ≤ data.chiK hmesh * data.sigmaF hmesh b :=
    mul_nonneg hchi_nn (data.sigmaF_pos hmesh hbm).le
  have h1 : data.kMax hmesh * (faceDiam b)⁻¹ ≤
      2 * data.chiK hmesh * alpha2CellSq data b.1 * (data.sigmaF hmesh b / faceDiam b) := by
    calc data.kMax hmesh * (faceDiam b)⁻¹
        = 2 * (data.kMax hmesh / 2) * (faceDiam b)⁻¹ := by ring
      _ ≤ 2 * (data.chiK hmesh * data.sigmaF hmesh b) * (faceDiam b)⁻¹ := by gcongr
      _ ≤ 2 * (data.chiK hmesh * data.sigmaF hmesh b) *
            alpha2CellSq data b.1 * (faceDiam b)⁻¹ := by
          rw [mul_assoc (2 * (data.chiK hmesh * data.sigmaF hmesh b)) (alpha2CellSq data b.1)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hcs_nn)
          exact le_mul_of_one_le_left (inv_nonneg.mpr hfd_pos.le) ha2_ge1
      _ = 2 * data.chiK hmesh * alpha2CellSq data b.1 * (data.sigmaF hmesh b / faceDiam b) := by
          ring
  have h2 : data.μ * faceDiam b ≤
      2 * data.chiK hmesh * alpha2CellSq data b.1 * (data.sigmaF hmesh b / faceDiam b) := by
    calc data.μ * faceDiam b
        = 2 * (data.kMax hmesh / 2) * (data.μ * (faceDiam b) ^ 2 / data.kMax hmesh) *
            (faceDiam b)⁻¹ := by field_simp [hkmax_pos.ne', hfd_pos.ne']
      _ ≤ 2 * (data.chiK hmesh * data.sigmaF hmesh b) *
            alpha2CellSq data b.1 * (faceDiam b)⁻¹ := by
          have hmu_nn : 0 ≤ data.μ * (faceDiam b) ^ 2 / data.kMax hmesh := by
            have hmu := data.hμ.le; positivity
          gcongr
      _ = 2 * data.chiK hmesh * alpha2CellSq data b.1 * (data.sigmaF hmesh b / faceDiam b) := by
          ring
  have hcoeff : data.μ * faceDiam b + data.kMax hmesh * (faceDiam b)⁻¹ ≤
      4 * data.chiK hmesh * (alpha2CellSq data b.1 + alpha4CellSq data b.1) *
        (data.sigmaF hmesh b / faceDiam b) := by
    have hsf_nn : 0 ≤ data.sigmaF hmesh b / faceDiam b :=
      div_nonneg (data.sigmaF_pos hmesh hbm).le hfd_pos.le
    calc data.μ * faceDiam b + data.kMax hmesh * (faceDiam b)⁻¹
        ≤ 4 * data.chiK hmesh * alpha2CellSq data b.1 * (data.sigmaF hmesh b / faceDiam b) := by
          linarith
      _ ≤ 4 * data.chiK hmesh * (alpha2CellSq data b.1 + alpha4CellSq data b.1) *
            (data.sigmaF hmesh b / faceDiam b) := by gcongr; linarith
  calc (data.μ * faceDiam b + data.kMax hmesh * (faceDiam b)⁻¹) *
          ∫ x in simplexFace b.1 b.2,
            ((brokenDGCellPoly hmesh v b.1 : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1]
      ≤ (4 * data.chiK hmesh * (alpha2CellSq data b.1 + alpha4CellSq data b.1) *
            (data.sigmaF hmesh b / faceDiam b)) *
          ∫ x in simplexFace b.1 b.2,
            ((brokenDGCellPoly hmesh v b.1 : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1] :=
        mul_le_mul_of_nonneg_right hcoeff (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = 4 * data.chiK hmesh * ((alpha2CellSq data b.1 + alpha4CellSq data b.1) *
          (data.sigmaF hmesh b / faceDiam b) * ∫ x in simplexFace b.1 b.2,
            ((brokenDGCellPoly hmesh v b.1 :
              Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1]) := by
        ring

end NonconformingHelpers

/-- **Nonconforming energy bound** (Eq. (4.3)): for any `v ∈ BrokenDGSpace hmesh p` and its
Oswald interpolant `w_os` matching piecewise-`P_p` Dirichlet data `g_D` on `Γ_D`,
`‖v - w_os‖_{E,Ω}^2 ≤ C * χ_K * ∑_T (η_{i,T}^2 + η_{D,T}^2)` with `C` depending
only on `(d, p, σ)`. -/
theorem exists_oswald_nonconforming_energy_bound (d p : ℕ) [NeZero d] (hd : 2 ≤ d)
    (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (v : BrokenDGSpace hmesh p),
      (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      (∀ b ∈ Γ_D,
        ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gD r (simplexFace b.1 b.2)) →
      let w_os := oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh v) data.gD
      brokenEnergyNormSq data hmesh
          (brokenDGToBrokenH1 hmesh p v - w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w_os)) ≤
        C * data.chiK hmesh *
          ∑ T ∈ mesh.attach,
            (etaiCellSq data hmesh p v T + etaDCellSq data hmesh hpart p v T) := by
  obtain ⟨C_os, hCos_pos, hCos⟩ := exists_oswald_global_error_bound (d := d) (k := p) hd hp σ
  refine ⟨8 * C_os, by positivity,
    fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data v hconn hgD ↦ ?_⟩
  let P := brokenDGCellPoly hmesh v
  let w_os := oswaldDirichletAvg hmesh hface hp Γ_D P data.gD
  obtain ⟨hl2, hh1⟩ := hCos hmesh hface hpart.subset_dirichlet P data.gD hconn hgD
  have hbr := brokenEnergyNormSq_dgSubScalarFE hmesh data v w_os
  have hsplit : ∑ T ∈ mesh.attach,
        (data.μ * (∫ x in T.1.closedInterior,
            ((v.cellPoly T : Euc[d] → ℝ) x - (w_os : Euc[d] → ℝ) x) ^ 2) +
          data.kMaxCell T.1 * (∫ x in T.1.closedInterior,
            ‖gradient ((v.cellPoly T : Euc[d] → ℝ) - (w_os : Euc[d] → ℝ)) x‖ ^ 2)) ≤
      data.μ * ∑ T ∈ mesh,
          (∫ x in T.closedInterior, ((P T).1 x - (w_os : Euc[d] → ℝ) x) ^ 2) +
        data.kMax hmesh * ∑ T ∈ mesh, (∫ x in T.closedInterior,
          ‖gradient ((P T).1 - (w_os : Euc[d] → ℝ)) x‖ ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_attach mesh (fun T ↦ data.μ * ∫ x in T.closedInterior,
        ((P T).1 x - (w_os : Euc[d] → ℝ) x) ^ 2),
      ← Finset.sum_attach mesh (fun T ↦ data.kMax hmesh * ∫ x in T.closedInterior,
        ‖gradient ((P T).1 - (w_os : Euc[d] → ℝ)) x‖ ^ 2)]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun T _ ↦ by
      dsimp only [P]; rw [brokenDGCellPoly_of_mem hmesh v T.2]))
      (Finset.sum_le_sum fun T _ ↦ ?_)
    dsimp only [P]; rw [brokenDGCellPoly_of_mem hmesh v T.2]
    exact mul_le_mul_of_nonneg_right (data.cell_le_kMax hmesh T.2)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  let J_int_l2 := ∑ q ∈ interiorMeshFacets Ω mesh, Metric.diam (simplexFace q.1 q.2) *
    ∫ x in simplexFace q.1 q.2,
      ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1]
  let J_D_l2 := ∑ b ∈ Γ_D, Metric.diam (simplexFace b.1 b.2) *
    ∫ x in simplexFace b.1 b.2, ((P b.1).1 x - data.gD x) ^ 2 ∂μHE[d - 1]
  let J_int_h1 := ∑ q ∈ interiorMeshFacets Ω mesh, (Metric.diam (simplexFace q.1 q.2))⁻¹ *
    ∫ x in simplexFace q.1 q.2,
      ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1]
  let J_D_h1 := ∑ b ∈ Γ_D, (Metric.diam (simplexFace b.1 b.2))⁻¹ *
    ∫ x in simplexFace b.1 b.2, ((P b.1).1 x - data.gD x) ^ 2 ∂μHE[d - 1]
  have hcomb :
      data.μ * (C_os * (J_int_l2 + J_D_l2)) + data.kMax hmesh * (C_os * (J_int_h1 + J_D_h1)) =
      C_os * (∑ q ∈ interiorMeshFacets Ω mesh,
          (data.μ * faceDiam q + data.kMax hmesh * (faceDiam q)⁻¹) *
            ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
        ∑ b ∈ Γ_D, (data.μ * faceDiam b + data.kMax hmesh * (faceDiam b)⁻¹) *
          ∫ x in simplexFace b.1 b.2, ((P b.1).1 x - data.gD x) ^ 2 ∂μHE[d - 1]) := by
    dsimp only [J_int_l2, J_D_l2, J_int_h1, J_D_h1]
    simp only [faceDiam_def, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  have h1 := interiorFacets_jump_sum_le_etai hd hmesh data v
  have h2 := dirichletFacets_jump_sum_le_etaD hd hmesh hpart data v
  have hkmax_nn : 0 ≤ data.kMax hmesh :=
    ((data.kMin_pos hmesh).trans_le (data.kMin_le_kMax hmesh)).le
  calc brokenEnergyNormSq data hmesh
        (brokenDGToBrokenH1 hmesh p v - w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w_os))
      ≤ data.μ * ∑ T ∈ mesh,
            (∫ x in T.closedInterior, ((P T).1 x - (w_os : Euc[d] → ℝ) x) ^ 2) +
          data.kMax hmesh * ∑ T ∈ mesh, (∫ x in T.closedInterior,
            ‖gradient ((P T).1 - (w_os : Euc[d] → ℝ)) x‖ ^ 2) := hbr.trans hsplit
    _ ≤ data.μ * (C_os * (J_int_l2 + J_D_l2)) +
          data.kMax hmesh * (C_os * (J_int_h1 + J_D_h1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hl2 data.hμ.le)
          (mul_le_mul_of_nonneg_left hh1 hkmax_nn)
    _ ≤ C_os * (8 * data.chiK hmesh * ∑ T ∈ mesh.attach, etaiCellSq data hmesh p v T +
          4 * data.chiK hmesh * ∑ T ∈ mesh.attach, etaDCellSq data hmesh hpart p v T) := by
        rw [hcomb]; exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCos_pos.le
    _ ≤ (8 * C_os) * data.chiK hmesh *
          ∑ T ∈ mesh.attach,
            (etaiCellSq data hmesh p v T + etaDCellSq data hmesh hpart p v T) := by
        have hchi_nn : 0 ≤ data.chiK hmesh := (zero_le_one.trans (data.one_le_chiK hmesh))
        have het_D : 0 ≤ ∑ T ∈ mesh.attach, etaDCellSq data hmesh hpart p v T :=
          Finset.sum_nonneg fun T _ ↦ by
            rw [etaDCellSq_def]
            refine mul_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun b _ ↦
              mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
                (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet
                  (Iff.mp mem_cellDirichletFacets_iff b.2).1)).1).le (faceDiam_nonneg _))
                (integral_nonneg fun _ ↦ sq_nonneg _))
            · rw [alpha2CellSq_def]
              exact div_nonneg (add_nonneg (data.kMin_pos hmesh |>.trans_le
                ((data.kMin_le_cell hmesh T.2).trans (data.kMinCell_le_kMaxCell T.2))).le
                (mul_nonneg data.hμ.le (sq_nonneg _)))
                (data.kMin_pos hmesh |>.trans_le (data.kMin_le_cell hmesh T.2)).le
            · rw [alpha4CellSq_def]
              exact mul_nonneg (div_nonneg (data.kMin_pos hmesh |>.trans_le
                ((data.kMin_le_cell hmesh T.2).trans (data.kMinCell_le_kMaxCell T.2))).le
                (diam_closedInterior_pos T.1).le) (sq_nonneg _)
        have het_i : 0 ≤ ∑ T ∈ mesh.attach, etaiCellSq data hmesh p v T :=
          Finset.sum_nonneg fun T _ ↦ by
            rw [etaiCellSq_def]
            refine mul_nonneg (div_nonneg (add_nonneg ?_ ?_) zero_le_two)
              (Finset.sum_nonneg fun q _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
                (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh
                  (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) q.2).1)).1).le
                (faceDiam_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))
            · rw [alpha2CellSq_def]
              exact div_nonneg (add_nonneg (data.kMin_pos hmesh |>.trans_le
                ((data.kMin_le_cell hmesh T.2).trans (data.kMinCell_le_kMaxCell T.2))).le
                (mul_nonneg data.hμ.le (sq_nonneg _)))
                (data.kMin_pos hmesh |>.trans_le (data.kMin_le_cell hmesh T.2)).le
            · rw [alpha4CellSq_def]
              exact mul_nonneg (div_nonneg (data.kMin_pos hmesh |>.trans_le
                ((data.kMin_le_cell hmesh T.2).trans (data.kMinCell_le_kMaxCell T.2))).le
                (diam_closedInterior_pos T.1).le) (sq_nonneg _)
        rw [Finset.sum_add_distrib]
        nlinarith [mul_nonneg hCos_pos.le (mul_nonneg hchi_nn het_D)]

end NonconformingAndScaledBounds

end Papers.arxiv_2611_13588

end
