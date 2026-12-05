module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zelazo, Louis Theran, "Combinatorial
   Admissibility in Control-Affine Networks", arXiv:2603.17129v2,
   https://arxiv.org/abs/2603.17129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2603_17129.Admissibility

import PaperLib.Analysis.Calculus.BanachRank
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Instances.Matrix

/-!
# Local Convergence, Metric Regularity, and Lemma 1 Counterexamples

Formalization of `arXiv:2603.17129v2` Lemma 1 (`\label{lem:realize_edge_flow}`,
`main.tex:525-601`) and local convergence of the minimum-norm
model controller under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
(The `\Omega_\rho` forward-invariance sublevel analysis of lines 580–594 is formalized in
`Papers.arxiv_2603_17129.ForwardInvariance`.)

## Main declarations

* `ControlAffineNetwork.exists_local_metric_regularity_agreementManifold`: local metric regularity
  near `\mathcal{A}` via the Banach constant-rank theorem.
* `ControlAffineNetwork.edgeLyapunov_antitoneOn_of_admissible`: unconditional monotonicity of
  `V_e(F(x(t)))` along admissible closed-loop trajectories (`Lemma 1`).
* `ControlAffineNetwork.exists_nhds_reachesOutputAgreement_modelController`,
  `ControlAffineNetwork.exists_nhds_infDist_agreementManifold_modelController_le`,
  `ControlAffineNetwork.exists_local_slice_reachesOutputAgreement_modelController`: local
  exponential decay of `V_e(F(x(t)))`, `‖F(x(t))‖`, and `\mathrm{dist}(x(t), \mathcal{A})`
  without tangency, including the sharp local-slice formulation on `Q_W = F(W)`.
* `ControlAffineNetwork.curvedManifoldCounterexampleNetwork`,
  `ControlAffineNetwork.curved_manifold_lyapunov_counterexample`,
  `ControlAffineNetwork.circleManifoldNetwork`,
  `ControlAffineNetwork.exists_nhds_infDist_agreementManifold_modelController_witness`,
  `ControlAffineNetwork.exists_nhds_infDist_agreementManifold_modelController_curved_witness`,
  `ControlAffineNetwork.exists_nhds_infDist_agreementManifold_modelController_circle_witness`:
  curved feasible-edge-manifold Lyapunov counterexample and non-vacuity witnesses.
* `ControlAffineNetwork.lemma1SpiralCounterexampleNetwork`,
  `ControlAffineNetwork.lemma1_neighborhood_counterexample`: counterexample showing that the
  ambient-neighborhood stability phrasing of `Lemma 1` fails on `U_amb \cap Q` even for analytic,
  constant-rank, everywhere admissible networks.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.17129v2`),
Subsection IV-C (`\label{lem:realize_edge_flow}`, lines 525–601):
* Lines 541–544 & 552–575: `ControlAffineNetwork.edgeLyapunov_antitoneOn_of_admissible`,
  `ControlAffineNetwork.exists_nhds_reachesOutputAgreement_modelController`,
  `ControlAffineNetwork.exists_local_slice_reachesOutputAgreement_modelController`,
  `ControlAffineNetwork.lemma1SpiralCounterexampleNetwork`,
  `ControlAffineNetwork.lemma1_neighborhood_counterexample`.
* Lines 580–594: see `Papers.arxiv_2603_17129.ForwardInvariance`.
* Lines 596–601: `ControlAffineNetwork.exists_local_metric_regularity_agreementManifold`,
  `ControlAffineNetwork.exists_nhds_infDist_agreementManifold_modelController_le`.

## Source notes

* `lemma1_neighborhood_counterexample` establishes that an arbitrary ambient open neighborhood
  `U_amb` of `0` in `ℝ^{m d}` intersected with `Q = F(ℝ^{\sum n_i})` can contain non-equilibrium
  constant trajectories `x(t) ≡ x_k` with `F(x_k) ≠ 0`, even when the network is real-analytic,
  constant-rank, and everywhere admissible (`main.tex:541-544`). Restricting to a local slice
  `Q_W = F(W)` for a small open neighborhood `W ⊆ Ω` of `x^\star ∈ \mathcal{A}` restores
  exponential decay of `V_e(F(x(t)))`, `‖F(x(t))‖`, and `\mathrm{dist}(x(t), \mathcal{A})`
  (`exists_local_slice_reachesOutputAgreement_modelController`).
-/

@[expose] public section

namespace Papers.arxiv_2603_17129

open scoped ComplexOrder InnerProductSpace Matrix

private theorem exists_linearIndependent_submatrix_cols {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) {r : ℕ} (hr : r ≤ M.rank) :
    ∃ cols : Fin r → β, LinearIndependent ℝ (fun j : Fin r ↦ M.col (cols j)) := by
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ M.col
  have : Finite κ := Finite.of_injective a ha_inj; let _ := Fintype.ofFinite κ
  have hcard : r ≤ Fintype.card κ := by
    rwa [Matrix.rank_eq_finrank_span_cols, ← ha_span, finrank_span_eq_card ha_li] at hr
  let e : Fin r ↪ κ := (Fin.castLEEmb hcard).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ e, ha_li.comp e e.injective⟩

namespace ControlAffineNetwork

section LocalConvergence

variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

private theorem tendsto_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (t₀ c : ℝ) :
    Filter.Tendsto (fun t ↦ c * Real.exp (-a * (t - t₀))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t ↦ a * (t - t₀)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop ha
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp <|
    (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun t ↦ (neg_mul a (t - t₀)).symm)

private theorem continuousAt_finset_sum {H β ι : Type*} [TopologicalSpace H]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι)
    {f : ι → H → β} {x₀ : H} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s hi ih =>
    rw [show (fun z ↦ ∑ j ∈ insert i s, f j z) = fun z ↦ f i z + ∑ j ∈ s, f j z from
      funext fun z ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem inner_euclidLin_mul_pinv_self_sub {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (w : EuclideanSpace ℝ α) :
    ⟪euclidLin (M * M.pinv) w, w - euclidLin (M * M.pinv) w⟫_ℝ = 0 := by
  have htr : (M * M.pinv)ᵀ = M * M.pinv := M.isHermitian_mul_pinv.eq
  rw [inner_euclidLin_left, htr, map_sub, ← euclidLin_mul_apply, ← Matrix.mul_assoc,
    M.mul_pinv_mul_self, sub_self, inner_zero_right]

private theorem norm_sub_euclidLin_edgeOrthProjector_le [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) (w : EuclideanSpace ℝ (EdgeOutCoord E d)) :
    ‖w - euclidLin (net.edgeOrthProjector orient x) w‖ ≤ ‖w‖ := by
  have hpyth := norm_add_sq_real (euclidLin (net.edgeOrthProjector orient x) w)
    (w - euclidLin (net.edgeOrthProjector orient x) w)
  rw [add_sub_cancel, edgeOrthProjector_def, inner_euclidLin_mul_pinv_self_sub, mul_zero,
    add_zero, ← edgeOrthProjector_def] at hpyth
  nlinarith [sq_nonneg ‖euclidLin (net.edgeOrthProjector orient x) w‖,
    norm_nonneg (w - euclidLin (net.edgeOrthProjector orient x) w), norm_nonneg w]

private theorem eq_of_euclidLin_eq {α β : Type*} [Fintype β] {M N : Matrix α β ℝ}
    (h : euclidLin M = euclidLin N) : M = N := by
  classical
  ext i j; simpa [euclidLin_apply, Matrix.mulVec_single_one] using congrArg
    (fun f : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α ↦ f (WithLp.toLp 2 (Pi.single j 1)) i) h

private theorem continuousAt_euclidCLM_of_entrywise {H α β : Type*} [TopologicalSpace H]
    [Fintype α] [Fintype β] {M : H → Matrix α β ℝ} {x₀ : H}
    (hM : ∀ (r : α) (c : β), ContinuousAt (fun z ↦ M z r c) x₀) :
    ContinuousAt (fun z ↦ euclidCLM (M z)) x₀ := by
  classical
  let bCLM : α → β → (EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α) := fun r c ↦
    ContinuousLinearMap.smulRight (EuclideanSpace.proj c) (EuclideanSpace.single r (1 : ℝ))
  rw [show (fun z ↦ euclidCLM (M z)) = fun z ↦ ∑ r : α, ∑ c : β, M z r c • bCLM r c by
    funext z; ext v r; symm
    have hlhs : ((∑ r' : α, ∑ c : β, M z r' c • bCLM r' c) v).ofLp r =
        ∑ r' : α, ∑ c : β, M z r' c * (v.ofLp c * if r = r' then 1 else 0) := by
      simp [Finset.sum_apply, bCLM, EuclideanSpace.proj, WithLp.ofLp_sum, Pi.single_apply]
    rw [hlhs, euclidCLM_apply, euclidLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
    · exact Finset.sum_congr rfl fun c _ ↦ by simp
    · exact fun r' _ hr' ↦ Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hr']
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr]
  exact continuousAt_finset_sum _ fun r _ ↦ continuousAt_finset_sum _ fun c _ ↦
    (hM r c).smul continuousAt_const

private theorem continuousAt_euclidCLM_edgeOrthProjector [Fintype E]
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hΩ : IsOpen Ω) {r : ℕ} (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r)
    {x₀ : EuclideanSpace ℝ (StateCoord n)} (hx₀ : x₀ ∈ Ω) :
    ContinuousAt (fun x ↦ euclidCLM (net.edgeOrthProjector orient x)) x₀ := by
  obtain ⟨cols, hcol_li⟩ := exists_linearIndependent_submatrix_cols
    (net.edgeJacobian orient x₀) (hr x₀ hx₀).symm.le
  let L x := (net.edgeJacobian orient x).submatrix (id : _ → EdgeOutCoord E d) cols
  let G_gram x : Matrix (Fin r) (Fin r) ℝ := (L x)ᵀ * L x
  have hL_cont : ∀ ec j, Continuous (fun x ↦ L x ec j) := fun ec j ↦
    (hnet.analyticOnNhd_edgeJacobian_entry orient ec (cols j)).continuous
  have hG_cont : Continuous G_gram := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_finset_sum _ fun ec _ ↦
      ((hL_cont ec i).mul (hL_cont ec j)).continuousAt
  have hdet₀ : (G_gram x₀).det ≠ 0 := by
    have hrl : LinearIndependent ℝ (L x₀)ᵀ.row := hcol_li
    have hunit : IsUnit ((L x₀)ᴴ * L x₀) :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (L x₀)).mpr
        (by rw [← Matrix.rank_transpose]; simpa using hrl.rank_matrix)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hunit)).ne_zero
  let _ := Classical.decEq (StateCoord n)
  let C_sel : Matrix (StateCoord n) (Fin r) ℝ := Matrix.of fun ik j ↦ if ik = cols j then 1 else 0
  have hP_eq : ∀ x ∈ Ω ∩ {x | (G_gram x).det ≠ 0},
      net.edgeOrthProjector orient x = L x * ((G_gram x)⁻¹ * (L x)ᵀ) := fun x ⟨hxΩ, hdetx⟩ ↦ by
    have hunit_ct : IsUnit ((L x)ᴴ * L x) := by
      simpa [G_gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_iff_isUnit_det _).mpr hdetx.isUnit
    have hinj := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (L x)).mp hunit_ct
    have hL_rk : (L x).rank = r := by
      simpa using (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (L x)).mp hunit_ct
    have hL_fac : L x = net.edgeJacobian orient x * C_sel := by
      ext ec j; simp [L, C_sel, Matrix.mul_apply]
    have hrange_eq : LinearMap.range (euclidLin (L x)) = net.edgeTangentSubspace orient x :=
      Submodule.eq_of_le_of_finrank_eq
        (by rw [hL_fac, euclidLin_mul]; exact LinearMap.range_comp_le_range _ _)
        (by rw [← rank_eq_finrank_range_euclidLin, hL_rk,
          net.finrank_edgeTangentSubspace_eq_of_mem orient hr hxΩ])
    let Px := net.edgeOrthProjector orient x; let PLx := L x * (L x).pinv
    have hP_PL : Px * PLx = PLx := eq_of_euclidLin_eq <| LinearMap.ext fun w ↦ by
      rw [euclidLin_mul_apply]; exact (net.euclidLin_edgeOrthProjector_eq_self_iff orient x _).mpr
        (by rw [← hrange_eq]; dsimp only [PLx]; rw [euclidLin_mul_apply]; exact ⟨_, rfl⟩)
    have hPL_P : PLx * Px = Px := eq_of_euclidLin_eq <| LinearMap.ext fun w ↦ by
      obtain ⟨v, hv⟩ : euclidLin Px w ∈ LinearMap.range (euclidLin (L x)) := by
        rw [hrange_eq, ← net.range_euclidLin_edgeOrthProjector orient x]; exact ⟨w, rfl⟩
      dsimp only [PLx]; rw [euclidLin_mul_apply, ← hv, ← euclidLin_mul_apply,
        (L x).mul_pinv_mul_self]
    have hPL_tr : PLxᵀ = PLx := (L x).isHermitian_mul_pinv.eq
    have htr := congrArg Matrix.transpose hPL_P; dsimp only [Px, PLx] at htr
    rw [Matrix.transpose_mul, net.transpose_edgeOrthProjector orient x, hPL_tr] at htr
    rw [show net.edgeOrthProjector orient x = PLx from htr.symm.trans hP_PL]
    dsimp only [PLx]; rw [Matrix.pinv_eq_of_mulVec_injective hinj]
    simp [G_gram, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (continuousAt_euclidCLM_of_entrywise
    (M := fun x ↦ L x * ((G_gram x)⁻¹ * (L x)ᵀ)) fun ec₁ ec₂ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousAt_finset_sum _ fun i _ ↦ (hL_cont ec₁ i).continuousAt.mul <|
      continuousAt_finset_sum _ fun j _ ↦ (ContinuousAt.matrix_inv_apply hG_cont.continuousAt
        hdet₀ i j).mul (hL_cont ec₂ j).continuousAt).congr
    (Filter.eventually_of_mem ((hΩ.inter (isOpen_ne_fun hG_cont.matrix_det
      continuous_const)).mem_nhds ⟨hx₀, hdet₀⟩) fun x hx ↦ by dsimp only; rw [hP_eq x hx])

private theorem exists_local_metric_regularity_point_in [Fintype E]
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω)
    {xStar : EuclideanSpace ℝ (StateCoord n)} (hxStar : xStar ∈ net.agreementManifold orient) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Set (EuclideanSpace ℝ (StateCoord n))},
      IsOpen B → xStar ∈ B → ∃ U, IsOpen U ∧ xStar ∈ U ∧ U ⊆ B ∩ Ω ∧
        ∀ y ∈ U, ∃ xq ∈ net.agreementManifold orient ∩ B, dist y xq ≤
          C * ‖net.edgeMap orient y‖ := by
  have ⟨hΩ, hAΩ, r, hr⟩ := hcr; have hxStarΩ : xStar ∈ Ω := hAΩ hxStar
  let H := net.edgeMap orient; have hH_an := hnet.analyticOnNhd_edgeMap orient
  have hfd_eq : ∀ x, fderiv ℝ H x = euclidCLM (net.edgeJacobian orient x) := fun x ↦
    (net.hasFDerivAt_edgeMap_edgeJacobian orient (hnet.differentiableOutputAt x)).fderiv
  let E₂ := LinearMap.ker (fderiv ℝ H xStar).toLinearMap; let E₁ := E₂ᗮ
  let F₁ := LinearMap.range (fderiv ℝ H xStar).toLinearMap; let F₂ := F₁ᗮ
  have hF₁cl := Submodule.isClosed_of_finiteDimensional F₁
  have hF₂cl := Submodule.isClosed_of_finiteDimensional F₂
  have hEcompl : IsCompl E₁ E₂ := (Submodule.isCompl_orthogonal E₂).symm
  have hFcompl : IsCompl F₁ F₂ := Submodule.isCompl_orthogonal F₁
  let π₁ := Calculus.complProjFst hFcompl hF₁cl hF₂cl
  let T : EuclideanSpace ℝ (StateCoord n) → (E₁ →L[ℝ] F₁) :=
    fun x ↦ π₁.comp ((fderiv ℝ H x).comp E₁.subtypeL)
  have hT₀_inj : LinearMap.ker (T xStar : E₁ →ₗ[ℝ] F₁) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext <| Submodule.disjoint_def.mp
      hEcompl.disjoint _ v.2 <| LinearMap.mem_ker.mpr <| Submodule.disjoint_def.mp
      hFcompl.disjoint _ (LinearMap.mem_range_self _ _)
        ((Calculus.complProjFst_eq_zero_iff_mem_snd hFcompl hF₁cl hF₂cl).mp hv)
  have hdim_eq : Module.finrank ℝ E₁ = Module.finrank ℝ F₁ := by
    have := Submodule.finrank_add_finrank_orthogonal (fderiv ℝ H xStar).toLinearMap.ker
    have := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H xStar).toLinearMap
    dsimp only [E₁, E₂, F₁]; omega
  let e₀ : E₁ ≃L[ℝ] F₁ := ContinuousLinearEquiv.ofBijective (T xStar) hT₀_inj
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim_eq).mp (LinearMap.ker_eq_bot.mp hT₀_inj)))
  have hT_bij : ∀ᶠ x in nhds xStar, Function.Bijective (T x) := by
    have hTc : Continuous T :=
      continuous_const.clm_comp ((hH_an.fderiv).continuous.clm_comp continuous_const)
    filter_upwards [hTc.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨e₀, rfl⟩)] with x ⟨e, he⟩; rw [← he]; exact e.bijective
  have hdisj : ∀ᶠ x in nhds xStar, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥ := by
    filter_upwards [hΩ.mem_nhds hxStarΩ, hT_bij] with x hxΩ hbij
    let R := LinearMap.range (fderiv ℝ H x).toLinearMap
    have hdim (z) (hz : z ∈ Ω) : Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) =
        r := (show LinearMap.range (fderiv ℝ H z).toLinearMap = net.edgeTangentSubspace orient z
        by simp [hfd_eq, edgeTangentSubspace_def]) ▸ net.finrank_edgeTangentSubspace_eq_of_mem
          orient hr hz
    let res : R →ₗ[ℝ] F₁ := (π₁ : _ →ₗ[ℝ] F₁).comp R.subtype
    have hres_inj : Function.Injective res :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((hdim x hxΩ).trans (hdim xStar hxStarΩ).symm)).mpr fun w ↦
        let ⟨v, hv⟩ := hbij.2 w; ⟨⟨fderiv ℝ H x (v : _), LinearMap.mem_range_self _ _⟩, hv⟩
    rw [Submodule.eq_bot_iff]; rintro y ⟨hyR, hyF₂⟩
    have hy0 : res ⟨y, hyR⟩ = res 0 :=
      ((Calculus.complProjFst_eq_zero_iff_mem_snd hFcompl hF₁cl hF₂cl).mpr hyF₂).trans
        (map_zero res).symm
    exact congrArg Subtype.val (hres_inj hy0)
  obtain ⟨ψ, φ, _, hψ_target, hxStar_ψ, hψ_C, -, -, -, hπ₁, -, -, -, -, hHxStar_φ, hmaps, -, -,
    hφHψ, ⟨r₁, hr₁, _, _, hψ_source⟩, -⟩ := Calculus.exists_rank_theorem_charts_of_range_disjoint
    le_rfl hΩ hxStarΩ ((hH_an.contDiffOn uniqueDiffOn_univ).mono (Set.subset_univ Ω)) hEcompl
    (Submodule.isClosed_of_finiteDimensional E₁) (Submodule.isClosed_of_finiteDimensional E₂) rfl
    hFcompl hF₁cl hF₂cl rfl hdisj
  let p₀ := ψ.symm xStar; have hp₀_src : p₀ ∈ ψ.source := ψ.map_target hxStar_ψ
  have hw₀ : p₀.1 = 0 := by
    rw [← hπ₁ p₀ hp₀_src, ψ.right_inv hxStar_ψ]; change π₁ (net.edgeMap orient xStar) = 0
    rw [(net.mem_agreementManifold_iff orient xStar).mp hxStar, map_zero]
  obtain ⟨sLip, hsLip, hLip⟩ := ((hψ_C.contDiffAt (ψ.open_source.mem_nhds
    hp₀_src)).hasStrictFDerivAt ((hψ_C.differentiableOn one_ne_zero).differentiableAt
      (ψ.open_source.mem_nhds hp₀_src)).hasFDerivAt
    one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt (‖fderiv ℝ ψ p₀‖₊ + 1) (lt_add_one _)
  refine ⟨((‖fderiv ℝ ψ p₀‖₊ + 1 : NNReal) : ℝ) * ‖π₁‖ + 1, by positivity, fun hB hxStarB ↦ ?_⟩
  obtain ⟨δ, hδ, hBδ⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (Filter.inter_mem hsLip
    (ψ.open_source.mem_nhds hp₀_src)) ((ψ.continuousAt hp₀_src).preimage_mem_nhds
      (by rw [ψ.right_inv hxStar_ψ]; exact hB.mem_nhds hxStarB))
  refine ⟨ψ '' Metric.ball p₀ δ, ψ.isOpen_image_of_subset_source Metric.isOpen_ball
    (fun p hp ↦ (hBδ hp).1.2), ⟨p₀, Metric.mem_ball_self hδ, ψ.right_inv hxStar_ψ⟩,
    Set.image_subset_iff.mpr fun p hp ↦ ⟨(hBδ hp).2, hψ_target (ψ.map_source (hBδ hp).1.2)⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩; have hp_src : p ∈ ψ.source := (hBδ hp).1.2; let q : F₁ × E₂ := (0, p.2)
  have hq_src : q ∈ ψ.source :=
    hψ_source ▸ ⟨by rw [hw₀]; exact Metric.mem_ball_self hr₁, (hψ_source ▸ hp_src).2⟩
  have hq_ball : q ∈ Metric.ball p₀ δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
    exact ⟨by simpa [q, hw₀] using hδ, hp.2⟩
  refine ⟨ψ q, ⟨by
    rw [net.mem_agreementManifold_iff orient,
      ← (net.mem_agreementManifold_iff orient xStar).mp hxStar]
    exact φ.injOn (hmaps (ψ.map_source hq_src)) hHxStar_φ
      (by rw [hφHψ q hq_src, ← ψ.right_inv hxStar_ψ, hφHψ p₀ hp₀_src, hw₀]),
    (hBδ hq_ball).2⟩, ?_⟩
  have h1 : dist (ψ p) (ψ q) ≤ ((‖fderiv ℝ ψ p₀‖₊ + 1 : NNReal) : ℝ) * ‖π₁ (H (ψ p))‖ := by
    rw [hπ₁ p hp_src, show ‖p.1‖ = dist p q by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]]
    exact hLip.dist_le_mul p (hBδ hp).1.1 q (hBδ hq_ball).1.1
  exact h1.trans <| (mul_le_mul_of_nonneg_left (π₁.le_opNorm _) (by positivity)).trans <| by
    nlinarith [norm_nonneg (H (ψ p))]

/-- **Local metric regularity near `\mathcal{A}`** via the Banach constant-rank theorem. -/
theorem exists_local_metric_regularity_agreementManifold [Fintype E]
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω)
    {xStar : EuclideanSpace ℝ (StateCoord n)} (hxStar : xStar ∈ net.agreementManifold orient) :
    ∃ U : Set (EuclideanSpace ℝ (StateCoord n)), IsOpen U ∧ xStar ∈ U ∧ U ⊆ Ω ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y ∈ U, Metric.infDist y (net.agreementManifold orient) ≤ C * ‖net.edgeMap orient y‖ := by
  obtain ⟨C, _, hreg⟩ := exists_local_metric_regularity_point_in hnet orient hcr hxStar
  obtain ⟨U, hU, hxStarU, hUsub, hUreg⟩ := hreg isOpen_univ (Set.mem_univ xStar)
  exact ⟨U, hU, hxStarU, hUsub.trans Set.inter_subset_right, C, ‹_›, fun y hy ↦
    let ⟨xq, hxq, hdist⟩ := hUreg y hy; (Metric.infDist_le_dist_of_mem hxq.1).trans hdist⟩

/-- **Unconditional Lyapunov monotonicity under admissibility**: for any trajectory of
`u^\star(x)` on `[t₀, ∞)` with differentiable outputs and pointwise exact admissibility,
`t ↦ V_e(F(x(t)))` is antitone (`\dot V_e(z(t)) = -‖\Pi(x(t)) z(t)‖^2 \le 0`, `Lemma 1`). -/
theorem edgeLyapunov_antitoneOn_of_admissible [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀))
    (hdiff : ∀ t ∈ Set.Ici t₀, net.DifferentiableOutputAt (x t))
    (hadm : ∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t)) :
    AntitoneOn (fun t ↦ edgeLyapunov (net.edgeMap orient (x t))) (Set.Ici t₀) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (fun s hs ↦ (net.hasDerivAt_edgeLyapunov_modelController_general orient htraj hs
      (hdiff s hs) (hadm s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (net.hasDerivAt_edgeLyapunov_modelController_general orient htraj
      (interior_subset hs) (hdiff s (interior_subset hs))
      (hadm s (interior_subset hs))).hasDerivWithinAt)
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))

private theorem exists_nhds_norm_edgeOrthProjector_edgeMap_sq_ge [Fintype E]
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω)
    {xStar : EuclideanSpace ℝ (StateCoord n)} (hxStar : xStar ∈ net.agreementManifold orient) :
    ∃ U : Set (EuclideanSpace ℝ (StateCoord n)), IsOpen U ∧ xStar ∈ U ∧ U ⊆ Ω ∧
      ∀ y ∈ U, ‖net.edgeMap orient y‖ ^ 2 ≤
        2 * ‖euclidLin (net.edgeOrthProjector orient y) (net.edgeMap orient y)‖ ^ 2 := by
  have ⟨hΩ, hAΩ, r, hr⟩ := hcr; have hxStarΩ : xStar ∈ Ω := hAΩ hxStar
  let H := net.edgeMap orient; have hH_an := hnet.analyticOnNhd_edgeMap orient
  obtain ⟨C_reg, hC_reg, hreg⟩ := exists_local_metric_regularity_point_in hnet orient hcr hxStar
  let M_J : ℝ := ‖fderiv ℝ H xStar‖ + 1; have hM_J : 0 < M_J := by positivity
  obtain ⟨ρ, hρ, hBρ⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (Filter.inter_mem
    (hΩ.mem_nhds hxStarΩ) (hH_an.fderiv.continuous.continuousAt.norm.preimage_mem_nhds
      (isOpen_gt' M_J |>.mem_nhds (lt_add_one _))))
    ((continuousAt_euclidCLM_edgeOrthProjector hnet orient hΩ hr hxStarΩ).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < 1 / (4 * C_reg * M_J))))
  obtain ⟨U, hU, hxStarU, hUsub, hUreg⟩ := hreg Metric.isOpen_ball (Metric.mem_ball_self hρ)
  refine ⟨U, hU, hxStarU, hUsub.trans Set.inter_subset_right, fun y hyU ↦ ?_⟩
  obtain ⟨xq, ⟨hxq_mem, hxq_ball⟩, hdist⟩ := hUreg y hyU
  let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (EdgeOutCoord E d)) -
    euclidCLM (net.edgeOrthProjector orient y)
  have hT_norm : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound T zero_le_one fun w ↦ by
    simpa [T, one_mul] using net.norm_sub_euclidLin_edgeOrthProjector_le orient y w
  have hg_bound : ∀ z ∈ Metric.ball xStar ρ,
      ‖fderiv ℝ (fun u ↦ T (H u)) z‖ ≤ 1 / (2 * C_reg) := fun z hz ↦ by
    have hfd_g : fderiv ℝ (fun u ↦ T (H u)) z = T.comp ((euclidCLM (net.edgeOrthProjector
        orient z) - euclidCLM (net.edgeOrthProjector orient y)).comp (fderiv ℝ H z)) := by
      rw [show (fun u ↦ T (H u)) = T ∘ H from rfl,
        (T.hasFDerivAt.comp z (hH_an z trivial).differentiableAt.hasFDerivAt).fderiv]
      ext v; simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
      rw [show euclidCLM (net.edgeOrthProjector orient z) (fderiv ℝ H z v) = fderiv ℝ H z v by
          dsimp only [H]
          rw [(net.hasFDerivAt_edgeMap_edgeJacobian orient
            (hnet.differentiableOutputAt z)).fderiv]
          exact (net.euclidLin_edgeOrthProjector_eq_self_iff orient z _).mpr ⟨v, rfl⟩,
        show T (euclidCLM (net.edgeOrthProjector orient y) (fderiv ℝ H z v)) = 0 by
          simp [T, ← euclidLin_mul_apply, net.edgeOrthProjector_mul_self orient y], sub_zero]
    have hP_diff : ‖euclidCLM (net.edgeOrthProjector orient z) -
        euclidCLM (net.edgeOrthProjector orient y)‖ ≤ 1 / (2 * C_reg * M_J) := by
      rw [← dist_eq_norm]
      exact (dist_triangle_right _ _ (euclidCLM (net.edgeOrthProjector orient xStar))).trans <|
        (add_le_add (hBρ hz).2.le (hBρ (hUsub hyU).1).2.le).trans_eq (by field_simp; norm_num)
    rw [hfd_g]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans <| (mul_le_mul hT_norm
      (mul_le_mul hP_diff (hBρ hz).1.2.le (norm_nonneg _) (by positivity))
      (by positivity) zero_le_one).trans_eq (by field_simp)
  have hmv := (convex_ball xStar ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ T.differentiableAt.comp z (hH_an z trivial).differentiableAt) hg_bound
    hxq_ball (hUsub hyU).1
  change ‖T (H y) - T (H xq)‖ ≤ _ at hmv
  rw [show H xq = 0 from (net.mem_agreementManifold_iff orient xq).mp hxq_mem, map_zero,
    sub_zero] at hmv
  have hdist' : ‖y - xq‖ ≤ C_reg * ‖H y‖ := by simpa only [dist_eq_norm] using hdist
  have hgy : ‖H y - euclidLin (net.edgeOrthProjector orient y) (H y)‖ ≤ (1 / 2 : ℝ) * ‖H y‖ :=
    (hmv.trans (mul_le_mul_of_nonneg_left hdist' (by positivity))).trans_eq (by field_simp)
  have hpyth := norm_add_sq_real (euclidLin (net.edgeOrthProjector orient y) (H y))
    (H y - euclidLin (net.edgeOrthProjector orient y) (H y))
  rw [add_sub_cancel, edgeOrthProjector_def, inner_euclidLin_mul_pinv_self_sub, mul_zero,
    add_zero, ← edgeOrthProjector_def] at hpyth
  nlinarith [norm_nonneg (H y - euclidLin (net.edgeOrthProjector orient y) (H y)), norm_nonneg
    (H y), sq_nonneg ‖H y‖, sq_nonneg ‖euclidLin (net.edgeOrthProjector orient y) (H y)‖]

/-- **Local exponential output agreement under the minimum-norm controller without tangency**. -/
theorem exists_nhds_reachesOutputAgreement_modelController [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (hnet : net.IsAnalytic) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω)
    {xStar : EuclideanSpace ℝ (StateCoord n)} (hxStar : xStar ∈ net.agreementManifold orient) :
    ∃ U : Set (EuclideanSpace ℝ (StateCoord n)), IsOpen U ∧ xStar ∈ U ∧ U ⊆ Ω ∧
      ∀ {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ},
        (∀ t ∈ Set.Ici t₀, x t ∈ U) →
        net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀) →
        (∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t)) →
        (∀ t ∈ Set.Ici t₀, ‖net.edgeMap orient (x t)‖ ≤
          ‖net.edgeMap orient (x t₀)‖ * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ∧
        net.ReachesOutputAgreement orient x := by
  obtain ⟨U, hU, hxStarU, hUΩ, hsq⟩ :=
    exists_nhds_norm_edgeOrthProjector_edgeMap_sq_ge hnet orient hcr hxStar
  refine ⟨U, hU, hxStarU, hUΩ, fun {x} {t₀} hUtraj htraj hadm ↦ ?_⟩
  let W s := Real.exp (s - t₀) * edgeLyapunov (net.edgeMap orient (x s))
  have hW : ∀ s ∈ Set.Ici t₀, HasDerivAt W (Real.exp (s - t₀) *
      (edgeLyapunov (net.edgeMap orient (x s)) - ‖euclidLin (net.edgeOrthProjector orient (x s))
        (net.edgeMap orient (x s))‖ ^ 2)) s := fun s hs ↦ by
    convert (by simpa using ((hasDerivAt_id s).sub_const t₀).exp : HasDerivAt
      (fun u ↦ Real.exp (u - t₀)) (Real.exp (s - t₀)) s).mul
      (net.hasDerivAt_edgeLyapunov_modelController_general orient htraj hs
        (hnet.differentiableOutputAt (x s)) (hadm s hs)) using 1; ring
  have hW_anti : AntitoneOn W (Set.Ici t₀) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici t₀) (fun s hs ↦ (hW s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hW s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le <| sub_nonpos.mpr <| by
        rw [edgeLyapunov_apply]; linarith [hsq (x s) (hUtraj s (interior_subset hs))]
  have hnorm (t : ℝ) (ht : t ∈ Set.Ici t₀) : ‖net.edgeMap orient (x t)‖ ≤
      ‖net.edgeMap orient (x t₀)‖ * Real.exp (-(1 / 2 : ℝ) * (t - t₀)) := by
    have hm := mul_le_mul_of_nonneg_left (hW_anti Set.self_mem_Ici ht ht)
      (Real.exp_pos (-(t - t₀))).le
    simp only [W, edgeLyapunov_apply, sub_self, Real.exp_zero, one_mul] at hm
    rw [← mul_assoc, mul_left_comm (Real.exp _), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hm
    have hsq_t : ‖net.edgeMap orient (x t)‖ ^ 2 ≤
        (‖net.edgeMap orient (x t₀)‖ * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(1 / 2 : ℝ) * (t - t₀)) = -(t - t₀) by
        push_cast; ring]; linarith
    nlinarith [norm_nonneg (net.edgeMap orient (x t)), mul_nonneg
      (norm_nonneg (net.edgeMap orient (x t₀))) (Real.exp_pos (-(1 / 2 : ℝ) * (t - t₀))).le]
  refine ⟨hnorm, (net.reachesOutputAgreement_iff orient x).mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_exp_neg_mul (a := 1 / 2) (by norm_num) t₀ _)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((Filter.eventually_ge_atTop t₀).mono hnorm)⟩

/-- **Local exponential convergence to `\mathcal{A}` under the minimum-norm controller**
(lines 596–601, without assuming `z(t) ∈ T_{F(x(t))} Q_Ω`). -/
theorem exists_nhds_infDist_agreementManifold_modelController_le [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (hnet : net.IsAnalytic) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω)
    {xStar : EuclideanSpace ℝ (StateCoord n)} (hxStar : xStar ∈ net.agreementManifold orient) :
    ∃ U : Set (EuclideanSpace ℝ (StateCoord n)), IsOpen U ∧ xStar ∈ U ∧ U ⊆ Ω ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ}, (∀ t ∈ Set.Ici t₀, x t ∈ U) →
        net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀) →
            (∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t)) →
            (∀ t ∈ Set.Ici t₀, Metric.infDist (x t) (net.agreementManifold orient) ≤
              (C * ‖net.edgeMap orient (x t₀)‖) * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ∧
            net.ReachesOutputAgreement orient x ∧
            Filter.Tendsto (fun t ↦ Metric.infDist (x t) (net.agreementManifold orient))
              Filter.atTop (nhds 0) := by
  obtain ⟨U₁, hU₁, hxStarU₁, hU₁Ω, C, hC, hreg⟩ :=
    net.exists_local_metric_regularity_agreementManifold hnet orient hcr hxStar
  obtain ⟨U₂, hU₂, hxStarU₂, _, hagree⟩ :=
    net.exists_nhds_reachesOutputAgreement_modelController orient hnet hcr hxStar
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxStarU₁, hxStarU₂⟩, Set.inter_subset_left.trans hU₁Ω, C, hC,
    fun {x} {t₀} hUtraj htraj hadm ↦ ?_⟩
  obtain ⟨hnorm, hreach⟩ := hagree (fun t ht ↦ (hUtraj t ht).2) htraj hadm
  have hinf (t : ℝ) (ht : t ∈ Set.Ici t₀) : Metric.infDist (x t) (net.agreementManifold orient) ≤
      (C * ‖net.edgeMap orient (x t₀)‖) * Real.exp (-(1 / 2 : ℝ) * (t - t₀)) :=
    (hreg (x t) (hUtraj t ht).1).trans ((mul_le_mul_of_nonneg_left (hnorm t ht) hC.le).trans_eq
      (by ring))
  exact ⟨hinf, hreach, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_neg_mul (a := 1 / 2) (by norm_num) t₀ (C * ‖net.edgeMap orient (x t₀)‖))
    (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    ((Filter.eventually_ge_atTop t₀).mono hinf)⟩

/-- **Sharp local-slice exponential stability for `Lemma 1`**: around every `xStar ∈ \mathcal{A}`
in a constant-rank neighborhood `Ω`, there exists an open slice neighborhood `W ⊆ Ω` of `xStar`
(so `0 ∈ Q_W = F(W)`) on which every admissible closed-loop trajectory remaining in `W` satisfies
exponential decay of `V_e(F(x(t)))`, `‖F(x(t))‖`, and `\mathrm{dist}(x(t), \mathcal{A})` as
well as `ReachesOutputAgreement`. -/
theorem exists_local_slice_reachesOutputAgreement_modelController [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (hnet : net.IsAnalytic) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω)
    {xStar : EuclideanSpace ℝ (StateCoord n)} (hxStar : xStar ∈ net.agreementManifold orient) :
    ∃ W : Set (EuclideanSpace ℝ (StateCoord n)), IsOpen W ∧ xStar ∈ W ∧ W ⊆ Ω ∧
      0 ∈ net.feasibleEdgeSetOn orient W ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ},
          (∀ t ∈ Set.Ici t₀, x t ∈ W) →
          net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀) →
          (∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t)) →
          (∀ t ∈ Set.Ici t₀, edgeLyapunov (net.edgeMap orient (x t)) ≤
            edgeLyapunov (net.edgeMap orient (x t₀)) * Real.exp (-(t - t₀))) ∧
          (∀ t ∈ Set.Ici t₀, ‖net.edgeMap orient (x t)‖ ≤
            ‖net.edgeMap orient (x t₀)‖ * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ∧
          (∀ t ∈ Set.Ici t₀, Metric.infDist (x t) (net.agreementManifold orient) ≤
            C * ‖net.edgeMap orient (x t₀)‖ * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ∧
          net.ReachesOutputAgreement orient x := by
  obtain ⟨U₁, hU₁, hxStarU₁, hU₁Ω, C, hC, hreg⟩ :=
    net.exists_local_metric_regularity_agreementManifold hnet orient hcr hxStar
  obtain ⟨U₂, hU₂, hxStarU₂, _, hagree⟩ :=
    net.exists_nhds_reachesOutputAgreement_modelController orient hnet hcr hxStar
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxStarU₁, hxStarU₂⟩, Set.inter_subset_left.trans hU₁Ω,
    ⟨xStar, ⟨hxStarU₁, hxStarU₂⟩, (net.mem_agreementManifold_iff orient xStar).mp hxStar⟩,
    C, hC, fun {x} {t₀} hWtraj htraj hadm ↦ ?_⟩
  obtain ⟨hnorm, hreach⟩ := hagree (fun t ht ↦ (hWtraj t ht).2) htraj hadm
  refine ⟨fun t ht ↦ ?_, hnorm, fun t ht ↦ (hreg (x t) (hWtraj t ht).1).trans
    ((mul_le_mul_of_nonneg_left (hnorm t ht) hC.le).trans_eq (by ring)), hreach⟩
  have hsq : ‖net.edgeMap orient (x t)‖ ^ 2 ≤
      (‖net.edgeMap orient (x t₀)‖ * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hnorm t ht) 2
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(1 / 2 : ℝ) * (t - t₀)) = -(t - t₀) by
    push_cast; ring] at hsq
  simpa only [edgeLyapunov_apply] using
    (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

private theorem remark3CounterexampleOrientation_src (e : Unit) :
    remark3CounterexampleOrientation.src e = 0 := rfl

private theorem remark3CounterexampleOrientation_tgt (e : Unit) :
    remark3CounterexampleOrientation.tgt e = 1 := rfl

private theorem remark3Counterexample_edgeJacobian_apply
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    remark3CounterexampleNetwork.edgeJacobian remark3CounterexampleOrientation x ((), 0)
        ⟨0, 0⟩ = -1 ∧
      remark3CounterexampleNetwork.edgeJacobian remark3CounterexampleOrientation x ((), 0)
        ⟨1, 0⟩ = 1 := by
  have hf : ∀ i : Fin 2, fderiv ℝ (remark3CounterexampleNetwork.outputMap i) (agentState x i) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun _ ↦
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.fderiv
  have hsrc : remark3CounterexampleOrientation.incidenceMatrix 0 () = -1 :=
    remark3CounterexampleOrientation.incidenceMatrix_src ()
  have htgt : remark3CounterexampleOrientation.incidenceMatrix 1 () = 1 :=
    remark3CounterexampleOrientation.incidenceMatrix_tgt ()
  rw [remark3CounterexampleNetwork.edgeJacobian_eq_mul remark3CounterexampleOrientation
    (fun _ ↦ differentiableAt_id)]
  constructor <;> rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one]
  · simp [GraphOrientation.edgeDisagreementMat_apply, hsrc, agentOutputJacobian_apply, hf]
  · simp [GraphOrientation.edgeDisagreementMat_apply, htgt, agentOutputJacobian_apply, hf]

private theorem remark3Counterexample_rank_edgeJacobian
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    (remark3CounterexampleNetwork.edgeJacobian remark3CounterexampleOrientation x).rank = 1 := by
  refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (by simp)) ?_
  rw [rank_eq_finrank_range_euclidLin]
  refine Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr ?_)
  let v : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
    WithLp.toLp 2 fun ik ↦ if ik.1 = 1 then 1 else 0
  refine ⟨⟨euclidLin (remark3CounterexampleNetwork.edgeJacobian
      remark3CounterexampleOrientation x) v, ⟨v, rfl⟩⟩, fun h0 ↦ ?_⟩
  have hval := congr_arg (fun w : EuclideanSpace ℝ (EdgeOutCoord Unit 1) ↦ w ((), 0))
    (congrArg Subtype.val h0)
  simp only [euclidLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Fin.sum_univ_two, Fin.sum_univ_one, v, ↓reduceIte, zero_ne_one, mul_zero,
    mul_one, zero_add, (remark3Counterexample_edgeJacobian_apply x).2] at hval
  exact one_ne_zero hval

private theorem hasDerivAt_constLp1 {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ f τ : EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ f') t := by
  convert h.smul_const (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) using 1 <;> (ext k; simp)

private theorem twoAgent_tendsto_zero {f₀ f₁ : ℝ → ℝ}
    (h₀ : Filter.Tendsto f₀ Filter.atTop (nhds 0))
    (h₁ : Filter.Tendsto f₁ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ (WithLp.toLp 2 fun ik : StateCoord (fun _ : Fin 2 ↦ 1) ↦
      if ik.1 = 0 then f₀ t else f₁ t)) Filter.atTop (nhds 0) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : StateCoord (fun _ : Fin 2 ↦ 1) ↦ ℝ)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  rintro ⟨i, k⟩; fin_cases i <;> fin_cases k <;> [simpa [e] using h₀; simpa [e] using h₁]

private theorem twoAgent_modelController_of_min {d : ℕ}
    {net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) d}
    {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))}
    {u : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1))}
    (hadm : net.IsExactlyAdmissibleAt remark3CounterexampleOrientation x)
    (hu_feas : net.IsFeasibleLift remark3CounterexampleOrientation x u)
    (hsq : ∀ w, net.IsFeasibleLift remark3CounterexampleOrientation x w → ‖u‖ ^ 2 ≤ ‖w‖ ^ 2) :
    net.modelController remark3CounterexampleOrientation x = u := by
  symm; rw [← net.norm_modelController_eq_iff_of_isFeasibleLift _ hu_feas]
  refine le_antisymm ?_ (net.norm_modelController_le_of_isFeasibleLift _ hu_feas)
  have hle := hsq _ (net.isFeasibleLift_modelController_of_isExactlyAdmissibleAt _ hadm)
  nlinarith [norm_nonneg u, norm_nonneg (net.modelController remark3CounterexampleOrientation x)]

private theorem twoAgent_witness_conv {d : ℕ}
    {net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) d}
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))} (hAn : net.IsAnalytic)
    (hCr : net.HasConstantRankNeighborhood remark3CounterexampleOrientation Set.univ)
    (h0 : (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
      net.agreementManifold remark3CounterexampleOrientation)
    (hadm : ∀ t, net.IsExactlyAdmissibleAt remark3CounterexampleOrientation (x t))
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController remark3CounterexampleOrientation
      (x t)) Set.univ) (hlim : Filter.Tendsto x Filter.atTop (nhds 0)) :
    net.ReachesOutputAgreement remark3CounterexampleOrientation x ∧ Filter.Tendsto (fun t ↦
      Metric.infDist (x t) (net.agreementManifold remark3CounterexampleOrientation))
        Filter.atTop (nhds 0) := by
  obtain ⟨U, hU, h0U, _, _, _, hconv⟩ :=
    net.exists_nhds_infDist_agreementManifold_modelController_le _ hAn hCr h0
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (hU.mem_nhds h0U))
  exact (hconv ht₀ (fun t _ ↦ htraj t trivial) (fun t _ ↦ hadm t)).2

/-- **Non-vacuity witness for local exponential convergence to `\mathcal{A}`** on `Fin 2`. -/
theorem exists_nhds_infDist_agreementManifold_modelController_witness :
    let net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 :=
      { drift := fun _ _ ↦ 0, inputMat := fun _ _ ↦ 1, outputMap := fun _ xi ↦ xi }
    let orient := remark3CounterexampleOrientation
    let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then Real.exp (-t) else -Real.exp (-t)
    net.IsAnalytic ∧ net.HasConstantRankNeighborhood orient Set.univ ∧
      (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈ net.agreementManifold orient ∧
      (∀ t : ℝ, net.IsExactlyAdmissibleAt orient (x t)) ∧
      net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ ∧
      (∀ t : ℝ, net.edgeMap orient (x t) ≠ 0) ∧ net.ReachesOutputAgreement orient x ∧
      Filter.Tendsto (fun t ↦ Metric.infDist (x t) (net.agreementManifold orient))
        Filter.atTop (nhds 0) := by
  let net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 :=
    { drift := fun _ _ ↦ 0, inputMat := fun _ _ ↦ 1, outputMap := fun _ xi ↦ xi }
  let orient := remark3CounterexampleOrientation
  let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
    WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then Real.exp (-t) else -Real.exp (-t)
  have hAn : net.IsAnalytic := (ControlAffineNetwork.isAnalytic_iff_entrywise net).mpr
    ⟨fun _ ↦ analyticOnNhd_const, fun _ _ _ ↦ analyticOnNhd_const,
     fun _ ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).analyticOnNhd Set.univ⟩
  have hJ : ∀ y, net.edgeJacobian orient y = remark3CounterexampleNetwork.edgeJacobian orient y :=
    fun _ ↦ by ext ec ik; rfl
  have hA (y) : net.liftMatrix orient y = net.edgeJacobian orient y := by
    rw [liftMatrix_def, show net.stackedInputMat y = 1 by
      ext ⟨i, r⟩ ⟨j, c⟩
      fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [net], Matrix.mul_one]
  have hCr : net.HasConstantRankNeighborhood orient Set.univ := ⟨isOpen_univ, Set.subset_univ _,
    1, fun y _ ↦ (hJ y).symm ▸ remark3Counterexample_rank_edgeJacobian y⟩
  have h0Mem : (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
      net.agreementManifold orient := by
    rw [net.mem_agreementManifold_iff]; ext ⟨e, k⟩; fin_cases e; fin_cases k; simp [net]
  have hadm (t : ℝ) : net.IsExactlyAdmissibleAt orient (x t) :=
    (net.isExactlyAdmissibleAt_iff_rank_eq orient (x t)).mpr (by rw [hA])
  have htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ := by
    rw [isTrajectoryOn_iff_agent]; intro t _ i
    let u : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1)) :=
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then -Real.exp (-t) else Real.exp (-t)
    have htop : net.edgeTangentSubspace orient (x t) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [net.finrank_edgeTangentSubspace, hJ, remark3Counterexample_rank_edgeJacobian]; simp
    have hJeq := remark3Counterexample_edgeJacobian_apply (x t)
    have hF : net.edgeMap orient (x t) ((), 0) = -2 * Real.exp (-t) := by
      simp [net, x, orient, remark3CounterexampleOrientation_src,
        remark3CounterexampleOrientation_tgt]; ring
    have hfeas_eq (w) : net.IsFeasibleLift orient (x t) w ↔
        -w ⟨0, 0⟩ + w ⟨1, 0⟩ = 2 * Real.exp (-t) := by
      rw [isFeasibleLift_iff, liftRhs_def, desiredEdgeVelocity_def,
        show net.stackedDrift (x t) = 0 by ext ⟨j, k⟩; simp [net], map_zero, sub_zero,
        (net.euclidLin_edgeOrthProjector_eq_self_iff orient (x t) _).mpr
          (htop ▸ Submodule.mem_top), hA, hJ]
      have hlhs : (euclidLin (remark3CounterexampleNetwork.edgeJacobian orient (x t)) w) ((), 0) =
          -w ⟨0, 0⟩ + w ⟨1, 0⟩ := by
        simp only [euclidLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
          Fin.sum_univ_two, Fin.sum_univ_one, orient, hJeq.1, hJeq.2]; ring
      refine ⟨fun h ↦ by
        have h0 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 1) ↦ z ((), 0)) h
        simp only [PiLp.neg_apply] at h0; linarith [hlhs, h0, hF], fun h ↦ by
        ext ⟨⟨⟩, k⟩; obtain rfl : k = 0 := Fin.eq_zero k
        simp only [PiLp.neg_apply]; linarith [hlhs, h, hF]⟩
    have hu_eq : net.modelController orient (x t) = u := twoAgent_modelController_of_min (hadm t)
        ((hfeas_eq u).mpr (by simp [u]; ring)) fun w hw ↦ by
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_one, u, ↓reduceIte, one_ne_zero]
      nlinarith [congrArg (· ^ 2) ((hfeas_eq w).mp hw), sq_nonneg (w ⟨0, 0⟩ + w ⟨1, 0⟩)]
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> rw [hu_eq]
    · convert hasDerivAt_constLp1 hexp_d using 1 <;>
        [ext τ k; ext k] <;> fin_cases k <;> simp [net, u, x, agentInput_apply]
    · convert hasDerivAt_constLp1 hexp_d.neg using 1 <;>
        [ext τ k; ext k] <;> fin_cases k <;> simp [net, u, x, agentInput_apply]
  have hne (t : ℝ) : net.edgeMap orient (x t) ≠ 0 := fun h0 ↦ by
    have hval := congr_arg (fun w : EuclideanSpace ℝ (EdgeOutCoord Unit 1) ↦ w ((), 0)) h0
    simp [net, x, orient, remark3CounterexampleOrientation_src,
      remark3CounterexampleOrientation_tgt] at hval; linarith [Real.exp_pos (-t)]
  let c := twoAgent_witness_conv hAn hCr h0Mem hadm htraj <|
    twoAgent_tendsto_zero (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
      (by simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg)
  exact ⟨hAn, hCr, h0Mem, hadm, htraj, hne, c.1, c.2⟩

private noncomputable def twoAgentPlanarNet (g₁ g₂ : ℝ → ℝ) :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 where
  drift _ _ := 0; inputMat _ _ := 1
  outputMap i xi := if i = 0 then 0 else WithLp.toLp 2 ![g₁ (xi 0), g₂ (xi 0)]

private theorem twoAgentPlanar_liftMatrix_eq (g₁ g₂ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    (twoAgentPlanarNet g₁ g₂).liftMatrix remark3CounterexampleOrientation x =
      (twoAgentPlanarNet g₁ g₂).edgeJacobian remark3CounterexampleOrientation x := by
  rw [liftMatrix_def, show (twoAgentPlanarNet g₁ g₂).stackedInputMat x = 1 by
    ext ⟨i, r⟩ ⟨j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases k <;>
      simp [twoAgentPlanarNet], Matrix.mul_one]

private theorem twoAgentPlanar_isAnalytic {g₁ g₂ : ℝ → ℝ}
    (hg₁ : AnalyticOnNhd ℝ g₁ Set.univ) (hg₂ : AnalyticOnNhd ℝ g₂ Set.univ) :
    (twoAgentPlanarNet g₁ g₂).IsAnalytic := by
  rw [ControlAffineNetwork.isAnalytic_iff_entrywise]
  refine ⟨fun _ ↦ analyticOnNhd_const,
    fun _ _ _ ↦ by simp [twoAgentPlanarNet, analyticOnNhd_const], fun i ↦ ?_⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl; · exact analyticOnNhd_const
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hp0 : AnalyticOnNhd ℝ (fun xi : EuclideanSpace ℝ (Fin 1) ↦ xi 0) Set.univ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).analyticOnNhd _
  exact e.symm.toContinuousLinearMap.comp_analyticOnNhd (analyticOnNhd_pi_iff.mpr fun k ↦ by
    fin_cases k <;> [exact hg₁.comp hp0 (Set.mapsTo_univ _ _);
      exact hg₂.comp hp0 (Set.mapsTo_univ _ _)])

private theorem twoAgentPlanar_tangentSubspace {g₁ g₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)))
    (hg₁ : HasDerivAt g₁ d₁ (x ⟨1, 0⟩)) (hg₂ : HasDerivAt g₂ d₂ (x ⟨1, 0⟩))
    (hd : d₁ ^ 2 + d₂ ^ 2 ≠ 0) : let net := twoAgentPlanarNet g₁ g₂
    let v : EuclideanSpace ℝ (EdgeOutCoord Unit 2) :=
      WithLp.toLp 2 fun ek ↦ if ek.2 = 0 then d₁ else d₂
    net.edgeTangentSubspace remark3CounterexampleOrientation x = Submodule.span ℝ {v} ∧
      (net.edgeJacobian remark3CounterexampleOrientation x).rank = 1 ∧
      net.IsExactlyAdmissibleAt remark3CounterexampleOrientation x ∧
      (∀ w : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)),
        euclidLin (net.edgeJacobian remark3CounterexampleOrientation x) w = w ⟨1, 0⟩ • v) := by
  intro net v; let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hout1 : net.outputMap 1 = fun xi ↦ g₁ (p0 xi) • e₀ + g₂ (p0 xi) • e₁ := by
    funext xi; ext k; fin_cases k <;> simp [net, twoAgentPlanarNet, p0, e₀, e₁]
  have h1 : HasFDerivAt (net.outputMap 1) ((d₁ • p0).smulRight e₀ + (d₂ • p0).smulRight e₁)
      (agentState x 1) :=
    hout1 ▸ ((hg₁.comp_hasFDerivAt (agentState x 1) p0.hasFDerivAt).smul_const e₀).add
      ((hg₂.comp_hasFDerivAt (agentState x 1) p0.hasFDerivAt).smul_const e₁)
  have hf0 : fderiv ℝ (net.outputMap 0) (agentState x 0) = 0 := by
    rw [show net.outputMap 0 = 0 from rfl]; simp
  have hdiff : net.DifferentiableOutputAt x := fun i ↦ by
    fin_cases i <;> [exact differentiableAt_const _; exact h1.differentiableAt]
  have htgt' : remark3CounterexampleOrientation.incidenceMatrix 1 () = 1 :=
    remark3CounterexampleOrientation.incidenceMatrix_tgt ()
  have heq (w : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      euclidLin (net.edgeJacobian remark3CounterexampleOrientation x) w = w ⟨1, 0⟩ • v := by
    rw [net.edgeJacobian_eq_mul remark3CounterexampleOrientation hdiff]
    ext ⟨e, k⟩; obtain rfl := Subsingleton.elim e ()
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
      (simp [euclidLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Matrix.mul_apply, Fintype.sum_prod_type, GraphOrientation.edgeDisagreementMat_apply,
        htgt', agentOutputJacobian_apply, hf0, h1.fderiv, p0, e₀, e₁, v]; ring)
  have hspan : net.edgeTangentSubspace remark3CounterexampleOrientation x =
      Submodule.span ℝ {v} := by
    rw [edgeTangentSubspace_def]
    refine le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr
      ⟨WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else 1, by simp [heq]⟩)
    rintro _ ⟨w, rfl⟩; rw [heq w]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hv_ne : v ≠ 0 := fun h0 ↦ hd <| by
    have h00 : d₁ = 0 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 0)) h0
    have h01 : d₂ = 0 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 1)) h0
    rw [h00, h01]; norm_num
  exact ⟨hspan, by rw [rank_eq_finrank_range_euclidLin, ← edgeTangentSubspace_def, hspan]; exact
    finrank_span_singleton hv_ne, (net.isExactlyAdmissibleAt_iff_rank_eq
      remark3CounterexampleOrientation x).mpr (by rw [twoAgentPlanar_liftMatrix_eq g₁ g₂ x]), heq⟩

private theorem twoAgentPlanar_modelController_eq {g₁ g₂ : ℝ → ℝ} {d₁ d₂ c : ℝ}
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)))
    (hg₁ : HasDerivAt g₁ d₁ (x ⟨1, 0⟩)) (hg₂ : HasDerivAt g₂ d₂ (x ⟨1, 0⟩))
    (hd : d₁ ^ 2 + d₂ ^ 2 ≠ 0)
    (hproj : d₁ * (g₁ (x ⟨1, 0⟩) - c * d₁) + d₂ * (g₂ (x ⟨1, 0⟩) - c * d₂) = 0) :
    let net := twoAgentPlanarNet g₁ g₂; let orient := remark3CounterexampleOrientation
    let v : EuclideanSpace ℝ (EdgeOutCoord Unit 2) :=
      WithLp.toLp 2 fun ek ↦ if ek.2 = 0 then d₁ else d₂
    euclidLin (net.edgeOrthProjector orient x) (net.edgeMap orient x) = c • v ∧
      net.modelController orient x = WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else -c := by
  intro net orient v
  obtain ⟨hspan, _, hadm, hJ_lin⟩ := twoAgentPlanar_tangentSubspace x hg₁ hg₂ hd
  let p : EuclideanSpace ℝ (EdgeOutCoord Unit 2) := c • v
  have hP_eq : euclidLin (net.edgeOrthProjector orient x) (net.edgeMap orient x) = p := by
    have hPn₀ : euclidLin (net.edgeOrthProjector orient x) (net.edgeMap orient x - p) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_euclidLin_left,
        net.transpose_edgeOrthProjector, ← euclidLin_mul_apply, net.edgeOrthProjector_mul_self]
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hspan ▸ show euclidLin
        (net.edgeOrthProjector orient x) (net.edgeMap orient x - p) ∈
          net.edgeTangentSubspace orient x by
        rw [← net.range_euclidLin_edgeOrthProjector orient x]; exact ⟨_, rfl⟩)
      rw [← hk]; simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, edgeMap_apply, agentState_apply, orient,
        remark3CounterexampleOrientation_src, remark3CounterexampleOrientation_tgt, net,
        twoAgentPlanarNet, v, ↓reduceIte, one_ne_zero,
        PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination k * hproj
    rw [show net.edgeMap orient x = p + (net.edgeMap orient x - p) by abel, map_add, hPn₀,
      add_zero, (net.euclidLin_edgeOrthProjector_eq_self_iff orient x p).mpr
        (hspan ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))]
  let u : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1)) :=
    WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else -c
  have hlhs_rw (w) : net.IsFeasibleLift orient x w ↔
      euclidLin (net.edgeJacobian orient x) w = -p := by
    rw [isFeasibleLift_iff, liftRhs_def, desiredEdgeVelocity_def,
      show net.stackedDrift x = 0 by ext ⟨j, k⟩; simp [net, twoAgentPlanarNet], map_zero,
      sub_zero, hP_eq, twoAgentPlanar_liftMatrix_eq g₁ g₂ x]
  refine ⟨hP_eq, twoAgent_modelController_of_min hadm ((hlhs_rw u).mpr <| by
      rw [hJ_lin u]; ext ⟨⟨⟩, k⟩
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;> simp [p, v, u])
    fun w hw ↦ ?_⟩
  have hlin := (hlhs_rw w).mp hw; rw [hJ_lin w] at hlin
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 0)) hlin
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 1)) hlin
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, p, v, ↓reduceIte,
    one_ne_zero] at h0 h1
  have hw1 : w ⟨1, 0⟩ = -c := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
    linear_combination d₁ * h0 + d₂ * h1 :
      (d₁ ^ 2 + d₂ ^ 2) * (w ⟨1, 0⟩ + c) = 0)).resolve_left hd)
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_one, ↓reduceIte, one_ne_zero, hw1]
  nlinarith [sq_nonneg (w ⟨0, 0⟩), show u ⟨0, 0⟩ = 0 by simp [u], show u ⟨1, 0⟩ = -c by simp [u]]

private theorem twoAgentPlanar_isTrajectoryOn (g₁ g₂ : ℝ → ℝ)
    {θ θ' : ℝ → ℝ} {S : Set ℝ} (htraj_deriv : ∀ t ∈ S, HasDerivAt θ (θ' t) t)
    (hmc : ∀ t ∈ S, (twoAgentPlanarNet g₁ g₂).modelController remark3CounterexampleOrientation
      (WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else θ t) =
        WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else θ' t) :
    (twoAgentPlanarNet g₁ g₂).IsTrajectoryOn
      (fun t ↦ WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else θ t)
      (fun t ↦ (twoAgentPlanarNet g₁ g₂).modelController remark3CounterexampleOrientation
        (WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else θ t)) S := by
  rw [isTrajectoryOn_iff_agent]; intro t ht i; rw [hmc t ht]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · convert hasDerivAt_constLp1 (hasDerivAt_const t (0 : ℝ)) using 1 <;>
      [ext τ k; ext k] <;> fin_cases k <;> simp [twoAgentPlanarNet, agentInput_apply]
  · convert hasDerivAt_constLp1 (htraj_deriv t ht) using 1 <;>
      [ext τ k; ext k] <;> fin_cases k <;> simp [twoAgentPlanarNet, agentInput_apply]

/-- **Curved feasible-edge-manifold counterexample network** on `Fin 2` (`0 - 1`, `d = 2`). -/
noncomputable def curvedManifoldCounterexampleNetwork :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 where
  drift _ _ := 0; inputMat _ _ := 1
  outputMap i xi := if i = 0 then 0 else WithLp.toLp 2 ![xi 0, xi 0 ^ 2]

private theorem curvedManifoldCounterexample_tangentSubspace
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    let v : EuclideanSpace ℝ (EdgeOutCoord Unit 2) :=
      WithLp.toLp 2 fun ek ↦ if ek.2 = 0 then 1 else 2 * x ⟨1, 0⟩
    curvedManifoldCounterexampleNetwork.edgeTangentSubspace remark3CounterexampleOrientation x =
      Submodule.span ℝ {v} ∧ (curvedManifoldCounterexampleNetwork.edgeJacobian
        remark3CounterexampleOrientation x).rank = 1 ∧
      curvedManifoldCounterexampleNetwork.IsExactlyAdmissibleAt
        remark3CounterexampleOrientation x :=
  let h := twoAgentPlanar_tangentSubspace (g₁ := id) (g₂ := fun t ↦ t ^ 2) x (hasDerivAt_id _)
    (by simpa using hasDerivAt_pow 2 (x ⟨1, 0⟩)) (by positivity)
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem curvedManifoldCounterexample_setup :
    curvedManifoldCounterexampleNetwork.IsAnalytic ∧
      curvedManifoldCounterexampleNetwork.HasConstantRankNeighborhood
        remark3CounterexampleOrientation Set.univ ∧
      (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
        curvedManifoldCounterexampleNetwork.agreementManifold remark3CounterexampleOrientation :=
  ⟨twoAgentPlanar_isAnalytic (g₁ := id) (g₂ := fun t ↦ t ^ 2) analyticOnNhd_id
      (by simpa [sq] using analyticOnNhd_id.mul analyticOnNhd_id),
    ⟨isOpen_univ, Set.subset_univ _, 1,
      fun y _ ↦ (curvedManifoldCounterexample_tangentSubspace y).2.1⟩,
    by rw [mem_agreementManifold_iff]; ext ⟨e, k⟩; fin_cases e; fin_cases k <;>
      simp [curvedManifoldCounterexampleNetwork, remark3CounterexampleOrientation_src,
        remark3CounterexampleOrientation_tgt]⟩

private theorem twoAgentPlanar_not_mem_span (d₁ d₂ z₁ z₂ : ℝ) (h : d₁ * z₂ - d₂ * z₁ ≠ 0) :
    (WithLp.toLp 2 fun ek : EdgeOutCoord Unit 2 ↦ if ek.2 = 0 then z₁ else z₂) ∉
      Submodule.span ℝ {WithLp.toLp 2 fun ek : EdgeOutCoord Unit 2 ↦
        if ek.2 = 0 then d₁ else d₂} := by
  rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
  have h0 : c * d₁ = z₁ :=
    congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 0)) hc
  have h1 : c * d₂ = z₂ :=
    congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 1)) hc
  exact h (by rw [← h0, ← h1]; ring)

private theorem curvedManifoldCounterexample_not_tan (a : ℝ) (ha : a ≠ 0) :
    let net := curvedManifoldCounterexampleNetwork; let orient := remark3CounterexampleOrientation
    let y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else a
    net.edgeMap orient y ∉ net.edgeTangentSubspace orient y := by
  intro net orient y
  rw [(curvedManifoldCounterexample_tangentSubspace y).1, show net.edgeMap orient y =
    WithLp.toLp 2 (fun ek : EdgeOutCoord Unit 2 ↦ if ek.2 = 0 then a else a ^ 2) by
      ext ⟨⟨⟩, k⟩; fin_cases k <;> simp [net, curvedManifoldCounterexampleNetwork, orient,
        remark3CounterexampleOrientation_src, remark3CounterexampleOrientation_tgt, y],
    show y ⟨1, 0⟩ = a by simp [y]]
  exact twoAgentPlanar_not_mem_span 1 (2 * a) a (a ^ 2) (fun h ↦ ha (by nlinarith))

/-- **Curved-manifold Lyapunov dissipation counterexample**: on
`curvedManifoldCounterexampleNetwork`, `z(0) \notin T_{F(x(0))} Q_Ω` and
`\dot V_e(z(0)) = -9/5 \ne -2 V_e(z(0))`. -/
theorem curved_manifold_lyapunov_counterexample :
    let net := curvedManifoldCounterexampleNetwork; let orient := remark3CounterexampleOrientation
    let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else 1 - (3 / 5 : ℝ) * t
    net.IsAnalytic ∧ net.HasConstantRankNeighborhood orient Set.univ ∧
      net.IsExactlyAdmissibleOn orient Set.univ ∧
      net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) ({0} : Set ℝ) ∧
      net.edgeMap orient (x 0) ∉ net.edgeTangentSubspace orient (x 0) ∧
      HasDerivAt (fun s ↦ edgeLyapunov (net.edgeMap orient (x s))) (-(9 / 5 : ℝ)) 0 ∧
      ¬ HasDerivAt (fun s ↦ edgeLyapunov (net.edgeMap orient (x s)))
        (-2 * edgeLyapunov (net.edgeMap orient (x 0))) 0 := by
  let net := curvedManifoldCounterexampleNetwork; let orient := remark3CounterexampleOrientation
  let θ : ℝ → ℝ := fun t ↦ 1 - (3 / 5 : ℝ) * t
  let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
    WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else θ t
  obtain ⟨hAn, hCr, _⟩ := curvedManifoldCounterexample_setup
  have hadm : net.IsExactlyAdmissibleOn orient Set.univ :=
    fun y _ ↦ (curvedManifoldCounterexample_tangentSubspace y).2.2
  have hx0_1 : x 0 ⟨1, 0⟩ = 1 := by simp [x, θ]
  obtain ⟨hP_eq, hmc0⟩ := twoAgentPlanar_modelController_eq (g₁ := id) (g₂ := fun t ↦ t ^ 2)
    (c := 3 / 5) (x 0) (hasDerivAt_id _) (by simpa using hasDerivAt_pow 2 (x 0 ⟨1, 0⟩))
    (by positivity) (by rw [hx0_1]; norm_num)
  have hnot0 : net.edgeMap orient (x 0) ∉ net.edgeTangentSubspace orient (x 0) := by
    rw [show x 0 = WithLp.toLp 2 fun ik : StateCoord (fun _ : Fin 2 ↦ 1) ↦
        if ik.1 = 0 then 0 else (1 : ℝ) by
      ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;> simp [x, θ]]
    exact curvedManifoldCounterexample_not_tan 1 one_ne_zero
  have hdθ : HasDerivAt θ (-(3 / 5 : ℝ)) 0 := by
    simpa [θ] using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 5 : ℝ)).const_sub (1 : ℝ)
  have htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) ({0} : Set ℝ) :=
    twoAgentPlanar_isTrajectoryOn id (fun t ↦ t ^ 2)
      (fun t ht ↦ Set.mem_singleton_iff.mp ht ▸ hdθ)
      (fun t ht ↦ Set.mem_singleton_iff.mp ht ▸ hmc0)
  have hdV : HasDerivAt (fun s ↦ edgeLyapunov (net.edgeMap orient (x s))) (-(9 / 5 : ℝ)) 0 := by
    have hgen := net.hasDerivAt_edgeLyapunov_modelController_general orient htraj
      (Set.mem_singleton 0) (hAn.differentiableOutputAt (x 0)) (hadm (x 0) trivial)
    have hP_eq' :
        euclidLin (net.edgeOrthProjector orient (x 0)) (net.edgeMap orient (x 0)) = _ := hP_eq
    rw [hP_eq', show -‖(3 / 5 : ℝ) • WithLp.toLp 2 (fun ek : EdgeOutCoord Unit 2 ↦
      if ek.2 = 0 then (1 : ℝ) else 2 * x 0 ⟨1, 0⟩)‖ ^ 2 = -(9 / 5 : ℝ) by
        simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_unique,
          Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, hx0_1]; norm_num] at hgen; exact hgen
  refine ⟨hAn, hCr, hadm, htraj, hnot0, hdV, fun h2 ↦ ?_⟩
  have heq := hdV.unique h2
  rw [show -2 * edgeLyapunov (net.edgeMap orient (x 0)) = -2 by
    simp [edgeLyapunov_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
      Fin.sum_univ_two, net, curvedManifoldCounterexampleNetwork, orient,
      remark3CounterexampleOrientation_src, remark3CounterexampleOrientation_tgt,
      edgeMap_apply, agentState_apply, x, θ]
    norm_num] at heq; norm_num at heq

/-- **Curved-output witness for tangency-free local exponential convergence** on
`curvedManifoldCounterexampleNetwork` at `0 ∈ \mathcal{A}`. -/
theorem exists_nhds_infDist_agreementManifold_modelController_curved_witness :
    let net := curvedManifoldCounterexampleNetwork; let orient := remark3CounterexampleOrientation
    (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈ net.agreementManifold orient ∧
      ∃ U : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))),
        IsOpen U ∧ (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈ U ∧
          (∃ C : ℝ, 0 < C ∧
            ∀ {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))} {t₀ : ℝ},
              (∀ t ∈ Set.Ici t₀, x t ∈ U) →
              net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀) →
              (∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t)) →
              (∀ t ∈ Set.Ici t₀, Metric.infDist (x t) (net.agreementManifold orient) ≤
                (C * ‖net.edgeMap orient (x t₀)‖) * Real.exp (-(1 / 2 : ℝ) * (t - t₀))) ∧
              net.ReachesOutputAgreement orient x ∧ Filter.Tendsto (fun t ↦
                Metric.infDist (x t) (net.agreementManifold orient)) Filter.atTop (nhds 0)) ∧
          ∃ y ∈ U, y ∉ net.agreementManifold orient ∧
            net.edgeMap orient y ∉ net.edgeTangentSubspace orient y := by
  let net := curvedManifoldCounterexampleNetwork; let orient := remark3CounterexampleOrientation
  obtain ⟨hAn, hCr, h0Mem⟩ := curvedManifoldCounterexample_setup
  obtain ⟨U, hU, h0U, _, C, hC, hconv⟩ :=
    net.exists_nhds_infDist_agreementManifold_modelController_le orient hAn hCr h0Mem
  obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hU 0 h0U; let ε := δ / 2
  let y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
    WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else ε
  exact ⟨h0Mem, U, hU, h0U, ⟨C, hC, hconv⟩, y, hBδ (by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg y) hδ.le]
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, y, ↓reduceIte, one_ne_zero]; dsimp only [ε]; nlinarith), fun h0 ↦ by
    have h00 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 0))
      ((net.mem_agreementManifold_iff orient y).mp h0)
    simp only [net, curvedManifoldCounterexampleNetwork, orient,
      remark3CounterexampleOrientation_src, remark3CounterexampleOrientation_tgt,
      edgeMap_apply, agentState_apply, y, one_ne_zero, ↓reduceIte, PiLp.zero_apply, sub_zero,
      Matrix.cons_val_zero] at h00; dsimp only [ε] at h00; linarith,
    curvedManifoldCounterexample_not_tan ε (by positivity)⟩

/-- **Circle-manifold non-equilibrium network** on `Fin 2` (`0 - 1`, `d = 2`). -/
noncomputable def circleManifoldNetwork :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 where
  drift _ _ := 0; inputMat _ _ := 1
  outputMap i xi := if i = 0 then 0 else WithLp.toLp 2 ![Real.sin (xi 0), 1 - Real.cos (xi 0)]

/-- **Non-equilibrium curved-output trajectory witness**: tangency fails for every `t : ℝ`. -/
theorem exists_nhds_infDist_agreementManifold_modelController_circle_witness :
    let net := circleManifoldNetwork; let orient := remark3CounterexampleOrientation
    let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else 2 * Real.arctan (Real.exp (-t))
    net.IsAnalytic ∧ net.HasConstantRankNeighborhood orient Set.univ ∧
      (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈ net.agreementManifold orient ∧
      (∀ t : ℝ, net.IsExactlyAdmissibleAt orient (x t)) ∧
      (∀ t : ℝ, net.edgeMap orient (x t) ∉ net.edgeTangentSubspace orient (x t)) ∧
      net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ ∧
      (∀ t : ℝ, net.edgeMap orient (x t) ≠ 0) ∧ net.ReachesOutputAgreement orient x ∧
      Filter.Tendsto (fun t ↦ Metric.infDist (x t) (net.agreementManifold orient))
        Filter.atTop (nhds 0) := by
  let net := circleManifoldNetwork; let orient := remark3CounterexampleOrientation
  let θ t := 2 * Real.arctan (Real.exp (-t))
  let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
    WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else θ t
  have hcos_d (a : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin a) a :=
    ((Real.hasDerivAt_cos a).const_sub (1 : ℝ)).congr_deriv (neg_neg _)
  have hAn : net.IsAnalytic := twoAgentPlanar_isAnalytic Real.analyticOnNhd_sin
    (analyticOnNhd_const.sub Real.analyticOnNhd_cos)
  have htan_sub (y) : net.edgeTangentSubspace orient y = Submodule.span ℝ {(WithLp.toLp 2 fun
      ek : EdgeOutCoord Unit 2 ↦ if ek.2 = 0 then Real.cos (y ⟨1, 0⟩) else Real.sin (y ⟨1, 0⟩))} ∧
      (net.edgeJacobian orient y).rank = 1 ∧ net.IsExactlyAdmissibleAt orient y :=
    let h := twoAgentPlanar_tangentSubspace (g₁ := Real.sin) (g₂ := fun t ↦ 1 - Real.cos t) y
      (Real.hasDerivAt_sin _) (hcos_d _) (by rw [Real.cos_sq_add_sin_sq]; norm_num)
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hCr : net.HasConstantRankNeighborhood orient Set.univ :=
    ⟨isOpen_univ, Set.subset_univ _, 1, fun y _ ↦ (htan_sub y).2.1⟩
  have h0Mem : (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
      net.agreementManifold orient := by
    rw [net.mem_agreementManifold_iff]; ext ⟨e, k⟩; fin_cases e; fin_cases k <;>
      simp [net, circleManifoldNetwork, orient, remark3CounterexampleOrientation_src,
        remark3CounterexampleOrientation_tgt]
  have hadm (t : ℝ) : net.IsExactlyAdmissibleAt orient (x t) := (htan_sub (x t)).2.2
  have hcos_lt (t : ℝ) : Real.cos (θ t) < 1 := by
    rw [show Real.cos (θ t) = Real.cos (Real.arctan (Real.exp (-t))) ^ 2 -
        Real.sin (Real.arctan (Real.exp (-t))) ^ 2 by dsimp [θ]; rw [two_mul, Real.cos_add]; ring]
    nlinarith [Real.cos_sq_add_sin_sq (Real.arctan (Real.exp (-t))),
      sq_pos_of_pos (Real.sin_arctan_pos.mpr (Real.exp_pos (-t)))]
  have hnot_tan (t : ℝ) : net.edgeMap orient (x t) ∉ net.edgeTangentSubspace orient (x t) := by
    rw [(htan_sub (x t)).1, show net.edgeMap orient (x t) = WithLp.toLp 2 (fun
        ek : EdgeOutCoord Unit 2 ↦ if ek.2 = 0 then Real.sin (θ t) else 1 - Real.cos (θ t)) by
      ext ⟨⟨⟩, k⟩; fin_cases k <;>
        simp [net, circleManifoldNetwork, orient, remark3CounterexampleOrientation_src,
          remark3CounterexampleOrientation_tgt, x],
      show x t ⟨1, 0⟩ = θ t from rfl]
    exact twoAgentPlanar_not_mem_span (Real.cos (θ t)) (Real.sin (θ t)) (Real.sin (θ t))
      (1 - Real.cos (θ t)) (by nlinarith [Real.cos_sq_add_sin_sq (θ t), hcos_lt t])
  have htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ :=
    twoAgentPlanar_isTrajectoryOn Real.sin (fun s ↦ 1 - Real.cos s) (fun t _ ↦ by
      refine (((Real.hasDerivAt_arctan (Real.exp (-t))).comp t
        (by simpa using (hasDerivAt_neg t).exp)).const_mul (2 : ℝ)).congr_deriv ?_
      symm; dsimp only [θ]; rw [two_mul, Real.sin_add, Real.sin_arctan, Real.cos_arctan]
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (-t) ^ 2); field_simp; linarith)
      fun t _ ↦ (twoAgentPlanar_modelController_eq (g₁ := Real.sin)
        (g₂ := fun s ↦ 1 - Real.cos s) (c := Real.sin (θ t)) (x t) (Real.hasDerivAt_sin _)
        (hcos_d _) (by rw [Real.cos_sq_add_sin_sq]; norm_num) <| by
          rw [show x t ⟨1, 0⟩ = θ t from rfl]
          linear_combination -Real.sin (θ t) * Real.cos_sq_add_sin_sq (θ t)).2
  have hne (t : ℝ) : net.edgeMap orient (x t) ≠ 0 := fun h0 ↦ by
    have hval := congr_arg (fun w : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ w ((), 1)) h0
    simp only [net, circleManifoldNetwork, orient, remark3CounterexampleOrientation_src,
      remark3CounterexampleOrientation_tgt, edgeMap_apply, agentState_apply, x] at hval
    change (1 - Real.cos (θ t)) - 0 = 0 at hval; linarith [hcos_lt t]
  let c := twoAgent_witness_conv hAn hCr h0Mem hadm htraj <|
    twoAgent_tendsto_zero tendsto_const_nhds <| by
      simpa [θ, Real.arctan_zero] using ((Real.continuous_arctan.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)).const_mul (2 : ℝ))
  exact ⟨hAn, hCr, h0Mem, hadm, hnot_tan, htraj, hne, c.1, c.2⟩

private noncomputable def spiralRadius (s : ℝ) : ℝ :=
  s * (2 + Real.sin s) / (1 + s ^ 2)

private noncomputable def spiralG₁ (s : ℝ) : ℝ := spiralRadius s * Real.cos s

private noncomputable def spiralG₂ (s : ℝ) : ℝ := spiralRadius s * Real.sin s

private noncomputable def spiralRadiusDerivNum (s : ℝ) : ℝ :=
  (2 + Real.sin s) * (1 - s ^ 2) + s * (1 + s ^ 2) * Real.cos s

private noncomputable def spiralRadiusDeriv (s : ℝ) : ℝ :=
  spiralRadiusDerivNum s / (1 + s ^ 2) ^ 2

private theorem spiralRadius_analytic : AnalyticOnNhd ℝ spiralRadius Set.univ :=
  (analyticOnNhd_id.mul (analyticOnNhd_const.add Real.analyticOnNhd_sin)).div
    (analyticOnNhd_const.add (by simpa [sq] using analyticOnNhd_id.mul analyticOnNhd_id))
    fun _ _ ↦ by positivity

private theorem hasDerivAt_spiralRadius (s : ℝ) :
    HasDerivAt spiralRadius (spiralRadiusDeriv s) s := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (2 + Real.sin t))
      (1 * (2 + Real.sin s) + s * (0 + Real.cos s)) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_const s 2).add (Real.hasDerivAt_sin s))
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * s) s :=
    (hasDerivAt_const s 1).add (by simpa using hasDerivAt_pow 2 s)
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  dsimp only [spiralRadiusDeriv, spiralRadiusDerivNum]
  ring

private theorem hasDerivAt_spiralG₁ (s : ℝ) :
    HasDerivAt spiralG₁ (spiralRadiusDeriv s * Real.cos s - spiralRadius s * Real.sin s) s :=
  ((hasDerivAt_spiralRadius s).mul (Real.hasDerivAt_cos s)).congr_deriv (by ring)

private theorem hasDerivAt_spiralG₂ (s : ℝ) :
    HasDerivAt spiralG₂ (spiralRadiusDeriv s * Real.sin s + spiralRadius s * Real.cos s) s :=
  ((hasDerivAt_spiralRadius s).mul (Real.hasDerivAt_sin s)).congr_deriv (by ring)

private theorem spiralG_deriv_sq_sum_ne_zero (s : ℝ) :
    (spiralRadiusDeriv s * Real.cos s - spiralRadius s * Real.sin s) ^ 2 +
      (spiralRadiusDeriv s * Real.sin s + spiralRadius s * Real.cos s) ^ 2 ≠ 0 := by
  have hid :
      (spiralRadiusDeriv s * Real.cos s - spiralRadius s * Real.sin s) ^ 2 +
        (spiralRadiusDeriv s * Real.sin s + spiralRadius s * Real.cos s) ^ 2 =
        spiralRadiusDeriv s ^ 2 + spiralRadius s ^ 2 := by
    linear_combination (spiralRadiusDeriv s ^ 2 + spiralRadius s ^ 2) * Real.cos_sq_add_sin_sq s
  rw [hid]
  by_cases hs : s = 0
  · subst hs; simp [spiralRadiusDeriv, spiralRadiusDerivNum, spiralRadius]
  · have hr : spiralRadius s ≠ 0 :=
      div_ne_zero (mul_ne_zero hs (by linarith [Real.neg_one_le_sin s])) (by positivity)
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hr))

/-- **Spiral-curve counterexample network for `Lemma 1`**: 2-agent real-analytic control-affine
network on `Fin 2` (`0 - 1`, `d = 2`) with `f_i = 0`, `G_i = 1`, `h_0 = 0`, and
`h_1(s) = (r(s) \cos s, r(s) \sin s)` where `r(s) = s(2 + \sin s)/(1 + s^2)`. -/
noncomputable def lemma1SpiralCounterexampleNetwork :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 where
  drift _ _ := 0; inputMat _ _ := 1
  outputMap i xi :=
    let r := xi 0 * (2 + Real.sin (xi 0)) / (1 + xi 0 ^ 2)
    if i = 0 then 0 else WithLp.toLp 2 ![r * Real.cos (xi 0), r * Real.sin (xi 0)]

/-- **Counterexample to the ambient-neighborhood stability phrasing of `Lemma 1`**:
`lemma1SpiralCounterexampleNetwork` is real-analytic, satisfies `0 ∈ \mathcal{A}`, has constant
Jacobian rank `1` on `ℝ^2`, and is everywhere exactly admissible, yet EVERY ambient open
neighborhood `U_amb` of `0` in `ℝ^2` intersects `Q = F(ℝ^2)` in a non-equilibrium constant
closed-loop trajectory `x(t) ≡ x_k` with `F(x_k) ≠ 0`. -/
theorem lemma1_neighborhood_counterexample :
    let net := lemma1SpiralCounterexampleNetwork
    let orient := remark3CounterexampleOrientation
    net.IsAnalytic ∧
      (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈ net.agreementManifold orient ∧
      net.HasConstantRankNeighborhood orient Set.univ ∧
      net.IsExactlyAdmissibleOn orient Set.univ ∧
      ∀ U_amb : Set (EuclideanSpace ℝ (EdgeOutCoord Unit 2)),
        IsOpen U_amb → 0 ∈ U_amb →
          ∃ x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)),
            (∀ t₁ t₂ : ℝ, x t₁ = x t₂) ∧
            net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ ∧
            (∀ t : ℝ, net.edgeMap orient (x t) ∈ U_amb ∩ net.feasibleEdgeSetOn orient Set.univ) ∧
            (∀ t : ℝ, net.edgeMap orient (x t) ≠ 0) ∧
            ¬ net.ReachesOutputAgreement orient x := by
  let net := lemma1SpiralCounterexampleNetwork; let orient := remark3CounterexampleOrientation
  have hnet_eq : net = twoAgentPlanarNet spiralG₁ spiralG₂ := rfl
  have hAn : net.IsAnalytic := hnet_eq ▸ twoAgentPlanar_isAnalytic
    (spiralRadius_analytic.mul Real.analyticOnNhd_cos)
    (spiralRadius_analytic.mul Real.analyticOnNhd_sin)
  have htan (y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      (net.edgeJacobian orient y).rank = 1 ∧ net.IsExactlyAdmissibleAt orient y := by
    have h := twoAgentPlanar_tangentSubspace y (hasDerivAt_spiralG₁ (y ⟨1, 0⟩))
      (hasDerivAt_spiralG₂ (y ⟨1, 0⟩)) (spiralG_deriv_sq_sum_ne_zero (y ⟨1, 0⟩))
    exact ⟨h.2.1, h.2.2.1⟩
  have h0Mem : (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
      net.agreementManifold orient := by
    rw [net.mem_agreementManifold_iff]; ext ⟨e, k⟩; fin_cases e; fin_cases k <;>
      simp [net, lemma1SpiralCounterexampleNetwork, orient,
        remark3CounterexampleOrientation_src, remark3CounterexampleOrientation_tgt]
  refine ⟨hAn, h0Mem, ⟨isOpen_univ, Set.subset_univ _, 1, fun y _ ↦ (htan y).1⟩,
    fun y _ ↦ (htan y).2, fun U_amb hU_open h0U ↦ ?_⟩
  obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (3 / δ))
  have hk1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hkδ : 3 / δ < k := (le_max_right _ _).trans_lt hk
  let a : ℝ := 2 * (k : ℝ) * Real.pi
  let b : ℝ := 2 * (k : ℝ) * Real.pi + Real.pi / 2
  have hsin_a : Real.sin a = 0 := by
    rw [show a = ((2 * k : ℕ) : ℝ) * Real.pi by dsimp only [a]; push_cast; ring,
      Real.sin_nat_mul_pi]
  have hcos_a : Real.cos a = 1 := by
    rw [show a = (k : ℝ) * (2 * Real.pi) by dsimp only [a]; ring, Real.cos_nat_mul_two_pi]
  have hsin_b : Real.sin b = 1 := by
    rw [show b = a + Real.pi / 2 from rfl, Real.sin_add_pi_div_two, hcos_a]
  have hcos_b : Real.cos b = 0 := by
    rw [show b = a + Real.pi / 2 from rfl, Real.cos_add_pi_div_two, hsin_a, neg_zero]
  have ha_nonneg : 0 ≤ a := by positivity
  have ha_pos : 0 < spiralRadiusDerivNum a := by
    simp only [spiralRadiusDerivNum, hsin_a, hcos_a]
    rw [show (2 + 0) * (1 - a ^ 2) + a * (1 + a ^ 2) * 1 = a * (a - 1) ^ 2 + 2 by ring]
    positivity
  have hb_gt_one : 1 < b := by dsimp only [b]; nlinarith [Real.two_le_pi]
  have hb_neg : spiralRadiusDerivNum b < 0 := by
    simp only [spiralRadiusDerivNum, hsin_b, hcos_b]; nlinarith
  have hcont_num : Continuous spiralRadiusDerivNum := by
    unfold spiralRadiusDerivNum
    exact ((continuous_const.add Real.continuous_sin).mul
      (continuous_const.sub (continuous_pow 2))).add
      ((continuous_id.mul (continuous_const.add (continuous_pow 2))).mul Real.continuous_cos)
  have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.pi_pos]
  obtain ⟨s, hs_mem, hs_num⟩ :=
    intermediate_value_Icc' hab hcont_num.continuousOn ⟨hb_neg.le, ha_pos.le⟩
  have hs_ge_k : (k : ℝ) ≤ s := by
    have ha_ge_k : (k : ℝ) ≤ a := by dsimp only [a]; nlinarith [Real.two_le_pi]
    exact ha_ge_k.trans hs_mem.1
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs_ge_k
  have hr_deriv0 : spiralRadiusDeriv s = 0 := by simp [spiralRadiusDeriv, hs_num]
  have hr_pos : 0 < spiralRadius s :=
    div_pos (mul_pos hs_pos (by linarith [Real.neg_one_le_sin s])) (by positivity)
  have hr_lt : spiralRadius s < δ := by
    have hr_le : spiralRadius s ≤ 3 / s := by
      rw [spiralRadius, div_le_div_iff₀ (by positivity) hs_pos]
      nlinarith [sq_nonneg s, Real.sin_le_one s]
    have h3s : 3 / s ≤ 3 / (k : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hs_ge_k
    have h3k : 3 / (k : ℝ) < δ := (div_lt_comm₀ hδ (by linarith)).mp hkδ
    linarith
  let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
    fun _ ↦ WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else s
  have hmc (t : ℝ) : (twoAgentPlanarNet spiralG₁ spiralG₂).modelController orient (x t) =
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else (0 : ℝ) := by
    have hproj : (spiralRadiusDeriv s * Real.cos s - spiralRadius s * Real.sin s) *
          (spiralG₁ s - 0 * (spiralRadiusDeriv s * Real.cos s - spiralRadius s * Real.sin s)) +
        (spiralRadiusDeriv s * Real.sin s + spiralRadius s * Real.cos s) *
          (spiralG₂ s - 0 * (spiralRadiusDeriv s * Real.sin s + spiralRadius s * Real.cos s)) =
        0 := by
      simp only [hr_deriv0, zero_mul, zero_sub, sub_zero, spiralG₁, spiralG₂]; ring
    simpa [neg_zero] using (twoAgentPlanar_modelController_eq (x t)
      (hasDerivAt_spiralG₁ s) (hasDerivAt_spiralG₂ s) (spiralG_deriv_sq_sum_ne_zero s) hproj).2
  have htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ := by
    rw [hnet_eq]
    exact twoAgentPlanar_isTrajectoryOn spiralG₁ spiralG₂
      (θ := fun _ ↦ s) (θ' := fun _ ↦ 0) (fun t _ ↦ hasDerivAt_const t s)
      (fun t _ ↦ hmc t)
  have hnorm (t : ℝ) : ‖net.edgeMap orient (x t)‖ = spiralRadius s := by
    have hsq : ‖net.edgeMap orient (x t)‖ ^ 2 = spiralRadius s ^ 2 := by
      rw [hnet_eq]
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_unique,
        Fin.sum_univ_two, edgeMap_apply, agentState_apply, x, twoAgentPlanarNet, orient,
        remark3CounterexampleOrientation_src, remark3CounterexampleOrientation_tgt,
        ↓reduceIte, one_ne_zero, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, spiralG₁, spiralG₂]
      linear_combination (spiralRadius s ^ 2) * Real.cos_sq_add_sin_sq s
    nlinarith [norm_nonneg (net.edgeMap orient (x t)), hr_pos]
  refine ⟨x, fun _ _ ↦ rfl, htraj, fun t ↦ ⟨hBδ ?_, x t, Set.mem_univ _, rfl⟩,
    fun t h0 ↦ ?_, fun hreach ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hnorm t]; exact hr_lt
  · have hnorm0 := hnorm t; rw [h0, norm_zero] at hnorm0; linarith
  · have hlim : Filter.Tendsto (fun _ : ℝ ↦ spiralRadius s) Filter.atTop (nhds 0) :=
      ((net.reachesOutputAgreement_iff orient x).mp hreach).congr fun t ↦ hnorm t
    exact hr_pos.ne (tendsto_nhds_unique hlim tendsto_const_nhds)

end LocalConvergence

end ControlAffineNetwork

end Papers.arxiv_2603_17129
