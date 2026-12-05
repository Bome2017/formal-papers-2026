module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, "Revisiting the Constant-Rank
Constraint Qualification for Second-Order Cone Programs", arXiv:2604.00365 (v1),
https://arxiv.org/abs/2604.00365. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00365.Preliminaries

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Variational Constraint Qualification Bridges (`arXiv:2604.00365`, Section 2)

Implications among nondegeneracy, Robinson's constraint qualification (RCQ), and the metric
subregularity constraint qualification (MSCQ), tangent-cone characterization of RCQ, exact
tangent and limiting normal cone formulas under MSCQ, and interiority from trivial normal cones,
supporting Chieu, Trang, and Yen, *"Revisiting the Constant-Rank Constraint Qualification for
Second-Order Cone Programs"* (`arXiv:2604.00365`).

## Main declarations

- **Nondegeneracy, RCQ, and MSCQ bridges**:
  `Papers.«arxiv-2604.00365».socNonDegenerate.socRCQ`,
  `Papers.«arxiv-2604.00365».socRCQ_iff_range_sub_posTangentConeAt_eq_univ`,
  `Papers.«arxiv-2604.00365».socRCQ_affine_imp_socMSCQ`.
- **Variational tangent, normal, and interiority bridges**:
  `Papers.«arxiv-2604.00365».innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ`,
  `Papers.«arxiv-2604.00365».posTangentConeAt_socFeasibleSet_eq_of_socMSCQ`,
  `Papers.«arxiv-2604.00365».mem_interior_of_innerLimitingNormalCone_eq_singleton_zero`.

## Source correspondence

- `2CTY_2026Mar29_Submision.tex` Section 2 (Preliminaries):
  - $\bar x \in \mathrm{int}(\Omega) \iff N_\Omega(\bar x) = \{0\}$ (L210):
    `Papers.«arxiv-2604.00365».mem_interior_of_innerLimitingNormalCone_eq_singleton_zero`.
  - $\mathrm{RCQ} \iff \mathrm{Im}(\nabla g(\bar x)) - T_{\mathcal{Q}_m}(g(\bar x)) = \mathbb{R}^m$
    (L280–L281): `Papers.«arxiv-2604.00365».socRCQ_iff_range_sub_posTangentConeAt_eq_univ`.
  - Nondegeneracy $\implies$ RCQ $\implies$ MSCQ (L282):
    `Papers.«arxiv-2604.00365».socNonDegenerate.socRCQ`,
    `Papers.«arxiv-2604.00365».socRCQ_affine_imp_socMSCQ`.
  - Under MSCQ, $T_\Omega(\bar x) = L_\Omega(\bar x)$ and $N_\Omega(\bar x) = H(\bar x)$
    (L302–L303): `Papers.«arxiv-2604.00365».posTangentConeAt_socFeasibleSet_eq_of_socMSCQ`,
    `Papers.«arxiv-2604.00365».innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2604_00365

section RCQAndMSCQ

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nondegeneracy at a feasible point implies Robinson's constraint qualification. -/
theorem socNonDegenerate.socRCQ [CompleteSpace E] {g : X → WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet g) (hnd : socNonDegenerate g xBar)
    (hg : DifferentiableAt ℝ g xBar) : socRCQ g xBar := by
  rw [socRCQ_iff, mem_interior_iff_mem_nhds]
  rcases mem_secondOrderCone_trichotomy (mem_socFeasibleSet_iff.mp hx) with h0 | hint | hbd
  · rw [socNonDegenerate_zero_iff g h0] at hnd
    have heq : {z : WithLp 2 (ℝ × E) |
        ∃ x : X, ∃ q ∈ ProperCone.secondOrderCone E,
          z = g xBar + fderiv ℝ g xBar x - q} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨x, hx'⟩ := hnd z
      exact ⟨x, 0, (ProperCone.secondOrderCone E).zero_mem, by simp [h0, hx']⟩
    rw [heq]; exact Filter.univ_mem
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hmem : g xBar - z ∈ ProperCone.secondOrderCone E :=
      hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz)
    exact ⟨0, g xBar - z, hmem, by simp⟩
  · have hnd' := (socNonDegenerate_boundary_iff hg hbd).mp hnd
    obtain ⟨d, hd⟩ := DFunLike.ne_iff.mp hnd'
    have hy_snd := snd_ne_zero_of_mem_socNonzeroBoundary hbd
    have hcomp : fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar =
        (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)).comp (fderiv ℝ g xBar) :=
      fderiv_comp xBar (hasStrictFDerivAt_socEigenMin hy_snd).differentiableAt hg
    have hL_val : fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar) (fderiv ℝ g xBar d) ≠ 0 := by
      rwa [← ContinuousLinearMap.comp_apply, ← hcomp]
    let d₀ : X :=
      (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar) (fderiv ℝ g xBar d))⁻¹ • d
    have hL_d₀ :
        fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar) (fderiv ℝ g xBar d₀) = 1 := by
      dsimp [d₀]; rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hL_val]
    have hd_pos : 0 < (g xBar).fst := fst_pos_of_mem_socNonzeroBoundary hbd
    have hinner_v : ⟪socReflected (g xBar), fderiv ℝ g xBar d₀⟫_ℝ = -(g xBar).fst := by
      have h1 := ContinuousLinearMap.adjoint_inner_left
        (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)) (fderiv ℝ g xBar d₀) 1
      rw [hL_d₀, fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary hbd] at h1
      simp only [RCLike.inner_apply, RCLike.conj_to_real, one_mul, inner_smul_left] at h1
      have hpos_fst := (fst_pos_of_mem_socNonzeroBoundary hbd).ne'
      have h2 : ((g xBar).fst)⁻¹ * ⟪socReflected (g xBar), fderiv ℝ g xBar d₀⟫_ℝ = -1 := by
        linarith
      field_simp [hpos_fst] at h2 ⊢
      linarith
    have hdot_v : 0 < (g xBar).fst * (fderiv ℝ g xBar d₀).fst -
        ⟪(g xBar).snd, (fderiv ℝ g xBar d₀).snd⟫_ℝ := by
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
        socReflected_snd, RCLike.inner_apply, RCLike.conj_to_real] at hinner_v
      linarith
    let v := fderiv ℝ g xBar d₀
    let C : ℝ := |v.fst ^ 2 - ‖v.snd‖ ^ 2| + 1
    have hC_pos : 0 < C := by positivity
    let t : ℝ := min ((g xBar).fst / (2 * (|v.fst| + 1)))
      (((g xBar).fst * v.fst - ⟪(g xBar).snd, v.snd⟫_ℝ) / C)
    have ht_pos : 0 < t := lt_min (div_pos hd_pos (by positivity)) (div_pos hdot_v hC_pos)
    have htv_int : g xBar + t • v ∈
        interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
      rw [ProperCone.mem_interior_secondOrderCone_iff]
      have htfst : 0 < (g xBar + t • v).fst := by
        rw [WithLp.add_fst, WithLp.smul_fst, smul_eq_mul]
        have hle : t ≤ (g xBar).fst / (2 * (|v.fst| + 1)) := min_le_left _ _
        rw [le_div_iff₀ (by positivity)] at hle
        nlinarith [ht_pos, abs_nonneg v.fst, neg_abs_le v.fst]
      have hquad : ‖(g xBar + t • v).snd‖ ^ 2 < (g xBar + t • v).fst ^ 2 := by
        rw [WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul,
          norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have h1 : (g xBar).fst ^ 2 = ‖(g xBar).snd‖ ^ 2 := by
          rw [(mem_socNonzeroBoundary_iff.mp hbd).2]
        have h2 : 0 < t * (v.fst ^ 2 - ‖v.snd‖ ^ 2) +
            2 * ((g xBar).fst * v.fst - ⟪(g xBar).snd, v.snd⟫_ℝ) := by
          have ht2 : t ≤ ((g xBar).fst * v.fst - ⟪(g xBar).snd, v.snd⟫_ℝ) / C := min_le_right _ _
          have htC : t * C ≤ (g xBar).fst * v.fst - ⟪(g xBar).snd, v.snd⟫_ℝ :=
            (le_div_iff₀ hC_pos).mp ht2
          have hle : -C ≤ v.fst ^ 2 - ‖v.snd‖ ^ 2 := by
            dsimp [C]; linarith [neg_abs_le (v.fst ^ 2 - ‖v.snd‖ ^ 2)]
          linarith [mul_le_mul_of_nonneg_left hle ht_pos.le]
        have hmul := mul_pos ht_pos h2
        have hexp : ((g xBar).fst + t * v.fst) ^ 2 -
            (‖(g xBar).snd‖ ^ 2 + 2 * ⟪(g xBar).snd, t • v.snd⟫_ℝ + (t * ‖v.snd‖) ^ 2) =
            t * (t * (v.fst ^ 2 - ‖v.snd‖ ^ 2) +
              2 * ((g xBar).fst * v.fst - ⟪(g xBar).snd, v.snd⟫_ℝ)) := by
          rw [inner_smul_right, ← h1]; ring
        linarith [hmul, hexp]
      exact (sq_lt_sq₀ (norm_nonneg _) htfst.le).mp hquad
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp htv_int)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hmem : g xBar + t • v - z ∈ ProperCone.secondOrderCone E :=
      hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz)
    refine ⟨t • d₀, g xBar + t • v - z, hmem, ?_⟩
    rw [map_smul]
    dsimp [v]
    abel

/-- At a feasible point `xBar` where `g` is differentiable, Robinson's constraint qualification
holds if and only if $\mathrm{Im}(\nabla g(\bar x)) - T_{\mathcal{Q}(E)}(g(\bar x))$ spans the
entire space `WithLp 2 (ℝ × E)`. -/
theorem socRCQ_iff_range_sub_posTangentConeAt_eq_univ [CompleteSpace E]
    {g : X → WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet g) (hg : DifferentiableAt ℝ g xBar) :
    socRCQ g xBar ↔
      {z : WithLp 2 (ℝ × E) | ∃ d : X,
        ∃ w ∈ posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar),
          z = fderiv ℝ g xBar d - w} = Set.univ := by
  have hgx : g xBar ∈ ProperCone.secondOrderCone E := mem_socFeasibleSet_iff.mp hx
  refine ⟨fun hrcq ↦ ?_, fun huniv ↦ ?_⟩
  · rw [socRCQ_iff, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hrcq
    obtain ⟨r, hr, hball⟩ := hrcq
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    let t : ℝ := r / (2 * (‖z‖ + 1))
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have ht_ball : t • z ∈ Metric.ball (0 : WithLp 2 (ℝ × E)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖z‖ ≤ t * (‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have h2 : t * (‖z‖ + 1) = r / 2 := by
        dsimp [t]
        field_simp [(by positivity : ‖z‖ + 1 ≠ 0)]
      linarith
    obtain ⟨d, q, hq, htz⟩ := hball ht_ball
    refine ⟨t⁻¹ • d, t⁻¹ • (q - g xBar),
      VariationalAnalysis.smul_mem_posTangentConeAt
        (VariationalAnalysis.sub_mem_posTangentConeAt_of_convex
          (ProperCone.secondOrderCone E).convex hgx hq)
        (inv_nonneg.mpr ht_pos.le), ?_⟩
    rw [map_smul, ← smul_sub]
    calc z = t⁻¹ • (t • z) := (inv_smul_smul₀ ht_pos.ne' z).symm
      _ = t⁻¹ • (g xBar + fderiv ℝ g xBar d - q) := by rw [htz]
      _ = t⁻¹ • (fderiv ℝ g xBar d - (q - g xBar)) := by congr 1; abel
  · rcases mem_secondOrderCone_trichotomy hgx with h0 | hint | hbd
    · rw [socRCQ_iff]
      have heq : {z : WithLp 2 (ℝ × E) | ∃ x : X, ∃ q ∈ ProperCone.secondOrderCone E,
          z = g xBar + fderiv ℝ g xBar x - q} = Set.univ := by
        rw [← huniv]
        ext z
        simp [h0, posTangentConeAt_secondOrderCone_zero]
      rw [heq, interior_univ]
      exact Set.mem_univ _
    · exact (socNonDegenerate_of_mem_interior g hint).socRCQ hx hg
    · refine (socNonDegenerate.socRCQ hx ?_ hg)
      rw [socNonDegenerate_iff, socLinealitySpace_boundary hbd, eq_top_iff]
      have hmem : -socReflected (g xBar) ∈ {z : WithLp 2 (ℝ × E) | ∃ d : X,
          ∃ w ∈ posTangentConeAt (ProperCone.secondOrderCone E : Set _) (g xBar),
            z = fderiv ℝ g xBar d - w} := by rw [huniv]; exact Set.mem_univ _
      obtain ⟨d, w, hw, heq_z⟩ := hmem
      rw [posTangentConeAt_secondOrderCone_boundary hbd, Set.mem_ofPred_eq] at hw
      have href_ne : socReflected (g xBar) ≠ 0 :=
        socReflected_ne_zero_iff.mpr (mem_socNonzeroBoundary_iff.mp hbd).1
      have href_sq : 0 < ‖socReflected (g xBar)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr href_ne)
      have hd_eq : fderiv ℝ g xBar d = w - socReflected (g xBar) := by
        calc fderiv ℝ g xBar d = (fderiv ℝ g xBar d - w) + w := by abel
          _ = -socReflected (g xBar) + w := by rw [← heq_z]
          _ = w - socReflected (g xBar) := by abel
      have hinner_neg : ⟪socReflected (g xBar), fderiv ℝ g xBar d⟫_ℝ < 0 := by
        rw [hd_eq, inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      intro u _
      set c : ℝ := ⟪socReflected (g xBar), u⟫_ℝ / ⟪socReflected (g xBar), fderiv ℝ g xBar d⟫_ℝ
      have horth : u - c • fderiv ℝ g xBar d ∈ (Submodule.span ℝ {socReflected (g xBar)})ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm,
          inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hinner_neg.ne, sub_self]
      have hu_decomp : u = c • fderiv ℝ g xBar d + (u - c • fderiv ℝ g xBar d) := by abel
      rw [hu_decomp]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ c (LinearMap.mem_range_self _ d)) horth

/-- Robinson's constraint qualification implies metric subregularity for affine SOCP
constraints `g(x) = A x + b`. -/
theorem socRCQ_affine_imp_socMSCQ [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)}
    {xBar : X} (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b)
    (hrcq : socRCQ (fun x ↦ A x + b) xBar) : socMSCQ (fun x ↦ A x + b) xBar := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  have hfg : fderiv ℝ g xBar = A := ((A.hasFDerivAt (x := xBar)).add_const b).fderiv
  rw [socRCQ_iff, hfg, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hrcq
  obtain ⟨r, hr, hball⟩ := hrcq
  let bOrd := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  let m : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  let r₀ : ℝ := r / (2 * ((m : ℝ) + 1))
  have hr₀_pos : 0 < r₀ := by positivity
  let vBasis : Fin m → Bool → WithLp 2 (ℝ × E) :=
    fun i sgn ↦ (if sgn then r / 2 else -(r / 2)) • bOrd i
  have hv_mem : ∀ i sgn, vBasis i sgn ∈ Metric.ball (0 : WithLp 2 (ℝ × E)) r := fun i sgn ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [vBasis]
    rw [norm_smul, bOrd.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg] <;>
      rw [abs_of_pos (half_pos hr)] <;> linarith
  have hex : ∀ p : Fin m × Bool, ∃ d : X, ∃ q ∈ ProperCone.secondOrderCone E,
      vBasis p.1 p.2 = g xBar + A d - q := fun p ↦ hball (hv_mem p.1 p.2)
  choose d q hq_mem hv_eq using hex
  let M : ℝ := ∑ p : Fin m × Bool, ‖d (p.1, p.2)‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hd_le_M : ∀ i sgn, ‖d (i, sgn)‖ ≤ M := fun i sgn ↦
    Finset.single_le_sum (fun p _ ↦ norm_nonneg (d (p.1, p.2))) (Finset.mem_univ (i, sgn))
  have hdecomp : ∀ w : WithLp 2 (ℝ × E), ‖w‖ ≤ r₀ →
      ∃ dw : X, ∃ qw ∈ ProperCone.secondOrderCone E,
        w = g xBar + A dw - qw ∧ ‖dw‖ ≤ M := by
    intro w hw
    let α : Fin m → ℝ := fun i ↦ |bOrd.repr w i| / (r / 2)
    let sgn : Fin m → Bool := fun i ↦ decide (0 ≤ bOrd.repr w i)
    have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ div_nonneg (abs_nonneg _) (by positivity)
    have hα_sum : ∑ i : Fin m, α i ≤ 1 := by
      have hterm : ∀ i : Fin m, α i ≤ 1 / ((m : ℝ) + 1) := fun i ↦ by
        have hcs : |bOrd.repr w i| ≤ ‖w‖ := by
          rw [bOrd.repr_apply_apply]
          calc |⟪bOrd i, w⟫_ℝ| ≤ ‖bOrd i‖ * ‖w‖ := abs_real_inner_le_norm (bOrd i) w
            _ = ‖w‖ := by rw [bOrd.orthonormal.1 i, one_mul]
        have hle : |bOrd.repr w i| ≤ r₀ := hcs.trans hw
        dsimp [α, r₀] at hle ⊢
        rw [div_le_iff₀ (half_pos hr)]
        have hr_ne : r ≠ 0 := hr.ne'
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        calc |bOrd.repr w i| ≤ r / (2 * ((m : ℝ) + 1)) := hle
          _ = (1 / ((m : ℝ) + 1)) * (r / 2) := by field_simp
      calc ∑ i : Fin m, α i ≤ ∑ _i : Fin m, (1 / ((m : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) / ((m : ℝ) + 1) := by simp [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    let dw : X := ∑ i : Fin m, α i • d (i, sgn i)
    let qw : WithLp 2 (ℝ × E) :=
      (∑ i : Fin m, α i • q (i, sgn i)) + (1 - ∑ i : Fin m, α i) • g xBar
    have hqw_mem : qw ∈ ProperCone.secondOrderCone E := by
      refine (ProperCone.secondOrderCone E).add_mem ?_
        ((ProperCone.secondOrderCone E).smul_mem (mem_socFeasibleSet_iff.mp hx)
          (sub_nonneg.mpr hα_sum))
      exact (ProperCone.secondOrderCone E).toPointedCone.sum_mem fun i _ ↦
        (ProperCone.secondOrderCone E).smul_mem (hq_mem (i, sgn i)) (hα_nonneg i)
    have hdw_norm : ‖dw‖ ≤ M := by
      calc ‖dw‖ ≤ ∑ i : Fin m, ‖α i • d (i, sgn i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin m, α i * ‖d (i, sgn i)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hα_nonneg i)]
        _ ≤ ∑ i : Fin m, α i * M :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hd_le_M i (sgn i)) (hα_nonneg i)
        _ = (∑ i : Fin m, α i) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right hα_sum hM_nonneg
        _ = M := one_mul M
    have hw_eq : w = g xBar + A dw - qw := by
      have hw_sum : w = ∑ i : Fin m, α i • vBasis i (sgn i) := by
        conv_lhs => rw [← bOrd.sum_repr w]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [α, vBasis, sgn]
        rw [smul_smul]
        congr 1
        by_cases hi : 0 ≤ (bOrd.repr w) i
        · have hite :
              (if decide (0 ≤ (bOrd.repr w) i) = true then r / 2 else -(r / 2)) = r / 2 := by
            rw [decide_eq_true hi]; rfl
          rw [hite, abs_of_nonneg hi, div_mul_cancel₀ _ (half_pos hr).ne']
        · have hi' : (bOrd.repr w) i < 0 := lt_of_not_ge hi
          have hite :
              (if decide (0 ≤ (bOrd.repr w) i) = true then r / 2 else -(r / 2)) = -(r / 2) := by
            rw [decide_eq_false hi]; rfl
          rw [hite, abs_of_neg hi', mul_neg, div_mul_cancel₀ _ (half_pos hr).ne', neg_neg]
      rw [hw_sum]
      calc ∑ i : Fin m, α i • vBasis i (sgn i)
          = ∑ i : Fin m, α i • (g xBar + A (d (i, sgn i)) - q (i, sgn i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [hv_eq (i, sgn i)]
        _ = (∑ i : Fin m, α i) • g xBar + A dw - ∑ i : Fin m, α i • q (i, sgn i) := by
              simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, dw,
                map_sum, map_smul, Finset.sum_smul]
        _ = g xBar + A dw - qw := by
              dsimp [qw]; module
    exact ⟨dw, qw, hqw_mem, hw_eq, hdw_norm⟩
  refine ⟨hx, (1 + M) / r₀, by positivity, 1, zero_lt_one, fun x hx_ball ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
  let y : WithLp 2 (ℝ × E) := (ProperCone.secondOrderCone E).proj (g x)
  let δ : ℝ := Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
  have hδ_eq : δ = ‖g x - y‖ := infDist_secondOrderCone_eq_norm_sub_proj (g x)
  have hδ_nonneg : 0 ≤ δ := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · have hgx_eq : g x = y := by
      have hnorm0 : ‖g x - y‖ = 0 := hδ_eq.symm.trans hδ0.symm
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hx_feas : x ∈ socFeasibleSet g := by
      rw [mem_socFeasibleSet_iff, hgx_eq]; exact ProperCone.proj_mem _ _
    rw [Metric.infDist_zero_of_mem hx_feas, show Metric.infDist (g x)
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = 0 from hδ0.symm, mul_zero]
  · let w : WithLp 2 (ℝ × E) := (r₀ / δ) • (y - g x)
    have hw_norm : ‖w‖ = r₀ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₀_pos.le hδ_pos.le), norm_sub_rev,
        ← hδ_eq, div_mul_cancel₀ _ hδ_pos.ne']
    obtain ⟨dw, qw, hqw_mem, hw_eq, hdw_norm⟩ := hdecomp w hw_norm.le
    let t : ℝ := δ / (r₀ + δ)
    have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
    have ht_lt : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    let x' : X := (1 - t) • x + t • (xBar + dw)
    have hx'_feas : x' ∈ socFeasibleSet g := by
      rw [mem_socFeasibleSet_iff]
      have hg_x' : g x' = (1 - t) • g x + t • (g xBar + A dw) := by
        dsimp [x', g]
        rw [map_add, map_smul, map_smul, map_add]
        module
      have hgx_y : g x = y - (δ / r₀) • w := by
        dsimp [w]
        rw [smul_smul, show (δ / r₀) * (r₀ / δ) = 1 by field_simp [hr₀_pos.ne', hδ_pos.ne'],
          one_smul]
        abel
      have hcoeff : (1 - t) * (δ / r₀) = t := by
        dsimp [t]
        have h1t : 1 - δ / (r₀ + δ) = r₀ / (r₀ + δ) := by
          have hrδ : r₀ + δ ≠ 0 := by positivity
          field_simp; ring
        rw [h1t]
        field_simp [hr₀_pos.ne']
      have hgx_dw : g xBar + A dw = w + qw := by rw [hw_eq]; abel
      have hg_comb : g x' = (1 - t) • y + t • qw := by
        rw [hg_x', hgx_y, hgx_dw]
        calc (1 - t) • (y - (δ / r₀) • w) + t • (w + qw)
            = (1 - t) • y + t • qw + (t - (1 - t) * (δ / r₀)) • w := by module
          _ = (1 - t) • y + t • qw := by rw [hcoeff, sub_self, zero_smul, add_zero]
      rw [hg_comb]
      exact (ProperCone.secondOrderCone E).convex (ProperCone.proj_mem _ _) hqw_mem
        (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    have hdist_le : ‖x - x'‖ ≤ ((1 + M) / r₀) * δ := by
      have hdiff_x : x - x' = t • ((x - xBar) - dw) := by
        dsimp [x']; module
      have ht_le : t ≤ δ / r₀ := by
        dsimp [t]
        exact div_le_div_of_nonneg_left hδ_pos.le hr₀_pos (by linarith)
      rw [hdiff_x, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖(x - xBar) - dw‖
          ≤ (δ / r₀) * (‖x - xBar‖ + ‖dw‖) :=
              mul_le_mul ht_le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (δ / r₀) * (1 + M) :=
              mul_le_mul_of_nonneg_left (add_le_add hx_ball hdw_norm) (by positivity)
        _ = ((1 + M) / r₀) * δ := by ring
    exact (Metric.infDist_le_dist_of_mem hx'_feas).trans (by rwa [dist_eq_norm])

/-- Under `socMSCQ` for an affine SOCP constraint `g(x) = A x + b`, the limiting normal cone to
the feasible set equals `H(xBar) = A^*[N_𝒬(g(xBar))]`. -/
theorem innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ
    [CompleteSpace X] [CompleteSpace E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hmscq : socMSCQ (fun x ↦ A x + b) xBar) :
    VariationalAnalysis.innerLimitingNormalCone (socFeasibleSet fun x ↦ A x + b) xBar =
      socNormalConeImage (fun x ↦ A x + b) xBar := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  let Ω := socFeasibleSet g
  have hfg : fderiv ℝ g xBar = A := ((A.hasFDerivAt (x := xBar)).add_const b).fderiv
  have hΩ_conv : Convex ℝ Ω := convex_socFeasibleSet_affine A b
  rcases hmscq with ⟨hxBar, κ, hκ, r, hr, hbd⟩
  have hgxBar : g xBar ∈ ProperCone.secondOrderCone E := mem_socFeasibleSet_iff.mp hxBar
  ext v
  rw [mem_socNormalConeImage_iff, hfg, VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hΩ_conv hxBar,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hΩ_conv hxBar]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hloc_xz : ∀ x ∈ Metric.closedBall xBar r, ∀ z : WithLp 2 (ℝ × E),
        g x + z ∈ ProperCone.secondOrderCone E → ⟪v, x - xBar⟫_ℝ ≤ κ * ‖v‖ * ‖z‖ := by
      intro x hx_ball z hxz
      have hdist_le : Metric.infDist x Ω ≤ κ * ‖z‖ := by
        refine (hbd x hx_ball).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
        calc Metric.infDist (g x) (ProperCone.secondOrderCone E : Set _)
            ≤ dist (g x) (g x + z) := Metric.infDist_le_dist_of_mem hxz
          _ = ‖z‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      have hinner_eps : ∀ ε > (0 : ℝ), ⟪v, x - xBar⟫_ℝ ≤ κ * ‖v‖ * ‖z‖ + ‖v‖ * ε := by
        intro ε hε
        obtain ⟨y, hyΩ, hy_dist⟩ :=
          (Metric.infDist_lt_iff ⟨xBar, hxBar⟩).mp (lt_add_of_pos_right _ hε)
        have hvy : ⟪v, y - xBar⟫_ℝ ≤ 0 := hv y hyΩ
        have hxy : ⟪v, x - y⟫_ℝ ≤ ‖v‖ * dist x y := by
          rw [dist_eq_norm]; exact (le_abs_self _).trans (abs_real_inner_le_norm v (x - y))
        calc ⟪v, x - xBar⟫_ℝ = ⟪v, x - y⟫_ℝ + ⟪v, y - xBar⟫_ℝ := by
              rw [← inner_add_right, sub_add_sub_cancel]
          _ ≤ ‖v‖ * dist x y + 0 := add_le_add hxy hvy
          _ ≤ ‖v‖ * (κ * ‖z‖ + ε) := by
              rw [add_zero]
              exact mul_le_mul_of_nonneg_left (hy_dist.le.trans (add_le_add hdist_le le_rfl))
                (norm_nonneg _)
          _ = κ * ‖v‖ * ‖z‖ + ‖v‖ * ε := by ring
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hε := hinner_eps (δ / (‖v‖ + 1)) (div_pos hδ (by positivity))
      have hmul : ‖v‖ * (δ / (‖v‖ + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      linarith
    have hglob : ∀ u : X, ∀ q ∈ ProperCone.secondOrderCone E,
        ⟪v, u⟫_ℝ ≤ κ * ‖v‖ * ‖q - g xBar - A u‖ := by
      intro u q hq
      let t : ℝ := min 1 (r / (2 * (‖u‖ + 1)))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr (by positivity))
      have ht_le : t ≤ 1 := min_le_left _ _
      let x := xBar + t • u
      have hx_ball : x ∈ Metric.closedBall xBar r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have ht_r : t ≤ r / (2 * (‖u‖ + 1)) := min_le_right _ _
        calc t * ‖u‖ ≤ (r / (2 * (‖u‖ + 1))) * (‖u‖ + 1) :=
              mul_le_mul ht_r (by linarith) (norm_nonneg u) (by positivity)
          _ = r / 2 := by field_simp [(by positivity : ‖u‖ + 1 ≠ 0)]
          _ ≤ r := by linarith
      let z := t • (q - g xBar - A u)
      have hxz : g x + z ∈ ProperCone.secondOrderCone E := by
        have hcomb : g x + z = (1 - t) • g xBar + t • q := by
          dsimp [x, z, g]
          rw [map_add, map_smul]
          module
        rw [hcomb]
        exact (ProperCone.secondOrderCone E).convex hgxBar hq (sub_nonneg.mpr ht_le) ht_pos.le
          (sub_add_cancel 1 t)
      have hloc := hloc_xz x hx_ball z hxz
      rw [show x - xBar = t • u from add_sub_cancel_left _ _, inner_smul_right] at hloc
      dsimp [z] at hloc
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hloc
      have hmul : t * ⟪v, u⟫_ℝ ≤ t * (κ * ‖v‖ * ‖q - g xBar - A u‖) := by linarith
      exact le_of_mul_le_mul_left hmul ht_pos
    let P := WithLp 2 (ℝ × E) × ℝ
    let K₂ : Set P := {p | κ * ‖v‖ * ‖p.1‖ < p.2}
    let E₀ : Set P := {p | ∃ u : X, ∃ q ∈ ProperCone.secondOrderCone E,
      p = (q - g xBar - A u, ⟪v, u⟫_ℝ)}
    have hK₂_conv : Convex ℝ K₂ := by
      rintro ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ a b ha hb hab
      change κ * ‖v‖ * ‖a • z₁ + b • z₂‖ < a * t₁ + b * t₂
      have hnorm : ‖a • z₁ + b • z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hc : 0 ≤ κ * ‖v‖ := mul_nonneg hκ.le (norm_nonneg v)
      have hmul := mul_le_mul_of_nonneg_left hnorm hc
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab
        nlinarith [show κ * ‖v‖ * ‖z₂‖ < t₂ from h₂]
      · have h1' : a * (κ * ‖v‖ * ‖z₁‖) < a * t₁ := mul_lt_mul_of_pos_left h₁ ha_pos
        have h2' : b * (κ * ‖v‖ * ‖z₂‖) ≤ b * t₂ := mul_le_mul_of_nonneg_left (le_of_lt h₂) hb
        linarith
    have hK₂_open : IsOpen K₂ :=
      isOpen_lt ((continuous_const.mul continuous_norm).comp continuous_fst) continuous_snd
    have hE₀_conv : Convex ℝ E₀ := by
      rintro _ ⟨u₁, q₁, hq₁, rfl⟩ _ ⟨u₂, q₂, hq₂, rfl⟩ a b ha hb hab
      refine ⟨a • u₁ + b • u₂, a • q₁ + b • q₂,
        (ProperCone.secondOrderCone E).convex hq₁ hq₂ ha hb hab, ?_⟩
      refine Prod.ext ?_ ?_
      · dsimp only [Prod.fst_add, Prod.smul_fst]
        rw [map_add, map_smul, map_smul]
        calc a • (q₁ - g xBar - A u₁) + b • (q₂ - g xBar - A u₂)
            = (a • q₁ + b • q₂) - (a + b) • g xBar - (a • A u₁ + b • A u₂) := by module
          _ = (a • q₁ + b • q₂) - g xBar - (a • A u₁ + b • A u₂) := by rw [hab, one_smul]
      · dsimp only [Prod.snd_add, Prod.smul_snd]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        rfl
    have hdisj : Disjoint K₂ E₀ := by
      rw [Set.disjoint_left]
      rintro ⟨z, t⟩ hz ⟨u, q, hq, heq⟩
      have hz' : κ * ‖v‖ * ‖z‖ < t := hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      linarith [hglob u q hq]
    obtain ⟨f, c, hfK, hfE⟩ := geometric_hahn_banach_open hK₂_conv hK₂_open hE₀_conv hdisj
    have h0E₀ : (0 : P) ∈ E₀ := ⟨0, g xBar, hgxBar, by ext <;> simp⟩
    have hc_le : c ≤ 0 := by simpa using hfE 0 h0E₀
    have hc_ge : 0 ≤ c := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let denom : ℝ := |f (0, 1)| + 1
      have hdenom_pos : 0 < denom := by positivity
      have hmem : ((0 : WithLp 2 (ℝ × E)), ε / denom) ∈ K₂ := by
        change κ * ‖v‖ * ‖(0 : WithLp 2 (ℝ × E))‖ < _
        rw [norm_zero, mul_zero]
        exact div_pos hε hdenom_pos
      have hf_lt := hfK _ hmem
      have heq_f : f (0, ε / denom) = (ε / denom) * f (0, 1) := by
        rw [show ((0 : WithLp 2 (ℝ × E)), ε / denom) =
          (ε / denom) • ((0 : WithLp 2 (ℝ × E)), (1 : ℝ)) by ext <;> simp,
          map_smul, smul_eq_mul]
      rw [heq_f] at hf_lt
      have hbd1 : -(ε) ≤ (ε / denom) * f (0, 1) := by
        have h1 : -((ε / denom) * |f (0, 1)|) ≤ (ε / denom) * f (0, 1) := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (f (0, 1)))
            (div_pos hε hdenom_pos).le
          linarith
        have h2 : (ε / denom) * |f (0, 1)| ≤ ε := by
          rw [mul_comm, mul_div_assoc', div_le_iff₀ hdenom_pos]
          dsimp [denom]
          nlinarith [abs_nonneg (f (0, 1))]
        linarith
      linarith
    have hc0 : c = 0 := le_antisymm hc_le hc_ge
    have hf01 : f (0, 1) < 0 := by
      have hmem : ((0 : WithLp 2 (ℝ × E)), (1 : ℝ)) ∈ K₂ := by
        change κ * ‖v‖ * ‖(0 : WithLp 2 (ℝ × E))‖ < 1
        simp
      simpa [hc0] using hfK _ hmem
    let α : ℝ := -f (0, 1)
    have hα_pos : 0 < α := neg_pos.mpr hf01
    let lam : WithLp 2 (ℝ × E) :=
      (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm (f.comp (.inl ℝ _ ℝ))
    let μ : WithLp 2 (ℝ × E) := (-α⁻¹) • lam
    have hf_split : ∀ (z : WithLp 2 (ℝ × E)) (t : ℝ), f (z, t) = ⟪lam, z⟫_ℝ - α * t := by
      intro z t
      have hdecomp_p : (z, t) = ContinuousLinearMap.inl ℝ _ ℝ z + t • (0, (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp_p, map_add, map_smul, smul_eq_mul]
      have hlam_z : f (ContinuousLinearMap.inl ℝ _ ℝ z) = ⟪lam, z⟫_ℝ := by
        change (f.comp (.inl ℝ _ ℝ)) z = _
        exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
      rw [hlam_z]
      dsimp [α]
      ring
    have hineq : ∀ u : X, ∀ q ∈ ProperCone.secondOrderCone E,
        ⟪v, u⟫_ℝ ≤ ⟪-μ, q - g xBar - A u⟫_ℝ := by
      intro u q hq
      have hmem : (q - g xBar - A u, ⟪v, u⟫_ℝ) ∈ E₀ := ⟨u, q, hq, rfl⟩
      have hf_ge : 0 ≤ f (q - g xBar - A u, ⟪v, u⟫_ℝ) := by simpa [hc0] using hfE _ hmem
      rw [hf_split] at hf_ge
      have hdiv := mul_nonneg (inv_nonneg.mpr hα_pos.le) hf_ge
      have heq_rhs : -μ = α⁻¹ • lam := by simp [μ]
      rw [heq_rhs, inner_smul_left]
      simp only [RCLike.conj_to_real]
      have hcalc : α⁻¹ * (⟪lam, q - g xBar - A u⟫_ℝ - α * ⟪v, u⟫_ℝ) =
          α⁻¹ * ⟪lam, q - g xBar - A u⟫_ℝ - ⟪v, u⟫_ℝ := by
        field_simp [hα_pos.ne']
      linarith
    have hv_eq : A.adjoint μ = v := by
      apply ext_inner_right ℝ
      intro u
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hpos_u := hineq u (g xBar) hgxBar
      have hneg_u := hineq (-u) (g xBar) hgxBar
      simp only [sub_self, zero_sub, map_neg, neg_neg, inner_neg_right, inner_neg_left]
        at hpos_u hneg_u
      linarith
    refine ⟨μ, ?_, hv_eq⟩
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
        (ProperCone.secondOrderCone E).convex hgxBar,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
        (ProperCone.secondOrderCone E).convex hgxBar]
    intro q hq
    have h0 := hineq 0 q hq
    rw [inner_zero_right, map_zero, sub_zero, inner_neg_left, neg_nonneg] at h0
    exact h0
  · rintro ⟨μ, hμ, rfl⟩ y hy
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
        (ProperCone.secondOrderCone E).convex hgxBar,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
        (ProperCone.secondOrderCone E).convex hgxBar] at hμ
    change ⟪A.adjoint μ, y - xBar⟫_ℝ ≤ 0
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hdiff : A (y - xBar) = g y - g xBar := by dsimp [g]; rw [map_sub]; abel
    rw [hdiff]
    exact hμ (g y) (mem_socFeasibleSet_iff.mp hy)

/-- Under `socMSCQ` for an affine SOCP constraint `g(x) = A x + b`, the Bouligand tangent cone
to the feasible set equals the linearized tangent cone $L_\Omega(\bar x)$. -/
theorem posTangentConeAt_socFeasibleSet_eq_of_socMSCQ
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hmscq : socMSCQ (fun x ↦ A x + b) xBar) :
    posTangentConeAt (socFeasibleSet fun x ↦ A x + b) xBar =
      socLinearizedCone (fun x ↦ A x + b) xBar := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  let Ω := socFeasibleSet g
  have hfg : fderiv ℝ g xBar = A := ((A.hasFDerivAt (x := xBar)).add_const b).fderiv
  rcases hmscq with ⟨hxBar, κ, hκ, r, hr, hbd⟩
  ext d
  rw [mem_socLinearizedCone_iff, hfg]
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
      ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
    refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨h, fun n ↦ A (w n), hh_pos, hh_lim, (A.continuous.tendsto d).comp hw_lim, fun n ↦ ?_⟩
    have hn : xBar + h n • w n ∈ Ω := hmem n
    rw [mem_socFeasibleSet_iff] at hn
    dsimp [g] at hn ⊢
    rw [map_add, map_smul] at hn
    rwa [SetLike.mem_coe, show A xBar + b + h n • A (w n) = A xBar + h n • A (w n) + b by abel]
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
      ⟨h, u, hh_pos, hh_lim, hu_lim, hmem⟩
    have hsmall : ∀ᶠ n in atTop, xBar + h n • d ∈ Metric.closedBall xBar r := by
      have hlim_d : Tendsto (fun n ↦ ‖h n • d‖) atTop (𝓝 0) := by
        have h0 := (hh_lim.smul_const d).norm
        simpa using h0
      filter_upwards [hlim_d.eventually (Iio_mem_nhds hr)] with n hn
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hn.le
    have hy_ex : ∀ n : ℕ, ∃ y : X, y ∈ Ω ∧
        dist (xBar + h n • d) y < Metric.infDist (xBar + h n • d) Ω + h n / ((n : ℝ) + 1) :=
      fun n ↦ (Metric.infDist_lt_iff ⟨xBar, hxBar⟩).mp (lt_add_of_pos_right _
        (div_pos (hh_pos n) (by positivity)))
    choose y hyΩ hy_dist using hy_ex
    let w : ℕ → X := fun n ↦ (h n)⁻¹ • (y n - xBar)
    refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨h, w, hh_pos, hh_lim, ?_, fun n ↦ ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu_lim (ε / (2 * κ)) (div_pos hε (by positivity))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hsmall
      obtain ⟨N₃, hN₃⟩ := exists_nat_one_div_lt hε2
      refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
      have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      have hdist_xn : Metric.infDist (xBar + h n • d) Ω ≤ κ * (h n * ‖A d - u n‖) := by
        refine (hbd _ (hN₂ n hn2)).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
        calc Metric.infDist (g (xBar + h n • d)) (ProperCone.secondOrderCone E : Set _)
            ≤ dist (g (xBar + h n • d)) (g xBar + h n • u n) :=
                Metric.infDist_le_dist_of_mem (hmem n)
          _ = ‖h n • (A d - u n)‖ := by
                rw [dist_eq_norm]
                congr 1
                dsimp [g]
                rw [map_add, map_smul]
                module
          _ = h n * ‖A d - u n‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hh_pos n).le]
      have hy_bd : dist (xBar + h n • d) (y n) <
          κ * (h n * ‖A d - u n‖) + h n / ((n : ℝ) + 1) :=
        (hy_dist n).trans_le (add_le_add hdist_xn le_rfl)
      have hwn : w n - d = (h n)⁻¹ • (y n - (xBar + h n • d)) := by
        dsimp [w]
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (hh_pos n).ne']
        abel
      rw [dist_eq_norm, hwn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos n).le),
        ← dist_eq_norm', dist_comm]
      have hlt_u : ‖A d - u n‖ < ε / (2 * κ) := by
        simpa [dist_eq_norm'] using hN₁ n hn1
      have hlt_n : (1 : ℝ) / ((n : ℝ) + 1) < ε / 2 := by
        refine lt_of_le_of_lt ?_ hN₃
        gcongr
      calc (h n)⁻¹ * dist (y n) (xBar + h n • d)
          = (h n)⁻¹ * dist (xBar + h n • d) (y n) := by rw [dist_comm]
        _ < (h n)⁻¹ * (κ * (h n * ‖A d - u n‖) + h n / ((n : ℝ) + 1)) :=
              mul_lt_mul_of_pos_left hy_bd (inv_pos.mpr (hh_pos n))
        _ = κ * ‖A d - u n‖ + 1 / ((n : ℝ) + 1) := by
              field_simp [(hh_pos n).ne']
        _ < κ * (ε / (2 * κ)) + ε / 2 :=
              add_lt_add (mul_lt_mul_of_pos_left hlt_u hκ) hlt_n
        _ = ε := by field_simp [hκ.ne']; ring
    · have heq : xBar + h n • w n = y n := by
        dsimp [w]
        rw [smul_inv_smul₀ (hh_pos n).ne', add_sub_cancel]
      rw [heq]
      exact hyΩ n

end RCQAndMSCQ

/-- In a finite-dimensional real inner product space, if a convex set `S` contains `x` and has
trivial limiting normal cone `{0}` at `x`, then `x ∈ interior S`. -/
theorem mem_interior_of_innerLimitingNormalCone_eq_singleton_zero
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} (hS : Convex ℝ S) {x : X} (hx : x ∈ S)
    (hN : VariationalAnalysis.innerLimitingNormalCone S x = {0}) :
    x ∈ interior S := by
  by_contra hx_not_int
  have hmem_N : ∀ v : X, (∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0) → v = 0 := fun v hv ↦ by
    have hvN : v ∈ VariationalAnalysis.innerLimitingNormalCone S x := by
      rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
        VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hS hx,
        VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hS hx]
      exact hv
    rw [hN, Set.mem_singleton_iff] at hvN
    exact hvN
  by_cases hint : (interior S).Nonempty
  · obtain ⟨f, hf_ne, hf_max⟩ := geometric_hahn_banach_of_nonempty_interior_point hS hx_not_int hint
    let v : X := (InnerProductSpace.toDual ℝ X).symm f
    have hv0 : v = 0 := hmem_N v fun y hy ↦ by
      change ⟪(InnerProductSpace.toDual ℝ X).symm f, y - x⟫_ℝ ≤ 0
      rw [InnerProductSpace.toDual_symm_apply, map_sub, sub_nonpos]
      exact hf_max y hy
    apply hf_ne
    simpa [v] using congrArg (InnerProductSpace.toDual ℝ X) hv0
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    have hne_top : affineSpan ℝ S ≠ ⊤ := by
      intro htop
      have hne := hS.interior_nonempty_iff_affineSpan_eq_top.mpr htop
      rw [hint] at hne
      exact hne.ne_empty rfl
    let W : Submodule ℝ X := vectorSpan ℝ S
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      apply hne_top
      exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
        ℝ X X ⟨x, hx⟩).mpr htop
    have hW_orth : Wᗮ ≠ ⊥ := by
      rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
      exact hW_ne_top
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth
    apply hv0
    exact hmem_N v fun y hy ↦ by
      have hyW : y - x ∈ W := vsub_mem_vectorSpan ℝ hy hx
      exact le_of_eq ((Submodule.mem_orthogonal' W v).mp hvW (y - x) hyW)

end Papers.arxiv_2604_00365
