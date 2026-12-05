module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.MetricPrivacy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2605_02319.MaximalLDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Polyhedral Cone Channel Constraints and Metric Differential Privacy

Formalization of Proposition 8 (`\label{prop:max_LDP_geo}`) and Remark 4
(`\label{rmk:general_const}`) from `arXiv:2605.02319v2`
(`2611_main_single.tex`), proved under standard Lean axioms:
- Proposition 8 (`\label{prop:max_LDP_geo}`): `prop_max_LDP_geo`.
- Remark 4 (general polyhedral cones): `coneChannels`, `salient_of_nonneg`,
  `exists_maxChannels_cone_blackwellDom`, `mem_maxChannels_cone_iff_isExtremalRayGen`,
  `nonnegAugMatrix`, `mem_comap_nonnegAugMatrix_iff`, `coneChannels_eq_coneChannels_nonnegAug`,
  `maxChannels_cone_nonnegAug`.
- Remark 4 (metric DP & witness): `IsMetricDPMatrix`, `FiniteChannel.IsMetricDP`,
  `isMetricDPMatrix_iff_isApproxMetricPrivate`,
  `FiniteChannel.isMetricDP_iff_isApproxMetricPrivate`,
  `metricDPChannels`, `metricDPCone`, `metricDPConstraintMatrix`,
  `isMetricDP_iff_rows_mem_metricDPCone`, `metricDPChannels_eq_coneChannels`,
  `metricDPCone_eq_ofMatrix`, `metricDPCone_nonneg`, `metricDPCone_ne_bot`,
  `exists_maxMetricDPChannels_blackwellDom`, `mem_maxMetricDPChannels_iff_isExtremalRayGen`,
  `exists_maxMetricDPChannels_nontrivial_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open scoped BigOperators Matrix

universe u

/-! ### 1. Proposition 8 (`prop_max_LDP_geo`) -/

/-- **Proposition 8** (`\label{prop:max_LDP_geo}`): combined geometric characterization of
$\max(\mathcal{Q}_{X, \varepsilon})$ via extremal ray generators of `ldpCone X ε` and Blackwell
dominance by maximal $\varepsilon$-LDP channels. -/
theorem prop_max_LDP_geo {X : Type u} [Finite X] [Nonempty X] {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ Q : FiniteChannel X,
      Q ∈ maxLDPChannels X ε ↔
        Q ∈ epsLDPChannels X ε ∧
          ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf (ldpCone X ε)) ∧
    (∀ Q ∈ epsLDPChannels X ε, ∃ Qtilde ∈ maxLDPChannels X ε, BlackwellDom Q Qtilde) :=
  ⟨fun Q ↦ by simpa [mem_epsLDPChannels_iff] using mem_maxLDPChannels_iff_isExtremalRayGen hε Q,
   fun _ hQ ↦ exists_maxLDPChannels_blackwellDom hε hQ⟩

/-! ### 2. General polyhedral cone channel constraints (Remark 4) -/

/-- Set of finite-output channels on $X$ whose rows all belong to a pointed cone $K$. -/
def coneChannels (X : Type u) (K : PointedCone ℝ (X → ℝ)) : Set (FiniteChannel X) :=
  {Q | ∀ y : Q.Out, Q.matrix y ∈ K}
theorem coneChannels_def (X : Type u) (K : PointedCone ℝ (X → ℝ)) :
    coneChannels X K = {Q | ∀ y : Q.Out, Q.matrix y ∈ K} := by rfl
@[simp, grind =] theorem mem_coneChannels_iff {X : Type u} {K : PointedCone ℝ (X → ℝ)}
    {Q : FiniteChannel X} : Q ∈ coneChannels X K ↔ ∀ y : Q.Out, Q.matrix y ∈ K := by rfl

/-- Any cone $K \subseteq \mathbb{R}_+^X$ of coordinatewise nonnegative vectors is salient. -/
theorem salient_of_nonneg {X : Type*} {K : PointedCone ℝ (X → ℝ)}
    (hnonneg : ∀ v ∈ K, ∀ x : X, 0 ≤ v x) :
    ((K : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient :=
  fun _ hv hne hnv ↦ hne <| funext fun x ↦
    le_antisymm (neg_nonneg.mp (hnonneg _ hnv x)) (hnonneg _ hv x)

private lemma mul_row_eq_sum_smul {Z Y X : Type*} [Fintype Y]
    (W : Matrix Z Y ℝ) (Q : Matrix Y X ℝ) (z : Z) : (W * Q) z = ∑ y : Y, W z y • Q y := by
  ext x; simp [Matrix.mul_apply, Finset.sum_apply]

private lemma exists_pos_smul_of_mem_ray {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v w : V} (hw_ne : w ≠ 0) (hw : w ∈ (ℝ ∙₊ v)) : ∃ r : ℝ, 0 < r ∧ w = r • v := by
  obtain ⟨r, hr_nn, hrv⟩ := PointedCone.mem_hull_singleton.mp hw
  exact ⟨r, lt_of_le_of_ne hr_nn fun hr0 ↦ hw_ne (by simp [← hrv, ← hr0]), hrv.symm⟩

private lemma exists_pos_weight_of_col_sum {Z Y : Type*} [Fintype Z] {W : Matrix Z Y ℝ}
    (hW : IsChannelMatrix W) (y : Y) : ∃ z : Z, 0 < W z y := by
  by_contra hall; push Not at hall
  have h0 : ∀ z : Z, W z y = 0 := fun z ↦ le_antisymm (hall z) (hW.nonneg z y)
  simpa [h0] using hW.col_sum y

private lemma row_ne_zero_of_pos_weight {Z Y X : Type*} [Fintype Z] [Fintype Y]
    {W : Matrix Z Y ℝ} {Q : Matrix Y X ℝ} (hW : IsChannelMatrix W) (hQ : ∀ y x, 0 ≤ Q y x)
    {z : Z} {y : Y} (hWzy : 0 < W z y) (hQy : Q y ≠ 0) : (W * Q) z ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, Q y x ≠ 0 := by
    by_contra hall; push Not at hall; exact hQy (funext hall)
  have hx₀_pos : 0 < Q y x₀ := lt_of_le_of_ne (hQ y x₀) hx₀.symm
  intro hz0
  have hval : (W * Q) z x₀ = 0 := congrFun hz0 x₀
  rw [Matrix.mul_apply] at hval
  have hle : W z y * Q y x₀ ≤ ∑ y' : Y, W z y' * Q y' x₀ :=
    Finset.single_le_sum (fun y' _ ↦ mul_nonneg (hW.nonneg z y') (hQ y' x₀)) (Finset.mem_univ y)
  linarith [mul_pos hWzy hx₀_pos]

private lemma mem_maxChannels_cone_of_rows_isExtremalRayGen {Y_T : Type*} [Finite Y_T]
    {X : Type u} [Fintype X] [Nonempty X] {T : Matrix Y_T X ℝ}
    (hnonneg : ∀ v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)),
      ∀ x : X, 0 ≤ v x)
    (hne_bot : PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)) ≠ ⊥)
    {Q : FiniteChannel X}
    (hQ_cone : Q ∈ coneChannels X
      (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))))
    (hQ_ext : ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf
      (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) :
    Q ∈ maxChannels
      (coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) := by
  classical
  let K : PointedCone ℝ (X → ℝ) :=
    PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))
  have hsal := salient_of_nonneg hnonneg
  have hfin : {R : PointedCone ℝ (X → ℝ) |
      ∃ v : X → ℝ, v ≠ 0 ∧ R = (ℝ ∙₊ v) ∧ (ℝ ∙₊ v).IsFaceOf K}.Finite :=
    (polyhedralCone_caratheodory hsal).1
  let J : Type u :=
    {R : PointedCone ℝ (X → ℝ) // ∃ v : X → ℝ, v ≠ 0 ∧ R = (ℝ ∙₊ v) ∧ (ℝ ∙₊ v).IsFaceOf K}
  let _ : Fintype J := hfin.fintype
  obtain ⟨v₀, hv₀_ne, hv₀_face⟩ := exists_extremalRayGen_of_comap_ne_bot hsal hne_bot
  let j₀ : J := ⟨ℝ ∙₊ v₀, v₀, hv₀_ne, rfl, hv₀_face⟩
  let v : J → X → ℝ := fun j ↦ j.2.choose
  have hv_ray : ∀ j : J, j.1 = (ℝ ∙₊ v j) := fun j ↦ j.2.choose_spec.2.1
  let gatherRow : ∀ (B : FiniteChannel X), J → X → ℝ := fun B j x ↦
    ∑ y ∈ Finset.univ.filter (fun y : B.Out ↦ B.matrix y ≠ 0 ∧ (ℝ ∙₊ B.matrix y) = j.1),
      B.matrix y x
  have hex_decomp : ∀ (B : FiniteChannel X),
      (∀ y : B.Out, B.matrix y ≠ 0 → (ℝ ∙₊ B.matrix y).IsFaceOf K) →
      ∃ (idx : B.Out → J) (α : B.Out → ℝ),
        (∀ y, 0 ≤ α y) ∧ (∀ y, B.matrix y = α y • v (idx y)) ∧
        ∀ j : J, (∑ y : B.Out, (idx ⁻¹' {j}).indicator α y) • v j = gatherRow B j := by
    intro B hB_ext
    let idx : B.Out → J := fun y ↦
      if hy : B.matrix y ≠ 0 then ⟨ℝ ∙₊ B.matrix y, B.matrix y, hy, rfl, hB_ext y hy⟩ else j₀
    have hidx_pos : ∀ (y : B.Out) (hy : B.matrix y ≠ 0),
        idx y = ⟨ℝ ∙₊ B.matrix y, B.matrix y, hy, rfl, hB_ext y hy⟩ := fun y hy ↦ by
      dsimp only [idx]; split_ifs; rfl
    have hmem : ∀ y : B.Out, B.matrix y ∈ (ℝ ∙₊ v (idx y)) := fun y ↦ by
      rw [← hv_ray (idx y)]
      by_cases hy : B.matrix y = 0
      · rw [hy]; exact (idx y).1.zero_mem
      · rw [hidx_pos y hy]; exact PointedCone.subset_hull (Set.mem_singleton _)
    choose α hα_nn hα_eq using fun y ↦ PointedCone.mem_hull_singleton.mp (hmem y)
    let α' : B.Out → ℝ := fun y ↦ if B.matrix y = 0 then 0 else α y
    have hα'_nn : ∀ y, 0 ≤ α' y := fun y ↦ by
      dsimp [α']; split_ifs <;> [exact le_rfl; exact hα_nn y]
    have hα'_row : ∀ y, B.matrix y = α' y • v (idx y) := fun y ↦ by
      dsimp [α']; split_ifs with h0
      · simp [h0]
      · exact (hα_eq y).symm
    refine ⟨idx, α', hα'_nn, hα'_row, fun j ↦ ?_⟩
    ext x
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, ite_mul, zero_mul, gatherRow, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : B.matrix y = 0
    · dsimp only [α']; simp [hy0]
    · have hrow := congrFun (hα'_row y) x
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      have hiff : (B.matrix y ≠ 0 ∧ (ℝ ∙₊ B.matrix y) = j.1) ↔ idx y = j := by
        rw [hidx_pos y hy0, Subtype.ext_iff]; simp [hy0]
      simp only [hiff]; split_ifs with hj <;> [exact (hj ▸ hrow).symm; rfl]
  obtain ⟨idxQ, αQ, hαQ_nn, hQ_row, hQ_gather⟩ := hex_decomp Q hQ_ext
  let M_P : Matrix J X ℝ := Matrix.of fun j x ↦ gatherRow Q j x
  have hM_P : IsChannelMatrix M_P := isChannelMatrix_iff.mpr
    ⟨fun j x ↦ Finset.sum_nonneg fun y _ ↦ Q.nonneg y x, fun x ↦ by
      have hpart : ∑ j : J, M_P j x =
          ∑ j : J, ∑ y ∈ Finset.univ.filter (fun y ↦ idxQ y = j), Q.matrix y x :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [M_P]; rw [← congrFun (hQ_gather j) x]
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
            ← Finset.sum_filter, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y hy ↦ by
            simpa [(Finset.mem_filter.mp hy).2] using (congrFun (hQ_row y) x).symm
      rw [hpart, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]; exact Q.col_sum x⟩
  let P : FiniteChannel X := FiniteChannel.ofMatrix M_P hM_P
  have hQP : BlackwellEquiv Q P :=
    blackwellEquiv_of_rowGather Q P v idxQ αQ hαQ_nn hQ_row fun j ↦ (hQ_gather j).symm
  rw [mem_maxChannels_iff, isMaximalIn_iff]
  refine ⟨hQ_cone, fun B hB hQB ↦ ?_⟩
  obtain ⟨W, hW, hW_eq⟩ := blackwellDom_iff.mp hQB
  have hW_ray : ∀ (y : Q.Out) (yt : B.Out), 0 < W y yt → B.matrix yt ≠ 0 →
      Q.matrix y ≠ 0 ∧ (ℝ ∙₊ B.matrix yt).IsFaceOf K ∧ (ℝ ∙₊ B.matrix yt) = (ℝ ∙₊ Q.matrix y) := by
    intro y yt hWpos hByt
    have hQy_ne : Q.matrix y ≠ 0 := hW_eq ▸ row_ne_zero_of_pos_weight hW B.nonneg hWpos hByt
    have hQy_ext := hQ_ext y hQy_ne
    have hByt_mem : B.matrix yt ∈ (ℝ ∙₊ Q.matrix y) :=
      hQy_ext.mem_of_sum_smul_mem (mem_coneChannels_iff.mp hB) (fun yt' ↦ hW.nonneg y yt')
        (by rw [← mul_row_eq_sum_smul W B.matrix y, ← hW_eq]
            exact PointedCone.subset_hull (Set.mem_singleton _)) yt hWpos
    obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_smul_of_mem_ray hByt hByt_mem
    exact ⟨hQy_ne, ((hr_eq ▸ (extremalRayGen_smul_iff hr_pos).mpr ⟨hQy_ne, hQy_ext⟩)).2,
      hr_eq ▸ ray_smul_eq_ray hr_pos _⟩
  have hgather_eq : ∀ j : J, gatherRow B j = gatherRow Q j := fun j ↦ by
    ext x; dsimp only [gatherRow]
    conv_rhs => enter [2, y]; rw [hW_eq, Matrix.mul_apply]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun yt _ ↦ ?_
    split_ifs with hcond
    · rw [Finset.sum_subset (Finset.filter_subset _ _) (fun y _ hy_not ↦ by
          by_contra hW_ne
          obtain ⟨hQy_ne, _, hray_eq⟩ :=
            hW_ray y yt (lt_of_le_of_ne (hW.nonneg y yt) (Ne.symm hW_ne)) hcond.1
          exact hy_not
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hQy_ne, hray_eq.symm.trans hcond.2⟩)),
        hW.col_sum yt, one_mul]
    · by_cases hByt0 : B.matrix yt = 0
      · rw [congrFun hByt0 x, Pi.zero_apply, mul_zero]
      · rw [Finset.sum_eq_zero (fun y hy ↦ by
          by_contra hW_ne
          exact hcond ⟨hByt0,
            (hW_ray y yt (lt_of_le_of_ne (hW.nonneg y yt) (Ne.symm hW_ne)) hByt0).2.2.trans
              (Finset.mem_filter.mp hy).2.2⟩), zero_mul]
  obtain ⟨idxB, αB, hαB_nn, hB_row, hB_gather⟩ := hex_decomp B
    (fun yt hByt ↦ let ⟨y, hy⟩ := exists_pos_weight_of_col_sum hW yt; (hW_ray y yt hy hByt).2.1)
  exact (blackwellEquiv_iff.mp ((blackwellEquiv_of_rowGather B P v idxB αB hαB_nn hB_row
    fun j ↦ ((hB_gather j).trans (hgather_eq j)).symm).trans hQP.symm)).1

private lemma exists_extremalRow_cone_blackwellDom {Y_T : Type*} [Finite Y_T] {X : Type u}
    [Fintype X] {T : Matrix Y_T X ℝ}
    (hnonneg : ∀ v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)),
      ∀ x : X, 0 ≤ v x)
    {Q : FiniteChannel X}
    (hQ : Q ∈ coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) :
    ∃ Qtilde : FiniteChannel X,
      Qtilde ∈ coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))) ∧
        (∀ z : Qtilde.Out, Qtilde.matrix z ≠ 0 → (ℝ ∙₊ Qtilde.matrix z).IsFaceOf
          (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) ∧
        BlackwellDom Q Qtilde := by
  classical
  let K : PointedCone ℝ (X → ℝ) :=
    PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))
  obtain ⟨s, hs_ext, hs_hull⟩ := (polyhedralCone_caratheodory (salient_of_nonneg hnonneg)).2
  have hs_mem : ∀ v ∈ s, v ∈ K := fun v hv ↦
    (hs_ext v hv).2.le (PointedCone.subset_hull (Set.mem_singleton v))
  have hdecomp : ∀ y : Q.Out, ∃ c : (X → ℝ) → ℝ, (∀ v, 0 ≤ c v) ∧
      Q.matrix y = ∑ v ∈ s, c v • v := fun y ↦ by
    obtain ⟨f, hsupp, hf_nn, hf_sum⟩ :=
      PointedCone.mem_hull_set.mp (hs_hull ▸ mem_coneChannels_iff.mp hQ y)
    refine ⟨f, hf_nn, hf_sum ▸ Finset.sum_subset (Finset.coe_subset.mp hsupp) fun v _ hv ↦ ?_⟩
    change f v • v = 0; rw [Finsupp.notMem_support_iff.mp hv, zero_smul]
  choose c hc_nn hc_eq using hdecomp
  let Qtilde : FiniteChannel X :=
    { Out := Q.Out × s
      matrix := Matrix.of fun p x ↦ c p.1 p.2.1 * p.2.1 x
      nonneg := fun p x ↦ mul_nonneg (hc_nn p.1 p.2.1) (hnonneg p.2.1 (hs_mem p.2.1 p.2.2) x)
      col_sum := fun x ↦ by
        simp only [Matrix.of_apply, Fintype.sum_prod_type, Finset.univ_eq_attach]
        simp_rw [fun y : Q.Out ↦ show ∑ v ∈ s.attach, c y v.1 * v.1 x = Q.matrix y x by
          rw [Finset.sum_attach s (fun v ↦ c y v * v x)]
          simpa [Finset.sum_apply] using (congrFun (hc_eq y) x).symm]
        exact Q.col_sum x }
  refine ⟨Qtilde, mem_coneChannels_iff.mpr fun p ↦
      K.smul_mem (hc_nn p.1 p.2.1) (hs_mem p.2.1 p.2.2), fun p hp_ne ↦ ?_, ?_⟩
  · change (ℝ ∙₊ (c p.1 p.2.1 • p.2.1)).IsFaceOf K
    have hc_pos : 0 < c p.1 p.2.1 := lt_of_le_of_ne (hc_nn p.1 p.2.1) fun hc0 ↦
      hp_ne (by ext x; simp [Qtilde, ← hc0])
    exact ((extremalRayGen_smul_iff hc_pos).mpr (hs_ext p.2.1 p.2.2)).2
  · refine blackwellDom_iff.mpr ⟨Matrix.of fun y' p ↦ if p.1 = y' then 1 else 0,
      isChannelMatrix_iff.mpr
        ⟨fun _ _ ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun _ ↦ by simp⟩, ?_⟩
    ext y' x; rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_eq_single y' fun y hy ↦ by simp [hy]]
    dsimp [Qtilde]; simp only [↓reduceIte, one_mul]
    rw [Finset.sum_attach s (fun v ↦ c y' v * v x)]
    simpa [Finset.sum_apply] using congrFun (hc_eq y') x

/-- **Remark 4 (dominance for polyhedral cone channels)**: for any pointed nontrivial polyhedral
cone $K \subseteq \mathbb{R}_+^X$, every channel $Q \in \mathrm{coneChannels}(X, K)$ is
Blackwell-dominated by a maximal channel $\tilde{Q} \in \max(\mathrm{coneChannels}(X, K))$. -/
theorem exists_maxChannels_cone_blackwellDom {Y_T : Type*} [Finite Y_T] {X : Type u}
    [Fintype X] [Nonempty X] {T : Matrix Y_T X ℝ}
    (hnonneg : ∀ v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)),
      ∀ x : X, 0 ≤ v x)
    (hne_bot : PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)) ≠ ⊥)
    {Q : FiniteChannel X}
    (hQ : Q ∈ coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) :
    ∃ Qtilde ∈ maxChannels
        (coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))),
      BlackwellDom Q Qtilde := by
  obtain ⟨Qtilde, hQt_mem, hQt_ext, hdom⟩ := exists_extremalRow_cone_blackwellDom hnonneg hQ
  exact ⟨Qtilde, mem_maxChannels_cone_of_rows_isExtremalRayGen hnonneg hne_bot hQt_mem hQt_ext,
    hdom⟩

/-- **Remark 4 (geometric characterization for polyhedral cone channels)**: for a pointed nontrivial
polyhedral cone $K \subseteq \mathbb{R}_+^X$, $Q \in \max(\mathrm{coneChannels}(X, K))$ iff
every row of $Q$ lies in $K$ and every nonzero row of $Q$ generates an extreme ray of $K$. -/
theorem mem_maxChannels_cone_iff_isExtremalRayGen {Y_T : Type*} [Finite Y_T] {X : Type u}
    [Fintype X] [Nonempty X] {T : Matrix Y_T X ℝ}
    (hnonneg : ∀ v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)),
      ∀ x : X, 0 ≤ v x)
    (hne_bot : PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)) ≠ ⊥)
    (Q : FiniteChannel X) :
    Q ∈ maxChannels
        (coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) ↔
      Q ∈ coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))) ∧
        ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf
          (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))) := by
  refine ⟨fun hmax ↦ ?_, fun ⟨hmem, hext⟩ ↦
    mem_maxChannels_cone_of_rows_isExtremalRayGen hnonneg hne_bot hmem hext⟩
  obtain ⟨hQ_mem, hQ_max⟩ := isMaximalIn_iff.mp (mem_maxChannels_iff.mp hmax)
  refine ⟨hQ_mem, fun y hy_ne ↦ ?_⟩
  obtain ⟨Qtilde, hQt_mem, hQt_ext, hdom⟩ := exists_extremalRow_cone_blackwellDom hnonneg hQ_mem
  obtain ⟨W, hW, hW_eq⟩ := blackwellDom_iff.mp (hQ_max Qtilde hQt_mem hdom)
  obtain ⟨z, hWzy⟩ := exists_pos_weight_of_col_sum hW y
  have hQt_z_ne : Qtilde.matrix z ≠ 0 := hW_eq ▸ row_ne_zero_of_pos_weight hW Q.nonneg hWzy hy_ne
  have hQt_z_ext := hQt_ext z hQt_z_ne
  have hsum_mem : ∑ y' : Q.Out, W z y' • Q.matrix y' ∈ (ℝ ∙₊ Qtilde.matrix z) := by
    rw [← mul_row_eq_sum_smul W Q.matrix z, ← hW_eq]
    exact PointedCone.subset_hull (Set.mem_singleton _)
  have hy_mem : Q.matrix y ∈ (ℝ ∙₊ Qtilde.matrix z) :=
    hQt_z_ext.mem_of_sum_smul_mem (mem_coneChannels_iff.mp hQ_mem)
      (fun y' ↦ hW.nonneg z y') hsum_mem y hWzy
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_smul_of_mem_ray hy_ne hy_mem
  exact ((hr_eq ▸ (extremalRayGen_smul_iff hr_pos).mpr ⟨hQt_z_ne, hQt_z_ext⟩)).2

/-- Augment a constraint matrix $T \in \mathbb{R}^{Y_T \times X}$ with $I_{X \times X}$, cutting
out $K \cap \mathbb{R}_+^X$. -/
noncomputable def nonnegAugMatrix {Y_T X : Type*} (T : Matrix Y_T X ℝ) : Matrix (Y_T ⊕ X) X ℝ :=
  let _ := Classical.decEq X
  Matrix.of fun idx x ↦ match idx with | Sum.inl y => T y x | Sum.inr z => if z = x then 1 else 0
theorem nonnegAugMatrix_def {Y_T X : Type*} (T : Matrix Y_T X ℝ) :
    nonnegAugMatrix T = let _ := Classical.decEq X
      Matrix.of fun idx x ↦
        match idx with | Sum.inl y => T y x | Sum.inr z => if z = x then 1 else 0 := by rfl
@[simp, grind =] theorem nonnegAugMatrix_apply_inl {Y_T X : Type*} (T : Matrix Y_T X ℝ)
    (y : Y_T) (x : X) : nonnegAugMatrix T (Sum.inl y) x = T y x := by rfl
@[simp] theorem nonnegAugMatrix_apply_inr {Y_T X : Type*} [DecidableEq X] (T : Matrix Y_T X ℝ)
    (z x : X) : nonnegAugMatrix T (Sum.inr z) x = if z = x then 1 else 0 := by
  dsimp only [nonnegAugMatrix, Matrix.of_apply]; split_ifs <;> simp [*]

private lemma nonnegAugMatrix_mulVec_inr {Y_T X : Type*} [Fintype X] (T : Matrix Y_T X ℝ)
    (v : X → ℝ) (z : X) : (nonnegAugMatrix T *ᵥ v) (Sum.inr z) = v z := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single z (fun x hxz ↦ by simp [hxz.symm])]; simp

/-- Membership in $K_+ = \mathcal{K}(T \oplus I)$ is equivalent to membership in
$K = \mathcal{K}(T)$ together with coordinatewise nonnegativity. -/
theorem mem_comap_nonnegAugMatrix_iff {Y_T X : Type*} [Fintype X] (T : Matrix Y_T X ℝ)
    (v : X → ℝ) :
    v ∈ PointedCone.comap (nonnegAugMatrix T).mulVecLin (PointedCone.positive ℝ ((Y_T ⊕ X) → ℝ)) ↔
      v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)) ∧ ∀ x : X, 0 ≤ v x := by
  rw [mem_comap_positive_iff, mem_comap_positive_iff, Sum.forall]
  simp_rw [show ∀ y, (nonnegAugMatrix T *ᵥ v) (Sum.inl y) = (T *ᵥ v) y from fun _ ↦ rfl,
    nonnegAugMatrix_mulVec_inr]

/-- Channel constraint equality $\mathrm{coneChannels}(X, K) = \mathrm{coneChannels}(X, K_+)$
for any polyhedral cone $K = \mathcal{K}(T)$. -/
theorem coneChannels_eq_coneChannels_nonnegAug {Y_T : Type*} {X : Type u} [Fintype X]
    (T : Matrix Y_T X ℝ) :
    coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))) =
      coneChannels X (PointedCone.comap (nonnegAugMatrix T).mulVecLin
        (PointedCone.positive ℝ ((Y_T ⊕ X) → ℝ))) := by
  ext Q; simp only [mem_coneChannels_iff, mem_comap_nonnegAugMatrix_iff]
  exact ⟨fun h y ↦ ⟨h y, Q.nonneg y⟩, fun h y ↦ (h y).1⟩

/-- **Remark 4 (nonnegativity-cone intersection)**: for any polyhedral cone $K = \mathcal{K}(T)$
with $K_+ = K \cap \mathbb{R}_+^X \ne \perp$, Proposition 8 and dominance hold for
`coneChannels X K` using extreme rays of $K_+$. -/
theorem maxChannels_cone_nonnegAug {Y_T : Type*} [Finite Y_T] {X : Type u} [Fintype X] [Nonempty X]
    {T : Matrix Y_T X ℝ} (hne_bot : PointedCone.comap (nonnegAugMatrix T).mulVecLin
      (PointedCone.positive ℝ ((Y_T ⊕ X) → ℝ)) ≠ ⊥) :
    (∀ Q : FiniteChannel X,
      Q ∈ maxChannels
          (coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))) ↔
        Q ∈ coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))) ∧
          ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf
            (PointedCone.comap (nonnegAugMatrix T).mulVecLin
              (PointedCone.positive ℝ ((Y_T ⊕ X) → ℝ)))) ∧
    (∀ Q ∈ coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ))),
      ∃ Qtilde ∈ maxChannels
          (coneChannels X (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y_T → ℝ)))),
        BlackwellDom Q Qtilde) := by
  have hnonneg : ∀ v ∈ PointedCone.comap (nonnegAugMatrix T).mulVecLin
      (PointedCone.positive ℝ ((Y_T ⊕ X) → ℝ)), ∀ x : X, 0 ≤ v x :=
    fun v hv ↦ (mem_comap_nonnegAugMatrix_iff T v).mp hv |>.2
  rw [coneChannels_eq_coneChannels_nonnegAug T]
  exact ⟨mem_maxChannels_cone_iff_isExtremalRayGen hnonneg hne_bot,
    fun _ hQ ↦ exists_maxChannels_cone_blackwellDom hnonneg hne_bot hQ⟩

/-! ### 3. Metric differential privacy (Remark 4 footnote) -/

/-- A matrix $Q \in \mathbb{R}^{Y \times X}$ satisfies metric DP if it is a channel matrix and
$e^{d(x, x')} Q_{y, x} - Q_{y, x'} \ge 0$ for all $x, x' \in X$ and $y \in Y$. -/
def IsMetricDPMatrix {Y X : Type*} [Fintype Y] [PseudoMetricSpace X] (Q : Matrix Y X ℝ) : Prop :=
  IsChannelMatrix Q ∧ ∀ x x' : X, ∀ y : Y, 0 ≤ Real.exp (dist x x') * Q y x - Q y x'
theorem isMetricDPMatrix_def {Y X : Type*} [Fintype Y] [PseudoMetricSpace X] (Q : Matrix Y X ℝ) :
    IsMetricDPMatrix Q = (IsChannelMatrix Q ∧
      ∀ x x' : X, ∀ y : Y, 0 ≤ Real.exp (dist x x') * Q y x - Q y x') := by rfl
@[simp, grind =] theorem isMetricDPMatrix_iff {Y X : Type*} [Fintype Y] [PseudoMetricSpace X]
    {Q : Matrix Y X ℝ} : IsMetricDPMatrix Q ↔ IsChannelMatrix Q ∧
      ∀ x x' : X, ∀ y : Y, 0 ≤ Real.exp (dist x x') * Q y x - Q y x' := by rfl

/-- Equivalence between `IsMetricDPMatrix` and `InformationTheory.IsApproxMetricPrivate`
(with privacy slope `α = 1`, additive slack `β = 0`, and metric `dist`) for the discrete Markov
kernel measure associated with `Q`. -/
theorem isMetricDPMatrix_iff_isApproxMetricPrivate {Y X : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [PseudoMetricSpace X]
    {Q : Matrix Y X ℝ} :
    IsMetricDPMatrix Q ↔
      ∃ hQ : IsChannelMatrix Q,
        InformationTheory.IsApproxMetricPrivate dist
          hQ.isDiscreteMarkovKernel.toMeasure 1 0 := by
  rw [isMetricDPMatrix_iff]
  refine ⟨fun ⟨hQ, hdp⟩ ↦ ⟨hQ, ?_⟩, fun ⟨hQ, hmp⟩ ↦ ⟨hQ, ?_⟩⟩
  · have hprob : ∀ x : X,
        MeasureTheory.IsProbabilityMeasure (hQ.isDiscreteMarkovKernel.toMeasure x) :=
      fun x ↦ by
        rw [hQ.isDiscreteMarkovKernel.toMeasure_apply]
        infer_instance
    rw [InformationTheory.isApproxMetricPrivate_iff]
    intro x x'
    rw [one_mul, InformationTheory.isApproxIndistinguishable_iff_forall]
    intro E _
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero,
      hQ.isDiscreteMarkovKernel.measureReal_toMeasure_eq_sum x E,
      hQ.isDiscreteMarkovKernel.measureReal_toMeasure_eq_sum x' E]
    refine ⟨?_, ?_⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ E
      · simp only [Set.indicator_of_mem hy]
        have hle := sub_nonneg.mp (hdp x' x y)
        rwa [dist_comm] at hle
      · simp [Set.indicator_of_notMem hy]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ E
      · simp only [Set.indicator_of_mem hy]
        exact sub_nonneg.mp (hdp x x' y)
      · simp [Set.indicator_of_notMem hy]
  · intro x x' y
    have hprob : ∀ z : X,
        MeasureTheory.IsProbabilityMeasure (hQ.isDiscreteMarkovKernel.toMeasure z) :=
      fun z ↦ by
        rw [hQ.isDiscreteMarkovKernel.toMeasure_apply]
        infer_instance
    rw [InformationTheory.isApproxMetricPrivate_iff] at hmp
    have hxy := hmp x x'
    rw [one_mul, InformationTheory.isApproxIndistinguishable_iff_forall] at hxy
    have hsing := (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mp
      (hxy {y} (MeasurableSet.singleton y))
    rw [add_zero, add_zero, hQ.isDiscreteMarkovKernel.measureReal_toMeasure_singleton x y,
      hQ.isDiscreteMarkovKernel.measureReal_toMeasure_singleton x' y] at hsing
    exact sub_nonneg.mpr hsing.2

/-- A finite-output channel $Q$ satisfies metric DP if $e^{d(x, x')} Q_{y, x} - Q_{y, x'} \ge 0$
for all $x, x' \in X$ and $y \in Q.\mathrm{Out}$. -/
def FiniteChannel.IsMetricDP {X : Type u} [PseudoMetricSpace X] (Q : FiniteChannel X) : Prop :=
  ∀ x x' : X, ∀ y : Q.Out, 0 ≤ Real.exp (dist x x') * Q.matrix y x - Q.matrix y x'
theorem FiniteChannel.isMetricDP_def {X : Type u} [PseudoMetricSpace X] (Q : FiniteChannel X) :
    Q.IsMetricDP =
      (∀ x x' : X, ∀ y : Q.Out, 0 ≤ Real.exp (dist x x') * Q.matrix y x - Q.matrix y x') := by rfl
@[simp, grind =] theorem FiniteChannel.isMetricDP_iff {X : Type u} [PseudoMetricSpace X]
    {Q : FiniteChannel X} : Q.IsMetricDP ↔
      ∀ x x' : X, ∀ y : Q.Out, 0 ≤ Real.exp (dist x x') * Q.matrix y x - Q.matrix y x' := by rfl

/-- Equivalence between `Q.IsMetricDP` and `InformationTheory.IsApproxMetricPrivate dist · 1 0`
for the discrete Markov kernel measure associated with `Q.matrix`. -/
theorem FiniteChannel.isMetricDP_iff_isApproxMetricPrivate {X : Type u} [PseudoMetricSpace X]
    (Q : FiniteChannel X) [MeasurableSpace Q.Out] [MeasurableSingletonClass Q.Out] :
    Q.IsMetricDP ↔
      InformationTheory.IsApproxMetricPrivate dist
        Q.isChannelMatrix.isDiscreteMarkovKernel.toMeasure 1 0 := by
  have hm : Q.IsMetricDP ↔ IsMetricDPMatrix Q.matrix := by
    rw [isMetricDPMatrix_iff, ← FiniteChannel.isMetricDP_iff]
    exact ⟨fun h ↦ ⟨Q.isChannelMatrix, h⟩, fun h ↦ h.2⟩
  rw [hm, isMetricDPMatrix_iff_isApproxMetricPrivate]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Q.isChannelMatrix, h⟩⟩

/-- Set of all metric differentially private finite-output channels on $X$. -/
def metricDPChannels (X : Type u) [PseudoMetricSpace X] : Set (FiniteChannel X) :=
  {Q | Q.IsMetricDP}
theorem metricDPChannels_def (X : Type u) [PseudoMetricSpace X] :
    metricDPChannels X = {Q | Q.IsMetricDP} := by rfl
@[simp, grind =] theorem mem_metricDPChannels_iff {X : Type u} [PseudoMetricSpace X]
    {Q : FiniteChannel X} : Q ∈ metricDPChannels X ↔ Q.IsMetricDP := by rfl

/-- Metric-DP likelihood cone $\mathcal{K}_{X, d} =
\{v \in \mathbb{R}_+^X \mid \forall x, x' \in X,\; e^{d(x, x')} v_x - v_{x'} \ge 0\}$. -/
def metricDPCone (X : Type u) [PseudoMetricSpace X] : PointedCone ℝ (X → ℝ) where
  carrier := {v : X → ℝ | (∀ x, 0 ≤ v x) ∧ ∀ x x' : X, 0 ≤ Real.exp (dist x x') * v x - v x'}
  zero_mem' := ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩
  add_mem' {u w} hu hw := ⟨fun x ↦ add_nonneg (hu.1 x) (hw.1 x),
    fun x x' ↦ by simp only [Pi.add_apply]; linarith [hu.2 x x', hw.2 x x']⟩
  smul_mem' c v hv := ⟨fun x ↦ mul_nonneg c.2 (hv.1 x), fun x x' ↦ by
    change 0 ≤ Real.exp (dist x x') * (c.1 * v x) - c.1 * v x'
    have hEq : Real.exp (dist x x') * (c.1 * v x) - c.1 * v x' =
        c.1 * (Real.exp (dist x x') * v x - v x') := by ring
    exact hEq ▸ mul_nonneg c.2 (hv.2 x x')⟩
theorem metricDPCone_def (X : Type u) [PseudoMetricSpace X] :
    (metricDPCone X : Set (X → ℝ)) =
      {v : X → ℝ | (∀ x, 0 ≤ v x) ∧ ∀ x x' : X, 0 ≤ Real.exp (dist x x') * v x - v x'} := by rfl
@[simp, grind =] theorem mem_metricDPCone_iff {X : Type u} [PseudoMetricSpace X] {v : X → ℝ} :
    v ∈ metricDPCone X ↔
      (∀ x, 0 ≤ v x) ∧ ∀ x x' : X, 0 ≤ Real.exp (dist x x') * v x - v x' := by rfl

/-- Constraint matrix cutting out the metric-DP cone `metricDPCone X`. -/
noncomputable def metricDPConstraintMatrix (X : Type u) [PseudoMetricSpace X] :
    Matrix (ldpConstraintIdx X ⊕ X) X ℝ :=
  let _ := Classical.decEq X
  Matrix.of fun idx x ↦ match idx with
    | Sum.inl p =>
      if x = p.1.1 then Real.exp (dist p.1.1 p.1.2) else if x = p.1.2 then -1 else 0
    | Sum.inr z => if z = x then 1 else 0
theorem metricDPConstraintMatrix_def (X : Type u) [PseudoMetricSpace X] :
    metricDPConstraintMatrix X = let _ := Classical.decEq X
      Matrix.of fun idx x ↦ match idx with
        | Sum.inl p =>
          if x = p.1.1 then Real.exp (dist p.1.1 p.1.2) else if x = p.1.2 then -1 else 0
        | Sum.inr z => if z = x then 1 else 0 := by rfl
@[simp] theorem metricDPConstraintMatrix_apply_inl (X : Type u) [PseudoMetricSpace X]
    [DecidableEq X] (p : ldpConstraintIdx X) (x : X) :
    metricDPConstraintMatrix X (Sum.inl p) x =
      if x = p.1.1 then Real.exp (dist p.1.1 p.1.2) else if x = p.1.2 then -1 else 0 := by
  dsimp only [metricDPConstraintMatrix, Matrix.of_apply]; split_ifs <;> simp [*]
@[simp] theorem metricDPConstraintMatrix_apply_inr (X : Type u) [PseudoMetricSpace X]
    [DecidableEq X] (z x : X) :
    metricDPConstraintMatrix X (Sum.inr z) x = if z = x then 1 else 0 := by
  dsimp only [metricDPConstraintMatrix, Matrix.of_apply]; split_ifs <;> simp [*]

private lemma metricDPConstraintMatrix_mulVec_inl {X : Type u} [Fintype X] [PseudoMetricSpace X]
    (v : X → ℝ) (p : ldpConstraintIdx X) :
    (metricDPConstraintMatrix X *ᵥ v) (Sum.inl p) =
      Real.exp (dist p.1.1 p.1.2) * v p.1.1 - v p.1.2 := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩)]
  have hrest : ∑ x ∈ ((Finset.univ : Finset X).erase p.1.1).erase p.1.2,
      metricDPConstraintMatrix X (Sum.inl p) x * v x = 0 := Finset.sum_eq_zero fun x hx ↦ by
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  rw [hrest, add_zero]; simp [p.2.symm]; ring

private lemma metricDPConstraintMatrix_mulVec_inr {X : Type u} [Fintype X] [PseudoMetricSpace X]
    (v : X → ℝ) (z : X) : (metricDPConstraintMatrix X *ᵥ v) (Sum.inr z) = v z := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single z (fun x hxz ↦ by simp [hxz.symm])]; simp

/-- A finite-output channel $Q$ satisfies metric DP iff every row lies in `metricDPCone X`. -/
theorem isMetricDP_iff_rows_mem_metricDPCone {X : Type u} [PseudoMetricSpace X]
    (Q : FiniteChannel X) : Q.IsMetricDP ↔ ∀ y : Q.Out, Q.matrix y ∈ metricDPCone X := by
  simp only [FiniteChannel.isMetricDP_iff, mem_metricDPCone_iff]
  exact ⟨fun h y ↦ ⟨fun x ↦ Q.nonneg y x, fun x x' ↦ h x x' y⟩, fun h x x' y ↦ (h y).2 x x'⟩

/-- `metricDPChannels X` coincides with `coneChannels X (metricDPCone X)`. -/
theorem metricDPChannels_eq_coneChannels {X : Type u} [PseudoMetricSpace X] :
    metricDPChannels X = coneChannels X (metricDPCone X) := by
  ext Q; rw [mem_metricDPChannels_iff, mem_coneChannels_iff, isMetricDP_iff_rows_mem_metricDPCone]

/-- On a finite pseudometric space $X$, `metricDPCone X` is cut out by
`metricDPConstraintMatrix X`. -/
theorem metricDPCone_eq_ofMatrix {X : Type u} [Fintype X] [PseudoMetricSpace X] :
    metricDPCone X = PointedCone.comap (metricDPConstraintMatrix X).mulVecLin
      (PointedCone.positive ℝ ((ldpConstraintIdx X ⊕ X) → ℝ)) := by
  ext v; rw [mem_metricDPCone_iff, mem_comap_positive_iff, Sum.forall]
  simp_rw [metricDPConstraintMatrix_mulVec_inl, metricDPConstraintMatrix_mulVec_inr]
  refine ⟨fun ⟨hnn, hdiff⟩ ↦ ⟨fun p ↦ hdiff p.1.1 p.1.2, hnn⟩, fun ⟨hdiff, hnn⟩ ↦ ⟨hnn, ?_⟩⟩
  intro x x'; by_cases hxx' : x = x'
  · subst hxx'; simp
  · exact hdiff ⟨(x, x'), hxx'⟩

/-- Every element of `metricDPCone X` is coordinatewise nonnegative. -/
theorem metricDPCone_nonneg {X : Type u} [PseudoMetricSpace X] :
    ∀ v ∈ metricDPCone X, ∀ x : X, 0 ≤ v x := fun _ hv x ↦ (mem_metricDPCone_iff.mp hv).1 x

/-- On any nonempty pseudometric space $X$, `metricDPCone X` is nontrivial ($\ne \perp$). -/
theorem metricDPCone_ne_bot {X : Type u} [Nonempty X] [PseudoMetricSpace X] :
    metricDPCone X ≠ ⊥ := fun hbot ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hone : (1 : X → ℝ) ∈ metricDPCone X := mem_metricDPCone_iff.mpr
    ⟨fun _ ↦ zero_le_one, fun _ _ ↦ by
      simp only [Pi.one_apply, mul_one, sub_nonneg]; exact Real.one_le_exp dist_nonneg⟩
  rw [hbot, Submodule.mem_bot] at hone; exact one_ne_zero (congrFun hone x₀)

/-- **Remark 4 (metric DP dominance)**: every metric-DP channel on a nonempty finite pseudometric
space $X$ is Blackwell-dominated by a maximal metric-DP channel. -/
theorem exists_maxMetricDPChannels_blackwellDom {X : Type u} [Finite X] [Nonempty X]
    [PseudoMetricSpace X] {Q : FiniteChannel X} (hQ : Q ∈ metricDPChannels X) :
    ∃ Qtilde ∈ maxChannels (metricDPChannels X), BlackwellDom Q Qtilde := by
  cases nonempty_fintype X
  rw [metricDPChannels_eq_coneChannels, metricDPCone_eq_ofMatrix] at hQ ⊢
  exact exists_maxChannels_cone_blackwellDom
    (metricDPCone_eq_ofMatrix (X := X) ▸ metricDPCone_nonneg (X := X))
    (metricDPCone_eq_ofMatrix (X := X) ▸ metricDPCone_ne_bot (X := X)) hQ

/-- **Remark 4 (metric DP characterization)**: on a nonempty finite pseudometric space $X$,
$Q \in \max(\mathrm{metricDPChannels}(X))$ iff $Q$ is metric-DP and every nonzero row of $Q$
generates an extreme ray of `metricDPCone X`. -/
theorem mem_maxMetricDPChannels_iff_isExtremalRayGen {X : Type u} [Finite X] [Nonempty X]
    [PseudoMetricSpace X] (Q : FiniteChannel X) :
    Q ∈ maxChannels (metricDPChannels X) ↔
      Q.IsMetricDP ∧
        ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf (metricDPCone X) := by
  cases nonempty_fintype X
  rw [metricDPChannels_eq_coneChannels, metricDPCone_eq_ofMatrix,
    mem_maxChannels_cone_iff_isExtremalRayGen
      (metricDPCone_eq_ofMatrix (X := X) ▸ metricDPCone_nonneg (X := X))
      (metricDPCone_eq_ofMatrix (X := X) ▸ metricDPCone_ne_bot (X := X)),
    ← metricDPCone_eq_ofMatrix, mem_coneChannels_iff, ← isMetricDP_iff_rows_mem_metricDPCone]

/-! ### 4. Concrete non-vacuity witness on metric DP -/

/-- Unconditional non-degenerate witness on `X := {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)}`:
there exists a nontrivial metric-DP channel `Q` dominated by a maximal metric-DP channel `Qtilde`
whose nonzero rows generate extreme rays of `metricDPCone X`. -/
theorem exists_maxMetricDPChannels_nontrivial_witness :
    let X : Type := {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)}
    Nontrivial X ∧ (maxChannels (metricDPChannels X)).Nonempty ∧
      ∃ Q ∈ metricDPChannels X, (∃ y x x', Q.matrix y x ≠ Q.matrix y x') ∧
        ∃ Qtilde ∈ maxChannels (metricDPChannels X), BlackwellDom Q Qtilde ∧
          (∃ y x x', Qtilde.matrix y x ≠ Qtilde.matrix y x') ∧
          ∀ y : Qtilde.Out, Qtilde.matrix y ≠ 0 →
            (ℝ ∙₊ Qtilde.matrix y).IsFaceOf (metricDPCone X) := by
  classical
  dsimp only
  let x₀ : {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)} := ⟨0, by simp⟩
  let x₁ : {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)} := ⟨1, by simp⟩
  let _ : Nonempty {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)} := ⟨x₀⟩
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num [x₀, x₁] at this
  let Q : FiniteChannel {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)} :=
    { Out := Bool
      matrix := Matrix.of fun y x ↦ match y with
        | true => if x.1 = 0 then (4 / 7 : ℝ) else if x.1 = 1 then 2 / 7 else 1 / 7
        | false => if x.1 = 0 then (3 / 7 : ℝ) else if x.1 = 1 then 5 / 7 else 6 / 7
      nonneg := fun y x ↦ by cases y <;> dsimp <;> split_ifs <;> norm_num
      col_sum := fun x ↦ by rw [Fintype.sum_bool]; dsimp; split_ifs <;> norm_num }
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hQ_dp : Q ∈ metricDPChannels {x : ℝ // x ∈ ({0, 1, 2} : Finset ℝ)} := by
    rw [mem_metricDPChannels_iff, FiniteChannel.isMetricDP_iff]; intro x x' y
    have hx : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using x.2
    have hx' : x'.1 = 0 ∨ x'.1 = 1 ∨ x'.1 = 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using x'.2
    rcases hx with hx | hx | hx <;> rcases hx' with hx' | hx' | hx' <;> cases y <;>
      simp [Q, Subtype.dist_eq, Real.dist_eq, hx, hx'] <;> norm_num <;> nlinarith
  have hQ_nontriv : ∃ y x x', Q.matrix y x ≠ Q.matrix y x' := ⟨true, x₀, x₁, by simp [Q, x₀, x₁]⟩
  obtain ⟨Qtilde, hQt_max, hdom⟩ := exists_maxMetricDPChannels_blackwellDom hQ_dp
  have hQt_nontriv : ∃ y x x', Qtilde.matrix y x ≠ Qtilde.matrix y x' := by
    by_contra hconst; push Not at hconst
    obtain ⟨W, _, hW_eq⟩ := blackwellDom_iff.mp hdom
    obtain ⟨y, x, x', hyxx'⟩ := hQ_nontriv
    exact hyxx' (by
      rw [congrFun (congrFun hW_eq y) x, congrFun (congrFun hW_eq y) x',
        Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hconst z x x'])
  exact ⟨⟨⟨x₀, x₁, hx₀₁⟩⟩, ⟨Qtilde, hQt_max⟩, Q, hQ_dp, hQ_nontriv, Qtilde, hQt_max, hdom,
    hQt_nontriv, (mem_maxMetricDPChannels_iff_isExtremalRayGen Qtilde).mp hQt_max |>.2⟩

end Papers.arxiv_2605_02319

end
