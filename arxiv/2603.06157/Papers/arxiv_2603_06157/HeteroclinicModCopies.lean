module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.HeteroclinicMod

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5.2: Inactive Coordinate Decay and Lower-Level Copy Realizations

Formalizes forward decay of inactive substructure coordinates, `{0, 1}`-copy equilibrium
singletons, and lower-level copy realizations for `simplexSimplexHeteroclinicVF` in Section 5.2
(`paper1_revision.tex:870-878`) of *Design of Hierarchical Excitable Networks*
(`arXiv:2603.06157v2`).

## Main declarations

* `simplexSimplexHeteroclinicVF_inactive_tendsto_zero`: forward logistic decay `x^j_i(t) → 0`
  when `subBumpFn ε j (superProj (γ t)) = 0` on `Ici T` and `0 ≤ x^j_i(T) < 1`.
* `extSliceEmbed`, `extSliceEmbed_def`, `extSliceEmbed_superProj`, `extSliceEmbed_subProj`,
  `extSliceEmbed_inr_ne`: canonical embedding of the `j`-th extended affine slice with inactive
  coordinates `c l m`.
* `extSubEqSet`, `extSubEqSet_def`, `mem_extSubEqSet_iff`, `extSubEqSet_nonempty`,
  `extSubEqSet_pairwise_disjoint`, `extSubEqSet_subset_extSubNetwork`, `extSubEqSet_invariant`,
  `extSubNetwork_copy_disjoint`: copy equilibrium singletons `{ξ^{j, c}_i}` inside every
  `{0, 1}`-copy of `extSubNetwork`, their invariance, and disjointness across distinct copies.
* `simplexSimplexHeteroclinicVF_sub_conn_copy`,
  `simplexSimplexHeteroclinicVF_no_sub_slice_conn_copy`, `simplexVF_not_heteroclinic_of_neg`,
  `simplexSimplexHeteroclinicVF_not_sub_heteroclinic_in_slice_copy`: lower-level heteroclinic
  realization, 2-plane forward non-connection, and slice heteroclinic non-connection on every copy.
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section InactiveDecayAndCopyEquilibria

private lemma hasDerivAt_hierInr {N : ℕ} {n : Fin N → ℕ} {f : HierSpace N n → HierSpace N n}
    {I : Set ℝ} {δ : ℝ → HierSpace N n} (hδ : IsIntegralCurve f I δ)
    (p : Fin N) (q : Fin (n p)) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ δ r (Sum.inr ⟨p, q⟩)) (f (δ s) (Sum.inr ⟨p, q⟩)) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
    (Sum.inr (⟨p, q⟩ : Σ l, Fin (n l)))).hasFDerivAt.comp_hasDerivAt s (hδ.2.2.2 s hs)

/-- **Exponential decay of inactive substructure coordinates (`paper1_revision.tex:877`)**:
if `subBumpFn ε j (superProj (γ t)) = 0` for all `t ≥ T` (`T ≥ 0`) along an integral curve
`(J, γ)` of `simplexSimplexHeteroclinicVF a α ε` (`Ici 0 ⊆ J`), and
`0 ≤ γ T (Sum.inr ⟨j, i⟩) < 1`, then `γ t (Sum.inr ⟨j, i⟩) → 0` as `t → +∞`. -/
theorem simplexSimplexHeteroclinicVF_inactive_tendsto_zero {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε : ℝ} {j : Fin N} {i : Fin (n j)}
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ)
    (hIci : Ici (0 : ℝ) ⊆ J) {T : ℝ} (hT : 0 ≤ T)
    (hinact : ∀ t ≥ T, subBumpFn ε j (superProj (γ t)) = 0)
    (hT_mem : 0 ≤ γ T (Sum.inr ⟨j, i⟩) ∧ γ T (Sum.inr ⟨j, i⟩) < 1) :
    Tendsto (fun t ↦ γ t (Sum.inr ⟨j, i⟩)) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun t ↦ γ t (Sum.inr ⟨j, i⟩)
  have hu_deriv : ∀ t ∈ Ici T, HasDerivAt u (-(1 - u t) * u t) t := fun t ht ↦ by
    refine (hasDerivAt_hierInr hγ j i (hIci (hT.trans ht))).congr_deriv ?_
    change simplexSimplexHeteroclinicVF a α ε (γ t) (Sum.inr ⟨j, i⟩) = -(1 - u t) * u t
    rw [simplexSimplexHeteroclinicVF_inr, hinact t ht, mul_zero, sub_zero, zero_sub]
    dsimp only [u]; ring
  have hu_Icc : ∀ t ∈ Ici T, 0 ≤ u t ∧ u t ≤ 1 := fun t ht ↦
    simplexSimplexHeteroclinicVF_inactive_Icc_invariant α ε hγ
      (fun s hs ↦ hIci (hT.trans hs.1)) (fun s hs ↦ hinact s hs.1)
      ⟨hT_mem.1, hT_mem.2.le⟩ t ⟨ht, le_rfl⟩
  have hu_anti : AntitoneOn u (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' : s ∈ Ici T := interior_subset hs
    rw [(hu_deriv s hs').deriv]
    have h01 := hu_Icc s hs'
    nlinarith
  let μ : ℝ := 1 - u T
  have hμ : 0 < μ := sub_pos.mpr hT_mem.2
  have hbound : ∀ t ≥ T, u t ≤ u T * Real.exp (-μ * (t - T)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs_le : u s ≤ u T := hu_anti le_rfl hs hs
        have hs_nn : 0 ≤ u s := (hu_Icc s hs).1
        have hfac : μ ≤ 1 - u s := by dsimp only [μ]; linarith
        nlinarith) ht
  have hlim : Tendsto (fun t : ℝ ↦ u T * Real.exp (-μ * (t - T))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_neg_of_pos hμ) hsub)).const_mul (u T)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_ge_atTop T |>.mono fun t ht ↦ (hu_Icc t ht).1)
    (eventually_ge_atTop T |>.mono hbound)

/-- Canonical embedding of the `j`-th extended affine slice (`X = basisVec j`, `x^l_m = c l m`
for `l ≠ j`) into `HierSpace N n`. -/
noncomputable def extSliceEmbed {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (y : EuclideanSpace ℝ (Fin (n j))) : HierSpace N n :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl l => if l = j then 1 else 0
    | Sum.inr ⟨l, m⟩ => if h : l = j then y (h ▸ m) else c l m

/-- Definitional unfolding of `extSliceEmbed`. -/
lemma extSliceEmbed_def {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (y : EuclideanSpace ℝ (Fin (n j))) :
    extSliceEmbed j c y =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl l => if l = j then 1 else 0
        | Sum.inr ⟨l, m⟩ => if h : l = j then y (h ▸ m) else c l m :=
  rfl

/-- Superstructure projection of `extSliceEmbed j c y`. -/
@[simp]
theorem extSliceEmbed_superProj {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (y : EuclideanSpace ℝ (Fin (n j))) :
    superProj (extSliceEmbed j c y) = basisVec j := by
  ext l; simp [extSliceEmbed]

/-- Active-block substructure projection of `extSliceEmbed j c y`. -/
@[simp]
theorem extSliceEmbed_subProj {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (y : EuclideanSpace ℝ (Fin (n j))) :
    subProj (extSliceEmbed j c y) j = y := by
  ext m; simp [extSliceEmbed]

/-- Inactive-block substructure coordinate of `extSliceEmbed j c y`. -/
@[simp]
theorem extSliceEmbed_inr_ne {N : ℕ} {n : Fin N → ℕ} {j l : Fin N} (hl : l ≠ j)
    (c : ∀ p : Fin N, Fin (n p) → ℝ) (y : EuclideanSpace ℝ (Fin (n j))) (m : Fin (n l)) :
    extSliceEmbed j c y (Sum.inr ⟨l, m⟩) = c l m := by
  simp [extSliceEmbed, hl]

private lemma dist_extSliceEmbed {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin (n j))) :
    dist (extSliceEmbed j c y₁) (extSliceEmbed j c y₂) = dist y₁ y₂ := by
  have heq : extSliceEmbed j c y₁ - extSliceEmbed j c y₂ = sliceEmbed j y₁ - sliceEmbed j y₂ := by
    ext idx; rcases idx with l | ⟨l, m⟩
    · simp [extSliceEmbed]
    · by_cases hlj : l = j
      · subst hlj; simp [extSliceEmbed]
      · simp [extSliceEmbed, hlj]
  rw [dist_eq_norm, heq, ← dist_eq_norm, dist_sliceEmbed]

private lemma eq_extSliceEmbed_of_mem {N : ℕ} {n : Fin N → ℕ} {j : Fin N}
    {c : ∀ l : Fin N, Fin (n l) → ℝ} {x : HierSpace N n}
    (hsup : superProj x = basisVec j) (hsub : ∀ l ≠ j, ∀ m, x (Sum.inr ⟨l, m⟩) = c l m) :
    x = extSliceEmbed j c (subProj x j) := by
  ext idx; rcases idx with l | ⟨l, m⟩
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v l) hsup
    simpa [extSliceEmbed] using h
  · by_cases hlj : l = j
    · subst hlj; simp [extSliceEmbed]
    · simp [extSliceEmbed, hlj, hsub l hlj m]

/-- Equilibrium singleton `{ξ^{j, c}_i}` inside the `c`-copy of `extSubNetwork a α ε j`
(`paper1_revision.tex:877`), where `superProj x = basisVec j`, `x^l_m = c l m` for `l ≠ j`, and
`subProj x j = basisVec i`. -/
noncomputable def extSubEqSet {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (i : Fin (n j)) : Set (HierSpace N n) :=
  {x : HierSpace N n | superProj x = basisVec j ∧
    (∀ l ≠ j, ∀ m, x (Sum.inr ⟨l, m⟩) = c l m) ∧
    subProj x j = basisVec i}

/-- Definitional unfolding of `extSubEqSet`. -/
lemma extSubEqSet_def {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (i : Fin (n j)) :
    extSubEqSet j c i =
      {x : HierSpace N n | superProj x = basisVec j ∧
        (∀ l ≠ j, ∀ m, x (Sum.inr ⟨l, m⟩) = c l m) ∧
        subProj x j = basisVec i} :=
  rfl

/-- Membership characterization for `extSubEqSet`. -/
@[simp]
theorem mem_extSubEqSet_iff {N : ℕ} {n : Fin N → ℕ} {j : Fin N}
    {c : ∀ l : Fin N, Fin (n l) → ℝ} {i : Fin (n j)} {x : HierSpace N n} :
    x ∈ extSubEqSet j c i ↔
      superProj x = basisVec j ∧ (∀ l ≠ j, ∀ m, x (Sum.inr ⟨l, m⟩) = c l m) ∧
        subProj x j = basisVec i :=
  .rfl

private lemma mem_extSubEqSet_iff_eq {N : ℕ} {n : Fin N → ℕ} {j : Fin N}
    {c : ∀ l : Fin N, Fin (n l) → ℝ} {i : Fin (n j)} {x : HierSpace N n} :
    x ∈ extSubEqSet j c i ↔ x = extSliceEmbed j c (basisVec i) :=
  ⟨fun hx ↦ hx.2.2 ▸ eq_extSliceEmbed_of_mem hx.1 hx.2.1,
    fun h ↦ h ▸ ⟨extSliceEmbed_superProj j c _, fun _ hlj m ↦ extSliceEmbed_inr_ne hlj c _ m,
      extSliceEmbed_subProj j c _⟩⟩

/-- Every copy equilibrium singleton `extSubEqSet j c i` is non-empty. -/
theorem extSubEqSet_nonempty {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (i : Fin (n j)) :
    (extSubEqSet j c i).Nonempty :=
  ⟨extSliceEmbed j c (basisVec i), mem_extSubEqSet_iff_eq.mpr rfl⟩

/-- Distinct copy equilibrium sets `extSubEqSet j c i` and `extSubEqSet j c m` (`i ≠ m`) are
disjoint. -/
theorem extSubEqSet_pairwise_disjoint {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) :
    Pairwise (fun i m : Fin (n j) ↦ Disjoint (extSubEqSet j c i) (extSubEqSet j c m)) := by
  intro i m him; rw [Set.disjoint_left]; intro x hxi hxm
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (n j)) ↦ v i)
    ((mem_extSubEqSet_iff.mp hxi).2.2.symm.trans (mem_extSubEqSet_iff.mp hxm).2.2)
  simp [him] at hcoord

/-- Every `{0, 1}`-copy equilibrium set `extSubEqSet j c i` is contained in
`extSubNetwork a α ε j`. -/
theorem extSubEqSet_subset_extSubNetwork {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ)
    (hc : ∀ l q, c l q = 0 ∨ c l q = 1) (i : Fin (n j)) :
    extSubEqSet j c i ⊆ extSubNetwork a α ε j := by
  intro x hx; rcases mem_extSubEqSet_iff.mp hx with ⟨hsup, hsub, hproj⟩
  exact mem_extSubNetwork_iff.mpr ⟨hsup, fun l hlj q ↦ hsub l hlj q ▸ hc l q,
    hproj ▸ sliceEmbed_basisVec_mem_subNetwork a α ε 1 1 1 j i⟩

private lemma simplexSimplexHeteroclinicVF_extSliceEmbed {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    (y : EuclideanSpace ℝ (Fin (n j))) :
    simplexSimplexHeteroclinicVF a α ε (extSliceEmbed j c y) =
      WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl _ => 0
        | Sum.inr ⟨l, i⟩ => if h : l = j then simplexVF (α j) y (h ▸ i) else 0 := by
  rw [extSliceEmbed_def]
  exact simplexSimplexHeteroclinicVF_extSlice_eq ha α hε0 hε2 j c hc y

/-- Flow invariance of every copy equilibrium set `extSubEqSet j c i` under
`simplexSimplexHeteroclinicVF a α ε` (`a l l = 0`, `α j i i = 0`, `0 < ε ≤ 2`). -/
theorem extSubEqSet_invariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    (i : Fin (n j)) (hα : α j i i = 0) :
    IsFlowInvariant (simplexSimplexHeteroclinicVF a α ε) (extSubEqSet j c i) := by
  intro J γ hmax h0 t ht
  rw [mem_extSubEqSet_iff_eq] at h0 ⊢
  have heq_eq : IsEquilibrium (simplexSimplexHeteroclinicVF a α ε)
      (extSliceEmbed j c (basisVec i)) := by
    rw [isEquilibrium_iff, simplexSimplexHeteroclinicVF_extSliceEmbed ha α hε0 hε2 j c hc]
    ext idx; rcases idx with l | ⟨l, k⟩
    · simp
    · by_cases hlj : l = j
      · subst hlj
        have hv : simplexVF (α l) (basisVec i) k = 0 := by
          rw [simplexVF_apply, norm_sq_basisVec, sub_self, zero_add]
          by_cases hki : k = i
          · subst hki
            have hsum : ∑ m : Fin (n l), α l m k * (basisVec k m) ^ 2 = 0 :=
              Finset.sum_eq_zero fun m _ ↦ by
                by_cases hmk : m = k
                · subst hmk; simp [hα]
                · simp [hmk]
            rw [hsum, mul_zero]
          · simp [hki]
        simp only [↓reduceDIte, PiLp.zero_apply, hv]
      · simp [hlj]
  exact eqOn_inter_of_isIntegralCurve_of_contDiff
    (simplexSimplexHeteroclinicVF_contDiff a α hε0 (m := 1)) hmax.1
    (isMaximalIntegralCurve_const heq_eq).1 h0 ⟨ht, mem_univ _⟩

/-- Copy equilibrium sets `extSubEqSet j c₁ i₁` and `extSubEqSet j c₂ i₂` corresponding to
distinct copy assignments `c₁`, `c₂` (`c₁ l q ≠ c₂ l q` for some `l ≠ j`) are disjoint. -/
theorem extSubNetwork_copy_disjoint {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c₁ c₂ : ∀ l : Fin N, Fin (n l) → ℝ) (i₁ i₂ : Fin (n j))
    {l : Fin N} (hlj : l ≠ j) {q : Fin (n l)} (hc : c₁ l q ≠ c₂ l q) :
    Disjoint (extSubEqSet j c₁ i₁) (extSubEqSet j c₂ i₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ := (mem_extSubEqSet_iff.mp hx₁).2.1 l hlj q
  have h₂ := (mem_extSubEqSet_iff.mp hx₂).2.1 l hlj q
  exact hc (h₁.symm.trans h₂)

end InactiveDecayAndCopyEquilibria

section LowerLevelCopyRealization

private lemma eq_of_mapClusterPt_of_tendsto' {X α : Type*} [TopologicalSpace X] [T2Space X]
    {F : Filter α} {u : α → X} {x y : X} (hx : MapClusterPt x F u)
    (hy : Tendsto u F (𝓝 y)) : x = y := by
  by_contra hxy
  obtain ⟨U, V, hU_open, hV_open, hxU, hyV, hdisj⟩ := t2_separation hxy
  obtain ⟨a, haV, haU⟩ := ((hy.eventually (hV_open.mem_nhds hyV)).and_frequently
    ((mapClusterPt_iff_frequently.mp hx) U (hU_open.mem_nhds hxU))).exists
  exact hdisj.notMem_of_mem_left haU haV

private noncomputable def extSliceLinearCLM {N : ℕ} (n : Fin N → ℕ) (j : Fin N) :
    EuclideanSpace ℝ (Fin (n j)) →L[ℝ] HierSpace N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl _ => 0
        | Sum.inr ⟨l, i⟩ => if h : l = j then y (h ▸ i) else 0
      map_add' := fun _ _ ↦ by
        ext idx; rcases idx with _ | ⟨l, i⟩; · simp
        · by_cases h : l = j <;> simp [h]
      map_smul' := fun _ _ ↦ by
        ext idx; rcases idx with _ | ⟨l, i⟩; · simp
        · by_cases h : l = j <;> simp [h] }

private noncomputable def extSubProjCLM {N : ℕ} (n : Fin N → ℕ) (j : Fin N) :
    HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin (n j)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ subProj x j
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

private lemma isIntegralCurve_extSliceEmbed_iff {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    {J : Set ℝ} {η : ℝ → EuclideanSpace ℝ (Fin (n j))} :
    IsIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J (fun t ↦ extSliceEmbed j c (η t)) ↔
      IsIntegralCurve (simplexVF (α j)) J η := by
  let T := extSliceLinearCLM n j
  let P := extSubProjCLM n j
  let c₀ : HierSpace N n := extSliceEmbed j c 0
  have hT_eq : ∀ y : EuclideanSpace ℝ (Fin (n j)), extSliceEmbed j c y = c₀ + T y := fun y ↦ by
    ext idx; rcases idx with l | ⟨l, i⟩
    · simp [c₀, T, extSliceLinearCLM, extSliceEmbed]
    · by_cases hlj : l = j
      · subst hlj; simp [c₀, T, extSliceLinearCLM, extSliceEmbed]
      · simp [c₀, T, extSliceLinearCLM, extSliceEmbed, hlj]
  have hT_vf : ∀ y : EuclideanSpace ℝ (Fin (n j)),
      T (simplexVF (α j) y) = simplexSimplexHeteroclinicVF a α ε (extSliceEmbed j c y) := fun y ↦ by
    rw [simplexSimplexHeteroclinicVF_extSliceEmbed ha α hε0 hε2 j c hc y]
    ext idx; rcases idx with l | ⟨l, i⟩
    · simp [T, extSliceLinearCLM]
    · by_cases hlj : l = j <;> simp [T, extSliceLinearCLM, hlj]
  constructor
  · intro hγ; refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun t ht ↦ ?_⟩
    have hP_vf : P (simplexSimplexHeteroclinicVF a α ε (extSliceEmbed j c (η t))) =
        simplexVF (α j) (η t) := by
      rw [← hT_vf (η t)]; ext i; simp [P, extSubProjCLM, T, extSliceLinearCLM]
    exact ((P.hasFDerivAt.comp_hasDerivAt t (hγ.2.2.2 t ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by ext i; simp [P, extSubProjCLM])).congr_deriv hP_vf
  · intro hη; refine ⟨hη.1, hη.2.1, hη.2.2.1, fun t ht ↦ ?_⟩
    exact (((T.hasFDerivAt.comp_hasDerivAt t (hη.2.2.2 t ht)).const_add c₀).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hT_eq (η r))).congr_deriv (hT_vf (η t))

private lemma extSliceEmbed_trajLimits {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (c : ∀ l : Fin N, Fin (n l) → ℝ) (J : Set ℝ) (η : ℝ → EuclideanSpace ℝ (Fin (n j))) :
    trajOmegaLimit J (fun t ↦ extSliceEmbed j c (η t)) =
        extSliceEmbed j c '' trajOmegaLimit J η ∧
      trajAlphaLimit J (fun t ↦ extSliceEmbed j c (η t)) =
        extSliceEmbed j c '' trajAlphaLimit J η := by
  classical
  have hClose := (isometry_iff_dist_eq.mpr
    (dist_extSliceEmbed (N := N) (n := n) j c)).isClosedEmbedding
  have hLim : ∀ F : Filter ℝ,
      omegaLimit F (fun t (_ : Unit) ↦ extSliceEmbed j c (η t)) {()} =
        extSliceEmbed j c '' omegaLimit F (fun t (_ : Unit) ↦ η t) {()} := by
    intro F; ext z; simp only [mem_omegaLimit_singleton_iff_mapClusterPt, mem_image]
    constructor
    · intro hz
      have hfreq := mapClusterPt_iff_frequently.mp hz
      have hz_range : z ∈ range (extSliceEmbed (N := N) (n := n) j c) := by
        by_contra hnot
        obtain ⟨t, ht⟩ := (hfreq _ (hClose.isClosed_range.isOpen_compl.mem_nhds hnot)).exists
        exact ht ⟨η t, rfl⟩
      rcases hz_range with ⟨y, rfl⟩
      refine ⟨y, mapClusterPt_iff_frequently.mpr fun V hV ↦ ?_, rfl⟩
      rcases Metric.mem_nhds_iff.mp hV with ⟨r, hr, hball⟩
      exact (hfreq (Metric.ball (extSliceEmbed j c y) r) (Metric.ball_mem_nhds _ hr)).mono
        fun t ht ↦ hball (by simpa [Metric.mem_ball, dist_extSliceEmbed] using ht)
    · rintro ⟨y, hy, rfl⟩
      exact mapClusterPt_iff_frequently.mpr fun U hU ↦ (mapClusterPt_iff_frequently.mp hy)
        (extSliceEmbed j c ⁻¹' U) (hClose.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨by by_cases hI : Ici (0 : ℝ) ⊆ J <;> simp [trajOmegaLimit_def, hI, hLim atTop],
    by by_cases hI : Iic (0 : ℝ) ⊆ J <;> simp [trajAlphaLimit_def, hI, hLim atBot]⟩

private lemma extSlice_traj_props {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ)
    (hsup0 : superProj (γ 0) = basisVec j)
    (hsub0 : ∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) :
    (∀ t ∈ J, γ t = extSliceEmbed j c (subProj (γ t) j)) ∧
      IsIntegralCurve (simplexVF (α j)) J (fun t ↦ subProj (γ t) j) ∧
      trajOmegaLimit J γ = extSliceEmbed j c '' trajOmegaLimit J (fun t ↦ subProj (γ t) j) ∧
      trajAlphaLimit J γ = extSliceEmbed j c '' trajAlphaLimit J (fun t ↦ subProj (γ t) j) := by
  classical
  have hmem : ∀ t ∈ J, γ t = extSliceEmbed j c (subProj (γ t) j) := by
    obtain ⟨J', γ', hmax', h0', huniq⟩ := existsUnique_maximalIntegralCurve_of_contDiff
      (simplexSimplexHeteroclinicVF_contDiff a α hε0 (m := 1)) (γ 0)
    have hinv := simplexSimplexHeteroclinicVF_extSlice_invariant ha α hε0 hε2 j c hc J' γ' hmax'
      ⟨by simpa [h0'] using hsup0, fun l hlj q ↦ by simpa [h0'] using hsub0 l hlj q⟩
    obtain ⟨hJ_sub, hEq⟩ := huniq J γ hγ rfl
    intro t ht; have h := hinv t (hJ_sub ht); rw [hEq ht]; exact eq_extSliceEmbed_of_mem h.1 h.2
  let η : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ subProj (γ t) j
  have hη_ic : IsIntegralCurve (simplexVF (α j)) J η := by
    rw [← isIntegralCurve_extSliceEmbed_iff ha α hε0 hε2 j c hc]
    refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun t ht ↦ ?_⟩
    have hev : (fun r ↦ extSliceEmbed j c (η r)) =ᶠ[𝓝 t] γ :=
      hγ.1.mem_nhds ht |> Filter.Eventually.mono <| fun r hr ↦ (hmem r hr).symm
    have hdt := (hγ.2.2.2 t ht).congr_of_eventuallyEq hev
    rwa [← (hmem t ht).symm] at hdt
  have hlim_congr : ∀ (F : Filter ℝ) (hsub : ∀ᶠ t in F, t ∈ J),
      omegaLimit F (fun t (_ : Unit) ↦ γ t) {()} =
        omegaLimit F (fun t (_ : Unit) ↦ extSliceEmbed j c (η t)) {()} := by
    intro F hsub; ext z; simp only [mem_omegaLimit_singleton_iff_mapClusterPt]
    have hev := hsub.mono fun t ht ↦ hmem t ht
    constructor <;> intro hz <;> rw [mapClusterPt_iff_frequently] at hz ⊢ <;> intro U hU
    · exact (hz U hU).mp (hev.mono fun _ heq hx ↦ heq ▸ hx)
    · exact (hz U hU).mp (hev.mono fun _ heq hx ↦ heq.symm ▸ hx)
  refine ⟨hmem, hη_ic, ?_, ?_⟩
  · by_cases hI : Ici (0 : ℝ) ⊆ J
    · rw [trajOmegaLimit_of_Ici_subset hI,
        hlim_congr atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦ hI ht),
        ← trajOmegaLimit_of_Ici_subset hI, (extSliceEmbed_trajLimits j c J η).1]
    · simp [trajOmegaLimit_def, hI]
  · by_cases hI : Iic (0 : ℝ) ⊆ J
    · rw [trajAlphaLimit_of_Iic_subset hI,
        hlim_congr atBot (eventually_le_atBot (0 : ℝ) |>.mono fun _ ht ↦ hI ht),
        ← trajAlphaLimit_of_Iic_subset hI, (extSliceEmbed_trajLimits j c J η).2]
    · simp [trajAlphaLimit_def, hI]

private lemma extSliceEmbed_isMaximalIntegralCurve_iff {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    {J : Set ℝ} {η : ℝ → EuclideanSpace ℝ (Fin (n j))} :
    IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J
        (fun t ↦ extSliceEmbed j c (η t)) ↔
      IsMaximalIntegralCurve (simplexVF (α j)) J η := by
  constructor
  · intro hmax
    refine ⟨(isIntegralCurve_extSliceEmbed_iff ha α hε0 hε2 j c hc).mp hmax.1,
      fun J' η' hη' h0 ↦ hmax.2 J' (fun t ↦ extSliceEmbed j c (η' t))
        ((isIntegralCurve_extSliceEmbed_iff ha α hε0 hε2 j c hc).mpr hη')
        (by simp [h0, extSliceEmbed])⟩
  · intro hmax
    refine ⟨(isIntegralCurve_extSliceEmbed_iff ha α hε0 hε2 j c hc).mpr hmax.1,
      fun J' δ hδ h0 ↦ ?_⟩
    have hsup0 : superProj (δ 0) = basisVec j := by have := congrArg superProj h0; simpa using this
    have hsub0 : ∀ l ≠ j, ∀ q, δ 0 (Sum.inr ⟨l, q⟩) = c l q := fun l hlj q ↦ by
      have := congrArg (fun x : HierSpace N n ↦ x (Sum.inr ⟨l, q⟩)) h0; simpa [hlj] using this
    have hsub_ic := (extSlice_traj_props ha α hε0 hε2 j c hc hδ hsup0 hsub0).2.1
    exact hmax.2 J' (fun t ↦ subProj (δ t) j) hsub_ic
      (by have := congrArg (fun x ↦ subProj x j) h0; simpa using this)

/-- **Lower-level heteroclinic connections on every `{0, 1}`-copy
(`paper1_revision.tex:877`)**: when `i ≠ m`, `α j i i = 0`, `α j m m = 0`, `0 < α j i m`,
`α j m i < 0`, `0 < ε ≤ 2`, `∀ l, a l l = 0`, and `hc : ∀ l q, c l q = 0 ∨ c l q = 1`, there
is a heteroclinic connection `[extSubEqSet j c i → extSubEqSet j c m]` under
`simplexSimplexHeteroclinicVF a α ε`. -/
theorem simplexSimplexHeteroclinicVF_sub_conn_copy {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    {i m : Fin (n j)} (him : i ≠ m) (hii : α j i i = 0) (hmm : α j m m = 0)
    (him_pos : 0 < α j i m) (hmi_neg : α j m i < 0) :
    HasHeteroclinicConn (simplexSimplexHeteroclinicVF a α ε)
      (extSubEqSet j c i) (extSubEqSet j c m) := by
  obtain ⟨η, hη_max, hη_bot, hη_top, _⟩ := simplexVF_twoDim_exists him hii hmm him_pos hmi_neg
  have hγ_max := (extSliceEmbed_isMaximalIntegralCurve_iff ha α hε0 hε2 j c hc).mpr hη_max
  have hcont := (isometry_iff_dist_eq.mpr (dist_extSliceEmbed (N := N) (n := n) j c)).continuous
  have hγ_bot := hcont.continuousAt.tendsto.comp hη_bot
  have hγ_top := hcont.continuousAt.tendsto.comp hη_top
  refine ⟨univ, fun t ↦ extSliceEmbed j c (η t), hγ_max,
    ⟨extSliceEmbed j c (basisVec i), ?_⟩, ?_,
    ⟨extSliceEmbed j c (basisVec m), ?_⟩, ?_⟩
  · rw [trajAlphaLimit_of_Iic_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hγ_bot.mapClusterPt
  · rw [trajAlphaLimit_of_Iic_subset (subset_univ _)]
    intro z hz; rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    exact mem_extSubEqSet_iff_eq.mpr (eq_of_mapClusterPt_of_tendsto' hz hγ_bot)
  · rw [trajOmegaLimit_of_Ici_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hγ_top.mapClusterPt
  · rw [trajOmegaLimit_of_Ici_subset (subset_univ _)]
    intro z hz; rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    exact mem_extSubEqSet_iff_eq.mpr (eq_of_mapClusterPt_of_tendsto' hz hγ_top)

/-- **Lower-level 2-plane forward non-connection on every `{0, 1}`-copy
(`paper1_revision.tex:877`)**: inside the `c`-slice
`{x | superProj x = basisVec j ∧ ∀ l ≠ j, ∀ q, x (Sum.inr ⟨l, q⟩) = c l q}`, when `i ≠ m`,
`α j i i = 0`, `α j i m < 0`, `0 < ε ≤ 2`, `∀ l, a l l = 0`, and `hc`, there exists `δ > 0`
such that no maximal trajectory starting in the `(i, m)` 2-plane within `δ` of
`extSubEqSet j c i` converges to `extSubEqSet j c m`. -/
theorem simplexSimplexHeteroclinicVF_no_sub_slice_conn_copy {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    {i m : Fin (n j)} (him : i ≠ m) (hii : α j i i = 0) (him_neg : α j i m < 0) :
    ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ →
      superProj (γ 0) = basisVec j →
      (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
      (∀ q, q ≠ i → q ≠ m → subProj (γ 0) j q = 0) →
      γ 0 ∈ Metric.thickening δ (extSubEqSet j c i) →
      ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubEqSet j c m) := by
  obtain ⟨δ, hδ, hno⟩ := simplexVF_no_twoDim_conn_of_neg (a := α j) him hii him_neg
  refine ⟨δ, hδ, fun J γ hmax hsup0 hsub0 hplane hthick ⟨⟨z, hz⟩, hsub⟩ ↦ ?_⟩
  obtain ⟨hmem, hη_ic, hlim_eq, -⟩ := extSlice_traj_props ha α hε0 hε2 j c hc hmax.1 hsup0 hsub0
  let η : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ subProj (γ t) j
  have hη_max : IsMaximalIntegralCurve (simplexVF (α j)) J η :=
    ⟨hη_ic, fun J' η' hη' h0 t ht ↦ hmax.2 J' (fun r ↦ extSliceEmbed j c (η' r))
      ((isIntegralCurve_extSliceEmbed_iff ha α hε0 hε2 j c hc).mpr hη')
      (by rw [h0, hmem 0 hmax.1.2.2.1]) ht⟩
  have hdist_η : dist (η 0) (basisVec i) < δ := by
    rcases Metric.mem_thickening_iff.mp hthick with ⟨w, hw, hdw⟩
    rw [mem_extSubEqSet_iff_eq.mp hw, hmem 0 hmax.1.2.2.1, dist_extSliceEmbed] at hdw; exact hdw
  have hη_ne : (trajOmegaLimit J η).Nonempty := by
    rw [hlim_eq] at hz; rcases hz with ⟨y, hy, _⟩; exact ⟨y, hy⟩
  have hη_sub : trajOmegaLimit J η ⊆ {basisVec m} := fun y hy ↦ mem_singleton_iff.mpr <|
    (isometry_iff_dist_eq.mpr (dist_extSliceEmbed j c)).injective
      (mem_extSubEqSet_iff_eq.mp (hsub (hlim_eq ▸ ⟨y, hy, rfl⟩)))
  exact hno J η hη_max hplane hdist_η ⟨hη_ne, hη_sub⟩

private lemma tendsto_atBot_of_mapClusterPt_singleton {E : Type*} [MetricSpace E]
    [ProperSpace E] {η : ℝ → E} (hη : Continuous η) {x : E}
    (hcl : MapClusterPt x atBot η) (huniq : ∀ z, MapClusterPt z atBot η → z = x) :
    Tendsto η atBot (𝓝 x) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨r, hr, hfreq_out⟩ := hnot
  have hfreq_in : ∃ᶠ t in atBot, dist (η t) x < r / 2 :=
    (mapClusterPt_iff_frequently.mp hcl) (Metric.ball x (r / 2))
      (Metric.ball_mem_nhds x (half_pos hr))
  have hfreq_sph : ∃ᶠ t in atBot, η t ∈ Metric.sphere x (r / 2) := by
    rw [Filter.frequently_atBot] at hfreq_out hfreq_in ⊢
    intro M
    obtain ⟨t₁, ht₁M, ht₁⟩ := hfreq_in M
    obtain ⟨t₂, ht₂t₁, ht₂⟩ := hfreq_out t₁
    obtain ⟨t, ht, hdist⟩ := intermediate_value_Icc' ht₂t₁
      (hη.dist continuous_const).continuousOn ⟨ht₁.le, (half_le_self hr.le).trans ht₂⟩
    exact ⟨t, ht.2.trans ht₁M, by simpa [Metric.mem_sphere] using hdist⟩
  let F : Filter E := Filter.map η atBot ⊓ Filter.principal (Metric.sphere x (r / 2))
  have hF : F.NeBot := Filter.frequently_iff_neBot.mp (Filter.frequently_map.mpr hfreq_sph)
  obtain ⟨z, hz_sph, hz_cl⟩ :=
    @IsCompact.exists_clusterPt _ _ _ (isCompact_sphere x (r / 2)) F hF inf_le_right
  have hz_eq := huniq z (hz_cl.mono inf_le_left)
  rw [hz_eq, Metric.mem_sphere, dist_self] at hz_sph
  linarith

/-- Non-existence of a heteroclinic trajectory of `simplexVF M` from `{basisVec i}` to
`{basisVec m}` (`i ≠ m`) when `M i m < 0`. -/
theorem simplexVF_not_heteroclinic_of_neg {m_dim : ℕ}
    {M : Matrix (Fin m_dim) (Fin m_dim) ℝ} {i m : Fin m_dim} (him : i ≠ m) (him_neg : M i m < 0)
    {J : Set ℝ} {η : ℝ → EuclideanSpace ℝ (Fin m_dim)} (hη : IsIntegralCurve (simplexVF M) J η)
    (ha_ne : (trajAlphaLimit J η).Nonempty) (ha_sub : trajAlphaLimit J η ⊆ {basisVec i})
    (ho_ne : (trajOmegaLimit J η).Nonempty) (ho_sub : trajOmegaLimit J η ⊆ {basisVec m}) :
    False := by
  classical
  have hIic : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot; rw [trajAlphaLimit_def] at ha_ne; simp [hnot] at ha_ne
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot; rw [trajOmegaLimit_def] at ho_ne; simp [hnot] at ho_ne
  have hJ_univ : J = univ := by
    ext t; exact ⟨fun _ ↦ mem_univ t, fun _ ↦ (le_total 0 t).elim (fun h ↦ hIci h) (fun h ↦ hIic h)⟩
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun t ↦
    (hη.2.2.2 t (hJ_univ ▸ mem_univ t)).continuousAt
  have hcl_i : MapClusterPt (basisVec i) atBot η := by
    rcases ha_ne with ⟨z, hz⟩
    have hz_eq : z = basisVec i := mem_singleton_iff.mp (ha_sub hz)
    subst hz_eq
    rwa [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
  have hbot := tendsto_atBot_of_mapClusterPt_singleton hη_cont hcl_i fun z hz ↦
    mem_singleton_iff.mp (ha_sub (by
      rwa [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt]))
  have hη0_ne : η 0 m ≠ 0 := fun h0 ↦ by
    rcases ho_ne with ⟨z, hz⟩
    have hz_eq : z = basisVec m := mem_singleton_iff.mp (ho_sub hz)
    subst hz_eq
    rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    have hpr := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m_dim) m).continuous
    have hz_m : MapClusterPt (basisVec m m) atTop (fun t ↦ η t m) :=
      mapClusterPt_iff_frequently.mpr fun V hV ↦
        (mapClusterPt_iff_frequently.mp hz) _ (hpr.continuousAt.preimage_mem_nhds hV)
    have ht0 : Tendsto (fun t ↦ η t m) atTop (𝓝 0) := tendsto_const_nhds.congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (simplexVF_coord_zero hη h0 t (hIci ht)).symm)
    simpa using eq_of_mapClusterPt_of_tendsto' hz_m ht0
  let u : ℝ → ℝ := fun t ↦ (η t m) ^ 2
  let g : ℝ → ℝ := fun t ↦ 1 - ‖η t‖ ^ 2 + ∑ q : Fin m_dim, M q m * (η t q) ^ 2
  have hu_deriv : ∀ t ∈ univ, HasDerivAt u ((2 * g t) * u t) t := fun t _ ↦ by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m_dim) m).hasFDerivAt.comp_hasDerivAt t
      (hη.2.2.2 t (hJ_univ ▸ mem_univ t))).pow 2).congr_deriv ?_
    change (2 : ℕ) * (η t m) ^ (2 - 1) * simplexVF M (η t) m = (2 * g t) * u t
    simp only [simplexVF_apply, g, u]; ring
  have hg_cont : ContinuousOn (fun t ↦ 2 * g t) univ := Continuous.continuousOn <|
    continuous_const.mul ((continuous_const.sub (hη_cont.norm.pow 2)).add
      (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m_dim) q).continuous.comp hη_cont).pow 2)))
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ pos_of_hasDerivAt_eq_mul ordConnected_univ
    (mem_univ _) hg_cont hu_deriv (sq_pos_of_ne_zero hη0_ne) t (mem_univ t)
  have hg_bot : Tendsto g atBot (𝓝 (M i m)) := by
    let G : EuclideanSpace ℝ (Fin m_dim) → ℝ :=
      fun x ↦ 1 - ‖x‖ ^ 2 + ∑ q : Fin m_dim, M q m * (x q) ^ 2
    have hG_cont : Continuous G := (continuous_const.sub (continuous_norm.pow 2)).add
      (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m_dim) q).continuous.pow 2))
    have hGi : G (basisVec i) = M i m := by
      dsimp only [G]
      rw [norm_sq_basisVec, sub_self, zero_add,
        Finset.sum_eq_single i (fun _ _ hqi ↦ by simp [hqi])
          (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]
      simp
    have hcomp : Tendsto (fun t ↦ G (η t)) atBot (𝓝 (G (basisVec i))) :=
      hG_cont.continuousAt.tendsto.comp hbot
    rw [hGi] at hcomp; exact hcomp
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    (hg_bot.eventually (Iio_mem_nhds (by linarith : M i m < M i m / 2)))
  let v : ℝ → ℝ := fun s ↦ Real.log (u (T₀ - s))
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (-2 * g (T₀ - s)) s := fun s ↦ by
    have hd := (Real.hasDerivAt_log (hu_pos (T₀ - s)).ne').comp s
      ((hu_deriv (T₀ - s) (mem_univ _)).comp s ((hasDerivAt_id' s).const_sub T₀))
    refine hd.congr_deriv ?_
    have hne : u (T₀ - s) ≠ 0 := (hu_pos (T₀ - s)).ne'; field_simp [hne]
  have hv_ge : ∀ s ≥ 0, v 0 + (-M i m) * s ≤ v s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope v _ hs_pos
        (fun r _ ↦ (hv_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hv_deriv r)
      have hgξ : g (T₀ - ξ) ≤ M i m / 2 := (hT₀ (T₀ - ξ) (by linarith [hξ.1])).le
      have hslope : -M i m ≤ (v s - v 0) / (s - 0) := hmv ▸ (by linarith)
      rw [sub_zero] at hslope; linarith [(le_div_iff₀ hs_pos).mp hslope]
  have hu_bot : Tendsto u atBot (𝓝 0) := by
    have hm := (EuclideanSpace.proj (𝕜 := ℝ) (ι :=
      Fin m_dim) m).continuous.continuousAt.tendsto.comp
      hbot
    simpa [u, him.symm] using hm.pow 2
  have hv_top : Tendsto v atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hv_ge)
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (neg_pos.mpr him_neg) tendsto_id))
  obtain ⟨s, hs_big, hs_small⟩ := ((hv_top.eventually (eventually_gt_atTop (0 : ℝ))).and
    ((hu_bot.comp (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)).eventually
      (Iio_mem_nhds one_pos))).exists
  have hlog_neg : v s < 0 := Real.log_neg (hu_pos (T₀ - s)) hs_small
  linarith

/-- **Non-existence of heteroclinic connections inside any `{0, 1}`-copy slice**
(`paper1_revision.tex:877`): inside the `c`-slice
`{x | superProj x = basisVec j ∧ ∀ l ≠ j, ∀ q, x (Sum.inr ⟨l, q⟩) = c l q}`,
when `i ≠ m`, `α j i m < 0`, `0 < ε ≤ 2`, `∀ l, a l l = 0`, and `hc`, no maximal integral curve
of `simplexSimplexHeteroclinicVF a α ε` satisfies
`(trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ extSubEqSet j c i ∧
  (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubEqSet j c m`. -/
theorem simplexSimplexHeteroclinicVF_not_sub_heteroclinic_in_slice_copy {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (j : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l q, c l q = 0 ∨ c l q = 1)
    {i m : Fin (n j)} (him : i ≠ m) (him_neg : α j i m < 0) :
    ∀ J γ, IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ →
      superProj (γ 0) = basisVec j →
      (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
      ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ extSubEqSet j c i ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubEqSet j c m) := by
  intro J γ hmax hsup0 hsub0 ⟨⟨za, hza⟩, ha_sub, ⟨zo, hzo⟩, ho_sub⟩
  obtain ⟨-, hη_ic, hlim_o, hlim_a⟩ := extSlice_traj_props ha α hε0 hε2 j c hc hmax.1 hsup0 hsub0
  let η : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ subProj (γ t) j
  have hinj := (isometry_iff_dist_eq.mpr (dist_extSliceEmbed (N := N) (n := n) j c)).injective
  have ha_ne : (trajAlphaLimit J η).Nonempty := by
    rw [hlim_a] at hza; rcases hza with ⟨y, hy, _⟩; exact ⟨y, hy⟩
  have ho_ne : (trajOmegaLimit J η).Nonempty := by
    rw [hlim_o] at hzo; rcases hzo with ⟨y, hy, _⟩; exact ⟨y, hy⟩
  exact simplexVF_not_heteroclinic_of_neg him him_neg hη_ic ha_ne
    (fun y hy ↦ mem_singleton_iff.mpr <| hinj (mem_extSubEqSet_iff_eq.mp
      (ha_sub (hlim_a ▸ ⟨y, hy, rfl⟩))))
    ho_ne
    (fun y hy ↦ mem_singleton_iff.mpr <| hinj (mem_extSubEqSet_iff_eq.mp
      (ho_sub (hlim_o ▸ ⟨y, hy, rfl⟩))))

end LowerLevelCopyRealization

end Papers.arxiv_2603_06157
