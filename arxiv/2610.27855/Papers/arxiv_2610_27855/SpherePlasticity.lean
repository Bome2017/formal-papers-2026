module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olesia Zavarzina,
   "Plasticity of the unit sphere of the space $c_0$", arXiv:2610.27855,
   https://arxiv.org/abs/2610.27855v1. Original paper copyright (c) 2026 Olesia Zavarzina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2610_27855.CoordinateSigns
public import PaperLib.Analysis.Normed.Plasticity

/-!
# Expand-Contract Plasticity of the Unit Sphere of $c_0$

This module formalizes Section 3 and the main theorem of Olesia Zavarzina, "Plasticity of the
unit sphere of the space $c_0$" (`arXiv:2610.27855v1`), establishing that every bijective
non-expansive (`1`-Lipschitz) self-map of the unit sphere `Metric.sphere (0 : C₀(I, ℝ)) 1` over a
discrete index type `I` (and in particular of the classical real sequence space $c_0$, corresponding
to `I = ℕ`) is a signed coordinate permutation isometry and hence an isometry.

## Main declarations

* `normalizedSphereMap_apply_eq_of_abs_eq_one`: any coordinate of `x` with modulus `1` is fixed by
  $\widetilde{F} = G^{-1} \circ F$.
* `eqOn_unitSupportSphere_normalizedSphereMap`: Lemma 3.1, showing that
  $\widetilde{F}$ restricts to the identity on the subset $K$ (`unitSupportSphere I`) of finitely
  supported unit-sphere vectors whose nonzero coordinates all have modulus `1`.
* `normalizedSphereMap_apply_eq_of_eq_of_ne_of_abs_lt`: Lemma 3.2, showing
  that if `x` and `y` differ in at most one coordinate `i` with `|y i| < |x i|` and
  $\widetilde{F}(x) = x$, then $\widetilde{F}(y)^i = y^i$.
* `normalizedSphereMap_eq_id`: Theorem 3.1, proving $\widetilde{F}(x) = x$ for every
  `x : Metric.sphere (0 : C₀(I, ℝ)) 1` by induction on the number of sub-unit support coordinates on
  $S_{c_0}^*$ followed by density and continuity.
* `eq_signedPermSphere_of_bijective_lipschitzWith_one`: exact factorization $F = G$ of any
  bijective non-expansive self-map of the unit sphere of `C₀(I, ℝ)` as a signed coordinate
  permutation isometry.
* `isPlastic_unitSphere_zeroAtInfty` and `isPlastic_unitSphere_c0`: expand-contract plasticity of
  the unit sphere of `C₀(I, ℝ)` for any discrete index type `I` and of the classical sequence space
  `C₀(ℕ, ℝ)`.
* `exists_nonidentity_bijective_lipschitzWith_one_c0`: concrete non-trivial signed coordinate
  permutation witness on the unit sphere of `C₀(ℕ, ℝ)`.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Papers.arxiv_2610_27855

section ReducedMapIdentity

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- If `x` lies on the unit sphere of `C₀(I, ℝ)` and `|x i| = 1`, then the reduced self-map
`F̃ = normalizedSphereMap F σ α hα` fixes the `i`-th coordinate: `(F̃ x) i = x i`. -/
theorem normalizedSphereMap_apply_eq_of_abs_eq_one
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (i : I) (hxi : |x.1 i| = 1) :
    (normalizedSphereMap F σ α hα x).1 i = x.1 i := by
  classical
  let ft := normalizedSphereMap F σ α hα
  have hyi_le : |(ft x).1 i| ≤ 1 := by
    simpa [ft, hxi] using abs_normalizedSphereMap_apply_le hbij hlip hα hperm x i
  have hyi_abs : |(ft x).1 i| = 1 := by
    by_contra hne
    have hyi_lt : |(ft x).1 i| < 1 := lt_of_le_of_ne hyi_le hne
    let ε : ℝ := (1 - |(ft x).1 i|) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hε_lt_one : ε < 1 := by
      have habs_nn : 0 ≤ |(ft x).1 i| := abs_nonneg _
      dsimp only [ε]
      linarith
    let x' : C₀(I, ℝ) := (1 - ε) • x.1 + single i (ε * x.1 i)
    have hx'_self : x' i = x.1 i := by
      dsimp only [x']
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp only [single_apply, ↓reduceIte]
      ring
    have hx'_ne : ∀ j : I, j ≠ i → x' j = (1 - ε) * x.1 j := by
      intro j hji
      dsimp only [x']
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp only [single_apply, hji, ↓reduceIte, add_zero]
    have hx'_norm : ‖x'‖ = 1 := by
      refine le_antisymm ((norm_le zero_le_one).2 fun j ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        by_cases hji : j = i
        · subst hji
          rw [hx'_self, hxi]
        · rw [hx'_ne j hji, abs_mul, abs_of_pos (by linarith)]
          nlinarith [abs_apply_le_one x j]
      · have hle := norm_coe_le_norm x' i
        rw [Real.norm_eq_abs, hx'_self, hxi] at hle
        exact hle
    let xtilde : Metric.sphere (0 : C₀(I, ℝ)) 1 := ⟨x', mem_sphere_zero_iff_norm.mpr hx'_norm⟩
    have hdist_x : dist x xtilde ≤ ε := by
      rw [sphere_dist_eq_norm_sub, norm_le hε_pos.le]
      intro j
      rw [Real.norm_eq_abs, _root_.sub_apply]
      by_cases hji : j = i
      · subst hji
        change |x.1 j - x' j| ≤ ε
        rw [hx'_self, sub_self, abs_zero]
        exact hε_pos.le
      · change |x.1 j - x' j| ≤ ε
        rw [hx'_ne j hji, show x.1 j - (1 - ε) * x.1 j = ε * x.1 j by ring,
          abs_mul, abs_of_pos hε_pos]
        nlinarith [abs_apply_le_one x j]
    have hlip_ft := normalizedSphereMap_lipschitzWith_one hlip σ α hα
    have hdist_ft : dist (ft x) (ft xtilde) ≤ ε := by
      have h := hlip_ft.dist_le_mul x xtilde
      rw [NNReal.coe_one, one_mul] at h
      exact h.trans hdist_x
    obtain ⟨j₀, hj₀⟩ := exists_abs_apply_eq_one (ft xtilde)
    by_cases hj₀i : j₀ = i
    · subst hj₀i
      have hdiff : |(ft x).1 j₀ - (ft xtilde).1 j₀| ≤ ε :=
        (abs_sub_apply_le_dist (ft x) (ft xtilde) j₀).trans hdist_ft
      have htri : |(ft xtilde).1 j₀| - |(ft x).1 j₀| ≤ |(ft x).1 j₀ - (ft xtilde).1 j₀| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      dsimp only [ε] at hdiff
      linarith
    · have hle_j₀ : |(ft xtilde).1 j₀| ≤ |xtilde.1 j₀| :=
        abs_normalizedSphereMap_apply_le hbij hlip hα hperm xtilde j₀
      change |(ft xtilde).1 j₀| ≤ |x' j₀| at hle_j₀
      rw [hj₀, hx'_ne j₀ hj₀i, abs_mul, abs_of_pos (by linarith)] at hle_j₀
      nlinarith [abs_apply_le_one x j₀]
  have hsign := sign_mul_sign_normalizedSphereMap_apply_nonneg hα hperm x i
  rcases abs_eq (zero_le_one' ℝ) |>.mp hxi with h1 | h1 <;>
    rcases abs_eq (zero_le_one' ℝ) |>.mp hyi_abs with h2 | h2
  · exact h2.trans h1.symm
  · dsimp only [ft] at h2
    rw [h1, h2, Real.sign_one, Real.sign_of_neg (by norm_num)] at hsign
    norm_num at hsign
  · dsimp only [ft] at h2
    rw [h1, h2, Real.sign_of_neg (by norm_num), Real.sign_one] at hsign
    norm_num at hsign
  · exact h2.trans h1.symm

/-- The reduced self-map `F̃ = normalizedSphereMap F σ α hα` acts as the identity on the subset `K`
(`unitSupportSphere I`) of finitely supported unit-sphere elements whose nonzero coordinates all
have modulus `1`. -/
theorem eqOn_unitSupportSphere_normalizedSphereMap
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0))) :
    Set.EqOn (normalizedSphereMap F σ α hα) id (unitSupportSphere I) := by
  intro x hx
  ext j
  by_cases hj : x.1 j = 0
  · rw [normalizedSphereMap_apply_eq_zero hα hperm x hj, id_eq, hj]
  · have habs1 : |x.1 j| = 1 :=
      mem_unitSupportSphere_iff_forall_support.mp hx j (Function.mem_support.mpr hj)
    rw [normalizedSphereMap_apply_eq_of_abs_eq_one hbij hlip hα hperm x j habs1, id_eq]

private lemma normalizedSphereMap_apply_eq_of_eq_of_ne_of_abs_lt_of_mul_nonneg
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    {x y : Metric.sphere (0 : C₀(I, ℝ)) 1} {i : I}
    (heq : ∀ j : I, j ≠ i → x.1 j = y.1 j)
    (hlt : |y.1 i| < |x.1 i|) (hmul : 0 ≤ x.1 i * y.1 i)
    (hfix : normalizedSphereMap F σ α hα x = x) :
    (normalizedSphereMap F σ α hα y).1 i = y.1 i := by
  let fy := normalizedSphereMap F σ α hα y
  have hdist_xy : dist x y = |x.1 i - y.1 i| := by
    rw [sphere_dist_eq_norm_sub]
    refine le_antisymm ((norm_le (abs_nonneg _)).2 fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, _root_.sub_apply]
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · rw [heq j hji, sub_self, abs_zero]
        exact abs_nonneg _
    · have hle := norm_coe_le_norm (x.1 - y.1) i
      rw [Real.norm_eq_abs, _root_.sub_apply] at hle
      exact hle
  have hlip_ft := normalizedSphereMap_lipschitzWith_one hlip σ α hα
  have hcoord_le : |x.1 i - fy.1 i| ≤ |x.1 i - y.1 i| := by
    have h1 := abs_sub_apply_le_dist x fy i
    have h2 : dist x fy ≤ dist x y := by
      have h := hlip_ft.dist_le_mul x y
      rw [hfix, NNReal.coe_one, one_mul] at h
      exact h
    exact h1.trans (h2.trans_eq hdist_xy)
  have habs_fy : |fy.1 i| ≤ |y.1 i| :=
    abs_normalizedSphereMap_apply_le hbij hlip hα hperm y i
  rcases lt_trichotomy (x.1 i) 0 with hx_neg | hx_zero | hx_pos
  · have hy_nonpos : y.1 i ≤ 0 := nonpos_of_mul_nonneg_right hmul hx_neg
    rcases lt_or_eq_of_le hy_nonpos with hy_neg | hy_zero
    · have hfy_nonpos : fy.1 i ≤ 0 := normalizedSphereMap_apply_nonpos hα hperm y hy_neg
      rw [abs_of_neg hx_neg, abs_of_neg hy_neg] at hlt
      rw [abs_of_nonpos hfy_nonpos, abs_of_neg hy_neg] at habs_fy
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)] at hcoord_le
      linarith
    · rw [hy_zero]
      exact normalizedSphereMap_apply_eq_zero hα hperm y hy_zero
  · rw [hx_zero, abs_zero] at hlt
    exact absurd hlt (not_lt_of_ge (abs_nonneg _))
  · have hy_nonneg : 0 ≤ y.1 i := nonneg_of_mul_nonneg_right hmul hx_pos
    rcases eq_or_lt_of_le hy_nonneg with hy_zero | hy_pos
    · rw [← hy_zero]
      exact normalizedSphereMap_apply_eq_zero hα hperm y hy_zero.symm
    · have hfy_nonneg : 0 ≤ fy.1 i := normalizedSphereMap_apply_nonneg hα hperm y hy_pos
      rw [abs_of_pos hx_pos, abs_of_pos hy_pos] at hlt
      rw [abs_of_nonneg hfy_nonneg, abs_of_pos hy_pos] at habs_fy
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at hcoord_le
      linarith

private lemma eqOn_finiteSupportSphere_normalizedSphereMap
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0))) :
    Set.EqOn (normalizedSphereMap F σ α hα) id (finiteSupportSphere I) := by
  classical
  have hind : ∀ (m : ℕ) (S : Finset I) (x : Metric.sphere (0 : C₀(I, ℝ)) 1),
      Function.support (x.1 : I → ℝ) ⊆ (S : Set I) →
      (S.filter (fun k ↦ |x.1 k| < 1)).card = m →
      normalizedSphereMap F σ α hα x = x := by
    intro m
    induction m with
    | zero =>
      intro S x hsupp hcard
      have hx_unit : x ∈ unitSupportSphere I := by
        rw [mem_unitSupportSphere_iff_forall_support]
        intro j hj
        have hjS : j ∈ S := Finset.mem_coe.mp (hsupp hj)
        have hnotlt : ¬(|x.1 j| < 1) := by
          intro hlt
          have hmem : j ∈ S.filter (fun k ↦ |x.1 k| < 1) :=
            Finset.mem_filter.mpr ⟨hjS, hlt⟩
          have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        exact le_antisymm (abs_apply_le_one x j) (not_lt.mp hnotlt)
      exact eqOn_unitSupportSphere_normalizedSphereMap hbij hlip hα hperm hx_unit
    | succ d ih =>
      intro S x hsupp hcard
      ext j
      by_cases hj0 : x.1 j = 0
      · rw [normalizedSphereMap_apply_eq_zero hα hperm x hj0, hj0]
      · by_cases hj1 : |x.1 j| = 1
        · exact normalizedSphereMap_apply_eq_of_abs_eq_one hbij hlip hα hperm x j hj1
        · have hj_lt : |x.1 j| < 1 := lt_of_le_of_ne (abs_apply_le_one x j) hj1
          have hjS : j ∈ S := Finset.mem_coe.mp (hsupp (Function.mem_support.mpr hj0))
          let z' : C₀(I, ℝ) := x.1 + single j (Real.sign (x.1 j) - x.1 j)
          have hz'_self : z' j = Real.sign (x.1 j) := by
            dsimp only [z']
            rw [FunLike.coe_add, Pi.add_apply]
            simp only [single_apply, ↓reduceIte]
            ring
          have hz'_ne : ∀ k : I, k ≠ j → z' k = x.1 k := by
            intro k hkj
            dsimp only [z']
            rw [FunLike.coe_add, Pi.add_apply]
            simp only [single_apply, hkj, ↓reduceIte, add_zero]
          have hsign_abs : |Real.sign (x.1 j)| = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (x.1 j) hj0 with hs | hs <;> simp [hs]
          have hz'_norm : ‖z'‖ = 1 := by
            refine le_antisymm ((norm_le zero_le_one).2 fun k ↦ ?_) ?_
            · rw [Real.norm_eq_abs]
              by_cases hkj : k = j
              · subst hkj; rw [hz'_self, hsign_abs]
              · rw [hz'_ne k hkj]; exact abs_apply_le_one x k
            · have hle := norm_coe_le_norm z' j
              rw [Real.norm_eq_abs, hz'_self, hsign_abs] at hle
              exact hle
          let z : Metric.sphere (0 : C₀(I, ℝ)) 1 := ⟨z', mem_sphere_zero_iff_norm.mpr hz'_norm⟩
          have hz_supp : Function.support (z.1 : I → ℝ) ⊆ (S : Set I) := by
            intro k hk
            by_cases hkj : k = j
            · subst hkj; exact Finset.mem_coe.mpr hjS
            · apply hsupp
              rw [Function.mem_support] at hk ⊢
              change z' k ≠ 0 at hk
              rwa [hz'_ne k hkj] at hk
          have hfilter_eq :
              S.filter (fun k ↦ |z.1 k| < 1) = (S.filter (fun k ↦ |x.1 k| < 1)).erase j := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_erase]
            by_cases hkj : k = j
            · subst hkj
              change (k ∈ S ∧ |z' k| < 1) ↔ k ≠ k ∧ k ∈ S ∧ |x.1 k| < 1
              rw [hz'_self, hsign_abs]
              simp
            · change (k ∈ S ∧ |z' k| < 1) ↔ k ≠ j ∧ k ∈ S ∧ |x.1 k| < 1
              rw [hz'_ne k hkj]
              exact ⟨fun h ↦ ⟨hkj, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩
          have hcard_z : (S.filter (fun k ↦ |z.1 k| < 1)).card = d := by
            rw [hfilter_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hjS, hj_lt⟩), hcard]
            omega
          have hz_fix : normalizedSphereMap F σ α hα z = z := ih S z hz_supp hcard_z
          have hmul_nonneg : 0 ≤ z.1 j * x.1 j := by
            change 0 ≤ z' j * x.1 j
            rw [hz'_self]
            exact Real.sign_mul_nonneg (x.1 j)
          have hlt_zx : |x.1 j| < |z.1 j| := by
            change |x.1 j| < |z' j|
            rw [hz'_self, hsign_abs]
            exact hj_lt
          exact normalizedSphereMap_apply_eq_of_eq_of_ne_of_abs_lt_of_mul_nonneg
            hbij hlip hα hperm (fun k hkj ↦ hz'_ne k hkj) hlt_zx hmul_nonneg hz_fix
  intro x hx
  have hfin := mem_finiteSupportSphere_iff.mp hx
  exact hind _ hfin.toFinset x (fun _ hk ↦ Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hk)) rfl

/-- Main theorem of Section 3: for every bijective `1`-Lipschitz self-map `F` of the unit sphere
of `C₀(I, ℝ)` and adapted signed coordinate permutation `(σ, α)`, the reduced self-map
`F̃ = normalizedSphereMap F σ α hα` is the identity on the entire unit sphere. -/
theorem normalizedSphereMap_eq_id
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    normalizedSphereMap F σ α hα x = x := by
  have hfin_eq := eqOn_finiteSupportSphere_normalizedSphereMap hbij hlip hα hperm
  have hlip_ft := normalizedSphereMap_lipschitzWith_one hlip σ α hα
  rw [← dist_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  obtain ⟨z, hzx, hz_mem⟩ := Metric.dense_iff.mp dense_finiteSupportSphere x (ε / 2) (by linarith)
  have hdist_zx : dist z x < ε / 2 := Metric.mem_ball.mp hzx
  have h1 : dist (normalizedSphereMap F σ α hα x) (normalizedSphereMap F σ α hα z) ≤ dist x z := by
    have h := hlip_ft.dist_le_mul x z
    simpa only [NNReal.coe_one, one_mul] using h
  have h2 : normalizedSphereMap F σ α hα z = z := hfin_eq hz_mem
  have htri : dist (normalizedSphereMap F σ α hα x) x ≤
      dist (normalizedSphereMap F σ α hα x) (normalizedSphereMap F σ α hα z) +
        dist (normalizedSphereMap F σ α hα z) x := dist_triangle _ _ _
  rw [h2] at h1 htri
  rw [dist_comm x z] at h1
  linarith

/-- Single-coordinate rigidity for `F̃ = normalizedSphereMap F σ α hα`: if `x` and `y` differ in at
most one coordinate `i` with `|y i| < |x i|` and `F̃(x) = x`, then `F̃(y)^i = y^i`. -/
theorem normalizedSphereMap_apply_eq_of_eq_of_ne_of_abs_lt
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    {x y : Metric.sphere (0 : C₀(I, ℝ)) 1} {i : I}
    (heq : ∀ j : I, j ≠ i → x.1 j = y.1 j)
    (hlt : |y.1 i| < |x.1 i|)
    (hfix : normalizedSphereMap F σ α hα x = x) :
    (normalizedSphereMap F σ α hα y).1 i = y.1 i := by
  by_cases hmul : 0 ≤ x.1 i * y.1 i
  · exact normalizedSphereMap_apply_eq_of_eq_of_ne_of_abs_lt_of_mul_nonneg
      hbij hlip hα hperm heq hlt hmul hfix
  · rw [normalizedSphereMap_eq_id hbij hlip hα hperm y]

end ReducedMapIdentity

section MainTheorem

/-- Factorization of every bijective non-expansive self-map of the unit sphere of `C₀(I, ℝ)` as a
signed coordinate permutation isometry `signedPermSphere σ α hα`. -/
theorem eq_signedPermSphere_of_bijective_lipschitzWith_one
    {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F) :
    ∃ (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1),
      F = signedPermSphere σ α hα := by
  obtain ⟨σ, α, hα, hperm⟩ := exists_perm_sign_of_bijective_lipschitzWith_one hbij hlip
  refine ⟨σ, α, hα, funext fun x ↦ ?_⟩
  have hfid := normalizedSphereMap_eq_id hbij hlip hα hperm x
  rw [normalizedSphereMap_def, IsometryEquiv.symm_apply_eq] at hfid
  exact hfid

/-- Expand-contract plasticity of the unit sphere of `C₀(I, ℝ)` for any discrete index type `I`:
every bijective non-expansive (`1`-Lipschitz) self-map of `Metric.sphere (0 : C₀(I, ℝ)) 1` is an
isometry. -/
theorem isPlastic_unitSphere_zeroAtInfty
    (I : Type*) [TopologicalSpace I] [DiscreteTopology I] :
    Metric.IsExpandContractPlastic (Metric.sphere (0 : C₀(I, ℝ)) 1) := by
  rw [Metric.isExpandContractPlastic_def]
  intro F hbij hlip
  obtain ⟨σ, α, hα, rfl⟩ := eq_signedPermSphere_of_bijective_lipschitzWith_one hbij hlip
  exact (signedPermSphere σ α hα).isometry

/-- Main theorem of Zavarzina (`arXiv:2610.27855`): the unit sphere of the classical real sequence
space $c_0$ (`C₀(ℕ, ℝ)`) is expand-contract plastic. -/
theorem isPlastic_unitSphere_c0 :
    Metric.IsExpandContractPlastic (Metric.sphere (0 : C₀(ℕ, ℝ)) 1) :=
  isPlastic_unitSphere_zeroAtInfty ℕ

/-- Non-triviality witness on the unit sphere of `C₀(ℕ, ℝ)`: swapping coordinates `0` and `1` and
flipping the sign of coordinate `0` gives a non-identity bijective `1`-Lipschitz self-map of
`Metric.sphere (0 : C₀(ℕ, ℝ)) 1`, which is therefore an isometry by `isPlastic_unitSphere_c0`. -/
theorem exists_nonidentity_bijective_lipschitzWith_one_c0 :
    ∃ F : Metric.sphere (0 : C₀(ℕ, ℝ)) 1 → Metric.sphere (0 : C₀(ℕ, ℝ)) 1,
      F ≠ id ∧ Function.Bijective F ∧ LipschitzWith 1 F ∧ Isometry F := by
  let α : ℕ → ℝ := fun n ↦ if n = 0 then -1 else 1
  have hα : ∀ n : ℕ, α n = 1 ∨ α n = -1 := fun n ↦ by
    dsimp only [α]
    split_ifs <;> simp
  let G := signedPermSphere (Equiv.swap (0 : ℕ) 1) α hα
  refine ⟨G, ?_, G.bijective, G.isometry.lipschitzWith,
    isPlastic_unitSphere_c0.isometry G.bijective G.isometry.lipschitzWith⟩
  intro hG
  have h0 : (G (basisSphere 0)).1 1 = (basisSphere (0 : ℕ)).1 1 := congr(($hG (basisSphere 0)).1 1)
  have hG0 : (G (basisSphere 0)).1 1 = -1 := by
    simp [G, α]
  rw [hG0, basisSphere_apply_of_ne (by decide)] at h0
  norm_num at h0

end MainTheorem

end arxiv_2610_27855

end Papers
