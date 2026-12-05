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

public import Papers.arxiv_2610_27855.Defs
public import Mathlib.Basic.Real.Sign

/-!
# Coordinate Permutations and Sign-Preserving Reductions on the Unit Sphere of $c_0$

This module formalizes Section 2 of Olesia Zavarzina, "Plasticity of the unit sphere of the space
$c_0$", characterizing antipodal signed basis pairs via unit-ball coverings of the unit sphere of
`C₀(I, ℝ)`, extracting the coordinate bijection $\sigma$ and sign family $\alpha : I \to \{-1, 1\}$
induced by any bijective non-expansive self-map $F$, and establishing the coordinate-wise sign and
modulus bounds for the reduced self-map $\widetilde{F} = G^{-1} \circ F$.

## Main declarations

* `two_ball_cover_sphere_iff`: characterization of antipodal signed basis pairs
  `p ∈ signedBasisSet I` and `q = -p` by the unit-ball covering property
  `∀ x, dist x p ≤ 1 ∨ dist x q ≤ 1` on `Metric.sphere (0 : C₀(I, ℝ)) 1`.
* `mapsTo_signedBasisSet_of_bijective_lipschitzWith_one` and `map_neg_of_mem_signedBasisSet`:
  invariance of `signedBasisSet I` and antipodality on `signedBasisSet I` under bijective
  `1`-Lipschitz self-maps.
* `exists_perm_sign_of_bijective_lipschitzWith_one`: extraction of a bijection `σ : I ≃ I` and sign
  sequence `α : I → ℝ` (`α n ∈ {1, -1}`) governing the zeros and signs of `F x` along `σ`.
* `normalizedSphereMap`, `normalizedSphereMap_def`, `normalizedSphereMap_bijective`,
  `normalizedSphereMap_lipschitzWith_one`, `eqOn_signedBasisSet_normalizedSphereMap`: the reduced
  self-map `F̃ = (signedPermSphere σ α hα).symm ∘ F` fixing `signedBasisSet I` pointwise.
* `normalizedSphereMap_apply_eq_zero`, `normalizedSphereMap_apply_nonpos`,
  `normalizedSphereMap_apply_nonneg`, `normalizedSphereMap_symm_apply_neg`,
  `normalizedSphereMap_symm_apply_pos`: coordinate-wise zero and sign preservation for `F̃` and
  `F̃⁻¹`.
* `abs_normalizedSphereMap_apply_le` and `sign_mul_sign_normalizedSphereMap_apply_nonneg`:
  coordinate-wise modulus contraction `|(F̃ x) k| ≤ |x k|` and sign agreement
  `0 ≤ Real.sign (x k) * Real.sign ((F̃ x) k)`.

## Source correspondence

* Section 2, Lemma `\label{linf1}` (`main.tex`, lines 123–143): `two_ball_cover_sphere_iff`.
* Section 2, Lemma `\label{linf2}` (`main.tex`, lines 147–153):
  `mapsTo_signedBasisSet_of_bijective_lipschitzWith_one`, `map_neg_of_mem_signedBasisSet`.
* Section 2, Lemma `\label{c0_step0}` (`main.tex`, lines 157–199):
  `exists_perm_sign_of_bijective_lipschitzWith_one`.
* Section 2, Reduction to $\widetilde{F} = G^{-1} \circ F$ (`main.tex`, lines 201–206):
  `normalizedSphereMap`, `normalizedSphereMap_bijective`, `normalizedSphereMap_lipschitzWith_one`,
  `eqOn_signedBasisSet_normalizedSphereMap`.
* Section 2, Lemma `\label{c0_step1}` (`main.tex`, lines 207–214):
  `normalizedSphereMap_apply_eq_zero`, `normalizedSphereMap_apply_nonpos`,
  `normalizedSphereMap_apply_nonneg`.
* Section 2, Lemma `\label{c0_step1a}` (`main.tex`, lines 215–217):
  `normalizedSphereMap_symm_apply_neg`, `normalizedSphereMap_symm_apply_pos`.
* Section 2, Lemma `\label{linf7}` (`main.tex`, lines 220–236):
  `abs_normalizedSphereMap_apply_le`, `sign_mul_sign_normalizedSphereMap_apply_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27855

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

section CoveringCharacterization

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]

private lemma dist_le_one_basisSphere_or_neg (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I) :
    dist x (basisSphere n) ≤ 1 ∨ dist x (-basisSphere n) ≤ 1 := by
  by_cases hxn : 0 ≤ x.1 n
  · left
    rw [sphere_dist_eq_norm_sub, norm_le zero_le_one]
    intro j
    rw [Real.norm_eq_abs, _root_.sub_apply]
    by_cases hj : j = n
    · subst hj
      have hxle : x.1 j ≤ 1 := (le_abs_self _).trans (abs_apply_le_one x j)
      rw [basisSphere_apply_self, abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    · rw [basisSphere_apply_of_ne hj, sub_zero]
      exact abs_apply_le_one x j
  · right
    push Not at hxn
    rw [sphere_dist_eq_norm_sub, norm_le zero_le_one]
    intro j
    rw [Real.norm_eq_abs, _root_.sub_apply]
    by_cases hj : j = n
    · subst hj
      have hxge : -1 ≤ x.1 j := neg_le_of_abs_le (abs_apply_le_one x j)
      have hneg : (-basisSphere j).1 j = -1 := by simp
      rw [hneg, sub_neg_eq_add, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hneg : (-basisSphere n).1 j = 0 := by simp [hj]
      rw [hneg, sub_zero]
      exact abs_apply_le_one x j

private lemma exists_dist_gt_one_of_ne_of_apply_ne_zero
    {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (p q : Metric.sphere (0 : C₀(J, ℝ)) 1) {k l : J} (hkl : k ≠ l)
    (hpk : p.1 k ≠ 0) (hql : q.1 l ≠ 0) :
    ∃ x : Metric.sphere (0 : C₀(J, ℝ)) 1, 1 < dist x p ∧ 1 < dist x q := by
  classical
  let v : C₀(J, ℝ) :=
    (-Real.sign (p.1 k)) • single k (1 : ℝ) + (-Real.sign (q.1 l)) • single l (1 : ℝ)
  have hvk : v k = -Real.sign (p.1 k) := by simp [v, hkl]
  have hvl : v l = -Real.sign (q.1 l) := by simp [v, hkl.symm]
  have hv_other : ∀ j : J, j ≠ k → j ≠ l → v j = 0 := fun j hjk hjl ↦ by simp [v, hjk, hjl]
  have hv_norm : ‖v‖ = 1 := by
    refine le_antisymm ((norm_le zero_le_one).2 fun j ↦ ?_) ?_
    · by_cases hjk : j = k
      · subst hjk
        rw [hvk, Real.norm_eq_abs, abs_neg]
        rcases Real.sign_apply_eq_of_ne_zero (p.1 j) hpk with hs | hs <;> simp [hs]
      · by_cases hjl : j = l
        · subst hjl
          rw [hvl, Real.norm_eq_abs, abs_neg]
          rcases Real.sign_apply_eq_of_ne_zero (q.1 j) hql with hs | hs <;> simp [hs]
        · rw [hv_other j hjk hjl, norm_zero]
          exact zero_le_one
    · have hle := norm_coe_le_norm v k
      rw [hvk, Real.norm_eq_abs, abs_neg] at hle
      rcases Real.sign_apply_eq_of_ne_zero (p.1 k) hpk with hs | hs
      · rw [hs, abs_neg, abs_one] at hle
        exact hle
      · rw [hs, abs_one] at hle
        exact hle
  let x : Metric.sphere (0 : C₀(J, ℝ)) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
  refine ⟨x, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (abs_sub_apply_le_dist x p k)
    change 1 < |v k - p.1 k|
    rw [hvk]
    rcases lt_trichotomy (p.1 k) 0 with hneg | h0 | hpos
    · rw [Real.sign_of_neg hneg, neg_neg, abs_of_pos (by linarith)]
      linarith
    · exact absurd h0 hpk
    · rw [Real.sign_of_pos hpos, abs_of_neg (by linarith)]
      linarith
  · refine lt_of_lt_of_le ?_ (abs_sub_apply_le_dist x q l)
    change 1 < |v l - q.1 l|
    rw [hvl]
    rcases lt_trichotomy (q.1 l) 0 with hneg | h0 | hpos
    · rw [Real.sign_of_neg hneg, neg_neg, abs_of_pos (by linarith)]
      linarith
    · exact absurd h0 hql
    · rw [Real.sign_of_pos hpos, abs_of_neg (by linarith)]
      linarith

private lemma mem_signedBasisSet_of_two_ball_cover
    {p q : Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hcov : ∀ x : Metric.sphere (0 : C₀(I, ℝ)) 1, dist x p ≤ 1 ∨ dist x q ≤ 1) :
    p ∈ signedBasisSet I := by
  rw [mem_signedBasisSet_iff_subsingleton_support]
  intro k hk j hj
  by_contra hkj
  obtain ⟨l, hl⟩ := support_sphere_nonempty q
  have hpk : p.1 k ≠ 0 := Function.mem_support.mp hk
  have hpj : p.1 j ≠ 0 := Function.mem_support.mp hj
  have hql : q.1 l ≠ 0 := Function.mem_support.mp hl
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨x, hxp, hxq⟩ := exists_dist_gt_one_of_ne_of_apply_ne_zero p q (Ne.symm hkj) hpj hql
    rcases hcov x with h1 | h2
    · exact not_lt_of_ge h1 hxp
    · exact not_lt_of_ge h2 hxq
  · obtain ⟨x, hxp, hxq⟩ := exists_dist_gt_one_of_ne_of_apply_ne_zero p q hkl hpk hql
    rcases hcov x with h1 | h2
    · exact not_lt_of_ge h1 hxp
    · exact not_lt_of_ge h2 hxq

/-- Characterization of antipodal signed basis vectors on the unit sphere of `C₀(I, ℝ)`:
every `x` on the unit sphere lies within distance `1` of either `p` or `q` if and only if
`p ∈ signedBasisSet I` and `q = -p`. -/
theorem two_ball_cover_sphere_iff (p q : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    (∀ x : Metric.sphere (0 : C₀(I, ℝ)) 1, dist x p ≤ 1 ∨ dist x q ≤ 1) ↔
      p ∈ signedBasisSet I ∧ q = -p := by
  refine ⟨fun hcov ↦ ?_, ?_⟩
  · have hp : p ∈ signedBasisSet I := mem_signedBasisSet_of_two_ball_cover hcov
    have hq : q ∈ signedBasisSet I :=
      mem_signedBasisSet_of_two_ball_cover fun x ↦ (hcov x).symm
    obtain ⟨n, hn⟩ := mem_signedBasisSet_iff.mp hp
    obtain ⟨m, hm⟩ := mem_signedBasisSet_iff.mp hq
    have hmn : m = n := by
      by_contra hne
      have hpn : p.1 n ≠ 0 := by rcases hn with rfl | rfl <;> simp
      have hqm : q.1 m ≠ 0 := by rcases hm with rfl | rfl <;> simp
      obtain ⟨x, hxp, hxq⟩ := exists_dist_gt_one_of_ne_of_apply_ne_zero p q (Ne.symm hne) hpn hqm
      rcases hcov x with h1 | h2
      · exact not_lt_of_ge h1 hxp
      · exact not_lt_of_ge h2 hxq
    subst hmn
    refine ⟨hp, ?_⟩
    have hne_pq : q ≠ p := by
      intro hqp
      have h2 : dist (-p) p = 2 := by
        rw [sphere_dist_eq_norm_sub]
        have hsub : (-p).1 - p.1 = (-2 : ℝ) • p.1 := by
          ext j
          simp [sub_eq_add_neg, two_mul]
        rw [hsub, norm_smul, Real.norm_eq_abs, sphere_norm_eq_one]
        norm_num
      rcases hcov (-p) with h1 | h1
      · linarith
      · rw [hqp] at h1
        linarith
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
    · exact absurd rfl hne_pq
    · rfl
    · exact (neg_neg _).symm
    · exact absurd rfl hne_pq
  · rintro ⟨hp, rfl⟩ x
    obtain ⟨n, rfl | rfl⟩ := mem_signedBasisSet_iff.mp hp
    · exact dist_le_one_basisSphere_or_neg x n
    · rw [neg_neg]
      exact (dist_le_one_basisSphere_or_neg x n).symm

/-- Every bijective `1`-Lipschitz self-map `F` of the unit sphere of `C₀(I, ℝ)` maps
`signedBasisSet I` into itself and satisfies `F (-x) = -F x` for all `x ∈ signedBasisSet I`. -/
theorem mapsTo_signedBasisSet_and_map_neg_of_bijective_lipschitzWith_one
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {x : Metric.sphere (0 : C₀(I, ℝ)) 1} (hx : x ∈ signedBasisSet I) :
    F x ∈ signedBasisSet I ∧ F (-x) = -F x := by
  rw [← two_ball_cover_sphere_iff]
  intro z
  obtain ⟨y, rfl⟩ := hbij.2 z
  have hcov : dist y x ≤ 1 ∨ dist y (-x) ≤ 1 :=
    (two_ball_cover_sphere_iff x (-x)).mpr ⟨hx, rfl⟩ y
  rcases hcov with h1 | h2
  · left
    have hle : dist (F y) (F x) ≤ dist y x := by
      simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul y x
    exact hle.trans h1
  · right
    have hle : dist (F y) (F (-x)) ≤ dist y (-x) := by
      simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul y (-x)
    exact hle.trans h2

/-- A bijective `1`-Lipschitz self-map of the unit sphere of `C₀(I, ℝ)` preserves
`signedBasisSet I`. -/
theorem mapsTo_signedBasisSet_of_bijective_lipschitzWith_one
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F) :
    Set.MapsTo F (signedBasisSet I) (signedBasisSet I) :=
  fun _ hx ↦ (mapsTo_signedBasisSet_and_map_neg_of_bijective_lipschitzWith_one hbij hlip hx).1

/-- A bijective `1`-Lipschitz self-map of the unit sphere of `C₀(I, ℝ)` commutes with negation on
`signedBasisSet I`. -/
theorem map_neg_of_mem_signedBasisSet
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {x : Metric.sphere (0 : C₀(I, ℝ)) 1} (hx : x ∈ signedBasisSet I) :
    F (-x) = -F x :=
  (mapsTo_signedBasisSet_and_map_neg_of_bijective_lipschitzWith_one hbij hlip hx).2

end CoveringCharacterization

section CoordinateSignExtraction

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

private noncomputable def basisControlVec [DecidableEq I]
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I) : Metric.sphere (0 : C₀(I, ℝ)) 1 :=
  if 0 < x.1 n then -basisSphere n else basisSphere n

private lemma cover_by_finiteSupport_or_basisControlVec [DecidableEq I]
    {x : Metric.sphere (0 : C₀(I, ℝ)) 1} (t : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    dist t x ≤ 1 ∨ ∃ n ∈ Function.support (x.1 : I → ℝ), dist t (basisControlVec x n) ≤ 1 := by
  by_cases hex : ∃ n ∈ Function.support (x.1 : I → ℝ), dist t (basisControlVec x n) ≤ 1
  · exact Or.inr hex
  · left
    push Not at hex
    rw [sphere_dist_eq_norm_sub, norm_le zero_le_one]
    intro n
    by_cases hxn : x.1 n = 0
    · rw [Real.norm_eq_abs, _root_.sub_apply, hxn, sub_zero]
      exact abs_apply_le_one t n
    · have hgt : 1 < dist t (basisControlVec x n) := hex n (Function.mem_support.mpr hxn)
      have htn_le := abs_le.mp (abs_apply_le_one t n)
      have hxn_le := abs_le.mp (abs_apply_le_one x n)
      rcases lt_trichotomy (x.1 n) 0 with hneg | h0 | hpos
      · have hctrl : basisControlVec x n = basisSphere n := by
          simp [basisControlVec, not_lt.mpr hneg.le]
        rw [hctrl] at hgt
        have hlt_one : 1 < |t.1 n - 1| := by
          by_contra hle1
          push Not at hle1
          have hdist_le : dist t (basisSphere n) ≤ 1 := by
            rw [sphere_dist_eq_norm_sub, norm_le zero_le_one]
            intro k
            rw [Real.norm_eq_abs, _root_.sub_apply]
            by_cases hkn : k = n
            · subst hkn; simpa [basisSphere_apply_self] using hle1
            · rw [basisSphere_apply_of_ne hkn, sub_zero]
              exact abs_apply_le_one t k
          exact not_lt_of_ge hdist_le hgt
        have htn_neg : t.1 n < 0 := by
          rw [abs_of_nonpos (by linarith)] at hlt_one
          linarith
        rw [Real.norm_eq_abs, _root_.sub_apply, abs_le]
        exact ⟨by linarith, by linarith⟩
      · exact absurd h0 hxn
      · have hctrl : basisControlVec x n = -basisSphere n := by simp [basisControlVec, hpos]
        rw [hctrl] at hgt
        have hlt_one : 1 < |t.1 n + 1| := by
          by_contra hle1
          push Not at hle1
          have hdist_le : dist t (-basisSphere n) ≤ 1 := by
            rw [sphere_dist_eq_norm_sub, norm_le zero_le_one]
            intro k
            rw [Real.norm_eq_abs, _root_.sub_apply]
            by_cases hkn : k = n
            · subst hkn
              have hneg1 : (-basisSphere k).1 k = -1 := by simp
              simpa [hneg1, sub_eq_add_neg] using hle1
            · have hneg0 : (-basisSphere n).1 k = 0 := by simp [hkn]
              rw [hneg0, sub_zero]
              exact abs_apply_le_one t k
          exact not_lt_of_ge hdist_le hgt
        have htn_pos : 0 < t.1 n := by
          rw [abs_of_nonneg (by linarith)] at hlt_one
          linarith
        rw [Real.norm_eq_abs, _root_.sub_apply, abs_le]
        exact ⟨by linarith, by linarith⟩

private lemma finiteSupport_perm_sign_properties [DecidableEq I]
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    (σ₀ : I → I) (hσ₀_inj : Function.Injective σ₀)
    (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hF_basis : ∀ n : I, (F (basisSphere n)).1 = α n • single (σ₀ n) (1 : ℝ))
    {x : Metric.sphere (0 : C₀(I, ℝ)) 1} (hx : x ∈ finiteSupportSphere I) :
    (∀ k : I, k ∉ σ₀ '' Function.support (x.1 : I → ℝ) → (F x).1 k = 0) ∧
      ∀ n ∈ Function.support (x.1 : I → ℝ),
        (x.1 n < 0 → α n * (F x).1 (σ₀ n) ≤ 0) ∧
        (0 < x.1 n → 0 ≤ α n * (F x).1 (σ₀ n)) := by
  have hfin : (Function.support (x.1 : I → ℝ)).Finite := mem_finiteSupportSphere_iff.mp hx
  let S : Finset I := hfin.toFinset
  have hS_iff : ∀ n : I, n ∈ S ↔ n ∈ Function.support (x.1 : I → ℝ) := fun _ ↦ hfin.mem_toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨n, hn⟩ := support_sphere_nonempty x
    exact ⟨n, (hS_iff n).mpr hn⟩
  let v₀ : C₀(I, ℝ) := ∑ n ∈ S, (Real.sign (x.1 n) * α n) • single (σ₀ n) (1 : ℝ)
  have hv₀_perm : ∀ m ∈ S, v₀ (σ₀ m) = Real.sign (x.1 m) * α m := by
    intro m hm
    dsimp only [v₀]
    rw [coe_sum, Finset.sum_apply, Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      have hne : σ₀ m ≠ σ₀ n := fun h ↦ hnm (hσ₀_inj h.symm)
      simp [hne]
    · intro hm_not
      exact absurd hm hm_not
  have hv₀_other : ∀ k : I, k ∉ σ₀ '' Function.support (x.1 : I → ℝ) → v₀ k = 0 := by
    intro k hk
    dsimp only [v₀]
    rw [coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hne : k ≠ σ₀ n := fun h ↦ hk ⟨n, (hS_iff n).mp hn, h.symm⟩
    simp [hne]
  have hF_ctrl : ∀ n ∈ S,
      (F (basisControlVec x n)).1 (σ₀ n) = -(Real.sign (x.1 n) * α n) := by
    intro n hn
    have hxn : x.1 n ≠ 0 := Function.mem_support.mp ((hS_iff n).mp hn)
    dsimp only [basisControlVec]
    split_ifs with hpos
    · rw [map_neg_of_mem_signedBasisSet hbij hlip (basisSphere_mem_signedBasisSet n)]
      simp [hF_basis n, Real.sign_of_pos hpos]
    · have hneg : x.1 n < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxn
      simp [hF_basis n, Real.sign_of_neg hneg]
  have himg_cov : ∀ t : Metric.sphere (0 : C₀(I, ℝ)) 1,
      dist t (F x) ≤ 1 ∨ ∃ n ∈ S, dist t (F (basisControlVec x n)) ≤ 1 := by
    intro t
    obtain ⟨y, rfl⟩ := hbij.2 t
    rcases cover_by_finiteSupport_or_basisControlVec y with h1 | ⟨n, hn, h2⟩
    · left
      have hle : dist (F y) (F x) ≤ dist y x := by
        simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul y x
      exact hle.trans h1
    · right
      refine ⟨n, (hS_iff n).mpr hn, ?_⟩
      have hle : dist (F y) (F (basisControlVec x n)) ≤ dist y (basisControlVec x n) := by
        simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul y (basisControlVec x n)
      exact hle.trans h2
  have hv₀_norm : ‖v₀‖ = 1 := by
    refine le_antisymm ((norm_le zero_le_one).2 fun k ↦ ?_) ?_
    · by_cases hk : k ∈ σ₀ '' Function.support (x.1 : I → ℝ)
      · obtain ⟨m, hm, rfl⟩ := hk
        rw [hv₀_perm m ((hS_iff m).mpr hm), Real.norm_eq_abs, abs_mul,
          abs_eq_one_of_eq_one_or_neg_one (hα m), mul_one]
        rcases Real.sign_apply_eq_of_ne_zero (x.1 m) (Function.mem_support.mp hm) with hs | hs <;>
          simp [hs]
      · rw [hv₀_other k hk, norm_zero]
        exact zero_le_one
    · obtain ⟨m, hm⟩ := hS_ne
      have hle := norm_coe_le_norm v₀ (σ₀ m)
      rw [hv₀_perm m hm, Real.norm_eq_abs, abs_mul,
        abs_eq_one_of_eq_one_or_neg_one (hα m), mul_one] at hle
      have hxm : x.1 m ≠ 0 := Function.mem_support.mp ((hS_iff m).mp hm)
      rcases Real.sign_apply_eq_of_ne_zero (x.1 m) hxm with hs | hs
      · rw [hs, abs_neg, abs_one] at hle
        exact hle
      · rw [hs, abs_one] at hle
        exact hle
  have htwo_gt_one : ∀ m ∈ S,
      1 < |Real.sign (x.1 m) * α m - (F (basisControlVec x m)).1 (σ₀ m)| := by
    intro m hm
    have hxm : x.1 m ≠ 0 := Function.mem_support.mp ((hS_iff m).mp hm)
    rw [hF_ctrl m hm, sub_neg_eq_add, ← two_mul, abs_mul, abs_mul,
      abs_of_pos zero_lt_two, abs_eq_one_of_eq_one_or_neg_one (hα m), mul_one]
    rcases Real.sign_apply_eq_of_ne_zero (x.1 m) hxm with hs | hs <;> simp [hs]
  refine ⟨fun k hk ↦ ?_, fun n hn ↦ ?_⟩
  · have hsign_bound : ∀ s : ℝ, s = 1 ∨ s = -1 → |s - (F x).1 k| ≤ 1 := by
      intro s hs
      let w : C₀(I, ℝ) := v₀ + single k s
      have hw_norm : ‖w‖ = 1 := by
        refine le_antisymm ((norm_le zero_le_one).2 fun j ↦ ?_) ?_
        · by_cases hjk : j = k
          · subst hjk
            change ‖v₀ j + single j s j‖ ≤ 1
            rw [hv₀_other j hk, zero_add]
            simp only [single_apply, ↓reduceIte, Real.norm_eq_abs,
              abs_eq_one_of_eq_one_or_neg_one hs]
            exact le_rfl
          · change ‖v₀ j + single k s j‖ ≤ 1
            simp only [single_apply, hjk, ↓reduceIte, add_zero]
            exact (norm_coe_le_norm v₀ j).trans hv₀_norm.le
        · have hle := norm_coe_le_norm w k
          change ‖v₀ k + single k s k‖ ≤ ‖w‖ at hle
          rw [hv₀_other k hk, zero_add] at hle
          simp only [single_apply, ↓reduceIte, Real.norm_eq_abs,
            abs_eq_one_of_eq_one_or_neg_one hs] at hle
          exact hle
      let z : Metric.sphere (0 : C₀(I, ℝ)) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
      have hz_Fx : dist z (F x) ≤ 1 := by
        rcases himg_cov z with h1 | ⟨m, hm, h2⟩
        · exact h1
        · exfalso
          have hne_km : σ₀ m ≠ k := fun h ↦ hk ⟨m, (hS_iff m).mp hm, h⟩
          have hdist : 1 < |z.1 (σ₀ m) - (F (basisControlVec x m)).1 (σ₀ m)| := by
            change 1 < |w (σ₀ m) - (F (basisControlVec x m)).1 (σ₀ m)|
            simp only [w, FunLike.coe_add, Pi.add_apply, single_apply, hne_km, ↓reduceIte,
              add_zero]
            rw [hv₀_perm m hm]
            exact htwo_gt_one m hm
          exact not_lt_of_ge h2
            (lt_of_lt_of_le hdist (abs_sub_apply_le_dist z (F (basisControlVec x m)) (σ₀ m)))
      have hle := (abs_sub_apply_le_dist z (F x) k).trans hz_Fx
      change |w k - (F x).1 k| ≤ 1 at hle
      simpa [w, hv₀_other k hk] using hle
    have h1 := abs_le.mp (hsign_bound 1 (Or.inl rfl))
    have h2 := abs_le.mp (hsign_bound (-1) (Or.inr rfl))
    linarith
  · let z₀ : Metric.sphere (0 : C₀(I, ℝ)) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
    have hz₀_Fx : dist z₀ (F x) ≤ 1 := by
      rcases himg_cov z₀ with h1 | ⟨m, hm, h2⟩
      · exact h1
      · exfalso
        have hdist : 1 < |z₀.1 (σ₀ m) - (F (basisControlVec x m)).1 (σ₀ m)| := by
          change 1 < |v₀ (σ₀ m) - (F (basisControlVec x m)).1 (σ₀ m)|
          rw [hv₀_perm m hm]
          exact htwo_gt_one m hm
        exact not_lt_of_ge h2
          (lt_of_lt_of_le hdist (abs_sub_apply_le_dist z₀ (F (basisControlVec x m)) (σ₀ m)))
    have hcoord : |Real.sign (x.1 n) * α n - (F x).1 (σ₀ n)| ≤ 1 := by
      have hle := (abs_sub_apply_le_dist z₀ (F x) (σ₀ n)).trans hz₀_Fx
      change |v₀ (σ₀ n) - (F x).1 (σ₀ n)| ≤ 1 at hle
      rwa [hv₀_perm n ((hS_iff n).mpr hn)] at hle
    refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
    · rw [Real.sign_of_neg hneg] at hcoord
      rcases hα n with h1 | h1
      · rw [h1, neg_one_mul, abs_le] at hcoord
        rw [h1, one_mul]
        linarith
      · rw [h1, neg_one_mul, neg_neg, abs_le] at hcoord
        rw [h1]
        linarith
    · rw [Real.sign_of_pos hpos] at hcoord
      rcases hα n with h1 | h1
      · rw [h1, one_mul, abs_le] at hcoord
        rw [h1, one_mul]
        linarith
      · rw [h1, mul_neg_one, abs_le] at hcoord
        rw [h1]
        linarith

/-- For every bijective `1`-Lipschitz self-map `F` of the unit sphere of `C₀(I, ℝ)`, there exist
a coordinate bijection `σ : I ≃ I` and a sign family `α : I → ℝ` (`α n ∈ {1, -1}`) such that for
every `x` on the unit sphere and every `n : I`:
1. `x n = 0 → (F x) (σ n) = 0`;
2. `x n < 0 → (α n = 1 → (F x) (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x) (σ n))`;
3. `0 < x n → (α n = 1 → 0 ≤ (F x) (σ n)) ∧ (α n = -1 → (F x) (σ n) ≤ 0)`. -/
theorem exists_perm_sign_of_bijective_lipschitzWith_one
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F) :
    ∃ (σ : I ≃ I) (α : I → ℝ),
      (∀ n : I, α n = 1 ∨ α n = -1) ∧
      (∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
        (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
        (x.1 n < 0 →
          (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
        (0 < x.1 n →
          (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0))) := by
  classical
  have hex : ∀ n : I, ∃ k : I,
      F (basisSphere n) = basisSphere k ∨ F (basisSphere n) = -basisSphere k := fun n ↦
    (existsUnique_index_of_mem_signedBasisSet
      (mapsTo_signedBasisSet_of_bijective_lipschitzWith_one hbij hlip
        (basisSphere_mem_signedBasisSet n))).exists
  let σ₀ : I → I := fun n ↦ Classical.choose (hex n)
  have hσ₀_spec : ∀ n : I,
      F (basisSphere n) = basisSphere (σ₀ n) ∨ F (basisSphere n) = -basisSphere (σ₀ n) :=
    fun n ↦ Classical.choose_spec (hex n)
  let α : I → ℝ := fun n ↦ (F (basisSphere n)).1 (σ₀ n)
  have hα : ∀ n : I, α n = 1 ∨ α n = -1 := fun n ↦
    (eq_smul_single_of_mem_signedBasisSet (hσ₀_spec n)).1
  have hF_basis : ∀ n : I, (F (basisSphere n)).1 = α n • single (σ₀ n) (1 : ℝ) := fun n ↦
    (eq_smul_single_of_mem_signedBasisSet (hσ₀_spec n)).2
  have hσ₀_inj : Function.Injective σ₀ := by
    intro m n hmn
    rcases hα m with hm1 | hm1 <;> rcases hα n with hn1 | hn1
    · have heq : F (basisSphere m) = F (basisSphere n) := Subtype.ext (by
        rw [hF_basis m, hF_basis n, hm1, hn1, hmn])
      exact basisSphere_injective (hbij.1 heq)
    · have heq : F (basisSphere m) = F (-basisSphere n) := by
        rw [map_neg_of_mem_signedBasisSet hbij hlip (basisSphere_mem_signedBasisSet n)]
        refine Subtype.ext ?_
        change (F (basisSphere m)).1 = -(F (basisSphere n)).1
        rw [hF_basis m, hF_basis n, hm1, hn1, hmn, one_smul, neg_one_smul, neg_neg]
      exact absurd (hbij.1 heq) (basisSphere_ne_neg_basisSphere m n)
    · have heq : F (basisSphere m) = F (-basisSphere n) := by
        rw [map_neg_of_mem_signedBasisSet hbij hlip (basisSphere_mem_signedBasisSet n)]
        refine Subtype.ext ?_
        change (F (basisSphere m)).1 = -(F (basisSphere n)).1
        rw [hF_basis m, hF_basis n, hm1, hn1, hmn, one_smul, neg_one_smul]
      exact absurd (hbij.1 heq) (basisSphere_ne_neg_basisSphere m n)
    · have heq : F (basisSphere m) = F (basisSphere n) := Subtype.ext (by
        rw [hF_basis m, hF_basis n, hm1, hn1, hmn])
      exact basisSphere_injective (hbij.1 heq)
  have hfin_props : ∀ {x : Metric.sphere (0 : C₀(I, ℝ)) 1} (_ : x ∈ finiteSupportSphere I) (n : I),
      (x.1 n = 0 → (F x).1 (σ₀ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ₀ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ₀ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ₀ n)) ∧ (α n = -1 → (F x).1 (σ₀ n) ≤ 0)) := by
    intro x hx n
    obtain ⟨hzero, hsupp⟩ :=
      finiteSupport_perm_sign_properties hbij hlip σ₀ hσ₀_inj α hα hF_basis hx
    refine ⟨fun hx0 ↦ hzero (σ₀ n) ?_, fun hneg ↦ ?_, fun hpos ↦ ?_⟩
    · rintro ⟨m, hm, hmn⟩
      rw [hσ₀_inj hmn] at hm
      exact Function.mem_support.mp hm hx0
    · have hmul := (hsupp n (Function.mem_support.mpr hneg.ne)).1 hneg
      exact ⟨fun h1 ↦ by rwa [h1, one_mul] at hmul,
        fun h1 ↦ by rw [h1, neg_one_mul] at hmul; linarith⟩
    · have hmul := (hsupp n (Function.mem_support.mpr hpos.ne')).2 hpos
      exact ⟨fun h1 ↦ by rwa [h1, one_mul] at hmul,
        fun h1 ↦ by rw [h1, neg_one_mul] at hmul; linarith⟩
  have hall_props : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ₀ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ₀ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ₀ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ₀ n)) ∧ (α n = -1 → (F x).1 (σ₀ n) ≤ 0)) := by
    intro x n
    have happrox : ∀ m : ℕ, ∃ z ∈ finiteSupportSphere I,
        dist z x < 1 / ((m : ℝ) + 1) ∧ z.1 n = x.1 n := fun m ↦
      exists_mem_finiteSupportSphere_dist_lt_and_apply_eq x n (by positivity)
    choose z hz_mem hz_dist hz_eq using happrox
    have hz_tendsto : Tendsto z atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hz_dist m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hF_coord_cont :
        Continuous (fun w : Metric.sphere (0 : C₀(I, ℝ)) 1 ↦ (F w).1 (σ₀ n)) := by
      simpa only [Function.comp_def, evalCLM_apply] using
        (evalCLM ℝ (σ₀ n)).continuous.comp (continuous_subtype_val.comp hlip.continuous)
    have hlim : Tendsto (fun m : ℕ ↦ (F (z m)).1 (σ₀ n)) atTop (𝓝 ((F x).1 (σ₀ n))) :=
      (hF_coord_cont.tendsto x).comp hz_tendsto
    refine ⟨fun hx0 ↦ ?_, fun hneg ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩,
      fun hpos ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩⟩
    · have hconst : (fun m : ℕ ↦ (F (z m)).1 (σ₀ n)) = fun _ ↦ 0 := funext fun m ↦
        (hfin_props (hz_mem m) n).1 ((hz_eq m).trans hx0)
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact le_of_tendsto hlim (Eventually.of_forall fun m ↦
        ((hfin_props (hz_mem m) n).2.1 ((hz_eq m).trans_lt hneg)).1 h1)
    · exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦
        ((hfin_props (hz_mem m) n).2.1 ((hz_eq m).trans_lt hneg)).2 h1)
    · exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦
        ((hfin_props (hz_mem m) n).2.2 ((hz_eq m) ▸ hpos)).1 h1)
    · exact le_of_tendsto hlim (Eventually.of_forall fun m ↦
        ((hfin_props (hz_mem m) n).2.2 ((hz_eq m) ▸ hpos)).2 h1)
  have hσ₀_surj : Function.Surjective σ₀ := by
    intro j
    by_contra hj
    have hF_fin_zero : ∀ z ∈ finiteSupportSphere I, (F z).1 j = 0 := by
      intro z hz
      obtain ⟨hzero, -⟩ :=
        finiteSupport_perm_sign_properties hbij hlip σ₀ hσ₀_inj α hα hF_basis hz
      exact hzero j fun ⟨n, _, hnj⟩ ↦ hj ⟨n, hnj⟩
    have hF_all_zero : ∀ w : Metric.sphere (0 : C₀(I, ℝ)) 1, (F w).1 j = 0 := by
      intro w
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
      obtain ⟨z, hzw, hz_fin⟩ := Metric.dense_iff.mp dense_finiteSupportSphere w ε hε
      have hlip_le : dist (F z) (F w) ≤ dist z w := by
        simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul z w
      have hcoord_le : |(F z).1 j - (F w).1 j| ≤ dist (F z) (F w) :=
        abs_sub_apply_le_dist (F z) (F w) j
      rw [hF_fin_zero z hz_fin, zero_sub, abs_neg] at hcoord_le
      linarith [Metric.mem_ball.mp hzw]
    obtain ⟨w, hw⟩ := hbij.2 (basisSphere j)
    have h0 : (F w).1 j = 0 := hF_all_zero w
    rw [hw, basisSphere_apply_self] at h0
    norm_num at h0
  exact ⟨Equiv.ofBijective σ₀ ⟨hσ₀_inj, hσ₀_surj⟩, α, hα, hall_props⟩

end CoordinateSignExtraction

section NormalizedSphereMap

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- The reduced self-map $\widetilde{F} = G^{-1} \circ F$ on the unit sphere of `C₀(I, ℝ)`,
obtained by composing a self-map `F` with the inverse of the signed coordinate permutation
isometry `signedPermSphere σ α hα`. -/
noncomputable def normalizedSphereMap
    (F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1)
    (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) : Metric.sphere (0 : C₀(I, ℝ)) 1 :=
  (signedPermSphere σ α hα).symm (F x)

/-- Definitional formula for `normalizedSphereMap`. -/
theorem normalizedSphereMap_def
    (F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1)
    (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    normalizedSphereMap F σ α hα x = (signedPermSphere σ α hα).symm (F x) :=
  rfl

@[simp, grind =]
theorem normalizedSphereMap_apply
    (F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1)
    (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I) :
    (normalizedSphereMap F σ α hα x).1 n = α n * (F x).1 (σ n) := by
  rw [normalizedSphereMap_def, signedPermSphere_symm_apply]

/-- `normalizedSphereMap` is bijective whenever `F` is bijective. -/
theorem normalizedSphereMap_bijective
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1) :
    Function.Bijective (normalizedSphereMap F σ α hα) :=
  (signedPermSphere σ α hα).symm.bijective.comp hbij

/-- `normalizedSphereMap` is `1`-Lipschitz (non-expansive) whenever `F` is `1`-Lipschitz. -/
theorem normalizedSphereMap_lipschitzWith_one
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hlip : LipschitzWith 1 F) (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1) :
    LipschitzWith 1 (normalizedSphereMap F σ α hα) := by
  rw [show normalizedSphereMap F σ α hα = ⇑(signedPermSphere σ α hα).symm ∘ F from rfl]
  simpa only [one_mul] using (signedPermSphere σ α hα).symm.isometry.lipschitzWith.comp hlip

/-- If `(σ, α)` is adapted to `F` as in `exists_perm_sign_of_bijective_lipschitzWith_one`, then
`normalizedSphereMap F σ α hα` fixes every element of `signedBasisSet I`. -/
theorem eqOn_signedBasisSet_normalizedSphereMap [DecidableEq I]
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0))) :
    Set.EqOn (normalizedSphereMap F σ α hα) id (signedBasisSet I) := by
  have hbasis : ∀ n : I, normalizedSphereMap F σ α hα (basisSphere n) = basisSphere n := by
    intro n
    have hmem : F (basisSphere n) ∈ signedBasisSet I :=
      mapsTo_signedBasisSet_of_bijective_lipschitzWith_one hbij hlip
        (basisSphere_mem_signedBasisSet n)
    obtain ⟨k, hk⟩ := mem_signedBasisSet_iff.mp hmem
    have hkn : k = σ n := by
      by_contra hne
      have h0 : (F (basisSphere n)).1 (σ (σ.symm k)) = 0 :=
        (hperm (basisSphere n) (σ.symm k)).1
          (basisSphere_apply_of_ne fun h ↦ hne (by simpa using congrArg σ h))
      simp only [Equiv.apply_symm_apply] at h0
      rcases hk with h | h <;> simp [h] at h0
    subst hkn
    have hpos := (hperm (basisSphere n) n).2.2 (by simp)
    ext j
    by_cases hjn : j = n
    · subst hjn
      rw [normalizedSphereMap_apply, basisSphere_apply_self]
      rcases hk with h | h <;> rcases hα j with ha | ha
      · simp [h, ha]
      · have hle := hpos.2 ha
        rw [h, basisSphere_apply_self] at hle
        norm_num at hle
      · have hge := hpos.1 ha
        have hneg1 : (-basisSphere (σ j)).1 (σ j) = -1 := by simp
        rw [h, hneg1] at hge
        norm_num at hge
      · simp [h, ha]
    · rw [normalizedSphereMap_apply, basisSphere_apply_of_ne hjn]
      have h0 : (F (basisSphere n)).1 (σ j) = 0 :=
        (hperm (basisSphere n) j).1 (basisSphere_apply_of_ne hjn)
      rw [h0, mul_zero]
  intro x hx
  rcases mem_signedBasisSet_iff.mp hx with ⟨n, rfl | rfl⟩
  · exact hbasis n
  · have hnegF := map_neg_of_mem_signedBasisSet hbij hlip (basisSphere_mem_signedBasisSet n)
    have hbase := hbasis n
    ext j
    have hj : (normalizedSphereMap F σ α hα (basisSphere n)).1 j = (basisSphere n).1 j :=
      congr(($hbase).1 j)
    rw [normalizedSphereMap_apply, hnegF]
    rw [normalizedSphereMap_apply] at hj
    simp [hj]

/-- Coordinate zero-preservation for `F̃ = normalizedSphereMap F σ α hα`: if `x n = 0`, then
`(F̃ x) n = 0`. -/
theorem normalizedSphereMap_apply_eq_zero
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {n : I} (hx : x.1 n = 0) :
    (normalizedSphereMap F σ α hα x).1 n = 0 := by
  rw [normalizedSphereMap_apply, (hperm x n).1 hx, mul_zero]

/-- Coordinate negative-sign preservation for `F̃ = normalizedSphereMap F σ α hα`: if `x n < 0`,
then `(F̃ x) n ≤ 0`. -/
theorem normalizedSphereMap_apply_nonpos
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {n : I} (hx : x.1 n < 0) :
    (normalizedSphereMap F σ α hα x).1 n ≤ 0 := by
  rw [normalizedSphereMap_apply]
  rcases hα n with h1 | h1
  · rw [h1, one_mul]
    exact ((hperm x n).2.1 hx).1 h1
  · rw [h1, neg_one_mul]
    linarith [((hperm x n).2.1 hx).2 h1]

/-- Coordinate positive-sign preservation for `F̃ = normalizedSphereMap F σ α hα`: if `0 < x n`,
then `0 ≤ (F̃ x) n`. -/
theorem normalizedSphereMap_apply_nonneg
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {n : I} (hx : 0 < x.1 n) :
    0 ≤ (normalizedSphereMap F σ α hα x).1 n := by
  rw [normalizedSphereMap_apply]
  rcases hα n with h1 | h1
  · rw [h1, one_mul]
    exact ((hperm x n).2.2 hx).1 h1
  · rw [h1, neg_one_mul]
    linarith [((hperm x n).2.2 hx).2 h1]

/-- Strict negative sign preservation for the inverse of `F̃`: if `y n < 0`,
then `(F̃⁻¹ y) n < 0`. -/
theorem normalizedSphereMap_symm_apply_neg
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (y : Metric.sphere (0 : C₀(I, ℝ)) 1) {n : I} (hy : y.1 n < 0) :
    ((Equiv.ofBijective (normalizedSphereMap F σ α hα)
      (normalizedSphereMap_bijective hbij σ α hα)).symm y).1 n < 0 := by
  set x := (Equiv.ofBijective (normalizedSphereMap F σ α hα)
    (normalizedSphereMap_bijective hbij σ α hα)).symm y
  have hFx : normalizedSphereMap F σ α hα x = y :=
    (Equiv.ofBijective (normalizedSphereMap F σ α hα)
      (normalizedSphereMap_bijective hbij σ α hα)).apply_symm_apply y
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with h0 | hpos
  · have hy0 := normalizedSphereMap_apply_eq_zero hα hperm x h0.symm
    rw [hFx] at hy0
    linarith
  · have hypos := normalizedSphereMap_apply_nonneg hα hperm x hpos
    rw [hFx] at hypos
    linarith

/-- Strict positive sign preservation for the inverse of `F̃`: if `0 < y n`,
then `0 < (F̃⁻¹ y) n`. -/
theorem normalizedSphereMap_symm_apply_pos
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (y : Metric.sphere (0 : C₀(I, ℝ)) 1) {n : I} (hy : 0 < y.1 n) :
    0 < ((Equiv.ofBijective (normalizedSphereMap F σ α hα)
      (normalizedSphereMap_bijective hbij σ α hα)).symm y).1 n := by
  set x := (Equiv.ofBijective (normalizedSphereMap F σ α hα)
    (normalizedSphereMap_bijective hbij σ α hα)).symm y
  have hFx : normalizedSphereMap F σ α hα x = y :=
    (Equiv.ofBijective (normalizedSphereMap F σ α hα)
      (normalizedSphereMap_bijective hbij σ α hα)).apply_symm_apply y
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hneg | h0
  · have hyneg := normalizedSphereMap_apply_nonpos hα hperm x hneg
    rw [hFx] at hyneg
    linarith
  · have hy0 := normalizedSphereMap_apply_eq_zero hα hperm x h0
    rw [hFx] at hy0
    linarith

private lemma dist_basisSphere_of_abs_lt_one [DecidableEq I]
    (z : Metric.sphere (0 : C₀(I, ℝ)) 1) {k : I} (hzk : |z.1 k| < 1) :
    dist z (basisSphere k) = max (1 - z.1 k) 1 ∧
      dist z (-basisSphere k) = max (1 + z.1 k) 1 := by
  have hzk_bounds := abs_lt.mp hzk
  obtain ⟨j₀, hj₀⟩ := exists_abs_apply_eq_one z
  have hj₀k : j₀ ≠ k := fun h ↦ by subst h; linarith
  refine ⟨?_, ?_⟩
  · rw [sphere_dist_eq_norm_sub]
    refine le_antisymm ((norm_le (le_max_of_le_right zero_le_one)).2 fun j ↦ ?_)
      (max_le ?_ ?_)
    · rw [Real.norm_eq_abs, _root_.sub_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [basisSphere_apply_self, abs_sub_comm, abs_of_pos (by linarith)]
        exact le_max_left _ _
      · rw [basisSphere_apply_of_ne hjk, sub_zero]
        exact (abs_apply_le_one z j).trans (le_max_right _ _)
    · have hle := norm_coe_le_norm (z.1 - (basisSphere k).1) k
      rw [Real.norm_eq_abs, _root_.sub_apply, basisSphere_apply_self, abs_sub_comm,
        abs_of_pos (by linarith)] at hle
      exact hle
    · have hle := norm_coe_le_norm (z.1 - (basisSphere k).1) j₀
      rw [Real.norm_eq_abs, _root_.sub_apply, basisSphere_apply_of_ne hj₀k, sub_zero, hj₀] at hle
      exact hle
  · rw [sphere_dist_eq_norm_sub]
    refine le_antisymm ((norm_le (le_max_of_le_right zero_le_one)).2 fun j ↦ ?_)
      (max_le ?_ ?_)
    · rw [Real.norm_eq_abs, _root_.sub_apply]
      by_cases hjk : j = k
      · subst hjk
        have hneg : (-basisSphere j).1 j = -1 := by simp
        rw [hneg, sub_neg_eq_add, add_comm, abs_of_pos (by linarith)]
        exact le_max_left _ _
      · have hneg : (-basisSphere k).1 j = 0 := by simp [hjk]
        rw [hneg, sub_zero]
        exact (abs_apply_le_one z j).trans (le_max_right _ _)
    · have hle := norm_coe_le_norm (z.1 - (-basisSphere k).1) k
      have hneg : (-basisSphere k).1 k = -1 := by simp
      rw [Real.norm_eq_abs, _root_.sub_apply, hneg, sub_neg_eq_add, add_comm,
        abs_of_pos (by linarith)] at hle
      exact hle
    · have hle := norm_coe_le_norm (z.1 - (-basisSphere k).1) j₀
      have hneg : (-basisSphere k).1 j₀ = 0 := by simp [hj₀k]
      rw [Real.norm_eq_abs, _root_.sub_apply, hneg, sub_zero, hj₀] at hle
      exact hle

private lemma abs_apply_eq_dist_add_dist_sub_two [DecidableEq I]
    (z : Metric.sphere (0 : C₀(I, ℝ)) 1) {k : I} (hzk : |z.1 k| < 1) :
    |z.1 k| = dist z (basisSphere k) + dist z (-basisSphere k) - 2 := by
  obtain ⟨hd1, hd2⟩ := dist_basisSphere_of_abs_lt_one z hzk
  rw [hd1, hd2]
  rcases le_total 0 (z.1 k) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg, max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hnonpos, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- Coordinate-wise modulus contraction for `F̃`: for every `x` on the unit sphere of `C₀(I, ℝ)` and
every `k : I`, `|(F̃ x) k| ≤ |x k|`. -/
theorem abs_normalizedSphereMap_apply_le
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hbij : Function.Bijective F) (hlip : LipschitzWith 1 F)
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (k : I) :
    |(normalizedSphereMap F σ α hα x).1 k| ≤ |x.1 k| := by
  classical
  by_cases hxk : |x.1 k| < 1
  · have hfix := eqOn_signedBasisSet_normalizedSphereMap hbij hlip hα hperm
    have hxk_bounds := abs_lt.mp hxk
    obtain ⟨hxd1, hxd2⟩ := dist_basisSphere_of_abs_lt_one x hxk
    have hlip_ft := normalizedSphereMap_lipschitzWith_one hlip σ α hα
    have hd1 : dist (normalizedSphereMap F σ α hα x) (basisSphere k) ≤ dist x (basisSphere k) := by
      have h := hlip_ft.dist_le_mul x (basisSphere k)
      rw [hfix (basisSphere_mem_signedBasisSet k), id_eq, NNReal.coe_one, one_mul] at h
      exact h
    have hd2 :
        dist (normalizedSphereMap F σ α hα x) (-basisSphere k) ≤ dist x (-basisSphere k) := by
      have h := hlip_ft.dist_le_mul x (-basisSphere k)
      rw [hfix (neg_basisSphere_mem_signedBasisSet k), id_eq, NNReal.coe_one, one_mul] at h
      exact h
    have hyk_lt : |(normalizedSphereMap F σ α hα x).1 k| < 1 := by
      have hc1 : |1 - (normalizedSphereMap F σ α hα x).1 k| < 2 := by
        have h := (abs_sub_apply_le_dist (normalizedSphereMap F σ α hα x) (basisSphere k) k).trans
          (hd1.trans_eq hxd1)
        rw [basisSphere_apply_self, abs_sub_comm] at h
        exact h.trans_lt (max_lt (by linarith) (by norm_num))
      have hc2 : |(normalizedSphereMap F σ α hα x).1 k + 1| < 2 := by
        have h := (abs_sub_apply_le_dist (normalizedSphereMap F σ α hα x) (-basisSphere k) k).trans
          (hd2.trans_eq hxd2)
        have hneg : (-basisSphere k).1 k = -1 := by simp
        rw [hneg, sub_neg_eq_add] at h
        exact h.trans_lt (max_lt (by linarith) (by norm_num))
      have h1 := abs_lt.mp hc1
      have h2 := abs_lt.mp hc2
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [abs_apply_eq_dist_add_dist_sub_two (normalizedSphereMap F σ α hα x) hyk_lt,
      abs_apply_eq_dist_add_dist_sub_two x hxk]
    linarith
  · push Not at hxk
    have hxeq1 : |x.1 k| = 1 := le_antisymm (abs_apply_le_one x k) hxk
    rw [hxeq1]
    exact abs_apply_le_one (normalizedSphereMap F σ α hα x) k

/-- Coordinate-wise sign compatibility for `F̃`: for every `x` on the unit sphere of `C₀(I, ℝ)` and
every `k : I`, `0 ≤ Real.sign (x k) * Real.sign ((F̃ x) k)`. -/
theorem sign_mul_sign_normalizedSphereMap_apply_nonneg
    {F : Metric.sphere (0 : C₀(I, ℝ)) 1 → Metric.sphere (0 : C₀(I, ℝ)) 1}
    {σ : I ≃ I} {α : I → ℝ} (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (hperm : ∀ (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I),
      (x.1 n = 0 → (F x).1 (σ n) = 0) ∧
      (x.1 n < 0 →
        (α n = 1 → (F x).1 (σ n) ≤ 0) ∧ (α n = -1 → 0 ≤ (F x).1 (σ n))) ∧
      (0 < x.1 n →
        (α n = 1 → 0 ≤ (F x).1 (σ n)) ∧ (α n = -1 → (F x).1 (σ n) ≤ 0)))
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (k : I) :
    0 ≤ Real.sign (x.1 k) * Real.sign ((normalizedSphereMap F σ α hα x).1 k) := by
  rcases lt_trichotomy (x.1 k) 0 with hneg | h0 | hpos
  · rw [Real.sign_of_neg hneg]
    have hyle := normalizedSphereMap_apply_nonpos hα hperm x hneg
    rcases lt_or_eq_of_le hyle with hyneg | hy0
    · rw [Real.sign_of_neg hyneg]
      norm_num
    · rw [hy0, Real.sign_zero, mul_zero]
  · rw [h0, Real.sign_zero, zero_mul]
  · rw [Real.sign_of_pos hpos]
    have hyge := normalizedSphereMap_apply_nonneg hα hperm x hpos
    rcases eq_or_lt_of_le hyge with hy0 | hypos
    · rw [← hy0, Real.sign_zero, mul_zero]
    · rw [Real.sign_of_pos hypos]
      norm_num

end NormalizedSphereMap

end arxiv_2610_27855

end Papers
