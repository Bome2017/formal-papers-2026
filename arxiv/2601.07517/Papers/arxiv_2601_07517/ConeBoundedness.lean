module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import Papers.arxiv_2601_07517.Defs
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Dually Cone-Boundedness vs. Cone-Boundedness (Section 2)

This module formalizes the core characterizations and comparisons of cone-boundedness and dually
cone-boundedness in Section 2 of Marius Durea and Elena-Cristina Stamate, *"Dually cone-boundedness
of a set and applications"* (`arXiv:2601.07517v1`).

## Main declarations

- `lm_dist_con`: distance formula `d(x, K) = sup { -x*(x) | x* ∈ K⁺ ∩ D_{X*} }`.
- `prop1`, `prop1_i_iff_ii`, `prop1_ii_imp_iii`: three-level hierarchy between `K`-boundedness,
  uniform lower boundedness on `K⁺ ∩ D_{X*}`, and dually `K`-boundedness.
- `prop2`, `prop2_equiv`: equivalence of all three assertions when `X` is finite-dimensional and
  `K` is finitely generated, via Minkowski–Weyl and Hoffman's error bound.
- `isFG_of_finrank_two`, `cor_dim2`: every proper cone in dimension 2 is finitely generated, hence
  all three assertions of the cone-boundedness hierarchy are equivalent.
- `rmk_inf_fg_dual`: equivalence in possibly infinite-dimensional normed spaces when `K⁺` is
  finitely generated.
- `isDuallyConeBounded_iff_pos_real_image`: scalar cone-boundedness characterization.
- `prop_xs_weak`, `IsWeaklyConeBounded`, `isWeaklyConeBounded_imp_isDuallyConeBounded`,
  `isConeBounded_of_isWeaklyConeBounded`: scalar-projection excess characterization and comparison
  with weak cone-boundedness.

## Source correspondence

- `Durea_Stamate_db_arxiv.tex:227-233` (, Lemma 2.1): `lm_dist_con`.
- `Durea_Stamate_db_arxiv.tex:273-290` (, Proposition 2.2): `prop1`.
- `Durea_Stamate_db_arxiv.tex:363-366` (, Proposition 2.4): `prop2`, `prop2_equiv`.
- `Durea_Stamate_db_arxiv.tex:395-401` (Corollary 2.5): `isFG_of_finrank_two`, `cor_dim2`.
- `Durea_Stamate_db_arxiv.tex:403-409` (Remark 2.6): `rmk_inf_fg_dual`.
- `Durea_Stamate_db_arxiv.tex:442-446` (Remark 2.9): `isDuallyConeBounded_iff_pos_real_image`.
- `Durea_Stamate_db_arxiv.tex:452-460` (, Prop 2.10): `prop_xs_weak`.
- `Durea_Stamate_db_arxiv.tex:498-510` (Remark 2.11): `IsWeaklyConeBounded`,
  `isWeaklyConeBounded_imp_isDuallyConeBounded`, `isConeBounded_of_isWeaklyConeBounded`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology

section DistanceAndProp1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any closed convex cone `K` and `x ∈ X`, the distance from `x` to `K` equals
`sup { -x*(x) | x* ∈ K⁺, ‖x*‖ ≤ 1 }`. -/
theorem lm_dist_con (K : ProperCone ℝ X) (x : X) :
    Metric.infDist x (K : Set X) =
      sSup {r : ℝ | ∃ f ∈ K.strongDual, ‖f‖ ≤ 1 ∧ r = -(f x)} := by
  let S : Set ℝ := {r : ℝ | ∃ f ∈ K.strongDual, ‖f‖ ≤ 1 ∧ r = -(f x)}
  have hSne : S.Nonempty := ⟨0, ⟨0, K.strongDual.zero_mem, by simp, by simp⟩⟩
  have hS_le : ∀ r ∈ S, r ≤ Metric.infDist x (K : Set X) := by
    rintro r ⟨f, hf, hfnorm, rfl⟩
    refine (Metric.le_infDist K.nonempty).mpr fun k hk ↦ ?_
    have hfk : 0 ≤ f k := hf hk
    have h1 : -(f x) ≤ f (k - x) := by rw [map_sub]; linarith
    have h2 : f (k - x) ≤ ‖f (k - x)‖ := Real.le_norm_self _
    have h3 : ‖f (k - x)‖ ≤ ‖f‖ * ‖k - x‖ := f.le_opNorm (k - x)
    have h4 : ‖f‖ * ‖k - x‖ ≤ 1 * ‖k - x‖ :=
      mul_le_mul_of_nonneg_right hfnorm (norm_nonneg _)
    have h5 : ‖k - x‖ = dist x k := by rw [dist_comm, dist_eq_norm]
    linarith
  have hSbdd : BddAbove S := ⟨Metric.infDist x (K : Set X), hS_le⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := (K : Set X))) with
        hzero | hpos
    · rw [← hzero]
      exact le_csSup hSbdd ⟨0, K.strongDual.zero_mem, by simp, by simp⟩
    · by_contra! hlt
      let ρ : ℝ := Metric.infDist x (K : Set X)
      let ε : ℝ := (ρ - sSup S) / 2
      have hρ_pos : 0 < ρ := hpos
      have hρ_lt : sSup S < ρ := hlt
      have hSup_nonneg : 0 ≤ sSup S :=
        le_csSup hSbdd ⟨0, K.strongDual.zero_mem, by simp, by simp⟩
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hsub_pos : 0 < ρ - ε := by dsimp [ε]; linarith
      have hSup_lt : sSup S < ρ - ε := by dsimp [ε]; linarith
      have hdisj : Disjoint (Metric.ball x (ρ - ε)) (K : Set X) := by
        refine Set.disjoint_left.mpr fun u hu huK ↦ ?_
        have hdu : dist x u < ρ - ε := by
          simpa [Metric.mem_ball, dist_comm] using hu
        have hinf : ρ ≤ dist x u := Metric.infDist_le_dist_of_mem huK
        linarith
      obtain ⟨f, α, hfu, hfk⟩ :=
        geometric_hahn_banach_open (convex_ball x (ρ - ε)) Metric.isOpen_ball K.convex hdisj
      have hα0 : α ≤ 0 := by simpa using hfk 0 K.zero_mem
      have hfK : f ∈ K.strongDual := by
        intro k hk
        by_contra! hneg
        have ht_pos : 0 < max 1 (α / f k + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hmem := K.smul_mem hk ht_pos.le
        have hle := hfk (max 1 (α / f k + 1) • k) hmem
        rw [map_smul, smul_eq_mul] at hle
        have hmul : max 1 (α / f k + 1) * f k ≤ (α / f k + 1) * f k :=
          mul_le_mul_of_nonpos_right (le_max_right _ _) hneg.le
        have hcalc : (α / f k + 1) * f k = α + f k := by
          rw [add_mul, div_mul_cancel₀ α hneg.ne, one_mul]
        have hle1 : α ≤ (α / f k + 1) * f k := hle.trans hmul
        rw [hcalc] at hle1
        linarith
      have hxball : x ∈ Metric.ball x (ρ - ε) := Metric.mem_ball_self hsub_pos
      have hfx_neg : f x < 0 := (hfu x hxball).trans_le hα0
      have hf_ne : f ≠ 0 := by
        intro h0
        simp [h0] at hfx_neg
      have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
      have hbound_unit : ∀ w : X, ‖w‖ ≤ 1 → (ρ - ε) * f w ≤ -f x := by
        intro w hw
        by_contra! hgt
        let δ := (1 + (-f x) / ((ρ - ε) * f w)) / 2
        have hfw_pos : 0 < f w := by nlinarith
        have hratio_lt : (-f x) / ((ρ - ε) * f w) < 1 := (div_lt_one (by positivity)).mpr hgt
        have hratio_nonneg : 0 ≤ (-f x) / ((ρ - ε) * f w) :=
          div_nonneg (by linarith) (by positivity)
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        have hδ_lt : δ < 1 := by dsimp [δ]; linarith
        have hpt : x + (δ * (ρ - ε)) • w ∈ Metric.ball x (ρ - ε) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hδ_pos.le hsub_pos.le)]
          calc
            δ * (ρ - ε) * ‖w‖ ≤ δ * (ρ - ε) * 1 :=
                mul_le_mul_of_nonneg_left hw (mul_nonneg hδ_pos.le hsub_pos.le)
            _ = δ * (ρ - ε) := mul_one _
            _ < 1 * (ρ - ε) := mul_lt_mul_of_pos_right hδ_lt hsub_pos
            _ = ρ - ε := one_mul _
        have hlt_pt := (hfu _ hpt).trans_le hα0
        rw [map_add, map_smul, smul_eq_mul] at hlt_pt
        have hlt_mul : δ * ((ρ - ε) * f w) < -f x := by
          rw [← mul_assoc]
          linarith
        have hcontra : δ < (-f x) / ((ρ - ε) * f w) :=
          (lt_div_iff₀ (by positivity)).mpr hlt_mul
        dsimp [δ] at hcontra
        linarith
      have hfnorm_le : ‖f‖ ≤ (-f x) / (ρ - ε) := by
        refine ContinuousLinearMap.opNorm_le_bound f (div_nonneg (by linarith) hsub_pos.le)
          fun u ↦ ?_
        rcases eq_or_ne u 0 with rfl | hu0
        · simp
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          have hpos_u : (ρ - ε) * f (‖u‖⁻¹ • u) ≤ -f x :=
            hbound_unit (‖u‖⁻¹ • u) (by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)])
          have hneg_u : (ρ - ε) * f (‖u‖⁻¹ • (-u)) ≤ -f x :=
            hbound_unit (‖u‖⁻¹ • (-u)) (by
              rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)])
          rw [map_smul, smul_eq_mul] at hpos_u hneg_u
          rw [map_neg, mul_neg] at hneg_u
          have habs : (ρ - ε) * (‖u‖⁻¹ * ‖f u‖) ≤ -f x := by
            rw [Real.norm_eq_abs]
            rcases abs_cases (f u) with ⟨h1, _⟩ | ⟨h1, _⟩
            · rwa [h1]
            · rw [h1, mul_neg]
              exact hneg_u
          have hmul : ‖f u‖ ≤ ((-f x) / (ρ - ε)) * ‖u‖ := by
            have h1 : ‖u‖⁻¹ * ‖f u‖ ≤ (-f x) / (ρ - ε) := (le_div_iff₀' hsub_pos).mpr habs
            exact (inv_mul_le_iff₀ hu_pos).mp h1 |>.trans_eq (mul_comm _ _)
          exact hmul
      let g : StrongDual ℝ X := ‖f‖⁻¹ • f
      have hgK : g ∈ K.strongDual := K.strongDual.smul_mem hfK (inv_nonneg.mpr hfnorm_pos.le)
      have hgnorm : ‖g‖ ≤ 1 := by
        change ‖‖f‖⁻¹ • f‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm_pos.le),
          inv_mul_cancel₀ hfnorm_pos.ne']
      have hg_ge : ρ - ε ≤ -(g x) := by
        change ρ - ε ≤ -(‖f‖⁻¹ * f x)
        have h1 : ‖f‖ * (ρ - ε) ≤ -f x := (le_div_iff₀ hsub_pos).mp hfnorm_le
        have h2 : ρ - ε ≤ ‖f‖⁻¹ * (-f x) := (le_inv_mul_iff₀ hfnorm_pos).mpr h1
        linarith
      have hmemS : -(g x) ∈ S := ⟨g, hgK, hgnorm, rfl⟩
      exact hSup_lt.not_ge (hg_ge.trans (le_csSup hSbdd hmemS))
  · exact csSup_le hSne hS_le

/-- Equivalence between `K`-boundedness of `A` and uniform lower boundedness of `mFun A` on
`K⁺ ∩ D_{X*}` (also holds for `A = ∅`). -/
theorem prop1_i_iff_ii (K : ProperCone ℝ X) (A : Set X) :
    IsConeBounded K A ↔
      ∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar := by
  constructor
  · rintro ⟨ℓ, _, hsub⟩
    refine ⟨-ℓ, fun xStar hxStar hxnorm ↦ coe_le_mFun_iff.mpr fun a ha ↦ ?_⟩
    obtain ⟨u, hu, k, hk, rfl⟩ := hsub ha
    have hu_norm : ‖u‖ ≤ ℓ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have h1 : -ℓ ≤ xStar u := by
      have hle := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (xStar.le_opNorm u))
      have hmul : ‖xStar‖ * ‖u‖ ≤ 1 * ℓ :=
        mul_le_mul hxnorm hu_norm (norm_nonneg u) zero_le_one
      linarith [hle.1]
    have h2 : 0 ≤ xStar k := hxStar hk
    rw [map_add]
    linarith
  · rintro ⟨ρ, hρ⟩
    refine ⟨max 0 (-ρ) + 1, by positivity, fun a ha ↦ ?_⟩
    have hdist_le : Metric.infDist a (K : Set X) ≤ max 0 (-ρ) := by
      rw [lm_dist_con K a]
      refine csSup_le ⟨0, ⟨0, K.strongDual.zero_mem, by simp, by simp⟩⟩ ?_
      rintro _ ⟨f, hf, hfnorm, rfl⟩
      have hfa : (ρ : EReal) ≤ (f a : EReal) := (hρ f hf hfnorm).trans (mFun_le_apply ha)
      have hfar : ρ ≤ f a := EReal.coe_le_coe_iff.mp hfa
      exact le_trans (by linarith) (le_max_right 0 (-ρ))
    have hlt : Metric.infDist a (K : Set X) < max 0 (-ρ) + 1 := by linarith
    obtain ⟨k, hk, hdk⟩ := (Metric.infDist_lt_iff K.nonempty).mp hlt
    refine ⟨a - k, ?_, k, hk, sub_add_cancel a k⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hdk.le

/-- Uniform lower boundedness of `mFun A` on `K⁺ ∩ D_{X*}` implies dually `K`-boundedness of
`A`. -/
theorem prop1_ii_imp_iii (K : ProperCone ℝ X) (A : Set X)
    (h : ∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) :
    IsDuallyConeBounded K A := by
  obtain ⟨ρ, hρ⟩ := h
  intro xStar hxStar
  rcases eq_or_ne xStar 0 with rfl | hne
  · refine ⟨0, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    simp
  · have hpos : 0 < ‖xStar‖ := norm_pos_iff.mpr hne
    let g : StrongDual ℝ X := ‖xStar‖⁻¹ • xStar
    have hgK : g ∈ K.strongDual := K.strongDual.smul_mem hxStar (inv_nonneg.mpr hpos.le)
    have hgnorm : ‖g‖ ≤ 1 := by
      change ‖‖xStar‖⁻¹ • xStar‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    refine ⟨‖xStar‖ * ρ, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hle : ρ ≤ g a := EReal.coe_le_coe_iff.mp ((hρ g hgK hgnorm).trans (mFun_le_apply ha))
    change ρ ≤ ‖xStar‖⁻¹ * xStar a at hle
    exact (le_inv_mul_iff₀ hpos).mp hle

/-- Three-level cone-boundedness hierarchy: `(i) ↔ (ii) → (iii)` for any `A ⊆ X`. -/
theorem prop1 (K : ProperCone ℝ X) (A : Set X) :
    (IsConeBounded K A ↔
        ∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) ∧
      ((∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) →
        IsDuallyConeBounded K A) :=
  ⟨prop1_i_iff_ii K A, prop1_ii_imp_iii K A⟩

end DistanceAndProp1

section FinitelyGeneratedCones

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Core Hoffman error-bound argument: whenever `K` is cut out by a finite family `u : ι → X*`
of continuous linear functionals, every dually `K`-bounded set `A` is `K`-bounded. -/
private theorem isConeBounded_of_dual_finset {ι : Type*} [Finite ι] (K : ProperCone ℝ X)
    (u : ι → StrongDual ℝ X) (hu : ∀ x : X, x ∈ K ↔ ∀ i : ι, 0 ≤ u i x)
    {A : Set X} (hdu : IsDuallyConeBounded K A) :
    IsConeBounded K A := by
  classical
  let _ := Fintype.ofFinite ι
  have huK : ∀ i : ι, u i ∈ K.strongDual := fun i x hx ↦ (hu x).mp hx i
  have hbdd : ∀ i : ι, ∃ lb : ℝ, ∀ a ∈ A, lb ≤ u i a := fun i ↦ by
    obtain ⟨lb, hlb⟩ := hdu (u i) (huK i)
    exact ⟨lb, fun a ha ↦ hlb ⟨a, ha, rfl⟩⟩
  choose lb hlb using hbdd
  set C₀ : ℝ := max 0 (∑ i : ι, |lb i|)
  have hC₀_nonneg : 0 ≤ C₀ := le_max_left 0 _
  have hC₀_ge : ∀ i : ι, ∀ a ∈ A, -(u i a) ≤ C₀ := fun i a ha ↦ by
    have h1 : -(u i a) ≤ -lb i := neg_le_neg (hlb i a ha)
    have h2 : -lb i ≤ |lb i| := neg_le_abs (lb i)
    have h3 : |lb i| ≤ ∑ j : ι, |lb j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (lb j)) (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans (le_max_right 0 _)))
  let T : X →L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi u)
  have hT_apply : ∀ x : X, ∀ i : ι, (T x) i = u i x := fun x i ↦ rfl
  let R : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range T.toLinearMap
  let b := Module.finBasis ℝ R
  have hpre : ∀ j : Fin (Module.finrank ℝ R), ∃ w : X, T w = (b j : EuclideanSpace ℝ ι) :=
    fun j ↦ (b j).2
  choose w hw using hpre
  let Slin : R →ₗ[ℝ] X := b.constr ℝ w
  let S : R →L[ℝ] X := { toLinearMap := Slin, cont := Slin.continuous_of_finiteDimensional }
  have hTS : ∀ y : R, T (S y) = (y : EuclideanSpace ℝ ι) := fun y ↦ by
    have hy : y = ∑ j : Fin (Module.finrank ℝ R), b.repr y j • b j := (b.sum_repr y).symm
    have hS : S y = ∑ j, b.repr y j • w j := by
      change b.constr ℝ w y = _
      simp [b.constr_apply, Finsupp.sum_fintype]
    rw [hS, map_sum]
    conv_rhs => rw [hy]
    simp only [map_smul, hw, Submodule.coe_sum, Submodule.coe_smul]
  let φ : ι → StrongDual ℝ R := fun i ↦
    { toFun := fun y ↦ -((y : EuclideanSpace ℝ ι) i)
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun c y ↦ by simp [mul_neg]
      cont := ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).neg }
  let aVec : ι → R := fun i ↦ (InnerProductSpace.toDual ℝ R).symm (φ i)
  have haVec : ∀ i : ι, ∀ y : R, inner ℝ (aVec i) y = -((y : EuclideanSpace ℝ ι) i) := fun i y ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R) (x := y) (y := φ i)
  let P : Set R := {y : R | ∀ i : ι, inner ℝ (aVec i) y ≤ 0}
  have hPne : P.Nonempty := ⟨0, fun i ↦ by simp [haVec]⟩
  have hPclosed : IsClosed P :=
    (TauCeti.isConvexPolyhedron_halfspaceInter aVec (fun _ ↦ 0)).isClosed
  have hPconv : Convex ℝ P :=
    (TauCeti.isConvexPolyhedron_halfspaceInter aVec (fun _ ↦ 0)).convex
  obtain ⟨ch, hch_pos, hhoff⟩ := TauCeti.exists_hoffman_bound aVec (fun _ ↦ 0) hPne
  set ℓ : ℝ := ‖S‖ * (ch * Real.sqrt (Fintype.card ι) * C₀)
  refine ⟨ℓ, mul_nonneg (norm_nonneg S) (mul_nonneg (mul_nonneg hch_pos.le
    (Real.sqrt_nonneg _)) hC₀_nonneg), fun a ha ↦ ?_⟩
  let y : R := ⟨T a, ⟨a, rfl⟩⟩
  let p : R := GameTheory.hilbertProjection P hPne hPclosed.isComplete hPconv y
  have hp : p ∈ P := GameTheory.hilbertProjection_mem P hPne hPclosed.isComplete hPconv y
  have hy_err : Real.sqrt (∑ i : ι, (max 0 (inner ℝ (aVec i) y - 0)) ^ 2) ≤
      Real.sqrt (Fintype.card ι) * C₀ := by
    have hsum_le : ∑ i : ι, (max 0 (inner ℝ (aVec i) y - 0)) ^ 2 ≤
        (Fintype.card ι : ℝ) * C₀ ^ 2 := by
      calc
        ∑ i : ι, (max 0 (inner ℝ (aVec i) y - 0)) ^ 2
            ≤ ∑ _i : ι, C₀ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle : max 0 (inner ℝ (aVec i) y - 0) ≤ C₀ := by
                rw [sub_zero, haVec]
                exact max_le hC₀_nonneg (hC₀_ge i a ha)
              exact sq_le_sq' (by linarith [le_max_left 0 (inner ℝ (aVec i) y - 0)]) hle
        _ = (Fintype.card ι : ℝ) * C₀ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      Real.sqrt (∑ i : ι, (max 0 (inner ℝ (aVec i) y - 0)) ^ 2)
          ≤ Real.sqrt ((Fintype.card ι : ℝ) * C₀ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (Fintype.card ι) * Real.sqrt (C₀ ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt (Fintype.card ι) * C₀ := by rw [Real.sqrt_sq hC₀_nonneg]
  have hnorm_yp : ‖y - p‖ ≤ ch * Real.sqrt (Fintype.card ι) * C₀ :=
    (hhoff y).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hy_err hch_pos.le)
  have hk_mem : a - S y + S p ∈ K := by
    rw [hu]
    intro i
    have hi : u i (a - S y + S p) = (p : EuclideanSpace ℝ ι) i := by
      rw [map_add, map_sub]
      have h1 : u i (S y) = (T (S y)) i := (hT_apply _ i).symm
      have h2 : u i (S p) = (T (S p)) i := (hT_apply _ i).symm
      rw [h1, h2, hTS y, hTS p]
      change u i a - (T a) i + (p : EuclideanSpace ℝ ι) i = (p : EuclideanSpace ℝ ι) i
      rw [hT_apply]
      ring
    rw [hi]
    have hpi : -((p : EuclideanSpace ℝ ι) i) ≤ 0 := (haVec i p).symm.trans_le (hp i)
    linarith
  refine ⟨S (y - p), ?_, a - S y + S p, hk_mem, ?_⟩
  · simp only [Metric.mem_closedBall, dist_zero_right]
    exact (S.le_opNorm (y - p)).trans (mul_le_mul_of_nonneg_left hnorm_yp (norm_nonneg S))
  · rw [map_sub]
    abel_nf

/-- If `X` is finite-dimensional and `K` is finitely generated, every dually `K`-bounded set is
`K`-bounded. -/
theorem prop2 [FiniteDimensional ℝ X] (K : ProperCone ℝ X) (hK : (K : PointedCone ℝ X).FG)
    (A : Set X) (hdu : IsDuallyConeBounded K A) :
    IsConeBounded K A := by
  obtain ⟨s, hs⟩ := hK.cone_dualFG
  let u : s → StrongDual ℝ X := fun f ↦
    { toLinearMap := f.1
      cont := f.1.continuous_of_finiteDimensional }
  refine isConeBounded_of_dual_finset K u (fun x ↦ ?_) hdu
  change x ∈ (K : PointedCone ℝ X) ↔ ∀ i : s, 0 ≤ i.1.1 x
  rw [← hs, PointedCone.mem_dual]
  simp

/-- Full three-way equivalence between `K`-boundedness, uniform lower boundedness of `mFun A` on
`K⁺ ∩ D_{X*}`, and dually `K`-boundedness when `X` is finite-dimensional and `K` is finitely
generated. -/
theorem prop2_equiv [FiniteDimensional ℝ X] (K : ProperCone ℝ X) (hK : (K : PointedCone ℝ X).FG)
    (A : Set X) :
    (IsConeBounded K A ↔
        ∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) ∧
      ((∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) ↔
        IsDuallyConeBounded K A) :=
  ⟨prop1_i_iff_ii K A,
    ⟨prop1_ii_imp_iii K A, fun hdu ↦ (prop1_i_iff_ii K A).mp (prop2 K hK A hdu)⟩⟩

/-- In any normed space `X` (possibly infinite-dimensional), if `K⁺` is finitely generated as a
pointed cone in `X*`, then every dually `K`-bounded set is `K`-bounded. -/
theorem rmk_inf_fg_dual (K : ProperCone ℝ X)
    (hKdual : (K.strongDual : PointedCone ℝ (StrongDual ℝ X)).FG) (A : Set X)
    (hdu : IsDuallyConeBounded K A) :
    IsConeBounded K A := by
  obtain ⟨s, hs⟩ := hKdual
  refine isConeBounded_of_dual_finset K (fun f : s ↦ f.1) (fun x ↦ ?_) hdu
  constructor
  · intro hx f
    have hf : f.1 ∈ K.strongDual := by
      change f.1 ∈ (K.strongDual : PointedCone ℝ (StrongDual ℝ X))
      rw [← hs]
      exact Submodule.subset_span f.2
    exact hf hx
  · intro hx
    rw [← ProperCone.predual_strongDual_eq K, ProperCone.mem_predual]
    intro f hf
    change f ∈ (K.strongDual : PointedCone ℝ (StrongDual ℝ X)) at hf
    rw [← hs] at hf
    refine Submodule.span_induction (fun g hg ↦ hx ⟨g, hg⟩) (by simp)
      (fun g₁ g₂ _ _ hg₁ hg₂ ↦ by change 0 ≤ g₁ x + g₂ x; exact add_nonneg hg₁ hg₂)
      (fun c g _ hg ↦ by
        change 0 ≤ (c : ℝ) * g x
        exact mul_nonneg c.2 hg) hf

end FinitelyGeneratedCones

section DimensionTwo

private lemma isFG_euclidean_dim2 (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) :
    (K : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))).FG := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  by_cases hbot : K = ⊥
  · subst hbot
    exact Submodule.fg_bot
  · by_cases hsal : K.IsSalient
    · have hsol_dual : (ProperCone.innerDual (K : Set E)).IsSolid :=
        ProperCone.isSolid_innerDual_iff_isSalient.mpr hsal
      obtain ⟨d, hd⟩ := hsol_dual
      have hK_ne_bot : ∃ x₀ ∈ K, x₀ ≠ 0 := by
        by_contra! hall
        apply hbot
        ext x
        simp only [ClosedSubmodule.mem_bot]
        exact ⟨fun hx ↦ hall x hx, fun h0 ↦ h0 ▸ K.zero_mem⟩
      obtain ⟨x₀, hx₀K, hx₀_ne⟩ := hK_ne_bot
      have hx₀_pos : 0 < inner ℝ d x₀ := by
        have hx₀'' :
            x₀ ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
          rwa [K.innerDual_innerDual]
        exact ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hd hx₀'' hx₀_ne
      have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_pos
      have hforall_pos : ∀ y ∈ K, y ≠ 0 → 0 < inner ℝ d y := fun y hyK hy_ne ↦ by
        have hy'' : y ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
          rwa [K.innerDual_innerDual]
        exact ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hd hy'' hy_ne
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos (K := ProperCone.innerDual
          (K : Set E)) fun y hy hy_ne ↦ by
          have hyK : y ∈ K := by rwa [← K.innerDual_innerDual]
          exact hforall_pos y hyK hy_ne
      have hδ_K : ∀ y ∈ K, δ * ‖y‖ ≤ inner ℝ d y := fun y hy ↦ by
        have hy'' : y ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
          rwa [K.innerDual_innerDual]
        exact hδ y hy''
      let B : Set E := {x : E | x ∈ K ∧ inner ℝ d x = 1}
      let p₀ : E := (inner ℝ d x₀)⁻¹ • x₀
      have hp₀ : p₀ ∈ B := by
        refine ⟨K.smul_mem hx₀K (inv_nonneg.mpr hx₀_pos.le), ?_⟩
        rw [real_inner_smul_right, inv_mul_cancel₀ hx₀_pos.ne']
      let u : E := !₂[-d.ofLp 1, d.ofLp 0]
      have hu0 : u.ofLp 0 = -d.ofLp 1 := rfl
      have hu1 : u.ofLp 1 = d.ofLp 0 := rfl
      have hdu : inner ℝ d u = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, RCLike.conj_to_real, hu0, hu1]
        ring
      have hu_norm_sq : ‖u‖ ^ 2 = ‖d‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, RCLike.conj_to_real, hu0, hu1]
        ring
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, norm_zero, sq, mul_zero] at hu_norm_sq
        exact hd_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hu_norm_sq.symm))
      have hortho_span : ∀ z : E, inner ℝ d z = 0 → ∃ t : ℝ, z = t • u := fun z hdz ↦ by
        refine ⟨inner ℝ z u / ‖u‖ ^ 2, ?_⟩
        have hd_sq : d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 = ‖u‖ ^ 2 := by
          rw [hu_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, RCLike.conj_to_real]
          ring
        have hd01 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
        have hdz' : d.ofLp 0 * z.ofLp 0 + d.ofLp 1 * z.ofLp 1 = 0 := by
          have h := hdz
          rw [PiLp.inner_apply, Fin.sum_univ_two] at h
          simp only [RCLike.inner_apply, RCLike.conj_to_real] at h
          linarith
        have hzu : inner ℝ z u = z.ofLp 0 * (-d.ofLp 1) + z.ofLp 1 * d.ofLp 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, RCLike.conj_to_real, hu0, hu1]
          ring
        ext i
        fin_cases i
        · change z.ofLp 0 = (inner ℝ z u / ‖u‖ ^ 2) * u.ofLp 0
          rw [hu0]
          field_simp [hd01]
          rw [hzu, ← hd_sq]
          calc
            z.ofLp 0 * (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2)
                = d.ofLp 0 * (d.ofLp 0 * z.ofLp 0 + d.ofLp 1 * z.ofLp 1) +
                  (z.ofLp 0 * -d.ofLp 1 + z.ofLp 1 * d.ofLp 0) * -d.ofLp 1 := by ring
            _ = (z.ofLp 0 * -d.ofLp 1 + z.ofLp 1 * d.ofLp 0) * -d.ofLp 1 := by
                rw [hdz', mul_zero, zero_add]
            _ = -((z.ofLp 0 * -d.ofLp 1 + z.ofLp 1 * d.ofLp 0) * d.ofLp 1) := by ring
        · change z.ofLp 1 = (inner ℝ z u / ‖u‖ ^ 2) * u.ofLp 1
          rw [hu1]
          field_simp [hd01]
          rw [hzu, ← hd_sq]
          calc
            z.ofLp 1 * (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2)
                = d.ofLp 1 * (d.ofLp 0 * z.ofLp 0 + d.ofLp 1 * z.ofLp 1) +
                  (z.ofLp 0 * -d.ofLp 1 + z.ofLp 1 * d.ofLp 0) * d.ofLp 0 := by ring
            _ = (z.ofLp 0 * -d.ofLp 1 + z.ofLp 1 * d.ofLp 0) * d.ofLp 0 := by
                rw [hdz', mul_zero, zero_add]
      let T : Set ℝ := {t : ℝ | p₀ + t • u ∈ B}
      have hTne : T.Nonempty := ⟨0, by simpa [T] using hp₀⟩
      have hTcl : IsClosed T := by
        have hBcl : IsClosed B :=
          K.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
        exact hBcl.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hTconv : Convex ℝ T := by
        intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        change p₀ + (a * t₁ + b * t₂) • u ∈ B
        have heq : p₀ + (a * t₁ + b * t₂) • u = a • (p₀ + t₁ • u) + b • (p₀ + t₂ • u) := by
          calc
            p₀ + (a * t₁ + b * t₂) • u
                = (a + b) • p₀ + (a • (t₁ • u) + b • (t₂ • u)) := by
                  rw [hab, one_smul, add_smul, smul_smul, smul_smul]
            _ = a • (p₀ + t₁ • u) + b • (p₀ + t₂ • u) := by
                  rw [add_smul, smul_add, smul_add]; abel
        rw [heq]
        have hBconv : Convex ℝ B := fun x hx y hy a b ha hb hab ↦
          ⟨K.convex hx.1 hy.1 ha hb hab, by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
              hx.2, hy.2, mul_one, mul_one, hab]⟩
        exact hBconv ht₁ ht₂ ha hb hab
      have hTbdd : Bornology.IsBounded T := by
        refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr
          ⟨(δ⁻¹ + ‖p₀‖) / ‖u‖, fun t ht ↦ ?_⟩
        have hnorm_pt : δ * ‖p₀ + t • u‖ ≤ 1 := by
          have := hδ_K (p₀ + t • u) ht.1
          rwa [ht.2] at this
        have hle_pt : ‖p₀ + t • u‖ ≤ δ⁻¹ := (le_inv_mul_iff₀ hδ_pos).mpr (by linarith) |>.trans_eq
          (mul_one _)
        have htu : ‖t • u‖ ≤ δ⁻¹ + ‖p₀‖ := by
          have := norm_sub_le (p₀ + t • u) p₀
          rw [add_sub_cancel_left] at this
          linarith
        rw [norm_smul, Real.norm_eq_abs] at htu
        have hdiv : |t| ≤ (δ⁻¹ + ‖p₀‖) / ‖u‖ :=
          (le_div_iff₀ (norm_pos_iff.mpr hu_ne)).mpr htu
        simpa [Metric.mem_closedBall, dist_zero_right] using hdiv
      have hTcomp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hTcl hTbdd
      have ht₁_mem : sInf T ∈ T := hTcl.csInf_mem hTne hTcomp.bddBelow
      have ht₂_mem : sSup T ∈ T := hTcl.csSup_mem hTne hTcomp.bddAbove
      have hT_eq : T = Set.Icc (sInf T) (sSup T) := by
        refine Subset.antisymm (fun t ht ↦ ⟨csInf_le hTcomp.bddBelow ht,
          le_csSup hTcomp.bddAbove ht⟩) fun t ⟨hlo, hhi⟩ ↦ ?_
        rcases eq_or_lt_of_le (csInf_le hTcomp.bddBelow ht₂_mem) with heq | hlt
        · have ht_eq : t = sInf T := le_antisymm (hhi.trans_eq heq.symm) hlo
          rwa [ht_eq]
        · set θ := (t - sInf T) / (sSup T - sInf T)
          have hden : 0 < sSup T - sInf T := sub_pos.mpr hlt
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hden.le
          have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (sub_le_sub_right hhi _))
          have hcomb : (1 - θ) * sInf T + θ * sSup T = t := by
            dsimp [θ]
            field_simp [hden.ne']
            ring
          rw [← hcomb]
          exact hTconv ht₁_mem ht₂_mem hθ1 hθ0 (sub_add_cancel 1 θ)
      let x₁ : E := p₀ + sInf T • u
      let x₂ : E := p₀ + sSup T • u
      have hx₁K : x₁ ∈ K := ht₁_mem.1
      have hx₂K : x₂ ∈ K := ht₂_mem.1
      have hK_eq : (K : PointedCone ℝ E) = PointedCone.hull ℝ ({x₁, x₂} : Set E) := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (by
          rintro x (rfl | rfl) <;> assumption))
        intro y hyK
        rcases eq_or_ne y 0 with rfl | hy0
        · exact Submodule.zero_mem _
        · have hdy : 0 < inner ℝ d y := hforall_pos y hyK hy0
          let z : E := (inner ℝ d y)⁻¹ • y
          have hzB : z ∈ B :=
            ⟨K.smul_mem hyK (inv_nonneg.mpr hdy.le), by
              rw [real_inner_smul_right, inv_mul_cancel₀ hdy.ne']⟩
          have hdiff : inner ℝ d (z - p₀) = 0 := by rw [inner_sub_right, hzB.2, hp₀.2, sub_self]
          obtain ⟨t, ht⟩ := hortho_span (z - p₀) hdiff
          have hz_eq : z = p₀ + t • u := eq_add_of_sub_eq' ht
          have htT : t ∈ Set.Icc (sInf T) (sSup T) := by
            rw [← hT_eq]
            change p₀ + t • u ∈ B
            rwa [← hz_eq]
          have hz_hull : z ∈ PointedCone.hull ℝ ({x₁, x₂} : Set E) := by
            rcases eq_or_lt_of_le (htT.1.trans htT.2) with heq | hlt
            · have ht1 : t = sInf T := le_antisymm (htT.2.trans_eq heq.symm) htT.1
              have hzx₁ : z = x₁ := by rw [hz_eq, ht1]
              rw [hzx₁]
              exact PointedCone.subset_hull (by simp)
            · set θ := (t - sInf T) / (sSup T - sInf T)
              have hden : 0 < sSup T - sInf T := sub_pos.mpr hlt
              have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr htT.1) hden.le
              have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr
                (sub_le_sub_right htT.2 _))
              have hz_comb : z = (1 - θ) • x₁ + θ • x₂ := by
                have hcomb : (1 - θ) * sInf T + θ * sSup T = t := by
                  dsimp [θ]; field_simp [hden.ne']; ring
                calc
                  z = p₀ + t • u := hz_eq
                  _ = (1 - θ + θ) • p₀ + ((1 - θ) * sInf T + θ * sSup T) • u := by
                      rw [sub_add_cancel, one_smul, hcomb]
                  _ = (1 - θ) • (p₀ + sInf T • u) + θ • (p₀ + sSup T • u) := by
                      simp only [add_smul, smul_add, smul_smul]
                      exact add_add_add_comm _ _ _ _
                  _ = (1 - θ) • x₁ + θ • x₂ := rfl
              rw [hz_comb]
              exact (PointedCone.hull ℝ ({x₁, x₂} : Set E)).add_mem
                ((PointedCone.hull ℝ ({x₁, x₂} : Set E)).smul_mem hθ1
                  (PointedCone.subset_hull (by simp)))
                ((PointedCone.hull ℝ ({x₁, x₂} : Set E)).smul_mem hθ0
                  (PointedCone.subset_hull (by simp)))
          have hy_eq : y = inner ℝ d y • z := by
            change y = inner ℝ d y • ((inner ℝ d y)⁻¹ • y)
            rw [smul_smul, mul_inv_cancel₀ hdy.ne', one_smul]
          rw [hy_eq]
          exact (PointedCone.hull ℝ ({x₁, x₂} : Set E)).smul_mem hdy.le hz_hull
      rw [hK_eq]
      exact Submodule.fg_span (Set.toFinite ({x₁, x₂} : Set E))
    · simp only [ProperCone.isSalient_iff, not_forall] at hsal
      obtain ⟨v, hvK, hnvK, hv_ne⟩ := hsal
      let w : E := !₂[-v.ofLp 1, v.ofLp 0]
      have hw0 : w.ofLp 0 = -v.ofLp 1 := rfl
      have hw1 : w.ofLp 1 = v.ofLp 0 := rfl
      have hvw : inner ℝ v w = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, RCLike.conj_to_real, hw0, hw1]
        ring
      have hw_norm_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, RCLike.conj_to_real, hw0, hw1]
        ring
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, norm_zero, sq, mul_zero] at hw_norm_sq
        exact hv_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm_sq.symm))
      have hdecomp : ∀ z : E,
          z = (inner ℝ z v / ‖v‖ ^ 2) • v + (inner ℝ z w / ‖w‖ ^ 2) • w := fun z ↦ by
        have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, RCLike.conj_to_real]
          ring
        have hv01 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
        have hzv : inner ℝ z v = z.ofLp 0 * v.ofLp 0 + z.ofLp 1 * v.ofLp 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, RCLike.conj_to_real]
          ring
        have hzw : inner ℝ z w = z.ofLp 0 * (-v.ofLp 1) + z.ofLp 1 * v.ofLp 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, RCLike.conj_to_real, hw0, hw1]
          ring
        ext i
        fin_cases i
        · change z.ofLp 0 = (inner ℝ z v / ‖v‖ ^ 2) * v.ofLp 0 +
            (inner ℝ z w / ‖w‖ ^ 2) * w.ofLp 0
          rw [hw0, hw_norm_sq]
          field_simp [hv01]
          rw [hzv, hzw, ← hv_sq]
          ring
        · change z.ofLp 1 = (inner ℝ z v / ‖v‖ ^ 2) * v.ofLp 1 +
            (inner ℝ z w / ‖w‖ ^ 2) * w.ofLp 1
          rw [hw1, hw_norm_sq]
          field_simp [hv01]
          rw [hzv, hzw, ← hv_sq]
          ring
      have hsmul_v : ∀ r : ℝ, r • v ∈ K := fun r ↦ by
        rcases le_total 0 r with hr | hr
        · exact K.smul_mem hvK hr
        · have : r • v = (-r) • (-v) := by rw [smul_neg, neg_smul, neg_neg]
          rw [this]
          exact K.smul_mem hnvK (neg_nonneg.mpr hr)
      have hproj_w : ∀ z ∈ K, (inner ℝ z w / ‖w‖ ^ 2) • w ∈ K := fun z hzK ↦ by
        have heq : (inner ℝ z w / ‖w‖ ^ 2) • w = z + (-(inner ℝ z v / ‖v‖ ^ 2)) • v := by
          conv_rhs =>
            lhs
            rw [hdecomp z]
          rw [neg_smul]
          abel_nf
        rw [heq]
        exact K.add_mem hzK (hsmul_v _)
      by_cases hpos_w : ∃ β : ℝ, 0 < β ∧ β • w ∈ K
      · obtain ⟨β, hβ_pos, hβK⟩ := hpos_w
        have hwK : w ∈ K := by
          have : w = β⁻¹ • (β • w) := by rw [smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
          rw [this]
          exact K.smul_mem hβK (inv_nonneg.mpr hβ_pos.le)
        by_cases hneg_w : ∃ γ : ℝ, γ < 0 ∧ γ • w ∈ K
        · obtain ⟨γ, hγ_neg, hγK⟩ := hneg_w
          have hnwK : -w ∈ K := by
            have hneg1 : (-γ)⁻¹ * γ = -1 := by field_simp [hγ_neg.ne]
            have : -w = (-γ)⁻¹ • (γ • w) := by rw [smul_smul, hneg1, neg_one_smul]
            rw [this]
            exact K.smul_mem hγK (inv_nonneg.mpr (neg_pos.mpr hγ_neg).le)
          have hK_eq : (K : PointedCone ℝ E) = PointedCone.hull ℝ ({v, -v, w, -w} : Set E) := by
            refine le_antisymm (fun z _ ↦ ?_) (Submodule.span_le.mpr (by
              rintro x (rfl | rfl | rfl | rfl) <;> assumption))
            rw [hdecomp z]
            have h1 :
                (inner ℝ z v / ‖v‖ ^ 2) • v ∈ PointedCone.hull ℝ ({v, -v, w, -w} : Set E) := by
              rcases le_total 0 (inner ℝ z v / ‖v‖ ^ 2) with h | h
              · exact (PointedCone.hull ℝ _).smul_mem h (PointedCone.subset_hull (by simp))
              · rw [show (inner ℝ z v / ‖v‖ ^ 2) • v = (-(inner ℝ z v / ‖v‖ ^ 2)) • (-v) by
                    rw [smul_neg, neg_smul, neg_neg]]
                exact (PointedCone.hull ℝ _).smul_mem (neg_nonneg.mpr h)
                  (PointedCone.subset_hull (by simp))
            have h2 :
                (inner ℝ z w / ‖w‖ ^ 2) • w ∈ PointedCone.hull ℝ ({v, -v, w, -w} : Set E) := by
              rcases le_total 0 (inner ℝ z w / ‖w‖ ^ 2) with h | h
              · exact (PointedCone.hull ℝ _).smul_mem h (PointedCone.subset_hull (by simp))
              · rw [show (inner ℝ z w / ‖w‖ ^ 2) • w = (-(inner ℝ z w / ‖w‖ ^ 2)) • (-w) by
                    rw [smul_neg, neg_smul, neg_neg]]
                exact (PointedCone.hull ℝ _).smul_mem (neg_nonneg.mpr h)
                  (PointedCone.subset_hull (by simp))
            exact (PointedCone.hull ℝ _).add_mem h1 h2
          rw [hK_eq]
          exact Submodule.fg_span (Set.toFinite ({v, -v, w, -w} : Set E))
        · push Not at hneg_w
          have hK_eq : (K : PointedCone ℝ E) = PointedCone.hull ℝ ({v, -v, w} : Set E) := by
            refine le_antisymm (fun z hzK ↦ ?_) (Submodule.span_le.mpr (by
              rintro x (rfl | rfl | rfl) <;> assumption))
            have hzw_nonneg : 0 ≤ inner ℝ z w / ‖w‖ ^ 2 := by
              by_contra! hneg
              exact hneg_w _ hneg (hproj_w z hzK)
            rw [hdecomp z]
            have h1 :
                (inner ℝ z v / ‖v‖ ^ 2) • v ∈ PointedCone.hull ℝ ({v, -v, w} : Set E) := by
              rcases le_total 0 (inner ℝ z v / ‖v‖ ^ 2) with h | h
              · exact (PointedCone.hull ℝ _).smul_mem h (PointedCone.subset_hull (by simp))
              · rw [show (inner ℝ z v / ‖v‖ ^ 2) • v = (-(inner ℝ z v / ‖v‖ ^ 2)) • (-v) by
                    rw [smul_neg, neg_smul, neg_neg]]
                exact (PointedCone.hull ℝ _).smul_mem (neg_nonneg.mpr h)
                  (PointedCone.subset_hull (by simp))
            have h2 :
                (inner ℝ z w / ‖w‖ ^ 2) • w ∈ PointedCone.hull ℝ ({v, -v, w} : Set E) :=
              (PointedCone.hull ℝ _).smul_mem hzw_nonneg (PointedCone.subset_hull (by simp))
            exact (PointedCone.hull ℝ _).add_mem h1 h2
          rw [hK_eq]
          exact Submodule.fg_span (Set.toFinite ({v, -v, w} : Set E))
      · push Not at hpos_w
        by_cases hneg_w : ∃ γ : ℝ, γ < 0 ∧ γ • w ∈ K
        · obtain ⟨γ, hγ_neg, hγK⟩ := hneg_w
          have hnwK : -w ∈ K := by
            have hneg1 : (-γ)⁻¹ * γ = -1 := by field_simp [hγ_neg.ne]
            have : -w = (-γ)⁻¹ • (γ • w) := by rw [smul_smul, hneg1, neg_one_smul]
            rw [this]
            exact K.smul_mem hγK (inv_nonneg.mpr (neg_pos.mpr hγ_neg).le)
          have hK_eq : (K : PointedCone ℝ E) = PointedCone.hull ℝ ({v, -v, -w} : Set E) := by
            refine le_antisymm (fun z hzK ↦ ?_) (Submodule.span_le.mpr (by
              rintro x (rfl | rfl | rfl) <;> assumption))
            have hzw_nonpos : inner ℝ z w / ‖w‖ ^ 2 ≤ 0 := by
              by_contra! hpos
              exact hpos_w _ hpos (hproj_w z hzK)
            rw [hdecomp z]
            have h1 :
                (inner ℝ z v / ‖v‖ ^ 2) • v ∈ PointedCone.hull ℝ ({v, -v, -w} : Set E) := by
              rcases le_total 0 (inner ℝ z v / ‖v‖ ^ 2) with h | h
              · exact (PointedCone.hull ℝ _).smul_mem h (PointedCone.subset_hull (by simp))
              · rw [show (inner ℝ z v / ‖v‖ ^ 2) • v = (-(inner ℝ z v / ‖v‖ ^ 2)) • (-v) by
                    rw [smul_neg, neg_smul, neg_neg]]
                exact (PointedCone.hull ℝ _).smul_mem (neg_nonneg.mpr h)
                  (PointedCone.subset_hull (by simp))
            have h2 :
                (inner ℝ z w / ‖w‖ ^ 2) • w ∈ PointedCone.hull ℝ ({v, -v, -w} : Set E) := by
              rw [show (inner ℝ z w / ‖w‖ ^ 2) • w = (-(inner ℝ z w / ‖w‖ ^ 2)) • (-w) by
                  rw [smul_neg, neg_smul, neg_neg]]
              exact (PointedCone.hull ℝ _).smul_mem (neg_nonneg.mpr hzw_nonpos)
                (PointedCone.subset_hull (by simp))
            exact (PointedCone.hull ℝ _).add_mem h1 h2
          rw [hK_eq]
          exact Submodule.fg_span (Set.toFinite ({v, -v, -w} : Set E))
        · push Not at hneg_w
          have hK_eq : (K : PointedCone ℝ E) = PointedCone.hull ℝ ({v, -v} : Set E) := by
            refine le_antisymm (fun z hzK ↦ ?_) (Submodule.span_le.mpr (by
              rintro x (rfl | rfl) <;> assumption))
            have hzw_zero : inner ℝ z w / ‖w‖ ^ 2 = 0 := by
              rcases lt_trichotomy (inner ℝ z w / ‖w‖ ^ 2) 0 with hlt | heq | hgt
              · exact False.elim (hneg_w _ hlt (hproj_w z hzK))
              · exact heq
              · exact False.elim (hpos_w _ hgt (hproj_w z hzK))
            rw [hdecomp z, hzw_zero, zero_smul, add_zero]
            rcases le_total 0 (inner ℝ z v / ‖v‖ ^ 2) with h | h
            · exact (PointedCone.hull ℝ _).smul_mem h (PointedCone.subset_hull (by simp))
            · rw [show (inner ℝ z v / ‖v‖ ^ 2) • v = (-(inner ℝ z v / ‖v‖ ^ 2)) • (-v) by
                  rw [smul_neg, neg_smul, neg_neg]]
              exact (PointedCone.hull ℝ _).smul_mem (neg_nonneg.mpr h)
                (PointedCone.subset_hull (by simp))
          rw [hK_eq]
          exact Submodule.fg_span (Set.toFinite ({v, -v} : Set E))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a 2-dimensional real normed space, every proper cone is finitely generated. -/
theorem isFG_of_finrank_two (hd : Module.finrank ℝ X = 2) (K : ProperCone ℝ X) :
    (K : PointedCone ℝ X).FG := by
  let : FiniteDimensional ℝ X := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq ℝ X hd
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (b.equivFun.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let K₀ : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) := K.comap e.symm.toContinuousLinearMap
  have hfg₀ : (K₀ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))).FG := isFG_euclidean_dim2 K₀
  have hmap : (K : PointedCone ℝ X) =
      (K₀ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))).map e.symm.toLinearMap := by
    ext x
    simp only [ProperCone.mem_toPointedCone]
    constructor
    · intro hx
      exact ⟨e x, by simpa [K₀] using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hmap]
  exact hfg₀.map _

/-- If `X` has dimension 2, then `K`-boundedness, uniform lower boundedness of `mFun A` on
`K⁺ ∩ D_{X*}`, and dually `K`-boundedness are all equivalent. -/
theorem cor_dim2 (hd : Module.finrank ℝ X = 2) (K : ProperCone ℝ X) (A : Set X) :
    (IsConeBounded K A ↔
        ∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) ∧
      ((∃ ρ : ℝ, ∀ xStar ∈ K.strongDual, ‖xStar‖ ≤ 1 → (ρ : EReal) ≤ mFun A xStar) ↔
        IsDuallyConeBounded K A) := by
  let : FiniteDimensional ℝ X := Module.finite_of_finrank_pos (by omega)
  exact prop2_equiv K (isFG_of_finrank_two hd K) A

end DimensionTwo

section WeakBoundednessAndExcess

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `A` is dually `K`-bounded iff `x*(A) ⊆ ℝ` is `[0, ∞)`-bounded (i.e., bounded below) for all
`x* ∈ K⁺`. -/
theorem isDuallyConeBounded_iff_pos_real_image (K : ProperCone ℝ X) (A : Set X) :
    IsDuallyConeBounded K A ↔
      ∀ xStar ∈ K.strongDual,
        IsConeBounded (ProperCone.positive ℝ ℝ) (xStar '' A) := by
  constructor
  · intro hA xStar hxStar
    obtain ⟨m, hm⟩ := hA xStar hxStar
    refine ⟨max 0 (-m), le_max_left 0 (-m), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hma : m ≤ xStar a := hm ⟨a, ha, rfl⟩
    refine ⟨min (xStar a) 0, ?_, xStar a - min (xStar a) 0, ?_, by ring⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      rcases le_total (xStar a) 0 with hle | hge
      · rw [min_eq_left hle, abs_of_nonpos hle]
        exact (neg_le_neg hma).trans (le_max_right 0 (-m))
      · rw [min_eq_right hge, abs_zero]
        exact le_max_left 0 (-m)
    · change 0 ≤ xStar a - min (xStar a) 0
      linarith [min_le_left (xStar a) 0]
  · intro h xStar hxStar
    obtain ⟨ℓ, _, hsub⟩ := h xStar hxStar
    refine ⟨-ℓ, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu, k, hk, heq⟩ := hsub ⟨a, ha, rfl⟩
    have hu_abs : |u| ≤ ℓ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hk0 : 0 ≤ k := hk
    linarith [(abs_le.mp hu_abs).1]

/-- `A` is dually `K`-bounded iff for every `x* ∈ X*`, the scalar excess `e(x*(A), x*(K))` is
finite (`< ⊤`) (also holds for `A = ∅` since `excess ∅ _ = 0`). -/
theorem prop_xs_weak (K : ProperCone ℝ X) (A : Set X) :
    IsDuallyConeBounded K A ↔
      ∀ xStar : StrongDual ℝ X, excess (xStar '' A) (xStar '' (K : Set X)) < ⊤ := by
  have himgK : ∀ xStar : StrongDual ℝ X, (xStar '' (K : Set X)).Nonempty :=
    fun xStar ↦ ⟨0, 0, K.zero_mem, by simp⟩
  constructor
  · intro hA_du xStar
    rw [excess_lt_top_iff (himgK xStar)]
    by_cases hpos : xStar ∈ K.strongDual
    · obtain ⟨m, hm⟩ := hA_du xStar hpos
      by_cases hzero : ∀ k ∈ K, xStar k = 0
      · have hneg : -xStar ∈ K.strongDual := fun k hk ↦ by simp [hzero k hk]
        obtain ⟨m', hm'⟩ := hA_du (-xStar) hneg
        refine ⟨max |m| |m'|, le_max_of_le_left (abs_nonneg m), ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        have hlo : m ≤ xStar a := hm ⟨a, ha, rfl⟩
        have hhi : xStar a ≤ -m' := by
          have := hm' ⟨a, ha, rfl⟩
          change m' ≤ -(xStar a) at this
          linarith
        have hdist : Metric.infDist (xStar a) (xStar '' (K : Set X)) ≤ |xStar a| := by
          calc
            Metric.infDist (xStar a) (xStar '' (K : Set X))
                ≤ dist (xStar a) 0 := Metric.infDist_le_dist_of_mem ⟨0, K.zero_mem, by simp⟩
            _ = |xStar a| := by rw [dist_zero_right, Real.norm_eq_abs]
        have habs : |xStar a| ≤ max |m| |m'| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le m, le_max_left |m| |m'|],
            by linarith [le_abs_self m', neg_abs_le m', le_max_right |m| |m'|]⟩
        exact hdist.trans habs
      · push Not at hzero
        obtain ⟨k₀, hk₀, hk₀_ne⟩ := hzero
        have hk₀_pos : 0 < xStar k₀ := lt_of_le_of_ne (hpos hk₀) hk₀_ne.symm
        refine ⟨|m|, abs_nonneg m, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        rcases le_total 0 (xStar a) with hge | hlt
        · have hmem : xStar a ∈ xStar '' (K : Set X) := by
            refine ⟨(xStar a / xStar k₀) • k₀, K.smul_mem hk₀ (div_nonneg hge hk₀_pos.le), ?_⟩
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hk₀_pos.ne']
          rw [Metric.infDist_zero_of_mem hmem]
          exact abs_nonneg m
        · have hdist : Metric.infDist (xStar a) (xStar '' (K : Set X)) ≤ |xStar a| := by
            calc
              Metric.infDist (xStar a) (xStar '' (K : Set X))
                  ≤ dist (xStar a) 0 := Metric.infDist_le_dist_of_mem ⟨0, K.zero_mem, by simp⟩
              _ = |xStar a| := by rw [dist_zero_right, Real.norm_eq_abs]
          have hma : m ≤ xStar a := hm ⟨a, ha, rfl⟩
          have habs : |xStar a| ≤ |m| := by
            rw [abs_of_nonpos hlt]
            linarith [neg_le_abs m]
          exact hdist.trans habs
    · by_cases hneg : -xStar ∈ K.strongDual
      · obtain ⟨m, hm⟩ := hA_du (-xStar) hneg
        by_cases hzero : ∀ k ∈ K, xStar k = 0
        · exact False.elim (hpos fun k hk ↦ (hzero k hk).ge)
        · push Not at hzero
          obtain ⟨k₀, hk₀, hk₀_ne⟩ := hzero
          have hk₀_neg : xStar k₀ < 0 := by
            have := hneg hk₀
            change -xStar k₀ ≥ 0 at this
            exact lt_of_le_of_ne (by linarith) hk₀_ne
          refine ⟨|m|, abs_nonneg m, ?_⟩
          rintro _ ⟨a, ha, rfl⟩
          rcases le_total (xStar a) 0 with hle | hgt
          · have hmem : xStar a ∈ xStar '' (K : Set X) := by
              refine ⟨(xStar a / xStar k₀) • k₀,
                K.smul_mem hk₀ (div_nonneg_of_nonpos hle hk₀_neg.le), ?_⟩
              rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hk₀_neg.ne]
            rw [Metric.infDist_zero_of_mem hmem]
            exact abs_nonneg m
          · have hdist : Metric.infDist (xStar a) (xStar '' (K : Set X)) ≤ |xStar a| := by
              calc
                Metric.infDist (xStar a) (xStar '' (K : Set X))
                    ≤ dist (xStar a) 0 := Metric.infDist_le_dist_of_mem ⟨0, K.zero_mem, by simp⟩
                _ = |xStar a| := by rw [dist_zero_right, Real.norm_eq_abs]
            have hma : m ≤ (-xStar) a := hm ⟨a, ha, rfl⟩
            change m ≤ -(xStar a) at hma
            have habs : |xStar a| ≤ |m| := by
              rw [abs_of_nonneg hgt]
              linarith [neg_le_abs m]
            exact hdist.trans habs
      · simp only [ProperCone.mem_strongDual, not_forall, not_le] at hpos hneg
        obtain ⟨k₁, hk₁, hlt₁⟩ := hpos
        obtain ⟨k₂, hk₂, hlt₂⟩ := hneg
        have hk₂_pos : 0 < xStar k₂ := by
          change -(xStar k₂) < 0 at hlt₂
          linarith
        refine ⟨0, le_rfl, ?_⟩
        rintro _ ⟨a, _, rfl⟩
        have hmem : xStar a ∈ xStar '' (K : Set X) := by
          rcases le_total 0 (xStar a) with hge | hle
          · refine ⟨(xStar a / xStar k₂) • k₂, K.smul_mem hk₂ (div_nonneg hge hk₂_pos.le), ?_⟩
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hk₂_pos.ne']
          · refine ⟨(xStar a / xStar k₁) • k₁, K.smul_mem hk₁ (div_nonneg_of_nonpos hle hlt₁.le),
              ?_⟩
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt₁.ne]
        rw [Metric.infDist_zero_of_mem hmem]
  · intro hex xStar hxStar
    obtain ⟨M, hM, hle⟩ := (excess_lt_top_iff (himgK xStar)).mp (hex xStar)
    refine ⟨-(M + 1), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hlt : Metric.infDist (xStar a) (xStar '' (K : Set X)) < M + 1 :=
      (hle (xStar a) ⟨a, ha, rfl⟩).trans_lt (by linarith)
    obtain ⟨y, ⟨k, hk, rfl⟩, hdy⟩ := (Metric.infDist_lt_iff (himgK xStar)).mp hlt
    rw [Real.dist_eq, abs_lt] at hdy
    have hk0 : 0 ≤ xStar k := hxStar hk
    linarith [hdy.1]

/-- `A` is *weakly `K`-bounded* if for every finite family of functionals `(xᵢ*)_{i=1}^n` in `X*`,
there exists `α > 0` such that every `a ∈ A` lies within `< α` of `K` simultaneously along all
`xᵢ*`. -/
def IsWeaklyConeBounded (K : ProperCone ℝ X) (A : Set X) : Prop :=
  ∀ (n : ℕ) (f : Fin n → StrongDual ℝ X),
    ∃ α > 0, ∀ a ∈ A, ∃ k ∈ K, ∀ i : Fin n, |f i a - f i k| < α

/-- Definitional equality for `IsWeaklyConeBounded`. -/
lemma isWeaklyConeBounded_def (K : ProperCone ℝ X) (A : Set X) :
    IsWeaklyConeBounded K A =
      (∀ (n : ℕ) (f : Fin n → StrongDual ℝ X),
        ∃ α > 0, ∀ a ∈ A, ∃ k ∈ K, ∀ i : Fin n, |f i a - f i k| < α) :=
  rfl

/-- Characterization of `IsWeaklyConeBounded`. -/
@[simp, grind =] lemma isWeaklyConeBounded_iff {K : ProperCone ℝ X} {A : Set X} :
    IsWeaklyConeBounded K A ↔
      ∀ (n : ℕ) (f : Fin n → StrongDual ℝ X),
        ∃ α > 0, ∀ a ∈ A, ∃ k ∈ K, ∀ i : Fin n, |f i a - f i k| < α :=
  .rfl

/-- Every weakly `K`-bounded set is dually `K`-bounded. -/
theorem isWeaklyConeBounded_imp_isDuallyConeBounded (K : ProperCone ℝ X) {A : Set X}
    (hw : IsWeaklyConeBounded K A) :
    IsDuallyConeBounded K A := by
  intro xStar hxStar
  obtain ⟨α, _, hα⟩ := hw 1 (fun _ ↦ xStar)
  refine ⟨-α, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨k, hk, hka⟩ := hα a ha
  have h1 := (abs_lt.mp (hka 0)).1
  have h2 : 0 ≤ xStar k := hxStar hk
  linarith

/-- In any finite-dimensional real normed space, every weakly `K`-bounded set is `K`-bounded. -/
theorem isConeBounded_of_isWeaklyConeBounded [FiniteDimensional ℝ X] (K : ProperCone ℝ X)
    {A : Set X} (hw : IsWeaklyConeBounded K A) :
    IsConeBounded K A := by
  let n : ℕ := Module.finrank ℝ X
  let b := Module.finBasis ℝ X
  let f : Fin n → StrongDual ℝ X := fun i ↦
    { toLinearMap := b.coord i
      cont := (b.coord i).continuous_of_finiteDimensional }
  obtain ⟨α, hα, hA⟩ := hw n f
  refine ⟨α * ∑ i : Fin n, ‖b i‖, mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
    fun a ha ↦ ?_⟩
  obtain ⟨k, hk, hka⟩ := hA a ha
  refine ⟨a - k, ?_, k, hk, sub_add_cancel a k⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖a - k‖ = ‖∑ i : Fin n, b.repr (a - k) i • b i‖ :=
        (congrArg norm (b.sum_repr (a - k))).symm
    _ ≤ ∑ i : Fin n, ‖b.repr (a - k) i • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |b.coord i (a - k)| * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, b.coord_apply]
    _ ≤ ∑ i : Fin n, α * ‖b i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hi : |f i a - f i k| < α := hka i
        have heq : f i a - f i k = b.coord i (a - k) := by
          change b.coord i a - b.coord i k = b.coord i (a - k)
          rw [map_sub]
        exact (heq ▸ hi).le
    _ = α * ∑ i : Fin n, ‖b i‖ := (Finset.mul_sum _ _ _).symm

end WeakBoundednessAndExcess

end Papers.arxiv_2601_07517
