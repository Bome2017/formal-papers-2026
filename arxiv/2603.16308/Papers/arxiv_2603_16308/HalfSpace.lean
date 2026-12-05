module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16308.AffineAction

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Half-Space Characterization, `n`-Corners, and Point Incidence

Develops the `n`-dimensional affine-spatial expressibility machinery shared by both the
two-dimensional completeness theorem (`thm:ian`, `main.tex:231-233`) and the three-dimensional
expressivity and completeness results (Section 4, `main.tex:294-473`) of Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`).

## Main results
* `isRationalHalfSpace_iff_convex_compl`: An element `r : ROQ n` is a rational open half-space
  if and only if `r ≠ ⊥`, `r ≠ ⊤`, `r` is convex, and `rᶜ` is convex (proved via geometric
  Hahn–Banach separation and hyperplane covering).
* `bot_top_satisfy_conv_and_compl_conv`: Counterexample showing that `⊥` and `⊤` also satisfy
  `conv(x) ∧ conv(-x)`, clarifying `main.tex:296`.
* `rationalHalfSpace_eq_iff` / `rationalHalfSpace_sameBoundary_iff`: Exact algebraic
  characterization of equality, complementarity, and parallelism of rational half-spaces.
* `isNCorner_iff_det_ne_zero` / `isNCorner_unique_point`: `n` rational half-spaces have all `2ⁿ`
  signed intersections nonempty iff their normals form an invertible rational matrix, determining
  a unique rational corner point.
* `pointInHalfSpace_iff_mem` / `pointOnBoundary_iff_mem_frontier`: Quantifier-free first-order
  characterization of whether a corner point lies in a half-space or on its bounding hyperplane.
-/

public section

namespace Papers.arxiv_2603_16308

open Set Matrix

section LinearHyperplanes

variable {n : ℕ}

/-- If two nonzero real linear functionals on `ℝⁿ` have the property that one affine hyperplane
is contained in the other, then the functionals and offsets are proportional by a nonzero scalar. -/
theorem hyperplane_proportional_of_subset
    (f g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hg : g ≠ 0) (c d : ℝ)
    (hsub : {x | f x = c} ⊆ {x | g x = d}) :
    ∃ r : ℝ, r ≠ 0 ∧ (∀ x, g x = r * f x) ∧ d = r * c := by
  have hex_u : ∃ u, f u = 1 := by
    have hex0 : ∃ v, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hex0
    exact ⟨(f v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  obtain ⟨u, hu⟩ := hex_u
  let x₀ : EuclideanSpace ℝ (Fin n) := c • u
  have hx₀ : f x₀ = c := by simp [x₀, hu]
  have hgx₀ : g x₀ = d := hsub hx₀
  have hker : ∀ v, f v = 0 → g v = 0 := by
    intro v hv
    have hmem : f (x₀ + v) = c := by rw [map_add, hx₀, hv, add_zero]
    have hgmem : g (x₀ + v) = d := hsub hmem
    rw [map_add, hgx₀] at hgmem
    linarith
  have hprop : ∀ x, g x = g u * f x := by
    intro x
    have hv : f (x - f x • u) = 0 := by simp [hu]
    have hgv := hker (x - f x • u) hv
    rw [map_sub, map_smul, smul_eq_mul] at hgv
    linarith
  have hgu_ne : g u ≠ 0 := by
    intro h0
    apply hg
    ext x
    rw [hprop x, h0, zero_mul, LinearMap.zero_apply]
  refine ⟨g u, hgu_ne, hprop, ?_⟩
  rw [← hgx₀, hprop x₀, hx₀]

/-- A real hyperplane `{x | f x = c}` (`f ≠ 0`) cannot be covered by finitely many rational
hyperplanes unless it coincides with one of them. -/
theorem exists_hyperplane_eq_of_subset_iUnion
    (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    {m : ℕ} (a : Fin m → (Fin n → ℚ)) (d : Fin m → ℚ) (ha : ∀ i, a i ≠ 0)
    (hcov : {x | f x = c} ⊆ ⋃ i : Fin m, rationalHyperplane (a i) (d i)) :
    ∃ i : Fin m, {x | f x = c} = rationalHyperplane (a i) (d i) := by
  by_contra hnone
  push Not at hnone
  have hex_avoid : ∀ i : Fin m, ∃ y, f y = c ∧ ratDot (a i) y ≠ (d i : ℝ) := by
    intro i
    by_contra hall
    push Not at hall
    let g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := ratDot (a i)
        map_add' := ratDot_add (a i)
        map_smul' := fun r x => by simpa [smul_eq_mul] using ratDot_smul (a i) r x }
    have hg : g ≠ 0 := by
      intro h0
      obtain ⟨v, hv⟩ := exists_ratDot_eq_one (ha i)
      have hv0 : g v = 0 := by rw [h0]; rfl
      change ratDot (a i) v = 0 at hv0
      linarith
    obtain ⟨r, hr, hrg, hrd⟩ := hyperplane_proportional_of_subset f g hf hg c (d i)
      (fun x hx => hall x hx)
    apply hnone i
    ext x
    rw [mem_rationalHyperplane_iff]
    change f x = c ↔ g x = (d i : ℝ)
    rw [hrg x, hrd]
    constructor
    · intro hx; rw [hx]
    · intro hx; exact mul_left_cancel₀ hr hx
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ z, f z = c ∧ ∀ i : Fin m, i.1 < k → ratDot (a i) z ≠ (d i : ℝ) := by
    intro k hk
    induction k with
    | zero =>
      have hex0 : ∃ v, f v ≠ 0 := by
        by_contra h; push Not at h; exact hf (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex0
      exact ⟨(c / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv],
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨z, hfz, hz⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      obtain ⟨y, hfy, hy⟩ := hex_avoid idx
      let α : Fin m → ℝ := fun i => ratDot (a i) z - (d i : ℝ)
      let β : Fin m → ℝ := fun i => ratDot (a i) y - (d i : ℝ)
      let bad : Finset ℝ := Finset.univ.image fun i : Fin m => -(α i) / (β i - α i)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      let w : EuclideanSpace ℝ (Fin n) := (1 - t) • z + t • y
      refine ⟨w, ?_, ?_⟩
      · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfz, hfy]
        ring
      · intro i hi
        have hw : ratDot (a i) w - (d i : ℝ) = α i + t * (β i - α i) := by
          simp only [w, α, β, ratDot_add, ratDot_smul]
          ring
        intro heq
        have hzero : α i + t * (β i - α i) = 0 := by rw [← hw, heq, sub_self]
        by_cases hba : β i = α i
        · have hα0 : α i = 0 := by rw [hba, sub_self, mul_zero, add_zero] at hzero; exact hzero
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqk
          · exact hz i hlt (sub_eq_zero.mp hα0)
          · have hi_eq : i = idx := Fin.ext heqk
            rw [hi_eq] at hba hα0
            exact hy (sub_eq_zero.mp (hba.trans hα0))
        · have hne : β i - α i ≠ 0 := sub_ne_zero.mpr hba
          have ht_eq : t = -(α i) / (β i - α i) := by
            rw [eq_div_iff hne]
            linarith
          exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ht_eq.symm⟩)
  obtain ⟨z, hfz, hz⟩ := hind m le_rfl
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hfz)
  rw [mem_rationalHyperplane_iff] at hi
  exact hz i i.isLt hi

end LinearHyperplanes

section HalfSpaceCharacterization

variable {n : ℕ}

/-- Counterexample clarifying `main.tex:296`: both `⊥` (`∅`) and `⊤` (`ℝⁿ`) satisfy
`Convex ℝ r ∧ Convex ℝ rᶜ`, so defining half-spaces requires excluding `⊥` and `⊤`. -/
theorem bot_top_satisfy_conv_and_compl_conv (n : ℕ) :
    (Convex ℝ ((⊥ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex ℝ (((⊥ : ROQ n)ᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (Convex ℝ ((⊤ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex ℝ (((⊤ : ROQ n)ᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [convex_empty]
  · rw [compl_bot, ROQ.coe_top]; exact convex_univ
  · simp [convex_univ]
  · rw [compl_top, ROQ.coe_bot]; exact convex_empty

/-- Characterization of rational open half-spaces in `ROQ(ℝⁿ)` (`main.tex:296`, repaired to
exclude `⊥` and `⊤`): `r : ROQ n` is a rational open half-space if and only if `r ≠ ⊥`, `r ≠ ⊤`,
`r` is convex, and `rᶜ` is convex. -/
theorem isRationalHalfSpace_iff_convex_compl (r : ROQ n) :
    ROQ.IsRationalHalfSpace r ↔
      r ≠ ⊥ ∧ r ≠ ⊤ ∧
      Convex ℝ (r : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex ℝ ((rᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro hr
    exact ⟨ROQ.isRationalHalfSpace_ne_bot hr, ROQ.isRationalHalfSpace_ne_top hr,
      ROQ.isRationalHalfSpace_convex hr,
      ROQ.isRationalHalfSpace_convex (ROQ.isRationalHalfSpace_compl hr)⟩
  · rintro ⟨hr_bot, hr_top, hconv, hconv_c⟩
    have hr_ne : (r : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
      (ROQ.ne_bot_iff_nonempty r).mp hr_bot
    have hrc_bot : rᶜ ≠ ⊥ := fun h => hr_top (compl_eq_bot.mp h)
    have hrc_ne : ((rᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
      (ROQ.ne_bot_iff_nonempty rᶜ).mp hrc_bot
    have hdisj : Disjoint (r : Set (EuclideanSpace ℝ (Fin n))) ((rᶜ : ROQ n) : Set _) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← ROQ.coe_inf, inf_compl_eq_bot, ROQ.coe_bot]
    obtain ⟨f, u, hfr, hfrc⟩ := geometric_hahn_banach_open hconv r.isOpen hconv_c hdisj
    have hf_ne : f ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hr_ne
      obtain ⟨y, hy⟩ := hrc_ne
      have h1 := hfr x hx
      have h2 := hfrc y hy
      rw [h0] at h1 h2
      simp only [zero_apply] at h1 h2
      linarith
    have hf_lin_ne : f.toLinearMap ≠ 0 := fun h0 => hf_ne (ContinuousLinearMap.ext fun x => by
      change f.toLinearMap x = 0; rw [h0]; rfl)
    have hreq : (r : Set (EuclideanSpace ℝ (Fin n))) = {x | f x < u} := by
      refine subset_antisymm (fun x hx => hfr x hx) ?_
      let H : Set (EuclideanSpace ℝ (Fin n)) := {x | f x < u}
      have hHopen : IsOpen H := isOpen_lt f.continuous continuous_const
      have hHsub : H ⊆ closure (r : Set (EuclideanSpace ℝ (Fin n))) := by
        intro x hx
        by_contra hnotcl
        have hxrc : x ∈ ((rᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [ROQ.coe_compl_eq_interior_compl, interior_compl]
          exact hnotcl
        have h1 : f x < u := hx
        have h2 : u ≤ f x := hfrc x hxrc
        linarith
      have hHint : H ⊆ interior (closure (r : Set (EuclideanSpace ℝ (Fin n)))) :=
        interior_maximal hHsub hHopen
      rw [← isRegularOpen_iff.mp r.isRegularOpen] at hHint
      exact hHint
    have hex_v : ∃ v : EuclideanSpace ℝ (Fin n), f v = 1 := by
      have hex0 : ∃ v, f v ≠ 0 := by
        by_contra h; push Not at h; exact hf_ne (ContinuousLinearMap.ext h)
      obtain ⟨v, hv⟩ := hex0
      exact ⟨(f v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
    have hfront : frontier (r : Set (EuclideanSpace ℝ (Fin n))) = {x | f x = u} := by
      rw [hreq, frontier, (isOpen_lt f.continuous continuous_const).interior_eq]
      have hcl : closure {x | f x < u} = {x | f x ≤ u} := by
        refine subset_antisymm
          (closure_minimal (fun x (hx : f x < u) => le_of_lt hx)
            (isClosed_le f.continuous continuous_const)) ?_
        intro x hx
        obtain ⟨v, hv⟩ := hex_v
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 => by
          rw [h0, map_zero] at hv; norm_num at hv
        let t : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hε (by positivity)
        refine ⟨x - t • v, ?_, ?_⟩
        · change f (x - t • v) < u
          rw [map_sub, map_smul, smul_eq_mul, hv, mul_one]
          have hx' : f x ≤ u := hx
          linarith
        · rw [dist_eq_norm, show x - (x - t • v) = t • v by abel, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          dsimp [t]
          have hne : ‖v‖ ≠ 0 := hv_pos.ne'
          field_simp [hne]
          linarith
      rw [hcl]
      ext x
      simp only [mem_sdiff, mem_ofPred_eq, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
    obtain ⟨m, a, c, ha, hsub⟩ := ROQ.frontier_subset_finite_hyperplanes r
    rw [hfront] at hsub
    obtain ⟨i, hi⟩ := exists_hyperplane_eq_of_subset_iUnion f.toLinearMap hf_lin_ne u a c ha hsub
    let gi : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := ratDot (a i)
        map_add' := ratDot_add (a i)
        map_smul' := fun s x => by simpa [smul_eq_mul] using ratDot_smul (a i) s x }
    have hgi_ne : gi ≠ 0 := by
      intro h0
      obtain ⟨v, hv⟩ := exists_ratDot_eq_one (ha i)
      have hv0 : gi v = 0 := by rw [h0]; rfl
      change ratDot (a i) v = 0 at hv0
      linarith
    obtain ⟨lam, hlam_ne, hlam_eq, hlam_c⟩ :=
      hyperplane_proportional_of_subset f.toLinearMap gi hf_lin_ne hgi_ne u (c i) (by
        intro x hx
        have hmem : x ∈ rationalHyperplane (a i) (c i) := by rw [← hi]; exact hx
        exact (mem_rationalHyperplane_iff (a i) (c i) x).mp hmem)
    rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
    · rw [ROQ.isRationalHalfSpace_iff]
      refine ⟨a i, ha i, c i, ?_⟩
      apply SetLike.coe_injective
      rw [hreq, ROQ.coe_rationalHalfSpace]
      ext x
      rw [mem_rationalHalfSpaceSet_iff]
      have hgx : ratDot (a i) x = lam * f x := hlam_eq x
      change f x < u ↔ (c i : ℝ) < ratDot (a i) x
      rw [hgx, hlam_c]
      exact (mul_lt_mul_left_of_neg hlam_neg).symm
    · rw [ROQ.isRationalHalfSpace_iff]
      refine ⟨-(a i), neg_ne_zero.mpr (ha i), -(c i), ?_⟩
      apply SetLike.coe_injective
      rw [hreq, ROQ.coe_rationalHalfSpace]
      ext x
      rw [mem_rationalHalfSpaceSet_iff, ratDot_neg_left, Rat.cast_neg]
      have hgx : ratDot (a i) x = lam * f x := hlam_eq x
      change f x < u ↔ -(c i : ℝ) < -ratDot (a i) x
      rw [hgx, hlam_c]
      constructor
      · intro hx
        have := mul_lt_mul_of_pos_left hx hlam_pos
        linarith
      · intro hx
        have hlt : lam * f x < lam * u := by linarith
        exact (mul_lt_mul_iff_right₀ hlam_pos).mp hlt

/-- The predicate `IsRationalHalfSpace` is parameter-free first-order definable in `Mⁿ`. -/
theorem spatialDef_isRationalHalfSpace {n : ℕ} {α : Type*} (i : α) :
    SpatialDef n (fun v : α → ROQ n => ROQ.IsRationalHalfSpace (v i)) := by
  have hcompl_conv : SpatialDef n (fun v : α → ROQ n =>
      Convex ℝ (((v i)ᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hbody : SpatialDef n (fun w : Option α → ROQ n =>
        w none = (w (some i))ᶜ ∧
        Convex ℝ ((w none : ROQ n) : Set (EuclideanSpace ℝ (Fin n)))) :=
      (spatialDef_eq_compl none (some i)).and (spatialDef_conv none)
    exact spatialDef_congr hbody.exists_var (fun v => by
      constructor
      · rintro ⟨x, hx, hconv⟩
        simp only [Option.elim'_none, Option.elim'_some] at hx hconv
        rw [← hx]; exact hconv
      · intro hconv; exact ⟨(v i)ᶜ, rfl, hconv⟩)
  have h := ((spatialDef_eq_bot i).not.and ((spatialDef_eq_top i).not.and
    ((spatialDef_conv i).and hcompl_conv)))
  exact spatialDef_congr h (fun v => (isRationalHalfSpace_iff_convex_compl (v i)).symm)

/-- Equality of two rational open half-spaces holds if and only if their defining normal vectors
and offsets are positive rational multiples of each other. -/
theorem rationalHalfSpace_eq_iff {a₁ a₂ : Fin n → ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℚ) :
    ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂ ↔
      ∃ q : ℚ, 0 < q ∧ a₂ = q • a₁ ∧ c₂ = q * c₁ := by
  constructor
  · intro heq
    have hset : rationalHalfSpaceSet a₁ c₁ = rationalHalfSpaceSet a₂ c₂ := by
      have h := congrArg (fun r : ROQ n => (r : Set (EuclideanSpace ℝ (Fin n)))) heq
      rwa [ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace] at h
    have hfr : rationalHyperplane a₁ c₁ = rationalHyperplane a₂ c₂ := by
      rw [← frontier_rationalHalfSpaceSet ha₁ c₁, ← frontier_rationalHalfSpaceSet ha₂ c₂, hset]
    let f₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := ratDot a₁
        map_add' := ratDot_add a₁
        map_smul' := fun r x => by simpa [smul_eq_mul] using ratDot_smul a₁ r x }
    let f₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := ratDot a₂
        map_add' := ratDot_add a₂
        map_smul' := fun r x => by simpa [smul_eq_mul] using ratDot_smul a₂ r x }
    have hf₁ : f₁ ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := exists_ratDot_eq_one ha₁
      have : f₁ v = 0 := by rw [h0]; rfl
      change ratDot a₁ v = 0 at this; linarith
    have hf₂ : f₂ ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := exists_ratDot_eq_one ha₂
      have : f₂ v = 0 := by rw [h0]; rfl
      change ratDot a₂ v = 0 at this; linarith
    obtain ⟨r, hr_ne, hreq, hrc⟩ := hyperplane_proportional_of_subset f₁ f₂ hf₁ hf₂ c₁ c₂
      (by
        intro x hx
        have hx1 : x ∈ rationalHyperplane a₁ c₁ := (mem_rationalHyperplane_iff a₁ c₁ x).mpr hx
        exact (mem_rationalHyperplane_iff a₂ c₂ x).mp (hfr.subset hx1))
    have hr_pos : 0 < r := by
      obtain ⟨v, hv⟩ := exists_ratDot_eq_one ha₁
      let x := ((c₁ : ℝ) + 1) • v
      have hx1 : x ∈ rationalHalfSpaceSet a₁ c₁ := by
        rw [mem_rationalHalfSpaceSet_iff, ratDot_smul, hv, mul_one]; linarith
      have hx2 : x ∈ rationalHalfSpaceSet a₂ c₂ := hset ▸ hx1
      have hdot2 : ratDot a₂ x = r * ratDot a₁ x := hreq x
      have hx2' : (c₂ : ℝ) < ratDot a₂ x := (mem_rationalHalfSpaceSet_iff a₂ c₂ x).mp hx2
      have hx1' : (c₁ : ℝ) < ratDot a₁ x := (mem_rationalHalfSpaceSet_iff a₁ c₁ x).mp hx1
      rw [hdot2, hrc] at hx2'
      nlinarith
    have hex_i : ∃ i : Fin n, a₁ i ≠ 0 := by
      by_contra hall; push Not at hall; exact ha₁ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let q : ℚ := a₂ i₀ / a₁ i₀
    have hcoeff : ∀ j : Fin n, (a₂ j : ℝ) = r * (a₁ j : ℝ) := by
      intro j
      have hj := hreq (WithLp.toLp 2 (fun k : Fin n => if k = j then (1 : ℝ) else 0))
      have hd : ∀ (a : Fin n → ℚ),
          ratDot a (WithLp.toLp 2 (fun k : Fin n => if k = j then (1 : ℝ) else 0)) = (a j : ℝ) := by
        intro a
        rw [ratDot_eq_sum]
        have hterm : ∀ k : Fin n, (a k : ℝ) *
            (WithLp.toLp 2 (fun l : Fin n => if l = j then (1 : ℝ) else 0)) k =
            if k = j then (a k : ℝ) else 0 := by
          intro k; by_cases hk : k = j <;> simp [hk]
        simp [hterm]
      simpa [f₁, f₂, hd] using hj
    have hqr : (q : ℝ) = r := by
      have hi₀R : (a₁ i₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi₀
      rw [show (q : ℝ) = (a₂ i₀ : ℝ) / (a₁ i₀ : ℝ) by simp [q]]
      rw [hcoeff i₀, mul_div_cancel_right₀ _ hi₀R]
    refine ⟨q, by exact_mod_cast (hqr.symm ▸ hr_pos), ?_, ?_⟩
    · funext j
      exact_mod_cast (hqr.symm ▸ hcoeff j)
    · exact_mod_cast (hqr.symm ▸ hrc)
  · rintro ⟨q, hq, rfl, rfl⟩
    apply SetLike.coe_injective
    rw [ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
    ext x
    rw [mem_rationalHalfSpaceSet_iff, mem_rationalHalfSpaceSet_iff, ratDot_smul_left, Rat.cast_mul]
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact (mul_lt_mul_iff_right₀ hqR).symm

/-- Two rational open half-spaces share the same bounding hyperplane iff they are equal or
complementary. -/
theorem rationalHalfSpace_sameBoundary_iff {a₁ a₂ : Fin n → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℚ) :
    (ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂ ∨
      ROQ.rationalHalfSpace a₁ ha₁ c₁ = (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ) ↔
      ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁ ∧ c₂ = q * c₁ := by
  rw [ROQ.rationalHalfSpace_compl, rationalHalfSpace_eq_iff, rationalHalfSpace_eq_iff]
  constructor
  · rintro (⟨q, hq, ha, hc⟩ | ⟨q, hq, ha, hc⟩)
    · exact ⟨q, hq.ne', ha, hc⟩
    · refine ⟨-q, neg_ne_zero.mpr hq.ne', ?_, ?_⟩
      · have h1 : a₂ = -(q • a₁) := by rw [← neg_neg a₂, ha]
        rw [h1, neg_smul]
      · linarith
  · rintro ⟨q, hq, ha, hc⟩
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · right
      refine ⟨-q, neg_pos.mpr hlt, ?_, ?_⟩
      · rw [ha, neg_smul]
      · rw [hc]; ring
    · left
      exact ⟨q, hgt, ha, hc⟩

end HalfSpaceCharacterization

section ParallelAndCorners

variable {n : ℕ}

/-- Two rational half-spaces have distinct parallel bounding hyperplanes (`main.tex:299`, repaired
to exclude `⊥` and `⊤`). -/
def IsParallelHalfSpaces (h₁ h₂ : ROQ n) : Prop :=
  ROQ.IsRationalHalfSpace h₁ ∧ ROQ.IsRationalHalfSpace h₂ ∧
    h₁ ≠ h₂ ∧ h₁ ≠ h₂ᶜ ∧
    (h₁ ⊓ h₂ = ⊥ ∨ h₁ ⊓ h₂ᶜ = ⊥ ∨ h₁ᶜ ⊓ h₂ = ⊥ ∨ h₁ᶜ ⊓ h₂ᶜ = ⊥)

/-- Characterization of `IsParallelHalfSpaces` by its defining conjuncts. -/
theorem isParallelHalfSpaces_mem_iff (h₁ h₂ : ROQ n) :
    IsParallelHalfSpaces h₁ h₂ ↔
      ROQ.IsRationalHalfSpace h₁ ∧ ROQ.IsRationalHalfSpace h₂ ∧
      h₁ ≠ h₂ ∧ h₁ ≠ h₂ᶜ ∧
      (h₁ ⊓ h₂ = ⊥ ∨ h₁ ⊓ h₂ᶜ = ⊥ ∨ h₁ᶜ ⊓ h₂ = ⊥ ∨ h₁ᶜ ⊓ h₂ᶜ = ⊥) := by
  rfl

/-- Two rational half-spaces have non-parallel, non-coincident bounding hyperplanes
(`main.tex:301`, `line(x, y)` in 3D). -/
def IsIntersectingHalfSpaces (h₁ h₂ : ROQ n) : Prop :=
  ROQ.IsRationalHalfSpace h₁ ∧ ROQ.IsRationalHalfSpace h₂ ∧
    h₁ ⊓ h₂ ≠ ⊥ ∧ h₁ ⊓ h₂ᶜ ≠ ⊥ ∧ h₁ᶜ ⊓ h₂ ≠ ⊥ ∧ h₁ᶜ ⊓ h₂ᶜ ≠ ⊥

/-- Characterization of `IsIntersectingHalfSpaces` by its defining conjuncts. -/
theorem isIntersectingHalfSpaces_iff (h₁ h₂ : ROQ n) :
    IsIntersectingHalfSpaces h₁ h₂ ↔
      ROQ.IsRationalHalfSpace h₁ ∧ ROQ.IsRationalHalfSpace h₂ ∧
      h₁ ⊓ h₂ ≠ ⊥ ∧ h₁ ⊓ h₂ᶜ ≠ ⊥ ∧ h₁ᶜ ⊓ h₂ ≠ ⊥ ∧ h₁ᶜ ⊓ h₂ᶜ ≠ ⊥ := by
  rfl

/-- First-order definability of `IsParallelHalfSpaces` in `Mⁿ`. -/
theorem spatialDef_isParallelHalfSpaces {α : Type*} (i j : α) :
    SpatialDef n (fun v : α → ROQ n => IsParallelHalfSpaces (v i) (v j)) := by
  have hne_c : SpatialDef n (fun v : α → ROQ n => v i ≠ (v j)ᶜ) := by
    have hbody : SpatialDef n (fun w : Option α → ROQ n =>
        w none = (w (some j))ᶜ ∧ w (some i) = w none) :=
      (spatialDef_eq_compl none (some j)).and (spatialDef_eq (some i) none)
    exact spatialDef_congr hbody.exists_var.not (fun v => by
      push Not
      constructor
      · intro h heq; exact h (v j)ᶜ rfl heq
      · intro h x hx heq; exact h (heq.trans hx))
  have hdisj : ∀ (b₁ b₂ : Bool), SpatialDef n (fun v : α → ROQ n =>
      (if b₁ then v i else (v i)ᶜ) ⊓ (if b₂ then v j else (v j)ᶜ) = ⊥) := by
    intro b₁ b₂
    let σ : Fin 2 → Bool := ![b₁, b₂]
    have h := (spatialDef_signedInf_ne_bot (n := n) σ).not.comp ![i, j]
    refine spatialDef_congr h (fun v => ?_)
    have hfin : (Finset.univ.inf fun k : Fin 2 =>
        if σ k then v (![i, j] k) else (v (![i, j] k))ᶜ) =
        (if b₁ then v i else (v i)ᶜ) ⊓ (if b₂ then v j else (v j)ᶜ) := by
      cases b₁ <;> cases b₂ <;> simp [Fin.univ_succ, σ]
    simp only [Function.comp_apply, not_not, hfin]
  have h := (spatialDef_isRationalHalfSpace i).and ((spatialDef_isRationalHalfSpace j).and
    ((spatialDef_eq i j).not.and (hne_c.and
      ((hdisj true true).or ((hdisj true false).or ((hdisj false true).or (hdisj false false)))))))
  exact spatialDef_congr h (fun _ => Iff.rfl)

/-- First-order definability of `IsIntersectingHalfSpaces` in `Mⁿ`. -/
theorem spatialDef_isIntersectingHalfSpaces {α : Type*} (i j : α) :
    SpatialDef n (fun v : α → ROQ n => IsIntersectingHalfSpaces (v i) (v j)) := by
  have hne : ∀ (b₁ b₂ : Bool), SpatialDef n (fun v : α → ROQ n =>
      (if b₁ then v i else (v i)ᶜ) ⊓ (if b₂ then v j else (v j)ᶜ) ≠ ⊥) := by
    intro b₁ b₂
    let σ : Fin 2 → Bool := ![b₁, b₂]
    have h := (spatialDef_signedInf_ne_bot (n := n) σ).comp ![i, j]
    refine spatialDef_congr h (fun v => ?_)
    have hfin : (Finset.univ.inf fun k : Fin 2 =>
        if σ k then v (![i, j] k) else (v (![i, j] k))ᶜ) =
        (if b₁ then v i else (v i)ᶜ) ⊓ (if b₂ then v j else (v j)ᶜ) := by
      cases b₁ <;> cases b₂ <;> simp [Fin.univ_succ, σ]
    simp only [Function.comp_apply, hfin]
  have h := (spatialDef_isRationalHalfSpace i).and ((spatialDef_isRationalHalfSpace j).and
    ((hne true true).and ((hne true false).and ((hne false true).and (hne false false)))))
  exact spatialDef_congr h (fun _ => Iff.rfl)

/-- Algebraic characterization of `IsParallelHalfSpaces`: parallel bounding hyperplanes have
proportional normal vectors and non-proportional offsets. -/
theorem isParallelHalfSpaces_iff {a₁ a₂ : Fin n → ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℚ) :
    IsParallelHalfSpaces (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂) ↔
      ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁ ∧ c₂ ≠ q * c₁ := by
  have h1 : ROQ.IsRationalHalfSpace (ROQ.rationalHalfSpace a₁ ha₁ c₁) :=
    ROQ.isRationalHalfSpace_rationalHalfSpace a₁ ha₁ c₁
  have h2 : ROQ.IsRationalHalfSpace (ROQ.rationalHalfSpace a₂ ha₂ c₂) :=
    ROQ.isRationalHalfSpace_rationalHalfSpace a₂ ha₂ c₂
  constructor
  · rintro ⟨_, _, hne1, hne2, hdisj⟩
    have hnot_same : ¬ (∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁ ∧ c₂ = q * c₁) := by
      rw [← rationalHalfSpace_sameBoundary_iff ha₁ ha₂ c₁ c₂]
      push Not
      exact ⟨hne1, hne2⟩
    by_contra hnot_prop
    push Not at hnot_prop
    have hlin : ∀ (s₁ s₂ : ℝ), s₁ * (1 : ℝ) ≠ 0 → s₂ * (1 : ℝ) ≠ 0 →
        ∃ x : EuclideanSpace ℝ (Fin n),
          s₁ * (ratDot a₁ x - (c₁ : ℝ)) > 0 ∧ s₂ * (ratDot a₂ x - (c₂ : ℝ)) > 0 := by
      intro s₁ s₂ hs₁ hs₂
      have hnot_col : ¬ ∃ q : ℚ, a₂ = q • a₁ := by
        rintro ⟨q, hq⟩
        have hq0 : q ≠ 0 := by
          intro h0; subst h0; rw [zero_smul] at hq; exact ha₂ hq
        have hc := hnot_prop q hq0 hq
        exact hnot_same ⟨q, hq0, hq, hc⟩
      have hnot_colR : ∀ r : ℝ, ∃ v : EuclideanSpace ℝ (Fin n), ratDot a₂ v ≠ r * ratDot a₁ v := by
        intro r
        by_contra hall
        push Not at hall
        have hex_i : ∃ i : Fin n, a₁ i ≠ 0 := by
          by_contra h0; push Not at h0; exact ha₁ (funext h0)
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hcoeff : ∀ j : Fin n, (a₂ j : ℝ) = r * (a₁ j : ℝ) := by
          intro j
          have hj := hall (WithLp.toLp 2 (fun k : Fin n => if k = j then (1 : ℝ) else 0))
          have hd : ∀ (a : Fin n → ℚ),
              ratDot a (WithLp.toLp 2 (fun k : Fin n => if k = j then (1 : ℝ) else 0)) =
                (a j : ℝ) := by
            intro a; rw [ratDot_eq_sum]
            have hterm : ∀ k : Fin n, (a k : ℝ) *
                (WithLp.toLp 2 (fun l : Fin n => if l = j then (1 : ℝ) else 0)) k =
                if k = j then (a k : ℝ) else 0 := by
              intro k; by_cases hk : k = j <;> simp [hk]
            simp [hterm]
          simpa [hd] using hj
        let q : ℚ := a₂ i₀ / a₁ i₀
        have hqr : (q : ℝ) = r := by
          have hi₀R : (a₁ i₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi₀
          rw [show (q : ℝ) = (a₂ i₀ : ℝ) / (a₁ i₀ : ℝ) by simp [q]]
          rw [hcoeff i₀, mul_div_cancel_right₀ _ hi₀R]
        apply hnot_col
        refine ⟨q, funext fun j => ?_⟩
        exact_mod_cast (hqr.symm ▸ hcoeff j)
      obtain ⟨u₁, hu₁⟩ := exists_ratDot_eq_one ha₁
      obtain ⟨v, hv⟩ := hnot_colR (ratDot a₂ u₁)
      let w₂ : EuclideanSpace ℝ (Fin n) := v - (ratDot a₁ v) • u₁
      have hw₂_1 : ratDot a₁ w₂ = 0 := by
        dsimp only [w₂]
        rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₁ v • u₁) = (-ratDot a₁ v) • u₁ by simp,
          ratDot_smul, hu₁]
        ring
      have hw₂_2 : ratDot a₂ w₂ ≠ 0 := by
        dsimp only [w₂]
        rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₁ v • u₁) = (-ratDot a₁ v) • u₁ by simp,
          ratDot_smul]
        intro h0
        apply hv
        linarith
      let e₂ : EuclideanSpace ℝ (Fin n) := (ratDot a₂ w₂)⁻¹ • w₂
      have he₂_1 : ratDot a₁ e₂ = 0 := by rw [ratDot_smul, hw₂_1, mul_zero]
      have he₂_2 : ratDot a₂ e₂ = 1 := by rw [ratDot_smul, inv_mul_cancel₀ hw₂_2]
      let e₁ : EuclideanSpace ℝ (Fin n) := u₁ - (ratDot a₂ u₁) • e₂
      have he₁_1 : ratDot a₁ e₁ = 1 := by
        dsimp only [e₁]
        rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₂ u₁ • e₂) = (-ratDot a₂ u₁) • e₂ by simp,
          ratDot_smul, hu₁, he₂_1]
        ring
      have he₁_2 : ratDot a₂ e₁ = 0 := by
        dsimp only [e₁]
        rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₂ u₁ • e₂) = (-ratDot a₂ u₁) • e₂ by simp,
          ratDot_smul, he₂_2]
        ring
      let t₁ : ℝ := (c₁ : ℝ) + s₁⁻¹
      let t₂ : ℝ := (c₂ : ℝ) + s₂⁻¹
      refine ⟨t₁ • e₁ + t₂ • e₂, ?_, ?_⟩
      · rw [ratDot_add, ratDot_smul, ratDot_smul, he₁_1, he₂_1]
        have hs1ne : s₁ ≠ 0 := by simpa using hs₁
        have : s₁ * (t₁ * 1 + t₂ * 0 - (c₁ : ℝ)) = 1 := by
          dsimp [t₁]; field_simp [hs1ne]; ring
        linarith
      · rw [ratDot_add, ratDot_smul, ratDot_smul, he₁_2, he₂_2]
        have hs2ne : s₂ ≠ 0 := by simpa using hs₂
        have : s₂ * (t₁ * 0 + t₂ * 1 - (c₂ : ℝ)) = 1 := by
          dsimp [t₂]; field_simp [hs2ne]; ring
        linarith
    rcases hdisj with h | h | h | h
    · obtain ⟨x, hx1, hx2⟩ := hlin 1 1 (by norm_num) (by norm_num)
      have hmem : x ∈ ((ROQ.rationalHalfSpace a₁ ha₁ c₁ ⊓ ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ n) :
          Set (EuclideanSpace ℝ (Fin n))) := by
        rw [ROQ.coe_inf, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        exact ⟨(mem_rationalHalfSpaceSet_iff _ _ _).mpr (by linarith),
          (mem_rationalHalfSpaceSet_iff _ _ _).mpr (by linarith)⟩
      rw [h, ROQ.coe_bot] at hmem; exact hmem
    · obtain ⟨x, hx1, hx2⟩ := hlin 1 (-1) (by norm_num) (by norm_num)
      have hmem : x ∈ ((ROQ.rationalHalfSpace a₁ ha₁ c₁ ⊓
          (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [ROQ.coe_inf, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
          ROQ.coe_rationalHalfSpace]
        exact ⟨(mem_rationalHalfSpaceSet_iff _ _ _).mpr (by linarith),
          (mem_rationalHalfSpaceSet_iff _ _ _).mpr
            (by rw [Rat.cast_neg, ratDot_neg_left]; linarith)⟩
      rw [h, ROQ.coe_bot] at hmem; exact hmem
    · obtain ⟨x, hx1, hx2⟩ := hlin (-1) 1 (by norm_num) (by norm_num)
      have hmem : x ∈ (((ROQ.rationalHalfSpace a₁ ha₁ c₁)ᶜ ⊓
          ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [ROQ.coe_inf, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
          ROQ.coe_rationalHalfSpace]
        exact ⟨(mem_rationalHalfSpaceSet_iff _ _ _).mpr
            (by rw [Rat.cast_neg, ratDot_neg_left]; linarith),
          (mem_rationalHalfSpaceSet_iff _ _ _).mpr (by linarith)⟩
      rw [h, ROQ.coe_bot] at hmem; exact hmem
    · obtain ⟨x, hx1, hx2⟩ := hlin (-1) (-1) (by norm_num) (by norm_num)
      have hmem : x ∈ (((ROQ.rationalHalfSpace a₁ ha₁ c₁)ᶜ ⊓
          (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [ROQ.coe_inf, ROQ.rationalHalfSpace_compl, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        exact ⟨(mem_rationalHalfSpaceSet_iff _ _ _).mpr
            (by rw [Rat.cast_neg, ratDot_neg_left]; linarith),
          (mem_rationalHalfSpaceSet_iff _ _ _).mpr
            (by rw [Rat.cast_neg, ratDot_neg_left]; linarith)⟩
      rw [h, ROQ.coe_bot] at hmem; exact hmem
  · rintro ⟨q, hq, rfl, hcne⟩
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · intro heq
      obtain ⟨q', hq', ha', hc'⟩ := (rationalHalfSpace_eq_iff ha₁ ha₂ c₁ c₂).mp heq
      have hqq : q = q' := by
        have hex : ∃ i : Fin n, a₁ i ≠ 0 := by
          by_contra h0; push Not at h0; exact ha₁ (funext h0)
        obtain ⟨i, hi⟩ := hex
        have := congrFun ha' i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_right_cancel₀ hi this
      exact hcne (hqq ▸ hc')
    · intro heq
      rw [ROQ.rationalHalfSpace_compl] at heq
      obtain ⟨q', hq', ha', hc'⟩ :=
        (rationalHalfSpace_eq_iff ha₁ (neg_ne_zero.mpr ha₂) c₁ (-c₂)).mp heq
      have hqq : -q = q' := by
        have hex : ∃ i : Fin n, a₁ i ≠ 0 := by
          by_contra h0; push Not at h0; exact ha₁ (funext h0)
        obtain ⟨i, hi⟩ := hex
        have := congrFun ha' i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
        have h' : (-q) * a₁ i = q' * a₁ i := by linarith
        exact mul_right_cancel₀ hi h'
      apply hcne
      rw [← hqq] at hc'
      linarith
    · rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
      · rcases lt_or_gt_of_ne hcne with hclt | hcgt
        · right; right; right
          apply SetLike.coe_injective
          rw [ROQ.coe_inf, ROQ.rationalHalfSpace_compl, ROQ.rationalHalfSpace_compl,
            ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace, ROQ.coe_bot]
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            mem_rationalHalfSpaceSet_iff, ratDot_neg_left, ratDot_smul_left, Rat.cast_neg]
          intro hx1 hx2
          have hqR : (q : ℝ) < 0 := by exact_mod_cast hq_neg
          have hcltR : (c₂ : ℝ) < (q : ℝ) * (c₁ : ℝ) := by exact_mod_cast hclt
          nlinarith
        · left
          apply SetLike.coe_injective
          rw [ROQ.coe_inf, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace, ROQ.coe_bot]
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            mem_rationalHalfSpaceSet_iff, ratDot_smul_left]
          intro hx1 hx2
          have hqR : (q : ℝ) < 0 := by exact_mod_cast hq_neg
          have hcgtR : (q : ℝ) * (c₁ : ℝ) < (c₂ : ℝ) := by exact_mod_cast hcgt
          nlinarith
      · rcases lt_or_gt_of_ne hcne with hclt | hcgt
        · right; left
          apply SetLike.coe_injective
          rw [ROQ.coe_inf, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
            ROQ.coe_rationalHalfSpace, ROQ.coe_bot]
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            mem_rationalHalfSpaceSet_iff, ratDot_neg_left, ratDot_smul_left, Rat.cast_neg]
          intro hx1 hx2
          have hqR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
          have hcltR : (c₂ : ℝ) < (q : ℝ) * (c₁ : ℝ) := by exact_mod_cast hclt
          nlinarith
        · right; right; left
          apply SetLike.coe_injective
          rw [ROQ.coe_inf, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
            ROQ.coe_rationalHalfSpace, ROQ.coe_bot]
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            mem_rationalHalfSpaceSet_iff, ratDot_neg_left, ratDot_smul_left, Rat.cast_neg]
          intro hx1 hx2
          have hqR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
          have hcgtR : (q : ℝ) * (c₁ : ℝ) < (c₂ : ℝ) := by exact_mod_cast hcgt
          nlinarith

/-- Two rational half-spaces are parallel or have coincident bounding hyperplanes iff their normal
vectors are proportional over `ℚ`. -/
theorem parallelOrSameBoundary_iff {a₁ a₂ : Fin n → ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℚ) :
    (IsParallelHalfSpaces (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂) ∨
      ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂ ∨
      ROQ.rationalHalfSpace a₁ ha₁ c₁ = (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ) ↔
      ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁ := by
  rw [isParallelHalfSpaces_iff ha₁ ha₂ c₁ c₂, rationalHalfSpace_sameBoundary_iff ha₁ ha₂ c₁ c₂]
  constructor
  · rintro (⟨q, hq, ha, _⟩ | ⟨q, hq, ha, _⟩) <;> exact ⟨q, hq, ha⟩
  · rintro ⟨q, hq, ha⟩
    by_cases hc : c₂ = q * c₁
    · exact Or.inr ⟨q, hq, ha, hc⟩
    · exact Or.inl ⟨q, hq, ha, hc⟩

/-- `n` rational open half-spaces in `ℝⁿ` form an `n`-corner if all `2ⁿ` signed intersections are
nonempty. -/
def IsNCorner (h : Fin n → ROQ n) : Prop :=
  (∀ i, ROQ.IsRationalHalfSpace (h i)) ∧
    ∀ σ : Fin n → Bool, Finset.univ.inf (fun i => if σ i then h i else (h i)ᶜ) ≠ ⊥

/-- Characterization of `IsNCorner` by its defining conjuncts. -/
theorem isNCorner_iff (h : Fin n → ROQ n) :
    IsNCorner h ↔
      (∀ i, ROQ.IsRationalHalfSpace (h i)) ∧
      ∀ σ : Fin n → Bool, Finset.univ.inf (fun i => if σ i then h i else (h i)ᶜ) ≠ ⊥ := by
  rfl

/-- First-order definability of `IsNCorner` in `Mⁿ`. -/
theorem spatialDef_isNCorner {α : Type*} (idx : Fin n → α) :
    SpatialDef n (fun v : α → ROQ n => IsNCorner (fun i => v (idx i))) :=
  (spatialDef_forall_finite fun i => spatialDef_isRationalHalfSpace (idx i)).and
    (spatialDef_forall_finite fun σ => (spatialDef_signedInf_ne_bot (n := n) σ).comp idx)

/-- `n` rational half-spaces form an `n`-corner if and only if the `n × n` matrix of their normal
vectors has nonzero determinant. -/
theorem isNCorner_iff_det_ne_zero {a : Fin n → (Fin n → ℚ)} (ha : ∀ i, a i ≠ 0) (c : Fin n → ℚ) :
    IsNCorner (fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i)) ↔ (Matrix.of a).det ≠ 0 := by
  let h : Fin n → ROQ n := fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i)
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of a
  constructor
  · rintro ⟨_, hcor⟩ hdet
    have hdep : ∃ lam : Fin n → ℚ, lam ≠ 0 ∧ A.transpose.mulVec lam = 0 := by
      have hdetT : A.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
      obtain ⟨lam, hlam_ne, hlam_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      exact ⟨lam, hlam_ne, hlam_mul⟩
    obtain ⟨lam, hlam_ne, hlam_mul⟩ := hdep
    let d : ℚ := ∑ i : Fin n, lam i * c i
    let σ : Fin n → Bool := fun i =>
      if 0 ≤ d then decide (0 < lam i) else decide (lam i < 0)
    have hne := hcor σ
    rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf] at hne
    obtain ⟨x, hx⟩ := hne
    have hsign : ∀ i : Fin n, lam i ≠ 0 →
        (if 0 ≤ d then 0 < (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ))
          else (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ)) < 0) := by
      intro i hli
      have hxi : x ∈ ((if σ i then h i else (h i)ᶜ : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) :=
        mem_iInter₂.mp hx i (Finset.mem_univ i)
      by_cases hd : 0 ≤ d
      · simp only [hd, ↓reduceIte]
        by_cases hpos : 0 < lam i
        · have hσ : σ i = true := by simp [σ, hd, hpos]
          rw [hσ] at hxi
          simp only [↓reduceIte, h, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff] at hxi
          have hposR : (0 : ℝ) < (lam i : ℝ) := by exact_mod_cast hpos
          exact mul_pos hposR (sub_pos.mpr hxi)
        · have hneg : lam i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hli
          have hσ : σ i = false := by simp [σ, hd, hpos]
          rw [hσ] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte, h, ROQ.rationalHalfSpace_compl,
            ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, Rat.cast_neg,
            ratDot_neg_left] at hxi
          have hnegR : (lam i : ℝ) < 0 := by exact_mod_cast hneg
          exact mul_pos_of_neg_of_neg hnegR (by linarith)
      · simp only [hd, ↓reduceIte]
        by_cases hneg : lam i < 0
        · have hσ : σ i = true := by simp [σ, hd, hneg]
          rw [hσ] at hxi
          simp only [↓reduceIte, h, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff] at hxi
          have hnegR : (lam i : ℝ) < 0 := by exact_mod_cast hneg
          exact mul_neg_of_neg_of_pos hnegR (sub_pos.mpr hxi)
        · have hpos : 0 < lam i := lt_of_le_of_ne (not_lt.mp hneg) hli.symm
          have hσ : σ i = false := by simp [σ, hd, hneg]
          rw [hσ] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte, h, ROQ.rationalHalfSpace_compl,
            ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, Rat.cast_neg,
            ratDot_neg_left] at hxi
          have hposR : (0 : ℝ) < (lam i : ℝ) := by exact_mod_cast hpos
          exact mul_neg_of_pos_of_neg hposR (by linarith)
    have hsum_eq : ∑ i : Fin n, (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ)) = -(d : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hzero : ∑ i : Fin n, (lam i : ℝ) * ratDot (a i) x = 0 := by
        simp_rw [ratDot_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol : ∀ j : Fin n, ∑ i : Fin n, (lam i : ℝ) * ((a i j : ℝ) * x j) = 0 := by
          intro j
          have hj : (A.transpose.mulVec lam) j = 0 := congrFun hlam_mul j
          have hjR : (∑ i : Fin n, (a i j : ℝ) * (lam i : ℝ)) = 0 := by
            have := congrArg ((↑) : ℚ → ℝ) hj
            simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
          calc ∑ i : Fin n, (lam i : ℝ) * ((a i j : ℝ) * x j)
              = (∑ i : Fin n, (a i j : ℝ) * (lam i : ℝ)) * x j := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [hjR, zero_mul]
        simp [hcol]
      rw [hzero, zero_sub]
      simp [d]
    have hex_nz : ∃ i₀ : Fin n, lam i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hlam_ne (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex_nz
    by_cases hd : 0 ≤ d
    · have hsum_pos : 0 < ∑ i : Fin n, (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ)) := by
        apply Finset.sum_pos'
        · intro i _
          by_cases hli : lam i = 0
          · simp [hli]
          · have hpos : (0 : ℝ) < (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ)) := by
              simpa [hd] using hsign i hli
            exact hpos.le
        · exact ⟨i₀, Finset.mem_univ i₀, by simpa [hd] using hsign i₀ hi₀⟩
      have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    · have hsum_neg : ∑ i : Fin n, (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ)) < 0 := by
        apply Finset.sum_neg'
        · intro i _
          by_cases hli : lam i = 0
          · simp [hli]
          · have hneg : (lam i : ℝ) * (ratDot (a i) x - (c i : ℝ)) < (0 : ℝ) := by
              simpa [hd] using hsign i hli
            exact hneg.le
        · exact ⟨i₀, Finset.mem_univ i₀, by simpa [hd] using hsign i₀ hi₀⟩
      have hdR : (d : ℝ) < 0 := by exact_mod_cast (not_le.mp hd)
      linarith
  · intro hdet
    refine ⟨fun i => ROQ.isRationalHalfSpace_rationalHalfSpace (a i) (ha i) (c i), fun σ => ?_⟩
    rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf]
    let target : Fin n → ℚ := fun i => c i + if σ i then 1 else -1
    let p : Fin n → ℚ := A⁻¹.mulVec target
    refine ⟨ratPoint p, mem_iInter₂.mpr fun i _ => ?_⟩
    have hmul : A.mulVec p = target := by
      dsimp [p]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hi_eq : ∑ j : Fin n, a i j * p j = target i := congrFun hmul i
    have hdot : ratDot (a i) (ratPoint p) = (target i : ℝ) := by
      rw [ratDot_ratPoint, hi_eq]
    by_cases hσ : σ i = true
    · simp only [hσ, ↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff]
      rw [hdot]
      simp only [target, hσ, ↓reduceIte, Rat.cast_add, Rat.cast_one]
      linarith
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
        ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left, Rat.cast_neg]
      rw [hdot]
      simp only [target, hσ, Bool.false_eq_true, ↓reduceIte, Rat.cast_add, Rat.cast_neg,
        Rat.cast_one]
      linarith

/-- An `n`-corner of rational half-spaces determines a unique point `ratPoint p` lying on the
intersection of all `n` bounding hyperplanes. -/
theorem isNCorner_unique_point {a : Fin n → (Fin n → ℚ)} (ha : ∀ i, a i ≠ 0) (c : Fin n → ℚ)
    (hcor : IsNCorner (fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i))) :
    let p : Fin n → ℚ := (Matrix.of a)⁻¹.mulVec c
    ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, x ∈ frontier ((ROQ.rationalHalfSpace (a i) (ha i) (c i) : ROQ n) : Set _)) ↔
        x = ratPoint p := by
  intro p x
  have hdet : (Matrix.of a).det ≠ 0 := (isNCorner_iff_det_ne_zero ha c).mp hcor
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of a
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map ((↑) : ℚ → ℝ)
  let AinvR : Matrix (Fin n) (Fin n) ℝ := A⁻¹.map ((↑) : ℚ → ℝ)
  have hinv_mul : AinvR * AR = 1 := by
    have hmul := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    ext i j
    have hij : (A⁻¹ * A) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j := congrFun (congrFun hmul i) j
    have hijR := congrArg ((↑) : ℚ → ℝ) hij
    by_cases h : i = j
    · subst h
      simpa [AR, AinvR, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul] using hijR
    · simpa [AR, AinvR, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, h] using hijR
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  constructor
  · intro hx
    have hvec : AR.mulVec (WithLp.ofLp x) = fun i => (c i : ℝ) := by
      funext i
      have hi := hx i
      rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet (ha i) (c i),
        mem_rationalHyperplane_iff, ratDot_eq_sum] at hi
      simpa [AR, A, Matrix.mulVec, dotProduct] using hi
    have hmul := congrArg AinvR.mulVec hvec
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    rw [ratPoint_apply]
    simpa [p, AinvR, A, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] using hi
  · rintro rfl i
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet (ha i) (c i),
      mem_rationalHyperplane_iff, ratDot_ratPoint]
    have hAp : A.mulVec p = c := by
      dsimp [p]
      rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
    have hi : ∑ j : Fin n, a i j * p j = c i := congrFun hAp i
    rw [hi]

/-- Quantifier-free spatial relation asserting that the corner point of `h` lies inside the open
half-space `g`: every one of the `2ⁿ` orthants determined by `h` meets `g`. -/
def PointInHalfSpace (h : Fin n → ROQ n) (g : ROQ n) : Prop :=
  ∀ σ : Fin n → Bool, (Finset.univ.inf (fun i => if σ i then h i else (h i)ᶜ)) ⊓ g ≠ ⊥

/-- Quantifier-free spatial relation asserting that the corner point of `h` lies on the bounding
hyperplane of `g`. -/
def PointOnBoundary (h : Fin n → ROQ n) (g : ROQ n) : Prop :=
  ¬ PointInHalfSpace h g ∧ ¬ PointInHalfSpace h gᶜ

/-- First-order definability of `PointInHalfSpace` in `Mⁿ`. -/
theorem spatialDef_pointInHalfSpace {α : Type*} (idx : Fin n → α) (j : α) :
    SpatialDef n (fun v : α → ROQ n => PointInHalfSpace (fun i => v (idx i)) (v j)) := by
  refine spatialDef_forall_finite fun σ => ?_
  let σ' : Fin (n + 1) → Bool := Fin.snoc σ true
  let idx' : Fin (n + 1) → α := Fin.snoc idx j
  have h := (spatialDef_signedInf_ne_bot (n := n) σ').comp idx'
  refine spatialDef_congr h (fun v => ?_)
  have hfin : (Finset.univ.inf fun k : Fin (n + 1) =>
      if σ' k then (v ∘ idx') k else ((v ∘ idx') k)ᶜ) =
      (Finset.univ.inf fun i : Fin n => if σ i then v (idx i) else (v (idx i))ᶜ) ⊓ v j := by
    have huniv : (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        true_and, true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) k
    rw [huniv, Finset.inf_insert, Finset.inf_map, inf_comm]
    congr 1
    · refine Finset.inf_congr rfl fun i _ => ?_
      simp [σ', idx', Fin.snoc_castSucc]
    · simp [σ', idx', Fin.snoc_last]
  rw [hfin]

/-- First-order definability of `PointOnBoundary` in `Mⁿ`. -/
theorem spatialDef_pointOnBoundary {α : Type*} (idx : Fin n → α) (j : α) :
    SpatialDef n (fun v : α → ROQ n => PointOnBoundary (fun i => v (idx i)) (v j)) := by
  have hcompl : SpatialDef n (fun v : α → ROQ n =>
      PointInHalfSpace (fun i => v (idx i)) (v j)ᶜ) := by
    have hbody : SpatialDef n (fun w : Option α → ROQ n =>
        w none = (w (some j))ᶜ ∧ PointInHalfSpace (fun i => w (some (idx i))) (w none)) :=
      (spatialDef_eq_compl none (some j)).and
        (spatialDef_pointInHalfSpace (fun i => some (idx i)) none)
    exact spatialDef_congr hbody.exists_var (fun v => by
      constructor
      · rintro ⟨x, hx, hp⟩
        simp only [Option.elim'_none, Option.elim'_some] at hx hp
        rw [← hx]; exact hp
      · intro hp; exact ⟨(v j)ᶜ, rfl, hp⟩)
  exact (spatialDef_pointInHalfSpace idx j).not.and hcompl.not

/-- For an `n`-corner `h` with unique corner point `ratPoint p` and a rational half-space `g`,
`PointInHalfSpace h g` holds if and only if `ratPoint p ∈ g`. -/
theorem pointInHalfSpace_iff_mem {a : Fin n → (Fin n → ℚ)} (ha : ∀ i, a i ≠ 0) (c : Fin n → ℚ)
    (hcor : IsNCorner (fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i)))
    {b : Fin n → ℚ} (hb : b ≠ 0) (d : ℚ) :
    PointInHalfSpace (fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i))
      (ROQ.rationalHalfSpace b hb d) ↔
      ratPoint ((Matrix.of a)⁻¹.mulVec c) ∈
        ((ROQ.rationalHalfSpace b hb d : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) := by
  let h : Fin n → ROQ n := fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i)
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of a
  let p : Fin n → ℚ := A⁻¹.mulVec c
  have hdet : A.det ≠ 0 := (isNCorner_iff_det_ne_zero ha c).mp hcor
  have hAp : A.mulVec p = c := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  constructor
  · intro hpt
    by_contra hnot
    rw [ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff] at hnot
    have hle : ratDot b (ratPoint p) ≤ (d : ℝ) := not_lt.mp hnot
    let u : Fin n → ℚ := A⁻¹.transpose.mulVec b
    let σ : Fin n → Bool := fun i => decide (u i < 0)
    have hne := hpt σ
    rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_inf, ROQ.coe_finset_inf] at hne
    obtain ⟨x, hx_orth, hx_g⟩ := hne
    rw [ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff] at hx_g
    let y : Fin n → ℝ := fun i => ratDot (a i) x - (c i : ℝ)
    have hy_sign : ∀ i : Fin n, (u i : ℝ) * y i ≤ 0 := by
      intro i
      have hxi := mem_iInter₂.mp hx_orth i (Finset.mem_univ i)
      by_cases hu : u i < 0
      · have hσ : σ i = true := by simp [σ, hu]
        rw [hσ] at hxi
        simp only [↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff] at hxi
        have huR : (u i : ℝ) < 0 := by exact_mod_cast hu
        exact (mul_neg_of_neg_of_pos huR (sub_pos.mpr hxi)).le
      · have hu' : 0 ≤ u i := not_lt.mp hu
        have hσ : σ i = false := by simp [σ, hu]
        rw [hσ] at hxi
        simp only [Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, Rat.cast_neg,
          ratDot_neg_left] at hxi
        have huR : (0 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast hu'
        have hyneg : y i < 0 := by dsimp [y]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos huR hyneg.le
    have hdot_diff : ratDot b x - ratDot b (ratPoint p) = ∑ i : Fin n, (u i : ℝ) * y i := by
      have hAtu : A.transpose.mulVec u = b := by
        dsimp [u]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet), Matrix.transpose_one,
          Matrix.one_mulVec]
      have hsum_ax : ∑ i : Fin n, (u i : ℝ) * ratDot (a i) x = ratDot b x := by
        simp_rw [ratDot_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : ∑ i : Fin n, a i j * u i = b j := by
          simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hAtu j
        have hjR : (∑ i : Fin n, (a i j : ℝ) * (u i : ℝ)) = (b j : ℝ) := by
          exact_mod_cast hj
        calc ∑ i : Fin n, (u i : ℝ) * ((a i j : ℝ) * x j)
            = (∑ i : Fin n, (a i j : ℝ) * (u i : ℝ)) * x j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = (b j : ℝ) * x j := by rw [hjR]
      have hsum_c : ∑ i : Fin n, (u i : ℝ) * (c i : ℝ) = ratDot b (ratPoint p) := by
        rw [ratDot_ratPoint]
        have hq : ∑ i : Fin n, u i * c i = ∑ j : Fin n, b j * p j := by
          calc ∑ i : Fin n, u i * c i
              = ∑ i : Fin n, u i * (∑ j : Fin n, a i j * p j) := by
                refine Finset.sum_congr rfl fun i _ => by
                  have := congrFun hAp i
                  simpa [A, Matrix.mulVec, dotProduct] using congrArg (u i * ·) this.symm
            _ = ∑ j : Fin n, (∑ i : Fin n, a i j * u i) * p j := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ j : Fin n, b j * p j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hj : ∑ i : Fin n, a i j * u i = b j := by
                  simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hAtu j
                rw [hj]
        exact_mod_cast hq
      calc ratDot b x - ratDot b (ratPoint p)
          = (∑ i : Fin n, (u i : ℝ) * ratDot (a i) x) - ∑ i : Fin n, (u i : ℝ) * (c i : ℝ) := by
            rw [hsum_ax, hsum_c]
        _ = ∑ i : Fin n, (u i : ℝ) * y i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by dsimp [y]; ring
    have hsum_le : ∑ i : Fin n, (u i : ℝ) * y i ≤ 0 :=
      Finset.sum_nonpos fun i _ => hy_sign i
    linarith
  · intro hp_in σ
    rw [ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff] at hp_in
    rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_inf, ROQ.coe_finset_inf]
    have hgap : 0 < ratDot b (ratPoint p) - (d : ℝ) := sub_pos.mpr hp_in
    let dir : Fin n → ℚ := A⁻¹.mulVec (fun i => if σ i then 1 else -1)
    let M : ℝ := |ratDot b (ratPoint dir)| + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := (ratDot b (ratPoint p) - (d : ℝ)) / (2 * M)
    have hε_pos : 0 < ε := div_pos hgap (by positivity)
    let x : EuclideanSpace ℝ (Fin n) := ratPoint p + ε • ratPoint dir
    refine ⟨x, mem_iInter₂.mpr fun i _ => ?_, ?_⟩
    · have hAdir : A.mulVec dir = fun i => if σ i then 1 else -1 := by
        dsimp [dir]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      have hdot_p : ratDot (a i) (ratPoint p) = (c i : ℝ) := by
        rw [ratDot_ratPoint]
        have := congrFun hAp i
        simpa [A, Matrix.mulVec, dotProduct] using congrArg ((↑) : ℚ → ℝ) this
      have hdot_dir : ratDot (a i) (ratPoint dir) = if σ i then 1 else -1 := by
        rw [ratDot_ratPoint]
        have := congrFun hAdir i
        have hcast := congrArg ((↑) : ℚ → ℝ) this
        by_cases hσ : σ i = true <;> simpa [hσ, A, Matrix.mulVec, dotProduct] using hcast
      have hdot_x : ratDot (a i) x = (c i : ℝ) + ε * (if σ i then 1 else -1) := by
        rw [show x = ratPoint p + ε • ratPoint dir from rfl, ratDot_add, ratDot_smul,
          hdot_p, hdot_dir]
      by_cases hσ : σ i = true
      · simp only [hσ, ↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff]
        rw [hdot_x, hσ]; simp only [↓reduceIte, mul_one]; linarith
      · have hσ' : σ i = false := Bool.eq_false_iff.mpr hσ
        simp only [hσ', Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left, Rat.cast_neg]
        rw [hdot_x, hσ']; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · rw [ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff]
      rw [show x = ratPoint p + ε • ratPoint dir from rfl, ratDot_add, ratDot_smul]
      have hbound : -(ε * M) ≤ ε * ratDot b (ratPoint dir) := by
        have habs : -M ≤ ratDot b (ratPoint dir) := by
          have := neg_abs_le (ratDot b (ratPoint dir))
          dsimp [M]; linarith
        nlinarith
      have hεM : ε * M = (ratDot b (ratPoint p) - (d : ℝ)) / 2 := by
        dsimp [ε]
        have hMne : M ≠ 0 := hM_pos.ne'
        field_simp [hMne]
      linarith

/-- For an `n`-corner `h` with unique corner point `ratPoint p` and a rational half-space `g`,
`PointOnBoundary h g` holds if and only if `ratPoint p` lies on the bounding hyperplane of `g`. -/
theorem pointOnBoundary_iff_mem_frontier {a : Fin n → (Fin n → ℚ)} (ha : ∀ i, a i ≠ 0)
    (c : Fin n → ℚ) (hcor : IsNCorner (fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i)))
    {b : Fin n → ℚ} (hb : b ≠ 0) (d : ℚ) :
    PointOnBoundary (fun i => ROQ.rationalHalfSpace (a i) (ha i) (c i))
      (ROQ.rationalHalfSpace b hb d) ↔
      ratDot b (ratPoint ((Matrix.of a)⁻¹.mulVec c)) = (d : ℝ) := by
  unfold PointOnBoundary
  rw [ROQ.rationalHalfSpace_compl,
    pointInHalfSpace_iff_mem ha c hcor hb d,
    pointInHalfSpace_iff_mem ha c hcor (neg_ne_zero.mpr hb) (-d)]
  simp only [ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff,
    ratDot_neg_left, Rat.cast_neg, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

end ParallelAndCorners

end Papers.arxiv_2603_16308
