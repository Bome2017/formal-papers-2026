module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Gerrity, Ivan Soprunov, "On the
   discrete Heine-Shephard problem for four lattice polygons", arXiv:2602.16104,
   https://arxiv.org/abs/2602.16104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16104.Preliminaries

import PaperLib.NumericalAnalysis.SimplexSpline.Bivariate

/-!
# Esterov–Gusev 2D Characterization (`Prop 2.3`) and Three Polygons (`Prop 3.1`)

This module proves that every nonempty planar lattice polygon of normalized area `1` is a
unimodular triangle, establishes Proposition 2.3 (`P:EG-2d`, the 2-dimensional Esterov–Gusev
classification of pairs with `V(P, Q) = 1`), and proves Proposition 3.1 (`P:sf-3`, showing that
every non-negative integer triple is realized by three lattice polygons) from Sections 2–3 of
`arXiv:2602.16104` (`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `IsLatticePolygon.isUnimodularTriangle_of_normVol2_eq_one`: normalized area `1` implies
  unimodular triangle.
- `prop_2_3_esterov_gusev`: Proposition 2.3 (`P:EG-2d`).
- `sfForm3_mem_SFV32Int`, `SFV32Int_eq_setOf_sfForm3`: Proposition 3.1 (`P:sf-3`).

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 2: `IsLatticePolygon.isUnimodularTriangle_of_normVol2_eq_one`,
  `prop_2_3_esterov_gusev`.
- Section 3: `sfForm3_mem_SFV32Int`, `SFV32Int_eq_setOf_sfForm3`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Unimodular triangles and Proposition 2.3 (Esterov–Gusev 2D case) -/

private lemma eq_of_subset_of_volumeReal_eq {T P : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : T ⊆ P) (hT_closed : IsClosed T) (hT_int : (interior T).Nonempty)
    (hP_conv : Convex ℝ P) (hP_comp : IsCompact P) (hvol : volume.real T = volume.real P) :
    P = T := by
  have hP_int : (interior P).Nonempty := hT_int.mono (interior_mono hsub)
  have hclos : closure (interior P) = P :=
    (hP_conv.closure_interior_eq_closure_of_nonempty_interior hP_int).trans
      hP_comp.isClosed.closure_eq
  have hdiff0 : volume (P \ T) = 0 := by
    have hfin : volume T ≠ ∞ := (hP_comp.of_isClosed_subset hT_closed hsub).measure_lt_top.ne
    have hvol' : volume T = volume P := by
      have h1 : (volume T).toReal = (volume P).toReal := hvol
      rwa [ENNReal.toReal_eq_toReal_iff' hfin hP_comp.measure_lt_top.ne] at h1
    rw [measure_sdiff hsub hT_closed.measurableSet.nullMeasurableSet hfin, hvol', tsub_self]
  refine Set.Subset.antisymm (fun x hxP ↦ ?_) hsub
  by_contra hxT
  rw [← hclos, _root_.mem_closure_iff] at hxP
  obtain ⟨z, hzT, hzP⟩ := hxP Tᶜ hT_closed.isOpen_compl hxT
  have hopen : IsOpen (interior P ∩ Tᶜ) := isOpen_interior.inter hT_closed.isOpen_compl
  have hpos : 0 < volume (interior P ∩ Tᶜ) := hopen.measure_pos volume ⟨z, hzP, hzT⟩
  have hle : volume (interior P ∩ Tᶜ) ≤ volume (P \ T) :=
    measure_mono (fun y ⟨hyP, hyT⟩ ↦ ⟨interior_subset hyP, hyT⟩)
  rw [hdiff0] at hle
  exact hpos.not_ge hle

private lemma exists_mem_interior_stdSimplex2 : (interior stdSimplex2).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 4 : ℝ))
  refine ⟨x₀, mem_interior.mpr
    ⟨Metric.ball x₀ (1 / 8), ?_, isOpen_ball, mem_ball_self (by norm_num)⟩⟩
  intro y hy
  rw [stdSimplex2_eq_set]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h0 : |y 0 - 1 / 4| < 1 / 8 := by
    have := PiLp.norm_apply_le (y - x₀) 0
    simp only [PiLp.sub_apply, x₀, Real.norm_eq_abs] at this
    exact this.trans_lt hy
  have h1 : |y 1 - 1 / 4| < 1 / 8 := by
    have := PiLp.norm_apply_le (y - x₀) 1
    simp only [PiLp.sub_apply, x₀, Real.norm_eq_abs] at this
    exact this.trans_lt hy
  rcases abs_lt.mp h0 with ⟨_, _⟩
  rcases abs_lt.mp h1 with ⟨_, _⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma nonempty_interior_unimodularAffine_stdSimplex2
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) (b : Fin 2 → ℤ) :
    (interior (unimodularAffine A b '' stdSimplex2)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_mem_interior_stdSimplex2
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_interior.mp hx₀
  have hcont : Continuous (unimodularAffine A b).symm :=
    (unimodularAffine A b).symm.toAffineMap.continuous_of_finiteDimensional
  refine ⟨unimodularAffine A b x₀, mem_interior.mpr
    ⟨(unimodularAffine A b).symm ⁻¹' U, ?_, hU_open.preimage hcont, ?_⟩⟩
  · intro y hy
    exact ⟨(unimodularAffine A b).symm y, hU_sub hy, (unimodularAffine A b).apply_symm_apply y⟩
  · simpa using hx₀_U

/-- Every nonempty planar lattice polygon of normalized area `1` is a unimodular triangle. -/
theorem IsLatticePolygon.isUnimodularTriangle_of_normVol2_eq_one
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P) (h1 : normVol2 P = 1) :
    IsUnimodularTriangle P := by
  classical
  rw [isLatticePolygon_iff] at hP
  obtain ⟨⟨S, rfl⟩, hne⟩ := hP
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, AlgebraicGeometry.latticePolytope_empty] at hne
    exact Set.not_nonempty_empty hne
  have hP' := isLatticePolygon_latticePolytope hS
  have hexists : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Polygon.intDet2 (b - a) (c - a) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨a, ha⟩ := hS
    have hsub : ∃ p q : Fin 2 → ℤ, AlgebraicGeometry.latticePolytope S ⊆
        (affineSpan ℝ {AlgebraicGeometry.intToEuclidean 2 p,
          AlgebraicGeometry.intToEuclidean 2 q} : Set _) := by
      by_cases hsing : ∀ b ∈ S, b = a
      · refine ⟨a, a, convexHull_min ?_ (AffineSubspace.convex _)⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [hsing z hz]
        exact subset_affineSpan ℝ _ (by simp)
      · push Not at hsing
        obtain ⟨b, hb, hab⟩ := hsing
        refine ⟨a, b, convexHull_min ?_ (AffineSubspace.convex _)⟩
        rintro _ ⟨c, hc, rfl⟩
        have hdet := hnone a ha b hb c hc
        have hc_mem : AlgebraicGeometry.intToEuclidean 2 c -
            AlgebraicGeometry.intToEuclidean 2 a ∈
            ℝ ∙ (AlgebraicGeometry.intToEuclidean 2 b - AlgebraicGeometry.intToEuclidean 2 a) := by
          rw [Submodule.mem_span_singleton]
          by_cases h0 : b 0 - a 0 = 0
          · have h1b : b 1 - a 1 ≠ 0 := fun h ↦ hab (funext fun i ↦ by
              fin_cases i
              · exact sub_eq_zero.mp h0
              · exact sub_eq_zero.mp h)
            have h1bR' : (b 1 : ℝ) - (a 1 : ℝ) ≠ 0 := by exact_mod_cast h1b
            have hc0 : c 0 - a 0 = 0 := by
              rw [Polygon.intDet2_def] at hdet
              have : (b 1 - a 1) * (c 0 - a 0) = 0 := by
                have := hdet; simp only [Pi.sub_apply, h0, zero_mul, zero_sub] at this; linarith
              exact (mul_eq_zero.mp this).resolve_left h1b
            refine ⟨((c 1 - a 1 : ℤ) : ℝ) / ((b 1 - a 1 : ℤ) : ℝ), ?_⟩
            apply PiLp.ext; intro i; fin_cases i
            · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
                AlgebraicGeometry.intToEuclidean_apply]
              norm_cast
              simp [h0, hc0]
            · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
                AlgebraicGeometry.intToEuclidean_apply]
              push_cast
              exact div_mul_cancel₀ _ h1bR'
          · have hmul : (((b 0 - a 0 : ℤ) : ℝ)) * (((c 1 - a 1 : ℤ) : ℝ)) =
                (((b 1 - a 1 : ℤ) : ℝ)) * (((c 0 - a 0 : ℤ) : ℝ)) := by
              rw [Polygon.intDet2_def] at hdet
              exact_mod_cast sub_eq_zero.mp hdet
            have hmul' : ((b 0 : ℝ) - a 0) * ((c 1 : ℝ) - a 1) =
                ((b 1 : ℝ) - a 1) * ((c 0 : ℝ) - a 0) := by
              push_cast at hmul
              exact hmul
            have h0R' : (b 0 : ℝ) - a 0 ≠ 0 := by exact_mod_cast h0
            refine ⟨((c 0 - a 0 : ℤ) : ℝ) / ((b 0 - a 0 : ℤ) : ℝ), ?_⟩
            apply PiLp.ext; intro i; fin_cases i
            · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
                AlgebraicGeometry.intToEuclidean_apply]
              push_cast
              exact div_mul_cancel₀ _ h0R'
            · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
                AlgebraicGeometry.intToEuclidean_apply]
              push_cast
              field_simp [h0R']
              linarith [hmul']
        have hdir_mem : AlgebraicGeometry.intToEuclidean 2 c -ᵥ
            AlgebraicGeometry.intToEuclidean 2 a ∈
            (affineSpan ℝ {AlgebraicGeometry.intToEuclidean 2 a,
              AlgebraicGeometry.intToEuclidean 2 b}).direction := by
          rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub, Submodule.mem_span_singleton]
          rw [Submodule.mem_span_singleton] at hc_mem
          obtain ⟨r, hr⟩ := hc_mem
          exact ⟨-r, by rw [neg_smul, ← smul_neg, neg_sub, vsub_eq_sub, hr]⟩
        rw [← vsub_vadd (AlgebraicGeometry.intToEuclidean 2 c)
          (AlgebraicGeometry.intToEuclidean 2 a)]
        exact AffineSubspace.vadd_mem_of_mem_direction hdir_mem
          (subset_affineSpan ℝ _ (by simp))
    obtain ⟨p, q, hsub⟩ := hsub
    let aff := affineSpan ℝ {AlgebraicGeometry.intToEuclidean 2 p,
      AlgebraicGeometry.intToEuclidean 2 q}
    have haff_ne_top : aff ≠ ⊤ := by
      intro htop
      have hdir : aff.direction = ⊤ :=
        (AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨AlgebraicGeometry.intToEuclidean 2 p, subset_affineSpan ℝ _ (by simp)⟩).mpr htop
      have hfin : Module.finrank ℝ aff.direction = 2 := by
        rw [hdir, finrank_top, finrank_euclideanSpace_fin]
      have hle : Module.finrank ℝ aff.direction ≤ 1 := by
        rw [show aff = affineSpan ℝ {_, _} from rfl, direction_affineSpan, vectorSpan_pair,
          vsub_eq_sub]
        by_cases h0 : AlgebraicGeometry.intToEuclidean 2 p -
            AlgebraicGeometry.intToEuclidean 2 q = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · rw [finrank_span_singleton h0]
      omega
    have h0 : volume (AlgebraicGeometry.latticePolytope S) = 0 :=
      measure_mono_null hsub (Measure.addHaar_affineSubspace volume aff haff_ne_top)
    have hv0 : normVol2 (AlgebraicGeometry.latticePolytope S) = 0 := by
      rw [normVol2_def, Measure.real, h0, ENNReal.toReal_zero, mul_zero]
    linarith
  obtain ⟨a, ha, b, hb, c, hc, hdet⟩ := hexists
  let T := convexHull ℝ ({AlgebraicGeometry.intToEuclidean 2 a,
    AlgebraicGeometry.intToEuclidean 2 b, AlgebraicGeometry.intToEuclidean 2 c} : Set _)
  have hTP : T ⊆ AlgebraicGeometry.latticePolytope S := by
    rw [AlgebraicGeometry.latticePolytope_def]
    refine convexHull_mono ?_
    rintro x (rfl | rfl | rfl) <;> exact ⟨_, ‹_›, rfl⟩
  have hvolT : normVol2 T = |(Polygon.intDet2 (b - a) (c - a) : ℝ)| := by
    rw [normVol2_def, ← SimplexSpline.triArea_eq_volume_real_convexHull,
      SimplexSpline.triArea_def, SimplexSpline.signedArea_def, Polygon.intDet2_def]
    simp only [AlgebraicGeometry.intToEuclidean_apply, Pi.sub_apply]
    have hmul_sub : (((b 0 : ℝ) - a 0) * ((c 1 : ℝ) - a 1) -
        ((b 1 : ℝ) - a 1) * ((c 0 : ℝ) - a 0)) / 2 =
        (1 / 2 : ℝ) * (((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hmul_sub, abs_mul, abs_of_pos (by norm_num)]
    ring
  have hle1 : 1 ≤ (Polygon.intDet2 (b - a) (c - a)).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)
  have hge1 : 1 ≤ normVol2 T := by
    rw [hvolT, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hle1
  have hleP : normVol2 T ≤ 1 := by
    rw [← h1]
    exact normVol2_mono hTP hP'.isCompact.measure_lt_top.ne
  have hdet_abs : (Polygon.intDet2 (b - a) (c - a)).natAbs = 1 := by
    have hnat : ((Polygon.intDet2 (b - a) (c - a)).natAbs : ℝ) = 1 := by
      have : normVol2 T = 1 := le_antisymm hleP hge1
      rwa [hvolT, ← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast hnat
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  have hMdet : M.det = 1 ∨ M.det = -1 := by
    have hdm : M.det = Polygon.intDet2 (b - a) (c - a) := by
      rw [Matrix.det_fin_two, Polygon.intDet2_def]
      simp [M]; ring
    rw [hdm]
    exact Int.natAbs_eq_iff.mp hdet_abs
  obtain ⟨A, hA⟩ := LatticePolytope.exists_gl_of_abs_det_eq_one hMdet
  have himg_T : unimodularAffine A a '' stdSimplex2 = T := by
    rw [stdSimplex2_def, AlgebraicGeometry.latticePolytope_def,
      ← AffineEquiv.coe_toAffineMap (unimodularAffine A a), AffineMap.image_convexHull]
    congr 1
    ext x
    simp only [AffineEquiv.coe_toAffineMap, Set.mem_image, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨z, rfl | rfl | rfl, rfl⟩, rfl⟩
      · left; exact (unimodularAffine_intToEuclidean A a ![0, 0]).trans (by simp [hA, M])
      · right; left
        refine (unimodularAffine_intToEuclidean A a ![1, 0]).trans ?_
        congr 1; ext i; fin_cases i <;> simp [hA, M]
      · right; right
        refine (unimodularAffine_intToEuclidean A a ![0, 1]).trans ?_
        congr 1; ext i; fin_cases i <;> simp [hA, M]
    · rintro (rfl | rfl | rfl)
      · refine ⟨AlgebraicGeometry.intToEuclidean 2 ![0, 0], ⟨![0, 0], Or.inl rfl, rfl⟩, ?_⟩
        exact (unimodularAffine_intToEuclidean A a ![0, 0]).trans (by simp [hA, M])
      · refine ⟨AlgebraicGeometry.intToEuclidean 2 ![1, 0], ⟨![1, 0], Or.inr (Or.inl rfl), rfl⟩, ?_⟩
        refine (unimodularAffine_intToEuclidean A a ![1, 0]).trans ?_
        congr 1; ext i; fin_cases i <;> simp [hA, M]
      · refine ⟨AlgebraicGeometry.intToEuclidean 2 ![0, 1], ⟨![0, 1], Or.inr (Or.inr rfl), rfl⟩, ?_⟩
        refine (unimodularAffine_intToEuclidean A a ![0, 1]).trans ?_
        congr 1; ext i; fin_cases i <;> simp [hA, M]
  have hT_comp : IsCompact T := by
    rw [← himg_T]
    exact (isLatticePolygon_stdSimplex2.image_unimodularAffine A a).isCompact
  have hT_int : (interior T).Nonempty := by
    rw [← himg_T]
    exact nonempty_interior_unimodularAffine_stdSimplex2 A a
  have hvol_eq : volume.real T = volume.real (AlgebraicGeometry.latticePolytope S) := by
    have : normVol2 T = normVol2 (AlgebraicGeometry.latticePolytope S) := by
      rw [h1]; exact le_antisymm hleP hge1
    rw [normVol2_def, normVol2_def] at this
    linarith
  have hPT : AlgebraicGeometry.latticePolytope S = T :=
    eq_of_subset_of_volumeReal_eq hTP hT_comp.isClosed hT_int hP'.convex hP'.isCompact hvol_eq
  rw [isUnimodularTriangle_iff, isUnimodularEquiv_iff]
  exact ⟨A, a, hPT.trans himg_T.symm⟩

private lemma latticeSegLength_eq_one_of_normMixedArea_eq_one
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hPs : IsLatticeSeg P) (hQ : IsLatticePolygon Q)
    (h1 : normMixedArea P Q = 1) : latticeSegLength P = 1 := by
  rw [isLatticeSeg_iff] at hPs
  rcases hPs with ⟨a, b, rfl⟩
  by_cases hab : a = b
  · subst hab
    have hz := (normMixedArea_eq_zero_iff_latticePolygon (isLatticePolygon_latticeSeg a a) hQ).mpr
      (Or.inl ⟨a, by rw [latticeSeg_def, segment_same]⟩)
    linarith
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    obtain ⟨g, v, _, hv_prim, hba_eq, _⟩ := LatticePolytope.exists_primitiveVec_direction hne
    let u : Fin 2 → ℤ := ![-v 1, v 0]
    have hu_prim : LatticePolytope.IsPrimitiveVec u := by
      rw [LatticePolytope.isPrimitiveVec_iff] at hv_prim ⊢
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
        Finset.gcd_insert, Finset.gcd_singleton] at hv_prim ⊢
      simp only [normalize_apply, normUnit_eq_one, Units.val_one, mul_one] at hv_prim ⊢
      change Nat.gcd _ _ = 1 at hv_prim ⊢
      simpa [u, Int.natAbs_neg] using (Nat.gcd_comm (v 1).natAbs (v 0).natAbs).trans hv_prim
    have horth : (b 0 - a 0) * u 0 + (b 1 - a 1) * u 1 = 0 := by
      have h0 : b 0 - a 0 = (g : ℤ) * v 0 := by simpa using congrFun hba_eq 0
      have h1b : b 1 - a 1 = (g : ℤ) * v 1 := by simpa using congrFun hba_eq 1
      simp [u, h0, h1b]; ring
    have hm := normMixedArea_latticePolygon_latticeSeg hQ hu_prim horth
    rw [normMixedArea_comm, h1] at hm
    obtain ⟨w, hw⟩ := hQ.exists_nat_eq_dirLatticeWidth u
    rw [hw] at hm
    have hnat : w * latticeSegLength (latticeSeg a b) = 1 := by exact_mod_cast hm.symm
    exact (mul_eq_one.mp hnat).2

private lemma unimodularAffine_symm_image (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (b : Fin 2 → ℤ) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    (unimodularAffine A b).symm '' P =
      unimodularAffine A⁻¹ (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *ᵥ b)) '' P := by
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℤ) * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h00 := congrFun (congrFun hmul 0) 0; have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0; have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  have hsymm_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      (unimodularAffine A b).symm y =
        unimodularAffine A⁻¹ (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *ᵥ b)) y := by
    intro y
    apply (unimodularAffine A b).injective
    rw [(unimodularAffine A b).apply_symm_apply, unimodularAffine_apply, unimodularAffine_apply]
    apply PiLp.ext; intro i
    rw [PiLp.add_apply, unimodularLinear_apply, ← Matrix.toEuclideanCLM_apply,
      unimodularLinear_apply, ← Matrix.toEuclideanCLM_apply]
    simp only [PiLp.add_apply, AlgebraicGeometry.intToEuclidean_apply,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.mulVec,
      dotProduct, Pi.neg_apply, Int.cast_neg]
    have h00R : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      exact_mod_cast h00
    have h01R : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 +
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
      exact_mod_cast h01
    have h10R : ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      exact_mod_cast h10
    have h11R : ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 +
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      exact_mod_cast h11
    simp only [Int.cast_add, Int.cast_mul]
    fin_cases i <;> dsimp
    · linear_combination -(y 0 - (b 0 : ℝ)) * h00R - (y 1 - (b 1 : ℝ)) * h01R
    · linear_combination -(y 0 - (b 0 : ℝ)) * h10R - (y 1 - (b 1 : ℝ)) * h11R
  ext x
  simp only [Set.mem_image, hsymm_eq]

/-- Proposition 2.3 (Esterov–Gusev 2D case): if `V(P, Q) = 1`, then either one of `P, Q` is a
primitive lattice segment, or both are lattice translates of the same unimodular triangle. -/
theorem prop_2_3_esterov_gusev {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) (h1 : normMixedArea P Q = 1) :
    (IsLatticeSeg P ∧ latticeSegLength P = 1) ∨
    (IsLatticeSeg Q ∧ latticeSegLength Q = 1) ∨
    (∃ T : Set (EuclideanSpace ℝ (Fin 2)),
      IsUnimodularTriangle T ∧ IsLatticeTranslate T P ∧ IsLatticeTranslate T Q) := by
  by_cases hPs : IsLatticeSeg P
  · exact Or.inl ⟨hPs, latticeSegLength_eq_one_of_normMixedArea_eq_one hPs hQ h1⟩
  · by_cases hQs : IsLatticeSeg Q
    · exact Or.inr (Or.inl ⟨hQs,
        latticeSegLength_eq_one_of_normMixedArea_eq_one hQs hP (normMixedArea_comm P Q ▸ h1)⟩)
    · right; right
      have hP1 : 1 ≤ normVol2 P := hP.one_le_normVol2_of_not_isLatticeSeg hPs
      have hQ1 : 1 ≤ normVol2 Q := hQ.one_le_normVol2_of_not_isLatticeSeg hQs
      have hmink := hP.normVol2_mul_le_normMixedArea_sq hQ
      rw [h1, one_pow] at hmink
      have hvP1 : normVol2 P = 1 := le_antisymm (by nlinarith) hP1
      have hvQ1 : normVol2 Q = 1 := le_antisymm (by nlinarith) hQ1
      have hQ_tri := hQ.isUnimodularTriangle_of_normVol2_eq_one hvQ1
      rw [isUnimodularTriangle_iff, isUnimodularEquiv_iff] at hQ_tri
      obtain ⟨A, b, hQeq⟩ := hQ_tri
      let P' := (unimodularAffine A b).symm '' P
      have hP'_eq : P' =
          unimodularAffine A⁻¹ (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *ᵥ b)) '' P :=
        unimodularAffine_symm_image A b P
      have hP'_lat : IsLatticePolygon P' := by
        rw [hP'_eq]; exact hP.image_unimodularAffine _ _
      have hP'_vol : normVol2 P' = 1 := by
        rw [hP'_eq, normVol2_image_unimodularAffine]; exact hvP1
      have hP'_mv : normMixedArea P' stdSimplex2 = 1 := by
        have h1' := normMixedArea_image_unimodularAffine A b P' stdSimplex2
        have himg_back : unimodularAffine A b '' P' = P := by
          ext y
          simp only [P', Set.mem_image]
          constructor
          · rintro ⟨w, ⟨x, hx, hwx⟩, hwy⟩
            rw [← hwy, ← hwx, (unimodularAffine A b).apply_symm_apply]
            exact hx
          · intro hy
            exact ⟨(unimodularAffine A b).symm y, ⟨y, hy, rfl⟩,
              (unimodularAffine A b).apply_symm_apply y⟩
        rw [himg_back, ← hQeq, h1] at h1'
        exact h1'.symm
      obtain ⟨c, hc_sub⟩ := (normMixedArea_stdSimplex2_eq_min_dilate hP'_lat 1
        (by simpa using hP'_mv.symm)).1
      rw [Nat.cast_one, one_smul] at hc_sub
      have hP'_tri_raw := hP'_lat.isUnimodularTriangle_of_normVol2_eq_one hP'_vol
      rw [isUnimodularTriangle_iff, isUnimodularEquiv_iff] at hP'_tri_raw
      obtain ⟨A', b', hP'_tri⟩ := hP'_tri_raw
      have h_int : (interior (AlgebraicGeometry.intToEuclidean 2 c +ᵥ P')).Nonempty := by
        have hv_eq : AlgebraicGeometry.intToEuclidean 2 c +ᵥ P' =
            unimodularAffine A' (b' + c) '' stdSimplex2 := by
          rw [hP'_tri]; ext y
          simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, unimodularAffine_apply, map_add]
          constructor
          · rintro ⟨w, ⟨z, hz, hwz⟩, hwy⟩
            refine ⟨z, hz, ?_⟩
            rw [← hwy, ← hwz]; abel
          · rintro ⟨z, hz, hzy⟩
            refine ⟨unimodularLinear A' z + AlgebraicGeometry.intToEuclidean 2 b', ⟨z, hz, rfl⟩, ?_⟩
            rw [← hzy]; abel
        rw [hv_eq]
        exact nonempty_interior_unimodularAffine_stdSimplex2 A' (b' + c)
      have h_lat_c : IsLatticePolygon (AlgebraicGeometry.intToEuclidean 2 c +ᵥ P') := by
        have : AlgebraicGeometry.intToEuclidean 2 c +ᵥ P' = unimodularAffine 1 c '' P' := by
          ext y
          simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, unimodularAffine_apply,
            unimodularLinear_one]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [add_comm] using hxy⟩,
            fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [add_comm] using hxy⟩⟩
        rw [this]; exact hP'_lat.image_unimodularAffine 1 c
      have h_vol_c : volume.real (AlgebraicGeometry.intToEuclidean 2 c +ᵥ P') =
          volume.real stdSimplex2 := by
        have hnv : normVol2 (AlgebraicGeometry.intToEuclidean 2 c +ᵥ P') =
            normVol2 stdSimplex2 := by
          rw [normVol2_vadd, hP'_vol, normVol2_stdSimplex2]
        rw [normVol2_def, normVol2_def] at hnv; linarith
      have h_eq_std : stdSimplex2 = AlgebraicGeometry.intToEuclidean 2 c +ᵥ P' :=
        eq_of_subset_of_volumeReal_eq hc_sub h_lat_c.isClosed h_int
          isLatticePolygon_stdSimplex2.convex isLatticePolygon_stdSimplex2.isCompact h_vol_c
      refine ⟨Q, ?_, ?_, ?_⟩
      · rw [isUnimodularTriangle_iff, isUnimodularEquiv_iff]
        exact ⟨A, b, hQeq⟩
      · rw [isLatticeTranslate_iff]
        refine ⟨-((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c), ?_⟩
        ext y
        simp only [Set.mem_vadd_set, vadd_eq_add]
        have hmemP' : (unimodularAffine A b).symm y ∈ P' ↔ y ∈ P := by simp [P']
        rw [← hmemP']
        have hstd : (unimodularAffine A b).symm y ∈ P' ↔
            (unimodularAffine A b).symm y + AlgebraicGeometry.intToEuclidean 2 c ∈ stdSimplex2 := by
          conv_rhs => rw [h_eq_std]
          simp only [Set.mem_vadd_set, vadd_eq_add]
          exact ⟨fun h ↦ ⟨_, h, add_comm _ _⟩, fun ⟨w, hw, hw_eq⟩ ↦ by
            have : w = (unimodularAffine A b).symm y :=
              add_left_cancel (by simpa [add_comm] using hw_eq)
            rwa [← this]⟩
        rw [hstd, hQeq]
        simp only [Set.mem_image]
        have hlin : unimodularLinear A ((unimodularAffine A b).symm y) +
            AlgebraicGeometry.intToEuclidean 2 b = y := by
          rw [← unimodularAffine_apply A b, (unimodularAffine A b).apply_symm_apply]
        constructor
        · intro h
          refine ⟨unimodularAffine A b ((unimodularAffine A b).symm y +
              AlgebraicGeometry.intToEuclidean 2 c), ⟨_, h, rfl⟩, ?_⟩
          rw [unimodularAffine_apply, map_add, unimodularLinear_intToEuclidean, map_neg]
          calc -AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) +
                (unimodularLinear A ((unimodularAffine A b).symm y) +
                  AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) +
                  AlgebraicGeometry.intToEuclidean 2 b)
              = unimodularLinear A ((unimodularAffine A b).symm y) +
                  AlgebraicGeometry.intToEuclidean 2 b := by abel
            _ = y := hlin
        · rintro ⟨_, ⟨z, hz, rfl⟩, hwy⟩
          have hz_eq :
              z = (unimodularAffine A b).symm y + AlgebraicGeometry.intToEuclidean 2 c := by
            apply (unimodularAffine A b).injective
            rw [unimodularAffine_apply, unimodularAffine_apply, map_add,
              unimodularLinear_intToEuclidean]
            have h1' : unimodularLinear A z + AlgebraicGeometry.intToEuclidean 2 b =
                y - AlgebraicGeometry.intToEuclidean 2
                  (-((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c)) := by
              rw [← unimodularAffine_apply A b, ← hwy]; abel
            rw [map_neg, sub_neg_eq_add] at h1'
            calc unimodularLinear A z + AlgebraicGeometry.intToEuclidean 2 b
                = y + AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) :=
                  h1'
              _ = unimodularLinear A ((unimodularAffine A b).symm y) +
                    AlgebraicGeometry.intToEuclidean 2 b +
                    AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) := by
                  rw [hlin]
              _ = unimodularLinear A ((unimodularAffine A b).symm y) +
                    AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) +
                    AlgebraicGeometry.intToEuclidean 2 b := by abel
          rwa [← hz_eq]
      · rw [isLatticeTranslate_iff]
        exact ⟨0, by simp⟩

/-! ### Section 3: The case of three planar lattice polygons (`Prop 3.1`) -/

/-- Every non-negative integer triple `(v₁₂, v₁₃, v₂₃)` is realized by three planar lattice
segments. -/
theorem sfForm3_realized_by_latticeSeg (v₁₂ v₁₃ v₂₃ : ℕ) :
    ∃ P : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        (v₁₂ : ℝ) = normMixedArea (P 0) (P 1) ∧
        (v₁₃ : ℝ) = normMixedArea (P 0) (P 2) ∧
        (v₂₃ : ℝ) = normMixedArea (P 1) (P 2) := by
  by_cases hzero : v₁₂ = 0 ∧ v₁₃ = 0
  · rcases hzero with ⟨rfl, rfl⟩
    refine ⟨![latticeSeg 0 0, latticeSeg 0 ![1, 0], latticeSeg 0 ![0, (v₂₃ : ℤ)]],
      fun i ↦ by fin_cases i <;> exact isLatticeSeg_latticeSeg _ _,
      ?_, ?_, ?_⟩
    · simp [normMixedArea_latticeSeg_zero]
    · simp [normMixedArea_latticeSeg_zero]
    · simp [normMixedArea_latticeSeg_zero]
  · let d := Nat.gcd v₁₂ v₁₃
    have hd_pos : 0 < d := by
      refine Nat.pos_of_ne_zero fun h ↦ hzero ?_
      rw [Nat.gcd_eq_zero_iff] at h
      exact h
    have hcop : Nat.Coprime (v₁₂ / d) (v₁₃ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    let u₁ : ℤ := ((v₁₂ / d : ℕ) : ℤ)
    let u₂ : ℤ := ((v₁₃ / d : ℕ) : ℤ)
    have hgcd : u₁.gcd u₂ = 1 := by
      dsimp only [u₁, u₂]
      rw [Int.gcd_natCast_natCast]
      exact hcop
    have hbez := Int.gcd_eq_gcd_ab u₁ u₂
    rw [hgcd, Int.natCast_one] at hbez
    let a : ℤ := (v₂₃ : ℤ) * u₁.gcdB u₂
    let b : ℤ := -((v₂₃ : ℤ) * u₁.gcdA u₂)
    have hab : a * u₂ - b * u₁ = (v₂₃ : ℤ) := by
      calc a * u₂ - b * u₁
          = (v₂₃ : ℤ) * (u₁ * u₁.gcdA u₂ + u₂ * u₁.gcdB u₂) := by simp [a, b]; ring
        _ = (v₂₃ : ℤ) := by rw [← hbez, mul_one]
    refine ⟨![latticeSeg 0 ![(d : ℤ), 0], latticeSeg 0 ![a, u₁], latticeSeg 0 ![b, u₂]],
      fun i ↦ by fin_cases i <;> exact isLatticeSeg_latticeSeg _ _,
      ?_, ?_, ?_⟩
    · change (v₁₂ : ℝ) = normMixedArea (latticeSeg 0 ![(d : ℤ), 0]) (latticeSeg 0 ![a, u₁])
      rw [normMixedArea_latticeSeg_zero]
      have h0 : ![(d : ℤ), 0] 0 = d := rfl
      have h1 : ![(d : ℤ), 0] 1 = 0 := rfl
      have ha1 : ![a, u₁] 1 = u₁ := rfl
      rw [h0, h1, ha1]
      have hmul : d * (v₁₂ / d) = v₁₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁₂ v₁₃)
      have hz : (d : ℤ) * u₁ - 0 * ![a, u₁] 0 = (v₁₂ : ℤ) := by
        dsimp [u₁]
        rw [zero_mul, sub_zero]
        exact_mod_cast hmul
      have hcast : (((d : ℤ) * u₁ - 0 * ![a, u₁] 0 : ℤ) : ℝ) = (v₁₂ : ℝ) := by
        exact_mod_cast hz
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, hcast,
        abs_of_nonneg (Nat.cast_nonneg v₁₂)]
    · change (v₁₃ : ℝ) = normMixedArea (latticeSeg 0 ![(d : ℤ), 0]) (latticeSeg 0 ![b, u₂])
      rw [normMixedArea_latticeSeg_zero]
      have h0 : ![(d : ℤ), 0] 0 = d := rfl
      have h1 : ![(d : ℤ), 0] 1 = 0 := rfl
      have hb1 : ![b, u₂] 1 = u₂ := rfl
      rw [h0, h1, hb1]
      have hmul : d * (v₁₃ / d) = v₁₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁₂ v₁₃)
      have hz : (d : ℤ) * u₂ - 0 * ![b, u₂] 0 = (v₁₃ : ℤ) := by
        dsimp [u₂]
        rw [zero_mul, sub_zero]
        exact_mod_cast hmul
      have hcast : (((d : ℤ) * u₂ - 0 * ![b, u₂] 0 : ℤ) : ℝ) = (v₁₃ : ℝ) := by
        exact_mod_cast hz
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, hcast,
        abs_of_nonneg (Nat.cast_nonneg v₁₃)]
    · change (v₂₃ : ℝ) = normMixedArea (latticeSeg 0 ![a, u₁]) (latticeSeg 0 ![b, u₂])
      rw [normMixedArea_latticeSeg_zero]
      have ha0 : ![a, u₁] 0 = a := rfl
      have ha1 : ![a, u₁] 1 = u₁ := rfl
      have hb0 : ![b, u₂] 0 = b := rfl
      have hb1 : ![b, u₂] 1 = u₂ := rfl
      rw [ha0, ha1, hb0, hb1]
      have heq : ((a * u₂ - u₁ * b : ℤ) : ℝ) = (v₂₃ : ℝ) := by
        have : a * u₂ - u₁ * b = (v₂₃ : ℤ) := by linarith
        exact_mod_cast this
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, heq,
        abs_of_nonneg (Nat.cast_nonneg v₂₃)]

/-- Proposition 3.1 (`P:sf-3`): every non-negative integer triple `(v₁₂, v₁₃, v₂₃)` is realized
by three planar lattice polygons (indeed lattice segments). -/
theorem sfForm3_mem_SFV32Int (v₁₂ v₁₃ v₂₃ : ℕ) :
    sfForm3 (v₁₂ : ℤ) (v₁₃ : ℤ) (v₂₃ : ℤ) ∈ SFV32Int := by
  rw [mem_SFV32Int_iff]
  obtain ⟨P, hP, h12, h13, h23⟩ := sfForm3_realized_by_latticeSeg v₁₂ v₁₃ v₂₃
  exact ⟨P, v₁₂, v₁₃, v₂₃, fun i ↦ (hP i).isLatticePolygon, h12, h13, h23, rfl⟩

/-- Equivalent set characterization of Proposition 3.1 (`P:sf-3`). -/
theorem SFV32Int_eq_setOf_sfForm3 :
    SFV32Int = {f : MvPolynomial (Fin 3) ℤ | ∃ v₁₂ v₁₃ v₂₃ : ℕ,
      f = sfForm3 (v₁₂ : ℤ) (v₁₃ : ℤ) (v₂₃ : ℤ)} := by
  ext f
  simp only [mem_SFV32Int_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, v₁₂, v₁₃, v₂₃, _, _, _, _, rfl⟩
    exact ⟨v₁₂, v₁₃, v₂₃, rfl⟩
  · rintro ⟨v₁₂, v₁₃, v₂₃, rfl⟩
    exact mem_SFV32Int_iff.mp (sfForm3_mem_SFV32Int v₁₂ v₁₃ v₂₃)

end Papers.arxiv_2602_16104
