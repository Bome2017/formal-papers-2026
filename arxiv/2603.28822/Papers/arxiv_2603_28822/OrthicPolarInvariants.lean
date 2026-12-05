module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.AngleAndOrthicInvariants

/-!
# Orthic Poncelet Inverse Theorem and Center-Coincident Counterexample

Formalizes the repaired orthic Poncelet inverse theorem of
`arXiv:2603.28822v1` under standard Lean axioms, together with a disproof of the un-repaired
center-coincident statement:

* `poncelet_orthic_inverse_of_focus`: when `T₀` is acute and `D.IsFocus S.center`, every triangle
  inscribed in the nine-point circle `(orthicTriangle ha₀.isOblique).circumsphere` and
  circumscribed about `(orthicTriangle ha₀.isOblique).insphere` arises as the orthic triangle of
  an acute triangle in `P(S, D)`.
* `poncelet_orthic_inverse_fails_of_center`: counterexample showing the corresponding claim fails
  when `S.center = D.center` and `0 < D.linearEccentricity`.

## Source correspondence & errata

* `main.tex` (`arXiv:2603.28822v1`): Corollary `cor:5.11`
  (`main.tex:938-940`).
* Erratum: `cor:5.11` requires `D.IsFocus S.center` rather than `S.center = D.center`; for
  `S.center = D.center` with `c > 0`, the orthocenter moves on a circle of positive radius
  `c^2 / R`, so fixing the orthic incircle freezes `T` up to vertex permutation while the
  circular Poncelet family of the orthic triangle still moves continuously.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex Real Polynomial
open scoped RealInnerProductSpace

section OrthicInverse

private lemma complex_equidist_chord {x y z : ℂ} (hx : x * star x = 1) (hy : y * star y = 1)
    (hz : z * star z = 1) (hyz : y ^ 2 ≠ z ^ 2) :
    let p := -(x * y + y * z + z * x)
    |(star (z ^ 2 - y ^ 2) * (p - y ^ 2)).im| / ‖z ^ 2 - y ^ 2‖ = |1 - Complex.normSq p| / 2 := by
  intro p
  have hx0 : x ≠ 0 := fun e ↦ by simp [e] at hx
  have hy0 : y ≠ 0 := fun e ↦ by simp [e] at hy
  have hz0 : z ≠ 0 := fun e ↦ by simp [e] at hz
  have hsx := star_inv_of_unit hx; have hsy := star_inv_of_unit hy; have hsz := star_inv_of_unit hz
  let w := z * star y
  have hw_im : 2 * w.im ≠ 0 := fun h0 ↦ hyz <| by
    have hwc : star w = w := Complex.ext rfl (by change -w.im = w.im; linarith)
    have heq : z * star y = y * star z :=
      ((by simp [w, mul_comm] : star w = y * star z).symm.trans hwc).symm
    rw [hsy, hsz] at heq; field_simp [hy0, hz0] at heq; exact heq.symm
  have hdiff : z ^ 2 - y ^ 2 = (2 * Complex.I * (w.im : ℂ)) * (y * z) := by
    have h1 : (2 * Complex.I * (w.im : ℂ)) = w - star w :=
      (show w - star w = 2 * Complex.I * (w.im : ℂ) by
        simpa [Complex.star_def, mul_comm, mul_assoc] using Complex.sub_conj w).symm
    have hsw : star w = y * star z := by simp [w, mul_comm]
    rw [h1, hsw]; dsimp [w]; change z ^ 2 - y ^ 2 = (z * star y - y * star z) * (y * z)
    rw [hsy, hsz]; field_simp [hy0, hz0]
  have norm_one {u : ℂ} (hu : u * star u = 1) : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, complex_normSq_eq_mul_star]; exact hu
    nlinarith [norm_nonneg u]
  have hnorm_diff : ‖z ^ 2 - y ^ 2‖ = |2 * w.im| := by
    rw [hdiff, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul,
      norm_one hy, norm_one hz, mul_one, mul_one,
      (abs_mul 2 w.im).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)])]
  have him : (star (z ^ 2 - y ^ 2) * (p - y ^ 2)).im =
      (-2 * w.im) * (star (y * z) * (p - y ^ 2)).re := by
    have hprod : star (z ^ 2 - y ^ 2) * (p - y ^ 2) =
        Complex.I * (((-2 * w.im : ℝ) : ℂ) * (star (y * z) * (p - y ^ 2))) := by
      rw [hdiff]
      simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hprod, Complex.I_mul_im, Complex.re_ofReal_mul]
  have hre_id : (star (y * z) * (p - y ^ 2)).re = (1 - Complex.normSq p) / 2 := by
    have hps : p * star p = 3 + (x * star z + z * star x) + (y * star x + x * star y) +
        (z * star y + y * star z) := by
      dsimp [p]; simp only [map_neg, map_add, map_mul]
      rw [show (starRingEnd ℂ) x = star x from rfl, show (starRingEnd ℂ) y = star y from rfl,
        show (starRingEnd ℂ) z = star z from rfl, hsx, hsy, hsz]
      field_simp [hx0, hy0, hz0]; ring
    have h_yz : star (y * z) * (p - y ^ 2) = -1 - x * star z - x * star y - y * star z := by
      dsimp [p]; simp only [map_mul]
      rw [show (starRingEnd ℂ) y = star y from rfl, show (starRingEnd ℂ) z = star z from rfl,
        hsy, hsz]
      field_simp [hx0, hy0, hz0]; ring
    have hr_ns : Complex.normSq p = 3 + 2 * (x * star z).re + 2 * (x * star y).re +
        2 * (y * star z).re := by
      have h := congr_arg Complex.re ((complex_normSq_eq_mul_star p).trans hps)
      rw [Complex.ofReal_re] at h
      have hc (u v : ℂ) : (u * star v + v * star u).re = 2 * (u * star v).re := by
        simpa [Complex.star_def, mul_comm] using
          congr_arg Complex.re (Complex.add_conj (u * star v))
      have hre (u v : ℂ) : (v * star u).re = (u * star v).re := by simp [mul_comm]
      rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofNat, hc x z, hc y x,
        hc z y, hre x y, hre y z] at h; linarith
    have hre_yz : (star (y * z) * (p - y ^ 2)).re =
        -1 - (x * star z).re - (x * star y).re - (y * star z).re := by rw [h_yz]; simp
    linarith
  rw [him, hre_id, hnorm_diff, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show |(-2 : ℝ) * w.im| = |2 * w.im| by rw [show (-2 : ℝ) * w.im = -(2 * w.im) by ring, abs_neg]]
  field_simp [(abs_pos.mpr hw_im).ne']

private lemma altitudeFoot_eq_of_mem_of_ortho {T : Affine.Triangle ℝ Plane}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {P : Plane}
    (hmem : P ∈ line[ℝ, T.points j, T.points k])
    (horth : ⟪T.points i - P, T.points j - T.points k⟫ = 0) :
    T.altitudeFoot i = P := by
  have hfoot : T.altitudeFoot i ∈ line[ℝ, T.points j, T.points k] := by
    have hm := T.altitudeFoot_mem_affineSpan_faceOpposite i
    rwa [faceOpposite_span_eq_line hij hik hjk] at hm
  have hperp_foot : ⟪T.points i - T.altitudeFoot i, T.points j - T.points k⟫ = 0 := by
    have hj := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
    have hk := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik
    simp only [vsub_eq_sub] at hj hk
    rw [show T.points j - T.points k =
      (T.points j - T.altitudeFoot i) - (T.points k - T.altitudeFoot i) by abel,
      inner_sub_right, real_inner_comm _ (T.points i - T.altitudeFoot i), hj,
      real_inner_comm _ (T.points i - T.altitudeFoot i), hk, sub_zero]
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hfoot
  obtain ⟨b, hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have hdiff : T.altitudeFoot i - P = (b - a) • (T.points j - T.points k) := by
    rw [← ha, ← hb, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    ext m; simp [smul_eq_mul]; ring
  have h0 : ⟪T.altitudeFoot i - P, T.points j - T.points k⟫ = 0 := by
    rw [show T.altitudeFoot i - P = (T.points i - P) - (T.points i - T.altitudeFoot i) by abel,
      inner_sub_left, horth, hperp_foot, sub_zero]
  rw [hdiff, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq] at h0
  have hba : b - a = 0 := (mul_eq_zero.mp h0).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (vertices_ne T hjk))))
  exact sub_eq_zero.mp (by rw [hdiff, hba, zero_smul])

private lemma isInPonceletFamily_reindex {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (σ : Equiv.Perm (Fin 3)) :
    IsInPonceletFamily S D (T.reindex σ) := by
  rw [isInPonceletFamily_iff] at hT ⊢
  refine ⟨by rw [Affine.Simplex.circumsphere_reindex]; exact hT.1, ?_⟩
  rw [isCircumscribed_iff]; intro i
  have hsid : sideline (T.reindex σ) i = sideline T (σ.symm i) := by
    rw [sideline_def, sideline_def]; congr 1; ext p
    simp only [Affine.Simplex.reindex_points, Function.comp_apply, Set.mem_image,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨σ.symm j, fun e ↦ hj (σ.symm.injective e), hp⟩,
      fun ⟨j, hj, hp⟩ ↦ ⟨σ j, fun e ↦ hj (by rw [← e, Equiv.symm_apply_apply]), by simpa using hp⟩⟩
  rw [hsid]; exact (isCircumscribed_iff T D).mp hT.2 (σ.symm i)

private lemma orthic_inverse_exists_unit_roots (U : Affine.Triangle ℝ Plane) (N : Plane)
    {ρ : ℝ} (hρ : 0 < ρ) (hUcirc : U.circumsphere = { center := N, radius := ρ }) :
    ∃ a b c : ℂ, a * star a = 1 ∧ b * star b = 1 ∧ c * star c = 1 ∧
      toC (U.points 0 - N) / (ρ : ℂ) = a ^ 2 ∧ toC (U.points 1 - N) / (ρ : ℂ) = b ^ 2 ∧
      toC (U.points 2 - N) / (ρ : ℂ) = c ^ 2 ∧
      -(a * b + b * c + c * a) = toC (U.incenter - N) / (ρ : ℂ) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  let toZ : Plane → ℂ := fun p ↦ toC (p - N) / (ρ : ℂ)
  let fromZ : ℂ → Plane := fun z ↦ N + ρ • pt z.re z.im
  have hfromZ_toZ (p : Plane) : fromZ (toZ p) = p := by
    dsimp [fromZ, toZ]; rw [Complex.div_ofReal_re, Complex.div_ofReal_im, toC_re, toC_im]
    apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_apply_zero,
      pt_apply_one, PiLp.sub_apply] <;> field_simp [hρ.ne'] <;> ring
  have htoZ_fromZ (z : ℂ) : toZ (fromZ z) = z := by
    dsimp [fromZ, toZ]; rw [show N + ρ • pt z.re z.im - N = ρ • pt z.re z.im by abel,
      toC_smul, toC_pt, mul_div_cancel_left₀ _ hρc]
  have htoC_fromZ (z w : ℂ) : toC (fromZ z - fromZ w) = (ρ : ℂ) * (z - w) := by
    have : fromZ z - fromZ w = ρ • pt (z - w).re (z - w).im := by
      apply plane_ext <;> simp only [fromZ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, pt_apply_zero, pt_apply_one, Complex.sub_re, Complex.sub_im] <;> ring
    rw [this, toC_smul, ofC_toC]
  have htoZ_inj : Function.Injective toZ := fun p q hpq ↦ by
    have := congr_arg fromZ hpq; rwa [hfromZ_toZ, hfromZ_toZ] at this
  have hnorm_toZ (p : Plane) : ‖toZ p‖ = dist p N / ρ := by
    have hsq : ‖toZ p‖ ^ 2 = (dist p N / ρ) ^ 2 := by
      dsimp [toZ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_pow,
        ← Complex.normSq_eq_norm_sq, normSq_toC, dist_eq_norm]; ring
    nlinarith [norm_nonneg (toZ p), div_nonneg (dist_nonneg (x := p) (y := N)) hρ.le]
  have hu_unit (i : Fin 3) : toZ (U.points i) * star (toZ (U.points i)) = 1 := by
    have hm := U.mem_circumsphere i
    rw [hUcirc, EuclideanGeometry.mem_sphere] at hm
    have hns : Complex.normSq (toZ (U.points i)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm_toZ, hm, div_self hρ.ne', one_pow]
    rw [← complex_normSq_eq_mul_star, hns]; simp
  have hu_ne {i j : Fin 3} (hij : i ≠ j) : toZ (U.points i) ≠ toZ (U.points j) :=
    fun e ↦ vertices_ne U hij (htoZ_inj e)
  obtain ⟨a, ha_sq⟩ := Complex.isSquare (toZ (U.points 0))
  obtain ⟨b₀, hb_sq⟩ := Complex.isSquare (toZ (U.points 1))
  obtain ⟨c₀, hc_sq⟩ := Complex.isSquare (toZ (U.points 2))
  rw [← sq] at ha_sq hb_sq hc_sq
  have unit_sqrt {x : ℂ} (hx : x ^ 2 * star (x ^ 2) = 1) : x * star x = 1 := by
    have hns : Complex.normSq (x ^ 2) = 1 := by
      rw [← Complex.ofReal_inj, complex_normSq_eq_mul_star]; exact hx
    rw [map_pow] at hns
    have h1 : Complex.normSq x = 1 := by nlinarith [Complex.normSq_nonneg x]
    rw [← complex_normSq_eq_mul_star, h1]; simp
  have ha_u := unit_sqrt (ha_sq ▸ hu_unit 0)
  have hb₀_u := unit_sqrt (hb_sq ▸ hu_unit 1)
  have hc₀_u := unit_sqrt (hc_sq ▸ hu_unit 2)
  let mkP : ℝ → ℝ → Plane := fun s₁ s₂ ↦
    fromZ (-(a * ((s₁ : ℂ) * b₀) + ((s₁ : ℂ) * b₀) * ((s₂ : ℂ) * c₀) + ((s₂ : ℂ) * c₀) * a))
  let S₄ : Finset Plane := {mkP 1 1, mkP 1 (-1), mkP (-1) 1, mkP (-1) (-1)}
  let E₄ : Finset Plane := {U.incenter, U.excenter {0}, U.excenter {1}, U.excenter {2}}
  have hmkP_mem (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) : mkP s₁ s₂ ∈ E₄ := by
    let b := (s₁ : ℂ) * b₀; let c := (s₂ : ℂ) * c₀
    have hbu : b * star b = 1 := by rcases hs₁ with rfl | rfl <;> (dsimp [b]; simpa using hb₀_u)
    have hcu : c * star c = 1 := by rcases hs₂ with rfl | rfl <;> (dsimp [c]; simpa using hc₀_u)
    have hbsq : b ^ 2 = toZ (U.points 1) := by rcases hs₁ with rfl | rfl <;> simp [b, ← hb_sq]
    have hcsq : c ^ 2 = toZ (U.points 2) := by rcases hs₂ with rfl | rfl <;> simp [c, ← hc_sq]
    let p := -(a * b + b * c + c * a); let P := fromZ p
    have hdist_P (i : Fin 3) :
        dist P ((U.faceOpposite i).orthogonalProjectionSpan P) =
          ρ * |1 - Complex.normSq p| / 2 := by
      let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
      let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
      have hij : i ≠ j := by fin_cases i <;> decide
      have hik : i ≠ k := by fin_cases i <;> decide
      have hjk : j ≠ k := by fin_cases i <;> decide
      rw [dist_orthProj_faceOpposite_eq U hij hik hjk P]
      have hC1 : toC (U.points k - U.points j) =
          (ρ : ℂ) * (toZ (U.points k) - toZ (U.points j)) := by
        conv_lhs => rw [← hfromZ_toZ (U.points k), ← hfromZ_toZ (U.points j)]; exact htoC_fromZ _ _
      have hC2 : toC (P - U.points j) = (ρ : ℂ) * (p - toZ (U.points j)) := by
        dsimp [P]; conv_lhs => rw [← hfromZ_toZ (U.points j)]; exact htoC_fromZ _ _
      have hdn : dist (U.points k) (U.points j) = ρ * ‖toZ (U.points k) - toZ (U.points j)‖ := by
        have hsq : dist (U.points k) (U.points j) ^ 2 =
            (ρ * ‖toZ (U.points k) - toZ (U.points j)‖) ^ 2 := by
          rw [dist_eq_norm, ← normSq_toC, hC1, map_mul, Complex.normSq_ofReal,
            Complex.normSq_eq_norm_sq]; ring
        nlinarith [dist_nonneg (x := U.points k) (y := U.points j),
          mul_nonneg hρ.le (norm_nonneg (toZ (U.points k) - toZ (U.points j)))]
      have hprod_im : |(star (toC (U.points k - U.points j)) * toC (P - U.points j)).im| =
          ρ ^ 2 * |(star (toZ (U.points k) - toZ (U.points j)) * (p - toZ (U.points j))).im| := by
        rw [hC1, hC2, show star ((ρ : ℂ) * (toZ (U.points k) - toZ (U.points j))) *
            ((ρ : ℂ) * (p - toZ (U.points j))) =
            ((ρ ^ 2 : ℝ) : ℂ) * (star (toZ (U.points k) - toZ (U.points j)) *
              (p - toZ (U.points j))) by
          simp only [Complex.star_def, map_mul, Complex.conj_ofReal]; push_cast; ring,
          Complex.im_ofReal_mul, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      have hnz : ‖toZ (U.points k) - toZ (U.points j)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hu_ne hjk.symm))
      rw [hprod_im, hdn, show ρ ^ 2 *
          |(star (toZ (U.points k) - toZ (U.points j)) * (p - toZ (U.points j))).im| /
          (ρ * ‖toZ (U.points k) - toZ (U.points j)‖) =
          ρ * (|(star (toZ (U.points k) - toZ (U.points j)) * (p - toZ (U.points j))).im| /
            ‖toZ (U.points k) - toZ (U.points j)‖) by field_simp [hρ.ne', hnz], mul_div_assoc]
      congr 1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
        dsimp only [j, k]
      · rw [← hbsq, ← hcsq]
        exact complex_equidist_chord ha_u hbu hcu (by rw [hbsq, hcsq]; exact hu_ne hjk)
      · rw [ha_sq, ← hcsq, show p = -(b * c + c * a + a * b) by dsimp [p]; ring]
        exact complex_equidist_chord hbu hcu ha_u (by rw [hcsq, ← ha_sq]; exact hu_ne hjk)
      · rw [ha_sq, ← hbsq, show p = -(c * a + a * b + b * c) by dsimp [p]; ring]
        exact complex_equidist_chord hcu ha_u hbu (by rw [← ha_sq, hbsq]; exact hu_ne hjk)
    have hP_mem : P ∈ affineSpan ℝ (Set.range U.points) := by
      rw [U.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]; trivial
    obtain ⟨signs, _, hP_ex⟩ :=
      (U.exists_forall_dist_eq_iff_exists_excenterExists_and_eq_excenter hP_mem).mp
        ⟨ρ * |1 - Complex.normSq p| / 2, hdist_P⟩
    rcases U.excenter_eq_incenter_or_excenter_singleton signs with hs | ⟨i, hs⟩
    · simp only [E₄, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (show mkP s₁ s₂ = U.incenter from hP_ex.trans hs)
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
        simp only [E₄, Finset.mem_insert, Finset.mem_singleton] <;>
        [exact Or.inr (Or.inl (hP_ex.trans hs));
         exact Or.inr (Or.inr (Or.inl (hP_ex.trans hs)));
         exact Or.inr (Or.inr (Or.inr (hP_ex.trans hs)))]
  have ne0_of_u {x : ℂ} (hx : x * star x = 1) : x ≠ 0 := fun e ↦ by simp [e] at hx
  have ha0 := ne0_of_u ha_u; have hb0 := ne0_of_u hb₀_u; have hc0 := ne0_of_u hc₀_u
  have sq_ne {x y : ℂ} (hxy : x ^ 2 ≠ y ^ 2) : x - y ≠ 0 ∧ x + y ≠ 0 :=
    ⟨fun e ↦ hxy (by linear_combination (x + y) * e),
     fun e ↦ hxy (by linear_combination (x - y) * e)⟩
  have ⟨hab_m, hab_p⟩ :=
    sq_ne (x := a) (y := b₀) (by rw [← ha_sq, ← hb_sq]; exact hu_ne (by decide))
  have ⟨hac_m, hac_p⟩ :=
    sq_ne (x := a) (y := c₀) (by rw [← ha_sq, ← hc_sq]; exact hu_ne (by decide))
  have ⟨hbc_m, hbc_p⟩ :=
    sq_ne (x := b₀) (y := c₀) (by rw [← hb_sq, ← hc_sq]; exact hu_ne (by decide))
  have ne_mkP {s₁ s₂ t₁ t₂ : ℝ} (hne :
      (-(a * ((s₁ : ℂ) * b₀) + ((s₁ : ℂ) * b₀) * ((s₂ : ℂ) * c₀) + ((s₂ : ℂ) * c₀) * a)) -
      (-(a * ((t₁ : ℂ) * b₀) + ((t₁ : ℂ) * b₀) * ((t₂ : ℂ) * c₀) + ((t₂ : ℂ) * c₀) * a)) ≠ 0) :
      mkP s₁ s₂ ≠ mkP t₁ t₂ := fun e ↦ hne <| sub_eq_zero.mpr <| by
    have := congr_arg toZ e; dsimp only [mkP] at this; rwa [htoZ_fromZ, htoZ_fromZ] at this
  have hS₄_card : S₄.card = 4 := by
    have h12 : mkP 1 1 ≠ mkP 1 (-1) := ne_mkP <| by
      convert mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hc0) hab_p using 1
      push_cast; ring
    have h13 : mkP 1 1 ≠ mkP (-1) 1 := ne_mkP <| by
      convert mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hb0) hac_p using 1
      push_cast; ring
    have h14 : mkP 1 1 ≠ mkP (-1) (-1) := ne_mkP <| by
      convert mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha0) hbc_p using 1
      push_cast; ring
    have h23 : mkP 1 (-1) ≠ mkP (-1) 1 := ne_mkP <| by
      convert mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha0) hbc_m using 1
      push_cast; ring
    have h24 : mkP 1 (-1) ≠ mkP (-1) (-1) := ne_mkP <| by
      convert mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hb0) hac_m using 1
      push_cast; ring
    have h34 : mkP (-1) 1 ≠ mkP (-1) (-1) := ne_mkP <| by
      convert mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hc0) hab_m using 1
      push_cast; ring
    simp only [S₄]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have hS₄_sub : S₄ ⊆ E₄ := fun x hx ↦ by
    simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      [exact hmkP_mem 1 1 (Or.inl rfl) (Or.inl rfl);
       exact hmkP_mem 1 (-1) (Or.inl rfl) (Or.inr rfl);
       exact hmkP_mem (-1) 1 (Or.inr rfl) (Or.inl rfl);
       exact hmkP_mem (-1) (-1) (Or.inr rfl) (Or.inr rfl)]
  have hE₄_card : E₄.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have hI_in_S₄ : U.incenter ∈ S₄ :=
    (Finset.eq_of_subset_of_card_le hS₄_sub (by omega)) ▸ Finset.mem_insert_self _ _
  obtain ⟨s₁, s₂, hs₁, hs₂, hI_eq⟩ : ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      mkP s₁ s₂ = U.incenter := by
    simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hI_in_S₄
    rcases hI_in_S₄ with h1 | h2 | h3 | h4 <;>
      [exact ⟨1, 1, Or.inl rfl, Or.inl rfl, h1.symm⟩;
       exact ⟨1, -1, Or.inl rfl, Or.inr rfl, h2.symm⟩;
       exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, h3.symm⟩;
       exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, h4.symm⟩]
  refine ⟨a, (s₁ : ℂ) * b₀, (s₂ : ℂ) * c₀, ha_u, ?_, ?_, ha_sq, ?_, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> simpa using hb₀_u
  · rcases hs₂ with rfl | rfl <;> simpa using hc₀_u
  · rcases hs₁ with rfl | rfl <;>
      (simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_sq]; exact hb_sq)
  · rcases hs₂ with rfl | rfl <;>
      (simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_sq]; exact hc_sq)
  · have := congr_arg toZ hI_eq; dsimp only [mkP] at this; rwa [htoZ_fromZ] at this

private lemma orthic_inverse_unit_cyc_ne_zero {x y z h : ℂ}
    (hx : x * star x = 1) (hy : y * star y = 1)
    (hh : -(x * y + y * z + z * x) = h) (hh_norm : ‖h‖ < 1) : y * z + x ^ 2 ≠ 0 := fun h0 ↦ by
  have hx0 : x ≠ 0 := fun e ↦ by simp [e] at hx
  have hy0 : y ≠ 0 := fun e ↦ by simp [e] at hy
  have hyz_eq : y * z = -x ^ 2 := eq_neg_of_add_eq_zero_left h0
  let w := y * star x - x * star y
  have hw_re : w.re = 0 := by
    have hst : star (y * star x) = x * star y := by simp [mul_comm]
    have hsub := congr_arg Complex.re (Complex.sub_conj (y * star x))
    rw [← Complex.star_def] at hsub; simp only [hst] at hsub
    simpa [w, Complex.sub_re] using hsub
  have hfac : h = x ^ 2 * (1 - w) := by
    rw [← hh]
    change -(x * y + y * z + z * x) = x ^ 2 * (1 - (y * star x - x * star y))
    rw [star_inv_of_unit hx, star_inv_of_unit hy]
    field_simp [hx0, hy0]; linear_combination -(x + y) * hyz_eq
  have hns_x : Complex.normSq x = 1 := by
    rw [← Complex.ofReal_inj, complex_normSq_eq_mul_star]; exact hx
  have hns_h : Complex.normSq h = 1 + w.im ^ 2 := by
    rw [hfac, map_mul, map_pow, hns_x, one_pow, one_mul, Complex.normSq_apply,
      Complex.sub_re, Complex.one_re, hw_re, sub_zero, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hlt1 : Complex.normSq h < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg h]
  nlinarith [sq_nonneg w.im]

private lemma orthic_inverse_side_tangent_and_foot {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T U : Affine.Triangle ℝ Plane}
    {N : Plane} {ρ : ℝ} {h x y z : ℂ}
    (hOF : D.IsFocus S.center) (hR : 0 < S.radius) (hρ_eq : ρ = S.radius / 2)
    (hT_circ : T.circumsphere = S) (hX_toC : ∀ w : ℂ, toC (N + ρ • pt w.re w.im - S.center) =
      (ρ : ℂ) * (w + h))
    (hm_eq : toC (D.center - S.center) = (ρ : ℂ) * h)
    (hf₀_eq : toC (S.center - D.center) = -((ρ : ℂ) * h))
    (hβ_eq : (D.beta : ℂ) = (ρ : ℂ) ^ 2 * (1 - h * star h))
    (hx : x * star x = 1) (hy : y * star y = 1) (hz : z * star z = 1)
    (hh_xyz : -(x * y + y * z + z * x) = h) (hne_x : y * z + x ^ 2 ≠ 0) (hne_yz : y ^ 2 ≠ z ^ 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi_pt : T.points i = N + ρ • pt (-2 * y * z - h).re (-2 * y * z - h).im)
    (hj_pt : T.points j = N + ρ • pt (-2 * z * x - h).re (-2 * z * x - h).im)
    (hk_pt : T.points k = N + ρ • pt (-2 * x * y - h).re (-2 * x * y - h).im)
    (hu_pt : U.points i = N + ρ • pt (x ^ 2).re (x ^ 2).im) :
    D.IsTangent (line[ℝ, T.points j, T.points k]) ∧ T.altitudeFoot i = U.points i := by
  have hρ : 0 < ρ := hρ_eq ▸ half_pos hR
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hx0 : x ≠ 0 := fun e ↦ by simp [e] at hx
  have hy0 : y ≠ 0 := fun e ↦ by simp [e] at hy
  have hz0 : z ≠ 0 := fun e ↦ by simp [e] at hz
  have hsx := star_inv_of_unit hx; have hsy := star_inv_of_unit hy; have hsz := star_inv_of_unit hz
  have htoC_fromZ (u v : ℂ) :
      toC ((N + ρ • pt u.re u.im) - (N + ρ • pt v.re v.im)) = (ρ : ℂ) * (u - v) := by
    have : (N + ρ • pt u.re u.im) - (N + ρ • pt v.re v.im) = ρ • pt (u - v).re (u - v).im := by
      apply plane_ext <;> simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, pt_apply_zero, pt_apply_one, Complex.sub_re, Complex.sub_im] <;> ring
    rw [this, toC_smul, ofC_toC]
  have hsh : (starRingEnd ℂ) h = -(1 / (x * y) + 1 / (y * z) + 1 / (z * x)) := by
    rw [← hh_xyz]; simp only [map_neg, map_add, map_mul]
    rw [show (starRingEnd ℂ) x = star x from rfl, show (starRingEnd ℂ) y = star y from rfl,
      show (starRingEnd ℂ) z = star z from rfl, hsx, hsy, hsz]; ring
  have hT_O : T.circumcenter = S.center := by
    simpa [Affine.Simplex.circumsphere_center] using
      congr_arg EuclideanGeometry.Sphere.center hT_circ
  have hT_R : T.circumradius = S.radius := by
    simpa [Affine.Simplex.circumsphere_radius] using
      congr_arg EuclideanGeometry.Sphere.radius hT_circ
  have hjS : dist (T.points j) S.center = S.radius := by
    rw [← hT_O, ← hT_R]; exact T.dist_circumcenter_eq_circumradius j
  have hkS : dist (T.points k) S.center = S.radius := by
    rw [← hT_O, ← hT_R]; exact T.dist_circumcenter_eq_circumradius k
  have hR2 : (S.radius : ℂ) = 2 * (ρ : ℂ) := by rw [hρ_eq]; push_cast; ring
  have hQ_tan : D.IsTangent (line[ℝ, T.points j, T.points k]) := by
    refine (isTangent_line_iff_ponceletQ hOF hR hjS hkS (vertices_ne T hjk)).mpr ?_
    have hjC : toC (T.points j - S.center) = -2 * (ρ : ℂ) * z * x := by rw [hj_pt, hX_toC]; ring
    have hkC : toC (T.points k - S.center) = -2 * (ρ : ℂ) * x * y := by rw [hk_pt, hX_toC]; ring
    rw [hjC, hkC]
    have hnf_id : ponceletNF D.beta S.radius (toC (S.center - D.center))
        (-2 * (ρ : ℂ) * z * x) (-2 * (ρ : ℂ) * x * y) =
        16 * (ρ : ℂ) ^ 6 * (x ^ 2 + y * z) ^ 2 := by
      rw [ponceletNF_def, hβ_eq, hf₀_eq, hR2]
      simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal]
      rw [hsh, ← hh_xyz]; field_simp [hx0, hy0, hz0]; ring
    have hQ_id : ponceletQ D.beta S.radius (toC (D.center - S.center))
        (toC (S.center - D.center)) (-2 * (ρ : ℂ) * z * x) (-2 * (ρ : ℂ) * x * y) = 0 := by
      rw [ponceletQ_def, hnf_id, hm_eq, hR2]
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      rw [hsh, ← hh_xyz]; field_simp [hx0, hy0, hz0]; ring
    refine ⟨hQ_id, ?_⟩
    rw [hnf_id]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hρc))
      (pow_ne_zero 2 (fun e ↦ hne_x (by linear_combination e)))
  refine ⟨hQ_tan, altitudeFoot_eq_of_mem_of_ortho hij hik hjk ?_ ?_⟩
  · let t := (x - y) * (x + z) / (2 * x * (z - y))
    have hzy : z - y ≠ 0 := fun e ↦ hne_yz (by linear_combination -(y + z) * e)
    have hyz : y - z ≠ 0 := fun e ↦ hzy (by linear_combination -e)
    have hst : star t = t := by
      dsimp [t]; simp only [map_div₀, map_mul, map_sub, map_add, map_ofNat]
      rw [show (starRingEnd ℂ) x = star x from rfl, show (starRingEnd ℂ) y = star y from rfl,
        show (starRingEnd ℂ) z = star z from rfl, hsx, hsy, hsz]
      field_simp [hx0, hy0, hz0, hzy, hyz]; ring
    have ht_re : (t.re : ℂ) = t := Complex.ext rfl <| by
      have := congr_arg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at this
      simp only [Complex.ofReal_im]; linarith
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t.re, sub_left_inj.mp (toC_inj (by
      have heq : AffineMap.lineMap (T.points j) (T.points k) t.re - T.points j =
          t.re • (T.points k - T.points j) := by
        rw [AffineMap.lineMap_apply_module]; ext n; simp [smul_eq_mul]; ring
      rw [heq, toC_smul, ht_re, hk_pt, hj_pt, hu_pt, htoC_fromZ, htoC_fromZ]
      dsimp [t]; rw [← hh_xyz]; field_simp [hx0, hzy]; ring))⟩
  · let q := star (toC (T.points i - U.points i)) * toC (T.points j - T.points k)
    have hq_val : q = star ((ρ : ℂ) * (-2 * y * z - h - x ^ 2)) *
        ((ρ : ℂ) * (-2 * z * x + 2 * x * y)) := by
      dsimp [q]; rw [hi_pt, hu_pt, hj_pt, hk_pt, htoC_fromZ, htoC_fromZ]; ring_nf
    have hsq : star q = -q := by
      rw [hq_val, star_mul', star_star, ← hh_xyz]
      simp only [Complex.star_def, map_mul, map_sub, map_add, map_neg,
        map_pow, map_ofNat, Complex.conj_ofReal]
      rw [show (starRingEnd ℂ) x = star x from rfl, show (starRingEnd ℂ) y = star y from rfl,
        show (starRingEnd ℂ) z = star z from rfl, hsx, hsy, hsz]
      field_simp [hx0, hy0, hz0]; ring
    rw [show ⟪T.points i - U.points i, T.points j - T.points k⟫ = q.re by
      dsimp [q]; rw [inner_plane_eq]; simp [Complex.mul_re]; ring]
    have := congr_arg Complex.re hsq
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith

/-- Repaired orthic Poncelet inverse theorem: when `T₀` is acute and `D.IsFocus S.center`,
every triangle inscribed in `(orthicTriangle ha₀.isOblique).circumsphere` and circumscribed
about `(orthicTriangle ha₀.isOblique).insphere` arises as the orthic triangle of an acute
triangle in `P(S, D)`. -/
theorem poncelet_orthic_inverse_of_focus {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (ha₀ : IsAcuteTriangle T₀)
    (hOF : D.IsFocus S.center) (U : Affine.Triangle ℝ Plane)
    (hUcirc : U.circumsphere = (orthicTriangle ha₀.isOblique).circumsphere)
    (hUins : ∀ i : Fin 3,
      (orthicTriangle ha₀.isOblique).insphere.IsTangent (sideline U i)) :
    ∃ (T : Affine.Triangle ℝ Plane) (ha : IsAcuteTriangle T),
      IsInPonceletFamily S D T ∧
      ∀ i : Fin 3, (orthicTriangle ha.isOblique).points i = U.points i := by
  let O := S.center; let R := S.radius; let ρ := R / 2
  let H := T₀.orthocenter; let N := midpoint ℝ O H
  have hO_eq : T₀.circumcenter = O := poncelet_circumcenter_eq hT₀
  have hR_eq : T₀.circumradius = R := poncelet_circumradius_eq hT₀
  have hR : 0 < R := hR_eq ▸ circumradius_pos T₀
  have hρ : 0 < ρ := half_pos hR
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hH_lt : dist O H < R := hO_eq ▸ hR_eq ▸ (isAcuteTriangle_iff_dist_orthocenter T₀).mp ha₀
  have hH_refl : H = Equiv.pointReflection D.center O :=
    poncelet_orthocenter_eq_other_focus hT₀ hOF rfl
  let rH := (R ^ 2 - dist O H ^ 2) / (4 * R)
  have hU₀_circ : (orthicTriangle ha₀.isOblique).circumsphere = { center := N, radius := ρ } := by
    ext <;> [rw [Affine.Simplex.circumsphere_center, orthic_circumcenter, ninePointCenter_def,
      hO_eq]; rw [Affine.Simplex.circumsphere_radius, orthic_circumradius, hR_eq]]
  have hU₀_ins : (orthicTriangle ha₀.isOblique).insphere = { center := H, radius := rH } := by
    ext <;> [rw [Affine.Simplex.insphere_center, orthic_incenter_eq_orthocenter ha₀];
      rw [Affine.Simplex.insphere_radius, (orthic_inradius_acute ha₀).2, hO_eq, hR_eq]]
  have hdist_HN : dist H N = dist O H / 2 := by
    dsimp [N]; rw [dist_comm, dist_midpoint_right, Real.norm_of_nonneg (by norm_num)]; ring
  have hlt_ball : dist H N + rH < ρ := by
    rw [hdist_HN, ← sub_pos]; dsimp [rH, ρ]; field_simp [hR.ne']
    nlinarith [sq_pos_of_pos (sub_pos.mpr hH_lt)]
  obtain ⟨hU_inc, _⟩ := insphere_of_inscribed_circumsphere_tangent hρ hlt_ball
    (hUcirc.trans hU₀_circ) (fun i ↦ hU₀_ins ▸ hUins i)
  let toZ : Plane → ℂ := fun p ↦ toC (p - N) / (ρ : ℂ)
  let fromZ : ℂ → Plane := fun z ↦ N + ρ • pt z.re z.im
  have hfromZ_toZ (p : Plane) : fromZ (toZ p) = p := by
    dsimp [fromZ, toZ]; rw [Complex.div_ofReal_re, Complex.div_ofReal_im, toC_re, toC_im]
    apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_apply_zero,
      pt_apply_one, PiLp.sub_apply] <;> field_simp [hρ.ne'] <;> ring
  have htoZ_fromZ (z : ℂ) : toZ (fromZ z) = z := by
    dsimp [fromZ, toZ]; rw [show N + ρ • pt z.re z.im - N = ρ • pt z.re z.im by abel,
      toC_smul, toC_pt, mul_div_cancel_left₀ _ hρc]
  have htoC_fromZ (z w : ℂ) : toC (fromZ z - fromZ w) = (ρ : ℂ) * (z - w) := by
    have : fromZ z - fromZ w = ρ • pt (z - w).re (z - w).im := by
      apply plane_ext <;> simp only [fromZ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, pt_apply_zero, pt_apply_one, Complex.sub_re, Complex.sub_im] <;> ring
    rw [this, toC_smul, ofC_toC]
  have htoZ_inj : Function.Injective toZ := fun p q hpq ↦ by
    have := congr_arg fromZ hpq; rwa [hfromZ_toZ, hfromZ_toZ] at this
  have hnorm_toZ (p : Plane) : ‖toZ p‖ = dist p N / ρ := by
    have hsq : ‖toZ p‖ ^ 2 = (dist p N / ρ) ^ 2 := by
      dsimp [toZ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_pow,
        ← Complex.normSq_eq_norm_sq, normSq_toC, dist_eq_norm]; ring
    nlinarith [norm_nonneg (toZ p), div_nonneg (dist_nonneg (x := p) (y := N)) hρ.le]
  let h := toZ H
  have hh_norm : ‖h‖ < 1 := by rw [hnorm_toZ, hdist_HN, div_lt_one hρ]; dsimp [ρ]; linarith
  obtain ⟨a, b, c, ha_u, hbu, hcu, ha_sq, hbsq, hcsq, hh_abc⟩ :=
    orthic_inverse_exists_unit_roots U N hρ (hUcirc.trans hU₀_circ)
  rw [hU_inc] at hh_abc
  change -(a * b + b * c + c * a) = h at hh_abc
  have hu_ne {i j : Fin 3} (hij : i ≠ j) : toZ (U.points i) ≠ toZ (U.points j) :=
    fun e ↦ vertices_ne U hij (htoZ_inj e)
  have hbc_ne := orthic_inverse_unit_cyc_ne_zero (x := a) (y := b) (z := c) ha_u hbu hh_abc hh_norm
  have hca_ne := orthic_inverse_unit_cyc_ne_zero (x := b) (y := c) (z := a) hbu hcu
    (by linear_combination hh_abc) hh_norm
  have hab_ne := orthic_inverse_unit_cyc_ne_zero (x := c) (y := a) (z := b) hcu ha_u
    (by linear_combination hh_abc) hh_norm
  let X₀ := fromZ (-2 * b * c - h); let X₁ := fromZ (-2 * c * a - h)
  let X₂ := fromZ (-2 * a * b - h)
  have hO_fromZ : O = fromZ (-h) := by
    apply htoZ_inj; rw [htoZ_fromZ]; dsimp [toZ, h, N]
    rw [show O - midpoint ℝ O H = -(H - midpoint ℝ O H) by
      rw [midpoint_eq_smul_add]; ext i; simp [smul_eq_mul]; ring, toC_neg, neg_div]
  have hX_toC (z : ℂ) : toC (fromZ z - O) = (ρ : ℂ) * (z + h) := by
    rw [hO_fromZ, htoC_fromZ, sub_neg_eq_add]
  have hmemS {z x y : ℂ} (hx : x * star x = 1) (hy : y * star y = 1)
      (hz : z + h = -2 * x * y) : fromZ z ∈ S := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
    have hns1 {w : ℂ} (hw : w * star w = 1) : Complex.normSq w = 1 := by
      rw [← Complex.ofReal_inj, complex_normSq_eq_mul_star]; exact hw
    have hsq : ‖fromZ z - O‖ ^ 2 = R ^ 2 := by
      rw [← normSq_toC, hX_toC, hz,
        show (ρ : ℂ) * (-2 * x * y) = ((-2 * ρ : ℝ) : ℂ) * (x * y) by push_cast; ring,
        map_mul, map_mul, Complex.normSq_ofReal, hns1 hx, hns1 hy]
      dsimp [ρ]; ring
    nlinarith [norm_nonneg (fromZ z - O), hR]
  have hX0S : X₀ ∈ S := hmemS hbu hcu (by ring)
  have hX1S : X₁ ∈ S := hmemS hcu ha_u (by ring)
  have hX2S : X₂ ∈ S := hmemS ha_u hbu (by ring)
  have ne0_of_u {x : ℂ} (hx : x * star x = 1) : x ≠ 0 := fun e ↦ by simp [e] at hx
  have sq_ne {x y : ℂ} (hxy : x ^ 2 ≠ y ^ 2) : x - y ≠ 0 :=
    fun e ↦ hxy (by linear_combination (x + y) * e)
  have hab_m' := sq_ne (x := a) (y := b) (by rw [← ha_sq, ← hbsq]; exact hu_ne (by decide))
  have hac_m' := sq_ne (x := a) (y := c) (by rw [← ha_sq, ← hcsq]; exact hu_ne (by decide))
  have hbc_m' := sq_ne (x := b) (y := c) (by rw [← hbsq, ← hcsq]; exact hu_ne (by decide))
  have hX_ne {z w : ℂ} (hzw : z - w ≠ 0) : fromZ z ≠ fromZ w := fun e ↦ hzw <| sub_eq_zero.mpr <|
    by have := congr_arg toZ e; rwa [htoZ_fromZ, htoZ_fromZ] at this
  have h01 : X₀ ≠ X₁ := hX_ne <| by
    rw [show -2 * b * c - h - (-2 * c * a - h) = 2 * c * (a - b) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne0_of_u hcu)) hab_m'
  have h02 : X₀ ≠ X₂ := hX_ne <| by
    rw [show -2 * b * c - h - (-2 * a * b - h) = 2 * b * (a - c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne0_of_u hbu)) hac_m'
  have h12' : X₁ ≠ X₂ := hX_ne <| by
    rw [show -2 * c * a - h - (-2 * a * b - h) = 2 * a * (b - c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne0_of_u ha_u)) hbc_m'
  let T : Affine.Triangle ℝ Plane :=
    { points := ![X₀, X₁, X₂]
      independent := affineIndependent_iff_not_collinear_set.mpr
        (circle_three_points_not_collinear (EuclideanGeometry.mem_sphere.mp hX0S)
          (EuclideanGeometry.mem_sphere.mp hX1S) (EuclideanGeometry.mem_sphere.mp hX2S)
          h01 h02 h12') }
  have hT_circ : T.circumsphere = S := by
    have hsub : Set.range T.points ⊆ (S : Set Plane) := by
      rintro x ⟨i, rfl⟩; fin_cases i <;> assumption
    have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
      have hsp : affineSpan ℝ (Set.range T.points) = ⊤ :=
        T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
          rw [Fintype.card_fin, finrank_euclideanSpace_fin])
      rw [hsp]; exact AffineSubspace.mem_top ℝ Plane S.center
    exact (T.circumsphere_unique_dist_eq.2 S ⟨hmem, fun _ hx ↦ hsub hx⟩).symm
  have hT_O : T.circumcenter = O := by
    simpa [Affine.Simplex.circumsphere_center] using
      congr_arg EuclideanGeometry.Sphere.center hT_circ
  have hT_R : T.circumradius = R := by
    simpa [Affine.Simplex.circumsphere_radius] using
      congr_arg EuclideanGeometry.Sphere.radius hT_circ
  have hT_H : T.orthocenter = H := by
    have hsub : T.orthocenter - O = H - O := toC_inj <| by
      have hs := orthocenter_sub_circumcenter_eq T; rw [hT_O] at hs
      rw [hs, toC_add, toC_add]
      change toC (X₀ - O) + toC (X₁ - O) + toC (X₂ - O) = toC (H - O)
      rw [hX_toC, hX_toC, hX_toC, show H - O = fromZ h - O by rw [hfromZ_toZ], hX_toC]
      rw [← hh_abc]; ring
    exact sub_left_inj.mp hsub
  have ha : IsAcuteTriangle T := by
    rw [isAcuteTriangle_iff_dist_orthocenter, hT_O, hT_R, hT_H]; exact hH_lt
  have hD_mid : D.center = N := by
    have h1 := hH_refl; rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at h1
    have h2 : midpoint ℝ O H = (2⁻¹ : ℝ) • (O + H) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
    change D.center = midpoint ℝ O H; rw [h2, h1]; module
  have hm_eq : toC (D.center - O) = (ρ : ℂ) * h := by
    have hN0 : N = fromZ 0 := by dsimp [fromZ]; simp
    rw [hD_mid, hN0, hX_toC 0, zero_add]
  have hf₀_eq : toC (O - D.center) = -((ρ : ℂ) * h) := by
    have hsub : O - D.center = -(D.center - O) := by abel
    rw [hsub, toC_neg]; exact congr_arg Neg.neg hm_eq
  have hβ_eq : (D.beta : ℂ) = (ρ : ℂ) ^ 2 * (1 - h * star h) := by
    have hT₀_sub := ((isInPonceletFamily_iff S D T₀).mp hT₀).2
    obtain ⟨hRa, hb_eq, _⟩ := semiAxes_of_circumscribed_focus hT₀_sub (hO_eq.symm ▸ hOF)
    have hβ_real : D.beta = ρ ^ 2 - D.linearEccentricity ^ 2 := by
      rw [← D.conicSign_mul_semiMinor_sq, hb_eq,
        show D.semiMajor = ρ by dsimp [ρ]; linarith [hRa, hR_eq]]
    have hc_sq : ((D.linearEccentricity : ℂ) ^ 2) =
        toC (D.center - O) * star (toC (D.center - O)) := by
      rw [← D.dist_focus_center hOF, dist_comm, toC_mul_star, dist_eq_norm]
    rw [hβ_real]; push_cast; rw [hc_sq, hm_eq]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]; ring
  have h0 := orthic_inverse_side_tangent_and_foot (U := U) (i := 0) (j := 1) (k := 2)
    hOF hR rfl hT_circ hX_toC hm_eq hf₀_eq hβ_eq
    ha_u hbu hcu hh_abc hbc_ne (by rw [← hbsq, ← hcsq]; exact hu_ne (by decide))
    (by decide) (by decide) (by decide) rfl rfl rfl
    (by rw [← ha_sq]; exact (hfromZ_toZ (U.points 0)).symm)
  have h1 := orthic_inverse_side_tangent_and_foot (U := U) (i := 1) (j := 2) (k := 0)
    hOF hR rfl hT_circ hX_toC hm_eq hf₀_eq hβ_eq
    hbu hcu ha_u (by linear_combination hh_abc) hca_ne
    (by rw [← hcsq, ← ha_sq]; exact hu_ne (by decide))
    (by decide) (by decide) (by decide) rfl rfl rfl
    (by rw [← hbsq]; exact (hfromZ_toZ (U.points 1)).symm)
  have h2 := orthic_inverse_side_tangent_and_foot (U := U) (i := 2) (j := 0) (k := 1)
    hOF hR rfl hT_circ hX_toC hm_eq hf₀_eq hβ_eq
    hcu ha_u hbu (by linear_combination hh_abc) hab_ne
    (by rw [← ha_sq, ← hbsq]; exact hu_ne (by decide))
    (by decide) (by decide) (by decide) rfl rfl rfl
    (by rw [← hcsq]; exact (hfromZ_toZ (U.points 2)).symm)
  refine ⟨T, ha, (isInPonceletFamily_iff S D T).mpr ⟨hT_circ,
    (isCircumscribed_iff T D).mpr fun i ↦ by
      fin_cases i
      · change D.IsTangent (sideline T 0); rw [sideline_zero]; exact h0.1
      · change D.IsTangent (sideline T 1); rw [sideline_one]; exact h1.1
      · change D.IsTangent (sideline T 2); rw [sideline_two]; exact h2.1⟩,
    fun i ↦ by
      rw [orthicTriangle_points]
      fin_cases i
      · exact h0.2
      · exact h1.2
      · exact h2.2⟩

/-- Counterexample to the un-repaired source statement of `cor:5.11`: when `T₀` is acute,
`S.center = D.center`, and `0 < D.linearEccentricity`, there exists a triangle inscribed in
`(orthicTriangle ha₀.isOblique).circumsphere` and circumscribed about
`(orthicTriangle ha₀.isOblique).insphere` that does not arise as the orthic triangle of any
triangle in `P(S, D)`. -/
theorem poncelet_orthic_inverse_fails_of_center {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (ha₀ : IsAcuteTriangle T₀)
    (hOD : S.center = D.center) (hc : 0 < D.linearEccentricity) :
    ∃ U : Affine.Triangle ℝ Plane,
      U.circumsphere = (orthicTriangle ha₀.isOblique).circumsphere ∧
      (∀ i : Fin 3, (orthicTriangle ha₀.isOblique).insphere.IsTangent (sideline U i)) ∧
      ∀ (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T),
        IsInPonceletFamily S D T → Set.range (orthicTriangle hob).points ≠ Set.range U.points := by
  classical
  let O := S.center; let R := S.radius; let ρ := R / 2
  let H₀ := T₀.orthocenter; let N₀ := midpoint ℝ O H₀
  have hO_eq : T₀.circumcenter = O := poncelet_circumcenter_eq hT₀
  have hR_eq : T₀.circumradius = R := poncelet_circumradius_eq hT₀
  have hR : 0 < R := hR_eq ▸ circumradius_pos T₀
  have hρ : 0 < ρ := half_pos hR
  have hH₀_lt : dist O H₀ < R := hO_eq ▸ hR_eq ▸ (isAcuteTriangle_iff_dist_orthocenter T₀).mp ha₀
  let rH := (R ^ 2 - dist O H₀ ^ 2) / (4 * R)
  have hrH : 0 < rH := div_pos (by nlinarith [dist_nonneg (x := O) (y := H₀)]) (by positivity)
  let S_U : EuclideanGeometry.Sphere Plane := { center := N₀, radius := ρ }
  let I_U : EuclideanGeometry.Sphere Plane := { center := H₀, radius := rH }
  have hU₀_circ : (orthicTriangle ha₀.isOblique).circumsphere = S_U := by
    ext <;> [rw [Affine.Simplex.circumsphere_center, orthic_circumcenter, ninePointCenter_def,
      hO_eq]; rw [Affine.Simplex.circumsphere_radius, orthic_circumradius, hR_eq]]
  have hU₀_ins : (orthicTriangle ha₀.isOblique).insphere = I_U := by
    ext <;> [rw [Affine.Simplex.insphere_center, orthic_incenter_eq_orthocenter ha₀];
      rw [Affine.Simplex.insphere_radius, (orthic_inradius_acute ha₀).2, hO_eq, hR_eq]]
  let E_ins := CentralConic.conicAt H₀ (rH ^ 2) (rH ^ 2) (sq_pos_of_pos hrH) (pow_ne_zero 2 hrH.ne')
  have hE_F : E_ins.IsFocus H₀ := by
    rw [CentralConic.isFocus_iff, CentralConic.conicAt_invQuadForm]
    simp [E_ins, CentralConic.conicAt_center]
  have hE_beta : E_ins.beta = rH ^ 2 :=
    CentralConic.conicAt_beta H₀ (sq_pos_of_pos hrH) (pow_ne_zero 2 hrH.ne') le_rfl
  have hE_sign : E_ins.conicSign = 1 :=
    CentralConic.conicSign_of_isEllipse ((E_ins.isEllipse_iff).mpr (hE_beta ▸ sq_pos_of_pos hrH))
  have hE_b : E_ins.semiMinor = rH := by
    rw [E_ins.semiMinor_def, hE_beta, abs_of_pos (sq_pos_of_pos hrH), Real.sqrt_sq hrH.le]
  have hE_quad : E_ins.quadForm = (rH ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hB : E_ins.invQuadForm = (rH ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [CentralConic.conicAt_invQuadForm]; ext i j; fin_cases i <;> fin_cases j <;> simp
    calc E_ins.quadForm
        = (rH ^ 2)⁻¹ • (E_ins.quadForm * ((rH ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hrH.ne'),
            one_smul]
      _ = (rH ^ 2)⁻¹ • 1 := by rw [← hB, E_ins.mul_invQuadForm]
  have hE_tan (L : AffineSubspace ℝ Plane) (ht : E_ins.IsTangent L) : I_U.IsTangent L := by
    obtain ⟨r, hr⟩ := (E_ins.isTangent_iff L).mp ht; rw [E_ins.isTangentAt_def] at hr
    obtain ⟨hrD, hrL, _, hr_orth⟩ := hr
    rw [CentralConic.mem_conicAt_locus_iff] at hrD
    have hrIU : r ∈ I_U := by
      rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg hrH.le, dist_sq_plane_eq]
      field_simp [hrH.ne'] at hrD ⊢; linarith
    refine ⟨r, hrIU, hrL, fun x hxL ↦ EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.mpr ?_⟩
    have h0 := hr_orth x hxL
    rw [hE_quad, CentralConic.conicAt_center, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h0
    have hdp := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero 2 hrH.ne'))
    rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq]
    simpa [I_U, dotProduct, Fin.sum_univ_two, mul_comm] using hdp
  have hE_CE : ponceletCE E_ins.beta S_U.radius (toC (E_ins.center - S_U.center))
      (toC (H₀ - E_ins.center)) = 0 := by
    rw [ponceletCE_eq_zero_iff E_ins hE_F S_U.center S_U.radius, CentralConic.conicAt_center,
      Equiv.pointReflection_self, hE_sign, hE_b]
    have hHN : dist N₀ H₀ = dist O H₀ / 2 := by
      dsimp [N₀]; rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num)]; ring
    change (ρ ^ 2 - dist N₀ H₀ ^ 2) * (ρ ^ 2 - dist N₀ H₀ ^ 2) = 4 * 1 * rH ^ 2 * ρ ^ 2
    rw [hHN]; dsimp [ρ, rH]; field_simp [hR.ne']; ring
  let p₀ := (orthicTriangle ha₀.isOblique).points 0
  have hp₀S : p₀ ∈ S_U := by
    rw [EuclideanGeometry.mem_sphere]; dsimp [p₀, S_U]
    rw [orthicTriangle_points, show N₀ = ninePointCenter T₀ by rw [ninePointCenter_def, hO_eq],
      dist_altitudeFoot_ninePointCenter, hR_eq]
  have hp₀E : p₀ ∈ E_ins.exteriorRegion := by
    rw [CentralConic.mem_exteriorRegion_iff, hE_beta, CentralConic.conicAt_center,
      quadEval2_def, hE_quad, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnorm : dotProduct (WithLp.ofLp (p₀ - H₀)) (WithLp.ofLp (p₀ - H₀)) = dist p₀ H₀ ^ 2 := by
      rw [dist_sq_plane_eq]; simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hnorm, show rH ^ 2 * ((rH ^ 2)⁻¹ * dist p₀ H₀ ^ 2 - 1) = dist p₀ H₀ ^ 2 - rH ^ 2 by
      field_simp [hrH.ne']]
    have htri : (R - dist O H₀) / 2 ≤ dist p₀ H₀ := by
      have hp_dist : dist p₀ N₀ = R / 2 := by
        dsimp [p₀]; rw [orthicTriangle_points,
          show N₀ = ninePointCenter T₀ by rw [ninePointCenter_def, hO_eq],
          dist_altitudeFoot_ninePointCenter, hR_eq]
      have hHN : dist H₀ N₀ = dist O H₀ / 2 := by
        dsimp [N₀]; rw [dist_comm, dist_midpoint_right, Real.norm_of_nonneg (by norm_num)]; ring
      linarith [dist_triangle p₀ H₀ N₀]
    have hlt : rH < (R - dist O H₀) / 2 := by
      rw [← sub_pos, show (R - dist O H₀) / 2 - rH = (R - dist O H₀) ^ 2 / (4 * R) by
        dsimp [rH]; field_simp [hR.ne']; ring]
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hH₀_lt)) (by positivity)
    nlinarith [dist_nonneg (x := p₀) (y := H₀)]
  let Bad : Set Plane :=
    ponceletExceptionSet E_ins H₀ S_U ∪ Set.range (orthicTriangle ha₀.isOblique).points
  obtain ⟨p, ⟨⟨hpS, hpE⟩, hpBad⟩⟩ := (infinite_exterior_circle_arc_sdiff hρ hp₀S hp₀E Bad
    ((ponceletExceptionSet_finite hE_F hρ hE_CE).union (Set.finite_range _))).nonempty
  obtain ⟨U, hU, hU0⟩ :=
    poncelet_vertex_completion hE_F hρ hE_CE hpS hpE (fun h ↦ hpBad (Or.inl h))
  refine ⟨U, ((isInPonceletFamily_iff S_U E_ins U).mp hU).1.trans hU₀_circ.symm, fun i ↦ ?_, ?_⟩
  · rw [hU₀_ins]
    exact hE_tan _ ((isCircumscribed_iff U E_ins).mp
      ((isInPonceletFamily_iff S_U E_ins U).mp hU).2 i)
  · intro T hob hT hrng
    have hT_circ : (orthicTriangle hob).circumsphere = U.circumsphere := by
      symm
      refine (orthicTriangle hob).circumsphere_unique_dist_eq.2 U.circumsphere ⟨?_, ?_⟩
      · have hsp : affineSpan ℝ (Set.range (orthicTriangle hob).points) = ⊤ :=
          (orthicTriangle hob).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
            (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
        rw [hsp]; trivial
      · rw [hrng, Set.range_subset_iff]; exact U.mem_circumsphere
    have hN_eq : ninePointCenter T = ninePointCenter T₀ := by
      have hc := congr_arg EuclideanGeometry.Sphere.center
        (hT_circ.trans (((isInPonceletFamily_iff S_U E_ins U).mp hU).1.trans hU₀_circ.symm))
      simpa [Affine.Simplex.circumsphere_center, orthic_circumcenter] using hc
    have hH_eq : T.orthocenter = H₀ := by
      rw [ninePointCenter_def, ninePointCenter_def, poncelet_circumcenter_eq hT, hO_eq,
        midpoint_eq_smul_add, midpoint_eq_smul_add] at hN_eq
      apply plane_ext
      · have := congr_arg (fun x : Plane ↦ x 0) hN_eq; simp at this; linarith
      · have := congr_arg (fun x : Plane ↦ x 1) hN_eq; simp at this; linarith
    have hOF : ¬ D.IsFocus O := fun hF ↦ by
      have hd := D.dist_focus_center hF
      rw [show O = D.center from hOD, dist_self] at hd; linarith
    obtain ⟨F, hF⟩ := D.exists_focus
    let m := toC (D.center - O); let f₀ := toC (F - D.center); let h := toC (H₀ - O)
    let Q := orthRootPoly D.beta R m f₀ h
    have hQ0 : Q ≠ 0 := orthRootPoly_ne_zero hF hOF R h
    have hroot : ∀ (T' : Affine.Triangle ℝ Plane), IsInPonceletFamily S D T' →
        T'.orthocenter = H₀ → ∀ i : Fin 3, Q.IsRoot (toC (T'.points i - O)) := by
      intro T' hT' hH' i
      let σ := Equiv.swap (0 : Fin 3) i
      have hT'' := isInPonceletFamily_reindex hT' σ
      have hH'' : Affine.Triangle.orthocenter (T'.reindex σ) = H₀ := by
        rw [← hH']
        have h1 := orthocenter_sub_circumcenter_eq (T'.reindex σ)
        have h2 := orthocenter_sub_circumcenter_eq T'
        rw [poncelet_circumcenter_eq hT''] at h1; rw [poncelet_circumcenter_eq hT'] at h2
        have hsum : Affine.Triangle.orthocenter (T'.reindex σ) - O = T'.orthocenter - O := by
          rw [h1, h2]
          simp only [Affine.Simplex.reindex_points, Function.comp_apply]
          have h21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          fin_cases i <;> simp [σ, h21] <;> abel
        exact sub_left_inj.mp hsum
      obtain ⟨hA, hHc⟩ := poncelet_orthocenter_complex_formula hF hT''
      rw [Polynomial.IsRoot.def, orthRootPoly_eval]
      dsimp only [h]; rw [← hH'']
      have h0 : (T'.reindex σ).points 0 = T'.points i := by simp [σ]
      rw [← h0, hHc]
      field_simp [hA]; ring
    let S₀ : Finset ℂ := {toC (T₀.points 0 - O), toC (T₀.points 1 - O), toC (T₀.points 2 - O)}
    have hinj_toC {x y : Plane} (e : toC (x - O) = toC (y - O)) : x = y :=
      sub_left_inj.mp (toC_inj e)
    have hS₀_card : S₀.card = 3 := by
      have hn01 : toC (T₀.points 0 - O) ≠ toC (T₀.points 1 - O) :=
        fun e ↦ vertices_ne T₀ (by decide) (hinj_toC e)
      have hn02 : toC (T₀.points 0 - O) ≠ toC (T₀.points 2 - O) :=
        fun e ↦ vertices_ne T₀ (by decide) (hinj_toC e)
      have hn12 : toC (T₀.points 1 - O) ≠ toC (T₀.points 2 - O) :=
        fun e ↦ vertices_ne T₀ (by decide) (hinj_toC e)
      simp only [S₀, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        not_or, hn01, hn02, hn12, not_false_eq_true, and_self, Finset.card_singleton]
    have hS₀_sub : S₀ ⊆ Q.roots.toFinset := fun z hz ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact hroot T₀ hT₀ rfl _
    have hQ_eq : Q.roots.toFinset = S₀ := by
      have hdeg : Q.natDegree ≤ 3 := by
        have hlin (a b : ℂ) : (C a + C b * X).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])))
        have hq (a b c : ℂ) : (C a + C b * X ^ 2 + C c * X).natDegree ≤ 2 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]))))
            ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]; omega)))
        dsimp only [Q]; rw [orthRootPoly_def]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add (Polynomial.natDegree_X_sub_C_le _)
            ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hlin _ _) (hlin _ _)))))
          ((Polynomial.natDegree_C_mul_le _ _).trans ((hq _ _ _).trans (by norm_num))))
      have hcard : Q.roots.toFinset.card ≤ S₀.card := by
        rw [hS₀_card]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hdeg)
      exact (Finset.eq_of_subset_of_card_le hS₀_sub hcard).symm
    have hT_sub_T₀ (i : Fin 3) : ∃ j : Fin 3, T.points i = T₀.points j := by
      have hz : toC (T.points i - O) ∈ S₀ := by
        rw [← hQ_eq, Multiset.mem_toFinset, Polynomial.mem_roots hQ0]; exact hroot T hT hH_eq i
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with e | e | e <;>
        [exact ⟨0, hinj_toC e⟩; exact ⟨1, hinj_toC e⟩; exact ⟨2, hinj_toC e⟩]
    let f : Fin 3 → Fin 3 := fun i ↦ Classical.choose (hT_sub_T₀ i)
    have hf_pt (i : Fin 3) : T.points i = T₀.points (f i) := Classical.choose_spec (hT_sub_T₀ i)
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      T.independent.injective ((hf_pt i₁).trans (by rw [h, hf_pt i₂]))
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hσ_pt (i : Fin 3) : T.points i = T₀.points (σ i) := hf_pt i
    obtain ⟨i, hi⟩ : U.points 0 ∈ Set.range (orthicTriangle hob).points := by
      rw [hrng]; exact Set.mem_range_self 0
    obtain ⟨i₁, i₂, hii₁, hii₂, hi₁₂⟩ : ∃ i₁ i₂ : Fin 3, i ≠ i₁ ∧ i ≠ i₂ ∧ i₁ ≠ i₂ := by
      fin_cases i <;> [exact ⟨1, 2, by decide, by decide, by decide⟩;
        exact ⟨2, 0, by decide, by decide, by decide⟩;
        exact ⟨0, 1, by decide, by decide, by decide⟩]
    have hfoot_mem : T₀.altitudeFoot (σ i) ∈ line[ℝ, T.points i₁, T.points i₂] := by
      rw [hσ_pt i₁, hσ_pt i₂]
      have hm := T₀.altitudeFoot_mem_affineSpan_faceOpposite (σ i)
      rwa [faceOpposite_span_eq_line (σ.injective.ne hii₁) (σ.injective.ne hii₂)
        (σ.injective.ne hi₁₂)] at hm
    have hfoot_ortho : ⟪T.points i - T₀.altitudeFoot (σ i), T.points i₁ - T.points i₂⟫ = 0 := by
      rw [hσ_pt i, hσ_pt i₁, hσ_pt i₂]
      have h1 := T₀.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (σ.injective.ne hii₁)
      have h2 := T₀.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (σ.injective.ne hii₂)
      simp only [vsub_eq_sub] at h1 h2
      rw [show T₀.points (σ i₁) - T₀.points (σ i₂) =
        (T₀.points (σ i₁) - T₀.altitudeFoot (σ i)) -
          (T₀.points (σ i₂) - T₀.altitudeFoot (σ i)) by abel,
        inner_sub_right, real_inner_comm _ (T₀.points (σ i) - T₀.altitudeFoot (σ i)), h1,
        real_inner_comm _ (T₀.points (σ i) - T₀.altitudeFoot (σ i)), h2, sub_zero]
    have hfoot_eq := altitudeFoot_eq_of_mem_of_ortho hii₁ hii₂ hi₁₂ hfoot_mem hfoot_ortho
    exact hpBad (Or.inr ⟨σ i, by rw [orthicTriangle_points, ← hfoot_eq,
      ← orthicTriangle_points hob i, hi, ← hU0]⟩)

end OrthicInverse

end Papers.arxiv_2603_28822
