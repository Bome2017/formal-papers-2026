module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.BirkhoffBalls
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hilbert SVM and LP Duality Feasibility

Formalizes Section 3.2 (Opt. (10) `opt:dual`, Remark `rem:intuitive LP`, and Remark `LP-funk`)
and the geometric margin-separation equivalence from Section 3.1 of Acharya, Gezalyan, and Mount,
*Classifiers in High Dimensional Hilbert Metrics* (`arXiv:2601.13410`).

## Main definitions

* `Papers.arxiv_2601_13410.PolytopeDomain.hilbertDistToHyperplane`: Hilbert distance
  `d_Ω^H(K, p) = inf_{x ∈ K ∩ int(Ω)} d_Ω^H(x, p)`.
* `Papers.arxiv_2601_13410.IsStrictlySeparating`, `Papers.arxiv_2601_13410.AchievesMargin`,
  `Papers.arxiv_2601_13410.optMargin`: linear separability, achieved Hilbert margin, and
  optimal margin `γ*`.
* `Papers.arxiv_2601_13410.RepairedDualLPFeasible`: repaired LP feasibility system for
  separating Hilbert balls of radius `r`.
* `Papers.arxiv_2601_13410.RepairedFunkDualLPFeasible`: repaired LP feasibility system for
  separating Funk balls of radius `r` (Remark 3.3).

## Main results

* `Papers.arxiv_2601_13410.achievesMargin_iff_separates_hilbertBalls`: for `r > 0`, a
  hyperplane `K` achieves Hilbert margin `≥ r` iff it linearly separates the Hilbert balls
  `ℬ(r)⁺` and `ℬ(r)⁻`.
* `Papers.arxiv_2601_13410.repairedDualLPFeasible_iff_exists_achievesMargin`: exact equivalence
  of the repaired LP with existence of a separating hyperplane of margin `≥ r`, proved via
  affine Farkas duality (`Matrix.exists_dual_le_of_forall_le`) using `dotProduct_eq_inner`.
* `Papers.arxiv_2601_13410.literal_opt_dual_sign_bug`,
  `Papers.arxiv_2601_13410.literal_opt_dual_norm_bug`: disproofs of the literal negative-class
  sign and `1ᵀ w = 1` normalization in Opt. (10) (`main.tex:390–405`).
* `Papers.arxiv_2601_13410.repairedFunkDualLPFeasible_iff_exists_funkMargin`: Remark 3.3
  (`LP-funk`) for Funk balls.
-/

public section

namespace Papers.arxiv_2601_13410

open Set Real Finset Matrix
open scoped RealInnerProductSpace

variable {d m nPos nNeg : ℕ}

/-! ### Geodesic additivity along chords and distance to a hyperplane -/

namespace PolytopeDomain

/-- Straight-line segments in `int(Ω)` are Hilbert geodesics: for `p, q ∈ int(Ω)` and
`z = (1 - t) • p + t • q` with `t ∈ (0, 1)`, `d_Ω^H(p, z) + d_Ω^H(z, q) = d_Ω^H(p, q)`. -/
theorem hilbertDist_add_of_mem_openSegment (Ω : PolytopeDomain d m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Ω.hilbertDist p ((1 - t) • p + t • q) + Ω.hilbertDist ((1 - t) • p + t • q) q =
      Ω.hilbertDist p q := by
  set z := (1 - t) • p + t • q
  have hz : z ∈ interior Ω.carrier :=
    Ω.convex_interior_carrier hp hq (by linarith) ht0.le (by ring)
  by_cases hpq : p = q
  · subst hpq
    have hzp : z = p := by simp only [z]; rw [← add_smul, sub_add_cancel, one_smul]
    simp [hzp]
  · have hpz : p ≠ z := by
      intro h
      have hdiff : z - p = t • (q - p) := by simp only [z]; module
      rw [← h, sub_self] at hdiff
      rcases smul_eq_zero.mp hdiff.symm with ht | hqp
      · linarith
      · exact hpq (sub_eq_zero.mp hqp).symm
    have hzq : z ≠ q := by
      intro h
      have hdiff : q - z = (1 - t) • (q - p) := by simp only [z]; module
      rw [h, sub_self] at hdiff
      rcases smul_eq_zero.mp hdiff.symm with ht | hqp
      · linarith
      · exact hpq (sub_eq_zero.mp hqp).symm
    have hfunk_add : ∀ {a b : EuclideanSpace ℝ (Fin d)} {s : ℝ},
        a ∈ interior Ω.carrier → b ∈ interior Ω.carrier → a ≠ b → 0 < s → s < 1 →
        Ω.funkDist a ((1 - s) • a + s • b) + Ω.funkDist ((1 - s) • a + s • b) b =
          Ω.funkDist a b := by
      intro a b s ha hb hab hs0 hs1
      set w := (1 - s) • a + s • b
      have hw : w ∈ interior Ω.carrier :=
        Ω.convex_interior_carrier ha hb (by linarith) hs0.le (by ring)
      have haw : a ≠ w := by
        intro h
        have hdiff : w - a = s • (b - a) := by simp only [w]; module
        rw [← h, sub_self] at hdiff
        rcases smul_eq_zero.mp hdiff.symm with h0 | hba
        · linarith
        · exact hab (sub_eq_zero.mp hba).symm
      have hwb : w ≠ b := by
        intro h
        have hdiff : b - w = (1 - s) • (b - a) := by simp only [w]; module
        rw [h, sub_self] at hdiff
        rcases smul_eq_zero.mp hdiff.symm with h0 | hba
        · linarith
        · exact hab (sub_eq_zero.mp hba).symm
      -- All three rays `a → w`, `w → b`, `a → b` share the same boundary exit point `q'`.
      have hta := (Ω.rayExitParam_spec ha hb hab).1
      set T := Ω.rayExitParam a b
      have hset_ab : {u : ℝ | 0 ≤ u ∧ a + u • (b - a) ∈ Ω.carrier} = Set.Icc 0 T := by
        obtain ⟨hT1, _, hle, i₀, hi₀, hTeq⟩ := Ω.rayExitParam_spec ha hb hab
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        refine ⟨fun ⟨hu, hmem⟩ => ⟨hu, ?_⟩, fun ⟨hu, huT⟩ => ⟨hu, ?_⟩⟩
        · rw [show T = sSup {u : ℝ | 0 ≤ u ∧ a + u • (b - a) ∈ Ω.carrier} from
            Ω.rayExitParam_eq_sSup a b]
          exact le_csSup ⟨(Ω.planes i₀).eval a / ((Ω.planes i₀).eval a - (Ω.planes i₀).eval b),
            fun v hv => by
              have h := (Ω.mem_carrier_iff.mp hv.2) i₀
              rw [(Ω.planes i₀).eval_line] at h
              rw [le_div_iff₀ (sub_pos.mpr hi₀)]; linarith⟩ ⟨hu, hmem⟩
        · have hmemT : a + T • (b - a) ∈ Ω.carrier :=
            Ω.rayExitPoint_eq a b ▸ (Ω.rayExitParam_spec ha hb hab).2.1
          have hTpos : 0 < T := by linarith
          have hcomb : a + u • (b - a) = (1 - u / T) • a + (u / T) • (a + T • (b - a)) := by
            have hTne : T ≠ 0 := hTpos.ne'
            rw [smul_add, smul_smul, div_mul_cancel₀ _ hTne]
            module
          rw [hcomb]
          exact Ω.convex_carrier (interior_subset ha) hmemT
            (sub_nonneg.mpr ((div_le_one hTpos).mpr huT)) (div_nonneg hu hTpos.le) (by ring)
      have hT_aw : Ω.rayExitParam a w = T / s := by
        have hset : {u : ℝ | 0 ≤ u ∧ a + u • (w - a) ∈ Ω.carrier} = Set.Icc 0 (T / s) := by
          ext u
          have hline : a + u • (w - a) = a + (u * s) • (b - a) := by
            simp only [w]; rw [show (1 - s) • a + s • b - a = s • (b - a) by module, smul_smul]
          rw [Set.mem_ofPred_eq, hline, Set.mem_Icc]
          have heq := congrArg (fun S : Set ℝ => u * s ∈ S) hset_ab
          simp only [Set.mem_ofPred_eq, Set.mem_Icc] at heq
          constructor
          · rintro ⟨hu, hmem⟩
            have h1 := heq.mp ⟨mul_nonneg hu hs0.le, hmem⟩
            exact ⟨hu, (le_div_iff₀ hs0).mpr h1.2⟩
          · rintro ⟨hu, hle⟩
            have h1 := heq.mpr ⟨mul_nonneg hu hs0.le, (le_div_iff₀ hs0).mp hle⟩
            exact ⟨hu, h1.2⟩
        rw [Ω.rayExitParam_eq_sSup, hset, csSup_Icc (div_nonneg (by linarith) hs0.le)]
      have hT_wb : Ω.rayExitParam w b = (T - s) / (1 - s) := by
        have hset : {u : ℝ | 0 ≤ u ∧ w + u • (b - w) ∈ Ω.carrier} =
            Set.Icc 0 ((T - s) / (1 - s)) := by
          ext u
          have hline : w + u • (b - w) = a + (s + u * (1 - s)) • (b - a) := by
            simp only [w]; module
          rw [Set.mem_ofPred_eq, hline, Set.mem_Icc]
          have heq := congrArg (fun S : Set ℝ => s + u * (1 - s) ∈ S) hset_ab
          simp only [Set.mem_ofPred_eq, Set.mem_Icc] at heq
          constructor
          · rintro ⟨hu, hmem⟩
            have h1 := heq.mp ⟨by nlinarith, hmem⟩
            exact ⟨hu, (le_div_iff₀ (sub_pos.mpr hs1)).mpr (by linarith [h1.2])⟩
          · rintro ⟨hu, hle⟩
            have h1 := (le_div_iff₀ (sub_pos.mpr hs1)).mp hle
            have h2 := heq.mpr ⟨by nlinarith, by linarith⟩
            exact ⟨hu, h2.2⟩
        rw [Ω.rayExitParam_eq_sSup, hset, csSup_Icc (div_nonneg (by linarith) (by linarith))]
      have hq_aw : Ω.rayExitPoint a w = Ω.rayExitPoint a b := by
        rw [Ω.rayExitPoint_eq, Ω.rayExitPoint_eq, hT_aw]
        simp only [w]
        rw [show (1 - s) • a + s • b - a = s • (b - a) by module, smul_smul,
          div_mul_cancel₀ _ hs0.ne']
      have hq_wb : Ω.rayExitPoint w b = Ω.rayExitPoint a b := by
        rw [Ω.rayExitPoint_eq, Ω.rayExitPoint_eq, hT_wb]
        simp only [w]
        have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
        have hbw : b - ((1 - s) • a + s • b) = (1 - s) • (b - a) := by module
        rw [hbw, smul_smul, div_mul_cancel₀ _ h1s]
        module
      rw [Ω.funkDist_of_ne haw, Ω.funkDist_of_ne hwb, Ω.funkDist_of_ne hab, hq_aw, hq_wb]
      have hnorm_ba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
      have hna : 0 < ‖a - Ω.rayExitPoint a b‖ := by
        have hsub : a - Ω.rayExitPoint a b = (-T) • (b - a) := by
          rw [Ω.rayExitPoint_eq]; simp only [T]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
        exact mul_pos (by linarith) hnorm_ba
      have hnw : 0 < ‖w - Ω.rayExitPoint a b‖ := by
        have hsub : w - Ω.rayExitPoint a b = (s - T) • (b - a) := by
          rw [Ω.rayExitPoint_eq]; simp only [T, w]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
        exact mul_pos (by linarith) hnorm_ba
      have hnb : 0 < ‖b - Ω.rayExitPoint a b‖ := by
        have hsub : b - Ω.rayExitPoint a b = (1 - T) • (b - a) := by
          rw [Ω.rayExitPoint_eq]; simp only [T]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
        exact mul_pos (by linarith) hnorm_ba
      rw [← Real.log_mul (div_pos hna hnw).ne' (div_pos hnw hnb).ne']
      congr 1
      field_simp [hnw.ne', hnb.ne']
    have h1 := hfunk_add hp hq hpq ht0 ht1
    have hrev : (1 - (1 - t)) • q + (1 - t) • p = z := by simp only [z]; module
    have h2 := hfunk_add hq hp (Ne.symm hpq) (sub_pos.mpr ht1) (by linarith)
    rw [hrev] at h2
    simp only [PolytopeDomain.hilbertDist_eq, PolytopeDomain.revFunkDist_eq]
    linarith

/-- The Hilbert distance `d_Ω^H(K, p) = inf_{x ∈ K ∩ int(Ω)} d_Ω^H(x, p)` from a point `p` to a
hyperplane `K` (Section 3, line 301). -/
noncomputable def hilbertDistToHyperplane (Ω : PolytopeDomain d m) (K : Hyperplane d)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.image (fun x => Ω.hilbertDist x p) (K.zeroSet ∩ interior Ω.carrier))

/-- The Funk distance `d_Ω^F(p, K) = inf_{x ∈ K ∩ int(Ω)} d_Ω^F(p, x)` from `p` to `K`. -/
noncomputable def funkDistToHyperplane (Ω : PolytopeDomain d m) (K : Hyperplane d)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.image (fun x => Ω.funkDist p x) (K.zeroSet ∩ interior Ω.carrier))

theorem hilbertDistToHyperplane_le (Ω : PolytopeDomain d m) (hm : 0 < m)
    {K : Hyperplane d} {p x : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior Ω.carrier) (hxK : x ∈ K.zeroSet) (hx : x ∈ interior Ω.carrier) :
    Ω.hilbertDistToHyperplane K p ≤ Ω.hilbertDist x p := by
  refine csInf_le ?_ ⟨x, ⟨hxK, hx⟩, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
  exact Ω.hilbertDist_nonneg hm hy hp

theorem le_hilbertDistToHyperplane (Ω : PolytopeDomain d m)
    {K : Hyperplane d} {p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hne : (K.zeroSet ∩ interior Ω.carrier).Nonempty)
    (h : ∀ x ∈ K.zeroSet ∩ interior Ω.carrier, r ≤ Ω.hilbertDist x p) :
    r ≤ Ω.hilbertDistToHyperplane K p :=
  le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem funkDistToHyperplane_le (Ω : PolytopeDomain d m) (hm : 0 < m)
    {K : Hyperplane d} {p x : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior Ω.carrier) (hxK : x ∈ K.zeroSet) (hx : x ∈ interior Ω.carrier) :
    Ω.funkDistToHyperplane K p ≤ Ω.funkDist p x := by
  refine csInf_le ?_ ⟨x, ⟨hxK, hx⟩, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
  exact Ω.funkDist_nonneg hm hp hy

theorem le_funkDistToHyperplane (Ω : PolytopeDomain d m)
    {K : Hyperplane d} {p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hne : (K.zeroSet ∩ interior Ω.carrier).Nonempty)
    (h : ∀ x ∈ K.zeroSet ∩ interior Ω.carrier, r ≤ Ω.funkDist p x) :
    r ≤ Ω.funkDistToHyperplane K p :=
  le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

end PolytopeDomain

/-! ### Hilbert SVM, ball separation, and affine Farkas LP duality -/

/-- A hyperplane `K` strictly separates positive points `pPos` and negative points `pNeg` if
`pPos i ∈ K⁺` for all `i` and `pNeg j ∈ K⁻` for all `j` (Section 3, line 299). -/
@[expose] def IsStrictlySeparating (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) (K : Hyperplane d) : Prop :=
  (∀ i : Fin nPos, pPos i ∈ K.posHalfSpace) ∧ (∀ j : Fin nNeg, pNeg j ∈ K.negHalfSpace)

/-- Linear separability of `pPos` and `pNeg`. -/
@[expose] def IsLinearlySeparable (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ K : Hyperplane d, IsStrictlySeparating pPos pNeg K

/-- A hyperplane `K` achieves Hilbert separation margin `r` for `(pPos, pNeg)` in `Ω`
(Eq. (6) / Opt. (7) of `arXiv:2601.13410`). -/
@[expose] def AchievesMargin (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) (K : Hyperplane d) (r : ℝ) : Prop :=
  IsStrictlySeparating pPos pNeg K ∧
    (∀ i : Fin nPos, r ≤ Ω.hilbertDistToHyperplane K (pPos i)) ∧
    (∀ j : Fin nNeg, r ≤ Ω.hilbertDistToHyperplane K (pNeg j))

/-- A hyperplane `K` achieves Funk separation margin `r` for `(pPos, pNeg)` in `Ω`
(Remark 3.3 `LP-funk`). -/
@[expose] def AchievesFunkMargin (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) (K : Hyperplane d) (r : ℝ) : Prop :=
  IsStrictlySeparating pPos pNeg K ∧
    (∀ i : Fin nPos, r ≤ Ω.funkDistToHyperplane K (pPos i)) ∧
    (∀ j : Fin nNeg, r ≤ Ω.funkDistToHyperplane K (pNeg j))

/-- Optimal Hilbert separation margin `γ*` (Eq. (6) of `arXiv:2601.13410`). -/
@[expose] noncomputable def optMargin (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ K : Hyperplane d, AchievesMargin Ω pPos pNeg K r}

/-- Optimal Funk separation margin. -/
@[expose] noncomputable def optFunkMargin (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ K : Hyperplane d, AchievesFunkMargin Ω pPos pNeg K r}

theorem optFunkMargin_le (Ω : PolytopeDomain d m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)}
    {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hne : {r : ℝ | ∃ K : Hyperplane d, AchievesFunkMargin Ω pPos pNeg K r}.Nonempty)
    (h : ∀ r, (∃ K : Hyperplane d, AchievesFunkMargin Ω pPos pNeg K r) → r ≤ b) :
    optFunkMargin Ω pPos pNeg ≤ b :=
  csSup_le hne fun r hr => h r hr

/-- Any strictly separating hyperplane between two nonempty interior point sets crosses `int(Ω)`
at a convex combination of any `p_+ ∈ P⁺` and `p_- ∈ P⁻`. -/
theorem exists_crossing_on_segment (Ω : PolytopeDomain d m) {K : Hyperplane d}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (hq : q ∈ interior Ω.carrier)
    (hpK : p ∈ K.posHalfSpace) (hqK : q ∈ K.negHalfSpace) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) • p + t • q ∈ K.zeroSet ∩ interior Ω.carrier := by
  have hp_pos : 0 < K.eval p := K.mem_posHalfSpace_iff.mp hpK
  have hq_neg : K.eval q < 0 := K.mem_negHalfSpace_iff.mp hqK
  set t := K.eval p / (K.eval p - K.eval q)
  have hden : 0 < K.eval p - K.eval q := by linarith
  have ht0 : 0 < t := div_pos hp_pos hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨t, ht0, ht1, ?_, Ω.convex_interior_carrier hp hq (by linarith) ht0.le (by ring)⟩
  rw [K.mem_zeroSet_iff]
  rw [K.eval_convexCombo p q (1 - t) t (by ring)]
  simp only [t]
  field_simp [hden.ne']
  ring

/-- Fundamental margin upper bound (Section 3.1, line 327): for any `p_+ ∈ P⁺`, `p_- ∈ P⁻`, and
any separating hyperplane `K` achieving margin `γ`, `2 * γ ≤ d_Ω^H(p_-, p_+)`. -/
theorem two_mul_margin_le_hilbertDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    {K : Hyperplane d} {γ : ℝ} (hγ : AchievesMargin Ω pPos pNeg K γ)
    (i : Fin nPos) (j : Fin nNeg) :
    2 * γ ≤ Ω.hilbertDist (pNeg j) (pPos i) := by
  obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
    exists_crossing_on_segment Ω (hPos i) (hNeg j) (hγ.1.1 i) (hγ.1.2 j)
  set z := (1 - t) • pPos i + t • pNeg j
  have h1 : γ ≤ Ω.hilbertDist z (pPos i) :=
    (hγ.2.1 i).trans (Ω.hilbertDistToHyperplane_le hm (hPos i) hzK hz)
  have h2 : γ ≤ Ω.hilbertDist z (pNeg j) :=
    (hγ.2.2 j).trans (Ω.hilbertDistToHyperplane_le hm (hNeg j) hzK hz)
  have hgeo := Ω.hilbertDist_add_of_mem_openSegment (hPos i) (hNeg j) ht0 ht1
  rw [Ω.hilbertDist_comm (pPos i) z, Ω.hilbertDist_comm (pPos i) (pNeg j)] at hgeo
  linarith

/-- **Section 3.2 (ball-separation equivalence)**: for `r > 0` and nonempty interior point sets
`P⁺, P⁻`, a hyperplane `K` achieves Hilbert margin `≥ r` iff `K` linearly separates the closed
Hilbert balls `ℬ(r)⁺` and `ℬ(r)⁻` (Eqs. (8)–(9) of `arXiv:2601.13410`). -/
theorem achievesMargin_iff_separates_hilbertBalls (Ω : PolytopeDomain d m) (hm : 0 < m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) {K : Hyperplane d} {r : ℝ} (hr : 0 < r) :
    AchievesMargin Ω pPos pNeg K r ↔
      (∀ i : Fin nPos, ∀ x ∈ Ω.hilbertBall (pPos i) r, 0 ≤ K.eval x) ∧
      (∀ j : Fin nNeg, ∀ x ∈ Ω.hilbertBall (pNeg j) r, K.eval x ≤ 0) := by
  constructor
  · rintro ⟨⟨hKpos, hKneg⟩, hdistPos, hdistNeg⟩
    refine ⟨fun i x hxball => ?_, fun j x hxball => ?_⟩
    · obtain ⟨hx, hxdist⟩ := Ω.mem_hilbertBall_iff_dist.mp hxball
      by_contra hlt
      push Not at hlt
      obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
        exists_crossing_on_segment Ω (hPos i) hx (hKpos i) (K.mem_negHalfSpace_iff.mpr hlt)
      have hne : pPos i ≠ x := fun heq => by
        subst heq; linarith [K.mem_posHalfSpace_iff.mp (hKpos i)]
      have hlt_r : Ω.hilbertDist (pPos i) ((1 - t) • pPos i + t • x) < r :=
        (Ω.hilbertDist_lt_of_mem_openSegment hm (hPos i) hx hne ht0 ht1).trans_le hxdist
      have hge_r : r ≤ Ω.hilbertDist ((1 - t) • pPos i + t • x) (pPos i) :=
        (hdistPos i).trans (Ω.hilbertDistToHyperplane_le hm (hPos i) hzK hz)
      rw [Ω.hilbertDist_comm] at hge_r
      linarith
    · obtain ⟨hx, hxdist⟩ := Ω.mem_hilbertBall_iff_dist.mp hxball
      by_contra hgt
      push Not at hgt
      obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
        exists_crossing_on_segment Ω hx (hNeg j) (K.mem_posHalfSpace_iff.mpr hgt) (hKneg j)
      have hne : pNeg j ≠ x := fun heq => by
        subst heq; linarith [K.mem_negHalfSpace_iff.mp (hKneg j)]
      have hrew : (1 - t) • x + t • pNeg j = (1 - (1 - t)) • pNeg j + (1 - t) • x := by module
      have hlt_r : Ω.hilbertDist (pNeg j) ((1 - t) • x + t • pNeg j) < r := by
        rw [hrew]
        exact (Ω.hilbertDist_lt_of_mem_openSegment hm (hNeg j) hx hne
          (sub_pos.mpr ht1) (by linarith)).trans_le hxdist
      have hge_r : r ≤ Ω.hilbertDist ((1 - t) • x + t • pNeg j) (pNeg j) :=
        (hdistNeg j).trans (Ω.hilbertDistToHyperplane_le hm (hNeg j) hzK hz)
      rw [Ω.hilbertDist_comm] at hge_r
      linarith
  · rintro ⟨hsepPos, hsepNeg⟩
    -- Any interior point `p` has an open Euclidean ball inside `B_Ω^H(p, r)` when `r > 0`.
    have exists_open_nhd : ∀ p ∈ interior Ω.carrier, ∀ x ∈ interior Ω.carrier,
        Ω.hilbertDist p x < r → ∃ δ > 0, ∀ y, dist y x < δ → y ∈ Ω.hilbertBall p r := by
      intro p hp x hx hlt
      have hcont := (Ω.continuousOn_hilbertDist hm hp).continuousAt
        (isOpen_interior.mem_nhds hx)
      have hnhds : {y | Ω.hilbertDist p y < r} ∈ nhds x :=
        hcont.preimage_mem_nhds (Iio_mem_nhds hlt)
      have hboth : (interior Ω.carrier ∩ {y | Ω.hilbertDist p y < r}) ∈ nhds x :=
        Filter.inter_mem (isOpen_interior.mem_nhds hx) hnhds
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hboth
      exact ⟨δ, hδ, fun y hy => Ω.mem_hilbertBall_iff_dist.mpr ⟨(hsub hy).1, (hsub hy).2.le⟩⟩
    have hKpos : ∀ i : Fin nPos, pPos i ∈ K.posHalfSpace := by
      intro i
      obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pPos i) (hPos i) (pPos i) (hPos i) (by simp [hr])
      set w := K.normal
      have hw : 0 < ‖w‖ := K.norm_normal_pos
      set y := pPos i + (-(δ / (2 * ‖w‖))) • w
      have hy : y ∈ Ω.hilbertBall (pPos i) r := by
        refine hball y ?_
        rw [dist_eq_norm, show y - pPos i = (-(δ / (2 * ‖w‖))) • w by simp [y], norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ (by positivity))]
        have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
        linarith
      have hy_ge := hsepPos i y hy
      rw [K.eval_add_smul] at hy_ge
      have hinner : ⟪K.normal, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [hinner] at hy_ge
      have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
      rw [K.mem_posHalfSpace_iff]
      linarith
    have hKneg : ∀ j : Fin nNeg, pNeg j ∈ K.negHalfSpace := by
      intro j
      obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pNeg j) (hNeg j) (pNeg j) (hNeg j) (by simp [hr])
      set w := K.normal
      have hw : 0 < ‖w‖ := K.norm_normal_pos
      set y := pNeg j + (δ / (2 * ‖w‖)) • w
      have hy : y ∈ Ω.hilbertBall (pNeg j) r := by
        refine hball y ?_
        rw [dist_eq_norm, show y - pNeg j = (δ / (2 * ‖w‖)) • w by simp [y], norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hδ (by positivity))]
        have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
        linarith
      have hy_le := hsepNeg j y hy
      rw [K.eval_add_smul] at hy_le
      have hinner : ⟪K.normal, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [hinner] at hy_le
      have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
      rw [K.mem_negHalfSpace_iff]
      linarith
    obtain ⟨t₀, _, _, hz₀⟩ := exists_crossing_on_segment Ω
      (hPos ⟨0, hnPos⟩) (hNeg ⟨0, hnNeg⟩) (hKpos ⟨0, hnPos⟩) (hKneg ⟨0, hnNeg⟩)
    have hne : (K.zeroSet ∩ interior Ω.carrier).Nonempty := ⟨_, hz₀⟩
    refine ⟨⟨hKpos, hKneg⟩, fun i => Ω.le_hilbertDistToHyperplane hne ?_,
      fun j => Ω.le_hilbertDistToHyperplane hne ?_⟩
    · rintro x ⟨hxK, hx⟩
      by_contra hlt
      push Not at hlt
      rw [Ω.hilbertDist_comm] at hlt
      obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pPos i) (hPos i) x hx hlt
      set w := K.normal
      have hw : 0 < ‖w‖ := K.norm_normal_pos
      set y := x + (-(δ / (2 * ‖w‖))) • w
      have hy : y ∈ Ω.hilbertBall (pPos i) r := by
        refine hball y ?_
        rw [dist_eq_norm, show y - x = (-(δ / (2 * ‖w‖))) • w by simp [y], norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ (by positivity))]
        have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
        linarith
      have hy_ge := hsepPos i y hy
      rw [K.eval_add_smul, K.mem_zeroSet_iff.mp hxK, zero_add] at hy_ge
      have hinner : ⟪K.normal, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [hinner] at hy_ge
      have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
      linarith
    · rintro x ⟨hxK, hx⟩
      by_contra hlt
      push Not at hlt
      rw [Ω.hilbertDist_comm] at hlt
      obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pNeg j) (hNeg j) x hx hlt
      set w := K.normal
      have hw : 0 < ‖w‖ := K.norm_normal_pos
      set y := x + (δ / (2 * ‖w‖)) • w
      have hy : y ∈ Ω.hilbertBall (pNeg j) r := by
        refine hball y ?_
        rw [dist_eq_norm, show y - x = (δ / (2 * ‖w‖)) • w by simp [y], norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hδ (by positivity))]
        have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
        linarith
      have hy_le := hsepNeg j y hy
      rw [K.eval_add_smul, K.mem_zeroSet_iff.mp hxK, zero_add] at hy_le
      have hinner : ⟪K.normal, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [hinner] at hy_le
      have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
      linarith

/-- Off-diagonal index type `{(j, k) ∈ Fin m × Fin m | j ≠ k}` of size `m(m - 1)` indexing the
bounding half-spaces `S_{j,k}^H` of a Hilbert ball (Lemma 2.3 `lem:hball`). -/
abbrev OffDiag (m : ℕ) := {jk : Fin m × Fin m // jk.1 ≠ jk.2}

/-- Matrix `A(r, p)` of size `m(m - 1) × d` whose rows are the normals `w^*_{j,k}` of the Hilbert
ball `B_Ω^H(p, r)` (Section 3.2, line 354). -/
@[expose] noncomputable def hilbertBallMatrix (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Matrix (OffDiag m) (Fin d) ℝ :=
  Matrix.of fun jk t => Ω.hilbertBallNormal p r jk.1.1 jk.1.2 t

theorem hilbertBallMatrix_apply (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (jk : OffDiag m) (t : Fin d) :
    hilbertBallMatrix Ω p r jk t = Ω.hilbertBallNormal p r jk.1.1 jk.1.2 t := rfl

/-- Offset vector `b(r, p)` of size `m(m - 1)` whose entries are `c^*_{j,k}` of the Hilbert ball
`B_Ω^H(p, r)` (Section 3.2, line 354). -/
@[expose] noncomputable def hilbertBallVec (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : OffDiag m → ℝ :=
  fun jk => Ω.hilbertBallOffset p r jk.1.1 jk.1.2

/-- Coordinate dot product equals Euclidean inner product on `EuclideanSpace ℝ (Fin d)`. -/
theorem dotProduct_eq_inner (u v : EuclideanSpace ℝ (Fin d)) :
    (u.ofLp ⬝ᵥ v.ofLp) = ⟪u, v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem hilbertBallMatrix_mulVec_add_eq (Ω : PolytopeDomain d m)
    (p x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (jk : OffDiag m) :
    (hilbertBallMatrix Ω p r *ᵥ x.ofLp + hilbertBallVec Ω p r) jk =
      Ω.hilbertBallEval p r jk.1.1 jk.1.2 x := by
  rw [PolytopeDomain.hilbertBallEval_eq_inner]
  simp only [Pi.add_apply, mulVec, hilbertBallMatrix, hilbertBallVec, of_apply]
  congr 1
  exact dotProduct_eq_inner (Ω.hilbertBallNormal p r jk.1.1 jk.1.2) x

/-- Matrix inequality form of Lemma 2.3 (Section 3.2, line 356):
`x ∈ B_Ω^H(p, r) ↔ A(r, p) x + b(r, p) ≥ 0`. -/
theorem mem_hilbertBall_iff_mulVec_nonneg (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {p x : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Ω.hilbertBall p r ↔
      0 ≤ hilbertBallMatrix Ω p r *ᵥ x.ofLp + hilbertBallVec Ω p r := by
  rw [Ω.mem_hilbertBall_iff hm hp hr]
  constructor
  · intro h jk
    rw [Pi.zero_apply, hilbertBallMatrix_mulVec_add_eq]
    exact h jk.1.1 jk.1.2 jk.2
  · intro h j k hjk
    have h1 := h ⟨(j, k), hjk⟩
    rwa [Pi.zero_apply, hilbertBallMatrix_mulVec_add_eq] at h1

/-- **Repaired LP feasibility (Opt. (10), `opt:dual`)**: replaces the erroneous negative-class
constraint (`Aᵀ y = w, bᵀ y ≥ c`) by `Aᵀ y = -w, bᵀ y ≤ -c` and replaces `1ᵀ w = 1` by the
exact nondegeneracy normalization `w ⬝ᵥ (pPos i₀ - pNeg j₀) = 1`. -/
@[expose] def RepairedDualLPFeasible (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin nPos) (j₀ : Fin nNeg) (r : ℝ) : Prop :=
  ∃ (w : Fin d → ℝ) (c : ℝ)
    (yPos : Fin nPos → OffDiag m → ℝ) (yNeg : Fin nNeg → OffDiag m → ℝ),
    w ⬝ᵥ ((pPos i₀).ofLp - (pNeg j₀).ofLp) = 1 ∧
    (∀ i : Fin nPos, 0 ≤ yPos i ∧
      yPos i ᵥ* hilbertBallMatrix Ω (pPos i) r = w ∧
      hilbertBallVec Ω (pPos i) r ⬝ᵥ yPos i ≤ c) ∧
    (∀ j : Fin nNeg, 0 ≤ yNeg j ∧
      yNeg j ᵥ* hilbertBallMatrix Ω (pNeg j) r = -w ∧
      hilbertBallVec Ω (pNeg j) r ⬝ᵥ yNeg j ≤ -c)

/-- **LP-feasibility duality theorem (Section 3.2, repaired Opt. (10))**: for `r > 0` and
nonempty interior point sets `P⁺, P⁻`, `RepairedDualLPFeasible` holds iff there exists a
hyperplane `K` achieving Hilbert separation margin at least `r`. -/
theorem repairedDualLPFeasible_iff_exists_achievesMargin (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (i₀ : Fin nPos) (j₀ : Fin nNeg) {r : ℝ} (hr : 0 < r) :
    RepairedDualLPFeasible Ω pPos pNeg i₀ j₀ r ↔
      ∃ K : Hyperplane d, AchievesMargin Ω pPos pNeg K r := by
  have hm0 : 0 < m := by omega
  have hnPos : 0 < nPos := Fin.pos i₀
  have hnNeg : 0 < nNeg := Fin.pos j₀
  have hdual_pos (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ interior Ω.carrier)
      (w : Fin d → ℝ) (c : ℝ) :
      (∀ x ∈ Ω.hilbertBall p r, 0 ≤ w ⬝ᵥ x.ofLp + c) ↔
        ∃ y : OffDiag m → ℝ, 0 ≤ y ∧
          y ᵥ* hilbertBallMatrix Ω p r = w ∧ hilbertBallVec Ω p r ⬝ᵥ y ≤ c := by
    set A := hilbertBallMatrix Ω p r
    set b := hilbertBallVec Ω p r
    have hP : ∃ x : Fin d → ℝ, (-A) *ᵥ x ≤ b := by
      refine ⟨p.ofLp, fun jk => ?_⟩
      have hmem : p ∈ Ω.hilbertBall p r := Ω.mem_hilbertBall_iff_dist.mpr ⟨hp, by simp [hr.le]⟩
      have hge := (mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr.le).mp hmem jk
      simp only [Pi.zero_apply, Pi.add_apply, neg_mulVec, Pi.neg_apply] at hge ⊢
      linarith
    constructor
    · intro h
      have hle : ∀ x : Fin d → ℝ, (-A) *ᵥ x ≤ b → (-w) ⬝ᵥ x ≤ c := by
        intro x hx
        have hx' : (WithLp.toLp 2 x) ∈ Ω.hilbertBall p r := by
          rw [mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr.le]
          intro jk
          have h1 := hx jk
          simp only [neg_mulVec, Pi.neg_apply] at h1
          simp only [Pi.zero_apply, Pi.add_apply]
          linarith
        have h2 := h (WithLp.toLp 2 x) hx'
        simp only [neg_dotProduct]
        linarith
      obtain ⟨y, hy, hyA, hyb⟩ := Matrix.exists_dual_le_of_forall_le (-A) b (-w) c hP hle
      refine ⟨y, hy, ?_, by rwa [dotProduct_comm]⟩
      rw [vecMul_neg, neg_inj] at hyA
      exact hyA
    · rintro ⟨y, hy, hyA, hyb⟩ x hx
      have hge := (mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr.le).mp hx
      have hnn : 0 ≤ y ⬝ᵥ (A *ᵥ x.ofLp + b) :=
        Finset.sum_nonneg fun jk _ => mul_nonneg (hy jk) (hge jk)
      rw [dotProduct_add, dotProduct_mulVec, hyA, dotProduct_comm y b] at hnn
      linarith
  constructor
  · rintro ⟨w, c, yPos, yNeg, hnorm, hP, hN⟩
    have hw_ne : WithLp.toLp 2 w ≠ 0 := by
      intro hz
      have hw0 : w = 0 := by
        funext t
        exact congrArg (fun u : EuclideanSpace ℝ (Fin d) => u t) hz
      rw [hw0, zero_dotProduct] at hnorm
      linarith
    let K : Hyperplane d := ⟨WithLp.toLp 2 w, c, hw_ne⟩
    refine ⟨K, (achievesMargin_iff_separates_hilbertBalls Ω hm0 hPos hNeg hnPos hnNeg hr).mpr
      ⟨fun i x hx => ?_, fun j x hx => ?_⟩⟩
    · have h1 := (hdual_pos (pPos i) (hPos i) w c).mpr (⟨yPos i, hP i⟩) x hx
      simpa only [K, Hyperplane.eval_eq, ← dotProduct_eq_inner] using h1
    · have h1 := (hdual_pos (pNeg j) (hNeg j) (-w) (-c)).mpr (⟨yNeg j, hN j⟩) x hx
      simp only [neg_dotProduct] at h1
      have h2 : K.eval x = w ⬝ᵥ x.ofLp + c := by
        simp only [K, Hyperplane.eval_eq, ← dotProduct_eq_inner]
      linarith
  · rintro ⟨K, hK⟩
    have hsep := (achievesMargin_iff_separates_hilbertBalls Ω hm0 hPos hNeg hnPos hnNeg hr).mp hK
    have hgap_pos : 0 < K.eval (pPos i₀) - K.eval (pNeg j₀) :=
      sub_pos.mpr ((K.mem_negHalfSpace_iff.mp (hK.1.2 j₀)).trans
        (K.mem_posHalfSpace_iff.mp (hK.1.1 i₀)))
    set s : ℝ := K.eval (pPos i₀) - K.eval (pNeg j₀)
    have hs : 0 < s := hgap_pos
    set w : Fin d → ℝ := (s⁻¹) • K.normal.ofLp
    set c : ℝ := s⁻¹ * K.offset
    have hnorm : w ⬝ᵥ ((pPos i₀).ofLp - (pNeg j₀).ofLp) = 1 := by
      rw [show w = s⁻¹ • K.normal.ofLp from rfl, smul_dotProduct, smul_eq_mul,
        dotProduct_sub, dotProduct_eq_inner, dotProduct_eq_inner]
      have hdiff : ⟪K.normal, pPos i₀⟫ - ⟪K.normal, pNeg j₀⟫ = s := by
        simp only [s, Hyperplane.eval_eq]; ring
      rw [hdiff, inv_mul_cancel₀ hs.ne']
    have hP : ∀ i : Fin nPos, ∃ y : OffDiag m → ℝ, 0 ≤ y ∧
        y ᵥ* hilbertBallMatrix Ω (pPos i) r = w ∧
        hilbertBallVec Ω (pPos i) r ⬝ᵥ y ≤ c := by
      intro i
      refine (hdual_pos (pPos i) (hPos i) w c).mp fun x hx => ?_
      have h1 := hsep.1 i x hx
      have h2 : w ⬝ᵥ x.ofLp + c = s⁻¹ * K.eval x := by
        simp only [w, c, smul_dotProduct, smul_eq_mul, dotProduct_eq_inner, Hyperplane.eval_eq]
        ring
      rw [h2]
      exact mul_nonneg (inv_nonneg.mpr hs.le) h1
    have hN : ∀ j : Fin nNeg, ∃ y : OffDiag m → ℝ, 0 ≤ y ∧
        y ᵥ* hilbertBallMatrix Ω (pNeg j) r = -w ∧
        hilbertBallVec Ω (pNeg j) r ⬝ᵥ y ≤ -c := by
      intro j
      refine (hdual_pos (pNeg j) (hNeg j) (-w) (-c)).mp fun x hx => ?_
      have h1 := hsep.2 j x hx
      have h2 : (-w) ⬝ᵥ x.ofLp + (-c) = -(s⁻¹ * K.eval x) := by
        simp only [w, c, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_eq_inner,
          Hyperplane.eval_eq]
        ring
      rw [h2, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) h1
    choose yPos hyPos using hP
    choose yNeg hyNeg using hN
    exact ⟨w, c, yPos, yNeg, hnorm, hyPos, hyNeg⟩

/-! ### Remark 3.2 (`rem:intuitive LP`): Supporting parallel hyperplanes -/

/-- **Remark 3.2 (`rem:intuitive LP`)**: each feasible dual vector `y(i)` in
`RepairedDualLPFeasible` defines a parallel supporting hyperplane `K_{B_i}` (a conical
combination of the ball's bounding hyperplanes) lying on the appropriate side of `K`. -/
theorem supporting_hyperplane_of_dual_pos (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ} (hr : 0 ≤ r)
    {w : Fin d → ℝ} {c : ℝ} {y : OffDiag m → ℝ}
    (hy : 0 ≤ y) (hyA : y ᵥ* hilbertBallMatrix Ω p r = w)
    (hyb : hilbertBallVec Ω p r ⬝ᵥ y ≤ c) :
    let cB := hilbertBallVec Ω p r ⬝ᵥ y
    cB ≤ c ∧ ∀ x ∈ Ω.hilbertBall p r, 0 ≤ w ⬝ᵥ x.ofLp + cB := by
  refine ⟨hyb, fun x hx => ?_⟩
  have hge := (mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr).mp hx
  have hnn : 0 ≤ y ⬝ᵥ (hilbertBallMatrix Ω p r *ᵥ x.ofLp + hilbertBallVec Ω p r) :=
    Finset.sum_nonneg fun jk _ => mul_nonneg (hy jk) (hge jk)
  rwa [dotProduct_add, dotProduct_mulVec, hyA, dotProduct_comm y] at hnn

/-! ### Disproofs of literal Opt. (10) (`main.tex:390–405`) -/

/-- Literal Opt. (10) from `main.tex:398–405`: uses `Aᵀ y(i) = w`, `y(i) ≥ 0`, `bᵀ y(i) ≥ c`
for `i ∈ I⁻`, and `1ᵀ w = 1`. -/
def LiteralOptDualFeasible (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  ∃ (w : Fin d → ℝ) (c : ℝ)
    (yPos : Fin nPos → OffDiag m → ℝ) (yNeg : Fin nNeg → OffDiag m → ℝ),
    (∑ t : Fin d, w t) = 1 ∧
    (∀ i : Fin nPos, 0 ≤ yPos i ∧
      yPos i ᵥ* hilbertBallMatrix Ω (pPos i) r = w ∧
      hilbertBallVec Ω (pPos i) r ⬝ᵥ yPos i ≤ c) ∧
    (∀ j : Fin nNeg, 0 ≤ yNeg j ∧
      yNeg j ᵥ* hilbertBallMatrix Ω (pNeg j) r = w ∧
      c ≤ hilbertBallVec Ω (pNeg j) r ⬝ᵥ yNeg j)

/-- Helper: unit interval `[0, 1]` as a `PolytopeDomain 1 2`. -/
private noncomputable def unitIntervalDomain : PolytopeDomain 1 2 :=
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
    simp [e₀] at h0
  let L₀ : Hyperplane 1 := ⟨e₀, 0, he₀⟩
  let L₁ : Hyperplane 1 := ⟨-e₀, 1, neg_ne_zero.mpr he₀⟩
  let planes : Fin 2 → Hyperplane 1 := ![L₀, L₁]
  have hp : ((1 / 2 : ℝ) • e₀) ∈ ⋂ i : Fin 2, (planes i).posHalfSpace := by
    simp only [mem_iInter, Hyperplane.mem_posHalfSpace_iff, Fin.forall_fin_two,
      planes, Matrix.cons_val_zero, Matrix.cons_val_one, L₀, L₁, Hyperplane.eval_eq,
      inner_neg_left, inner_smul_right, e₀, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
    norm_num
  have hbdd : Bornology.IsBounded (closure (⋂ i : Fin 2, (planes i).posHalfSpace)) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    simp only [mem_iInter, Hyperplane.mem_posHalfSpace_iff, Fin.forall_fin_two,
      planes, Matrix.cons_val_zero, Matrix.cons_val_one, L₀, L₁, Hyperplane.eval_eq,
      inner_neg_left, e₀, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
      add_zero] at hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_le]
    rcases hx with ⟨hx0, hx1⟩
    constructor <;> linarith
  ⟨planes, ⟨(1 / 2 : ℝ) • e₀, hp⟩, hbdd⟩

/-- **Source note disproof #1 for Opt. (10) (`main.tex:390–405`)**: because the negative-class
dual constraint in `main.tex` omits the sign flip (`Aᵀ y = w, y ≥ 0, bᵀ y ≥ c` instead of
`Aᵀ y = -w, y ≥ 0, bᵀ y ≤ -c`), literal Opt. (10) is feasible even when `P⁺ = P⁻ = {1/2}`
(identical inseparable points and identical Hilbert balls of radius `r = (1 / 2) log 3 > 0`). -/
theorem literal_opt_dual_sign_bug :
    ∃ (Ω : PolytopeDomain 1 2) (pPos pNeg : Fin 1 → EuclideanSpace ℝ (Fin 1)) (r : ℝ),
      0 < r ∧
      (∀ i, pPos i ∈ interior Ω.carrier) ∧
      (∀ j, pNeg j ∈ interior Ω.carrier) ∧
      LiteralOptDualFeasible Ω pPos pNeg r ∧
      ¬ IsLinearlySeparable pPos pNeg := by
  let Ω := unitIntervalDomain
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  let r : ℝ := (1 / 2 : ℝ) * Real.log 3
  have hr : 0 < r := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hp_int : p ∈ interior Ω.carrier := by
    rw [Ω.mem_interior_carrier_iff]
    simp only [Fin.forall_fin_two, Ω, unitIntervalDomain, Matrix.cons_val_zero, Matrix.cons_val_one,
      Hyperplane.eval_eq, inner_neg_left, inner_smul_right, p, e₀,
      EuclideanSpace.inner_single_left, he₀_0]
    norm_num
  have hexp : Real.exp (2 * r) = 3 := by
    simp only [r]
    rw [show 2 * (1 / 2 * Real.log 3) = Real.log 3 by ring, Real.exp_log (by norm_num)]
  have heval0 : (Ω.planes 0).eval p = 1 / 2 := by
    simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, p, e₀, inner_smul_right]
  have heval1 : (Ω.planes 1).eval p = 1 / 2 := by
    simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, p, e₀, inner_neg_left, inner_smul_right]
    norm_num
  -- Evaluate `A` and `b` on the two off-diagonal indices `(0, 1)` and `(1, 0)`.
  let idx01 : OffDiag 2 := ⟨(0, 1), by decide⟩
  let idx10 : OffDiag 2 := ⟨(1, 0), by decide⟩
  have hA01 : hilbertBallMatrix Ω p r idx01 0 = 2 := by
    simp only [hilbertBallMatrix, of_apply, PolytopeDomain.hilbertBallNormal_eq, idx01, hexp,
      heval0, heval1]
    simp [Ω, unitIntervalDomain]
    norm_num
  have hA10 : hilbertBallMatrix Ω p r idx10 0 = -2 := by
    simp only [hilbertBallMatrix, of_apply, PolytopeDomain.hilbertBallNormal_eq, idx10, hexp,
      heval0, heval1]
    simp [Ω, unitIntervalDomain]
    norm_num
  have hb01 : hilbertBallVec Ω p r idx01 = -1 / 2 := by
    simp only [hilbertBallVec, PolytopeDomain.hilbertBallOffset_eq, idx01, hexp,
      heval0, heval1]
    simp [Ω, unitIntervalDomain]
    norm_num
  have hb10 : hilbertBallVec Ω p r idx10 = 3 / 2 := by
    simp only [hilbertBallVec, PolytopeDomain.hilbertBallOffset_eq, idx10, hexp,
      heval0, heval1]
    simp [Ω, unitIntervalDomain]
    norm_num
  have hsum_off (f : OffDiag 2 → ℝ) : ∑ jk : OffDiag 2, f jk = f idx01 + f idx10 := by
    have huniv : (Finset.univ : Finset (OffDiag 2)) = {idx01, idx10} := by
      ext ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp [idx01, idx10]
      · simp [idx01, idx10]
      · exact absurd rfl hab
    rw [huniv, Finset.sum_pair (by decide)]
  refine ⟨Ω, fun _ => p, fun _ => p, r, hr, fun _ => hp_int, fun _ => hp_int, ?_, ?_⟩
  · -- Witness `w = 1`, `c = 0`, `yPos = (1/2, 0)`, `yNeg = (3/2, 1)`.
    let yP : OffDiag 2 → ℝ := fun jk => if jk = idx01 then 1 / 2 else 0
    let yN : OffDiag 2 → ℝ := fun jk => if jk = idx01 then 3 / 2 else 1
    refine ⟨fun _ => 1, 0, fun _ => yP, fun _ => yN, by simp, fun _ => ⟨?_, ?_, ?_⟩,
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · intro jk; dsimp only [yP]; split_ifs <;> norm_num
    · funext t; fin_cases t
      change (∑ jk : OffDiag 2, yP jk * hilbertBallMatrix Ω p r jk 0) = 1
      rw [hsum_off]
      simp only [yP, ↓reduceIte, show idx10 ≠ idx01 by decide, hA01, hA10]
      norm_num
    · simp only [dotProduct, hsum_off, yP, ↓reduceIte,
        show idx10 ≠ idx01 by decide, hb01, hb10]
      norm_num
    · intro jk; dsimp only [yN]; split_ifs <;> norm_num
    · funext t; fin_cases t
      change (∑ jk : OffDiag 2, yN jk * hilbertBallMatrix Ω p r jk 0) = 1
      rw [hsum_off]
      simp only [yN, ↓reduceIte, show idx10 ≠ idx01 by decide, hA01, hA10]
      norm_num
    · simp only [dotProduct, hsum_off, yN, ↓reduceIte,
        show idx10 ≠ idx01 by decide, hb01, hb10]
      norm_num
  · rintro ⟨K, hpos, hneg⟩
    have h1 : 0 < K.eval p := K.mem_posHalfSpace_iff.mp (hpos 0)
    have h2 : K.eval p < 0 := K.mem_negHalfSpace_iff.mp (hneg 0)
    linarith

/-- **Source note disproof #2 for Opt. (10) (`main.tex:404`)**: even with the negative-class sign
corrected, adding the normalization constraint `1ᵀ w = 1` renders the LP infeasible on linearly
separable instances where every separating normal satisfies `1ᵀ w < 0` (witnessed on `[0, 1]`
with `P⁺ = {1/4}`, `P⁻ = {3/4}`). -/
theorem literal_opt_dual_norm_bug :
    ∃ (Ω : PolytopeDomain 1 2) (pPos pNeg : Fin 1 → EuclideanSpace ℝ (Fin 1)) (r : ℝ),
      0 < r ∧
      (∀ i, pPos i ∈ interior Ω.carrier) ∧
      (∀ j, pNeg j ∈ interior Ω.carrier) ∧
      (∃ K : Hyperplane 1, AchievesMargin Ω pPos pNeg K r) ∧
      ¬ ∃ (w : Fin 1 → ℝ) (c : ℝ)
          (yPos : Fin 1 → OffDiag 2 → ℝ) (yNeg : Fin 1 → OffDiag 2 → ℝ),
        (∑ t : Fin 1, w t) = 1 ∧
        (∀ i : Fin 1, 0 ≤ yPos i ∧
          yPos i ᵥ* hilbertBallMatrix Ω (pPos i) r = w ∧
          hilbertBallVec Ω (pPos i) r ⬝ᵥ yPos i ≤ c) ∧
        (∀ j : Fin 1, 0 ≤ yNeg j ∧
          yNeg j ᵥ* hilbertBallMatrix Ω (pNeg j) r = -w ∧
          hilbertBallVec Ω (pNeg j) r ⬝ᵥ yNeg j ≤ -c) := by
  let Ω := unitIntervalDomain
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let pP : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • e₀
  let pN : EuclideanSpace ℝ (Fin 1) := (3 / 4 : ℝ) • e₀
  let r : ℝ := (1 / 2 : ℝ) * Real.log 2
  have hr : 0 < r := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hpP : pP ∈ interior Ω.carrier := by
    rw [Ω.mem_interior_carrier_iff]
    simp only [Fin.forall_fin_two, Ω, unitIntervalDomain, Matrix.cons_val_zero, Matrix.cons_val_one,
      Hyperplane.eval_eq, inner_neg_left, inner_smul_right, pP, e₀,
      EuclideanSpace.inner_single_left, he₀_0]
    norm_num
  have hpN : pN ∈ interior Ω.carrier := by
    rw [Ω.mem_interior_carrier_iff]
    simp only [Fin.forall_fin_two, Ω, unitIntervalDomain, Matrix.cons_val_zero, Matrix.cons_val_one,
      Hyperplane.eval_eq, inner_neg_left, inner_smul_right, pN, e₀,
      EuclideanSpace.inner_single_left, he₀_0]
    norm_num
  refine ⟨Ω, fun _ => pP, fun _ => pN, r, hr, fun _ => hpP, fun _ => hpN, ?_, ?_⟩
  · -- The hyperplane `K : -x + 1/2 = 0` separates `B^H(1/4, r) = [1/7, 2/5]` and `[3/5, 6/7]`.
    have he₀ : e₀ ≠ 0 := by
      intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h; simp [e₀] at h0
    let K : Hyperplane 1 := ⟨-e₀, 1 / 2, neg_ne_zero.mpr he₀⟩
    refine ⟨K, (achievesMargin_iff_separates_hilbertBalls Ω (by norm_num)
      (fun _ => hpP) (fun _ => hpN) Nat.one_pos Nat.one_pos hr).mpr ⟨?_, ?_⟩⟩
    · intro _ x hx
      have hge := (Ω.mem_hilbertBall_iff (by norm_num) hpP hr.le).mp hx 1 0 (by decide)
      rw [PolytopeDomain.hilbertBallEval_eq] at hge
      have hexp : Real.exp (2 * r) = 2 := by
        simp only [r]
        rw [show 2 * (1 / 2 * Real.log 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
      have h0p : (Ω.planes 0).eval pP = 1 / 4 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, pP, e₀, inner_smul_right]
      have h1p : (Ω.planes 1).eval pP = 3 / 4 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, pP, e₀, inner_neg_left, inner_smul_right]
        norm_num
      have h0x : (Ω.planes 0).eval x = x 0 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, EuclideanSpace.inner_single_left]
      have h1x : (Ω.planes 1).eval x = 1 - x 0 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, inner_neg_left,
          EuclideanSpace.inner_single_left]
        ring
      rw [hexp, h0p, h1p, h0x, h1x] at hge
      have hKx : K.eval x = 1 / 2 - x 0 := by
        simp [K, Hyperplane.eval_eq, e₀, inner_neg_left, EuclideanSpace.inner_single_left]; ring
      linarith
    · intro _ x hx
      have hge := (Ω.mem_hilbertBall_iff (by norm_num) hpN hr.le).mp hx 0 1 (by decide)
      rw [PolytopeDomain.hilbertBallEval_eq] at hge
      have hexp : Real.exp (2 * r) = 2 := by
        simp only [r]
        rw [show 2 * (1 / 2 * Real.log 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
      have h0p : (Ω.planes 0).eval pN = 3 / 4 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, pN, e₀, inner_smul_right]
      have h1p : (Ω.planes 1).eval pN = 1 / 4 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, pN, e₀, inner_neg_left, inner_smul_right]
        norm_num
      have h0x : (Ω.planes 0).eval x = x 0 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, EuclideanSpace.inner_single_left]
      have h1x : (Ω.planes 1).eval x = 1 - x 0 := by
        simp [Ω, unitIntervalDomain, Hyperplane.eval_eq, inner_neg_left,
          EuclideanSpace.inner_single_left]
        ring
      rw [hexp, h0p, h1p, h0x, h1x] at hge
      have hKx : K.eval x = 1 / 2 - x 0 := by
        simp [K, Hyperplane.eval_eq, e₀, inner_neg_left, EuclideanSpace.inner_single_left]; ring
      linarith
  · rintro ⟨w, c, yPos, yNeg, hsum, hP, hN⟩
    have hw0 : w 0 = 1 := by simpa using hsum
    have h1 := (hP 0)
    have h2 := (hN 0)
    -- Evaluating the dual certificate at `pP` and `pN` forces `w 0 * (1/4) + c ≥ 0` and
    -- `w 0 * (3/4) + c ≤ 0`.
    have hpP_ball : pP ∈ Ω.hilbertBall pP r :=
      Ω.mem_hilbertBall_iff_dist.mpr ⟨hpP, by simp [hr.le]⟩
    have hpN_ball : pN ∈ Ω.hilbertBall pN r :=
      Ω.mem_hilbertBall_iff_dist.mpr ⟨hpN, by simp [hr.le]⟩
    have hgeP : 0 ≤ w ⬝ᵥ pP.ofLp + c := by
      have hA := (mem_hilbertBall_iff_mulVec_nonneg Ω (by norm_num) hpP hr.le).mp hpP_ball
      have hnn : 0 ≤ yPos 0 ⬝ᵥ (hilbertBallMatrix Ω pP r *ᵥ pP.ofLp + hilbertBallVec Ω pP r) :=
        Finset.sum_nonneg fun jk _ => mul_nonneg (h1.1 jk) (hA jk)
      rw [dotProduct_add, dotProduct_mulVec, h1.2.1, dotProduct_comm (yPos 0)] at hnn
      linarith [h1.2.2]
    have hleN : w ⬝ᵥ pN.ofLp + c ≤ 0 := by
      have hA := (mem_hilbertBall_iff_mulVec_nonneg Ω (by norm_num) hpN hr.le).mp hpN_ball
      have hnn : 0 ≤ yNeg 0 ⬝ᵥ (hilbertBallMatrix Ω pN r *ᵥ pN.ofLp + hilbertBallVec Ω pN r) :=
        Finset.sum_nonneg fun jk _ => mul_nonneg (h2.1 jk) (hA jk)
      rw [dotProduct_add, dotProduct_mulVec, h2.2.1, neg_dotProduct,
        dotProduct_comm (yNeg 0)] at hnn
      linarith [h2.2.2]
    have hdotP : w ⬝ᵥ pP.ofLp = 1 / 4 := by
      simp [dotProduct, hw0, pP, e₀]
    have hdotN : w ⬝ᵥ pN.ofLp = 3 / 4 := by
      simp [dotProduct, hw0, pN, e₀]
    linarith

/-! ### Remark 3.3 (`LP-funk`): Funk-ball LP feasibility -/

/-- Matrix `A^F(r, p)` of size `m × d` whose rows are the normals `w_i` of the Funk ball
`B_Ω^F(p, r)` (Remark 3.3 `LP-funk`). -/
@[expose] noncomputable def funkBallMatrix (Ω : PolytopeDomain d m) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i t => (Ω.planes i).normal t

theorem funkBallMatrix_apply (Ω : PolytopeDomain d m) (i : Fin m) (t : Fin d) :
    funkBallMatrix Ω i t = (Ω.planes i).normal t := rfl

/-- Offset vector `b^F(r, p)` of size `m` whose entries are `c_i^*` of `B_Ω^F(p, r)`. -/
@[expose] noncomputable def funkBallVec (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Fin m → ℝ :=
  fun i => Ω.funkBallOffset p r i

theorem funkBallVec_apply (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) :
    funkBallVec Ω p r i = Ω.funkBallOffset p r i := rfl

/-- Repaired LP feasibility for the Funk metric (Remark 3.3 `LP-funk`). -/
@[expose] def RepairedFunkDualLPFeasible (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin nPos) (j₀ : Fin nNeg) (r : ℝ) : Prop :=
  ∃ (w : Fin d → ℝ) (c : ℝ)
    (yPos : Fin nPos → Fin m → ℝ) (yNeg : Fin nNeg → Fin m → ℝ),
    w ⬝ᵥ ((pPos i₀).ofLp - (pNeg j₀).ofLp) = 1 ∧
    (∀ i : Fin nPos, 0 ≤ yPos i ∧
      yPos i ᵥ* funkBallMatrix Ω = w ∧
      funkBallVec Ω (pPos i) r ⬝ᵥ yPos i ≤ c) ∧
    (∀ j : Fin nNeg, 0 ≤ yNeg j ∧
      yNeg j ᵥ* funkBallMatrix Ω = -w ∧
      funkBallVec Ω (pNeg j) r ⬝ᵥ yNeg j ≤ -c)

/-- **Remark 3.3 (`LP-funk`)**: for `r > 0`, `RepairedFunkDualLPFeasible` holds iff there exists
a hyperplane `K` achieving Funk separation margin at least `r`. -/
theorem repairedFunkDualLPFeasible_iff_exists_funkMargin (Ω : PolytopeDomain d m) (hm : 0 < m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (i₀ : Fin nPos) (j₀ : Fin nNeg) {r : ℝ} (hr : 0 < r) :
    RepairedFunkDualLPFeasible Ω pPos pNeg i₀ j₀ r ↔
      ∃ K : Hyperplane d, AchievesFunkMargin Ω pPos pNeg K r := by
  have hball_iff (p x : EuclideanSpace ℝ (Fin d)) (hp : p ∈ interior Ω.carrier) :
      x ∈ Ω.funkBall p r ↔ 0 ≤ funkBallMatrix Ω *ᵥ x.ofLp + funkBallVec Ω p r := by
    rw [Ω.mem_funkBall_iff hm hp]
    refine forall_congr' fun i => ?_
    simp only [Pi.zero_apply, Pi.add_apply, mulVec, funkBallMatrix, funkBallVec, of_apply,
      Hyperplane.eval_eq, PolytopeDomain.funkBallPlane_normal, PolytopeDomain.funkBallPlane_offset]
    have hdot : (fun t => (Ω.planes i).normal t) ⬝ᵥ x.ofLp = ⟪(Ω.planes i).normal, x⟫ :=
      dotProduct_eq_inner (Ω.planes i).normal x
    rw [hdot]
  have hsep_iff (K : Hyperplane d) :
      AchievesFunkMargin Ω pPos pNeg K r ↔
        (∀ i : Fin nPos, ∀ x ∈ Ω.funkBall (pPos i) r, 0 ≤ K.eval x) ∧
        (∀ j : Fin nNeg, ∀ x ∈ Ω.funkBall (pNeg j) r, K.eval x ≤ 0) := by
    constructor
    · rintro ⟨⟨hKpos, hKneg⟩, hdistPos, hdistNeg⟩
      refine ⟨fun i x hxball => ?_, fun j x hxball => ?_⟩
      · obtain ⟨hx, hxdist⟩ := Ω.mem_funkBall_iff_dist.mp hxball
        by_contra hlt
        push Not at hlt
        obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
          exists_crossing_on_segment Ω (hPos i) hx (hKpos i) (K.mem_negHalfSpace_iff.mpr hlt)
        -- Along the open segment, `funkDist p z < funkDist p x`.
        have hlt_r : Ω.funkDist (pPos i) ((1 - t) • pPos i + t • x) < r := by
          set z := (1 - t) • pPos i + t • x
          have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
          rw [Ω.funkDist_eq_birkhoff_eval hm (hPos i) hz]
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne_m
            (fun k : Fin m => Real.log ((Ω.planes k).eval (pPos i) / (Ω.planes k).eval z))
          rw [hk]
          have hp' := Ω.mem_interior_carrier_iff.mp (hPos i)
          have hx' := Ω.mem_interior_carrier_iff.mp hx
          have hz' := Ω.mem_interior_carrier_iff.mp hz
          have heval_z : (Ω.planes k).eval z =
              (1 - t) * (Ω.planes k).eval (pPos i) + t * (Ω.planes k).eval x :=
            (Ω.planes k).eval_convexCombo (pPos i) x (1 - t) t (by ring)
          by_cases hklt : (Ω.planes k).eval x < (Ω.planes k).eval (pPos i)
          · have hz_gt : (Ω.planes k).eval x < (Ω.planes k).eval z := by nlinarith
            have hlog_lt := Real.log_lt_log (div_pos (hp' k) (hz' k))
              (div_lt_div_of_pos_left (hp' k) (hx' k) hz_gt)
            rw [Ω.funkDist_eq_birkhoff_eval hm (hPos i) hx] at hxdist
            exact hlog_lt.trans_le ((Finset.le_sup' (fun j : Fin m =>
              Real.log ((Ω.planes j).eval (pPos i) / (Ω.planes j).eval x))
              (Finset.mem_univ k)).trans hxdist)
          · push Not at hklt
            have hz_ge : (Ω.planes k).eval (pPos i) ≤ (Ω.planes k).eval z := by nlinarith
            have hle0 : Real.log ((Ω.planes k).eval (pPos i) / (Ω.planes k).eval z) ≤ 0 :=
              Real.log_nonpos (div_nonneg (hp' k).le (hz' k).le) ((div_le_one (hz' k)).mpr hz_ge)
            linarith
        have hge_r : r ≤ Ω.funkDist (pPos i) ((1 - t) • pPos i + t • x) :=
          (hdistPos i).trans (Ω.funkDistToHyperplane_le hm (hPos i) hzK hz)
        linarith
      · obtain ⟨hx, hxdist⟩ := Ω.mem_funkBall_iff_dist.mp hxball
        by_contra hgt
        push Not at hgt
        obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
          exists_crossing_on_segment Ω hx (hNeg j) (K.mem_posHalfSpace_iff.mpr hgt) (hKneg j)
        set z := (1 - t) • x + t • pNeg j
        have hrew : z = (1 - (1 - t)) • pNeg j + (1 - t) • x := by simp only [z]; module
        have hlt_r : Ω.funkDist (pNeg j) z < r := by
          have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
          rw [Ω.funkDist_eq_birkhoff_eval hm (hNeg j) hz]
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne_m
            (fun k : Fin m => Real.log ((Ω.planes k).eval (pNeg j) / (Ω.planes k).eval z))
          rw [hk]
          have hp' := Ω.mem_interior_carrier_iff.mp (hNeg j)
          have hx' := Ω.mem_interior_carrier_iff.mp hx
          have hz' := Ω.mem_interior_carrier_iff.mp hz
          have heval_z : (Ω.planes k).eval z =
              t * (Ω.planes k).eval (pNeg j) + (1 - t) * (Ω.planes k).eval x := by
            rw [hrew, (Ω.planes k).eval_convexCombo (pNeg j) x (1 - (1 - t)) (1 - t) (by ring)]
            ring
          by_cases hklt : (Ω.planes k).eval x < (Ω.planes k).eval (pNeg j)
          · have hz_gt : (Ω.planes k).eval x < (Ω.planes k).eval z := by nlinarith
            have hlog_lt := Real.log_lt_log (div_pos (hp' k) (hz' k))
              (div_lt_div_of_pos_left (hp' k) (hx' k) hz_gt)
            rw [Ω.funkDist_eq_birkhoff_eval hm (hNeg j) hx] at hxdist
            exact hlog_lt.trans_le ((Finset.le_sup' (fun l : Fin m =>
              Real.log ((Ω.planes l).eval (pNeg j) / (Ω.planes l).eval x))
              (Finset.mem_univ k)).trans hxdist)
          · push Not at hklt
            have hz_ge : (Ω.planes k).eval (pNeg j) ≤ (Ω.planes k).eval z := by nlinarith
            have hle0 : Real.log ((Ω.planes k).eval (pNeg j) / (Ω.planes k).eval z) ≤ 0 :=
              Real.log_nonpos (div_nonneg (hp' k).le (hz' k).le) ((div_le_one (hz' k)).mpr hz_ge)
            linarith
        have hge_r : r ≤ Ω.funkDist (pNeg j) z :=
          (hdistNeg j).trans (Ω.funkDistToHyperplane_le hm (hNeg j) hzK hz)
        linarith
    · rintro ⟨hsepPos, hsepNeg⟩
      have exists_open_nhd : ∀ p ∈ interior Ω.carrier, ∀ x ∈ interior Ω.carrier,
          Ω.funkDist p x < r → ∃ δ > 0, ∀ y, dist y x < δ → y ∈ Ω.funkBall p r := by
        intro p hp x hx hlt
        have hcont := (Ω.continuousOn_funkDist hm hp).continuousAt (isOpen_interior.mem_nhds hx)
        have hboth : (interior Ω.carrier ∩ {y | Ω.funkDist p y < r}) ∈ nhds x :=
          Filter.inter_mem (isOpen_interior.mem_nhds hx)
            (hcont.preimage_mem_nhds (Iio_mem_nhds hlt))
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hboth
        exact ⟨δ, hδ, fun y hy => Ω.mem_funkBall_iff_dist.mpr ⟨(hsub hy).1, (hsub hy).2.le⟩⟩
      have hKpos : ∀ i : Fin nPos, pPos i ∈ K.posHalfSpace := by
        intro i
        obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pPos i) (hPos i) (pPos i) (hPos i) (by simp [hr])
        set w := K.normal
        have hw : 0 < ‖w‖ := K.norm_normal_pos
        set y := pPos i + (-(δ / (2 * ‖w‖))) • w
        have hy : y ∈ Ω.funkBall (pPos i) r := by
          refine hball y ?_
          rw [dist_eq_norm, show y - pPos i = (-(δ / (2 * ‖w‖))) • w by simp [y], norm_smul,
            Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ (by positivity))]
          have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
          linarith
        have hy_ge := hsepPos i y hy
        rw [K.eval_add_smul,
          show ⟪K.normal, w⟫ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w] at hy_ge
        have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
        rw [K.mem_posHalfSpace_iff]
        linarith
      have hKneg : ∀ j : Fin nNeg, pNeg j ∈ K.negHalfSpace := by
        intro j
        obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pNeg j) (hNeg j) (pNeg j) (hNeg j) (by simp [hr])
        set w := K.normal
        have hw : 0 < ‖w‖ := K.norm_normal_pos
        set y := pNeg j + (δ / (2 * ‖w‖)) • w
        have hy : y ∈ Ω.funkBall (pNeg j) r := by
          refine hball y ?_
          rw [dist_eq_norm, show y - pNeg j = (δ / (2 * ‖w‖)) • w by simp [y], norm_smul,
            Real.norm_eq_abs, abs_of_pos (div_pos hδ (by positivity))]
          have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
          linarith
        have hy_le := hsepNeg j y hy
        rw [K.eval_add_smul,
          show ⟪K.normal, w⟫ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w] at hy_le
        have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
        rw [K.mem_negHalfSpace_iff]
        linarith
      obtain ⟨_, _, _, hz₀⟩ := exists_crossing_on_segment Ω
        (hPos i₀) (hNeg j₀) (hKpos i₀) (hKneg j₀)
      have hne : (K.zeroSet ∩ interior Ω.carrier).Nonempty := ⟨_, hz₀⟩
      refine ⟨⟨hKpos, hKneg⟩, fun i => Ω.le_funkDistToHyperplane hne ?_,
        fun j => Ω.le_funkDistToHyperplane hne ?_⟩
      · rintro x ⟨hxK, hx⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pPos i) (hPos i) x hx hlt
        set w := K.normal
        have hw : 0 < ‖w‖ := K.norm_normal_pos
        set y := x + (-(δ / (2 * ‖w‖))) • w
        have hy : y ∈ Ω.funkBall (pPos i) r := by
          refine hball y ?_
          rw [dist_eq_norm, show y - x = (-(δ / (2 * ‖w‖))) • w by simp [y], norm_smul,
            Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ (by positivity))]
          have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
          linarith
        have hy_ge := hsepPos i y hy
        rw [K.eval_add_smul, K.mem_zeroSet_iff.mp hxK, zero_add,
          show ⟪K.normal, w⟫ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w] at hy_ge
        have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
        linarith
      · rintro x ⟨hxK, hx⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pNeg j) (hNeg j) x hx hlt
        set w := K.normal
        have hw : 0 < ‖w‖ := K.norm_normal_pos
        set y := x + (δ / (2 * ‖w‖)) • w
        have hy : y ∈ Ω.funkBall (pNeg j) r := by
          refine hball y ?_
          rw [dist_eq_norm, show y - x = (δ / (2 * ‖w‖)) • w by simp [y], norm_smul,
            Real.norm_eq_abs, abs_of_pos (div_pos hδ (by positivity))]
          have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw.ne']
          linarith
        have hy_le := hsepNeg j y hy
        rw [K.eval_add_smul, K.mem_zeroSet_iff.mp hxK, zero_add,
          show ⟪K.normal, w⟫ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w] at hy_le
        have hpos : 0 < δ / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
        linarith
  have hdual (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ interior Ω.carrier)
      (w : Fin d → ℝ) (c : ℝ) :
      (∀ x ∈ Ω.funkBall p r, 0 ≤ w ⬝ᵥ x.ofLp + c) ↔
        ∃ y : Fin m → ℝ, 0 ≤ y ∧
          y ᵥ* funkBallMatrix Ω = w ∧ funkBallVec Ω p r ⬝ᵥ y ≤ c := by
    set A := funkBallMatrix Ω
    set b := funkBallVec Ω p r
    have hP : ∃ x : Fin d → ℝ, (-A) *ᵥ x ≤ b := by
      refine ⟨p.ofLp, fun i => ?_⟩
      have hge := (hball_iff p p hp).mp (Ω.mem_funkBall_iff_dist.mpr ⟨hp, by simp [hr.le]⟩) i
      simp only [Pi.zero_apply, Pi.add_apply, neg_mulVec, Pi.neg_apply] at hge ⊢
      linarith
    constructor
    · intro h
      have hle : ∀ x : Fin d → ℝ, (-A) *ᵥ x ≤ b → (-w) ⬝ᵥ x ≤ c := by
        intro x hx
        have hx' : (WithLp.toLp 2 x) ∈ Ω.funkBall p r := by
          rw [hball_iff p _ hp]
          intro i
          have h1 := hx i
          simp only [neg_mulVec, Pi.neg_apply] at h1
          simp only [Pi.zero_apply, Pi.add_apply]
          linarith
        have h2 := h (WithLp.toLp 2 x) hx'
        simp only [neg_dotProduct]
        linarith
      obtain ⟨y, hy, hyA, hyb⟩ := Matrix.exists_dual_le_of_forall_le (-A) b (-w) c hP hle
      refine ⟨y, hy, ?_, by rwa [dotProduct_comm]⟩
      rw [vecMul_neg, neg_inj] at hyA
      exact hyA
    · rintro ⟨y, hy, hyA, hyb⟩ x hx
      have hge := (hball_iff p x hp).mp hx
      have hnn : 0 ≤ y ⬝ᵥ (A *ᵥ x.ofLp + b) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (hge i)
      rw [dotProduct_add, dotProduct_mulVec, hyA, dotProduct_comm y b] at hnn
      linarith
  constructor
  · rintro ⟨w, c, yPos, yNeg, hnorm, hP, hN⟩
    have hw_ne : WithLp.toLp 2 w ≠ 0 := by
      intro hz
      have hw0 : w = 0 := funext fun t => congrArg (fun u : EuclideanSpace ℝ (Fin d) => u t) hz
      rw [hw0, zero_dotProduct] at hnorm
      linarith
    let K : Hyperplane d := ⟨WithLp.toLp 2 w, c, hw_ne⟩
    refine ⟨K, (hsep_iff K).mpr ⟨fun i x hx => ?_, fun j x hx => ?_⟩⟩
    · have h1 := (hdual (pPos i) (hPos i) w c).mpr ⟨yPos i, hP i⟩ x hx
      simpa only [K, Hyperplane.eval_eq, ← dotProduct_eq_inner] using h1
    · have h1 := (hdual (pNeg j) (hNeg j) (-w) (-c)).mpr ⟨yNeg j, hN j⟩ x hx
      simp only [neg_dotProduct] at h1
      have h2 : K.eval x = w ⬝ᵥ x.ofLp + c := by
        simp only [K, Hyperplane.eval_eq, ← dotProduct_eq_inner]
      linarith
  · rintro ⟨K, hK⟩
    have hsep := (hsep_iff K).mp hK
    set s : ℝ := K.eval (pPos i₀) - K.eval (pNeg j₀)
    have hs : 0 < s :=
      sub_pos.mpr ((K.mem_negHalfSpace_iff.mp (hK.1.2 j₀)).trans
        (K.mem_posHalfSpace_iff.mp (hK.1.1 i₀)))
    set w : Fin d → ℝ := s⁻¹ • K.normal.ofLp
    set c : ℝ := s⁻¹ * K.offset
    have hnorm : w ⬝ᵥ ((pPos i₀).ofLp - (pNeg j₀).ofLp) = 1 := by
      rw [show w = s⁻¹ • K.normal.ofLp from rfl, smul_dotProduct, smul_eq_mul,
        dotProduct_sub, dotProduct_eq_inner, dotProduct_eq_inner]
      have hdiff : ⟪K.normal, pPos i₀⟫ - ⟪K.normal, pNeg j₀⟫ = s := by
        simp only [s, Hyperplane.eval_eq]; ring
      rw [hdiff, inv_mul_cancel₀ hs.ne']
    have hP : ∀ i : Fin nPos, ∃ y : Fin m → ℝ, 0 ≤ y ∧
        y ᵥ* funkBallMatrix Ω = w ∧ funkBallVec Ω (pPos i) r ⬝ᵥ y ≤ c := by
      intro i
      refine (hdual (pPos i) (hPos i) w c).mp fun x hx => ?_
      have h2 : w ⬝ᵥ x.ofLp + c = s⁻¹ * K.eval x := by
        simp only [w, c, smul_dotProduct, smul_eq_mul, dotProduct_eq_inner, Hyperplane.eval_eq]
        ring
      rw [h2]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (hsep.1 i x hx)
    have hN : ∀ j : Fin nNeg, ∃ y : Fin m → ℝ, 0 ≤ y ∧
        y ᵥ* funkBallMatrix Ω = -w ∧ funkBallVec Ω (pNeg j) r ⬝ᵥ y ≤ -c := by
      intro j
      refine (hdual (pNeg j) (hNeg j) (-w) (-c)).mp fun x hx => ?_
      have h2 : (-w) ⬝ᵥ x.ofLp + (-c) = -(s⁻¹ * K.eval x) := by
        simp only [w, c, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_eq_inner,
          Hyperplane.eval_eq]
        ring
      rw [h2, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) (hsep.2 j x hx)
    choose yPos hyPos using hP
    choose yNeg hyNeg using hN
    exact ⟨w, c, yPos, yNeg, hnorm, hyPos, hyNeg⟩

end Papers.arxiv_2601_13410
