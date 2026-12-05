module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2609_38375.Canonicalization
public import Papers.arxiv_2609_38375.ConcentratedWeights
public import Papers.arxiv_2609_38375.HarmonicPotential
public import Papers.arxiv_2609_38375.Model
public import Papers.arxiv_2609_38375.PepDuality

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Basic

/-!
# Schedule-Specific SDP Lower Bound and Fixed-Oracle Realization

Formalizes `\eqref{eq-schedule-bounds}` (`main.tex`), Lemma `\ref{app-lem-pd-witness}`, and
Lemma `\ref{app-lem-fixed-oracle}` (`appendix_proofs.tex`) from `arXiv:2609.38375v1` under
standard Lean axioms:
- `schedule_sdp_lower_bound`: `max (totalRowNorm R / √2) (temporalBound R) ≤ pepPrimalValue R`.
- `lemma_pd_witness`: constructs `G_pd.PosDef` primal-feasible of zero objective.
- `lemma_fixed_oracle_realization`: mixes `G_*` and `G_pd`, factors via Cholesky, and builds a
  fixed positive-rescaling-invariant vertex-valued exact LMO realizing `(1 - ω) * V`.
- `tunedSchedule_nonvacuous_example`: joint non-vacuity check on `tunedSchedule 3 1 1`.

## Main declarations
- `Papers.«arxiv-2609.38375».schedule_sdp_lower_bound`
- `Papers.«arxiv-2609.38375».lemma_pd_witness`
- `Papers.«arxiv-2609.38375».lemma_fixed_oracle_realization`
- `Papers.«arxiv-2609.38375».tunedSchedule_nonvacuous_example`

-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2609_38375

private local instance instStarOrderedRingRealFixed : StarOrderedRing ℝ := RCLike.toStarOrderedRing

private lemma eSingle_apply {n : ℕ} (i j : Fin n) (r : ℝ) :
    (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin n)) j = if j = i then r else 0 := by
  rw [EuclideanSpace.single, PiLp.single_apply]

private lemma eSingle_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j = 0 := by
  rw [eSingle_apply, ite_eq_right_iff]; exact fun h' ↦ absurd h' h

private lemma eSingle_apply_self {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i = 1 := by simp

private lemma castAdd_ne_natAdd {T m : ℕ} (t : Fin T) (k : Fin (m + 1)) :
    Fin.castAdd (m + 1) t ≠ Fin.natAdd T k := fun h ↦ by
  have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

private lemma natAdd_castSucc_ne_last {T m : ℕ} (r : Fin m) :
    Fin.natAdd T r.castSucc ≠ Fin.natAdd T (Fin.last m) := fun h ↦ by
  have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at this
  omega

private lemma pointIdxReply_eq {m : ℕ} (r : Fin m) : pointIdxReply r = r.castSucc.succ :=
  Fin.ext (by simp [pointIdxReply_val])

private lemma pointIdxStar_eq (m : ℕ) : pointIdxStar m = (Fin.last m).succ :=
  Fin.ext (by simp [pointIdxStar_val])

private lemma inner_le_convexHull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q v : E} {S : Set E} (h : ∀ w ∈ S, inner ℝ q v ≤ inner ℝ q w) :
    ∀ w ∈ convexHull ℝ S, inner ℝ q v ≤ inner ℝ q w :=
  convexHull_min (fun w hw ↦ h w hw) (convex_halfSpace_ge
    ⟨fun _ _ ↦ inner_add_right _ _ _, fun _ _ ↦ real_inner_smul_right _ _ _⟩ _)

private lemma isAdmissibleDomain_pepPointHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin m → E) (u : E)
    (hd : ∀ i j : Fin (m + 2), ‖pepPointFamily v u i - pepPointFamily v u j‖ ^ 2 ≤ 1) :
    IsAdmissibleDomain 1 (convexHull ℝ (Set.range (pepPointFamily v u))) := by
  refine ⟨⟨0, subset_convexHull ℝ _ ⟨0, pepPointFamily_zero v u⟩⟩,
    (Set.finite_range _).isCompact_convexHull ℝ, convex_convexHull ℝ _, ?_⟩
  rw [convexHull_diam]; refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rw [dist_eq_norm]
  nlinarith [hd i j, norm_nonneg (pepPointFamily v u i - pepPointFamily v u j)]

private def leastMinHit {M d : ℕ} (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : Finset (Fin (M + 1)) :=
  Finset.univ.filter fun j ↦
    inner ℝ q (w j) = Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun k ↦ inner ℝ q (w k)

private lemma leastMinHit_nonempty {M d : ℕ} (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : (leastMinHit w q).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (M + 1))).Nonempty)
    fun k ↦ inner ℝ q (w k)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩

private def leastMinIdx {M d : ℕ} (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : Fin (M + 1) :=
  (leastMinHit w q).min' (leastMinHit_nonempty w q)

private def leastIndexLMO {M d : ℕ} (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) := w (leastMinIdx w q)

private lemma leastMinIdx_spec {M d : ℕ} (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    (∀ j : Fin (M + 1), inner ℝ q (w (leastMinIdx w q)) ≤ inner ℝ q (w j)) ∧
    (∀ j : Fin (M + 1), inner ℝ q (w j) ≤ inner ℝ q (w (leastMinIdx w q)) →
      leastMinIdx w q ≤ j) := by
  have hmem : inner ℝ q (w (leastMinIdx w q)) =
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun k ↦ inner ℝ q (w k) :=
    (Finset.mem_filter.mp ((leastMinHit w q).min'_mem (leastMinHit_nonempty w q))).2
  have hmin j : inner ℝ q (w (leastMinIdx w q)) ≤ inner ℝ q (w j) :=
    hmem ▸ Finset.inf'_le (f := fun k ↦ inner ℝ q (w k)) (Finset.mem_univ j)
  exact ⟨hmin, fun j hj ↦ (leastMinHit w q).min'_le j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (le_antisymm hj (hmin j)).trans hmem⟩)⟩

private lemma isExactLMO_leastIndexLMO {M d : ℕ} (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) :
    IsExactLMO (convexHull ℝ (Set.range w)) (leastIndexLMO w) := fun q ↦
  ⟨subset_convexHull ℝ _ ⟨leastMinIdx w q, rfl⟩,
    inner_le_convexHull fun _ ⟨j, hj⟩ ↦ hj ▸ (leastMinIdx_spec w q).1 j⟩

private lemma leastIndexLMO_posScalingInvariant {M d : ℕ}
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) : IsPosScalingInvariant (leastIndexLMO w) := by
  rw [isPosScalingInvariant_iff]; intro c q hc
  have hle1 : leastMinIdx w (c • q) ≤ leastMinIdx w q := (leastMinIdx_spec w (c • q)).2 _ (by
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left ((leastMinIdx_spec w q).1 _) hc.le)
  have hle2 : leastMinIdx w q ≤ leastMinIdx w (c • q) := (leastMinIdx_spec w q).2 _ (by
    have hsm := (leastMinIdx_spec w (c • q)).1 (leastMinIdx w q)
    rw [real_inner_smul_left, real_inner_smul_left] at hsm; exact le_of_mul_le_mul_left hsm hc)
  simp only [leastIndexLMO, le_antisymm hle1 hle2]

section ScheduleLowerBound

/-- **Schedule-specific SDP lower bound `\eqref{eq-schedule-bounds}`**: for `T ≥ 2` and any
reduced scheme `R : ReducedScheme T`, `max (totalRowNorm R / √2) (temporalBound R) ≤ V`. -/
theorem schedule_sdp_lower_bound {T : ℕ} (hT : 2 ≤ T) (R : ReducedScheme T) :
    max (totalRowNorm R / Real.sqrt 2) (temporalBound R) ≤ pepPrimalValue R :=
  max_le (proposition_concentration hT R) (temporalBound_le_pepPrimalValue R)

/-- Universal lower bound `√T ≤ temporalBound R` from `staleMass R t t = 1`. -/
theorem sqrt_le_temporalBound {T : ℕ} (R : ReducedScheme T) : Real.sqrt T ≤ temporalBound R := by
  by_cases hT : T = 0
  · subst hT; simp [temporalBound_def]
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hterm (t : Fin T) : (1 : ℝ) ≤ Real.sqrt (staleMassSqSum R t) := by
      have h1 : (1 : ℝ) ≤ staleMassSqSum R t := by
        rw [staleMassSqSum_def]
        have hle := Finset.single_le_sum
          (f := fun k : Fin T ↦ if k.1 ≤ t.1 then (staleMass R t k) ^ 2 else 0)
          (fun k _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (Finset.mem_univ t)
        simpa [staleMass_self] using hle
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1)
    have hsum : (T : ℝ) ≤ ∑ t : Fin T, Real.sqrt (staleMassSqSum R t) :=
      (by simp : (T : ℝ) = ∑ _t : Fin T, (1 : ℝ)) ▸ Finset.sum_le_sum fun t _ ↦ hterm t
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hT_pos.le (-(1 / 2 : ℝ)))
    have hT_eq : (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) = Real.sqrt T := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
    rwa [← temporalBound_def, hT_eq] at hmul

end ScheduleLowerBound

section FullRankZeroWitness

private def pdG {T : ℕ} (R : ReducedScheme T) (t : Fin T) :
    EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
  EuclideanSpace.single (Fin.castAdd (R.m + 1) t) 1

private def pdXi {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) :
    EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
  EuclideanSpace.single (Fin.natAdd T r.castSucc) 1

private def pdU {T : ℕ} (R : ReducedScheme T) : EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
  EuclideanSpace.single (Fin.natAdd T (Fin.last R.m)) 1

private def pdRec {T : ℕ} (R : ReducedScheme T) : ℕ → EuclideanSpace ℝ (Fin (T + (R.m + 1)))
  | r => if hr : r < R.m then
      let q := (∑ t : Fin T, R.E ⟨r, hr⟩ t • pdG R t) +
        ∑ j : Fin R.m, if _ : j.1 < r then R.B ⟨r, hr⟩ j • pdRec R j.1 else 0
      let p : Fin (r + 1) → EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
        fun j ↦ if j.1 = 0 then 0 else pdRec R (j.1 - 1)
      p (leastMinIdx p q) + pdXi R ⟨r, hr⟩
    else 0
termination_by r => r
decreasing_by all_goals omega

private def pdV {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) := pdRec R r.1

private def pdQ {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) :=
  (∑ t : Fin T, R.E r t • pdG R t) + ∑ j : Fin R.m, R.B r j • pdV R j

private def pdPar {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) (j : Fin (r.1 + 1)) :=
  if j.1 = 0 then 0 else pdV R ⟨j.1 - 1, by omega⟩

private lemma pdV_spec {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) :
    ∃ π : Fin (r.1 + 1),
      (∀ j : Fin (r.1 + 1), inner ℝ (pdQ R r) (pdPar R r π) ≤ inner ℝ (pdQ R r) (pdPar R r j)) ∧
      pdV R r = pdPar R r π + pdXi R r := by
  let q0 := (∑ t : Fin T, R.E ⟨r.1, r.2⟩ t • pdG R t) +
    ∑ j : Fin R.m, if _ : j.1 < r.1 then R.B ⟨r.1, r.2⟩ j • pdRec R j.1 else 0
  let p0 : Fin (r.1 + 1) → EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
    fun j ↦ if j.1 = 0 then 0 else pdRec R (j.1 - 1)
  have hq : q0 = pdQ R r := congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hj; · rfl
    · rw [R.B_causal r j (by omega), zero_smul])
  refine ⟨leastMinIdx (pdPar R r) (pdQ R r), (leastMinIdx_spec _ _).1, ?_⟩
  dsimp only [pdV]; rw [pdRec]; simp only [r.2, ↓reduceDIte]
  change p0 (leastMinIdx p0 q0) + pdXi R ⟨r.1, r.2⟩ =
    pdPar R r (leastMinIdx (pdPar R r) (pdQ R r)) + pdXi R r
  rw [hq, show p0 = pdPar R r from rfl, Fin.eta]

private lemma pdV_coords {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) :
    (∀ t : Fin T, pdV R r (Fin.castAdd (R.m + 1) t) = 0) ∧
    (∀ s : Fin R.m, r.1 < s.1 → pdV R r (Fin.natAdd T s.castSucc) = 0) ∧
    pdV R r (Fin.natAdd T r.castSucc) = 1 ∧
    (∀ s : Fin R.m, 0 ≤ pdV R r (Fin.natAdd T s.castSucc) ∧
      pdV R r (Fin.natAdd T s.castSucc) ≤ 1) ∧
    pdV R r (Fin.natAdd T (Fin.last R.m)) = 0 := by
  induction hn : r.1 using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    subst hn; obtain ⟨π, _, hv⟩ := pdV_spec R r
    have hpar : (∀ t, pdPar R r π (Fin.castAdd (R.m + 1) t) = 0) ∧
        (∀ s : Fin R.m, r.1 ≤ s.1 → pdPar R r π (Fin.natAdd T s.castSucc) = 0) ∧
        (∀ s : Fin R.m, 0 ≤ pdPar R r π (Fin.natAdd T s.castSucc) ∧
          pdPar R r π (Fin.natAdd T s.castSucc) ≤ 1) ∧
        pdPar R r π (Fin.natAdd T (Fin.last R.m)) = 0 := by
      dsimp [pdPar]; split_ifs
      · simp
      · have hp := ih (π.1 - 1) (by omega) ⟨π.1 - 1, by omega⟩ rfl
        exact ⟨hp.1, fun s hrs ↦ hp.2.1 s (by omega), hp.2.2.2.1, hp.2.2.2.2⟩
    refine ⟨fun t ↦ by rw [hv, PiLp.add_apply, hpar.1 t, pdXi,
        eSingle_apply_ne (castAdd_ne_natAdd t _), add_zero],
      fun s hrs ↦ by rw [hv, PiLp.add_apply, hpar.2.1 s hrs.le, pdXi, eSingle_apply_ne (fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castSucc] at this; omega),
        add_zero],
      by rw [hv, PiLp.add_apply, hpar.2.1 r le_rfl, pdXi, eSingle_apply_self, zero_add],
      fun s ↦ ?_, by rw [hv, PiLp.add_apply, hpar.2.2.2, pdXi,
        eSingle_apply_ne (natAdd_castSucc_ne_last r).symm, add_zero]⟩
    by_cases hsr : s = r
    · subst hsr; rw [hv, PiLp.add_apply, hpar.2.1 s le_rfl, pdXi, eSingle_apply_self, zero_add]
      norm_num
    · rw [hv, PiLp.add_apply, pdXi, eSingle_apply_ne (fun h ↦ hsr (Fin.ext (by
        have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castSucc] at this; omega))),
        add_zero]; exact hpar.2.2.1 s

private lemma pdVecFamily_linearIndependent {T : ℕ} (R : ReducedScheme T) :
    LinearIndependent ℝ (pepVecFamily R (pdG R) (pdV R) (pdU R)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hat j : (∑ t : Fin T, c (Fin.castAdd (R.m + 1) t) * pdG R t j) +
      (∑ r : Fin R.m, c (Fin.natAdd T r.castSucc) * pdV R r j) +
      c (Fin.natAdd T (Fin.last R.m)) * pdU R j = 0 := by
    have h0 := congrArg (inner ℝ (EuclideanSpace.single j (1 : ℝ))) hc
    rw [inner_zero_right, inner_sum, Fin.sum_univ_add (a := T), Fin.sum_univ_castSucc] at h0
    simpa [pepVecFamily_castAdd, pepVecFamily_natAdd_castSucc, pepVecFamily_natAdd_last,
      real_inner_smul_right, EuclideanSpace.inner_single_left, add_assoc] using h0
  have hcomp : c (Fin.natAdd T (Fin.last R.m)) = 0 := by
    have h0 := hat (Fin.natAdd T (Fin.last R.m))
    simp only [pdG, eSingle_apply_ne (castAdd_ne_natAdd _ _).symm, mul_zero,
      Finset.sum_const_zero, (pdV_coords R _).2.2.2.2, pdU, eSingle_apply_self, mul_one,
      zero_add] at h0; exact h0
  have hvo (r : Fin R.m) : c (Fin.natAdd T r.castSucc) = 0 := by
    induction hn : R.m - r.1 using Nat.strong_induction_on generalizing r with
    | ind m ih =>
      have h0 := hat (Fin.natAdd T r.castSucc)
      have hV1 : (∑ s, c (Fin.natAdd T s.castSucc) * pdV R s (Fin.natAdd T r.castSucc)) =
          c (Fin.natAdd T r.castSucc) := by
        rw [Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (by simp), (pdV_coords R r).2.2.1, mul_one]
        by_cases hlt : s.1 < r.1
        · rw [(pdV_coords R s).2.1 r hlt, mul_zero]
        · rw [ih (R.m - s.1) (by have := Fin.val_ne_of_ne hsr; omega) s rfl, zero_mul]
      simp only [pdG, eSingle_apply_ne (castAdd_ne_natAdd _ _).symm, mul_zero,
        Finset.sum_const_zero, hV1, hcomp, zero_mul, zero_add, add_zero] at h0; exact h0
  have hgrad (t : Fin T) : c (Fin.castAdd (R.m + 1) t) = 0 := by
    have h0 := hat (Fin.castAdd (R.m + 1) t)
    have hG1 : (∑ s, c (Fin.castAdd (R.m + 1) s) * pdG R s (Fin.castAdd (R.m + 1) t)) =
        c (Fin.castAdd (R.m + 1) t) := by
      rw [Finset.sum_eq_single t (fun s _ hst ↦ ?_) (by simp)]; · simp [pdG]
      · rw [pdG, eSingle_apply_ne (fun h ↦ hst (Fin.ext (by
          have := congrArg Fin.val h; simp only [Fin.val_castAdd] at this; exact this)).symm),
          mul_zero]
    simp only [hG1, hvo, zero_mul, Finset.sum_const_zero, hcomp, add_zero] at h0; exact h0
  exact Fin.addCases hgrad (Fin.lastCases hcomp hvo)

private lemma pdQ_inner_xi_eq_zero {T : ℕ} (R : ReducedScheme T) {r s : Fin R.m}
    (hrs : r.1 ≤ s.1) : inner ℝ (pdQ R r) (pdXi R s) = 0 := by
  rw [pdQ, inner_add_left, sum_inner, sum_inner]
  have h1 : (∑ t, inner ℝ (R.E r t • pdG R t) (pdXi R s)) = 0 := Finset.sum_eq_zero fun t _ ↦ by
    rw [real_inner_smul_left, pdG, pdXi, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      eSingle_apply_ne (castAdd_ne_natAdd t _).symm, mul_zero]
  have h2 : (∑ j, inner ℝ (R.B r j • pdV R j) (pdXi R s)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_smul_left, pdXi, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    by_cases hjr : r.1 ≤ j.1
    · rw [R.B_causal r j hjr, zero_mul]
    · rw [(pdV_coords R j).2.1 s (by omega), mul_zero]
  rw [h1, h2, add_zero]

private lemma pdQ_inner_bounds {T : ℕ} (R : ReducedScheme T) (r : Fin R.m)
    (j : Fin (R.m + 2)) :
    inner ℝ (pdQ R r) (pdV R r) ≤ inner ℝ (pdQ R r) (pepPointFamily (pdV R) (pdU R) j) := by
  have hle_par (s : Fin R.m) : ∃ π : Fin (s.1 + 1),
      (∀ k : Fin (s.1 + 1), inner ℝ (pdQ R s) (pdV R s) ≤ inner ℝ (pdQ R s) (pdPar R s k)) ∧
      pdV R s = pdPar R s π + pdXi R s := by
    obtain ⟨π, hmin, hv⟩ := pdV_spec R s; refine ⟨π, fun k ↦ ?_, hv⟩
    rw [hv, inner_add_right, pdQ_inner_xi_eq_zero R le_rfl, add_zero]; exact hmin k
  have hle_zero (s : Fin R.m) : inner ℝ (pdQ R s) (pdV R s) ≤ 0 := by
    obtain ⟨_, hmin, _⟩ := hle_par s; simpa [pdPar] using hmin 0
  have hu0 : inner ℝ (pdQ R r) (pdU R) = 0 := by
    rw [pdQ, inner_add_left, sum_inner, sum_inner]
    have h1 : (∑ t, inner ℝ (R.E r t • pdG R t) (pdU R)) = 0 := Finset.sum_eq_zero fun t _ ↦ by
      rw [real_inner_smul_left, pdG, pdU, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
        eSingle_apply_ne (castAdd_ne_natAdd t _).symm, mul_zero]
    have h2 : (∑ k, inner ℝ (R.B r k • pdV R k) (pdU R)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [real_inner_smul_left, pdU, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
        (pdV_coords R k).2.2.2.2, mul_zero]
    rw [h1, h2, add_zero]
  have hle_reply (s : Fin R.m) : inner ℝ (pdQ R r) (pdV R r) ≤ inner ℝ (pdQ R r) (pdV R s) := by
    induction hn : s.1 using Nat.strong_induction_on generalizing s with
    | ind m ih =>
      subst hn; rcases lt_trichotomy s.1 r.1 with hlt | heq | hgt
      · obtain ⟨_, hmin, _⟩ := hle_par r
        have hpar : pdPar R r ⟨s.1 + 1, by omega⟩ = pdV R s := by simp [pdPar]
        simpa [hpar] using hmin ⟨s.1 + 1, by omega⟩
      · rw [Fin.ext heq]
      · obtain ⟨πs, _, hvs⟩ := hle_par s
        rw [hvs, inner_add_right, pdQ_inner_xi_eq_zero R hgt.le, add_zero]
        dsimp [pdPar]; split_ifs
        · rw [inner_zero_right]; exact hle_zero r
        · exact ih (πs.1 - 1) (by omega) ⟨πs.1 - 1, by omega⟩ rfl
  refine Fin.cases (by rw [pepPointFamily_zero, inner_zero_right]; exact hle_zero r)
    (Fin.lastCases (by rw [← pointIdxStar_eq, pepPointFamily_star, hu0]; exact hle_zero r)
      fun s ↦ by rw [← pointIdxReply_eq, pepPointFamily_reply]; exact hle_reply s) j

private lemma pdPointFamily_norm_sub_sq_le {T : ℕ} (R : ReducedScheme T)
    (i j : Fin (R.m + 2)) :
    ‖pepPointFamily (pdV R) (pdU R) i - pepPointFamily (pdV R) (pdU R) j‖ ^ 2 ≤
      (R.m + 1 : ℝ) := by
  have hpt : ∀ k : Fin (R.m + 2),
      let w := pepPointFamily (pdV R) (pdU R) k
      (∀ t : Fin T, w (Fin.castAdd (R.m + 1) t) = 0) ∧
      (∀ a : Fin (R.m + 1), 0 ≤ w (Fin.natAdd T a) ∧ w (Fin.natAdd T a) ≤ 1) := by
    refine Fin.cases (by simp) (Fin.lastCases ?_ fun r ↦ ?_)
    · rw [← pointIdxStar_eq, pepPointFamily_star]
      refine ⟨fun t ↦ by rw [pdU, eSingle_apply_ne (castAdd_ne_natAdd t _)],
        Fin.lastCases (by simp [pdU]) fun s ↦ ?_⟩
      rw [pdU, eSingle_apply_ne (natAdd_castSucc_ne_last s)]; norm_num
    · rw [← pointIdxReply_eq, pepPointFamily_reply]
      refine ⟨(pdV_coords R r).1, Fin.lastCases ?_ (pdV_coords R r).2.2.2.1⟩
      rw [(pdV_coords R r).2.2.2.2]; exact ⟨le_rfl, zero_le_one⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add (a := T)]
  have hG0 : (∑ t : Fin T, (pepPointFamily (pdV R) (pdU R) i -
      pepPointFamily (pdV R) (pdU R) j) (Fin.castAdd (R.m + 1) t) ^ 2) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by simp [PiLp.sub_apply, (hpt i).1 t, (hpt j).1 t]
  have hP_le : (∑ a : Fin (R.m + 1), (pepPointFamily (pdV R) (pdU R) i -
      pepPointFamily (pdV R) (pdU R) j) (Fin.natAdd T a) ^ 2) ≤ (R.m + 1 : ℝ) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ ?_) (by simp)
    have hi := (hpt i).2 a; have hj := (hpt j).2 a; rw [PiLp.sub_apply]; nlinarith
  linarith

/-- **Lemma `\ref{app-lem-pd-witness}` (A full-rank feasible witness of zero objective)**:
for every `T : ℕ` and reduced scheme `R : ReducedScheme T`, there exists a positive-definite
primal-feasible Gram matrix `G_pd` with `pepPrimalObj R G_pd = 0`. -/
theorem lemma_pd_witness {T : ℕ} (R : ReducedScheme T) :
    ∃ G_pd : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ,
      G_pd.PosDef ∧ IsPepPrimalFeasible R G_pd ∧ pepPrimalObj R G_pd = 0 := by
  let ρ : ℝ := 1 / (2 * Real.sqrt (R.m + 1 : ℝ))
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hρsq : ρ ^ 2 = 1 / (4 * (R.m + 1 : ℝ)) := by
    dsimp [ρ]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  let g_pd : Fin T → _ := fun t ↦ ρ • pdG R t
  let v_pd : Fin R.m → _ := fun r ↦ ρ • pdV R r
  let u_pd := ρ • pdU R
  let G_pd := pepGramMatrix R g_pd v_pd u_pd
  have hvec_smul : pepVecFamily R g_pd v_pd u_pd =
      fun i ↦ ρ • pepVecFamily R (pdG R) (pdV R) (pdU R) i := by
    ext i a; refine Fin.addCases (fun t ↦ ?_) (Fin.lastCases ?_ fun r ↦ ?_) i <;>
      simp [g_pd, v_pd, u_pd]
  have hpd : G_pd.PosDef := by
    have hG_gram : G_pd = Matrix.gram ℝ (pepVecFamily R g_pd v_pd u_pd) := by ext i j; simp [G_pd]
    rw [hG_gram, Matrix.posDef_gram_iff_linearIndependent, hvec_smul]
    exact (pdVecFamily_linearIndependent R).units_smul (fun _ ↦ Units.mk0 ρ hρpos.ne')
  let C_pd := convexHull ℝ (Set.range (pepPointFamily v_pd u_pd))
  have hpt_smul : ∀ j : Fin (R.m + 2),
      pepPointFamily v_pd u_pd j = ρ • pepPointFamily (pdV R) (pdU R) j :=
    Fin.cases (by simp) (Fin.lastCases (by rw [← pointIdxStar_eq]; simp [u_pd])
      fun r ↦ by rw [← pointIdxReply_eq]; simp [v_pd])
  have hC_adm : IsAdmissibleDomain 1 C_pd := isAdmissibleDomain_pepPointHull v_pd u_pd fun i j ↦ by
    rw [hpt_smul i, hpt_smul j, ← smul_sub, norm_smul, Real.norm_of_nonneg hρpos.le, mul_pow, hρsq]
    have hden : (0 : ℝ) < (R.m + 1 : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left (pdPointFamily_norm_sub_sq_le R i j) (by positivity)).trans
      ?_
    rw [show (1 / (4 * (R.m + 1 : ℝ))) * (R.m + 1 : ℝ) = 1 / 4 from by field_simp]; norm_num
  have hg_adm : IsAdmissibleGradientSeq 1 g_pd := fun t ↦ by
    have h1 : (1 : ℝ) ≤ Real.sqrt (R.m + 1 : ℝ) := Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ R.m by positivity]))
    have hρle : ρ ≤ 1 / 2 := by
      dsimp [ρ]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    rw [show g_pd t = ρ • pdG R t from rfl, norm_smul, Real.norm_of_nonneg hρpos.le,
      show ‖pdG R t‖ = 1 from by simp [pdG], mul_one]; linarith
  have hor (r : Fin R.m) w (hw : w ∈ C_pd) :
      inner ℝ ((∑ t : Fin T, R.E r t • g_pd t) + ∑ k : Fin R.m, R.B r k • v_pd k) (v_pd r) ≤
      inner ℝ ((∑ t : Fin T, R.E r t • g_pd t) + ∑ k : Fin R.m, R.B r k • v_pd k) w := by
    have hq_smul : (∑ t, R.E r t • g_pd t) + ∑ k, R.B r k • v_pd k = ρ • pdQ R r := by
      simp_rw [g_pd, v_pd, smul_comm _ ρ, ← Finset.smul_sum, ← smul_add]; rfl
    rw [hq_smul]; refine inner_le_convexHull ?_ w hw
    rintro _ ⟨j, rfl⟩
    rw [hpt_smul j, show v_pd r = ρ • pdV R r from rfl, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pdQ_inner_bounds R r j) hρpos.le) hρpos.le
  obtain ⟨hfeas, hobj⟩ := pepGramMatrix_isPepPrimalFeasible R hC_adm
    (subset_convexHull ℝ _ ⟨0, pepPointFamily_zero v_pd u_pd⟩)
    (fun r ↦ subset_convexHull ℝ _ ⟨pointIdxReply r, pepPointFamily_reply v_pd u_pd r⟩)
    (subset_convexHull ℝ _ ⟨pointIdxStar R.m, pepPointFamily_star v_pd u_pd⟩) hg_adm hor
  refine ⟨G_pd, hpd, hfeas, ?_⟩
  rw [hobj, regretAgainst_def]; refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hgu : inner ℝ (pdG R t) (pdU R) = 0 := by
    rw [pdG, EuclideanSpace.inner_single_left, conj_trivial, one_mul, pdU,
      eSingle_apply_ne (castAdd_ne_natAdd t _)]
  have hgv r : inner ℝ (pdG R t) (pdV R r) = 0 := by
    rw [pdG, EuclideanSpace.inner_single_left, conj_trivial, one_mul, (pdV_coords R r).1 t]
  simp only [g_pd, v_pd, u_pd, inner_sub_right, inner_sum, real_inner_smul_left,
    real_inner_smul_right, hgu, hgv, mul_zero, Finset.sum_const_zero, sub_zero]

end FullRankZeroWitness

section FixedOracleRealization

private lemma mem_extremePoints_convexHull_simplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin m → E) (u : E)
    (hlin : LinearIndependent ℝ (Fin.snoc v u)) (j₀ : Fin (m + 2)) :
    pepPointFamily v u j₀ ∈ (convexHull ℝ (Set.range (pepPointFamily v u))).extremePoints ℝ := by
  classical
  let p : Fin (m + 2) → E := pepPointFamily v u; let q_pts : Fin (m + 1) → E := Fin.snoc v u
  have hsucc (k : Fin (m + 1)) : p k.succ = q_pts k := Fin.lastCases
    (by rw [← pointIdxStar_eq]; simp [p, q_pts])
    (fun r ↦ by rw [← pointIdxReply_eq]; simp [p, q_pts]) k
  have hp_inj : Function.Injective p := fun a b hab ↦ by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ka, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨kb, rfl⟩
    · rfl
    · rw [show p 0 = 0 from pepPointFamily_zero v u, hsucc kb] at hab
      exact absurd hab.symm (hlin.ne_zero kb)
    · rw [hsucc ka, show p 0 = 0 from pepPointFamily_zero v u] at hab
      exact absurd hab (hlin.ne_zero ka)
    · rw [hsucc ka, hsucc kb] at hab; exact congrArg Fin.succ (hlin.injective hab)
  have hexp x (hx : x ∈ convexHull ℝ (Set.range p)) :
      ∃ α : Fin (m + 2) → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) = 1 ∧ x = ∑ j, α j • p j := by
    rw [show Set.range p = ↑(Finset.univ.image p) by simp, Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    exact ⟨fun j ↦ w (p j), fun j ↦ hw0 (p j) (Finset.mem_image_of_mem p (Finset.mem_univ j)),
      (Finset.sum_image (fun a _ b _ h ↦ hp_inj h)).symm.trans hw1,
      hwx.symm.trans (Finset.sum_image (fun a _ b _ h ↦ hp_inj h))⟩
  rw [mem_extremePoints]; refine ⟨subset_convexHull ℝ _ ⟨j₀, rfl⟩, fun y hy z hz hyz ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hyz_eq⟩ := hyz
  obtain ⟨αy, hy0, hy1, rfl⟩ := hexp y hy; obtain ⟨αz, hz0, hz1, rfl⟩ := hexp z hz
  let δ : Fin (m + 2) → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hsum_succ (α : Fin (m + 2) → ℝ) :
      (∑ j : Fin (m + 2), α j • p j) = ∑ k : Fin (m + 1), α k.succ • q_pts k := by
    rw [Fin.sum_univ_succ, show p 0 = 0 from pepPointFamily_zero v u, smul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hsucc k]
  have hlin_eq :
      (∑ k : Fin (m + 1), (a * αy k.succ + b * αz k.succ - δ k.succ) • q_pts k) = 0 := by
    have hp0 : p j₀ = ∑ k : Fin (m + 1), δ k.succ • q_pts k := by
      rw [← hsum_succ δ, Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [δ, hj]) (by simp)]
      dsimp only [δ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
    simp_rw [sub_smul, add_smul, ← smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rw [← hsum_succ αy, ← hsum_succ αz, ← hp0, hyz_eq, sub_self]
  have hcoeff_succ (k : Fin (m + 1)) : a * αy k.succ + b * αz k.succ = δ k.succ :=
    sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hlin_eq k)
  have hcoeff : ∀ j : Fin (m + 2), a * αy j + b * αz j = δ j := by
    refine Fin.cases ?_ hcoeff_succ
    have hδ1 : (∑ j : Fin (m + 2), δ j) = 1 := by simp [δ]
    have hsum_eq : a * (∑ k : Fin (m + 1), αy k.succ) + b * (∑ k : Fin (m + 1), αz k.succ) =
        ∑ k : Fin (m + 1), δ k.succ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hcoeff_succ k
    rw [Fin.sum_univ_succ] at hy1 hz1 hδ1
    nlinarith [mul_add a (αy 0) (∑ k : Fin (m + 1), αy k.succ),
      mul_add b (αz 0) (∑ k : Fin (m + 1), αz k.succ)]
  have hzero (j : Fin (m + 2)) (hj : j ≠ j₀) : αy j = 0 ∧ αz j = 0 := by
    have h := hcoeff j; simp only [δ, hj, ↓reduceIte] at h
    have hyj := hy0 j; have hzj := hz0 j; exact ⟨by nlinarith, by nlinarith⟩
  have hpt_eq (α : Fin (m + 2) → ℝ) (h1 : (∑ j, α j) = 1) (hz : ∀ j ≠ j₀, α j = 0) :
      (∑ j, α j • p j) = p j₀ := by
    have hα : α j₀ = 1 := by rw [← h1, Finset.sum_eq_single j₀ (fun j _ hj ↦ hz j hj) (by simp)]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hz j hj, zero_smul]) (by simp), hα, one_smul]
  exact ⟨hpt_eq αy hy1 fun j hj ↦ (hzero j hj).1, hpt_eq αz hz1 fun j hj ↦ (hzero j hj).2⟩

private lemma pepPrimalFeasible_cholesky_realization {T : ℕ} (R : ReducedScheme T)
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ}
    (hG_pd : G.PosDef) (hG_feas : IsPepPrimalFeasible R G) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (v : Fin R.m → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (u : EuclideanSpace ℝ (Fin (T + (R.m + 1)))),
      LinearIndependent ℝ (pepVecFamily R g v u) ∧ IsAdmissibleGradientSeq 1 g ∧
      IsAdmissibleDomain 1 (convexHull ℝ (Set.range (pepPointFamily v u))) ∧
      (∀ (r : Fin R.m) (j : Fin (R.m + 2)),
        inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) (v r) ≤
        inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k)
          (pepPointFamily v u j)) ∧
      regretAgainst g (fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r) u = pepPrimalObj R G := by
  let L := hG_pd.posSemidef.choleskyLower
  let vec : Fin (T + (R.m + 1)) → EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ L i j)
  let g : Fin T → _ := fun t ↦ vec (Fin.castAdd (R.m + 1) t)
  let v : Fin R.m → _ := fun r ↦ vec (Fin.natAdd T r.castSucc)
  let u := vec (Fin.natAdd T (Fin.last R.m))
  have hvec : pepVecFamily R g v u = vec := by
    ext i a; refine Fin.addCases (fun t ↦ ?_) (Fin.lastCases ?_ fun r ↦ ?_) i <;> simp [g, v, u]
  have hgram : pepGramMatrix R g v u = G := by
    ext i j; rw [pepGramMatrix_apply, hvec, PiLp.inner_apply,
      ← Matrix.PosSemidef.transpose_choleskyLower_mul_self hG_pd.posSemidef, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [vec, L, Matrix.transpose_apply, mul_comm]
  have hlin : LinearIndependent ℝ (pepVecFamily R g v u) := by
    have hgram' : Matrix.gram ℝ (pepVecFamily R g v u) = G := by
      ext i j; simpa [pepGramMatrix_apply] using congrFun (congrFun hgram i) j
    exact Matrix.posDef_gram_iff_linearIndependent.mp (hgram' ▸ hG_pd)
  have hdot (w₁ w₂ : Fin (T + (R.m + 1)) → ℝ) :
      w₁ ⬝ᵥ (G *ᵥ w₂) = inner ℝ (∑ i, w₁ i • vec i) (∑ j, w₂ j • vec j) := by
    rw [sum_inner]; simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show inner ℝ (vec i) (vec j) = G i j from by rw [← hgram, pepGramMatrix_apply, hvec]]
      ring
  have hpt : ∀ j : Fin (R.m + 2),
      (∑ k : Fin (R.m + 1), pointBasisVec R.m j k • vec (Fin.natAdd T k)) =
        pepPointFamily v u j :=
    Fin.cases (by simp) (Fin.lastCases (by rw [← pointIdxStar_eq]; simp [u])
      fun r ↦ by rw [← pointIdxReply_eq]; simp [v])
  have hiota (z : Fin (R.m + 1) → ℝ) :
      (∑ i, pepIota R z i • vec i) = ∑ k, z k • vec (Fin.natAdd T k) := by
    rw [Fin.sum_univ_add (a := T)]; simp
  have hvrt (r : Fin R.m) :
      (∑ i, pepVartheta R r i • vec i) = (∑ t, R.E r t • g t) + ∑ k, R.B r k • v k := by
    rw [Fin.sum_univ_add (a := T)]; simp [Fin.sum_univ_castSucc, g, v]
  obtain ⟨_, hg_b, hd_b, ho_b⟩ := isPepPrimalFeasible_iff_blocks.mp hG_feas
  refine ⟨g, v, u, hlin, fun t ↦ ?_, isAdmissibleDomain_pepPointHull v u fun i j ↦ ?_,
      fun r j ↦ ?_, ?_⟩
  · have hsq : ‖g t‖ ^ 2 = G (Fin.castAdd (R.m + 1) t) (Fin.castAdd (R.m + 1) t) := by
      rw [← real_inner_self_eq_norm_sq, ← hgram, pepGramMatrix_apply, pepVecFamily_castAdd]
    nlinarith [norm_nonneg (g t), hsq ▸ hg_b t]
  · have hd_ev (a b : Fin (R.m + 2)) :
        ‖pepPointFamily v u a - pepPointFamily v u b‖ ^ 2 =
          (pointBasisVec R.m a - pointBasisVec R.m b) ⬝ᵥ
            ((Matrix.of fun k₁ k₂ ↦ G (Fin.natAdd T k₁) (Fin.natAdd T k₂)) *ᵥ
              (pointBasisVec R.m a - pointBasisVec R.m b)) := by
      have hiota_sub : pepIota R (pointBasisVec R.m a - pointBasisVec R.m b) ⬝ᵥ
          (G *ᵥ pepIota R (pointBasisVec R.m a - pointBasisVec R.m b)) =
          (pointBasisVec R.m a - pointBasisVec R.m b) ⬝ᵥ
            ((Matrix.of fun k₁ k₂ ↦ G (Fin.natAdd T k₁) (Fin.natAdd T k₂)) *ᵥ
              (pointBasisVec R.m a - pointBasisVec R.m b)) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_add (a := T)]
      rw [← hiota_sub, hdot, hiota, ← real_inner_self_eq_norm_sq]
      congr 1 <;> simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hpt]
    rcases lt_trichotomy i j with h | rfl | h
    · exact hd_ev i j ▸ hd_b i j h
    · simp
    · rw [norm_sub_rev]; exact hd_ev j i ▸ hd_b j i h
  · by_cases hj : j = pointIdxReply r
    · subst hj; simp
    · have ho_ev := hdot (pepVartheta R r)
        (pepIota R (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j))
      rw [hvrt, hiota] at ho_ev
      simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hpt, pepPointFamily_reply] at ho_ev
      have hle := ho_ev ▸ ho_b r j hj; rw [inner_sub_right] at hle; linarith
  · rw [pepPrimalObj_eq_frobenius R hG_feas.isSymm, regretAgainst_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Fin.sum_univ_castSucc]
    have hgt k : inner ℝ (g t) (vec k) = G (Fin.castAdd (R.m + 1) t) k := by
      rw [← hgram, pepGramMatrix_apply, hvec]
    simp only [pepH_castSucc, pepH_last, inner_sub_right, inner_sum, real_inner_smul_right,
      show ∀ r, inner ℝ (g t) (v r) = G (Fin.castAdd (R.m + 1) t) (Fin.natAdd T r.castSucc) from
        fun r ↦ hgt (Fin.natAdd T r.castSucc),
      show inner ℝ (g t) u = G (Fin.castAdd (R.m + 1) t) (Fin.natAdd T (Fin.last R.m)) from
        hgt (Fin.natAdd T (Fin.last R.m))]
    ring

/-- **Lemma `\ref{app-lem-fixed-oracle}` (Fixed-oracle realization)**:
for every fixed schedule `S : FixedSchedule T` and `ω ∈ (0, 1)`, letting `R := canonicalize S`,
there exist a convex compact domain `C` of diameter at most `1` in `EuclideanSpace ℝ (Fin N)`
(`N := T + (R.m + 1)`), a fixed deterministic vertex-valued exact linear minimization oracle
`oracle` on `C` invariant under positive rescaling, and a `1`-bounded gradient sequence `g`
such that `S` and `R` produce identical decisions (and matching outputs via `canonicalizeAlias S`)
with regret at least `(1 - ω) * pepPrimalValue R`. -/
theorem lemma_fixed_oracle_realization {T : ℕ} (S : FixedSchedule T)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    let R := canonicalize S
    ∃ (C : Set (EuclideanSpace ℝ (Fin (T + (R.m + 1)))))
      (oracle : EuclideanSpace ℝ (Fin (T + (R.m + 1))) →
        EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (g : Fin T → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (v : Fin R.m → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (u : EuclideanSpace ℝ (Fin (T + (R.m + 1)))),
      C = convexHull ℝ (Set.range (pepPointFamily v u)) ∧
      (∀ j : Fin (R.m + 2), pepPointFamily v u j ∈ C.extremePoints ℝ) ∧
      IsAdmissibleDomain 1 C ∧ (0 : EuclideanSpace ℝ (Fin (T + (R.m + 1)))) ∈ C ∧
      IsExactLMO C oracle ∧ IsPosScalingInvariant oracle ∧
      (∀ q, oracle q ∈ Set.range (pepPointFamily v u)) ∧ IsAdmissibleGradientSeq 1 g ∧
      R.runOutputs 0 g oracle = v ∧
      (∀ s : Fin (T - 1),
        S.runOutputs 0 g oracle s = R.runOutputs 0 g oracle (canonicalizeAlias S s)) ∧
      (∀ t : Fin T, S.runDecision 0 g oracle t = R.runDecision 0 g oracle t) ∧
      (1 - ω) * pepPrimalValue R ≤ regret g (R.runDecision 0 g oracle) C ∧
      (1 - ω) * pepPrimalValue R ≤ regret g (S.runDecision 0 g oracle) C := by
  classical
  intro R
  obtain ⟨G_opt, hG_opt_feas, hG_opt_val, _⟩ := exists_pepPrimalOptimal R
  obtain ⟨G_pd, hG_pd_pd, hG_pd_feas, hG_pd_zero⟩ := lemma_pd_witness R
  let G_hat := (1 - ω) • G_opt + ω • G_pd
  have hG_hat_pd : G_hat.PosDef := Matrix.PosDef.posSemidef_add
    (hG_opt_feas.posSemidef.smul (sub_pos.mpr hω1).le) (hG_pd_pd.smul hω0)
  have hG_hat_feas : IsPepPrimalFeasible R G_hat := isPepPrimalFeasible_iff.mpr
    ⟨hG_hat_pd.posSemidef, fun l ↦ by
      simp only [G_hat, Matrix.symmTraceInner_add_right, Matrix.symmTraceInner_smul_right]
      nlinarith [(isPepPrimalFeasible_iff.mp hG_opt_feas).2 l,
        (isPepPrimalFeasible_iff.mp hG_pd_feas).2 l]⟩
  have hG_hat_val : pepPrimalObj R G_hat = (1 - ω) * pepPrimalValue R := by
    simp only [G_hat, pepPrimalObj_def, Matrix.symmTraceInner_add_right,
      Matrix.symmTraceInner_smul_right]
    rw [← pepPrimalObj_def, ← pepPrimalObj_def, hG_opt_val, hG_pd_zero, mul_zero, add_zero]
  obtain ⟨g, v, u, hlin, hg_adm, hC_adm, hor_pts, hreg_eq⟩ :=
    pepPrimalFeasible_cholesky_realization R hG_hat_pd hG_hat_feas
  let E := EuclideanSpace ℝ (Fin (T + (R.m + 1)))
  let C : Set E := convexHull ℝ (Set.range (pepPointFamily v u))
  let q_actual : Fin R.m → E := fun r ↦
    (∑ t : Fin T, R.E r t • g t) + ∑ j : Fin R.m, R.B r j • v j
  have hray_unique (r₁ r₂ : Fin R.m) (c : ℝ) (hc : 0 < c)
      (hq : q_actual r₂ = c • q_actual r₁) : r₁ = r₂ := by
    by_contra hne
    have hvrt r : q_actual r =
        ∑ i : Fin (T + (R.m + 1)), pepVartheta R r i • pepVecFamily R g v u i := by
      rw [Fin.sum_univ_add (a := T)]; simp [q_actual, Fin.sum_univ_castSucc]
    have hsum0 : (∑ i : Fin (T + (R.m + 1)),
        (pepVartheta R r₂ i - c * pepVartheta R r₁ i) • pepVecFamily R g v u i) = 0 := by
      simp_rw [sub_smul, ← smul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hvrt, hq,
        sub_self]
    have hcoeff i : pepVartheta R r₂ i = c * pepVartheta R r₁ i :=
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hsum0 i)
    exact R.no_pos_multiple r₁ r₂ hne c hc
      ⟨fun t ↦ by simpa using hcoeff (Fin.castAdd (R.m + 1) t),
       fun j ↦ by simpa using hcoeff (Fin.natAdd T j.castSucc)⟩
  let rayPred : E → Prop := fun q ↦ ∃ (r : Fin R.m) (c : ℝ), 0 < c ∧ q = c • q_actual r
  let oracle : E → E := fun q ↦
    if h : rayPred q then v h.choose else leastIndexLMO (pepPointFamily v u) q
  have hor_ray (r : Fin R.m) (c : ℝ) (hc : 0 < c) : oracle (c • q_actual r) = v r := by
    have h : rayPred (c • q_actual r) := ⟨r, c, hc, rfl⟩
    dsimp only [oracle]; rw [dite_eq_left h]; obtain ⟨c', hc', hq'⟩ := h.choose_spec
    exact congrArg v (hray_unique h.choose r (c⁻¹ * c') (mul_pos (inv_pos.mpr hc) hc')
      (by rw [mul_smul, ← hq', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]))
  have hor_exact : IsExactLMO C oracle := fun q ↦ by
    by_cases h : rayPred q
    · dsimp only [oracle]; rw [dite_eq_left h]; obtain ⟨c, hc, hq⟩ := h.choose_spec
      refine ⟨subset_convexHull ℝ _ ⟨pointIdxReply h.choose, pepPointFamily_reply v u _⟩,
        fun w hw ↦ ?_⟩
      have hmin_pt := inner_le_convexHull (by rintro _ ⟨j, rfl⟩; exact hor_pts h.choose j) w hw
      have hl : inner ℝ q (v h.choose) = c * inner ℝ (q_actual h.choose) (v h.choose) := by
        rw [← real_inner_smul_left]; exact congrArg (inner ℝ · (v h.choose)) hq
      have hr : c * inner ℝ (q_actual h.choose) w = inner ℝ q w := by
        rw [← real_inner_smul_left]; exact congrArg (inner ℝ · w) hq.symm
      rw [hl, ← hr]; exact mul_le_mul_of_nonneg_left hmin_pt hc.le
    · dsimp only [oracle]; rw [dite_eq_right h]
      exact isExactLMO_leastIndexLMO (pepPointFamily v u) q
  have hor_scale : IsPosScalingInvariant oracle := by
    rw [isPosScalingInvariant_iff]; intro c q hc
    have hiff : rayPred (c • q) ↔ rayPred q := ⟨
      fun ⟨r, c', hc', hq⟩ ↦ ⟨r, c⁻¹ * c', mul_pos (inv_pos.mpr hc) hc', by
        rw [mul_smul, ← hq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩,
      fun ⟨r, c', hc', hq⟩ ↦ ⟨r, c * c', mul_pos hc hc', by rw [hq, smul_smul]⟩⟩
    by_cases h : rayPred q
    · have hcq : rayPred (c • q) := hiff.mpr h
      dsimp only [oracle]; rw [dite_eq_left hcq, dite_eq_left h]
      obtain ⟨c₁, hc₁, hq₁⟩ := h.choose_spec; obtain ⟨c₂, hc₂, hq₂⟩ := hcq.choose_spec
      have heq : q_actual hcq.choose = (c₂⁻¹ * (c * c₁)) • q_actual h.choose := by
        calc q_actual hcq.choose = c₂⁻¹ • (c₂ • q_actual hcq.choose) := by
              rw [smul_smul, inv_mul_cancel₀ hc₂.ne', one_smul]
          _ = c₂⁻¹ • (c • q) := by rw [← hq₂]
          _ = c₂⁻¹ • (c • (c₁ • q_actual h.choose)) := by nth_rw 1 [hq₁]
          _ = (c₂⁻¹ * (c * c₁)) • q_actual h.choose := by rw [smul_smul, smul_smul, mul_assoc]
      exact congrArg v (hray_unique h.choose hcq.choose (c₂⁻¹ * (c * c₁))
        (mul_pos (inv_pos.mpr hc₂) (mul_pos hc hc₁)) heq).symm
    · have hcq : ¬ rayPred (c • q) := fun h' ↦ h (hiff.mp h')
      dsimp only [oracle]; rw [dite_eq_right hcq, dite_eq_right h]
      exact (leastIndexLMO_posScalingInvariant (pepPointFamily v u)).smul hc q
  have hor_vtx q : oracle q ∈ Set.range (pepPointFamily v u) := by
    dsimp [oracle]; split_ifs
    · exact ⟨pointIdxReply _, pepPointFamily_reply v u _⟩
    · exact ⟨leastMinIdx (pepPointFamily v u) q, rfl⟩
  have hlin_pts : LinearIndependent ℝ (Fin.snoc v u) := by
    have hcomp : Fin.snoc v u = pepVecFamily R g v u ∘ Fin.natAdd T := by
      ext k a; refine Fin.lastCases ?_ (fun r ↦ ?_) k <;> simp
    rw [hcomp]; exact hlin.comp (Fin.natAdd T) fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega)
  have hrun_out : R.runOutputs 0 g oracle = v := by
    ext r a
    suffices h : ∀ n : ℕ, ∀ r : Fin R.m, r.1 < n → R.runOutputs 0 g oracle r = v r from
      congrArg (fun x : E ↦ x a) (h R.m r r.2)
    intro n; induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr; rw [R.runOutputs_apply]
      have hq_eq : R.runQuery 0 g oracle r = (1 : ℝ) • q_actual r := by
        rw [one_smul, R.runQuery_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjr : j.1 < r.1
        · rw [ih j (by omega), sub_zero]
        · rw [R.B_causal r j (by omega), zero_smul, zero_smul]
      rw [hq_eq, hor_ray r 1 one_pos]
  have hrun_dec : R.runDecision 0 g oracle = fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r := by
    ext t a; rw [R.runDecision_def, zero_add, hrun_out]; simp only [sub_zero]
  have hreg_R : (1 - ω) * pepPrimalValue R ≤ regret g (R.runDecision 0 g oracle) C := by
    rw [← hG_hat_val, ← hreg_eq, ← hrun_dec]
    exact regretAgainst_le_regret g (R.runDecision 0 g oracle) hC_adm.2.1
      (subset_convexHull ℝ _ ⟨pointIdxStar R.m, pepPointFamily_star v u⟩)
  have hdec_eq t : S.runDecision 0 g oracle t = R.runDecision 0 g oracle t :=
    canonicalize_decisions_eq S 0 g oracle hor_scale t
  have hreg_S : (1 - ω) * pepPrimalValue R ≤ regret g (S.runDecision 0 g oracle) C := by
    have heq : S.runDecision 0 g oracle = R.runDecision 0 g oracle := funext hdec_eq; rwa [heq]
  exact ⟨C, oracle, g, v, u, rfl, fun j ↦ mem_extremePoints_convexHull_simplex v u hlin_pts j,
    hC_adm, subset_convexHull ℝ _ ⟨0, pepPointFamily_zero v u⟩, hor_exact, hor_scale, hor_vtx,
    hg_adm, hrun_out, fun s ↦ canonicalize_outputs_eq S 0 g oracle hor_scale s, hdec_eq, hreg_R,
    hreg_S⟩

end FixedOracleRealization

section NonVacuity

/-- **Joint non-vacuity sanity check on `tunedSchedule 3 1 1`**:
verifies that for `S := tunedSchedule 3 1 1` and `R := canonicalize S`, the horizon `T = 3 ≥ 2`,
the SDP lower bound `schedule_sdp_lower_bound`, strict positivity `√3 ≤ temporalBound R ≤ V`,
and `lemma_fixed_oracle_realization` at `ω = 1 / 2` all hold jointly with strictly positive
realized regret `√3 / 2 ≤ regret`. -/
theorem tunedSchedule_nonvacuous_example :
    let S : FixedSchedule 3 := tunedSchedule 3 1 1
    let R : ReducedScheme 3 := canonicalize S
    max (totalRowNorm R / Real.sqrt 2) (temporalBound R) ≤ pepPrimalValue R ∧
    Real.sqrt 3 ≤ temporalBound R ∧
    0 < pepPrimalValue R ∧
    ∃ (C : Set (EuclideanSpace ℝ (Fin (3 + (R.m + 1)))))
      (oracle : EuclideanSpace ℝ (Fin (3 + (R.m + 1))) →
        EuclideanSpace ℝ (Fin (3 + (R.m + 1))))
      (g : Fin 3 → EuclideanSpace ℝ (Fin (3 + (R.m + 1)))),
      IsAdmissibleDomain 1 C ∧
      (0 : EuclideanSpace ℝ (Fin (3 + (R.m + 1)))) ∈ C ∧
      IsExactLMO C oracle ∧
      IsPosScalingInvariant oracle ∧
      IsAdmissibleGradientSeq 1 g ∧
      (∀ t : Fin 3, S.runDecision 0 g oracle t = R.runDecision 0 g oracle t) ∧
      (1 / 2 : ℝ) * max (totalRowNorm R / Real.sqrt 2) (temporalBound R) ≤
        regret g (S.runDecision 0 g oracle) C ∧
      Real.sqrt 3 / 2 ≤ regret g (S.runDecision 0 g oracle) C ∧
      0 < regret g (S.runDecision 0 g oracle) C := by
  intro S R
  have hsdp := schedule_sdp_lower_bound (by omega) R
  have hsqrt : Real.sqrt 3 ≤ temporalBound R := by simpa using sqrt_le_temporalBound R
  have hV_pos : 0 < pepPrimalValue R :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt)
      ((le_max_right _ _).trans hsdp)
  obtain ⟨C, oracle, g, _, _, _, _, hC_adm, h0C, hor_exact, hor_scale, _, hg_adm,
      _, _, hdec_eq, _, hreg_S⟩ :=
    lemma_fixed_oracle_realization S (ω := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hreg_max : (1 / 2 : ℝ) * max (totalRowNorm R / Real.sqrt 2) (temporalBound R) ≤
      regret g (S.runDecision 0 g oracle) C := by
    calc (1 / 2 : ℝ) * max (totalRowNorm R / Real.sqrt 2) (temporalBound R)
        ≤ (1 / 2 : ℝ) * pepPrimalValue R := mul_le_mul_of_nonneg_left hsdp (by norm_num)
      _ = (1 - (1 / 2 : ℝ)) * pepPrimalValue R := by norm_num
      _ ≤ regret g (S.runDecision 0 g oracle) C := hreg_S
  have hreg_sqrt : Real.sqrt 3 / 2 ≤ regret g (S.runDecision 0 g oracle) C := by
    have h2 : (1 / 2 : ℝ) * temporalBound R ≤
        (1 / 2 : ℝ) * max (totalRowNorm R / Real.sqrt 2) (temporalBound R) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    linarith
  exact ⟨hsdp, hsqrt, hV_pos, C, oracle, g, hC_adm, h0C, hor_exact, hor_scale, hg_adm,
    hdec_eq, hreg_max, hreg_sqrt, lt_of_lt_of_le (by positivity) hreg_sqrt⟩

end NonVacuity

end Papers.arxiv_2609_38375
