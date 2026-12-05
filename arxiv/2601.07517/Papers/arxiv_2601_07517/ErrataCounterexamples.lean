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

public import Papers.arxiv_2601_07517.HyperbolicAndContinuity

import Mathlib.Analysis.Convex.Hull

/-!
# Counterexamples for Source Statement Discrepancies

This module formalizes explicit counterexamples on `X = ℝ` with the positive cone
`K = ProperCone.positive ℝ ℝ = [0, ∞)` disproving three un-repaired verbatim statements in
Marius Durea and Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"*
(`arXiv:2601.07517v1`).

## Main declarations

- `erratum_cor_inf_pos_rho_counterexample`: disproves the strict `ρ > 0` inequality in
  `cor_inf` (iv) using `A = [0, ∞)`.
- `erratum_prop_canc_sol_counterexample`: disproves the open-cone cancellation statement
  `prop_canc_sol` using `A = {0}`, `B = {0}`, and `C = (0, 1)`.
- `erratum_rmk3_sign_counterexample`: disproves the negative-polar sign `(rec tilde A)⁻` in
  `rmk3` using `A = [0, ∞)`.

## Source correspondence

- `Durea_Stamate_db_arxiv.tex:707-715`:
  `erratum_cor_inf_pos_rho_counterexample`.
- `Durea_Stamate_db_arxiv.tex:949-961`:
  `erratum_prop_canc_sol_counterexample`.
- `Durea_Stamate_db_arxiv.tex:567-576`:
  `erratum_rmk3_sign_counterexample`.

## Formalization Notes

All three theorems witness verified statement discrepancies in `arXiv:2601.07517v1` on the
canonical intended-domain carrier `X = ℝ` with `K = ProperCone.positive ℝ ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology
open scoped Pointwise

private lemma coe_positive_real :
    (ProperCone.positive ℝ ℝ : Set ℝ) = Set.Ici (0 : ℝ) := by
  ext x
  simp

private lemma interior_positive_real :
    interior (ProperCone.positive ℝ ℝ : Set ℝ) = Set.Ioi (0 : ℝ) := by
  rw [coe_positive_real, interior_Ici]

private lemma id_mem_strongDual_positive_real :
    ContinuousLinearMap.id ℝ ℝ ∈ (ProperCone.positive ℝ ℝ).strongDual := by
  rw [ProperCone.mem_strongDual]
  intro x hx
  simpa using hx

private lemma mFun_positive_real_eq_zero {f : StrongDual ℝ ℝ}
    (hf : f ∈ (ProperCone.positive ℝ ℝ).strongDual) :
    mFun (Set.Ici (0 : ℝ)) f = (0 : EReal) := by
  refine le_antisymm ?_ ?_
  · simpa using mFun_le_apply (xStar := f) (a := (0 : ℝ)) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  · rw [← EReal.coe_zero, coe_le_mFun_iff]
    intro a ha
    exact hf (ProperCone.mem_positive.mpr ha)

private lemma mFun_Ici_zero_neg_id :
    mFun (Set.Ici (0 : ℝ)) (-ContinuousLinearMap.id ℝ ℝ) = ⊥ := by
  by_contra hne
  obtain ⟨m, hm⟩ := mFun_ne_bot_iff_bddBelow.mp hne
  let y : ℝ := max 0 (1 - m)
  have hy : y ∈ Set.Ici (0 : ℝ) := le_max_left 0 (1 - m)
  have hle : m ≤ (-ContinuousLinearMap.id ℝ ℝ) y := hm ⟨y, hy, rfl⟩
  change m ≤ -y at hle
  have hy1 : 1 - m ≤ y := le_max_right 0 (1 - m)
  linarith

/-- **Erratum 1 counterexample (`cor_inf` (iv))**: On `X = ℝ` with `K = ProperCone.positive ℝ ℝ`
and `A = [0, ∞)`, `A` is nonempty and satisfies all five remaining assertions `(i)`, `(ii)`,
`(iii)`, `(v)`, and `(vi)` of the Banach-space continuity corollary, yet there is no strictly
positive `ρ > 0` satisfying `(ρ * ‖x*‖ : EReal) ≤ mFun A x*` for all `x* ∈ K⁺`. -/
theorem erratum_cor_inf_pos_rho_counterexample :
    let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let A : Set ℝ := Set.Ici (0 : ℝ)
    A.Nonempty ∧
      (∃ B : Set ℝ, IsCompact B ∧ A = B + (K : Set ℝ)) ∧
      ContinuousOn (fun w : WeakDual ℝ ℝ ↦ mFun A w.toStrongDual)
        (StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ ℝ))) ∧
      (∀ (u : ℕ → StrongDual ℝ ℝ) (x : StrongDual ℝ ℝ),
        (∀ n, u n ∈ K.strongDual) → x ∈ K.strongDual →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x)) →
        Tendsto (fun n ↦ mFun A (u n)) atTop (𝓝 (mFun A x))) ∧
      IsConeBounded K A ∧
      (∀ xStar ∈ K.strongDual, mFun A xStar ≠ ⊥ ∧ mFun A xStar ≠ ⊤) ∧
      ¬ (∃ ρ : ℝ, 0 < ρ ∧ ∀ xStar ∈ K.strongDual,
        ((ρ * ‖xStar‖ : ℝ) : EReal) ≤ mFun A xStar) := by
  dsimp only
  have hAne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
  have h_i : ∃ B : Set ℝ, IsCompact B ∧
      Set.Ici (0 : ℝ) = B + (ProperCone.positive ℝ ℝ : Set ℝ) := by
    refine ⟨{0}, isCompact_singleton, ?_⟩
    rw [coe_positive_real]
    ext x
    simp
  have h_ii : ContinuousOn (fun w : WeakDual ℝ ℝ ↦ mFun (Set.Ici (0 : ℝ)) w.toStrongDual)
      (StrongDual.toWeakDual '' ((ProperCone.positive ℝ ℝ).strongDual : Set (StrongDual ℝ ℝ))) := by
    refine (continuousOn_const (c := (0 : EReal))).congr ?_
    rintro w ⟨f, hf, rfl⟩
    exact mFun_positive_real_eq_zero hf
  have h_iii : ∀ (u : ℕ → StrongDual ℝ ℝ) (x : StrongDual ℝ ℝ),
      (∀ n, u n ∈ (ProperCone.positive ℝ ℝ).strongDual) →
      x ∈ (ProperCone.positive ℝ ℝ).strongDual →
      Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x)) →
      Tendsto (fun n ↦ mFun (Set.Ici (0 : ℝ)) (u n)) atTop
        (𝓝 (mFun (Set.Ici (0 : ℝ)) x)) :=
    (cor_inf (ProperCone.positive ℝ ℝ) hAne).1 h_i
  have h_v : IsConeBounded (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)) := by
    rw [isConeBounded_iff]
    refine ⟨0, le_rfl, fun a ha ↦ ⟨0, by simp, a, ?_, zero_add a⟩⟩
    rwa [SetLike.mem_coe, ProperCone.mem_positive]
  have h_vi : ∀ xStar ∈ (ProperCone.positive ℝ ℝ).strongDual,
      mFun (Set.Ici (0 : ℝ)) xStar ≠ ⊥ ∧ mFun (Set.Ici (0 : ℝ)) xStar ≠ ⊤ :=
    (cor_inf (ProperCone.positive ℝ ℝ) hAne).2.2.2 h_v
  have hnot_iv : ¬ (∃ ρ : ℝ, 0 < ρ ∧ ∀ xStar ∈ (ProperCone.positive ℝ ℝ).strongDual,
      ((ρ * ‖xStar‖ : ℝ) : EReal) ≤ mFun (Set.Ici (0 : ℝ)) xStar) := by
    rintro ⟨ρ, hρ_pos, hρ⟩
    have hle := hρ (ContinuousLinearMap.id ℝ ℝ) id_mem_strongDual_positive_real
    rw [mFun_positive_real_eq_zero id_mem_strongDual_positive_real,
      ContinuousLinearMap.norm_id, mul_one, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    linarith
  exact ⟨hAne, h_i, h_ii, h_iii, h_v, h_vi, hnot_iv⟩

/-- **Erratum 2 counterexample (`prop_canc_sol`)**: On `X = ℝ` with `K = ProperCone.positive ℝ ℝ`,
taking `A = {0}`, `B = {0}`, and `C = (0, 1)` satisfies all hypotheses of the open-cone
cancellation proposition (`A`, `B`, `C` nonempty, `int K` nonempty, `A` and `C` dually `K`-bounded,
and `A + C ⊆ C + B + int K`), while `A ⊆ convexHull ℝ B + int K` fails. -/
theorem erratum_prop_canc_sol_counterexample :
    let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let A : Set ℝ := ({0} : Set ℝ)
    let B : Set ℝ := ({0} : Set ℝ)
    let C : Set ℝ := Set.Ioo (0 : ℝ) 1
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      (interior (K : Set ℝ)).Nonempty ∧
      IsDuallyConeBounded K A ∧ IsDuallyConeBounded K C ∧
      A + C ⊆ C + B + interior (K : Set ℝ) ∧
      ¬ (A ⊆ convexHull ℝ B + interior (K : Set ℝ)) := by
  dsimp only
  refine ⟨Set.singleton_nonempty 0, Set.singleton_nonempty 0, ⟨1 / 2, by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [interior_positive_real]
    exact ⟨1, zero_lt_one⟩
  · intro xStar _
    refine ⟨xStar 0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
  · intro xStar hxStar
    refine ⟨0, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hxStar (ProperCone.mem_positive.mpr hc.1.le)
  · rintro _ ⟨a, ha, c, hc, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    refine ⟨c / 2 + 0, ⟨c / 2, ⟨half_pos hc.1, by linarith [hc.2]⟩, 0, rfl, rfl⟩, c / 2, ?_, ?_⟩
    · rw [interior_positive_real]
      exact Set.mem_Ioi.mpr (half_pos hc.1)
    · change (c / 2 + 0) + c / 2 = 0 + c
      ring
  · intro hsub
    obtain ⟨b, hb, k, hk, hbk⟩ := hsub (Set.mem_singleton (0 : ℝ))
    rw [convexHull_singleton, Set.mem_singleton_iff] at hb
    rw [interior_positive_real, Set.mem_Ioi] at hk
    linarith

/-- **Erratum 3 counterexample (`rmk3` polar sign)**: On `X = ℝ` with `K = ProperCone.positive ℝ ℝ`
and `A = [0, ∞)`, one has `tilde K A = [0, ∞)`, `rec (tilde K A) = K`, and
`IsHyperbolic (tilde K A)`, yet `mFun (tilde K A)` is neither bounded below on bounded subsets of
`(rec (tilde K A))⁻` nor continuous within `(rec (tilde K A))⁻` at `0`. -/
theorem erratum_rmk3_sign_counterexample :
    let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let A : Set ℝ := Set.Ici (0 : ℝ)
    let R : ProperCone ℝ ℝ := recProperCone (isClosed_tilde K A)
    A.Nonempty ∧
      tilde K A = Set.Ici (0 : ℝ) ∧
      (Set.recessionCone ℝ (tilde K A) : Set ℝ) = (K : Set ℝ) ∧
      IsHyperbolic (tilde K A) ∧
      ¬ (∀ S ⊆ (negDualCone R : Set (StrongDual ℝ ℝ)),
          Bornology.IsBounded S → ∃ ρ : ℝ, ∀ f ∈ S, (ρ : EReal) ≤ mFun (tilde K A) f) ∧
      ¬ ContinuousWithinAt (mFun (tilde K A))
          (negDualCone R : Set (StrongDual ℝ ℝ)) 0 := by
  dsimp only
  have hAne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
  have htilde : tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := by
    have hK_eq : (ProperCone.positive ℝ ℝ : Set ℝ) = Set.Ici (0 : ℝ) := coe_positive_real
    have hadd : Set.Ici (0 : ℝ) + (ProperCone.positive ℝ ℝ : Set ℝ) =
        (ProperCone.positive ℝ ℝ : Set ℝ) := by
      rw [← hK_eq]
      refine Subset.antisymm ?_
        fun x hx ↦ ⟨x, hx, 0, (ProperCone.positive ℝ ℝ).zero_mem, add_zero x⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact (ProperCone.positive ℝ ℝ).add_mem hx hy
    rw [tilde_def, hadd, (ProperCone.positive ℝ ℝ).convex.convexHull_eq,
      (ProperCone.positive ℝ ℝ).isClosed.closure_eq, hK_eq]
  have hdu : IsDuallyConeBounded (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)) := by
    intro xStar hxStar
    refine ⟨0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hxStar (ProperCone.mem_positive.mpr ha)
  have hrec : (Set.recessionCone ℝ (tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ))) : Set ℝ) =
      (ProperCone.positive ℝ ℝ : Set ℝ) :=
    recessionCone_tilde_eq_of_isDuallyConeBounded (ProperCone.positive ℝ ℝ) hAne hdu
  have hhyp : IsHyperbolic (tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ))) := by
    rw [isHyperbolic_iff, hrec, htilde, coe_positive_real]
    exact ⟨0, le_rfl, fun x hx ↦ ⟨0, by simp, x, hx, zero_add x⟩⟩
  have hneg_id_mem : -ContinuousLinearMap.id ℝ ℝ ∈
      negDualCone (recProperCone (isClosed_tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)))) := by
    rw [mem_negDualCone]
    intro x hx
    have hxK : x ∈ (ProperCone.positive ℝ ℝ : Set ℝ) := by
      rw [← hrec]
      exact hx
    change -(x : ℝ) ≤ 0
    have hx0 : 0 ≤ x := ProperCone.mem_positive.mp hxK
    linarith
  have hnot_bdd : ¬ (∀ S ⊆ (negDualCone
      (recProperCone (isClosed_tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)))) :
        Set (StrongDual ℝ ℝ)),
      Bornology.IsBounded S → ∃ ρ : ℝ, ∀ f ∈ S,
        (ρ : EReal) ≤ mFun (tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ))) f) := by
    intro h
    let S : Set (StrongDual ℝ ℝ) :=
      (negDualCone (recProperCone
        (isClosed_tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)))) : Set (StrongDual ℝ ℝ)) ∩
        Metric.closedBall 0 1
    obtain ⟨ρ, hρ⟩ := h S Set.inter_subset_left
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    have hmemS : -ContinuousLinearMap.id ℝ ℝ ∈ S := by
      refine ⟨hneg_id_mem, ?_⟩
      simp [Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.norm_id]
    have hle := hρ (-ContinuousLinearMap.id ℝ ℝ) hmemS
    rw [htilde, mFun_Ici_zero_neg_id] at hle
    exact EReal.coe_ne_bot ρ (le_bot_iff.mp hle)
  have hnot_cont : ¬ ContinuousWithinAt
      (mFun (tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ))))
      (negDualCone (recProperCone
        (isClosed_tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)))) :
        Set (StrongDual ℝ ℝ)) 0 := by
    intro hcont
    have h0 : mFun (tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ))) (0 : StrongDual ℝ ℝ) =
        (0 : EReal) := by
      rw [htilde]
      exact mFun_positive_real_eq_zero (ProperCone.positive ℝ ℝ).strongDual.zero_mem
    rw [ContinuousWithinAt, h0] at hcont
    have hmem : Set.Ioi (-1 : EReal) ∈ 𝓝 (0 : EReal) :=
      isOpen_Ioi.mem_nhds (show ((-1 : ℝ) : EReal) < (0 : EReal) from
        EReal.coe_lt_coe_iff.mpr (by norm_num))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_inf_principal.mp (hcont hmem))
    let f : StrongDual ℝ ℝ := (δ / 2) • (-ContinuousLinearMap.id ℝ ℝ)
    have hf_ball : f ∈ Metric.ball (0 : StrongDual ℝ ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖(δ / 2) • (-ContinuousLinearMap.id ℝ ℝ)‖ < δ
      rw [norm_smul, norm_neg, ContinuousLinearMap.norm_id,
        Real.norm_of_nonneg (half_pos hδ_pos).le, mul_one]
      exact half_lt_self hδ_pos
    have hf_cone : f ∈ (negDualCone (recProperCone
        (isClosed_tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)))) :
        Set (StrongDual ℝ ℝ)) :=
      (negDualCone _).smul_mem hneg_id_mem (half_pos hδ_pos).le
    have hgt : (-1 : EReal) < mFun (tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ))) f :=
      hδ_ball hf_ball hf_cone
    have hy : 2 / δ ∈ tilde (ProperCone.positive ℝ ℝ) (Set.Ici (0 : ℝ)) := by
      rw [htilde, Set.mem_Ici]
      positivity
    have hle := mFun_le_apply (xStar := f) hy
    have hval : f (2 / δ) = -1 := by
      change (δ / 2) * (-(2 / δ)) = -1
      field_simp [hδ_pos.ne']
    rw [hval] at hle
    exact not_lt_of_ge hle hgt
  exact ⟨hAne, htilde, hrec, hhyp, hnot_bdd, hnot_cont⟩

end Papers.arxiv_2601_07517
