module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27266.Series

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unconditional Absolute Summability on $U_r$ and Depth-Two Harmonic Stuffle Formulas

This module establishes unconditional absolute summability of `mzfSeries`, `mzsfSeries`,
`mtfSeries`, and `mtsfSeries` on the open domain $U_r \subset \mathbb{C}^r$ (`mzfDomain r`),
bridges them to `MultipleZeta.multipleZeta` and `MultipleZeta.multipleZetaStar`, and proves the
depth-$2$ harmonic/stuffle product identities for $\zeta(s_1)\zeta(s_2)$ and $t(s_1)t(s_2)$.

## Main declarations

- `Papers.arxiv_2603_27266.summable_norm_mzsfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_mzsfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_norm_mzfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_mzfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_norm_mtsfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_mtsfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_norm_mtfSeries_of_mem`,
  `Papers.arxiv_2603_27266.summable_mtfSeries_of_mem`: unconditional absolute summability on
  $U_r$.
- `Papers.arxiv_2603_27266.mzfSeries_natCast_eq_multipleZeta`,
  `Papers.arxiv_2603_27266.mzsfSeries_natCast_eq_multipleZetaStar`: agreement with
  `MultipleZeta`.
- `Papers.arxiv_2603_27266.riemannZeta_mul_riemannZeta_eq_mzfSeries`,
  `Papers.arxiv_2603_27266.riemannZeta_mul_riemannZeta_eq_mzsfSeries`,
  `Papers.arxiv_2603_27266.mtfFun_mul_mtfFun_eq_mtfSeries`,
  `Papers.arxiv_2603_27266.mtfFun_mul_mtfFun_eq_mtsfSeries`: depth-$2$ harmonic stuffle
  identities.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`
(Section 1, lines 85–110):
- Summability on $U_r$ (lines 85–88, 96–106): `summable_*_of_mem`.
- Equations `\label{eq-Euler}` (lines 90–93) and `\label{eq-stuffle-star}` (lines 108–110):
  `riemannZeta_mul_riemannZeta_eq_mzfSeries`, `riemannZeta_mul_riemannZeta_eq_mzsfSeries`, and
  the analogous $t$-function formulas.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset

namespace Papers.arxiv_2603_27266

/-! ### Unconditional Absolute Summability on $U_r$ and Bridge to `MultipleZeta` -/

section Summability

private lemma norm_natCast_succ_cpow_inv_local (m : ℕ) (s : ℂ) :
    ‖((m + 1 : ℂ) ^ s)⁻¹‖ = ((m : ℝ) + 1) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcast : (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_inv, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le]

private lemma norm_natCast_cpow_inv {a : ℕ} (ha : 1 ≤ a) (s : ℂ) :
    ‖((a : ℂ) ^ s)⁻¹‖ = (a : ℝ) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hcast : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_inv, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le]

private lemma antitone_fin_snoc {k : ℕ} {p : Fin (k + 1) → ℕ} (hp : Antitone p) {m : ℕ}
    (hm : m ≤ p (Fin.last k)) : Antitone (Fin.snoc p m) := by
  intro i₁ i₂
  refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁ <;>
    refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · exact (not_le_of_gt (Fin.castSucc_lt_last i₂') hi).elim
  · rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact hm.trans (hp (Fin.le_last i₁'))
  · simp only [Fin.snoc_castSucc]
    exact hp (Fin.castSucc_le_castSucc_iff.mp hi)

private def antitoneSnocEquiv (k : ℕ) :
    {n : Fin (k + 2) → ℕ // Antitone n} ≃
      Σ p : {p : Fin (k + 1) → ℕ // Antitone p}, Fin (p.1 (Fin.last k) + 1) where
  toFun n :=
    ⟨⟨Fin.init n.1, fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩,
      ⟨n.1 (Fin.last (k + 1)),
        Nat.lt_succ_of_le (n.2 (Fin.castSucc_lt_last (Fin.last k)).le)⟩⟩
  invFun q :=
    ⟨Fin.snoc q.1.1 q.2.1, antitone_fin_snoc q.1.2 (Nat.le_of_lt_succ q.2.isLt)⟩
  left_inv n := Subtype.ext (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) i)
  right_inv q := by
    rcases q with ⟨p, m⟩
    have hval : Fin.init (Fin.snoc (α := fun _ ↦ ℕ) p.1 m.1) = p.1 :=
      funext fun i ↦ by simp [Fin.init]
    refine Sigma.ext (Subtype.ext hval) ?_
    simp only [Fin.snoc_last]
    refine (Fin.heq_ext_iff ?_).mpr rfl
    exact congrArg (fun f : Fin (k + 1) → ℕ ↦ f (Fin.last k) + 1) hval

private lemma sum_range_rpow_neg_le_of_lt_one {α : ℝ} (hα : α < 1) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1) ^ (-α) ≤
      max 1 (1 / (1 - α)) * ((N : ℝ) + 1) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  by_cases hα0 : α ≤ 0
  · have hbound : ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1) ^ (-α) ≤
        ((N : ℝ) + 1) ^ (1 - α) := by
      calc
        ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1) ^ (-α)
            ≤ ∑ _m ∈ Finset.range (N + 1), ((N : ℝ) + 1) ^ (-α) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_le : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
                exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
              exact Real.rpow_le_rpow (by positivity) hm_le (neg_nonneg.mpr hα0)
        _ = ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (-α) := by simp
        _ = ((N : ℝ) + 1) ^ (1 - α) := by
              have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
              rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (-α) ≠ 0), sub_eq_add_neg]
    exact hbound.trans (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))
  · have hind : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1) ^ (-α) ≤
        (1 / (1 - α)) * ((M : ℝ) + 1) ^ (1 - α) := by
      intro M
      induction M with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
          Real.one_rpow, mul_one, one_div]
        exact one_le_inv₀ h1α |>.mpr (by linarith)
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hm1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hm2 : (M : ℝ) + 1 < (M : ℝ) + 2 := by linarith
        have hmvt : ∃ c ∈ Set.Ioo ((M : ℝ) + 1) ((M : ℝ) + 2),
            (1 - α) * c ^ (-α) =
              (((M : ℝ) + 2) ^ (1 - α) - ((M : ℝ) + 1) ^ (1 - α)) /
                (((M : ℝ) + 2) - ((M : ℝ) + 1)) := by
          refine exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - α))
            (fun x : ℝ ↦ (1 - α) * x ^ (-α)) hm2 ?_ fun x hx ↦ ?_
          · exact ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h1α.le
          · simpa only [sub_sub_cancel_left] using
              (Real.hasDerivAt_rpow_const (p := 1 - α)
                (Or.inl (lt_trans hm1 hx.1).ne'))
        rcases hmvt with ⟨c, hc, hslope⟩
        have hc_pos : 0 < c := lt_trans hm1 hc.1
        have hstep : ((M : ℝ) + 2) ^ (-α) ≤ c ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
        have hdiff : ((M : ℝ) + 2) ^ (-α) ≤
            (1 / (1 - α)) * (((M : ℝ) + 2) ^ (1 - α) - ((M : ℝ) + 1) ^ (1 - α)) := by
          have hsub1 : ((M : ℝ) + 2) - ((M : ℝ) + 1) = 1 := by ring
          rw [hsub1, div_one] at hslope
          have hmul : (1 - α) * ((M : ℝ) + 2) ^ (-α) ≤
              ((M : ℝ) + 2) ^ (1 - α) - ((M : ℝ) + 1) ^ (1 - α) := by
            rw [← hslope]
            exact mul_le_mul_of_nonneg_left hstep h1α.le
          calc
            ((M : ℝ) + 2) ^ (-α)
                = (1 / (1 - α)) * ((1 - α) * ((M : ℝ) + 2) ^ (-α)) := by field_simp [h1α.ne']
            _ ≤ (1 / (1 - α)) * (((M : ℝ) + 2) ^ (1 - α) - ((M : ℝ) + 1) ^ (1 - α)) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
        have heq : (M : ℝ) + 1 + 1 = (M : ℝ) + 2 := by ring
        push_cast at ih ⊢
        rw [heq]
        calc
          (∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1) ^ (-α)) + ((M : ℝ) + 2) ^ (-α)
              ≤ (1 / (1 - α)) * ((M : ℝ) + 1) ^ (1 - α) +
                  (1 / (1 - α)) * (((M : ℝ) + 2) ^ (1 - α) - ((M : ℝ) + 1) ^ (1 - α)) :=
                add_le_add ih hdiff
          _ = (1 / (1 - α)) * ((M : ℝ) + 2) ^ (1 - α) := by ring
    exact (hind N).trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))

private lemma summable_antitone_rpow_inv :
    ∀ {r : ℕ} (a : Fin r → ℝ), (∀ i : Fin r, (i.1 + 1 : ℝ) < ∑ j : Fin r with j ≤ i, a j) →
      Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
        ∏ i : Fin r, ((n.1 i : ℝ) + 1) ^ (-a i))
  | 0, _, _ => (hasSum_fintype _).summable
  | 1, a, ha => by
    have ha0 : 1 < a 0 := by
      have h0 := ha 0
      have hfilt : (Finset.univ.filter fun j : Fin 1 ↦ j ≤ 0) = {0} := by
        ext j
        simp [Fin.eq_zero j]
      simpa [hfilt] using h0
    have hsum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-a 0)) := by
      have hp := ((Real.summable_nat_rpow (p := -a 0)).mpr (by linarith)).comp_injective
        (add_left_injective 1)
      exact hp.congr fun m ↦ by simp
    rw [← MultipleZeta.antitoneFinOneEquiv.symm.summable_iff]
    refine hsum.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Fin.prod_univ_one]
    rfl
  | k + 2, a, ha => by
    have hsigma :
        (fun n : {n : Fin (k + 2) → ℕ // Antitone n} ↦
            ∏ i : Fin (k + 2), ((n.1 i : ℝ) + 1) ^ (-a i)) =
          (fun q : Σ p : {p : Fin (k + 1) → ℕ // Antitone p}, Fin (p.1 (Fin.last k) + 1) ↦
            (∏ i : Fin (k + 1), ((q.1.1 i : ℝ) + 1) ^ (-a (Fin.castSucc i))) *
              ((q.2.1 : ℝ) + 1) ^ (-a (Fin.last (k + 1)))) ∘ antitoneSnocEquiv k := by
      ext n
      dsimp only [Function.comp_apply, antitoneSnocEquiv, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hsigma, (antitoneSnocEquiv k).summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, ← Finset.mul_sum]
    have ha_init : ∀ i : Fin (k + 1),
        (i.1 + 1 : ℝ) < ∑ j : Fin (k + 1) with j ≤ i, a (Fin.castSucc j) := by
      intro i
      have hi := ha (Fin.castSucc i)
      have hmap : Finset.image Fin.castSucc (Finset.univ.filter fun j : Fin (k + 1) ↦ j ≤ i) =
          Finset.univ.filter fun j : Fin (k + 2) ↦ j ≤ Fin.castSucc i := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            (Fin.castSucc_lt_last _).ne, and_false, exists_false,
            (Fin.castSucc_lt_last i).not_ge]
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSucc_le_castSucc_iff]
          exact ⟨fun ⟨x, hx, hxj⟩ ↦ (Fin.castSucc_inj.mp hxj) ▸ hx, fun hj ↦ ⟨j', hj, rfl⟩⟩
      rw [← hmap, Finset.sum_image (fun x _ y _ h ↦ Fin.castSucc_inj.mp h)] at hi
      exact hi
    by_cases hlast : 1 < a (Fin.last (k + 1))
    · have hc_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-a (Fin.last (k + 1)))) := by
        have hp := ((Real.summable_nat_rpow (p := -a (Fin.last (k + 1)))).mpr
          (by linarith)).comp_injective (add_left_injective 1)
        exact hp.congr fun m ↦ by simp
      let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-a (Fin.last (k + 1)))
      have hih := summable_antitone_rpow_inv (fun i : Fin (k + 1) ↦ a (Fin.castSucc i)) ha_init
      refine (hih.mul_right C).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
      calc
        ∑ m : Fin (p.1 (Fin.last k) + 1), ((m.1 : ℝ) + 1) ^ (-a (Fin.last (k + 1)))
            = ∑ m ∈ Finset.range (p.1 (Fin.last k) + 1),
                ((m : ℝ) + 1) ^ (-a (Fin.last (k + 1))) :=
              Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-a (Fin.last (k + 1)))) _
        _ ≤ C := hc_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    · have hδ : 0 < (∑ j : Fin (k + 1), a (Fin.castSucc j)) - (k + 1 : ℝ) := by
        have hk := ha_init (Fin.last k)
        have hfilt : (Finset.univ.filter fun j : Fin (k + 1) ↦ j ≤ Fin.last k) = Finset.univ := by
          ext j
          simp [Fin.le_last j]
        rw [hfilt] at hk
        simpa only [Fin.val_last, Nat.cast_add, Nat.cast_one] using sub_pos.mpr hk
      let α' : ℝ := min (a (Fin.last (k + 1)))
        (1 - ((∑ j : Fin (k + 1), a (Fin.castSucc j)) - (k + 1 : ℝ)) / 2)
      have hα'_le : α' ≤ a (Fin.last (k + 1)) := min_le_left _ _
      have hα'_lt : α' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hδ])
      let C : ℝ := max 1 (1 / (1 - α'))
      let a' : Fin (k + 1) → ℝ := fun i ↦
        if i = Fin.last k then a (Fin.castSucc i) + α' - 1 else a (Fin.castSucc i)
      have ha'_sum : ∀ i : Fin (k + 1), (i.1 + 1 : ℝ) < ∑ j : Fin (k + 1) with j ≤ i, a' j := by
        intro i
        rcases eq_or_ne i (Fin.last k) with rfl | hi_ne
        · have hfilt : (Finset.univ.filter fun j : Fin (k + 1) ↦ j ≤ Fin.last k) = Finset.univ := by
            ext j
            simp [Fin.le_last j]
          rw [hfilt, Fin.val_last]
          have hsum_a' : ∑ j : Fin (k + 1), a' j =
              (∑ j : Fin (k + 1), a (Fin.castSucc j)) + α' - 1 := by
            have hadd : ∑ j : Fin (k + 1), a' j =
                ∑ j : Fin (k + 1), (a (Fin.castSucc j) +
                  if j = Fin.last k then α' - 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [a']
              split_ifs <;> ring
            rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
          rw [hsum_a']
          rcases min_cases (a (Fin.last (k + 1)))
              (1 - ((∑ j : Fin (k + 1), a (Fin.castSucc j)) - (k + 1 : ℝ)) / 2) with
              hmin | hmin
          · have hα'_eq : α' = a (Fin.last (k + 1)) := hmin.1
            rw [hα'_eq]
            have hfull := ha (Fin.last (k + 1))
            have hfilt2 :
                (Finset.univ.filter fun j : Fin (k + 2) ↦ j ≤ Fin.last (k + 1)) = Finset.univ := by
              ext j
              simp [Fin.le_last j]
            rw [hfilt2, Fin.val_last, Fin.sum_univ_castSucc] at hfull
            push_cast at hfull ⊢
            linarith [hfull]
          · have hα'_eq :
                α' = 1 - ((∑ j : Fin (k + 1), a (Fin.castSucc j)) - (k + 1 : ℝ)) / 2 := hmin.1
            rw [hα'_eq]
            linarith [hδ]
        · have hsub : ∀ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≤ i),
              a' j = a (Fin.castSucc j) := by
            intro j hj
            have hj_le : j ≤ i := (Finset.mem_filter.mp hj).2
            have hj_ne : j ≠ Fin.last k := by
              intro hj_eq
              rw [hj_eq] at hj_le
              exact hi_ne (le_antisymm (Fin.le_last i) hj_le)
            simp [a', hj_ne]
          calc
            (i.1 + 1 : ℝ) < ∑ j : Fin (k + 1) with j ≤ i, a (Fin.castSucc j) := ha_init i
            _ = ∑ j : Fin (k + 1) with j ≤ i, a' j :=
                Finset.sum_congr rfl fun j hj ↦ (hsub j hj).symm
      have hih := summable_antitone_rpow_inv a' ha'_sum
      refine (hih.mul_right C).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
      have hinner :
          ∑ m : Fin (p.1 (Fin.last k) + 1), ((m.1 : ℝ) + 1) ^ (-a (Fin.last (k + 1))) ≤
            C * ((p.1 (Fin.last k) : ℝ) + 1) ^ (1 - α') := by
        calc
          ∑ m : Fin (p.1 (Fin.last k) + 1), ((m.1 : ℝ) + 1) ^ (-a (Fin.last (k + 1)))
              ≤ ∑ m : Fin (p.1 (Fin.last k) + 1), ((m.1 : ℝ) + 1) ^ (-α') := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                exact Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Nat.cast_nonneg (α := ℝ) m.1]) (neg_le_neg hα'_le)
          _ = ∑ m ∈ Finset.range (p.1 (Fin.last k) + 1), ((m : ℝ) + 1) ^ (-α') :=
                Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α')) _
          _ ≤ C * ((p.1 (Fin.last k) : ℝ) + 1) ^ (1 - α') :=
                sum_range_rpow_neg_le_of_lt_one hα'_lt (p.1 (Fin.last k))
      have hprod_pos : 0 ≤ ∏ i : Fin (k + 1), ((p.1 i : ℝ) + 1) ^ (-a (Fin.castSucc i)) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      calc
        (∏ i : Fin (k + 1), ((p.1 i : ℝ) + 1) ^ (-a (Fin.castSucc i))) *
            ∑ m : Fin (p.1 (Fin.last k) + 1), ((m.1 : ℝ) + 1) ^ (-a (Fin.last (k + 1)))
            ≤ (∏ i : Fin (k + 1), ((p.1 i : ℝ) + 1) ^ (-a (Fin.castSucc i))) *
                (C * ((p.1 (Fin.last k) : ℝ) + 1) ^ (1 - α')) :=
              mul_le_mul_of_nonneg_left hinner hprod_pos
        _ = ((∏ i : Fin (k + 1), ((p.1 i : ℝ) + 1) ^ (-a' i))) * C := by
              rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
              have hcast_prod :
                  ∏ i : Fin k, ((p.1 i.castSucc : ℝ) + 1) ^ (-a' i.castSucc) =
                    ∏ i : Fin k, ((p.1 i.castSucc : ℝ) + 1) ^ (-a (Fin.castSucc i.castSucc)) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                simp [a', Fin.castSucc_lt_last i |>.ne]
              rw [hcast_prod]
              have hlast_pow :
                  ((p.1 (Fin.last k) : ℝ) + 1) ^ (-a (Fin.castSucc (Fin.last k))) *
                      ((p.1 (Fin.last k) : ℝ) + 1) ^ (1 - α') =
                    ((p.1 (Fin.last k) : ℝ) + 1) ^ (-a' (Fin.last k)) := by
                have hpos : (0 : ℝ) < (p.1 (Fin.last k) : ℝ) + 1 := by positivity
                rw [← Real.rpow_add hpos]
                congr 1
                have ha'_last : a' (Fin.last k) = a (Fin.castSucc (Fin.last k)) + α' - 1 := by
                  simp [a']
                rw [ha'_last]
                ring
              have hreassoc :
                  (∏ i : Fin k, ((p.1 i.castSucc : ℝ) + 1) ^ (-a (Fin.castSucc i.castSucc))) *
                      ((p.1 (Fin.last k) : ℝ) + 1) ^ (-a (Fin.castSucc (Fin.last k))) *
                      (C * ((p.1 (Fin.last k) : ℝ) + 1) ^ (1 - α')) =
                    ((∏ i : Fin k, ((p.1 i.castSucc : ℝ) + 1) ^ (-a (Fin.castSucc i.castSucc))) *
                      (((p.1 (Fin.last k) : ℝ) + 1) ^ (-a (Fin.castSucc (Fin.last k))) *
                        ((p.1 (Fin.last k) : ℝ) + 1) ^ (1 - α'))) * C := by
                ring
              rw [hreassoc, hlast_pow]

/-- For every $s \in U_r$, the defining series of `mzsfSeries` is absolutely summable. -/
theorem summable_norm_mzsfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ‖∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹‖) := by
  have hsum := summable_antitone_rpow_inv (fun i : Fin r ↦ (s i).re) (mem_mzfDomain_iff.mp hs)
  refine hsum.congr fun n ↦ ?_
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (norm_natCast_succ_cpow_inv_local (n.1 i) (s i)).symm

/-- For every $s \in U_r$, the defining series of `mzsfSeries` is summable. -/
theorem summable_mzsfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹) :=
  (summable_norm_mzsfSeries_of_mem hs).of_norm

/-- For every $s \in U_r$, the defining series of `mzfSeries` is absolutely summable. -/
theorem summable_norm_mzfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // StrictAnti n} ↦
      ‖∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹‖) := by
  have hinj : Function.Injective (fun n : {n : Fin r → ℕ // StrictAnti n} ↦
      (⟨n.1, n.2.antitone⟩ : {n : Fin r → ℕ // Antitone n})) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact ((summable_norm_mzsfSeries_of_mem hs).comp_injective hinj).congr fun _ ↦ rfl

/-- For every $s \in U_r$, the defining series of `mzfSeries` is summable. -/
theorem summable_mzfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // StrictAnti n} ↦
      ∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹) :=
  (summable_norm_mzfSeries_of_mem hs).of_norm

/-- For every $s \in U_r$, the defining series of `mtsfSeries` is absolutely summable. -/
theorem summable_norm_mtsfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ‖∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹‖) := by
  let C : ℝ := ∏ i : Fin r, max 1 ((2 : ℝ) ^ (-(s i).re))
  refine ((summable_norm_mzsfSeries_of_mem hs).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  dsimp only [C]
  rw [norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hpos1 : (0 : ℝ) < (n.1 i : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((2 * n.1 i + 1 : ℕ) : ℝ) := by positivity
  rw [norm_natCast_cpow_inv (Nat.succ_pos _) (s i), norm_natCast_succ_cpow_inv_local (n.1 i) (s i)]
  by_cases hre : 0 ≤ (s i).re
  · have hle : (n.1 i : ℝ) + 1 ≤ ((2 * n.1 i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n.1 i + 1 ≤ 2 * n.1 i + 1)
    have hpow := Real.rpow_le_rpow_of_nonpos hpos1 hle (neg_nonpos.mpr hre)
    calc
      ((2 * n.1 i + 1 : ℕ) : ℝ) ^ (-(s i).re)
          ≤ ((n.1 i : ℝ) + 1) ^ (-(s i).re) := hpow
      _ = 1 * ((n.1 i : ℝ) + 1) ^ (-(s i).re) := (one_mul _).symm
      _ ≤ max 1 ((2 : ℝ) ^ (-(s i).re)) * ((n.1 i : ℝ) + 1) ^ (-(s i).re) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlt : (s i).re < 0 := lt_of_not_ge hre
    have hle : ((2 * n.1 i + 1 : ℕ) : ℝ) ≤ 2 * ((n.1 i : ℝ) + 1) := by
      exact_mod_cast (by omega : 2 * n.1 i + 1 ≤ 2 * (n.1 i + 1))
    have hpow := Real.rpow_le_rpow hpos2.le hle (neg_pos.mpr hlt).le
    rw [Real.mul_rpow zero_le_two hpos1.le] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- For every $s \in U_r$, the defining series of `mtsfSeries` is summable. -/
theorem summable_mtsfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹) :=
  (summable_norm_mtsfSeries_of_mem hs).of_norm

/-- For every $s \in U_r$, the defining series of `mtfSeries` is absolutely summable. -/
theorem summable_norm_mtfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // StrictAnti n} ↦
      ‖∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹‖) := by
  have hinj : Function.Injective (fun n : {n : Fin r → ℕ // StrictAnti n} ↦
      (⟨n.1, n.2.antitone⟩ : {n : Fin r → ℕ // Antitone n})) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact ((summable_norm_mtsfSeries_of_mem hs).comp_injective hinj).congr fun _ ↦ rfl

/-- For every $s \in U_r$, the defining series of `mtfSeries` is summable. -/
theorem summable_mtfSeries_of_mem {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ mzfDomain r) :
    Summable (fun n : {n : Fin r → ℕ // StrictAnti n} ↦
      ∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹) :=
  (summable_norm_mtfSeries_of_mem hs).of_norm

/-- For any tuple $s : \mathrm{List}\,\mathbb{N}$, `mzfSeries` agrees with
`MultipleZeta.multipleZeta`. -/
theorem mzfSeries_natCast_eq_multipleZeta (s : List ℕ) :
    mzfSeries (fun i : Fin s.length ↦ (s[i] : ℂ)) = (MultipleZeta.multipleZeta s : ℂ) := by
  rw [mzfSeries_def, MultipleZeta.multipleZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.cpow_natCast, one_div]

/-- For any tuple $s : \mathrm{List}\,\mathbb{N}$, `mzsfSeries` agrees with
`MultipleZeta.multipleZetaStar`. -/
theorem mzsfSeries_natCast_eq_multipleZetaStar (s : List ℕ) :
    mzsfSeries (fun i : Fin s.length ↦ (s[i] : ℂ)) =
      (MultipleZeta.multipleZetaStar s : ℂ) := by
  rw [mzsfSeries_def, MultipleZeta.multipleZetaStar_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.cpow_natCast, one_div]

end Summability

/-! ### Depth-Two Harmonic Stuffle Formulas (`eq-Euler` and `eq-stuffle-star`) -/

section DepthTwoStuffle

private lemma strictAnti_finTwo_of_lt {a b : ℕ} (h : b < a) : StrictAnti ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact h
  · exact (not_lt_of_ge (Fin.zero_le 1) hij).elim
  · exact (lt_irrefl _ hij).elim

private def natProdEquivTwoStrictAntiSum :
    (ℕ × ℕ) ≃
      ({n : Fin 2 → ℕ // StrictAnti n} ⊕ {n : Fin 2 → ℕ // StrictAnti n}) ⊕ ℕ where
  toFun p :=
    if h : p.2 < p.1 then Sum.inl (Sum.inl ⟨![p.1, p.2], strictAnti_finTwo_of_lt h⟩)
    else if h' : p.1 < p.2 then Sum.inl (Sum.inr ⟨![p.2, p.1], strictAnti_finTwo_of_lt h'⟩)
    else Sum.inr p.1
  invFun x :=
    match x with
    | Sum.inl (Sum.inl n) => (n.1 0, n.1 1)
    | Sum.inl (Sum.inr n) => (n.1 1, n.1 0)
    | Sum.inr a => (a, a)
  left_inv p := by
    by_cases h : p.2 < p.1
    · simp [h]
    · by_cases h' : p.1 < p.2
      · simp [h, h']
      · have heq : p.1 = p.2 := le_antisymm (not_lt.mp h) (not_lt.mp h')
        simp only [h, h', ↓reduceDIte]
        exact Prod.ext rfl heq
  right_inv x := by
    rcases x with (n | n) | a
    · have h : n.1 1 < n.1 0 := n.2 Fin.zero_lt_one
      simp only [h, ↓reduceDIte]
      congr 2
      ext i
      fin_cases i <;> rfl
    · have h : n.1 1 < n.1 0 := n.2 Fin.zero_lt_one
      have h' : ¬ n.1 0 < n.1 1 := not_lt.mpr h.le
      simp only [h', h, ↓reduceDIte]
      congr 2
      ext i
      fin_cases i <;> rfl
    · simp

private lemma stuffle_product_helper {f : ℕ → ℂ} {s₁ s₂ : ℂ}
    (hsum₁ : HasSum (fun n : ℕ ↦ (f n ^ s₁)⁻¹) (∑' n : ℕ, (f n ^ s₁)⁻¹))
    (hsum₂ : HasSum (fun n : ℕ ↦ (f n ^ s₂)⁻¹) (∑' n : ℕ, (f n ^ s₂)⁻¹))
    (hnorm₁ : Summable (fun n : ℕ ↦ ‖(f n ^ s₁)⁻¹‖))
    (hnorm₂ : Summable (fun n : ℕ ↦ ‖(f n ^ s₂)⁻¹‖))
    (hprod_eq : ∀ n : ℕ, (f n ^ s₁)⁻¹ * (f n ^ s₂)⁻¹ = (f n ^ (s₁ + s₂))⁻¹) :
    (∑' n : ℕ, (f n ^ s₁)⁻¹) * (∑' n : ℕ, (f n ^ s₂)⁻¹) =
      (∑' n : {n : Fin 2 → ℕ // StrictAnti n}, ∏ i : Fin 2, (f (n.1 i) ^ ![s₁, s₂] i)⁻¹) +
        (∑' n : {n : Fin 2 → ℕ // StrictAnti n}, ∏ i : Fin 2, (f (n.1 i) ^ ![s₂, s₁] i)⁻¹) +
        ∑' n : ℕ, (f n ^ (s₁ + s₂))⁻¹ := by
  let F : ℕ × ℕ → ℂ := fun p ↦ (f p.1 ^ s₁)⁻¹ * (f p.2 ^ s₂)⁻¹
  have hsummable_prod : Summable F := summable_mul_of_summable_norm hnorm₁ hnorm₂
  have hmul_sum := hsum₁.mul hsum₂ hsummable_prod
  rw [← hmul_sum.tsum_eq]
  have hequiv_sum : Summable (fun x ↦ F (natProdEquivTwoStrictAntiSum.symm x)) :=
    natProdEquivTwoStrictAntiSum.symm.summable_iff.mpr hsummable_prod
  rw [← natProdEquivTwoStrictAntiSum.symm.tsum_eq,
    Summable.tsum_sum (f := fun x ↦ F (natProdEquivTwoStrictAntiSum.symm x))
      (hequiv_sum.comp_injective Sum.inl_injective)
      (hequiv_sum.comp_injective Sum.inr_injective),
    Summable.tsum_sum (f := fun x ↦ F (natProdEquivTwoStrictAntiSum.symm (Sum.inl x)))
      ((hequiv_sum.comp_injective Sum.inl_injective).comp_injective Sum.inl_injective)
      ((hequiv_sum.comp_injective Sum.inl_injective).comp_injective Sum.inr_injective)]
  congr 1
  · congr 1
    · refine tsum_congr fun n ↦ ?_
      dsimp only [F]
      rw [Fin.prod_univ_two]
      rfl
    · refine tsum_congr fun n ↦ ?_
      dsimp only [F]
      rw [Fin.prod_univ_two, mul_comm]
      rfl
  · refine tsum_congr fun n ↦ ?_
    exact hprod_eq n

private lemma zeta_cpow_add {s₁ s₂ : ℂ} (n : ℕ) :
    (((n : ℂ) + 1) ^ s₁)⁻¹ * (((n : ℂ) + 1) ^ s₂)⁻¹ = (((n : ℂ) + 1) ^ (s₁ + s₂))⁻¹ := by
  have hne : (n : ℂ) + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact_mod_cast hpos.ne'
  rw [← mul_inv, ← Complex.cpow_add _ _ hne]

private lemma mtf_cpow_add {s₁ s₂ : ℂ} (n : ℕ) :
    (((2 * n + 1 : ℕ) : ℂ) ^ s₁)⁻¹ * (((2 * n + 1 : ℕ) : ℂ) ^ s₂)⁻¹ =
      (((2 * n + 1 : ℕ) : ℂ) ^ (s₁ + s₂))⁻¹ := by
  have hne : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_inv, ← Complex.cpow_add _ _ hne]

/-- **Euler harmonic product formula**: for $s_1, s_2 \in \mathbb{C}$ with
$\Re(s_1) > 1$ and $\Re(s_2) > 1$,
$\zeta(s_1)\,\zeta(s_2) = \zeta_2(s_1, s_2) + \zeta_2(s_2, s_1) + \zeta(s_1 + s_2)$. -/
theorem riemannZeta_mul_riemannZeta_eq_mzfSeries {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re)
    (hs₂ : 1 < s₂.re) :
    riemannZeta s₁ * riemannZeta s₂ =
      mzfSeries ![s₁, s₂] + mzfSeries ![s₂, s₁] + riemannZeta (s₁ + s₂) := by
  have hs₁₂ : 1 < (s₁ + s₂).re := by simp only [Complex.add_re]; linarith
  have hz₁ : riemannZeta s₁ = ∑' n : ℕ, ((n + 1 : ℂ) ^ s₁)⁻¹ := by
    simpa only [one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hs₁
  have hz₂ : riemannZeta s₂ = ∑' n : ℕ, ((n + 1 : ℂ) ^ s₂)⁻¹ := by
    simpa only [one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hs₂
  have hz₁₂ : riemannZeta (s₁ + s₂) = ∑' n : ℕ, ((n + 1 : ℂ) ^ (s₁ + s₂))⁻¹ := by
    simpa only [one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hs₁₂
  rw [hz₁, hz₂, hz₁₂, mzfSeries_def, mzfSeries_def]
  exact stuffle_product_helper (f := fun n : ℕ ↦ (n : ℂ) + 1)
    (summable_norm_riemannZeta_terms hs₁).of_norm.hasSum
    (summable_norm_riemannZeta_terms hs₂).of_norm.hasSum
    (summable_norm_riemannZeta_terms hs₁) (summable_norm_riemannZeta_terms hs₂) zeta_cpow_add

/-- **Star harmonic stuffle product formula**: for
$s_1, s_2 \in \mathbb{C}$ with $\Re(s_1) > 1$ and $\Re(s_2) > 1$,
$\zeta(s_1)\,\zeta(s_2) = \zeta_2^\star(s_1, s_2) + \zeta_2^\star(s_2, s_1) - \zeta(s_1 + s_2)$. -/
theorem riemannZeta_mul_riemannZeta_eq_mzsfSeries {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re)
    (hs₂ : 1 < s₂.re) :
    riemannZeta s₁ * riemannZeta s₂ =
      mzsfSeries ![s₁, s₂] + mzsfSeries ![s₂, s₁] - riemannZeta (s₁ + s₂) := by
  have hpart : ∀ a b : ℂ, (1 < a.re) → (1 < b.re) →
      mzsfSeries ![a, b] = mzfSeries ![a, b] + riemannZeta (a + b) := by
    intro a b ha hb
    have hab : 1 < (a + b).re := by simp only [Complex.add_re]; linarith
    have hs_mem : ![a, b] ∈ mzfDomain 2 := mem_mzfDomain_of_one_lt_re fun i ↦ by
      fin_cases i <;> assumption
    let G : {n : Fin 2 → ℕ // Antitone n} → ℂ :=
      fun n ↦ ∏ i : Fin 2, ((n.1 i + 1 : ℂ) ^ ![a, b] i)⁻¹
    have hsum_anti : Summable (fun c ↦ G (MultipleZeta.antitoneFinTwoEquiv.symm c)) :=
      MultipleZeta.antitoneFinTwoEquiv.symm.summable_iff.mpr (summable_mzsfSeries_of_mem hs_mem)
    rw [mzsfSeries_def, show (fun n : {n : Fin 2 → ℕ // Antitone n} ↦
        ∏ i : Fin 2, ((n.1 i + 1 : ℂ) ^ ![a, b] i)⁻¹) = G from rfl,
      ← MultipleZeta.antitoneFinTwoEquiv.symm.tsum_eq,
      Summable.tsum_sum (f := fun c ↦ G (MultipleZeta.antitoneFinTwoEquiv.symm c))
        (hsum_anti.comp_injective Sum.inl_injective)
        (hsum_anti.comp_injective Sum.inr_injective),
      mzfSeries_def, zeta_eq_tsum_one_div_nat_add_one_cpow hab]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [G]
    simp only [MultipleZeta.antitoneFinTwoEquiv_symm_inr_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div]
    exact zeta_cpow_add n
  rw [hpart s₁ s₂ hs₁ hs₂, hpart s₂ s₁ hs₂ hs₁, add_comm s₂ s₁,
    riemannZeta_mul_riemannZeta_eq_mzfSeries hs₁ hs₂]
  ring

private lemma mtf_hasSum_norm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(((2 * n + 1 : ℕ) : ℂ) ^ s)⁻¹‖) := by
  refine (summable_norm_riemannZeta_terms hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_natCast_cpow_inv (Nat.succ_pos _) s, norm_natCast_succ_cpow_inv_local n s]
  exact Real.rpow_le_rpow_of_nonpos hpos1
    (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)) (by linarith)

/-- **Depth-$2$ harmonic product formula for multiple $t$-functions**: for $s_1, s_2 \in
\mathbb{C}$ with $\Re(s_1) > 1$ and $\Re(s_2) > 1$,
$t(s_1)\,t(s_2) = t_2(s_1, s_2) + t_2(s_2, s_1) + t(s_1 + s_2)$. -/
theorem mtfFun_mul_mtfFun_eq_mtfSeries {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    mtfFun s₁ * mtfFun s₂ =
      mtfSeries ![s₁, s₂] + mtfSeries ![s₂, s₁] + mtfFun (s₁ + s₂) := by
  have hs₁₂ : 1 < (s₁ + s₂).re := by simp only [Complex.add_re]; linarith
  rw [mtfFun_eq_tsum_of_one_lt_re hs₁, mtfFun_eq_tsum_of_one_lt_re hs₂,
    mtfFun_eq_tsum_of_one_lt_re hs₁₂, mtfSeries_def, mtfSeries_def]
  exact stuffle_product_helper (f := fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℂ))
    (mtf_hasSum_norm hs₁).of_norm.hasSum (mtf_hasSum_norm hs₂).of_norm.hasSum
    (mtf_hasSum_norm hs₁) (mtf_hasSum_norm hs₂) mtf_cpow_add

/-- **Depth-$2$ star harmonic stuffle product formula for multiple $t$-star functions**: for
$s_1, s_2 \in \mathbb{C}$ with $\Re(s_1) > 1$ and $\Re(s_2) > 1$,
$t(s_1)\,t(s_2) = t_2^\star(s_1, s_2) + t_2^\star(s_2, s_1) - t(s_1 + s_2)$. -/
theorem mtfFun_mul_mtfFun_eq_mtsfSeries {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    mtfFun s₁ * mtfFun s₂ =
      mtsfSeries ![s₁, s₂] + mtsfSeries ![s₂, s₁] - mtfFun (s₁ + s₂) := by
  have hpart : ∀ a b : ℂ, (1 < a.re) → (1 < b.re) →
      mtsfSeries ![a, b] = mtfSeries ![a, b] + mtfFun (a + b) := by
    intro a b ha hb
    have hab : 1 < (a + b).re := by simp only [Complex.add_re]; linarith
    have hs_mem : ![a, b] ∈ mzfDomain 2 := mem_mzfDomain_of_one_lt_re fun i ↦ by
      fin_cases i <;> assumption
    let G : {n : Fin 2 → ℕ // Antitone n} → ℂ :=
      fun n ↦ ∏ i : Fin 2, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ ![a, b] i)⁻¹
    have hsum_anti : Summable (fun c ↦ G (MultipleZeta.antitoneFinTwoEquiv.symm c)) :=
      MultipleZeta.antitoneFinTwoEquiv.symm.summable_iff.mpr (summable_mtsfSeries_of_mem hs_mem)
    rw [mtsfSeries_def, show (fun n : {n : Fin 2 → ℕ // Antitone n} ↦
        ∏ i : Fin 2, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ ![a, b] i)⁻¹) = G from rfl,
      ← MultipleZeta.antitoneFinTwoEquiv.symm.tsum_eq,
      Summable.tsum_sum (f := fun c ↦ G (MultipleZeta.antitoneFinTwoEquiv.symm c))
        (hsum_anti.comp_injective Sum.inl_injective)
        (hsum_anti.comp_injective Sum.inr_injective),
      mtfSeries_def, mtfFun_eq_tsum_of_one_lt_re hab]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [G]
    simp only [MultipleZeta.antitoneFinTwoEquiv_symm_inr_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact mtf_cpow_add n
  rw [hpart s₁ s₂ hs₁ hs₂, hpart s₂ s₁ hs₂ hs₁, add_comm s₂ s₁,
    mtfFun_mul_mtfFun_eq_mtfSeries hs₁ hs₂]
  ring

end DepthTwoStuffle

end Papers.arxiv_2603_27266
