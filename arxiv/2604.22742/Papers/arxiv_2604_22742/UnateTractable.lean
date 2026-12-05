module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.UnateLinearity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Tractable Unate PCSPs via Two-Dimensional Sharp Thresholds (Theorem 5.4)

This module formalizes **Theorem 5.4** (`unate_tractability`, `monotonicity/s.unate.tex:120-210`)
of arXiv:2604.22742: if a unate Boolean minion exhibits 2D sharp thresholds, then it contains
a constant function or includes one of `MAX`, `MIN`, `THR_t` (`t ∈ (0, 1)`), `AT`, or their
negations.
-/

public section

open scoped BigOperators
open MeasureTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Reusable Helpers for Curve Sign Analysis and Minion Extraction -/

private theorem continuousOn_nonvanishing_const_sign {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b)) (hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < g x) ∨ (∀ x ∈ Set.Ioo a b, g x < 0) := by
  let mid := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  rcases lt_or_gt_of_ne (hne mid hmid) with hneg | hpos
  · right; intro x hx
    by_contra hge; push Not at hge
    have hxp : 0 < g x := lt_of_le_of_ne hge (hne x hx).symm
    rcases le_total x mid with hle | hle
    · obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc' hle
        (hcont.mono (Set.Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hneg.le, hxp.le⟩
      exact hne u ⟨lt_of_lt_of_le hx.1 huI.1, lt_of_le_of_lt huI.2 hmid.2⟩ hu0
    · obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc hle
        (hcont.mono (Set.Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hneg.le, hxp.le⟩
      exact hne u ⟨lt_of_lt_of_le hmid.1 huI.1, lt_of_le_of_lt huI.2 hx.2⟩ hu0
  · left; intro x hx
    by_contra hle; push Not at hle
    have hxn : g x < 0 := lt_of_le_of_ne hle (hne x hx)
    rcases le_total x mid with hle' | hle'
    · obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc hle'
        (hcont.mono (Set.Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hxn.le, hpos.le⟩
      exact hne u ⟨lt_of_lt_of_le hx.1 huI.1, lt_of_le_of_lt huI.2 hmid.2⟩ hu0
    · obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc' hle'
        (hcont.mono (Set.Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hxn.le, hpos.le⟩
      exact hne u ⟨lt_of_lt_of_le hmid.1 huI.1, lt_of_le_of_lt huI.2 hx.2⟩ hu0

private theorem comp_addCases_id {m : ℕ} (x : Fin m → Bool) :
    (fun k : Fin (m + m) => x (Fin.addCases id id k)) = concatVec x x := by
  ext k
  by_cases h : k.val < m
  · have hk : k = Fin.castAdd m ⟨k.val, h⟩ := Fin.ext rfl
    rw [hk, Fin.addCases_left, concatVec_eq_append, Fin.append_left]; rfl
  · have hk : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [hk, Fin.addCases_right, concatVec_eq_append, Fin.append_right]; rfl

private theorem concatVec_const {w h : ℕ} (b : Bool) :
    concatVec (fun _ : Fin w => b) (fun _ : Fin h => b) = fun _ => b := by
  ext k; cases k using Fin.addCases <;> simp [concatVec_eq_append]

private theorem eq_const_false_of_weight_zero {m : ℕ} {x : Fin m → Bool} (hw : weight x = 0) :
    x = fun _ => false := funext fun j => by
  by_contra h
  have h1 : x j = true := Bool.eq_true_of_not_eq_false h
  have : 0 < weight x := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  omega

private theorem eq_const_true_of_weight_eq {m : ℕ} {x : Fin m → Bool} (hw : weight x = m) :
    x = fun _ => true := funext fun j => by
  by_contra h
  have hss : (Finset.univ.filter fun r : Fin m => x r = true) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.2 fun heq => by
      have : j ∈ Finset.univ.filter fun r : Fin m => x r = true := by rw [heq]; simp
      exact h (Finset.mem_filter.1 this).2
  have : weight x < m := by simpa [weight] using Finset.card_lt_card hss
  omega

private theorem exists_noninteger_mul {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m₀ : ℕ) :
    ∃ k : ℕ, m₀ ≤ k ∧ ∀ r : ℕ, t * (k : ℝ) ≠ (r : ℝ) := by
  by_cases h1 : ∀ r : ℕ, t * (m₀ : ℝ) ≠ (r : ℝ)
  · exact ⟨m₀, le_rfl, h1⟩
  · push Not at h1; obtain ⟨r, hr⟩ := h1
    refine ⟨m₀ + 1, Nat.le_succ m₀, fun r' hr' => ?_⟩
    have hdiff : t = (r' : ℝ) - (r : ℝ) := by push_cast at hr'; linarith
    rcases le_or_gt r' r with hle | hgt
    · have : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
      linarith [ht.1]
    · have : (r : ℝ) + 1 ≤ (r' : ℝ) := by exact_mod_cast hgt
      linarith [ht.2]

private theorem monoCurve_continuousOn_p (T : MonoCurve) : ContinuousOn T.p (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε / 3, by positivity, fun t ht hdt => ?_⟩
  rw [Real.dist_eq] at hdt ⊢
  have := T.lipschitz_p ht hs
  linarith

private theorem continuous_unateExpect_prod {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Continuous (fun P : ℝ × ℝ => unateExpect f P.1 P.2) := by
  simp only [unateExpect_eq_prodAverage, prodAverage_eq_sum, prodWeight_eq_prod, unateParam_apply]
  have hterm (x : Fin n → Bool) :
      Continuous (fun P : ℝ × ℝ => (∏ i : Fin n,
        if x i = true then (if i ∈ domUp f then P.1 else P.2)
        else 1 - (if i ∈ domUp f then P.1 else P.2)) * boolReal f x) := by
    refine Continuous.mul ?_ continuous_const
    have hp : ∀ t : Finset (Fin n), Continuous (fun P : ℝ × ℝ => ∏ i ∈ t,
        if x i = true then (if i ∈ domUp f then P.1 else P.2)
        else 1 - (if i ∈ domUp f then P.1 else P.2)) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i t hi ih =>
        simp_rw [Finset.prod_insert hi]
        refine Continuous.mul ?_ ih
        by_cases hx : x i = true <;> by_cases hup : i ∈ domUp f <;>
          simp only [hx, hup, ↓reduceIte]
        · exact continuous_fst
        · exact continuous_snd
        · exact continuous_const.sub continuous_fst
        · exact continuous_const.sub continuous_snd
    exact hp Finset.univ
  have hs' : ∀ u : Finset (Fin n → Bool), Continuous (fun P : ℝ × ℝ => ∑ x ∈ u, (∏ i : Fin n,
      if x i = true then (if i ∈ domUp f then P.1 else P.2)
      else 1 - (if i ∈ domUp f then P.1 else P.2)) * boolReal f x) := fun u => by
    induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert x u hx ih => simp_rw [Finset.sum_insert hx]; exact (hterm x).add ih
  exact hs' Finset.univ

/-! ### Case 2A: Two Diagonal Intersections Force `T` to Be the Diagonal (`AT ⊆ M'`) -/

private theorem unate_curve_all_diag {M' : Minion Bool Bool} (hun' : IsUnateMinion M')
    {T : MonoCurve}
    (hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M'.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hpa : T.p a = a) (hpb : T.p b = b) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, T.p u = u := by
  have hT_cont : ContinuousOn T.p (Set.Icc 0 1) := monoCurve_continuousOn_p T
  have hmid_p {s₁ s₂ : ℝ} (_hs1 : s₁ ∈ Set.Ioo (0 : ℝ) 1) (_hs2 : s₂ ∈ Set.Ioo (0 : ℝ) 1)
      (hp1 : T.p s₁ ∈ Set.Ioo (0 : ℝ) 1) (hq1 : T.q s₁ ∈ Set.Ioo (0 : ℝ) 1)
      (hp2 : T.p s₂ ∈ Set.Ioo (0 : ℝ) 1) (hq2 : T.q s₂ ∈ Set.Ioo (0 : ℝ) 1) :
      T.p ((s₁ + s₂) / 2) = (T.p s₁ + T.p s₂) / 2 := by
    have hm := midpoint_on_curve hun' hssm (A := T.pt s₁) (B := T.pt s₂) ⟨hp1, hq1⟩ ⟨hp2, hq2⟩
      (by simp [MonoCurve.mem_iff, MonoCurve.pt_eq, MonoCurve.q_eq])
      (by simp [MonoCurve.mem_iff, MonoCurve.pt_eq, MonoCurve.q_eq])
    simp only [MonoCurve.mem_iff, MonoCurve.pt_eq, MonoCurve.q_eq] at hm
    have harg : ((T.p s₁ + T.p s₂) / 2 + (2 * s₁ - T.p s₁ + (2 * s₂ - T.p s₂)) / 2) / 2 =
        (s₁ + s₂) / 2 := by ring
    rw [harg] at hm; exact hm.symm
  have haff_of_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      T.p u ∈ Set.Ioo (0 : ℝ) 1 → T.q u ∈ Set.Ioo (0 : ℝ) 1 → T.p u = u := by
    intro u hu hp_u hq_u
    let lo := min a u
    let hi := max b u
    have hlo0 : 0 < lo := lt_min ha0 hu.1
    have hhi1 : hi < 1 := max_lt hb1 hu.2
    have hlohi : lo < hi :=
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hab (le_max_left _ _))
    have hI_int : ∀ z ∈ Set.Icc lo hi,
        z ∈ Set.Ioo (0 : ℝ) 1 ∧ T.p z ∈ Set.Ioo (0 : ℝ) 1 ∧ T.q z ∈ Set.Ioo (0 : ℝ) 1 := by
      intro z hz
      have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hloIcc : lo ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo0.le, by linarith⟩
      have hhiIcc : hi ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hhi1.le⟩
      have hp_lo : 0 < T.p lo := by
        dsimp only [lo]
        rcases le_total a u with h | h
        · rw [min_eq_left h, hpa]; exact ha0
        · rw [min_eq_right h]; exact hp_u.1
      have hq_lo : 0 < T.q lo := by
        dsimp only [lo]
        rcases le_total a u with h | h
        · rw [min_eq_left h]; rw [MonoCurve.q_eq]; rw [hpa]; linarith
        · rw [min_eq_right h]; exact hq_u.1
      have hp_hi : T.p hi < 1 := by
        dsimp only [hi]
        rcases le_total b u with h | h
        · rw [max_eq_right h]; exact hp_u.2
        · rw [max_eq_left h, hpb]; exact hb1
      have hq_hi : T.q hi < 1 := by
        dsimp only [hi]
        rcases le_total b u with h | h
        · rw [max_eq_right h]; exact hq_u.2
        · rw [max_eq_left h]; rw [MonoCurve.q_eq]; rw [hpb]; linarith
      exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
        ⟨lt_of_lt_of_le hp_lo (T.p_mono hloIcc hzIcc hz.1),
         lt_of_le_of_lt (T.p_mono hzIcc hhiIcc hz.2) hp_hi⟩,
        ⟨lt_of_lt_of_le hq_lo (T.q_mono hloIcc hzIcc hz.1),
         lt_of_le_of_lt (T.q_mono hzIcc hhiIcc hz.2) hq_hi⟩⟩
    have haff := eq_affine_of_midpoint_continuous hlohi
      (hT_cont.mono (Set.Icc_subset_Icc hlo0.le hhi1.le))
      (fun x hx y hy => hmid_p (hI_int x hx).1 (hI_int y hy).1 (hI_int x hx).2.1
        (hI_int x hx).2.2 (hI_int y hy).2.1 (hI_int y hy).2.2)
    have hval (z : ℝ) (hz : z ∈ Set.Icc lo hi) :
        T.p z = (1 - (z - lo) / (hi - lo)) * T.p lo + ((z - lo) / (hi - lo)) * T.p hi := by
      have htz : (z - lo) / (hi - lo) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hz.1) (sub_pos.2 hlohi).le,
         (div_le_one (sub_pos.2 hlohi)).2 (by linarith [hz.2])⟩
      have harg : (1 - (z - lo) / (hi - lo)) * lo + ((z - lo) / (hi - lo)) * hi = z := by
        field_simp [(sub_pos.2 hlohi).ne']; ring
      simpa [harg] using haff _ htz
    have hA := hval a ⟨min_le_left _ _, le_trans hab.le (le_max_left _ _)⟩
    have hB := hval b ⟨le_trans (min_le_left _ _) hab.le, le_max_left _ _⟩
    have hU := hval u ⟨min_le_right _ _, le_max_right _ _⟩
    rw [hpa] at hA; rw [hpb] at hB
    have hden : hi - lo ≠ 0 := (sub_pos.2 hlohi).ne'
    have hslope : T.p hi - T.p lo = hi - lo := by
      have hsub : b - a = ((b - a) / (hi - lo)) * (T.p hi - T.p lo) := by
        calc b - a
            = ((1 - (b - lo) / (hi - lo)) * T.p lo + ((b - lo) / (hi - lo)) * T.p hi) -
              ((1 - (a - lo) / (hi - lo)) * T.p lo + ((a - lo) / (hi - lo)) * T.p hi) :=
                congrArg₂ (· - ·) hB hA
          _ = ((b - a) / (hi - lo)) * (T.p hi - T.p lo) := by field_simp [hden]; ring
      have hba_ne : b - a ≠ 0 := (sub_pos.2 hab).ne'
      have hmul : (b - a) * (T.p hi - T.p lo) = (b - a) * (hi - lo) := by
        field_simp [hden] at hsub; nlinarith
      exact mul_left_cancel₀ hba_ne hmul
    have hbase : T.p lo = lo := by field_simp [hden] at hA; nlinarith
    rw [hU, hbase]
    have hphi : T.p hi = hi := by linarith
    rw [hphi]; field_simp [hden]; ring
  intro u hu
  by_contra hne
  rcases lt_or_gt_of_ne (show u ≠ a from fun h => hne (h ▸ hpa)) with hua | hau
  · let Bad : Set ℝ := {z : ℝ | z ∈ Set.Icc u a ∧ (T.p z = 0 ∨ T.q z = 0)}
    have hu_bad : u ∈ Bad := by
      refine ⟨⟨le_rfl, hua.le⟩, ?_⟩
      have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      have hpI := T.p_mem_Icc huI
      have hqI := T.q_mem_Icc huI
      have hp_lt1 : T.p u < 1 :=
        lt_of_le_of_lt (T.p_mono huI ⟨ha0.le, by linarith⟩ hua.le) (by linarith)
      have hq_lt1 : T.q u < 1 :=
        lt_of_le_of_lt (T.q_mono huI ⟨ha0.le, by linarith⟩ hua.le)
          (by dsimp only; rw [hpa]; linarith)
      by_contra hneither; push Not at hneither
      exact hne (haff_of_int u hu ⟨lt_of_le_of_ne hpI.1 (Ne.symm hneither.1), hp_lt1⟩
        ⟨lt_of_le_of_ne hqI.1 (Ne.symm hneither.2), hq_lt1⟩)
    let c := sSup Bad
    have hBad_bdd : BddAbove Bad := ⟨a, fun _ h => h.1.2⟩
    have hc_ge : u ≤ c := le_csSup hBad_bdd hu_bad
    have hc_le : c ≤ a := csSup_le ⟨u, hu_bad⟩ fun _ h => h.1.2
    have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
    have hc_bad : T.p c = 0 ∨ T.q c = 0 := by
      by_contra hpos; push Not at hpos
      have hp_pos : 0 < T.p c := lt_of_le_of_ne (T.p_mem_Icc hc_Icc).1 (Ne.symm hpos.1)
      have hq_pos : 0 < T.q c := lt_of_le_of_ne (T.q_mem_Icc hc_Icc).1 (Ne.symm hpos.2)
      have hcont_q : ContinuousOn T.q (Set.Icc 0 1) :=
        (continuousOn_const.mul continuousOn_id).sub hT_cont
      obtain ⟨δ1, hδ1, h1⟩ :=
        Metric.continuousWithinAt_iff.1 (hT_cont c hc_Icc) (T.p c / 2) (by positivity)
      obtain ⟨δ2, hδ2, h2⟩ :=
        Metric.continuousWithinAt_iff.1 (hcont_q c hc_Icc) (T.q c / 2) (by positivity)
      let δ := min δ1 δ2
      obtain ⟨z, hzBad, hz_gt⟩ :=
        exists_lt_of_lt_csSup ⟨u, hu_bad⟩ (show c - δ < c by linarith [lt_min hδ1 hδ2])
      have hz_le : z ≤ c := le_csSup hBad_bdd hzBad
      have hz_Icc : z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hu.1, hzBad.1.1], by linarith [hzBad.1.2]⟩
      have hdist : dist z c < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hz_le)]; linarith
      have hpz := h1 hz_Icc (lt_of_lt_of_le hdist (min_le_left _ _))
      have hqz := h2 hz_Icc (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at hpz hqz
      rcases hzBad.2 with hp0 | hq0
      · rw [hp0, zero_sub, abs_neg, abs_of_pos hp_pos] at hpz; linarith
      · rw [hq0, zero_sub, abs_neg, abs_of_pos hq_pos] at hqz; linarith
    have hc_lt_a : c < a := lt_of_le_of_ne hc_le fun h => by
      rw [h, hpa] at hc_bad
      rcases hc_bad with h0 | h0
      · linarith
      · rw [MonoCurve.q_eq] at h0; rw [hpa] at h0; linarith
    have hTpc : T.p c = c := by
      by_contra hne_c
      let η := |T.p c - c|
      have hη : 0 < η := abs_pos.2 (sub_ne_zero.2 hne_c)
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.continuousWithinAt_iff.1 (hT_cont c hc_Icc) (η / 3) (by positivity)
      let step := min (min (δ / 2) (η / 3)) ((a - c) / 2)
      have hstep_pos : 0 < step := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
      let z := c + step
      have hz_gt : c < z := by dsimp [z]; linarith
      have hz_lt : z < a := by
        dsimp [z]; linarith [min_le_right (min (δ / 2) (η / 3)) ((a - c) / 2)]
      have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
      have hz_Icc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩
      have hz_notBad : z ∉ Bad := fun h => not_lt_of_ge (le_csSup hBad_bdd h) hz_gt
      have hp_pos : 0 < T.p z := lt_of_le_of_ne (T.p_mem_Icc hz_Icc).1 fun h =>
        hz_notBad ⟨⟨by linarith, hz_lt.le⟩, Or.inl h.symm⟩
      have hq_pos : 0 < T.q z := lt_of_le_of_ne (T.q_mem_Icc hz_Icc).1 fun h =>
        hz_notBad ⟨⟨by linarith, hz_lt.le⟩, Or.inr h.symm⟩
      have hp_lt1 : T.p z < 1 :=
        lt_of_le_of_lt (T.p_mono hz_Icc ⟨ha0.le, by linarith⟩ hz_lt.le) (by linarith)
      have hq_lt1 : T.q z < 1 :=
        lt_of_le_of_lt (T.q_mono hz_Icc ⟨ha0.le, by linarith⟩ hz_lt.le)
          (by dsimp only; rw [hpa]; linarith)
      have hTpz : T.p z = z := haff_of_int z hz_Ioo ⟨hp_pos, hp_lt1⟩ ⟨hq_pos, hq_lt1⟩
      have hdist : dist z c < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz_gt)]
        have : z - c = step := by dsimp [z]; ring
        have hstep_δ : step ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have h1 := hclose hz_Icc hdist
      rw [hTpz, Real.dist_eq] at h1
      have h2 : |z - c| ≤ η / 3 := by
        rw [abs_of_pos (sub_pos.2 hz_gt), show z - c = step by dsimp [z]; ring]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have htri := abs_sub_le (T.p c) z c
      rw [abs_sub_comm (T.p c) z] at htri
      dsimp only [η] at h1 h2; linarith
    rcases hc_bad with h0 | h0
    · linarith [hu.1]
    · rw [MonoCurve.q_eq] at h0; rw [hTpc] at h0; linarith [hu.1]
  · let Bad : Set ℝ := {z : ℝ | z ∈ Set.Icc a u ∧ (T.p z = 1 ∨ T.q z = 1)}
    have hu_bad : u ∈ Bad := by
      refine ⟨⟨hau.le, le_rfl⟩, ?_⟩
      have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      have hpI := T.p_mem_Icc huI
      have hqI := T.q_mem_Icc huI
      have hp_pos : 0 < T.p u :=
        lt_of_lt_of_le (by linarith : 0 < T.p a) (T.p_mono ⟨ha0.le, by linarith⟩ huI hau.le)
      have hq_pos : 0 < T.q u :=
        lt_of_lt_of_le (by rw [MonoCurve.q_eq]; rw [hpa]; linarith : 0 < T.q a)
          (T.q_mono ⟨ha0.le, by linarith⟩ huI hau.le)
      by_contra hneither; push Not at hneither
      exact hne (haff_of_int u hu ⟨hp_pos, lt_of_le_of_ne hpI.2 hneither.1⟩
        ⟨hq_pos, lt_of_le_of_ne hqI.2 hneither.2⟩)
    let c := sInf Bad
    have hBad_bdd : BddBelow Bad := ⟨a, fun _ h => h.1.1⟩
    have hc_ge : a ≤ c := le_csInf ⟨u, hu_bad⟩ fun _ h => h.1.1
    have hc_le : c ≤ u := csInf_le hBad_bdd hu_bad
    have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
    have hc_bad : T.p c = 1 ∨ T.q c = 1 := by
      by_contra hlt1; push Not at hlt1
      have hp_lt : T.p c < 1 := lt_of_le_of_ne (T.p_mem_Icc hc_Icc).2 hlt1.1
      have hq_lt : T.q c < 1 := lt_of_le_of_ne (T.q_mem_Icc hc_Icc).2 hlt1.2
      have hcont_q : ContinuousOn T.q (Set.Icc 0 1) :=
        (continuousOn_const.mul continuousOn_id).sub hT_cont
      obtain ⟨δ1, hδ1, h1⟩ :=
        Metric.continuousWithinAt_iff.1 (hT_cont c hc_Icc) ((1 - T.p c) / 2) (by positivity)
      obtain ⟨δ2, hδ2, h2⟩ :=
        Metric.continuousWithinAt_iff.1 (hcont_q c hc_Icc) ((1 - T.q c) / 2) (by positivity)
      let δ := min δ1 δ2
      obtain ⟨z, hzBad, hz_lt⟩ :=
        exists_lt_of_csInf_lt ⟨u, hu_bad⟩ (show c < c + δ by linarith [lt_min hδ1 hδ2])
      have hz_ge : c ≤ z := csInf_le hBad_bdd hzBad
      have hz_Icc : z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hzBad.1.1], by linarith [hu.2, hzBad.1.2]⟩
      have hdist : dist z c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hz_ge)]; linarith
      have hpz := h1 hz_Icc (lt_of_lt_of_le hdist (min_le_left _ _))
      have hqz := h2 hz_Icc (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at hpz hqz
      rcases hzBad.2 with hp1 | hq1
      · rw [hp1, abs_of_pos (by linarith)] at hpz; linarith
      · rw [hq1, abs_of_pos (by linarith)] at hqz; linarith
    have hc_gt_a : a < c := lt_of_le_of_ne hc_ge fun h => by
      rw [← h, hpa] at hc_bad
      rcases hc_bad with h1 | h1
      · linarith
      · rw [MonoCurve.q_eq] at h1; rw [hpa] at h1; linarith
    have hTpc : T.p c = c := by
      by_contra hne_c
      let η := |T.p c - c|
      have hη : 0 < η := abs_pos.2 (sub_ne_zero.2 hne_c)
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.continuousWithinAt_iff.1 (hT_cont c hc_Icc) (η / 3) (by positivity)
      let step := min (min (δ / 2) (η / 3)) ((c - a) / 2)
      have hstep_pos : 0 < step := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
      let z := c - step
      have hz_gt : a < z := by
        dsimp [z]; linarith [min_le_right (min (δ / 2) (η / 3)) ((c - a) / 2)]
      have hz_lt : z < c := by dsimp [z]; linarith
      have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
      have hz_Icc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩
      have hz_notBad : z ∉ Bad := fun h => not_lt_of_ge (csInf_le hBad_bdd h) hz_lt
      have hp_lt1 : T.p z < 1 := lt_of_le_of_ne (T.p_mem_Icc hz_Icc).2 fun h =>
        hz_notBad ⟨⟨hz_gt.le, by linarith⟩, Or.inl h⟩
      have hq_lt1 : T.q z < 1 := lt_of_le_of_ne (T.q_mem_Icc hz_Icc).2 fun h =>
        hz_notBad ⟨⟨hz_gt.le, by linarith⟩, Or.inr h⟩
      have hp_pos : 0 < T.p z :=
        lt_of_lt_of_le (by linarith : 0 < T.p a) (T.p_mono ⟨ha0.le, by linarith⟩ hz_Icc hz_gt.le)
      have hq_pos : 0 < T.q z :=
        lt_of_lt_of_le (by rw [MonoCurve.q_eq]; rw [hpa]; linarith : 0 < T.q a)
          (T.q_mono ⟨ha0.le, by linarith⟩ hz_Icc hz_gt.le)
      have hTpz : T.p z = z := haff_of_int z hz_Ioo ⟨hp_pos, hp_lt1⟩ ⟨hq_pos, hq_lt1⟩
      have hdist : dist z c < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hz_lt)]
        have : c - z = step := by dsimp [z]; ring
        have hstep_δ : step ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have h1 := hclose hz_Icc hdist
      rw [hTpz, Real.dist_eq] at h1
      have h2 : |z - c| ≤ η / 3 := by
        rw [abs_of_neg (sub_neg.2 hz_lt), show -(z - c) = step by dsimp [z]; ring]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have htri := abs_sub_le (T.p c) z c
      rw [abs_sub_comm (T.p c) z] at htri
      dsimp only [η] at h1 h2; linarith
    rcases hc_bad with h1 | h1
    · linarith [hu.2]
    · rw [MonoCurve.q_eq] at h1; rw [hTpc] at h1; linarith [hu.2]

private theorem unate_extract_atMinion {M' : Minion Bool Bool} (hid' : IsIdempotentMinion M')
    {T : MonoCurve}
    (hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M'.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false))
    (hall_diag : ∀ u ∈ Set.Ioo (0 : ℝ) 1, T.p u = u) : atMinion.Sub M' := by
  rw [atMinion_sub_iff]
  intro m
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨g, hg_mem, _⟩ := hssm (w := 1) (h := 1) (by omega) (by omega)
    let π : Fin (1 + 1) → Fin (0 + 1 + 0) := fun _ => ⟨0, by omega⟩
    have hEq : minor g π = atFun 0 := funext fun z => by
      have harg : (fun i : Fin (1 + 1) => z (π i)) = fun _ => z ⟨0, by omega⟩ := rfl
      rw [minor, harg, hid' _ g hg_mem (z ⟨0, by omega⟩)]
      have hcard0 : (Finset.univ.filter fun j : Fin 0 => z (Fin.natAdd (0 + 1) j) = true).card =
          0 := by simp
      rw [atFun_apply]
      rw [hcard0]
      cases hz : z ⟨0, by omega⟩
      · have hcard1 : (Finset.univ.filter fun i : Fin 1 => z (Fin.castAdd 0 i) = true).card =
            0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; have hi : Fin.castAdd 0 i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi, hz]; decide
        rw [hcard1]; decide
      · have hcard1 : (Finset.univ.filter fun i : Fin 1 => z (Fin.castAdd 0 i) = true).card =
            1 := by
          have hall : (Finset.univ.filter fun i : Fin 1 => z (Fin.castAdd 0 i) = true) =
              Finset.univ := by
            rw [Finset.filter_eq_self]
            intro i _; have hi : Fin.castAdd 0 i = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hi, hz]
          rw [hall]; simp
        rw [hcard1]; decide
    exact hEq ▸ M'.minor_closed (by omega) (by omega) π hg_mem
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨g, hg_mem, hg_spec⟩ := hssm (w := m + 1) (h := m) (by omega) hm_pos
    have hEq : g = atFun m := funext fun z => by
      let x : Fin (m + 1) → Bool := fun i => z (Fin.castAdd m i)
      let y : Fin m → Bool := fun j => z (Fin.natAdd (m + 1) j)
      have hcc : z = concatVec x y := by
        ext k; cases k using Fin.addCases <;> simp [concatVec_eq_append, x, y]
      have hat : atFun m z = decide (weight y < weight x) := rfl
      rw [hat, hcc]
      by_cases h00 : weight x = 0 ∧ weight y = 0
      · rw [h00.1, h00.2, eq_const_false_of_weight_zero h00.1, eq_const_false_of_weight_zero h00.2,
          concatVec_const, hid' _ g hg_mem false]; decide
      · by_cases h11 : weight x = m + 1 ∧ weight y = m
        · rw [h11.1, h11.2, eq_const_true_of_weight_eq h11.1, eq_const_true_of_weight_eq h11.2,
            concatVec_const, hid' _ g hg_mem true, decide_eq_true (Nat.lt_succ_self m)]
        · have hwx_le : weight x ≤ m + 1 := by simpa using weight_le x
          have hwy_le : weight y ≤ m := by simpa using weight_le y
          have hs_Ioo : ((weight x : ℝ) / ((m + 1 : ℕ) : ℝ) + (weight y : ℝ) / (m : ℝ)) / 2 ∈
              Set.Ioo (0 : ℝ) 1 := by
            constructor
            · have hpos : 0 < weight x ∨ 0 < weight y := by omega
              rcases hpos with h | h <;> positivity
            · have hlt : weight x < m + 1 ∨ weight y < m := by omega
              have h1 : (weight x : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
                (div_le_one (by positivity)).2 (by exact_mod_cast hwx_le)
              have h2 : (weight y : ℝ) / (m : ℝ) ≤ 1 :=
                (div_le_one (by positivity)).2 (by exact_mod_cast hwy_le)
              rcases hlt with h | h
              · have h1' : (weight x : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 :=
                  (div_lt_one (by positivity)).2 (by exact_mod_cast h)
                linarith
              · have h2' : (weight y : ℝ) / (m : ℝ) < 1 :=
                  (div_lt_one (by positivity)).2 (by exact_mod_cast h)
                linarith
          have hTs := hall_diag _ hs_Ioo
          by_cases hgt_xy : weight y < weight x
          · rw [decide_eq_true hgt_xy]
            refine (hg_spec x y).1 ?_
            rw [MonoCurve.gt_iff]; rw [hTs]
            have hdiv : (weight y : ℝ) / (m : ℝ) < (weight x : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              have hwy_lt : weight y < m := by omega
              have hnat : weight y * (m + 1) < weight x * m := by nlinarith
              exact_mod_cast hnat
            linarith
          · rw [decide_eq_false hgt_xy]
            refine (hg_spec x y).2 ?_
            rw [MonoCurve.lt_iff]; rw [hTs]
            have hdiv : (weight x : ℝ) / ((m + 1 : ℕ) : ℝ) < (weight y : ℝ) / (m : ℝ) := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              have hnat : weight x * m < weight y * (m + 1) := by
                have : weight x ≤ weight y := Nat.le_of_not_lt hgt_xy
                have hpos_y : 0 < weight y := by omega
                nlinarith
              exact_mod_cast hnat
            linarith
    exact hEq ▸ hg_mem

/-! ### Case 2B: Unique Diagonal Intersection (`MIN`, `MAX`, or `THR_t`) -/

private theorem unate_extract_unique_diag {M' : Minion Bool Bool}
    (hun' : IsUnateMinion M') (hid' : IsIdempotentMinion M') {T : MonoCurve}
    (hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M'.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false))
    {t : ℝ} (htIoo : t ∈ Set.Ioo (0 : ℝ) 1)
    (hunique : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ≠ t → T.p s ≠ s) :
    maxMinion.Sub M' ∨ minMinion.Sub M' ∨ (∃ t' ∈ Set.Ioo (0 : ℝ) 1, (thrMinion t').Sub M') := by
  have hT_cont : ContinuousOn T.p (Set.Icc 0 1) := monoCurve_continuousOn_p T
  have hcs : ContinuousOn (fun u => T.p u - u) (Set.Icc 0 1) := hT_cont.sub continuousOn_id
  have hconst_L : (∀ s ∈ Set.Ioo (0 : ℝ) t, s < T.p s) ∨
      (∀ s ∈ Set.Ioo (0 : ℝ) t, T.p s < s) := by
    rcases continuousOn_nonvanishing_const_sign htIoo.1
        (hcs.mono (Set.Icc_subset_Icc le_rfl htIoo.2.le))
        (fun s hs => sub_ne_zero.2 (hunique s ⟨hs.1, lt_trans hs.2 htIoo.2⟩ hs.2.ne)) with h | h
    · exact Or.inl fun s hs => sub_pos.1 (h s hs)
    · exact Or.inr fun s hs => sub_neg.1 (h s hs)
  have hconst_R : (∀ s ∈ Set.Ioo t 1, s < T.p s) ∨ (∀ s ∈ Set.Ioo t 1, T.p s < s) := by
    rcases continuousOn_nonvanishing_const_sign htIoo.2
        (hcs.mono (Set.Icc_subset_Icc htIoo.1.le le_rfl))
        (fun s hs => sub_ne_zero.2 (hunique s ⟨lt_trans htIoo.1 hs.1, hs.2⟩ hs.1.ne')) with h | h
    · exact Or.inl fun s hs => sub_pos.1 (h s hs)
    · exact Or.inr fun s hs => sub_neg.1 (h s hs)
  rcases hconst_L with hL_gt | hL_lt <;> rcases hconst_R with hR_gt | hR_lt
  · -- `s < T.p s` on both `(0, t)` and `(t, 1)` ⇒ `MIN ⊆ M'`.
    right; left; rw [minMinion_sub_iff]
    intro m hm
    obtain ⟨k, hmk, hk_nt⟩ := exists_noninteger_mul htIoo m
    have hk_pos : 0 < k := by omega
    obtain ⟨g, hg_mem, hg_spec⟩ := hssm (w := k) (h := k) hk_pos hk_pos
    let π : Fin (k + k) → Fin k := Fin.addCases id id
    have heq : minor g π = minFun k := funext fun x => by
      rw [minor, comp_addCases_id x]
      by_cases hwk : weight x = k
      · rw [eq_const_true_of_weight_eq hwk, concatVec_const,
        hid' _ g hg_mem true]; simp [minFun_apply]
      · have hmf : minFun k x = false := by
          simp only [minFun_apply, decide_eq_false_iff_not, not_forall]
          by_contra hall; push Not at hall
          exact hwk (by simp [weight, Finset.filter_true_of_mem (fun j _ => hall j)])
        rw [hmf]
        by_cases hw0 : weight x = 0
        · rw [eq_const_false_of_weight_zero hw0, concatVec_const, hid' _ g hg_mem false]
        · have hw_pos : 0 < weight x := Nat.pos_of_ne_zero hw0
          have hw_lt : weight x < k := lt_of_le_of_ne (by simpa using weight_le x) hwk
          have hsI : (weight x : ℝ) / (k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast hw_lt)⟩
          have hs_ne : (weight x : ℝ) / (k : ℝ) ≠ t := fun h =>
            hk_nt (weight x) (by rw [← h]; field_simp [(by positivity : (k : ℝ) ≠ 0)])
          refine (hg_spec x x).2 ?_
          rw [MonoCurve.lt_iff]
          rw [show ((weight x : ℝ) / (k : ℝ) + (weight x : ℝ) / (k : ℝ)) / 2 =
            (weight x : ℝ) / (k : ℝ) by ring]
          rcases lt_or_gt_of_ne hs_ne with h1 | h1
          · exact hL_gt _ ⟨hsI.1, h1⟩
          · exact hR_gt _ ⟨h1, hsI.2⟩
    have hmink : M'.mem (by omega) (minFun k) :=
      heq ▸ M'.minor_closed (by omega) (by omega) π hg_mem
    let σ : Fin k → Fin m := fun i => if h : i.val < m then ⟨i.val, h⟩ else ⟨0, hm⟩
    have hminm : minor (minFun k) σ = minFun m := funext fun x => by
      simp only [minor, minFun_apply]; congr 1; apply propext
      exact ⟨fun h i => by simpa [σ, i.isLt] using h ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩,
        fun h i => h (σ i)⟩
    exact hminm ▸ M'.minor_closed (by omega) hm σ hmink
  · -- `s < T.p s` on `(0, t)` and `T.p s < s` on `(t, 1)` ⇒ `THR_t ⊆ M'`.
    right; right; refine ⟨t, htIoo, ?_⟩
    rw [thrMinion_sub_iff]
    intro m hm hnt
    obtain ⟨g, hg_mem, hg_spec⟩ := hssm hm hm
    let π : Fin (m + m) → Fin m := Fin.addCases id id
    have heq : minor g π = thrFun t m := funext fun x => by
      rw [minor, comp_addCases_id x]
      by_cases hw0 : weight x = 0
      · rw [eq_const_false_of_weight_zero hw0, concatVec_const, hid' _ g hg_mem false]
        symm; rw [thrFun_eq_false_iff]
        rw [show weight (fun _ : Fin m => false) = 0 by simp [weight], Nat.cast_zero]
        exact mul_nonneg htIoo.1.le (Nat.cast_nonneg _)
      · by_cases hwm : weight x = m
        · rw [eq_const_true_of_weight_eq hwm, concatVec_const, hid' _ g hg_mem true]
          symm; rw [thrFun_eq_true_iff]
          rw [show weight (fun _ : Fin m => true) = m by simp [weight]]
          nlinarith [show (0 : ℝ) < (m : ℝ) by positivity, htIoo.2]
        · have hw_pos : 0 < weight x := Nat.pos_of_ne_zero hw0
          have hw_lt : weight x < m := lt_of_le_of_ne (by simpa using weight_le x) hwm
          have hsI : (weight x : ℝ) / (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast hw_lt)⟩
          have hs_ne : (weight x : ℝ) / (m : ℝ) ≠ t := fun h =>
            hnt (weight x) (by rw [← h]; field_simp [(by positivity : (m : ℝ) ≠ 0)])
          rcases lt_or_gt_of_ne hs_ne with h1 | h1
          · rw [show thrFun t m x = false by
              rw [thrFun_eq_false_iff]
              exact ((div_lt_iff₀ (by positivity)).1 h1).le]
            refine (hg_spec x x).2 ?_
            rw [MonoCurve.lt_iff]
            rw [show ((weight x : ℝ) / (m : ℝ) + (weight x : ℝ) / (m : ℝ)) / 2 =
              (weight x : ℝ) / (m : ℝ) by ring]
            exact hL_gt _ ⟨hsI.1, h1⟩
          · rw [show thrFun t m x = true by
              rw [thrFun_eq_true_iff]; exact (lt_div_iff₀ (by positivity)).1 h1]
            refine (hg_spec x x).1 ?_
            rw [MonoCurve.gt_iff]
            rw [show ((weight x : ℝ) / (m : ℝ) + (weight x : ℝ) / (m : ℝ)) / 2 =
              (weight x : ℝ) / (m : ℝ) by ring]
            exact hR_lt _ ⟨h1, hsI.2⟩
    exact heq ▸ M'.minor_closed (by omega) hm π hg_mem
  · -- Impossible: `T.p s < s` on `(0, t)` and `s < T.p s` on `(t, 1)` contradicts unateness!
    exfalso
    let m₀ : ℕ := max 3 (Nat.ceil (max (2 / t) (2 / (1 - t))) + 1)
    obtain ⟨m, hm_ge, _⟩ := exists_noninteger_mul htIoo m₀
    have hm3 : 3 ≤ m := le_trans (le_max_left 3 _) hm_ge
    have h1m_lt : (1 : ℝ) / (m : ℝ) < t := by
      have h1 : 2 / t ≤ (m : ℝ) :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans
          (by exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right 3 _).trans hm_ge)))
      rw [div_lt_iff₀ (by positivity)]
      have := (div_le_iff₀ htIoo.1).1 h1; linarith
    have hm1_gt : t < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      have h1 : 2 / (1 - t) ≤ (m : ℝ) :=
        (le_max_right _ _).trans ((Nat.le_ceil _).trans
          (by exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right 3 _).trans hm_ge)))
      rw [lt_div_iff₀ (by positivity), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have := (div_le_iff₀ (sub_pos.2 htIoo.2)).1 h1; linarith
    obtain ⟨g, hg_mem, hg_spec⟩ := hssm (w := m) (h := m) (by omega) (by omega)
    let π : Fin (m + m) → Fin m := Fin.addCases id id
    let e : (Fin m → Bool) → Bool := minor g π
    have he_un : IsUnate e := hun' (by omega) e (M'.minor_closed (by omega) (by omega) π hg_mem)
    have he_id : IsIdempotent e :=
      hid' (by omega) e (M'.minor_closed (by omega) (by omega) π hg_mem)
    have he_0 : e (fun _ => false) = false := he_id false
    let x1 : Fin m → Bool := fun j => decide (j.val = 0)
    have hwx1 : weight x1 = 1 := by
      have heq : (Finset.univ.filter fun j : Fin m => x1 j = true) = {⟨0, by omega⟩} := by
        ext j; simp [x1, Fin.ext_iff]
      rw [weight, heq, Finset.card_singleton]
    have he_x1 : e x1 = true := by
      rw [show e x1 = g (concatVec x1 x1) by simp only [e, minor, π, comp_addCases_id]]
      refine (hg_spec x1 x1).1 ?_
      rw [MonoCurve.gt_iff, hwx1, Nat.cast_one]
      dsimp only
      rw [show ((1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ)) / 2 = (1 : ℝ) / (m : ℝ) by ring]
      exact hL_lt _ ⟨by positivity, h1m_lt⟩
    have hall_up : ∀ j : Fin m, ∀ y : Fin m → Bool,
        e (Function.update y j false) ≤ e (Function.update y j true) := by
      intro j
      rcases he_un j with hup | hdn
      · exact hup
      · exfalso
        let ej : Fin m → Bool := fun r => decide (r = j)
        have hwej : weight ej = 1 := by
          have heq : (Finset.univ.filter fun r : Fin m => ej r = true) = {j} := by
            ext r; simp [ej]
          rw [weight, heq, Finset.card_singleton]
        have he_ej : e ej = true := by
          rw [show e ej = g (concatVec ej ej) by simp only [e, minor, π, comp_addCases_id]]
          refine (hg_spec ej ej).1 ?_
          rw [MonoCurve.gt_iff, hwej, Nat.cast_one]
          dsimp only
          rw [show ((1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ)) / 2 = (1 : ℝ) / (m : ℝ) by ring]
          exact hL_lt _ ⟨by positivity, h1m_lt⟩
        have h0 := hdn (fun _ => false)
        have hu0 : Function.update (fun _ : Fin m => false) j false = fun _ => false := by
          ext r; by_cases hr : r = j <;> simp [hr]
        have hu1 : Function.update (fun _ : Fin m => false) j true = ej := by
          ext r; by_cases hr : r = j <;> simp [hr, ej]
        rw [hu0, hu1, he_0, he_ej] at h0; exact absurd h0 (by decide)
    have he_mono : Monotone e := by
      intro u v huv
      have hstep : ∀ (S : Finset (Fin m)), e u ≤ e (fun j => if j ∈ S then v j else u j) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          refine ih.trans ?_
          let w_s : Fin m → Bool := fun j => if j ∈ S then v j else u j
          have hle : w_s a ≤ v a := by simp [w_s, ha, huv a]
          have heq : (fun j => if j ∈ insert a S then v j else u j) =
              Function.update w_s a (v a) := by
            ext j; by_cases hj : j = a <;> simp [w_s, hj]
          rw [heq]
          cases hwa : w_s a <;> cases hva : v a
          · rw [Function.update_eq_self_iff.2 hwa.symm]
          · have h1 := hall_up a w_s
            rwa [Function.update_eq_self_iff.2 hwa.symm] at h1
          · rw [hwa, hva] at hle; exact absurd hle (by decide)
          · rw [Function.update_eq_self_iff.2 hwa.symm]
      simpa using hstep Finset.univ
    let xm1' : Fin m → Bool := fun j => decide (j.val ≠ 1)
    have hwxm1' : weight xm1' = m - 1 := by
      have heq : (Finset.univ.filter fun j : Fin m => xm1' j = true) =
          Finset.univ.erase ⟨1, by omega⟩ := by
        ext j; simp [xm1', Fin.ext_iff]
      rw [weight, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    have he_xm1' : e xm1' = false := by
      rw [show e xm1' = g (concatVec xm1' xm1') by simp only [e, minor, π, comp_addCases_id]]
      refine (hg_spec xm1' xm1').2 ?_
      rw [MonoCurve.lt_iff, hwxm1']
      dsimp only
      rw [show (((m - 1 : ℕ) : ℝ) / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / (m : ℝ)) / 2 =
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) by ring]
      exact hR_gt _ ⟨hm1_gt, (div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : m - 1 <
        m))⟩
    have hle_vec : x1 ≤ xm1' := fun j => by dsimp [x1, xm1']; by_cases h : j.val = 0 <;> simp [h]
    have hcontra := he_mono hle_vec
    rw [he_x1, he_xm1'] at hcontra; exact absurd hcontra (by decide)
  · -- `T.p s < s` on both `(0, t)` and `(t, 1)` ⇒ `MAX ⊆ M'`.
    left; rw [maxMinion_sub_iff]
    intro m hm
    obtain ⟨k, hmk, hk_nt⟩ := exists_noninteger_mul htIoo m
    have hk_pos : 0 < k := by omega
    obtain ⟨g, hg_mem, hg_spec⟩ := hssm (w := k) (h := k) hk_pos hk_pos
    let π : Fin (k + k) → Fin k := Fin.addCases id id
    have heq : minor g π = maxFun k := funext fun x => by
      rw [minor, comp_addCases_id x]
      by_cases hw0 : weight x = 0
      · rw [eq_const_false_of_weight_zero hw0, concatVec_const, hid' _ g hg_mem false]
        simp [maxFun_apply]
      · have hmt : maxFun k x = true := by
          simp only [maxFun_apply, decide_eq_true_eq]
          obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hw0)
          exact ⟨j, (Finset.mem_filter.1 hj).2⟩
        rw [hmt]
        by_cases hwk : weight x = k
        · rw [eq_const_true_of_weight_eq hwk, concatVec_const, hid' _ g hg_mem true]
        · have hw_pos : 0 < weight x := Nat.pos_of_ne_zero hw0
          have hw_lt : weight x < k := lt_of_le_of_ne (by simpa using weight_le x) hwk
          have hsI : (weight x : ℝ) / (k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast hw_lt)⟩
          have hs_ne : (weight x : ℝ) / (k : ℝ) ≠ t := fun h =>
            hk_nt (weight x) (by rw [← h]; field_simp [(by positivity : (k : ℝ) ≠ 0)])
          refine (hg_spec x x).1 ?_
          rw [MonoCurve.gt_iff]
          rw [show ((weight x : ℝ) / (k : ℝ) + (weight x : ℝ) / (k : ℝ)) / 2 =
            (weight x : ℝ) / (k : ℝ) by ring]
          rcases lt_or_gt_of_ne hs_ne with h1 | h1
          · exact hL_lt _ ⟨hsI.1, h1⟩
          · exact hR_lt _ ⟨h1, hsI.2⟩
    have hmaxk : M'.mem (by omega) (maxFun k) :=
      heq ▸ M'.minor_closed (by omega) (by omega) π hg_mem
    let σ : Fin k → Fin m := fun i => if h : i.val < m then ⟨i.val, h⟩ else ⟨0, hm⟩
    have hmaxm : minor (maxFun k) σ = maxFun m := funext fun x => by
      simp only [minor, maxFun_apply]; congr 1; apply propext
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩,
        fun ⟨i, hi⟩ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hmk⟩, by simpa [σ, i.isLt] using hi⟩⟩
    exact hmaxm ▸ M'.minor_closed (by omega) hm σ hmaxk

/-! ### Idempotent Core of Theorem 5.4 and Negation Reduction -/

private theorem unate_tractable_core_idempotent {M' : Minion Bool Bool}
    (hun' : IsUnateMinion M') (hid' : IsIdempotentMinion M')
    (hsharp' : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      M'.mem hn f ∧
        (volume : Measure (ℝ × ℝ)).real
          {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
            unateExpect f P.1 P.2 ∈ Set.Ioo ε (1 - ε)} < ε) :
    maxMinion.Sub M' ∨ minMinion.Sub M' ∨
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, (thrMinion t).Sub M') ∨ atMinion.Sub M' := by
  obtain ⟨_, _, _, T, hmem, hlt, hgt⟩ := regions_to_curve hun' hid' hsharp'
  have hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M'.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false) :=
    fun hw hh => sign_symmetric_minors hmem hlt hgt hw hh
  have hT_cont : ContinuousOn T.p (Set.Icc 0 1) := monoCurve_continuousOn_p T
  by_cases hD_empty : ∀ s ∈ Set.Ioo (0 : ℝ) 1, T.p s ≠ s
  · rcases continuousOn_nonvanishing_const_sign zero_lt_one (hT_cont.sub continuousOn_id)
        (fun s hs => sub_ne_zero.2 (hD_empty s hs)) with hall_gt' | hall_lt'
    · -- `s < T.p s` for all `s ∈ (0, 1)` ⇒ `MIN ⊆ M'`.
      right; left; rw [minMinion_sub_iff]
      intro m hm
      obtain ⟨g, hg_mem, hg_spec⟩ := hssm hm hm
      let π : Fin (m + m) → Fin m := Fin.addCases id id
      have hminor_eq : minor g π = minFun m := funext fun x => by
        rw [minor, comp_addCases_id x]
        by_cases hwm : weight x = m
        · rw [eq_const_true_of_weight_eq hwm, concatVec_const,
          hid' _ g hg_mem true]; simp [minFun_apply]
        · have hmin_f : minFun m x = false := by
            simp only [minFun_apply, decide_eq_false_iff_not, not_forall]
            by_contra hall; push Not at hall
            exact hwm (by simp [weight, Finset.filter_true_of_mem (fun j _ => hall j)])
          rw [hmin_f]
          by_cases hw0 : weight x = 0
          · rw [eq_const_false_of_weight_zero hw0, concatVec_const, hid' _ g hg_mem false]
          · have hw_pos : 0 < weight x := Nat.pos_of_ne_zero hw0
            have hw_lt : weight x < m := lt_of_le_of_ne (by simpa using weight_le x) hwm
            have hsI : (weight x : ℝ) / (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast hw_lt)⟩
            refine (hg_spec x x).2 ?_
            rw [MonoCurve.lt_iff]
            rw [show ((weight x : ℝ) / (m : ℝ) + (weight x : ℝ) / (m : ℝ)) / 2 =
              (weight x : ℝ) / (m : ℝ) by ring]
            exact sub_pos.1 (hall_gt' _ hsI)
      exact hminor_eq ▸ M'.minor_closed (by omega) hm π hg_mem
    · -- `T.p s < s` for all `s ∈ (0, 1)` ⇒ `MAX ⊆ M'`.
      left; rw [maxMinion_sub_iff]
      intro m hm
      obtain ⟨g, hg_mem, hg_spec⟩ := hssm hm hm
      let π : Fin (m + m) → Fin m := Fin.addCases id id
      have hminor_eq : minor g π = maxFun m := funext fun x => by
        rw [minor, comp_addCases_id x]
        by_cases hw0 : weight x = 0
        · rw [eq_const_false_of_weight_zero hw0, concatVec_const, hid' _ g hg_mem false]
          simp [maxFun_apply]
        · have hmax_t : maxFun m x = true := by
            simp only [maxFun_apply, decide_eq_true_eq]
            obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hw0)
            exact ⟨j, (Finset.mem_filter.1 hj).2⟩
          rw [hmax_t]
          by_cases hwm : weight x = m
          · rw [eq_const_true_of_weight_eq hwm, concatVec_const, hid' _ g hg_mem true]
          · have hw_pos : 0 < weight x := Nat.pos_of_ne_zero hw0
            have hw_lt : weight x < m := lt_of_le_of_ne (by simpa using weight_le x) hwm
            have hsI : (weight x : ℝ) / (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast hw_lt)⟩
            refine (hg_spec x x).1 ?_
            rw [MonoCurve.gt_iff]
            rw [show ((weight x : ℝ) / (m : ℝ) + (weight x : ℝ) / (m : ℝ)) / 2 =
              (weight x : ℝ) / (m : ℝ) by ring]
            exact sub_neg.1 (hall_lt' _ hsI)
      exact hminor_eq ▸ M'.minor_closed (by omega) hm π hg_mem
  · push Not at hD_empty
    obtain ⟨t, htIoo, ht_eq⟩ := hD_empty
    by_cases htwo : ∃ s ∈ Set.Ioo (0 : ℝ) 1, s ≠ t ∧ T.p s = s
    · obtain ⟨s, hsIoo, hst, hs_eq⟩ := htwo
      have hall_diag : ∀ u ∈ Set.Ioo (0 : ℝ) 1, T.p u = u := by
        rcases lt_or_gt_of_ne hst with hlt' | hgt'
        · exact unate_curve_all_diag hun' hssm hsIoo.1 hlt' htIoo.2 hs_eq ht_eq
        · exact unate_curve_all_diag hun' hssm htIoo.1 hgt' hsIoo.2 ht_eq hs_eq
      exact Or.inr (Or.inr (Or.inr (unate_extract_atMinion hid' hssm hall_diag)))
    · push Not at htwo
      rcases unate_extract_unique_diag hun' hid' hssm htIoo htwo with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

private theorem unateExpect_negFun {n : ℕ} {f : (Fin n → Bool) → Bool} (hu : IsUnate f) (p q : ℝ) :
    unateExpect (negFun f) q p = 1 - unateExpect f p q := by
  have hparam_eq : unateExpect (negFun f) q p =
      prodAverage (unateParam f p q) (boolReal (negFun f)) := by
    let r₁ := unateParam (negFun f) q p
    let r₂ := unateParam f p q
    have hiness (i : Fin n) (hne : r₁ i ≠ r₂ i) : ¬ IsEssential (negFun f) i := by
      intro hess
      have hf_ess : IsEssential f i := by
        obtain ⟨x, b, hb⟩ := hess; exact ⟨x, b, fun h => hb (by simp [negFun_apply, h])⟩
      have hnot_both : i ∉ domUp f ∩ domDown f := by
        rw [mem_domUp_inter_domDown_iff]; exact not_not.2 hf_ess
      have hiff : i ∈ domUp (negFun f) ↔ i ∉ domUp f := by
        rcases hu i with hup | hdn
        · have hmem : i ∈ domUp f := mem_domUp_iff.2 hup
          have hnotdn : i ∉ domDown f := fun hd => hnot_both (Finset.mem_inter.2 ⟨hmem, hd⟩)
          simp only [hmem, not_true_eq_false, iff_false, mem_domUp_iff, negFun_apply]
          intro hall; apply hnotdn; rw [mem_domDown_iff]; intro x
          have hax := hall x
          rcases Bool.eq_false_or_eq_true (f (Function.update x i false)) with h0 | h0 <;>
            rcases Bool.eq_false_or_eq_true (f (Function.update x i true)) with h1 | h1 <;>
            simp_all [Bool.le_iff_imp]
        · have hnotup : i ∉ domUp f := fun hu' =>
            hnot_both (Finset.mem_inter.2 ⟨hu', mem_domDown_iff.2 hdn⟩)
          simp only [hnotup, not_false_eq_true, iff_true, mem_domUp_iff, negFun_apply]
          intro x; have hdx := hdn x
          rcases Bool.eq_false_or_eq_true (f (Function.update x i false)) with h0 | h0 <;>
            rcases Bool.eq_false_or_eq_true (f (Function.update x i true)) with h1 | h1 <;>
            simp_all [Bool.le_iff_imp]
      dsimp only [r₁, r₂] at hne; rw [unateParam_apply, unateParam_apply] at hne
      by_cases hi : i ∈ domUp f
      · have : i ∉ domUp (negFun f) := fun h => (hiff.1 h) hi
        simp [hi, this] at hne
      · have : i ∈ domUp (negFun f) := hiff.2 hi
        simp [hi, this] at hne
    have hchg (r : Fin n → ℝ) (i : Fin n) (val : ℝ) (hni : ¬ IsEssential (negFun f) i) :
        prodAverage (Function.update r i val) (boolReal (negFun f)) =
          prodAverage r (boolReal (negFun f)) := by
      have hconst_i (x : Fin n → Bool) (b : Bool) :
          negFun f (Function.update x i b) = negFun f x := by
        by_contra h; exact hni ⟨x, b, Ne.symm h⟩
      have hcalc (s : Fin n → ℝ) :
          prodAverage s (boolReal (negFun f)) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
              (∏ j ∈ Finset.univ.erase i, if x j = true then s j else 1 - s j) *
                boolReal (negFun f) x := by
        simp only [prodAverage_eq_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i =
          true)]
        have hT : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
              prodWeight s x * boolReal (negFun f) x =
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
              s i * (∏ j ∈ Finset.univ.erase i, if x j = true then s j else 1 - s j) *
                boolReal (negFun f) x := by
          refine Finset.sum_bij (fun x _ => Function.update x i false)
            (fun _ _ => by simp)
            (fun x₁ h1 x₂ h2 heq => funext fun j => by
              by_cases hj : j = i
              · subst hj; rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
              · simpa [hj] using congrFun heq j)
            (fun y hy => ⟨Function.update y i true, by simp, funext fun j => by
              by_cases hj : j = i
              · subst hj; simp [(Finset.mem_filter.1 hy).2]
              · simp [hj]⟩)
            (fun x hx => ?_)
          have hxi : x i = true := (Finset.mem_filter.1 hx).2
          rw [prodWeight_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [boolReal_eq_bitVal, hconst_i x false, hxi, ↓reduceIte]
          congr 2
          refine Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hF : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = true),
              prodWeight s x * boolReal (negFun f) x =
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
              (1 - s i) * (∏ j ∈ Finset.univ.erase i, if x j = true then s j else 1 - s j) *
                boolReal (negFun f) x := by
          refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
          have hxi : x i = false := (Finset.mem_filter.1 hx).2
          rw [prodWeight_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [hxi, Bool.false_eq_true, ↓reduceIte]
        rw [hT, hF, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hcalc, hcalc]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hind : ∀ (S : Finset (Fin n)),
        prodAverage (fun i => if i ∈ S then r₁ i else r₂ i) (boolReal (negFun f)) =
          prodAverage r₂ (boolReal (negFun f)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        by_cases he : r₁ a = r₂ a
        · have heq : (fun i => if i ∈ insert a S then r₁ i else r₂ i) =
              fun i => if i ∈ S then r₁ i else r₂ i := funext fun i => by
            by_cases hia : i = a
            · subst hia; simp [ha, he]
            · simp [hia]
          rwa [heq]
        · have heq : (fun i => if i ∈ insert a S then r₁ i else r₂ i) =
              Function.update (fun i => if i ∈ S then r₁ i else r₂ i) a (r₁ a) :=
            funext fun i => by by_cases hia : i = a <;> simp [hia]
          rw [heq, hchg _ a (r₁ a) (hiness a he), ih]
    simpa [unateExpect_eq_prodAverage, r₁, r₂] using hind Finset.univ
  rw [hparam_eq]
  have h1 : ∑ x : Fin n → Bool, prodWeight (unateParam f p q) x = 1 := sum_prodWeight _
  simp only [prodAverage_eq_sum, unateExpect_eq_prodAverage]
  rw [← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hfx : f x <;> simp [negFun_apply, hfx]

/-- **Theorem 5.4** (*Tractable Unate PCSPs*, `monotonicity/s.unate.tex:144-150`,
`appendix/s.unate.tex:257-365`):
if a Boolean minion `M` of unate functions exhibits 2D sharp thresholds, then `M` contains a
constant function or includes one of `MAX`, `MIN`, `THR_t` (`t ∈ (0, 1)`), `AT`, or their
negated counterparts. -/
theorem unate_tractability {M : Minion Bool Bool} (hun : IsUnateMinion M)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      M.mem hn f ∧
        (volume : Measure (ℝ × ℝ)).real
          {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
            unateExpect f P.1 P.2 ∈ Set.Ioo ε (1 - ε)} < ε) :
    ContainsConstant M ∨ maxMinion.Sub M ∨ minMinion.Sub M ∨
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, (thrMinion t).Sub M) ∨ atMinion.Sub M ∨
      (negMinion maxMinion).Sub M ∨ (negMinion minMinion).Sub M ∨
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, (negMinion (thrMinion t)).Sub M) ∨
      (negMinion atMinion).Sub M := by
  by_cases hconst : ContainsConstant M
  · exact Or.inl hconst
  let M_id : Minion Bool Bool :=
    { mem := fun hn f => M.mem hn f ∧ IsIdempotent f
      minor_closed := fun hn hm π ⟨hf, hid⟩ =>
        ⟨M.minor_closed hn hm π hf, fun a => by simpa [minor, Function.comp_def] using hid a⟩ }
  let M_neg : Minion Bool Bool :=
    { mem := fun hn f => M.mem hn (negFun f) ∧ IsIdempotent f
      minor_closed := fun hn hm π ⟨hf, hid⟩ =>
        ⟨M.minor_closed hn hm π hf, fun a => by simpa [minor, Function.comp_def] using hid a⟩ }
  have hun_id : IsUnateMinion M_id := fun hn f hf => hun hn f hf.1
  have hun_neg : IsUnateMinion M_neg := fun hn f hf => by
    have hu := hun hn (negFun f) hf.1
    intro i; rcases hu i with hup | hdn
    · right; intro x
      have h1 := hup x; simp only [negFun_apply] at h1
      rcases Bool.eq_false_or_eq_true (f (Function.update x i false)) with hf0 | hf0 <;>
        rcases Bool.eq_false_or_eq_true (f (Function.update x i true)) with hf1 | hf1 <;>
        simp_all [Bool.le_iff_imp]
    · left; intro x
      have h1 := hdn x; simp only [negFun_apply] at h1
      rcases Bool.eq_false_or_eq_true (f (Function.update x i false)) with hf0 | hf0 <;>
        rcases Bool.eq_false_or_eq_true (f (Function.update x i true)) with hf1 | hf1 <;>
        simp_all [Bool.le_iff_imp]
  have hid_id : IsIdempotentMinion M_id := fun _ _ hf => hf.2
  have hid_neg : IsIdempotentMinion M_neg := fun _ _ hf => hf.2
  have hsplit_mem {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool) (hf : M.mem hn f) :
      M_id.mem hn f ∨ M_neg.mem hn (negFun f) := by
    let π1 : Fin n → Fin 1 := fun _ => 0
    have h1 : M.mem (by decide) (minor f π1) := M.minor_closed hn (by decide) π1 hf
    cases h0 : f (fun _ => false) <;> cases h1' : f (fun _ => true)
    · exfalso; apply hconst
      refine ⟨false, 1, by decide, ?_⟩
      have heq : (fun _ : Fin 1 → Bool => false) = minor f π1 := funext fun x => by
        dsimp only [minor, π1]
        cases hx : x 0
        · exact h0.symm
        · exact h1'.symm
      exact heq ▸ h1
    · left; refine ⟨hf, fun a => by cases a <;> assumption⟩
    · right
      have hnn : negFun (negFun f) = f := funext fun x => by simp [negFun_apply]
      exact ⟨show M.mem hn (negFun (negFun f)) by rwa [hnn],
        fun a => by cases a <;> simp [negFun_apply, h0, h1']⟩
    · exfalso; apply hconst
      refine ⟨true, 1, by decide, ?_⟩
      have heq : (fun _ : Fin 1 → Bool => true) = minor f π1 := funext fun x => by
        dsimp only [minor, π1]
        cases hx : x 0
        · exact h0.symm
        · exact h1'.symm
      exact heq ▸ h1
  by_cases hsharp_id : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      M_id.mem hn f ∧
        (volume : Measure (ℝ × ℝ)).real
          {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
            unateExpect f P.1 P.2 ∈ Set.Ioo ε (1 - ε)} < ε
  · rcases unate_tractable_core_idempotent hun_id hid_id hsharp_id with
        hM | hM | ⟨t, ht, hM⟩ | hM
    · exact Or.inr (Or.inl fun hn f hf => (hM hn f hf).1)
    · exact Or.inr (Or.inr (Or.inl fun hn f hf => (hM hn f hf).1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, fun hn f hf => (hM hn f hf).1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun hn f hf => (hM hn f hf).1))))
  · push Not at hsharp_id
    obtain ⟨ε₀, hε0, hno_id⟩ := hsharp_id
    have hsharp_neg : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
        M_neg.mem hn f ∧
          (volume : Measure (ℝ × ℝ)).real
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect f P.1 P.2 ∈ Set.Ioo ε (1 - ε)} < ε := by
      intro ε hε
      let ε' := min ε ε₀
      have hε' : 0 < ε' := lt_min hε hε0
      obtain ⟨n, hn, f, hf, hvol⟩ := hsharp ε' hε'
      have hneg_mem : M_neg.mem hn (negFun f) := by
        rcases hsplit_mem hn f hf with hid_f | hneg_f
        · exfalso
          have hge := hno_id n hn f hid_f
          have hsub : {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
                unateExpect f P.1 P.2 ∈ Set.Ioo ε₀ (1 - ε₀)} ⊆
              {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
                unateExpect f P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} := by
            intro P ⟨h1, h2, h3, h4⟩
            have hle : ε' ≤ ε₀ := min_le_right _ _
            exact ⟨h1, h2, lt_of_le_of_lt hle h3, lt_of_lt_of_le h4 (by linarith)⟩
          have hfin : (volume : Measure (ℝ × ℝ))
              {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
                unateExpect f P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} ≠ ⊤ := by
            refine ((measure_mono
              (s := {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
                unateExpect f P.1 P.2 ∈ Set.Ioo ε' (1 - ε')})
              (t := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
              fun Q h => ⟨h.1, h.2.1⟩).trans_lt ?_).ne
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
          have hle := measureReal_mono hsub hfin
          have : ε' ≤ ε₀ := min_le_right _ _
          linarith
        · exact hneg_f
      have hE_neg (p q : ℝ) : unateExpect (negFun f) q p = 1 - unateExpect f p q :=
        unateExpect_negFun (hun hn f hf) p q
      have hvol_eq : (volume : Measure (ℝ × ℝ)).real
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} =
          (volume : Measure (ℝ × ℝ)).real
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect f P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} := by
        have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ))
            (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
        have hpre : Prod.swap ⁻¹' {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} =
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect f P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} := by
          ext ⟨p, q⟩
          simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq, Set.mem_Ioo, hE_neg]
          constructor
          · rintro ⟨hq, hp, h1, h2⟩; exact ⟨hp, hq, by linarith, by linarith⟩
          · rintro ⟨hp, hq, h1, h2⟩; exact ⟨hq, hp, by linarith, by linarith⟩
        have hm : MeasurableSet {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} :=
          (measurableSet_Icc.preimage measurable_fst).inter
            ((measurableSet_Icc.preimage measurable_snd).inter
              (measurableSet_Ioo.preimage (continuous_unateExpect_prod (negFun f)).measurable))
        simp only [Measure.real]
        rw [← hpre, hmp.measure_preimage hm.nullMeasurableSet]
      have hvol_le : (volume : Measure (ℝ × ℝ)).real
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε (1 - ε)} ≤
          (volume : Measure (ℝ × ℝ)).real
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε' (1 - ε')} := by
        refine measureReal_mono (fun P ⟨h1, h2, h3, h4⟩ => ?_) ?_
        · have hle : ε' ≤ ε := min_le_left _ _
          exact ⟨h1, h2, lt_of_le_of_lt hle h3, lt_of_lt_of_le h4 (by linarith)⟩
        · refine ((measure_mono
            (s := {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε' (1 - ε')})
            (t := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
            fun Q h => ⟨h.1, h.2.1⟩).trans_lt ?_).ne
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hlt_ε : (volume : Measure (ℝ × ℝ)).real
            {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
              unateExpect (negFun f) P.1 P.2 ∈ Set.Ioo ε (1 - ε)} < ε :=
        lt_of_le_of_lt (hvol_le.trans_eq hvol_eq) (lt_of_lt_of_le hvol (min_le_left _ _))
      exact ⟨n, hn, negFun f, hneg_mem, hlt_ε⟩
    have hneg_lift : ∀ {N : Minion Bool Bool}, N.Sub M_neg → (negMinion N).Sub M := by
      intro N hsub n hn f hf
      have h1 := (hsub hn (negFun f) hf).1
      have hnn : negFun (negFun f) = f := funext fun x => by simp [negFun_apply]
      rwa [hnn] at h1
    rcases unate_tractable_core_idempotent hun_neg hid_neg hsharp_neg with
        hM | hM | ⟨t, ht, hM⟩ | hM
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hneg_lift hM))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hneg_lift hM)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht,
        hneg_lift hM⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hneg_lift hM))))))))

end Papers.arxiv_2604_22742
