module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Fairness and Tail Bounds for the Bernard–Letac Hitting Time `hittingTime (Hm I m)`

Formalization of Theorem `thm:BL-Hm` from `arXiv:2608.20234v2` (*Algorithms, Complexity, and
Entropy of the Bernard--Letac Fair-Sampling Construction* by Claude Gravel), together with the
CRT carry construction, exponential tail bound, almost-sure finiteness, and integrability of
`T * log T`.

## Main declarations

- `IsNonDegenerate.exists_ne_pos`: any non-degenerate `PMF` has two distinct positive-mass atoms.
- `kummer_crt_hit`: Chinese Remainder Theorem carry construction forcing `H_m` membership.
- `hittingTime_Hm_tail_bound`: exponential tail decay for `hittingTime (Hm I m)`.
- `hittingTime_Hm_lintegral_ne_top`, `hittingTime_Hm_ae_ne_top`,
  `hittingTime_Hm_mul_log_integrable`: finite expectation, a.s. finiteness, and `T * log T`
  integrability.
- `thm_BL_Hm`: `IsFairStoppingTime I m (hittingTime (Hm I m))` for every `m ≥ 1`.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):

- Section 1 (`\label{thm:BL-Hm}`, L246–249; tail argument at L665): `thm_BL_Hm` and
  tail/integrability bounds.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2608_20234

section HmFairness

variable {I : Type*}

/-- Any non-degenerate `PMF` has at least two distinct atoms with strictly positive mass. -/
lemma IsNonDegenerate.exists_ne_pos {π : PMF I} (hπ : IsNonDegenerate π) :
    ∃ i₀ i₁ : I, i₀ ≠ i₁ ∧ 0 < π i₀ ∧ 0 < π i₁ := by
  obtain ⟨i₀, hi₀⟩ := π.support_nonempty
  have hpos₀ : 0 < π i₀ := (π.apply_pos_iff i₀).mpr hi₀
  have hnot : ¬ ∀ i₁ : I, i₁ ≠ i₀ → π i₁ = 0 := by
    intro hzero
    have hsum : ∑' i : I, π i = π i₀ := tsum_eq_single i₀ hzero
    rw [π.tsum_coe] at hsum
    exact ((isNonDegenerate_def π).mp hπ i₀).ne hsum.symm
  push Not at hnot
  obtain ⟨i₁, hne, hpi₁⟩ := hnot
  exact ⟨i₀, i₁, hne.symm, hpos₀, pos_iff_ne_zero.mpr hpi₁⟩

private lemma padicValNat_eq_factorization' {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp.out]

private lemma baseDigit_eq_sub_one_of_dvd_add_one {p e α n : ℕ} (hp : 2 ≤ p)
    (hα : α < e) (hdvd : p ^ e ∣ n + 1) : baseDigit p α n = p - 1 := by
  have hp_pos : 0 < p := by omega
  have hdvd_succ : p ^ (α + 1) ∣ n + 1 := (pow_dvd_pow p hα).trans hdvd
  obtain ⟨q, hq⟩ := hdvd_succ
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hq
  have hpow_pos : 0 < p ^ α := pow_pos hp_pos α
  have hdecomp : n = p ^ α * (p * (q - 1) + (p - 1)) + (p ^ α - 1) := by
    have h1 : n + 1 = p ^ α * p * ((q - 1) + 1) := by
      rw [hq, pow_succ, Nat.sub_add_cancel hq_pos]
    have h2 : p * (q - 1) + (p - 1) + 1 = p * ((q - 1) + 1) := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      nlinarith
    have h3 : p ^ α * (p * (q - 1) + (p - 1)) + (p ^ α - 1) + 1 =
        p ^ α * p * ((q - 1) + 1) := by
      calc p ^ α * (p * (q - 1) + (p - 1)) + (p ^ α - 1) + 1
          = p ^ α * (p * (q - 1) + (p - 1)) + p ^ α := by
            rw [Nat.add_assoc, Nat.sub_add_cancel hpow_pos]
        _ = p ^ α * (p * (q - 1) + (p - 1) + 1) := by ring
        _ = p ^ α * p * ((q - 1) + 1) := by rw [h2]; ring
    omega
  rw [baseDigit_def, hdecomp, Nat.mul_add_div hpow_pos,
    Nat.div_eq_of_lt (Nat.sub_lt hpow_pos Nat.one_pos), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- CRT carry construction forcing `x + u • ε^{i₀} + v • ε^{i₁} ∈ H_m` for every `m ≥ 2`. -/
lemma kummer_crt_hit {m : ℕ} (hm : 2 ≤ m) (x : I →₀ ℕ) {i₀ i₁ : I} (hne : i₀ ≠ i₁)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hmod₀ : (x i₀ + u + 1) % m = 0) (hmod₁ : (x i₁ + v) % m = 1) :
    x + u • unitVec i₀ + v • unitVec i₁ ∈ Hm I m := by
  classical
  rw [mem_Hm]
  set z := x + u • unitVec i₀ + v • unitVec i₁
  have hz₀ : z i₀ = x i₀ + u := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, unitVec_apply, unitVec_apply]
    simp [hne.symm]
  have hz₁ : z i₁ = x i₁ + v := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, unitVec_apply, unitVec_apply]
    simp [hne]
  have hi₀_supp : i₀ ∈ z.support := by rw [Finsupp.mem_support_iff, hz₀]; omega
  have hi₁_supp : i₁ ∈ z.support := by rw [Finsupp.mem_support_iff, hz₁]; omega
  refine (Nat.factorization_le_iff_dvd (by omega) (multinomialCoeff_pos z).ne').mp fun p ↦ ?_
  by_cases hp_fac : m.factorization p = 0
  · simp [hp_fac]
  · set e := m.factorization p
    have he_pos : 0 < e := Nat.pos_of_ne_zero hp_fac
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
      (Finsupp.mem_support_iff.mpr hp_fac)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hdvd_m : p ^ e ∣ m := Nat.ordProj_dvd m p
    have hdvd₀ : p ^ e ∣ z i₀ + 1 := hdvd_m.trans (hz₀ ▸ Nat.dvd_of_mod_eq_zero hmod₀)
    have hdig₀ : ∀ α < e, baseDigit p α (z i₀) = p - 1 := fun α hα ↦
      baseDigit_eq_sub_one_of_dvd_add_one hp_prime.two_le hα hdvd₀
    have hdvd₁ : p ∣ m := by simpa using (pow_dvd_pow p he_pos).trans hdvd_m
    have hmod₁_p : z i₁ % p = 1 := by
      have h1 : z i₁ % m = 1 := hz₁ ▸ hmod₁
      have hm1 : 1 % p = 1 := Nat.mod_eq_of_lt hp_prime.one_lt
      calc z i₁ % p = (z i₁ % m) % p := (Nat.mod_mod_of_dvd (z i₁) hdvd₁).symm
        _ = 1 % p := by rw [h1]
        _ = 1 := hm1
    have hdig₁ : baseDigit p 0 (z i₁) = 1 := by simp [baseDigit_def, hmod₁_p]
    have hcarry_ge : ∀ α < e, 1 ≤ kummerCarry p z α := by
      intro α hα
      induction α with
      | zero =>
        rw [kummerCarry_zero]
        have hsum_ge : p ≤ ∑ i ∈ z.support, baseDigit p 0 (z i) := by
          have hpair : ({i₀, i₁} : Finset I) ⊆ z.support := by
            intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
            · exact hi₀_supp
            · rw [Finset.mem_singleton.mp hi]; exact hi₁_supp
          have h1 := Finset.sum_le_sum_of_subset (f := fun i ↦ baseDigit p 0 (z i)) hpair
          rw [Finset.sum_pair hne, hdig₀ 0 hα, hdig₁, Nat.sub_add_cancel hp_prime.pos] at h1
          exact h1
        exact Nat.le_div_iff_mul_le hp_prime.pos |>.mpr (by simpa using hsum_ge)
      | succ β ih =>
        have hβ : β < e := Nat.lt_of_succ_lt hα
        rw [kummerCarry_succ]
        have hsum_ge : p - 1 ≤ ∑ i ∈ z.support, baseDigit p (β + 1) (z i) := by
          have hle := Finset.single_le_sum (f := fun i ↦ baseDigit p (β + 1) (z i))
            (fun _ _ ↦ Nat.zero_le _) hi₀_supp
          rwa [hdig₀ (β + 1) hα] at hle
        have hnum : p ≤ kummerCarry p z β + ∑ i ∈ z.support, baseDigit p (β + 1) (z i) := by
          have := ih hβ; omega
        exact Nat.le_div_iff_mul_le hp_prime.pos |>.mpr (by simpa using hnum)
    have he_le_wt : e ≤ monWeight z := by
      by_contra! hgt
      have hz0 := kummerCarry_eq_zero_of_le hp_prime.two_le le_rfl (x := z)
      have hge1 := hcarry_ge (monWeight z) hgt
      omega
    have hsub_range : Finset.range e ⊆ Finset.range (monWeight z + 1) :=
      Finset.range_mono (Nat.le_succ_of_le he_le_wt)
    have hval_ge : e ≤ padicValNat p (multinomialCoeff z) := by
      rw [thm_kummer_sum]
      calc e = ∑ α ∈ Finset.range e, 1 := by simp
        _ ≤ ∑ α ∈ Finset.range e, kummerCarry p z α :=
            Finset.sum_le_sum fun α hα ↦ hcarry_ge α (Finset.mem_range.mp hα)
        _ ≤ ∑ α ∈ Finset.range (monWeight z + 1), kummerCarry p z α :=
            Finset.sum_le_sum_of_subset hsub_range
    rwa [padicValNat_eq_factorization'] at hval_ge

private lemma prefixWord_take {r t : ℕ} (h : r ≤ t) (ω : ℕ → I) :
    (prefixWord t ω).take r = prefixWord r ω := by
  refine List.ext_getElem (by simp [h]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_take, prefixWord_def, List.getElem_ofFn]

private def avoidingPrefixSet (I : Type*) (m t : ℕ) : Set (List I) :=
  {w | w.length = t ∧ ∀ r, 1 ≤ r → r ≤ t → wordCounts (w.take r) ∉ Hm I m}

private lemma hit_gt_eq_iUnion_avoidingPrefixSet (m t : ℕ) :
    {ω : ℕ → I | (t : WithTop ℕ) < hittingTime (Hm I m) ω} =
      ⋃ w : avoidingPrefixSet I m t, wordCylinder w.1 := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
  constructor
  · intro hlt
    have hnot : ¬ hittingTime (Hm I m) ω ≤ (t : WithTop ℕ) := not_le_of_gt hlt
    rw [hittingTime_le_coe_iff] at hnot
    push Not at hnot
    refine ⟨prefixWord t ω, ⟨length_prefixWord t ω, fun r hr1 hrt ↦ ?_⟩, ?_⟩
    · rw [prefixWord_take hrt, wordCounts_prefixWord]
      exact hnot r (Finset.mem_Icc.mpr ⟨hr1, hrt⟩)
    · exact (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl
  · rintro ⟨w, ⟨hwlen, hwav⟩, hcyl⟩
    have hpfx : prefixWord t ω = w := (mem_wordCylinder_iff_prefixWord_eq hwlen ω).mp hcyl
    rw [← not_le, hittingTime_le_coe_iff]
    push Not
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrt⟩
    rw [← wordCounts_prefixWord, ← prefixWord_take hrt, hpfx]
    exact hwav r hr1 hrt

private lemma pairwise_disjoint_wordCylinder_of_len {t : ℕ} (S : Set (List I))
    (hlen : ∀ w ∈ S, w.length = t) :
    Pairwise (Function.onFun Disjoint fun w : S ↦ wordCylinder w.1) := by
  rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_wordCylinder_iff_prefixWord_eq (hlen w₁ hw₁)] at h₁
  rw [mem_wordCylinder_iff_prefixWord_eq (hlen w₂ hw₂)] at h₂
  exact hne (Subtype.ext (h₁.symm.trans h₂))

private lemma wordCylinder_append_subset (w₁ w₂ : List I) :
    wordCylinder (w₁ ++ w₂) ⊆ wordCylinder w₁ := by
  intro ω h
  rw [mem_wordCylinder] at h ⊢
  intro k
  have hk : k.1 < (w₁ ++ w₂).length := by rw [List.length_append]; omega
  have hget := h ⟨k.1, hk⟩
  rwa [List.getElem_append_left k.2] at hget

private lemma wordCounts_replicate (n : ℕ) (a : I) :
    wordCounts (List.replicate n a) = n • unitVec a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wordCounts_cons, ih, succ_nsmul, add_comm]

private def crt_step_u (m r : ℕ) : ℕ :=
  if (r + 1) % m = 0 then m else m - (r + 1) % m

private lemma crt_step_u_spec {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    1 ≤ crt_step_u m r ∧ crt_step_u m r ≤ m ∧ (r + crt_step_u m r + 1) % m = 0 := by
  rw [crt_step_u]
  split_ifs with h0
  · refine ⟨by omega, le_rfl, ?_⟩
    rw [show r + m + 1 = (r + 1) + m by ring, Nat.add_mod_right, h0]
  · have hlt : (r + 1) % m < m := Nat.mod_lt _ (by omega)
    have hpos : 0 < (r + 1) % m := Nat.pos_of_ne_zero h0
    refine ⟨by omega, by omega, ?_⟩
    have hmod_add : (r + (m - (r + 1) % m) + 1) =
        (r + 1) / m * m + ((r + 1) % m + (m - (r + 1) % m)) := by
      have hd : (r + 1) / m * m + (r + 1) % m = r + 1 := by
        rw [mul_comm]
        exact Nat.div_add_mod (r + 1) m
      omega
    rw [hmod_add, Nat.add_sub_cancel' hlt.le, Nat.mul_add_mod_self_right, Nat.mod_self]

private def crt_step_v (m r : ℕ) : ℕ :=
  if r % m = 1 then m else if r % m = 0 then 1 else m + 1 - r % m

private lemma crt_step_v_spec {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    1 ≤ crt_step_v m r ∧ crt_step_v m r ≤ m ∧ (r + crt_step_v m r) % m = 1 := by
  rw [crt_step_v]
  split_ifs with h1 h0
  · refine ⟨by omega, le_rfl, ?_⟩
    rw [Nat.add_mod_right, h1]
  · refine ⟨le_rfl, by omega, ?_⟩
    rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · have hlt : r % m < m := Nat.mod_lt _ (by omega)
    have hge2 : 2 ≤ r % m := by omega
    refine ⟨by omega, by omega, ?_⟩
    have hdecomp : r + (m + 1 - r % m) = (r / m + 1) * m + 1 := by
      have hd : r / m * m + r % m = r := by
        rw [mul_comm]
        exact Nat.div_add_mod r m
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Exponential tail decay for the first hitting time of `H_m` under any non-degenerate `π`. -/
theorem hittingTime_Hm_tail_bound [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 2 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ k : ℕ,
      sourceMeasure π {ω | ((2 * m * k : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω} ≤
        ENNReal.ofReal ((1 - δ) ^ k) := by
  obtain ⟨i₀, i₁, hne, hpi₀, hpi₁⟩ := hπ.exists_ne_pos
  set q : ℝ := min (π i₀).toReal (π i₁).toReal
  have hpi₀_lt : (π i₀).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (π.apply_ne_top i₀) ENNReal.one_ne_top).mpr
      ((isNonDegenerate_def π).mp hπ i₀)
  have hq_pos : 0 < q := lt_min
    (ENNReal.toReal_pos hpi₀.ne' (π.apply_ne_top i₀))
    (ENNReal.toReal_pos hpi₁.ne' (π.apply_ne_top i₁))
  have hq_lt : q < 1 := (min_le_left _ _).trans_lt hpi₀_lt
  set δ : ℝ := q ^ (2 * m)
  have hδ_pos : 0 < δ := pow_pos hq_pos _
  have hδ_lt : δ < 1 := pow_lt_one₀ hq_pos.le hq_lt (by omega)
  refine ⟨δ, hδ_pos, hδ_lt, fun k ↦ ?_⟩
  induction k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ k ih =>
    set t := 2 * m * k
    set Ak := {ω : ℕ → I | (t : WithTop ℕ) < hittingTime (Hm I m) ω}
    set Ak1 := {ω : ℕ → I | ((2 * m * (k + 1) : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω}
    have hsub_A : Ak1 ⊆ Ak := fun ω hω ↦ by
      have hle : t ≤ 2 * m * (k + 1) := Nat.mul_le_mul_left (2 * m) (Nat.le_succ k)
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) hω
    have hAk_eq : Ak = ⋃ w : avoidingPrefixSet I m t, wordCylinder w.1 :=
      hit_gt_eq_iUnion_avoidingPrefixSet m t
    have hdisj : Pairwise (Function.onFun Disjoint fun w : avoidingPrefixSet I m t ↦
        wordCylinder w.1 ∩ Ak1) := by
      intro w₁ w₂ hne_w
      exact (pairwise_disjoint_wordCylinder_of_len (avoidingPrefixSet I m t)
        (fun _ hw ↦ hw.1) hne_w).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_Ak1 : MeasurableSet Ak1 := by
      have hst := (isStoppingTime_hittingTime (I := I) (Hm I m)).measurable'
      exact (measurableSet_Ioi).preimage hst
    have hmeas_term : ∀ w : avoidingPrefixSet I m t,
        MeasurableSet (wordCylinder w.1 ∩ Ak1) :=
      fun w ↦ (measurableSet_wordCylinder w.1).inter hmeas_Ak1
    have hAk1_eq : Ak1 = ⋃ w : avoidingPrefixSet I m t, wordCylinder w.1 ∩ Ak1 := by
      rw [← Set.iUnion_inter, ← hAk_eq, Set.inter_eq_right.mpr hsub_A]
    have hstep_w : ∀ w : avoidingPrefixSet I m t,
        sourceMeasure π (wordCylinder w.1 ∩ Ak1) ≤
          ENNReal.ofReal (1 - δ) * sourceMeasure π (wordCylinder w.1) := by
      intro ⟨w, hw⟩
      set u := crt_step_u m (wordCounts w i₀)
      set v := crt_step_v m (wordCounts w i₁)
      obtain ⟨hu1, hum, hmod₀⟩ := crt_step_u_spec hm (wordCounts w i₀)
      obtain ⟨hv1, hvm, hmod₁⟩ := crt_step_v_spec hm (wordCounts w i₁)
      set w' := w ++ List.replicate u i₀ ++ List.replicate v i₁
      have hsub_cyl : wordCylinder w' ⊆ wordCylinder w :=
        (wordCylinder_append_subset _ _).trans (wordCylinder_append_subset _ _)
      have hdisj_w' : Disjoint (wordCylinder w') Ak1 := by
        rw [Set.disjoint_left]
        intro ω hω_cyl hω_A
        have hlen_w' : w'.length = t + u + v := by
          simp [w', hw.1, List.length_replicate, Nat.add_assoc]
        have hwc_w' : wordCounts w' = wordCounts w + u • unitVec i₀ + v • unitVec i₁ := by
          simp [w', wordCounts_append, wordCounts_replicate, add_assoc]
        have hhit_mem : walkState (t + u + v) ω ∈ Hm I m := by
          rw [← wordCounts_prefixWord, (mem_wordCylinder_iff_prefixWord_eq hlen_w' ω).mp hω_cyl,
            hwc_w']
          exact kummer_crt_hit hm (wordCounts w) hne hu1 hv1 hmod₀ hmod₁
        have hle_hit : hittingTime (Hm I m) ω ≤ ((2 * m * (k + 1) : ℕ) : WithTop ℕ) := by
          rw [hittingTime_le_coe_iff]
          have hle : t + u + v ≤ 2 * m * (k + 1) := by rw [Nat.mul_succ]; omega
          exact ⟨t + u + v, Finset.mem_Icc.mpr ⟨by omega, hle⟩, hhit_mem⟩
        exact (not_le_of_gt hω_A) hle_hit
      have hsub_diff : wordCylinder w ∩ Ak1 ⊆ wordCylinder w \ wordCylinder w' := by
        rintro ω ⟨hω_w, hω_A⟩
        exact ⟨hω_w, fun hω_w' ↦ (Set.disjoint_left.mp hdisj_w') hω_w' hω_A⟩
      have hmeas_diff : sourceMeasure π (wordCylinder w ∩ Ak1) ≤
          sourceMeasure π (wordCylinder w) - sourceMeasure π (wordCylinder w') := by
        refine (measure_mono hsub_diff).trans ?_
        rw [measure_sdiff hsub_cyl (measurableSet_wordCylinder w').nullMeasurableSet
          (measure_ne_top _ _)]
      have hwc_w' : wordCounts w' = wordCounts w + u • unitVec i₀ + v • unitVec i₁ := by
        simp [w', wordCounts_append, wordCounts_replicate, add_assoc]
      have hmon_w' : pmfMonomial π (wordCounts w') =
          pmfMonomial π (wordCounts w) * (π i₀) ^ u * (π i₁) ^ v := by
        have hns : ∀ (n : ℕ) (a : I), pmfMonomial π (n • unitVec a) = (π a) ^ n := by
          intro n a; induction n with
          | zero => simp
          | succ n ihn => rw [succ_nsmul, pmfMonomial_add, ihn, pmfMonomial_unitVec, pow_succ]
        rw [hwc_w', pmfMonomial_add, pmfMonomial_add, hns, hns]
      have hpow_ge : ENNReal.ofReal δ ≤ (π i₀) ^ u * (π i₁) ^ v := by
        have hq0 : ENNReal.ofReal q ≤ π i₀ := by
          calc ENNReal.ofReal q ≤ ENNReal.ofReal (π i₀).toReal :=
                ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = π i₀ := ENNReal.ofReal_toReal (π.apply_ne_top i₀)
        have hq1 : ENNReal.ofReal q ≤ π i₁ := by
          calc ENNReal.ofReal q ≤ ENNReal.ofReal (π i₁).toReal :=
                ENNReal.ofReal_le_ofReal (min_le_right _ _)
            _ = π i₁ := ENNReal.ofReal_toReal (π.apply_ne_top i₁)
        have hle1 : (ENNReal.ofReal q) ^ (2 * m) ≤ (ENNReal.ofReal q) ^ (u + v) :=
          pow_le_pow_of_le_one zero_le (ENNReal.ofReal_le_one.mpr hq_lt.le) (by omega)
        rw [← ENNReal.ofReal_pow hq_pos.le] at hle1
        refine hle1.trans ?_
        rw [pow_add]
        exact mul_le_mul' (pow_le_pow_left' hq0 u) (pow_le_pow_left' hq1 v)
      have hfactor : sourceMeasure π (wordCylinder w) - sourceMeasure π (wordCylinder w') =
          sourceMeasure π (wordCylinder w) * (1 - (π i₀) ^ u * (π i₁) ^ v) := by
        have hm_ne_top : pmfMonomial π (wordCounts w) ≠ ⊤ := by
          rw [← sourceMeasure_wordCylinder]
          exact measure_ne_top _ _
        rw [sourceMeasure_wordCylinder, sourceMeasure_wordCylinder, hmon_w', mul_assoc,
          ENNReal.mul_sub (fun _ _ ↦ hm_ne_top)]
        simp
      have hsub_le : 1 - (π i₀) ^ u * (π i₁) ^ v ≤ ENNReal.ofReal (1 - δ) := by
        rw [ENNReal.ofReal_sub 1 hδ_pos.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left hpow_ge 1
      calc sourceMeasure π (wordCylinder w ∩ Ak1)
          ≤ sourceMeasure π (wordCylinder w) - sourceMeasure π (wordCylinder w') := hmeas_diff
        _ = sourceMeasure π (wordCylinder w) * (1 - (π i₀) ^ u * (π i₁) ^ v) := hfactor
        _ ≤ sourceMeasure π (wordCylinder w) * ENNReal.ofReal (1 - δ) := by gcongr
        _ = ENNReal.ofReal (1 - δ) * sourceMeasure π (wordCylinder w) := mul_comm _ _
    have hP_Ak1 : sourceMeasure π Ak1 ≤ ENNReal.ofReal (1 - δ) * sourceMeasure π Ak := by
      calc sourceMeasure π Ak1
          = ∑' w : avoidingPrefixSet I m t, sourceMeasure π (wordCylinder w.1 ∩ Ak1) := by
            conv_lhs => rw [hAk1_eq]
            exact measure_iUnion hdisj hmeas_term
        _ ≤ ∑' w : avoidingPrefixSet I m t,
              ENNReal.ofReal (1 - δ) * sourceMeasure π (wordCylinder w.1) :=
            tsum_le_tsum hstep_w
        _ = ENNReal.ofReal (1 - δ) * ∑' w : avoidingPrefixSet I m t,
              sourceMeasure π (wordCylinder w.1) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (1 - δ) * sourceMeasure π Ak := by
            congr 1; conv_rhs => rw [hAk_eq]
            exact (measure_iUnion (pairwise_disjoint_wordCylinder_of_len (avoidingPrefixSet I m t)
              (fun _ hw ↦ hw.1)) (fun w ↦ measurableSet_wordCylinder w.1)).symm
    calc sourceMeasure π Ak1
        ≤ ENNReal.ofReal (1 - δ) * sourceMeasure π Ak := hP_Ak1
      _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ k) := by gcongr
      _ = ENNReal.ofReal ((1 - δ) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ_lt.le), pow_succ']

private lemma hittingTime_Hm_one (ω : ℕ → I) :
    hittingTime (Hm I 1) ω = 1 := by
  refine le_antisymm ?_ (one_le_hittingTime (Hm I 1) ω)
  rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, hittingTime_le_coe_iff]
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [mem_Hm]⟩

/-- Finite expectation `∫⁻ ω, ENat.toENNReal (hittingTime (Hm I m) ω) ≠ ⊤`. -/
theorem hittingTime_Hm_lintegral_ne_top [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    ∫⁻ ω, ENat.toENNReal (hittingTime (Hm I m) ω) ∂(sourceMeasure π) ≠ ⊤ := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp_rw [hittingTime_Hm_one]
    simp only [lintegral_const, measure_univ, mul_one, ne_eq]
    exact ENNReal.natCast_ne_top 1
  · obtain ⟨δ, hδ_pos, hδ_lt, htail⟩ := hittingTime_Hm_tail_bound hm2 hπ
    have hmeas : Measurable (hittingTime (Hm I m)) :=
      (isStoppingTime_hittingTime (I := I) (Hm I m)).measurable'
    rw [lintegral_toENNReal_eq_tsum_measure_gt _ hmeas]
    have hsplit : ∑' t : ℕ, sourceMeasure π {ω | (t : WithTop ℕ) < hittingTime (Hm I m) ω} ≤
        ((2 * m : ℕ) : ℝ≥0∞) * ∑' k : ℕ, ENNReal.ofReal ((1 - δ) ^ k) := by
      have hgroup : ∀ k : ℕ,
          ∑ r ∈ Finset.range (2 * m),
            sourceMeasure π {ω | ((2 * m * k + r : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω} ≤
          ((2 * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - δ) ^ k) := fun k ↦ by
        calc ∑ r ∈ Finset.range (2 * m),
              sourceMeasure π {ω | ((2 * m * k + r : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω}
            ≤ ∑ _r ∈ Finset.range (2 * m),
                sourceMeasure π {ω | ((2 * m * k : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω} :=
              Finset.sum_le_sum fun r _ ↦ measure_mono fun ω hω ↦
                lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)) hω
          _ = ((2 * m : ℕ) : ℝ≥0∞) *
                sourceMeasure π {ω | ((2 * m * k : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω} := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((2 * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - δ) ^ k) := by
              gcongr; exact htail k
      let e : ℕ × Fin (2 * m) ≃ ℕ :=
        { toFun := fun p ↦ 2 * m * p.1 + p.2.1
          invFun := fun t ↦ ⟨t / (2 * m), ⟨t % (2 * m), Nat.mod_lt t (by omega)⟩⟩
          left_inv := fun ⟨k, ⟨r, hr⟩⟩ ↦ by
            ext <;> dsimp only
            · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
            · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          right_inv := fun t ↦ Nat.div_add_mod t (2 * m) }
      rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      simp only [e, Equiv.coe_fn_mk]
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r ↦
        sourceMeasure π {ω | ((2 * m * k + r : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω})]
      exact hgroup k
    have hgeom : ∑' k : ℕ, ENNReal.ofReal ((1 - δ) ^ k) ≠ ⊤ := by
      have hs := summable_geometric_of_lt_one (sub_nonneg.mpr hδ_lt.le) (sub_lt_self 1 hδ_pos)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (sub_nonneg.mpr hδ_lt.le) k) hs]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * m)) hgeom) hsplit

/-- `hittingTime (Hm I m) ω ≠ ⊤` almost surely under `sourceMeasure π`. -/
theorem hittingTime_Hm_ae_ne_top [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    ∀ᵐ ω ∂(sourceMeasure π), hittingTime (Hm I m) ω ≠ ⊤ :=
  (isStoppingTime_hittingTime (I := I) (Hm I m)).ae_ne_top_of_lintegral_toENNReal_ne_top
    (hittingTime_Hm_lintegral_ne_top hm hπ)

/-- Integrability of `T * log T` for `T = hittingTime (Hm I m)` under `sourceMeasure π`. -/
theorem hittingTime_Hm_mul_log_integrable [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    Integrable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ) *
      Real.log ((hittingTime (Hm I m) ω).untopA : ℝ)) (sourceMeasure π) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp_rw [hittingTime_Hm_one]
    simp
  · obtain ⟨δ, hδ_pos, hδ_lt, htail⟩ := hittingTime_Hm_tail_bound hm2 hπ
    have hmeas_τ : Measurable (hittingTime (Hm I m)) :=
      (isStoppingTime_hittingTime (I := I) (Hm I m)).measurable'
    have hmeas_fn : AEStronglyMeasurable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ) *
        Real.log ((hittingTime (Hm I m) ω).untopA : ℝ)) (sourceMeasure π) := by
      have hu : Measurable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ)) :=
        measurable_from_nat.comp hmeas_τ.untopA
      exact (hu.mul (Real.measurable_log.comp hu)).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂(sourceMeasure π),
        ‖((hittingTime (Hm I m) ω).untopA : ℝ) *
          Real.log ((hittingTime (Hm I m) ω).untopA : ℝ)‖ ≤
          ((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2 := by
      filter_upwards [hittingTime_Hm_ae_ne_top hm hπ] with ω hω
      have h1 : (1 : ℕ) ≤ (hittingTime (Hm I m) ω).untopA := by
        have hle := one_le_hittingTime (Hm I m) ω
        lift hittingTime (Hm I m) ω to ℕ using hω with n hn
        exact WithTop.coe_le_coe.mp hle
      have h1r : (1 : ℝ) ≤ ((hittingTime (Hm I m) ω).untopA : ℝ) := by exact_mod_cast h1
      have hlog_nn : 0 ≤ Real.log ((hittingTime (Hm I m) ω).untopA : ℝ) := Real.log_nonneg h1r
      have hlog_le : Real.log ((hittingTime (Hm I m) ω).untopA : ℝ) ≤
          ((hittingTime (Hm I m) ω).untopA : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1r)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (zero_le_one.trans h1r) hlog_nn), sq]
      exact mul_le_mul_of_nonneg_left hlog_le (zero_le_one.trans h1r)
    have hsq_fin : ∫⁻ ω, ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2)
        ∂(sourceMeasure π) < ⊤ := by
      let B : ℕ → Set (ℕ → I) := fun k ↦
        {ω | ((2 * m * k : ℕ) : WithTop ℕ) < hittingTime (Hm I m) ω ∧
          hittingTime (Hm I m) ω ≤ ((2 * m * (k + 1) : ℕ) : WithTop ℕ)}
      have hae_cover : ∀ᵐ ω ∂(sourceMeasure π), ω ∈ ⋃ k : ℕ, B k := by
        filter_upwards [hittingTime_Hm_ae_ne_top hm hπ] with ω hω
        set n := (hittingTime (Hm I m) ω).untop hω
        have hn : hittingTime (Hm I m) ω = (n : WithTop ℕ) := (WithTop.coe_untop _ hω).symm
        have h1n : 1 ≤ n := by
          have := one_le_hittingTime (Hm I m) ω; rw [hn] at this
          exact WithTop.coe_le_coe.mp this
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, B]
        refine ⟨(n - 1) / (2 * m), ?_, ?_⟩
        · rw [hn]
          have := Nat.mul_div_le (n - 1) (2 * m)
          have hlt_n : 2 * m * ((n - 1) / (2 * m)) < n := by omega
          exact Nat.cast_lt.mpr hlt_n
        · rw [hn]
          have hd := Nat.div_add_mod (n - 1) (2 * m)
          have hmod := Nat.mod_lt (n - 1) (by omega : 0 < 2 * m)
          have hle_n : n ≤ 2 * m * ((n - 1) / (2 * m) + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          exact Nat.cast_le.mpr hle_n
      have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
        (measurableSet_Ioi.preimage hmeas_τ).inter (measurableSet_Iic.preimage hmeas_τ)
      have hterm_le : ∀ k : ℕ, ∫⁻ ω in B k,
          ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2) ∂(sourceMeasure π) ≤
            ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2 * (1 - δ) ^ k) := by
        intro k
        have hpt : ∀ ω ∈ B k, ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2) ≤
            ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2) := fun ω hω ↦ by
          simp only [B, Set.mem_ofPred_eq] at hω
          have hle_n : (hittingTime (Hm I m) ω).untopA ≤ 2 * m * (k + 1) :=
            WithTop.untopA_le hω.2
          have hle_r : ((hittingTime (Hm I m) ω).untopA : ℝ) ≤ 2 * m * (k + 1 : ℝ) := by
            exact_mod_cast hle_n
          have h0 : (0 : ℝ) ≤ ((hittingTime (Hm I m) ω).untopA : ℝ) := Nat.cast_nonneg _
          exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hle_r)
        calc ∫⁻ ω in B k, ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2)
              ∂(sourceMeasure π)
            ≤ ∫⁻ _ω in B k, ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2) ∂(sourceMeasure π) :=
              setLIntegral_mono' (hB_meas k) hpt
          _ = ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2) * sourceMeasure π (B k) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2) * ENNReal.ofReal ((1 - δ) ^ k) := by
              gcongr
              exact (measure_mono fun ω hω ↦ by
                simp only [B, Set.mem_ofPred_eq] at hω; exact hω.1).trans (htail k)
          _ = ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2 * (1 - δ) ^ k) :=
              (ENNReal.ofReal_mul (sq_nonneg _)).symm
      have hsum_fin : ∑' k : ℕ, ENNReal.ofReal ((2 * m * (k + 1 : ℝ)) ^ 2 * (1 - δ) ^ k) < ⊤ := by
        have hnorm : ‖1 - δ‖ < 1 := by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hδ_lt.le)]
          exact sub_lt_self 1 hδ_pos
        have hs0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 0 * (1 - δ) ^ k) :=
          summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
        have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * (1 - δ) ^ k) :=
          summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
        have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (1 - δ) ^ k) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
        have hs : Summable (fun k : ℕ ↦ (2 * m * (k + 1 : ℝ)) ^ 2 * (1 - δ) ^ k) := by
          have hlin : (fun k : ℕ ↦ (2 * m * (k + 1 : ℝ)) ^ 2 * (1 - δ) ^ k) =
              fun k : ℕ ↦ (4 * (m : ℝ) ^ 2) * ((k : ℝ) ^ 2 * (1 - δ) ^ k +
                2 * ((k : ℝ) ^ 1 * (1 - δ) ^ k) + (k : ℝ) ^ 0 * (1 - δ) ^ k) := by
            ext k; ring
          rw [hlin]
          exact ((hs2.add (hs1.mul_left 2)).add hs0).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (sq_nonneg _)
          (pow_nonneg (sub_nonneg.mpr hδ_lt.le) k)) hs]
        exact ENNReal.ofReal_lt_top
      have hl_le : ∫⁻ ω, ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2)
          ∂(sourceMeasure π) ≤
          ∑' k : ℕ, ∫⁻ ω in B k,
            ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2) ∂(sourceMeasure π) := by
        calc ∫⁻ ω, ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2) ∂(sourceMeasure π)
            = ∫⁻ ω in ⋃ k : ℕ, B k,
                ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2) ∂(sourceMeasure π) := by
              conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae_cover]
          _ ≤ ∑' k : ℕ, ∫⁻ ω in B k,
                ENNReal.ofReal (((hittingTime (Hm I m) ω).untopA : ℝ) ^ 2) ∂(sourceMeasure π) :=
              lintegral_iUnion_le B _
      exact lt_of_le_of_lt (hl_le.trans (tsum_le_tsum hterm_le)) hsum_fin
    refine Integrable.mono' ?_ hmeas_fn hbound
    exact ⟨(measurable_from_nat.comp hmeas_τ.untopA).pow_const 2 |>.aestronglyMeasurable,
      by simpa [hasFiniteIntegral_iff_norm, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (sq_nonneg (((hittingTime (Hm I m) _).untopA : ℝ)))] using hsq_fin⟩

private lemma hittingTime_eq_of_wordCylinder_avoiding {E : Set (I →₀ ℕ)} {x : I →₀ ℕ}
    (hx : x ∈ E) {w : List I} (hw : IsAvoidingPath E x w) (hw_ne : w ≠ []) {ω : ℕ → I}
    (hω : ω ∈ wordCylinder w) :
    hittingTime E ω = (w.length : WithTop ℕ) := by
  have h1 : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
  rw [hittingTime_eq_coe_iff E ω h1]
  have hpfx : prefixWord w.length ω = w := (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hω
  refine ⟨?_, fun k hk1 hkl ↦ ?_⟩
  · rw [← wordCounts_prefixWord, hpfx, ((isAvoidingPath_def E x w).mp hw).1]; exact hx
  · rw [← wordCounts_prefixWord, ← prefixWord_take hkl.le, hpfx]
    intro hkE
    apply ((isAvoidingPath_def E x w).mp hw).2 k hkl
    refine ⟨hkE, fun hxeq ↦ ?_⟩
    have hwt := congrArg monWeight hxeq
    rw [monWeight_wordCounts, List.length_take_of_le hkl.le,
      ← ((isAvoidingPath_def E x w).mp hw).1, monWeight_wordCounts] at hwt
    omega

private noncomputable def avoidingPathEquiv (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) :
    {w : List I // IsAvoidingPath E x w} ≃ Fin (avoidingCount E x) := by
  have : Finite {w : List I // IsAvoidingPath E x w} := finite_isAvoidingPath E x
  let _ : Fintype {w : List I // IsAvoidingPath E x w} := Fintype.ofFinite _
  refine Fintype.equivFinOfCardEq ?_
  rw [avoidingCount_def, Nat.card_eq_fintype_card]

private def modBlockEquiv (m q : ℕ) (hqm : q * m = q * m) (j : Fin m) :
    {r : Fin (q * m) // r.1 / q = j.1} ≃ Fin q :=
  let _ := hqm
  { toFun := fun ⟨r, _⟩ ↦
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at r; exact r.elim0
      ⟨r.1 % q, Nat.mod_lt r.1 hq_pos⟩
    invFun := fun ⟨k, hk⟩ ↦
      have hq_pos : 0 < q := Nat.zero_lt_of_lt hk
      ⟨⟨j.1 * q + k, by nlinarith [j.isLt]⟩, by
        dsimp only
        rw [mul_comm j.1 q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hk, add_zero]⟩
    left_inv := fun ⟨⟨r, hr⟩, hdiv⟩ ↦ by
      ext; dsimp only at hdiv ⊢
      have hd := Nat.div_add_mod r q
      rw [hdiv] at hd
      nlinarith
    right_inv := fun ⟨k, hk⟩ ↦ by
      ext; dsimp only
      rw [mul_comm j.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt hk] }

/-- Bernard–Letac fairness theorem: `hittingTime (Hm I m)` belongs to `𝔄_m` for every `m ≥ 1`. -/
theorem thm_BL_Hm [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 1 ≤ m) : IsFairStoppingTime I m (hittingTime (Hm I m)) := by
  classical
  have hτ : IsStoppingTime (drawFiltration I) (hittingTime (Hm I m)) :=
    isStoppingTime_hittingTime (Hm I m)
  rw [isFairStoppingTime_def]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨hτ, fun _ ↦ Set.univ,
        fun _ ↦ ⟨MeasurableSet.univ, fun n ↦ (Set.univ_inter _).symm ▸ hτ n⟩,
        ?_, ?_, fun π _ j ↦ ?_⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · simp [Set.iUnion_const]
    · simp
  · have hm_pos : 0 < m := by omega
    have h_dvd : ∀ x ∈ Hm I m, m ∣ avoidingCount (Hm I m) x := fun x hx ↦
      ((avoidingCount_modEq_multinomialCoeff_of_dvd (Hm I m) m
        (fun y hy ↦ (mem_Hm I m y).mp hy) x).dvd_iff dvd_rfl).mpr ((mem_Hm I m x).mp hx)
    let e := avoidingPathEquiv (Hm I m)
    let q : (I →₀ ℕ) → ℕ := fun x ↦ avoidingCount (Hm I m) x / m
    have hq_mul : ∀ x ∈ Hm I m, q x * m = avoidingCount (Hm I m) x := fun x hx ↦
      Nat.div_mul_cancel (h_dvd x hx)
    let B : Fin m → Set (List I) := fun j ↦
      {w | ∃ x ∈ Hm I m, ∃ hw : IsAvoidingPath (Hm I m) x w, (e x ⟨w, hw⟩).1 / q x = j.1}
    let A : Fin m → Set (ℕ → I) := fun j ↦
      (if j.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) ∪
        ⋃ w : B j, wordCylinder w.1
    have hw_ne : ∀ (x : I →₀ ℕ), x ∈ Hm I m → ∀ (w : List I),
        IsAvoidingPath (Hm I m) x w → w ≠ [] := by
      intro x hx w hw hnil
      subst hnil
      have hx0 : x = 0 := by simpa using ((isAvoidingPath_def (Hm I m) x []).mp hw).1.symm
      subst hx0
      rw [mem_Hm, multinomialCoeff_zero] at hx
      exact absurd (Nat.le_of_dvd Nat.one_pos hx) (by omega)
    have hdisj_cyl : ∀ {w₁ w₂ : List I}, w₁ ∈ (⋃ j, B j) → w₂ ∈ (⋃ j, B j) →
        w₁ ≠ w₂ → Disjoint (wordCylinder w₁) (wordCylinder w₂) := by
      intro w₁ w₂ hw₁ hw₂ hne_w
      rw [Set.disjoint_left]
      intro ω hω₁ hω₂
      rcases Set.mem_iUnion.mp hw₁ with ⟨_, x₁, hx₁, hP₁, _⟩
      rcases Set.mem_iUnion.mp hw₂ with ⟨_, x₂, hx₂, hP₂, _⟩
      have ht₁ := hittingTime_eq_of_wordCylinder_avoiding hx₁ hP₁ (hw_ne x₁ hx₁ w₁ hP₁) hω₁
      have ht₂ := hittingTime_eq_of_wordCylinder_avoiding hx₂ hP₂ (hw_ne x₂ hx₂ w₂ hP₂) hω₂
      have hlen : w₁.length = w₂.length := WithTop.coe_inj.mp (ht₁.symm.trans ht₂)
      have hp₁ := (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hω₁
      have hp₂ := (mem_wordCylinder_iff_prefixWord_eq hlen.symm ω).mp hω₂
      exact hne_w (hp₁.symm.trans hp₂)
    have hB_disj : ∀ {j₁ j₂ : Fin m}, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
      intro j₁ j₂ hij
      rw [Set.disjoint_left]
      rintro w ⟨x₁, hx₁, hw₁, h1⟩ ⟨x₂, hx₂, hw₂, h2⟩
      have hx_eq : x₁ = x₂ := by
        rw [← ((isAvoidingPath_def (Hm I m) x₁ w).mp hw₁).1,
          ← ((isAvoidingPath_def (Hm I m) x₂ w).mp hw₂).1]
      subst hx_eq
      exact hij (Fin.ext (h1.symm.trans h2))
    have hdisj_A : Pairwise (Function.onFun Disjoint A) := by
      intro j₁ j₂ hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      rcases h₁ with htop₁ | hcyl₁ <;> rcases h₂ with htop₂ | hcyl₂
      · split_ifs at htop₁ with hj₁ <;> split_ifs at htop₂ with hj₂
        · exact hij (Fin.ext (hj₁.trans hj₂.symm))
        · exact False.elim htop₂
        · exact False.elim htop₁
        · exact False.elim htop₁
      · split_ifs at htop₁ with hj₁
        · rcases Set.mem_iUnion.mp hcyl₂ with ⟨⟨w₂, x₂, hx₂, hwP₂, _⟩, hmem₂⟩
          have ht := hittingTime_eq_of_wordCylinder_avoiding hx₂ hwP₂ (hw_ne x₂ hx₂ w₂ hwP₂) hmem₂
          rw [Set.mem_ofPred_eq] at htop₁
          exact (WithTop.coe_ne_top (a := w₂.length)) (ht.symm.trans htop₁)
        · exact False.elim htop₁
      · split_ifs at htop₂ with hj₂
        · rcases Set.mem_iUnion.mp hcyl₁ with ⟨⟨w₁, x₁, hx₁, hwP₁, _⟩, hmem₁⟩
          have ht := hittingTime_eq_of_wordCylinder_avoiding hx₁ hwP₁ (hw_ne x₁ hx₁ w₁ hwP₁) hmem₁
          rw [Set.mem_ofPred_eq] at htop₂
          exact (WithTop.coe_ne_top (a := w₁.length)) (ht.symm.trans htop₂)
        · exact False.elim htop₂
      · rcases Set.mem_iUnion.mp hcyl₁ with ⟨⟨w₁, hwB₁⟩, hmem₁⟩
        rcases Set.mem_iUnion.mp hcyl₂ with ⟨⟨w₂, hwB₂⟩, hmem₂⟩
        have hne_w : w₁ ≠ w₂ := fun heq ↦ by
          subst heq
          exact (Set.disjoint_left.mp (hB_disj hij)) hwB₁ hwB₂
        exact (Set.disjoint_left.mp (hdisj_cyl (Set.mem_iUnion.mpr ⟨j₁, hwB₁⟩)
          (Set.mem_iUnion.mpr ⟨j₂, hwB₂⟩) hne_w)) hmem₁ hmem₂
    have hunion_A : (⋃ j, A j) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro ω
      by_cases htop : hittingTime (Hm I m) ω = ⊤
      · refine Set.mem_iUnion.mpr ⟨⟨0, hm_pos⟩, Or.inl ?_⟩
        simp only [↓reduceIte, Set.mem_ofPred_eq]
        exact htop
      · set t := (hittingTime (Hm I m) ω).untop htop
        have ht_eq : hittingTime (Hm I m) ω = (t : WithTop ℕ) :=
          (WithTop.coe_untop _ htop).symm
        have ht1 : 1 ≤ t := by
          have h1 := one_le_hittingTime (Hm I m) ω
          rw [ht_eq] at h1
          exact WithTop.coe_le_coe.mp h1
        have hspec := (hittingTime_eq_coe_iff (Hm I m) ω ht1).mp ht_eq
        set w := prefixWord t ω
        set x := walkState t ω
        have hx_mem : x ∈ Hm I m := hspec.1
        have hw_av : IsAvoidingPath (Hm I m) x w := by
          rw [isAvoidingPath_def]
          refine ⟨wordCounts_prefixWord t ω, fun k hk ⟨hkE, _⟩ ↦ ?_⟩
          rw [length_prefixWord] at hk
          rw [prefixWord_take hk.le, wordCounts_prefixWord] at hkE
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · rw [walkState_zero, mem_Hm, multinomialCoeff_zero] at hkE
            exact absurd (Nat.le_of_dvd Nat.one_pos hkE) (by omega)
          · exact hspec.2 k hk1 hk hkE
        have hdiv_lt : (e x ⟨w, hw_av⟩).1 / q x < m :=
          Nat.div_lt_of_lt_mul (by rw [hq_mul x hx_mem]; exact (e x ⟨w, hw_av⟩).isLt)
        refine Set.mem_iUnion.mpr ⟨⟨(e x ⟨w, hw_av⟩).1 / q x, hdiv_lt⟩,
          Or.inr (Set.mem_iUnion.mpr ⟨⟨w, x, hx_mem, hw_av, rfl⟩, ?_⟩)⟩
        exact (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl
    have hmSup_le : ∀ n : ℕ, drawFiltration I n ≤ ⨆ t, drawFiltration I t := fun n ↦
      le_iSup (fun t : ℕ ↦ (drawFiltration I t : MeasurableSpace (ℕ → I))) n
    have hmSup_le_pi : (⨆ t, drawFiltration I t) ≤ MeasurableSpace.pi :=
      iSup_le fun t ↦ (drawFiltration I).le t
    have hmeas_top_sup :
        MeasurableSet[⨆ t, drawFiltration I t] {ω | hittingTime (Hm I m) ω = ⊤} := by
      have heq : {ω : ℕ → I | hittingTime (Hm I m) ω = ⊤} =
          (⋃ n : ℕ, {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)})ᶜ := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        constructor
        · intro ht n hle; rw [ht] at hle; exact not_le_of_gt (WithTop.coe_lt_top n) hle
        · intro hnot
          by_contra hne
          exact hnot ((hittingTime (Hm I m) ω).untop hne) (WithTop.coe_untop _ hne).symm.le
      rw [heq]
      exact (MeasurableSet.iUnion (m := ⨆ t, drawFiltration I t) fun n ↦
        hmSup_le n _ (hτ n)).compl
    have hmeas_A_sup : ∀ j : Fin m, MeasurableSet[⨆ t, drawFiltration I t] (A j) := fun j ↦ by
      refine MeasurableSet.union (m := ⨆ t, drawFiltration I t) ?_
        (MeasurableSet.iUnion (m := ⨆ t, drawFiltration I t) fun w ↦
          hmSup_le w.1.length _ (measurableSet_wordCylinder_drawFiltration le_rfl))
      split_ifs
      · exact hmeas_top_sup
      · exact @MeasurableSet.empty _ (⨆ t, drawFiltration I t)
    have hmeas_A : ∀ j : Fin m, MeasurableSet (A j) := fun j ↦ hmSup_le_pi _ (hmeas_A_sup j)
    refine ⟨hτ, A, fun j ↦ ⟨hmeas_A_sup j, fun n ↦ ?_⟩, hdisj_A, hunion_A, ?_⟩
    · change MeasurableSet[drawFiltration I n]
        (A j ∩ {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)})
      have hsplit : A j ∩ {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)} =
          ⋃ w : {w : B j // w.1.length ≤ n}, wordCylinder w.1.1 := by
        ext ω
        simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
          Subtype.exists]
        constructor
        · rintro ⟨hAj, hle⟩
          rcases hAj with htop | ⟨w, hwB, hcyl⟩
          · split_ifs at htop with hj0
            · rw [Set.mem_ofPred_eq] at htop; rw [htop] at hle
              exact absurd (WithTop.coe_lt_top n) (not_lt_of_ge hle)
            · exact False.elim htop
          · rcases hwB with ⟨x, hx, hwP, hdiv⟩
            have ht := hittingTime_eq_of_wordCylinder_avoiding hx hwP (hw_ne x hx w hwP) hcyl
            rw [ht] at hle
            exact ⟨w, ⟨x, hx, hwP, hdiv⟩, WithTop.coe_le_coe.mp hle, hcyl⟩
        · rintro ⟨w, hwB, hwlen, hcyl⟩
          rcases hwB with ⟨x, hx, hwP, hdiv⟩
          have ht := hittingTime_eq_of_wordCylinder_avoiding hx hwP (hw_ne x hx w hwP) hcyl
          refine ⟨Or.inr ⟨w, ⟨x, hx, hwP, hdiv⟩, hcyl⟩, ?_⟩
          rw [ht]
          exact WithTop.coe_le_coe.mpr hwlen
      rw [hsplit]
      refine MeasurableSet.iUnion fun w ↦ ?_
      exact measurableSet_wordCylinder_drawFiltration w.2
    · intro π hπ
      let C : ℝ≥0∞ := ∑' x : Hm I m, (q x.1 : ℝ≥0∞) * pmfMonomial π x.1
      have htop_zero : sourceMeasure π {ω | hittingTime (Hm I m) ω = ⊤} = 0 := by
        simpa using ae_iff.mp (hittingTime_Hm_ae_ne_top hm hπ)
      have hA_eq_C : ∀ j : Fin m, sourceMeasure π (A j) = C := fun j ↦ by
        have hleft_zero : sourceMeasure π
            (if j.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) = 0 := by
          split_ifs <;> simp [htop_zero]
        have hdrop_top : sourceMeasure π (A j) =
            sourceMeasure π (⋃ w : B j, wordCylinder w.1) := by
          refine le_antisymm ?_ (measure_mono Set.subset_union_right)
          calc sourceMeasure π (A j)
              ≤ sourceMeasure π (if j.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) +
                  sourceMeasure π (⋃ w : B j, wordCylinder w.1) := measure_union_le _ _
            _ = sourceMeasure π (⋃ w : B j, wordCylinder w.1) := by rw [hleft_zero, zero_add]
        have hdisj_Bj : Pairwise (Function.onFun Disjoint fun w : B j ↦ wordCylinder w.1) := by
          intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne_w
          exact hdisj_cyl (Set.mem_iUnion.mpr ⟨j, hw₁⟩) (Set.mem_iUnion.mpr ⟨j, hw₂⟩)
            (fun h ↦ hne_w (Subtype.ext h))
        rw [hdrop_top, measure_iUnion hdisj_Bj (fun w ↦ measurableSet_wordCylinder w.1)]
        simp_rw [sourceMeasure_wordCylinder]
        let Bfib (x : Hm I m) : Type _ :=
          {w : List I // ∃ hw : IsAvoidingPath (Hm I m) x.1 w, (e x.1 ⟨w, hw⟩).1 / q x.1 = j.1}
        let heq_sig : B j ≃ Σ x : Hm I m, Bfib x :=
          { toFun := fun ⟨w, hwB⟩ ↦
              ⟨⟨wordCounts w, by
                rcases hwB with ⟨x, hx, hw, _⟩
                rwa [((isAvoidingPath_def (Hm I m) x w).mp hw).1]⟩,
               ⟨w, by
                rcases hwB with ⟨x, hx, hw, hdiv⟩
                obtain rfl : x = wordCounts w := ((isAvoidingPath_def (Hm I m) x w).mp hw).1.symm
                exact ⟨hw, hdiv⟩⟩⟩
            invFun := fun ⟨⟨x, hx⟩, ⟨w, h⟩⟩ ↦ ⟨w, ⟨x, hx, h⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨x, hx⟩, ⟨w, h⟩⟩ ↦ by
              rcases h with ⟨hw, _⟩
              obtain rfl : wordCounts w = x := ((isAvoidingPath_def (Hm I m) x w).mp hw).1
              rfl }
        rw [← heq_sig.symm.tsum_eq (fun i : B j ↦ pmfMonomial π (wordCounts i.1)),
          tsum_sigma']
        refine tsum_congr fun x ↦ ?_
        have hterm_eq : ∀ w : Bfib x,
            pmfMonomial π (wordCounts (heq_sig.symm ⟨x, w⟩).1) = pmfMonomial π x.1 :=
          fun ⟨w, hw, _⟩ ↦ by
            change pmfMonomial π (wordCounts w) = pmfMonomial π x.1
            rw [((isAvoidingPath_def (Hm I m) x.1 w).mp hw).1]
        simp_rw [hterm_eq]
        have heq_sub : Bfib x ≃ {r : Fin (avoidingCount (Hm I m) x.1) // r.1 / q x.1 = j.1} :=
          { toFun := fun ⟨w, h⟩ ↦ ⟨e x.1 ⟨w, h.choose⟩, h.choose_spec⟩
            invFun := fun ⟨r, hdiv⟩ ↦
              ⟨((e x.1).symm r).1, ⟨((e x.1).symm r).2, by simpa using hdiv⟩⟩
            left_inv := fun ⟨w, h⟩ ↦ Subtype.ext (by
              dsimp only
              exact congrArg Subtype.val ((e x.1).left_inv ⟨w, h.choose⟩))
            right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (Fin.ext (by
              dsimp only
              exact congrArg Fin.val ((e x.1).right_inv r))) }
        let hfin_eq : Fin (avoidingCount (Hm I m) x.1) ≃ Fin (q x.1 * m) :=
          { toFun := Fin.cast (hq_mul x.1 x.2).symm
            invFun := Fin.cast (hq_mul x.1 x.2)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hcast_r : {r : Fin (avoidingCount (Hm I m) x.1) // r.1 / q x.1 = j.1} ≃
            {r : Fin (q x.1 * m) // r.1 / q x.1 = j.1} :=
          Equiv.subtypeEquiv hfin_eq (fun _ ↦ Iff.rfl)
        have heq_fin : Bfib x ≃ Fin (q x.1) :=
          (heq_sub.trans hcast_r).trans (modBlockEquiv m (q x.1) rfl j)
        rw [heq_fin.tsum_eq (fun _ : Fin (q x.1) ↦ pmfMonomial π x.1),
          tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have htot : (m : ℝ≥0∞) * C = 1 := by
        calc (m : ℝ≥0∞) * C
            = ∑ _j : Fin m, C := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = ∑ j : Fin m, sourceMeasure π (A j) := Finset.sum_congr rfl fun j _ ↦ (hA_eq_C j).symm
          _ = ∑' j : Fin m, sourceMeasure π (A j) := (tsum_fintype _).symm
          _ = sourceMeasure π (⋃ j : Fin m, A j) := (measure_iUnion hdisj_A hmeas_A).symm
          _ = sourceMeasure π Set.univ := by rw [hunion_A]
          _ = 1 := measure_univ
      intro j
      rw [hA_eq_C j]
      exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

end HmFairness

end Papers.arxiv_2608_20234
