/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen
public import Papers.arxiv_2601_13291.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Nonlinear Periodic Reflection BVPs via Krasnosel'skii's Fixed-Point Theorem

Formalizes Section 7 (Theorem `\ref{kranosel}`, Carathéodory conditions,
Theorem `\ref{kraprincipal}`, and Corollary `\ref{coaburrida}`) of Cabada–Cambeses-Franco
(`arXiv:2601.13291v1`), together with the counterexample showing why the unguarded Carathéodory
bound in `L1539` requires `|z| < R`.

## Main results

* `kranoselskii_fixedPoint_open`: Krasnosel'skii cone expansion/compression theorem on open
  bounded neighborhoods of `0` (Theorem `\ref{kranosel}`).
* `greensMin`, `greensMax`: minimum `l` and maximum `L` of a continuous Green's kernel `H` on
  `[-T, T] × [-T, T]`.
* `caratheodory_L1539_unguarded_counterexample`: counterexample showing the unguarded
  Carathéodory `L¹`-bound in `L1539` (omitting `|z| < R`) fails on `f(t, x, y, z) = |z|` while
  `IsCaratheodoryFun T f` holds.
* `exists_pos_nonlinearBVPSol`: positive periodic solution of `(nolinear2)` when `H_{m,M} > 0`
  (Theorem `\ref{kraprincipal}`).
* `exists_neg_nonlinearBVPSol`: negative periodic solution of `(nolinear2)` via reflection
  $\hat{v} = -v$ (Corollary `\ref{coaburrida}`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval BoundedContinuousFunction

namespace Papers.arxiv_2601_13291

/-! ### Theorem `\ref{kranosel}`: Krasnosel'skii's fixed-point theorem -/

/-- Krasnosel'skii's cone expansion/compression fixed-point theorem on open bounded subsets
`Ω₁ ⊆ Ω₂` around `0` in a real Banach space `B` (Theorem `\ref{kranosel}`). -/
theorem kranoselskii_fixedPoint_open {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {P : Set B} (hP : IsProperConvexCone P) (hP_ne : ∃ v ∈ P, v ≠ 0)
    {Ω₁ Ω₂ : Set B} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (h0 : (0 : B) ∈ Ω₁)
    (hsub : Ω₁ ⊆ Ω₂) (hbdd : Bornology.IsBounded Ω₂) {T : B → B}
    (hmaps : MapsTo T (P ∩ (closure Ω₂ \ Ω₁)) P)
    (hcc : IsCompletelyContinuousOn T (P ∩ (closure Ω₂ \ Ω₁)))
    (hbd :
      ((∀ v ∈ P ∩ frontier Ω₁, ‖T v‖ ≤ ‖v‖) ∧ (∀ v ∈ P ∩ frontier Ω₂, ‖v‖ ≤ ‖T v‖)) ∨
      ((∀ v ∈ P ∩ frontier Ω₁, ‖v‖ ≤ ‖T v‖) ∧ (∀ v ∈ P ∩ frontier Ω₂, ‖T v‖ ≤ ‖v‖))) :
    ∃ v ∈ P ∩ (closure Ω₂ \ Ω₁), T v = v ∧ v ≠ 0 :=
  krasnoselskii_cone_fixedPoint_open hP hP_ne hΩ₁ hΩ₂ h0 hsub hbdd hmaps hcc hbd

/-! ### Minimum and maximum of a continuous Green's kernel on `I × I` -/

/-- Minimum value `l = min {H(t, s) : (t, s) ∈ I × I}` of a Green's kernel on `[-T, T]²`. -/
def greensMin (T : ℝ) (H : ℝ → ℝ → ℝ) : ℝ :=
  sInf ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T))

lemma greensMin_def (T : ℝ) (H : ℝ → ℝ → ℝ) :
    greensMin T H = sInf ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T)) := by
  rw [greensMin]

/-- Maximum value `L = max {H(t, s) : (t, s) ∈ I × I}` of a Green's kernel on `[-T, T]²`. -/
def greensMax (T : ℝ) (H : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T))

lemma greensMax_def (T : ℝ) (H : ℝ → ℝ → ℝ) :
    greensMax T H = sSup ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T)) := by
  rw [greensMax]

lemma isLeast_greensMin {T : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T)) :
    IsLeast ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T)) (greensMin T H) := by
  have hne : ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T)).Nonempty :=
    ⟨H 0 0, ⟨(0, 0), ⟨mem_symInterval_iff.mpr ⟨by linarith, hT⟩,
      mem_symInterval_iff.mpr ⟨by linarith, hT⟩⟩, rfl⟩⟩
  rw [symInterval_def] at hH_cont hne
  rw [greensMin_def, symInterval_def]
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hH_cont).isLeast_sInf hne

lemma isGreatest_greensMax {T : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T)) :
    IsGreatest ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T)) (greensMax T H) := by
  have hne : ((Function.uncurry H) '' (symInterval T ×ˢ symInterval T)).Nonempty :=
    ⟨H 0 0, ⟨(0, 0), ⟨mem_symInterval_iff.mpr ⟨by linarith, hT⟩,
      mem_symInterval_iff.mpr ⟨by linarith, hT⟩⟩, rfl⟩⟩
  rw [symInterval_def] at hH_cont hne
  rw [greensMax_def, symInterval_def]
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hH_cont).isGreatest_sSup hne

lemma greensMin_le {T : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    greensMin T H ≤ H t s :=
  (isLeast_greensMin hT hH_cont).2 ⟨(t, s), ⟨ht, hs⟩, rfl⟩

lemma le_greensMax {T : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    H t s ≤ greensMax T H :=
  (isGreatest_greensMax hT hH_cont).2 ⟨(t, s), ⟨ht, hs⟩, rfl⟩

lemma greensMin_le_greensMax {T : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T)) :
    greensMin T H ≤ greensMax T H := by
  have h0 : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT⟩
  exact (greensMin_le hT hH_cont h0 h0).trans (le_greensMax hT hH_cont h0 h0)

lemma greensMin_pos {T : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) :
    0 < greensMin T H := by
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ := (isLeast_greensMin hT hH_cont).1
  exact hts ▸ hH_pos t ht s hs

/-! ### Measurability, integrability, and Carathéodory helpers -/

section Helpers

private lemma piecewiseArg_mem_symInterval {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ symInterval T) :
    piecewiseArg t ∈ symInterval T := by
  rw [mem_symInterval_iff] at ht ⊢; rw [piecewiseArg_def, piecewiseArgInt_def]
  split_ifs with h0
  · exact ⟨by linarith [show (0 : ℝ) ≤ (⌊t⌋ : ℝ) from
        Int.cast_nonneg_iff.mpr (Int.floor_nonneg.mpr h0)], (Int.floor_le t).trans ht.2⟩
  · have hneg : 0 ≤ -t := by linarith
    have hfl : (⌊-t⌋ : ℝ) ≤ -t := Int.floor_le (-t)
    have hnn : (0 : ℝ) ≤ (⌊-t⌋ : ℝ) := Int.cast_nonneg_iff.mpr (Int.floor_nonneg.mpr hneg)
    rw [Int.cast_neg]; exact ⟨by linarith, by linarith⟩

private lemma neg_mem_symInterval {T t : ℝ} (ht : t ∈ symInterval T) : -t ∈ symInterval T := by
  rw [mem_symInterval_iff] at ht ⊢; exact ⟨by linarith, by linarith⟩

private lemma measurable_piecewiseArgInt : Measurable piecewiseArgInt := by
  rw [show piecewiseArgInt = fun t ↦ if 0 ≤ t then ⌊t⌋ else -⌊-t⌋ from
    funext piecewiseArgInt_def]
  exact Measurable.ite measurableSet_Ici Int.measurable_floor
    (Int.measurable_floor.comp measurable_neg).neg

private lemma measurable_piecewiseArg : Measurable piecewiseArg := by
  rw [show piecewiseArg = fun t ↦ (piecewiseArgInt t : ℝ) from funext piecewiseArg_def]
  exact measurable_from_top.comp measurable_piecewiseArgInt

private lemma aestronglyMeasurable_caratheodory_comp {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) {u : ℝ → ℝ × ℝ × ℝ} (hu : Measurable u) :
    AEStronglyMeasurable (fun t ↦ f t (u t).1 (u t).2.1 (u t).2.2)
      (volume.restrict (symInterval T)) := by
  rw [isCaratheodoryFun_def] at hf
  rcases hf with ⟨-, hf_cont, hf_meas, -⟩
  let gInt (n : ℕ) (p : ℝ × ℝ × ℝ) : ℤ × ℤ × ℤ :=
    (⌊((n : ℝ) + 1) * p.1⌋, ⌊((n : ℝ) + 1) * p.2.1⌋, ⌊((n : ℝ) + 1) * p.2.2⌋)
  let qVal (n : ℕ) (k : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
    ((k.1 : ℝ) / ((n : ℝ) + 1), (k.2.1 : ℝ) / ((n : ℝ) + 1), (k.2.2 : ℝ) / ((n : ℝ) + 1))
  let approx (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := qVal n (gInt n p)
  have hgInt_meas (n : ℕ) : Measurable (gInt n) :=
    ((Int.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
      ((Int.measurable_floor.comp
          (measurable_const.mul (measurable_fst.comp measurable_snd))).prodMk
        (Int.measurable_floor.comp
          (measurable_const.mul (measurable_snd.comp measurable_snd)))))
  have happrox_meas (n : ℕ) :
      AEStronglyMeasurable (fun t ↦ f t (approx n (u t)).1 (approx n (u t)).2.1
        (approx n (u t)).2.2) (volume.restrict (symInterval T)) := by
    let idx (t : ℝ) : ℕ := Encodable.encode (gInt n (u t))
    let F (N : ℕ) (t : ℝ) : ℝ :=
      ∑ m ∈ Finset.range N, (idx ⁻¹' {m}).indicator
        (fun s ↦ match Encodable.decode₂ (ℤ × ℤ × ℤ) m with
          | some q => let r := qVal n q; f s r.1 r.2.1 r.2.2
          | none => 0) t
    have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) (volume.restrict (symInterval T)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ ?_
      cases hdec : Encodable.decode₂ (ℤ × ℤ × ℤ) m with
      | none => simpa using (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ)) (volume.restrict (symInterval T)))
      | some q =>
        refine (hf_meas _ _ _).indicator ?_
        have hpre : idx ⁻¹' {m} = (fun t ↦ gInt n (u t)) ⁻¹' {q} := by
          ext t; simp only [mem_preimage, mem_singleton_iff, idx]
          rw [← Encodable.mem_decode₂, hdec, Option.mem_def, Option.some.injEq, eq_comm]
        rw [hpre]; exact ((hgInt_meas n).comp hu) (MeasurableSet.singleton q)
    have hF_tend : ∀ t : ℝ, Tendsto (fun N ↦ F N t) atTop
        (𝓝 (f t (approx n (u t)).1 (approx n (u t)).2.1 (approx n (u t)).2.2)) := by
      intro t; refine tendsto_atTop_of_eventually_const (i₀ := idx t + 1) fun N hN ↦ ?_
      dsimp only [F]; rw [Finset.sum_eq_single (idx t)]
      · simp [approx, idx, Encodable.decode₂_encode]
      · intro m _ hm; simp [Set.indicator_of_notMem, Ne.symm hm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    exact aestronglyMeasurable_of_tendsto_ae atTop hF_meas (Eventually.of_forall hF_tend)
  have h1_tend (n_x : ℝ) :
      Tendsto (fun n : ℕ ↦ (⌊((n : ℝ) + 1) * n_x⌋ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 n_x) := by
    have hle (n : ℕ) :
        |(⌊((n : ℝ) + 1) * n_x⌋ : ℝ) / ((n : ℝ) + 1) - n_x| ≤ 1 / ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := Int.floor_le (((n : ℝ) + 1) * n_x)
      have h2 := Int.lt_floor_add_one (((n : ℝ) + 1) * n_x)
      rw [show (⌊((n : ℝ) + 1) * n_x⌋ : ℝ) / ((n : ℝ) + 1) - n_x =
          ((⌊((n : ℝ) + 1) * n_x⌋ : ℝ) - ((n : ℝ) + 1) * n_x) / ((n : ℝ) + 1) by field_simp,
        abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn.le
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hle n)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have h_tend : ∀ᵐ t ∂volume.restrict (symInterval T),
      Tendsto (fun n ↦ f t (approx n (u t)).1 (approx n (u t)).2.1 (approx n (u t)).2.2)
        atTop (𝓝 (f t (u t).1 (u t).2.1 (u t).2.2)) := by
    filter_upwards [hf_cont] with t ht
    have hu_tend : Tendsto (fun n ↦ approx n (u t)) atTop (𝓝 (u t)) :=
      (h1_tend (u t).1).prodMk_nhds ((h1_tend (u t).2.1).prodMk_nhds (h1_tend (u t).2.2))
    exact (ht.tendsto (u t)).comp hu_tend
  exact aestronglyMeasurable_of_tendsto_ae atTop happrox_meas h_tend

private lemma integrableOn_caratheodory_comp {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) {v : ℝ → ℝ} (hv_meas : Measurable v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv_lt : ∀ t ∈ symInterval T, |v t| < R₀) (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ f s (v s) (v (-s)) (v (piecewiseArg s))) (symInterval T) := by
  have hf' := hf
  rw [isCaratheodoryFun_def] at hf'
  obtain ⟨h, hh_int, hh_bd⟩ := hf'.2.2.2 R₀ hR₀
  have hu_meas : Measurable (fun s ↦ (v s, v (-s), v (piecewiseArg s))) :=
    hv_meas.prodMk ((hv_meas.comp measurable_neg).prodMk (hv_meas.comp measurable_piecewiseArg))
  refine hh_int.mono' (aestronglyMeasurable_caratheodory_comp hf hu_meas) ?_
  filter_upwards [hh_bd, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with s hs_bd hs
  rw [Real.norm_eq_abs]
  exact hs_bd (v s) (v (-s)) (v (piecewiseArg s))
    (hv_lt s hs) (hv_lt (-s) (neg_mem_symInterval hs))
    (hv_lt (piecewiseArg s) (piecewiseArg_mem_symInterval hT hs))

private lemma ae_forall_Icc_of_forall_ae {T a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hg_cont : ∀ᵐ t ∂volume.restrict (symInterval T), Continuous (g t))
    (h_ae : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      ∀ᵐ t ∂volume.restrict (symInterval T), 0 ≤ g t (x, y, z)) :
    ∀ᵐ t ∂volume.restrict (symInterval T),
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, 0 ≤ g t (x, y, z) := by
  rcases hab.eq_or_lt with rfl | hlt
  · filter_upwards [h_ae a ⟨le_rfl, le_rfl⟩ a ⟨le_rfl, le_rfl⟩ a ⟨le_rfl, le_rfl⟩]
      with t ht x hx y hy z hz
    simp only [Icc_self, mem_singleton_iff] at hx hy hz; rw [hx, hy, hz]; exact ht
  · let Q : Set ℝ := Icc a b ∩ range ((↑) : ℚ → ℝ)
    have hQ_cnt : (Q ×ˢ Q ×ˢ Q).Countable := by
      have hQc : Q.Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right
      exact hQc.prod (hQc.prod hQc)
    have hIcc_sub_closure : Icc a b ⊆ closure Q := by
      intro x hx; refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      have hmin_lt : max a (x - ε) < min b (x + ε) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨hlt, by linarith [hx.2, hε]⟩, ⟨by linarith [hx.1, hε], by linarith⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmin_lt
      obtain ⟨hqa, hqx1⟩ := max_lt_iff.mp hq1
      obtain ⟨hqb, hqx2⟩ := lt_min_iff.mp hq2
      exact ⟨(q : ℝ), ⟨⟨hqa.le, hqb.le⟩, q, rfl⟩,
        by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
    have hQ3_ae : ∀ᵐ t ∂volume.restrict (symInterval T), ∀ p ∈ Q ×ˢ Q ×ˢ Q, 0 ≤ g t p := by
      rw [ae_ball_iff hQ_cnt]; rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩; exact h_ae x hx.1 y hy.1 z hz.1
    filter_upwards [hg_cont, hQ3_ae] with t ht_cont ht_Q x hx y hy z hz
    have hcl_sub : closure (Q ×ˢ Q ×ˢ Q) ⊆ {p : ℝ × ℝ × ℝ | 0 ≤ g t p} :=
      (isClosed_Ici.preimage ht_cont).closure_subset_iff.mpr ht_Q
    have hmem_prod : (x, y, z) ∈ closure Q ×ˢ closure Q ×ˢ closure Q :=
      ⟨hIcc_sub_closure hx, hIcc_sub_closure hy, hIcc_sub_closure hz⟩
    rw [← closure_prod_eq, ← closure_prod_eq] at hmem_prod
    exact hcl_sub hmem_prod

end Helpers

/-! ### Carathéodory `L1539` discrepancy counterexample -/

/-- Counterexample showing that the unguarded Carathéodory `L¹`-bound in `L1539` (omitting
`|z| < R`) fails on `f(t, x, y, z) = |z|`, even though `IsCaratheodoryFun T f` holds. -/
theorem caratheodory_L1539_unguarded_counterexample {T : ℝ} (hT : 0 < T) :
    IsCaratheodoryFun T (fun _ _ _ z ↦ |z|) ∧
      ¬ (∀ R : ℝ, 0 < R → ∃ h : ℝ → ℝ, IntegrableOn h (symInterval T) ∧
        ∀ᵐ t ∂volume.restrict (symInterval T),
          ∀ x y z : ℝ, |x| < R → |y| < R → |(fun _ _ _ w : ℝ ↦ |w|) t x y z| ≤ h t) := by
  refine ⟨?_, ?_⟩
  · rw [isCaratheodoryFun_def]
    refine ⟨fun _ _ _ _ ↦ rfl,
      Eventually.of_forall fun _ ↦ continuous_abs.comp (continuous_snd.comp continuous_snd),
      fun _ _ _ ↦ aestronglyMeasurable_const, fun R _ ↦ ⟨fun _ ↦ R, ?_, ?_⟩⟩
    · exact integrableOn_const
        (by rw [symInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    · exact Eventually.of_forall fun _ x y z _ _ hz ↦ by rw [abs_abs]; exact hz.le
  · intro h_unguarded
    obtain ⟨h, -, hh_bd⟩ := h_unguarded 1 one_pos
    have hpos_vol : volume (symInterval T) ≠ 0 := by
      rw [symInterval_def, Real.volume_Icc]; exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    have : (ae (volume.restrict (symInterval T))).NeBot := ae_neBot.mpr (by simp [hpos_vol])
    obtain ⟨t, ht⟩ := hh_bd.exists
    have hle := ht 0 0 (|h t| + 1) (by norm_num) (by norm_num)
    have h2 : |(|h t| + 1)| ≤ h t := by simpa only [abs_abs] using hle
    linarith [le_abs_self (|h t| + 1), le_abs_self (h t)]

/-! ### Nonlinear integral operator, continuity, compactness, and cone -/

section NonlinearOperator

private lemma mem_sym_of_Icc {T : ℝ} (t : Icc (-T) T) : t.1 ∈ symInterval T :=
  mem_symInterval_iff.mpr t.2

private lemma mem_Icc_of_sym {T t : ℝ} (ht : t ∈ symInterval T) : t ∈ Icc (-T) T :=
  mem_symInterval_iff.mp ht

private lemma measurableSet_symInterval (T : ℝ) : MeasurableSet (symInterval T) :=
  symInterval_def T ▸ measurableSet_Icc

private lemma ae_Icc_sym {T : ℝ} {p : ℝ → Prop}
    (hp : ∀ᵐ s ∂volume.restrict (symInterval T), p s) :
    ∀ᵐ s ∂volume.restrict (Icc (-T) T), p s := by rwa [← symInterval_def]

private def extendIcc {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (-T) T, ℝ)) (t : ℝ) : ℝ :=
  v (Set.projIcc (-T) T (by linarith) t)

private lemma extendIcc_of_symInterval {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (-T) T, ℝ)) {t : ℝ}
    (ht : t ∈ symInterval T) : extendIcc hT v t = v ⟨t, mem_Icc_of_sym ht⟩ := by
  simp [extendIcc, Set.projIcc_of_mem (by linarith : -T ≤ T) (mem_Icc_of_sym ht)]

private lemma continuous_extendIcc {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (-T) T, ℝ)) :
    Continuous (extendIcc hT v) := v.continuous.comp continuous_projIcc

private lemma abs_extendIcc_le {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (-T) T, ℝ)) (t : ℝ) :
    |extendIcc hT v t| ≤ ‖v‖ := by
  simpa [extendIcc, Real.norm_eq_abs] using
    v.norm_coe_le_norm (Set.projIcc (-T) T (by linarith) t)

private def nonlinRHS (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (m M : ℝ) (hT : 0 ≤ T)
    (v : C(Icc (-T) T, ℝ)) (s : ℝ) : ℝ :=
  f s (extendIcc hT v s) (extendIcc hT v (-s)) (extendIcc hT v (piecewiseArg s)) +
    m * extendIcc hT v (-s) + M * extendIcc hT v (piecewiseArg s)

private lemma aestronglyMeasurable_nonlinRHS {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) (m M : ℝ) (v : C(Icc (-T) T, ℝ)) :
    AEStronglyMeasurable (nonlinRHS T f m M hT v) (volume.restrict (symInterval T)) := by
  have hv_m : Measurable (extendIcc hT v) := (continuous_extendIcc hT v).measurable
  have h1 := aestronglyMeasurable_caratheodory_comp hf
    (hv_m.prodMk ((hv_m.comp measurable_neg).prodMk (hv_m.comp measurable_piecewiseArg)))
  have h2 : AEStronglyMeasurable (fun s ↦ m * extendIcc hT v (-s))
      (volume.restrict (symInterval T)) :=
    (continuous_const.mul ((continuous_extendIcc hT v).comp continuous_neg)).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun s ↦ M * extendIcc hT v (piecewiseArg s))
      (volume.restrict (symInterval T)) :=
    (measurable_const.mul (hv_m.comp measurable_piecewiseArg)).aestronglyMeasurable
  exact (h1.add h2).add h3

private lemma integrableOn_nonlinRHS {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) (m M : ℝ) (v : C(Icc (-T) T, ℝ)) :
    IntegrableOn (nonlinRHS T f m M hT v) (symInterval T) := by
  have hv_m : Measurable (extendIcc hT v) := (continuous_extendIcc hT v).measurable
  have h1 := integrableOn_caratheodory_comp hf hv_m (R₀ := ‖v‖ + 1) (by positivity)
    (fun t _ ↦ (abs_extendIcc_le hT v t).trans_lt (by linarith)) hT
  have h2 : IntegrableOn (fun s ↦ m * extendIcc hT v (-s)) (symInterval T) := by
    rw [symInterval_def]
    exact (continuous_const.mul ((continuous_extendIcc hT v).comp continuous_neg)).integrableOn_Icc
  have h3 : IntegrableOn (fun s ↦ M * extendIcc hT v (piecewiseArg s)) (symInterval T) := by
    refine (integrableOn_const (C := |M| * ‖v‖)
      (hs := by rw [symInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
      (measurable_const.mul (hv_m.comp measurable_piecewiseArg)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_extendIcc_le hT v (piecewiseArg s)) (abs_nonneg M))
  exact (h1.add h2).add h3

private lemma abs_nonlinRHS_le_ae {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    {m M R₀ : ℝ} {h₀ : ℝ → ℝ}
    (hh₀_bd : ∀ᵐ s ∂volume.restrict (symInterval T),
      ∀ x y z : ℝ, |x| < R₀ → |y| < R₀ → |z| < R₀ → |f s x y z| ≤ h₀ s)
    {v : C(Icc (-T) T, ℝ)} (hv : ‖v‖ < R₀) :
    ∀ᵐ s ∂volume.restrict (symInterval T),
      |nonlinRHS T f m M hT v s| ≤ h₀ s + (|m| + |M|) * R₀ := by
  filter_upwards [hh₀_bd] with s hs
  have hs1 := (abs_extendIcc_le hT v s).trans_lt hv
  have hs2 := (abs_extendIcc_le hT v (-s)).trans_lt hv
  have hs3 := (abs_extendIcc_le hT v (piecewiseArg s)).trans_lt hv
  have h12 := (abs_add_le _ _).trans (add_le_add (hs _ _ _ hs1 hs2 hs3)
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hs2.le (abs_nonneg m))))
  have hM := (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hs3.le (abs_nonneg M))
  dsimp only [nonlinRHS]
  exact ((abs_add_le _ _).trans (add_le_add h12 hM)).trans_eq (by ring)

private lemma abs_kernel_le {T : ℝ} (hT : 0 ≤ T) {H : ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    |H t s| ≤ max |greensMin T H| |greensMax T H| := by
  have hmin : -max |greensMin T H| |greensMax T H| ≤ greensMin T H := by
    linarith [neg_abs_le (greensMin T H), le_max_left |greensMin T H| |greensMax T H|]
  have hmax : greensMax T H ≤ max |greensMin T H| |greensMax T H| :=
    (le_abs_self _).trans (le_max_right _ _)
  exact abs_le.mpr ⟨hmin.trans (greensMin_le hT hH_cont ht hs),
    (le_greensMax hT hH_cont ht hs).trans hmax⟩

private lemma aestronglyMeasurable_kernel_mul {T : ℝ} {H : ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    {σ : ℝ → ℝ} (hσ_meas : AEStronglyMeasurable σ (volume.restrict (symInterval T)))
    {t : ℝ} (ht : t ∈ symInterval T) :
    AEStronglyMeasurable (fun s ↦ H t s * σ s) (volume.restrict (symInterval T)) :=
  ((hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hs ↦ ⟨ht, hs⟩).aestronglyMeasurable (measurableSet_symInterval T)).mul hσ_meas

private lemma intervalIntegrable_kernel_mul {T : ℝ} (hT : 0 ≤ T) {H : ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    {σ : ℝ → ℝ} (hσ_int : IntegrableOn σ (symInterval T))
    {t : ℝ} (ht : t ∈ symInterval T) :
    IntervalIntegrable (fun s ↦ H t s * σ s) volume (-T) T := by
  let L₀ : ℝ := max |greensMin T H| |greensMax T H|
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
  refine (hσ_int.norm.const_mul L₀).mono'
    (aestronglyMeasurable_kernel_mul hH_cont hσ_int.aestronglyMeasurable ht) ?_
  filter_upwards [ae_restrict_mem (measurableSet_symInterval T)] with s hs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_kernel_le hT hH_cont ht hs) (abs_nonneg (σ s))

private lemma continuous_nonlinIntegral {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) (m M : ℝ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (v : C(Icc (-T) T, ℝ)) :
    Continuous
      (fun t : Icc (-T) T ↦ ∫ s in (-T)..T, H t.1 s * nonlinRHS T f m M hT v s) := by
  let σ := nonlinRHS T f m M hT v
  have hσ_int : IntegrableOn σ (symInterval T) := integrableOn_nonlinRHS hT hf m M v
  let L₀ : ℝ := max |greensMin T H| |greensMax T H|
  have hTT : -T ≤ T := by linarith
  have hIoc_sub : Ι (-T) T ⊆ symInterval T := by
    rw [uIoc_of_le hTT, symInterval_def]; exact Ioc_subset_Icc_self
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun s ↦ L₀ * ‖σ s‖)
    (fun t ↦ (aestronglyMeasurable_kernel_mul hH_cont hσ_int.aestronglyMeasurable
      (mem_sym_of_Icc t)).mono_set hIoc_sub)
    (fun t ↦ Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_kernel_le hT hH_cont (mem_sym_of_Icc t) (hIoc_sub hs)) (norm_nonneg (σ s)))
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTT, ← symInterval_def]
        exact hσ_int.norm.const_mul L₀)
    (Eventually.of_forall fun s hs ↦
      (hH_cont.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun t ↦
        ⟨mem_sym_of_Icc t, hIoc_sub hs⟩).mul continuous_const)

private def nonlinOp {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (hf : IsCaratheodoryFun T f)
    (m M : ℝ) (H : ℝ → ℝ → ℝ)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (v : C(Icc (-T) T, ℝ)) : C(Icc (-T) T, ℝ) :=
  ⟨fun t ↦ ∫ s in (-T)..T, H t.1 s * nonlinRHS T f m M hT v s,
    continuous_nonlinIntegral hT hf m M hH_cont v⟩

private lemma nonlinOp_apply {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : IsCaratheodoryFun T f) (m M : ℝ) (H : ℝ → ℝ → ℝ)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (v : C(Icc (-T) T, ℝ)) (t : Icc (-T) T) :
    nonlinOp hT f hf m M H hH_cont v t = ∫ s in (-T)..T, H t.1 s * nonlinRHS T f m M hT v s :=
  rfl

private lemma continuous_nonlinOp {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : IsCaratheodoryFun T f) (m M : ℝ) (H : ℝ → ℝ → ℝ)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T)) :
    Continuous (nonlinOp hT f hf m M H hH_cont) := by
  rw [continuous_iff_continuousAt]; intro v₀
  have hTT : -T ≤ T := by linarith
  let L₀ : ℝ := max |greensMin T H| |greensMax T H|
  have hL₀_nn : 0 ≤ L₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  let R₀ : ℝ := ‖v₀‖ + 2
  have hf' := (isCaratheodoryFun_def T f).mp hf
  obtain ⟨h₀, hh₀_int, hh₀_bd⟩ := hf'.2.2.2 R₀ (by positivity)
  let σ₀ := nonlinRHS T f m M hT v₀
  have hσ₀_int : IntegrableOn σ₀ (symInterval T) := integrableOn_nonlinRHS hT hf m M v₀
  let bound : ℝ → ℝ := fun s ↦ (h₀ s + (|m| + |M|) * R₀) + |σ₀ s|
  have hbound_int : IntegrableOn bound (symInterval T) :=
    (hh₀_int.add (integrableOn_const
      (by rw [symInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).add hσ₀_int.norm
  have hF_meas : ∀ᶠ v in 𝓝 v₀,
      AEStronglyMeasurable (fun s ↦ |nonlinRHS T f m M hT v s - σ₀ s|)
        (volume.restrict (symInterval T)) :=
    Eventually.of_forall fun v ↦ continuous_abs.comp_aestronglyMeasurable
      ((aestronglyMeasurable_nonlinRHS hT hf m M v).sub hσ₀_int.aestronglyMeasurable)
  have h_bound : ∀ᶠ v in 𝓝 v₀, ∀ᵐ s ∂volume.restrict (symInterval T),
      ‖|nonlinRHS T f m M hT v s - σ₀ s|‖ ≤ bound s := by
    filter_upwards [Metric.ball_mem_nhds v₀ one_pos] with v hv
    have hv_norm : ‖v‖ < R₀ := by
      have := norm_sub_norm_le v v₀; rw [Metric.mem_ball, dist_eq_norm] at hv; linarith
    filter_upwards [abs_nonlinRHS_le_ae hT hh₀_bd hv_norm] with s hs
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add hs le_rfl)
  have h_lim : ∀ᵐ s ∂volume.restrict (symInterval T),
      Tendsto (fun v ↦ |nonlinRHS T f m M hT v s - σ₀ s|) (𝓝 v₀) (𝓝 0) := by
    filter_upwards [hf'.2.1, ae_restrict_mem (measurableSet_symInterval T)] with s hs_cont hsI
    have heval {r : ℝ} (hr : r ∈ symInterval T) :
        Continuous (fun v : C(Icc (-T) T, ℝ) ↦ extendIcc hT v r) := by
      simp_rw [extendIcc_of_symInterval hT _ hr]; exact continuous_eval_const _
    have h1 := heval hsI; have h2 := heval (neg_mem_symInterval hsI)
    have h3 := heval (piecewiseArg_mem_symInterval hT hsI)
    have h_abs : Continuous (fun v : C(Icc (-T) T, ℝ) ↦ |nonlinRHS T f m M hT v s - σ₀ s|) :=
      (((hs_cont.comp (h1.prodMk (h2.prodMk h3))).add (continuous_const.mul h2)).add
        (continuous_const.mul h3)).sub continuous_const |>.abs
    simpa [σ₀] using (h_abs.continuousAt (x := v₀)).tendsto
  have h_dist_le (v : C(Icc (-T) T, ℝ)) :
      dist (nonlinOp hT f hf m M H hH_cont v) (nonlinOp hT f hf m M H hH_cont v₀) ≤
        L₀ * ∫ s in symInterval T, |nonlinRHS T f m M hT v s - σ₀ s| := by
    rw [dist_eq_norm, ContinuousMap.norm_le _
      (mul_nonneg hL₀_nn (integral_nonneg fun _ ↦ abs_nonneg _))]
    intro t
    have hi1 := intervalIntegrable_kernel_mul hT hH_cont (integrableOn_nonlinRHS hT hf m M v)
      (mem_sym_of_Icc t)
    have hi2 := intervalIntegrable_kernel_mul hT hH_cont hσ₀_int (mem_sym_of_Icc t)
    have hi_diff :
        IntervalIntegrable (fun s ↦ |nonlinRHS T f m M hT v s - σ₀ s|) volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTT, ← symInterval_def]
      exact ((integrableOn_nonlinRHS hT hf m M v).sub hσ₀_int).norm
    have hsub : (nonlinOp hT f hf m M H hH_cont v - nonlinOp hT f hf m M H hH_cont v₀) t =
        ∫ s in (-T)..T, H t.1 s * (nonlinRHS T f m M hT v s - σ₀ s) := by
      change nonlinOp hT f hf m M H hH_cont v t - nonlinOp hT f hf m M H hH_cont v₀ t = _
      rw [nonlinOp_apply, nonlinOp_apply, ← intervalIntegral.integral_sub hi1 hi2]
      simp only [← mul_sub]
    rw [Real.norm_eq_abs, hsub]
    calc |∫ s in (-T)..T, H t.1 s * (nonlinRHS T f m M hT v s - σ₀ s)|
        ≤ ∫ s in (-T)..T, |H t.1 s * (nonlinRHS T f m M hT v s - σ₀ s)| := by
          simp_rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hTT
      _ ≤ ∫ s in (-T)..T, L₀ * |nonlinRHS T f m M hT v s - σ₀ s| := by
          refine intervalIntegral.integral_mono_ae_restrict hTT
            (by simpa only [← mul_sub, Real.norm_eq_abs] using (hi1.sub hi2).norm)
            (hi_diff.const_mul L₀) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_kernel_le hT hH_cont (mem_sym_of_Icc t) (mem_symInterval_iff.mpr hs))
            (abs_nonneg _)
      _ = L₀ * ∫ s in symInterval T, |nonlinRHS T f m M hT v s - σ₀ s| := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hTT,
            ← integral_Icc_eq_integral_Ioc, symInterval_def]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h_tend :
      Tendsto (fun v ↦ ∫ s in symInterval T, |nonlinRHS T f m M hT v s - σ₀ s|) (𝓝 v₀) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound hbound_int h_lim
  have h_mul : Tendsto (fun v ↦ L₀ * ∫ s in symInterval T, |nonlinRHS T f m M hT v s - σ₀ s|)
      (𝓝 v₀) (𝓝 0) := by simpa using tendsto_const_nhds.mul h_tend
  filter_upwards [h_mul (Iio_mem_nhds hε)] with v hv
  exact (h_dist_le v).trans_lt hv

private lemma isCompact_closure_image_nonlinOp {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : IsCaratheodoryFun T f) (m M : ℝ) (H : ℝ → ℝ → ℝ)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    {S : Set C(Icc (-T) T, ℝ)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (nonlinOp hT f hf m M H hH_cont '' S)) := by
  obtain ⟨C₀, hC₀⟩ := hS.subset_closedBall (0 : C(Icc (-T) T, ℝ))
  let R₀ : ℝ := max C₀ 0 + 1
  have hS_norm : ∀ v ∈ S, ‖v‖ < R₀ := fun v hv ↦ by
    have hle := mem_closedBall_zero_iff.mp (hC₀ hv); linarith [le_max_left C₀ 0]
  obtain ⟨h₀, hh₀_int, hh₀_bd⟩ := ((isCaratheodoryFun_def T f).mp hf).2.2.2 R₀ (by positivity)
  let g₀ : ℝ → ℝ := fun s ↦ ‖h₀ s + (|m| + |M|) * R₀‖
  have hg₀_ii : IntervalIntegrable g₀ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T ≤ T), ← symInterval_def]
    exact (hh₀_int.add (integrableOn_const
      (by rw [symInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).norm
  let M_g : ℝ := ∫ s in (-T)..T, g₀ s
  have hTT : -T ≤ T := by linarith
  have hM_g_nn : 0 ≤ M_g := intervalIntegral.integral_nonneg hTT fun _ _ ↦ norm_nonneg _
  let L₀ : ℝ := max |greensMin T H| |greensMax T H|
  have hL₀_nn : 0 ≤ L₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (-T) T) ℝ
  let A : Set (Icc (-T) T →ᵇ ℝ) := e '' (nonlinOp hT f hf m M H hH_cont '' S)
  have hA_bd : ∀ b ∈ A, ∀ t : Icc (-T) T, b t ∈ Icc (-(L₀ * M_g)) (L₀ * M_g) := by
    rintro b ⟨_, ⟨v, hvS, rfl⟩, rfl⟩ t
    have hi := intervalIntegrable_kernel_mul hT hH_cont (integrableOn_nonlinRHS hT hf m M v)
      (mem_sym_of_Icc t)
    refine abs_le.mp ?_
    change |nonlinOp hT f hf m M H hH_cont v t| ≤ L₀ * M_g
    rw [nonlinOp_apply]
    calc |∫ s in (-T)..T, H t.1 s * nonlinRHS T f m M hT v s|
        ≤ ∫ s in (-T)..T, |H t.1 s * nonlinRHS T f m M hT v s| := by
          simp_rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hTT
      _ ≤ ∫ s in (-T)..T, L₀ * g₀ s := by
          refine intervalIntegral.integral_mono_ae_restrict hTT
            (by simpa only [Real.norm_eq_abs] using hi.norm) (hg₀_ii.const_mul L₀) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_Icc_sym (abs_nonlinRHS_le_ae hT hh₀_bd (hS_norm v hvS))] with s hs hrhs
          rw [abs_mul]
          exact mul_le_mul
            (abs_kernel_le hT hH_cont (mem_sym_of_Icc t) (mem_symInterval_iff.mpr hs))
            (hrhs.trans (le_abs_self _)) (abs_nonneg _) hL₀_nn
      _ = L₀ * M_g := intervalIntegral.integral_const_mul _ _
  have hA_equi : Equicontinuous ((↑) : A → Icc (-T) T → ℝ) := by
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    let ε' : ℝ := ε / (2 * (M_g + 1))
    have hε' : 0 < ε' := by positivity
    have hH_uc : UniformContinuous (fun p : Icc (-T) T × Icc (-T) T ↦ H p.1.1 p.2.1) :=
      CompactSpace.uniformContinuous_of_continuous
        (hH_cont.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦
          ⟨mem_sym_of_Icc p.1, mem_sym_of_Icc p.2⟩)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hH_uc ε' hε'
    refine ⟨δ, hδ, fun t₁ t₂ ht b ↦ ?_⟩
    rcases b.2 with ⟨_, ⟨v, hvS, rfl⟩, hbv⟩
    have hb_eq : (b : Icc (-T) T → ℝ) = nonlinOp hT f hf m M H hH_cont v := by rw [← hbv]; rfl
    have hi1 := intervalIntegrable_kernel_mul hT hH_cont (integrableOn_nonlinRHS hT hf m M v)
      (mem_sym_of_Icc t₁)
    have hi2 := intervalIntegrable_kernel_mul hT hH_cont (integrableOn_nonlinRHS hT hf m M v)
      (mem_sym_of_Icc t₂)
    have hdiff : nonlinOp hT f hf m M H hH_cont v t₁ - nonlinOp hT f hf m M H hH_cont v t₂ =
        ∫ s in (-T)..T, (H t₁.1 s - H t₂.1 s) * nonlinRHS T f m M hT v s := by
      rw [nonlinOp_apply, nonlinOp_apply, ← intervalIntegral.integral_sub hi1 hi2]
      simp only [← sub_mul]
    rw [hb_eq, Real.dist_eq, hdiff]
    calc |∫ s in (-T)..T, (H t₁.1 s - H t₂.1 s) * nonlinRHS T f m M hT v s|
        ≤ ∫ s in (-T)..T, |(H t₁.1 s - H t₂.1 s) * nonlinRHS T f m M hT v s| := by
          simp_rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hTT
      _ ≤ ∫ s in (-T)..T, ε' * g₀ s := by
          refine intervalIntegral.integral_mono_ae_restrict hTT
            (by simpa only [← sub_mul, Real.norm_eq_abs] using (hi1.sub hi2).norm)
            (hg₀_ii.const_mul ε') ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_Icc_sym (abs_nonlinRHS_le_ae hT hh₀_bd (hS_norm v hvS))] with s hs hrhs
          have hp : dist (t₁, (⟨s, hs⟩ : Icc (-T) T)) (t₂, (⟨s, hs⟩ : Icc (-T) T)) < δ := by
            simpa [Prod.dist_eq, dist_self] using max_lt ht hδ
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.dist_eq] using (hδ_uc hp).le)
            (hrhs.trans (le_abs_self _)) (abs_nonneg _) hε'.le
      _ = ε' * M_g := intervalIntegral.integral_const_mul _ _
      _ < ε := by
          have h1 : ε' * M_g = ε * (M_g / (2 * (M_g + 1))) := by simp only [ε']; ring
          have h2 : M_g / (2 * (M_g + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          rw [h1]; nlinarith
  have hcompA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-(L₀ * M_g)) (L₀ * M_g)) isCompact_Icc A
      (fun b x hb ↦ hA_bd b hb x) hA_equi
  have himg : e.toHomeomorph.symm '' closure A =
      closure (nonlinOp hT f hf m M H hH_cont '' S) := by
    rw [e.toHomeomorph.symm.image_closure]; congr 1; ext w; simp [A, Set.mem_image]
  rw [← himg]; exact hcompA.image e.toHomeomorph.symm.continuous

private lemma isCompletelyContinuousOn_nonlinOp {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : IsCaratheodoryFun T f) (m M : ℝ) (H : ℝ → ℝ → ℝ)
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (S : Set C(Icc (-T) T, ℝ)) :
    IsCompletelyContinuousOn (nonlinOp hT f hf m M H hH_cont) S :=
  ⟨(continuous_nonlinOp hT f hf m M H hH_cont).continuousOn,
    fun _ _ hB ↦ isCompact_closure_image_nonlinOp hT f hf m M H hH_cont hB⟩

private def coneP (T l L : ℝ) : Set C(Icc (-T) T, ℝ) :=
  {v | ∀ t : Icc (-T) T, (l / L) * ‖v‖ ≤ v t}

private lemma isProperConvexCone_coneP {T l L : ℝ} (hl : 0 ≤ l) (hL : 0 < L) :
    IsProperConvexCone (coneP T l L) := by
  have hlL : 0 ≤ l / L := div_nonneg hl hL.le
  refine ⟨?_, ?_, fun _ ↦ by simp, ?_, ?_⟩
  · rw [show coneP T l L = ⋂ t : Icc (-T) T, {v : C(Icc (-T) T, ℝ) | (l / L) * ‖v‖ ≤ v t} by
      ext v; simp [coneP] ]
    exact isClosed_iInter fun t ↦ isClosed_le (continuous_const.mul continuous_norm)
      (continuous_eval_const t)
  · intro v hv w hw a b ha hb _ t
    have hnorm : ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    calc (l / L) * ‖a • v + b • w‖ ≤ (l / L) * (a * ‖v‖ + b * ‖w‖) :=
          mul_le_mul_of_nonneg_left hnorm hlL
      _ = a * ((l / L) * ‖v‖) + b * ((l / L) * ‖w‖) := by ring
      _ ≤ (a • v + b • w) t :=
          add_le_add (mul_le_mul_of_nonneg_left (hv t) ha) (mul_le_mul_of_nonneg_left (hw t) hb)
  · intro c hc v hv t
    change (l / L) * ‖c • v‖ ≤ c * v t
    rw [norm_smul, Real.norm_of_nonneg hc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv t) hc
  · intro v hv hnv; ext t
    have h1 : 0 ≤ v t := (mul_nonneg hlL (norm_nonneg v)).trans (hv t)
    have h2 : 0 ≤ (-v) t := (mul_nonneg hlL (norm_nonneg (-v))).trans (hnv t)
    change (v t : ℝ) = (0 : ℝ); change (0 : ℝ) ≤ -(v t) at h2; linarith

private lemma exists_ne_zero_mem_coneP {T l L : ℝ} (hT : 0 < T) (hlL : l ≤ L) (hL : 0 < L) :
    ∃ v ∈ coneP T l L, v ≠ 0 := by
  let _ : Nonempty (Icc (-T) T) := ⟨⟨0, by linarith, hT.le⟩⟩
  refine ⟨ContinuousMap.const (Icc (-T) T) 1, fun t ↦ by
    simpa [norm_one] using div_le_one_of_le₀ hlL hL.le, fun h0 ↦ by
    have := congrArg (fun f : C(Icc (-T) T, ℝ) ↦ f ⟨0, by linarith, hT.le⟩) h0
    simp at this⟩

private lemma extendIcc_mem_Icc_of_coneP {T l L : ℝ} (hT : 0 ≤ T)
    {v : C(Icc (-T) T, ℝ)} (hvP : v ∈ coneP T l L) {s : ℝ} (hs : s ∈ symInterval T) :
    extendIcc hT v s ∈ Icc ((l / L) * ‖v‖) ‖v‖ := by
  rw [extendIcc_of_symInterval hT v hs]
  exact ⟨hvP ⟨s, mem_Icc_of_sym hs⟩, ContinuousMap.apply_le_norm v _⟩

private lemma ae_forall_Icc_linear_lb {T a b m M c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ∀ᵐ t ∂volume.restrict (symInterval T),
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2))
    (h_ae : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      ∀ᵐ t ∂volume.restrict (symInterval T), c * x ≤ f t x y z + m * y + M * z) :
    ∀ᵐ t ∂volume.restrict (symInterval T),
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, c * x ≤ f t x y z + m * y + M * z := by
  let g : ℝ → ℝ × ℝ × ℝ → ℝ := fun t p ↦ f t p.1 p.2.1 p.2.2 + m * p.2.1 + M * p.2.2 - c * p.1
  have hg_cont : ∀ᵐ t ∂volume.restrict (symInterval T), Continuous (g t) := by
    filter_upwards [hf_cont] with t ht
    exact ((ht.add (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_snd.comp continuous_snd))).sub
      (continuous_const.mul continuous_fst)
  have hg_ae : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      ∀ᵐ t ∂volume.restrict (symInterval T), 0 ≤ g t (x, y, z) := fun x hx y hy z hz ↦ by
    filter_upwards [h_ae x hx y hy z hz] with t ht; dsimp only [g]; linarith
  filter_upwards [ae_forall_Icc_of_forall_ae hab hg_cont hg_ae] with t ht x hx y hy z hz
  have := ht x hx y hy z hz; dsimp only [g] at this; linarith

private lemma ae_forall_Icc_linear_ub {T a b m M c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ∀ᵐ t ∂volume.restrict (symInterval T),
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2))
    (h_ae : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      ∀ᵐ t ∂volume.restrict (symInterval T), f t x y z + m * y + M * z ≤ c * x) :
    ∀ᵐ t ∂volume.restrict (symInterval T),
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, f t x y z + m * y + M * z ≤ c * x := by
  have hneg := ae_forall_Icc_linear_lb (f := fun t x y z ↦ -f t x y z) (m := -m) (M := -M)
    (c := -c) hab (by filter_upwards [hf_cont] with t ht; exact ht.neg)
    (fun x hx y hy z hz ↦ by filter_upwards [h_ae x hx y hy z hz] with t ht; linarith)
  filter_upwards [hneg] with t ht x hx y hy z hz; have := ht x hx y hy z hz; linarith

private lemma ae_forall_Icc_nonneg_rhs {T a b m M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ∀ᵐ t ∂volume.restrict (symInterval T),
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2))
    (h_ae : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      ∀ᵐ t ∂volume.restrict (symInterval T), 0 ≤ f t x y z + m * y + M * z) :
    ∀ᵐ t ∂volume.restrict (symInterval T),
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, 0 ≤ f t x y z + m * y + M * z := by
  simpa only [zero_mul] using ae_forall_Icc_linear_lb (c := 0) (m := m) (M := M) hab hf_cont
    (fun x hx y hy z hz ↦ by simpa only [zero_mul] using h_ae x hx y hy z hz)

private lemma norm_le_norm_nonlinOp_of_frontier {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) {m M : ℝ} {H : ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {ρ : ℝ} (hρ : 0 < ρ) {v : C(Icc (-T) T, ℝ)} (hvP : v ∈ coneP T (greensMin T H) (greensMax T H))
    (hv_norm : ‖v‖ = ρ)
    (h_lb : ∀ x ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ y ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ z ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ᵐ t ∂volume.restrict (symInterval T),
        (greensMax T H / (2 * T * greensMin T H ^ 2)) * x ≤ f t x y z + m * y + M * z) :
    ‖v‖ ≤ ‖nonlinOp hT.le f hf m M H hH_cont v‖ := by
  let l := greensMin T H; let L := greensMax T H
  have hl : 0 < l := greensMin_pos hT.le hH_cont hH_pos
  have hlL : l ≤ L := greensMin_le_greensMax hT.le hH_cont
  have hL : 0 < L := hl.trans_le hlL
  have hab : (l / L) * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (div_le_one_of_le₀ hlL hL.le)
  have h_ae_lb := ae_forall_Icc_linear_lb hab ((isCaratheodoryFun_def T f).mp hf).2.1 h_lb
  let σ := nonlinRHS T f m M hT.le v
  have hv_mem : ∀ s ∈ symInterval T, extendIcc hT.le v s ∈ Icc ((l / L) * ρ) ρ := fun s hs ↦ by
    simpa [hv_norm] using extendIcc_mem_Icc_of_coneP hT.le hvP hs
  have hTT : -T ≤ T := by linarith
  let t₀ : Icc (-T) T := ⟨0, by linarith, hT.le⟩
  have ht₀_sym : t₀.1 ∈ symInterval T := mem_sym_of_Icc t₀
  have hi := intervalIntegrable_kernel_mul hT.le hH_cont (integrableOn_nonlinRHS hT.le hf m M v)
    ht₀_sym
  have h_mono : ∀ᵐ s ∂volume.restrict (Icc (-T) T), ρ / (2 * T) ≤ H t₀.1 s * σ s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_Icc_sym h_ae_lb] with s hs hs_lb
    have hs_sym : s ∈ symInterval T := mem_symInterval_iff.mpr hs
    have h1 := hv_mem s hs_sym
    have hσ_ge : (L / (2 * T * l ^ 2)) * ((l / L) * ρ) ≤ σ s :=
      (mul_le_mul_of_nonneg_left h1.1 (by positivity)).trans
        (hs_lb _ h1 _ (hv_mem (-s) (neg_mem_symInterval hs_sym))
          _ (hv_mem (piecewiseArg s) (piecewiseArg_mem_symInterval hT.le hs_sym)))
    have hcoeff : ρ / (2 * T) = l * ((L / (2 * T * l ^ 2)) * ((l / L) * ρ)) := by
      field_simp [hl.ne', hL.ne', hT.ne']
    rw [hcoeff]
    exact mul_le_mul (greensMin_le hT.le hH_cont ht₀_sym hs_sym) hσ_ge
      (by positivity) (hH_pos t₀.1 ht₀_sym s hs_sym).le
  have hint_ge : ρ ≤ nonlinOp hT.le f hf m M H hH_cont v t₀ := by
    have hm := intervalIntegral.integral_mono_ae_restrict hTT intervalIntegrable_const hi h_mono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (T - -T) * (ρ / (2 * T)) = ρ by field_simp [hT.ne']; ring] at hm
    exact hm
  rw [hv_norm]
  exact hint_ge.trans (ContinuousMap.apply_le_norm (nonlinOp hT.le f hf m M H hH_cont v) t₀)

private lemma norm_nonlinOp_le_norm_of_frontier {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) {m M : ℝ} {H : ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T))
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {ρ : ℝ} (hρ : 0 < ρ) {v : C(Icc (-T) T, ℝ)} (hvP : v ∈ coneP T (greensMin T H) (greensMax T H))
    (hv_norm : ‖v‖ = ρ)
    (h_nn : ∀ x ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ y ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ z ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ᵐ t ∂volume.restrict (symInterval T), 0 ≤ f t x y z + m * y + M * z)
    (h_ub : ∀ x ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ y ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ z ∈ Icc ((greensMin T H / greensMax T H) * ρ) ρ,
      ∀ᵐ t ∂volume.restrict (symInterval T),
        f t x y z + m * y + M * z ≤ (1 / (2 * T * greensMax T H)) * x) :
    ‖nonlinOp hT.le f hf m M H hH_cont v‖ ≤ ‖v‖ := by
  let l := greensMin T H; let L := greensMax T H
  have hl : 0 < l := greensMin_pos hT.le hH_cont hH_pos
  have hlL : l ≤ L := greensMin_le_greensMax hT.le hH_cont
  have hL : 0 < L := hl.trans_le hlL
  have hab : (l / L) * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (div_le_one_of_le₀ hlL hL.le)
  have hf_cont := ((isCaratheodoryFun_def T f).mp hf).2.1
  have h_ae_nn := ae_forall_Icc_nonneg_rhs hab hf_cont h_nn
  have h_ae_ub := ae_forall_Icc_linear_ub hab hf_cont h_ub
  let σ := nonlinRHS T f m M hT.le v
  have hv_mem : ∀ s ∈ symInterval T, extendIcc hT.le v s ∈ Icc ((l / L) * ρ) ρ := fun s hs ↦ by
    simpa [hv_norm] using extendIcc_mem_Icc_of_coneP hT.le hvP hs
  have hTT : -T ≤ T := by linarith
  rw [hv_norm, ContinuousMap.norm_le _ hρ.le]; intro t
  have ht_sym : t.1 ∈ symInterval T := mem_sym_of_Icc t
  have hi := intervalIntegrable_kernel_mul hT.le hH_cont (integrableOn_nonlinRHS hT.le hf m M v)
    ht_sym
  have h_lower : 0 ≤ nonlinOp hT.le f hf m M H hH_cont v t := by
    rw [nonlinOp_apply]; refine intervalIntegral.integral_nonneg_of_ae_restrict hTT ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_Icc_sym h_ae_nn] with s hs hs_nn
    have hs_sym : s ∈ symInterval T := mem_symInterval_iff.mpr hs
    exact mul_nonneg (hH_pos t.1 ht_sym s hs_sym).le (hs_nn _ (hv_mem s hs_sym)
      _ (hv_mem (-s) (neg_mem_symInterval hs_sym))
      _ (hv_mem (piecewiseArg s) (piecewiseArg_mem_symInterval hT.le hs_sym)))
  have h_upper : nonlinOp hT.le f hf m M H hH_cont v t ≤ ρ := by
    have h_mono : ∀ᵐ s ∂volume.restrict (Icc (-T) T), H t.1 s * σ s ≤ ρ / (2 * T) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_Icc_sym h_ae_nn,
        ae_Icc_sym h_ae_ub] with s hs hs_nn hs_ub
      have hs_sym : s ∈ symInterval T := mem_symInterval_iff.mpr hs
      have h1 := hv_mem s hs_sym; have h2 := hv_mem (-s) (neg_mem_symInterval hs_sym)
      have h3 := hv_mem (piecewiseArg s) (piecewiseArg_mem_symInterval hT.le hs_sym)
      calc H t.1 s * σ s ≤ L * ((1 / (2 * T * L)) * ρ) :=
            mul_le_mul (le_greensMax hT.le hH_cont ht_sym hs_sym)
              ((hs_ub _ h1 _ h2 _ h3).trans (mul_le_mul_of_nonneg_left h1.2 (by positivity)))
              (hs_nn _ h1 _ h2 _ h3) hL.le
        _ = ρ / (2 * T) := by field_simp [hL.ne', hT.ne']
    have hm := intervalIntegral.integral_mono_ae_restrict hTT hi intervalIntegrable_const h_mono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (T - -T) * (ρ / (2 * T)) = ρ by field_simp [hT.ne']; ring] at hm
    exact hm
  rw [Real.norm_eq_abs, abs_of_nonneg h_lower]; exact h_upper

end NonlinearOperator

/-! ### Theorem `\ref{kraprincipal}` and Corollary `\ref{coaburrida}` -/

/-- Existence of a positive periodic solution `(l/L) * r ≤ v(t) ≤ (L/l) * R` on `I = [-T, T]`
for the nonlinear problem `(nolinear2)` when `H_{m, M} > 0` on `I × I`
(Theorem `\ref{kraprincipal}`). -/
theorem exists_pos_nonlinearBVPSol {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : IsCaratheodoryFun T f)
    {m M : ℝ} {H : ℝ → ℝ → ℝ} (hH : IsGreensKernelTot1 T m M H)
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (h_nonneg : ∀ x ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      ∀ y ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      ∀ᵐ t ∂volume.restrict (symInterval T), 0 ≤ f t x y z + m * y + M * z)
    (h_cond :
      ((∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ y ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (greensMax T H / (2 * T * greensMin T H ^ 2)) * x ≤ f t x y z + m * y + M * z) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ y ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            f t x y z + m * y + M * z ≤ (1 / (2 * T * greensMax T H)) * x)) ∨
      ((∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ y ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ᵐ t ∂volume.restrict (symInterval T),
            f t x y z + m * y + M * z ≤ (1 / (2 * T * greensMax T H)) * x) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ y ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (greensMax T H / (2 * T * greensMin T H ^ 2)) * x ≤ f t x y z + m * y + M * z))) :
    ∃ v : ℝ → ℝ, IsNonlinearBVPSol T f v ∧
      ∀ t ∈ symInterval T,
        (greensMin T H / greensMax T H) * r ≤ v t ∧
          v t ≤ (greensMax T H / greensMin T H) * R := by
  obtain ⟨_, hH_cont, hH_sol, _⟩ := isGreensKernelTot1_iff.mp hH
  let l := greensMin T H; let L := greensMax T H
  have hl : 0 < l := greensMin_pos hT.le hH_cont hH_pos
  have hlL : l ≤ L := greensMin_le_greensMax hT.le hH_cont
  have hL : 0 < L := hl.trans_le hlL
  have hR_pos : 0 < R := hr.trans hrR
  have hR₂_pos : 0 < (L / l) * R := by positivity
  have hrR₂ : r ≤ (L / l) * R :=
    hrR.le.trans (le_mul_of_one_le_left hR_pos.le ((one_le_div hl).mpr hlL))
  have h_lr_r : (l / L) * r ≤ r := mul_le_of_le_one_left hr.le (div_le_one_of_le₀ hlL hL.le)
  have h_ae_nonneg := ae_forall_Icc_nonneg_rhs (h_lr_r.trans hrR₂)
    ((isCaratheodoryFun_def T f).mp hf).2.1 h_nonneg
  let P := coneP T l L
  let Ω₁ : Set C(Icc (-T) T, ℝ) := Metric.ball 0 r
  let Ω₂ : Set C(Icc (-T) T, ℝ) := Metric.ball 0 ((L / l) * R)
  let T_op := nonlinOp hT.le f hf m M H hH_cont
  have hmaps : MapsTo T_op (P ∩ (closure Ω₂ \ Ω₁)) P := by
    intro v ⟨hvP, hv_cl, hv_n1⟩
    have hv_le : ‖v‖ ≤ (L / l) * R :=
      mem_closedBall_zero_iff.mp (Metric.closure_ball_subset_closedBall hv_cl)
    have hv_ge : r ≤ ‖v‖ := by rwa [Metric.mem_ball, dist_zero_right, not_lt] at hv_n1
    have hv_mem {s : ℝ} (hs : s ∈ symInterval T) :
        extendIcc hT.le v s ∈ Icc ((l / L) * r) ((L / l) * R) := by
      have hm := extendIcc_mem_Icc_of_coneP hT.le hvP hs
      exact ⟨(mul_le_mul_of_nonneg_left hv_ge (div_nonneg hl.le hL.le)).trans hm.1,
        hm.2.trans hv_le⟩
    let σ := nonlinRHS T f m M hT.le v
    have hσ_int : IntegrableOn σ (symInterval T) := integrableOn_nonlinRHS hT.le hf m M v
    have hTT : -T ≤ T := by linarith
    have hσ_ii : IntervalIntegrable σ volume (-T) T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hTT).mpr (symInterval_def T ▸ hσ_int)
    have hσ_nn : ∀ᵐ s ∂volume.restrict (Icc (-T) T), 0 ≤ σ s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_Icc_sym h_ae_nonneg] with s hs hnn
      have hs_sym : s ∈ symInterval T := mem_symInterval_iff.mpr hs
      exact hnn _ (hv_mem hs_sym) _ (hv_mem (neg_mem_symInterval hs_sym))
        _ (hv_mem (piecewiseArg_mem_symInterval hT.le hs_sym))
    have hint_nn : 0 ≤ ∫ s in (-T)..T, σ s :=
      intervalIntegral.integral_nonneg_of_ae_restrict hTT hσ_nn
    have hT_bounds (t : Icc (-T) T) :
        l * ∫ s in (-T)..T, σ s ≤ T_op v t ∧ T_op v t ≤ L * ∫ s in (-T)..T, σ s := by
      have ht_sym : t.1 ∈ symInterval T := mem_sym_of_Icc t
      have hi := intervalIntegrable_kernel_mul hT.le hH_cont hσ_int ht_sym
      refine ⟨?_, ?_⟩
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict hTT (hσ_ii.const_mul l) hi ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hσ_nn] with s hs hs_nn
        exact mul_le_mul_of_nonneg_right
          (greensMin_le hT.le hH_cont ht_sym (mem_symInterval_iff.mpr hs)) hs_nn
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict hTT hi (hσ_ii.const_mul L) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hσ_nn] with s hs hs_nn
        exact mul_le_mul_of_nonneg_right
          (le_greensMax hT.le hH_cont ht_sym (mem_symInterval_iff.mpr hs)) hs_nn
    have hnorm_le : ‖T_op v‖ ≤ L * ∫ s in (-T)..T, σ s := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hL.le hint_nn)]; intro t
      rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hl.le hint_nn).trans (hT_bounds t).1)]
      exact (hT_bounds t).2
    intro t
    calc (l / L) * ‖T_op v‖ ≤ (l / L) * (L * ∫ s in (-T)..T, σ s) :=
          mul_le_mul_of_nonneg_left hnorm_le (div_nonneg hl.le hL.le)
      _ = l * ∫ s in (-T)..T, σ s := by field_simp [hL.ne']
      _ ≤ T_op v t := (hT_bounds t).1
  have hfr_norm {ρ : ℝ} {v : C(Icc (-T) T, ℝ)}
      (hv : v ∈ frontier (Metric.ball (0 : C(Icc (-T) T, ℝ)) ρ)) : ‖v‖ = ρ := by
    have hv2 := hv.2
    rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, not_lt] at hv2
    exact le_antisymm (mem_closedBall_zero_iff.mp (Metric.closure_ball_subset_closedBall hv.1)) hv2
  have heq_R : (l / L) * ((L / l) * R) = R := by field_simp [hl.ne', hL.ne']
  have hbd :
      ((∀ v ∈ P ∩ frontier Ω₁, ‖T_op v‖ ≤ ‖v‖) ∧ (∀ v ∈ P ∩ frontier Ω₂, ‖v‖ ≤ ‖T_op v‖)) ∨
      ((∀ v ∈ P ∩ frontier Ω₁, ‖v‖ ≤ ‖T_op v‖) ∧ (∀ v ∈ P ∩ frontier Ω₂, ‖T_op v‖ ≤ ‖v‖)) := by
    have h_nn_R : ∀ x ∈ Icc ((l / L) * ((L / l) * R)) ((L / l) * R),
        ∀ y ∈ Icc ((l / L) * ((L / l) * R)) ((L / l) * R),
        ∀ z ∈ Icc ((l / L) * ((L / l) * R)) ((L / l) * R),
        ∀ᵐ t ∂volume.restrict (symInterval T), 0 ≤ f t x y z + m * y + M * z := by
      rw [heq_R]
      exact fun x hx y hy z hz ↦ h_nonneg x ⟨(h_lr_r.trans hrR.le).trans hx.1, hx.2⟩
        y ⟨(h_lr_r.trans hrR.le).trans hy.1, hy.2⟩ z ⟨(h_lr_r.trans hrR.le).trans hz.1, hz.2⟩
    rcases h_cond with ⟨h1_lb, h1_ub⟩ | ⟨h2_ub, h2_lb⟩
    · refine Or.inr ⟨fun v ⟨hvP, hvfr⟩ ↦
        norm_le_norm_nonlinOp_of_frontier hT hf hH_cont hH_pos hr hvP (hfr_norm hvfr) h1_lb,
        fun v ⟨hvP, hvfr⟩ ↦ norm_nonlinOp_le_norm_of_frontier hT hf hH_cont hH_pos hR₂_pos hvP
          (hfr_norm hvfr) h_nn_R (by rwa [heq_R])⟩
    · refine Or.inl ⟨fun v ⟨hvP, hvfr⟩ ↦
        norm_nonlinOp_le_norm_of_frontier hT hf hH_cont hH_pos hr hvP (hfr_norm hvfr)
          (fun x hx y hy z hz ↦ h_nonneg x ⟨hx.1, hx.2.trans hrR₂⟩ y ⟨hy.1, hy.2.trans hrR₂⟩
            z ⟨hz.1, hz.2.trans hrR₂⟩) h2_ub,
        fun v ⟨hvP, hvfr⟩ ↦ norm_le_norm_nonlinOp_of_frontier hT hf hH_cont hH_pos hR₂_pos hvP
          (hfr_norm hvfr) (by rwa [heq_R])⟩
  obtain ⟨v₀, ⟨hv₀P, hv₀_cl, hv₀_n1⟩, hv₀_fix, -⟩ :=
    kranoselskii_fixedPoint_open (isProperConvexCone_coneP hl.le hL)
      (exists_ne_zero_mem_coneP hT hlL hL) Metric.isOpen_ball Metric.isOpen_ball
      (Metric.mem_ball_self hr) (Metric.ball_subset_ball hrR₂) Metric.isBounded_ball hmaps
      (isCompletelyContinuousOn_nonlinOp hT.le f hf m M H hH_cont _) hbd
  let σ₀ := nonlinRHS T f m M hT.le v₀
  let v : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, H t s * σ₀ s
  obtain ⟨hv_w21, hv_ae, hv_bc1, hv_bc2⟩ :=
    isLinearSolW21_iff.mp (hH_sol σ₀ (integrableOn_nonlinRHS hT.le hf m M v₀))
  have hv_eq {t : ℝ} (ht : t ∈ symInterval T) : v t = extendIcc hT.le v₀ t := by
    rw [extendIcc_of_symInterval hT.le v₀ ht, ← hv₀_fix]; rfl
  have hv_norm_le : ‖v₀‖ ≤ (L / l) * R :=
    mem_closedBall_zero_iff.mp (Metric.closure_ball_subset_closedBall hv₀_cl)
  have hv_norm_ge : r ≤ ‖v₀‖ := by rwa [Metric.mem_ball, dist_zero_right, not_lt] at hv₀_n1
  refine ⟨v, isNonlinearBVPSol_iff.mpr ⟨hv_w21, ?_, hv_bc1.symm, hv_bc2⟩, fun t ht ↦ ?_⟩
  · filter_upwards [hv_ae, ae_restrict_mem (measurableSet_symInterval T)] with t ht_der ht_s
    have heq_rhs : σ₀ t - m * v (-t) - M * v (piecewiseArg t) =
        f t (v t) (v (-t)) (v (piecewiseArg t)) := by
      dsimp only [σ₀, nonlinRHS]
      rw [hv_eq ht_s, hv_eq (neg_mem_symInterval ht_s),
        hv_eq (piecewiseArg_mem_symInterval hT.le ht_s)]
      ring
    rwa [heq_rhs] at ht_der
  · rw [hv_eq ht]
    have hm := extendIcc_mem_Icc_of_coneP hT.le hv₀P ht
    exact ⟨(mul_le_mul_of_nonneg_left hv_norm_ge (div_nonneg hl.le hL.le)).trans hm.1,
      hm.2.trans hv_norm_le⟩

/-- Existence of a negative periodic solution `-(L/l) * R ≤ v(t) ≤ -(l/L) * r` on `I = [-T, T]`
for the nonlinear problem `(nolinear2)` when `H_{m, M} > 0` on `I × I` via the change of variable
`v̂(t) = -v(t)` (Corollary `\ref{coaburrida}`). -/
theorem exists_neg_nonlinearBVPSol {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : IsCaratheodoryFun T f)
    {m M : ℝ} {H : ℝ → ℝ → ℝ} (hH : IsGreensKernelTot1 T m M H)
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (h_nonpos : ∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ∀ y ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ∀ᵐ t ∂volume.restrict (symInterval T), f t x y z + m * y + M * z ≤ 0)
    (h_cond :
      ((∀ x ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ y ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ z ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            f t x y z + m * y + M * z ≤ (greensMax T H / (2 * T * greensMin T H ^ 2)) * x) ∧
        (∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ y ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (1 / (2 * T * greensMax T H)) * x ≤ f t x y z + m * y + M * z)) ∨
      ((∀ x ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ y ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ z ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (1 / (2 * T * greensMax T H)) * x ≤ f t x y z + m * y + M * z) ∧
        (∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ y ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            f t x y z + m * y + M * z ≤ (greensMax T H / (2 * T * greensMin T H ^ 2)) * x))) :
    ∃ v : ℝ → ℝ, IsNonlinearBVPSol T f v ∧
      ∀ t ∈ symInterval T,
        -(greensMax T H / greensMin T H) * R ≤ v t ∧
          v t ≤ -(greensMin T H / greensMax T H) * r := by
  let fHat : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y z ↦ -f t (-x) (-y) (-z)
  have hf_orig := (isCaratheodoryFun_def T f).mp hf
  have hfHat : IsCaratheodoryFun T fHat := by
    rw [isCaratheodoryFun_def]
    refine ⟨fun t x y z ↦ by simp only [fHat, hf_orig.1], ?_,
      fun x y z ↦ (hf_orig.2.2.1 (-x) (-y) (-z)).neg, fun R₀ hR₀ ↦ ?_⟩
    · filter_upwards [hf_orig.2.1] with t ht
      exact (ht.comp ((continuous_fst.neg).prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
        (continuous_snd.comp continuous_snd).neg))).neg
    · obtain ⟨h, hh_int, hh_bd⟩ := hf_orig.2.2.2 R₀ hR₀
      refine ⟨h, hh_int, ?_⟩
      filter_upwards [hh_bd] with t ht x y z hx hy hz
      simp only [fHat, abs_neg]
      exact ht (-x) (-y) (-z) (by simpa using hx) (by simpa using hy) (by simpa using hz)
  have hneg_Icc {a b x : ℝ} (hx : x ∈ Icc a b) : -x ∈ Icc (-b) (-a) :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hflip {a b c : ℝ}
      (ho : ∀ x ∈ Icc (-b) (-a), ∀ y ∈ Icc (-b) (-a), ∀ z ∈ Icc (-b) (-a),
        ∀ᵐ t ∂volume.restrict (symInterval T), f t x y z + m * y + M * z ≤ c * x) :
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
        ∀ᵐ t ∂volume.restrict (symInterval T), c * x ≤ fHat t x y z + m * y + M * z := by
    intro x hx y hy z hz
    filter_upwards [ho (-x) (hneg_Icc hx) (-y) (hneg_Icc hy) (-z) (hneg_Icc hz)] with t ht
    dsimp only [fHat]; linarith
  have hflip_rev {a b c : ℝ}
      (ho : ∀ x ∈ Icc (-b) (-a), ∀ y ∈ Icc (-b) (-a), ∀ z ∈ Icc (-b) (-a),
        ∀ᵐ t ∂volume.restrict (symInterval T), c * x ≤ f t x y z + m * y + M * z) :
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
        ∀ᵐ t ∂volume.restrict (symInterval T), fHat t x y z + m * y + M * z ≤ c * x := by
    intro x hx y hy z hz
    filter_upwards [ho (-x) (hneg_Icc hx) (-y) (hneg_Icc hy) (-z) (hneg_Icc hz)] with t ht
    dsimp only [fHat]; linarith
  obtain ⟨u, hu_sol, hu_bd⟩ := exists_pos_nonlinearBVPSol hT hfHat hH hH_pos hr hrR
    (by simpa [zero_mul] using hflip (c := 0) (by simpa [neg_mul, zero_mul] using h_nonpos))
    (by rcases h_cond with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hflip (by simpa [neg_mul] using h1),
            hflip_rev (by simpa [neg_mul] using h2)⟩
        · exact Or.inr ⟨hflip_rev (by simpa [neg_mul] using h1),
            hflip (by simpa [neg_mul] using h2)⟩)
  obtain ⟨hu_w21, hu_ae, hu_bc1, hu_bc2⟩ := isNonlinearBVPSol_iff.mp hu_sol
  obtain ⟨hu_cd, hu_ac⟩ := isW21On_iff.mp hu_w21
  let v : ℝ → ℝ := fun t ↦ -u t
  have hderiv_v : deriv v = fun t ↦ -deriv u t := by ext t; simp [v]
  refine ⟨v, isNonlinearBVPSol_iff.mpr
      ⟨isW21On_iff.mpr ⟨hu_cd.neg, by rw [hderiv_v]; exact hu_ac.neg⟩,
        ?_, by simp [v, hu_bc1], by simp [hderiv_v, hu_bc2]⟩, fun t ht ↦ ?_⟩
  · filter_upwards [hu_ae] with t ht
    rw [hderiv_v]; convert ht.neg using 1; simp [fHat, v]
  · obtain ⟨hlo, hhi⟩ := hu_bd t ht
    dsimp only [v]; rw [neg_mul, neg_mul]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2601_13291
