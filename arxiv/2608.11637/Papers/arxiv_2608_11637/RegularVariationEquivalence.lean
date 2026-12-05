module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.Auxiliary

import PaperLib.Probability.LevyProcess.ConvSemigroup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Moments.Determinacy

/-!
# Regular Variation Equivalence and Pareto Lévy Process Non-Vacuity Witness

Formalizes Proposition 3.3 (`\label{lem.ConditionEquivalence,eqn.30111}`, lines 959–1052) of
`arXiv:2608.11637` under standard Lean axioms, together with a concrete Pareto pure-jump centered
Lévy process jointly witnessing `IsCenteredLevyProcess`, `SatisfiesMainCondition`, and the regular
variation hypothesis of Corollary 1.4.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Proposition 3.3: Regular Variation Equivalence -/

private lemma levy_Ioi_lt_top {ν : Measure ℝ} (hν : IsLevyMeasure ν) {x : ℝ} (hx : 0 < x) :
    ν (Ioi x) < ∞ :=
  (measure_mono fun y hy ↦ by
    change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (hx.trans hy)]; exact hy.le).trans_lt
    (hν.measure_norm_ge_lt_top hx)

private lemma measurable_levy_Ioc_Ici {ν : Measure ℝ} (hν : IsLevyMeasure ν) {δ : ℝ}
    (hδ : 0 < δ) : Measurable (fun x : ℝ ↦ if 1 ≤ x then ν.real (Ioc x (x + δ)) else 0) := by
  let F : ℝ → ℝ := fun t ↦ ν.real (Ioc 1 t)
  have hF_mono : Monotone F := fun a b hab ↦ by
    dsimp only [F]
    rcases le_or_gt b 1 with hb1 | hb1
    · rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (by linarith)]
    · rcases le_or_gt a 1 with ha1 | ha1
      · rw [Ioc_eq_empty (by linarith), measureReal_empty]; exact measureReal_nonneg
      · exact measureReal_mono (Ioc_subset_Ioc_right hab)
          (ne_top_of_le_ne_top (levy_Ioi_lt_top hν zero_lt_one).ne
            (measure_mono Ioc_subset_Ioi_self))
  have hF_meas : Measurable F := hF_mono.measurable
  have heq : (fun x : ℝ ↦ if 1 ≤ x then ν.real (Ioc x (x + δ)) else 0) =
      fun x : ℝ ↦ if 1 ≤ x then F (x + δ) - F x else 0 := by
    ext x; split_ifs with hx
    · have hfin1 : ν (Ioc 1 x) ≠ ∞ :=
        ne_top_of_le_ne_top (levy_Ioi_lt_top hν zero_lt_one).ne (measure_mono Ioc_subset_Ioi_self)
      have hfin2 : ν (Ioc x (x + δ)) ≠ ∞ :=
        ne_top_of_le_ne_top (levy_Ioi_lt_top hν (zero_lt_one.trans_le hx)).ne
          (measure_mono Ioc_subset_Ioi_self)
      have hadd : F (x + δ) = F x + ν.real (Ioc x (x + δ)) := by
        dsimp only [F]
        rw [← Ioc_union_Ioc_eq_Ioc hx (by linarith),
          measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfin1 hfin2]
      linarith
    · rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ici ((hF_meas.comp (measurable_id.add_const δ)).sub hF_meas)
    measurable_const

private lemma levy_Ioi_eq_tsum_Ioc {ν : Measure ℝ} (hν : IsLevyMeasure ν) {δ : ℝ} (hδ : 0 < δ)
    {x : ℝ} (hx : 0 < x) :
    ν.real (Ioi x) = ∑' k : ℕ, ν.real (Ioc (x + (k : ℝ) * δ) (x + (k : ℝ) * δ + δ)) ∧
      Summable (fun k : ℕ ↦ ν.real (Ioc (x + (k : ℝ) * δ) (x + (k : ℝ) * δ + δ))) := by
  let A (k : ℕ) : Set ℝ := Ioc (x + (k : ℝ) * δ) (x + (k : ℝ) * δ + δ)
  have hu : Ioi x = ⋃ k : ℕ, A k := by
    ext y; simp only [mem_Ioi, mem_iUnion, mem_Ioc, A]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hk.1⟩
    have hq : 0 < (y - x) / δ := div_pos (sub_pos.mpr hy) hδ
    have hcast : ((⌈(y - x) / δ⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈(y - x) / δ⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.mpr hq)
    refine ⟨⌈(y - x) / δ⌉₊ - 1, ?_, ?_⟩
    · have h1 : ((⌈(y - x) / δ⌉₊ - 1 : ℕ) : ℝ) < (y - x) / δ := by
        linarith [Nat.ceil_lt_add_one hq.le]
      linarith [(lt_div_iff₀ hδ).mp h1]
    · linarith [(div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans_eq hcast.symm)]
  have hd : Pairwise fun j k ↦ Disjoint (A j) (A k) := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact Ioc_disjoint_Ioc_of_le (by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith)
    · exact (Ioc_disjoint_Ioc_of_le (by
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith)).symm
  have hm : ν (Ioi x) = ∑' k : ℕ, ν (A k) := by
    rw [hu, measure_iUnion hd fun _ ↦ measurableSet_Ioc]
  have hfin : ∑' k : ℕ, ν (A k) ≠ ∞ := hm ▸ (levy_Ioi_lt_top hν hx).ne
  refine ⟨?_, ENNReal.summable_toReal hfin⟩
  simpa only [measureReal_def, hm] using ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)

private lemma riemann_sum_rpow_bounds {α M h : ℝ} (hα : 1 < α) (hM : 0 < M) (hh : 0 < h) :
    let N := ⌊M / h⌋₊
    let S := h * ∑ k ∈ Finset.range (N + 1), (1 + (k : ℝ) * h) ^ (-α - 1)
    |S - (1 - (1 + M) ^ (-α)) / α| ≤ h := by
  intro N S
  let φ : ℝ → ℝ := fun s ↦ (1 + s) ^ (-α - 1)
  have hφ_nn : ∀ s ≥ 0, 0 ≤ φ s := fun s hs ↦ Real.rpow_nonneg (by linarith) _
  have hφ_ant : AntitoneOn φ (Ici 0) := fun a ha b _ hab ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp ha]) (by linarith) (by linarith)
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
      fun s hs ↦ Or.inl (by linarith [mem_Ici.mp hs])
  have hint_fn (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable φ volume a b :=
    (hφ_cont.mono fun s hs ↦ by rw [uIcc_of_le hab] at hs; exact ha.trans hs.1).intervalIntegrable
  have hcell (k : ℕ) :
      h * φ (((k + 1 : ℕ) : ℝ) * h) ≤ ∫ s in (k : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, φ s ∧
      ∫ s in (k : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, φ s ≤ h * φ ((k : ℝ) * h) := by
    have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hlen : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
    have hint := hint_fn _ _ hk0 hle
    refine ⟨?_, ?_⟩
    · have hm := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        fun s hs ↦ hφ_ant (hk0.trans hs.1) (mem_Ici.mpr (by positivity)) hs.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at hm
    · have hm := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
        fun s hs ↦ hφ_ant hk0 (mem_Ici.mpr (hk0.trans hs.1)) hs.1
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at hm
  have hsum_int (m : ℕ) :
      ∑ k ∈ Finset.range m, ∫ s in (k : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, φ s =
        ∫ s in (0 : ℝ)..(m : ℝ) * h, φ s := by
    simpa only [Nat.cast_zero, zero_mul] using intervalIntegral.sum_integral_adjacent_intervals
      (f := φ) (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) * h) (n := m) fun k _ ↦
        hint_fn _ _ (mul_nonneg (Nat.cast_nonneg k) hh.le) (by push_cast; nlinarith)
  have hI_val : ∫ s in (0 : ℝ)..M, φ s = (1 - (1 + M) ^ (-α)) / α := by
    have hα0 : α ≠ 0 := by linarith
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) M,
        HasDerivAt (fun u : ℝ ↦ -(1 + u) ^ (-α) / α) (φ s) s := fun s hs ↦ by
      rw [uIcc_of_le hM.le] at hs
      have hd := (((hasDerivAt_id' s).const_add 1).rpow_const
        (Or.inl (by linarith [hs.1] : (1 + s) ≠ 0)) (p := -α)).neg.div_const α
      exact hd.congr_deriv (by dsimp only [φ]; field_simp [hα0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_fn 0 M le_rfl hM.le)]
    simp only [add_zero, Real.one_rpow]; field_simp [hα0]; ring
  have hN_le : (N : ℝ) * h ≤ M := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hM.le hh.le))
  have hN_gt : M < ((N + 1 : ℕ) : ℝ) * h := by
    push_cast; exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (M / h))
  have hI_lo : (∫ s in (0 : ℝ)..M, φ s) ≤ S :=
    (intervalIntegral.integral_mono_interval le_rfl hM.le hN_gt.le
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hφ_nn s hs.1.le)
      (hint_fn 0 (((N + 1 : ℕ) : ℝ) * h) le_rfl (by positivity))).trans (by
      rw [← hsum_int (N + 1)]
      exact (Finset.sum_le_sum fun k _ ↦ (hcell k).2).trans_eq (Finset.mul_sum _ _ _).symm)
  have hI_hi : S ≤ (∫ s in (0 : ℝ)..M, φ s) + h := by
    have hS_split : S = h + ∑ k ∈ Finset.range N, h * φ (((k + 1 : ℕ) : ℝ) * h) := by
      dsimp only [S]; rw [Finset.mul_sum, Finset.sum_range_succ']; simp [φ, add_comm]
    have h1 : (∑ k ∈ Finset.range N, h * φ (((k + 1 : ℕ) : ℝ) * h)) ≤
        ∫ s in (0 : ℝ)..M, φ s :=
      ((Finset.sum_le_sum fun k _ ↦ (hcell k).1).trans_eq (hsum_int N)).trans
        (intervalIntegral.integral_mono_interval le_rfl (mul_nonneg (Nat.cast_nonneg N) hh.le)
          hN_le ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hφ_nn s hs.1.le)
          (hint_fn 0 M le_rfl hM.le))
    linarith
  rw [← hI_val, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma potter_tail_rpow_bound {β M h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hhM : h ≤ M / 2) (K : ℕ) :
    let N := ⌊M / h⌋₊
    ∑ m ∈ Finset.range K, h * (1 + ((N + 1 + m : ℕ) : ℝ) * h) ^ (-β - 1) ≤
      (1 + M / 2) ^ (-β) / β := by
  intro N
  let F : ℕ → ℝ := fun m ↦ (1 + ((N + m : ℕ) : ℝ) * h) ^ (-β) / β
  have hstep (m : ℕ) : h * (1 + ((N + 1 + m : ℕ) : ℝ) * h) ^ (-β - 1) ≤ F m - F (m + 1) := by
    let a : ℝ := ((N + m : ℕ) : ℝ) * h; let b : ℝ := ((N + m + 1 : ℕ) : ℝ) * h
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg (N + m)) hh.le
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith
    have hba : b - a = h := by dsimp only [a, b]; push_cast; ring
    let ψ : ℝ → ℝ := fun s ↦ (1 + s) ^ (-β - 1)
    have hψ_cont : ContinuousOn ψ (Ici 0) :=
      ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        fun s hs ↦ Or.inl (by linarith [mem_Ici.mp hs])
    have hint : IntervalIntegrable ψ volume a b :=
      (hψ_cont.mono fun s hs ↦ by
        rw [uIcc_of_le hab] at hs; exact ha0.trans hs.1).intervalIntegrable
    have hmono : h * ψ b ≤ ∫ s in a..b, ψ s := by
      have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
        fun s hs ↦ show ψ b ≤ ψ s from
          Real.rpow_le_rpow_of_nonpos (by linarith [ha0, hs.1]) (by linarith [hs.2]) (by linarith)
      rwa [intervalIntegral.integral_const, smul_eq_mul, hba] at hm
    have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ -(1 + u) ^ (-β) / β) (ψ s) s :=
      fun s hs ↦ by
        rw [uIcc_of_le hab] at hs
        have hd := (((hasDerivAt_id' s).const_add 1).rpow_const
          (Or.inl (by linarith [ha0, hs.1] : (1 + s) ≠ 0)) (p := -β)).neg.div_const β
        exact hd.congr_deriv (by dsimp only [ψ]; field_simp [hβ.ne'])
    have heq_b : b = ((N + 1 + m : ℕ) : ℝ) * h := by dsimp only [b]; push_cast; ring
    have heq_F : (-(1 + b) ^ (-β) / β) - (-(1 + a) ^ (-β) / β) = F m - F (m + 1) := by
      dsimp only [F, a, b]; rw [show N + (m + 1) = N + m + 1 by omega]; ring
    rw [← heq_b]
    exact hmono.trans_eq
      ((intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).trans heq_F)
  have hsum_le : ∑ m ∈ Finset.range K, h * (1 + ((N + 1 + m : ℕ) : ℝ) * h) ^ (-β - 1) ≤
      F 0 - F K :=
    (Finset.sum_le_sum fun m _ ↦ hstep m).trans_eq (Finset.sum_range_sub' F K)
  have hFK : 0 ≤ F K := by dsimp only [F]; positivity
  have hMN : M / 2 ≤ (N : ℝ) * h := by
    have hlt : M < ((N + 1 : ℕ) : ℝ) * h := by
      push_cast; exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (M / h))
    push_cast at hlt; linarith
  have hF0 : F 0 ≤ (1 + M / 2) ^ (-β) / β := by
    dsimp only [F]; rw [Nat.add_zero]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hβ.le
  linarith

/-- Pointwise fixed-span equivalence (Proposition 3.3): for a Lévy measure $\nu$, $\alpha > 1$,
and fixed $\delta > 0$,
$x \mapsto \nu((x, x + \delta])_{\mathbb{R}} \in \mathrm{RV}_{-\alpha - 1}^\infty$ if and only if
$\overline{\nu}(x) = \nu((x, \infty))_{\mathbb{R}} \in \mathrm{RV}_{-\alpha}^\infty$ and
$\nu((x, x + \delta])_{\mathbb{R}} \sim \alpha \cdot (\overline{\nu}(x) / x) \cdot \delta$. -/
theorem prop_ConditionEquivalence_of_pos {ν : Measure ℝ} (hν : IsLevyMeasure ν) {α δ : ℝ}
    (hα : 1 < α) (hδ : 0 < δ) :
    IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) (-α - 1) ↔
      IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioi x)) (-α) ∧
        (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) ~[atTop]
          (fun x : ℝ ↦ α * (ν.real (Ioi x) / x) * δ) := by
  let g : ℝ → ℝ := fun x ↦ ν.real (Ioc x (x + δ))
  have hα0 : 0 < α := zero_lt_one.trans hα
  constructor
  · intro hg
    let g₁ : ℝ → ℝ := fun x ↦ if 1 ≤ x then g x else 0
    have hg₁_meas : Measurable g₁ := measurable_levy_Ioc_Ici hν hδ
    have hg₁_eq : g₁ =ᶠ[atTop] g :=
      (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hg₁ : IsRegularlyVarying g₁ (-α - 1) := hg.congr hg₁_eq.symm
    have hQ_lim : Tendsto (fun x : ℝ ↦ δ * ν.real (Ioi x) / (x * g x)) atTop (𝓝 (1 / α)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let β : ℝ := α / 2
      have hβ : 0 < β := half_pos hα0
      obtain ⟨A, hA, T, hT, hg₁_pos, hpot⟩ := hg₁.hasPotterBound hg₁_meas β hβ
      have hlim_M1 : Tendsto (fun M : ℝ ↦ (1 + M) ^ (-α) / α) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hα0 |>.comp
          (tendsto_const_nhds.add_atTop tendsto_id)).div_const α
      have hlim_M2 : Tendsto (fun M : ℝ ↦ (A / β) * (1 + M / 2) ^ (-β)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hβ |>.comp
          (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const two_pos))).const_mul (A / β)
      obtain ⟨M, ⟨hM1, hM2⟩, hM_ge1⟩ :=
        (((hlim_M1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and
          (hlim_M2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).and
          (eventually_ge_atTop (1 : ℝ))).exists
      have hM : 0 < M := zero_lt_one.trans_le hM_ge1
      have hε₀ : 0 < (ε / 4) / (M + 1) := by positivity
      have huct := Metric.tendstoUniformlyOn_iff.mp
        (hg₁.tendstoUniformlyOn_div hg₁_meas (a := 1) (b := 1 + M) zero_lt_one)
        ((ε / 4) / (M + 1)) hε₀
      obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp huct
      let X : ℝ := max (max T 1) (max X₁ (max (2 * δ / M) (max δ (4 * δ / ε + 1))))
      refine ⟨X, fun x hx ↦ ?_⟩
      have hxL := (le_max_left _ _).trans hx
      have hxR := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      have hxT : T ≤ x := (le_max_left _ _).trans hxL
      have hx1 : 1 ≤ x := (le_max_right _ _).trans hxL
      have hxX₁ : X₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      have hx0 : 0 < x := zero_lt_one.trans_le hx1
      have hh0 : 0 < δ / x := div_pos hδ hx0
      have hh_le_1 : δ / x ≤ 1 :=
        (div_le_one hx0).mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hxR))
      have hh_le_M : δ / x ≤ M / 2 := by
        rw [div_le_iff₀ hx0, div_mul_eq_mul_div, le_div_iff₀ two_pos]
        nlinarith [(div_le_iff₀ hM).mp ((le_max_left _ _).trans hxR)]
      have hh_lt_ε : δ / x < ε / 4 := by
        rw [div_lt_iff₀ hx0]
        have h1 : 4 * δ / ε < x := by
          linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hxR)]
        nlinarith [(div_lt_iff₀ hε).mp h1]
      have hgx_pos : 0 < g x := by simpa [g₁, hx1] using hg₁_pos x hxT
      obtain ⟨hIoi, hsum_g⟩ := levy_Ioi_eq_tsum_Ioc hν hδ hx0
      have hsum_ratio : Summable (fun k : ℕ ↦ (δ / x) * (g (x + (k : ℝ) * δ) / g x)) :=
        ((hsum_g.congr fun k ↦ by dsimp only [g]).div_const (g x)).mul_left (δ / x)
      have hQ_eq : δ * ν.real (Ioi x) / (x * g x) =
          ∑' k : ℕ, (δ / x) * (g (x + (k : ℝ) * δ) / g x) := by
        rw [hIoi, div_eq_mul_inv, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by dsimp only [g]; rw [add_assoc]; ring
      let N : ℕ := ⌊M / (δ / x)⌋₊
      have hQ_split : δ * ν.real (Ioi x) / (x * g x) =
          (δ / x) * ∑ k ∈ Finset.range (N + 1), g (x + (k : ℝ) * δ) / g x +
            ∑' m : ℕ, (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x) := by
        rw [hQ_eq, ← hsum_ratio.sum_add_tsum_nat_add (N + 1), Finset.mul_sum]
        congr 1; refine tsum_congr fun m ↦ ?_; rw [Nat.add_comm m (N + 1)]
      let S : ℝ := (δ / x) * ∑ k ∈ Finset.range (N + 1), (1 + (k : ℝ) * (δ / x)) ^ (-α - 1)
      have h_head : |(δ / x) * ∑ k ∈ Finset.range (N + 1), g (x + (k : ℝ) * δ) / g x - S| ≤
          ε / 4 := by
        have hdiff : (δ / x) * ∑ k ∈ Finset.range (N + 1), g (x + (k : ℝ) * δ) / g x - S =
            (δ / x) * ∑ k ∈ Finset.range (N + 1),
              (g (x + (k : ℝ) * δ) / g x - (1 + (k : ℝ) * (δ / x)) ^ (-α - 1)) := by
          dsimp only [S]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hk_bd : ∀ k ∈ Finset.range (N + 1),
            |g (x + (k : ℝ) * δ) / g x - (1 + (k : ℝ) * (δ / x)) ^ (-α - 1)| ≤
              (ε / 4) / (M + 1) := by
          intro k hk
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hk_le_M : (k : ℝ) * (δ / x) ≤ M :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hh0.le).trans
              ((le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hM.le hh0.le)))
          let c : ℝ := 1 + (k : ℝ) * (δ / x)
          have hc1 : 1 ≤ c := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh0.le)
          have hc_mem : c ∈ Icc 1 (1 + M) := ⟨hc1, by linarith⟩
          have hcx : c * x = x + (k : ℝ) * δ := by
            dsimp only [c]; field_simp [hx0.ne']
          have hcx1 : 1 ≤ c * x := hx1.trans (le_mul_of_one_le_left hx0.le hc1)
          have hd := hX₁ x hxX₁ c hc_mem
          dsimp only [g₁] at hd
          rw [Real.dist_eq, abs_sub_comm, hcx, ite_eq_left_iff.mpr fun h ↦ absurd (hcx ▸ hcx1) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hx1 h] at hd
          exact hd.le
        have hlen : (δ / x) * ((N + 1 : ℕ) : ℝ) ≤ M + 1 := by
          have hN_le : (N : ℝ) * (δ / x) ≤ M :=
            (le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hM.le hh0.le))
          push_cast; nlinarith
        rw [hdiff, abs_mul, abs_of_pos hh0]
        calc (δ / x) * |∑ k ∈ Finset.range (N + 1),
                (g (x + (k : ℝ) * δ) / g x - (1 + (k : ℝ) * (δ / x)) ^ (-α - 1))|
            ≤ (δ / x) * ∑ k ∈ Finset.range (N + 1),
                |g (x + (k : ℝ) * δ) / g x - (1 + (k : ℝ) * (δ / x)) ^ (-α - 1)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh0.le
          _ ≤ (δ / x) * ∑ _ ∈ Finset.range (N + 1), ((ε / 4) / (M + 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_bd) hh0.le
          _ = ((δ / x) * ((N + 1 : ℕ) : ℝ)) * ((ε / 4) / (M + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (M + 1) * ((ε / 4) / (M + 1)) :=
              mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = ε / 4 := mul_div_cancel₀ _ (by linarith)
      have h_riemann : |S - (1 - (1 + M) ^ (-α)) / α| < ε / 4 :=
        (riemann_sum_rpow_bounds hα hM hh0).trans_lt hh_lt_ε
      have h_tail_nn : 0 ≤ ∑' m : ℕ, (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x) :=
        tsum_nonneg fun m ↦ mul_nonneg hh0.le (div_nonneg measureReal_nonneg hgx_pos.le)
      have h_tail : ∑' m : ℕ, (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x) < ε / 4 := by
        have hterm (m : ℕ) :
            (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x) ≤
              A * ((δ / x) * (1 + ((N + 1 + m : ℕ) : ℝ) * (δ / x)) ^ (-β - 1)) := by
          let y : ℝ := x + ((N + 1 + m : ℕ) : ℝ) * δ
          have hyx : x ≤ y := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
          have hpot_xy := hpot x hxT y (hxT.trans hyx)
          dsimp only [g₁] at hpot_xy
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hx1.trans hyx) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hx1 h] at hpot_xy
          have hyx_ge1 : 1 ≤ y / x := (one_le_div hx0).mpr hyx
          have hmax : max ((y / x) ^ β) ((y / x) ^ (-β)) = (y / x) ^ β :=
            max_rpow_eq_of_one_le hyx_ge1 hβ
          have hyx_eq : y / x = 1 + ((N + 1 + m : ℕ) : ℝ) * (δ / x) := by
            dsimp only [y]; field_simp [hx0.ne']
          have hrpow : (y / x) ^ (-α - 1) * (y / x) ^ β = (y / x) ^ (-β - 1) := by
            rw [← Real.rpow_add (zero_lt_one.trans_le hyx_ge1)]; congr 1; dsimp only [β]; ring
          rw [hmax, mul_assoc, hrpow, hyx_eq] at hpot_xy
          exact (mul_le_mul_of_nonneg_left hpot_xy hh0.le).trans_eq (by ring)
        have hsum_tail :
            Summable (fun m : ℕ ↦ (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x)) :=
          (summable_nat_add_iff (N + 1)).mpr hsum_ratio |>.congr fun m ↦ by
            rw [Nat.add_comm m (N + 1)]
        have hle_bd : ∑' m : ℕ, (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x) ≤
            (A / β) * (1 + M / 2) ^ (-β) := by
          refine hsum_tail.tsum_le_of_sum_range_le fun K ↦ ?_
          calc ∑ m ∈ Finset.range K, (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x)
              ≤ ∑ m ∈ Finset.range K,
                  A * ((δ / x) * (1 + ((N + 1 + m : ℕ) : ℝ) * (δ / x)) ^ (-β - 1)) :=
                Finset.sum_le_sum fun m _ ↦ hterm m
            _ = A * ∑ m ∈ Finset.range K,
                  (δ / x) * (1 + ((N + 1 + m : ℕ) : ℝ) * (δ / x)) ^ (-β - 1) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ A * ((1 + M / 2) ^ (-β) / β) :=
                mul_le_mul_of_nonneg_left (potter_tail_rpow_bound hβ hh0 hh_le_M K) hA.le
            _ = (A / β) * (1 + M / 2) ^ (-β) := by ring
        exact hle_bd.trans_lt hM2
      have h_M_tail : |(1 - (1 + M) ^ (-α)) / α - 1 / α| < ε / 4 := by
        rw [show (1 - (1 + M) ^ (-α)) / α - 1 / α = -((1 + M) ^ (-α) / α) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
        exact hM1
      rw [Real.dist_eq, hQ_split]
      let T₁ := (δ / x) * ∑ k ∈ Finset.range (N + 1), g (x + (k : ℝ) * δ) / g x
      let T₂ := ∑' m : ℕ, (δ / x) * (g (x + ((N + 1 + m : ℕ) : ℝ) * δ) / g x)
      let L := (1 - (1 + M) ^ (-α)) / α
      change |(T₁ + T₂) - 1 / α| < ε
      have htri : |(T₁ + T₂) - 1 / α| ≤ |T₁ - S| + |S - L| + |L - 1 / α| + T₂ := by
        rw [show (T₁ + T₂) - 1 / α = (T₁ - S) + (S - L) + (L - 1 / α) + T₂ by ring]
        linarith [abs_add_le ((T₁ - S) + (S - L) + (L - 1 / α)) T₂,
          abs_add_le ((T₁ - S) + (S - L)) (L - 1 / α), abs_add_le (T₁ - S) (S - L),
          (abs_of_nonneg h_tail_nn : |T₂| = T₂)]
      linarith
    have hQ_pos : ∀ᶠ x in atTop, 0 < δ * ν.real (Ioi x) / (x * g x) :=
      hQ_lim.eventually (lt_mem_nhds (by positivity))
    have hIoi_pos : ∀ᶠ x in atTop, 0 < ν.real (Ioi x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hg.eventually_pos, hQ_pos] with x _ _ hQx
      by_contra hle
      have h0 : ν.real (Ioi x) = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      rw [h0, mul_zero, zero_div] at hQx; exact lt_irrefl 0 hQx
    refine ⟨?_, ?_⟩
    · have hsv : IsSlowlyVarying (fun x : ℝ ↦ (δ * ν.real (Ioi x) / (x * g x)) / δ) :=
        IsSlowlyVarying.of_tendsto_nhds (by positivity : 0 < (1 / α) / δ) (hQ_lim.div_const δ)
      simpa [show (0 : ℝ) + (1 + (-α - 1)) = -α by ring] using
        (hsv.isRegularlyVarying.mul ((isRegularlyVarying_rpow 1).mul hg)).congr
          (f₂ := fun x : ℝ ↦ ν.real (Ioi x)) (by
            filter_upwards [eventually_gt_atTop (0 : ℝ), hg.eventually_ne_zero] with x hx hgx
            dsimp only [g]; rw [Real.rpow_one]; field_simp [hδ.ne', hx.ne', hgx])
    · rw [isEquivalent_iff_tendsto_one]
      · have hlim1 : Tendsto (fun x : ℝ ↦ (α * (δ * ν.real (Ioi x) / (x * g x)))⁻¹)
            atTop (𝓝 1) := by
          have h := (hQ_lim.const_mul α).inv₀ (by positivity : α * (1 / α) ≠ 0)
          rwa [mul_one_div_cancel hα0.ne', inv_one] at h
        refine hlim1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ), hg.eventually_ne_zero, hIoi_pos] with
          x hx hgx hIoi
        dsimp only [g, Pi.div_apply]
        field_simp [hα0.ne', hδ.ne', hx.ne', hgx, hIoi.ne']
      · filter_upwards [eventually_gt_atTop (0 : ℝ), hIoi_pos] with x hx hIoi
        exact mul_ne_zero (mul_ne_zero hα0.ne' (div_ne_zero hIoi.ne' hx.ne')) hδ.ne'
  · rintro ⟨hν_rv, heq⟩
    have hprod : IsRegularlyVarying (fun x : ℝ ↦ α * (ν.real (Ioi x) / x) * δ) (-α - 1) := by
      have h := ((isSlowlyVarying_const (mul_pos hα0 hδ)).isRegularlyVarying.mul
        (hν_rv.mul (isRegularlyVarying_rpow (-1)))).congr
        (f₂ := fun x : ℝ ↦ α * (ν.real (Ioi x) / x) * δ) (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
          rw [Real.rpow_neg_one]; ring)
      simpa only [zero_add, ← sub_eq_add_neg] using h
    exact hprod.of_isEquivalent heq

/-- **Proposition 3.3** (`\label{lem.ConditionEquivalence,eqn.30111}`, L959–1052): for a Lévy
measure $\nu$ and $\alpha > 1$, $x \mapsto \nu((x, x + \delta])_{\mathbb{R}} \in
\mathrm{RV}_{-\alpha - 1}^\infty$ for all $\delta > 0$ if and only if
$\overline{\nu} \in \mathrm{RV}_{-\alpha}^\infty$ and
$\nu((x, x + \delta])_{\mathbb{R}} \sim \alpha \cdot (\overline{\nu}(x) / x) \cdot \delta$
for all $\delta > 0$. -/
theorem prop_ConditionEquivalence {ν : Measure ℝ} (hν : IsLevyMeasure ν) {α : ℝ}
    (hα : 1 < α) :
    (∀ δ > (0 : ℝ), IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) (-α - 1)) ↔
      IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioi x)) (-α) ∧
        ∀ δ > (0 : ℝ),
          (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) ~[atTop]
            (fun x : ℝ ↦ α * (ν.real (Ioi x) / x) * δ) :=
  ⟨fun h ↦ ⟨((prop_ConditionEquivalence_of_pos hν hα zero_lt_one).mp (h 1 zero_lt_one)).1,
      fun δ hδ ↦ ((prop_ConditionEquivalence_of_pos hν hα hδ).mp (h δ hδ)).2⟩,
   fun ⟨hν_rv, heq⟩ δ hδ ↦ (prop_ConditionEquivalence_of_pos hν hα hδ).mpr ⟨hν_rv, heq δ hδ⟩⟩

/-! ### 2. Concrete Pareto Lévy Process Non-Vacuity Witness -/

/-- Pareto Lévy measure on $\mathbb{R}$ supported on $(1, \infty)$ with tail exponent
$\gamma > 0$, given by $\nu_\gamma(dx) = \mathbf{1}_{\{x > 1\}} \gamma x^{-\gamma - 1}\,dx$.
-/
def paretoLevyMeasure (γ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ ↦ if 1 < x then ENNReal.ofReal (γ * x ^ (-γ - 1)) else 0)

/-- Defining equation for `paretoLevyMeasure`. -/
theorem paretoLevyMeasure_def (γ : ℝ) :
    paretoLevyMeasure γ =
      volume.withDensity
        (fun x : ℝ ↦ if 1 < x then ENNReal.ofReal (γ * x ^ (-γ - 1)) else 0) := by rfl

private abbrev pDens (x : ℝ) : ℝ≥0∞ := if 1 < x then ENNReal.ofReal (3 * x ^ (-4 : ℝ)) else 0

private lemma paretoLevyMeasure_three_eq : paretoLevyMeasure 3 = volume.withDensity pDens := by
  rw [paretoLevyMeasure_def]
  congr 1; ext x
  by_cases hx : 1 < x <;> simp [pDens, hx, show (-3 - 1 : ℝ) = -4 by norm_num]

private lemma measurable_pDens : Measurable pDens :=
  Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (-4 : ℝ)).const_mul 3))
    measurable_const

private lemma paretoLevyMeasure_Iic_one : paretoLevyMeasure 3 (Iic 1) = 0 := by
  rw [paretoLevyMeasure_three_eq, withDensity_apply _ measurableSet_Iic]
  exact (setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
    simp [pDens, not_lt_of_ge (mem_Iic.mp hx)]).trans lintegral_zero

private lemma paretoLevyMeasure_Ioi_eq {a : ℝ} (ha : 1 ≤ a) :
    paretoLevyMeasure 3 (Ioi a) = ENNReal.ofReal (a ^ (-3 : ℝ)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hint : IntegrableOn (fun x : ℝ ↦ 3 * x ^ (-4 : ℝ)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha0).const_mul 3
  have heval : ∫ x in Ioi a, (3 * x ^ (-4 : ℝ)) = a ^ (-3 : ℝ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha0]; norm_num; ring
  rw [paretoLevyMeasure_three_eq, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun (g := fun x : ℝ ↦ ENNReal.ofReal (3 * x ^ (-4 : ℝ)))
      measurableSet_Ioi fun x hx ↦ by
        dsimp only [pDens]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_lt (mem_Ioi.mp hx)) h],
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg zero_le_three (Real.rpow_nonneg (ha0.trans hx).le _)),
    heval]

private lemma paretoLevyMeasure_univ : paretoLevyMeasure 3 Set.univ = 1 := by
  rw [show (Set.univ : Set ℝ) = Iic 1 ∪ Ioi 1 from Iic_union_Ioi.symm,
    measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, paretoLevyMeasure_Iic_one,
    paretoLevyMeasure_Ioi_eq le_rfl, zero_add, Real.one_rpow, ENNReal.ofReal_one]

/-- `paretoLevyMeasure 3` is a probability measure. -/
scoped instance instIsProbabilityMeasureParetoLevyMeasure :
    IsProbabilityMeasure (paretoLevyMeasure 3) := ⟨paretoLevyMeasure_univ⟩

/-- Canonical probability law on the Poisson random measure space `Measure (ℝ × ℝ)` driven by
intensity `dt ⊗ paretoLevyMeasure 3`. -/
def paretoLaw : Measure (Measure (ℝ × ℝ)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (paretoLevyMeasure 3)).poissonLaw

/-- Defining equation for `paretoLaw`. -/
theorem paretoLaw_def :
    paretoLaw = ((volume.restrict (Ioi (0 : ℝ))).prod (paretoLevyMeasure 3)).poissonLaw := by rfl

/-- `paretoLaw` is a probability measure. -/
scoped instance instIsProbabilityMeasureParetoLaw : IsProbabilityMeasure paretoLaw := by
  rw [paretoLaw_def]; infer_instance

/-- Centered pure-jump Pareto Lévy process $X_t = S_t - \frac{3}{2} t$, where $S_t$ is the
canonical PRM subordinator with Lévy measure `paretoLevyMeasure 3`. -/
def paretoProcess (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  prmSubordinator (paretoLevyMeasure 3) t ω - t * (3 / 2)

/-- Defining equation for `paretoProcess`. -/
theorem paretoProcess_def :
    paretoProcess = fun (t : ℝ) (ω : Measure (ℝ × ℝ)) ↦
      prmSubordinator (paretoLevyMeasure 3) t ω - t * (3 / 2) := by rfl

private lemma paretoLevyMeasure_ae_Ioi_one : ∀ᵐ x ∂(paretoLevyMeasure 3), 1 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 1 < x} = Iic 1 by ext; simp]; exact paretoLevyMeasure_Iic_one

private lemma paretoLevyMeasure_isLevy : IsLevyMeasure (paretoLevyMeasure 3) := by
  refine isLevyMeasure_iff.mpr
    ⟨measure_mono_null (singleton_subset_iff.mpr zero_le_one) paretoLevyMeasure_Iic_one, ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(paretoLevyMeasure 3)
      ≤ ∫⁻ _, 1 ∂(paretoLevyMeasure 3) :=
        lintegral_mono fun _ ↦ ENNReal.ofReal_le_one.mpr (min_le_right _ _)
    _ = 1 := by simp
    _ < ∞ := ENNReal.one_lt_top

private lemma paretoLevyMeasure_isSubordinator :
    IsSubordinatorLevyMeasure (paretoLevyMeasure 3) := by
  refine ⟨⟨paretoLevyMeasure_isLevy,
      measure_mono_null (Iic_subset_Iic.mpr zero_le_one) paretoLevyMeasure_Iic_one⟩, ?_⟩
  rw [Measure.restrict_eq_zero.mpr
    (measure_mono_null (Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self) paretoLevyMeasure_Iic_one),
    lintegral_zero_measure]
  exact ENNReal.zero_lt_top

private lemma paretoLevyMeasure_lintegral_rpow {p : ℝ} (hp : p < 3) :
    ∫⁻ x, ENNReal.ofReal (x ^ p) ∂(paretoLevyMeasure 3) = ENNReal.ofReal (3 / (3 - p)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ 3 * x ^ (p - 4)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 3
  have heval : ∫ x in Ioi (1 : ℝ), (3 * x ^ (p - 4)) = 3 / (3 - p) := by
    have hne : 3 - p ≠ 0 := by linarith
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
      show p - 4 + 1 = -(3 - p) by ring, Real.one_rpow]
    field_simp [hne]
  have hzero : ∀ᵐ x ∂(volume.restrict (Iic (1 : ℝ))),
      (pDens * fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) x = 0 :=
    (ae_restrict_mem measurableSet_Iic).mono fun x hx ↦ by simp [pDens, not_lt_of_ge hx]
  rw [paretoLevyMeasure_three_eq, lintegral_withDensity_eq_lintegral_mul volume measurable_pDens
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ p)),
    ← setLIntegral_univ, show (Set.univ : Set ℝ) = Iic 1 ∪ Ioi 1 from Iic_union_Ioi.symm,
    lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl), lintegral_congr_ae hzero,
    lintegral_zero, zero_add]
  have hcongr : ∫⁻ x in Ioi (1 : ℝ), (pDens * fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) x ∂volume =
      ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (3 * x ^ (p - 4)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only [Pi.mul_apply, pDens]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hx) h,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg zero_le_three (Real.rpow_nonneg (zero_lt_one.trans hx).le _)), heval]

private lemma paretoLevyMeasure_integrable_id :
    Integrable (id : ℝ → ℝ) (paretoLevyMeasure 3) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  change ∫⁻ x : ℝ, ‖x‖ₑ ∂(paretoLevyMeasure 3) < ∞
  have hcongr : (fun x : ℝ ↦ ‖x‖ₑ) =ᵐ[paretoLevyMeasure 3]
      fun x ↦ ENNReal.ofReal (x ^ (1 : ℝ)) :=
    paretoLevyMeasure_ae_Ioi_one.mono fun x hx ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zero_lt_one.trans hx), Real.rpow_one]
  rw [lintegral_congr_ae hcongr, paretoLevyMeasure_lintegral_rpow (p := 1) (by norm_num)]
  exact ENNReal.ofReal_lt_top

private lemma paretoLevyMeasure_integral_id :
    ∫ x : ℝ, x ∂(paretoLevyMeasure 3) = 3 / 2 := by
  have hcongr : (fun x : ℝ ↦ ENNReal.ofReal x) =ᵐ[paretoLevyMeasure 3]
      fun x ↦ ENNReal.ofReal (x ^ (1 : ℝ)) :=
    paretoLevyMeasure_ae_Ioi_one.mono fun x _ ↦ by dsimp only; rw [Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae
      (paretoLevyMeasure_ae_Ioi_one.mono fun _ hx ↦ (zero_lt_one.trans hx).le)
      measurable_id.aestronglyMeasurable, lintegral_congr_ae hcongr,
    paretoLevyMeasure_lintegral_rpow (p := 1) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma paretoLevyMeasure_memLp_two :
    MemLp (id : ℝ → ℝ) 2 (paretoLevyMeasure 3) := by
  refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ x : ℝ, ‖x ^ 2‖ₑ ∂(paretoLevyMeasure 3) < ∞
  have hcongr : (fun x : ℝ ↦ ‖x ^ 2‖ₑ) =ᵐ[paretoLevyMeasure 3]
      fun x ↦ ENNReal.ofReal (x ^ (2 : ℝ)) :=
    paretoLevyMeasure_ae_Ioi_one.mono fun x _ ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg x), Real.rpow_two]
  rw [lintegral_congr_ae hcongr, paretoLevyMeasure_lintegral_rpow (p := 2) (by norm_num)]
  exact ENNReal.ofReal_lt_top

private lemma convPower_pareto_ae_nonneg (n : ℕ) :
    ∀ᵐ x ∂((paretoLevyMeasure 3).convolutionPower n), 0 ≤ x := by
  let ν := paretoLevyMeasure 3
  induction n with
  | zero => rw [Measure.convolutionPower_zero, ae_iff]; simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ', Measure.conv, ae_iff,
      show {a : ℝ | ¬ 0 ≤ a} = Iio 0 by ext; simp,
      Measure.map_apply measurable_add measurableSet_Iio]
    have hsub : {p : ℝ × ℝ | p.1 + p.2 < 0} ⊆ (Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Iio 0) := by
      rintro ⟨a, b⟩ hab; by_contra hmem
      simp only [mem_union, mem_prod, mem_Iio, mem_univ, and_true, true_and, not_or, not_lt]
        at hmem
      linarith [show a + b < 0 from hab]
    have hν0 : ν (Iio 0) = 0 :=
      measure_mono_null (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr zero_le_one))
        paretoLevyMeasure_Iic_one
    have hn0 : ν.convolutionPower n (Iio 0) = 0 :=
      (by dsimp only [ν]; simpa only [not_le] using ae_iff.mp ih :
        ν.convolutionPower n {a | a < 0} = 0)
    refine measure_mono_null hsub (le_antisymm ((measure_union_le _ _).trans_eq ?_) zero_le)
    rw [Measure.prod_prod, Measure.prod_prod, hν0, hn0, zero_mul, mul_zero, add_zero]

private lemma cond_pareto_univ :
    ProbabilityTheory.cond (paretoLevyMeasure 3) Set.univ = paretoLevyMeasure 3 := by
  simp [ProbabilityTheory.cond]

private lemma compoundPoissonSemigroup_pareto_ae_nonneg (t : ℝ≥0) :
    ∀ᵐ x ∂(compoundPoissonSemigroup (paretoLevyMeasure 3) t), 0 ≤ x := by
  rw [ae_iff, compoundPoissonSemigroup_apply_eq_tsum, cond_pareto_univ]
  exact tsum_eq_zero_iff.mpr fun n ↦ by rw [ae_iff.mp (convPower_pareto_ae_nonneg n), mul_zero]

private lemma integral_exp_neg_mul_convPower (n k : ℕ) :
    ∫ x, (if 0 ≤ x then Real.exp (-(n : ℝ) * x) else 0)
        ∂((paretoLevyMeasure 3).convolutionPower k) =
      (∫ x, (if 0 ≤ x then Real.exp (-(n : ℝ) * x) else 0) ∂(paretoLevyMeasure 3)) ^ k := by
  let ν := paretoLevyMeasure 3
  let ψ : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-(n : ℝ) * x) else 0
  have hψ_meas : Measurable ψ := Measurable.ite measurableSet_Ici
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)) measurable_const
  have hψ_bd (x : ℝ) : |ψ x| ≤ 1 := by
    dsimp only [ψ]; split_ifs
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · norm_num
  induction k with
  | zero =>
    rw [Measure.convolutionPower_zero, integral_dirac' ψ 0 hψ_meas.stronglyMeasurable, pow_zero]
    simp [ψ]
  | succ k ih =>
    have hint : Integrable ψ (ν.convolutionPower (k + 1)) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hψ_bd x)
    rw [Measure.convolutionPower_succ'] at hint
    rw [Measure.convolutionPower_succ', integral_conv hint]
    have hinner : ∀ᵐ x ∂ν, (∫ y, ψ (x + y) ∂(ν.convolutionPower k)) =
        ψ x * ∫ y, ψ y ∂(ν.convolutionPower k) := by
      filter_upwards [paretoLevyMeasure_ae_Ioi_one] with x hx
      rw [← integral_const_mul]
      refine integral_congr_ae ((convPower_pareto_ae_nonneg k).mono fun y hy ↦ ?_)
      have hx0 : 0 ≤ x := (zero_lt_one.trans hx).le
      dsimp only [ψ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (add_nonneg hx0 hy) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ← Real.exp_add]
      congr 1; ring
    rw [integral_congr_ae hinner, integral_mul_const, ih, pow_succ']

private lemma map_prmSubordinator_paretoLaw {t : ℝ} (ht : 0 ≤ t) :
    paretoLaw.map (prmSubordinator (paretoLevyMeasure 3) t) =
      compoundPoissonSemigroup (paretoLevyMeasure 3) t.toNNReal := by
  let ν := paretoLevyMeasure 3
  let μ₁ := paretoLaw.map (prmSubordinator ν t)
  let μ₂ := compoundPoissonSemigroup ν t.toNNReal
  let e : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have he_meas : Measurable e := Real.continuous_exp.measurable.comp measurable_neg
  have hprm_meas : Measurable (prmSubordinator ν t) :=
    (isSubordinator_prmSubordinator paretoLevyMeasure_isSubordinator).1.measurable_eval ht
  have hP₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hprm_meas.aemeasurable).mpr
      instIsProbabilityMeasureParetoLaw
  have hP₂ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_compoundPoissonSemigroup ν t.toNNReal
  have hR₁ : IsProbabilityMeasure (μ₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr hP₁
  have hR₂ : IsProbabilityMeasure (μ₂.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr hP₂
  have hμ₁_nn : ∀ᵐ x ∂μ₁, 0 ≤ x :=
    (ae_map_iff hprm_meas.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun ω ↦
      (isSubordinator_prmSubordinator paretoLevyMeasure_isSubordinator).nonneg ω ht)
  have hexp_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
      Integrable (fun u : ℝ ↦ Real.exp (1 * |u|)) (μ.map e) := by
    refine Integrable.of_bound (by fun_prop) (Real.exp 1)
      ((ae_map_iff he_meas.aemeasurable
        (measurableSet_le (by fun_prop) measurable_const)).mpr (hnn.mono fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, one_mul,
      abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  have hmom (n : ℕ) : ∫ u, u ^ n ∂(μ₁.map e) = ∫ u, u ^ n ∂(μ₂.map e) := by
    let ψ : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-(n : ℝ) * x) else 0
    have hψ_meas : Measurable ψ := Measurable.ite measurableSet_Ici
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)) measurable_const
    have hψ_bd (x : ℝ) : |ψ x| ≤ 1 := by
      dsimp only [ψ]; split_ifs
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · norm_num
    have hlhs : ∫ u, u ^ n ∂(μ₁.map e) = Real.exp (t * (∫ x, ψ x ∂ν - 1)) := by
      rw [integral_map he_meas.aemeasurable (by fun_prop),
        integral_map hprm_meas.aemeasurable (by fun_prop),
        show (fun ω ↦ (e (prmSubordinator ν t ω)) ^ n) =
          fun ω ↦ Real.exp (-(n : ℝ) * prmSubordinator ν t ω) by
            ext ω; dsimp only [e]; rw [← Real.exp_nat_mul]; congr 1; ring,
        paretoLaw_def,
        laplace_prmSubordinator paretoLevyMeasure_isSubordinator ht (Nat.cast_nonneg n),
        Measure.restrict_eq_self_of_ae_mem
          (paretoLevyMeasure_ae_Ioi_one.mono fun _ hx ↦ zero_lt_one.trans hx)]
      have hψ_int : Integrable ψ ν := Integrable.of_bound hψ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hψ_bd x)
      have hcongr : (fun x ↦ 1 - Real.exp (-(n : ℝ) * x)) =ᵐ[ν] fun x ↦ 1 - ψ x :=
        paretoLevyMeasure_ae_Ioi_one.mono fun x hx ↦ by
          dsimp only; simp [ψ, (zero_lt_one.trans hx).le]
      rw [integral_congr_ae hcongr, integral_sub (integrable_const 1) hψ_int, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      congr 1; ring
    have hrhs : ∫ u, u ^ n ∂(μ₂.map e) = Real.exp (t * (∫ x, ψ x ∂ν - 1)) := by
      rw [integral_map he_meas.aemeasurable (by fun_prop)]
      have hcongr : (fun x : ℝ ↦ (e x) ^ n) =ᵐ[μ₂] ψ :=
        (compoundPoissonSemigroup_pareto_ae_nonneg t.toNNReal).mono fun x hx ↦ by
          dsimp only [e, ψ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ← Real.exp_nat_mul]
          congr 1; ring
      have hexp_sum : Real.exp (t * ∫ x, ψ x ∂ν) =
          ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * (∫ x, ψ x ∂ν) ^ k := by
        rw [Real.exp_eq_exp_ℝ,
          ← (NormedSpace.expSeries_div_hasSum_exp (t * ∫ x, ψ x ∂ν)).tsum_eq]
        exact tsum_congr fun k ↦ by rw [mul_pow]; ring
      rw [integral_congr_ae hcongr,
        integral_compoundPoissonSemigroup_eq_tsum ν t.toNNReal hψ_meas hψ_bd, cond_pareto_univ]
      dsimp only [ψ] at *
      simp_rw [integral_exp_neg_mul_convPower n]
      rw [probReal_univ, one_mul, Real.coe_toNNReal t ht, ← hexp_sum, ← Real.exp_add]
      congr 1; ring
    exact hlhs.trans hrhs.symm
  have hρ_eq : μ₁.map e = μ₂.map e :=
    TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
      ⟨1, zero_lt_one, hexp_bound hμ₁_nn⟩
      ⟨1, zero_lt_one, hexp_bound (compoundPoissonSemigroup_pareto_ae_nonneg t.toNNReal)⟩ hmom
  ext s hs
  let u : Set ℝ := {y : ℝ | 0 < y ∧ -Real.log y ∈ s}
  have hu : MeasurableSet u :=
    (measurableSet_lt measurable_const measurable_id).inter (hs.preimage Real.measurable_log.neg)
  have hpre : e ⁻¹' u = s := by ext x; simp [u, e, Real.exp_pos]
  rw [← hpre, ← Measure.map_apply he_meas hu, ← Measure.map_apply he_meas hu]
  exact congrArg (fun m ↦ m u) hρ_eq

private lemma compoundPoissonSemigroup_pareto_one :
    compoundPoissonSemigroup (paretoLevyMeasure 3) 1 =
      TauCeti.Probability.compoundPoissonMeasure 1 (paretoLevyMeasure 3) := by
  rw [compoundPoissonSemigroup_def, cond_pareto_univ, paretoLevyMeasure_univ,
    ENNReal.toNNReal_one, one_mul]

/-- The centered Pareto process `paretoProcess` is a centered càdlàg Lévy process with zero
diffusion and Lévy measure `paretoLevyMeasure 3`. -/
theorem isCenteredLevyProcess_paretoProcess :
    IsCenteredLevyProcess paretoLaw paretoProcess 0 (paretoLevyMeasure 3) := by
  let ν := paretoLevyMeasure 3
  have hsub := isSubordinator_prmSubordinator paretoLevyMeasure_isSubordinator
  have hlevy : IsLevyProcess paretoLaw paretoProcess := by
    simpa [paretoProcess_def, paretoLaw_def, sub_eq_add_neg, smul_eq_mul] using
      isLevyProcess_add_mul_const hsub.isLevyProcess (-(3 / 2 : ℝ))
  have hmin_int : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν :=
    paretoLevyMeasure_integrable_id.congr (paretoLevyMeasure_ae_Ioi_one.mono fun y hy ↦ by
      dsimp only; rw [id_eq, abs_of_pos (zero_lt_one.trans hy), min_eq_left (by nlinarith)])
  have hmap1 : paretoLaw.map (prmSubordinator ν 1) = compoundPoissonSemigroup ν 1 := by
    simpa using map_prmSubordinator_paretoLaw zero_le_one
  have hcp1_mean : ∫ x : ℝ, x ∂(compoundPoissonSemigroup ν 1) = 3 / 2 := by
    rw [compoundPoissonSemigroup_pareto_one,
      TauCeti.Probability.integral_id_compoundPoissonMeasure 1,
      NNReal.coe_one, one_smul, paretoLevyMeasure_integral_id]
  have hprm1_meas : Measurable (prmSubordinator ν 1) :=
    hsub.isLevyProcess.measurable_eval zero_le_one
  have hprm1_int : Integrable (prmSubordinator ν 1) paretoLaw :=
    (integrable_map_measure (f := prmSubordinator ν 1) (g := id)
      measurable_id.aestronglyMeasurable hprm1_meas.aemeasurable).mp
      (hmap1 ▸ compoundPoissonSemigroup_pareto_one ▸
        TauCeti.Probability.integrable_id_compoundPoissonMeasure
          paretoLevyMeasure_integrable_id 1)
  have hprm1_mean : ∫ ω, prmSubordinator ν 1 ω ∂paretoLaw = 3 / 2 := by
    rw [← hcp1_mean, ← hmap1]
    exact (integral_map hprm1_meas.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hint_one : Integrable (paretoProcess 1) paretoLaw := by
    rw [show paretoProcess 1 = fun ω ↦ prmSubordinator ν 1 ω - 3 / 2 by
      ext ω; simp [paretoProcess_def, ν]]
    exact hprm1_int.sub (integrable_const (3 / 2 : ℝ))
  have hmean_one : ∫ ω, paretoProcess 1 ω ∂paretoLaw = 0 := by
    simp only [paretoProcess_def, one_mul]
    rw [integral_sub hprm1_int (integrable_const (3 / 2 : ℝ)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hprm1_mean, sub_self]
  refine isCenteredLevyProcess_iff.mpr
    ⟨hlevy, le_rfl, paretoLevyMeasure_isLevy, hmin_int, hint_one, hmean_one, fun t ht z ↦ ?_⟩
  have hprmt_meas : Measurable (prmSubordinator ν t) := hsub.isLevyProcess.measurable_eval ht
  have hchar_sub : ∫ ω, Complex.exp ((z * prmSubordinator ν t ω : ℝ) * Complex.I) ∂paretoLaw =
      Complex.exp ((t : ℂ) * ∫ y, (Complex.exp ((z * y : ℝ) * Complex.I) - 1) ∂ν) := by
    have heq_char : ∫ ω, Complex.exp ((z * prmSubordinator ν t ω : ℝ) * Complex.I) ∂paretoLaw =
        charFun (paretoLaw.map (prmSubordinator ν t)) z := by
      rw [MeasureTheory.charFun_apply_real, integral_map hprmt_meas.aemeasurable (by fun_prop)]
      congr 1; ext ω; push_cast; ring_nf
    rw [heq_char, map_prmSubordinator_paretoLaw ht, charFun_compoundPoissonSemigroup,
      Real.coe_toNNReal t ht]
    congr 3
  have hlin_int : Integrable (fun y : ℝ ↦ ((z * y : ℝ) : ℂ) * Complex.I) ν :=
    ((paretoLevyMeasure_integrable_id.ofReal).const_mul ((z : ℂ) * Complex.I)).congr
      (ae_of_all _ fun y ↦ by
        change ((z : ℂ) * Complex.I) * (y : ℂ) = ((z * y : ℝ) : ℂ) * Complex.I
        push_cast; ring)
  have hexp_int : Integrable (fun y : ℝ ↦ Complex.exp ((z * y : ℝ) * Complex.I) - 1) ν :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun y ↦
      (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
  have hlin_val : ∫ y, ((z * y : ℝ) : ℂ) * Complex.I ∂ν =
      ((z * (3 / 2) : ℝ) : ℂ) * Complex.I := by
    rw [show (fun y : ℝ ↦ ((z * y : ℝ) : ℂ) * Complex.I) =
        fun y : ℝ ↦ (((z : ℂ) * Complex.I) * (y : ℂ)) by ext y; push_cast; ring,
      integral_const_mul, show ∫ y : ℝ, (y : ℂ) ∂ν = ((∫ y : ℝ, y ∂ν : ℝ) : ℂ) from
        integral_ofReal, paretoLevyMeasure_integral_id]
    push_cast; ring
  have hexp_shift : (fun ω ↦ Complex.exp ((z * paretoProcess t ω : ℝ) * Complex.I)) =
      fun ω ↦ Complex.exp (-((t * (3 / 2) * z : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((z * prmSubordinator ν t ω : ℝ) * Complex.I) := by
    ext ω; simp only [paretoProcess_def, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_shift, integral_const_mul, hchar_sub, ← Complex.exp_add,
    integral_sub hexp_int hlin_int, hlin_val]
  congr 1; push_cast; ring

private lemma paretoLevyMeasure_Ioc_eq {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    (paretoLevyMeasure 3).real (Ioc x (x + δ)) = x ^ (-3 : ℝ) - (x + δ) ^ (-3 : ℝ) := by
  have hu : Ioc x (x + δ) ∪ Ioi (x + δ) = Ioi x := by
    simpa [min_eq_left (by linarith : x ≤ x + δ)] using Ioc_union_Ioi (le_max_right x (x + δ))
  have hadd : (paretoLevyMeasure 3).real (Ioi x) =
      (paretoLevyMeasure 3).real (Ioc x (x + δ)) + (paretoLevyMeasure 3).real (Ioi (x + δ)) := by
    rw [← hu, measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (measure_ne_top _ _) (measure_ne_top _ _)]
  have h1 : (paretoLevyMeasure 3).real (Ioi x) = x ^ (-3 : ℝ) := by
    rw [measureReal_def, paretoLevyMeasure_Ioi_eq hx,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  have h2 : (paretoLevyMeasure 3).real (Ioi (x + δ)) = (x + δ) ^ (-3 : ℝ) := by
    rw [measureReal_def, paretoLevyMeasure_Ioi_eq (by linarith),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
  linarith

private lemma paretoLevyMeasure_Ioc_isEquivalent {δ : ℝ} (hδ : 0 < δ) :
    (fun x : ℝ ↦ (paretoLevyMeasure 3).real (Ioc x (x + δ))) ~[atTop]
      (fun x : ℝ ↦ (3 * δ) * x ^ (-4 : ℝ)) := by
  rw [isEquivalent_iff_tendsto_one]
  · have h0 : Tendsto (fun x : ℝ ↦ δ * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul δ
    have hnum : Tendsto (fun x : ℝ ↦ 3 + 3 * (δ * x⁻¹) + (δ * x⁻¹) ^ 2) atTop (𝓝 3) := by
      simpa using ((tendsto_const_nhds (x := (3 : ℝ))).add (h0.const_mul 3)).add (h0.pow 2)
    have hden : Tendsto (fun x : ℝ ↦ 3 * (1 + δ * x⁻¹) ^ 3) atTop (𝓝 3) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 3).const_mul 3
    have hlim : Tendsto ((fun x : ℝ ↦ 3 + 3 * (δ * x⁻¹) + (δ * x⁻¹) ^ 2) /
        fun x : ℝ ↦ 3 * (1 + δ * x⁻¹) ^ 3) atTop (𝓝 1) := by
      simpa using hnum.div hden (by norm_num)
    refine hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hxd0 : 0 < x + δ := by linarith
    have hrp {a : ℝ} (ha : 0 ≤ a) {k : ℕ} : a ^ (-(k : ℝ)) = (a ^ k)⁻¹ := by
      rw [Real.rpow_neg ha, Real.rpow_natCast]
    dsimp only [Pi.div_apply]
    rw [paretoLevyMeasure_Ioc_eq hx hδ, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, hrp hx0.le, hrp hxd0.le, hrp hx0.le]
    field_simp [hx0.ne', hxd0.ne', hδ.ne']; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hx (-4)).ne'

/-- Regular variation of the Pareto Lévy measure local window mass
$x \mapsto \nu_3((x, x + \delta]) \in \mathrm{RV}_{-4}^\infty$ for every $\delta > 0$,
witnessing the hypothesis of Corollary 1.4. -/
theorem isRegularlyVarying_paretoLevyMeasure_Ioc {δ : ℝ} (hδ : 0 < δ) :
    IsRegularlyVarying (fun x : ℝ ↦ (paretoLevyMeasure 3).real (Ioc x (x + δ))) (-3 - 1) := by
  have hrv : IsRegularlyVarying (fun x : ℝ ↦ (3 * δ) * x ^ (-4 : ℝ)) (-3 - 1) := by
    have h := (isSlowlyVarying_const (by positivity : 0 < 3 * δ)).isRegularlyVarying.mul
      (isRegularlyVarying_rpow (-4 : ℝ))
    simpa [show (-3 - 1 : ℝ) = -4 by norm_num] using h
  exact hrv.of_isEquivalent (paretoLevyMeasure_Ioc_isEquivalent hδ)

/-- Concrete intended-domain non-vacuity witness: the centered Pareto Lévy process
`paretoProcess` with $\alpha = 2$ and `paretoLevyMeasure 3` admits a normalized scale
$b \in \mathrm{RV}_1^\infty$ jointly satisfying `SatisfiesMainCondition`. -/
theorem exists_satisfiesMainCondition_paretoProcess :
    ∃ b : ℝ → ℝ, IsNormalizedScale b ∧ IsRegularlyVarying b 1 ∧
      SatisfiesMainCondition paretoLaw paretoProcess 2 b (paretoLevyMeasure 3) := by
  let ν := paretoLevyMeasure 3
  have hα : (2 : ℝ) ∈ Ioc (1 : ℝ) 2 := ⟨one_lt_two, le_rfl⟩
  obtain ⟨b, hbn, hbrv, hbs⟩ :=
    exists_fluctuationScale_of_centeredLevy isCenteredLevyProcess_paretoProcess hα
  have hprm1_meas : Measurable (prmSubordinator ν 1) :=
    (isSubordinator_prmSubordinator paretoLevyMeasure_isSubordinator).1.measurable_eval
      zero_le_one
  have hmap1 : paretoLaw.map (prmSubordinator ν 1) = compoundPoissonSemigroup ν 1 := by
    simpa using map_prmSubordinator_paretoLaw zero_le_one
  have hprm1_sq_int : Integrable (fun ω ↦ (prmSubordinator ν 1 ω) ^ 2) paretoLaw :=
    (integrable_map_measure (f := prmSubordinator ν 1) (g := fun x : ℝ ↦ x ^ 2)
      (by fun_prop) hprm1_meas.aemeasurable).mp (hmap1 ▸ compoundPoissonSemigroup_pareto_one ▸
        (TauCeti.Probability.memLp_two_id_compoundPoissonMeasure
          paretoLevyMeasure_memLp_two 1).integrable_sq)
  have hproc1_meas : Measurable (paretoProcess 1) :=
    isCenteredLevyProcess_paretoProcess.isLevyProcess.measurable_eval zero_le_one
  have hpos_mom : Integrable (fun ω ↦ (max (paretoProcess 1 ω) 0) ^ (2 : ℝ)) paretoLaw := by
    refine hprm1_sq_int.mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    have hprm_nn : 0 ≤ prmSubordinator ν 1 ω :=
      (isSubordinator_prmSubordinator paretoLevyMeasure_isSubordinator).nonneg ω zero_le_one
    rw [paretoProcess_def]; dsimp only
    rw [one_mul, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hprm_nn) 2
  have hloc : SatisfiesLocalHeavyTail ν 2 b := satisfiesLocalHeavyTail_iff.mpr fun δ hδ ↦ by
    have heq := paretoLevyMeasure_Ioc_isEquivalent hδ
    refine ⟨?_, Or.inr (((isRegularlyVarying_rpow 2).mul
        (isRegularlyVarying_paretoLevyMeasure_Ioc hδ)).isORegularlyVarying), ?_⟩
    · have had_base : IsAlmostDecreasing (fun x : ℝ ↦ (3 * δ) * (max x 1) ^ (-4 : ℝ)) :=
        (isAlmostDecreasing_max_rpow_neg (by norm_num : (0 : ℝ) < 4)).const_mul
          (by positivity : 0 < 3 * δ)
      exact had_base.of_isEquivalent (fun _ _ ↦ measureReal_nonneg)
        (heq.congr_right ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by simp [max_eq_left hx]))
    · have hlim_zero : Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-b x) (b x),
          ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0) := by
        rw [ENNReal.tendsto_nhds_zero]; intro ε hε
        rcases eq_or_ne ε ∞ with rfl | hε_top
        · exact Eventually.of_forall fun _ ↦ le_top
        let ε' : ℝ := ε.toReal
        have hε' : 0 < ε' := ENNReal.toReal_pos hε.ne' hε_top
        let h : ℝ → ℝ := fun x ↦ ν.real (Ioc x (x + δ)) / ((3 * δ) * x ^ (-4 : ℝ))
        have hh_lim : Tendsto h atTop (𝓝 1) := (isEquivalent_iff_tendsto_one
          (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
            mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hx (-4)).ne')).mp heq
        let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.1 / p.2.1) * p.2.2 ^ (-4 : ℝ)
        have hF_cont : ContinuousAt F (1, 1, 1) := by dsimp only [F]; fun_prop (disch := norm_num)
        obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hF_cont ε' hε'
        let η' := min η (1 / 2)
        have hη' : 0 < η' := lt_min hη (by norm_num)
        obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hh_lim.eventually (Metric.ball_mem_nhds 1 hη'))
        obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
          (hbs.tendsto_div_id_zero.eventually (Iio_mem_nhds hη'))
        filter_upwards [eventually_ge_atTop (max 1 (max (2 * max X₁ 0) X₂))] with x hx
        have hxX₁ : 2 * max X₁ 0 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
        have hxX₂ : X₂ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
        have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
        have hX₁_half : X₁ ≤ x / 2 := (le_max_left X₁ 0).trans (by linarith)
        have hbx_div : b x / x < η' := hX₂ x hxX₂
        have hbx_half : b x ≤ x / 2 := by
          linarith [(div_lt_iff₀ hx0).mp (hbx_div.trans_le (min_le_right _ _))]
        have hh_x : dist (h x) 1 < η :=
          (hX₁ x (hX₁_half.trans (by linarith))).trans_le (min_le_left _ _)
        have hh_x_pos : 0 < h x := by
          have h1 := (hX₁ x (hX₁_half.trans (by linarith))).trans_le (min_le_right _ _)
          rw [Real.dist_eq, abs_lt] at h1; linarith
        refine iSup₂_le fun y hy ↦ ?_
        have hy_abs : |y| ≤ b x := abs_le.mpr hy
        have hxy0 : 0 < x - y := by linarith [(abs_le.mp hy_abs).2]
        have hh_xy : dist (h (x - y)) 1 < η :=
          (hX₁ (x - y) (hX₁_half.trans (by linarith [(abs_le.mp hy_abs).2]))).trans_le
            (min_le_left _ _)
        have hr_dist : dist ((x - y) / x) 1 < η := by
          rw [Real.dist_eq, show (x - y) / x - 1 = -(y / x) by field_simp [hx0.ne']; ring,
            abs_neg, abs_div, abs_of_pos hx0]
          exact ((div_le_div_of_nonneg_right hy_abs hx0.le).trans_lt hbx_div).trans_le
            (min_le_left _ _)
        have hF_dist : dist (F (h (x - y), h x, (x - y) / x)) (F (1, 1, 1)) < ε' :=
          hη_ball (by rw [Prod.dist_eq, Prod.dist_eq]; exact max_lt hh_xy (max_lt hh_x hr_dist))
        have hF_eq : F (h (x - y), h x, (x - y) / x) =
            ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by
          dsimp only [F, h]
          have hgx_ne : ν.real (Ioc x (x + δ)) ≠ 0 := fun h0 ↦ by
            have h1 : h x = 0 := by dsimp only [h]; rw [h0, zero_div]
            linarith
          rw [Real.div_rpow hxy0.le hx0.le (-4)]
          field_simp [(by positivity : (3 : ℝ) * δ ≠ 0),
            (Real.rpow_pos_of_pos hx0 (-4)).ne', (Real.rpow_pos_of_pos hxy0 (-4)).ne', hgx_ne]
        rw [show F (1, 1, 1) = 1 by simp [F], hF_eq, Real.dist_eq] at hF_dist
        rw [Real.eNorm_eq_ofReal_abs,
          show ε = ENNReal.ofReal ε' from (ENNReal.ofReal_toReal hε_top).symm]
        exact ENNReal.ofReal_le_ofReal hF_dist.le
      exact hlim_zero.limsup_eq
  exact ⟨b, hbn, hbrv, satisfiesMainCondition_iff.mpr ⟨hα, hpos_mom, hbs, hloc⟩⟩

end Papers.arxiv_2608_11637
