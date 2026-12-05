module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Locally bipartite
   subgraphs via multicolor Ramsey numbers", arXiv:2608.02522v2, https://arxiv.org/abs/2608.02522v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_02522.RecursiveAmplification

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Superexponential Multicolor Ramsey Lower Bounds for Odd Cycles

This module formalizes, under standard Lean axioms, the asymptotic analysis of the recursive
block-palette amplification parameters, the inductive upper bound on the inverse odd-cycle
color-complexity function $a_r(n)$, and the resulting superexponential multicolor Ramsey lower
bounds for odd-cycle families $\mathcal{O}_p = \{C_3, C_5, \dots, C_{2p+1}\}$ and individual odd
cycles $C_{2p+1}$.

## Main declarations

- **Stage color parameter and parameter/size/iterated-logarithm asymptotics**:
  `stageColorParam`, `stageColorParam_def`, `tendsto_coverCoordParam_div`,
  `tendsto_stageColorParam_div`, `tendsto_log_amplificationOrder_div_stageColorParam_mul_log`,
  `tendsto_log_amplificationOrder_div`, `tendsto_iteratedLog_two_amplificationOrder_div`,
  `tendsto_stageColorParam_div_log_div_iteratedLog_two`, `tendsto_log_amplificationOrder_div_pred`,
  `tendsto_iteratedLog_amplificationOrder_div`.
- **Inductive inverse color-complexity bound**:
  `eventually_minOddCycleFreeColors_le`, `minOddCycleFreeColors_le_div_iteratedLog`.
- **Multicolor odd-cycle Ramsey lower bounds**:
  `oddCycleFamilyRamsey_gt_iteratedLog_rpow`,
  `oddCycleFamilyRamsey_eventually_ge_iteratedLog_rpow_sub_littleO`,
  `oddCycleRamsey_gt_iteratedLog_rpow`,
  `oddCycleRamsey_eventually_ge_iteratedLog_rpow_sub_littleO`.

## Source correspondence

Corresponds to `general.tex`:
- Section 1 (`\label{thm:ramsey}`): multicolor Ramsey lower bounds
  $R_k(\mathcal{O}_p) \ge (\log^{(p-1)} k)^{k/3 - o(k)}$ and
  $R_k(C_{2p+1}) \ge (\log^{(p-1)} k)^{k/3 - o(k)}$ (`oddCycleFamilyRamsey_gt_iteratedLog_rpow`,
  `oddCycleFamilyRamsey_eventually_ge_iteratedLog_rpow_sub_littleO`,
  `oddCycleRamsey_gt_iteratedLog_rpow`,
  `oddCycleRamsey_eventually_ge_iteratedLog_rpow_sub_littleO`).
- Section 3.2 (`\label{eq:parameter-asymptotics}`, `\label{eq:size-asymptotics}`,
  `\label{eq:color-asymptotics}`, `\label{eq:log-transfer}`): asymptotic limits for $s$, $M_H$,
  $\log N_H$, $\log^{(2)} N_H$, $\log N_H / \log N_{H-1}$, and $\log^{(i+1)} N_H / \log^{(i)} H$.
- Section 3.2 (`\label{eq:color-complexity}`): inductive upper bound
  $a_r(n) \le (3 + o(1)) \frac{\log n}{\log^{(r+1)} n}$ (`eventually_minOddCycleFreeColors_le`,
  `minOddCycleFreeColors_le_div_iteratedLog`).
-/

public section

open scoped Asymptotics Topology

namespace Papers.arxiv_2608_02522

/-! ### 1. General Iterated-Logarithm and Ceiling/Floor Asymptotic Helpers -/

section AsymptoticHelpers

private lemma tendsto_pow_atTop_of_atTop {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Filter.Tendsto u l Filter.atTop) :
    ∀ k : ℕ, k ≠ 0 → Filter.Tendsto (fun x ↦ u x ^ k) l Filter.atTop
  | 0, hk => (hk rfl).elim
  | 1, _ => by simpa only [pow_one] using hu
  | k + 2, _ => by
    simp_rw [pow_succ _ (k + 1)]
    exact (tendsto_pow_atTop_of_atTop hu (k + 1) (Nat.succ_ne_zero k)).atTop_mul_atTop₀ hu

private lemma tendsto_iteratedLog_atTop (i : ℕ) :
    Filter.Tendsto (Real.log^[i]) Filter.atTop Filter.atTop := by
  induction i with
  | zero => exact Filter.tendsto_id
  | succ i ih =>
    rw [Function.iterate_succ']
    exact Real.tendsto_log_atTop.comp ih

private lemma tendsto_iteratedLog_natCast_atTop (i : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log^[i] (n : ℝ)) Filter.atTop Filter.atTop :=
  (tendsto_iteratedLog_atTop i).comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_iteratedLog_natCast_atTop 1)
  refine h0.congr fun n ↦ ?_
  simp [Function.comp_apply]

private lemma eventually_iteratedLog_le_self (d : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log^[d] x ≤ x := by
  induction d with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  | succ d ih =>
    filter_upwards [ih, (tendsto_iteratedLog_atTop d).eventually_ge_atTop 0] with x hle h0
    rw [Function.iterate_succ_apply']
    exact (Real.log_le_self h0).trans hle

private lemma tendsto_ceil_div_one {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Filter.Tendsto u l Filter.atTop) :
    Filter.Tendsto (fun x ↦ (Nat.ceil (u x) : ℝ) / u x) l (nhds 1) := by
  have h1 : Filter.Tendsto (fun x ↦ 1 + (1 : ℝ) / u x) l (nhds 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 0] with x hx
    exact (one_le_div hx).mpr (Nat.le_ceil (u x))
  · filter_upwards [hu.eventually_gt_atTop 0] with x hx
    rw [div_le_iff₀ hx, add_mul, one_mul, div_mul_cancel₀ 1 hx.ne']
    exact (Nat.ceil_lt_add_one hx.le).le

private lemma tendsto_floor_div_one {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Filter.Tendsto u l Filter.atTop) :
    Filter.Tendsto (fun x ↦ (Nat.floor (u x) : ℝ) / u x) l (nhds 1) := by
  have h1 : Filter.Tendsto (fun x ↦ 1 - (1 : ℝ) / u x) l (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 0] with x hx
    rw [le_div_iff₀ hx, sub_mul, one_mul, div_mul_cancel₀ 1 hx.ne', sub_le_iff_le_add]
    exact (Nat.lt_floor_add_one (u x)).le
  · filter_upwards [hu.eventually_gt_atTop 0] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

private lemma tendsto_floor_atTop {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Filter.Tendsto u l Filter.atTop) :
    Filter.Tendsto (fun x ↦ Nat.floor (u x)) l Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hu.eventually_ge_atTop (b : ℝ)] with x hx
  exact Nat.le_floor hx

private lemma tendsto_atTop_of_tendsto_div_pos {α : Type*} {l : Filter α} {u v : α → ℝ} {c : ℝ}
    (hv : Filter.Tendsto v l Filter.atTop)
    (huv : Filter.Tendsto (fun x ↦ u x / v x) l (nhds c)) (hc : 0 < c) :
    Filter.Tendsto u l Filter.atTop := by
  refine Filter.tendsto_atTop_mono' l ?_ (Filter.Tendsto.const_mul_atTop (half_pos hc) hv)
  filter_upwards [hv.eventually_gt_atTop 0,
    huv.eventually (lt_mem_nhds (half_lt_self hc))] with x hvx huvx
  exact ((lt_div_iff₀ hvx).mp huvx).le

private lemma tendsto_log_div_log_of_tendsto_div_pos {α : Type*} {l : Filter α} {u v : α → ℝ}
    {c : ℝ} (hv : Filter.Tendsto v l Filter.atTop)
    (huv : Filter.Tendsto (fun x ↦ u x / v x) l (nhds c)) (hc : 0 < c) :
    Filter.Tendsto (fun x ↦ Real.log (u x) / Real.log (v x)) l (nhds 1) := by
  have hu : Filter.Tendsto u l Filter.atTop := tendsto_atTop_of_tendsto_div_pos hv huv hc
  have hq : Filter.Tendsto (fun x ↦ Real.log (u x / v x) / Real.log (v x) + 1) l (nhds 1) := by
    simpa only [zero_add, Function.comp_apply] using
      ((huv.log hc.ne').div_atTop (Real.tendsto_log_atTop.comp hv)).add
        (tendsto_const_nhds (x := (1 : ℝ)))
  refine hq.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 1] with x hux hvx
  have hv0 : 0 < v x := zero_lt_one.trans hvx
  have hlogv : Real.log (v x) ≠ 0 := (Real.log_pos hvx).ne'
  have hdiv_ne : u x / v x ≠ 0 := (div_pos hux hv0).ne'
  have hlog_u : Real.log (u x) = Real.log (u x / v x) + Real.log (v x) := by
    rw [← Real.log_mul hdiv_ne hv0.ne', div_mul_cancel₀ (u x) hv0.ne']
  rw [hlog_u, add_div, div_self hlogv]

private lemma tendsto_iteratedLog_succ_div_of_tendsto_div_pos {α : Type*} {l : Filter α}
    {u v : α → ℝ} {c : ℝ} (hv : Filter.Tendsto v l Filter.atTop)
    (huv : Filter.Tendsto (fun x ↦ u x / v x) l (nhds c)) (hc : 0 < c) (j : ℕ) :
    Filter.Tendsto
      (fun x ↦ Real.log^[j + 1] (u x) / Real.log^[j + 1] (v x)) l (nhds 1) := by
  induction j with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_one] using
      tendsto_log_div_log_of_tendsto_div_pos hv huv hc
  | succ j ih =>
    simp only [Function.iterate_succ_apply' Real.log (j + 1)]
    exact tendsto_log_div_log_of_tendsto_div_pos
      ((tendsto_iteratedLog_atTop (j + 1)).comp hv) ih zero_lt_one

private lemma tendsto_iteratedLog_div_of_tendsto_one {α : Type*} {l : Filter α} {u v : α → ℝ}
    (hv : Filter.Tendsto v l Filter.atTop)
    (huv : Filter.Tendsto (fun x ↦ u x / v x) l (nhds 1)) (m : ℕ) :
    Filter.Tendsto (fun x ↦ Real.log^[m] (u x) / Real.log^[m] (v x)) l (nhds 1) := by
  cases m with
  | zero => simpa only [Function.iterate_zero_apply] using huv
  | succ j => exact tendsto_iteratedLog_succ_div_of_tendsto_div_pos hv huv zero_lt_one j

end AsymptoticHelpers

/-! ### 2. Stage Color Parameter and Parameter / Size / Logarithm Asymptotics -/

section ParameterAsymptotics

/-- The primary stage color parameter $M_H = H t$, where $t = s \lceil \log H \rceil$ is
`paletteCardParam H`. -/
noncomputable def stageColorParam (H : ℕ) : ℕ :=
  H * paletteCardParam H

/-- Definitional unfolding of `stageColorParam`. -/
theorem stageColorParam_def (H : ℕ) :
    stageColorParam H = H * paletteCardParam H := by
  rfl

private lemma tendsto_natCast_mul_log_atTop :
    Filter.Tendsto (fun H : ℕ ↦ (H : ℝ) * Real.log H) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_iteratedLog_natCast_atTop 1)

private lemma tendsto_coverBlockParam_div :
    Filter.Tendsto
      (fun H : ℕ ↦ (coverBlockParam H : ℝ) / ((H : ℝ) * Real.log H))
      Filter.atTop (nhds 2) := by
  have h2 : Filter.Tendsto (fun H : ℕ ↦ 2 * ((H : ℝ) * Real.log H)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_mul_log_atTop
  have hceil : Filter.Tendsto
      (fun H : ℕ ↦ (coverBlockParam H : ℝ) / (2 * ((H : ℝ) * Real.log H)))
      Filter.atTop (nhds 1) := by
    simpa only [coverBlockParam_def, mul_assoc] using tendsto_ceil_div_one h2
  have hmul : Filter.Tendsto
      (fun H : ℕ ↦ 2 * ((coverBlockParam H : ℝ) / (2 * ((H : ℝ) * Real.log H))))
      Filter.atTop (nhds 2) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := (2 : ℝ))).mul hceil
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with H hH
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog0 : Real.log (H : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < H))).ne'
  field_simp

/-- Asymptotic growth of `coverCoordParam`:
`coverCoordParam H / (H ^ 2 * (log H) ^ 2) → 4` as `H → ∞`. -/
theorem tendsto_coverCoordParam_div :
    Filter.Tendsto
      (fun H : ℕ ↦ (coverCoordParam H : ℝ) / ((H : ℝ) ^ 2 * (Real.log H) ^ 2))
      Filter.atTop (nhds 4) := by
  let q : ℕ → ℝ := fun H ↦ (coverBlockParam H : ℝ) / ((H : ℝ) * Real.log H)
  let invD : ℕ → ℝ := fun H ↦ (1 : ℝ) / ((H : ℝ) * Real.log H)
  have hinvD : Filter.Tendsto invD Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_mul_log_atTop
  have hcomb : Filter.Tendsto
      (fun H : ℕ ↦ q H ^ 2 + q H * invD H + invD H ^ 2) Filter.atTop (nhds 4) := by
    have hlim : ((2 : ℝ) ^ 2 + 2 * 0 + 0 ^ 2) = 4 := by norm_num
    rw [← hlim]
    exact ((tendsto_coverBlockParam_div.pow 2).add (tendsto_coverBlockParam_div.mul hinvD)).add
      (hinvD.pow 2)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with H hH
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog0 : Real.log (H : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < H))).ne'
  dsimp only [q, invD]
  rw [coverCoordParam_def]
  push_cast
  field_simp

/-- Asymptotic growth of `stageColorParam`:
`stageColorParam H / (H ^ 3 * (log H) ^ 3) → 4` as `H → ∞`. -/
theorem tendsto_stageColorParam_div :
    Filter.Tendsto
      (fun H : ℕ ↦ (stageColorParam H : ℝ) / ((H : ℝ) ^ 3 * (Real.log H) ^ 3))
      Filter.atTop (nhds 4) := by
  have hceil : Filter.Tendsto
      (fun H : ℕ ↦ (Nat.ceil (Real.log (H : ℝ)) : ℝ) / Real.log (H : ℝ))
      Filter.atTop (nhds 1) :=
    tendsto_ceil_div_one (tendsto_iteratedLog_natCast_atTop 1)
  have hprod : Filter.Tendsto
      (fun H : ℕ ↦
        ((coverCoordParam H : ℝ) / ((H : ℝ) ^ 2 * (Real.log H) ^ 2)) *
          ((Nat.ceil (Real.log (H : ℝ)) : ℝ) / Real.log (H : ℝ)))
      Filter.atTop (nhds 4) := by
    simpa only [mul_one] using tendsto_coverCoordParam_div.mul hceil
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with H hH
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog0 : Real.log (H : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < H))).ne'
  rw [stageColorParam_def, paletteCardParam_def]
  push_cast
  field_simp

private lemma tendsto_log_factorial_div :
    Filter.Tendsto
      (fun H : ℕ ↦ Real.log (H.factorial : ℝ) / ((H : ℝ) * Real.log H))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun H : ℕ ↦ 1 - (1 : ℝ) / Real.log H) Filter.atTop (nhds 1) := by
    simpa only [sub_zero, Function.iterate_one] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_iteratedLog_natCast_atTop 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with H hH
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    have hfac_pos : (0 : ℝ) < (H.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos H)
    have hexp_bound := Real.pow_div_factorial_le_exp (H : ℝ) hH_pos.le H
    have hdiv_le : (H : ℝ) ^ H / Real.exp (H : ℝ) ≤ (H.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      exact ((div_le_iff₀ hfac_pos).mp hexp_bound).trans_eq (mul_comm _ _)
    have hlog_le : (H : ℝ) * Real.log H - (H : ℝ) ≤ Real.log (H.factorial : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hdiv_le
      rwa [Real.log_div (pow_pos hH_pos H).ne' (Real.exp_pos _).ne', Real.log_pow,
        Real.log_exp] at h1
    rw [le_div_iff₀ (mul_pos hH_pos hlog_pos)]
    calc (1 - (1 : ℝ) / Real.log H) * ((H : ℝ) * Real.log H)
        = (H : ℝ) * Real.log H - (H : ℝ) := by field_simp
      _ ≤ Real.log (H.factorial : ℝ) := hlog_le
  · filter_upwards [Filter.eventually_ge_atTop 2] with H hH
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    have hfac_pos : (0 : ℝ) < (H.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos H)
    have hfac_le : (H.factorial : ℝ) ≤ (H : ℝ) ^ H := by exact_mod_cast Nat.factorial_le_pow H
    have hlog_le : Real.log (H.factorial : ℝ) ≤ (H : ℝ) * Real.log H := by
      simpa only [Real.log_pow] using Real.log_le_log hfac_pos hfac_le
    exact (div_le_one (mul_pos hH_pos hlog_pos)).mpr hlog_le

private noncomputable def rawAmplificationReal (H : ℕ) : ℝ :=
  ((Nat.factorial H : ℝ) ^ (paletteCardParam H - coverCoordParam H)) /
    ((coverCoordParam H : ℝ) ^ H *
      (Real.exp 2 * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^ (coverCoordParam H * H))

private lemma tendsto_log_rawAmplificationReal_div :
    Filter.Tendsto
      (fun H : ℕ ↦ Real.log (rawAmplificationReal H) / ((stageColorParam H : ℝ) * Real.log H))
      Filter.atTop (nhds 1) := by
  let L : ℕ → ℝ := fun H ↦ (Nat.ceil (Real.log (H : ℝ)) : ℝ)
  have hL_atTop : Filter.Tendsto L Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun H ↦ Nat.le_ceil (Real.log (H : ℝ)))
      (tendsto_iteratedLog_natCast_atTop 1)
  let term1 : ℕ → ℝ := fun H ↦
    (1 - (1 : ℝ) / L H) * (Real.log (H.factorial : ℝ) / ((H : ℝ) * Real.log H))
  let term2 : ℕ → ℝ := fun H ↦
    Real.log (coverCoordParam H : ℝ) / ((paletteCardParam H : ℝ) * Real.log H)
  let term3 : ℕ → ℝ := fun H ↦
    (2 + 2 * Real.log (L H)) / (L H * Real.log H)
  have hterm1 : Filter.Tendsto term1 Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun H ↦ 1 - (1 : ℝ) / L H) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL_atTop)
    simpa only [mul_one] using hsub.mul tendsto_log_factorial_div
  have hterm2 : Filter.Tendsto term2 Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun H : ℕ ↦ (1 : ℝ) / Real.log H) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_iteratedLog_natCast_atTop 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with H hH
      have hs1 : (1 : ℝ) ≤ (coverCoordParam H : ℝ) :=
        Nat.one_le_cast.mpr (one_le_coverCoordParam H)
      have ht_pos : (0 : ℝ) < (paletteCardParam H : ℝ) :=
        Nat.cast_pos.mpr (one_le_paletteCardParam hH)
      have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
      exact div_nonneg (Real.log_nonneg hs1) (mul_pos ht_pos hlog_pos).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with H hH
      have hs_pos : (0 : ℝ) < (coverCoordParam H : ℝ) :=
        Nat.cast_pos.mpr (one_le_coverCoordParam H)
      have ht_pos : (0 : ℝ) < (paletteCardParam H : ℝ) :=
        Nat.cast_pos.mpr (one_le_paletteCardParam hH)
      have hst : (coverCoordParam H : ℝ) ≤ (paletteCardParam H : ℝ) :=
        Nat.cast_le.mpr (coverCoordParam_le_paletteCardParam hH)
      have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
      have hlogs : Real.log (coverCoordParam H : ℝ) ≤ (paletteCardParam H : ℝ) :=
        (Real.log_le_self hs_pos.le).trans hst
      calc Real.log (coverCoordParam H : ℝ) / ((paletteCardParam H : ℝ) * Real.log H)
          ≤ (paletteCardParam H : ℝ) / ((paletteCardParam H : ℝ) * Real.log H) :=
            div_le_div_of_nonneg_right hlogs (mul_pos ht_pos hlog_pos).le
        _ = (1 : ℝ) / Real.log H := by
            have ht_ne : (paletteCardParam H : ℝ) ≠ 0 := ht_pos.ne'
            field_simp
  have hterm3 : Filter.Tendsto term3 Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun H : ℕ ↦ (4 : ℝ) / Real.log H) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div_atTop (tendsto_iteratedLog_natCast_atTop 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with H hH
      have hL1 : (1 : ℝ) ≤ L H := Nat.one_le_cast.mpr (one_le_ceil_log_of_two_le hH)
      have hlogL : 0 ≤ Real.log (L H) := Real.log_nonneg hL1
      have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
      exact div_nonneg (by linarith) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with H hH
      have hL1 : (1 : ℝ) ≤ L H := Nat.one_le_cast.mpr (one_le_ceil_log_of_two_le hH)
      have hlogL : Real.log (L H) ≤ L H := Real.log_le_self (by positivity)
      have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
      calc (2 + 2 * Real.log (L H)) / (L H * Real.log H)
          ≤ (4 * L H) / (L H * Real.log H) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (4 : ℝ) / Real.log H := by
            have hL_ne : L H ≠ 0 := by linarith
            field_simp
  have hcomb : Filter.Tendsto (fun H ↦ term1 H - term2 H - term3 H) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (hterm1.sub hterm2).sub hterm3
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with H hH
  have hH2 : 2 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hs_pos : (0 : ℝ) < (coverCoordParam H : ℝ) :=
    Nat.cast_pos.mpr (one_le_coverCoordParam H)
  have hL_pos : 0 < L H := Nat.cast_pos.mpr (one_le_ceil_log_of_two_le hH2)
  have ht_eq : (paletteCardParam H : ℝ) = (coverCoordParam H : ℝ) * L H := by
    rw [paletteCardParam_def]; push_cast; rfl
  have hM_eq : (stageColorParam H : ℝ) = (H : ℝ) * ((coverCoordParam H : ℝ) * L H) := by
    rw [stageColorParam_def, Nat.cast_mul, ht_eq]
  have hfac_pos : (0 : ℝ) < (H.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos H)
  have hst : coverCoordParam H ≤ paletteCardParam H := coverCoordParam_le_paletteCardParam hH2
  have hlog_raw :
      Real.log (rawAmplificationReal H) =
        ((paletteCardParam H : ℝ) - (coverCoordParam H : ℝ)) * Real.log (H.factorial : ℝ) -
          (H : ℝ) * Real.log (coverCoordParam H : ℝ) -
          ((coverCoordParam H : ℝ) * (H : ℝ)) * (2 + 2 * Real.log (L H)) := by
    dsimp only [rawAmplificationReal]
    have hnum_ne : ((H.factorial : ℝ) ^ (paletteCardParam H - coverCoordParam H)) ≠ 0 :=
      (pow_pos hfac_pos _).ne'
    have hden1_ne : ((coverCoordParam H : ℝ) ^ H) ≠ 0 := (pow_pos hs_pos H).ne'
    have hbase2_ne : Real.exp 2 * L H ^ 2 ≠ 0 :=
      (mul_pos (Real.exp_pos 2) (sq_pos_of_pos hL_pos)).ne'
    have hden2_ne : (Real.exp 2 * L H ^ 2) ^ (coverCoordParam H * H) ≠ 0 :=
      pow_ne_zero _ hbase2_ne
    rw [Real.log_div hnum_ne (mul_ne_zero hden1_ne hden2_ne),
      Real.log_mul hden1_ne hden2_ne, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (Real.exp_pos 2).ne' (sq_pos_of_pos hL_pos).ne', Real.log_exp, Real.log_pow,
      Nat.cast_sub hst, Nat.cast_mul]
    ring
  dsimp only [term1, term2, term3]
  rw [hlog_raw, hM_eq, ht_eq]
  have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
  have hs_ne : (coverCoordParam H : ℝ) ≠ 0 := hs_pos.ne'
  have hL_ne : L H ≠ 0 := hL_pos.ne'
  have hlog_ne : Real.log (H : ℝ) ≠ 0 := hlog_pos.ne'
  field_simp

private lemma tendsto_rawAmplificationReal_atTop :
    Filter.Tendsto rawAmplificationReal Filter.atTop Filter.atTop := by
  have hMlog_atTop :
      Filter.Tendsto (fun H : ℕ ↦ (stageColorParam H : ℝ) * Real.log H)
        Filter.atTop Filter.atTop := by
    have h3 : Filter.Tendsto (fun H : ℕ ↦ (H : ℝ) ^ 3 * (Real.log H) ^ 3)
        Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_of_atTop tendsto_natCast_atTop_atTop 3 (by decide)).atTop_mul_atTop₀
        (tendsto_pow_atTop_of_atTop (tendsto_iteratedLog_natCast_atTop 1) 3 (by decide))
    have hM : Filter.Tendsto (fun H : ℕ ↦ (stageColorParam H : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_atTop_of_tendsto_div_pos h3 tendsto_stageColorParam_div (by norm_num)
    exact hM.atTop_mul_atTop₀ (tendsto_iteratedLog_natCast_atTop 1)
  have hlog_atTop : Filter.Tendsto (fun H : ℕ ↦ Real.log (rawAmplificationReal H))
      Filter.atTop Filter.atTop :=
    tendsto_atTop_of_tendsto_div_pos hMlog_atTop tendsto_log_rawAmplificationReal_div zero_lt_one
  refine (Real.tendsto_exp_atTop.comp hlog_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with H hH
  have hpos : 0 < rawAmplificationReal H := by
    dsimp only [rawAmplificationReal]
    have hfac : (0 : ℝ) < (H.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos H)
    have hs : (0 : ℝ) < (coverCoordParam H : ℝ) := Nat.cast_pos.mpr (one_le_coverCoordParam H)
    have hL : (0 : ℝ) < (Nat.ceil (Real.log H) : ℝ) :=
      Nat.cast_pos.mpr (one_le_ceil_log_of_two_le (by omega))
    positivity
  exact Real.exp_log hpos

private lemma tendsto_amplificationOrder_atTop :
    Filter.Tendsto amplificationOrder Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [tendsto_rawAmplificationReal_atTop.eventually_ge_atTop (b : ℝ)] with H hH
  rw [amplificationOrder_def]
  exact Nat.cast_le.mp (hH.trans (Nat.le_ceil (rawAmplificationReal H)))

/-- Asymptotic growth of `log (amplificationOrder H)` relative to `stageColorParam H * log H`:
`log (amplificationOrder H) / (stageColorParam H * log H) → 1` as `H → ∞`. -/
theorem tendsto_log_amplificationOrder_div_stageColorParam_mul_log :
    Filter.Tendsto
      (fun H : ℕ ↦ Real.log (amplificationOrder H) / ((stageColorParam H : ℝ) * Real.log H))
      Filter.atTop (nhds 1) := by
  have hceil : Filter.Tendsto
      (fun H : ℕ ↦ (amplificationOrder H : ℝ) / rawAmplificationReal H)
      Filter.atTop (nhds 1) := by
    have hc := tendsto_ceil_div_one tendsto_rawAmplificationReal_atTop
    exact hc.congr fun H ↦ by rw [amplificationOrder_def]; rfl
  have hlog_ratio : Filter.Tendsto
      (fun H : ℕ ↦ Real.log (amplificationOrder H) / Real.log (rawAmplificationReal H))
      Filter.atTop (nhds 1) :=
    tendsto_log_div_log_of_tendsto_div_pos tendsto_rawAmplificationReal_atTop hceil zero_lt_one
  have hprod : Filter.Tendsto
      (fun H : ℕ ↦
        (Real.log (amplificationOrder H) / Real.log (rawAmplificationReal H)) *
          (Real.log (rawAmplificationReal H) / ((stageColorParam H : ℝ) * Real.log H)))
      Filter.atTop (nhds 1) := by
    simpa only [mul_one] using hlog_ratio.mul tendsto_log_rawAmplificationReal_div
  refine hprod.congr' ?_
  filter_upwards [tendsto_rawAmplificationReal_atTop.eventually_gt_atTop 1] with H hH
  have hlog_ne : Real.log (rawAmplificationReal H) ≠ 0 := (Real.log_pos hH).ne'
  field_simp

/-- Explicit asymptotic growth of `log (amplificationOrder H)`:
`log (amplificationOrder H) / (H ^ 3 * (log H) ^ 4) → 4` as `H → ∞`. -/
theorem tendsto_log_amplificationOrder_div :
    Filter.Tendsto
      (fun H : ℕ ↦ Real.log (amplificationOrder H) / ((H : ℝ) ^ 3 * (Real.log H) ^ 4))
      Filter.atTop (nhds 4) := by
  have hprod : Filter.Tendsto
      (fun H : ℕ ↦
        (Real.log (amplificationOrder H) / ((stageColorParam H : ℝ) * Real.log H)) *
          ((stageColorParam H : ℝ) / ((H : ℝ) ^ 3 * (Real.log H) ^ 3)))
      Filter.atTop (nhds 4) := by
    simpa only [one_mul] using
      tendsto_log_amplificationOrder_div_stageColorParam_mul_log.mul tendsto_stageColorParam_div
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with H hH
  have hM_pos : (0 : ℝ) < (stageColorParam H : ℝ) := by
    rw [stageColorParam_def]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (one_le_paletteCardParam hH))
  have hM_ne : (stageColorParam H : ℝ) ≠ 0 := hM_pos.ne'
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (H : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < H))).ne'
  field_simp

/-- Asymptotic growth of the doubly iterated logarithm `log^[2] (amplificationOrder H)`:
`(log^[2] (amplificationOrder H)) / log H → 3` as `H → ∞`. -/
theorem tendsto_iteratedLog_two_amplificationOrder_div :
    Filter.Tendsto
      (fun H : ℕ ↦ (Real.log^[2] (amplificationOrder H)) / Real.log H)
      Filter.atTop (nhds 3) := by
  let v : ℕ → ℝ := fun H ↦ (H : ℝ) ^ 3 * (Real.log H) ^ 4
  have hv_atTop : Filter.Tendsto v Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_of_atTop tendsto_natCast_atTop_atTop 3 (by decide)).atTop_mul_atTop₀
      (tendsto_pow_atTop_of_atTop (tendsto_iteratedLog_natCast_atTop 1) 4 (by decide))
  have hlog_ratio : Filter.Tendsto
      (fun H : ℕ ↦ Real.log (Real.log (amplificationOrder H)) / Real.log (v H))
      Filter.atTop (nhds 1) :=
    tendsto_log_div_log_of_tendsto_div_pos hv_atTop tendsto_log_amplificationOrder_div (by norm_num)
  have hlogv_div : Filter.Tendsto (fun H : ℕ ↦ Real.log (v H) / Real.log H)
      Filter.atTop (nhds 3) := by
    have hlin : Filter.Tendsto
        (fun H : ℕ ↦ (3 : ℝ) + 4 * (Real.log (Real.log H) / Real.log H))
        Filter.atTop (nhds 3) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (3 : ℝ))).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_log_log_div_log)
    refine hlin.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with H hH
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_gt1 : 1 < Real.log (H : ℝ) := by
      rw [Real.lt_log_iff_exp_lt hH_pos]
      have h3 : (3 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
      linarith [Real.exp_one_lt_three]
    have hlog_pos : 0 < Real.log (H : ℝ) := zero_lt_one.trans hlog_gt1
    have hlog_ne : Real.log (H : ℝ) ≠ 0 := hlog_pos.ne'
    dsimp only [v]
    rw [Real.log_mul (pow_pos hH_pos 3).ne' (pow_pos hlog_pos 4).ne',
      Real.log_pow, Real.log_pow]
    push_cast
    field_simp
  have hprod : Filter.Tendsto
      (fun H : ℕ ↦
        (Real.log (Real.log (amplificationOrder H)) / Real.log (v H)) *
          (Real.log (v H) / Real.log H))
      Filter.atTop (nhds 3) := by
    simpa only [one_mul] using hlog_ratio.mul hlogv_div
  refine hprod.congr' ?_
  filter_upwards [hv_atTop.eventually_gt_atTop 1] with H hH
  have hlogv_ne : Real.log (v H) ≠ 0 := (Real.log_pos hH).ne'
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  field_simp

/-- Color-complexity asymptotic ratio at amplified stage orders:
`stageColorParam H / (log (amplificationOrder H) / log^[2] (amplificationOrder H)) → 3` as
`H → ∞`. -/
theorem tendsto_stageColorParam_div_log_div_iteratedLog_two :
    Filter.Tendsto
      (fun H : ℕ ↦
        (stageColorParam H : ℝ) /
          (Real.log (amplificationOrder H) / Real.log^[2] (amplificationOrder H)))
      Filter.atTop (nhds 3) := by
  have hquot : Filter.Tendsto
      (fun H : ℕ ↦
        ((Real.log^[2] (amplificationOrder H)) / Real.log H) /
          (Real.log (amplificationOrder H) / ((stageColorParam H : ℝ) * Real.log H)))
      Filter.atTop (nhds 3) := by
    have hlim : (3 : ℝ) / 1 = 3 := by norm_num
    rw [← hlim]
    exact Filter.Tendsto.div tendsto_iteratedLog_two_amplificationOrder_div
      tendsto_log_amplificationOrder_div_stageColorParam_mul_log one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      tendsto_amplificationOrder_atTop)).eventually_gt_atTop 1] with H hH hlogN
  have hM_ne : (stageColorParam H : ℝ) ≠ 0 := by
    rw [stageColorParam_def]
    exact Nat.cast_ne_zero.mpr
      (Nat.mul_pos (by omega) (one_le_paletteCardParam (by omega))).ne'
  have hlogH_ne : Real.log (H : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < H))).ne'
  have hlogN_ne : Real.log (amplificationOrder H : ℝ) ≠ 0 := (zero_lt_one.trans hlogN).ne'
  have hlog2N_ne : Real.log^[2] (amplificationOrder H : ℝ) ≠ 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    exact (Real.log_pos hlogN).ne'
  field_simp

/-- Consecutive-stage logarithmic ratio:
`log (amplificationOrder H) / log (amplificationOrder (H - 1)) → 1` as `H → ∞`. -/
theorem tendsto_log_amplificationOrder_div_pred :
    Filter.Tendsto
      (fun H : ℕ ↦ Real.log (amplificationOrder H) / Real.log (amplificationOrder (H - 1)))
      Filter.atTop (nhds 1) := by
  let g : ℕ → ℝ := fun H ↦ (H : ℝ) ^ 3 * (Real.log H) ^ 4
  have hsub_atTop : Filter.Tendsto (fun H : ℕ ↦ H - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (b + 1)] with H hH
    omega
  have hf_pred : Filter.Tendsto
      (fun H : ℕ ↦ Real.log (amplificationOrder (H - 1)) / g (H - 1))
      Filter.atTop (nhds 4) :=
    tendsto_log_amplificationOrder_div.comp hsub_atTop
  have hH_div : Filter.Tendsto
      (fun H : ℕ ↦ (H : ℝ) / ((H - 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun H : ℕ ↦ 1 + (1 : ℝ) / ((H - 1 : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
      simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp hsub_atTop))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with H hH
    have hne : ((H - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one] at hne ⊢
    field_simp
    ring
  have hlog_div : Filter.Tendsto
      (fun H : ℕ ↦ Real.log (H : ℝ) / Real.log ((H - 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_log_div_log_of_tendsto_div_pos
      (tendsto_natCast_atTop_atTop.comp hsub_atTop) hH_div zero_lt_one
  have hg_div : Filter.Tendsto (fun H : ℕ ↦ g H / g (H - 1)) Filter.atTop (nhds 1) := by
    have hp : Filter.Tendsto
        (fun H : ℕ ↦
          ((H : ℝ) / ((H - 1 : ℕ) : ℝ)) ^ 3 *
            (Real.log (H : ℝ) / Real.log ((H - 1 : ℕ) : ℝ)) ^ 4)
        Filter.atTop (nhds 1) := by
      have hlim : (1 : ℝ) ^ 3 * 1 ^ 4 = 1 := by norm_num
      rw [← hlim]
      exact (hH_div.pow 3).mul (hlog_div.pow 4)
    refine hp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with H hH
    have h1 : ((H - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : Real.log ((H - 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < H - 1))).ne'
    dsimp only [g]
    field_simp
  have hcomb : Filter.Tendsto
      (fun H : ℕ ↦
        (Real.log (amplificationOrder H) / g H) * (g H / g (H - 1)) /
          (Real.log (amplificationOrder (H - 1)) / g (H - 1)))
      Filter.atTop (nhds 1) := by
    have hlim : ((4 : ℝ) * 1) / 4 = 1 := by norm_num
    rw [← hlim]
    exact Filter.Tendsto.div (tendsto_log_amplificationOrder_div.mul hg_div) hf_pred (by norm_num)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3,
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      tendsto_amplificationOrder_atTop)).comp hsub_atTop).eventually_gt_atTop 0] with H hH hlog_pred
  have hgH_ne : g H ≠ 0 := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    dsimp only [g]; positivity
  have hgpred_ne : g (H - 1) ≠ 0 := by
    have hH_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log ((H - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < H - 1))
    dsimp only [g]; positivity
  have hlog_pred_ne : Real.log (amplificationOrder (H - 1) : ℝ) ≠ 0 := hlog_pred.ne'
  field_simp

/-- Iterated-logarithm transfer across amplification: for every fixed `i ≥ 2`,
`(log^[i + 1] (amplificationOrder H)) / (log^[i] H) → 1` as `H → ∞`. -/
theorem tendsto_iteratedLog_amplificationOrder_div {i : ℕ} (hi : 2 ≤ i) :
    Filter.Tendsto
      (fun H : ℕ ↦ (Real.log^[i + 1] (amplificationOrder H)) / (Real.log^[i] (H : ℝ)))
      Filter.atTop (nhds 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 2 := ⟨i - 2, by omega⟩
  clear hi
  have hstep := tendsto_iteratedLog_succ_div_of_tendsto_div_pos
    (tendsto_iteratedLog_natCast_atTop 1) tendsto_iteratedLog_two_amplificationOrder_div
    (by norm_num) m
  refine hstep.congr fun H ↦ ?_
  rw [← Function.iterate_add_apply Real.log (m + 1) 2]
  rfl

end ParameterAsymptotics

/-! ### 3. Inductive Upper Bound on Inverse Color Complexity -/

section ColorComplexityBound

private noncomputable def stageIndex (n : ℕ) : ℕ :=
  sInf {H : ℕ | n ≤ amplificationOrder H}

private lemma stageIndex_set_nonempty (n : ℕ) :
    {H : ℕ | n ≤ amplificationOrder H}.Nonempty :=
  (tendsto_amplificationOrder_atTop.eventually_ge_atTop n).exists

private lemma le_amplificationOrder_stageIndex (n : ℕ) :
    n ≤ amplificationOrder (stageIndex n) :=
  Nat.sInf_mem (stageIndex_set_nonempty n)

private lemma amplificationOrder_pred_lt_of_one_le_stageIndex {n : ℕ} (h1 : 1 ≤ stageIndex n) :
    amplificationOrder (stageIndex n - 1) < n := by
  have hlt : stageIndex n - 1 < stageIndex n := by omega
  exact not_le.mp fun hmem ↦ (Nat.sInf_le hmem).not_gt hlt

private lemma tendsto_stageIndex_atTop :
    Filter.Tendsto stageIndex Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro H₀
  let M : ℕ := (Finset.range H₀).sup amplificationOrder
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with n hn
  by_contra! hlt
  have hmem : stageIndex n ∈ Finset.range H₀ := Finset.mem_range.mpr hlt
  have hle : amplificationOrder (stageIndex n) ≤ M := Finset.le_sup hmem
  have hn_le : n ≤ M := (le_amplificationOrder_stageIndex n).trans hle
  omega

private lemma tendsto_log_div_log_amplificationOrder_stageIndex :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (amplificationOrder (stageIndex n)))
      Filter.atTop (nhds 1) := by
  have hsub_atTop : Filter.Tendsto (fun n : ℕ ↦ stageIndex n - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [tendsto_stageIndex_atTop.eventually_ge_atTop (b + 1)] with n hn
    omega
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (amplificationOrder (stageIndex n)) /
          Real.log (amplificationOrder (stageIndex n - 1)))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa only [inv_one, Function.comp_apply] using
      (tendsto_log_amplificationOrder_div_pred.comp tendsto_stageIndex_atTop).inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_stageIndex_atTop.eventually_ge_atTop 1,
      (tendsto_amplificationOrder_atTop.comp hsub_atTop).eventually_ge_atTop 2] with n h1 h2
    dsimp only [Function.comp_apply] at h2
    have hlt : amplificationOrder (stageIndex n - 1) < n :=
      amplificationOrder_pred_lt_of_one_le_stageIndex h1
    have hle : n ≤ amplificationOrder (stageIndex n) := le_amplificationOrder_stageIndex n
    have hpred_pos : (0 : ℝ) < (amplificationOrder (stageIndex n - 1) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hlog_cur_pos : 0 < Real.log (amplificationOrder (stageIndex n) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < amplificationOrder (stageIndex n)))
    have hlog_mono :
        Real.log (amplificationOrder (stageIndex n - 1) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hpred_pos (Nat.cast_le.mpr hlt.le)
    rw [inv_div]
    exact div_le_div_of_nonneg_right hlog_mono hlog_cur_pos.le
  · filter_upwards [tendsto_stageIndex_atTop.eventually_ge_atTop 1,
      (tendsto_amplificationOrder_atTop.comp hsub_atTop).eventually_ge_atTop 2] with n h1 h2
    dsimp only [Function.comp_apply] at h2
    have hlt : amplificationOrder (stageIndex n - 1) < n :=
      amplificationOrder_pred_lt_of_one_le_stageIndex h1
    have hle : n ≤ amplificationOrder (stageIndex n) := le_amplificationOrder_stageIndex n
    have hlog_cur_pos : 0 < Real.log (amplificationOrder (stageIndex n) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < amplificationOrder (stageIndex n)))
    have hlog_mono :
        Real.log (n : ℝ) ≤ Real.log (amplificationOrder (stageIndex n) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hle)
    exact (div_le_one hlog_cur_pos).mpr hlog_mono

private lemma transfer_minOddCycleFreeColors_from_amplificationOrder {r : ℕ} (hr : 1 ≤ r)
    (hamp : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ H : ℕ in Filter.atTop,
      (minOddCycleFreeColors r (amplificationOrder H) : ℝ) ≤
        (3 + ε) * Real.log (amplificationOrder H) / (Real.log^[r + 1] (amplificationOrder H)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log^[r + 1] (n : ℝ) ∧
        (minOddCycleFreeColors r n : ℝ) ≤
          (3 + ε) * Real.log (n : ℝ) / (Real.log^[r + 1] (n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  have hlogN_atTop :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (amplificationOrder (stageIndex n)))
        Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_amplificationOrder_atTop.comp
        tendsto_stageIndex_atTop))
  have hlog_symm :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.log (amplificationOrder (stageIndex n)) / Real.log (n : ℝ))
        Filter.atTop (nhds 1) := by
    have hinv := tendsto_log_div_log_amplificationOrder_stageIndex.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  have hiter_ratio :
      Filter.Tendsto
        (fun n : ℕ ↦
          Real.log^[m + 2] (n : ℝ) / Real.log^[m + 2] (amplificationOrder (stageIndex n)))
        Filter.atTop (nhds 1) :=
    tendsto_iteratedLog_succ_div_of_tendsto_div_pos hlogN_atTop
      tendsto_log_div_log_amplificationOrder_stageIndex zero_lt_one m
  have hcoef :
      Filter.Tendsto
        (fun n : ℕ ↦
          (3 + ε / 2) *
            (Real.log (amplificationOrder (stageIndex n)) / Real.log (n : ℝ)) *
            (Real.log^[m + 2] (n : ℝ) /
              Real.log^[m + 2] (amplificationOrder (stageIndex n))))
        Filter.atTop (nhds (3 + ε / 2)) := by
    simpa only [mul_one] using
      ((tendsto_const_nhds (x := 3 + ε / 2)).mul hlog_symm).mul hiter_ratio
  have hlt_eps : 3 + ε / 2 < 3 + ε := by linarith
  filter_upwards [tendsto_stageIndex_atTop.eventually (hamp (half_pos hε)),
    (tendsto_iteratedLog_natCast_atTop 1).eventually_gt_atTop 0,
    (tendsto_iteratedLog_natCast_atTop (m + 2)).eventually_gt_atTop 0,
    ((tendsto_iteratedLog_natCast_atTop (m + 2)).comp
      (tendsto_amplificationOrder_atTop.comp tendsto_stageIndex_atTop)).eventually_gt_atTop 0,
    hcoef.eventually (gt_mem_nhds hlt_eps)] with n hstage hlog_pos hiter_pos hiterN_pos hcoef_lt
  refine ⟨hiter_pos, ?_⟩
  have hmono : (minOddCycleFreeColors (m + 1) n : ℝ) ≤
      (minOddCycleFreeColors (m + 1) (amplificationOrder (stageIndex n)) : ℝ) :=
    Nat.cast_le.mpr (minOddCycleFreeColors_mono_right (le_amplificationOrder_stageIndex n))
  have hdiv_pos : 0 < Real.log (n : ℝ) / Real.log^[m + 2] (n : ℝ) := div_pos hlog_pos hiter_pos
  have halg :
      (3 + ε / 2) * Real.log (amplificationOrder (stageIndex n)) /
          Real.log^[m + 2] (amplificationOrder (stageIndex n)) =
        ((3 + ε / 2) *
          (Real.log (amplificationOrder (stageIndex n)) / Real.log (n : ℝ)) *
          (Real.log^[m + 2] (n : ℝ) /
            Real.log^[m + 2] (amplificationOrder (stageIndex n)))) *
          (Real.log (n : ℝ) / Real.log^[m + 2] (n : ℝ)) := by
    have h1 : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
    have h2 : Real.log^[m + 2] (n : ℝ) ≠ 0 := hiter_pos.ne'
    have h3 : Real.log^[m + 2] (amplificationOrder (stageIndex n) : ℝ) ≠ 0 := hiterN_pos.ne'
    field_simp
  calc (minOddCycleFreeColors (m + 1) n : ℝ)
      ≤ (minOddCycleFreeColors (m + 1) (amplificationOrder (stageIndex n)) : ℝ) := hmono
    _ ≤ (3 + ε / 2) * Real.log (amplificationOrder (stageIndex n)) /
          Real.log^[m + 2] (amplificationOrder (stageIndex n)) := hstage
    _ = ((3 + ε / 2) *
          (Real.log (amplificationOrder (stageIndex n)) / Real.log (n : ℝ)) *
          (Real.log^[m + 2] (n : ℝ) /
            Real.log^[m + 2] (amplificationOrder (stageIndex n)))) *
          (Real.log (n : ℝ) / Real.log^[m + 2] (n : ℝ)) := halg
    _ ≤ (3 + ε) * (Real.log (n : ℝ) / Real.log^[m + 2] (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef_lt.le hdiv_pos.le
    _ = (3 + ε) * Real.log (n : ℝ) / Real.log^[m + 2] (n : ℝ) := (mul_div_assoc _ _ _).symm

/-- **Asymptotic upper bound on inverse color complexity**: for every fixed `r ≥ 1` and `ε > 0`,
eventually for all sufficiently large `n : ℕ`, `0 < log^[r + 1] n` and
`minOddCycleFreeColors r n ≤ (3 + ε) * log n / log^[r + 1] n`. -/
theorem eventually_minOddCycleFreeColors_le {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log^[r + 1] (n : ℝ) ∧
        (minOddCycleFreeColors r n : ℝ) ≤
          (3 + ε) * Real.log (n : ℝ) / (Real.log^[r + 1] (n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m generalizing ε with
  | zero =>
    refine transfer_minOddCycleFreeColors_from_amplificationOrder le_rfl (fun {δ} hδ ↦ ?_) hε
    have hlt3 : (3 : ℝ) < 3 + δ := by linarith
    filter_upwards [Filter.eventually_ge_atTop 3,
      ((tendsto_iteratedLog_natCast_atTop 1).comp
        tendsto_amplificationOrder_atTop).eventually_gt_atTop 0,
      ((tendsto_iteratedLog_natCast_atTop 2).comp
        tendsto_amplificationOrder_atTop).eventually_gt_atTop 0,
      tendsto_stageColorParam_div_log_div_iteratedLog_two.eventually (gt_mem_nhds hlt3)]
      with H hH hlog1 hlog2 hratio
    have hrec : minOddCycleFreeColors 1 (amplificationOrder H) ≤ stageColorParam H := by
      simpa only [stageColorParam_def, minOddCycleFreeColors_zero, mul_one] using
        minOddCycleFreeColors_succ_amplificationOrder_le 0 hH
    have hden_pos :
        0 < Real.log (amplificationOrder H) / Real.log^[2] (amplificationOrder H) :=
      div_pos hlog1 hlog2
    have hM_le :
        (stageColorParam H : ℝ) ≤
          (3 + δ) * (Real.log (amplificationOrder H) / Real.log^[2] (amplificationOrder H)) :=
      ((div_lt_iff₀ hden_pos).mp hratio).le
    exact (Nat.cast_le.mpr hrec).trans (hM_le.trans_eq (mul_div_assoc _ _ _).symm)
  | succ m ih =>
    refine transfer_minOddCycleFreeColors_from_amplificationOrder (by omega)
      (fun {δ} hδ ↦ ?_) hε
    have hsucc_atTop : Filter.Tendsto (fun H : ℕ ↦ H + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_add_atTop_nat 1
    have hH_div : Filter.Tendsto
        (fun H : ℕ ↦ ((H + 1 : ℕ) : ℝ) / (H : ℝ)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun H : ℕ ↦ 1 + (1 : ℝ) / (H : ℝ)) Filter.atTop (nhds 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with H hH
      have hne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    have hlog_succ : Filter.Tendsto
        (fun H : ℕ ↦ Real.log ((H + 1 : ℕ) : ℝ) / Real.log (H : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_log_div_log_of_tendsto_div_pos tendsto_natCast_atTop_atTop hH_div zero_lt_one
    have hiter_succ : Filter.Tendsto
        (fun H : ℕ ↦
          Real.log^[m + 2] ((H + 1 : ℕ) : ℝ) / Real.log^[m + 2] (H : ℝ))
        Filter.atTop (nhds 1) :=
      tendsto_iteratedLog_succ_div_of_tendsto_div_pos
        tendsto_natCast_atTop_atTop hH_div zero_lt_one (m + 1)
    have hiter_amp : Filter.Tendsto
        (fun H : ℕ ↦
          Real.log^[m + 3] (amplificationOrder H) / Real.log^[m + 2] (H : ℝ))
        Filter.atTop (nhds 1) :=
      tendsto_iteratedLog_amplificationOrder_div (i := m + 2) (by omega)
    have hR : Filter.Tendsto
        (fun H : ℕ ↦
          (3 + δ / 2) *
            ((Real.log ((H + 1 : ℕ) : ℝ) / Real.log (H : ℝ)) *
              (Real.log^[m + 3] (amplificationOrder H) / Real.log^[m + 2] (H : ℝ)) /
              ((Real.log^[m + 2] ((H + 1 : ℕ) : ℝ) / Real.log^[m + 2] (H : ℝ)) *
                (Real.log (amplificationOrder H) /
                  ((stageColorParam H : ℝ) * Real.log (H : ℝ))))))
        Filter.atTop (nhds (3 + δ / 2)) := by
      have hnum := hlog_succ.mul hiter_amp
      have hden := hiter_succ.mul tendsto_log_amplificationOrder_div_stageColorParam_mul_log
      have hq : Filter.Tendsto
          (fun H : ℕ ↦
            (Real.log ((H + 1 : ℕ) : ℝ) / Real.log (H : ℝ)) *
              (Real.log^[m + 3] (amplificationOrder H) / Real.log^[m + 2] (H : ℝ)) /
              ((Real.log^[m + 2] ((H + 1 : ℕ) : ℝ) / Real.log^[m + 2] (H : ℝ)) *
                (Real.log (amplificationOrder H) /
                  ((stageColorParam H : ℝ) * Real.log (H : ℝ)))))
          Filter.atTop (nhds 1) := by
        have hlim : ((1 : ℝ) * 1) / (1 * 1) = 1 := by norm_num
        rw [← hlim]
        exact Filter.Tendsto.div hnum hden (by norm_num)
      simpa only [mul_one] using (tendsto_const_nhds (x := 3 + δ / 2)).mul hq
    have hlt_delta : 3 + δ / 2 < 3 + δ := by linarith
    filter_upwards [Filter.eventually_ge_atTop 3,
      hsucc_atTop.eventually (ih (half_pos hδ)),
      (tendsto_iteratedLog_natCast_atTop 1).eventually_gt_atTop 0,
      (tendsto_iteratedLog_natCast_atTop (m + 2)).eventually_gt_atTop 0,
      ((tendsto_iteratedLog_natCast_atTop 1).comp
        tendsto_amplificationOrder_atTop).eventually_gt_atTop 0,
      ((tendsto_iteratedLog_natCast_atTop (m + 3)).comp
        tendsto_amplificationOrder_atTop).eventually_gt_atTop 0,
      hR.eventually (gt_mem_nhds hlt_delta)]
      with H hH hih hlogH hiterH hlogN hiterN hR_lt
    have hrec :
        (minOddCycleFreeColors (m + 2) (amplificationOrder H) : ℝ) ≤
          (stageColorParam H : ℝ) * (minOddCycleFreeColors (m + 1) (H + 1) : ℝ) := by
      exact_mod_cast minOddCycleFreeColors_succ_amplificationOrder_le (m + 1) hH
    have hM_pos : (0 : ℝ) < (stageColorParam H : ℝ) := by
      rw [stageColorParam_def]
      exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (one_le_paletteCardParam (by omega)))
    have hdivN_pos :
        0 < Real.log (amplificationOrder H) / Real.log^[m + 3] (amplificationOrder H) :=
      div_pos hlogN hiterN
    have halg :
        (stageColorParam H : ℝ) *
            ((3 + δ / 2) * Real.log ((H + 1 : ℕ) : ℝ) /
              Real.log^[m + 2] ((H + 1 : ℕ) : ℝ)) =
          ((3 + δ / 2) *
            ((Real.log ((H + 1 : ℕ) : ℝ) / Real.log (H : ℝ)) *
              (Real.log^[m + 3] (amplificationOrder H) / Real.log^[m + 2] (H : ℝ)) /
              ((Real.log^[m + 2] ((H + 1 : ℕ) : ℝ) / Real.log^[m + 2] (H : ℝ)) *
                (Real.log (amplificationOrder H) /
                  ((stageColorParam H : ℝ) * Real.log (H : ℝ)))))) *
            (Real.log (amplificationOrder H) / Real.log^[m + 3] (amplificationOrder H)) := by
      have h1 : (stageColorParam H : ℝ) ≠ 0 := hM_pos.ne'
      have h2 : Real.log (H : ℝ) ≠ 0 := hlogH.ne'
      have h3 : Real.log^[m + 2] (H : ℝ) ≠ 0 := hiterH.ne'
      have h4 : Real.log^[m + 2] ((H + 1 : ℕ) : ℝ) ≠ 0 := hih.1.ne'
      have h5 : Real.log (amplificationOrder H : ℝ) ≠ 0 := hlogN.ne'
      have h6 : Real.log^[m + 3] (amplificationOrder H : ℝ) ≠ 0 := hiterN.ne'
      field_simp
    calc (minOddCycleFreeColors (m + 2) (amplificationOrder H) : ℝ)
        ≤ (stageColorParam H : ℝ) * (minOddCycleFreeColors (m + 1) (H + 1) : ℝ) := hrec
      _ ≤ (stageColorParam H : ℝ) *
            ((3 + δ / 2) * Real.log ((H + 1 : ℕ) : ℝ) /
              Real.log^[m + 2] ((H + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hih.2 hM_pos.le
      _ = _ := halg
      _ ≤ (3 + δ) *
            (Real.log (amplificationOrder H) / Real.log^[m + 3] (amplificationOrder H)) :=
          mul_le_mul_of_nonneg_right hR_lt.le hdivN_pos.le
      _ = (3 + δ) * Real.log (amplificationOrder H) /
            Real.log^[m + 3] (amplificationOrder H) := (mul_div_assoc _ _ _).symm

/-- Explicit threshold formulation of the inverse color-complexity upper bound: for every `r ≥ 1`
and `ε > 0`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, `0 < log^[r + 1] n` and
`minOddCycleFreeColors r n ≤ (3 + ε) * log n / log^[r + 1] n`. -/
theorem minOddCycleFreeColors_le_div_iteratedLog {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      0 < Real.log^[r + 1] (n : ℝ) ∧
        (minOddCycleFreeColors r n : ℝ) ≤
          (3 + ε) * Real.log (n : ℝ) / (Real.log^[r + 1] (n : ℝ)) :=
  Filter.eventually_atTop.mp (eventually_minOddCycleFreeColors_le hr hε)

end ColorComplexityBound

/-! ### 4. Superexponential Multicolor Ramsey Lower Bounds for Odd Cycles -/

section RamseyLowerBounds

/-- **Superexponential multicolor Ramsey lower bound for the odd-cycle family $\mathcal{O}_p$**
(explicit $\delta$-exponent formulation): for every `p ≥ 1` and `δ > 0`, there exists `K₀ : ℕ`
such that for all `k ≥ K₀`,
`(log^[p - 1] k) ^ ((1 / 3 - δ) * k) < oddCycleFamilyRamsey p k`. -/
theorem oddCycleFamilyRamsey_gt_iteratedLog_rpow {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (Real.log^[p - 1] (k : ℝ)) ^ ((1 / 3 - δ) * (k : ℝ)) < (oddCycleFamilyRamsey p k : ℝ) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← Filter.eventually_atTop]
  by_cases hδ_big : 1 / 3 ≤ δ
  · filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_iteratedLog_natCast_atTop q).eventually_ge_atTop 1] with k hk hbase
    have hexp_nonpos : (1 / 3 - δ) * (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)
    have hrpow_le : (Real.log^[q] (k : ℝ)) ^ ((1 / 3 - δ) * (k : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hbase hexp_nonpos).trans_eq (Real.rpow_zero _)
    have hR3 : (3 : ℝ) ≤ (oddCycleFamilyRamsey (q + 1) k : ℝ) :=
      Nat.ofNat_le_cast.mpr (three_le_oddCycleFamilyRamsey hp hk)
    linarith
  · push Not at hδ_big
    let α : ℝ := 1 / 3 - δ
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    let x : ℕ → ℝ := fun k ↦ (Real.log^[q] (k : ℝ)) ^ (α * (k : ℝ))
    let n : ℕ → ℕ := fun k ↦ Nat.floor (x k)
    have hx_atTop : Filter.Tendsto x Filter.atTop Filter.atTop := by
      have hexp_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.exp (α * (k : ℝ)))
          Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp
          (Filter.Tendsto.const_mul_atTop hα_pos tendsto_natCast_atTop_atTop)
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hexp_atTop
      filter_upwards [(tendsto_iteratedLog_natCast_atTop q).eventually_ge_atTop
        (Real.exp 1)] with k hbase
      dsimp only [x]
      have hexp_eq : Real.exp (α * (k : ℝ)) = (Real.exp 1) ^ (α * (k : ℝ)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      rw [hexp_eq]
      exact Real.rpow_le_rpow (Real.exp_pos 1).le hbase
        (mul_nonneg hα_pos.le (Nat.cast_nonneg k))
    have hn_atTop : Filter.Tendsto n Filter.atTop Filter.atTop := tendsto_floor_atTop hx_atTop
    have hn_div_x : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / x k) Filter.atTop (nhds 1) :=
      tendsto_floor_div_one hx_atTop
    have hlogn_div_logx :
        Filter.Tendsto (fun k : ℕ ↦ Real.log (n k : ℝ) / Real.log (x k)) Filter.atTop (nhds 1) :=
      tendsto_log_div_log_of_tendsto_div_pos hx_atTop hn_div_x zero_lt_one
    have hlogx_eq :
        ∀ᶠ k : ℕ in Filter.atTop, Real.log (x k) = α * (k : ℝ) * Real.log^[q + 1] (k : ℝ) := by
      filter_upwards [(tendsto_iteratedLog_natCast_atTop q).eventually_gt_atTop 0] with k hk
      dsimp only [x]
      rw [Real.log_rpow hk, ← Function.iterate_succ_apply' Real.log q]
    have hlogn_asymp :
        Filter.Tendsto
          (fun k : ℕ ↦ Real.log (n k : ℝ) / ((k : ℝ) * Real.log^[q + 1] (k : ℝ)))
          Filter.atTop (nhds α) := by
      have hmul : Filter.Tendsto
          (fun k : ℕ ↦ α * (Real.log (n k : ℝ) / Real.log (x k))) Filter.atTop (nhds α) := by
        simpa only [mul_one] using (tendsto_const_nhds (x := α)).mul hlogn_div_logx
      refine hmul.congr' ?_
      filter_upwards [hlogx_eq, Filter.eventually_ge_atTop 1,
        (tendsto_iteratedLog_natCast_atTop (q + 1)).eventually_gt_atTop 0] with k hxeq hk hlogp
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlogp_ne : Real.log^[q + 1] (k : ℝ) ≠ 0 := hlogp.ne'
      rw [hxeq]
      field_simp
    have hlogx_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (x k)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hx_atTop
    have hlog2n_div_log2x :
        Filter.Tendsto
          (fun k : ℕ ↦ Real.log^[2] (n k : ℝ) / Real.log (Real.log (x k)))
          Filter.atTop (nhds 1) := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
        tendsto_log_div_log_of_tendsto_div_pos hlogx_atTop hlogn_div_logx zero_lt_one
    have hlog2x_div_logk :
        Filter.Tendsto (fun k : ℕ ↦ Real.log (Real.log (x k)) / Real.log (k : ℝ))
          Filter.atTop (nhds 1) := by
      have hiter_zero : Filter.Tendsto
          (fun k : ℕ ↦ Real.log^[q + 2] (k : ℝ) / Real.log (k : ℝ)) Filter.atTop (nhds 0) := by
        have hup : Filter.Tendsto
            (fun k : ℕ ↦ Real.log^[2] (k : ℝ) / Real.log (k : ℝ)) Filter.atTop (nhds 0) := by
          refine tendsto_log_log_div_log.congr fun k ↦ ?_
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards [(tendsto_iteratedLog_natCast_atTop 1).eventually_gt_atTop 0,
            (tendsto_iteratedLog_natCast_atTop (q + 2)).eventually_ge_atTop 0] with k h1 hp1
          exact div_nonneg hp1 h1.le
        · filter_upwards [(tendsto_iteratedLog_natCast_atTop 1).eventually_gt_atTop 0,
            (tendsto_iteratedLog_natCast_atTop 2).eventually (eventually_iteratedLog_le_self q)]
            with k h1 hle
          rw [← Function.iterate_add_apply Real.log q 2] at hle
          exact div_le_div_of_nonneg_right hle h1.le
      have hconst_zero : Filter.Tendsto
          (fun k : ℕ ↦ Real.log α / Real.log (k : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_const_nhds (x := Real.log α)).div_atTop (tendsto_iteratedLog_natCast_atTop 1)
      have hsum : Filter.Tendsto
          (fun k : ℕ ↦ Real.log α / Real.log (k : ℝ) + 1 +
            Real.log^[q + 2] (k : ℝ) / Real.log (k : ℝ))
          Filter.atTop (nhds 1) := by
        simpa only [zero_add, add_zero] using
          (hconst_zero.add (tendsto_const_nhds (x := (1 : ℝ)))).add hiter_zero
      refine hsum.congr' ?_
      filter_upwards [hlogx_eq, Filter.eventually_ge_atTop 2,
        (tendsto_iteratedLog_natCast_atTop (q + 1)).eventually_gt_atTop 0] with k hxeq hk hlogp
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      rw [hxeq, Real.log_mul (mul_pos hα_pos hk_pos).ne' hlogp.ne',
        Real.log_mul hα_pos.ne' hk_pos.ne', ← Function.iterate_succ_apply' Real.log (q + 1)]
      field_simp
    have hlog2n_div_logk :
        Filter.Tendsto (fun k : ℕ ↦ Real.log^[2] (n k : ℝ) / Real.log (k : ℝ))
          Filter.atTop (nhds 1) := by
      have hprod : Filter.Tendsto
          (fun k : ℕ ↦
            (Real.log^[2] (n k : ℝ) / Real.log (Real.log (x k))) *
              (Real.log (Real.log (x k)) / Real.log (k : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa only [mul_one] using hlog2n_div_log2x.mul hlog2x_div_logk
      refine hprod.congr' ?_
      filter_upwards [hlogx_atTop.eventually_gt_atTop 1] with k hk
      have hne : Real.log (Real.log (x k)) ≠ 0 := (Real.log_pos hk).ne'
      field_simp
    have hiter_n :
        Filter.Tendsto (fun k : ℕ ↦ Real.log^[q + 2] (n k : ℝ) / Real.log^[q + 1] (k : ℝ))
          Filter.atTop (nhds 1) := by
      have hstep := tendsto_iteratedLog_div_of_tendsto_one
        (tendsto_iteratedLog_natCast_atTop 1) hlog2n_div_logk q
      refine hstep.congr fun k ↦ ?_
      rw [← Function.iterate_add_apply Real.log q 2]
      rfl
    let ε : ℝ := 3 * δ / 2
    have hε_pos : 0 < ε := by positivity
    have hprod_lt_one : (3 + ε) * α < 1 := by
      dsimp only [ε, α]
      nlinarith
    have hfinal_lim :
        Filter.Tendsto
          (fun k : ℕ ↦
            (3 + ε) * (Real.log (n k : ℝ) / ((k : ℝ) * Real.log^[q + 1] (k : ℝ))) /
              (Real.log^[q + 2] (n k : ℝ) / Real.log^[q + 1] (k : ℝ)))
          Filter.atTop (nhds ((3 + ε) * α)) := by
      have hlim : ((3 + ε) * α) / 1 = (3 + ε) * α := div_one _
      rw [← hlim]
      exact Filter.Tendsto.div ((tendsto_const_nhds (x := 3 + ε)).mul hlogn_asymp) hiter_n
        one_ne_zero
    filter_upwards [Filter.eventually_ge_atTop 1,
      hn_atTop.eventually (eventually_minOddCycleFreeColors_le hp hε_pos),
      (tendsto_iteratedLog_natCast_atTop (q + 1)).eventually_gt_atTop 0,
      hfinal_lim.eventually (gt_mem_nhds hprod_lt_one)] with k hk hcol hlogp hlim_lt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have halg :
        (3 + ε) * Real.log (n k : ℝ) / Real.log^[q + 2] (n k : ℝ) =
          ((3 + ε) * (Real.log (n k : ℝ) / ((k : ℝ) * Real.log^[q + 1] (k : ℝ))) /
            (Real.log^[q + 2] (n k : ℝ) / Real.log^[q + 1] (k : ℝ))) * (k : ℝ) := by
      have h1 : (k : ℝ) ≠ 0 := hk_pos.ne'
      have h2 : Real.log^[q + 1] (k : ℝ) ≠ 0 := hlogp.ne'
      have h3 : Real.log^[q + 2] (n k : ℝ) ≠ 0 := hcol.1.ne'
      field_simp
    have hcol_le_k : (minOddCycleFreeColors (q + 1) (n k) : ℝ) ≤ (k : ℝ) :=
      hcol.2.trans ((halg ▸ mul_le_mul_of_nonneg_right hlim_lt.le hk_pos.le).trans_eq (one_mul _))
    have hn_lt_R : n k < oddCycleFamilyRamsey (q + 1) k :=
      (minOddCycleFreeColors_le_iff_lt_oddCycleFamilyRamsey hp hk).mp (Nat.cast_le.mp hcol_le_k)
    have hn1_le : (n k : ℝ) + 1 ≤ (oddCycleFamilyRamsey (q + 1) k : ℝ) := by
      exact_mod_cast hn_lt_R
    exact (Nat.lt_floor_add_one (x k)).trans_le hn1_le

/-- **Superexponential multicolor Ramsey lower bound for the odd-cycle family $\mathcal{O}_p$**
(`IsLittleO` formulation): for every `p ≥ 1`, there exists `g : ℕ → ℝ` with `g =o[atTop] id`
such that eventually `(log^[p - 1] k) ^ (k / 3 - g k) ≤ oddCycleFamilyRamsey p k`. -/
theorem oddCycleFamilyRamsey_eventually_ge_iteratedLog_rpow_sub_littleO {p : ℕ} (hp : 1 ≤ p) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (Real.log^[p - 1] (k : ℝ)) ^ ((k : ℝ) / 3 - g k) ≤ (oddCycleFamilyRamsey p k : ℝ) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let g : ℕ → ℝ := fun k ↦
    max 0 ((k : ℝ) / 3 - Real.log (oddCycleFamilyRamsey (q + 1) k : ℝ) / Real.log^[q + 1] (k : ℝ))
  refine ⟨g, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_, ?_⟩
  · obtain ⟨K₀, hK₀⟩ := oddCycleFamilyRamsey_gt_iteratedLog_rpow hp hc
    simp only [Nat.add_sub_cancel] at hK₀
    filter_upwards [Filter.eventually_ge_atTop K₀, Filter.eventually_ge_atTop 1,
      (tendsto_iteratedLog_natCast_atTop q).eventually_gt_atTop 1] with k hkK₀ hk1 hbase1
    have hbase_pos : 0 < Real.log^[q] (k : ℝ) := zero_lt_one.trans hbase1
    have hlog_base_pos : 0 < Real.log^[q + 1] (k : ℝ) := by
      rw [Function.iterate_succ_apply' Real.log q]
      exact Real.log_pos hbase1
    have hrpow_pos : 0 < (Real.log^[q] (k : ℝ)) ^ ((1 / 3 - c) * (k : ℝ)) :=
      Real.rpow_pos_of_pos hbase_pos _
    have hlog_lt := Real.log_lt_log hrpow_pos (hK₀ k hkK₀)
    rw [Real.log_rpow hbase_pos, ← Function.iterate_succ_apply' Real.log q] at hlog_lt
    have hdiv_lt :
        (1 / 3 - c) * (k : ℝ) <
          Real.log (oddCycleFamilyRamsey (q + 1) k : ℝ) / Real.log^[q + 1] (k : ℝ) :=
      (lt_div_iff₀ hlog_base_pos).mpr hlog_lt
    have hg_nonneg : 0 ≤ g k := le_max_left 0 _
    have hg_le : g k ≤ c * (k : ℝ) :=
      max_le (mul_nonneg hc.le (Nat.cast_nonneg k)) (by linarith)
    rw [Real.norm_of_nonneg hg_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact hg_le
  · filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_iteratedLog_natCast_atTop q).eventually_gt_atTop 1] with k hk1 hbase1
    have hbase_pos : 0 < Real.log^[q] (k : ℝ) := zero_lt_one.trans hbase1
    have hlog_base_ne : Real.log (Real.log^[q] (k : ℝ)) ≠ 0 := (Real.log_pos hbase1).ne'
    have hR_pos : (0 : ℝ) < (oddCycleFamilyRamsey (q + 1) k : ℝ) := by
      have h3 : 3 ≤ oddCycleFamilyRamsey (q + 1) k := three_le_oddCycleFamilyRamsey hp hk1
      exact Nat.cast_pos.mpr (by omega)
    have hexp_le :
        (k : ℝ) / 3 - g k ≤
          Real.log (oddCycleFamilyRamsey (q + 1) k : ℝ) / Real.log^[q + 1] (k : ℝ) := by
      have hmax : (k : ℝ) / 3 -
          Real.log (oddCycleFamilyRamsey (q + 1) k : ℝ) / Real.log^[q + 1] (k : ℝ) ≤ g k :=
        le_max_right 0 _
      linarith
    calc (Real.log^[q] (k : ℝ)) ^ ((k : ℝ) / 3 - g k)
        ≤ (Real.log^[q] (k : ℝ)) ^
            (Real.log (oddCycleFamilyRamsey (q + 1) k : ℝ) / Real.log^[q + 1] (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase1.le hexp_le
      _ = (oddCycleFamilyRamsey (q + 1) k : ℝ) := by
          rw [Real.rpow_def_of_pos hbase_pos, Function.iterate_succ_apply' Real.log q,
            mul_div_cancel₀ _ hlog_base_ne, Real.exp_log hR_pos]

/-- **Superexponential multicolor Ramsey lower bound for individual odd cycles $C_{2p+1}$**
(explicit $\delta$-exponent formulation): for every `p ≥ 1` and `δ > 0`, there exists `K₀ : ℕ`
such that for all `k ≥ K₀`,
`(log^[p - 1] k) ^ ((1 / 3 - δ) * k) < oddCycleRamsey (2 * p + 1) k`. -/
theorem oddCycleRamsey_gt_iteratedLog_rpow {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (Real.log^[p - 1] (k : ℝ)) ^ ((1 / 3 - δ) * (k : ℝ)) <
        (oddCycleRamsey (2 * p + 1) k : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := oddCycleFamilyRamsey_gt_iteratedLog_rpow hp hδ
  exact ⟨K₀, fun k hk ↦
    (hK₀ k hk).trans_le (Nat.cast_le.mpr (oddCycleFamilyRamsey_le_oddCycleRamsey hp))⟩

/-- **Superexponential multicolor Ramsey lower bound for individual odd cycles $C_{2p+1}$**
(`IsLittleO` formulation): for every `p ≥ 1`, there exists `g : ℕ → ℝ` with `g =o[atTop] id`
such that eventually `(log^[p - 1] k) ^ (k / 3 - g k) ≤ oddCycleRamsey (2 * p + 1) k`. -/
theorem oddCycleRamsey_eventually_ge_iteratedLog_rpow_sub_littleO {p : ℕ} (hp : 1 ≤ p) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (Real.log^[p - 1] (k : ℝ)) ^ ((k : ℝ) / 3 - g k) ≤
          (oddCycleRamsey (2 * p + 1) k : ℝ) := by
  obtain ⟨g, hg_o, hg_ev⟩ := oddCycleFamilyRamsey_eventually_ge_iteratedLog_rpow_sub_littleO hp
  refine ⟨g, hg_o, hg_ev.mono fun k hk ↦ ?_⟩
  exact hk.trans (Nat.cast_le.mpr (oddCycleFamilyRamsey_le_oddCycleRamsey hp))

end RamseyLowerBounds

end Papers.arxiv_2608_02522
