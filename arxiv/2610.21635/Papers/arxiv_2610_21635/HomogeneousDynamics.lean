module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prashant M. Gade and Sachin Bhalekar, "Pantograph Difference Equations: Stability, Multistability,
and Chaos", arXiv:2610.21635, https://arxiv.org/abs/2610.21635. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_21635.Defs

/-!
# Homogeneous Pantograph Dynamics, Stasis Plateaus, Invariant Intervals, and Symmetries

This module formalizes Section 3 of Gade and Bhalekar on coupled nonlinear pantograph difference
equations $x_{n+1} = (1 - \varepsilon) f(x_n) + \varepsilon f(x_{h(n)})$, focusing on:
1. Forward invariance of convex sets and closed intervals $[0, 1]$ for $0 \le \varepsilon \le 1$,
   applied to the logistic and tent map families.
2. A general plateau theorem at the homogeneous limit $\varepsilon = 1$, showing $x_n = f^m(x_0)$
   on intervals $[T_m, T_{m+1})$ whenever the endpoint sequence $T$ satisfies
   $T_{m+1} \le i + 1 \iff T_m \le h(i)$.
3. Exact plateau endpoints for proportional quotient delays $h(i) = \lfloor i / k \rfloor$
   ($k \ge 2$), $T_m = (k^m - 1) / (k - 1)$, and sublinear square-root delays
   $h(i) = \lfloor \sqrt{i} / c \rfloor$ ($c \ge 1$), $T_{m+1} = c^2 T_m^2 + 1$, together with
   explicit finite-time evaluations for $k = 4$, $c = 2$, and $c = 4$.
4. Preservation of orbit ranges, accumulation points (`MapClusterPt`), Lyapunov stability, local
   attractivity, and asymptotic stability between the homogeneous delayed dynamics and the
   undelayed iterates $m \mapsto f^m(x_0)$.
5. Exact closed form $x_n = b^{\lfloor \log_4(3n + 1) \rfloor} x_0$ and power-law bounds
   $\asymp |x_0| n^{\log_4 b}$ for the homogeneous linear map $f(x) = b x$ with
   $h(i) = \lfloor i / 4 \rfloor$.
6. Piecewise description and surjectivity of the tent map on $[0, 1]$, and complementary
   initial-condition symmetry $x_n(1 - x_0) = x_n(x_0)$ for $n \ge 1$ whenever $f(1 - x) = f(x)$.

## Main declarations

- **Invariant intervals**: `Dynamics.Pantograph.coupledDelaySeq_mem_of_convex_mapsTo`,
  `Dynamics.Pantograph.coupledDelaySeq_mem_Icc_of_mapsTo`,
  `Dynamics.Pantograph.coupledDelaySeq_logisticMap_mem_unitInterval`,
  `Dynamics.Pantograph.coupledDelaySeq_fullLogisticMap_mem_unitInterval`,
  `Dynamics.Pantograph.coupledDelaySeq_tentMapFamily_mem_unitInterval`,
  `Dynamics.Pantograph.coupledDelaySeq_tentMap_mem_unitInterval`.
- **General plateau reduction & stability preservation**:
  `Dynamics.Pantograph.coupledDelaySeq_one_eq_iterate_of_plateau`,
  `Dynamics.Pantograph.range_coupledDelaySeq_one_eq_range_iterate`,
  `Dynamics.Pantograph.mapClusterPt_coupledDelaySeq_one_iff`,
  `Dynamics.Pantograph.isLyapunovStable_coupledDelaySeq_one_iff`,
  `Dynamics.Pantograph.isLocallyAttractive_coupledDelaySeq_one_iff`,
  `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_one_iff`.
- **Proportional quotient plateaus ($h(i) = \lfloor i / k \rfloor$, $k \ge 2$)**:
  `Dynamics.Pantograph.propPlateauEndpoint` (`propPlateauEndpoint_def`,
  `propPlateauEndpoint_zero`, `propPlateauEndpoint_succ`, `propPlateauEndpoint_sub_eq`,
  `strictMono_propPlateauEndpoint`, `tendsto_propPlateauEndpoint_atTop`),
  `Dynamics.Pantograph.coupledDelaySeq_one_natDivDelay_eq_iterate`,
  `Dynamics.Pantograph.coupledDelaySeq_one_propDelay_inv_eq_iterate`, explicit $k = 4$
  evaluations, and stability/cluster-point corollaries.
- **Sublinear square-root plateaus ($h(i) = \lfloor \sqrt{i} / c \rfloor$, $c \ge 1$)**:
  `Dynamics.Pantograph.sqrtPlateauEndpoint` (`sqrtPlateauEndpoint_zero`,
  `sqrtPlateauEndpoint_one`, `sqrtPlateauEndpoint_succ`, `strictMono_sqrtPlateauEndpoint`,
  `tendsto_sqrtPlateauEndpoint_atTop`),
  `Dynamics.Pantograph.coupledDelaySeq_one_sqrtDivDelay_eq_iterate`,
  `Dynamics.Pantograph.coupledDelaySeq_one_sublinearPropDelay_inv_half_eq_iterate`, explicit
  $c = 2$ and $c = 4$ evaluations, and stability/cluster-point corollaries.
- **Homogeneous linear power-law scaling**:
  `Dynamics.Pantograph.coupledDelaySeq_mul_one_natDivFour_eq`,
  `Dynamics.Pantograph.abs_coupledDelaySeq_mul_one_natDivFour_bounds`,
  `Dynamics.Pantograph.logb_four_two`, `Dynamics.Pantograph.logb_four_four`.
- **Tent map and reflection symmetry**:
  `Dynamics.Pantograph.tentMapFamily_piecewise_on_unitInterval`,
  `Dynamics.Pantograph.image_tentMap_unitInterval`,
  `Dynamics.Pantograph.coupledDelaySeq_one_sub_eq_of_symm`,
  `Dynamics.Pantograph.coupledDelaySeq_logisticMap_one_sub_eq`,
  `Dynamics.Pantograph.coupledDelaySeq_fullLogisticMap_one_sub_eq`,
  `Dynamics.Pantograph.coupledDelaySeq_tentMapFamily_one_sub_eq`,
  `Dynamics.Pantograph.coupledDelaySeq_tentMap_one_sub_eq`.

## Source correspondence

- `NewPantographRevised2.tex` (`arXiv:2610.21635`), Section 3
  (`\label{sec3}`, lines 525–728):
  - Lines 529–533, 672: convex and unit-interval invariance for `coupledDelaySeq`, `logisticMap`,
    `tentMapFamily`, and `tentMap`.
  - Lines 536–549, 569, 575, 606–608, 675: proportional quotient plateau endpoints
    `propPlateauEndpoint`, general homogeneous plateau theorem, $k = 4$ evaluations, and
    preservation of accumulation points and asymptotic stability.
  - Lines 550–568: exact solution `coupledDelaySeq_mul_one_natDivFour_eq`, power-law bounds
    `abs_coupledDelaySeq_mul_one_natDivFour_bounds`, and exponents `logb_four_two` and
    `logb_four_four`.
  - Lines 610–615, 651, 693–695: sublinear square-root plateau endpoints `sqrtPlateauEndpoint`
    and explicit $c = 2$ and $c = 4$ evaluations.
  - Lines 631–632, 666–673: piecewise tent map formula on $[0, 1]$, surjectivity onto $[0, 1]$,
    and complementary initial-condition symmetry from $n \ge 1$ onward.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Dynamics.Pantograph

/-! ### 1. Convex and Unit-Interval Invariance -/

section InvariantIntervals

/-- If `I : Set ℝ` is convex, `f` maps `I` into `I`, `0 ≤ ε ≤ 1`, and `h` is a causal delay, then
every orbit of `coupledDelaySeq f ε h` starting in `I` remains in `I`. -/
theorem coupledDelaySeq_mem_of_convex_mapsTo {f : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hmap : Set.MapsTo f I I) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {h : ℕ → ℕ} (hh : IsCausalDelay h) {x0 : ℝ} (hx0 : x0 ∈ I) (n : ℕ) :
    coupledDelaySeq f ε h x0 n ∈ I := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coupledDelaySeq_zero]
      exact hx0
    | succ k =>
      rw [coupledDelaySeq_succ hh]
      have hk : coupledDelaySeq f ε h x0 k ∈ I := ih k (Nat.lt_succ_self k)
      have hhk : coupledDelaySeq f ε h x0 (h k) ∈ I :=
        ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))
      have hcomb := hconv (hmap hk) (hmap hhk) (sub_nonneg.mpr hε1) hε0 (by ring)
      simpa [smul_eq_mul] using hcomb

/-- If `f` maps `[a, b]` into `[a, b]`, `0 ≤ ε ≤ 1`, and `h` is causal, then every orbit of
`coupledDelaySeq f ε h` starting in `[a, b]` remains in `[a, b]`. -/
theorem coupledDelaySeq_mem_Icc_of_mapsTo {f : ℝ → ℝ} {a b : ℝ}
    (hmap : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {h : ℕ → ℕ} (hh : IsCausalDelay h) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc a b) (n : ℕ) :
    coupledDelaySeq f ε h x0 n ∈ Set.Icc a b :=
  coupledDelaySeq_mem_of_convex_mapsTo (convex_Icc a b) hmap hε0 hε1 hh hx0 n

/-- For `0 ≤ μ ≤ 4`, `0 ≤ ε ≤ 1`, and causal `h`, orbits of the delayed logistic map
`coupledDelaySeq (Dynamics.logisticMap μ) ε h` starting in `[0, 1]` stay in `[0, 1]`. -/
theorem coupledDelaySeq_logisticMap_mem_unitInterval {μ ε : ℝ}
    (hμ0 : 0 ≤ μ) (hμ4 : μ ≤ 4) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {h : ℕ → ℕ} (hh : IsCausalDelay h) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coupledDelaySeq (Dynamics.logisticMap μ) ε h x0 n ∈ Set.Icc (0 : ℝ) 1 :=
  coupledDelaySeq_mem_Icc_of_mapsTo (Dynamics.mapsTo_logisticMap_unitInterval hμ0 hμ4)
    hε0 hε1 hh hx0 n

/-- For `0 ≤ ε ≤ 1` and causal `h`, orbits of the delayed full logistic map
`coupledDelaySeq Dynamics.fullLogisticMap ε h` starting in `[0, 1]` stay in `[0, 1]`. -/
theorem coupledDelaySeq_fullLogisticMap_mem_unitInterval {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coupledDelaySeq Dynamics.fullLogisticMap ε h x0 n ∈ Set.Icc (0 : ℝ) 1 :=
  coupledDelaySeq_mem_Icc_of_mapsTo Dynamics.mapsTo_fullLogisticMap_unitInterval
    hε0 hε1 hh hx0 n

/-- For `0 ≤ c ≤ 2`, `0 ≤ ε ≤ 1`, and causal `h`, orbits of the delayed tent family
`coupledDelaySeq (Dynamics.tentMapFamily c) ε h` starting in `[0, 1]` stay in `[0, 1]`. -/
theorem coupledDelaySeq_tentMapFamily_mem_unitInterval {c ε : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {h : ℕ → ℕ} (hh : IsCausalDelay h) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coupledDelaySeq (Dynamics.tentMapFamily c) ε h x0 n ∈ Set.Icc (0 : ℝ) 1 :=
  coupledDelaySeq_mem_Icc_of_mapsTo (Dynamics.mapsTo_tentMapFamily_unitInterval hc0 hc2)
    hε0 hε1 hh hx0 n

/-- For `0 ≤ ε ≤ 1` and causal `h`, orbits of the delayed full tent map
`coupledDelaySeq Dynamics.tentMap ε h` starting in `[0, 1]` stay in `[0, 1]`. -/
theorem coupledDelaySeq_tentMap_mem_unitInterval {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coupledDelaySeq Dynamics.tentMap ε h x0 n ∈ Set.Icc (0 : ℝ) 1 :=
  coupledDelaySeq_mem_Icc_of_mapsTo Dynamics.mapsTo_tentMap_Icc hε0 hε1 hh hx0 n

end InvariantIntervals

/-! ### 2. General Homogeneous Plateau Theorem -/

section GeneralPlateau

private lemma exists_plateau_interval {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (n : ℕ) : ∃ m : ℕ, T m ≤ n ∧ n < T (m + 1) := by
  classical
  have hex : ∃ m : ℕ, n < T (m + 1) :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hT_mono.id_le (n + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
  · rw [h0, hT0]
    exact Nat.zero_le n
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hnot : ¬ n < T (k + 1) := Nat.find_min hex (by omega)
    rw [hk]
    exact le_of_not_gt hnot

private lemma plateau_index_ge_of_ge {T : ℕ → ℕ} (hT_mono : StrictMono T)
    {M m n : ℕ} (hMn : T M ≤ n) (hnm : n < T (m + 1)) : M ≤ m := by
  have hlt : T M < T (m + 1) := lt_of_le_of_lt hMn hnm
  exact Nat.lt_succ_iff.mp (hT_mono.lt_iff_lt.mp hlt)

/-- **General homogeneous plateau theorem**: when `ε = 1`, `h` is a causal delay, and
`T : ℕ → ℕ` is a strictly increasing sequence with `T 0 = 0` satisfying
`T (m + 1) ≤ i + 1 ↔ T m ≤ h i` for all `m, i`, the homogeneous delayed orbit satisfies
`coupledDelaySeq f 1 h x0 n = f^[m] x0` on each plateau `[T m, T (m + 1))`. -/
theorem coupledDelaySeq_one_eq_iterate_of_plateau (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (x0 : ℝ) :
    ∀ m n : ℕ, T m ≤ n → n < T (m + 1) → coupledDelaySeq f 1 h x0 n = f^[m] x0 := by
  intro m n
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    intro hle hlt
    cases n with
    | zero =>
      have hm0 : m = 0 := by
        by_contra hne
        have hpos : 0 < m := Nat.pos_of_ne_zero hne
        have hTpos : 0 < T m := hT0 ▸ hT_mono hpos
        omega
      subst hm0
      rw [coupledDelaySeq_zero, Function.iterate_zero, id_eq]
    | succ i =>
      cases m with
      | zero =>
        exfalso
        have hnot : ¬ T 1 ≤ i + 1 := not_le_of_gt hlt
        rw [hT_step 0 i, hT0] at hnot
        exact hnot (Nat.zero_le (h i))
      | succ k =>
        have hle_h : T k ≤ h i := (hT_step k i).mp hle
        have hlt_h : h i < T (k + 1) := by
          by_contra hnot
          have hge : T (k + 1) ≤ h i := le_of_not_gt hnot
          have hbad : T (k + 1 + 1) ≤ i + 1 := (hT_step (k + 1) i).mpr hge
          exact not_le_of_gt hlt hbad
        have hprev : coupledDelaySeq f 1 h x0 (h i) = f^[k] x0 :=
          ih (h i) (Nat.lt_succ_of_le (hh.apply_le i)) k hle_h hlt_h
        rw [coupledDelaySeq_one_succ hh, hprev, Function.iterate_succ_apply']

end GeneralPlateau

/-! ### 3. Accumulation Points and Stability Preservation -/

section AccumulationAndStability

private lemma tendsto_coupledDelaySeq_one_iff (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (x0 xstar : ℝ) :
    Tendsto (coupledDelaySeq f 1 h x0) atTop (𝓝 xstar) ↔
      Tendsto (fun m : ℕ ↦ f^[m] x0) atTop (𝓝 xstar) := by
  rw [tendsto_atTop', tendsto_atTop']
  constructor
  · intro h1 s hs
    obtain ⟨N, hN⟩ := h1 s hs
    refine ⟨N, fun m hm ↦ ?_⟩
    have hmT : N ≤ T m := hm.trans (hT_mono.id_le m)
    have hlt : T m < T (m + 1) := hT_mono (Nat.lt_succ_self m)
    rw [← coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m (T m)
      le_rfl hlt]
    exact hN (T m) hmT
  · intro h2 s hs
    obtain ⟨M, hM⟩ := h2 s hs
    refine ⟨T M, fun n hn ↦ ?_⟩
    obtain ⟨m, hm1, hm2⟩ := exists_plateau_interval hT0 hT_mono n
    have hMm : M ≤ m := plateau_index_ge_of_ge hT_mono hn hm2
    rw [coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m n hm1 hm2]
    exact hM m hMm

/-- Under the homogeneous plateau hypotheses, the orbit range of `coupledDelaySeq f 1 h x0` equals
the orbit range of the undelayed iterates `m ↦ f^[m] x0`. -/
theorem range_coupledDelaySeq_one_eq_range_iterate (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (x0 : ℝ) :
    Set.range (coupledDelaySeq f 1 h x0) = Set.range (fun m : ℕ ↦ f^[m] x0) := by
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := exists_plateau_interval hT0 hT_mono n
    exact ⟨m, (coupledDelaySeq_one_eq_iterate_of_plateau
      f hh hT0 hT_mono hT_step x0 m n hm1 hm2).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨T m, ?_⟩
    exact coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m (T m)
      le_rfl (hT_mono (Nat.lt_succ_self m))

/-- Under the homogeneous plateau hypotheses, `coupledDelaySeq f 1 h x0` and `m ↦ f^[m] x0` have
the exact same accumulation points (`MapClusterPt`). -/
theorem mapClusterPt_coupledDelaySeq_one_iff (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (x0 y : ℝ) :
    MapClusterPt y atTop (coupledDelaySeq f 1 h x0) ↔
      MapClusterPt y atTop (fun m : ℕ ↦ f^[m] x0) := by
  simp only [mapClusterPt_iff_frequently, frequently_atTop]
  constructor
  · intro h1 s hs M
    obtain ⟨n, hn, hns⟩ := h1 s hs (T M)
    obtain ⟨m, hm1, hm2⟩ := exists_plateau_interval hT0 hT_mono n
    refine ⟨m, plateau_index_ge_of_ge hT_mono hn hm2, ?_⟩
    rwa [← coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m n hm1 hm2]
  · intro h2 s hs N
    obtain ⟨m, hm, hms⟩ := h2 s hs N
    refine ⟨T m, hm.trans (hT_mono.id_le m), ?_⟩
    rw [coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m (T m)
      le_rfl (hT_mono (Nat.lt_succ_self m))]
    exact hms

/-- Under the homogeneous plateau hypotheses, Lyapunov stability of `xstar` for
`coupledDelaySeq f 1 h` is equivalent to Lyapunov stability for `fun x0 m ↦ f^[m] x0`. -/
theorem isLyapunovStable_coupledDelaySeq_one_iff (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (xstar : ℝ) :
    IsLyapunovStable (coupledDelaySeq f 1 h) xstar ↔
      IsLyapunovStable (fun x0 m ↦ f^[m] x0) xstar := by
  rw [isLyapunovStable_iff, isLyapunovStable_iff]
  have hbound_iff : ∀ x0 ε : ℝ,
      (∀ n : ℕ, |coupledDelaySeq f 1 h x0 n - xstar| < ε) ↔
        (∀ m : ℕ, |f^[m] x0 - xstar| < ε) := by
    intro x0 ε
    constructor
    · intro h1 m
      have hlt := hT_mono (Nat.lt_succ_self m)
      rw [← coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m (T m)
        le_rfl hlt]
      exact h1 (T m)
    · intro h2 n
      obtain ⟨m, hm1, hm2⟩ := exists_plateau_interval hT0 hT_mono n
      rw [coupledDelaySeq_one_eq_iterate_of_plateau f hh hT0 hT_mono hT_step x0 m n hm1 hm2]
      exact h2 m
  constructor
  · intro hstab ε hε
    obtain ⟨η, hη, hball⟩ := hstab ε hε
    exact ⟨η, hη, fun x0 hx0 ↦ (hbound_iff x0 ε).mp (hball x0 hx0)⟩
  · intro hstab ε hε
    obtain ⟨η, hη, hball⟩ := hstab ε hε
    exact ⟨η, hη, fun x0 hx0 ↦ (hbound_iff x0 ε).mpr (hball x0 hx0)⟩

/-- Under the homogeneous plateau hypotheses, local attractivity of `xstar` for
`coupledDelaySeq f 1 h` is equivalent to local attractivity for `fun x0 m ↦ f^[m] x0`. -/
theorem isLocallyAttractive_coupledDelaySeq_one_iff (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (xstar : ℝ) :
    IsLocallyAttractive (coupledDelaySeq f 1 h) xstar ↔
      IsLocallyAttractive (fun x0 m ↦ f^[m] x0) xstar := by
  rw [isLocallyAttractive_iff, isLocallyAttractive_iff]
  constructor
  · rintro ⟨η, hη, hattr⟩
    exact ⟨η, hη, fun x0 hx0 ↦
      (tendsto_coupledDelaySeq_one_iff f hh hT0 hT_mono hT_step x0 xstar).mp (hattr x0 hx0)⟩
  · rintro ⟨η, hη, hattr⟩
    exact ⟨η, hη, fun x0 hx0 ↦
      (tendsto_coupledDelaySeq_one_iff f hh hT0 hT_mono hT_step x0 xstar).mpr (hattr x0 hx0)⟩

/-- Under the homogeneous plateau hypotheses, asymptotic stability of `xstar` for
`coupledDelaySeq f 1 h` is equivalent to asymptotic stability for `fun x0 m ↦ f^[m] x0`. -/
theorem isAsymptoticallyStable_coupledDelaySeq_one_iff (f : ℝ → ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) {T : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_step : ∀ m i : ℕ, T (m + 1) ≤ i + 1 ↔ T m ≤ h i) (xstar : ℝ) :
    IsAsymptoticallyStable (coupledDelaySeq f 1 h) xstar ↔
      IsAsymptoticallyStable (fun x0 m ↦ f^[m] x0) xstar := by
  rw [isAsymptoticallyStable_iff, isAsymptoticallyStable_iff]
  exact and_congr
    (isLyapunovStable_coupledDelaySeq_one_iff f hh hT0 hT_mono hT_step xstar)
    (isLocallyAttractive_coupledDelaySeq_one_iff f hh hT0 hT_mono hT_step xstar)

end AccumulationAndStability

/-! ### 4. Proportional Quotient Delay Plateaus -/

section ProportionalPlateaus

/-- Plateau endpoint `T_m = (k ^ m - 1) / (k - 1)` for the homogeneous proportional quotient delay
`natDivDelay k`. -/
def propPlateauEndpoint (k m : ℕ) : ℕ :=
  (k ^ m - 1) / (k - 1)

/-- Definitional equality for `propPlateauEndpoint`. -/
theorem propPlateauEndpoint_def (k m : ℕ) :
    propPlateauEndpoint k m = (k ^ m - 1) / (k - 1) := by
  rfl

/-- Initial plateau endpoint `propPlateauEndpoint k 0 = 0`. -/
@[simp]
theorem propPlateauEndpoint_zero (k : ℕ) :
    propPlateauEndpoint k 0 = 0 := by
  rw [propPlateauEndpoint_def]
  simp

private lemma propPlateauEndpoint_mul_sub_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    propPlateauEndpoint k m * (k - 1) = k ^ m - 1 ∧
      propPlateauEndpoint k (m + 1) = k * propPlateauEndpoint k m + 1 := by
  have hk_pos : 0 < k - 1 := by omega
  induction m with
  | zero =>
    have h0 : propPlateauEndpoint k 0 * (k - 1) = k ^ 0 - 1 := by simp
    have h1 : propPlateauEndpoint k 1 = k * propPlateauEndpoint k 0 + 1 := by
      rw [propPlateauEndpoint_def, propPlateauEndpoint_zero, mul_zero, zero_add, pow_one]
      exact Nat.div_self hk_pos
    exact ⟨h0, h1⟩
  | succ m ih =>
    obtain ⟨ih_mul, ih_succ⟩ := ih
    have hpow_m_pos : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
    have hpow_pos : 1 ≤ k ^ (m + 1) := Nat.one_le_pow (m + 1) k (by omega)
    have hmul_next : propPlateauEndpoint k (m + 1) * (k - 1) = k ^ (m + 1) - 1 := by
      rw [ih_succ, add_mul, one_mul, mul_assoc, ih_mul]
      have hsub : k * (k ^ m - 1) + k = k ^ (m + 1) := by
        rw [← mul_add_one, Nat.sub_add_cancel hpow_m_pos, pow_succ']
      omega
    have hdiv_eq : k ^ (m + 2) - 1 = (k * propPlateauEndpoint k (m + 1) + 1) * (k - 1) := by
      have hmul_k : k * (k ^ (m + 1) - 1) + k = k ^ (m + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel hpow_pos]
        ring
      have hmul_rhs : (k * propPlateauEndpoint k (m + 1) + 1) * (k - 1) =
          k * (k ^ (m + 1) - 1) + (k - 1) := by
        rw [add_mul, one_mul, mul_assoc, hmul_next]
      omega
    have hsucc_next : propPlateauEndpoint k (m + 2) = k * propPlateauEndpoint k (m + 1) + 1 := by
      rw [propPlateauEndpoint_def, hdiv_eq, Nat.mul_div_cancel _ hk_pos]
    exact ⟨hmul_next, hsucc_next⟩

/-- Recurrence relation `T_{m+1} = k * T_m + 1` for `2 ≤ k`. -/
theorem propPlateauEndpoint_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    propPlateauEndpoint k (m + 1) = k * propPlateauEndpoint k m + 1 :=
  (propPlateauEndpoint_mul_sub_one hk m).2

/-- First plateau endpoint `propPlateauEndpoint k 1 = 1` for `2 ≤ k`. -/
theorem propPlateauEndpoint_one {k : ℕ} (hk : 2 ≤ k) :
    propPlateauEndpoint k 1 = 1 := by
  rw [propPlateauEndpoint_succ hk 0, propPlateauEndpoint_zero, mul_zero, zero_add]

/-- Plateau length `T_{m+1} - T_m = k ^ m` for `2 ≤ k`. -/
theorem propPlateauEndpoint_sub_eq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    propPlateauEndpoint k (m + 1) - propPlateauEndpoint k m = k ^ m := by
  have hmul := (propPlateauEndpoint_mul_sub_one hk m).1
  have hsucc := propPlateauEndpoint_succ hk m
  have hpow : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
  have hk_add : k = (k - 1) + 1 := by omega
  have hsplit : k * propPlateauEndpoint k m =
      propPlateauEndpoint k m * (k - 1) + propPlateauEndpoint k m := by
    calc
      k * propPlateauEndpoint k m = ((k - 1) + 1) * propPlateauEndpoint k m := by
        rw [← hk_add]
      _ = propPlateauEndpoint k m * (k - 1) + propPlateauEndpoint k m := by ring
  rw [hsucc, hsplit, hmul]
  omega

/-- For `2 ≤ k`, `m ↦ propPlateauEndpoint k m` is strictly increasing. -/
theorem strictMono_propPlateauEndpoint {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (propPlateauEndpoint k) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [propPlateauEndpoint_succ hk]
  nlinarith

/-- For `2 ≤ k`, `propPlateauEndpoint k` tends to `atTop` along `atTop`. -/
theorem tendsto_propPlateauEndpoint_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (propPlateauEndpoint k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun _ hm ↦ hm.trans ((strictMono_propPlateauEndpoint hk).id_le _)⟩

/-- Step equivalence `T_{m+1} ≤ i + 1 ↔ T_m ≤ natDivDelay k i` for `2 ≤ k`. -/
theorem propPlateauEndpoint_le_succ_iff_natDivDelay {k : ℕ} (hk : 2 ≤ k) (m i : ℕ) :
    propPlateauEndpoint k (m + 1) ≤ i + 1 ↔ propPlateauEndpoint k m ≤ natDivDelay k i := by
  rw [propPlateauEndpoint_succ hk, Nat.add_le_add_iff_right, mul_comm,
    ← Nat.le_div_iff_mul_le (by omega : 0 < k), natDivDelay_apply]

/-- Homogeneous plateau formula for `natDivDelay k` (`2 ≤ k`): whenever
`propPlateauEndpoint k m ≤ n < propPlateauEndpoint k (m + 1)`, we have
`coupledDelaySeq f 1 (natDivDelay k) x0 n = f^[m] x0`. -/
theorem coupledDelaySeq_one_natDivDelay_eq_iterate (f : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (x0 : ℝ) {m n : ℕ} (hlo : propPlateauEndpoint k m ≤ n)
    (hhi : n < propPlateauEndpoint k (m + 1)) :
    coupledDelaySeq f 1 (natDivDelay k) x0 n = f^[m] x0 :=
  coupledDelaySeq_one_eq_iterate_of_plateau f (isCausalDelay_natDivDelay k)
    (propPlateauEndpoint_zero k) (strictMono_propPlateauEndpoint hk)
    (propPlateauEndpoint_le_succ_iff_natDivDelay hk) x0 m n hlo hhi

/-- Homogeneous plateau formula for the proportional delay `propDelay (1 / k)` (`2 ≤ k`):
whenever `propPlateauEndpoint k m ≤ n < propPlateauEndpoint k (m + 1)`, we have
`coupledDelaySeq f 1 (propDelay (1 / (k : ℝ))) x0 n = f^[m] x0`. -/
theorem coupledDelaySeq_one_propDelay_inv_eq_iterate (f : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (x0 : ℝ) {m n : ℕ} (hlo : propPlateauEndpoint k m ≤ n)
    (hhi : n < propPlateauEndpoint k (m + 1)) :
    coupledDelaySeq f 1 (propDelay (1 / (k : ℝ))) x0 n = f^[m] x0 := by
  have hfun : propDelay (1 / (k : ℝ)) = natDivDelay k :=
    funext (propDelay_inv_natCast_eq (by omega : 1 ≤ k))
  rw [hfun]
  exact coupledDelaySeq_one_natDivDelay_eq_iterate f hk x0 hlo hhi

/-- Orbit range equality for homogeneous `natDivDelay k` (`2 ≤ k`). -/
theorem range_coupledDelaySeq_one_natDivDelay (f : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) (x0 : ℝ) :
    Set.range (coupledDelaySeq f 1 (natDivDelay k) x0) = Set.range (fun m : ℕ ↦ f^[m] x0) :=
  range_coupledDelaySeq_one_eq_range_iterate f (isCausalDelay_natDivDelay k)
    (propPlateauEndpoint_zero k) (strictMono_propPlateauEndpoint hk)
    (propPlateauEndpoint_le_succ_iff_natDivDelay hk) x0

/-- Accumulation-point equivalence for homogeneous `natDivDelay k` (`2 ≤ k`). -/
theorem mapClusterPt_coupledDelaySeq_one_natDivDelay_iff (f : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (x0 y : ℝ) :
    MapClusterPt y atTop (coupledDelaySeq f 1 (natDivDelay k) x0) ↔
      MapClusterPt y atTop (fun m : ℕ ↦ f^[m] x0) :=
  mapClusterPt_coupledDelaySeq_one_iff f (isCausalDelay_natDivDelay k)
    (propPlateauEndpoint_zero k) (strictMono_propPlateauEndpoint hk)
    (propPlateauEndpoint_le_succ_iff_natDivDelay hk) x0 y

/-- Lyapunov stability equivalence for homogeneous `natDivDelay k` (`2 ≤ k`). -/
theorem isLyapunovStable_coupledDelaySeq_one_natDivDelay_iff (f : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (xstar : ℝ) :
    IsLyapunovStable (coupledDelaySeq f 1 (natDivDelay k)) xstar ↔
      IsLyapunovStable (fun x0 m ↦ f^[m] x0) xstar :=
  isLyapunovStable_coupledDelaySeq_one_iff f (isCausalDelay_natDivDelay k)
    (propPlateauEndpoint_zero k) (strictMono_propPlateauEndpoint hk)
    (propPlateauEndpoint_le_succ_iff_natDivDelay hk) xstar

/-- Local attractivity equivalence for homogeneous `natDivDelay k` (`2 ≤ k`). -/
theorem isLocallyAttractive_coupledDelaySeq_one_natDivDelay_iff (f : ℝ → ℝ) {k : ℕ}
    (hk : 2 ≤ k) (xstar : ℝ) :
    IsLocallyAttractive (coupledDelaySeq f 1 (natDivDelay k)) xstar ↔
      IsLocallyAttractive (fun x0 m ↦ f^[m] x0) xstar :=
  isLocallyAttractive_coupledDelaySeq_one_iff f (isCausalDelay_natDivDelay k)
    (propPlateauEndpoint_zero k) (strictMono_propPlateauEndpoint hk)
    (propPlateauEndpoint_le_succ_iff_natDivDelay hk) xstar

/-- Asymptotic stability equivalence for homogeneous `natDivDelay k` (`2 ≤ k`). -/
theorem isAsymptoticallyStable_coupledDelaySeq_one_natDivDelay_iff (f : ℝ → ℝ) {k : ℕ}
    (hk : 2 ≤ k) (xstar : ℝ) :
    IsAsymptoticallyStable (coupledDelaySeq f 1 (natDivDelay k)) xstar ↔
      IsAsymptoticallyStable (fun x0 m ↦ f^[m] x0) xstar :=
  isAsymptoticallyStable_coupledDelaySeq_one_iff f (isCausalDelay_natDivDelay k)
    (propPlateauEndpoint_zero k) (strictMono_propPlateauEndpoint hk)
    (propPlateauEndpoint_le_succ_iff_natDivDelay hk) xstar

/-- Explicit plateau endpoint `propPlateauEndpoint 4 1 = 1`. -/
theorem propPlateauEndpoint_four_one : propPlateauEndpoint 4 1 = 1 :=
  propPlateauEndpoint_one (by decide)

/-- Explicit plateau endpoint `propPlateauEndpoint 4 2 = 5`. -/
theorem propPlateauEndpoint_four_two : propPlateauEndpoint 4 2 = 5 := by
  rw [propPlateauEndpoint_succ (by decide) 1, propPlateauEndpoint_four_one]

/-- Explicit plateau endpoint `propPlateauEndpoint 4 3 = 21`. -/
theorem propPlateauEndpoint_four_three : propPlateauEndpoint 4 3 = 21 := by
  rw [propPlateauEndpoint_succ (by decide) 2, propPlateauEndpoint_four_two]

/-- Explicit plateau endpoint `propPlateauEndpoint 4 4 = 85`. -/
theorem propPlateauEndpoint_four_four : propPlateauEndpoint 4 4 = 85 := by
  rw [propPlateauEndpoint_succ (by decide) 3, propPlateauEndpoint_four_three]

/-- Explicit plateau endpoint `propPlateauEndpoint 4 9 = 87381`. -/
theorem propPlateauEndpoint_four_nine : propPlateauEndpoint 4 9 = 87381 := by
  rw [propPlateauEndpoint_def]
  norm_num

/-- Explicit plateau endpoint `propPlateauEndpoint 4 10 = 349525`. -/
theorem propPlateauEndpoint_four_ten : propPlateauEndpoint 4 10 = 349525 := by
  rw [propPlateauEndpoint_def]
  norm_num

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_n = f x0` whenever `1 ≤ n ≤ 4`. -/
theorem coupledDelaySeq_one_natDivFour_of_one_le_le_four (f : ℝ → ℝ) (x0 : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 n = f x0 := by
  have h := coupledDelaySeq_one_natDivDelay_eq_iterate f (by decide : 2 ≤ 4) x0
    (m := 1) (n := n)
    (by rw [propPlateauEndpoint_four_one]; exact hn1)
    (by rw [propPlateauEndpoint_four_two]; omega)
  simpa using h

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_n = f^[2] x0` whenever `5 ≤ n ≤ 20`. -/
theorem coupledDelaySeq_one_natDivFour_of_five_le_le_twenty (f : ℝ → ℝ) (x0 : ℝ) {n : ℕ}
    (hn5 : 5 ≤ n) (hn20 : n ≤ 20) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 n = f^[2] x0 :=
  coupledDelaySeq_one_natDivDelay_eq_iterate f (by decide : 2 ≤ 4) x0 (m := 2) (n := n)
    (by rw [propPlateauEndpoint_four_two]; exact hn5)
    (by rw [propPlateauEndpoint_four_three]; omega)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_n = f^[3] x0` whenever `21 ≤ n ≤ 84`. -/
theorem coupledDelaySeq_one_natDivFour_of_twentyOne_le_le_eightyFour (f : ℝ → ℝ) (x0 : ℝ)
    {n : ℕ} (hn21 : 21 ≤ n) (hn84 : n ≤ 84) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 n = f^[3] x0 :=
  coupledDelaySeq_one_natDivDelay_eq_iterate f (by decide : 2 ≤ 4) x0 (m := 3) (n := n)
    (by rw [propPlateauEndpoint_four_three]; exact hn21)
    (by rw [propPlateauEndpoint_four_four]; omega)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_3 = f x0`. -/
theorem coupledDelaySeq_one_natDivFour_three (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 3 = f x0 :=
  coupledDelaySeq_one_natDivFour_of_one_le_le_four f x0 (by decide) (by decide)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_15 = f^[2] x0`. -/
theorem coupledDelaySeq_one_natDivFour_fifteen (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 15 = f^[2] x0 :=
  coupledDelaySeq_one_natDivFour_of_five_le_le_twenty f x0 (by decide) (by decide)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_63 = f^[3] x0`. -/
theorem coupledDelaySeq_one_natDivFour_sixtyThree (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 63 = f^[3] x0 :=
  coupledDelaySeq_one_natDivFour_of_twentyOne_le_le_eightyFour f x0 (by decide) (by decide)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_50 = f^[3] x0`. -/
theorem coupledDelaySeq_one_natDivFour_fifty (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 50 = f^[3] x0 :=
  coupledDelaySeq_one_natDivFour_of_twentyOne_le_le_eightyFour f x0 (by decide) (by decide)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_100 = f^[4] x0`. -/
theorem coupledDelaySeq_one_natDivFour_hundred (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 100 = f^[4] x0 :=
  coupledDelaySeq_one_natDivDelay_eq_iterate f (by decide : 2 ≤ 4) x0 (m := 4) (n := 100)
    (by rw [propPlateauEndpoint_four_four]; decide)
    (by
      rw [propPlateauEndpoint_succ (by decide) 4, propPlateauEndpoint_four_four]
      decide)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, `x_(10^5) = f^[9] x0`. -/
theorem coupledDelaySeq_one_natDivFour_ten_pow_five (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 (10 ^ 5) = f^[9] x0 :=
  coupledDelaySeq_one_natDivDelay_eq_iterate f (by decide : 2 ≤ 4) x0 (m := 9) (n := 10 ^ 5)
    (by rw [propPlateauEndpoint_four_nine]; norm_num)
    (by rw [propPlateauEndpoint_four_ten]; norm_num)

/-- For `h(i) = ⌊i / 4⌋` and `ε = 1`, the `100`-th iterate of `f` appears at
`propPlateauEndpoint 4 100`. -/
theorem coupledDelaySeq_one_natDivFour_plateau_hundred (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (natDivDelay 4) x0 (propPlateauEndpoint 4 100) = f^[100] x0 :=
  coupledDelaySeq_one_natDivDelay_eq_iterate f (by decide : 2 ≤ 4) x0
    (m := 100) (n := propPlateauEndpoint 4 100)
    le_rfl (strictMono_propPlateauEndpoint (by decide) (Nat.lt_succ_self 100))

end ProportionalPlateaus

/-! ### 5. Sublinear Square-Root Delay Plateaus -/

section SqrtPlateaus

/-- Plateau endpoint sequence `T_0 = 0`, `T_{m+1} = c ^ 2 * T_m ^ 2 + 1` for the homogeneous
square-root delay `sqrtDivDelay c`. -/
def sqrtPlateauEndpoint (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => c ^ 2 * (sqrtPlateauEndpoint c m) ^ 2 + 1

/-- Initial plateau endpoint `sqrtPlateauEndpoint c 0 = 0`. -/
@[simp]
theorem sqrtPlateauEndpoint_zero (c : ℕ) :
    sqrtPlateauEndpoint c 0 = 0 := by
  rfl

/-- First plateau endpoint `sqrtPlateauEndpoint c 1 = 1`. -/
theorem sqrtPlateauEndpoint_one (c : ℕ) :
    sqrtPlateauEndpoint c 1 = 1 := by
  change c ^ 2 * (sqrtPlateauEndpoint c 0) ^ 2 + 1 = 1
  simp

/-- One-step recurrence `T_{m+1} = c ^ 2 * T_m ^ 2 + 1` for `sqrtPlateauEndpoint`. -/
@[simp, grind =]
theorem sqrtPlateauEndpoint_succ (c m : ℕ) :
    sqrtPlateauEndpoint c (m + 1) = c ^ 2 * (sqrtPlateauEndpoint c m) ^ 2 + 1 := by
  rfl

/-- For `1 ≤ c`, `m ↦ sqrtPlateauEndpoint c m` is strictly increasing. -/
theorem strictMono_sqrtPlateauEndpoint {c : ℕ} (hc : 1 ≤ c) :
    StrictMono (sqrtPlateauEndpoint c) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [sqrtPlateauEndpoint_succ]
  have hc2 : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc
  have hsq : sqrtPlateauEndpoint c m ≤ (sqrtPlateauEndpoint c m) ^ 2 := by
    nlinarith
  nlinarith

/-- For `1 ≤ c`, `sqrtPlateauEndpoint c` tends to `atTop` along `atTop`. -/
theorem tendsto_sqrtPlateauEndpoint_atTop {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (sqrtPlateauEndpoint c) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun _ hm ↦ hm.trans ((strictMono_sqrtPlateauEndpoint hc).id_le _)⟩

/-- Step equivalence `T_{m+1} ≤ i + 1 ↔ T_m ≤ sqrtDivDelay c i` for `1 ≤ c`. -/
theorem sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay {c : ℕ} (hc : 1 ≤ c) (m i : ℕ) :
    sqrtPlateauEndpoint c (m + 1) ≤ i + 1 ↔ sqrtPlateauEndpoint c m ≤ sqrtDivDelay c i := by
  have hsq : c ^ 2 * (sqrtPlateauEndpoint c m) ^ 2 =
      (c * sqrtPlateauEndpoint c m) * (c * sqrtPlateauEndpoint c m) := by ring
  rw [sqrtPlateauEndpoint_succ, Nat.add_le_add_iff_right, hsq, ← Nat.le_sqrt, mul_comm c _,
    ← Nat.le_div_iff_mul_le hc, sqrtDivDelay_apply]

/-- Homogeneous plateau formula for `sqrtDivDelay c` (`1 ≤ c`): whenever
`sqrtPlateauEndpoint c m ≤ n < sqrtPlateauEndpoint c (m + 1)`, we have
`coupledDelaySeq f 1 (sqrtDivDelay c) x0 n = f^[m] x0`. -/
theorem coupledDelaySeq_one_sqrtDivDelay_eq_iterate (f : ℝ → ℝ) {c : ℕ} (hc : 1 ≤ c)
    (x0 : ℝ) {m n : ℕ} (hlo : sqrtPlateauEndpoint c m ≤ n)
    (hhi : n < sqrtPlateauEndpoint c (m + 1)) :
    coupledDelaySeq f 1 (sqrtDivDelay c) x0 n = f^[m] x0 :=
  coupledDelaySeq_one_eq_iterate_of_plateau f (isCausalDelay_sqrtDivDelay c)
    (sqrtPlateauEndpoint_zero c) (strictMono_sqrtPlateauEndpoint hc)
    (sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay hc) x0 m n hlo hhi

/-- Homogeneous plateau formula for the sublinear square-root delay
`sublinearPropDelay (1 / c) (1 / 2)` (`1 ≤ c`): whenever
`sqrtPlateauEndpoint c m ≤ n < sqrtPlateauEndpoint c (m + 1)`, we have
`coupledDelaySeq f 1 (sublinearPropDelay (1 / (c : ℝ)) (1 / 2)) x0 n = f^[m] x0`. -/
theorem coupledDelaySeq_one_sublinearPropDelay_inv_half_eq_iterate (f : ℝ → ℝ) {c : ℕ}
    (hc : 1 ≤ c) (x0 : ℝ) {m n : ℕ} (hlo : sqrtPlateauEndpoint c m ≤ n)
    (hhi : n < sqrtPlateauEndpoint c (m + 1)) :
    coupledDelaySeq f 1 (sublinearPropDelay (1 / (c : ℝ)) (1 / 2)) x0 n = f^[m] x0 := by
  have hfun : sublinearPropDelay (1 / (c : ℝ)) (1 / 2) = sqrtDivDelay c :=
    funext (sublinearPropDelay_inv_natCast_half_eq hc)
  rw [hfun]
  exact coupledDelaySeq_one_sqrtDivDelay_eq_iterate f hc x0 hlo hhi

/-- Orbit range equality for homogeneous `sqrtDivDelay c` (`1 ≤ c`). -/
theorem range_coupledDelaySeq_one_sqrtDivDelay (f : ℝ → ℝ) {c : ℕ} (hc : 1 ≤ c) (x0 : ℝ) :
    Set.range (coupledDelaySeq f 1 (sqrtDivDelay c) x0) = Set.range (fun m : ℕ ↦ f^[m] x0) :=
  range_coupledDelaySeq_one_eq_range_iterate f (isCausalDelay_sqrtDivDelay c)
    (sqrtPlateauEndpoint_zero c) (strictMono_sqrtPlateauEndpoint hc)
    (sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay hc) x0

/-- Accumulation-point equivalence for homogeneous `sqrtDivDelay c` (`1 ≤ c`). -/
theorem mapClusterPt_coupledDelaySeq_one_sqrtDivDelay_iff (f : ℝ → ℝ) {c : ℕ} (hc : 1 ≤ c)
    (x0 y : ℝ) :
    MapClusterPt y atTop (coupledDelaySeq f 1 (sqrtDivDelay c) x0) ↔
      MapClusterPt y atTop (fun m : ℕ ↦ f^[m] x0) :=
  mapClusterPt_coupledDelaySeq_one_iff f (isCausalDelay_sqrtDivDelay c)
    (sqrtPlateauEndpoint_zero c) (strictMono_sqrtPlateauEndpoint hc)
    (sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay hc) x0 y

/-- Lyapunov stability equivalence for homogeneous `sqrtDivDelay c` (`1 ≤ c`). -/
theorem isLyapunovStable_coupledDelaySeq_one_sqrtDivDelay_iff (f : ℝ → ℝ) {c : ℕ} (hc : 1 ≤ c)
    (xstar : ℝ) :
    IsLyapunovStable (coupledDelaySeq f 1 (sqrtDivDelay c)) xstar ↔
      IsLyapunovStable (fun x0 m ↦ f^[m] x0) xstar :=
  isLyapunovStable_coupledDelaySeq_one_iff f (isCausalDelay_sqrtDivDelay c)
    (sqrtPlateauEndpoint_zero c) (strictMono_sqrtPlateauEndpoint hc)
    (sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay hc) xstar

/-- Local attractivity equivalence for homogeneous `sqrtDivDelay c` (`1 ≤ c`). -/
theorem isLocallyAttractive_coupledDelaySeq_one_sqrtDivDelay_iff (f : ℝ → ℝ) {c : ℕ}
    (hc : 1 ≤ c) (xstar : ℝ) :
    IsLocallyAttractive (coupledDelaySeq f 1 (sqrtDivDelay c)) xstar ↔
      IsLocallyAttractive (fun x0 m ↦ f^[m] x0) xstar :=
  isLocallyAttractive_coupledDelaySeq_one_iff f (isCausalDelay_sqrtDivDelay c)
    (sqrtPlateauEndpoint_zero c) (strictMono_sqrtPlateauEndpoint hc)
    (sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay hc) xstar

/-- Asymptotic stability equivalence for homogeneous `sqrtDivDelay c` (`1 ≤ c`). -/
theorem isAsymptoticallyStable_coupledDelaySeq_one_sqrtDivDelay_iff (f : ℝ → ℝ) {c : ℕ}
    (hc : 1 ≤ c) (xstar : ℝ) :
    IsAsymptoticallyStable (coupledDelaySeq f 1 (sqrtDivDelay c)) xstar ↔
      IsAsymptoticallyStable (fun x0 m ↦ f^[m] x0) xstar :=
  isAsymptoticallyStable_coupledDelaySeq_one_iff f (isCausalDelay_sqrtDivDelay c)
    (sqrtPlateauEndpoint_zero c) (strictMono_sqrtPlateauEndpoint hc)
    (sqrtPlateauEndpoint_le_succ_iff_sqrtDivDelay hc) xstar

/-- Explicit endpoint `sqrtPlateauEndpoint 2 1 = 1`. -/
theorem sqrtPlateauEndpoint_two_one : sqrtPlateauEndpoint 2 1 = 1 :=
  sqrtPlateauEndpoint_one 2

/-- Explicit endpoint `sqrtPlateauEndpoint 2 2 = 5`. -/
theorem sqrtPlateauEndpoint_two_two : sqrtPlateauEndpoint 2 2 = 5 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_two_one]
  norm_num

/-- Explicit endpoint `sqrtPlateauEndpoint 2 3 = 101`. -/
theorem sqrtPlateauEndpoint_two_three : sqrtPlateauEndpoint 2 3 = 101 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_two_two]
  norm_num

/-- Explicit endpoint `sqrtPlateauEndpoint 2 4 = 40805`. -/
theorem sqrtPlateauEndpoint_two_four : sqrtPlateauEndpoint 2 4 = 40805 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_two_three]
  norm_num

/-- Explicit endpoint `sqrtPlateauEndpoint 2 5 = 6660192101`. -/
theorem sqrtPlateauEndpoint_two_five : sqrtPlateauEndpoint 2 5 = 6660192101 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_two_four]
  norm_num

/-- For `h(i) = ⌊√i / 2⌋` and `ε = 1`, `x_(10^3) = f^[3] x0`. -/
theorem coupledDelaySeq_one_sqrtDivTwo_ten_pow_three (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (sqrtDivDelay 2) x0 (10 ^ 3) = f^[3] x0 :=
  coupledDelaySeq_one_sqrtDivDelay_eq_iterate f (by decide : 1 ≤ 2) x0 (m := 3) (n := 10 ^ 3)
    (by rw [sqrtPlateauEndpoint_two_three]; norm_num)
    (by rw [sqrtPlateauEndpoint_two_four]; norm_num)

/-- For `h(i) = ⌊√i / 2⌋` and `ε = 1`, `x_(10^5 + j) = f^[4] x0` for all `j < 100`. -/
theorem coupledDelaySeq_one_sqrtDivTwo_ten_pow_five_add (f : ℝ → ℝ) (x0 : ℝ) {j : ℕ}
    (hj : j < 100) :
    coupledDelaySeq f 1 (sqrtDivDelay 2) x0 (10 ^ 5 + j) = f^[4] x0 :=
  coupledDelaySeq_one_sqrtDivDelay_eq_iterate f (by decide : 1 ≤ 2) x0
    (m := 4) (n := 10 ^ 5 + j)
    (by rw [sqrtPlateauEndpoint_two_four]; omega)
    (by rw [sqrtPlateauEndpoint_two_five]; omega)

/-- For `h(i) = ⌊√i / 2⌋` and `ε = 1`, `x_(10^7) = f^[4] x0`. -/
theorem coupledDelaySeq_one_sqrtDivTwo_ten_pow_seven (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (sqrtDivDelay 2) x0 (10 ^ 7) = f^[4] x0 :=
  coupledDelaySeq_one_sqrtDivDelay_eq_iterate f (by decide : 1 ≤ 2) x0 (m := 4) (n := 10 ^ 7)
    (by rw [sqrtPlateauEndpoint_two_four]; norm_num)
    (by rw [sqrtPlateauEndpoint_two_five]; norm_num)

/-- For `h(i) = ⌊√i / 2⌋` and `ε = 1`, `x_(10^8) = f^[4] x0`. -/
theorem coupledDelaySeq_one_sqrtDivTwo_ten_pow_eight (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (sqrtDivDelay 2) x0 (10 ^ 8) = f^[4] x0 :=
  coupledDelaySeq_one_sqrtDivDelay_eq_iterate f (by decide : 1 ≤ 2) x0 (m := 4) (n := 10 ^ 8)
    (by rw [sqrtPlateauEndpoint_two_four]; norm_num)
    (by rw [sqrtPlateauEndpoint_two_five]; norm_num)

/-- Explicit endpoint `sqrtPlateauEndpoint 4 1 = 1`. -/
theorem sqrtPlateauEndpoint_four_one : sqrtPlateauEndpoint 4 1 = 1 :=
  sqrtPlateauEndpoint_one 4

/-- Explicit endpoint `sqrtPlateauEndpoint 4 2 = 17`. -/
theorem sqrtPlateauEndpoint_four_two : sqrtPlateauEndpoint 4 2 = 17 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_four_one]
  norm_num

/-- Explicit endpoint `sqrtPlateauEndpoint 4 3 = 4625`. -/
theorem sqrtPlateauEndpoint_four_three : sqrtPlateauEndpoint 4 3 = 4625 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_four_two]
  norm_num

/-- Explicit endpoint `sqrtPlateauEndpoint 4 4 = 342250001`. -/
theorem sqrtPlateauEndpoint_four_four : sqrtPlateauEndpoint 4 4 = 342250001 := by
  rw [sqrtPlateauEndpoint_succ, sqrtPlateauEndpoint_four_three]
  norm_num

/-- For `h(i) = ⌊√i / 4⌋` and `ε = 1`, `x_(10^8) = f^[3] x0`. -/
theorem coupledDelaySeq_one_sqrtDivFour_ten_pow_eight (f : ℝ → ℝ) (x0 : ℝ) :
    coupledDelaySeq f 1 (sqrtDivDelay 4) x0 (10 ^ 8) = f^[3] x0 :=
  coupledDelaySeq_one_sqrtDivDelay_eq_iterate f (by decide : 1 ≤ 4) x0 (m := 3) (n := 10 ^ 8)
    (by rw [sqrtPlateauEndpoint_four_three]; norm_num)
    (by rw [sqrtPlateauEndpoint_four_four]; norm_num)

end SqrtPlateaus

/-! ### 6. Homogeneous Linear Map and Power-Law Growth -/

section LinearPowerLaw

private lemma iterate_mul_left (b x0 : ℝ) (m : ℕ) :
    (fun x : ℝ ↦ b * x)^[m] x0 = b ^ m * x0 := by
  induction m generalizing x0 with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (b * x0), pow_succ']
    ring

private lemma three_mul_propPlateauEndpoint_four_add_one (m : ℕ) :
    3 * propPlateauEndpoint 4 m + 1 = 4 ^ m := by
  have h := (propPlateauEndpoint_mul_sub_one (by decide : 2 ≤ 4) m).1
  have hpow : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  omega

private lemma floor_logb_four_eq_of_plateau {m n : ℕ}
    (hlo : propPlateauEndpoint 4 m ≤ n) (hhi : n < propPlateauEndpoint 4 (m + 1)) :
    Nat.floor (Real.logb 4 (3 * (n : ℝ) + 1)) = m := by
  have h3n_lo : 4 ^ m ≤ 3 * n + 1 := by
    have := three_mul_propPlateauEndpoint_four_add_one m
    omega
  have h3n_hi : 3 * n + 1 < 4 ^ (m + 1) := by
    have := three_mul_propPlateauEndpoint_four_add_one (m + 1)
    omega
  have hr_lo : (4 : ℝ) ^ m ≤ 3 * (n : ℝ) + 1 := by exact_mod_cast h3n_lo
  have hr_hi : 3 * (n : ℝ) + 1 < (4 : ℝ) ^ (m + 1) := by exact_mod_cast h3n_hi
  have h1_le : (1 : ℝ) ≤ 3 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_nonneg : 0 ≤ Real.logb 4 (3 * (n : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) h1_le
  rw [Nat.floor_eq_iff hlog_nonneg]
  have h4_gt : (1 : ℝ) < 4 := by norm_num
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  have hpow_m_pos : (0 : ℝ) < (4 : ℝ) ^ m := pow_pos h4_pos m
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) + 1 := by linarith
  have hm_eq : Real.logb 4 ((4 : ℝ) ^ m) = (m : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow h4_pos (by norm_num)]
  have hm1_eq : Real.logb 4 ((4 : ℝ) ^ (m + 1)) = (m : ℝ) + 1 := by
    rw [← Real.rpow_natCast, Real.logb_rpow h4_pos (by norm_num), Nat.cast_add, Nat.cast_one]
  constructor
  · rw [← hm_eq]
    exact Real.logb_le_logb_of_le h4_gt hpow_m_pos hr_lo
  · rw [← hm1_eq]
    exact Real.logb_lt_logb h4_gt h3n_pos hr_hi

/-- Exact closed form for the homogeneous linear pantograph map `x_{n+1} = b * x_{⌊n / 4⌋}`:
`x_n = b ^ ⌊log_4(3n + 1)⌋ * x0`. -/
theorem coupledDelaySeq_mul_one_natDivFour_eq (b x0 : ℝ) (n : ℕ) :
    coupledDelaySeq (fun x ↦ b * x) 1 (natDivDelay 4) x0 n =
      b ^ Nat.floor (Real.logb 4 (3 * (n : ℝ) + 1)) * x0 := by
  obtain ⟨m, hlo, hhi⟩ := exists_plateau_interval (propPlateauEndpoint_zero 4)
    (strictMono_propPlateauEndpoint (by decide : 2 ≤ 4)) n
  rw [coupledDelaySeq_one_natDivDelay_eq_iterate (fun x ↦ b * x) (by decide : 2 ≤ 4) x0 hlo hhi,
    iterate_mul_left, floor_logb_four_eq_of_plateau hlo hhi]

private lemma rpow_logb_four_swap {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    b ^ Real.logb 4 y = y ^ Real.logb 4 b := by
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  have h4_ne : (4 : ℝ) ≠ 1 := by norm_num
  conv_lhs => rw [← Real.rpow_logb h4_pos h4_ne hb]
  rw [← Real.rpow_mul h4_pos.le, mul_comm, Real.rpow_mul h4_pos.le,
    Real.rpow_logb h4_pos h4_ne hy]

/-- Power-law bounds for the homogeneous linear pantograph map `x_{n+1} = b * x_{⌊n / 4⌋}`
with `1 < b` and `1 ≤ n`:
`(3 ^ log_4 b / b) * |x0| * n ^ log_4 b ≤ |x_n| ≤ b * |x0| * n ^ log_4 b`. -/
theorem abs_coupledDelaySeq_mul_one_natDivFour_bounds {b : ℝ} (hb : 1 < b) (x0 : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (3 ^ Real.logb 4 b / b) * |x0| * (n : ℝ) ^ Real.logb 4 b ≤
        |coupledDelaySeq (fun x ↦ b * x) 1 (natDivDelay 4) x0 n| ∧
      |coupledDelaySeq (fun x ↦ b * x) 1 (natDivDelay 4) x0 n| ≤
        b * |x0| * (n : ℝ) ^ Real.logb 4 b := by
  rw [coupledDelaySeq_mul_one_natDivFour_eq]
  set m := Nat.floor (Real.logb 4 (3 * (n : ℝ) + 1))
  set L := Real.logb 4 (3 * (n : ℝ) + 1)
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1_le : (1 : ℝ) ≤ 3 * (n : ℝ) + 1 := by linarith
  have hL_nonneg : 0 ≤ L := Real.logb_nonneg (by norm_num) h1_le
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) + 1 := by linarith
  have hlogb_nonneg : 0 ≤ Real.logb 4 b := Real.logb_nonneg (by norm_num) hb.le
  have hswap : b ^ L = (3 * (n : ℝ) + 1) ^ Real.logb 4 b := rpow_logb_four_swap hb_pos h3n_pos
  have habs : |b ^ m * x0| = b ^ m * |x0| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hb_pos.le m)]
  rw [habs]
  have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL_nonneg
  have hL_lt : L < (m : ℝ) + 1 := Nat.lt_floor_add_one L
  have hpow_eq : b ^ m = b ^ (m : ℝ) := (Real.rpow_natCast b m).symm
  have hupper_pow : b ^ m ≤ b * (n : ℝ) ^ Real.logb 4 b := by
    calc
      b ^ m = b ^ (m : ℝ) := hpow_eq
      _ ≤ b ^ L := Real.rpow_le_rpow_of_exponent_le hb.le hm_le
      _ = (3 * (n : ℝ) + 1) ^ Real.logb 4 b := hswap
      _ ≤ (4 * (n : ℝ)) ^ Real.logb 4 b := by
        refine Real.rpow_le_rpow (by linarith) ?_ hlogb_nonneg
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      _ = (4 : ℝ) ^ Real.logb 4 b * (n : ℝ) ^ Real.logb 4 b :=
        Real.mul_rpow (by norm_num) hn_pos.le
      _ = b * (n : ℝ) ^ Real.logb 4 b := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hb_pos]
  have hlower_pow : (3 ^ Real.logb 4 b / b) * (n : ℝ) ^ Real.logb 4 b ≤ b ^ m := by
    have hL_sub : L - 1 < (m : ℝ) := by linarith
    have hpow_ge : b ^ (L - 1) ≤ b ^ m := by
      rw [hpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le hb.le hL_sub.le
    have hL_sub_eq : b ^ (L - 1) = b ^ L / b := by
      rw [Real.rpow_sub hb_pos, Real.rpow_one]
    have h3n_le : (3 * (n : ℝ)) ^ Real.logb 4 b ≤ (3 * (n : ℝ) + 1) ^ Real.logb 4 b :=
      Real.rpow_le_rpow (by positivity) (by linarith) hlogb_nonneg
    have h3n_mul : (3 * (n : ℝ)) ^ Real.logb 4 b =
        (3 : ℝ) ^ Real.logb 4 b * (n : ℝ) ^ Real.logb 4 b :=
      Real.mul_rpow (by norm_num) hn_pos.le
    calc
      (3 ^ Real.logb 4 b / b) * (n : ℝ) ^ Real.logb 4 b
          = ((3 : ℝ) ^ Real.logb 4 b * (n : ℝ) ^ Real.logb 4 b) / b := by ring
      _ = (3 * (n : ℝ)) ^ Real.logb 4 b / b := by rw [← h3n_mul]
      _ ≤ (3 * (n : ℝ) + 1) ^ Real.logb 4 b / b :=
        div_le_div_of_nonneg_right h3n_le hb_pos.le
      _ = b ^ L / b := by rw [← hswap]
      _ = b ^ (L - 1) := hL_sub_eq.symm
      _ ≤ b ^ m := hpow_ge
  constructor
  · calc
      (3 ^ Real.logb 4 b / b) * |x0| * (n : ℝ) ^ Real.logb 4 b
          = ((3 ^ Real.logb 4 b / b) * (n : ℝ) ^ Real.logb 4 b) * |x0| := by ring
      _ ≤ b ^ m * |x0| := mul_le_mul_of_nonneg_right hlower_pow (abs_nonneg x0)
  · calc
      b ^ m * |x0| ≤ (b * (n : ℝ) ^ Real.logb 4 b) * |x0| :=
        mul_le_mul_of_nonneg_right hupper_pow (abs_nonneg x0)
      _ = b * |x0| * (n : ℝ) ^ Real.logb 4 b := by ring

/-- Base-$4$ logarithm value `Real.logb 4 2 = 1 / 2`. -/
theorem logb_four_two : Real.logb 4 2 = 1 / 2 := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Base-$4$ logarithm value `Real.logb 4 4 = 1`. -/
theorem logb_four_four : Real.logb 4 4 = 1 :=
  Real.logb_self_eq_one (by norm_num)

end LinearPowerLaw

/-! ### 7. Tent Map Piecewise Form, Surjectivity, and Complementary Symmetry -/

section TentAndSymmetry

/-- Piecewise representation of `Dynamics.tentMapFamily c` on `[0, 1]`:
`tentMapFamily c x = c * x` for `0 ≤ x ≤ 1 / 2`, and `tentMapFamily c x = c * (1 - x)` for
`1 / 2 < x ≤ 1`. -/
theorem tentMapFamily_piecewise_on_unitInterval (c x : ℝ) :
    (0 ≤ x ∧ x ≤ 1 / 2 → Dynamics.tentMapFamily c x = c * x) ∧
      (1 / 2 < x ∧ x ≤ 1 → Dynamics.tentMapFamily c x = c * (1 - x)) :=
  ⟨fun h ↦ Dynamics.tentMapFamily_of_le_half h.2,
   fun h ↦ Dynamics.tentMapFamily_of_half_le h.1.le⟩

/-- The full tent map `Dynamics.tentMap` maps `[0, 1]` surjectively onto `[0, 1]`. -/
theorem image_tentMap_unitInterval :
    Dynamics.tentMap '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
  refine Set.Subset.antisymm Dynamics.mapsTo_tentMap_Icc.image_subset ?_
  calc
    Set.Icc (0 : ℝ) 1 = Dynamics.tentMap '' Set.Icc 0 (1 / 2) :=
      Dynamics.isStrictMonoFullBranch_tentMap_left.image_eq.symm
    _ ⊆ Dynamics.tentMap '' Set.Icc 0 1 :=
      Set.image_mono (Set.Icc_subset_Icc le_rfl (by norm_num))

/-- Complementary symmetry of `coupledDelaySeq`: if `f (1 - x) = f x` for all `x` and `h` is
causal, then starting at `1 - x0` yields the exact same trajectory as starting at `x0` for all
`n ≥ 1`. -/
theorem coupledDelaySeq_one_sub_eq_of_symm {f : ℝ → ℝ}
    (hsymm : ∀ x : ℝ, f (1 - x) = f x) (ε : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (x0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coupledDelaySeq f ε h (1 - x0) n = coupledDelaySeq f ε h x0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ k =>
      have hstep : ∀ j ≤ k, f (coupledDelaySeq f ε h (1 - x0) j) =
          f (coupledDelaySeq f ε h x0 j) := by
        intro j hj
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [coupledDelaySeq_zero, coupledDelaySeq_zero, hsymm]
        · rw [ih j (Nat.lt_succ_of_le hj) (Nat.pos_of_ne_zero hj0)]
      rw [coupledDelaySeq_succ hh, coupledDelaySeq_succ hh,
        hstep k le_rfl, hstep (h k) (hh.apply_le k)]

/-- Complementary symmetry for the delayed logistic map:
`coupledDelaySeq (Dynamics.logisticMap μ) ε h (1 - x0) n = ... x0 n` for `1 ≤ n`. -/
theorem coupledDelaySeq_logisticMap_one_sub_eq (μ ε : ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (x0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coupledDelaySeq (Dynamics.logisticMap μ) ε h (1 - x0) n =
      coupledDelaySeq (Dynamics.logisticMap μ) ε h x0 n :=
  coupledDelaySeq_one_sub_eq_of_symm (Dynamics.logisticMap_one_sub μ) ε hh x0 hn

/-- Complementary symmetry for the delayed full logistic map:
`coupledDelaySeq Dynamics.fullLogisticMap ε h (1 - x0) n = ... x0 n` for `1 ≤ n`. -/
theorem coupledDelaySeq_fullLogisticMap_one_sub_eq (ε : ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (x0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coupledDelaySeq Dynamics.fullLogisticMap ε h (1 - x0) n =
      coupledDelaySeq Dynamics.fullLogisticMap ε h x0 n :=
  coupledDelaySeq_one_sub_eq_of_symm Dynamics.fullLogisticMap_one_sub ε hh x0 hn

/-- Complementary symmetry for the delayed tent map family:
`coupledDelaySeq (Dynamics.tentMapFamily c) ε h (1 - x0) n = ... x0 n` for `1 ≤ n`. -/
theorem coupledDelaySeq_tentMapFamily_one_sub_eq (c ε : ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (x0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coupledDelaySeq (Dynamics.tentMapFamily c) ε h (1 - x0) n =
      coupledDelaySeq (Dynamics.tentMapFamily c) ε h x0 n :=
  coupledDelaySeq_one_sub_eq_of_symm (Dynamics.tentMapFamily_one_sub c) ε hh x0 hn

/-- Complementary symmetry for the delayed full tent map:
`coupledDelaySeq Dynamics.tentMap ε h (1 - x0) n = ... x0 n` for `1 ≤ n`. -/
theorem coupledDelaySeq_tentMap_one_sub_eq (ε : ℝ) {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (x0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coupledDelaySeq Dynamics.tentMap ε h (1 - x0) n =
      coupledDelaySeq Dynamics.tentMap ε h x0 n :=
  coupledDelaySeq_one_sub_eq_of_symm Dynamics.tentMap_one_sub ε hh x0 hn

end TentAndSymmetry

end Dynamics.Pantograph
