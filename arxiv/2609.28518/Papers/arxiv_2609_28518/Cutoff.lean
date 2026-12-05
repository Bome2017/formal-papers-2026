module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_28518.DiameterBound

/-!
# Continuous-Time Cutoff Criterion, Symmetric-Support Bounds, and Moore-Bound Sufficiency

Continuous-time cutoff criteria without symmetric transition support, symmetric-support lower
bounds for $\Delta(P)$, cycle sharpness witnesses, the directed Moore bound, asymptotic varentropy
bounds at the mixing time, equivalence with Salez's symmetric-support condition, and the
state-space-size sufficient condition.

## Main declarations

* `Papers.arxiv_2609_28518.two_le_invMinOffDiag_of_hasSymmSupport`,
  `Papers.arxiv_2609_28518.log_two_le_log_invMinOffDiag_of_hasSymmSupport`.
* `Papers.arxiv_2609_28518.invMinOffDiag_cycleKernel`,
  `Papers.arxiv_2609_28518.invMinOffDiag_cycleKernel_two_and_hasSymmSupport`,
  `Papers.arxiv_2609_28518.invMinOffDiag_cycleKernel_and_not_hasSymmSupport`.
* `Papers.arxiv_2609_28518.log_card_div_one_add_log_invMinOffDiag_le_directedDiam`.
* `Papers.arxiv_2609_28518.eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le`,
  `Papers.arxiv_2609_28518.exists_nat_ctmcMaxRelVarentropy_ctmcMixingTime_le`,
  `Papers.arxiv_2609_28518.eventually_ctmcMaxRelVarentropy_stationaryDist_ctmcMixingTime_le`.
* `Papers.arxiv_2609_28518.tendsto_ctmcMixingTime_atTop_of_main_assumption`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_of_bakryEmeryCurvature_nonneg`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_stationaryDist_of_bakryEmeryCurvature_nonneg`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_of_three_le_card`.
* `Papers.arxiv_2609_28518.main_assumption_iff_sq_div_ctmcMixingTime`,
  `Papers.arxiv_2609_28518.main_assumption_iff_salez_of_hasSymmSupport`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_of_salez_condition`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_stationaryDist_of_salez_condition`.
* `Papers.arxiv_2609_28518.tendsto_ctmcMixingTime_ratio_of_card_sufficient`,
  `Papers.arxiv_2609_28518.main_assumption_of_card_sufficient`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_of_card_sufficient`,
  `Papers.arxiv_2609_28518.hasMixingCutoff_stationaryDist_of_card_sufficient`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 1.1
  (`\label{subsec:framework}`, lines 189–221):
  * `\label{thm:main}`, `\label{eq:main-assumption}`:
    `tendsto_ctmcMixingTime_atTop_of_main_assumption`,
    `hasMixingCutoff_of_bakryEmeryCurvature_nonneg`,
    `hasMixingCutoff_stationaryDist_of_bakryEmeryCurvature_nonneg`,
    `hasMixingCutoff_of_three_le_card`.
  * Comparison with Salez (2024): `main_assumption_iff_sq_div_ctmcMixingTime`,
    `main_assumption_iff_salez_of_hasSymmSupport`, `hasMixingCutoff_of_salez_condition`,
    `hasMixingCutoff_stationaryDist_of_salez_condition`.
* `cutoff_asym_arXiv-v1.tex`, Section 2.3
  (`\label{subsec:cutoff}`, lines 588–803):
  * `\label{thm:7.2}`, `\label{eq:assump-varentropy}`:
    `eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le`,
    `exists_nat_ctmcMaxRelVarentropy_ctmcMixingTime_le`,
    `eventually_ctmcMaxRelVarentropy_stationaryDist_ctmcMixingTime_le`.
  * `\label{rem:delta-symmetric}`: `two_le_invMinOffDiag_of_hasSymmSupport`,
    `log_two_le_log_invMinOffDiag_of_hasSymmSupport`.
  * `\label{rem:delta-one}`: `invMinOffDiag_cycleKernel_two_and_hasSymmSupport`,
    `invMinOffDiag_cycleKernel_and_not_hasSymmSupport`.
  * `\label{lem:moore}`: `log_card_div_one_add_log_invMinOffDiag_le_directedDiam`.
  * `\label{prop:sufficient}`, `\label{eq:suff-2}`:
    `tendsto_ctmcMixingTime_ratio_of_card_sufficient`, `main_assumption_of_card_sufficient`,
    `hasMixingCutoff_of_card_sufficient`, `hasMixingCutoff_stationaryDist_of_card_sufficient`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. Symmetric-support $\Delta(P) \ge 2$ bound, cycle sharpness, and directed Moore bound -/

private lemma pow_zero_real_singleton_eq_zero_of_ne_aux {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (κ : Kernel X X) {x y : X} (hxy : x ≠ y) :
    ((κ ^ 0) x).real {y} = 0 := by
  rw [show (κ ^ 0 : Kernel X X) = Kernel.id from rfl, Kernel.id_apply, Measure.real_def,
    Measure.dirac_apply' x (measurableSet_singleton y),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), ENNReal.toReal_zero]

section SymmetricAndMooreBounds
variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- On a finite irreducible Markov chain with symmetric support and at least `3` states,
`2 ≤ invMinOffDiag κ`. -/
theorem two_le_invMinOffDiag_of_hasSymmSupport {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (hcard : 3 ≤ Fintype.card X) (hsymm : HasSymmSupport κ) :
    2 ≤ invMinOffDiag κ := by
  classical
  by_contra! hlt
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hgt_half : ∀ x y : X, x ≠ y → 0 < (κ x).real {y} → (1 / 2 : ℝ) < (κ x).real {y} :=
    fun x y hne hpos ↦ (one_div (2 : ℝ)) ▸ (inv_lt_comm₀ hpos zero_lt_two).mp
      ((inv_le_invMinOffDiag hne hpos).trans_lt hlt)
  have hat_most_one : ∀ x y₁ y₂ : X, x ≠ y₁ → x ≠ y₂ →
      0 < (κ x).real {y₁} → 0 < (κ x).real {y₂} → y₁ = y₂ := by
    intro x y₁ y₂ hne1 hne2 hp1 hp2
    by_contra h12
    have hsum : (κ x).real {y₁} + (κ x).real {y₂} ≤ ∑ z : X, (κ x).real {z} := by
      rw [← Finset.sum_pair (f := fun z ↦ (κ x).real {z}) h12]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hsum
    linarith [hgt_half x y₁ hne1 hp1, hgt_half x y₂ hne2 hp2]
  obtain ⟨x₀, _⟩ := exists_pair_ne X
  obtain ⟨y₀, hy₀_dist⟩ := exists_directedDist_eq_one_of_nontrivial κ x₀
  obtain ⟨hne₀, hpos₀⟩ := (directedDist_eq_one_iff κ x₀ y₀).mp hy₀_dist
  have hpos₀_rev : 0 < (κ y₀).real {x₀} := ((hasSymmSupport_iff κ).mp hsymm x₀ y₀).mp hpos₀
  have hclosed : ∀ u v : X, (u = x₀ ∨ u = y₀) → v ≠ x₀ → v ≠ y₀ → (κ u).real {v} = 0 := by
    intro u v huv hvx hvy
    rcases huv with rfl | rfl
    · by_contra hnz
      exact hvy (hat_most_one u v y₀ hvx.symm hne₀
        (lt_of_le_of_ne measureReal_nonneg (Ne.symm hnz)) hpos₀)
    · by_contra hnz
      exact hvx (hat_most_one u v x₀ hvy.symm hne₀.symm
        (lt_of_le_of_ne measureReal_nonneg (Ne.symm hnz)) hpos₀_rev)
  have hpow_closed : ∀ (n : ℕ) (u v : X), (u = x₀ ∨ u = y₀) → v ≠ x₀ → v ≠ y₀ →
      ((κ ^ n) u).real {v} = 0 := by
    intro n; induction n with
    | zero =>
      intro u v huv hvx hvy
      rcases huv with rfl | rfl
      · exact pow_zero_real_singleton_eq_zero_of_ne_aux κ hvx.symm
      · exact pow_zero_real_singleton_eq_zero_of_ne_aux κ hvy.symm
    | succ m ih =>
      intro u v hu hvx hvy; by_contra hnz
      obtain ⟨z, huz, hzv⟩ := exists_step_of_pow_succ_pos
        ((pow_real_singleton_pos_iff κ (m + 1) u v).mp
          (lt_of_le_of_ne measureReal_nonneg (Ne.symm hnz)))
      have huz_real := (pow_real_singleton_pos_iff κ m u z).mpr huz
      have hzv_real : 0 < (κ z).real {v} := by
        simpa only [pow_one] using (pow_real_singleton_pos_iff κ 1 z v).mpr (by rwa [pow_one])
      have hz_mem : z = x₀ ∨ z = y₀ := by
        by_contra hnot; push Not at hnot; exact huz_real.ne' (ih u z hu hnot.1 hnot.2)
      exact hzv_real.ne' (hclosed z v hz_mem hvx hvy)
  have hcard_pair : ({x₀, y₀} : Finset X).card < (Finset.univ : Finset X).card := by
    have hle2 : ({x₀, y₀} : Finset X).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]; omega
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_pair
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  exact (pow_real_singleton_pos_of_directedDist κ x₀ w).ne'
    (hpow_closed (directedDist κ x₀ w) x₀ w (Or.inl rfl) hw_not.1 hw_not.2)

/-- On a finite irreducible Markov chain with symmetric support and at least `3` states,
`Real.log 2 ≤ Real.log (invMinOffDiag κ)`. -/
theorem log_two_le_log_invMinOffDiag_of_hasSymmSupport {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (hcard : 3 ≤ Fintype.card X) (hsymm : HasSymmSupport κ) :
    Real.log 2 ≤ Real.log (invMinOffDiag κ) :=
  Real.log_le_log zero_lt_two (two_le_invMinOffDiag_of_hasSymmSupport hcard hsymm)

private lemma cycleKernel_real_singleton (m : ℕ) [NeZero m] (x y : Fin m) :
    (TauCeti.Probability.cycleKernel m x).real {y} = if x + 1 = y then 1 else 0 := by
  rw [TauCeti.Probability.cycleKernel_apply, Measure.real_def,
    Measure.dirac_apply' (x + 1) (measurableSet_singleton y)]
  by_cases h : x + 1 = y <;> simp [h]

/-- For every `m ≥ 1`, `TauCeti.Probability.cycleKernel m` satisfies `invMinOffDiag = 1`. -/
theorem invMinOffDiag_cycleKernel (m : ℕ) [NeZero m] :
    invMinOffDiag (TauCeti.Probability.cycleKernel m) = 1 := by
  refine le_antisymm (invMinOffDiag_le_of_forall le_rfl fun x y _ hpos ↦ ?_)
    (one_le_invMinOffDiag _)
  rw [cycleKernel_real_singleton] at hpos ⊢
  split_ifs at hpos with hxy
  · simp [hxy]
  · exact False.elim (lt_irrefl 0 hpos)

/-- Sharpness witness on `Fin 2`: `TauCeti.Probability.cycleKernel 2` attains `invMinOffDiag = 1`
while having symmetric transition support. -/
theorem invMinOffDiag_cycleKernel_two_and_hasSymmSupport :
    invMinOffDiag (TauCeti.Probability.cycleKernel 2) = 1 ∧
      HasSymmSupport (TauCeti.Probability.cycleKernel 2) := by
  refine ⟨invMinOffDiag_cycleKernel 2, (hasSymmSupport_iff _).mpr fun x y ↦ ?_⟩
  rw [cycleKernel_real_singleton, cycleKernel_real_singleton]
  fin_cases x <;> fin_cases y <;> simp

/-- Asymmetric sharpness witness: for every `m ≥ 3`, `TauCeti.Probability.cycleKernel m` attains
`invMinOffDiag = 1` and does not have symmetric transition support. -/
theorem invMinOffDiag_cycleKernel_and_not_hasSymmSupport {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    invMinOffDiag (TauCeti.Probability.cycleKernel m) = 1 ∧
      ¬ HasSymmSupport (TauCeti.Probability.cycleKernel m) := by
  refine ⟨invMinOffDiag_cycleKernel m, fun hsymm ↦ ?_⟩
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin m := ⟨1, by omega⟩
  have hxy_eq : x + 1 = y := by
    ext; simp [x, y, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hyx_ne : y + 1 ≠ x := fun h ↦ by
    have h2 : (1 + 1) % m = 0 := by simpa [x, y, Fin.ext_iff, Fin.val_add] using h
    rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hpos_xy : 0 < (TauCeti.Probability.cycleKernel m x).real {y} := by
    rw [cycleKernel_real_singleton, ite_eq_left hxy_eq]; exact zero_lt_one
  have hpos_yx := ((hasSymmSupport_iff _).mp hsymm x y).mp hpos_xy
  rw [cycleKernel_real_singleton, ite_eq_right hyx_ne] at hpos_yx; exact lt_irrefl 0 hpos_yx

private lemma sum_geom_le_one_add_pow {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), D ^ k ≤ (1 + D) ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp [pow_one, add_comm]
    · rw [Finset.sum_range_succ' _ (m + 1)]
      have hpow_ge_one : 1 ≤ (1 + D) ^ m := Nat.one_le_pow m (1 + D) (by omega)
      calc (∑ x ∈ Finset.range (m + 1), D ^ (x + 1)) + D ^ 0
          = 1 + D * ∑ x ∈ Finset.range (m + 1), D ^ x := by
            rw [pow_zero, add_comm, Finset.mul_sum]
            exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ pow_succ' D k)
        _ ≤ (1 + D) ^ m + D * (1 + D) ^ m :=
            add_le_add hpow_ge_one (Nat.mul_le_mul_left D (ih hm_pos))
        _ = (1 + D) ^ (m + 1) := by ring

/-- Directed Moore bound: on any finite nonempty irreducible Markov chain,
$\log |\mathcal{X}| / (1 + \log \Delta(\kappa)) \le \mathrm{diam}(\mathcal{X})$. -/
theorem log_card_div_one_add_log_invMinOffDiag_le_directedDiam [Nonempty X] (κ : Kernel X X)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    Real.log (Fintype.card X : ℝ) / (1 + Real.log (invMinOffDiag κ)) ≤ (directedDiam κ : ℝ) := by
  classical
  have hΔ_ge : 1 ≤ invMinOffDiag κ := one_le_invMinOffDiag κ
  have hlog_nn : 0 ≤ Real.log (invMinOffDiag κ) := Real.log_nonneg hΔ_ge
  have hden_pos : 0 < 1 + Real.log (invMinOffDiag κ) := by linarith
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hcard1 : Fintype.card X = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary X,
      fun y ↦ Subsingleton.elim y _⟩
    rw [hcard1, Nat.cast_one, Real.log_one, zero_div]; exact Nat.cast_nonneg _
  · have hN_ge : 1 ≤ directedDiam κ := one_le_directedDiam κ
    set N := directedDiam κ; set Δ := invMinOffDiag κ; set D : ℕ := ⌊Δ⌋₊
    have hD_ge : 1 ≤ D := Nat.le_floor (by exact_mod_cast hΔ_ge)
    have hD_le : (D : ℝ) ≤ Δ := Nat.floor_le (by linarith)
    let outNbrs : X → Finset X := fun z ↦
      Finset.univ.filter (fun w : X ↦ z ≠ w ∧ 0 < (κ z).real {w})
    have hout_card : ∀ z : X, (outNbrs z).card ≤ D := fun z ↦ by
      refine Nat.le_floor ?_
      have hΔ_pos : 0 < Δ := by linarith
      have hsum_inv : ((outNbrs z).card : ℝ) * Δ⁻¹ ≤ 1 := calc
        ((outNbrs z).card : ℝ) * Δ⁻¹ = ∑ _w ∈ outNbrs z, Δ⁻¹ := by simp
        _ ≤ ∑ w ∈ outNbrs z, (κ z).real {w} := Finset.sum_le_sum fun w hw ↦ by
            obtain ⟨hne, hpos⟩ := (Finset.mem_filter.mp hw).2
            exact (inv_le_comm₀ hpos hΔ_pos).mp (inv_le_invMinOffDiag hne hpos)
        _ ≤ ∑ w : X, (κ z).real {w} := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
        _ = 1 := by rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      have hmul := mul_le_mul_of_nonneg_right hsum_inv hΔ_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hΔ_pos.ne', mul_one, one_mul] at hmul
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let S : ℕ → Finset X := fun k ↦ Finset.univ.filter (fun y : X ↦ directedDist κ x₀ y = k)
    have hS_card : ∀ k : ℕ, (S k).card ≤ D ^ k := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero]
        refine (Finset.card_le_card (s := S 0) (t := {x₀}) fun y hy ↦ ?_).trans_eq
          (Finset.card_singleton x₀)
        exact Finset.mem_singleton.mpr
          ((directedDist_eq_zero_iff κ x₀ y).mp (Finset.mem_filter.mp hy).2).symm
      | succ m ih =>
        have hsub_bi : S (m + 1) ⊆ (S m).biUnion outNbrs := fun y hy ↦ by
          obtain ⟨z, hxz, hzy⟩ := exists_directedStep_pred κ (Finset.mem_filter.mp hy).2
          obtain ⟨hne, hpos⟩ := (directedDist_eq_one_iff κ z y).mp hzy
          exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpos⟩⟩
        calc (S (m + 1)).card ≤ ((S m).biUnion outNbrs).card := Finset.card_le_card hsub_bi
          _ ≤ ∑ z ∈ S m, (outNbrs z).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ S m, D := Finset.sum_le_sum fun z _ ↦ hout_card z
          _ = (S m).card * D := by simp
          _ ≤ D ^ m * D := Nat.mul_le_mul_right D ih
          _ = D ^ (m + 1) := (pow_succ D m).symm
    have huniv_sub : (Finset.univ : Finset X) ⊆ (Finset.range (N + 1)).biUnion S := fun y _ ↦
      Finset.mem_biUnion.mpr ⟨directedDist κ x₀ y,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (directedDist_le_directedDiam κ x₀ y)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hcard_le_nat : Fintype.card X ≤ (1 + D) ^ N := calc
      Fintype.card X = (Finset.univ : Finset X).card := Finset.card_univ.symm
      _ ≤ ((Finset.range (N + 1)).biUnion S).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ k ∈ Finset.range (N + 1), (S k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (N + 1), D ^ k := Finset.sum_le_sum fun k _ ↦ hS_card k
      _ ≤ (1 + D) ^ N := sum_geom_le_one_add_pow hD_ge hN_ge
    have hcard_le_real : (Fintype.card X : ℝ) ≤ (2 * Δ) ^ N :=
      (show (Fintype.card X : ℝ) ≤ ((1 + D : ℕ) : ℝ) ^ N by exact_mod_cast hcard_le_nat).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) N)
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    rw [div_le_iff₀ hden_pos]
    calc Real.log (Fintype.card X : ℝ)
        ≤ Real.log ((2 * Δ) ^ N) :=
            Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hcard_le_real
      _ = (N : ℝ) * (Real.log 2 + Real.log Δ) := by
          rw [Real.log_pow, Real.log_mul two_ne_zero (by linarith)]
      _ ≤ (N : ℝ) * (1 + Real.log Δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)

end SymmetricAndMooreBounds

/-! ### 2. Asymptotic varentropy bound at the mixing time -/

section VarentropyAtMixingTime

private lemma ctmcRowMeasure_zero {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (Q : Matrix S S ℝ) (o : S) :
    ctmcRowMeasure Q o 0 = Measure.dirac o := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [ctmcRowMeasure_apply_singleton, zero_smul, NormedSpace.exp_zero]
  by_cases h : o = y
  · subst h; simp
  · simp [Matrix.one_apply_ne h, Ne.symm h]

private lemma ctmcMaxRelVarentropy_zero {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (Q : Matrix S S ℝ) (π : Measure S) :
    ctmcMaxRelVarentropy Q π 0 = 0 := by
  rcases isEmpty_or_nonempty S with _ | _
  · exact ctmcMaxRelVarentropy_eq_zero_of_isEmpty Q π 0
  · rw [ctmcMaxRelVarentropy_eq_sup']
    have hzero : ∀ o : S, InformationTheory.relVarentropy (ctmcRowMeasure Q o 0) π = 0 :=
      fun o ↦ by rw [ctmcRowMeasure_zero, InformationTheory.relVarentropy_def, variance_dirac]
    simp_rw [hzero]
    exact Finset.sup'_const _ 0

private lemma tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero {a t : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ n, c ≤ a n) (ht_pos : ∀ᶠ n in atTop, 0 < t n)
    (hlim : Tendsto (fun n ↦ a n / Real.sqrt (t n)) atTop (𝓝 0)) :
    Tendsto t atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ ?_
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ B := le_max_left M 1
  set δ : ℝ := c / (2 * Real.sqrt B)
  have hδ_pos : 0 < δ := div_pos hc (mul_pos zero_lt_two (Real.sqrt_pos.mpr hB_pos))
  filter_upwards [ht_pos, (tendsto_order.mp hlim).2 δ hδ_pos] with n hn_pos hn_lt
  have hsqrt_pos : 0 < Real.sqrt (t n) := Real.sqrt_pos.mpr hn_pos
  have hmul : c < δ * Real.sqrt (t n) := (ha n).trans_lt ((div_lt_iff₀ hsqrt_pos).mp hn_lt)
  have hsqrt_le : Real.sqrt B ≤ Real.sqrt (t n) := by
    have h1 : 2 * Real.sqrt B * c < c * Real.sqrt (t n) := by
      have h2 := mul_lt_mul_of_pos_left hmul (mul_pos zero_lt_two (Real.sqrt_pos.mpr hB_pos))
      rwa [show 2 * Real.sqrt B * (δ * Real.sqrt (t n)) = c * Real.sqrt (t n) by
        dsimp only [δ]; field_simp [(Real.sqrt_pos.mpr hB_pos).ne']] at h2
    have h3 : 2 * Real.sqrt B < Real.sqrt (t n) :=
      lt_of_mul_lt_mul_left (by linarith) hc.le
    linarith [Real.sqrt_nonneg B]
  exact hM_le.trans ((Real.sq_sqrt hB_pos.le).symm.trans_le
    ((pow_le_pow_left₀ (Real.sqrt_nonneg B) hsqrt_le 2).trans_eq (Real.sq_sqrt hn_pos.le)))

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nontrivial (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, DiscreteMeasurableSpace (X n)]
  {κ : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (κ n)]
  [∀ n, IsIrreducible Measure.count (κ n)]

/-- Eventual upper bound on the worst-case relative varentropy at the mixing time under
non-negative Bakry–Émery curvature: if $k_n / \sqrt{t_{\mathrm{mix}}^{(n)}(\varepsilon)} \to 0$
and $k_n^2 \sqrt{t_{\mathrm{rel}}^{(n)}} / t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 0$, then
eventually $V_{\mathrm{KL}, n}^*(t_{\mathrm{mix}}^{(n)}(\varepsilon)) \le
144\,k_n^4\,(1 + \log \Delta_n)^2\,t_{\mathrm{mix}}^{(n)}(\varepsilon)$. -/
theorem eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hk_div : Tendsto (fun n ↦ (returnPathBound (κ n) : ℝ) /
      Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε))
      atTop (𝓝 0))
    (hk2_trel : Tendsto (fun n ↦
      (returnPathBound (κ n) : ℝ) ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) /
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ctmcMaxRelVarentropy (rateOneGenerator (κ n)) (π n)
          ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) ≤
        144 * (returnPathBound (κ n) : ℝ) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 *
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε := by
  let t : ℕ → ℝ := fun n ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  set c : ℝ := 2 * Real.sqrt (2 / (1 - ε))
  have hc_pos : 0 < c := mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))
  set δ : ℝ := 1 / (2 * c)
  have hδ_pos : 0 < δ := div_pos zero_lt_one (mul_pos zero_lt_two hc_pos)
  filter_upwards [(tendsto_order.mp hk_div).2 δ hδ_pos,
    (tendsto_order.mp hk2_trel).2 δ hδ_pos] with n hk_lt hk2_lt
  have ht_nn : 0 ≤ t n := Matrix.ctmcMixingTime_nonneg _ _ _
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · change ctmcMaxRelVarentropy _ _ (t n) ≤ _ * t n
    rw [← ht0, ctmcMaxRelVarentropy_zero, mul_zero]
  · set k : ℝ := (returnPathBound (κ n) : ℝ)
    have hk_ge : 1 ≤ k := by dsimp only [k]; exact_mod_cast one_le_returnPathBound (κ n)
    have hsqrt_pos : 0 < Real.sqrt (t n) := Real.sqrt_pos.mpr ht_pos
    have h1 : k * Real.sqrt (t n) < δ * t n := by
      have hlt : k < δ * Real.sqrt (t n) := (div_lt_iff₀ hsqrt_pos).mp hk_lt
      calc k * Real.sqrt (t n) < δ * Real.sqrt (t n) * Real.sqrt (t n) :=
            mul_lt_mul_of_pos_right hlt hsqrt_pos
        _ = δ * t n := by rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
    have h2 : k ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) < δ * t n :=
      (div_lt_iff₀ ht_pos).mp hk2_lt
    have hdiam_raw := directedDiam_le_of_ctmcMixingTime (hπ n) hε₀ hε₁
    have hsqrt_t : Real.sqrt (2 * t n / (1 - ε)) =
        Real.sqrt (2 / (1 - ε)) * Real.sqrt (t n) := by
      rw [show 2 * t n / (1 - ε) = (2 / (1 - ε)) * t n by ring,
        Real.sqrt_mul (by positivity)]
    have hsqrt_trel : Real.sqrt (relaxationTime (κ n) (π n) / (1 - ε)) ≤
        Real.sqrt (2 / (1 - ε)) * Real.sqrt (relaxationTime (κ n) (π n)) := by
      have htrel_nn : 0 ≤ relaxationTime (κ n) (π n) := (relaxationTime_pos (hπ n)).le
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h1ε_pos.le
    have hrem : (1 + k) * (Real.sqrt (2 * t n / (1 - ε)) +
        k * Real.sqrt (relaxationTime (κ n) (π n) / (1 - ε))) ≤ t n := by
      have h1k : 1 + k ≤ 2 * k := by linarith
      have hsum_nn : 0 ≤ Real.sqrt (2 * t n / (1 - ε)) +
          k * Real.sqrt (relaxationTime (κ n) (π n) / (1 - ε)) := by positivity
      calc (1 + k) * (Real.sqrt (2 * t n / (1 - ε)) +
              k * Real.sqrt (relaxationTime (κ n) (π n) / (1 - ε)))
          ≤ 2 * k * (Real.sqrt (2 / (1 - ε)) * Real.sqrt (t n) +
              k * (Real.sqrt (2 / (1 - ε)) * Real.sqrt (relaxationTime (κ n) (π n)))) := by
            refine mul_le_mul h1k ?_ hsum_nn (by positivity)
            rw [hsqrt_t]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_trel (by positivity))
        _ = c * (k * Real.sqrt (t n) + k ^ 2 * Real.sqrt (relaxationTime (κ n) (π n))) := by
            dsimp only [c]; ring
        _ ≤ c * (δ * t n + δ * t n) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = t n := by dsimp only [δ]; field_simp [hc_pos.ne']; ring
    have hdiam_le : (directedDiam (κ n) : ℝ) ≤ (k + 3) * t n := by
      change (directedDiam (κ n) : ℝ) ≤ (1 + k) * (t n + _ + _) at hdiam_raw
      linarith [hdiam_raw, hrem, ht_pos]
    have hdiam_div : (directedDiam (κ n) : ℝ) / (k + 3) ≤ t n :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hV := ctmcMaxRelVarentropy_le_mul_sq (hπ n) (hBE n) hdiam_div
    have hlog_nn : 0 ≤ Real.log (invMinOffDiag (κ n)) :=
      Real.log_nonneg (one_le_invMinOffDiag (κ n))
    have h4 : 3 * k ^ 2 * (Real.log (invMinOffDiag (κ n)) + 4) ≤
        12 * k ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) := by nlinarith
    refine hV.trans ?_
    calc t n * (3 * k ^ 2 * (Real.log (invMinOffDiag (κ n)) + 4)) ^ 2
        ≤ t n * (12 * k ^ 2 * (1 + Real.log (invMinOffDiag (κ n)))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 2) ht_pos.le
      _ = 144 * k ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 * t n := by ring

/-- Existential threshold form of `eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le`. -/
theorem exists_nat_ctmcMaxRelVarentropy_ctmcMixingTime_le
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hk_div : Tendsto (fun n ↦ (returnPathBound (κ n) : ℝ) /
      Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε))
      atTop (𝓝 0))
    (hk2_trel : Tendsto (fun n ↦
      (returnPathBound (κ n) : ℝ) ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) /
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε)
      atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N,
      ctmcMaxRelVarentropy (rateOneGenerator (κ n)) (π n)
          ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) ≤
        144 * (returnPathBound (κ n) : ℝ) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 *
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε :=
  Filter.eventually_atTop.mp
    (eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le hπ hBE hε₀ hε₁ hk_div hk2_trel)

/-- Specialization of `eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le` to `stationaryDist`. -/
theorem eventually_ctmcMaxRelVarentropy_stationaryDist_ctmcMixingTime_le
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hk_div : Tendsto (fun n ↦ (returnPathBound (κ n) : ℝ) /
      Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
        (fun x ↦ (stationaryDist (κ n)).real {x}) ε)) atTop (𝓝 0))
    (hk2_trel : Tendsto (fun n ↦
      (returnPathBound (κ n) : ℝ) ^ 2 *
        Real.sqrt (relaxationTime (κ n) (stationaryDist (κ n))) /
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (stationaryDist (κ n)).real {x}) ε)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ctmcMaxRelVarentropy (rateOneGenerator (κ n)) (stationaryDist (κ n))
          ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (stationaryDist (κ n)).real {x}) ε) ≤
        144 * (returnPathBound (κ n) : ℝ) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 *
          (rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (stationaryDist (κ n)).real {x}) ε :=
  eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le (fun n ↦ invariant_stationaryDist (κ n))
    hBE hε₀ hε₁ hk_div hk2_trel

end VarentropyAtMixingTime

/-! ### 3. Continuous-time mixing cutoff without symmetric support -/

section MainCutoffTheorem

private lemma exists_measureReal_singleton_le_inv_card {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π] :
    ∃ x : S, π.real {x} ≤ 1 / (Fintype.card S : ℝ) := by
  by_contra! hgt
  have hpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ∑ _x : S, (1 / (Fintype.card S : ℝ)) < ∑ x : S, π.real {x} :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hgt x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne',
    MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_measureReal_le_ctmcMaxTvDist_zero {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) (π : Measure S) [IsProbabilityMeasure π] (x : S) :
    1 - π.real {x} ≤ (rateOneGenerator κ).ctmcMaxTvDist (fun y ↦ π.real {y}) 0 := by
  rw [Matrix.ctmcMaxTvDist_eq_sup']
  refine le_trans ?_ (Finset.le_sup'
    (fun z : S ↦ tvDistVec (NormedSpace.exp ((0 : ℝ) • rateOneGenerator κ) z)
      (fun y ↦ π.real {y})) (Finset.mem_univ x))
  rw [zero_smul, NormedSpace.exp_zero]
  have hsum_eq : ∑ y : S, (1 : Matrix S S ℝ) x y = ∑ y : S, π.real {y} := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    simp [Matrix.one_apply]
  have hle := abs_sum_sub_le_tvDistVec hsum_eq ({x} : Finset S)
  rw [Finset.sum_singleton, Matrix.one_apply_eq] at hle
  exact (le_abs_self _).trans hle

private lemma ctmcMixingTime_pos_of_exists_measureReal_lt {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {ε : ℝ} (hε : 0 < ε)
    (hx : ∃ x : S, π.real {x} < 1 - ε) :
    0 < (rateOneGenerator κ).ctmcMixingTime (fun y ↦ π.real {y}) ε := by
  obtain ⟨x, hx_lt⟩ := hx
  have ht_nn := Matrix.ctmcMixingTime_nonneg (rateOneGenerator κ) (fun y ↦ π.real {y}) ε
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · exfalso
    have hatt := Matrix.ctmcMaxTvDist_ctmcMixingTime_le
      (exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant hπ
        (real_singleton_pos_of_isIrreducible hπ) (spectralGap_pos_of_isIrreducible hπ) hε)
    rw [← ht0] at hatt
    linarith [one_sub_measureReal_le_ctmcMaxTvDist_zero κ π x]
  · exact ht_pos

private lemma ctmcMixingTime_pos_of_lt_half {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    0 < (rateOneGenerator κ).ctmcMixingTime (fun y ↦ π.real {y}) ε := by
  obtain ⟨x, hx⟩ := exists_measureReal_singleton_le_inv_card π
  have hcard : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
  have hx_half : π.real {x} ≤ 1 / 2 := hx.trans (one_div_le_one_div_of_le zero_lt_two hcard)
  exact ctmcMixingTime_pos_of_exists_measureReal_lt hπ hε₀ ⟨x, by linarith⟩

private lemma ctmcMixingTime_pos_of_three_le_card {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hcard : 3 ≤ Fintype.card S) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 2 / 3) :
    0 < (rateOneGenerator κ).ctmcMixingTime (fun y ↦ π.real {y}) ε := by
  obtain ⟨x, hx⟩ := exists_measureReal_singleton_le_inv_card π
  have hcard_r : (3 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard
  have hx_third : π.real {x} ≤ 1 / 3 := hx.trans (one_div_le_one_div_of_le (by norm_num) hcard_r)
  exact ctmcMixingTime_pos_of_exists_measureReal_lt hπ hε₀ ⟨x, by linarith⟩

private lemma ctmcMixingTime_le_relaxationTime_mul_log {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {η : ℝ} (hη : 0 < η) :
    (rateOneGenerator κ).ctmcMixingTime (fun y ↦ π.real {y}) η ≤
      relaxationTime κ π *
        max 0 (Real.log (1 / (2 * η *
          Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (fun x : S ↦ π.real {x}))))) := by
  have hπ_pos := real_singleton_pos_of_isIrreducible hπ
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : S ↦ π.real {x})
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hπ_pos x
  set L : ℝ := max 0 (Real.log (1 / (2 * η * Real.sqrt m)))
  have hL_nn : 0 ≤ L := le_max_left _ _
  have htrel_pos := relaxationTime_pos hπ
  set t : ℝ := relaxationTime κ π * L
  have ht_nn : 0 ≤ t := mul_nonneg htrel_pos.le hL_nn
  refine Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le ht_nn ?_
  have hexp_bound := ctmcMaxTvDist_le_exp_of_spectralGap_pos_of_invariant hπ hπ_pos ht_nn
  have hγ_pos := spectralGap_pos_of_isIrreducible hπ
  have hγt : -(κ.spectralGap π) * t = -L := by
    dsimp only [t]; rw [relaxationTime_eq_inv_spectralGap hπ]; field_simp [hγ_pos.ne']
  have hexp_le : Real.exp (-L) ≤ 2 * η * Real.sqrt m := by
    have harg_pos : 0 < 1 / (2 * η * Real.sqrt m) :=
      one_div_pos.mpr (mul_pos (mul_pos zero_lt_two hη) (Real.sqrt_pos.mpr hm_pos))
    have h1 : Real.exp (-L) ≤ Real.exp (-Real.log (1 / (2 * η * Real.sqrt m))) :=
      Real.exp_le_exp.mpr (neg_le_neg (le_max_right 0 _))
    have h2 : Real.exp (-Real.log (1 / (2 * η * Real.sqrt m))) = 2 * η * Real.sqrt m := by
      rw [Real.exp_neg, Real.exp_log harg_pos, one_div, inv_inv]
    exact h1.trans_eq h2
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ (1 - π.real {x}) / π.real {x})
      ≤ 1 / m := by
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hmx : m ≤ π.real {x} := Finset.inf'_le (fun z : S ↦ π.real {z}) (Finset.mem_univ x)
    exact (div_le_div_of_nonneg_right (by linarith [hπ_pos x]) (hπ_pos x).le).trans
      (one_div_le_one_div_of_le hm_pos hmx)
  have hsqrt_sup : Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
      (fun x : S ↦ (1 - π.real {x}) / π.real {x})) ≤ 1 / Real.sqrt m :=
    (Real.sqrt_le_sqrt hsup_le).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
  refine hexp_bound.trans ?_
  rw [hγt]
  calc (1 / 2 : ℝ) * Real.exp (-L) *
          Real.sqrt (Finset.univ.sup' _ (fun x : S ↦ (1 - π.real {x}) / π.real {x}))
      ≤ (1 / 2 : ℝ) * (2 * η * Real.sqrt m) * (1 / Real.sqrt m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hsqrt_sup
          (Real.sqrt_nonneg _) (by positivity)
    _ = η := by field_simp [(Real.sqrt_pos.mpr hm_pos).ne']

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nontrivial (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, DiscreteMeasurableSpace (X n)]
  {κ : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (κ n)]
  [∀ n, IsIrreducible Measure.count (κ n)]

private lemma eventually_ctmcMixingTime_pos_of_div_relaxationTime_tendsto_atTop
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hdiv : Tendsto (fun n ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) η₀ /
        relaxationTime (κ n) (π n)) atTop atTop)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ n in atTop, 0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε := by
  set δ : ℝ := (1 - ε) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set M : ℝ := max 0 (Real.log (1 / (2 * η₀ * Real.sqrt δ)))
  filter_upwards [hdiv.eventually (eventually_gt_atTop M)] with n hn_gt
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : X n ↦ (π n).real {x})
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦
    real_singleton_pos_of_isIrreducible (hπ n) x
  have htrel_pos := relaxationTime_pos (hπ n)
  have hup : (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) η₀ /
      relaxationTime (κ n) (π n) ≤ max 0 (Real.log (1 / (2 * η₀ * Real.sqrt m))) :=
    (div_le_iff₀' htrel_pos).mpr (ctmcMixingTime_le_relaxationTime_mul_log (hπ n) hη₀)
  have hm_lt_δ : m < δ := by
    by_contra! hδ_le
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt m := Real.sqrt_le_sqrt hδ_le
    have hinv_le : 1 / (2 * η₀ * Real.sqrt m) ≤ 1 / (2 * η₀ * Real.sqrt δ) :=
      one_div_le_one_div_of_le (mul_pos (mul_pos zero_lt_two hη₀) (Real.sqrt_pos.mpr hδ_pos))
        (mul_le_mul_of_nonneg_left hsqrt_le (mul_pos zero_lt_two hη₀).le)
    have hlog_le : Real.log (1 / (2 * η₀ * Real.sqrt m)) ≤
        Real.log (1 / (2 * η₀ * Real.sqrt δ)) :=
      Real.log_le_log (one_div_pos.mpr (mul_pos (mul_pos zero_lt_two hη₀)
        (Real.sqrt_pos.mpr hm_pos))) hinv_le
    have hmax_le : max 0 (Real.log (1 / (2 * η₀ * Real.sqrt m))) ≤ M :=
      max_le_max le_rfl hlog_le
    linarith
  obtain ⟨x₀, -, hx₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : X n ↦ (π n).real {x})
  exact ctmcMixingTime_pos_of_exists_measureReal_lt (hπ n) hε₀
    ⟨x₀, by rw [← hx₀_eq]; dsimp only [δ] at hm_lt_δ; linarith⟩

private lemma sqrt_le_self_of_one_le {r : ℝ} (hr : 1 ≤ r) : Real.sqrt r ≤ r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1 : Real.sqrt r * 1 ≤ Real.sqrt r * Real.sqrt r :=
    mul_le_mul_of_nonneg_left (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr)
      (Real.sqrt_nonneg _)
  rwa [mul_one, Real.mul_self_sqrt hr_pos.le] at h1

private lemma one_le_sq_returnPathBound_mul_one_add_log {S : Type*} [Fintype S] [Nontrivial S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    1 ≤ (returnPathBound κ : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag κ)) := by
  have hk : 1 ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
  have hlog : 0 ≤ Real.log (invMinOffDiag κ) := Real.log_nonneg (one_le_invMinOffDiag κ)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (by linarith)

/-- Divergence $t_{\mathrm{mix}}^{(n)}(\varepsilon) \to \infty$ for every $\varepsilon \in (0, 1)$
from the main asymptotic assumption (without any Bakry–Émery curvature hypothesis). -/
theorem tendsto_ctmcMixingTime_atTop_of_main_assumption
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε)
      atTop atTop := by
  set η : ℝ := min (1 - ε) (1 / 4)
  have hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (sub_pos.mpr hε.2) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have ha_ge : ∀ n, (1 / 2 : ℝ) ≤ (returnPathBound (κ n) : ℝ) ^ 2 *
      (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) := fun n ↦ by
    have h1 := one_le_sq_returnPathBound_mul_one_add_log (κ n)
    have htrel := one_half_le_relaxationTime (hπ n)
    nlinarith
  have ht_η := tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero (by norm_num) ha_ge
    (hmain η hη).1 (hmain η hη).2
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) ht_η
  exact ctmcMixingTime_le_of_le (hπ n) hε.1
    (by dsimp only [η]; linarith [min_le_left (1 - ε) (1 / 4)])

/-- Continuous-time mixing-time cutoff on non-negatively curved finite irreducible Markov chains
without symmetric transition support. -/
theorem hasMixingCutoff_of_bakryEmeryCurvature_nonneg
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasMixingCutoff
      (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) := by
  let t_mix := fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε
  have hhalf_top := tendsto_ctmcMixingTime_atTop_of_main_assumption hπ hmain
    (ε := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine hasMixingCutoff_of_lt_half
    ((hhalf_top.eventually (eventually_gt_atTop 0)).mono fun _ hn ↦ hn.ne') fun ε hε₀ hε₁ ↦ ?_
  have ht_top := tendsto_ctmcMixingTime_atTop_of_main_assumption hπ hmain
    (ε := 1 - ε) ⟨by linarith, by linarith⟩
  let M : ℕ → ℝ := fun n ↦
    (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
      relaxationTime (κ n) (π n) / Real.sqrt (t_mix n (1 - ε))
  have hM : Tendsto M atTop (𝓝 0) := (hmain ε ⟨hε₀, hε₁⟩).2
  have hk_div : Tendsto (fun n ↦ (returnPathBound (κ n) : ℝ) / Real.sqrt (t_mix n (1 - ε)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (fun n ↦ ?_) (by simpa using hM.const_mul 2)
    have hk : 1 ≤ (returnPathBound (κ n) : ℝ) := by exact_mod_cast one_le_returnPathBound (κ n)
    have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) := Real.log_nonneg (one_le_invMinOffDiag (κ n))
    have htrel := one_half_le_relaxationTime (hπ n)
    have hnum : (returnPathBound (κ n) : ℝ) ≤
        2 * ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n)) := by
      have hk_sq : (returnPathBound (κ n) : ℝ) ≤ (returnPathBound (κ n) : ℝ) ^ 2 := by nlinarith
      have h1 : 1 ≤ 2 * (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) := by
        nlinarith
      nlinarith
    exact (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans_eq (by dsimp only [M]; ring)
  have hk2_trel : Tendsto (fun n ↦
      (returnPathBound (κ n) : ℝ) ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) / t_mix n (1 - ε))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (by positivity)
      (Matrix.ctmcMixingTime_nonneg _ _ _)) ?_ (by simpa using hM.const_mul (Real.sqrt 2))
    filter_upwards [ht_top.eventually (eventually_ge_atTop 1)] with n ht_ge1
    have ht_pos : 0 < t_mix n (1 - ε) := lt_of_lt_of_le zero_lt_one ht_ge1
    have htrel := one_half_le_relaxationTime (hπ n)
    have hsqrt_trel : Real.sqrt (relaxationTime (κ n) (π n)) ≤
        Real.sqrt 2 * relaxationTime (κ n) (π n) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * relaxationTime (κ n) (π n))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith
    have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) := Real.log_nonneg (one_le_invMinOffDiag (κ n))
    calc (returnPathBound (κ n) : ℝ) ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) / t_mix n (1 - ε)
        ≤ (returnPathBound (κ n) : ℝ) ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) /
            Real.sqrt (t_mix n (1 - ε)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr ht_pos)
            (sqrt_le_self_of_one_le ht_ge1)
      _ ≤ Real.sqrt 2 * ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n)) / Real.sqrt (t_mix n (1 - ε)) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hmul1 : (returnPathBound (κ n) : ℝ) ^ 2 * Real.sqrt (relaxationTime (κ n) (π n)) ≤
              (returnPathBound (κ n) : ℝ) ^ 2 * (Real.sqrt 2 * relaxationTime (κ n) (π n)) :=
            mul_le_mul_of_nonneg_left hsqrt_trel (by positivity)
          have : 0 ≤ Real.sqrt 2 * (returnPathBound (κ n) : ℝ) ^ 2 *
              relaxationTime (κ n) (π n) := by positivity
          nlinarith
      _ = Real.sqrt 2 * M n := by dsimp only [M]; ring
  have hvar_ev := eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le hπ hBE
    (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1) hk_div hk2_trel
  have hdiff_zero : Tendsto (fun n ↦ 1 - t_mix n (1 - ε) / t_mix n ε) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hM.const_mul (26 / ε ^ 2))
    · filter_upwards [ht_top.eventually (eventually_ge_atTop 1)] with n ht_ge1
      have hmono := ctmcMixingTime_le_of_le (hπ n) hε₀ (by linarith : ε ≤ 1 - ε)
      have htε_pos : 0 < t_mix n ε := lt_of_lt_of_le zero_lt_one (ht_ge1.trans hmono)
      exact sub_nonneg.mpr ((div_le_one htε_pos).mpr hmono)
    · filter_upwards [ht_top.eventually (eventually_ge_atTop 1), hvar_ev] with n ht_ge1 hV
      have hmono : t_mix n (1 - ε) ≤ t_mix n ε := ctmcMixingTime_le_of_le (hπ n) hε₀ (by linarith)
      have ht1_pos : 0 < t_mix n (1 - ε) := lt_of_lt_of_le zero_lt_one ht_ge1
      have htε_pos : 0 < t_mix n ε := ht1_pos.trans_le hmono
      have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) :=
        Real.log_nonneg (one_le_invMinOffDiag (κ n))
      have hsqrt_V : Real.sqrt (ctmcMaxRelVarentropy (rateOneGenerator (κ n)) (π n)
            (t_mix n (1 - ε))) ≤
          12 * (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            Real.sqrt (t_mix n (1 - ε)) := by
        refine (Real.sqrt_le_sqrt hV).trans_eq ?_
        rw [show 144 * (returnPathBound (κ n) : ℝ) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 *
            t_mix n (1 - ε) =
          (12 * (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n)))) ^ 2 *
            t_mix n (1 - ε) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hwin := ctmcMixingTime_sub_le_two_div_sq_relaxationTime (hπ n) hε₀ hε₁
      have htrel_pos := relaxationTime_pos (hπ n)
      have hsub_le : t_mix n ε - t_mix n (1 - ε) ≤
          (2 / ε ^ 2) * relaxationTime (κ n) (π n) +
            (24 / ε ^ 2) * ((returnPathBound (κ n) : ℝ) ^ 2 *
              (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) *
              Real.sqrt (t_mix n (1 - ε))) := by
        have hstep : (2 / ε ^ 2) * relaxationTime (κ n) (π n) *
              (1 + Real.sqrt (ctmcMaxRelVarentropy (rateOneGenerator (κ n)) (π n)
                (t_mix n (1 - ε)))) ≤
            (2 / ε ^ 2) * relaxationTime (κ n) (π n) *
              (1 + 12 * (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
                Real.sqrt (t_mix n (1 - ε))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact hwin.trans (hstep.trans_eq (by ring))
      have h1 := one_le_sq_returnPathBound_mul_one_add_log (κ n)
      have hterm1 : relaxationTime (κ n) (π n) / t_mix n ε ≤ M n := by
        calc relaxationTime (κ n) (π n) / t_mix n ε
            ≤ relaxationTime (κ n) (π n) / Real.sqrt (t_mix n (1 - ε)) :=
              div_le_div_of_nonneg_left htrel_pos.le (Real.sqrt_pos.mpr ht1_pos)
                ((sqrt_le_self_of_one_le ht_ge1).trans hmono)
          _ ≤ M n := div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
      have hterm2 : (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n) * Real.sqrt (t_mix n (1 - ε)) / t_mix n ε ≤ M n := by
        have hsqrt_eq : Real.sqrt (t_mix n (1 - ε)) / t_mix n (1 - ε) =
            (Real.sqrt (t_mix n (1 - ε)))⁻¹ := by
          have hs_pos : 0 < Real.sqrt (t_mix n (1 - ε)) := Real.sqrt_pos.mpr ht1_pos
          calc Real.sqrt (t_mix n (1 - ε)) / t_mix n (1 - ε)
              = Real.sqrt (t_mix n (1 - ε)) /
                  (Real.sqrt (t_mix n (1 - ε)) * Real.sqrt (t_mix n (1 - ε))) := by
                rw [Real.mul_self_sqrt ht1_pos.le]
            _ = (Real.sqrt (t_mix n (1 - ε)))⁻¹ := by field_simp [hs_pos.ne']
        calc (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
              relaxationTime (κ n) (π n) * Real.sqrt (t_mix n (1 - ε)) / t_mix n ε
            ≤ (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
                relaxationTime (κ n) (π n) * Real.sqrt (t_mix n (1 - ε)) / t_mix n (1 - ε) :=
              div_le_div_of_nonneg_left (by positivity) ht1_pos hmono
          _ = M n := by
              rw [mul_div_assoc _ (Real.sqrt (t_mix n (1 - ε))) (t_mix n (1 - ε)), hsqrt_eq]
              dsimp only [M]; ring
      have hdiv_le := div_le_div_of_nonneg_right hsub_le htε_pos.le
      rw [sub_div, div_self htε_pos.ne'] at hdiv_le
      refine hdiv_le.trans ?_
      rw [add_div, mul_div_assoc, mul_div_assoc]
      calc (2 / ε ^ 2) * (relaxationTime (κ n) (π n) / t_mix n ε) +
              (24 / ε ^ 2) * ((returnPathBound (κ n) : ℝ) ^ 2 *
                (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) *
                Real.sqrt (t_mix n (1 - ε)) / t_mix n ε)
          ≤ (2 / ε ^ 2) * M n + (24 / ε ^ 2) * M n :=
            add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity))
              (mul_le_mul_of_nonneg_left hterm2 (by positivity))
        _ = (26 / ε ^ 2) * M n := by ring
  have hinv_tendsto : Tendsto (fun n ↦ t_mix n (1 - ε) / t_mix n ε) atTop (𝓝 1) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_zero
  have h1 := hinv_tendsto.inv₀ one_ne_zero
  rw [inv_one] at h1
  exact h1.congr fun n ↦ inv_div (t_mix n (1 - ε)) (t_mix n ε)

/-- Specialization of `hasMixingCutoff_of_bakryEmeryCurvature_nonneg` to `stationaryDist`. -/
theorem hasMixingCutoff_stationaryDist_of_bakryEmeryCurvature_nonneg
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime
          (fun x ↦ (stationaryDist (κ n)).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (stationaryDist (κ n)) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (stationaryDist (κ n)).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasMixingCutoff (fun n ε ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (stationaryDist (κ n)).real {x}) ε) :=
  hasMixingCutoff_of_bakryEmeryCurvature_nonneg (fun n ↦ invariant_stationaryDist (κ n)) hBE hmain

/-- When $|\mathcal{X}_{(n)}| \ge 3$ eventually, the unguarded asymptotic ratio assumption alone
forces eventual positivity of $t_{\mathrm{mix}}^{(n)}(1 - \varepsilon)$ for all
$\varepsilon \in (0, 1 / 2)$ and hence yields continuous-time mixing cutoff under non-negative
Bakry–Émery curvature. -/
theorem hasMixingCutoff_of_three_le_card
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hcard : ∀ᶠ n in atTop, 3 ≤ Fintype.card (X n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasMixingCutoff
      (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) := by
  refine hasMixingCutoff_of_bakryEmeryCurvature_nonneg hπ hBE fun ε hε ↦ ⟨?_, hmain ε hε⟩
  have h512 : (5 / 12 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hpos_712 : ∀ᶠ n in atTop,
      0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (7 / 12) := by
    filter_upwards [hcard] with n hn
    exact ctmcMixingTime_pos_of_three_le_card (hπ n) hn (by norm_num) (by norm_num)
  have hlim_712 := hmain (5 / 12) h512
  rw [show (1 : ℝ) - 5 / 12 = 7 / 12 by norm_num] at hlim_712
  have htrel_div_zero : Tendsto (fun n ↦
      relaxationTime (κ n) (π n) /
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (7 / 12))
      atTop (𝓝 0) := by
    have ht_top := tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero (c := 1 / 2) (by norm_num)
      (fun n ↦ by
        have h1 := one_le_sq_returnPathBound_mul_one_add_log (κ n)
        have htrel := one_half_le_relaxationTime (hπ n)
        nlinarith) hpos_712 hlim_712
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (relaxationTime_pos (hπ n)).le
      (Matrix.ctmcMixingTime_nonneg _ _ _)) ?_ hlim_712
    filter_upwards [ht_top.eventually (eventually_ge_atTop 1)] with n ht_ge1
    have ht_pos : 0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (7 / 12) :=
      lt_of_lt_of_le zero_lt_one ht_ge1
    have h1 := one_le_sq_returnPathBound_mul_one_add_log (κ n)
    have htrel_pos := relaxationTime_pos (hπ n)
    exact (div_le_div_of_nonneg_left htrel_pos.le (Real.sqrt_pos.mpr ht_pos)
      (sqrt_le_self_of_one_le ht_ge1)).trans
      (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _))
  have hgt0 : Tendsto (fun n ↦
      relaxationTime (κ n) (π n) /
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (7 / 12))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htrel_div_zero
      (hpos_712.mono fun n hn ↦ div_pos (relaxationTime_pos (hπ n)) hn)
  have hdiv_top : Tendsto (fun n ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (7 / 12) /
        relaxationTime (κ n) (π n)) atTop atTop :=
    hgt0.inv_tendsto_nhdsGT_zero.congr fun n ↦ inv_div _ _
  exact eventually_ctmcMixingTime_pos_of_div_relaxationTime_tendsto_atTop hπ
    (by norm_num : (0 : ℝ) < 7 / 12) hdiv_top (by linarith [hε.2]) (by linarith [hε.1])

end MainCutoffTheorem

/-! ### 4. Comparison with Salez's symmetric-support cutoff criterion -/

section SalezComparison

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nontrivial (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, DiscreteMeasurableSpace (X n)]
  {κ : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (κ n)]
  [∀ n, IsIrreducible Measure.count (κ n)]

/-- Equivalence between the main square-root assumption on `(0, 1 / 2)` and the squared mixing-time
ratio condition across all `ε ∈ (0, 1)`. -/
theorem main_assumption_iff_sq_div_ctmcMixingTime
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (κ n).Invariant (π n)) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) ↔
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) ∧
      Tendsto (fun n ↦
        ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n)) ^ 2 /
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) atTop (𝓝 0)) := by
  let a : ℕ → ℝ := fun n ↦ (returnPathBound (κ n) : ℝ) ^ 2 *
    (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n)
  let t : ℕ → ℝ → ℝ := fun n ε ↦
    (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by
    have hlog := Real.log_nonneg (one_le_invMinOffDiag (κ n))
    have htrel := (relaxationTime_pos (hπ n)).le
    dsimp only [a]; positivity
  constructor
  · intro hmain ε hε
    have ht_top := tendsto_ctmcMixingTime_atTop_of_main_assumption hπ hmain hε
    refine ⟨ht_top.eventually (eventually_gt_atTop 0), ?_⟩
    set η : ℝ := min (1 - ε) (1 / 4)
    have hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_min (sub_pos.mpr hε.2) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hlim_sq := (hmain η hη).2.pow 2
    rw [zero_pow (by norm_num)] at hlim_sq
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (sq_nonneg _) (Matrix.ctmcMixingTime_nonneg _ _ _)) ?_ hlim_sq
    filter_upwards [(hmain η hη).1] with n hn_pos
    have hmono : t n (1 - η) ≤ t n ε :=
      ctmcMixingTime_le_of_le (hπ n) hε.1
        (by dsimp only [η]; linarith [min_le_left (1 - ε) (1 / 4)])
    exact (div_le_div_of_nonneg_left (sq_nonneg (a n)) hn_pos hmono).trans_eq
      (by rw [div_pow, Real.sq_sqrt (Matrix.ctmcMixingTime_nonneg _ _ _)])
  · intro hsq ε hε
    have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    refine ⟨(hsq (1 - ε) h1ε).1, ?_⟩
    have hlim := ((hsq (1 - ε) h1ε).2.sqrt).congr'
      (Eventually.of_forall fun n ↦ by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ha_nn n)])
    simpa only [Real.sqrt_zero] using hlim

/-- Under symmetric support and $|\mathcal{X}_{(n)}| \ge 3$, the main asymptotic assumption is
equivalent to Salez's condition `(t_rel^(n) * log Δ_n)^2 / t_mix^(n)(ε) → 0` for all `ε ∈ (0, 1)`.
-/
theorem main_assumption_iff_salez_of_hasSymmSupport
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hsymm : ∀ n, HasSymmSupport (κ n))
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) ↔
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (relaxationTime (κ n) (π n) * Real.log (invMinOffDiag (κ n))) ^ 2 /
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) atTop (𝓝 0)) := by
  rw [main_assumption_iff_sq_div_ctmcMixingTime hπ]
  have hk_eq : ∀ n, (returnPathBound (κ n) : ℝ) = 1 := fun n ↦ by
    exact_mod_cast (hasSymmSupport_iff_returnPathBound_eq_one (κ n)).mp (hsymm n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : ∀ n, Real.log 2 ≤ Real.log (invMinOffDiag (κ n)) := fun n ↦
    log_two_le_log_invMinOffDiag_of_hasSymmSupport (hcard n) (hsymm n)
  constructor
  · intro h ε hε
    refine squeeze_zero (fun n ↦ div_nonneg (sq_nonneg _) (Matrix.ctmcMixingTime_nonneg _ _ _))
      (fun n ↦ ?_) (h ε hε).2
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (relaxationTime_pos (hπ n)).le
      (hlog2_pos.le.trans (hlog_ge n))) ?_ 2) (Matrix.ctmcMixingTime_nonneg _ _ _)
    rw [hk_eq n, one_pow, one_mul, mul_comm (1 + Real.log (invMinOffDiag (κ n)))]
    exact mul_le_mul_of_nonneg_left (by linarith) (relaxationTime_pos (hπ n)).le
  · intro hsalez ε hε
    have hlim : Tendsto (fun n ↦
        ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n)) ^ 2 /
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ div_nonneg (sq_nonneg _) (Matrix.ctmcMixingTime_nonneg _ _ _))
        (fun n ↦ ?_) (by simpa using (hsalez ε hε).const_mul ((1 + 1 / Real.log 2) ^ 2))
      have h1add : 1 + Real.log (invMinOffDiag (κ n)) ≤
          (1 + 1 / Real.log 2) * Real.log (invMinOffDiag (κ n)) := by
        have hinv : 1 ≤ (1 / Real.log 2) * Real.log (invMinOffDiag (κ n)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]; exact hlog_ge n
        nlinarith
      have hsq : ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n)) ^ 2 ≤
          (1 + 1 / Real.log 2) ^ 2 *
            (relaxationTime (κ n) (π n) * Real.log (invMinOffDiag (κ n))) ^ 2 := by
        rw [hk_eq n, one_pow, one_mul, ← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (by linarith [hlog2_pos.le.trans (hlog_ge n)])
          (relaxationTime_pos (hπ n)).le) ?_ 2
        calc (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n)
            ≤ ((1 + 1 / Real.log 2) * Real.log (invMinOffDiag (κ n))) *
                relaxationTime (κ n) (π n) :=
              mul_le_mul_of_nonneg_right h1add (relaxationTime_pos (hπ n)).le
          _ = (1 + 1 / Real.log 2) *
                (relaxationTime (κ n) (π n) * Real.log (invMinOffDiag (κ n))) := by ring
      have hdiv := div_le_div_of_nonneg_right hsq
        (Matrix.ctmcMixingTime_nonneg (rateOneGenerator (κ n)) (fun x ↦ (π n).real {x}) ε)
      simpa only [one_div, mul_div_assoc'] using hdiv
    refine ⟨?_, hlim⟩
    have ht_pos_half : ∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 2) :=
      Eventually.of_forall fun n ↦
        ctmcMixingTime_pos_of_three_le_card (hπ n) (hcard n) (by norm_num) (by norm_num)
    have hsalez_half := hsalez (1 / 2) ⟨by norm_num, by norm_num⟩
    have hlog_ge_half : ∀ n, (1 / 2 : ℝ) ≤ Real.log (invMinOffDiag (κ n)) := fun n ↦ by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith [hlog_ge n]
    have htrel_div : Tendsto (fun n ↦
        relaxationTime (κ n) (π n) /
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 2))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ div_nonneg (relaxationTime_pos (hπ n)).le
        (Matrix.ctmcMixingTime_nonneg _ _ _)) (fun n ↦ ?_) (by simpa using hsalez_half.const_mul 8)
      have htrel := one_half_le_relaxationTime (hπ n)
      have hlog := hlog_ge_half n
      have hsq : relaxationTime (κ n) (π n) ≤
          8 * (relaxationTime (κ n) (π n) * Real.log (invMinOffDiag (κ n))) ^ 2 := by
        have h1 : (1 / 8 : ℝ) ≤
            relaxationTime (κ n) (π n) * (Real.log (invMinOffDiag (κ n))) ^ 2 := by
          have h2 : (1 / 4 : ℝ) ≤ (Real.log (invMinOffDiag (κ n))) ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (relaxationTime_pos (hπ n)).le]
      have hdiv := div_le_div_of_nonneg_right hsq
        (Matrix.ctmcMixingTime_nonneg (rateOneGenerator (κ n)) (fun x ↦ (π n).real {x}) (1 / 2))
      simpa only [one_div, mul_div_assoc'] using hdiv
    have hgt0 : Tendsto (fun n ↦
        relaxationTime (κ n) (π n) /
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 2))
        atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htrel_div
        (ht_pos_half.mono fun n hn ↦ div_pos (relaxationTime_pos (hπ n)) hn)
    have hdiv_top : Tendsto (fun n ↦
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 2) /
          relaxationTime (κ n) (π n)) atTop atTop :=
      hgt0.inv_tendsto_nhdsGT_zero.congr fun n ↦ inv_div _ _
    exact eventually_ctmcMixingTime_pos_of_div_relaxationTime_tendsto_atTop hπ
      (by norm_num : (0 : ℝ) < 1 / 2) hdiv_top hε.1 hε.2

/-- Continuous-time mixing cutoff under Salez's condition and non-negative Bakry–Émery curvature
on symmetric-support chains with $|\mathcal{X}_{(n)}| \ge 3$. -/
theorem hasMixingCutoff_of_salez_condition
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hsymm : ∀ n, HasSymmSupport (κ n))
    (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hsalez : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (relaxationTime (κ n) (π n) * Real.log (invMinOffDiag (κ n))) ^ 2 /
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) atTop (𝓝 0)) :
    HasMixingCutoff
      (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) :=
  hasMixingCutoff_of_bakryEmeryCurvature_nonneg hπ hBE
    ((main_assumption_iff_salez_of_hasSymmSupport hπ hsymm hcard).mpr hsalez)

/-- Specialization of `hasMixingCutoff_of_salez_condition` to `stationaryDist`. -/
theorem hasMixingCutoff_stationaryDist_of_salez_condition
    (hsymm : ∀ n, HasSymmSupport (κ n))
    (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hsalez : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (relaxationTime (κ n) (stationaryDist (κ n)) * Real.log (invMinOffDiag (κ n))) ^ 2 /
          (rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (stationaryDist (κ n)).real {x}) ε) atTop (𝓝 0)) :
    HasMixingCutoff (fun n ε ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (stationaryDist (κ n)).real {x}) ε) :=
  hasMixingCutoff_of_salez_condition (fun n ↦ invariant_stationaryDist (κ n))
    hsymm hcard hBE hsalez

end SalezComparison

/-! ### 5. State-space-size sufficient condition via the directed Moore bound -/

section SufficientCondition

private lemma rpow_neg_three_fourths_eq_div {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Real.sqrt a / r = Real.sqrt (a / Real.sqrt r) * r ^ (-(3 / 4 : ℝ)) := by
  rcases le_or_gt 0 a with ha | ha
  · have hpow : Real.sqrt (Real.sqrt r) * r ^ (3 / 4 : ℝ) = r := by
      calc Real.sqrt (Real.sqrt r) * r ^ (3 / 4 : ℝ)
          = (r ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * r ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        _ = r ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ) + 3 / 4) := by
            rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
        _ = r := by norm_num
    calc Real.sqrt a / r
        = Real.sqrt a / (Real.sqrt (Real.sqrt r) * r ^ (3 / 4 : ℝ)) := by rw [hpow]
      _ = (Real.sqrt a / Real.sqrt (Real.sqrt r)) * (r ^ (3 / 4 : ℝ))⁻¹ := by ring
      _ = Real.sqrt (a / Real.sqrt r) * r ^ (-(3 / 4 : ℝ)) := by
          rw [Real.sqrt_div ha, Real.rpow_neg hr.le]
  · have hneg : a / Real.sqrt r ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha.le (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_zero_of_nonpos ha.le, Real.sqrt_eq_zero_of_nonpos hneg]; simp

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Nontrivial (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, DiscreteMeasurableSpace (X n)]
  {κ : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (κ n)]
  [∀ n, IsIrreducible Measure.count (κ n)]

private lemma suffice_R_pos_and_div {n : ℕ}
    (κ : Kernel (X n) (X n)) [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    let R := Real.log (Fintype.card (X n) : ℝ) /
      ((1 + (returnPathBound κ : ℝ)) ^ 5 * (1 + Real.log (invMinOffDiag κ)) ^ 3)
    0 < R ∧
      ∀ t : ℝ, t * Real.sqrt (((1 + (returnPathBound κ : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag κ)) ^ 3) / Real.log (Fintype.card (X n) : ℝ)) =
        t / Real.sqrt R := by
  intro R
  have hcard : (2 : ℝ) ≤ (Fintype.card (X n) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (X n))
  have hlog_card : 0 < Real.log (Fintype.card (X n) : ℝ) := Real.log_pos (by linarith)
  have hlog_Δ : 0 ≤ Real.log (invMinOffDiag κ) := Real.log_nonneg (one_le_invMinOffDiag κ)
  have hk : 1 ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  refine ⟨hR_pos, fun t ↦ ?_⟩
  rw [show ((1 + (returnPathBound κ : ℝ)) ^ 5 *
      (1 + Real.log (invMinOffDiag κ)) ^ 3) / Real.log (Fintype.card (X n) : ℝ) = R⁻¹ from by
    dsimp only [R]; rw [inv_div], Real.sqrt_inv, div_eq_mul_inv]

/-- State-space-size sufficient condition for the mixing-time ratio at every `ε ∈ [1 / 2, 1)`. -/
theorem tendsto_ctmcMixingTime_ratio_of_card_sufficient
    [∀ n, DecidableEq (X n)]
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hsuff : Tendsto (fun n ↦ relaxationTime (κ n) (π n) *
      Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
        Real.log (Fintype.card (X n) : ℝ))) atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Tendsto (fun n ↦
      (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
        relaxationTime (κ n) (π n) /
        Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε))
      atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun n ↦
    Real.log (Fintype.card (X n) : ℝ) /
      ((1 + (returnPathBound (κ n) : ℝ)) ^ 5 * (1 + Real.log (invMinOffDiag (κ n))) ^ 3)
  let L : ℕ → ℝ := fun n ↦
    Real.log (Fintype.card (X n) : ℝ) /
      ((1 + (returnPathBound (κ n) : ℝ)) * (1 + Real.log (invMinOffDiag (κ n))))
  let t : ℕ → ℝ := fun n ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε
  have hR_pos : ∀ n, 0 < R n := fun n ↦ (suffice_R_pos_and_div (κ n)).1
  have hLR_eq : ∀ n, L n =
      (1 + (returnPathBound (κ n) : ℝ)) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 * R n :=
    fun n ↦ by
      have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) :=
        Real.log_nonneg (one_le_invMinOffDiag (κ n))
      dsimp only [L, R]; field_simp [show (1 : ℝ) + returnPathBound (κ n) ≠ 0 by positivity,
        show (1 : ℝ) + Real.log (invMinOffDiag (κ n)) ≠ 0 by linarith]
  have hR_le_L : ∀ n, R n ≤ L n := fun n ↦ by
    rw [hLR_eq n]
    have hk : 1 ≤ (returnPathBound (κ n) : ℝ) := by exact_mod_cast one_le_returnPathBound (κ n)
    have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) := Real.log_nonneg (one_le_invMinOffDiag (κ n))
    have hfac : 1 ≤ (1 + (returnPathBound (κ n) : ℝ)) ^ 4 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    exact (one_mul (R n)).symm.trans_le (mul_le_mul_of_nonneg_right hfac (hR_pos n).le)
  have hsuff_div : Tendsto (fun n ↦ relaxationTime (κ n) (π n) / Real.sqrt (R n)) atTop (𝓝 0) :=
    hsuff.congr fun n ↦ (suffice_R_pos_and_div (κ n)).2 _
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero (c := 1 / 2) (by norm_num)
      (fun n ↦ one_half_le_relaxationTime (hπ n)) (Eventually.of_forall hR_pos) hsuff_div
  have hL_top : Tendsto L atTop atTop := Filter.tendsto_atTop_mono hR_le_L hR_top
  have hk_trel_div_L : Tendsto (fun n ↦
      (returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n)) / L n) atTop (𝓝 0) := by
    have hlim_prod : Tendsto (fun n ↦
        Real.sqrt (relaxationTime (κ n) (π n) / Real.sqrt (R n)) *
          (R n) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ Real.sqrt (relaxationTime (κ n) (π n) / Real.sqrt (R n)))
          atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hsuff_div.sqrt
      have h2 : Tendsto (fun n ↦ (R n) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hR_top
      simpa only [mul_zero] using h1.mul h2
    refine squeeze_zero (fun n ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      ((hR_pos n).trans_le (hR_le_L n)).le) (fun n ↦ ?_) hlim_prod
    have hRn_pos : 0 < R n := hR_pos n
    have hk : 1 ≤ (returnPathBound (κ n) : ℝ) := by exact_mod_cast one_le_returnPathBound (κ n)
    have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) := Real.log_nonneg (one_le_invMinOffDiag (κ n))
    have hfac : 1 ≤ (1 + (returnPathBound (κ n) : ℝ)) ^ 3 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    have hstep1 : (returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n)) / L n ≤
        Real.sqrt (relaxationTime (κ n) (π n)) / R n := by
      rw [hLR_eq n]
      calc (returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n)) /
            ((1 + (returnPathBound (κ n) : ℝ)) ^ 4 *
              (1 + Real.log (invMinOffDiag (κ n))) ^ 2 * R n)
          ≤ (1 + (returnPathBound (κ n) : ℝ)) * Real.sqrt (relaxationTime (κ n) (π n)) /
              ((1 + (returnPathBound (κ n) : ℝ)) ^ 4 *
                (1 + Real.log (invMinOffDiag (κ n))) ^ 2 * R n) := by gcongr; linarith
        _ = Real.sqrt (relaxationTime (κ n) (π n)) /
              (((1 + (returnPathBound (κ n) : ℝ)) ^ 3 *
                (1 + Real.log (invMinOffDiag (κ n))) ^ 2) * R n) := by
            field_simp [show (1 : ℝ) + returnPathBound (κ n) ≠ 0 by linarith]
        _ ≤ Real.sqrt (relaxationTime (κ n) (π n)) / R n :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hRn_pos (by nlinarith)
    exact hstep1.trans_eq (rpow_neg_three_fourths_eq_div hRn_pos (relaxationTime (κ n) (π n)))
  set c_ε : ℝ := Real.sqrt (2 / (1 - ε))
  have hcε_pos : 0 < c_ε := Real.sqrt_pos.mpr (div_pos zero_lt_two (sub_pos.mpr hε.2))
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hL_le_step : ∀ n, L n ≤ t n + c_ε * Real.sqrt (t n) +
      c_ε * ((returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n))) := fun n ↦ by
    have hmoore := log_card_div_one_add_log_invMinOffDiag_le_directedDiam (κ n)
    have hdiam := directedDiam_le_of_ctmcMixingTime (hπ n) (by linarith [hε.1]) hε.2
    have h1k_pos : 0 < 1 + (returnPathBound (κ n) : ℝ) := by positivity
    have hL_le_diam : L n ≤ (directedDiam (κ n) : ℝ) / (1 + (returnPathBound (κ n) : ℝ)) := by
      dsimp only [L]
      rw [mul_comm (1 + (returnPathBound (κ n) : ℝ)), ← div_div]
      exact div_le_div_of_nonneg_right hmoore h1k_pos.le
    have hdiam_div := (div_le_iff₀' h1k_pos).mpr hdiam
    have hsq1 : Real.sqrt (2 * t n / (1 - ε)) = c_ε * Real.sqrt (t n) := by
      rw [show 2 * t n / (1 - ε) = (2 / (1 - ε)) * t n by ring, Real.sqrt_mul (by positivity)]
    have hsq2 : Real.sqrt (relaxationTime (κ n) (π n) / (1 - ε)) ≤
        c_ε * Real.sqrt (relaxationTime (κ n) (π n)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [(relaxationTime_pos (hπ n)).le]) h1ε_pos.le
    calc L n ≤ (directedDiam (κ n) : ℝ) / (1 + (returnPathBound (κ n) : ℝ)) := hL_le_diam
      _ ≤ t n + Real.sqrt (2 * t n / (1 - ε)) +
            (returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n) / (1 - ε)) :=
          hdiam_div
      _ ≤ t n + c_ε * Real.sqrt (t n) +
            c_ε * ((returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n))) := by
          rw [hsq1]
          have h2 := mul_le_mul_of_nonneg_left hsq2 (Nat.cast_nonneg (returnPathBound (κ n)))
          linarith
  have ht_lower : ∀ᶠ n in atTop, L n / (2 * (1 + c_ε)) ≤ t n := by
    have hsmall : ∀ᶠ n in atTop,
        c_ε * ((returnPathBound (κ n) : ℝ) * Real.sqrt (relaxationTime (κ n) (π n))) ≤ L n / 2 := by
      filter_upwards [(tendsto_order.mp hk_trel_div_L).2 (1 / (2 * c_ε))
        (div_pos zero_lt_one (mul_pos zero_lt_two hcε_pos)),
        hL_top.eventually (eventually_gt_atTop 0)] with n hn_lt hn_pos
      have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hn_pos).mp hn_lt) hcε_pos
      exact h2.le.trans_eq (by field_simp [hcε_pos.ne'])
    filter_upwards [hsmall, hL_top.eventually (eventually_gt_atTop (2 * (1 + c_ε)))] with n
      hsm hL_gt
    have hsum_ge : L n / 2 ≤ t n + c_ε * Real.sqrt (t n) := by linarith [hL_le_step n]
    have ht_gt1 : 1 < t n := by
      by_contra! ht_le1
      have hsqrt_le1 : Real.sqrt (t n) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht_le1
      nlinarith [hcε_pos]
    have hsqrt_le : Real.sqrt (t n) ≤ t n := sqrt_le_self_of_one_le ht_gt1.le
    have hsum_le : t n + c_ε * Real.sqrt (t n) ≤ (1 + c_ε) * t n := by nlinarith
    have h1c_pos : 0 < 1 + c_ε := by positivity
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + c_ε))]
    linarith
  have hsq_lim : Tendsto (fun n ↦
      ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
        relaxationTime (κ n) (π n)) ^ 2 / t n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (sq_nonneg _) (Matrix.ctmcMixingTime_nonneg _ _ _)) ?_
      (by simpa using (hsuff_div.pow 2).const_mul (2 * (1 + c_ε)))
    filter_upwards [ht_lower, hL_top.eventually (eventually_gt_atTop 0)] with n ht_lo hL_pos
    have hL2_pos : 0 < L n / (2 * (1 + c_ε)) := div_pos hL_pos (by positivity)
    have hk : 1 ≤ (returnPathBound (κ n) : ℝ) := by exact_mod_cast one_le_returnPathBound (κ n)
    have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) := Real.log_nonneg (one_le_invMinOffDiag (κ n))
    have hnum_le : ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n)) ^ 2 ≤
        (1 + (returnPathBound (κ n) : ℝ)) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 *
          (relaxationTime (κ n) (π n)) ^ 2 := by
      have hsq : (returnPathBound (κ n) : ℝ) ^ 2 ≤ (1 + (returnPathBound (κ n) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hfac : 0 ≤ (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) :=
        mul_nonneg (by linarith) (relaxationTime_pos (hπ n)).le
      have h1 : (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n) ≤
          (1 + (returnPathBound (κ n) : ℝ)) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n) := by nlinarith
      have h1_nn : 0 ≤ (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) := by
        have htrel_nn := (relaxationTime_pos (hπ n)).le; positivity
      exact (pow_le_pow_left₀ h1_nn h1 2).trans_eq (by ring)
    refine (div_le_div_of_nonneg_left (sq_nonneg _) hL2_pos ht_lo).trans ?_
    calc ((returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n)) ^ 2 / (L n / (2 * (1 + c_ε)))
        ≤ ((1 + (returnPathBound (κ n) : ℝ)) ^ 4 * (1 + Real.log (invMinOffDiag (κ n))) ^ 2 *
            (relaxationTime (κ n) (π n)) ^ 2) / (L n / (2 * (1 + c_ε))) :=
          div_le_div_of_nonneg_right hnum_le hL2_pos.le
      _ = 2 * (1 + c_ε) * (relaxationTime (κ n) (π n) / Real.sqrt (R n)) ^ 2 := by
          rw [hLR_eq n, div_pow, Real.sq_sqrt (hR_pos n).le]
          field_simp [show (1 : ℝ) + returnPathBound (κ n) ≠ 0 by positivity,
            show (1 : ℝ) + Real.log (invMinOffDiag (κ n)) ≠ 0 by linarith, (hR_pos n).ne']
  have hsqrt_lim := hsq_lim.sqrt.congr fun n ↦ by
    have ha_nn : 0 ≤ (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
        relaxationTime (κ n) (π n) := by
      have hlog := Real.log_nonneg (one_le_invMinOffDiag (κ n))
      have htrel := (relaxationTime_pos (hπ n)).le
      positivity
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha_nn]
  simpa only [Real.sqrt_zero] using hsqrt_lim

/-- The state-space-size sufficient condition implies `\eqref{eq:main-assumption}` (with eventual
positivity of $t_{\mathrm{mix}}^{(n)}(1 - \varepsilon)$) for all `ε ∈ (0, 1 / 2)`. -/
theorem main_assumption_of_card_sufficient
    [∀ n, DecidableEq (X n)]
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hsuff : Tendsto (fun n ↦ relaxationTime (κ n) (π n) *
      Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
        Real.log (Fintype.card (X n) : ℝ))) atTop (𝓝 0)) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0) := by
  have hcard_top : Tendsto (fun n ↦ (Fintype.card (X n) : ℝ)) atTop atTop := by
    have hsuff_div : Tendsto (fun n ↦ relaxationTime (κ n) (π n) /
        Real.sqrt (Real.log (Fintype.card (X n) : ℝ) /
          ((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
            (1 + Real.log (invMinOffDiag (κ n))) ^ 3))) atTop (𝓝 0) :=
      hsuff.congr fun n ↦ (suffice_R_pos_and_div (κ n)).2 _
    have hR_top := tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero (c := 1 / 2) (by norm_num)
      (fun n ↦ one_half_le_relaxationTime (hπ n))
      (Eventually.of_forall fun n ↦ (suffice_R_pos_and_div (κ n)).1) hsuff_div
    have hlog_top : Tendsto (fun n ↦ Real.log (Fintype.card (X n) : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hR_top
      have hcard : (2 : ℝ) ≤ (Fintype.card (X n) : ℝ) := by
        exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (X n))
      have hlog_card : 0 < Real.log (Fintype.card (X n) : ℝ) := Real.log_pos (by linarith)
      have hlog_Δ : 0 ≤ Real.log (invMinOffDiag (κ n)) :=
        Real.log_nonneg (one_le_invMinOffDiag (κ n))
      have hk : 1 ≤ (returnPathBound (κ n) : ℝ) := by exact_mod_cast one_le_returnPathBound (κ n)
      exact div_le_self hlog_card.le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))
    exact Filter.tendsto_atTop_mono (fun n ↦ Real.log_le_self (Nat.cast_nonneg _)) hlog_top
  intro ε hε
  refine ⟨?_, tendsto_ctmcMixingTime_ratio_of_card_sufficient hπ hsuff
    ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
  filter_upwards [hcard_top.eventually (eventually_ge_atTop (2 / ε))] with n hcard_ge
  obtain ⟨x, hx_le⟩ := exists_measureReal_singleton_le_inv_card (π n)
  have hcard_pos : (0 : ℝ) < (Fintype.card (X n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : 1 / (Fintype.card (X n) : ℝ) ≤ ε / 2 := by
    have h1 : 2 ≤ ε * (Fintype.card (X n) : ℝ) := by
      have := (div_le_iff₀ hε.1).mp hcard_ge; linarith
    rw [div_le_div_iff₀ hcard_pos zero_lt_two]; linarith
  have hx_lt : (π n).real {x} < 1 - (1 - ε) := by linarith [hε.1]
  exact ctmcMixingTime_pos_of_exists_measureReal_lt (hπ n) (by linarith [hε.2]) ⟨x, hx_lt⟩

/-- Continuous-time mixing cutoff under the state-space-size sufficient condition and non-negative
Bakry–Émery curvature. -/
theorem hasMixingCutoff_of_card_sufficient
    [∀ n, DecidableEq (X n)]
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hsuff : Tendsto (fun n ↦ relaxationTime (κ n) (π n) *
      Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
        Real.log (Fintype.card (X n) : ℝ))) atTop (𝓝 0)) :
    HasMixingCutoff
      (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) :=
  hasMixingCutoff_of_bakryEmeryCurvature_nonneg hπ hBE
    (main_assumption_of_card_sufficient hπ hsuff)

/-- Specialization of `hasMixingCutoff_of_card_sufficient` to `stationaryDist`. -/
theorem hasMixingCutoff_stationaryDist_of_card_sufficient
    [∀ n, DecidableEq (X n)]
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hsuff : Tendsto (fun n ↦ relaxationTime (κ n) (stationaryDist (κ n)) *
      Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
        Real.log (Fintype.card (X n) : ℝ))) atTop (𝓝 0)) :
    HasMixingCutoff (fun n ε ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (stationaryDist (κ n)).real {x}) ε) :=
  hasMixingCutoff_of_card_sufficient (fun n ↦ invariant_stationaryDist (κ n)) hBE hsuff

end SufficientCondition

end Papers.arxiv_2609_28518

end
