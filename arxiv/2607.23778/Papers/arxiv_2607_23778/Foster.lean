module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doan Dai Nguyen, Ana Bušić, "Stability in
   stochastic hypergraph matching I: necessary and sufficient criteria", arXiv:2607.23778,
   https://arxiv.org/abs/2607.23778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.MarkovChain.Invariant
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.ProcessShift

/-!
# Foster–Lyapunov Positive Recurrence and Hitting-Time Bounds

This module proves Foster's positive-recurrence criterion, finite expected hitting-time bounds, and
cycle-occupation moment bounds for discrete-state Markov chains on top of `TauCeti`'s
`ProbabilityTheory.Kernel` and `TauCeti.Probability.markovChainLaw`.

## Main results

* `foster_hittingTime_finset_le`: negative Lyapunov drift outside a finite set `F` gives the
  expected hitting-time bound `δ * E_x[τ_F] ≤ V(x)`.
* `foster_hittingTime_singleton_lt_top`: combining negative Lyapunov drift outside a finite set
  `F` with reachability of `x₀ ∈ F ∩ S'` from every `y ∈ F ∩ S'` inside a `κ`-closed set `S'`
  yields finite expected hitting time `E_x[τ_{x₀}] ≤ V(x) / δ + B < ∞` for all `x ∈ S'` and
  `κ.IsPositiveRecurrent x₀`.
* `exists_maximal_reaches` and `exists_isPositiveRecurrent_of_foster`: any finite nonempty
  exception set `F` with negative Lyapunov drift outside `F` contains a positive recurrent state
  `x* ∈ F`.
* `lintegral_cycleOccupation_le_of_drift`: Foster drift bounds the `L¹`-moment of `g` under the
  cycle occupation measure `κ.cycleOccupation x*`.
-/

public section

namespace Papers.arxiv_2607_23778

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

section TruncatedHitting

variable {S : Type*}

/-- Truncated hitting time `min(n, τ_A)` defined by primitive recursion on `n` along `shift S`. -/
private def truncHit (A : Set S) [DecidablePred (· ∈ A)] : ℕ → (ℕ → S) → ℕ
  | 0, _ => 0
  | n + 1, ω => if ω 0 ∈ A then 0 else 1 + truncHit A n (shift S ω)

/-- State stopped at `truncHit A n ω`. -/
private def truncStop (A : Set S) [DecidablePred (· ∈ A)] : ℕ → (ℕ → S) → S
  | 0, ω => ω 0
  | n + 1, ω => if ω 0 ∈ A then ω 0 else truncStop A n (shift S ω)

private theorem truncHit_le (A : Set S) [DecidablePred (· ∈ A)] (n : ℕ) (ω : ℕ → S) :
    truncHit A n ω ≤ n := by
  induction n generalizing ω with
  | zero => simp [truncHit]
  | succ n ih =>
    simp only [truncHit]
    split_ifs
    · exact Nat.zero_le _
    · have := ih (shift S ω); omega

private theorem truncHit_mono (A : Set S) [DecidablePred (· ∈ A)] :
    ∀ {m n : ℕ}, m ≤ n → ∀ ω : ℕ → S, truncHit A m ω ≤ truncHit A n ω := by
  intro m
  induction m with
  | zero =>
    intro n _ ω
    simp [truncHit]
  | succ m ih =>
    intro n hmn ω
    cases n with
    | zero => omega
    | succ n =>
      simp only [truncHit]
      split_ifs
      · exact le_rfl
      · exact Nat.add_le_add_left (ih (by omega) (shift S ω)) 1

private theorem lt_truncHit_iff (A : Set S) [DecidablePred (· ∈ A)] :
    ∀ (n k : ℕ) (ω : ℕ → S),
      k < truncHit A n ω ↔ k < n ∧ ∀ j ≤ k, ω j ∉ A := by
  intro n
  induction n with
  | zero =>
    intro k ω
    simp [truncHit]
  | succ n ih =>
    intro k ω
    simp only [truncHit]
    by_cases h0 : ω 0 ∈ A
    · simp only [h0, ↓reduceIte, Nat.not_lt_zero, false_iff, not_and]
      intro _ hall
      exact hall 0 (Nat.zero_le k) h0
    · simp only [h0, ↓reduceIte]
      cases k with
      | zero =>
        constructor
        · intro _
          refine ⟨Nat.zero_lt_succ n, fun j hj => ?_⟩
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          exact h0
        · intro _
          omega
      | succ k =>
        rw [Nat.add_comm 1, Nat.succ_lt_succ_iff, ih k (shift S ω)]
        constructor
        · rintro ⟨hkn, hall⟩
          refine ⟨Nat.succ_lt_succ hkn, fun j hj => ?_⟩
          cases j with
          | zero => exact h0
          | succ j => exact hall j (Nat.le_of_succ_le_succ hj)
        · rintro ⟨hkn, hall⟩
          refine ⟨Nat.lt_of_succ_lt_succ hkn, fun j hj => ?_⟩
          exact hall (j + 1) (Nat.succ_le_succ hj)

private theorem iSup_truncHit_eq_hittingAfter (A : Set S) [DecidablePred (· ∈ A)] (ω : ℕ → S) :
    (⨆ n : ℕ, (truncHit A n ω : ℝ≥0∞)) =
      ENat.toENNReal (hittingAfter (fun k ω => ω k) A 0 ω) := by
  by_cases hex : ∃ j : ℕ, ω j ∈ A
  · classical
    let m : ℕ := Nat.find hex
    have hm_mem : ω m ∈ A := Nat.find_spec hex
    have hm_min : ∀ j < m, ω j ∉ A := fun j hj => Nat.find_min hex hj
    have hhit : hittingAfter (fun k ω => ω k) A 0 ω = (m : WithTop ℕ) := by
      refine le_antisymm (hittingAfter_le_of_mem (Nat.zero_le m) hm_mem) ?_
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨j, ⟨_, hjm⟩, hjA⟩ := hittingAfter_lt_iff.1 (Nat.cast_withTop m ▸ hlt)
      exact hm_min j hjm hjA
    rw [hhit]
    have hcoe : ENat.toENNReal (m : WithTop ℕ) = (m : ℝ≥0∞) := rfl
    rw [hcoe]
    have hle_m : ∀ n, truncHit A n ω ≤ m := by
      intro n
      by_contra hgt
      rw [not_le] at hgt
      have := ((lt_truncHit_iff A n m ω).1 hgt).2 m le_rfl
      exact this hm_mem
    have heq_m : truncHit A m ω = m := by
      refine le_antisymm (hle_m m) ?_
      cases hm : m with
      | zero => exact Nat.zero_le _
      | succ m' =>
        have hlt : m' < truncHit A (m' + 1) ω :=
          (lt_truncHit_iff A (m' + 1) m' ω).2 ⟨Nat.lt_succ_self m', fun j hj =>
            hm_min j (by omega)⟩
        omega
    refine le_antisymm (iSup_le fun n => Nat.cast_le.2 (hle_m n)) ?_
    refine le_iSup_of_le m ?_
    rw [heq_m]
  · push Not at hex
    have hhit : hittingAfter (fun k ω => ω k) A 0 ω = ⊤ := by
      rw [hittingAfter_def]
      exact ite_eq_right (by simpa using hex)
    rw [hhit]
    have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := rfl
    rw [htop]
    have htrunc : ∀ n, truncHit A n ω = n := by
      intro n
      refine le_antisymm (truncHit_le A n ω) ?_
      cases n with
      | zero => exact Nat.zero_le _
      | succ n' =>
        have hlt : n' < truncHit A (n' + 1) ω :=
          (lt_truncHit_iff A (n' + 1) n' ω).2 ⟨Nat.lt_succ_self n', fun j _ => hex j⟩
        omega
    simp_rw [htrunc]
    exact ENNReal.iSup_natCast

private theorem truncHit_le_add_shift_iterate (A : Set S) [DecidablePred (· ∈ A)] :
    ∀ (K N : ℕ) (ω : ℕ → S),
      truncHit A N ω ≤
        K + if (∀ j : Fin (K + 1), ω j.1 ∉ A) then truncHit A N ((shift S)^[K] ω) else 0 := by
  intro K
  induction K with
  | zero =>
    intro N ω
    simp only [zero_add, Function.iterate_zero, id_eq]
    by_cases h0 : ω 0 ∈ A
    · have hnot : ¬(∀ j : Fin 1, ω j.1 ∉ A) := fun h => h ⟨0, Nat.zero_lt_one⟩ h0
      rw [ite_eq_right hnot]
      cases N with
      | zero => simp [truncHit]
      | succ N => simp [truncHit, h0]
    · have hall : ∀ j : Fin 1, ω j.1 ∉ A := fun j => by
        have hj : j.1 = 0 := by omega
        rw [hj]; exact h0
      rw [ite_eq_left hall]
  | succ K ih =>
    intro N ω
    by_cases h0 : ω 0 ∈ A
    · have hzero : truncHit A N ω = 0 := by
        cases N with
        | zero => rfl
        | succ N => simp [truncHit, h0]
      rw [hzero]
      exact Nat.zero_le _
    · have hstep : truncHit A N ω ≤ 1 + truncHit A N (shift S ω) := by
        cases N with
        | zero => simp [truncHit]
        | succ N =>
          simp only [truncHit, h0, ↓reduceIte]
          exact Nat.add_le_add_left (truncHit_mono A (Nat.le_succ N) (shift S ω)) 1
      have hih := ih N (shift S ω)
      have hshift_eq : (shift S)^[K] (shift S ω) = (shift S)^[K + 1] ω := by
        rw [Function.iterate_succ_apply]
      rw [hshift_eq] at hih
      have hcond :
          (∀ j : Fin (K + 1), (shift S ω) j.1 ∉ A) ↔
          (∀ j : Fin (K + 1 + 1), ω j.1 ∉ A) := by
        constructor
        · intro h j
          cases hj : j.1 with
          | zero => exact h0
          | succ m =>
            have hm : m < K + 1 := by omega
            simpa [shift_apply, Nat.add_comm] using h ⟨m, hm⟩
        · intro h j
          simpa [shift_apply, Nat.add_comm] using h ⟨j.1 + 1, by omega⟩
      have hite :
          (if ∀ j : Fin (K + 1), (shift S ω) j.1 ∉ A then truncHit A N ((shift S)^[K + 1] ω)
            else 0) =
          (if ∀ j : Fin (K + 1 + 1), ω j.1 ∉ A then truncHit A N ((shift S)^[K + 1] ω) else 0) :=
        if_congr hcond rfl rfl
      rw [hite] at hih
      omega

end TruncatedHitting

section ShiftHelpers

variable {S : Type*} [MeasurableSpace S]

/-- One-step Markov expectation identity for `lintegral` along `shift S`. -/
theorem lintegral_shift_one (κ : Kernel S S) [IsMarkovKernel κ] (x : S)
    {f : (ℕ → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (shift S ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, (∫⁻ ω, f ω ∂markovChainLaw (Measure.dirac y) κ) ∂(κ x) := by
  have hmap : ∫⁻ ω, f ((shift S)^[1] ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ ω, f ω ∂((markovChainLaw (Measure.dirac x) κ).map (shift S)^[1]) :=
    (lintegral_map hf (measurable_shift_iterate 1)).symm
  change ∫⁻ ω, f ((shift S)^[1] ω) ∂markovChainLaw (Measure.dirac x) κ = _
  rw [hmap, Measure.markovChainLaw_map_shift_iterate, pow_one,
    Measure.dirac_bind κ.measurable, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.aemeasurable hf.aemeasurable]
  congr 1
  funext y
  rw [Kernel.markovChainKernel_apply]

/-- Iterated `n`-step Markov expectation identity for `lintegral` along `(shift S)^[n]`. -/
theorem lintegral_shift_iterate (κ : Kernel S S) [IsMarkovKernel κ] (x : S) (n : ℕ)
    {f : (ℕ → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ((shift S)^[n] ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, (∫⁻ ω, f ω ∂markovChainLaw (Measure.dirac y) κ) ∂((κ ^ n) x) := by
  have hmap : ∫⁻ ω, f ((shift S)^[n] ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ ω, f ω ∂((markovChainLaw (Measure.dirac x) κ).map (shift S)^[n]) :=
    (lintegral_map hf (measurable_shift_iterate n)).symm
  rw [hmap, Measure.markovChainLaw_map_shift_iterate,
    Measure.dirac_bind (κ ^ n).measurable, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.aemeasurable hf.aemeasurable]
  congr 1
  funext y
  rw [Kernel.markovChainKernel_apply]

/-- One-step decomposition of kernel powers: `(κ ^ (n + 1)) x = κ ∘ₘ ((κ ^ n) x)`. -/
private theorem pow_succ_apply_eq_bind (κ : Kernel S S) (n : ℕ) (x : S) :
    (κ ^ (n + 1)) x = κ ∘ₘ ((κ ^ n) x) := by
  ext s hs
  rw [Kernel.pow_succ_apply_eq_lintegral κ n x hs, Measure.bind_apply hs κ.aemeasurable]

/-- Every nonempty finite set `F` has a maximal element under the reachability preorder
`κ.Reaches`. -/
theorem exists_maximal_reaches (κ : Kernel S S)
    (F : Finset S) (hFne : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, κ.Reaches x y → κ.Reaches y x := by
  classical
  let R : S → Finset S := fun x => F.filter (fun y => κ.Reaches x y)
  obtain ⟨x, hxF, hxmin⟩ := Finset.exists_min_image F (fun z => (R z).card) hFne
  refine ⟨x, hxF, fun y hyF hxy => ?_⟩
  have hsub : R y ⊆ R x := by
    intro z hz
    have hzF : z ∈ F := (Finset.mem_filter.1 hz).1
    have hyz : κ.Reaches y z := (Finset.mem_filter.1 hz).2
    exact Finset.mem_filter.2 ⟨hzF, hxy.trans hyz⟩
  have heq : R y = R x := Finset.eq_of_subset_of_card_le hsub (hxmin y hyF)
  have hxR : x ∈ R x := Finset.mem_filter.2 ⟨hxF, Kernel.Reaches.refl x⟩
  rw [← heq] at hxR
  exact (Finset.mem_filter.1 hxR).2

/-- On a countable measurable space, `{z | κ.Reaches x z}` is `κ`-closed. -/
theorem isClosedSet_reaches [Countable S] (κ : Kernel S S) (x : S) :
    κ.IsClosedSet {z : S | κ.Reaches x z} := by
  rw [Kernel.isClosedSet_def]
  intro y hy
  have hcompl : {z : S | κ.Reaches x z}ᶜ = ⋃ z ∈ ({z : S | κ.Reaches x z}ᶜ : Set S), {z} := by
    ext z; simp
  rw [hcompl, measure_biUnion_null_iff (Set.to_countable _)]
  intro z hz
  by_contra hne
  have hpos : 0 < κ y {z} := pos_iff_ne_zero.2 hne
  have hyz : κ.Reaches y z := (Kernel.reaches_def y z).2 ⟨1, by simpa [pow_one] using hpos⟩
  exact hz (hy.trans hyz)

end ShiftHelpers

section MarkovHelpers

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

private theorem measurable_discrete {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ => .of_discrete

private theorem measurable_truncHit (A : Set S) [DecidablePred (· ∈ A)] (n : ℕ) :
    Measurable (truncHit A n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.ite ?_ measurable_const ?_
    · exact (MeasurableSet.of_discrete (s := A)).preimage (measurable_pi_apply 0)
    · exact measurable_const.add (ih.comp (measurable_shift_iterate 1))

private theorem measurable_truncStop (A : Set S) [DecidablePred (· ∈ A)] (n : ℕ) :
    Measurable (truncStop A n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    refine Measurable.ite ?_ (measurable_pi_apply 0) (ih.comp (measurable_shift_iterate 1))
    exact (MeasurableSet.of_discrete (s := A)).preimage (measurable_pi_apply 0)

/-- One-step expectation of `truncHit A (n + 1)` from `x ∉ A`. -/
private theorem lintegral_truncHit_succ_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] {x : S} (hx : x ∉ A) (n : ℕ) :
    ∫⁻ ω, (truncHit A (n + 1) ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac x) κ =
      1 + ∫⁻ y, (∫⁻ ω, (truncHit A n ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac y) κ) ∂(κ x) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      (truncHit A (n + 1) ω : ℝ≥0∞) = 1 + (truncHit A n (shift S ω) : ℝ≥0∞) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
    simp [truncHit, hω, hx]
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one]
  congr 1
  exact lintegral_shift_one κ x (measurable_from_top.comp (measurable_truncHit A n))

/-- One-step expectation of `V (truncStop A (n + 1))` from `x ∉ A`. -/
private theorem lintegral_truncStop_succ_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] (V : S → ℝ≥0∞) {x : S} (hx : x ∉ A) (n : ℕ) :
    ∫⁻ ω, V (truncStop A (n + 1) ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, (∫⁻ ω, V (truncStop A n ω) ∂markovChainLaw (Measure.dirac y) κ) ∂(κ x) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      V (truncStop A (n + 1) ω) = V (truncStop A n (shift S ω)) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
    simp [truncStop, hω, hx]
  rw [lintegral_congr_ae hae]
  exact lintegral_shift_one κ x ((measurable_discrete V).comp (measurable_truncStop A n))

/-- **Foster's Hitting-Time Bound (Theorem A)**: If `V : S → ℝ≥0∞` satisfies the negative drift
condition `∫⁻ y, V y ∂(κ x) + δ ≤ V x` for all `x ∈ S' \ F` inside a `κ`-closed set `S'`, then
`δ * E_x[τ_F] ≤ V x` for every `x ∈ S'`. -/
theorem foster_hittingTime_finset_le (κ : Kernel S S) [IsMarkovKernel κ]
    (V : S → ℝ≥0∞) (F : Finset S) (S' : Set S) (hclosed : κ.IsClosedSet S')
    (δ : ℝ≥0∞) (hdrift : ∀ x ∈ S', x ∉ (F : Set S) → ∫⁻ y, V y ∂(κ x) + δ ≤ V x)
    {x : S} (hx : x ∈ S') :
    δ * ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) (F : Set S) 0 ω)
      ∂markovChainLaw (Measure.dirac x) κ ≤ V x := by
  classical
  have hmain : ∀ (n : ℕ) (z : S), z ∈ S' →
      (∫⁻ ω, V (truncStop (F : Set S) n ω) ∂markovChainLaw (Measure.dirac z) κ) +
      δ * (∫⁻ ω, (truncHit (F : Set S) n ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac z) κ) ≤ V z := by
    intro n
    induction n with
    | zero =>
      intro z _
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
          V (truncStop (F : Set S) 0 ω) = V z := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω
        simp [truncStop, hω]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
      simp [truncHit]
    | succ n ih =>
      intro z hz
      by_cases hzF : z ∈ (F : Set S)
      · have haeS : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
            V (truncStop (F : Set S) (n + 1) ω) = V z := by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω
          simp [truncStop, hω, hzF]
        have haeT : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
            (truncHit (F : Set S) (n + 1) ω : ℝ≥0∞) = 0 := by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω
          simp [truncHit, hω, hzF]
        rw [lintegral_congr_ae haeS, lintegral_congr_ae haeT, lintegral_const, measure_univ,
          mul_one, lintegral_zero, mul_zero, add_zero]
      · rw [lintegral_truncStop_succ_of_notMem κ (F : Set S) V hzF n,
          lintegral_truncHit_succ_of_notMem κ (F : Set S) hzF n, mul_add, mul_one]
        have hmul_int :
            δ * ∫⁻ y, (∫⁻ ω, (truncHit (F : Set S) n ω : ℝ≥0∞)
              ∂markovChainLaw (Measure.dirac y) κ) ∂(κ z) =
            ∫⁻ y, δ * (∫⁻ ω, (truncHit (F : Set S) n ω : ℝ≥0∞)
              ∂markovChainLaw (Measure.dirac y) κ) ∂(κ z) :=
          (lintegral_const_mul δ (measurable_discrete _)).symm
        rw [hmul_int, add_comm δ, ← add_assoc, ← lintegral_add_left (measurable_discrete _)]
        have hae_closed : ∀ᵐ y ∂(κ z), y ∈ S' :=
          ae_iff.2 ((Kernel.isClosedSet_def _ _).1 hclosed z hz)
        have hstep :
            ∫⁻ y, ((∫⁻ ω, V (truncStop (F : Set S) n ω) ∂markovChainLaw (Measure.dirac y) κ) +
              δ * ∫⁻ ω, (truncHit (F : Set S) n ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac y) κ)
              ∂(κ z) ≤ ∫⁻ y, V y ∂(κ z) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_closed] with y hy
          exact ih y hy
        exact (add_le_add hstep le_rfl).trans (hdrift z hz hzF)
  have hmono : Monotone fun n : ℕ => fun ω : ℕ → S => (truncHit (F : Set S) n ω : ℝ≥0∞) := by
    intro m n hmn ω
    exact Nat.cast_le.2 (truncHit_mono (F : Set S) hmn ω)
  have hsup :
      ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) (F : Set S) 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ =
      ⨆ n : ℕ, ∫⁻ ω, (truncHit (F : Set S) n ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac x) κ := by
    have hfun : (fun ω : ℕ → S =>
        ENat.toENNReal (hittingAfter (fun k ω => ω k) (F : Set S) 0 ω)) =
        fun ω => ⨆ n : ℕ, (truncHit (F : Set S) n ω : ℝ≥0∞) := by
      funext ω; exact (iSup_truncHit_eq_hittingAfter (F : Set S) ω).symm
    rw [hfun]
    exact lintegral_iSup (fun n => measurable_from_top.comp (measurable_truncHit _ n)) hmono
  rw [hsup, ENNReal.mul_iSup]
  refine iSup_le fun n => le_trans le_add_self (hmain n x hx)

/-- If `S'` is `κ`-closed, then for every `x ∈ S'` and every `k : ℕ`, `(κ ^ k) x S'ᶜ = 0`. -/
private theorem pow_apply_compl_eq_zero_of_isClosedSet (κ : Kernel S S)
    {S' : Set S} (hclosed : κ.IsClosedSet S') :
    ∀ (k : ℕ) (x : S), x ∈ S' → (κ ^ k) x S'ᶜ = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ .of_discrete]
    simp [hx]
  | succ k ih =>
    intro x hx
    rw [pow_succ_apply_eq_bind, Measure.bind_apply .of_discrete κ.aemeasurable]
    have hae : ∀ᵐ y ∂((κ ^ k) x), κ y S'ᶜ = 0 := by
      filter_upwards [ae_iff.2 (ih x hx)] with y hy
      exact (Kernel.isClosedSet_def _ _).1 hclosed y hy
    rw [lintegral_congr_ae hae, lintegral_zero]

/-- Iterated `K`-step upper bound on `V` when `∫⁻ y, V y ∂(κ x) ≤ V x + M` on a closed set `S'`. -/
private theorem lintegral_pow_le_of_step_le (κ : Kernel S S) [IsMarkovKernel κ]
    (V : S → ℝ≥0∞) (S' : Set S) (hclosed : κ.IsClosedSet S') (M : ℝ≥0∞)
    (hstep : ∀ x ∈ S', ∫⁻ y, V y ∂(κ x) ≤ V x + M) :
    ∀ (K : ℕ) (x : S), x ∈ S' → ∫⁻ y, V y ∂((κ ^ K) x) ≤ V x + K * M := by
  intro K
  induction K with
  | zero =>
    intro x _
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, lintegral_dirac' _ (measurable_discrete V)]
    simp
  | succ K ih =>
    intro x hx
    rw [pow_succ_apply_eq_bind,
      Measure.lintegral_bind κ.aemeasurable (measurable_discrete V).aemeasurable]
    have hae : ∀ᵐ y ∂((κ ^ K) x), y ∈ S' :=
      ae_iff.2 (pow_apply_compl_eq_zero_of_isClosedSet κ hclosed K x hx)
    have h1 : ∫⁻ y, (∫⁻ z, V z ∂(κ y)) ∂((κ ^ K) x) ≤ ∫⁻ y, (V y + M) ∂((κ ^ K) x) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with y hy
      exact hstep y hy
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
    calc
      ∫⁻ y, (∫⁻ z, V z ∂(κ y)) ∂((κ ^ K) x)
          ≤ (∫⁻ y, V y ∂((κ ^ K) x)) + M := h1
      _ ≤ (V x + K * M) + M := add_le_add (ih x hx) le_rfl
      _ = V x + ((K + 1 : ℕ) : ℝ≥0∞) * M := by
            push_cast
            rw [add_mul, one_mul, add_assoc]

/-- Helper: one-step geometric-trial inequality for truncated hitting times from `y ∈ F'`. -/
private theorem foster_geometric_step (κ : Kernel S S) [IsMarkovKernel κ]
    (V : S → ℝ≥0∞) (S' : Set S) (hclosed : κ.IsClosedSet S')
    (x₀ : S) [DecidablePred (· ∈ ({x₀} : Set S))]
    (δ M Vmax qmax : ℝ≥0∞) (K N : ℕ) (SN : ℝ≥0∞)
    (hstep_all : ∀ x ∈ S', ∫⁻ y, V y ∂(κ x) ≤ V x + M)
    (hH_bound : ∀ z ∈ S',
      ∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac z) κ ≤ V z / δ + SN)
    {y : S} (hyS : y ∈ S') (hVy : V y ≤ Vmax)
    (havoid_le : markovChainLaw (Measure.dirac y) κ
      ((fun (ω : ℕ → S) (j : Fin (K + 1)) => ω j.1) ⁻¹' {w | ∀ j : Fin (K + 1), w j ≠ x₀}) ≤
      qmax) :
    ∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac y) κ ≤
      ((K : ℝ≥0∞) + (Vmax + (K : ℝ≥0∞) * M) / δ) + qmax * SN := by
  classical
  let avoidA : Set (Fin (K + 1) → S) := {w | ∀ j : Fin (K + 1), w j ≠ x₀}
  have havoid_meas : MeasurableSet avoidA := by
    have heq : avoidA = ⋂ j : Fin (K + 1), (fun w : Fin (K + 1) → S => w j) ⁻¹' {x₀}ᶜ := by
      ext w; simp [avoidA]
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.of_discrete.preimage (measurable_pi_apply j)
  let ev : Set (ℕ → S) := (fun (ω : ℕ → S) (j : Fin (K + 1)) => ω j.1) ⁻¹' avoidA
  have hev_meas : MeasurableSet ev := havoid_meas.preimage (by fun_prop)
  have hpt : ∀ ω : ℕ → S, (truncHit {x₀} N ω : ℝ≥0∞) ≤
      (K : ℝ≥0∞) + ev.indicator (fun ω => (truncHit {x₀} N ((shift S)^[K] ω) : ℝ≥0∞)) ω := by
    intro ω
    have hnat := truncHit_le_add_shift_iterate {x₀} K N ω
    have hcast : (truncHit {x₀} N ω : ℝ≥0∞) ≤
        (K : ℝ≥0∞) +
        ((if ∀ j : Fin (K + 1), ω j.1 ∉ ({x₀} : Set S) then
            truncHit {x₀} N ((shift S)^[K] ω) else 0 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hnat
    refine hcast.trans (le_of_eq ?_)
    congr 1
    by_cases hω : ω ∈ ev
    · have hall : ∀ j : Fin (K + 1), ω j.1 ∉ ({x₀} : Set S) := hω
      rw [Set.indicator_of_mem hω, ite_eq_left hall]
    · have hall : ¬(∀ j : Fin (K + 1), ω j.1 ∉ ({x₀} : Set S)) := hω
      rw [Set.indicator_of_notMem hω, ite_eq_right hall]
      simp
  have hH_le : ∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac y) κ ≤
      (K : ℝ≥0∞) + ∫⁻ ω in ev, (truncHit {x₀} N ((shift S)^[K] ω) : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac y) κ := by
    calc
      ∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac y) κ
          ≤ ∫⁻ ω, ((K : ℝ≥0∞) +
              ev.indicator (fun ω => (truncHit {x₀} N ((shift S)^[K] ω) : ℝ≥0∞)) ω)
              ∂markovChainLaw (Measure.dirac y) κ := lintegral_mono hpt
      _ = (K : ℝ≥0∞) + ∫⁻ ω in ev, (truncHit {x₀} N ((shift S)^[K] ω) : ℝ≥0∞)
            ∂markovChainLaw (Measure.dirac y) κ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator hev_meas]
  let μK : Measure S := ((markovChainLaw (Measure.dirac y) κ).restrict ev).map fun ω => ω K
  have hmarkov :
      ∫⁻ ω in ev, (truncHit {x₀} N ((shift S)^[K] ω) : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac y) κ =
      ∫⁻ z, (∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac z) κ) ∂μK := by
    have hf : Measurable (fun ω : ℕ → S => (truncHit {x₀} N ω : ℝ≥0∞)) :=
      measurable_from_top.comp (measurable_truncHit {x₀} N)
    rw [← lintegral_map hf (measurable_shift_iterate K),
      Measure.markovChainLaw_restrict_map_shift_iterate _ _ K havoid_meas,
      Measure.markovChainLaw_eq_comp,
      Measure.lintegral_bind κ.markovChainKernel.aemeasurable hf.aemeasurable]
    congr 1
    funext z
    rw [Kernel.markovChainKernel_apply]
  have hμK_le : μK ≤ (κ ^ K) y := by
    calc
      μK ≤ (markovChainLaw (Measure.dirac y) κ).map (fun ω => ω K) :=
        Measure.map_mono Measure.restrict_le_self (measurable_pi_apply K)
      _ = (κ ^ K) y := by
        rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ K).measurable]
  have hμK_S' : ∀ᵐ z ∂μK, z ∈ S' := by
    rw [ae_iff]
    exact le_antisymm ((hμK_le S'ᶜ).trans
      (le_of_eq (pow_apply_compl_eq_zero_of_isClosedSet κ hclosed K y hyS))) (bot_le)
  have hμK_univ : μK Set.univ ≤ qmax := by
    rw [Measure.map_apply (measurable_pi_apply K) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact havoid_le
  have hbound_int :
      ∫⁻ z, (∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac z) κ) ∂μK ≤
        (Vmax + (K : ℝ≥0∞) * M) / δ + qmax * SN := by
    calc
      ∫⁻ z, (∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac z) κ) ∂μK
          ≤ ∫⁻ z, (V z / δ + SN) ∂μK := by
            refine lintegral_mono_ae ?_
            filter_upwards [hμK_S'] with z hz
            exact hH_bound z hz
      _ = (∫⁻ z, V z / δ ∂μK) + SN * μK Set.univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ (∫⁻ z, V z / δ ∂((κ ^ K) y)) + qmax * SN := by
            refine add_le_add (lintegral_mono' hμK_le le_rfl) ?_
            rw [mul_comm]
            exact mul_le_mul_left hμK_univ SN
      _ = (∫⁻ z, V z ∂((κ ^ K) y)) / δ + qmax * SN := by
            congr 1
            simp_rw [ENNReal.div_eq_inv_mul]
            exact lintegral_const_mul δ⁻¹ (measurable_discrete V)
      _ ≤ (V y + (K : ℝ≥0∞) * M) / δ + qmax * SN := by
            refine add_le_add (ENNReal.div_le_div_right (lintegral_pow_le_of_step_le κ V S'
              hclosed M hstep_all K y hyS) δ) le_rfl
      _ ≤ (Vmax + (K : ℝ≥0∞) * M) / δ + qmax * SN := by
            refine add_le_add (ENNReal.div_le_div_right (add_le_add hVy le_rfl) δ) le_rfl
  calc
    ∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac y) κ
        ≤ (K : ℝ≥0∞) + ∫⁻ z, (∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞)
            ∂markovChainLaw (Measure.dirac z) κ) ∂μK := by rw [← hmarkov]; exact hH_le
    _ ≤ (K : ℝ≥0∞) + ((Vmax + (K : ℝ≥0∞) * M) / δ + qmax * SN) :=
          add_le_add le_rfl hbound_int
    _ = ((K : ℝ≥0∞) + (Vmax + (K : ℝ≥0∞) * M) / δ) + qmax * SN := by rw [add_assoc]

private theorem solve_linear_ennreal_le {b q x : ℝ≥0∞} (hq : q < 1) (hx : x ≠ ∞)
    (h : x ≤ b + q * x) : x ≤ b / (1 - q) := by
  have hp_pos : 0 < 1 - q := tsub_pos_of_lt hq
  have hp_ne_top : 1 - q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hmul : (1 - q) * x + q * x = x := by
    rw [← add_mul, tsub_add_cancel_of_le hq.le, one_mul]
  have hpx : (1 - q) * x ≤ b := by
    have h1 : (1 - q) * x + q * x ≤ b + q * x := by rw [hmul]; exact h
    have hqfin : q * x ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_lt (hq.trans ENNReal.one_lt_top)) hx
    exact (ENNReal.add_le_add_iff_right hqfin).1 h1
  exact (ENNReal.le_div_iff_mul_le (Or.inl hp_pos.ne') (Or.inl hp_ne_top)).2
    (by rw [mul_comm]; exact hpx)

/-- **Foster's Positive Recurrence and Hitting-Time Theorem (Theorem B)**:
Inside a `κ`-closed set `S'`, if `V : S → ℝ≥0∞` is finite-valued on `S'`, has drift `≤ -δ`
(`0 < δ < ∞`) outside a finite set `F`, has finite 1-step jump `≤ M` on `F ∩ S'`, and every
`y ∈ F ∩ S'` reaches `x₀ ∈ F ∩ S'`, then:
1. There exists a finite constant `B < ∞` such that `E_x[τ_{x₀}] ≤ V(x) / δ + B` for all `x ∈ S'`;
2. `x₀` is positive recurrent (`κ.IsPositiveRecurrent x₀`). -/
theorem foster_hittingTime_singleton_lt_top (κ : Kernel S S) [IsMarkovKernel κ]
    (V : S → ℝ≥0∞) (hVfin : ∀ x : S, V x ≠ ∞)
    (F : Finset S) (S' : Set S) (hclosed : κ.IsClosedSet S')
    {x₀ : S} (hx₀F : x₀ ∈ F) (hx₀S : x₀ ∈ S')
    (δ M : ℝ≥0∞) (hδpos : 0 < δ) (hδfin : δ ≠ ∞) (hMfin : M ≠ ∞)
    (hdrift : ∀ x ∈ S', x ∉ (F : Set S) → ∫⁻ y, V y ∂(κ x) + δ ≤ V x)
    (hstepF : ∀ x ∈ F, x ∈ S' → ∫⁻ y, V y ∂(κ x) ≤ V x + M)
    (hreach : ∀ y ∈ F, y ∈ S' → κ.Reaches y x₀) :
    (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ x ∈ S',
      ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ ≤ V x / δ + B) ∧
    κ.IsPositiveRecurrent x₀ := by
  classical
  have hstep_all : ∀ x ∈ S', ∫⁻ y, V y ∂(κ x) ≤ V x + M := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact hstepF x hxF hx
    · exact le_trans le_self_add ((hdrift x hx hxF).trans le_self_add)
  let F' : Finset S := F.filter (fun y => y ∈ S')
  have hx₀F' : x₀ ∈ F' := Finset.mem_filter.2 ⟨hx₀F, hx₀S⟩
  have hk_ex : ∀ y : F', ∃ k : ℕ, 0 < (κ ^ k) y.1 {x₀} := by
    intro y
    exact (Kernel.reaches_def y.1 x₀).1
      (hreach y.1 (Finset.mem_filter.1 y.2).1 (Finset.mem_filter.1 y.2).2)
  choose k_of hk_pos using hk_ex
  obtain ⟨K, hK_ge⟩ : ∃ K : ℕ, ∀ y : F', k_of y ≤ K :=
    ⟨F'.attach.sup k_of, fun y => Finset.le_sup (f := k_of) (Finset.mem_attach F' y)⟩
  let avoidA : Set (Fin (K + 1) → S) := {w | ∀ j : Fin (K + 1), w j ≠ x₀}
  have havoid_lt_one : ∀ y : F',
      markovChainLaw (Measure.dirac y.1) κ
        ((fun (ω : ℕ → S) (j : Fin (K + 1)) => ω j.1) ⁻¹' avoidA) < 1 := by
    intro y
    let ky := k_of y
    have hky_le : ky ≤ K := hK_ge y
    let hitEvent : Set (ℕ → S) := {ω | ω ky = x₀}
    have hhit_pos : 0 < markovChainLaw (Measure.dirac y.1) κ hitEvent := by
      have heq : markovChainLaw (Measure.dirac y.1) κ hitEvent = (κ ^ ky) y.1 {x₀} := by
        rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ ky).measurable]
      rw [heq]
      exact hk_pos y
    have hdisj : Disjoint
        ((fun (ω : ℕ → S) (j : Fin (K + 1)) => ω j.1) ⁻¹' avoidA) hitEvent := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h1 ⟨ky, Nat.lt_succ_of_le hky_le⟩ h2
    have hmeas_hit : MeasurableSet hitEvent :=
      (measurableSet_singleton x₀).preimage (measurable_pi_apply ky)
    have hle : markovChainLaw (Measure.dirac y.1) κ
        ((fun (ω : ℕ → S) (j : Fin (K + 1)) => ω j.1) ⁻¹' avoidA) ≤
        markovChainLaw (Measure.dirac y.1) κ hitEventᶜ :=
      measure_mono hdisj.subset_compl_right
    rw [prob_compl_eq_one_sub hmeas_hit] at hle
    exact lt_of_le_of_lt hle (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hhit_pos.ne')
  let gAvoid : S → ℝ≥0∞ := fun y =>
    markovChainLaw (Measure.dirac y) κ
      ((fun (ω : ℕ → S) (j : Fin (K + 1)) => ω j.1) ⁻¹' avoidA)
  obtain ⟨qmax, hqmax_lt_one, hqmax_ge⟩ : ∃ qmax : ℝ≥0∞, qmax < 1 ∧ ∀ y ∈ F', gAvoid y ≤ qmax := by
    refine ⟨F'.sup gAvoid, ?_, fun y hy => Finset.le_sup (f := gAvoid) hy⟩
    exact (Finset.sup_lt_iff zero_lt_one).2 fun y hy => havoid_lt_one ⟨y, hy⟩
  obtain ⟨Vmax, hVmax_fin, hVmax_ge⟩ : ∃ Vmax : ℝ≥0∞, Vmax ≠ ∞ ∧ ∀ y ∈ F', V y ≤ Vmax := by
    refine ⟨F'.sup V, ?_, fun y hy => Finset.le_sup (f := V) hy⟩
    rw [← lt_top_iff_ne_top, Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro y _
    exact lt_top_iff_ne_top.2 (hVfin y)
  let H : ℕ → S → ℝ≥0∞ := fun N x =>
    ∫⁻ ω, (truncHit {x₀} N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac x) κ
  let T : ℕ → S → ℝ≥0∞ := fun N x =>
    ∫⁻ ω, (truncHit (F : Set S) N ω : ℝ≥0∞) ∂markovChainLaw (Measure.dirac x) κ
  have hT_le_foster : ∀ N x, x ∈ S' → T N x ≤ V x / δ := by
    intro N x hx
    have hfost := foster_hittingTime_finset_le κ V F S' hclosed δ hdrift hx
    have hTN : T N x ≤ ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) (F : Set S) 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ := by
      refine lintegral_mono fun ω => ?_
      rw [← iSup_truncHit_eq_hittingAfter]
      exact le_iSup (fun n : ℕ => (truncHit (F : Set S) n ω : ℝ≥0∞)) N
    have hmul : δ * T N x ≤ V x := (mul_le_mul_right hTN δ).trans hfost
    exact (ENNReal.le_div_iff_mul_le (Or.inl hδpos.ne') (Or.inl hδfin)).2
      (by rw [mul_comm]; exact hmul)
  let SN : ℕ → ℝ≥0∞ := fun N => F'.sup (H N)
  have hH_le_T_add_SN : ∀ (N m : ℕ), m ≤ N → ∀ x ∈ S', H m x ≤ T m x + SN N := by
    intro N m
    induction m with
    | zero =>
      intro _ x _
      simp [H, T, truncHit]
    | succ m ih =>
      intro hmN x hx
      by_cases hxF : x ∈ F
      · have hxF' : x ∈ F' := Finset.mem_filter.2 ⟨hxF, hx⟩
        have hmonoH : H (m + 1) x ≤ H N x :=
          lintegral_mono fun ω => Nat.cast_le.2 (truncHit_mono {x₀} hmN ω)
        exact hmonoH.trans ((Finset.le_sup (f := H N) hxF').trans le_add_self)
      · have hx_ne : x ∉ ({x₀} : Set S) := fun h => hxF (h ▸ hx₀F)
        have hxF' : x ∉ (F : Set S) := hxF
        dsimp only [H, T]
        rw [lintegral_truncHit_succ_of_notMem κ {x₀} hx_ne m,
          lintegral_truncHit_succ_of_notMem κ (F : Set S) hxF' m, add_assoc]
        refine add_le_add le_rfl ?_
        have hae : ∀ᵐ y ∂(κ x), y ∈ S' :=
          ae_iff.2 ((Kernel.isClosedSet_def _ _).1 hclosed x hx)
        calc
          ∫⁻ y, H m y ∂(κ x) ≤ ∫⁻ y, (T m y + SN N) ∂(κ x) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with y hy
            exact ih (Nat.le_of_succ_le hmN) y hy
          _ = (∫⁻ y, T m y ∂(κ x)) + SN N := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  set B₀ : ℝ≥0∞ := (K : ℝ≥0∞) + (Vmax + (K : ℝ≥0∞) * M) / δ
  have hB₀_fin : B₀ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top K, ENNReal.div_ne_top
      (ENNReal.add_ne_top.2 ⟨hVmax_fin, ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hMfin⟩)
      hδpos.ne'⟩
  have hSN_le : ∀ N : ℕ, SN N ≤ B₀ / (1 - qmax) := by
    intro N
    have hH_le_N : ∀ x, H N x ≤ N := fun x => by
      calc
        H N x ≤ ∫⁻ _ω, (N : ℝ≥0∞) ∂markovChainLaw (Measure.dirac x) κ :=
          lintegral_mono fun ω => Nat.cast_le.2 (truncHit_le {x₀} N ω)
        _ = N := by rw [lintegral_const, measure_univ, mul_one]
    have hSN_fin : SN N ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (Finset.sup_le fun y _ => hH_le_N y)
    refine solve_linear_ennreal_le hqmax_lt_one hSN_fin ?_
    refine Finset.sup_le fun y hyF' => ?_
    exact foster_geometric_step κ V S' hclosed x₀ δ M Vmax qmax K N (SN N) hstep_all
      (fun z hz => (hH_le_T_add_SN N N le_rfl z hz).trans
        (add_le_add (hT_le_foster N z hz) le_rfl))
      (Finset.mem_filter.1 hyF').2 (hVmax_ge y hyF') (hqmax_ge y hyF')
  let B : ℝ≥0∞ := B₀ / (1 - qmax)
  have hB_fin : B ≠ ∞ := ENNReal.div_ne_top hB₀_fin (tsub_pos_of_lt hqmax_lt_one).ne'
  have hhit_bound : ∀ x ∈ S',
      ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ ≤ V x / δ + B := by
    intro x hx
    have hmono : Monotone fun n : ℕ => fun ω : ℕ → S => (truncHit {x₀} n ω : ℝ≥0∞) := by
      intro m n hmn ω; exact Nat.cast_le.2 (truncHit_mono {x₀} hmn ω)
    have hsup :
        ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)
          ∂markovChainLaw (Measure.dirac x) κ = ⨆ N : ℕ, H N x := by
      have hfun : (fun ω : ℕ → S =>
          ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)) =
          fun ω => ⨆ N : ℕ, (truncHit {x₀} N ω : ℝ≥0∞) := by
        funext ω; exact (iSup_truncHit_eq_hittingAfter {x₀} ω).symm
      rw [hfun]
      exact lintegral_iSup (fun n => measurable_from_top.comp (measurable_truncHit _ n)) hmono
    rw [hsup]
    refine iSup_le fun N => ?_
    exact (hH_le_T_add_SN N N le_rfl x hx).trans (add_le_add (hT_le_foster N x hx) (hSN_le N))
  refine ⟨⟨B, hB_fin, hhit_bound⟩, ?_⟩
  rw [Kernel.isPositiveRecurrent_iff, Kernel.meanReturnTime_def]
  have hret_eq : ∀ ω : ℕ → S,
      ENat.toENNReal (hittingAfter (fun n ω => ω n) {x₀} 1 ω) =
        1 + ENat.toENNReal (hittingAfter (fun n ω => ω n) {x₀} 0 (shift S ω)) := by
    intro ω
    have hshift :
        hittingAfter (fun n ω => ω n) {x₀} 1 ω =
          1 + hittingAfter (fun n ω => ω n) {x₀} 0 (shift S ω) := by
      rw [hittingAfter_def, hittingAfter_def]
      dsimp only
      have hex_iff : (∃ j, 1 ≤ j ∧ ω j ∈ ({x₀} : Set S)) ↔
          (∃ j, 0 ≤ j ∧ (shift S ω) j ∈ ({x₀} : Set S)) := by
        constructor
        · rintro ⟨j, hj1, hjmem⟩
          exact ⟨j - 1, Nat.zero_le _, by simpa [shift_apply, Nat.sub_add_cancel hj1] using hjmem⟩
        · rintro ⟨j, _, hjmem⟩
          exact ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j), by simpa [shift_apply] using hjmem⟩
      by_cases hex : ∃ j, 0 ≤ j ∧ (shift S ω) j ∈ ({x₀} : Set S)
      · rw [ite_eq_left (hex_iff.2 hex), ite_eq_left hex]
        set s1 : Set ℕ := {i | 1 ≤ i ∧ ω i ∈ ({x₀} : Set S)}
        set s0 : Set ℕ := {i | 0 ≤ i ∧ (shift S ω) i ∈ ({x₀} : Set S)}
        have hinf : sInf s1 = 1 + sInf s0 := by
          refine le_antisymm ?_ ?_
          · apply Nat.sInf_le
            have hm : sInf s0 ∈ s0 := Nat.sInf_mem hex
            exact ⟨by omega, by simpa [shift_apply, Nat.add_comm] using hm.2⟩
          · have hm : sInf s1 ∈ s1 := Nat.sInf_mem (hex_iff.2 hex)
            have hm1 : 1 ≤ sInf s1 := hm.1
            have h0 : sInf s1 - 1 ∈ s0 :=
              ⟨Nat.zero_le _, by simpa [shift_apply, Nat.sub_add_cancel hm1] using hm.2⟩
            have hle : sInf s0 ≤ sInf s1 - 1 := Nat.sInf_le h0
            omega
        rw [hinf]
        norm_cast
      · rw [ite_eq_right (mt hex_iff.1 hex), ite_eq_right hex]
        simp
    rw [hshift]
    cases hittingAfter (fun n ω => ω n) {x₀} 0 (shift S ω) with
    | top => rfl
    | coe n =>
      change ENat.toENNReal ((1 + n : ℕ) : WithTop ℕ) = 1 + ENat.toENNReal (n : WithTop ℕ)
      have h1 : ENat.toENNReal ((1 + n : ℕ) : WithTop ℕ) = ((1 + n : ℕ) : ℝ≥0∞) := rfl
      have h2 : ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) := rfl
      rw [h1, h2, Nat.cast_add, Nat.cast_one]
  simp_rw [hret_eq]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hf_meas : Measurable (fun ω : ℕ → S =>
      ENat.toENNReal (hittingAfter (fun n ω => ω n) {x₀} 0 ω)) := by
    have hfun : (fun ω : ℕ → S =>
        ENat.toENNReal (hittingAfter (fun n ω => ω n) {x₀} 0 ω)) =
        fun ω => ⨆ n : ℕ, (truncHit {x₀} n ω : ℝ≥0∞) := by
      funext ω; exact (iSup_truncHit_eq_hittingAfter {x₀} ω).symm
    rw [hfun]
    exact Measurable.iSup fun n => measurable_from_top.comp (measurable_truncHit _ n)
  rw [lintegral_shift_one κ x₀ hf_meas]
  have hae : ∀ᵐ y ∂(κ x₀), y ∈ S' :=
    ae_iff.2 ((Kernel.isClosedSet_def _ _).1 hclosed x₀ hx₀S)
  have hint_le :
      ∫⁻ y, (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω => ω n) {x₀} 0 ω)
        ∂markovChainLaw (Measure.dirac y) κ) ∂(κ x₀) ≤ (V x₀ + M) / δ + B := by
    calc
      ∫⁻ y, (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω => ω n) {x₀} 0 ω)
          ∂markovChainLaw (Measure.dirac y) κ) ∂(κ x₀)
          ≤ ∫⁻ y, (V y / δ + B) ∂(κ x₀) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with y hy
            exact hhit_bound y hy
      _ = (∫⁻ y, V y ∂(κ x₀)) / δ + B := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            congr 1
            simp_rw [ENNReal.div_eq_inv_mul]
            exact lintegral_const_mul δ⁻¹ (measurable_discrete V)
      _ ≤ (V x₀ + M) / δ + B :=
            add_le_add (ENNReal.div_le_div_right (hstepF x₀ hx₀F hx₀S) δ) le_rfl
  refine lt_of_le_of_lt (add_le_add le_rfl hint_le) ?_
  rw [lt_top_iff_ne_top]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.2
    ⟨ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hVfin x₀, hMfin⟩) hδpos.ne', hB_fin⟩⟩

/-- **Existence of a Positive Recurrent State in `F` under Foster Drift**:
On a countable discrete state space, if `V : S → ℝ≥0∞` is finite-valued, `F` is nonempty finite,
`∫⁻ y, V y ∂(κ x) + δ ≤ V x` outside `F` (`0 < δ < ∞`), and `∫⁻ y, V y ∂(κ x) ≤ V x + M` on `F`
(`M < ∞`), then there exists a positive recurrent state `x* ∈ F`. -/
theorem exists_isPositiveRecurrent_of_foster [Countable S] (κ : Kernel S S) [IsMarkovKernel κ]
    (V : S → ℝ≥0∞) (hVfin : ∀ x : S, V x ≠ ∞)
    (F : Finset S) (hFne : F.Nonempty)
    (δ M : ℝ≥0∞) (hδpos : 0 < δ) (hδfin : δ ≠ ∞) (hMfin : M ≠ ∞)
    (hdrift : ∀ x : S, x ∉ (F : Set S) → ∫⁻ y, V y ∂(κ x) + δ ≤ V x)
    (hstepF : ∀ x ∈ F, ∫⁻ y, V y ∂(κ x) ≤ V x + M) :
    ∃ x ∈ F, κ.IsPositiveRecurrent x := by
  obtain ⟨x, hxF, hmax⟩ := exists_maximal_reaches κ F hFne
  refine ⟨x, hxF, (foster_hittingTime_singleton_lt_top κ V hVfin F {z | κ.Reaches x z}
    (isClosedSet_reaches κ x) hxF (Kernel.Reaches.refl x) δ M hδpos hδfin hMfin
    (fun z _ hzF => hdrift z hzF) (fun z hzF _ => hstepF z hzF)
    (fun y hyF hxy => hmax y hyF hxy)).2⟩

/-- **Cycle-Occupation Moment Bound**: If `∫⁻ y, V y ∂(κ x) + c * g x ≤ V x + M₀` for all `x : S`,
then for any `x* : S`, `c * ∫⁻ x, g x ∂(κ.cycleOccupation x*) ≤ V x* + M₀ * κ.meanReturnTime x*`.
-/
theorem lintegral_cycleOccupation_le_of_drift (κ : Kernel S S) [IsMarkovKernel κ]
    (V g : S → ℝ≥0∞) (c M₀ : ℝ≥0∞)
    (hdrift : ∀ x : S, ∫⁻ y, V y ∂(κ x) + c * g x ≤ V x + M₀) (x : S) :
    c * ∫⁻ y, g y ∂(κ.cycleOccupation x) ≤ V x + M₀ * κ.meanReturnTime x := by
  let ret : (ℕ → S) → WithTop ℕ := hittingAfter (fun k ω => ω k) {x} 1
  let E : ℕ → Set (ℕ → S) := fun n => {ω | (n : WithTop ℕ) < ret ω}
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) ret :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton x)
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n =>
    Filtration.le _ n _ (hτ.measurableSet_gt n)
  let μ : Measure (ℕ → S) := markovChainLaw (Measure.dirac x) κ
  have hstep_n : ∀ n : ℕ,
      (∫⁻ ω in E (n + 1), V (ω (n + 1)) ∂μ) + c * (∫⁻ ω in E n, g (ω n) ∂μ) ≤
        (∫⁻ ω in E n, V (ω n) ∂μ) + M₀ * μ (E n) := by
    intro n
    have hsub : E (n + 1) ⊆ E n := fun ω hω =>
      lt_trans (WithTop.coe_lt_coe.2 (Nat.lt_succ_self n)) hω
    have hV_le : ∫⁻ ω in E (n + 1), V (ω (n + 1)) ∂μ ≤ ∫⁻ ω in E n, V (ω (n + 1)) ∂μ :=
      lintegral_mono_set hsub
    have hE_filt : MeasurableSet[Filtration.piLE n] (E n) := hτ.measurableSet_gt n
    rw [Filtration.piLE_eq_comap_prefix] at hE_filt
    obtain ⟨A, hA, hEeq⟩ := hE_filt
    have hcond : ∫⁻ ω in E n, V (ω (n + 1)) ∂μ =
        ∫⁻ ω in E n, (∫⁻ y, V y ∂(κ (ω n))) ∂μ := by
      have h1 : (μ.restrict (E n)).map (fun ω => ω (n + 1)) =
          κ ∘ₘ ((μ.restrict (E n)).map fun ω => ω n) := by
        have hshift := Measure.markovChainLaw_restrict_map_shift_iterate
          (Measure.dirac x) κ n hA
        rw [hEeq] at hshift
        have hev : (fun ω : ℕ → S => ω (n + 1)) = (fun w : ℕ → S => w 1) ∘ (shift S)^[n] := by
          funext ω; simp [shift_iterate_apply, Nat.add_comm]
        rw [hev, ← Measure.map_map (measurable_pi_apply 1) (measurable_shift_iterate n), hshift,
          Measure.markovChainLaw_map_eval, pow_one]
      calc
        ∫⁻ ω in E n, V (ω (n + 1)) ∂μ
            = ∫⁻ y, V y ∂((μ.restrict (E n)).map fun ω => ω (n + 1)) :=
              (lintegral_map (measurable_discrete V) (measurable_pi_apply (n + 1))).symm
        _ = ∫⁻ y, V y ∂(κ ∘ₘ ((μ.restrict (E n)).map fun ω => ω n)) := by rw [h1]
        _ = ∫⁻ z, (∫⁻ y, V y ∂(κ z)) ∂((μ.restrict (E n)).map fun ω => ω n) :=
              Measure.lintegral_bind κ.aemeasurable (measurable_discrete V).aemeasurable
        _ = ∫⁻ ω in E n, (∫⁻ y, V y ∂(κ (ω n))) ∂μ :=
              lintegral_map (measurable_discrete _) (measurable_pi_apply n)
    have hcg : c * (∫⁻ ω in E n, g (ω n) ∂μ) = ∫⁻ ω in E n, c * g (ω n) ∂μ :=
      (lintegral_const_mul c ((measurable_discrete g).comp (measurable_pi_apply n))).symm
    have hadd :
        (∫⁻ ω in E n, (∫⁻ y, V y ∂(κ (ω n))) ∂μ) + (∫⁻ ω in E n, c * g (ω n) ∂μ) =
        ∫⁻ ω in E n, ((∫⁻ y, V y ∂(κ (ω n))) + c * g (ω n)) ∂μ :=
      (lintegral_add_left
        ((measurable_discrete (fun z => ∫⁻ y, V y ∂(κ z))).comp (measurable_pi_apply n)) _).symm
    calc
      (∫⁻ ω in E (n + 1), V (ω (n + 1)) ∂μ) + c * (∫⁻ ω in E n, g (ω n) ∂μ)
          ≤ (∫⁻ ω in E n, (∫⁻ y, V y ∂(κ (ω n))) ∂μ) + ∫⁻ ω in E n, c * g (ω n) ∂μ := by
            rw [← hcond, ← hcg]
            exact add_le_add hV_le le_rfl
      _ = ∫⁻ ω in E n, ((∫⁻ y, V y ∂(κ (ω n))) + c * g (ω n)) ∂μ := hadd
      _ ≤ ∫⁻ ω in E n, (V (ω n) + M₀) ∂μ := lintegral_mono fun ω => hdrift (ω n)
      _ = (∫⁻ ω in E n, V (ω n) ∂μ) + M₀ * μ (E n) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have htelescope : ∀ N : ℕ,
      (∫⁻ ω in E N, V (ω N) ∂μ) +
        c * (∑ n ∈ Finset.range N, ∫⁻ ω in E n, g (ω n) ∂μ) ≤
        V x + M₀ * (∑ n ∈ Finset.range N, μ (E n)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have hE0 : E 0 = Set.univ := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have h1 : (1 : WithTop ℕ) ≤ ret ω := le_hittingAfter ω
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 Nat.zero_lt_one) h1
      rw [hE0, Measure.restrict_univ]
      have hae : ∀ᵐ ω ∂μ, V (ω 0) = V x := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
        rw [hω]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      have hN := hstep_n N
      calc
        (∫⁻ ω in E (N + 1), V (ω (N + 1)) ∂μ) +
            (c * (∑ n ∈ Finset.range N, ∫⁻ ω in E n, g (ω n) ∂μ) +
              c * (∫⁻ ω in E N, g (ω N) ∂μ))
            = ((∫⁻ ω in E (N + 1), V (ω (N + 1)) ∂μ) + c * (∫⁻ ω in E N, g (ω N) ∂μ)) +
                c * (∑ n ∈ Finset.range N, ∫⁻ ω in E n, g (ω n) ∂μ) := by ac_rfl
        _ ≤ ((∫⁻ ω in E N, V (ω N) ∂μ) + M₀ * μ (E N)) +
              c * (∑ n ∈ Finset.range N, ∫⁻ ω in E n, g (ω n) ∂μ) :=
            add_le_add hN le_rfl
        _ = ((∫⁻ ω in E N, V (ω N) ∂μ) +
              c * (∑ n ∈ Finset.range N, ∫⁻ ω in E n, g (ω n) ∂μ)) + M₀ * μ (E N) := by ac_rfl
        _ ≤ (V x + M₀ * (∑ n ∈ Finset.range N, μ (E n))) + M₀ * μ (E N) :=
            add_le_add ih le_rfl
        _ = V x + (M₀ * (∑ n ∈ Finset.range N, μ (E n)) + M₀ * μ (E N)) := by ac_rfl
  have hocc : ∫⁻ y, g y ∂(κ.cycleOccupation x) = ∑' n : ℕ, ∫⁻ ω in E n, g (ω n) ∂μ := by
    rw [Kernel.lintegral_cycleOccupation κ x (measurable_discrete g)]
    have htsum := lintegral_tsum (μ := μ)
      (f := fun n (ω : ℕ → S) => (E n).indicator (fun w => g (w n)) ω)
      (fun n => (((measurable_discrete g).comp (measurable_pi_apply n)).indicator
        (hE_meas n)).aemeasurable)
    change ∫⁻ w, ∑' n : ℕ, (E n).indicator (fun w => g (w n)) w ∂μ = _
    rw [htsum]
    refine tsum_congr fun n => ?_
    rw [lintegral_indicator (hE_meas n)]
  rw [hocc, Kernel.meanReturnTime_eq_tsum, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  refine iSup_le fun N => ?_
  calc
    c * ∑ n ∈ Finset.range N, ∫⁻ ω in E n, g (ω n) ∂μ
        ≤ V x + M₀ * ∑ n ∈ Finset.range N, μ (E n) := le_trans le_add_self (htelescope N)
    _ ≤ V x + M₀ * ∑' n : ℕ, μ (E n) :=
          add_le_add le_rfl (mul_le_mul_right (sum_le_tsum (Finset.range N)) M₀)

/-- Expected hitting time shifted to time `T`: if `E_y[τ_{x₀}] ≤ V(y) / δ + B` on a `κ`-closed
set `S'` and `∫⁻ y, V y ∂(κ z) ≤ V z + M`, then for every `x ∈ S'` and `T : ℕ`,
`E_x[τ_T] < ∞` where `τ_T = hittingAfter (fun k ω => ω (k + T)) {x₀} 0`. -/
theorem lintegral_shifted_hittingAfter_lt_top (κ : Kernel S S) [IsMarkovKernel κ]
    (V : S → ℝ≥0∞) (hVfin : ∀ x : S, V x ≠ ∞)
    (S' : Set S) (hclosed : κ.IsClosedSet S')
    (x₀ : S) (δ M B : ℝ≥0∞) (hδpos : 0 < δ) (hMfin : M ≠ ∞) (hBfin : B ≠ ∞)
    (hstep : ∀ x ∈ S', ∫⁻ y, V y ∂(κ x) ≤ V x + M)
    (hbound : ∀ y ∈ S',
      ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)
        ∂markovChainLaw (Measure.dirac y) κ ≤ V y / δ + B)
    {x : S} (hx : x ∈ S') (T : ℕ) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω (k + T)) {x₀} 0 ω)
      ∂markovChainLaw (Measure.dirac x) κ < ∞ := by
  classical
  have hshift_eq : ∀ ω : ℕ → S,
      hittingAfter (fun k ω => ω (k + T)) {x₀} 0 ω =
        hittingAfter (fun k ω => ω k) {x₀} 0 ((shift S)^[T] ω) := by
    intro ω
    simp [hittingAfter_def, shift_iterate_apply, Nat.add_comm]
  simp_rw [hshift_eq]
  have hf_meas : Measurable (fun ω : ℕ → S =>
      ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)) := by
    have hfun : (fun ω : ℕ → S =>
        ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)) =
        fun ω => ⨆ n : ℕ, (truncHit {x₀} n ω : ℝ≥0∞) := by
      funext ω; exact (iSup_truncHit_eq_hittingAfter {x₀} ω).symm
    rw [hfun]
    exact Measurable.iSup fun n => measurable_from_top.comp (measurable_truncHit _ n)
  rw [lintegral_shift_iterate κ x T hf_meas]
  have hae : ∀ᵐ y ∂((κ ^ T) x), y ∈ S' :=
    ae_iff.2 (pow_apply_compl_eq_zero_of_isClosedSet κ hclosed T x hx)
  have hle :
      ∫⁻ y, (∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)
        ∂markovChainLaw (Measure.dirac y) κ) ∂((κ ^ T) x) ≤
      (V x + (T : ℝ≥0∞) * M) / δ + B := by
    calc
      ∫⁻ y, (∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {x₀} 0 ω)
          ∂markovChainLaw (Measure.dirac y) κ) ∂((κ ^ T) x)
          ≤ ∫⁻ y, (V y / δ + B) ∂((κ ^ T) x) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with y hy
            exact hbound y hy
      _ = (∫⁻ y, V y ∂((κ ^ T) x)) / δ + B := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            congr 1
            simp_rw [ENNReal.div_eq_inv_mul]
            exact lintegral_const_mul δ⁻¹ (measurable_discrete V)
      _ ≤ (V x + (T : ℝ≥0∞) * M) / δ + B :=
            add_le_add (ENNReal.div_le_div_right
              (lintegral_pow_le_of_step_le κ V S' hclosed M hstep T x hx) δ) le_rfl
  refine lt_of_le_of_lt hle ?_
  rw [lt_top_iff_ne_top]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top
    (ENNReal.add_ne_top.2 ⟨hVfin x, ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) hMfin⟩)
    hδpos.ne', hBfin⟩

end MarkovHelpers

end Papers.arxiv_2607_23778

end
