module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24056.InfiniteVolume

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Infinite-Volume `ℤ^d` Coupling, Path Bounds, Autonomous Evolution, and Penrose Duality

Passes the finite-box ballistic deposition and next-arrival theorems to `ℤ^d` (`Fin d → ℤ`) under
`latticeClockMeasure d`: finite-volume coupling error (`eq:infinite_volume_coupling`),
bounded-support stabilization, infinite-volume `lemma:path_bounds`, integrability and `L¹`
convergence, autonomous next-arrival (`prop:next_arrival_markov`), infinite-volume Penrose duality
(`eq:duality_reexpressed`), and delayed seed identity (`lemma:delayed_seed_identity`,
`eq:duality_penrose`).

## Main declarations

* `Papers.«arxiv-2609.24056».measureReal_naTruncState_ne_naInfState_le`
* `Papers.«arxiv-2609.24056».ae_stabilizes_naTrunc_of_bounded_support`
* `Papers.«arxiv-2609.24056».measureReal_naInfRadius_seed_ge_le`
* `Papers.«arxiv-2609.24056».measureReal_naInfHeight_seed_ge_le`
* `Papers.«arxiv-2609.24056».integrable_naInfHeight_seed`
* `Papers.«arxiv-2609.24056».tendsto_integral_naTruncHeight`
* `Papers.«arxiv-2609.24056».ae_nextArrivalSurface_bdInfState`
* `Papers.«arxiv-2609.24056».identDistrib_bdInfHeightAt_naInfHeight`
* `Papers.«arxiv-2609.24056».identDistrib_naInfHeight_delayed`
* `Papers.«arxiv-2609.24056».identDistrib_bdInfHeightAt_delayed`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
`eq:infinite_volume_coupling` (L473–477), `lemma:path_bounds` (L469–471),
`prop:next_arrival_markov` (L135–155, L475–479), `eq:duality_reexpressed` (L104–107),
`lemma:delayed_seed_identity` (L159–182), and `eq:duality_penrose` (L85–92, L477–481).
-/

public section

open SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_24056

/-! ### Finite-box to infinite-volume coupling (`eq:infinite_volume_coupling`) -/

section CouplingError

private theorem ae_goodSiteClocks_lattice (d : ℕ) :
    ∀ᵐ ω ∂(latticeClockMeasure d), GoodSiteClocks (Fin d → ℤ) ω := by
  rw [latticeClockMeasure_def]; exact ae_goodSiteClocks

private theorem measureReal_not_goodSiteClocks (d : ℕ) :
    (latticeClockMeasure d).real {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} = 0 := by
  simp [Measure.real_def, ae_iff.mp (ae_goodSiteClocks_lattice d)]

/-- **Finite-volume coupling bound (`eq:infinite_volume_coupling`)**: the probability under
`latticeClockMeasure d` that the truncated seed process on `Λ_L` differs from the infinite-volume
seed process anywhere in `[0, t]` is at most `exp (e (2d + 1) t - L)`. -/
theorem measureReal_naTruncState_ne_naInfState_le (d L : ℕ) (t : ℝ≥0) :
    (latticeClockMeasure d).real
        {ω | ∃ s : ℝ≥0, s ≤ t ∧
          naTruncState d (seedInfProfile d) L s ω ≠ naInfState d (seedInfProfile d) s ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - L) := by
  let bad : Set (LatticeSample d) := {ω | ∃ s : ℝ≥0, s ≤ t ∧
    naTruncState d (seedInfProfile d) L s ω ≠ naInfState d (seedInfProfile d) s ω}
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine (measureReal_le_one (μ := latticeClockMeasure d) (s := bad)).trans ?_
    simpa only [Nat.cast_zero, sub_zero, Real.one_le_exp_iff] using
      show (0 : ℝ) ≤ Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) by positivity
  · have hsub : bad ⊆ {ω | L ≤ naTruncRadius d (seedInfProfile d) L t ω} ∪
        {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} := by
      intro ω hbad
      by_contra hnot
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
      rcases hbad with ⟨s, hs, hne⟩
      refine hne (funext fun z ↦ ?_)
      rw [naInfState_apply]
      exact (limAtTopNat_eq_of_eventually_eq fun M hML ↦
        congrFun (naTruncState_seed_stabilizes hL hML hs hnot.2 hnot.1) z).symm
    calc (latticeClockMeasure d).real bad
        ≤ (latticeClockMeasure d).real ({ω | L ≤ naTruncRadius d (seedInfProfile d) L t ω} ∪
            {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (latticeClockMeasure d).real {ω | L ≤ naTruncRadius d (seedInfProfile d) L t ω} +
            (latticeClockMeasure d).real {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - L) := by
          rw [measureReal_not_goodSiteClocks d, add_zero]
          exact measureReal_naTruncRadius_seed_ge_le d L t hL

end CouplingError

/-! ### Bounded-support stabilization, infinite-volume path bounds, and `L¹` convergence -/

section InfinitePathBounds

private noncomputable def latToUnifBox (d L : ℕ) (ω : LatticeSample d) :
    UnifSample ↥(latticeBox d L) :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  latToUnif (restrictSiteClock (latticeBox d L) ω)

private theorem measurable_latToUnifBox (d L : ℕ) : Measurable (latToUnifBox d L) :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  measurable_latToUnif.comp (measurePreserving_restrictSiteClock (latticeBox d L)).measurable

private theorem measurePreserving_latToUnifBox (d L : ℕ) :
    let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
    MeasurePreserving (latToUnifBox d L) (latticeClockMeasure d)
      (unifClockMeasure ↥(latticeBox d L)) := by
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  refine (measurePreserving_latToUnif ↥(latticeBox d L)).comp ?_
  rw [latticeClockMeasure_def]
  exact measurePreserving_restrictSiteClock (latticeBox d L)

private theorem intL1Norm_le_mul_of_mem_latticeBox {d L₁ : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBox d L₁) : intL1Norm x ≤ d * L₁ := by
  rw [mem_latticeBox_iff, siteInfNorm_le_iff] at hx
  have hinf : intLInfDist 0 x ≤ L₁ := intLInfDist_le_iff.mpr fun i ↦ by
    simpa only [Pi.zero_apply, zero_sub, Int.natAbs_neg] using hx i
  calc intL1Norm x = intL1Dist 0 x := (intL1Dist_zero_left x).symm
    _ ≤ d * intLInfDist 0 x := intL1Dist_le_mul_intLInfDist 0 x
    _ ≤ d * L₁ := Nat.mul_le_mul_left d hinf

private theorem withBot_nat_eq_bot_of_not_zero_le {a : WithBot ℕ}
    (h : ¬ (0 : WithBot ℕ) ≤ a) : a = ⊥ := by
  cases a with
  | bot => rfl
  | coe n => exact absurd (WithBot.coe_le_coe.mpr (Nat.zero_le n)) h

/-- Bounded-support finite-box radius tail bound: if `η₀` is supported in `latticeBox d L₁` and
`L ≥ max L₁ (d * L₁ + 1)`, then
`P(L ≤ naTruncRadius d η₀ L t) ≤ |latticeBox d L₁| * exp (e (2d + 1) t - (L - d L₁))`. -/
theorem measureReal_naTruncRadius_bounded_ge_le {d L₁ L : ℕ} (hL₁L : L₁ ≤ L)
    (hLd : d * L₁ + 1 ≤ L) {η₀ : (Fin d → ℤ) → WithBot ℕ}
    (hinit : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L₁) (t : ℝ≥0) :
    (latticeClockMeasure d).real {ω | L ≤ naTruncRadius d η₀ L t ω} ≤
      ((latticeBox d L₁).card : ℝ) *
        Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - ((L - d * L₁ : ℕ) : ℝ)) := by
  let Λ := latticeBox d L
  have hsub_box : latticeBox d L₁ ⊆ Λ := latticeBox_mono hL₁L
  let _ : Nonempty ↥Λ := ⟨⟨0, hsub_box (zero_mem_latticeBox d L₁)⟩⟩
  let ηsub : ↥Λ → WithBot ℕ := fun x ↦ η₀ x.1
  let A : Finset ↥Λ := Finset.univ.filter fun a : ↥Λ ↦ a.1 ∈ latticeBox d L₁
  let ηsup : ↥Λ → WithBot ℕ := A.sup fun a y ↦ seedProfile (α := ℕ) a y + ηsub a
  have hAne : A.Nonempty := ⟨⟨0, hsub_box (zero_mem_latticeBox d L₁)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem_latticeBox d L₁⟩⟩
  have hη_eq : ηsub = ηsup := by
    ext y; dsimp only [ηsup]; rw [Finset.sup_apply]
    by_cases hy : y.1 ∈ latticeBox d L₁
    · refine le_antisymm ?_ (Finset.sup_le fun a _ ↦ ?_)
      · calc ηsub y = seedProfile (α := ℕ) y y + ηsub y := by cases ηsub y <;> simp
          _ ≤ A.sup (fun a ↦ seedProfile (α := ℕ) a y + ηsub a) :=
            Finset.le_sup (f := fun a ↦ seedProfile (α := ℕ) a y + ηsub a)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
      · by_cases hay : y = a
        · subst hay; cases ηsub y <;> simp
        · rw [seedProfile_of_ne hay, WithBot.bot_add]; exact bot_le
    · have hbot : ηsub y = ⊥ := withBot_nat_eq_bot_of_not_zero_le fun h0 ↦ hy (hinit y.1 h0)
      rw [hbot, eq_comm, ← le_bot_iff]
      refine Finset.sup_le fun a ha ↦ ?_
      have hne : y ≠ a := fun h ↦ hy (h ▸ (Finset.mem_filter.mp ha).2)
      rw [seedProfile_of_ne hne, WithBot.bot_add]
  have hsub_u : {u : UnifSample ↥Λ | L ≤ naUnifRadius Λ ηsub t u} ⊆
      ⋃ a ∈ A, {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) a
        (unifMarkList t u) (L - d * L₁))} := by
    intro u hu
    rw [Set.mem_ofPred_eq, naUnifRadius_def, naUnifState_def, supportRadius_def] at hu
    let state := applyUpdates (subBoxAdj Λ) (unifMarkList t u) ηsub
    change L ≤ (supportFinset Λ (extendSubProfile Λ state)).sup intL1Norm at hu
    have hne : (supportFinset Λ (extendSubProfile Λ state)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.sup_empty] at hu; change L ≤ 0 at hu; omega
    obtain ⟨z, hz, hzeq⟩ :=
      Finset.exists_mem_eq_sup (supportFinset Λ (extendSubProfile Λ state)) hne intL1Norm
    have hzmem := mem_supportFinset_iff.mp hz
    have hzΛ : z ∈ Λ := hzmem.1
    have h0le : (0 : WithBot ℕ) ≤ state ⟨z, hzΛ⟩ := by
      simpa only [extendSubProfile_of_mem Λ state hzΛ] using hzmem.2
    have hstate_eq : state = A.sup fun a y ↦
        applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) a) y + ηsub a := by
      calc state = applyUpdates (subBoxAdj Λ) (unifMarkList t u) ηsup := congrArg _ hη_eq
        _ = A.sup fun a ↦ applyUpdates (subBoxAdj Λ) (unifMarkList t u)
            (fun y ↦ seedProfile (α := ℕ) a y + ηsub a) := applyUpdates_finset_sup _ _ _ _
        _ = A.sup fun a y ↦ applyUpdates (subBoxAdj Λ) (unifMarkList t u)
            (seedProfile (α := ℕ) a) y + ηsub a :=
          Finset.sup_congr rfl fun a _ ↦ applyUpdates_add_const _ _ _ _
    rw [hstate_eq, Finset.sup_apply] at h0le
    obtain ⟨a, haA, haeq⟩ := Finset.exists_mem_eq_sup A hAne
      (fun a ↦ applyUpdates (subBoxAdj Λ) (unifMarkList t u)
        (seedProfile (α := ℕ) a) ⟨z, hzΛ⟩ + ηsub a)
    have h0a : (0 : WithBot ℕ) ≤ applyUpdates (subBoxAdj Λ) (unifMarkList t u)
        (seedProfile (α := ℕ) a) ⟨z, hzΛ⟩ := by
      by_contra hbot
      rw [haeq, withBot_nat_eq_bot_of_not_zero_le hbot, WithBot.bot_add] at h0le
      exact absurd h0le (not_le_of_gt (WithBot.bot_lt_coe 0))
    obtain ⟨p, _⟩ :=
      (le_applyUpdates_seedProfile_iff (self_not_mem_subBoxAdj Λ) _ a ⟨z, hzΛ⟩ 0).mp h0a
    have hLz : L ≤ intL1Norm z := by simpa only [hzeq] using hu
    have ha_norm := intL1Norm_le_mul_of_mem_latticeBox (Finset.mem_filter.mp haA).2
    have htr := intL1Dist_triangle 0 a.1 z
    rw [intL1Dist_zero_left, intL1Dist_zero_left] at htr
    have hdist : L - d * L₁ ≤ intL1Dist a.1 (⟨z, hzΛ⟩ : ↥Λ).1 := by
      change L - d * L₁ ≤ intL1Dist a.1 z; omega
    exact Set.mem_iUnion₂.mpr ⟨a, haA, p.exists_hitChain_of_le_dist (fun u v ↦ intL1Dist u.1 v.1)
      (fun u ↦ intL1Dist_self u.1) (fun u v w ↦ intL1Dist_triangle u.1 v.1 w.1)
      (fun u v huv ↦ (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
        (mem_subBoxAdj_iff.mp huv)).le) hdist⟩
  have hcard_le : A.card ≤ (latticeBox d L₁).card := by
    rw [← Finset.card_image_of_injective A Subtype.val_injective]
    exact Finset.card_le_card fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨a, haA, rfl⟩; exact (Finset.mem_filter.mp haA).2
  have hunif_bound : (unifClockMeasure ↥Λ).real {u | L ≤ naUnifRadius Λ ηsub t u} ≤
      ((latticeBox d L₁).card : ℝ) *
        Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - ((L - d * L₁ : ℕ) : ℝ)) := calc
    (unifClockMeasure ↥Λ).real {u | L ≤ naUnifRadius Λ ηsub t u}
        ≤ (unifClockMeasure ↥Λ).real (⋃ a ∈ A, {u : UnifSample ↥Λ | Nonempty
            (HitChain (subBoxAdj Λ) a (unifMarkList t u) (L - d * L₁))}) :=
          measureReal_mono hsub_u (measure_ne_top _ _)
    _ ≤ ∑ a ∈ A, (unifClockMeasure ↥Λ).real {u : UnifSample ↥Λ | Nonempty
            (HitChain (subBoxAdj Λ) a (unifMarkList t u) (L - d * L₁))} :=
          measureReal_biUnion_finset_le A _
    _ ≤ ∑ _a ∈ A, Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - ((L - d * L₁ : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ measureReal_unifMarkChainEvent_le Λ a t (by omega)
    _ = (A.card : ℝ) * Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) -
          ((L - d * L₁ : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr
  have hsub_lat : {ω | L ≤ naTruncRadius d η₀ L t ω} ⊆
      (latToUnifBox d L ⁻¹' {u | L ≤ naUnifRadius Λ ηsub t u}) ∪
        {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} := fun ω hωL ↦ by
    by_cases hgood : GoodSiteClocks (Fin d → ℤ) ω
    · rw [Set.mem_ofPred_eq, naTruncRadius_def, naBoxRadius_eq_naUnifRadius_latToUnif
        Λ ηsub t (goodSiteClocks_restrictSiteClock Λ hgood)] at hωL
      exact Or.inl hωL
    · exact Or.inr hgood
  have hpre_eq : (latticeClockMeasure d).real
      (latToUnifBox d L ⁻¹' {u | L ≤ naUnifRadius Λ ηsub t u}) =
      (unifClockMeasure ↥Λ).real {u | L ≤ naUnifRadius Λ ηsub t u} := by
    rw [Measure.real_def, Measure.real_def, (measurePreserving_latToUnifBox d L).measure_preimage
      (measurableSet_le_naUnifRadius Λ ηsub t L).nullMeasurableSet]
  calc (latticeClockMeasure d).real {ω | L ≤ naTruncRadius d η₀ L t ω}
      ≤ (latticeClockMeasure d).real ((latToUnifBox d L ⁻¹' {u | L ≤ naUnifRadius Λ ηsub t u}) ∪
          {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω}) := measureReal_mono hsub_lat (measure_ne_top _ _)
    _ ≤ (latticeClockMeasure d).real (latToUnifBox d L ⁻¹' {u | L ≤ naUnifRadius Λ ηsub t u}) +
          (latticeClockMeasure d).real {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} :=
        measureReal_union_le _ _
    _ ≤ _ := by rw [hpre_eq, measureReal_not_goodSiteClocks d, add_zero]; exact hunif_bound

private theorem summable_exp_sub_nat (c d₀ : ℝ) :
    Summable fun k : ℕ ↦ c * Real.exp (d₀ - (k : ℝ)) := by
  have hgeo : Summable fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [show (fun k : ℕ ↦ c * Real.exp (d₀ - (k : ℝ))) =
      fun k ↦ (c * Real.exp d₀) * (Real.exp (-1 : ℝ)) ^ k by
    ext k; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact hgeo.mul_left _

/-- Almost-sure simultaneous stabilization over all times `t : ℝ≥0` for any initial configuration
`η₀` supported in a finite box `latticeBox d L₁` (`1 ≤ L₁`). -/
theorem ae_stabilizes_naTrunc_of_bounded_support {d L₁ : ℕ} (hL₁ : 1 ≤ L₁)
    {η₀ : (Fin d → ℤ) → WithBot ℕ}
    (hinit : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L₁) :
    ∀ᵐ ω ∂(latticeClockMeasure d), GoodSiteClocks (Fin d → ℤ) ω ∧ ∀ t : ℝ≥0, ∃ L₀ : ℕ,
      L₁ ≤ L₀ ∧ (∀ L ≥ L₀, ∀ s ≤ t,
        naTruncState d η₀ L s ω = naTruncState d η₀ L₀ s ω ∧
        naTruncHeight d η₀ L s ω = naTruncHeight d η₀ L₀ s ω ∧
        naTruncRadius d η₀ L s ω = naTruncRadius d η₀ L₀ s ω) := by
  let M₀ : ℕ := L₁ + d * L₁ + 1
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂(latticeClockMeasure d),
      ∃ L₀ : ℕ, L₁ ≤ L₀ ∧ naTruncRadius d η₀ L₀ (N : ℝ≥0) ω < L₀ := by
    intro N
    let A (k : ℕ) : Set (LatticeSample d) :=
      {ω | M₀ + k ≤ naTruncRadius d η₀ (M₀ + k) (N : ℝ≥0) ω}
    let c₀ : ℝ := Real.exp 1 * (2 * d + 1 : ℝ) * (N : ℝ) + (d * L₁ : ℕ) - (M₀ : ℝ)
    have hA_le : ∀ k : ℕ, latticeClockMeasure d (A k) ≤
        ENNReal.ofReal (((latticeBox d L₁).card : ℝ) * Real.exp (c₀ - (k : ℝ))) := fun k ↦ by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal
        ((measureReal_naTruncRadius_bounded_ge_le (d := d) (L₁ := L₁) (L := M₀ + k)
          (by omega) (by omega) hinit (N : ℝ≥0)).trans_eq ?_)
      congr 2
      rw [Nat.cast_sub (by omega), Nat.cast_add, NNReal.coe_natCast]; dsimp only [c₀]; ring
    have htsum : (∑' k : ℕ, latticeClockMeasure d (A k)) ≠ ∞ := ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top ((tsum_le_tsum hA_le).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_exp_sub_nat _ c₀)).symm)
    filter_upwards [ae_eventually_notMem htsum] with ω hev
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    exact ⟨M₀ + K, by omega, Nat.lt_of_not_le (hK K le_rfl)⟩
  filter_upwards [ae_goodSiteClocks_lattice d, ae_all_iff.mpr hN] with ω hω hωN
  refine ⟨hω, fun t ↦ ?_⟩
  let N : ℕ := Nat.ceil (t : ℝ)
  have htN : t ≤ (N : ℝ≥0) := by rw [← NNReal.coe_le_coe]; exact Nat.le_ceil (t : ℝ)
  obtain ⟨L₀, hL₁L₀, hrad⟩ := hωN N
  have hL₀ : 1 ≤ L₀ := hL₁.trans hL₁L₀
  have hinit₀ : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L₀ :=
    fun z hz ↦ latticeBox_mono hL₁L₀ (hinit z hz)
  exact ⟨L₀, hL₁L₀, fun L hL s hs ↦
    ⟨naTruncState_stabilizes_of_radius_lt hL₀ hL hinit₀ (hs.trans htN) hω hrad,
      naTruncHeight_stabilizes_of_radius_lt hL₀ hL hinit₀ (hs.trans htN) hω hrad,
      naTruncRadius_stabilizes_of_radius_lt hL₀ hL hinit₀ (hs.trans htN) hω hrad⟩⟩

/-- If `naTruncHeight d η₀ L t ω` stabilizes from `L₀` onward, then
`naInfHeight d η₀ t ω = naTruncHeight d η₀ L₀ t ω`. -/
theorem naInfHeight_eq_of_stabilizes {d L₀ : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ} {t : ℝ≥0}
    {ω : LatticeSample d}
    (hstab : ∀ L ≥ L₀, naTruncHeight d η₀ L t ω = naTruncHeight d η₀ L₀ t ω) :
    naInfHeight d η₀ t ω = naTruncHeight d η₀ L₀ t ω := by
  rw [naInfHeight_def]; exact limAtTopNatNat_eq_of_eventually_eq hstab

/-- Under `GoodSiteClocks (Fin d → ℤ) ω` and eventual stabilization of `naTruncHeight`, every
finite-box truncation height is bounded above by `naInfHeight`. -/
theorem naTruncHeight_le_naInfHeight_of_stabilizes {d L₀ : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ}
    {t : ℝ≥0} {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hstab : ∀ L ≥ L₀, naTruncHeight d η₀ L t ω = naTruncHeight d η₀ L₀ t ω) (L : ℕ) :
    naTruncHeight d η₀ L t ω ≤ naInfHeight d η₀ t ω := by
  rw [naInfHeight_eq_of_stabilizes hstab]
  exact (naTruncHeight_mono_box η₀ (le_max_left L L₀) t hω).trans_eq
    (hstab (max L L₀) (le_max_right L L₀))

/-- If `naTruncRadius d η₀ L t ω` stabilizes from `L₀` onward, then
`naInfRadius d η₀ t ω = naTruncRadius d η₀ L₀ t ω`. -/
theorem naInfRadius_eq_of_stabilizes {d L₀ : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ} {t : ℝ≥0}
    {ω : LatticeSample d}
    (hstab : ∀ L ≥ L₀, naTruncRadius d η₀ L t ω = naTruncRadius d η₀ L₀ t ω) :
    naInfRadius d η₀ t ω = naTruncRadius d η₀ L₀ t ω := by
  rw [naInfRadius_def]; exact limAtTopNatNat_eq_of_eventually_eq hstab

/-- Under `GoodSiteClocks (Fin d → ℤ) ω` and eventual stabilization of `naTruncRadius`, every
finite-box support radius is bounded above by `naInfRadius`. -/
theorem naTruncRadius_le_naInfRadius_of_stabilizes {d L₀ : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ}
    {t : ℝ≥0} {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hstab : ∀ L ≥ L₀, naTruncRadius d η₀ L t ω = naTruncRadius d η₀ L₀ t ω) (L : ℕ) :
    naTruncRadius d η₀ L t ω ≤ naInfRadius d η₀ t ω := by
  rw [naInfRadius_eq_of_stabilizes hstab]
  exact (naTruncRadius_mono_box η₀ (le_max_left L L₀) t hω).trans_eq
    (hstab (max L L₀) (le_max_right L L₀))

/-- Under eventual stabilization of `naTruncHeight`, `(naTruncHeight d η₀ L t ω : ℝ)` converges
to `(naInfHeight d η₀ t ω : ℝ)` as `L → ∞`. -/
theorem tendsto_naTruncHeight_of_stabilizes {d L₀ : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ} {t : ℝ≥0}
    {ω : LatticeSample d}
    (hstab : ∀ L ≥ L₀, naTruncHeight d η₀ L t ω = naTruncHeight d η₀ L₀ t ω) :
    Tendsto (fun L ↦ (naTruncHeight d η₀ L t ω : ℝ)) atTop (𝓝 (naInfHeight d η₀ t ω : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop L₀] with L hL
  rw [naInfHeight_eq_of_stabilizes hstab, hstab L hL]

private theorem seedInfProfile_support_subset_one {d : ℕ} :
    ∀ z, (0 : WithBot ℕ) ≤ seedInfProfile d z → z ∈ latticeBox d 1 := fun z hz ↦ by
  by_cases hz0 : z = 0
  · exact hz0 ▸ zero_mem_latticeBox d 1
  · rw [seedInfProfile_apply, seedProfile_of_ne hz0] at hz
    exact absurd hz (not_le_of_gt (WithBot.bot_lt_coe 0))

/-- Almost-sure simultaneous stabilization of all finite-box seed observables. -/
theorem ae_stabilizes_naTrunc_seed (d : ℕ) :
    ∀ᵐ ω ∂(latticeClockMeasure d), GoodSiteClocks (Fin d → ℤ) ω ∧ ∀ t : ℝ≥0, ∃ L₀ : ℕ,
      1 ≤ L₀ ∧ (∀ L ≥ L₀, ∀ s ≤ t,
        naTruncState d (seedInfProfile d) L s ω = naTruncState d (seedInfProfile d) L₀ s ω ∧
        naTruncHeight d (seedInfProfile d) L s ω = naTruncHeight d (seedInfProfile d) L₀ s ω ∧
        naTruncRadius d (seedInfProfile d) L s ω = naTruncRadius d (seedInfProfile d) L₀ s ω) :=
  ae_stabilizes_naTrunc_of_bounded_support le_rfl seedInfProfile_support_subset_one

private theorem measureReal_le_of_monotone_ae_stabilizes {d : ℕ}
    (X : ℕ → LatticeSample d → ℕ) (Xinf : LatticeSample d → ℕ) (k : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hmono : ∀ {L₁ L₂ : ℕ} {ω : LatticeSample d},
      L₁ ≤ L₂ → GoodSiteClocks (Fin d → ℤ) ω → X L₁ ω ≤ X L₂ ω)
    (hstab : ∀ᵐ ω ∂(latticeClockMeasure d),
      GoodSiteClocks (Fin d → ℤ) ω ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, X L ω = Xinf ω)
    (hbd : ∀ L : ℕ, (latticeClockMeasure d).real {ω | k ≤ X L ω} ≤ b) :
    (latticeClockMeasure d).real {ω | k ≤ Xinf ω} ≤ b := by
  let μ := latticeClockMeasure d
  let G : Set (LatticeSample d) :=
    {ω | GoodSiteClocks (Fin d → ℤ) ω ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, X L ω = Xinf ω}
  have hG : μ Gᶜ = 0 := ae_iff.mp hstab
  let A (L : ℕ) : Set (LatticeSample d) :=
    {ω | k ≤ X L ω} ∩ {ω | GoodSiteClocks (Fin d → ℤ) ω}
  have hA_mono : Monotone A := fun _ _ hL _ ⟨hk₁, hω⟩ ↦ ⟨hk₁.trans (hmono hL hω), hω⟩
  have hsub : {ω | k ≤ Xinf ω} ⊆ (⋃ L : ℕ, A L) ∪ Gᶜ := fun ω hωk ↦ by
    by_cases hωG : ω ∈ G
    · obtain ⟨hω, L₀, hL₀⟩ := hωG
      rw [Set.mem_ofPred_eq, ← hL₀ L₀ le_rfl] at hωk
      exact Or.inl (Set.mem_iUnion.mpr ⟨L₀, hωk, hω⟩)
    · exact Or.inr hωG
  have hbound : μ {ω | k ≤ Xinf ω} ≤ ENNReal.ofReal b := calc
    μ {ω | k ≤ Xinf ω} ≤ μ ((⋃ L : ℕ, A L) ∪ Gᶜ) := measure_mono hsub
    _ ≤ μ (⋃ L : ℕ, A L) + μ Gᶜ := measure_union_le _ _
    _ = ⨆ L : ℕ, μ (A L) := by rw [hG, add_zero, hA_mono.measure_iUnion]
    _ ≤ ENNReal.ofReal b := iSup_le fun L ↦ calc
        μ (A L) ≤ μ {ω | k ≤ X L ω} := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal (μ.real {ω | k ≤ X L ω}) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal (hbd L)
  rw [Measure.real_def, ← ENNReal.toReal_ofReal hb]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- **Infinite-volume `lemma:path_bounds` (support radius part)**: for `k ≥ 1`,
`P(R_t^{ℤ^d} ≥ k) ≤ exp (e (2d + 1) t - k)`. -/
theorem measureReal_naInfRadius_seed_ge_le (d : ℕ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (latticeClockMeasure d).real {ω | k ≤ naInfRadius d (seedInfProfile d) t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  refine measureReal_le_of_monotone_ae_stabilizes
    (fun L ω ↦ naTruncRadius d (seedInfProfile d) L t ω) (naInfRadius d (seedInfProfile d) t)
    k (Real.exp_pos _).le (fun hL hω ↦ naTruncRadius_mono_box (seedInfProfile d) hL t hω) ?_
    (fun L ↦ measureReal_naTruncRadius_seed_ge_le d L t hk)
  filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨hω, hstab⟩
  obtain ⟨L₀, _, hL₀⟩ := hstab t
  exact ⟨hω, L₀, fun L hL ↦ (hL₀ L hL t le_rfl).2.2.trans
    (naInfRadius_eq_of_stabilizes fun M hM ↦ (hL₀ M hM t le_rfl).2.2).symm⟩

/-- **Infinite-volume `lemma:path_bounds` (height part)**: for `k ≥ 1`,
`P(H_t^{ℤ^d} ≥ k) ≤ exp (e (2d + 1) t - k)`. -/
theorem measureReal_naInfHeight_seed_ge_le (d : ℕ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (latticeClockMeasure d).real {ω | k ≤ naInfHeight d (seedInfProfile d) t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  refine measureReal_le_of_monotone_ae_stabilizes
    (fun L ω ↦ naTruncHeight d (seedInfProfile d) L t ω) (naInfHeight d (seedInfProfile d) t)
    k (Real.exp_pos _).le (fun hL hω ↦ naTruncHeight_mono_box (seedInfProfile d) hL t hω) ?_
    (fun L ↦ measureReal_naTruncHeight_seed_ge_le d L t hk)
  filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨hω, hstab⟩
  obtain ⟨L₀, _, hL₀⟩ := hstab t
  exact ⟨hω, L₀, fun L hL ↦ (hL₀ L hL t le_rfl).2.1.trans
    (naInfHeight_eq_of_stabilizes fun M hM ↦ (hL₀ M hM t le_rfl).2.1).symm⟩

/-- The infinite-volume height `naInfHeight d (seedInfProfile d) t` is integrable under
`latticeClockMeasure d`. -/
theorem integrable_naInfHeight_seed (d : ℕ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (naInfHeight d (seedInfProfile d) t ω : ℝ)) (latticeClockMeasure d) := by
  let μ := latticeClockMeasure d
  let X := naInfHeight d (seedInfProfile d) t
  have hae_X : AEMeasurable X μ := aemeasurable_naInfHeight d (seedInfProfile d) t
  let g := hae_X.mk X
  have hg_meas : Measurable g := hae_X.measurable_mk
  have hXg : X =ᵐ[μ] g := hae_X.ae_eq_mk
  have hnull : μ {ω | X ω ≠ g ω} = 0 := ae_iff.mp hXg
  have hstr : AEStronglyMeasurable (fun ω ↦ (g ω : ℝ)) μ :=
    (measurable_from_top.comp hg_meas).stronglyMeasurable.aestronglyMeasurable
  have hsum_nat (n : ℕ) : (n : ℝ≥0∞) = ∑' k : ℕ, if k + 1 ≤ n then (1 : ℝ≥0∞) else 0 := by
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦
      ite_eq_right (by rw [Finset.mem_range, not_lt] at hk; omega)]
    refine Eq.trans (by rw [Finset.sum_const, Finset.card_range, nsmul_one])
      (Finset.sum_congr rfl fun k hk ↦
        (ite_eq_left (by rw [Finset.mem_range] at hk; omega)).symm)
  let F (k : ℕ) (ω : LatticeSample d) : ℝ≥0∞ :=
    ({ω' | k + 1 ≤ g ω'} : Set (LatticeSample d)).indicator (fun _ ↦ 1) ω
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) μ := fun k ↦
    (measurable_const.indicator (hg_meas measurableSet_Ici)).aemeasurable
  have hfin : HasFiniteIntegral (fun ω ↦ (g ω : ℝ)) μ := by
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖(g ω : ℝ)‖ₑ) = fun ω ↦ ∑' k : ℕ, F k ω := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        hsum_nat (g ω)]
      refine tsum_congr fun k ↦ by
        dsimp only [F]; split_ifs with hk
        · rw [Set.indicator_of_mem (show ω ∈ {ω' | k + 1 ≤ g ω'} from hk)]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω' | k + 1 ≤ g ω'} from hk)]
    rw [hnorm, lintegral_tsum hF_meas]
    let c₀ : ℝ := Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - 1
    have hle : ∀ k : ℕ, ∫⁻ ω, F k ω ∂μ ≤ ENNReal.ofReal (Real.exp (c₀ - (k : ℝ))) := fun k ↦ by
      have hm_set : MeasurableSet {ω' | k + 1 ≤ g ω'} := hg_meas measurableSet_Ici
      dsimp only [F]; rw [lintegral_indicator hm_set, setLIntegral_const, one_mul]
      have hsub : {ω' | k + 1 ≤ g ω'} ⊆ {ω' | k + 1 ≤ X ω'} ∪ {ω' | X ω' ≠ g ω'} := fun ω hω ↦
        if heq : X ω = g ω then Or.inl (by simpa [heq] using hω) else Or.inr heq
      calc μ {ω' | k + 1 ≤ g ω'}
          ≤ μ ({ω' | k + 1 ≤ X ω'} ∪ {ω' | X ω' ≠ g ω'}) := measure_mono hsub
        _ ≤ μ {ω' | k + 1 ≤ X ω'} + μ {ω' | X ω' ≠ g ω'} := measure_union_le _ _
        _ = ENNReal.ofReal (μ.real {ω' | k + 1 ≤ X ω'}) := by
            rw [hnull, add_zero, ofReal_measureReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (Real.exp (c₀ - (k : ℝ))) := by
            rw [show c₀ - (k : ℝ) = Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - ((k + 1 : ℕ) : ℝ)
              by push_cast; dsimp only [c₀]; ring]
            exact ENNReal.ofReal_le_ofReal (measureReal_naInfHeight_seed_ge_le d t (by omega))
    calc ∑' k : ℕ, ∫⁻ ω, F k ω ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (c₀ - (k : ℝ))) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (c₀ - (k : ℝ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
            (by simpa using summable_exp_sub_nat 1 c₀)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact Integrable.congr ⟨hstr, hfin⟩ (hXg.symm.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- **L¹ / expectation convergence**: `∫ naTruncHeight d (seedInfProfile d) L t → ∫ naInfHeight`
as `L → ∞` under `latticeClockMeasure d`. -/
theorem tendsto_integral_naTruncHeight (d : ℕ) (t : ℝ≥0) :
    Tendsto
      (fun L ↦ ∫ ω, (naTruncHeight d (seedInfProfile d) L t ω : ℝ) ∂latticeClockMeasure d)
      atTop
      (𝓝 (∫ ω, (naInfHeight d (seedInfProfile d) t ω : ℝ) ∂latticeClockMeasure d)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ (naInfHeight d (seedInfProfile d) t ω : ℝ))
    (fun L ↦ (measurable_from_top.aemeasurable.comp_aemeasurable
      (aemeasurable_naTruncHeight d (seedInfProfile d) L t)).aestronglyMeasurable)
    (integrable_naInfHeight_seed d t) ?_ ?_
  · intro L
    filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨hω, hstab⟩
    obtain ⟨L₀, _, hL₀⟩ := hstab t
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    exact naTruncHeight_le_naInfHeight_of_stabilizes hω
      (fun M hM ↦ (hL₀ M hM t le_rfl).2.1) L
  · filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨_, hstab⟩
    obtain ⟨L₀, _, hL₀⟩ := hstab t
    exact tendsto_naTruncHeight_of_stabilizes fun M hM ↦ (hL₀ M hM t le_rfl).2.1

end InfinitePathBounds

/-! ### Infinite-volume autonomous dynamics (`prop:next_arrival_markov` on `ℤ^d`) -/

section InfiniteVolumeAutonomous

private theorem naTruncState_mono_init_box {d L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {η₁ η₂ : (Fin d → ℤ) → WithBot ℕ} (hη : ∀ z ∈ latticeBox d L₁, η₁ z ≤ η₂ z)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncState d η₁ L₁ t ω ≤ naTruncState d η₂ L₂ t ω := by
  refine le_trans ?_ (naTruncState_mono_box η₂ hL t hω)
  rw [naTruncState_def, naTruncState_def]
  exact extendSubProfile_mono _ (naBoxState_mono _ (fun x ↦ hη x.1 x.2) t _)

/-- **Infinite-volume Proposition 2.1 (`prop:next_arrival_markov` on `ℤ^d`)**: almost surely under
`latticeClockMeasure d`, simultaneously for every initial configuration
`ξ₀ : (Fin d → ℤ) → WithBot ℕ`, `nextArrivalSurface intLatticeNeighbors (bdInfState d ξ₀ t ω) z =
naInfState d (nextArrivalSurface intLatticeNeighbors ξ₀) t ω z`. -/
theorem ae_nextArrivalSurface_bdInfState (d : ℕ) (t : ℝ≥0) (z : Fin d → ℤ) :
    ∀ᵐ ω ∂(latticeClockMeasure d), ∀ ξ₀ : (Fin d → ℤ) → WithBot ℕ,
      nextArrivalSurface intLatticeNeighbors (bdInfState d ξ₀ t ω) z =
        naInfState d (nextArrivalSurface intLatticeNeighbors ξ₀) t ω z := by
  let W : Finset (Fin d → ℤ) := insert z (intLatticeNeighbors z)
  have hae_W : ∀ᵐ ω ∂(latticeClockMeasure d), ∀ y ∈ W,
      ∀ η₀ ξ₀ : (Fin d → ℤ) → WithBot ℕ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
        naTruncState d η₀ L t ω y = naTruncState d η₀ L₀ t ω y ∧
        bdTruncState d ξ₀ L t ω y = bdTruncState d ξ₀ L₀ t ω y := by
    have hsub := ae_all_iff.mpr fun y : ↥W ↦ ae_stabilizes_naTruncState_and_bdTruncState d y.1 t
    filter_upwards [hsub] with ω hω y hy; exact hω ⟨y, hy⟩
  filter_upwards [ae_goodSiteClocks_lattice d, hae_W] with ω hω hW ξ₀
  let η₀ : (Fin d → ℤ) → WithBot ℕ := nextArrivalSurface intLatticeNeighbors ξ₀
  obtain ⟨L₀, hL₀⟩ := hW z (Finset.mem_insert_self z _) η₀ ξ₀
  have hna_inf : naInfState d η₀ t ω z = naTruncState d η₀ L₀ t ω z := by
    rw [naInfState_apply]; exact limAtTopNat_eq_of_eventually_eq fun L hL ↦ (hL₀ L hL).1
  classical
  let L_bd (y : Fin d → ℤ) : ℕ := if hy : y ∈ W then (hW y hy η₀ ξ₀).choose else 0
  have hbd_stab : ∀ y ∈ W, ∀ L ≥ L_bd y,
      bdTruncState d ξ₀ L t ω y = bdInfState d ξ₀ t ω y := fun y hy L hL ↦ by
    have hspec : ∀ M ≥ L_bd y, naTruncState d η₀ M t ω y = naTruncState d η₀ (L_bd y) t ω y ∧
        bdTruncState d ξ₀ M t ω y = bdTruncState d ξ₀ (L_bd y) t ω y := by
      dsimp only [L_bd]; rw [dite_eq_left hy]; exact (hW y hy η₀ ξ₀).choose_spec
    have hinf : bdInfState d ξ₀ t ω y = bdTruncState d ξ₀ (L_bd y) t ω y := by
      rw [bdInfState_apply]; exact limAtTopNat_eq_of_eventually_eq fun M hM ↦ (hspec M hM).2
    exact (hspec L hL).2.trans hinf.symm
  let L₂ : ℕ := max (max (L₀ + 1) (intL1Norm z + 1)) (W.sup L_bd)
  let Λ₂ := latticeBox d L₂
  have hL₂_pos : 1 ≤ L₂ := by omega
  have hz_int : z ∈ latticeBox d (L₂ - 1) := by
    rw [mem_latticeBox_iff]; have h1 := siteInfNorm_le_intL1Norm z; omega
  have hz₂ : z ∈ Λ₂ := latticeBox_mono (Nat.sub_le L₂ 1) hz_int
  have hnbr₂ : intLatticeNeighbors z ⊆ Λ₂ := intLatticeNeighbors_subset_latticeBox hz_int hL₂_pos
  have hbd_W : ∀ y ∈ W, bdTruncState d ξ₀ L₂ t ω y = bdInfState d ξ₀ t ω y := fun y hy ↦
    hbd_stab y hy L₂ ((Finset.le_sup hy).trans (le_max_right _ _))
  let ξ₂ : ↥Λ₂ → WithBot ℕ := fun x ↦ ξ₀ x.1
  let η'₂ : (Fin d → ℤ) → WithBot ℕ := extendSubProfile Λ₂ (nextArrivalSurface (subBoxAdj Λ₂) ξ₂)
  have hsurf_eq : nextArrivalSurface intLatticeNeighbors (bdInfState d ξ₀ t ω) z =
      nextArrivalSurface (subBoxAdj Λ₂) (bdBoxState Λ₂ ξ₂ t (restrictSiteClock Λ₂ ω))
        ⟨z, hz₂⟩ := by
    rw [nextArrivalSurface_def, nextArrivalSurface_def]
    have hself :
        bdInfState d ξ₀ t ω z = bdBoxState Λ₂ ξ₂ t (restrictSiteClock Λ₂ ω) ⟨z, hz₂⟩ := by
      rw [← hbd_W z (Finset.mem_insert_self z _), bdTruncState_apply,
        extendSubProfile_of_mem Λ₂ _ hz₂]
    have hsup : (intLatticeNeighbors z).sup (bdInfState d ξ₀ t ω) =
        (subBoxAdj Λ₂ ⟨z, hz₂⟩).sup (bdBoxState Λ₂ ξ₂ t (restrictSiteClock Λ₂ ω)) := by
      refine le_antisymm (Finset.sup_le fun y hy ↦ ?_) (Finset.sup_le fun y hy ↦ ?_)
      · have hy₂ : y ∈ Λ₂ := hnbr₂ hy
        rw [← hbd_W y (Finset.mem_insert_of_mem hy), bdTruncState_apply,
          extendSubProfile_of_mem Λ₂ _ hy₂]
        exact Finset.le_sup (mem_subBoxAdj_iff.mpr (mem_intLatticeNeighbors.mp hy) :
          (⟨y, hy₂⟩ : ↥Λ₂) ∈ subBoxAdj Λ₂ ⟨z, hz₂⟩)
      · have hy_nbr : y.1 ∈ intLatticeNeighbors z :=
          mem_intLatticeNeighbors.mpr (mem_subBoxAdj_iff.mp hy)
        have heq : bdBoxState Λ₂ ξ₂ t (restrictSiteClock Λ₂ ω) y = bdInfState d ξ₀ t ω y.1 := by
          rw [← hbd_W y.1 (Finset.mem_insert_of_mem hy_nbr), bdTruncState_apply,
            extendSubProfile_of_mem Λ₂ _ y.2]
        rw [heq]; exact Finset.le_sup hy_nbr
    rw [hself, hsup]
  have hmarkov : nextArrivalSurface (subBoxAdj Λ₂) (bdBoxState Λ₂ ξ₂ t (restrictSiteClock Λ₂ ω))
      ⟨z, hz₂⟩ = naTruncState d η'₂ L₂ t ω z := by
    rw [nextArrivalSurface_bdBoxState Λ₂ ξ₂ t (restrictSiteClock Λ₂ ω), naTruncState_apply,
      extendSubProfile_of_mem Λ₂ _ hz₂]
    congr 1; funext x; dsimp only [η'₂]; rw [extendSubProfile_of_mem Λ₂ _ x.2]
  have hle_upper : naTruncState d η'₂ L₂ t ω z ≤ naInfState d η₀ t ω z := by
    have hη_le : (fun x : ↥Λ₂ ↦ η'₂ x.1) ≤ fun x : ↥Λ₂ ↦ η₀ x.1 := fun x ↦ by
      dsimp only [η'₂, η₀]
      rw [extendSubProfile_of_mem Λ₂ _ x.2, nextArrivalSurface_def, nextArrivalSurface_def]
      exact max_le (le_max_left _ _) ((Finset.sup_le fun y hy ↦ Finset.le_sup (f := ξ₀)
        (mem_intLatticeNeighbors.mpr (mem_subBoxAdj_iff.mp hy))).trans (le_max_right _ _))
    have hna_le : naTruncState d η'₂ L₂ t ω z ≤ naTruncState d η₀ L₂ t ω z := by
      rw [naTruncState_apply, naTruncState_apply, extendSubProfile_of_mem Λ₂ _ hz₂,
        extendSubProfile_of_mem Λ₂ _ hz₂]
      exact naBoxState_mono Λ₂ hη_le t (restrictSiteClock Λ₂ ω) ⟨z, hz₂⟩
    exact hna_le.trans_eq ((hL₀ L₂ (by omega)).1.trans hna_inf.symm)
  have hle_lower : naInfState d η₀ t ω z ≤ naTruncState d η'₂ L₂ t ω z := by
    have hη_ge : ∀ u ∈ latticeBox d L₀, η₀ u ≤ η'₂ u := fun u hu ↦ by
      have hu_int : u ∈ latticeBox d (L₂ - 1) := by rw [mem_latticeBox_iff] at hu ⊢; omega
      have hu₂ : u ∈ Λ₂ := latticeBox_mono (Nat.sub_le L₂ 1) hu_int
      have hunbr₂ := intLatticeNeighbors_subset_latticeBox hu_int hL₂_pos
      dsimp only [η'₂, η₀]
      rw [extendSubProfile_of_mem Λ₂ _ hu₂, nextArrivalSurface_def, nextArrivalSurface_def]
      exact max_le (le_max_left _ _) ((Finset.sup_le fun w hw ↦
        (Finset.le_sup (f := ξ₂) (mem_subBoxAdj_iff.mpr (mem_intLatticeNeighbors.mp hw) :
          (⟨w, hunbr₂ hw⟩ : ↥Λ₂) ∈ subBoxAdj Λ₂ ⟨u, hu₂⟩) :
            ξ₀ w ≤ (subBoxAdj Λ₂ ⟨u, hu₂⟩).sup ξ₂)).trans (le_max_right _ _))
    have hna_ge := naTruncState_mono_init_box (by omega : L₀ ≤ L₂) hη_ge t hω z; rwa [hna_inf]
  rw [hsurf_eq, hmarkov]; exact le_antisymm hle_upper hle_lower

end InfiniteVolumeAutonomous

/-! ### Infinite-volume Penrose duality and delayed seed identity -/

section InfiniteDuality

private theorem real_map_indicator_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z : Ω → α) (hZ : AEMeasurable Z μ) {C : Set α} (hC : MeasurableSet C) :
    (μ.map Z).real C = ∫ ω, C.indicator (1 : α → ℝ) (Z ω) ∂μ := by
  rw [← integral_indicator_one hC,
    integral_map hZ (measurable_one.indicator hC).stronglyMeasurable.aestronglyMeasurable]

private theorem tendsto_integral_indicator_of_ae_iff {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z_L : ℕ → Ω → α) (Z : Ω → α)
    (hZ_L : ∀ L : ℕ, AEMeasurable (Z_L L) μ) {C : Set α} (hC : MeasurableSet C)
    (hconv : ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, Z_L L ω ∈ C ↔ Z ω ∈ C) :
    Tendsto (fun L ↦ ∫ ω, C.indicator (1 : α → ℝ) (Z_L L ω) ∂μ) atTop
      (𝓝 (∫ ω, C.indicator (1 : α → ℝ) (Z ω) ∂μ)) := by
  let g : α → ℝ := C.indicator (1 : α → ℝ)
  have hg_str : StronglyMeasurable g := (measurable_one.indicator hC).stronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun L ↦ (hg_str.measurable.comp_aemeasurable (hZ_L L)).aestronglyMeasurable)
    (integrable_const 1)
    (fun L ↦ ae_of_all _ fun ω ↦ by by_cases h : Z_L L ω ∈ C <;> simp [h]) ?_
  filter_upwards [hconv] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with L hL
  by_cases hmem : Z ω ∈ C <;> simp [hmem, hL]

private theorem map_apply_eq_of_ae_tendsto {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X_L : ℕ → Ω₁ → α} {X : Ω₁ → α} {Y_L : ℕ → Ω₂ → α} {Y : Ω₂ → α}
    (hX_ae : AEMeasurable X μ₁) (hY_ae : AEMeasurable Y μ₂)
    (hid : ∀ L : ℕ, IdentDistrib (X_L L) (Y_L L) μ₁ μ₂)
    {C : Set α} (hC : MeasurableSet C)
    (hX_conv : ∀ᵐ ω ∂μ₁, ∀ᶠ L in atTop, X_L L ω ∈ C ↔ X ω ∈ C)
    (hY_conv : ∀ᵐ ω ∂μ₂, ∀ᶠ L in atTop, Y_L L ω ∈ C ↔ Y ω ∈ C) :
    (μ₁.map X) C = (μ₂.map Y) C := by
  let g : α → ℝ := C.indicator (1 : α → ℝ)
  have heq_L : ∀ L : ℕ, ∫ ω, g (X_L L ω) ∂μ₁ = ∫ ω, g (Y_L L ω) ∂μ₂ := fun L ↦ by
    rw [← real_map_indicator_eq μ₁ (X_L L) (hid L).aemeasurable_fst hC,
      ← real_map_indicator_eq μ₂ (Y_L L) (hid L).aemeasurable_snd hC, (hid L).map_eq]
  have hreal_eq : (μ₁.map X).real C = (μ₂.map Y).real C := by
    rw [real_map_indicator_eq μ₁ X hX_ae hC, real_map_indicator_eq μ₂ Y hY_ae hC]
    exact tendsto_nhds_unique
      ((tendsto_integral_indicator_of_ae_iff μ₁ X_L X (fun L ↦ (hid L).aemeasurable_fst)
        hC hX_conv).congr fun L ↦ heq_L L)
      (tendsto_integral_indicator_of_ae_iff μ₂ Y_L Y (fun L ↦ (hid L).aemeasurable_snd)
        hC hY_conv)
  have hm1 : (μ₁.map X) C ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [Measure.map_apply₀ hX_ae MeasurableSet.univ.nullMeasurableSet]; exact measure_ne_top _ _
  have hm2 : (μ₂.map Y) C ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [Measure.map_apply₀ hY_ae MeasurableSet.univ.nullMeasurableSet]; exact measure_ne_top _ _
  rw [← ofReal_measureReal hm1, ← ofReal_measureReal hm2, hreal_eq]

private theorem identDistrib_of_ae_tendsto_nat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ℕ → Ω₁ → ℕ} {Xinf : Ω₁ → ℕ} {Y : ℕ → Ω₂ → ℕ} {Yinf : Ω₂ → ℕ}
    (hX_ae : AEMeasurable Xinf μ₁) (hY_ae : AEMeasurable Yinf μ₂)
    (hid : ∀ L : ℕ, IdentDistrib (X L) (Y L) μ₁ μ₂)
    (hX_conv : ∀ᵐ ω ∂μ₁, ∃ L₀ : ℕ, ∀ L ≥ L₀, X L ω = Xinf ω)
    (hY_conv : ∀ᵐ ω ∂μ₂, ∃ L₀ : ℕ, ∀ L ≥ L₀, Y L ω = Yinf ω) :
    IdentDistrib Xinf Yinf μ₁ μ₂ :=
  ⟨hX_ae, hY_ae, Measure.ext_of_singleton fun k ↦
    map_apply_eq_of_ae_tendsto hX_ae hY_ae hid (measurableSet_singleton k)
      (hX_conv.mono fun _ ⟨L₀, h⟩ ↦ eventually_atTop.mpr ⟨L₀, fun L hL ↦ by rw [h L hL]⟩)
      (hY_conv.mono fun _ ⟨L₀, h⟩ ↦ eventually_atTop.mpr ⟨L₀, fun L hL ↦ by rw [h L hL]⟩)⟩

/-- **Infinite-volume re-expressed Penrose duality (`eq:duality_reexpressed` on `ℤ^d`)**:
`f(t, 0) =^{(d)} H_t^{ℤ^d}`. -/
theorem identDistrib_bdInfHeightAt_naInfHeight (d : ℕ) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ bdInfHeightAt d (flatInfProfile d) t ω 0)
      (naInfHeight d (seedInfProfile d) t) (latticeClockMeasure d) (latticeClockMeasure d) := by
  refine identDistrib_of_ae_tendsto_nat (aemeasurable_bdInfHeightAt d (flatInfProfile d) t 0)
    (aemeasurable_naInfHeight d (seedInfProfile d) t)
    (fun L ↦ identDistrib_bdTruncHeightAt_naTruncHeight d L t) ?_ ?_
  · filter_upwards [ae_stabilizes_naTruncState_and_bdTruncState d 0 t] with ω hω
    obtain ⟨L₀, hL₀⟩ := hω (seedInfProfile d) (flatInfProfile d)
    have hinf : bdInfState d (flatInfProfile d) t ω 0 =
        bdTruncState d (flatInfProfile d) L₀ t ω 0 := by
      rw [bdInfState_apply]; exact limAtTopNat_eq_of_eventually_eq fun L hL ↦ (hL₀ L hL).2
    exact ⟨L₀, fun L hL ↦ by rw [bdTruncHeightAt_def, bdInfHeightAt_def, hinf, (hL₀ L hL).2]⟩
  · filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨_, hstab⟩
    obtain ⟨L₀, _, hL₀⟩ := hstab t
    exact ⟨L₀, fun L hL ↦ (hL₀ L hL t le_rfl).2.1.trans
      (naInfHeight_eq_of_stabilizes fun M hM ↦ (hL₀ M hM t le_rfl).2.1).symm⟩

/-- Restricting the infinite-volume seed next-arrival surface to `latticeBox d L` coincides with
the finite-box seed next-arrival surface on `subBoxAdj (latticeBox d L)`. -/
theorem etaSeedDual_eq_subBox (d L : ℕ) :
    (fun x : ↥(latticeBox d L) ↦
        nextArrivalSurface intLatticeNeighbors (seedInfProfile d) x.1) =
      nextArrivalSurface (subBoxAdj (latticeBox d L))
        (seedProfile ⟨0, zero_mem_latticeBox d L⟩) := by
  let Λ := latticeBox d L
  let x₀ : ↥Λ := ⟨0, zero_mem_latticeBox d L⟩
  funext x; rw [nextArrivalSurface_def, nextArrivalSurface_def, seedInfProfile_apply]
  have h1 : seedProfile (α := ℕ) (0 : Fin d → ℤ) x.1 = seedProfile (α := ℕ) x₀ x := by
    by_cases hx : x.1 = 0
    · obtain rfl : x = x₀ := Subtype.ext hx
      change seedProfile (α := ℕ) (0 : Fin d → ℤ) 0 = seedProfile (α := ℕ) x₀ x₀
      rw [seedProfile_self, seedProfile_self]
    · rw [seedProfile_of_ne hx, seedProfile_of_ne (fun h ↦ hx (congrArg Subtype.val h))]
  have hsup_fn : (intLatticeNeighbors x.1).sup (seedInfProfile d) =
      (intLatticeNeighbors x.1).sup (seedProfile (α := ℕ) (0 : Fin d → ℤ)) :=
    Finset.sup_congr rfl fun y _ ↦ seedInfProfile_apply d y
  have h2 : (intLatticeNeighbors x.1).sup (seedProfile (α := ℕ) (0 : Fin d → ℤ)) =
      (subBoxAdj Λ x).sup (seedProfile (α := ℕ) x₀) := by
    refine le_antisymm (Finset.sup_le fun y hy ↦ ?_) (Finset.sup_le fun y hy ↦ ?_)
    · by_cases hy0 : y = 0
      · subst hy0; rw [seedProfile_self]
        exact (seedProfile_self (α := ℕ) x₀).symm.trans_le
          (Finset.le_sup (mem_subBoxAdj_iff.mpr (mem_intLatticeNeighbors.mp hy)))
      · rw [seedProfile_of_ne hy0]; exact bot_le
    · by_cases hyx : y = x₀
      · subst hyx; rw [seedProfile_self]
        exact (seedProfile_self (α := ℕ) (0 : Fin d → ℤ)).symm.trans_le
          (Finset.le_sup (mem_intLatticeNeighbors.mpr (mem_subBoxAdj_iff.mp hy)))
      · rw [seedProfile_of_ne hyx]; exact bot_le
  rw [hsup_fn, h1, h2]

/-- The seed next-arrival surface `nextArrivalSurface intLatticeNeighbors (seedInfProfile d)` is
supported inside `latticeBox d 1`. -/
theorem etaSeedDual_support_subset (d : ℕ) :
    ∀ z, (0 : WithBot ℕ) ≤ nextArrivalSurface intLatticeNeighbors (seedInfProfile d) z →
      z ∈ latticeBox d 1 := by
  intro z hz
  by_contra hnot
  have hz0 : z ≠ 0 := fun h ↦ hnot (h ▸ zero_mem_latticeBox d 1)
  have h0not : (0 : Fin d → ℤ) ∉ intLatticeNeighbors z := fun h ↦ hnot
    (intLatticeNeighbors_subset_latticeBox (L := 1) (zero_mem_latticeBox d 0) le_rfl
      (mem_intLatticeNeighbors.mpr (mem_intLatticeNeighbors.mp h).symm))
  have hbot_sup : (intLatticeNeighbors z).sup (seedInfProfile d) = ⊥ := le_bot_iff.mp
    (Finset.sup_le fun w hw ↦ by
      have hw0 : w ≠ 0 := fun h ↦ h0not (h ▸ hw)
      rw [seedInfProfile_apply, seedProfile_of_ne hw0])
  rw [nextArrivalSurface_def, seedInfProfile_apply, seedProfile_of_ne hz0,
    WithBot.bot_add, hbot_sup, max_self] at hz
  exact not_le_of_gt (WithBot.bot_lt_coe 0) hz

private noncomputable def naInfUnifHeightProd (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ)
    (q : ℝ≥0 × LatticeSample d) : ℕ :=
  limAtTopNatNat fun L ↦
    naUnifHeight (latticeBox d L) (fun x ↦ η₀ x.1) q.1 (latToUnifBox d L q.2)

private theorem measurable_naInfUnifHeightProd (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) :
    Measurable (naInfUnifHeightProd d η₀) :=
  measurable_limAtTopNatNat fun L ↦ (measurable_prod_naUnifHeight (latticeBox d L) _).comp
    (measurable_fst.prodMk ((measurable_latToUnifBox d L).comp measurable_snd))

private theorem naInfUnifHeightProd_eq_of_good {d : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ}
    {q : ℝ≥0 × LatticeSample d} (hq : GoodSiteClocks (Fin d → ℤ) q.2) :
    naInfUnifHeightProd d η₀ q = naInfHeight d η₀ q.1 q.2 := by
  simp only [naInfUnifHeightProd, naInfHeight_def]
  congr 1; funext L
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  dsimp only [latToUnifBox]
  rw [naTruncHeight_def, naBoxHeight_eq_naUnifHeight_latToUnif (latticeBox d L)
    (fun x ↦ η₀ x.1) q.1 (goodSiteClocks_restrictSiteClock _ hq)]

/-- **Infinite-volume Delayed Dual Identity (`lemma:delayed_seed_identity` on `ℤ^d`)**: as
processes indexed by `t : ℝ≥0`, `(naInfHeight d (seedInfProfile d) t)_{t ≥ 0}` under
`latticeClockMeasure d` has the same law as the delayed process started from
`nextArrivalSurface intLatticeNeighbors (seedInfProfile d)` under
`(expMeasure 1).prod (latticeClockMeasure d)`. -/
theorem identDistrib_naInfHeight_delayed (d : ℕ) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ naInfHeight d (seedInfProfile d) t ω)
      (fun p (t : ℝ≥0) ↦ delayedHeight
        (naInfHeight d (nextArrivalSurface intLatticeNeighbors (seedInfProfile d))) t p)
      (latticeClockMeasure d) ((expMeasure 1).prod (latticeClockMeasure d)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ := latticeClockMeasure d
  let ν := (expMeasure 1).prod (latticeClockMeasure d)
  let η₀_dual := nextArrivalSurface intLatticeNeighbors (seedInfProfile d)
  let X : LatticeSample d → ℝ≥0 → ℕ := fun ω t ↦ naInfHeight d (seedInfProfile d) t ω
  let Y : ℝ × LatticeSample d → ℝ≥0 → ℕ := fun p t ↦ delayedHeight (naInfHeight d η₀_dual) t p
  have hΦ₁_meas :
      Measurable (fun ω (t : ℝ≥0) ↦ naInfUnifHeightProd d (seedInfProfile d) (t, ω)) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_naInfUnifHeightProd d (seedInfProfile d)).comp
      (measurable_const.prodMk measurable_id)
  have hX_ae : AEMeasurable X μ := hΦ₁_meas.aemeasurable.congr
    ((ae_goodSiteClocks_lattice d).mono fun ω hω ↦
      funext fun t ↦ naInfUnifHeightProd_eq_of_good (q := (t, ω)) hω)
  have hΦ₂_meas : Measurable (fun (p : ℝ × LatticeSample d) (t : ℝ≥0) ↦
      if (t : ℝ) < p.1 then 0 else naInfUnifHeightProd d η₀_dual (t - Real.toNNReal p.1, p.2)) :=
    measurable_pi_iff.mpr fun t ↦
      Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
        ((measurable_naInfUnifHeightProd d η₀_dual).comp
          ((measurable_const.sub measurable_fst.real_toNNReal).prodMk measurable_snd))
  have hae_snd : ∀ᵐ p : ℝ × LatticeSample d ∂ν, GoodSiteClocks (Fin d → ℤ) p.2 := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul, latticeClockMeasure_def]
    exact ae_goodSiteClocks
  have hY_ae : AEMeasurable Y ν := hΦ₂_meas.aemeasurable.congr (hae_snd.mono fun p hp ↦ by
    funext t; dsimp only [Y]; rw [delayedHeight_def]
    split_ifs <;> [rfl; exact naInfUnifHeightProd_eq_of_good hp])
  have hX_univ : (μ.map X) Set.univ ≠ ∞ := by
    rw [Measure.map_apply₀ hX_ae MeasurableSet.univ.nullMeasurableSet]; exact measure_ne_top _ _
  refine ⟨hX_ae, hY_ae, Measure.ext_of_generateFrom_of_iUnion
    (measurableCylinders fun _ : ℝ≥0 ↦ ℕ) (fun _ ↦ Set.univ) generateFrom_measurableCylinders.symm
    (isPiSystem_measurableCylinders (α := fun _ : ℝ≥0 ↦ ℕ)) (Set.iUnion_const Set.univ)
    (fun _ ↦ univ_mem_measurableCylinders fun _ : ℝ≥0 ↦ ℕ) (fun _ ↦ hX_univ) ?_⟩
  intro C hC; obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  have hC_meas : MeasurableSet (cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S) := by
    rw [show cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S = s.restrict ⁻¹' S from
      Set.ext fun f ↦ mem_cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S f]
    exact hS.preimage (Finset.measurable_restrict s)
  let X_L (L : ℕ) (ω : LatticeSample d) (t : ℝ≥0) : ℕ := naTruncHeight d (seedInfProfile d) L t ω
  let Y_L (L : ℕ) (p : ℝ × LatticeSample d) (t : ℝ≥0) : ℕ :=
    delayedHeight (naTruncHeight d η₀_dual L) t p
  have hid_L : ∀ L : ℕ, IdentDistrib (X_L L) (Y_L L) μ ν := fun L ↦ by
    have hY_eq : Y_L L = fun p t ↦ delayedHeight (fun s' ω ↦
        naBoxHeight (latticeBox d L) (nextArrivalSurface (subBoxAdj (latticeBox d L))
          (seedProfile ⟨0, zero_mem_latticeBox d L⟩))
          s' (restrictSiteClock (latticeBox d L) ω)) t p := by
      funext p t; simp only [Y_L, delayedHeight_def]
      split_ifs <;> [rfl; rw [naTruncHeight_def, etaSeedDual_eq_subBox]]
    rw [hY_eq]; exact identDistrib_naTruncHeight_delayed d L
  let P_stab (ω : LatticeSample d) : Prop := ∀ t' : ℝ≥0, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ r ≤ t',
    naTruncState d η₀_dual L r ω = naTruncState d η₀_dual L₀ r ω ∧
    naTruncHeight d η₀_dual L r ω = naTruncHeight d η₀_dual L₀ r ω ∧
    naTruncRadius d η₀_dual L r ω = naTruncRadius d η₀_dual L₀ r ω
  have hae_stab_dual : ∀ᵐ p : ℝ × LatticeSample d ∂ν, P_stab p.2 := by
    refine ae_of_ae_map (p := P_stab) measurable_snd.aemeasurable ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact (ae_stabilizes_naTrunc_of_bounded_support le_rfl
      (etaSeedDual_support_subset d)).mono fun _ hω ↦ hω.2
  refine map_apply_eq_of_ae_tendsto hX_ae hY_ae hid_L hC_meas ?_ ?_
  · filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨_, hstab⟩
    classical
    filter_upwards [eventually_ge_atTop (s.attach.sup fun i : ↥s ↦ (hstab i.1).choose)] with L hL
    have hres : s.restrict (X_L L ω) = s.restrict (X ω) := funext fun i ↦ by
      have hspec := (hstab i.1).choose_spec.2
      exact ((hspec L ((Finset.le_sup (Finset.mem_attach s i)).trans hL) i.1 le_rfl).2.1).trans
        (naInfHeight_eq_of_stabilizes fun M' hM' ↦ (hspec M' hM' i.1 le_rfl).2.1).symm
    rw [mem_cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S, mem_cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S, hres]
  · filter_upwards [hae_stab_dual] with p hstab
    classical
    filter_upwards [eventually_ge_atTop
      (s.attach.sup fun i : ↥s ↦ (hstab (i.1 - Real.toNNReal p.1)).choose)] with L hL
    have hres : s.restrict (Y_L L p) = s.restrict (Y p) := funext fun i ↦ by
      have hspec := (hstab (i.1 - Real.toNNReal p.1)).choose_spec.2
      dsimp only [Finset.restrict_def, Y_L, Y]; rw [delayedHeight_def, delayedHeight_def]
      split_ifs
      · rfl
      · exact ((hspec L ((Finset.le_sup (Finset.mem_attach s i)).trans hL) _ le_rfl).2.1).trans
          (naInfHeight_eq_of_stabilizes fun M' hM' ↦ (hspec M' hM' _ le_rfl).2.1).symm
    rw [mem_cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S, mem_cylinder (α := fun _ : ℝ≥0 ↦ ℕ) s S, hres]

/-- **Infinite-volume Penrose duality (`eq:duality_penrose` on `ℤ^d`)**: at any time `t : ℝ≥0`,
`f(t, 0)` started from `flatInfProfile d` equals in distribution the delayed next-arrival
supremum started from `nextArrivalSurface intLatticeNeighbors (seedInfProfile d)`. -/
theorem identDistrib_bdInfHeightAt_delayed (d : ℕ) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ bdInfHeightAt d (flatInfProfile d) t ω 0)
      (delayedHeight
        (naInfHeight d (nextArrivalSurface intLatticeNeighbors (seedInfProfile d))) t)
      (latticeClockMeasure d) ((expMeasure 1).prod (latticeClockMeasure d)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (identDistrib_bdInfHeightAt_naInfHeight d t).trans
    ((identDistrib_naInfHeight_delayed d).comp
      (measurable_pi_apply t : Measurable fun f : ℝ≥0 → ℕ ↦ f t))

end InfiniteDuality

end Papers.arxiv_2609_24056
