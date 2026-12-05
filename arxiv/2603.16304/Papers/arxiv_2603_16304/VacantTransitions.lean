module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Concentration
public import Papers.arxiv_2603_16304.HoleProbabilities

/-!
# Transition Probabilities and Stationary Mass of Vacant Configurations

Formalizes Section 4.2 and Corollary 4.2
of Beck-Tiefenbach & Kaiser (`arXiv:2603.16304`), proved under standard Lean axioms:

1. **Transition probabilities to vacant configurations (`cor_hole_transitions_from_full`,
   `cor_hole_transitions_vacant_ne`, `cor_hole_transitions_vacant_self`, `cor_hole_transitions`)**:
   computes `P_n(𝟙_{C_n}, 𝟙_{C_n} - δ_i) = 1 / (3 * n)`,
   `P_n(𝟙_{C_n} - δ_j, 𝟙_{C_n} - δ_i) = 1 / (3 * n)` for `i ≠ j`, and
   `P_n(𝟙_{C_n} - δ_i, 𝟙_{C_n} - δ_i) = (n - 1) / (3 * n)` on `C_n = [[1, n]]`.
2. **Stationary probabilities of vacant configurations (`prop_vacant_stat`)**: solves the
   stationary balance equation at `𝟙_{C_n} - δ_v` for any invariant probability measure `μ` of
   `sandpileKernel` on `C_n`, proving that `μ` is uniform on the single-vacancy configurations
   with mass `μ({𝟙_{C_n} - δ_v}) = 1 / (2 * (n + 1))` for every `v ∈ C_n`.

## Main declarations

* `cor_hole_transitions_from_full`: transition probability from `𝟙_{C_n}` to `𝟙_{C_n} - δ_i`.
* `cor_hole_transitions_vacant_ne`: transition probability from `𝟙_{C_n} - δ_j` to `𝟙_{C_n} - δ_i`
  for `i ≠ j`.
* `cor_hole_transitions_vacant_self`: self-transition probability of `𝟙_{C_n} - δ_i`.
* `cor_hole_transitions`: combined statement of all three transition probability formulas.
* `prop_vacant_stat`: exact stationary mass `1 / (2 * (n + 1))` of `𝟙_{C_n} - δ_v`.

## Source correspondence

* `paper.tex`:
  * Section 4.1, Corollary 4.2: `cor_hole_transitions_from_full`,
    `cor_hole_transitions_vacant_ne`, `cor_hole_transitions_vacant_self`, `cor_hole_transitions`.
  * Section 4.2, Proposition 4.3:
    `prop_vacant_stat`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Transition Probabilities to Vacant Configurations -/

section VacantTransitions

private theorem le_pred_of_lt_site' {a b : ℤ} {x j : IntervalSite a b} (hxj : x.1 < j.1) :
    a ≤ j.1 - 1 := by
  have hx := (Finset.mem_Icc.mp x.2).1
  omega

private theorem pred_le_of_site' {a b : ℤ} (j : IntervalSite a b) : j.1 - 1 ≤ b := by
  have hj := (Finset.mem_Icc.mp j.2).2
  omega

private theorem le_succ_of_site' {a b : ℤ} (j : IntervalSite a b) : a ≤ j.1 + 1 := by
  have hj := (Finset.mem_Icc.mp j.2).1
  omega

private theorem succ_le_of_lt_site' {a b : ℤ} {j x : IntervalSite a b} (hjx : j.1 < x.1) :
    j.1 + 1 ≤ b := by
  have hx := (Finset.mem_Icc.mp x.2).2
  omega

private theorem sum_intervalSite_toNat_Icc {n : ℕ} (f : ℕ → ℝ) :
    ∑ x : IntervalSite 1 (n : ℤ), f x.1.toNat = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun x _ ↦ x.1.toNat) ?_ ?_ ?_ ?_
  · intro x _
    have hx := Finset.mem_Icc.mp x.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x₁ _ x₂ _ heq
    have h1 := Finset.mem_Icc.mp x₁.2
    have h2 := Finset.mem_Icc.mp x₂.2
    exact Subtype.ext (by omega)
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact ⟨⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _,
      Int.toNat_natCast k⟩
  · intro _ _; rfl

private theorem sum_intervalSite_lt_Icc {n : ℕ} (j : IntervalSite 1 (n : ℤ)) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < j.1), f x.1.toNat =
      ∑ k ∈ Finset.Icc 1 (j.1.toNat - 1), f k := by
  refine Finset.sum_bij (fun x _ ↦ x.1.toNat) ?_ ?_ ?_ ?_
  · intro x hx
    have hx1 := Finset.mem_Icc.mp x.2
    have hx2 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x₁ _ x₂ _ heq
    have h1 := Finset.mem_Icc.mp x₁.2
    have h2 := Finset.mem_Icc.mp x₂.2
    exact Subtype.ext (by omega)
  · intro k hk
    have hj := Finset.mem_Icc.mp j.2
    have hk' := Finset.mem_Icc.mp hk
    refine ⟨⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, Int.toNat_natCast k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro _ _; rfl

private theorem sum_intervalSite_gt_Icc {n : ℕ} (j : IntervalSite 1 (n : ℤ)) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ j.1 < x.1),
        f (x.1.toNat - j.1.toNat) =
      ∑ k ∈ Finset.Icc 1 (n - j.1.toNat), f k := by
  refine Finset.sum_bij (fun x _ ↦ x.1.toNat - j.1.toNat) ?_ ?_ ?_ ?_
  · intro x hx
    have hx1 := Finset.mem_Icc.mp x.2
    have hx2 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := Finset.mem_Icc.mp x₁.2
    have h2 := Finset.mem_Icc.mp x₂.2
    have hf1 := (Finset.mem_filter.mp hx₁).2
    have hf2 := (Finset.mem_filter.mp hx₂).2
    exact Subtype.ext (by omega)
  · intro k hk
    have hj := Finset.mem_Icc.mp j.2
    have hk' := Finset.mem_Icc.mp hk
    refine ⟨⟨j.1 + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · dsimp; omega
  · intro _ _; rfl

/-- Transition probability from `fullStable 1 n` to `vacantStable 1 n i.1` on `C_n` equals
`1 / (3 * n)`. -/
theorem cor_hole_transitions_from_full {n : ℕ} (hn : 1 ≤ n) (i : IntervalSite 1 (n : ℤ)) :
    transProb n hn (fullStable 1 (n : ℤ)) (vacantStable 1 (n : ℤ) i.1) =
      1 / (3 * (n : ℝ)) := by
  rw [transProb_eq_avg]
  simp only [fullStable_val, vacantStable_val]
  have hi_icc := Finset.mem_Icc.mp i.2
  have hcongr :
      ∑ x : IntervalSite 1 (n : ℤ),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
        ∑ x : IntervalSite 1 (n : ℤ), holeProb n i.1.toNat x.1.toNat := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := Finset.mem_Icc.mp x.2
    rw [stackMeasure_real_hole_eq_holeProb (by omega : (1 : ℤ) ≤ n) x i]
    have hlen : ((n : ℤ) - 1 + 1).toNat = n := by omega
    have hidx_i : (i.1 - 1 + 1).toNat = i.1.toNat := by omega
    have hidx_x : (x.1 - 1 + 1).toNat = x.1.toNat := by omega
    rw [hlen, hidx_i, hidx_x]
  have hhole_sum :
      ∑ k ∈ Finset.Icc 1 n, holeProb n i.1.toNat k =
        (∑ k ∈ Finset.Icc 1 n, sgrBoth n k) / (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    exact prop_hole_uniformity_div hn hk'.1 hk'.2 (by omega) (by omega)
  rw [hcongr, sum_intervalSite_toNat_Icc, hhole_sum, sum_sgrBoth]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private theorem stackMeasure_real_vacant_add_delta_eq_ne_vacant {n : ℕ}
    (j i : IntervalSite 1 (n : ℤ)) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) j.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} = 0 := by
  have hempty :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) j.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [stabilizeConfig_vacant_add_delta_eq j ω]
    exact fullConfig_ne_fullConfig_sub_delta i
  rw [hempty, measureReal_empty]

private theorem stackMeasure_real_vacant_add_delta_lt_eq_vacant_of_lt {n : ℕ}
    {j i x : IntervalSite 1 (n : ℤ)} (hxj : x.1 < j.1) (hij : i.1 < j.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
      holeProb (j.1.toNat - 1) i.1.toNat x.1.toNat := by
  have hx_icc := Finset.mem_Icc.mp x.2
  have hi_icc := Finset.mem_Icc.mp i.2
  have h1j : (1 : ℤ) ≤ j.1 - 1 := le_pred_of_lt_site' hxj
  have hjn : j.1 - 1 ≤ (n : ℤ) := pred_le_of_site' j
  let x' : IntervalSite 1 (j.1 - 1) := ⟨x.1, Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩⟩
  let i' : IntervalSite 1 (j.1 - 1) := ⟨i.1, Finset.mem_Icc.mpr ⟨hi_icc.1, by omega⟩⟩
  set η_sub : Config 1 (j.1 - 1) := fullConfig 1 (j.1 - 1) + deltaConfig 1 (j.1 - 1) x.1
  set E_sub : Set (StackSpace 1 (j.1 - 1)) :=
    {ω' | stabilizeConfig 1 (j.1 - 1) η_sub ω' =
      fullConfig 1 (j.1 - 1) - deltaConfig 1 (j.1 - 1) i.1}
  have hE_meas : MeasurableSet E_sub := measurableSet_holeEvent 1 (j.1 - 1) x.1 i.1
  have hmp : MeasurePreserving (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn)
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (j.1 - 1)) :=
    ⟨measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn,
      map_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn) ⁻¹' E_sub := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig 1 (j.1 - 1) h1j η_sub)] with ω hstab'
    exact stabilizeConfig_vacant_add_delta_lt_eq_vacant_iff hxj hij ω hstab'
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn) hE_meas,
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_hole_eq_holeProb h1j x' i']
  have hlen : (j.1 - 1 - 1 + 1).toNat = j.1.toNat - 1 := by omega
  have hidx_i : (i'.1 - 1 + 1).toNat = i.1.toNat := by dsimp [i']; omega
  have hidx_x : (x'.1 - 1 + 1).toNat = x.1.toNat := by dsimp [x']; omega
  rw [hlen, hidx_i, hidx_x]

private theorem stackMeasure_real_vacant_add_delta_gt_eq_vacant_of_lt {n : ℕ}
    {j i x : IntervalSite 1 (n : ℤ)} (hjx : j.1 < x.1) (hij : i.1 < j.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} = 0 := by
  have h1j : (1 : ℤ) ≤ j.1 + 1 := le_succ_of_site' j
  have hjn : j.1 + 1 ≤ (n : ℤ) := succ_le_of_lt_site' hjx
  set η_sub : Config (j.1 + 1) (n : ℤ) :=
    fullConfig (j.1 + 1) (n : ℤ) + deltaConfig (j.1 + 1) (n : ℤ) x.1
  have hmp : MeasurePreserving (restrictStack h1j (le_rfl : (n : ℤ) ≤ n))
      (stackMeasure 1 (n : ℤ)) (stackMeasure (j.1 + 1) (n : ℤ)) :=
    ⟨measurable_restrictStack h1j (le_rfl : (n : ℤ) ≤ n),
      map_restrictStack h1j (le_rfl : (n : ℤ) ≤ n)⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =ᵐ[stackMeasure 1 (n : ℤ)]
      (∅ : Set (StackSpace 1 (n : ℤ))) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig (j.1 + 1) (n : ℤ) hjn η_sub)] with ω hstab'
    exact ⟨fun h ↦
      absurd h (stabilizeConfig_vacant_add_delta_gt_ne_vacant_of_lt hjx hij ω hstab'),
      fun h ↦ False.elim h⟩
  rw [measureReal_def, measure_congr hae, measure_empty, ENNReal.toReal_zero]

private theorem stackMeasure_real_vacant_add_delta_lt_eq_vacant_of_gt {n : ℕ}
    {j i x : IntervalSite 1 (n : ℤ)} (hxj : x.1 < j.1) (hji : j.1 < i.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} = 0 := by
  have h1j : (1 : ℤ) ≤ j.1 - 1 := le_pred_of_lt_site' hxj
  have hjn : j.1 - 1 ≤ (n : ℤ) := pred_le_of_site' j
  set η_sub : Config 1 (j.1 - 1) := fullConfig 1 (j.1 - 1) + deltaConfig 1 (j.1 - 1) x.1
  have hmp : MeasurePreserving (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn)
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (j.1 - 1)) :=
    ⟨measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn,
      map_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =ᵐ[stackMeasure 1 (n : ℤ)]
      (∅ : Set (StackSpace 1 (n : ℤ))) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig 1 (j.1 - 1) h1j η_sub)] with ω hstab'
    exact ⟨fun h ↦
      absurd h (stabilizeConfig_vacant_add_delta_lt_ne_vacant_of_gt hxj hji ω hstab'),
      fun h ↦ False.elim h⟩
  rw [measureReal_def, measure_congr hae, measure_empty, ENNReal.toReal_zero]

private theorem stackMeasure_real_vacant_add_delta_gt_eq_vacant_of_gt {n : ℕ}
    {j i x : IntervalSite 1 (n : ℤ)} (hjx : j.1 < x.1) (hji : j.1 < i.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
      holeProb (n - j.1.toNat) (i.1.toNat - j.1.toNat) (x.1.toNat - j.1.toNat) := by
  have hx_icc := Finset.mem_Icc.mp x.2
  have hi_icc := Finset.mem_Icc.mp i.2
  have h1j : (1 : ℤ) ≤ j.1 + 1 := le_succ_of_site' j
  have hjn : j.1 + 1 ≤ (n : ℤ) := succ_le_of_lt_site' hjx
  let x' : IntervalSite (j.1 + 1) (n : ℤ) := ⟨x.1, Finset.mem_Icc.mpr ⟨by omega, hx_icc.2⟩⟩
  let i' : IntervalSite (j.1 + 1) (n : ℤ) := ⟨i.1, Finset.mem_Icc.mpr ⟨by omega, hi_icc.2⟩⟩
  set η_sub : Config (j.1 + 1) (n : ℤ) :=
    fullConfig (j.1 + 1) (n : ℤ) + deltaConfig (j.1 + 1) (n : ℤ) x.1
  set E_sub : Set (StackSpace (j.1 + 1) (n : ℤ)) :=
    {ω' | stabilizeConfig (j.1 + 1) (n : ℤ) η_sub ω' =
      fullConfig (j.1 + 1) (n : ℤ) - deltaConfig (j.1 + 1) (n : ℤ) i.1}
  have hE_meas : MeasurableSet E_sub := measurableSet_holeEvent (j.1 + 1) (n : ℤ) x.1 i.1
  have hmp : MeasurePreserving (restrictStack h1j (le_rfl : (n : ℤ) ≤ n))
      (stackMeasure 1 (n : ℤ)) (stackMeasure (j.1 + 1) (n : ℤ)) :=
    ⟨measurable_restrictStack h1j (le_rfl : (n : ℤ) ≤ n),
      map_restrictStack h1j (le_rfl : (n : ℤ) ≤ n)⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack h1j (le_rfl : (n : ℤ) ≤ n)) ⁻¹' E_sub := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig (j.1 + 1) (n : ℤ) hjn η_sub)] with ω hstab'
    exact stabilizeConfig_vacant_add_delta_gt_eq_vacant_iff hjx hji ω hstab'
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack h1j (le_rfl : (n : ℤ) ≤ n)) hE_meas,
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_hole_eq_holeProb hjn x' i']
  have hlen : ((n : ℤ) - (j.1 + 1) + 1).toNat = n - j.1.toNat := by omega
  have hidx_i : (i'.1 - (j.1 + 1) + 1).toNat = i.1.toNat - j.1.toNat := by dsimp [i']; omega
  have hidx_x : (x'.1 - (j.1 + 1) + 1).toNat = x.1.toNat - j.1.toNat := by dsimp [x']; omega
  rw [hlen, hidx_i, hidx_x]

/-- Transition probability between distinct single-vacancy configurations `vacantStable 1 n j.1`
and `vacantStable 1 n i.1` (`i ≠ j`) on `C_n` equals `1 / (3 * n)`. -/
theorem cor_hole_transitions_vacant_ne {n : ℕ} (hn : 1 ≤ n)
    {i j : IntervalSite 1 (n : ℤ)} (hij : i ≠ j) :
    transProb n hn (vacantStable 1 (n : ℤ) j.1) (vacantStable 1 (n : ℤ) i.1) =
      1 / (3 * (n : ℝ)) := by
  rw [transProb_eq_avg]
  simp only [vacantStable_val]
  have hi_icc := Finset.mem_Icc.mp i.2
  have hj_icc := Finset.mem_Icc.mp j.2
  have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases lt_or_gt_of_ne hne_val with hilt | higt
  · have hsum_eq :
        ∑ x : IntervalSite 1 (n : ℤ),
            (stackMeasure 1 (n : ℤ)).real
              {ω | stabilizeConfig 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                  fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
          ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < j.1),
            holeProb (j.1.toNat - 1) i.1.toNat x.1.toNat := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < j.1)]
      have hzero :
          ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ ¬ x.1 < j.1),
              (stackMeasure 1 (n : ℤ)).real
                {ω | stabilizeConfig 1 (n : ℤ)
                  (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 +
                    deltaConfig 1 (n : ℤ) x.1) ω =
                    fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hge : j.1 ≤ x.1 := by
          have := (Finset.mem_filter.mp hx).2
          omega
        rcases eq_or_lt_of_le hge with hxeq | hxgt
        · have hsub : x = j := Subtype.ext hxeq.symm
          subst hsub
          exact stackMeasure_real_vacant_add_delta_eq_ne_vacant x i
        · exact stackMeasure_real_vacant_add_delta_gt_eq_vacant_of_lt hxgt hilt
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact stackMeasure_real_vacant_add_delta_lt_eq_vacant_of_lt (Finset.mem_filter.mp hx).2 hilt
    have hm1 : 1 ≤ j.1.toNat - 1 := by omega
    have hm_ne : ((j.1.toNat - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhole_sum :
        ∑ k ∈ Finset.Icc 1 (j.1.toNat - 1), holeProb (j.1.toNat - 1) i.1.toNat k =
          (∑ k ∈ Finset.Icc 1 (j.1.toNat - 1), sgrBoth (j.1.toNat - 1) k) /
            ((j.1.toNat - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      exact prop_hole_uniformity_div hm1 hk'.1 hk'.2 (by omega) (by omega)
    rw [hsum_eq, sum_intervalSite_lt_Icc j (holeProb (j.1.toNat - 1) i.1.toNat),
      hhole_sum, sum_sgrBoth]
    field_simp
  · have hsum_eq :
        ∑ x : IntervalSite 1 (n : ℤ),
            (stackMeasure 1 (n : ℤ)).real
              {ω | stabilizeConfig 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                  fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
          ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ j.1 < x.1),
            holeProb (n - j.1.toNat) (i.1.toNat - j.1.toNat) (x.1.toNat - j.1.toNat) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : IntervalSite 1 (n : ℤ) ↦ j.1 < x.1)]
      have hzero :
          ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ ¬ j.1 < x.1),
              (stackMeasure 1 (n : ℤ)).real
                {ω | stabilizeConfig 1 (n : ℤ)
                  (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 +
                    deltaConfig 1 (n : ℤ) x.1) ω =
                    fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hle : x.1 ≤ j.1 := by
          have := (Finset.mem_filter.mp hx).2
          omega
        rcases lt_or_eq_of_le hle with hxlt | hxeq
        · exact stackMeasure_real_vacant_add_delta_lt_eq_vacant_of_gt hxlt higt
        · have hsub : x = j := Subtype.ext hxeq
          subst hsub
          exact stackMeasure_real_vacant_add_delta_eq_ne_vacant x i
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact stackMeasure_real_vacant_add_delta_gt_eq_vacant_of_gt (Finset.mem_filter.mp hx).2 higt
    have hm1 : 1 ≤ n - j.1.toNat := by omega
    have hm_ne : ((n - j.1.toNat : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhole_sum :
        ∑ k ∈ Finset.Icc 1 (n - j.1.toNat),
            holeProb (n - j.1.toNat) (i.1.toNat - j.1.toNat) k =
          (∑ k ∈ Finset.Icc 1 (n - j.1.toNat), sgrBoth (n - j.1.toNat) k) /
            ((n - j.1.toNat : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      exact prop_hole_uniformity_div hm1 hk'.1 hk'.2 (by omega) (by omega)
    rw [hsum_eq,
      sum_intervalSite_gt_Icc j (holeProb (n - j.1.toNat) (i.1.toNat - j.1.toNat)),
      hhole_sum, sum_sgrBoth]
    field_simp

private theorem stackMeasure_real_vacant_add_delta_lt_eq_self {n : ℕ}
    {i x : IntervalSite 1 (n : ℤ)} (hxi : x.1 < i.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
      sgrLeft (i.1.toNat - 1) x.1.toNat := by
  have hx_icc := Finset.mem_Icc.mp x.2
  have h1i : (1 : ℤ) ≤ i.1 - 1 := le_pred_of_lt_site' hxi
  have hin : i.1 - 1 ≤ (n : ℤ) := pred_le_of_site' i
  set η_sub : Config 1 (i.1 - 1) := fullConfig 1 (i.1 - 1) + deltaConfig 1 (i.1 - 1) x.1
  set E_sub : Set (StackSpace 1 (i.1 - 1)) :=
    {ω' | stabilizeConfig 1 (i.1 - 1) η_sub ω' = fullConfig 1 (i.1 - 1) ∧
      leftExits h1i ω' (stabilizeOdom 1 (i.1 - 1) η_sub ω') = 1 ∧
      rightExits h1i ω' (stabilizeOdom 1 (i.1 - 1) η_sub ω') = 0}
  have hE_meas : MeasurableSet E_sub := measurableSet_sgrLeftEvent h1i x.1
  have hmp : MeasurePreserving (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hin)
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (i.1 - 1)) :=
    ⟨measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hin,
      map_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hin⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hin) ⁻¹' E_sub := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig 1 (i.1 - 1) h1i η_sub)] with ω hstab'
    exact stabilizeConfig_vacant_add_delta_lt_eq_self_iff hxi ω hstab'
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hin) hE_meas,
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_exits_eq_sgrLeft h1i hx_icc.1 (by omega)]
  have hlen : (i.1 - 1 - 1 + 1).toNat = i.1.toNat - 1 := by omega
  have hidx : (x.1 - 1 + 1).toNat = x.1.toNat := by omega
  rw [hlen, hidx]

private theorem stackMeasure_real_vacant_add_delta_gt_eq_self {n : ℕ}
    {i x : IntervalSite 1 (n : ℤ)} (hix : i.1 < x.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
      sgrRight (n - i.1.toNat) (x.1.toNat - i.1.toNat) := by
  have hi_icc := Finset.mem_Icc.mp i.2
  have hx_icc := Finset.mem_Icc.mp x.2
  have h1i : (1 : ℤ) ≤ i.1 + 1 := le_succ_of_site' i
  have hin : i.1 + 1 ≤ (n : ℤ) := succ_le_of_lt_site' hix
  let xSub : IntervalSite (i.1 + 1) (n : ℤ) :=
    ⟨x.1, Finset.mem_Icc.mpr ⟨by omega, hx_icc.2⟩⟩
  set η_sub : Config (i.1 + 1) (n : ℤ) :=
    fullConfig (i.1 + 1) (n : ℤ) + deltaConfig (i.1 + 1) (n : ℤ) x.1
  set E_sub : Set (StackSpace (i.1 + 1) (n : ℤ)) :=
    {ω' | stabilizeConfig (i.1 + 1) (n : ℤ) η_sub ω' = fullConfig (i.1 + 1) (n : ℤ) ∧
      leftExits hin ω' (stabilizeOdom (i.1 + 1) (n : ℤ) η_sub ω') = 0 ∧
      rightExits hin ω' (stabilizeOdom (i.1 + 1) (n : ℤ) η_sub ω') = 1}
  have hE_meas : MeasurableSet E_sub := measurableSet_sgrRightEvent hin x.1
  have hmp : MeasurePreserving (restrictStack h1i (le_rfl : (n : ℤ) ≤ n))
      (stackMeasure 1 (n : ℤ)) (stackMeasure (i.1 + 1) (n : ℤ)) :=
    ⟨measurable_restrictStack h1i (le_rfl : (n : ℤ) ≤ n),
      map_restrictStack h1i (le_rfl : (n : ℤ) ≤ n)⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack h1i (le_rfl : (n : ℤ) ≤ n)) ⁻¹' E_sub := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig (i.1 + 1) (n : ℤ) hin η_sub)] with ω hstab'
    have hiff := stabilizeConfig_vacant_add_delta_gt_eq_self_iff hix ω hstab'
    refine ⟨fun h ↦ ?_, fun h ↦ hiff.mpr h.2⟩
    obtain ⟨hL, hR⟩ := hiff.mp h
    have hfull : stabilizeConfig (i.1 + 1) (n : ℤ) η_sub
        (restrictStack h1i (le_rfl : (n : ℤ) ≤ n) ω) = fullConfig (i.1 + 1) (n : ℤ) := by
      rcases stabilize_full_add_delta_trichotomy hin xSub
          (restrictStack h1i (le_rfl : (n : ℤ) ≤ n) ω) hstab' with
        ⟨_, _, hη'⟩ | ⟨_, _, hη'⟩ | ⟨hL', _, _, _, _⟩
      · exact hη'
      · exact hη'
      · dsimp only [xSub, η_sub] at hL'
        omega
    exact ⟨hfull, hL, hR⟩
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack h1i (le_rfl : (n : ℤ) ≤ n)) hE_meas,
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_exits_eq_sgrRight hin (by omega) hx_icc.2]
  have hlen : ((n : ℤ) - (i.1 + 1) + 1).toNat = n - i.1.toNat := by omega
  have hidx : (x.1 - (i.1 + 1) + 1).toNat = x.1.toNat - i.1.toNat := by omega
  rw [hlen, hidx]

/-- Self-transition probability of `vacantStable 1 n i.1` on `C_n` equals `(n - 1) / (3 * n)`. -/
theorem cor_hole_transitions_vacant_self {n : ℕ} (hn : 1 ≤ n) (i : IntervalSite 1 (n : ℤ)) :
    transProb n hn (vacantStable 1 (n : ℤ) i.1) (vacantStable 1 (n : ℤ) i.1) =
      ((n : ℝ) - 1) / (3 * (n : ℝ)) := by
  rw [transProb_eq_avg]
  simp only [vacantStable_val]
  have hi_icc := Finset.mem_Icc.mp i.2
  have hpart :
      ∑ x : IntervalSite 1 (n : ℤ),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
        (∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < i.1),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1}) +
        (∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ i.1 < x.1),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1}) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < i.1)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ ¬ x.1 < i.1))
      (fun x : IntervalSite 1 (n : ℤ) ↦ i.1 < x.1)]
    have hfilt_gt :
        (Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ ¬ x.1 < i.1)).filter
            (fun x : IntervalSite 1 (n : ℤ) ↦ i.1 < x.1) =
          Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ i.1 < x.1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hfilt_eq :
        (Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ ¬ x.1 < i.1)).filter
            (fun x : IntervalSite 1 (n : ℤ) ↦ ¬ i.1 < x.1) = {i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff]
      omega
    rw [hfilt_gt, hfilt_eq, Finset.sum_singleton,
      stackMeasure_real_vacant_add_delta_eq_ne_vacant i i, add_zero]
  rw [hpart]
  have hlt_congr :
      ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < i.1),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
        ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ x.1 < i.1),
          sgrLeft (i.1.toNat - 1) x.1.toNat :=
    Finset.sum_congr rfl fun _ hx ↦
      stackMeasure_real_vacant_add_delta_lt_eq_self (Finset.mem_filter.mp hx).2
  have hgt_congr :
      ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ i.1 < x.1),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) i.1} =
        ∑ x ∈ Finset.univ.filter (fun x : IntervalSite 1 (n : ℤ) ↦ i.1 < x.1),
          sgrRight (n - i.1.toNat) (x.1.toNat - i.1.toNat) :=
    Finset.sum_congr rfl fun _ hx ↦
      stackMeasure_real_vacant_add_delta_gt_eq_self (Finset.mem_filter.mp hx).2
  rw [hlt_congr, hgt_congr,
    sum_intervalSite_lt_Icc i (sgrLeft (i.1.toNat - 1)),
    sum_intervalSite_gt_Icc i (sgrRight (n - i.1.toNat)),
    sum_sgrLeft, sum_sgrRight]
  have hsub1 : ((i.1.toNat - 1 : ℕ) : ℝ) = (i.1.toNat : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i.1.toNat), Nat.cast_one]
  have hsub2 : ((n - i.1.toNat : ℕ) : ℝ) = (n : ℝ) - (i.1.toNat : ℝ) :=
    Nat.cast_sub (by omega : i.1.toNat ≤ n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub1, hsub2]
  field_simp
  ring

/-- **Transition Probabilities to Vacant Configurations**: on `C_n`, `fullStable` transitions to
every single-vacancy configuration with probability `1 / (3 * n)`, distinct single-vacancy
configurations transition to each other with probability `1 / (3 * n)`, and each single-vacancy
configuration transitions to itself with probability `(n - 1) / (3 * n)`. -/
theorem cor_hole_transitions {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : IntervalSite 1 (n : ℤ),
      transProb n hn (fullStable 1 (n : ℤ)) (vacantStable 1 (n : ℤ) i.1) =
        1 / (3 * (n : ℝ))) ∧
    (∀ i j : IntervalSite 1 (n : ℤ), i ≠ j →
      transProb n hn (vacantStable 1 (n : ℤ) j.1) (vacantStable 1 (n : ℤ) i.1) =
        1 / (3 * (n : ℝ))) ∧
    (∀ i : IntervalSite 1 (n : ℤ),
      transProb n hn (vacantStable 1 (n : ℤ) i.1) (vacantStable 1 (n : ℤ) i.1) =
        ((n : ℝ) - 1) / (3 * (n : ℝ))) :=
  ⟨cor_hole_transitions_from_full hn,
   fun _ _ hij ↦ cor_hole_transitions_vacant_ne hn hij,
   cor_hole_transitions_vacant_self hn⟩

end VacantTransitions

/-! ### 2. Stationary Distribution on Vacant Configurations -/

section VacantStationary

/-- **Stationary Probabilities of Vacant Configurations**: any invariant probability measure `μ` of
the stochastic sandpile Markov chain on `C_n` (`1 ≤ n`) is uniform on the single-vacancy
configurations, assigning mass `1 / (2 * (n + 1))` to `vacantStable 1 n v.1` for every `v ∈ C_n`. -/
theorem prop_vacant_stat {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (StableConfig 1 (n : ℤ))) [IsProbabilityMeasure μ]
    (hμ : (sandpileKernel (by omega : (1 : ℤ) ≤ n)).Invariant μ)
    (v : IntervalSite 1 (n : ℤ)) :
    μ.real {vacantStable 1 (n : ℤ) v.1} = 1 / (2 * ((n : ℝ) + 1)) := by
  have hbal := invariant_balance_real (by omega : (1 : ℤ) ≤ n) hμ (vacantStable 1 (n : ℤ) v.1)
  have hfrom_full :
      (sandpileKernel (by omega : (1 : ℤ) ≤ n) (fullStable 1 (n : ℤ))).real
        {vacantStable 1 (n : ℤ) v.1} = 1 / (3 * (n : ℝ)) := by
    rw [← transProb_def n hn, cor_hole_transitions_from_full hn v]
  rw [hfrom_full] at hbal
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hbal
  have hself :
      (sandpileKernel (by omega : (1 : ℤ) ≤ n) (vacantStable 1 (n : ℤ) v.1)).real
        {vacantStable 1 (n : ℤ) v.1} = ((n : ℝ) - 1) / (3 * (n : ℝ)) := by
    rw [← transProb_def n hn, cor_hole_transitions_vacant_self hn v]
  have hne : ∀ j ∈ Finset.univ.erase v,
      (sandpileKernel (by omega : (1 : ℤ) ≤ n) (vacantStable 1 (n : ℤ) j.1)).real
        {vacantStable 1 (n : ℤ) v.1} = 1 / (3 * (n : ℝ)) := fun j hj ↦ by
    have hjv : v ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [← transProb_def n hn, cor_hole_transitions_vacant_ne hn hjv]
  rw [hself] at hbal
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hne j hj]] at hbal
  rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ v)] at hbal
  have hfull := prop_concentration_on_full hn μ hμ
  have hnorm := invariant_sum_recurrent_real (by omega : (1 : ℤ) ≤ n) hμ
  have hvac_sum :
      ∑ j : IntervalSite 1 (n : ℤ), μ.real {vacantStable 1 (n : ℤ) j.1} =
        1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := by
    linarith
  rw [hfull, hvac_sum] at hbal
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n1_ne : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcleared :
      3 * (n : ℝ) * (2 * ((n : ℝ) + 1)) * μ.real {vacantStable 1 (n : ℤ) v.1} =
        (((n : ℝ) + 1) + 1) + (((n : ℝ) + 1) - 1 - 2 * ((n : ℝ) + 1) *
          μ.real {vacantStable 1 (n : ℤ) v.1}) +
          ((n : ℝ) - 1) * (2 * ((n : ℝ) + 1)) * μ.real {vacantStable 1 (n : ℤ) v.1} := by
    have hmul := congrArg (fun t : ℝ ↦ 3 * (n : ℝ) * (2 * ((n : ℝ) + 1)) * t) hbal
    field_simp at hmul
    linarith
  have hlin :
      (2 * ((n : ℝ) + 1)) * ((2 * ((n : ℝ) + 1)) * μ.real {vacantStable 1 (n : ℤ) v.1}) =
        2 * ((n : ℝ) + 1) := by
    linarith
  have hinner : (2 * ((n : ℝ) + 1)) * μ.real {vacantStable 1 (n : ℤ) v.1} = 1 :=
    mul_left_cancel₀ h2n1_ne (by linarith)
  exact mul_left_cancel₀ h2n1_ne (hinner.trans (mul_one_div_cancel h2n1_ne).symm)

end VacantStationary

end Papers.arxiv_2603_16304
