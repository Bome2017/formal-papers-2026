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

public import Papers.arxiv_2603_16304.MarkovChain
public import Papers.arxiv_2603_16304.GamblersRuin

/-!
# Concentration on the Full Configuration

Formalizes Section 3.2 of Beck-Tiefenbach & Kaiser
(`arXiv:2603.16304`), proved under standard Lean axioms:

1. **Transition probabilities to the full configuration (`lemma_transition_to_full_vacant`,
   `lemma_transition_to_full_self`, `lemma_transition_to_full`)**: computes
   `P_n(𝟙_{C_n} - δ_j, 𝟙_{C_n}) = (n + 2) / (3 * n)` for every `j ∈ C_n` and
   `P_n(𝟙_{C_n}, 𝟙_{C_n}) = 2 / 3` by partitioning drop sites around the vacancy and applying the
   Sandpile Gambler's Ruin summation identities.
2. **Stationary probability of the full configuration (`prop_concentration_on_full`)**: solves the
   stationary balance equation at `𝟙_{C_n}` for any invariant probability measure `μ` of
   `sandpileKernel` on `C_n`, obtaining `μ({𝟙_{C_n}}) = 1 / 2 + 1 / (2 * (n + 1))`.

## Main declarations

* `lemma_transition_to_full_vacant`: transition probability from a single-vacancy configuration
  `𝟙_{C_n} - δ_j` to `𝟙_{C_n}`.
* `lemma_transition_to_full_self`: self-transition probability of `𝟙_{C_n}`.
* `lemma_transition_to_full`: combined statement of both transition probability formulas.
* `prop_concentration_on_full`: exact stationary mass `1 / 2 + 1 / (2 * (n + 1))` of `𝟙_{C_n}`.

## Source correspondence

* `paper.tex`:
  * Section 3.2, Lemma 3.2:
    `lemma_transition_to_full_vacant`, `lemma_transition_to_full_self`,
    `lemma_transition_to_full`.
  * Section 3.2, Proposition 3.3:
    `prop_concentration_on_full`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Transition Probabilities to the Full Configuration -/

section TransitionToFull

private theorem stackMeasure_real_vacant_add_delta_eq {n : ℕ} (j : IntervalSite 1 (n : ℤ)) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) j.1) ω =
          fullConfig 1 (n : ℤ)} = 1 := by
  have huniv :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) j.1) ω =
          fullConfig 1 (n : ℤ)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact stabilizeConfig_vacant_add_delta_eq j ω
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

private theorem stackMeasure_real_vacant_add_delta_lt {n : ℕ} {j x : IntervalSite 1 (n : ℤ)}
    (hxj : x.1 < j.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ)} =
      sgrRight (j.1.toNat - 1) x.1.toNat := by
  have hx_icc := Finset.mem_Icc.mp x.2
  have h1j : (1 : ℤ) ≤ j.1 - 1 := le_pred_of_lt_site hxj
  have hjn : j.1 - 1 ≤ (n : ℤ) := pred_le_of_site j
  set η_sub : Config 1 (j.1 - 1) := fullConfig 1 (j.1 - 1) + deltaConfig 1 (j.1 - 1) x.1
  set E_sub : Set (StackSpace 1 (j.1 - 1)) :=
    {ω' | stabilizeConfig 1 (j.1 - 1) η_sub ω' = fullConfig 1 (j.1 - 1) ∧
      leftExits h1j ω' (stabilizeOdom 1 (j.1 - 1) η_sub ω') = 0 ∧
      rightExits h1j ω' (stabilizeOdom 1 (j.1 - 1) η_sub ω') = 1}
  have hE_meas : MeasurableSet E_sub := measurableSet_sgrRightEvent h1j x.1
  have hmp : MeasurePreserving (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn)
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (j.1 - 1)) :=
    ⟨measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn,
      map_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn) ⁻¹' E_sub := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig 1 (j.1 - 1) h1j η_sub)] with ω hstab'
    have hiff1 := stabilizeConfig_vacant_add_delta_lt_eq_full_iff hxj ω hstab'
    have hiff2 := stabilizeConfig_vacant_add_delta_lt_eq_full_iff_exits hxj ω hstab'
    refine ⟨fun hfull ↦ ?_, fun hsub ↦ ?_⟩
    · exact ⟨(hiff1.mp hfull).1, (hiff2.mp hfull).1, (hiff2.mp hfull).2⟩
    · exact hiff2.mpr ⟨hsub.2.1, hsub.2.2⟩
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack (le_rfl : (1 : ℤ) ≤ 1) hjn) hE_meas,
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_exits_eq_sgrRight h1j hx_icc.1 (by omega)]
  have hlen : (j.1 - 1 - 1 + 1).toNat = j.1.toNat - 1 := by omega
  have hidx : (x.1 - 1 + 1).toNat = x.1.toNat := by omega
  rw [hlen, hidx]

private theorem stackMeasure_real_vacant_add_delta_gt {n : ℕ} {j x : IntervalSite 1 (n : ℤ)}
    (hjx : j.1 < x.1) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ)} =
      sgrLeft (n - j.1.toNat) (x.1.toNat - j.1.toNat) := by
  have hj_icc := Finset.mem_Icc.mp j.2
  have hx_icc := Finset.mem_Icc.mp x.2
  have h1j : (1 : ℤ) ≤ j.1 + 1 := le_succ_of_site j
  have hjn : j.1 + 1 ≤ (n : ℤ) := succ_le_of_lt_site hjx
  let x' : IntervalSite (j.1 + 1) (n : ℤ) := ⟨x.1, Finset.mem_Icc.mpr ⟨by omega, hx_icc.2⟩⟩
  set η_sub : Config (j.1 + 1) (n : ℤ) :=
    fullConfig (j.1 + 1) (n : ℤ) + deltaConfig (j.1 + 1) (n : ℤ) x.1
  set E_sub : Set (StackSpace (j.1 + 1) (n : ℤ)) :=
    {ω' | stabilizeConfig (j.1 + 1) (n : ℤ) η_sub ω' = fullConfig (j.1 + 1) (n : ℤ) ∧
      leftExits hjn ω' (stabilizeOdom (j.1 + 1) (n : ℤ) η_sub ω') = 1 ∧
      rightExits hjn ω' (stabilizeOdom (j.1 + 1) (n : ℤ) η_sub ω') = 0}
  have hE_meas : MeasurableSet E_sub := measurableSet_sgrLeftEvent hjn x.1
  have hmp : MeasurePreserving (restrictStack h1j (le_rfl : (n : ℤ) ≤ n))
      (stackMeasure 1 (n : ℤ)) (stackMeasure (j.1 + 1) (n : ℤ)) :=
    ⟨measurable_restrictStack h1j (le_rfl : (n : ℤ) ≤ n),
      map_restrictStack h1j (le_rfl : (n : ℤ) ≤ n)⟩
  have hae :
      {ω : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
          fullConfig 1 (n : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack h1j (le_rfl : (n : ℤ) ≤ n)) ⁻¹' E_sub := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig (j.1 + 1) (n : ℤ) hjn η_sub)] with ω hstab'
    have hiff := stabilizeConfig_vacant_add_delta_gt_eq_full_iff hjx ω hstab'
    refine ⟨fun hfull ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hL, hR⟩ := hiff.mp hfull
      have hfull' : stabilizeConfig (j.1 + 1) (n : ℤ) η_sub
          (restrictStack h1j (le_rfl : (n : ℤ) ≤ n) ω) = fullConfig (j.1 + 1) (n : ℤ) :=
        (stabilizeConfig_full_add_delta_eq_full_iff hjn x'
          (restrictStack h1j (le_rfl : (n : ℤ) ≤ n) ω) hstab').mpr (Or.inl ⟨hL, hR⟩)
      exact ⟨hfull', hL, hR⟩
    · exact hiff.mpr ⟨hsub.2.1, hsub.2.2⟩
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack h1j (le_rfl : (n : ℤ) ≤ n)) hE_meas,
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_exits_eq_sgrLeft hjn (by omega) hx_icc.2]
  have hlen : ((n : ℤ) - (j.1 + 1) + 1).toNat = n - j.1.toNat := by omega
  have hidx : (x.1 - (j.1 + 1) + 1).toNat = x.1.toNat - j.1.toNat := by omega
  rw [hlen, hidx]

private theorem sum_intervalSite_trichotomy {n : ℕ} (j : IntervalSite 1 (n : ℤ))
    (f : IntervalSite 1 (n : ℤ) → ℝ) :
    ∑ x : IntervalSite 1 (n : ℤ), f x =
      f j +
      ∑ x ∈ (Finset.univ : Finset (IntervalSite 1 (n : ℤ))).filter (fun x ↦ x.1 < j.1), f x +
      ∑ x ∈ (Finset.univ : Finset (IntervalSite 1 (n : ℤ))).filter (fun x ↦ j.1 < x.1), f x := by
  set S_lt : Finset (IntervalSite 1 (n : ℤ)) := Finset.univ.filter (fun x ↦ x.1 < j.1)
  set S_gt : Finset (IntervalSite 1 (n : ℤ)) := Finset.univ.filter (fun x ↦ j.1 < x.1)
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hj_notmem : j ∉ S_lt ∪ S_gt := by
    simp only [Finset.mem_union, S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have huniv : (Finset.univ : Finset (IntervalSite 1 (n : ℤ))) = insert j (S_lt ∪ S_gt) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S_lt, S_gt,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy x.1 j.1 with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr (Or.inr hgt)
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert hj_notmem, Finset.sum_union hdisj, add_assoc]

/-- Transition probability from any single-vacancy configuration `vacantStable 1 n j.1` to
`fullStable 1 n` on `C_n` equals `(n + 2) / (3 * n)`. -/
theorem lemma_transition_to_full_vacant {n : ℕ} (hn : 1 ≤ n) (j : IntervalSite 1 (n : ℤ)) :
    transProb n hn (vacantStable 1 (n : ℤ) j.1) (fullStable 1 (n : ℤ)) =
      ((n : ℝ) + 2) / (3 * (n : ℝ)) := by
  have hj_icc := Finset.mem_Icc.mp j.2
  rw [transProb_eq_avg]
  simp only [vacantStable_val, fullStable_val]
  rw [sum_intervalSite_trichotomy j, stackMeasure_real_vacant_add_delta_eq j]
  have hlt_sum :
      ∑ x ∈ (Finset.univ : Finset (IntervalSite 1 (n : ℤ))).filter (fun x ↦ x.1 < j.1),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ)} =
        ((j.1.toNat - 1 : ℕ) : ℝ) / 3 := by
    rw [← sum_sgrRight (j.1.toNat - 1)]
    refine Finset.sum_bij (fun x _ ↦ x.1.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      have hx_icc := Finset.mem_Icc.mp x.2
      have hxj := (Finset.mem_filter.mp hx).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Finset.mem_Icc.mp x₁.2
      have h2 := Finset.mem_Icc.mp x₂.2
      exact Subtype.ext (by omega)
    · intro i hi
      have hi_icc := Finset.mem_Icc.mp hi
      refine ⟨⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simp only [Int.toNat_natCast]
    · intro x hx
      exact stackMeasure_real_vacant_add_delta_lt (Finset.mem_filter.mp hx).2
  have hgt_sum :
      ∑ x ∈ (Finset.univ : Finset (IntervalSite 1 (n : ℤ))).filter (fun x ↦ j.1 < x.1),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) j.1 + deltaConfig 1 (n : ℤ) x.1) ω =
                fullConfig 1 (n : ℤ)} =
        ((n - j.1.toNat : ℕ) : ℝ) / 3 := by
    rw [← sum_sgrLeft (n - j.1.toNat)]
    refine Finset.sum_bij (fun x _ ↦ x.1.toNat - j.1.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      have hx_icc := Finset.mem_Icc.mp x.2
      have hjx := (Finset.mem_filter.mp hx).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      exact Subtype.ext (by omega)
    · intro i hi
      have hi_icc := Finset.mem_Icc.mp hi
      refine ⟨⟨((j.1.toNat + i : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simp only [Int.toNat_natCast, add_tsub_cancel_left]
    · intro x hx
      exact stackMeasure_real_vacant_add_delta_gt (Finset.mem_filter.mp hx).2
  rw [hlt_sum, hgt_sum]
  have hsub1 : ((j.1.toNat - 1 : ℕ) : ℝ) = (j.1.toNat : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j.1.toNat), Nat.cast_one]
  have hsub2 : ((n - j.1.toNat : ℕ) : ℝ) = (n : ℝ) - (j.1.toNat : ℝ) :=
    Nat.cast_sub (by omega : j.1.toNat ≤ n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub1, hsub2]
  field_simp
  ring

private theorem stackMeasure_real_full_add_delta_eq_full {n : ℕ} (x : IntervalSite 1 (n : ℤ)) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) x.1) ω = fullConfig 1 (n : ℤ)} =
      1 - sgrBoth n x.1.toNat := by
  have hx_icc := Finset.mem_Icc.mp x.2
  have hab : (1 : ℤ) ≤ n := by omega
  have hk1 : 1 ≤ x.1.toNat := by omega
  have hkn : x.1.toNat ≤ n := by omega
  have hcast : (x.1.toNat : ℤ) = x.1 := by omega
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (x.1.toNat : ℤ)
  set E_L : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0}
  set E_R : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1}
  have hdisj : Disjoint E_L E_R := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, hL1, _⟩ ⟨_, hL2, _⟩
    omega
  have hae :
      {ω : StackSpace 1 (n : ℤ) | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ)} =ᵐ[
        stackMeasure 1 (n : ℤ)] (E_L ∪ E_R) := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (n : ℤ) hab η₀] with ω hstab
    have hstab' : IsStable (stabilizeConfig 1 (n : ℤ)
        (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) x.1) ω) := by
      rwa [← hcast]
    refine ⟨fun hfull ↦ ?_, fun hU ↦ ?_⟩
    · have hfull' : stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) x.1) ω = fullConfig 1 (n : ℤ) := by
        rwa [← hcast]
      rcases (stabilizeConfig_full_add_delta_eq_full_iff hab x ω hstab').mp hfull' with
        ⟨hL, hR⟩ | ⟨hL, hR⟩
      · exact Or.inl ⟨hfull, by rwa [← hcast] at hL, by rwa [← hcast] at hR⟩
      · exact Or.inr ⟨hfull, by rwa [← hcast] at hL, by rwa [← hcast] at hR⟩
    · rcases hU with ⟨hfull, _, _⟩ | ⟨hfull, _, _⟩ <;> exact hfull
  have hprob :
      (stackMeasure 1 (n : ℤ)).real
        {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ)} =
        sgrLeft n x.1.toNat + sgrRight n x.1.toNat := by
    rw [measureReal_def, measure_congr hae, ← measureReal_def,
      measureReal_union hdisj (measurableSet_sgrRightEvent hab (x.1.toNat : ℤ)),
      sgrLeft_eq_of_mem hk1 hkn, sgrRight_eq_of_mem hk1 hkn]
  have hsub : sgrLeft n x.1.toNat + sgrRight n x.1.toNat = 1 - sgrBoth n x.1.toNat := by
    linarith [sgrLeft_add_sgrRight_add_sgrBoth hk1 hkn]
  simpa only [η₀, hcast] using hprob.trans hsub

/-- Self-transition probability of `fullStable 1 n` on `C_n` equals `2 / 3`. -/
theorem lemma_transition_to_full_self {n : ℕ} (hn : 1 ≤ n) :
    transProb n hn (fullStable 1 (n : ℤ)) (fullStable 1 (n : ℤ)) = 2 / 3 := by
  rw [transProb_eq_avg]
  simp only [fullStable_val]
  have hsum :
      ∑ x : IntervalSite 1 (n : ℤ),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) x.1) ω = fullConfig 1 (n : ℤ)} =
        ∑ i ∈ Finset.Icc 1 n, (1 - sgrBoth n i) := by
    refine Finset.sum_bij (fun x _ ↦ x.1.toNat) ?_ ?_ ?_ ?_
    · intro x _
      have hx_icc := Finset.mem_Icc.mp x.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x₁ _ x₂ _ heq
      have h1 := Finset.mem_Icc.mp x₁.2
      have h2 := Finset.mem_Icc.mp x₂.2
      exact Subtype.ext (by omega)
    · intro i hi
      have hi_icc := Finset.mem_Icc.mp hi
      exact ⟨⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _,
        Int.toNat_natCast i⟩
    · intro x _
      exact stackMeasure_real_full_add_delta_eq_full x
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    sum_sgrBoth]
  have hcard : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcard]
  field_simp
  ring

/-- **Transition Probabilities to the Full Configuration**: on `C_n`, every single-vacancy
configuration transitions to `fullStable` with probability `(n + 2) / (3 * n)`, and `fullStable`
transitions to itself with probability `2 / 3`. -/
theorem lemma_transition_to_full {n : ℕ} (hn : 1 ≤ n) :
    (∀ j : IntervalSite 1 (n : ℤ),
      transProb n hn (vacantStable 1 (n : ℤ) j.1) (fullStable 1 (n : ℤ)) =
        ((n : ℝ) + 2) / (3 * (n : ℝ))) ∧
    transProb n hn (fullStable 1 (n : ℤ)) (fullStable 1 (n : ℤ)) = 2 / 3 :=
  ⟨lemma_transition_to_full_vacant hn, lemma_transition_to_full_self hn⟩

end TransitionToFull

/-! ### 2. Stationary Probability of the Full Configuration -/

section ConcentrationOnFull

/-- **Stationary Probability of the Full Configuration**: any invariant probability measure `μ` of
the stochastic sandpile Markov chain on `C_n` (`1 ≤ n`) assigns mass
`1 / 2 + 1 / (2 * (n + 1))` to `fullStable 1 n`. -/
theorem prop_concentration_on_full {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (StableConfig 1 (n : ℤ))) [IsProbabilityMeasure μ]
    (hμ : (sandpileKernel (by omega : (1 : ℤ) ≤ n)).Invariant μ) :
    μ.real {fullStable 1 (n : ℤ)} = 1 / 2 + 1 / (2 * ((n : ℝ) + 1)) := by
  have hbal := invariant_balance_real (by omega : (1 : ℤ) ≤ n) hμ (fullStable 1 (n : ℤ))
  have hself :
      (sandpileKernel (by omega : (1 : ℤ) ≤ n) (fullStable 1 (n : ℤ))).real
        {fullStable 1 (n : ℤ)} = 2 / 3 := by
    rw [← transProb_def n hn, lemma_transition_to_full_self hn]
  have hvac : ∀ j : IntervalSite 1 (n : ℤ),
      (sandpileKernel (by omega : (1 : ℤ) ≤ n) (vacantStable 1 (n : ℤ) j.1)).real
        {fullStable 1 (n : ℤ)} = ((n : ℝ) + 2) / (3 * (n : ℝ)) := fun j ↦ by
    rw [← transProb_def n hn, lemma_transition_to_full_vacant hn j]
  simp_rw [hself, hvac] at hbal
  rw [← Finset.sum_mul] at hbal
  have hnorm := invariant_sum_recurrent_real (by omega : (1 : ℤ) ≤ n) hμ
  have hvac_sum :
      ∑ j : IntervalSite 1 (n : ℤ), μ.real {vacantStable 1 (n : ℤ) j.1} =
        1 - μ.real {fullStable 1 (n : ℤ)} := by
    linarith
  rw [hvac_sum] at hbal
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcleared : 3 * (n : ℝ) * μ.real {fullStable 1 (n : ℤ)} =
      2 * (n : ℝ) * μ.real {fullStable 1 (n : ℤ)} +
      (1 - μ.real {fullStable 1 (n : ℤ)}) * ((n : ℝ) + 2) := by
    have h3n := congrArg (fun t : ℝ ↦ 3 * (n : ℝ) * t) hbal
    field_simp at h3n
    linarith
  have hmul : (2 * ((n : ℝ) + 1)) * μ.real {fullStable 1 (n : ℤ)} = (n : ℝ) + 2 := by
    linarith
  have h2n1_ne : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hgoal_mul : (2 * ((n : ℝ) + 1)) * (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) = (n : ℝ) + 2 := by
    field_simp
    ring
  exact mul_left_cancel₀ h2n1_ne (hmul.trans hgoal_mul.symm)

end ConcentrationOnFull

end Papers.arxiv_2603_16304
