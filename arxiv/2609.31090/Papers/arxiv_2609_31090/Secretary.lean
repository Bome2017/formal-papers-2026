module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.OnlineModels
public import Papers.arxiv_2609_31090.NWaySeparator
public import Mathlib.Probability.UniformOn
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Order

/-!
# Selection Ambiguity: The Secretary Problem

This module formalizes Section 6 (`sections/secretary.tex`) of `arXiv:2609.31090v3` under standard
Lean axioms, proving that replacing full distributional knowledge by exact per-label moment
sequences reduces the optimal robust finite-horizon cardinal-value secretary success probability
to the classical rank-based secretary value `ProbabilityTheory.secretaryOptValue m` in both the
independent and the i.i.d. models, and converges to `e⁻¹` as `m → ∞`.

## Main declarations

* `Papers.arxiv_2609_31090.first_atom_concentration_bound`,
  `Papers.arxiv_2609_31090.first_atom_concentration`: uniform lower bound
  `1 - 2^N / B ≤ μ_h({B^h})` for `B ≥ 2^{N+1}` and `lim_{B → ∞} min_{h < N} μ_h({B^h}) = 1`.
* `Papers.arxiv_2609_31090.cardinalSecretarySuccessProb_uniformOn_eq`: exact finite-sum
  evaluation of `cardinalSecretarySuccessProb` under independent uniform sampling from `v '' H`.
* `Papers.arxiv_2609_31090.ramsey_erasure`: hypergraph Ramsey magnitude erasure on size-`k`
  subgrids of sufficiently large strictly increasing grids.
* `Papers.arxiv_2609_31090.full_secretary_success`: equality
  `optRobustSecretaryValue m = secretaryOptValue m` and
  `optRobustIIDSecretaryValue m = secretaryOptValue m` for every horizon `m ≥ 1`.
* `Papers.arxiv_2609_31090.secretary_asymptotic`: asymptotic convergence
  `lim_{m → ∞} optRobustSecretaryValue m = e⁻¹` and
  `lim_{m → ∞} optRobustIIDSecretaryValue m = e⁻¹`.

## Source correspondence

* `sections/secretary.tex` in `arXiv:2609.31090v3`.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

/-! ### First-Atom Concentration for the `N`-Way Separator -/

private lemma le_nwayExp_mul {N : ℕ} (hN : 2 ≤ N) (k : ℕ) : k ≤ nwayExp N (N * k) := by
  rcases k with _ | k
  · simp
  · have hsub := nwayExp_sub_le hN (N * (k + 1))
    have hmul : (N : ℤ) + ((k + 1 : ℕ) : ℤ) - 1 ≤ ((N * (k + 1) : ℕ) : ℤ) := by
      have hprod : 0 ≤ ((N : ℤ) - 1) * ((k : ℕ) : ℤ) :=
        mul_nonneg (by omega) (Nat.cast_nonneg k)
      push_cast
      nlinarith
    omega

private lemma nwayNormalizer_le_inv {N B : ℕ} (hN : 2 ≤ N) (hB : 2 ^ (N + 1) ≤ B) :
    nwayNormalizer B N ≤ (1 - (2 : ℝ) ^ N / (B : ℝ))⁻¹ := by
  have hB2 : 2 ≤ B := le_trans (Nat.le_self_pow (by omega : N + 1 ≠ 0) 2) hB
  have hB_pos : (0 : ℝ) < B := by positivity
  let q : ℝ := (2 : ℝ) ^ N / (B : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 := by
    have h2B : (2 : ℝ) ^ (N + 1) ≤ (B : ℝ) := by exact_mod_cast hB
    rw [pow_succ] at h2B
    dsimp only [q]
    rw [div_le_iff₀ hB_pos]
    linarith
  have hq1 : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  have hterm : ∀ k : ℕ, nwayCoeff B N (N * k) ≤ q ^ k := fun k ↦ by
    have hcb := (nwayCoeff_bounds hB2 hN (N * k)).2
    have hexp : (B : ℝ) ^ k ≤ (B : ℝ) ^ nwayExp N (N * k) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) (le_nwayExp_mul hN k)
    have hinv : ((B : ℝ) ^ nwayExp N (N * k))⁻¹ ≤ ((B : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (by positivity) hexp
    calc nwayCoeff B N (N * k)
        ≤ (2 : ℝ) ^ (N * k) * ((B : ℝ) ^ nwayExp N (N * k))⁻¹ := hcb
      _ ≤ (2 : ℝ) ^ (N * k) * ((B : ℝ) ^ k)⁻¹ := by gcongr
      _ = q ^ k := by
          dsimp only [q]
          rw [pow_mul, div_pow, div_eq_mul_inv]
  have hsum_q : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hsum_w : Summable (fun k : ℕ ↦ nwayCoeff B N (N * k)) :=
    Summable.of_nonneg_of_le (fun k ↦ nwayCoeff_nonneg B N (N * k)) hterm hsum_q
  rw [nwayNormalizer_eq_tsum_mul (by omega : 1 ≤ N)]
  exact (hsum_w.tsum_le_tsum hterm hsum_q).trans_eq (tsum_geometric_of_lt_one hq0 hq1)

/-- Quantitative first-atom concentration bound: for `N ≥ 2`, `B ≥ 2^{N+1}`, and every residue
class `h < N`, the `N`-way separator measure `μ_h` puts mass at least `1 - 2^N / B` on `{B^h}`. -/
theorem first_atom_concentration_bound {N B h : ℕ} (hN : 2 ≤ N) (hB : 2 ^ (N + 1) ≤ B)
    (hh : h < N) :
    1 - (2 : ℝ) ^ N / (B : ℝ) ≤ (nwayMeasure B N h).real {(B : ℝ) ^ h} := by
  have hB2 : 2 ≤ B := le_trans (Nat.le_self_pow (by omega : N + 1 ≠ 0) 2) hB
  have hB_pos : (0 : ℝ) < B := by positivity
  have hW_pos : 0 < nwayNormalizer B N := nwayNormalizer_pos hB2 hN
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ N / (B : ℝ) := by
    have h2B : (2 : ℝ) ^ (N + 1) ≤ (B : ℝ) := by exact_mod_cast hB
    rw [pow_succ] at h2B
    have hdiv : (2 : ℝ) ^ N / (B : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hB_pos]
      linarith
    linarith
  have hinv_le : 1 - (2 : ℝ) ^ N / (B : ℝ) ≤ (nwayNormalizer B N)⁻¹ := by
    simpa [inv_inv] using inv_anti₀ hW_pos (nwayNormalizer_le_inv hN hB)
  have hw_ge : 1 ≤ nwayCoeff B N h := one_le_nwayCoeff_of_lt hB2 hN hh
  rw [nwayMeasure_real_singleton hB2 hN hh h, nwayWeight_apply, ite_eq_left_iff.mpr
    (fun hne ↦ False.elim (hne (Nat.mod_eq_of_lt hh)))]
  rw [div_eq_mul_inv]
  exact hinv_le.trans (le_mul_of_one_le_left (inv_nonneg.mpr hW_pos.le) hw_ge)

/-- Uniform convergence `lim_{B → ∞} min_{0 ≤ h < N} μ_h({B^h}) = 1` for the `N`-way separator
distributions. -/
theorem first_atom_concentration {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto
      (fun B : ℕ ↦
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun h : Fin N ↦ (nwayMeasure B N h.1).real {(B : ℝ) ^ h.1}))
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun B : ℕ ↦ (1 : ℝ) - (2 : ℝ) ^ N / (B : ℝ))
      Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun B : ℕ ↦ (2 : ℝ) ^ N / (B : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 ^ (N + 1))] with B hB
    exact Finset.le_inf' _ _ fun h _ ↦ first_atom_concentration_bound hN hB h.2
  · filter_upwards [Filter.eventually_ge_atTop 2] with B hB
    have _ : IsProbabilityMeasure (nwayMeasure B N 0) :=
      (isNonnegDist_nwayMeasure hB hN (by omega : 0 < N)).isProbabilityMeasure
    exact (Finset.inf'_le (s := (Finset.univ : Finset (Fin N)))
      (f := fun h : Fin N ↦ (nwayMeasure B N h.1).real {(B : ℝ) ^ h.1})
      (Finset.mem_univ ⟨0, by omega⟩)).trans measureReal_le_one

/-! ### Multilinearity of Finite-Sum Product Measures and Uniform-on-Subgrid Bridge -/

private lemma pi_dirac_eq {m : ℕ} (y : Fin m → ℝ) :
    Measure.pi (fun i ↦ Measure.dirac (y i)) = Measure.dirac y := by
  refine Measure.pi_eq fun s hs ↦ ?_
  by_cases hy : ∀ i : Fin m, y i ∈ s i
  · have hy_pi : y ∈ Set.univ.pi s := fun i _ ↦ hy i
    rw [Measure.dirac_apply_of_mem hy_pi]
    exact (Finset.prod_eq_one fun i _ ↦ Measure.dirac_apply_of_mem (hy i)).symm
  · push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    have hy_not : y ∉ Set.univ.pi s := fun h ↦ hi₀ (h i₀ (Set.mem_univ i₀))
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hy_not]
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

private lemma integral_pi_finsetSum {ι : Type*} (H : Finset ι)
    (μ : ι → Measure ℝ) (hμ : ∀ h ∈ H, IsProbabilityMeasure (μ h))
    {w : ℝ} (hw : 0 ≤ w) (ψ₀ : Measure ℝ)
    (hψ₀ : ψ₀ = ∑ h ∈ H, ENNReal.ofReal w • μ h)
    (hprob₀ : IsProbabilityMeasure ψ₀) :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ ψ₀) =
        w ^ m * ∑ f : Fin m → H, ∫ x, g x ∂Measure.pi (fun i ↦ μ (f i).1)
  | 0, g, _, _ => by
      let f₀ : Fin 0 → H := fun i ↦ Fin.elim0 i
      have heq : (fun _ : Fin 0 ↦ ψ₀) = fun i : Fin 0 ↦ μ (f₀ i).1 :=
        funext fun i ↦ Fin.elim0 i
      rw [pow_zero, one_mul, Fintype.sum_eq_single f₀ fun f hf ↦
        False.elim (hf (funext fun i ↦ Fin.elim0 i)), heq]
  | m + 1, g, hg_meas, hg_bdd => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp₀ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ψ₀) 0).symm
      have hint₀ : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g (e.symm p))
          (ψ₀.prod (Measure.pi fun _ : Fin m ↦ ψ₀)) := by
        refine Integrable.of_bound (hg_meas.comp e.symm.measurable).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ ?_)
        simpa [Real.norm_eq_abs] using hg_bdd (e.symm p)
      let G : ℝ → ℝ := fun y₀ ↦
        ∫ y : Fin m → ℝ, g (e.symm (y₀, y)) ∂Measure.pi fun _ : Fin m ↦ ψ₀
      have hG_int : ∀ h : H, Integrable G (μ h.1) := fun h ↦ by
        have : IsProbabilityMeasure (μ h.1) := hμ h.1 h.2
        refine Integrable.integral_prod_left (Integrable.of_bound
          (hg_meas.comp e.symm.measurable).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ ?_))
        simpa [Real.norm_eq_abs] using hg_bdd (e.symm p)
      have hG_eq : ∀ y₀ : ℝ, G y₀ = w ^ m * ∑ f' : Fin m → H,
          ∫ y, g (e.symm (y₀, y)) ∂Measure.pi fun j ↦ μ (f' j).1 := fun y₀ ↦
        integral_pi_finsetSum H μ hμ hw ψ₀ hψ₀ hprob₀
          ((hg_meas.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id))
          (fun y ↦ hg_bdd (e.symm (y₀, y)))
      have hint_prod : ∀ (h : H) (f' : Fin m → H),
          Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g (e.symm p))
            ((μ h.1).prod (Measure.pi fun j ↦ μ (f' j).1)) := fun h f' ↦ by
        have : IsProbabilityMeasure (μ h.1) := hμ h.1 h.2
        have : ∀ j : Fin m, IsProbabilityMeasure (μ (f' j).1) := fun j ↦ hμ (f' j).1 (f' j).2
        refine Integrable.of_bound (hg_meas.comp e.symm.measurable).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ ?_)
        simpa [Real.norm_eq_abs] using hg_bdd (e.symm p)
      have hψ₀_sum : ψ₀ = ∑ h : H, ENNReal.ofReal w • μ h.1 :=
        hψ₀.trans (Finset.sum_coe_sort H (fun h ↦ ENNReal.ofReal w • μ h)).symm
      rw [← hmp₀.integral_comp' g, integral_prod _ hint₀]
      change ∫ y₀, G y₀ ∂ψ₀ = _
      rw [hψ₀_sum, integral_finsetSum_measure
        fun h _ ↦ (hG_int h).smul_measure ENNReal.ofReal_ne_top]
      have hterm : ∀ h : H, ∫ y₀, G y₀ ∂(ENNReal.ofReal w • μ h.1) =
          w ^ (m + 1) * ∑ f' : Fin m → H,
            ∫ x, g x ∂Measure.pi fun i ↦
              μ (Fin.insertNth (α := fun _ ↦ H) 0 h f' i).1 := fun h ↦ by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul]
        simp_rw [hG_eq]
        rw [integral_const_mul, integral_finsetSum Finset.univ
          fun f' _ ↦ by
            have : ∀ j : Fin m, IsProbabilityMeasure (μ (f' j).1) := fun j ↦ hμ _ (f' j).2
            exact (hint_prod h f').integral_prod_left]
        rw [← mul_assoc, ← pow_succ']
        congr 1
        refine Finset.sum_congr rfl fun f' _ ↦ ?_
        have : IsProbabilityMeasure (μ h.1) := hμ h.1 h.2
        have : ∀ j : Fin m, IsProbabilityMeasure (μ (f' j).1) := fun j ↦ hμ (f' j).1 (f' j).2
        let fIns : Fin (m + 1) → H := Fin.insertNth (α := fun _ ↦ H) 0 h f'
        have hprod_eq : (μ h.1).prod (Measure.pi fun j ↦ μ (f' j).1) =
            (μ (fIns 0).1).prod
              (Measure.pi fun j ↦ μ (fIns ((0 : Fin (m + 1)).succAbove j)).1) := by
          simp only [fIns, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have : ∀ i : Fin (m + 1), IsProbabilityMeasure (μ (fIns i).1) :=
          fun i ↦ hμ _ (fIns i).2
        have hmp_f := (measurePreserving_piFinSuccAbove
          (fun i ↦ μ (fIns i).1) 0).symm
        rw [← integral_prod _ (hint_prod h f'), hprod_eq, hmp_f.integral_comp' g]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      have hprod_sum :
          (∑ i : H, ∑ f' : Fin m → H,
            ∫ x, g x ∂Measure.pi fun k ↦ μ (Fin.insertNth (α := fun _ ↦ H) 0 i f' k).1) =
          ∑ p : H × (Fin m → H),
            ∫ x, g x ∂Measure.pi fun k ↦ μ (Fin.insertNthEquiv (fun _ ↦ H) 0 p k).1 :=
        (Fintype.sum_prod_type (fun p : H × (Fin m → H) ↦
          ∫ x, g x ∂Measure.pi fun k ↦ μ (Fin.insertNthEquiv (fun _ ↦ H) 0 p k).1)).symm
      rw [hprod_sum]
      exact Equiv.sum_comp (Fin.insertNthEquiv (fun _ ↦ H) 0)
        (fun f : Fin (m + 1) → H ↦ ∫ x, g x ∂Measure.pi fun i ↦ μ (f i).1)

private lemma uniformOn_image_eq {k N : ℕ} (hk : 1 ≤ k) {v : Fin N → ℝ} (hv : StrictMono v)
    {H : Finset (Fin N)} (hH : H.card = k) :
    uniformOn (v '' (H : Set (Fin N))) =
      ∑ h ∈ H, ENNReal.ofReal ((k : ℝ)⁻¹) • Measure.dirac (v h) := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcoe : (v '' (H : Set (Fin N))) = ((H.image v : Finset ℝ) : Set ℝ) := by
    simp [Finset.coe_image]
  have himg_card : (H.image v).card = k :=
    (Finset.card_image_of_injective H hv.injective).trans hH
  refine Measure.ext fun t ht ↦ ?_
  rw [hcoe, ← uniformOn_inter_self (H.image v).finite_toSet]
  have hinter : ((H.image v : Finset ℝ) : Set ℝ) ∩ t =
      (((H.image v).filter (· ∈ t) : Finset ℝ) : Set ℝ) := by
    ext x
    simp
  rw [hinter, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    himg_card]
  have hfilt_eq : (H.image v).filter (· ∈ t) = (H.filter (fun h ↦ v h ∈ t)).image v := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hy⟩
      exact ⟨a, ⟨ha, hy⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hy⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hy⟩
  rw [hfilt_eq, Finset.card_image_of_injective _ hv.injective]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht,
    Set.indicator_apply, Pi.one_apply]
  rw [← Finset.mul_sum, Finset.sum_boole, ENNReal.ofReal_inv_of_pos hk_pos,
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

/-- Exact finite-sum evaluation of `cardinalSecretarySuccessProb` when all `m` labeled values are
drawn independently and uniformly from `{v h | h ∈ H}` for a size-`k` subset `H` of a strictly
increasing grid `v`. -/
theorem cardinalSecretarySuccessProb_uniformOn_eq {m k N : ℕ} (hk : 1 ≤ k)
    {v : Fin N → ℝ} (hv : StrictMono v) {H : Finset (Fin N)} (hH : H.card = k)
    (π : CardinalSecretaryRule m) :
    cardinalSecretarySuccessProb π (fun _ ↦ uniformOn (v '' (H : Set (Fin N)))) =
      ((k : ℝ) ^ m)⁻¹ * ∑ f : Fin m → H, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) := by
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hprob₀ : IsProbabilityMeasure (uniformOn (v '' (H : Set (Fin N)))) :=
    isProbabilityMeasure_uniformOn (H.finite_toSet.image v) (hH_ne.to_set.image v)
  have hbdd : ∀ x : Fin m → ℝ, |cardinalSecretarySuccessOn π x| ≤ 1 := fun x ↦ by
    have hmem := cardinalSecretarySuccessOn_mem_Icc π x
    rw [abs_of_nonneg hmem.1]
    exact hmem.2
  rw [cardinalSecretarySuccessProb_apply,
    integral_pi_finsetSum H (fun h ↦ Measure.dirac (v h)) (fun _ _ ↦ inferInstance)
      (by positivity) _ (uniformOn_image_eq hk hv hH) hprob₀
      (cardinalSecretarySuccessOn_measurable π) hbdd,
    inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pi_dirac_eq (fun i ↦ v (f i).1),
    integral_dirac' _ _ (cardinalSecretarySuccessOn_measurable π).stronglyMeasurable]

/-! ### Ramsey Magnitude Erasure Lemma -/

private noncomputable def quantProb (M : ℕ) (p : ℝ) : Fin (M + 1) :=
  ⟨min M ⌊(M : ℝ) * p⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private noncomputable def dequantProb (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  (k.1 : ℝ) / (M : ℝ)

private lemma dequantProb_mem_Icc (M : ℕ) (hM : 1 ≤ M) (k : Fin (M + 1)) :
    dequantProb M k ∈ Icc 0 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨by dsimp only [dequantProb]; positivity, ?_⟩
  dsimp only [dequantProb]
  rw [div_le_one hM0]
  exact_mod_cast Nat.le_of_lt_succ k.2

private lemma abs_dequantProb_quantProb_sub_le {M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    (hp : p ∈ Icc 0 1) :
    |dequantProb M (quantProb M p) - p| ≤ (M : ℝ)⁻¹ := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hle_M : ⌊(M : ℝ) * p⌋₊ ≤ M := by
    exact_mod_cast (Nat.floor_le (mul_nonneg hM0.le hp.1)).trans
      (mul_le_of_le_one_right hM0.le hp.2)
  have hq : dequantProb M (quantProb M p) = (⌊(M : ℝ) * p⌋₊ : ℝ) / (M : ℝ) := by
    simp [dequantProb, quantProb, min_eq_right hle_M]
  rw [hq]
  have h1 : (⌊(M : ℝ) * p⌋₊ : ℝ) / (M : ℝ) ≤ p := by
    rw [div_le_iff₀ hM0, mul_comm p]
    exact Nat.floor_le (mul_nonneg hM0.le hp.1)
  have h2 : p - (⌊(M : ℝ) * p⌋₊ : ℝ) / (M : ℝ) ≤ (M : ℝ)⁻¹ := by
    rw [sub_le_iff_le_add]
    refine le_of_mul_le_mul_left ?_ hM0
    rw [mul_add, mul_inv_cancel₀ hM0.ne', mul_div_cancel₀ _ hM0.ne']
    linarith [Nat.lt_floor_add_one ((M : ℝ) * p)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  exact h2

private noncomputable def seqDpVal {m : ℕ} (a w : Fin m → ℝ) : ℕ → ℝ
  | k =>
      if hk : k < m then
        let t : Fin m := ⟨k, hk⟩
        a t * w t + (1 - a t) * seqDpVal a w (k + 1)
      else 0
termination_by k => m - k

private noncomputable def seqReachProb {m : ℕ} (a : Fin m → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ m then ∏ s : Fin k, (1 - a ⟨s.1, lt_of_lt_of_le s.2 hk⟩) else 0

private lemma seqReachProb_eq_filter_prod {m : ℕ} (a : Fin m → ℝ) (t : Fin m) :
    seqReachProb a t.1 = ∏ s ∈ Finset.univ.filter (· < t), (1 - a s) := by
  rw [seqReachProb, dite_eq_left (le_of_lt t.2)]
  refine Finset.prod_bij (fun (s : Fin t.1) _ ↦ (⟨s.1, lt_trans s.2 t.2⟩ : Fin m))
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma seqDpVal_invariant {m : ℕ} (a w : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    seqReachProb a k * seqDpVal a w k +
      ∑ s : Fin k, w ⟨s.1, lt_of_lt_of_le s.2 hk⟩ *
        ((∏ r ∈ Finset.univ.filter (· < ⟨s.1, lt_of_lt_of_le s.2 hk⟩), (1 - a r)) *
          a ⟨s.1, lt_of_lt_of_le s.2 hk⟩) =
      ∑ t : Fin m, w t * ((∏ r ∈ Finset.univ.filter (· < t), (1 - a r)) * a t) := by
  induction d : m - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    subst d
    rcases eq_or_lt_of_le hk with hkm | hlt
    · subst k
      have hdp : seqDpVal a w m = 0 := by rw [seqDpVal, dite_eq_right (lt_irrefl m)]
      simp only [hdp, mul_zero, zero_add]
    · have hk1 : k + 1 ≤ m := hlt
      have hrec := ih (m - (k + 1)) (by omega) (k + 1) hk1 rfl
      have hdp : seqDpVal a w k =
          a ⟨k, hlt⟩ * w ⟨k, hlt⟩ + (1 - a ⟨k, hlt⟩) * seqDpVal a w (k + 1) := by
        rw [seqDpVal, dite_eq_left hlt]
      have hreach : seqReachProb a (k + 1) = seqReachProb a k * (1 - a ⟨k, hlt⟩) := by
        rw [seqReachProb, dite_eq_left hk1, seqReachProb, dite_eq_left hk, Fin.prod_univ_castSucc]
        rfl
      have hsum : ∑ s : Fin (k + 1), w ⟨s.1, lt_of_lt_of_le s.2 hk1⟩ *
            ((∏ r ∈ Finset.univ.filter (· < ⟨s.1, lt_of_lt_of_le s.2 hk1⟩), (1 - a r)) *
              a ⟨s.1, lt_of_lt_of_le s.2 hk1⟩) =
          (∑ s : Fin k, w ⟨s.1, lt_of_lt_of_le s.2 hk⟩ *
            ((∏ r ∈ Finset.univ.filter (· < ⟨s.1, lt_of_lt_of_le s.2 hk⟩), (1 - a r)) *
              a ⟨s.1, lt_of_lt_of_le s.2 hk⟩)) +
            w ⟨k, hlt⟩ * (seqReachProb a k * a ⟨k, hlt⟩) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        simp only [Fin.val_last, ← seqReachProb_eq_filter_prod a ⟨k, hlt⟩]
      rw [← hrec, hsum, hdp, hreach]
      ring

private lemma seqDpVal_zero {m : ℕ} (a w : Fin m → ℝ) :
    seqDpVal a w 0 =
      ∑ t : Fin m, w t * ((∏ r ∈ Finset.univ.filter (· < t), (1 - a r)) * a t) := by
  have h := seqDpVal_invariant a w 0 (Nat.zero_le m)
  have h0 : seqReachProb a 0 = 1 := by simp [seqReachProb]
  simpa [h0] using h

private lemma seqDpVal_mem_Icc {m : ℕ} {a w : Fin m → ℝ} (ha : ∀ t, a t ∈ Icc 0 1)
    (hw : ∀ t, w t ∈ Icc 0 1) (k : ℕ) : seqDpVal a w k ∈ Icc 0 1 := by
  by_cases hk : k < m
  · have hnext := seqDpVal_mem_Icc ha hw (k + 1)
    have hdp : seqDpVal a w k =
        a ⟨k, hk⟩ * w ⟨k, hk⟩ + (1 - a ⟨k, hk⟩) * seqDpVal a w (k + 1) := by
      rw [seqDpVal, dite_eq_left hk]
    rw [hdp]
    have ha0 := (ha ⟨k, hk⟩).1
    have ha1 := (ha ⟨k, hk⟩).2
    have hw0 := (hw ⟨k, hk⟩).1
    have hw1 := (hw ⟨k, hk⟩).2
    have hn0 := hnext.1
    have hn1 := hnext.2
    exact ⟨by nlinarith, by nlinarith⟩
  · have hdp : seqDpVal a w k = 0 := by rw [seqDpVal, dite_eq_right hk]
    rw [hdp]
    exact ⟨le_rfl, zero_le_one⟩
termination_by m - k

private lemma abs_seqDpVal_sub_le {m : ℕ} {a b w : Fin m → ℝ} {δ : ℝ}
    (ha : ∀ t, a t ∈ Icc 0 1) (hb : ∀ t, b t ∈ Icc 0 1) (hw : ∀ t, w t ∈ Icc 0 1)
    (hdiff : ∀ t, |a t - b t| ≤ δ) {k : ℕ} (hk : k ≤ m) :
    |seqDpVal a w k - seqDpVal b w k| ≤ ((m - k : ℕ) : ℝ) * δ := by
  induction d : m - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    subst d
    rcases eq_or_lt_of_le hk with hkm | hlt
    · subst k
      have ha0 : seqDpVal a w m = 0 := by rw [seqDpVal, dite_eq_right (lt_irrefl m)]
      have hb0 : seqDpVal b w m = 0 := by rw [seqDpVal, dite_eq_right (lt_irrefl m)]
      simp [ha0, hb0]
    · have hrec := ih (m - (k + 1)) (by omega) (k := k + 1) hlt rfl
      have hpa : seqDpVal a w k =
          a ⟨k, hlt⟩ * w ⟨k, hlt⟩ + (1 - a ⟨k, hlt⟩) * seqDpVal a w (k + 1) := by
        rw [seqDpVal, dite_eq_left hlt]
      have hpb : seqDpVal b w k =
          b ⟨k, hlt⟩ * w ⟨k, hlt⟩ + (1 - b ⟨k, hlt⟩) * seqDpVal b w (k + 1) := by
        rw [seqDpVal, dite_eq_left hlt]
      have hid : seqDpVal a w k - seqDpVal b w k =
          (a ⟨k, hlt⟩ - b ⟨k, hlt⟩) * (w ⟨k, hlt⟩ - seqDpVal b w (k + 1)) +
            (1 - a ⟨k, hlt⟩) * (seqDpVal a w (k + 1) - seqDpVal b w (k + 1)) := by
        rw [hpa, hpb]
        ring
      have hwb : |w ⟨k, hlt⟩ - seqDpVal b w (k + 1)| ≤ 1 := by
        have hw0 := (hw ⟨k, hlt⟩).1
        have hw1 := (hw ⟨k, hlt⟩).2
        have hbmem := seqDpVal_mem_Icc hb hw (k + 1)
        exact abs_le.mpr ⟨by linarith [hbmem.2], by linarith [hbmem.1]⟩
      have h1a : |1 - a ⟨k, hlt⟩| ≤ 1 := by
        have ha0 := (ha ⟨k, hlt⟩).1
        have ha1 := (ha ⟨k, hlt⟩).2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hdiff ⟨k, hlt⟩)
      have hstep : |seqDpVal a w k - seqDpVal b w k| ≤
          δ + ((m - (k + 1) : ℕ) : ℝ) * δ := by
        calc |seqDpVal a w k - seqDpVal b w k|
            ≤ |(a ⟨k, hlt⟩ - b ⟨k, hlt⟩) * (w ⟨k, hlt⟩ - seqDpVal b w (k + 1))| +
                |(1 - a ⟨k, hlt⟩) * (seqDpVal a w (k + 1) - seqDpVal b w (k + 1))| := by
              rw [hid]; exact abs_add_le _ _
          _ = |a ⟨k, hlt⟩ - b ⟨k, hlt⟩| * |w ⟨k, hlt⟩ - seqDpVal b w (k + 1)| +
                |1 - a ⟨k, hlt⟩| * |seqDpVal a w (k + 1) - seqDpVal b w (k + 1)| := by
              rw [abs_mul, abs_mul]
          _ ≤ δ * 1 + 1 * (((m - (k + 1) : ℕ) : ℝ) * δ) :=
              add_le_add (mul_le_mul (hdiff ⟨k, hlt⟩) hwb (abs_nonneg _) hδ0)
                (mul_le_mul h1a hrec (abs_nonneg _) zero_le_one)
          _ = δ + ((m - (k + 1) : ℕ) : ℝ) * δ := by ring
      have hcast : ((m - k : ℕ) : ℝ) = ((m - (k + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m - k = m - (k + 1) + 1)
      rw [hcast]
      linarith

private lemma abs_stopSum_sub_le {m : ℕ} {a b w : Fin m → ℝ} {δ : ℝ}
    (ha : ∀ t, a t ∈ Icc 0 1) (hb : ∀ t, b t ∈ Icc 0 1) (hw : ∀ t, w t ∈ Icc 0 1)
    (hdiff : ∀ t, |a t - b t| ≤ δ) :
    |∑ t : Fin m, w t * ((∏ r ∈ Finset.univ.filter (· < t), (1 - a r)) * a t) -
      ∑ t : Fin m, w t * ((∏ r ∈ Finset.univ.filter (· < t), (1 - b r)) * b t)| ≤
      (m : ℝ) * δ := by
  simpa [seqDpVal_zero] using abs_seqDpVal_sub_le ha hb hw hdiff (Nat.zero_le m)

private abbrev SecColor (m M k : ℕ) : Type :=
  Equiv.Perm (Fin (k + 1)) × (Fin (k + 1) → Fin m) → Fin (M + 1)

private noncomputable def ramseyBound (k m M : ℕ) : ℕ → ℕ
  | 0 => k
  | j + 1 => Finset.hypergraphRamsey (j + 1) (fun _ : SecColor m M j ↦ ramseyBound k m M j)

private lemma exists_multi_mono_in {N k m M : ℕ}
    (c : (j : ℕ) → {e : Finset (Fin N) // e.card = j + 1} → SecColor m M j) :
    ∀ (d : ℕ) (S : Finset (Fin N)), ramseyBound k m M d ≤ S.card →
      ∃ H ⊆ S, H.card = k ∧
        ∀ j < d, ∃ col : SecColor m M j, Finset.IsUniformMono (j + 1) (c j) col H
  | 0, S, hS => by
      obtain ⟨H, hHS, hHcard⟩ := Finset.exists_subset_card_eq (by simpa [ramseyBound] using hS)
      exact ⟨H, hHS, hHcard, fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
  | d + 1, S, hS => by
      obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hS
      let f : Fin (ramseyBound k m M (d + 1)) ↪ Fin N := (S'.orderEmbOfFin hS'card).toEmbedding
      let c' : {e : Finset (Fin (ramseyBound k m M (d + 1))) // e.card = d + 1} →
          SecColor m M d := fun e ↦ c d ⟨e.1.map f, (Finset.card_map f).trans e.2⟩
      obtain ⟨col_d, A, hAcard, hAmono⟩ :=
        Finset.isHypergraphRamsey_iff.mp
          (Finset.isHypergraphRamsey_hypergraphRamsey (d + 1)
            (fun _ : SecColor m M d ↦ ramseyBound k m M d)) c'
      let T : Finset (Fin N) := A.map f
      have hTS' : T ⊆ S' := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.orderEmbOfFin_mem S' hS'card a
      have hTcard : T.card = ramseyBound k m M d := (Finset.card_map f).trans hAcard
      have hTmono : Finset.IsUniformMono (d + 1) (c d) col_d T := hAmono.of_map f
      obtain ⟨H, hHT, hHcard, hHmono⟩ := exists_multi_mono_in c d T hTcard.ge
      refine ⟨H, hHT.trans (hTS'.trans hS'S), hHcard, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjd | rfl
      · exact hHmono j hjd
      · exact ⟨col_d, hTmono.subset hHT⟩

private lemma card_nonInj_fin_fun_le {α : Type*} [DecidableEq α] (m k : ℕ) (hm : 1 ≤ m)
    (H : Finset α) (hH : H.card = k) :
    (Finset.univ.filter (fun f : Fin m → H ↦ ¬ Function.Injective f)).card ≤
      Nat.choose m 2 * k ^ (m - 1) := by
  rcases m with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    let Pairs : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)
    have hsub : Finset.univ.filter (fun f : Fin (n + 1) → H ↦ ¬ Function.Injective f) ⊆
        Pairs.biUnion (fun p ↦ Finset.univ.filter (fun f : Fin (n + 1) → H ↦ f p.1 = f p.2)) := by
      intro f hf
      have hnot : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_eq⟩⟩
      · exact False.elim (hab_ne heq)
      · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_eq.symm⟩⟩
    have hfiber : ∀ p ∈ Pairs,
        (Finset.univ.filter (fun f : Fin (n + 1) → H ↦ f p.1 = f p.2)).card = k ^ n := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
      have hbij : (Finset.univ : Finset (Fin n → H)).card =
          (Finset.univ.filter (fun f : Fin (n + 1) → H ↦ f p.1 = f p.2)).card := by
        refine Finset.card_bij (fun g _ ↦ p.2.insertNth (g q) g) ?_ ?_ ?_
        · intro g _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        · intro g₁ _ g₂ _ heq
          have hrem := congrArg (p.2.removeNth) heq
          simpa only [Fin.removeNth_insertNth] using hrem
        · intro f hf
          have hfeq : f p.1 = f p.2 := (Finset.mem_filter.mp hf).2
          refine ⟨p.2.removeNth f, Finset.mem_univ _, ?_⟩
          refine funext (p.2.forall_iff_succAbove.2 ⟨?_, fun r ↦ ?_⟩)
          · rw [Fin.insertNth_apply_same, Fin.removeNth_apply, hq, hfeq]
          · rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hH]
    have hpairs : Pairs.card = Nat.choose (n + 1) 2 := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      have hlt_card : ∀ b : Fin (n + 1),
          (∑ a : Fin (n + 1), if a < b then 1 else 0) = (b : ℕ) := fun b ↦ by
        have hbij : (Finset.univ.filter (fun a : Fin (n + 1) ↦ a < b)).card = b.1 := by
          rw [← Finset.card_fin b.1]
          refine (Finset.card_bij (fun (a : Fin b.1) _ ↦ (⟨a.1, lt_trans a.2 b.2⟩ : Fin (n + 1)))
            (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
            (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)).symm
        simpa [Finset.sum_boole] using hbij
      simp_rw [hlt_card]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j), Finset.sum_range_id, Nat.choose_two_right]
    calc (Finset.univ.filter (fun f : Fin (n + 1) → H ↦ ¬ Function.Injective f)).card
        ≤ (Pairs.biUnion (fun p ↦ Finset.univ.filter
            (fun f : Fin (n + 1) → H ↦ f p.1 = f p.2))).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Pairs,
            (Finset.univ.filter (fun f : Fin (n + 1) → H ↦ f p.1 = f p.2)).card :=
          Finset.card_biUnion_le
      _ = ∑ _p ∈ Pairs, k ^ n := Finset.sum_congr rfl hfiber
      _ = Pairs.card * k ^ n := by simp
      _ = Nat.choose (n + 1) 2 * k ^ n := by rw [hpairs]

private lemma ramsey_avg_subset {m M N : ℕ} (hm : 1 ≤ m) (hM1 : 1 ≤ M) {ε : ℝ}
    (hm_div_M : (m : ℝ) * (M : ℝ)⁻¹ ≤ ε) {v : Fin N → ℝ} (hv : StrictMono v)
    (π : CardinalSecretaryRule m)
    {c : (j : ℕ) → {e : Finset (Fin N) // e.card = j + 1} → SecColor m M j}
    (hc : ∀ (t : Fin m) (e : {e : Finset (Fin N) // e.card = t.1 + 1}) p,
      c t.1 e p = quantProb M
        (π.stopProb t (fun s ↦ (p.2 s, v (e.1.orderEmbOfFin e.2 (p.1 s))))))
    {H : Finset (Fin N)} (col : (t : Fin m) → SecColor m M t.1)
    (hcol : ∀ t : Fin m, Finset.IsUniformMono (t.1 + 1) (c t.1) (col t) H)
    {S : Finset (Fin N)} (hSH : S ⊆ H) (hS : S.card = m) :
    ∑ β : Equiv.Perm (Fin m),
      cardinalSecretarySuccessOn π (fun i ↦ v (S.orderEmbOfFin hS (β i))) ≤
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (secretaryOptValue m + ε) := by
  let u : Fin m ↪o Fin N := S.orderEmbOfFin hS
  let rankRule : Equiv.Perm (Fin m) → RankSecretaryRule m := fun σ ↦
    { stopProb := fun t τ ↦
        dequantProb M (col t (τ.symm, fun s : Fin (t.1 + 1) ↦ σ ⟨s.1, lt_of_lt_of_le s.2 t.2⟩))
      stopProb_mem_Icc := fun _ _ ↦ dequantProb_mem_Icc M hM1 _ }
  let K : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hK_pos : 0 < K := by positivity
  have hcouple : ∀ β σ : Equiv.Perm (Fin m),
      (∑ t : Fin m, if (∀ j : Fin m, v (u (β j)) ≤ v (u (β (σ t)))) then
          secretaryStopProbAt π σ (fun i ↦ v (u (β i))) t else 0) ≤
        (∑ t : Fin m, if (∀ j : Fin m, (β * σ) j ≤ (β * σ) t) then
          rankSecretaryStopProbAt (rankRule σ) (β * σ) t else 0) + ε := by
    intro β σ
    let xβ : Fin m → ℝ := fun i ↦ v (u (β i))
    let γ : Equiv.Perm (Fin m) := β * σ
    let a : Fin m → ℝ := fun t ↦ π.stopProb t (secretaryHistory m t σ xβ)
    let b : Fin m → ℝ := fun t ↦ (rankRule σ).stopProb t (relativeOrderPrefix t γ)
    let w : Fin m → ℝ := fun t ↦ if (∀ j : Fin m, γ j ≤ γ t) then 1 else 0
    have hw_eq : ∀ t : Fin m, (∀ j : Fin m, xβ j ≤ xβ (σ t)) ↔ ∀ j : Fin m, γ j ≤ γ t := by
      intro t
      have hvu : StrictMono (fun i : Fin m ↦ v (u i)) := hv.comp u.strictMono
      simp only [xβ, γ, Equiv.Perm.mul_apply]
      constructor
      · intro h j
        exact hvu.le_iff_le.mp (h (σ j))
      · intro h j
        exact hvu.le_iff_le.mpr (by simpa only [Equiv.apply_symm_apply] using h (σ.symm j))
    have hdiff : ∀ t : Fin m, |a t - b t| ≤ (M : ℝ)⁻¹ := by
      intro t
      let τ : Equiv.Perm (Fin (t.1 + 1)) := relativeOrderPrefix t γ
      let p : Fin (t.1 + 1) → Fin m := secretaryPrefix t γ
      have hp_inj : Function.Injective p := fun s₁ s₂ h ↦ by
        dsimp only [p] at h
        rw [secretaryPrefix_apply, secretaryPrefix_apply] at h
        have h' : (⟨s₁.1, lt_of_lt_of_le s₁.2 t.2⟩ : Fin m) =
            ⟨s₂.1, lt_of_lt_of_le s₂.2 t.2⟩ := γ.injective h
        exact Fin.ext (Fin.mk.inj_iff.mp h')
      let f : Fin (t.1 + 1) → Fin N := fun s ↦ u (p s)
      have hf_inj : Function.Injective f := u.strictMono.injective.comp hp_inj
      let e : Finset (Fin N) := Finset.univ.image f
      have he_card : e.card = t.1 + 1 :=
        (Finset.card_image_of_injective Finset.univ hf_inj).trans (Finset.card_fin (t.1 + 1))
      have he_sub : e ⊆ H := fun z hz ↦ by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
        exact hSH (Finset.orderEmbOfFin_mem S hS (p s))
      let g : Fin (t.1 + 1) → Fin N := fun r ↦ f (τ r)
      have hg_mono : StrictMono g := by
        have hptau_mono : Monotone (p ∘ τ) := by
          simpa [τ, relativeOrderPrefix_def] using Tuple.monotone_sort p
        have hptau_strict : StrictMono (p ∘ τ) :=
          hptau_mono.strictMono_of_injective (hp_inj.comp τ.injective)
        exact u.strictMono.comp hptau_strict
      have hg_eq : g = e.orderEmbOfFin he_card :=
        Finset.orderEmbOfFin_unique he_card
          (fun r ↦ Finset.mem_image_of_mem f (Finset.mem_univ (τ r))) hg_mono
      have hemb_apply : ∀ s : Fin (t.1 + 1), e.orderEmbOfFin he_card (τ.symm s) = f s := by
        intro s
        have h := congrFun hg_eq (τ.symm s)
        simpa [g] using h.symm
      have hcol_eq : col t (τ.symm, fun s : Fin (t.1 + 1) ↦ σ ⟨s.1, lt_of_lt_of_le s.2 t.2⟩) =
          quantProb M (a t) := by
        have hmono := Finset.isUniformMono_iff.mp (hcol t) e he_card he_sub
        have hc_eq := congrFun hmono
          (τ.symm, fun s : Fin (t.1 + 1) ↦ σ ⟨s.1, lt_of_lt_of_le s.2 t.2⟩)
        rw [← hc_eq, hc t ⟨e, he_card⟩]
        congr 2
        ext s
        · simp [secretaryHistory_apply]
        · simp only [secretaryHistory_apply, hemb_apply s, f, p, secretaryPrefix_apply, xβ, γ,
            Equiv.Perm.mul_apply]
      have hb_eq : b t = dequantProb M (quantProb M (a t)) := by
        simp only [b, rankRule]
        rw [hcol_eq]
      rw [hb_eq, abs_sub_comm]
      exact abs_dequantProb_quantProb_sub_le hM1 (π.stopProb_mem_Icc t _)
    have ha_mem : ∀ t, a t ∈ Icc 0 1 := fun t ↦ π.stopProb_mem_Icc t _
    have hb_mem : ∀ t, b t ∈ Icc 0 1 := fun t ↦ (rankRule σ).stopProb_mem_Icc t _
    have hw_mem : ∀ t, w t ∈ Icc 0 1 := fun t ↦ by
      dsimp only [w]
      split_ifs <;> simp
    have hstop := abs_stopSum_sub_le ha_mem hb_mem hw_mem hdiff
    have hleft :
        (∑ t : Fin m, if (∀ j : Fin m, v (u (β j)) ≤ v (u (β (σ t)))) then
            secretaryStopProbAt π σ xβ t else 0) =
          ∑ t : Fin m, w t * ((∏ r ∈ Finset.univ.filter (· < t), (1 - a r)) * a t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hw_iff : (∀ j : Fin m, v (u (β j)) ≤ v (u (β (σ t)))) ↔
          ∀ j : Fin m, γ j ≤ γ t := hw_eq t
      dsimp only [w, a]
      rw [secretaryStopProbAt_apply]
      by_cases hcond : ∀ j : Fin m, γ j ≤ γ t
      · simp [hcond, hw_iff.mpr hcond, xβ]
      · have hcond' : ¬ ∀ j : Fin m, v (u (β j)) ≤ v (u (β (σ t))) :=
          fun h ↦ hcond (hw_iff.mp h)
        simp [hcond, hcond']
    have hright :
        (∑ t : Fin m, if (∀ j : Fin m, (β * σ) j ≤ (β * σ) t) then
            rankSecretaryStopProbAt (rankRule σ) (β * σ) t else 0) =
          ∑ t : Fin m, w t * ((∏ r ∈ Finset.univ.filter (· < t), (1 - b r)) * b t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [rankSecretaryStopProbAt_def]
      dsimp only [w, b, γ]
      split_ifs <;> ring
    rw [hleft, hright]
    have hle := (le_abs_self _).trans hstop
    linarith
  have hstep1 : ∀ β : Equiv.Perm (Fin m),
      cardinalSecretarySuccessOn π (fun i ↦ v (u (β i))) ≤
        K⁻¹ * ∑ σ : Equiv.Perm (Fin m),
          ((∑ t : Fin m, if (∀ j : Fin m, (β * σ) j ≤ (β * σ) t) then
            rankSecretaryStopProbAt (rankRule σ) (β * σ) t else 0) + ε) := fun β ↦ by
    rw [cardinalSecretarySuccessOn_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hK_pos.le)
    exact Finset.sum_le_sum fun σ _ ↦ hcouple β σ
  have havg : K⁻¹ * ∑ β : Equiv.Perm (Fin m),
      cardinalSecretarySuccessOn π (fun i ↦ v (u (β i))) ≤ secretaryOptValue m + ε := by
    calc K⁻¹ * ∑ β : Equiv.Perm (Fin m), cardinalSecretarySuccessOn π (fun i ↦ v (u (β i)))
        ≤ K⁻¹ * ∑ β : Equiv.Perm (Fin m), K⁻¹ * ∑ σ : Equiv.Perm (Fin m),
            ((∑ t : Fin m, if (∀ j : Fin m, (β * σ) j ≤ (β * σ) t) then
              rankSecretaryStopProbAt (rankRule σ) (β * σ) t else 0) + ε) := by
          gcongr with β
          exact hstep1 β
      _ = K⁻¹ * ∑ σ : Equiv.Perm (Fin m), (rankSecretaryWinProb (rankRule σ) + ε) := by
          have hcard_K : (Finset.univ : Finset (Equiv.Perm (Fin m))).card • ε = K * ε := by
            simp [K, nsmul_eq_mul]
          have hinner (β : Equiv.Perm (Fin m)) :
              K⁻¹ * ∑ σ : Equiv.Perm (Fin m),
                ((∑ t : Fin m, if (∀ j : Fin m, (β * σ) j ≤ (β * σ) t) then
                  rankSecretaryStopProbAt (rankRule σ) (β * σ) t else 0) + ε) =
              (K⁻¹ * ∑ σ : Equiv.Perm (Fin m),
                ∑ t : Fin m, if (∀ j : Fin m, (β * σ) j ≤ (β * σ) t) then
                  rankSecretaryStopProbAt (rankRule σ) (β * σ) t else 0) + ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_K, mul_add, ← mul_assoc,
              inv_mul_cancel₀ hK_pos.ne', one_mul]
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_K, mul_add, ← mul_assoc,
            inv_mul_cancel₀ hK_pos.ne', one_mul, ← Finset.mul_sum, Finset.sum_comm]
          conv_rhs =>
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_K, mul_add, ← mul_assoc,
              inv_mul_cancel₀ hK_pos.ne', one_mul]
          congr 1; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [rankSecretaryWinProb_def]
          dsimp only [K]
          congr 1
          exact Equiv.sum_comp (Equiv.mulRight σ) fun γ ↦ ∑ t : Fin m,
            if (∀ j : Fin m, γ j ≤ γ t) then
              rankSecretaryStopProbAt (rankRule σ) γ t else 0
      _ ≤ K⁻¹ * ∑ _σ : Equiv.Perm (Fin m), (secretaryOptValue m + ε) := by
          gcongr with σ
          exact rankSecretaryWinProb_le_secretaryOptValue hm (rankRule σ)
      _ = secretaryOptValue m + ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change K⁻¹ * (K * (secretaryOptValue m + ε)) = _
          rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
  exact (inv_mul_le_iff₀ hK_pos).mp havg

private lemma sum_inj_fin_fun_eq {m N : ℕ} {v : Fin N → ℝ} {H : Finset (Fin N)}
    (π : CardinalSecretaryRule m) :
    ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin m → H) → Prop),
        cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) =
      ∑ p : ↥(H.powersetCard m) × Equiv.Perm (Fin m),
        cardinalSecretarySuccessOn π
          (fun i ↦ v (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2 (p.2 i))) := by
  refine (Finset.sum_bij (s := Finset.univ)
    (t := Finset.univ.filter (Function.Injective : (Fin m → H) → Prop))
    (fun p _ i ↦ ⟨p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2 (p.2 i),
      (Finset.mem_powersetCard.mp p.1.2).1 (Finset.orderEmbOfFin_mem p.1.1 _ (p.2 i))⟩)
    ?_ ?_ ?_ ?_).symm
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij ↦ ?_⟩
    have hij' : (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2 (p.2 i)) =
        (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2 (p.2 j)) :=
      congrArg (fun z : H ↦ z.1) hij
    exact p.2.injective ((p.1.1.orderEmbOfFin _).injective hij')
  · rintro ⟨S₁, β₁⟩ _ ⟨S₂, β₂⟩ _ heq
    have himg (S : ↥(H.powersetCard m)) (β : Equiv.Perm (Fin m)) :
        Finset.univ.image (fun i ↦ S.1.orderEmbOfFin
          (Finset.mem_powersetCard.mp S.2).2 (β i)) = S.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S.1 _ (β i)
      · intro hx
        have hScard := (Finset.mem_powersetCard.mp S.2).2
        let j := (S.1.orderIsoOfFin hScard).symm ⟨x, hx⟩
        refine ⟨β.symm j, ?_⟩
        rw [Equiv.apply_symm_apply, ← Finset.coe_orderIsoOfFin_apply,
          OrderIso.apply_symm_apply]
    have hS_val : S₁.1 = S₂.1 := by
      calc S₁.1
          = Finset.univ.image (fun i ↦ S₁.1.orderEmbOfFin
              (Finset.mem_powersetCard.mp S₁.2).2 (β₁ i)) := (himg S₁ β₁).symm
        _ = Finset.univ.image (fun i ↦ S₂.1.orderEmbOfFin
              (Finset.mem_powersetCard.mp S₂.2).2 (β₂ i)) := by
            congr 1; funext i; exact congrArg (fun z : H ↦ z.1) (congrFun heq i)
        _ = S₂.1 := himg S₂ β₂
    have hS_eq : S₁ = S₂ := Subtype.ext hS_val
    subst hS_eq
    congr 1
    exact Equiv.ext fun i ↦
      (S₁.1.orderEmbOfFin _).injective (congrArg (fun z : H ↦ z.1) (congrFun heq i))
  · intro f hf
    have hf_inj : Function.Injective f := (Finset.mem_filter.mp hf).2
    let T : Finset (Fin N) := Finset.univ.image (fun i ↦ (f i).1)
    have hTH : T ⊆ H := fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (f i).2
    have hTcard : T.card = m :=
      (Finset.card_image_of_injective Finset.univ
        (Subtype.val_injective.comp hf_inj)).trans (Finset.card_fin m)
    let g : Fin m → T := fun i ↦ ⟨(f i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hg_inj : Function.Injective g := fun i j hij ↦
      hf_inj (Subtype.ext (congrArg (fun z : T ↦ z.1) hij))
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hTcard]⟩
    let β : Equiv.Perm (Fin m) :=
      (Equiv.ofBijective g hbij).trans (T.orderIsoOfFin hTcard).toEquiv.symm
    refine ⟨⟨⟨T, Finset.mem_powersetCard.mpr ⟨hTH, hTcard⟩⟩, β⟩, Finset.mem_univ _, ?_⟩
    funext i
    apply Subtype.ext
    change T.orderEmbOfFin hTcard (β i) = (f i).1
    rw [← Finset.coe_orderIsoOfFin_apply]
    change ((T.orderIsoOfFin hTcard) ((T.orderIsoOfFin hTcard).symm (g i))).1 = (f i).1
    rw [OrderIso.apply_symm_apply]
  · intro _ _
    rfl

/-- Hypergraph Ramsey magnitude-erasure lemma: for integers `k ≥ m ≥ 1` and tolerance `ε > 0`,
there exists `N₀ ≥ k` such that on every strictly increasing grid `v : Fin N → ℝ` (`N ≥ N₀`) and
every cardinal secretary rule `π`, some size-`k` subset `H` satisfies
`cardinalSecretarySuccessProb π (fun _ ↦ uniformOn (v '' H)) ≤ secretaryOptValue m + ε +`
`choose m 2 / k`. -/
theorem ramsey_erasure {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ N ≥ N₀, ∀ (v : Fin N → ℝ), StrictMono v →
      ∀ (π : CardinalSecretaryRule m), ∃ H : Finset (Fin N), H.card = k ∧
        cardinalSecretarySuccessProb π (fun _ ↦ uniformOn (v '' (H : Set (Fin N)))) ≤
          secretaryOptValue m + ε + (Nat.choose m 2 : ℝ) / (k : ℝ) := by
  let M : ℕ := Nat.ceil ((m : ℝ) / ε) + 1
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hm_div_M : (m : ℝ) * (M : ℝ)⁻¹ ≤ ε := by
    have hlt : (m : ℝ) / ε < (M : ℝ) := by
      have hceil : (m : ℝ) / ε ≤ (Nat.ceil ((m : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h1 : ((Nat.ceil ((m : ℝ) / ε) : ℝ)) + 1 = (M : ℝ) := by simp [M]
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  refine ⟨max k (ramseyBound k m M m), le_max_left _ _, fun N hN v hv π ↦ ?_⟩
  let c : (j : ℕ) → {e : Finset (Fin N) // e.card = j + 1} → SecColor m M j :=
    fun j e p ↦
      if hj : j < m then
        quantProb M (π.stopProb ⟨j, hj⟩ (fun s ↦ (p.2 s, v (e.1.orderEmbOfFin e.2 (p.1 s)))))
      else 0
  have hc : ∀ (t : Fin m) (e : {e : Finset (Fin N) // e.card = t.1 + 1}) p,
      c t.1 e p = quantProb M
        (π.stopProb t (fun s ↦ (p.2 s, v (e.1.orderEmbOfFin e.2 (p.1 s))))) := fun t e p ↦ by
    dsimp only [c]
    rw [dite_eq_left t.2]
  have hcard_univ : ramseyBound k m M m ≤ (Finset.univ : Finset (Fin N)).card := by
    simpa using (le_max_right k (ramseyBound k m M m)).trans hN
  obtain ⟨H, -, hHcard, hHmono⟩ := exists_multi_mono_in c m Finset.univ hcard_univ
  choose col hcol using fun t : Fin m ↦ hHmono t.1 t.2
  refine ⟨H, hHcard, ?_⟩
  have hk1 : 1 ≤ k := hm.trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [cardinalSecretarySuccessProb_uniformOn_eq hk1 hv hHcard π]
  let Inj : Finset (Fin m → H) := Finset.univ.filter Function.Injective
  let NonInj : Finset (Fin m → H) := Finset.univ.filter (fun f ↦ ¬ Function.Injective f)
  have hsplit_sum : (∑ f : Fin m → H, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1)) =
      (∑ f ∈ Inj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1)) +
        ∑ f ∈ NonInj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective
      (fun f : Fin m → H ↦ cardinalSecretarySuccessOn π (fun i ↦ v (f i).1))).symm
  have hopt_nn : 0 ≤ secretaryOptValue m + ε :=
    add_nonneg (secretaryOptValue_pos_of_one_le hm).le hε.le
  have hinj_le : (∑ f ∈ Inj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1)) ≤
      (k : ℝ) ^ m * (secretaryOptValue m + ε) := by
    rw [show Inj = Finset.univ.filter (Function.Injective : (Fin m → H) → Prop) from rfl,
      sum_inj_fin_fun_eq π, Fintype.sum_prod_type]
    calc ∑ S : ↥(H.powersetCard m), ∑ β : Equiv.Perm (Fin m),
          cardinalSecretarySuccessOn π
            (fun i ↦ v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 (β i)))
        ≤ ∑ _S : ↥(H.powersetCard m),
            (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (secretaryOptValue m + ε) :=
          Finset.sum_le_sum fun S _ ↦
            ramsey_avg_subset hm hM1 hm_div_M hv π hc col hcol
              (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2
      _ = ((Nat.choose k m * Nat.factorial m : ℕ) : ℝ) * (secretaryOptValue m + ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
            hHcard, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
          push_cast
          ring
      _ = ((Nat.descFactorial k m : ℕ) : ℝ) * (secretaryOptValue m + ε) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.choose k m)]
      _ ≤ (k : ℝ) ^ m * (secretaryOptValue m + ε) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow k m) hopt_nn
  have hnoninj_le : (∑ f ∈ NonInj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1)) ≤
      (Nat.choose m 2 : ℝ) * (k : ℝ) ^ (m - 1) := by
    calc ∑ f ∈ NonInj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1)
        ≤ ∑ _f ∈ NonInj, (1 : ℝ) :=
          Finset.sum_le_sum fun f _ ↦ (cardinalSecretarySuccessOn_mem_Icc π _).2
      _ = (NonInj.card : ℝ) := by simp
      _ ≤ (Nat.choose m 2 : ℝ) * (k : ℝ) ^ (m - 1) := by
          exact_mod_cast card_nonInj_fin_fun_le m k hm H hHcard
  have hdiv_noninj : ((k : ℝ) ^ m)⁻¹ * ((Nat.choose m 2 : ℝ) * (k : ℝ) ^ (m - 1)) =
      (Nat.choose m 2 : ℝ) / (k : ℝ) := by
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hkpow : (k : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hk_pos.ne'
    have hkpow_m : (k : ℝ) ^ m = (k : ℝ) ^ (m - 1) * (k : ℝ) := by
      conv_lhs => rw [← hm1, pow_succ]
    calc ((k : ℝ) ^ m)⁻¹ * ((Nat.choose m 2 : ℝ) * (k : ℝ) ^ (m - 1))
        = ((k : ℝ) ^ (m - 1) * (k : ℝ))⁻¹ * ((Nat.choose m 2 : ℝ) * (k : ℝ) ^ (m - 1)) := by
          rw [hkpow_m]
      _ = (k : ℝ)⁻¹ * (((k : ℝ) ^ (m - 1))⁻¹ * (k : ℝ) ^ (m - 1)) * (Nat.choose m 2 : ℝ) := by
          rw [mul_inv]
          ring
      _ = (Nat.choose m 2 : ℝ) / (k : ℝ) := by
          rw [inv_mul_cancel₀ hkpow, mul_one, div_eq_mul_inv, mul_comm]
  calc ((k : ℝ) ^ m)⁻¹ * ∑ f : Fin m → H, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1)
      = ((k : ℝ) ^ m)⁻¹ * ∑ f ∈ Inj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) +
          ((k : ℝ) ^ m)⁻¹ * ∑ f ∈ NonInj, cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) := by
        rw [hsplit_sum, mul_add]
    _ ≤ ((k : ℝ) ^ m)⁻¹ * ((k : ℝ) ^ m * (secretaryOptValue m + ε)) +
          ((k : ℝ) ^ m)⁻¹ * ((Nat.choose m 2 : ℝ) * (k : ℝ) ^ (m - 1)) := by
        gcongr
    _ = secretaryOptValue m + ε + (Nat.choose m 2 : ℝ) / (k : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk_pos.ne'), one_mul, hdiv_noninj]

/-! ### Full Robust Secretary Theorem (Independent & I.I.D.) and Asymptotic Value -/

private def histLex {m : ℕ} (t : Fin m) (h : Fin (t.1 + 1) → Fin m × ℝ) :
    Fin (t.1 + 1) → ℝ ×ₗ Fin m :=
  fun s ↦ toLex ((h s).2, (h s).1)

private lemma measurableSet_histLex_eq {m : ℕ} (t : Fin m) (τ : Equiv.Perm (Fin (t.1 + 1))) :
    MeasurableSet {h : Fin (t.1 + 1) → Fin m × ℝ | Tuple.sort (histLex t h) = τ} := by
  have hle_meas (a b : Fin (t.1 + 1)) :
      MeasurableSet {h : Fin (t.1 + 1) → Fin m × ℝ | histLex t h a ≤ histLex t h b} := by
    have heq : {h : Fin (t.1 + 1) → Fin m × ℝ | histLex t h a ≤ histLex t h b} =
        {h | (h a).2 < (h b).2} ∪
          ({h | (h a).2 = (h b).2} ∩ {h | (h a).1 ≤ (h b).1}) := by
      ext h
      simp [histLex, Prod.Lex.toLex_le_toLex]
    rw [heq]
    have ha1 : Measurable (fun h : Fin (t.1 + 1) → Fin m × ℝ ↦ (h a).1) :=
      measurable_fst.comp (measurable_pi_apply a)
    have hb1 : Measurable (fun h : Fin (t.1 + 1) → Fin m × ℝ ↦ (h b).1) :=
      measurable_fst.comp (measurable_pi_apply b)
    have ha2 : Measurable (fun h : Fin (t.1 + 1) → Fin m × ℝ ↦ (h a).2) :=
      measurable_snd.comp (measurable_pi_apply a)
    have hb2 : Measurable (fun h : Fin (t.1 + 1) → Fin m × ℝ ↦ (h b).2) :=
      measurable_snd.comp (measurable_pi_apply b)
    exact (measurableSet_lt ha2 hb2).union
      ((measurableSet_eq_fun ha2 hb2).inter (measurableSet_le ha1 hb1))
  have heq_meas (a b : Fin (t.1 + 1)) :
      MeasurableSet {h : Fin (t.1 + 1) → Fin m × ℝ | histLex t h a = histLex t h b} := by
    have hset : {h : Fin (t.1 + 1) → Fin m × ℝ | histLex t h a = histLex t h b} =
        {h | histLex t h a ≤ histLex t h b} ∩ {h | histLex t h b ≤ histLex t h a} := by
      ext h
      exact le_antisymm_iff
    rw [hset]
    exact (hle_meas a b).inter (hle_meas b a)
  have hchar : {h : Fin (t.1 + 1) → Fin m × ℝ | Tuple.sort (histLex t h) = τ} =
      (⋂ i : Fin (t.1 + 1), ⋂ j : Fin (t.1 + 1),
        if i ≤ j then {h | histLex t h (τ i) ≤ histLex t h (τ j)} else Set.univ) ∩
      (⋂ i : Fin (t.1 + 1), ⋂ j : Fin (t.1 + 1),
        if i ≤ j ∧ ¬ τ i ≤ τ j then
          ({h | histLex t h (τ i) = histLex t h (τ j)})ᶜ
        else Set.univ) := by
    ext h
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, eq_comm (a := Tuple.sort (histLex t h)),
      Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · split_ifs with hij
        · exact hmono hij
        · trivial
      · split_ifs with hij
        · intro heq
          exact hij.2 (hstab hij.1 heq)
        · trivial
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
      · have h' := h1 i j
        simpa [hij] using h'
      · by_contra hnot
        have h' := h2 i j
        simp [hij, hnot, heq] at h'
  rw [hchar]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  · split_ifs
    · exact hle_meas (τ i) (τ j)
    · exact MeasurableSet.univ
  · split_ifs
    · exact (heq_meas (τ i) (τ j)).compl
    · exact MeasurableSet.univ

private noncomputable def lexCardRule (m : ℕ) (rule : RankSecretaryRule m) :
    CardinalSecretaryRule m where
  stopProb t h := rule.stopProb t (Tuple.sort (histLex t h))
  measurable_stopProb t := by
    have hsum : (fun h : Fin (t.1 + 1) → Fin m × ℝ ↦
        rule.stopProb t (Tuple.sort (histLex t h))) =
        fun h ↦ ∑ τ : Equiv.Perm (Fin (t.1 + 1)),
          if Tuple.sort (histLex t h) = τ then rule.stopProb t τ else 0 := by
      ext h
      simp
    rw [hsum]
    exact Finset.measurable_sum _ fun τ _ ↦
      Measurable.ite (measurableSet_histLex_eq t τ) measurable_const measurable_const
  stopProb_mem_Icc t _ := rule.stopProb_mem_Icc t _

private lemma rankSecretaryWinProb_le_lexCardRule {m : ℕ} (rule : RankSecretaryRule m)
    (x : Fin m → ℝ) :
    rankSecretaryWinProb rule ≤ cardinalSecretarySuccessOn (lexCardRule m rule) x := by
  let lx : Fin m → ℝ ×ₗ Fin m := fun i ↦ toLex (x i, i)
  have hlx_inj : Function.Injective lx := fun i j hij ↦ (Prod.ext_iff.mp (toLex.injective hij)).2
  let γ₀ : Equiv.Perm (Fin m) := Tuple.sort lx
  let g : Fin m → ℝ ×ₗ Fin m := lx ∘ γ₀
  have hg_mono : StrictMono g :=
    (Tuple.monotone_sort lx).strictMono_of_injective (hlx_inj.comp γ₀.injective)
  rw [rankSecretaryWinProb_def, cardinalSecretarySuccessOn_apply]
  rw [← Equiv.sum_comp (Equiv.mulLeft γ₀.symm)
    (fun γ ↦ ∑ t : Fin m, if (∀ j : Fin m, γ j ≤ γ t) then
      rankSecretaryStopProbAt rule γ t else 0)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
    Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  have hhist : ∀ s : Fin m,
      Tuple.sort (histLex s (secretaryHistory m s σ x)) =
        relativeOrderPrefix s (g ∘ ⇑(γ₀.symm * σ)) := by
    intro s
    rw [relativeOrderPrefix_def]
    congr 1
    ext r
    simp [histLex, secretaryHistory_apply, secretaryPrefix_apply, g, lx]
  have hstop_eq : secretaryStopProbAt (lexCardRule m rule) σ x t =
      rankSecretaryStopProbAt rule (γ₀.symm * σ) t := by
    rw [secretaryStopProbAt_apply, ← rankSecretaryStopProbAt_comp_of_strictMono rule hg_mono
      (γ₀.symm * σ).injective t, rankSecretaryStopProbAt_def]
    simp only [lexCardRule, hhist]
  rw [hstop_eq]
  have hstop_nn : 0 ≤ rankSecretaryStopProbAt rule (γ₀.symm * σ) t := by
    rw [rankSecretaryStopProbAt_def]
    exact mul_nonneg
      (Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (rule.stopProb_mem_Icc s _).2)
      (rule.stopProb_mem_Icc t _).1
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    intro j
    have hle : (γ₀.symm * σ) (σ.symm j) ≤ (γ₀.symm * σ) t := h1 (σ.symm j)
    have hgle := hg_mono.monotone hle
    have h1' : lx j ≤ lx (σ t) := by
      simpa [g, Equiv.Perm.mul_apply] using hgle
    by_contra hlt
    push Not at hlt
    have hlt_lex : lx (σ t) < lx j := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
    exact not_lt_of_ge h1' hlt_lex
  · exact hstop_nn
  · exact le_rfl

private lemma full_secretary_lower {m : ℕ} (hm : 1 ≤ m) :
    secretaryOptValue m ≤ optRobustSecretaryValue m := by
  obtain ⟨rule, hrule⟩ := (isGreatest_rankSecretaryWinProb hm).1
  let pol : MomentBasedSecretaryPolicy m := fun _ ↦ lexCardRule m rule
  have hrob : secretaryOptValue m ≤ robustSecretaryGuarantee pol := by
    rw [robustSecretaryGuarantee_apply]
    refine le_csInf ⟨momentSecretarySuccessProb pol (fun _ ↦ Measure.dirac 0),
        _, isAdmissibleProductInstance_dirac_zero m, rfl⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have _ : IsProbabilityMeasure (Measure.pi ψ) := hψ.isProbabilityMeasure_pi
    have hprob : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦
      (isAdmissibleProductInstance_iff.mp hψ i).1.isProbabilityMeasure
    rw [momentSecretarySuccessProb_apply, cardinalSecretarySuccessProb_apply]
    have hpt : ∀ x : Fin m → ℝ, secretaryOptValue m ≤
        cardinalSecretarySuccessOn (lexCardRule m rule) x := fun x ↦
      hrule.symm.trans_le (rankSecretaryWinProb_le_lexCardRule rule x)
    calc secretaryOptValue m
        = ∫ _ : Fin m → ℝ, secretaryOptValue m ∂Measure.pi ψ := by simp
      _ ≤ ∫ x, cardinalSecretarySuccessOn (lexCardRule m rule) x ∂Measure.pi ψ :=
          integral_mono (integrable_const _)
            (integrable_cardinalSecretarySuccessOn_pi (lexCardRule m rule) hprob) hpt
  exact hrob.trans (robustSecretaryGuarantee_le_optRobustSecretaryValue pol)

private lemma cardinalSecretarySuccessProb_le_on_nway_tuple {m N B : ℕ} (hN : 2 ≤ N)
    (hB : 2 ^ (N + 1) ≤ B) (π : CardinalSecretaryRule m) (h : Fin m → Fin N) :
    cardinalSecretarySuccessProb π (fun i ↦ nwayMeasure B N (h i).1) ≤
      cardinalSecretarySuccessOn π (fun i ↦ (B : ℝ) ^ (h i).1) +
        (m : ℝ) * ((2 : ℝ) ^ N / (B : ℝ)) := by
  have hB2 : 2 ≤ B := le_trans (Nat.le_self_pow (by omega : N + 1 ≠ 0) 2) hB
  let x₀ : Fin m → ℝ := fun i ↦ (B : ℝ) ^ (h i).1
  let ψ : Fin m → Measure ℝ := fun i ↦ nwayMeasure B N (h i).1
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦
    (isNonnegDist_nwayMeasure hB2 hN (h i).2).isProbabilityMeasure
  have _ : IsProbabilityMeasure (Measure.pi ψ) := inferInstance
  have hcompl_le : (Measure.pi ψ).real ({x₀}ᶜ : Set (Fin m → ℝ)) ≤
      (m : ℝ) * ((2 : ℝ) ^ N / (B : ℝ)) := by
    let A : Fin m → Set (Fin m → ℝ) := fun i ↦
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) i ({x₀ i}ᶜ))
    have hsub : ({x₀}ᶜ : Set (Fin m → ℝ)) ⊆ ⋃ i : Fin m, A i := by
      intro x hx
      have hne : x ≠ x₀ := by simpa using hx
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      refine Set.mem_iUnion.mpr ⟨i, fun j _ ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hi
      · simp [Function.update_of_ne hji]
    have hmeasA : ∀ i : Fin m, (Measure.pi ψ).real (A i) = (ψ i).real ({x₀ i}ᶜ) := by
      intro i
      have _ : IsProbabilityMeasure (ψ i) := hprob i
      rw [measureReal_def, Measure.pi_pi, Finset.prod_eq_single i]
      · simp [measureReal_def]
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hcompl_i : ∀ i : Fin m, (ψ i).real ({x₀ i}ᶜ) ≤ (2 : ℝ) ^ N / (B : ℝ) := fun i ↦ by
      have _ : IsProbabilityMeasure (ψ i) := hprob i
      rw [measureReal_compl (measurableSet_singleton (x₀ i)),
        show (ψ i).real Set.univ = 1 by simp [measureReal_def]]
      linarith [first_atom_concentration_bound hN hB (h i).2]
    calc (Measure.pi ψ).real ({x₀}ᶜ : Set (Fin m → ℝ))
        ≤ (Measure.pi ψ).real (⋃ i : Fin m, A i) := measureReal_mono hsub
      _ ≤ ∑ i : Fin m, (Measure.pi ψ).real (A i) := measureReal_iUnion_fintype_le A
      _ = ∑ i : Fin m, (ψ i).real ({x₀ i}ᶜ) := Finset.sum_congr rfl fun i _ ↦ hmeasA i
      _ ≤ ∑ _i : Fin m, (2 : ℝ) ^ N / (B : ℝ) := Finset.sum_le_sum fun i _ ↦ hcompl_i i
      _ = (m : ℝ) * ((2 : ℝ) ^ N / (B : ℝ)) := by simp
  have hint := integrable_cardinalSecretarySuccessOn_pi π hprob
  have hs : MeasurableSet ({x₀} : Set (Fin m → ℝ)) := measurableSet_singleton x₀
  have hsplit : cardinalSecretarySuccessProb π ψ =
      (∫ x in ({x₀} : Set (Fin m → ℝ)), cardinalSecretarySuccessOn π x ∂Measure.pi ψ) +
        ∫ x in ({x₀} : Set (Fin m → ℝ))ᶜ, cardinalSecretarySuccessOn π x ∂Measure.pi ψ := by
    rw [cardinalSecretarySuccessProb_apply, integral_add_compl hs hint]
  have hmain : ∫ x in ({x₀} : Set (Fin m → ℝ)), cardinalSecretarySuccessOn π x ∂Measure.pi ψ ≤
      cardinalSecretarySuccessOn π x₀ := by
    rw [setIntegral_congr_fun hs (g := fun _ ↦ cardinalSecretarySuccessOn π x₀)
        fun x hx ↦ by rw [mem_singleton_iff.mp hx],
      setIntegral_const, smul_eq_mul, mul_comm]
    exact (mul_le_of_le_one_right (cardinalSecretarySuccessOn_mem_Icc π x₀).1
      measureReal_le_one)
  have herr : ∫ x in ({x₀} : Set (Fin m → ℝ))ᶜ, cardinalSecretarySuccessOn π x ∂Measure.pi ψ ≤
      (m : ℝ) * ((2 : ℝ) ^ N / (B : ℝ)) := by
    have hle1 := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)) hs.compl
      fun x _ ↦ (cardinalSecretarySuccessOn_mem_Icc π x).2
    have hconst : ∫ _ in ({x₀} : Set (Fin m → ℝ))ᶜ, (1 : ℝ) ∂Measure.pi ψ =
        (Measure.pi ψ).real ({x₀} : Set (Fin m → ℝ))ᶜ := by simp
    linarith
  linarith

private lemma nwayMixture_isAdmissible_and_momentSeq {k N B : ℕ} (hk : 1 ≤ k)
    (hB : 2 ≤ B) (hN : 2 ≤ N) {H : Finset (Fin N)} (hH : H.card = k) :
    let ψH : Measure ℝ := ∑ h ∈ H, ENNReal.ofReal ((k : ℝ)⁻¹) • nwayMeasure B N h.1
    IsProbabilityMeasure ψH ∧ IsAdmissibleIIDInstance ψH ∧
      momentSeq ψH = momentSeq (nwayMeasure B N 0) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let ψH : Measure ℝ := ∑ h ∈ H, ENNReal.ofReal ((k : ℝ)⁻¹) • nwayMeasure B N h.1
  have hprob_each : ∀ h ∈ H, IsProbabilityMeasure (nwayMeasure B N h.1) := fun h _ ↦
    (isNonnegDist_nwayMeasure hB hN h.2).isProbabilityMeasure
  have hprob_ψH : IsProbabilityMeasure ψH := by
    refine ⟨?_⟩
    simp only [ψH, sum_apply, smul_apply, smul_eq_mul]
    have h1 : ∀ h ∈ H, nwayMeasure B N h.1 Set.univ = 1 := fun h hh ↦ by
      have _ := hprob_each h hh
      exact measure_univ
    rw [Finset.sum_congr rfl fun h hh ↦ by rw [h1 h hh, mul_one]]
    rw [Finset.sum_const, hH, nsmul_eq_mul, ENNReal.ofReal_inv_of_pos hk_pos,
      ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top k)]
  have hnonneg_ψH : IsNonnegDist ψH := by
    refine isNonnegDist_iff.mpr ⟨hprob_ψH, ?_⟩
    simp only [ψH, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun h _ ↦ by
      rw [(isNonnegDist_nwayMeasure hB hN h.2).measure_Iio_zero, mul_zero]
  have hmom_ψH : HasAllMoments ψH := by
    refine hasAllMoments_iff.mpr fun t ↦ ?_
    refine integrable_finsetSum_measure.mpr fun h _ ↦ ?_
    exact ((hasAllMoments_nwayMeasure hB hN h.1).integrable_pow t).smul_measure
      ENNReal.ofReal_ne_top
  have hψH_mom : momentSeq ψH = momentSeq (nwayMeasure B N 0) := by
    funext t
    rw [momentSeq_eq_integral]
    simp only [ψH]
    rw [integral_finsetSum_measure fun h _ ↦
      ((hasAllMoments_nwayMeasure hB hN h.1).integrable_pow t).smul_measure ENNReal.ofReal_ne_top]
    have hterm : ∀ h ∈ H,
        ∫ x, x ^ t ∂(ENNReal.ofReal ((k : ℝ)⁻¹) • nwayMeasure B N h.1) =
          (k : ℝ)⁻¹ * momentSeq (nwayMeasure B N 0) t := fun h _ ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        ← momentSeq_eq_integral,
        (momentEquivalent_nwayMeasure hB hN h.2 (by omega : 0 < N)).momentSeq_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hH, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hk_pos.ne', one_mul]
  exact ⟨hprob_ψH, isAdmissibleIIDInstance_iff.mpr ⟨hnonneg_ψH, hmom_ψH⟩, hψH_mom⟩

private lemma full_secretary_iid_upper {m : ℕ} (hm : 1 ≤ m) :
    optRobustIIDSecretaryValue m ≤ secretaryOptValue m := by
  rw [optRobustIIDSecretaryValue_apply]
  refine csSup_le ⟨_, ⟨fun _ ↦ lexCardRule m (thresholdRankRule m 1), rfl⟩⟩ ?_
  rintro _ ⟨pol, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let k : ℕ := max m (Nat.ceil (3 * (Nat.choose m 2 : ℝ) / ε) + 1)
  have hm_k : m ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := hm.trans hm_k
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hchoose_le : (Nat.choose m 2 : ℝ) / (k : ℝ) ≤ ε / 3 := by
    have hceil_nat : Nat.ceil (3 * (Nat.choose m 2 : ℝ) / ε) ≤ k :=
      (Nat.le_succ _).trans (le_max_right _ _)
    have hceil : 3 * (Nat.choose m 2 : ℝ) / ε ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 3)]
    rw [div_le_iff₀ hε] at hceil
    linarith
  obtain ⟨N₀, _, hramsey⟩ := ramsey_erasure hm hm_k (by positivity : 0 < ε / 3)
  let N : ℕ := max 2 N₀
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNN₀ : N₀ ≤ N := le_max_right _ _
  let B : ℕ := max (2 ^ (N + 1)) (Nat.ceil ((3 * (m : ℝ) * (2 : ℝ) ^ N) / ε))
  have hB_pow : 2 ^ (N + 1) ≤ B := le_max_left _ _
  have hB2 : 2 ≤ B := le_trans (Nat.le_self_pow (by omega : N + 1 ≠ 0) 2) hB_pow
  have hB_pos : (0 : ℝ) < B := by positivity
  have hratio : (m : ℝ) * ((2 : ℝ) ^ N / (B : ℝ)) ≤ ε / 3 := by
    have hceil_nat : Nat.ceil ((3 * (m : ℝ) * (2 : ℝ) ^ N) / ε) ≤ B := le_max_right _ _
    have hceil : (3 * (m : ℝ) * (2 : ℝ) ^ N) / ε ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
    rw [div_le_iff₀ hε] at hceil
    rw [mul_div_assoc', div_le_div_iff₀ hB_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let mSeq : ℕ → ℝ := momentSeq (nwayMeasure B N 0)
  let π : CardinalSecretaryRule m := pol mSeq
  let v : Fin N → ℝ := fun j ↦ (B : ℝ) ^ j.1
  have hv_mono : StrictMono v := fun i j hij ↦
    pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < B)) hij
  obtain ⟨H, hHcard, hHprob⟩ := hramsey N hNN₀ v hv_mono π
  let ψH : Measure ℝ := ∑ h ∈ H, ENNReal.ofReal ((k : ℝ)⁻¹) • nwayMeasure B N h.1
  have hprob_each : ∀ h ∈ H, IsProbabilityMeasure (nwayMeasure B N h.1) := fun h _ ↦
    (isNonnegDist_nwayMeasure hB2 hN2 h.2).isProbabilityMeasure
  obtain ⟨hprob_ψH, hψH_adm, hψH_mom⟩ := nwayMixture_isAdmissible_and_momentSeq hk1 hB2 hN2 hHcard
  have hrob_le : robustIIDSecretaryGuarantee pol ≤ cardinalSecretarySuccessProb π (fun _ ↦ ψH) :=
    (robustIIDSecretaryGuarantee_le_momentIIDSecretarySuccessProb pol hψH_adm).trans_eq (by
      rw [momentIIDSecretarySuccessProb_apply, hψH_mom])
  have hbdd : ∀ x : Fin m → ℝ, |cardinalSecretarySuccessOn π x| ≤ 1 := fun x ↦ by
    have hmem := cardinalSecretarySuccessOn_mem_Icc π x
    rw [abs_of_nonneg hmem.1]
    exact hmem.2
  have hpi_sum : cardinalSecretarySuccessProb π (fun _ ↦ ψH) =
      ((k : ℝ) ^ m)⁻¹ * ∑ f : Fin m → H,
        cardinalSecretarySuccessProb π (fun i ↦ nwayMeasure B N (f i).1.1) := by
    rw [cardinalSecretarySuccessProb_apply,
      integral_pi_finsetSum H (fun h ↦ nwayMeasure B N h.1) hprob_each (by positivity)
        ψH rfl hprob_ψH (cardinalSecretarySuccessOn_measurable π) hbdd,
      inv_pow]
    simp_rw [cardinalSecretarySuccessProb_apply]
  have htuple_le : ∀ f : Fin m → H,
      cardinalSecretarySuccessProb π (fun i ↦ nwayMeasure B N (f i).1.1) ≤
        cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) + ε / 3 := fun f ↦
    (cardinalSecretarySuccessProb_le_on_nway_tuple hN2 hB_pow π (fun i ↦ (f i).1)).trans
      (add_le_add_right hratio _)
  calc robustIIDSecretaryGuarantee pol
      ≤ cardinalSecretarySuccessProb π (fun _ ↦ ψH) := hrob_le
    _ = ((k : ℝ) ^ m)⁻¹ * ∑ f : Fin m → H,
          cardinalSecretarySuccessProb π (fun i ↦ nwayMeasure B N (f i).1.1) := hpi_sum
    _ ≤ ((k : ℝ) ^ m)⁻¹ * ∑ f : Fin m → H,
          (cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) + ε / 3) := by
        gcongr with f
        exact htuple_le f
    _ = ((k : ℝ) ^ m)⁻¹ * ∑ f : Fin m → H,
          cardinalSecretarySuccessOn π (fun i ↦ v (f i).1) + ε / 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, hHcard, nsmul_eq_mul]
        push_cast
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk_pos.ne'), one_mul]
    _ = cardinalSecretarySuccessProb π (fun _ ↦ uniformOn (v '' (H : Set (Fin N)))) + ε / 3 := by
        rw [cardinalSecretarySuccessProb_uniformOn_eq hk1 hv_mono hHcard π]
    _ ≤ (secretaryOptValue m + ε / 3 + (Nat.choose m 2 : ℝ) / (k : ℝ)) + ε / 3 :=
        add_le_add_left hHprob _
    _ ≤ (secretaryOptValue m + ε / 3 + ε / 3) + ε / 3 := by linarith [hchoose_le]
    _ = secretaryOptValue m + ε := by ring

/-- Full cardinal-value random-order secretary value under exact moment disclosure: for every `m
≥ 1`, both the independent and the i.i.d.
models satisfy `optRobustSecretaryValue m = secretaryOptValue m` and
`optRobustIIDSecretaryValue m = secretaryOptValue m`. -/
theorem full_secretary_success {m : ℕ} (hm : 1 ≤ m) :
    optRobustSecretaryValue m = secretaryOptValue m ∧
      optRobustIIDSecretaryValue m = secretaryOptValue m := by
  have h1 : secretaryOptValue m ≤ optRobustSecretaryValue m := full_secretary_lower hm
  have h2 : optRobustSecretaryValue m ≤ optRobustIIDSecretaryValue m :=
    optRobustSecretaryValue_le_optRobustIIDSecretaryValue m
  have h3 : optRobustIIDSecretaryValue m ≤ secretaryOptValue m := full_secretary_iid_upper hm
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

/-- Asymptotic convergence of the finite-horizon robust cardinal secretary values to `e⁻¹` in both
the independent and the i.i.d. models. -/
theorem secretary_asymptotic :
    Filter.Tendsto optRobustSecretaryValue Filter.atTop (nhds (Real.exp (-1))) ∧
      Filter.Tendsto optRobustIIDSecretaryValue Filter.atTop (nhds (Real.exp (-1))) :=
  ⟨tendsto_secretaryOptValue.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact (full_secretary_success hm).1.symm,
    tendsto_secretaryOptValue.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact (full_secretary_success hm).2.symm⟩

end Papers.arxiv_2609_31090
