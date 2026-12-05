module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
import Cslib.Probability.PMF
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surviving-pairs sparsity lemma

Formalization of Lemma 3.2 (`lem:sparsity`) and its probabilistic-method proof in Appendix A
(`app:sparsity`) of `arXiv:2608.30351`, using the multiplicative Chernoff bound from
`CslibFrontier.Probability.Chernoff`.

## Main results

* `exists_surviving_pairs_maps`: for `n, ℓ ∈ ℕ` with `5 ≤ ℓ`, `M₀ = n^{(ℓ+1)/(ℓ+2)}`, and
  `L = ℓ n`, there exist association maps `r₁, …, r_ℓ : Fin n × Fin n → Fin n` such that every
  subset `S ⊆ Fin n` of size `|S| ≤ M₀` has at most `L` surviving ordered pairs.
-/

public section

namespace Papers.arxiv_2608_30351

open Cslib.Probability.PMF Finset

/-- Number of `ℓ`-tuples in `Fin n` whose entries all lie in `S`. -/
private theorem card_tuples_in_subset {n ℓ : ℕ} (S : Finset (Fin n)) :
    #(Finset.univ.filter fun v : Fin ℓ → Fin n ↦ ∀ k, v k ∈ S) = (#S) ^ ℓ := by
  have hbij : #(Finset.univ.filter fun v : Fin ℓ → Fin n ↦ ∀ k, v k ∈ S) =
      Fintype.card (Fin ℓ → S) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun v hv k ↦ ⟨v k, (Finset.mem_filter.1 hv).2 k⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro v₁ _ v₂ _ h
      funext k
      exact congrArg Subtype.val (congrFun h k)
    · intro f _
      refine ⟨fun k ↦ (f k).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k ↦ (f k).2⟩, ?_⟩
      funext k
      rfl
  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

/-- Finite union bound for `PMF.toOuterMeasure` in `ℝ`. -/
private theorem toOuterMeasure_biUnion_toReal_le {Ω ι : Type*} [Finite Ω] (μ : PMF Ω)
    (A : Finset ι) (E : ι → Set Ω) :
    (μ.toOuterMeasure (⋃ i ∈ A, E i)).toReal ≤ ∑ i ∈ A, (μ.toOuterMeasure (E i)).toReal := by
  classical
  have := Fintype.ofFinite Ω
  rw [toOuterMeasure_apply_toReal]
  calc ∑ ω : Ω, (if ω ∈ ⋃ i ∈ A, E i then (μ ω).toReal else 0)
      ≤ ∑ ω : Ω, ∑ i ∈ A, (if ω ∈ E i then (μ ω).toReal else 0) := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        split_ifs with hω
        · simp only [Set.mem_iUnion, exists_prop] at hω
          obtain ⟨i, hiA, hiω⟩ := hω
          have hle := Finset.single_le_sum
            (f := fun j ↦ if ω ∈ E j then (μ ω).toReal else 0)
            (fun j _ ↦ by split_ifs <;> positivity) hiA
          simpa [hiω] using hle
        · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    _ = ∑ i ∈ A, ∑ ω : Ω, (if ω ∈ E i then (μ ω).toReal else 0) := Finset.sum_comm
    _ = ∑ i ∈ A, (μ.toOuterMeasure (E i)).toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ (toOuterMeasure_apply_toReal μ (E i)).symm

/-- **Lemma 3.2 (`lem:sparsity`)**: For all `n, ℓ ∈ ℕ` with `5 ≤ ℓ`, setting
`M₀ := n^{(ℓ+1)/(ℓ+2)}` and `L := ℓ n`, there exist association maps
`r : Fin ℓ → Fin n → Fin n → Fin n` such that for every `S ⊆ Fin n` with `|S| ≤ M₀`,
`|{(i, j) ∈ S × S : ∀ k, r k i j ∈ S}| ≤ L`. -/
theorem exists_surviving_pairs_maps (n ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    ∃ r : Fin ℓ → Fin n → Fin n → Fin n,
      ∀ S : Finset (Fin n),
        (#S : ℝ) ≤ (n : ℝ) ^ (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) →
        #((S ×ˢ S).filter fun p ↦ ∀ k, r k p.1 p.2 ∈ S) ≤ ℓ * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ i _ ↦ Fin.elim0 i, fun S _ ↦ ?_⟩
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hS]
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hneV : Nonempty (Fin ℓ → Fin n) := ⟨fun _ ↦ Classical.arbitrary (Fin n)⟩
  let p : (Fin n × Fin n) → PMF (Fin ℓ → Fin n) := fun _ ↦ uniformOfFintype (Fin ℓ → Fin n)
  let μ := pi p
  let M0 : ℝ := (n : ℝ) ^ (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2))
  let score (S : Finset (Fin n)) (q : Fin n × Fin n) (v : Fin ℓ → Fin n) : ℝ :=
    if q ∈ S ×ˢ S ∧ ∀ k, v k ∈ S then 1 else 0
  let badEvent (S : Finset (Fin n)) : Set ((Fin n × Fin n) → (Fin ℓ → Fin n)) :=
    {r | (ℓ * n : ℝ) ≤ ∑ q : Fin n × Fin n, score S q (r q)}
  -- Step 1: Bound the failure probability for each small subset `S`.
  have hbad_le : ∀ S : Finset (Fin n), (#S : ℝ) ≤ M0 →
      (μ.toOuterMeasure (badEvent S)).toReal ≤ Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) := by
    intro S hSM0
    have hscoreI : ∀ q v, v ∈ (p q).support → score S q v ∈ Set.Icc (0 : ℝ) 1 := by
      intro q v _
      dsimp only [score]
      split_ifs <;> constructor <;> norm_num
    -- Compute the expected count `E[Y^S] = |S|² (|S| / n)^ℓ ≤ n`.
    have hmean_eq : ∑ q : Fin n × Fin n, ∑ v : Fin ℓ → Fin n, (p q v).toReal * score S q v =
        (#S : ℝ) ^ 2 * ((#S : ℝ) / (n : ℝ)) ^ ℓ := by
      have hcardV : (Fintype.card (Fin ℓ → Fin n) : ℝ) = (n : ℝ) ^ ℓ := by
        simp
      have hinner : ∀ q : Fin n × Fin n,
          ∑ v : Fin ℓ → Fin n, (p q v).toReal * score S q v =
            if q ∈ S ×ˢ S then ((#S : ℝ) / (n : ℝ)) ^ ℓ else 0 := by
        intro q
        by_cases hq : q ∈ S ×ˢ S
        · simp only [hq, ↓reduceIte]
          have hterm : ∀ v : Fin ℓ → Fin n,
              (p q v).toReal * score S q v =
                if ∀ k, v k ∈ S then ((n : ℝ) ^ ℓ)⁻¹ else 0 := by
            intro v
            have hpv : (p q v).toReal = ((n : ℝ) ^ ℓ)⁻¹ := by
              simp only [p, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
                hcardV]
            dsimp only [score]
            simp only [hq, true_and, hpv]
            split_ifs <;> ring
          simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
          rw [card_tuples_in_subset S, Nat.cast_pow, div_pow, div_eq_mul_inv]
        · simp only [hq, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have h0 : score S q v = 0 := by
            dsimp only [score]
            exact ite_eq_right_iff.2 fun h ↦ absurd h.1 hq
          rw [h0, mul_zero]
      simp only [hinner, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
      have hfilt : (Finset.univ.filter fun q : Fin n × Fin n ↦ q ∈ S ×ˢ S) = S ×ˢ S := by
        ext q
        simp
      rw [hfilt, Finset.card_product, Nat.cast_mul, sq]
    have hmean_le : ∑ q : Fin n × Fin n, ∑ v : Fin ℓ → Fin n, (p q v).toReal * score S q v ≤
        (n : ℝ) := by
      rw [hmean_eq]
      rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
      · rw [hS0, Nat.cast_zero, zero_pow (by norm_num), zero_mul]
        positivity
      · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hpow : (#S : ℝ) ^ (ℓ + 2) ≤ (n : ℝ) ^ (ℓ + 1) := by
          have h1 : (#S : ℝ) ^ (ℓ + 2) ≤ M0 ^ (ℓ + 2) :=
            pow_le_pow_left₀ (by positivity) hSM0 (ℓ + 2)
          have h2 : M0 ^ (ℓ + 2) = (n : ℝ) ^ (ℓ + 1) := by
            dsimp only [M0]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
            have hden : ((ℓ : ℝ) + 2) ≠ 0 := by positivity
            have hexp : (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) * ((ℓ + 2 : ℕ) : ℝ) =
                ((ℓ + 1 : ℕ) : ℝ) := by
              push_cast
              field_simp
            rw [hexp, Real.rpow_natCast]
          exact h1.trans_eq h2
        have hrew : (#S : ℝ) ^ 2 * ((#S : ℝ) / (n : ℝ)) ^ ℓ =
            (#S : ℝ) ^ (ℓ + 2) / (n : ℝ) ^ ℓ := by
          rw [div_pow, mul_div_assoc', ← pow_add, add_comm 2 ℓ]
        rw [hrew, div_le_iff₀ (by positivity)]
        simpa [pow_succ, mul_comm] using hpow
    -- Apply multiplicative Chernoff with `μ = n` and `δ = ℓ - 1`.
    have hδ : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith
    have hch := pi_sum_ge_one_add_mul p (score S) hscoreI (μ := (n : ℝ)) (δ := (ℓ : ℝ) - 1)
      hmean_le hδ
    have hevent : {outcome | (1 + ((ℓ : ℝ) - 1)) * (n : ℝ) ≤
        ∑ q : Fin n × Fin n, score S q (outcome q)} = badEvent S := by
      ext r
      simp only [badEvent, Set.mem_ofPred_eq]
      ring_nf
    rw [hevent] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hden : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
    have hfrac : (ℓ : ℝ) - 3 ≤ ((ℓ : ℝ) - 1) ^ 2 / (2 + ((ℓ : ℝ) - 1)) := by
      rw [show 2 + ((ℓ : ℝ) - 1) = (ℓ : ℝ) + 1 by ring, le_div_iff₀ hden]
      nlinarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hmul : ((ℓ : ℝ) - 3) * (n : ℝ) ≤
        ((ℓ : ℝ) - 1) ^ 2 * (n : ℝ) / (2 + ((ℓ : ℝ) - 1)) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hfrac hn0
    linarith
  -- Step 2: Union bound over all `S ⊆ Fin n` with `|S| ≤ M₀`.
  let smallSets : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ (#S : ℝ) ≤ M0
  let badUnion : Set ((Fin n × Fin n) → (Fin ℓ → Fin n)) := ⋃ S ∈ smallSets, badEvent S
  have hunion_lt : (μ.toOuterMeasure badUnion).toReal < 1 := by
    have h1 := toOuterMeasure_biUnion_toReal_le μ smallSets badEvent
    have h2 : ∑ S ∈ smallSets, (μ.toOuterMeasure (badEvent S)).toReal ≤
        (#smallSets : ℝ) * Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) := by
      calc ∑ S ∈ smallSets, (μ.toOuterMeasure (badEvent S)).toReal
          ≤ ∑ _S ∈ smallSets, Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) :=
            Finset.sum_le_sum fun S hS ↦ hbad_le S (Finset.mem_filter.1 hS).2
        _ = (#smallSets : ℝ) * Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) := by
            simp [nsmul_eq_mul]
    have hcard : (#smallSets : ℝ) ≤ (2 : ℝ) ^ n := by
      have hle : #smallSets ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ _
      rw [Fintype.card_finset, Fintype.card_fin] at hle
      exact_mod_cast hle
    have h2pow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      have hlog : Real.log 2 < 1 := Real.log_two_lt_one
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr hlog.le
      calc (2 : ℝ) ^ n
          ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2exp n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_lt : Real.exp (n : ℝ) * Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) < 1 := by
      rw [← Real.exp_add]
      have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hneg : (n : ℝ) + -(((ℓ : ℝ) - 3) * (n : ℝ)) < 0 := by nlinarith
      simpa using Real.exp_lt_exp.mpr hneg
    calc (μ.toOuterMeasure badUnion).toReal
        ≤ (#smallSets : ℝ) * Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) := h1.trans h2
      _ ≤ (2 : ℝ) ^ n * Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ Real.exp (n : ℝ) * Real.exp (-(((ℓ : ℝ) - 3) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
      _ < 1 := hexp_lt
  -- Step 3: Extract a good deterministic collection of maps from `badUnionᶜ`.
  have hcompl_pos : 0 < (μ.toOuterMeasure badUnionᶜ).toReal := by
    have hsum := toOuterMeasure_toReal_add_compl μ badUnion
    linarith
  obtain ⟨r₀, hr₀, _⟩ := (toOuterMeasure_toReal_pos_iff μ badUnionᶜ).1 hcompl_pos
  refine ⟨fun k i j ↦ r₀ (i, j) k, fun S hSM0 ↦ ?_⟩
  have hnotbad : r₀ ∉ badEvent S := fun hmem ↦
    hr₀ (Set.mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hSM0⟩, hmem⟩)
  simp only [badEvent, Set.mem_ofPred_eq, not_le] at hnotbad
  have hsum_eq : (∑ q : Fin n × Fin n, score S q (r₀ q)) =
      (#((S ×ˢ S).filter fun q ↦ ∀ k, r₀ q k ∈ S) : ℝ) := by
    simp only [score, Finset.sum_boole]
    congr 1
    congr 1
    ext q
    simp
  rw [hsum_eq] at hnotbad
  have hnat : #((S ×ˢ S).filter fun q ↦ ∀ k, r₀ q k ∈ S) < ℓ * n := by exact_mod_cast hnotbad
  exact hnat.le

end Papers.arxiv_2608_30351
