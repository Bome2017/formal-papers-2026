module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.PrimeSums
public import Papers.arxiv_2611_13753.CovarianceIntegrals
public import Papers.arxiv_2611_13753.BernoulliAssociation
public import PaperLib.Probability.SteinMethod.MultivariatePoisson

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.Probability.Coupling.PseudoMinorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation

/-!
# Bernoulli Model Means, Small-Output Concentration, and Off-Diagonal Dependence

Formalizes the random-model mean approximations (`eq:modelmean`, `eq:Zmean`), the small-output
concentration (`eq:smalloutputs`), and the pivotal & off-diagonal covariance bounds
(`eq:pivotal`, `eq:mixedcov`) from `arXiv:2611.13753v1` on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section Helpers

private lemma iterLog_succ_le {k : ℕ} {x : ℝ} (hpos : 0 < Real.iterLog k x) :
    Real.iterLog (k + 1) x ≤ Real.iterLog k x := by
  rw [Real.iterLog_succ]
  exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

private lemma log_two_mul_div_le_one {q : ℕ} (hq : 1 ≤ q) :
    Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ 1 := by
  have hqp : (0 : ℝ) < q := by positivity
  rw [div_le_one hqp, Real.log_mul two_ne_zero hqp.ne']
  linarith [Real.log_two_le_one, Real.log_le_sub_one_of_pos hqp]

private lemma not_mod_one_and_neg_one {q p : ℕ} (hq : 5 ≤ q) :
    ¬ (p ≡ 1 [MOD q] ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)]) := by
  rintro ⟨h1, h2⟩
  have h1z : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr h1
  have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] := h1z.symm.trans h2
  have hdvd : (q : ℤ) ∣ 2 := by
    simpa [show (1 : ℤ) - (-1) = 2 by norm_num] using Int.ModEq.dvd h12.symm
  have hqle : (q : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
  omega

private lemma mem_primesMod_neg_one_iff {q p : ℕ} (_hq : 1 ≤ q) :
    (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] ↔ q ∣ p + 1 := by
  constructor
  · intro h
    have hdvd : (q : ℤ) ∣ (p : ℤ) + 1 := by
      simpa [sub_neg_eq_add] using Int.ModEq.dvd h.symm
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd)
  · intro h
    have hz : (q : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
    have hdvd : (q : ℤ) ∣ (-1 : ℤ) - (p : ℤ) := by
      simpa [show (-1 : ℤ) - (p : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring]
        using hz.neg_right
    exact Int.modEq_iff_dvd.mpr hdvd

private lemma mem_primesMod_one_iff {q p : ℕ} :
    p ≡ 1 [MOD q] ↔ (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] :=
  Int.natCast_modEq_iff.symm

end Helpers

section LeCamAndModelMeans

private lemma sum_inv_sq_primesMod_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a : ℤ} (ha : a = 1 ∨ a = -1) (y : ℝ) :
    ∑ p ∈ Nat.primesMod q a y, (1 / (p : ℝ) ^ 2) ≤ 8 / (q : ℝ) ^ 2 := by
  have hqz : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
  have hy_split : ∀ p ∈ Nat.primesMod q a y, q < p ∧ (a = 1 → p % q = 1) ∧
      (a = -1 → q ∣ p + 1) := by
    intro p hp
    rcases Nat.mem_primesMod_iff.mp hp with ⟨hp_pr, _, hmod⟩
    have hp2 : 2 ≤ p := hp_pr.two_le
    have hqp : q < p := by
      by_contra hle
      have hpq : p ≤ q := not_lt.mp hle
      rcases ha with rfl | rfl
      · have hdvd : (q : ℤ) ∣ (p : ℤ) - 1 := Int.ModEq.dvd hmod.symm
        obtain ⟨k, hk⟩ := hdvd
        have hpos : (0 : ℤ) < (p : ℤ) - 1 := by omega
        have hk1 : 1 ≤ k := by nlinarith
        nlinarith
      · have hdvd : (q : ℤ) ∣ (p : ℤ) + 1 := by
          simpa [sub_neg_eq_add] using Int.ModEq.dvd hmod.symm
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : 1 ≤ k := by nlinarith
        have hk2 : k < 2 := by nlinarith
        have hkeq : k = 1 := by omega
        subst hkeq
        have hpeq : p = q - 1 := by omega
        have h2dvd : 2 ∣ q - 1 := (hq.even_sub_one (by omega)).two_dvd
        have hp2eq : p = 2 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp (hpeq ▸ h2dvd)).symm
        omega
    refine ⟨hqp, fun ha1 ↦ ?_, fun ha1 ↦ ?_⟩
    · subst ha1
      have h1 : p ≡ 1 [MOD q] := Int.natCast_modEq_iff.mp hmod
      rw [Nat.ModEq] at h1
      simpa [Nat.mod_eq_of_lt (by omega : 1 < q)] using h1
    · subst ha1
      exact (mem_primesMod_neg_one_iff (by omega)).mp hmod
  let N : ℕ := ⌊max 0 y⌋₊ + 1
  let κ : ℕ → ℕ := fun p ↦ p / q + 1
  have hκ_inj : ∀ p₁ ∈ Nat.primesMod q a y, ∀ p₂ ∈ Nat.primesMod q a y,
      κ p₁ = κ p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases hy_split p₁ hp₁ with ⟨_, h1p₁, h2p₁⟩
    rcases hy_split p₂ hp₂ with ⟨_, h1p₂, h2p₂⟩
    have hdiv_eq : p₁ / q = p₂ / q := by dsimp [κ] at heq; omega
    rcases ha with rfl | rfl
    · have h1 := h1p₁ rfl
      have h2 := h1p₂ rfl
      have hd1 : q * (p₁ / q) + p₁ % q = p₁ := Nat.div_add_mod p₁ q
      have hd2 : q * (p₂ / q) + p₂ % q = p₂ := Nat.div_add_mod p₂ q
      rw [h1] at hd1; rw [h2] at hd2; rw [hdiv_eq] at hd1; omega
    · obtain ⟨m₁, hm₁⟩ := h2p₁ rfl
      obtain ⟨m₂, hm₂⟩ := h2p₂ rfl
      have hd1 : q * (p₁ / q) + p₁ % q = p₁ := Nat.div_add_mod p₁ q
      have hd2 : q * (p₂ / q) + p₂ % q = p₂ := Nat.div_add_mod p₂ q
      have hlt1 : p₁ % q < q := Nat.mod_lt p₁ (by omega)
      have hlt2 : p₂ % q < q := Nat.mod_lt p₂ (by omega)
      have hlt_mul1 : q * (p₁ / q) < q * m₁ := by omega
      have hlt_mul2 : q * (p₂ / q) < q * m₂ := by omega
      have hle_mul1 : q * m₁ ≤ q * (p₁ / q + 1) := by nlinarith
      have hle_mul2 : q * m₂ ≤ q * (p₂ / q + 1) := by nlinarith
      have hm_gt1 : p₁ / q < m₁ := Nat.lt_of_mul_lt_mul_left hlt_mul1
      have hm_gt2 : p₂ / q < m₂ := Nat.lt_of_mul_lt_mul_left hlt_mul2
      have hm_le1 : m₁ ≤ p₁ / q + 1 := Nat.le_of_mul_le_mul_left hle_mul1 (by omega)
      have hm_le2 : m₂ ≤ p₂ / q + 1 := Nat.le_of_mul_le_mul_left hle_mul2 (by omega)
      have hm_eq1 : m₁ = p₁ / q + 1 := by omega
      have hm_eq2 : m₂ = p₂ / q + 1 := by omega
      rw [hm_eq1] at hm₁; rw [hm_eq2] at hm₂; rw [hdiv_eq] at hm₁; omega
  have hκ_mem : ∀ p ∈ Nat.primesMod q a y, κ p ∈ Finset.Icc 1 N := by
    intro p hp
    have hpy : (p : ℝ) ≤ y := (Nat.mem_primesMod_iff.mp hp).2.1
    have hpfl : p ≤ ⌊max 0 y⌋₊ := Nat.le_floor (le_max_of_le_right hpy)
    refine Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩
    dsimp [κ]
    have hdiv_le : p / q ≤ ⌊max 0 y⌋₊ := (Nat.div_le_self p q).trans hpfl
    exact Nat.add_le_add_right hdiv_le 1
  have hκ_le : ∀ p ∈ Nat.primesMod q a y,
      (1 / (p : ℝ) ^ 2) ≤ (4 / (q : ℝ) ^ 2) * (1 / ((κ p : ℝ) ^ 2)) := by
    intro p hp
    rcases hy_split p hp with ⟨hqp, _, _⟩
    have hp2 : 2 ≤ p := (Nat.mem_primesMod_iff.mp hp).1.two_le
    have hmul_le : κ p * q ≤ 2 * p := by
      have : 1 ≤ p / q := Nat.div_pos hqp.le (by omega)
      have h1 : (p / q) * q ≤ p := Nat.div_mul_le_self p q
      dsimp [κ]; nlinarith
    have hp_ge : (κ p : ℝ) * (q : ℝ) / 2 ≤ (p : ℝ) := by
      have h1 : (κ p : ℝ) * (q : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hmul_le
      linarith
    have hκ_pos : (0 : ℝ) < (κ p : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : ((κ p : ℝ) * (q : ℝ) / 2) ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hp_ge 2
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ (p : ℝ) ^ 2 / ((κ p : ℝ) * (q : ℝ) / 2) ^ 2 :=
          (one_le_div (by positivity)).mpr hsq
      _ = (4 / (q : ℝ) ^ 2) * (1 / ((κ p : ℝ) ^ 2)) * (p : ℝ) ^ 2 := by
          field_simp; ring
  have himg : ∑ k ∈ (Nat.primesMod q a y).image κ, (1 / ((k : ℝ) ^ 2)) =
      ∑ p ∈ Nat.primesMod q a y, (1 / ((κ p : ℝ) ^ 2)) :=
    Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h ↦
      hκ_inj p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) h)
  calc ∑ p ∈ Nat.primesMod q a y, (1 / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ Nat.primesMod q a y, (4 / (q : ℝ) ^ 2) * (1 / ((κ p : ℝ) ^ 2)) :=
        Finset.sum_le_sum hκ_le
    _ = (4 / (q : ℝ) ^ 2) * ∑ p ∈ Nat.primesMod q a y, (1 / ((κ p : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 / (q : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hκ_mem) (fun _ _ _ ↦ by positivity)
    _ ≤ (4 / (q : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (Nat.sum_inv_sq_Icc_le_two N) (by positivity)
    _ = 8 / (q : ℝ) ^ 2 := by ring

private lemma poissonMeasure_real_Ici (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {n : ℕ | k ≤ n} = poissonTailProb k (r : ℝ) := by
  have hcompl : ({n : ℕ | k ≤ n} : Set ℕ)ᶜ = ⋃ j ∈ Finset.range k, ({j} : Set ℕ) := by
    ext n; simp [not_le]
  have hdisj : Set.Pairwise (Finset.range k : Set ℕ)
      (Function.onFun Disjoint fun j : ℕ ↦ ({j} : Set ℕ)) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
  have hlt : (poissonMeasure r).real ({n : ℕ | k ≤ n}ᶜ) =
      Real.exp (-(r : ℝ)) * ∑ j ∈ Finset.range k, (r : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [hcompl, measureReal_def,
      measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← measureReal_def, poissonMeasure_real_singleton]; ring
  have hc := probReal_compl_eq_one_sub (μ := poissonMeasure r)
    (MeasurableSet.of_discrete (s := {n : ℕ | k ≤ n}))
  rw [hlt] at hc
  linarith [poissonTailProb_def k (r : ℝ)]

private lemma pi_fin2_poissonMeasure_real_occ {K : ℕ} (r₀ r₁ : ℝ≥0) (h : Fin K ⊕ Unit) :
    let ν : Measure (Fin 2 → ℕ) :=
      Measure.pi (fun i : Fin 2 ↦ poissonMeasure (if i = 0 then r₀ else r₁))
    ν.real (match h with
      | Sum.inl i => {v : Fin 2 → ℕ | i.1 + 2 ≤ v 0}
      | Sum.inr () => {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1}) =
      match h with
      | Sum.inl i => poissonTailProb (i.1 + 2) (r₀ : ℝ)
      | Sum.inr () => (1 - Real.exp (-(r₀ : ℝ))) * (1 - Real.exp (-(r₁ : ℝ))) := by
  intro ν
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  cases h with
  | inl i =>
      dsimp only
      have hset : {v : Fin 2 → ℕ | i.1 + 2 ≤ v 0} =
          Set.univ.pi
            (fun j : Fin 2 ↦ if j = 0 then {n : ℕ | i.1 + 2 ≤ n} else Set.univ) := by
        ext v; simp
      rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
      simp only [↓reduceIte, h01]
      have huniv : (poissonMeasure r₁ Set.univ).toReal = 1 := by
        rw [measure_univ, ENNReal.toReal_one]
      rw [huniv, mul_one, ← measureReal_def, poissonMeasure_real_Ici]
  | inr u =>
      dsimp only
      have hset : {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1} =
          Set.univ.pi (fun _ : Fin 2 ↦ {n : ℕ | 1 ≤ n}) := by
        ext v; simp [Fin.forall_fin_two]
      rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
      simp only [↓reduceIte, h01, ← measureReal_def, poissonMeasure_real_Ici,
        poissonTailProb_one]

private lemma eval_bernoulliPrimeMeasure_true (y : ℝ) (p : ↥(Nat.primesLE ⌊y⌋₊)) :
    (bernoulliPrimeMeasure y).real {ω | ω p = true} = 1 / (p.1 : ℝ) := by
  have hev : {ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool | ω p = true} =
      (fun ω ↦ ω p) ⁻¹' ({true} : Set Bool) := by ext ω; simp
  have hmp : MeasurePreserving (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦ ω p)
      (bernoulliPrimeMeasure y) (bernoulliMeasure true false (primeInvUnitInterval p.1)) :=
    measurePreserving_eval _ p
  rw [hev, measureReal_def, ← Measure.map_apply (measurable_pi_apply p)
      (measurableSet_singleton true), hmp.map_eq, ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
    primeInvUnitInterval_def]

private lemma modelThreshold_eq_leCam_event {K : ℕ} (y : ℝ) (q : ℕ) (hq5 : 5 ≤ q)
    (h : Fin K ⊕ Unit) :
    let J := ↥(Nat.primesLE ⌊y⌋₊)
    let P : Measure (J → Bool) := bernoulliPrimeMeasure y
    let X : J → (J → Bool) → (Fin 2 → ℕ) := fun p ω i ↦
      if i = 0 then (if p.1 ≡ 1 [MOD q] ∧ ω p = true then 1 else 0)
      else (if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true then 1 else 0)
    (∀ p, Measurable (X p)) ∧ iIndepFun X P ∧ (∀ p ω, ∑ i : Fin 2, X p ω i ≤ 1) ∧
      (∀ p : J, P.real {ω | X p ω = Pi.single 0 1} =
        if p.1 ≡ 1 [MOD q] then 1 / (p.1 : ℝ) else 0) ∧
      (∀ p : J, P.real {ω | X p ω = Pi.single 1 1} =
        if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) else 0) ∧
      (∑ p : J, (⟨P.real {ω | X p ω = Pi.single 0 1},
          measureReal_nonneg⟩ : ℝ≥0) : ℝ) =
        reciprocalPrimeClassSum q 1 y ∧
      (∑ p : J, (⟨P.real {ω | X p ω = Pi.single 1 1},
          measureReal_nonneg⟩ : ℝ≥0) : ℝ) =
        reciprocalPrimeClassSum q (-1) y ∧
      ∫ ω, modelThresholdInd y h q ω ∂P =
        (P.map (fun ω ↦ ∑ p : J, X p ω)).real
          (match h with
          | Sum.inl i => {v : Fin 2 → ℕ | i.1 + 2 ≤ v 0}
          | Sum.inr () => {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1}) := by
  intro J P X
  let g : J → Bool → (Fin 2 → ℕ) := fun p b i ↦
    if i = 0 then (if p.1 ≡ 1 [MOD q] ∧ b = true then 1 else 0)
    else (if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ b = true then 1 else 0)
  have hX_meas : ∀ p : J, Measurable (X p) := fun p ↦
    (Measurable.of_discrete (f := g p)).comp (measurable_pi_apply p)
  have hX_ind : iIndepFun X P :=
    iIndepFun_pi (X := g) fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_sum : ∀ p ω, ∑ i : Fin 2, X p ω i ≤ 1 := fun p ω ↦ by
    rw [Fin.sum_univ_two]
    dsimp [X]
    by_cases h1 : p.1 ≡ 1 [MOD q] ∧ ω p = true
    · have h2 : ¬ ((p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]) :=
        fun h2 ↦ not_mod_one_and_neg_one hq5 ⟨h1.1, h2⟩
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
  have hrate0 : ∀ p : J, P.real {ω | X p ω = Pi.single 0 1} =
      if p.1 ≡ 1 [MOD q] then 1 / (p.1 : ℝ) else 0 := fun p ↦ by
    have hset : {ω : J → Bool | X p ω = Pi.single 0 1} =
        {ω | p.1 ≡ 1 [MOD q] ∧ ω p = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two, X]
      constructor
      · rintro ⟨h0, _⟩
        by_cases h1 : p.1 ≡ 1 [MOD q] ∧ ω p = true
        · exact h1
        · simp [h1] at h0
      · intro h1
        have h2 : ¬ ((p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]) :=
          fun h2 ↦ not_mod_one_and_neg_one hq5 ⟨h1.1, h2⟩
        simp [h1, h2]
    rw [hset]
    by_cases h1 : p.1 ≡ 1 [MOD q]
    · simp only [h1, true_and, ↓reduceIte]
      exact eval_bernoulliPrimeMeasure_true y p
    · simp [h1]
  have hrate1 : ∀ p : J, P.real {ω | X p ω = Pi.single 1 1} =
      if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) else 0 := fun p ↦ by
    have hset : {ω : J → Bool | X p ω = Pi.single 1 1} =
        {ω | (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two, X]
      constructor
      · rintro ⟨_, h1⟩
        by_cases h2 : (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true
        · exact h2
        · simp [h2] at h1
      · intro h2
        have h1 : ¬ (p.1 ≡ 1 [MOD q]) := fun h1 ↦ not_mod_one_and_neg_one hq5 ⟨h1, h2.1⟩
        simp [h1, h2]
    rw [hset]
    by_cases h2 : (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]
    · simp only [h2, true_and, ↓reduceIte]
      exact eval_bernoulliPrimeMeasure_true y p
    · simp [h2]
  have hsum0 : (∑ p : J,
      (⟨P.real {ω | X p ω = Pi.single 0 1}, measureReal_nonneg⟩ : ℝ≥0) : ℝ) =
      reciprocalPrimeClassSum q 1 y := by
    push_cast; simp_rw [hrate0]
    rw [reciprocalPrimeClassSum_def, Nat.primesMod_def, Finset.sum_filter,
      ← Finset.sum_coe_sort (Nat.primesLE ⌊y⌋₊)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp1 : p.1 ≡ 1 [MOD q]
    · simp [hp1, mem_primesMod_one_iff.mp hp1]
    · simp [hp1, mt mem_primesMod_one_iff.mpr hp1]
  have hsum1 : (∑ p : J,
      (⟨P.real {ω | X p ω = Pi.single 1 1}, measureReal_nonneg⟩ : ℝ≥0) : ℝ) =
      reciprocalPrimeClassSum q (-1) y := by
    push_cast; simp_rw [hrate1]
    rw [reciprocalPrimeClassSum_def, Nat.primesMod_def, Finset.sum_filter,
      ← Finset.sum_coe_sort (Nat.primesLE ⌊y⌋₊)]
  have hsum_coord0 : ∀ ω, (∑ p : J, X p ω) 0 = modelClassCountPlus y q ω := fun ω ↦ by
    rw [Finset.sum_apply, modelClassCountPlus_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p.1 ≡ 1 [MOD q] <;> by_cases h2 : ω p = true <;> simp [X, h1, h2]
  have hsum_coord1 : ∀ ω, (∑ p : J, X p ω) 1 = modelClassCountMinus y q ω := fun ω ↦ by
    rw [Finset.sum_apply, modelClassCountMinus_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] <;> by_cases h2 : ω p = true <;>
      simp [X, h1, h2]
  have hint_eq : ∫ ω, modelThresholdInd y h q ω ∂P =
      (P.map (fun ω ↦ ∑ p : J, X p ω)).real
        (match h with
        | Sum.inl i => {v : Fin 2 → ℕ | i.1 + 2 ≤ v 0}
        | Sum.inr () => {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1}) := by
    let E := match h with
      | Sum.inl i => {v : Fin 2 → ℕ | i.1 + 2 ≤ v 0}
      | Sum.inr () => {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1}
    have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
    have hS_meas : Measurable (fun ω ↦ ∑ p : J, X p ω) :=
      Finset.measurable_sum Finset.univ fun p _ ↦ hX_meas p
    have hind : (fun ω ↦ modelThresholdInd y h q ω) =
        Set.indicator ((fun ω ↦ ∑ p : J, X p ω) ⁻¹' E) (fun _ ↦ (1 : ℝ)) := by
      classical
      ext ω
      rw [modelThresholdInd_def, Set.indicator_apply]
      rcases h with i | ⟨⟩
      · simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hsum_coord0]
      · simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hsum_coord0, hsum_coord1]
    rw [hind, integral_indicator (hS_meas hE_meas), integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply_univ, ← Measure.map_apply hS_meas hE_meas]
    rfl
  exact ⟨hX_meas, hX_ind, hX_sum, hrate0, hrate1, hsum0, hsum1, hint_eq⟩

/-- **Bernoulli-to-Poisson comparison**: for `K ≥ 1` and primes `5 ≤ q ≤ Q(x)`, the Bernoulli
model expectation of `modelThresholdInd (cutoffY x) h q` approximates
`poissonOccProb h (log_2 x / (q - 1))` within
`C * ((iterLog 4 x + log (2 * q)) / q + q⁻²)`. -/
theorem abs_integral_modelThreshold_sub_poissonOccProb_le (K : ℕ) (_hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ), q.Prime → 5 ≤ q →
      (q : ℝ) ≤ cutoffQ x → ∀ h : Fin K ⊕ Unit,
        |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂bernoulliPrimeMeasure (cutoffY x) -
            poissonOccProb h (Real.iterLog 2 x / ((q : ℝ) - 1))| ≤
          C * ((Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) +
            ((q : ℝ) ^ 2)⁻¹) := by
  obtain ⟨C₁, hC₁, hAP⟩ := abs_reciprocalPrimeClassSum_sub_le_main
  refine ⟨2 * C₁ + 20, by positivity, ?_⟩
  filter_upwards [hAP, eventually_cutoff_ranges,
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 4).eventually_gt_atTop 0]
    with x hxAP hxCut hl2_pos hl3_pos hl4_pos q hq hq5 hqQ h
  have h4le2 : Real.iterLog 4 x ≤ Real.iterLog 2 x :=
    (iterLog_succ_le hl3_pos).trans (iterLog_succ_le hl2_pos)
  rcases modelThreshold_eq_leCam_event (cutoffY x) q hq5 h with
    ⟨hX_meas, hX_ind, hX_sum, hrate0, hrate1, hsum0, hsum1, hint_eq⟩
  let J := ↥(Nat.primesLE ⌊cutoffY x⌋₊)
  let P := bernoulliPrimeMeasure (cutoffY x)
  let X : J → (J → Bool) → (Fin 2 → ℕ) := fun p ω i ↦
    if i = 0 then (if p.1 ≡ 1 [MOD q] ∧ ω p = true then 1 else 0)
    else (if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true then 1 else 0)
  let p_rate : J → Fin 2 → ℝ≥0 := fun p i ↦
    ⟨P.real {ω | X p ω = Pi.single i 1}, measureReal_nonneg⟩
  let r : Fin 2 → ℝ≥0 := fun i ↦ ∑ p : J, p_rate p i
  have hr0 : (r 0 : ℝ) = reciprocalPrimeClassSum q 1 (cutoffY x) := by
    dsimp only [r]; push_cast; exact hsum0
  have hr1 : (r 1 : ℝ) = reciprocalPrimeClassSum q (-1) (cutoffY x) := by
    dsimp only [r]; push_cast; exact hsum1
  have hlecam := tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_sq
    hX_meas hX_ind (fun p ↦ ae_of_all P (hX_sum p))
  dsimp only at hlecam
  have hsum_sq : (∑ p : J, (∑ i : Fin 2, (p_rate p i : ℝ)) ^ 2) ≤ 16 / (q : ℝ) ^ 2 := by
    have hterm : ∀ p : J, (∑ i : Fin 2, (p_rate p i : ℝ)) ^ 2 =
        (p_rate p 0 : ℝ) ^ 2 + (p_rate p 1 : ℝ) ^ 2 := fun p ↦ by
      rw [Fin.sum_univ_two]
      have hp0 : (p_rate p 0 : ℝ) = P.real {ω | X p ω = Pi.single 0 1} := rfl
      have hp1 : (p_rate p 1 : ℝ) = P.real {ω | X p ω = Pi.single 1 1} := rfl
      have hprod0 : (p_rate p 0 : ℝ) * (p_rate p 1 : ℝ) = 0 := by
        rw [hp0, hp1, hrate0 p, hrate1 p]
        by_cases h1 : p.1 ≡ 1 [MOD q]
        · have h2 : ¬ ((p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]) :=
            fun h2 ↦ not_mod_one_and_neg_one hq5 ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      linarith [show ((p_rate p 0 : ℝ) + (p_rate p 1 : ℝ)) ^ 2 =
        (p_rate p 0 : ℝ) ^ 2 + (p_rate p 1 : ℝ) ^ 2 +
          2 * ((p_rate p 0 : ℝ) * (p_rate p 1 : ℝ)) by ring]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h0_sq : (∑ p : J, (p_rate p 0 : ℝ) ^ 2) ≤ 8 / (q : ℝ) ^ 2 := by
      have h0eq : (∑ p : J, (p_rate p 0 : ℝ) ^ 2) =
          ∑ p ∈ Nat.primesMod q 1 (cutoffY x), (1 / (p : ℝ) ^ 2) := by
        have hsq : ∀ p : J, (p_rate p 0 : ℝ) ^ 2 =
            if p.1 ≡ 1 [MOD q] then 1 / (p.1 : ℝ) ^ 2 else 0 := fun p ↦ by
          have hp0 : (p_rate p 0 : ℝ) = P.real {ω | X p ω = Pi.single 0 1} := rfl
          rw [hp0, hrate0 p]; split_ifs <;> ring
        simp_rw [hsq]
        rw [Nat.primesMod_def, Finset.sum_filter,
          ← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp1 : p.1 ≡ 1 [MOD q]
        · simp [hp1, mem_primesMod_one_iff.mp hp1]
        · simp [hp1, mt mem_primesMod_one_iff.mpr hp1]
      rw [h0eq]
      exact sum_inv_sq_primesMod_le hq hq5 (Or.inl rfl) (cutoffY x)
    have h1_sq : (∑ p : J, (p_rate p 1 : ℝ) ^ 2) ≤ 8 / (q : ℝ) ^ 2 := by
      have h1eq : (∑ p : J, (p_rate p 1 : ℝ) ^ 2) =
          ∑ p ∈ Nat.primesMod q (-1) (cutoffY x), (1 / (p : ℝ) ^ 2) := by
        have hsq : ∀ p : J, (p_rate p 1 : ℝ) ^ 2 =
            if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) ^ 2 else 0 := fun p ↦ by
          have hp1 : (p_rate p 1 : ℝ) = P.real {ω | X p ω = Pi.single 1 1} := rfl
          rw [hp1, hrate1 p]; split_ifs <;> ring
        simp_rw [hsq]
        rw [Nat.primesMod_def, Finset.sum_filter,
          ← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
      rw [h1eq]
      exact sum_inv_sq_primesMod_le hq hq5 (Or.inr rfl) (cutoffY x)
    calc (∑ p : J, (p_rate p 0 : ℝ) ^ 2) + (∑ p : J, (p_rate p 1 : ℝ) ^ 2)
        ≤ 8 / (q : ℝ) ^ 2 + 8 / (q : ℝ) ^ 2 := add_le_add h0_sq h1_sq
      _ = 16 / (q : ℝ) ^ 2 := by ring
  have hpi_eq : (Measure.pi fun i : Fin 2 ↦ poissonMeasure (r i)) =
      Measure.pi (fun i : Fin 2 ↦ poissonMeasure (if i = 0 then r 0 else r 1)) :=
    congrArg Measure.pi (funext fun i ↦ by fin_cases i <;> rfl)
  let E := match h with
    | Sum.inl i => {v : Fin 2 → ℕ | i.1 + 2 ≤ v 0}
    | Sum.inr () => {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1}
  have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
  have hS_meas : Measurable (fun ω ↦ ∑ p : J, X p ω) :=
    Finset.measurable_sum Finset.univ fun p _ ↦ hX_meas p
  have htv : |(P.map (fun ω ↦ ∑ p : J, X p ω)).real E -
      (Measure.pi (fun i : Fin 2 ↦ poissonMeasure (if i = 0 then r 0 else r 1))).real E| ≤
      16 / (q : ℝ) ^ 2 := by
    rw [← hpi_eq]
    have hprob : (P.map (fun ω ↦ ∑ p : J, X p ω)) Set.univ =
        (Measure.pi fun i : Fin 2 ↦ poissonMeasure (r i)) Set.univ := by
      rw [Measure.map_apply hS_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
        measure_univ]
    exact (abs_measureReal_sub_le_tvDist_div_two hprob hE_meas).trans (hlecam.trans hsum_sq)
  have hq_ge5 : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have ha_nn : 0 ≤ Real.iterLog 2 x / ((q : ℝ) - 1) := div_nonneg hl2_pos.le hq1_pos.le
  let a : ℝ := Real.iterLog 2 x / ((q : ℝ) - 1)
  have hr_occ := pi_fin2_poissonMeasure_real_occ (r 0) (r 1) h
  have hap0 := hxAP q hq hq5 hqQ 1 (Or.inl rfl)
  have hap1 := hxAP q hq hq5 hqQ (-1) (Or.inr rfl)
  rw [← hr0] at hap0
  rw [← hr1] at hap1
  have hq_frac : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hq1_pos]; linarith
  have hdiff_eq : |(Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) - a| =
      Real.iterLog 4 x / ((q : ℝ) - 1) := by
    have heq : (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) - a =
        -(Real.iterLog 4 x / ((q : ℝ) - 1)) := by dsimp [a]; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hl4_pos.le hq1_pos.le)]
  have hdiv_le : Real.iterLog 4 x / ((q : ℝ) - 1) ≤ 2 * Real.iterLog 4 x / (q : ℝ) := by
    rw [div_le_div_iff₀ hq1_pos (by positivity)]
    nlinarith
  have hsub0 : |(r 0 : ℝ) - a| ≤
      C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) + 2 * Real.iterLog 4 x / (q : ℝ) := by
    have htri :=
      abs_sub_le ((r 0 : ℝ)) ((Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1)) a
    linarith
  have hsub1 : |(r 1 : ℝ) - a| ≤
      C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) + 2 * Real.iterLog 4 x / (q : ℝ) := by
    have htri :=
      abs_sub_le ((r 1 : ℝ)) ((Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1)) a
    linarith
  have hpois_diff : |(Measure.pi (fun i : Fin 2 ↦
      poissonMeasure (if i = 0 then r 0 else r 1))).real E - poissonOccProb h a| ≤
      2 * (C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) + 2 * Real.iterLog 4 x / (q : ℝ)) := by
    rw [hr_occ]
    rcases h with i | ⟨⟩
    · rw [poissonOccProb_inl]
      have h1 := abs_poissonTailProb_sub_le (k := i.1 + 2) (by omega) (r 0).coe_nonneg ha_nn
      have hnn : 0 ≤ C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) +
          2 * Real.iterLog 4 x / (q : ℝ) := by
        have : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      linarith
    · rw [poissonOccProb_inr, poissonTwoSidedProb_def]
      have h1 := abs_one_sub_exp_mul_sub_sq_le (r 0).coe_nonneg (r 1).coe_nonneg ha_nn
      linarith
  have hint_eq' : ∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P =
      (P.map (fun ω ↦ ∑ p : J, X p ω)).real E := hint_eq
  have htri := abs_sub_le (∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P)
    ((Measure.pi (fun i : Fin 2 ↦ poissonMeasure (if i = 0 then r 0 else r 1))).real E)
    (poissonOccProb h a)
  have htv' : |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P -
      (Measure.pi (fun i : Fin 2 ↦ poissonMeasure (if i = 0 then r 0 else r 1))).real E| ≤
      16 / (q : ℝ) ^ 2 := by
    rwa [hint_eq']
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hsum_lin : 16 / (q : ℝ) ^ 2 +
      2 * (C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) + 2 * Real.iterLog 4 x / (q : ℝ)) =
      16 / (q : ℝ) ^ 2 + 2 * C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) +
        4 * Real.iterLog 4 x / (q : ℝ) := by ring
  calc |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - poissonOccProb h a|
      ≤ 16 / (q : ℝ) ^ 2 +
          2 * (C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) + 2 * Real.iterLog 4 x / (q : ℝ)) :=
        htri.trans (add_le_add htv' hpois_diff)
    _ ≤ (2 * C₁ + 20) * ((Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) +
          ((q : ℝ) ^ 2)⁻¹) := by
        have hqpos : (0 : ℝ) < q := by positivity
        have h1 : 16 / (q : ℝ) ^ 2 ≤ (2 * C₁ + 20) * ((q : ℝ) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : 2 * C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) ≤
            (2 * C₁ + 20) * (Real.log (2 * (q : ℝ)) / (q : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_nn hqpos.le)
        have h3 : 4 * Real.iterLog 4 x / (q : ℝ) ≤
            (2 * C₁ + 20) * (Real.iterLog 4 x / (q : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hl4_pos.le hqpos.le)
        have h4 : (2 * C₁ + 20) * ((Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) +
            ((q : ℝ) ^ 2)⁻¹) = (2 * C₁ + 20) * (Real.iterLog 4 x / (q : ℝ)) +
            (2 * C₁ + 20) * (Real.log (2 * (q : ℝ)) / (q : ℝ)) +
            (2 * C₁ + 20) * ((q : ℝ) ^ 2)⁻¹ := by ring
        linarith

private lemma poissonOccProb_nonneg {K : ℕ} (h : Fin K ⊕ Unit) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ poissonOccProb h a := by
  rcases h with i | ⟨⟩
  · rw [poissonOccProb_inl]; exact poissonTailProb_nonneg ha
  · rw [poissonOccProb_inr]; exact poissonTwoSidedProb_nonneg a

private lemma poissonOccProb_le_sq {K : ℕ} (h : Fin K ⊕ Unit) {a : ℝ} (ha : 0 ≤ a) :
    poissonOccProb h a ≤ a ^ 2 := by
  rcases h with i | ⟨⟩
  · rw [poissonOccProb_inl]; exact poissonTailProb_le_sq (by omega) ha
  · rw [poissonOccProb_inr]; exact poissonTwoSidedProb_le_sq ha

private lemma summable_poissonOccProb {K : ℕ} (h : Fin K ⊕ Unit) {L : ℝ} (hL : 0 ≤ L) :
    Summable fun q : ℕ ↦
      if q.Prime ∧ 5 ≤ q then poissonOccProb h (L / ((q : ℝ) - 1)) else 0 := by
  refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_)
    ((EulerProduct.summable_prime_one_div_sq).mul_left (4 * L ^ 2))
  · split_ifs with hq
    · exact poissonOccProb_nonneg h (div_nonneg hL (by
        have : (5 : ℝ) ≤ q := by exact_mod_cast hq.2
        linarith))
    · exact le_rfl
  · by_cases hq : q.Prime ∧ 5 ≤ q
    · have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq.2
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have ha : 0 ≤ L / ((q : ℝ) - 1) := div_nonneg hL hq1.le
      have hdiv : L / ((q : ℝ) - 1) ≤ 2 * L / (q : ℝ) := by
        rw [div_le_div_iff₀ hq1 (by positivity)]; nlinarith
      simp only [hq]
      calc poissonOccProb h (L / ((q : ℝ) - 1))
          ≤ (L / ((q : ℝ) - 1)) ^ 2 := poissonOccProb_le_sq h ha
        _ ≤ (2 * L / (q : ℝ)) ^ 2 := pow_le_pow_left₀ ha hdiv 2
        _ = 4 * L ^ 2 * (1 / (q : ℝ) ^ 2) := by ring
    · simp only [hq, ↓reduceIte]
      split_ifs <;> positivity

/-- **Bernoulli-model mean approximation (`eq:modelmean`)**: for `K ≥ 1`, summing
`modelThresholdInd` over primes `5 ≤ q ≤ Q(x)` approximates the full Poisson-model tsum within
`O_K(log_3 x)`. -/
theorem abs_integral_sum_modelThreshold_sub_tsum_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ h : Fin K ⊕ Unit,
      |∫ ω, (∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·),
          modelThresholdInd (cutoffY x) h q ω) ∂bernoulliPrimeMeasure (cutoffY x) -
          ∑' q : ℕ, (if q.Prime ∧ 5 ≤ q then
            poissonOccProb h (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)| ≤
        C * Real.iterLog 3 x := by
  obtain ⟨C₁, hC₁, hPoint⟩ := abs_integral_modelThreshold_sub_poissonOccProb_le K hK
  refine ⟨81 * C₁ + 10, by positivity, ?_⟩
  filter_upwards [hPoint, eventually_cutoff_ranges,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 1]
    with x hxPt _hxCut hl2_ge hl3_ge hl4_ge h
  have hl2_pos : 0 < Real.iterLog 2 x := lt_of_lt_of_le (Real.exp_pos 1) hl2_ge
  have hQ_gt : Real.exp 1 < cutoffQ x := by
    rw [cutoffQ_def]
    have he1 : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow : Real.exp 1 < (Real.exp 1) ^ 5 := lt_self_pow₀ he1 (by omega)
    exact hpow.trans_le (pow_le_pow_left₀ (Real.exp_pos 1).le hl2_ge 5)
  have hQ_ge2 : 2 ≤ cutoffQ x := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  let Q_fin := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)
  let P := bernoulliPrimeMeasure (cutoffY x)
  let f : ℕ → ℝ := fun q ↦
    if q.Prime ∧ 5 ≤ q then poissonOccProb h (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0
  have hInt_sum : ∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h q ω) ∂P =
      ∑ q ∈ Q_fin, ∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P :=
    integral_finsetSum Q_fin fun _ _ ↦ Integrable.of_finite
  have hSum_f : Summable f := summable_poissonOccProb h hl2_pos.le
  have htsum_split : ∑' q : ℕ, f q = (∑ q ∈ Q_fin, f q) +
      ∑' q : ℕ, if q ∉ Q_fin then f q else 0 := by
    have hf_split : ∀ q, f q = (if q ∈ Q_fin then f q else 0) +
        (if q ∉ Q_fin then f q else 0) := fun q ↦ by
      by_cases hq : q ∈ Q_fin <;> simp [hq]
    have hs1 : Summable fun q : ℕ ↦ if q ∈ Q_fin then f q else 0 :=
      summable_of_ne_finset_zero (s := Q_fin)
        fun q hq ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hq
    have hs2 : Summable fun q : ℕ ↦ if q ∉ Q_fin then f q else 0 :=
      Summable.of_norm_bounded_eventually hSum_f.norm
        (Filter.Eventually.of_forall fun q ↦ by
          by_cases hq : q ∈ Q_fin
          · simp only [hq, not_true_eq_false, ↓reduceIte, norm_zero, norm_nonneg]
          · simp only [hq, not_false_eq_true, ↓reduceIte, le_rfl])
    have hs1_eq : (∑' q : ℕ, if q ∈ Q_fin then f q else 0) = ∑ q ∈ Q_fin, f q := by
      rw [tsum_eq_sum (s := Q_fin) fun q hq ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hq]
      exact Finset.sum_congr rfl fun q hq ↦ ite_eq_left_iff.mpr fun hm ↦ absurd hq hm
    rw [tsum_congr hf_split, hs1.tsum_add hs2, hs1_eq]
  have hmain_sum : ∑ q ∈ Q_fin,
      |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q| ≤
      C₁ * (Real.iterLog 4 x * EulerProduct.mertensSecondSum (cutoffQ x) +
        2 * (Real.log (cutoffQ x) + 7) + 2) := by
    have hterm : ∀ q ∈ Q_fin,
        |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q| ≤
          C₁ * ((Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) +
            ((q : ℝ) ^ 2)⁻¹) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primesLE hq'.1
      have hq5 : 5 ≤ q := hq'.2
      have hqQ : (q : ℝ) ≤ cutoffQ x :=
        (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hq'.1)).trans (Nat.floor_le (by linarith))
      simpa [f, hq_pr, hq5] using hxPt q hq_pr hq5 hqQ h
    calc ∑ q ∈ Q_fin, |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q|
        ≤ ∑ q ∈ Q_fin, C₁ * ((Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) +
            ((q : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hterm
      _ = C₁ * (Real.iterLog 4 x * (∑ q ∈ Q_fin, (1 / (q : ℝ))) +
            (∑ q ∈ Q_fin, Real.log (2 * (q : ℝ)) / (q : ℝ)) +
            (∑ q ∈ Q_fin, ((q : ℝ) ^ 2)⁻¹)) := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_add_distrib, add_div, Finset.sum_add_distrib]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ C₁ * (Real.iterLog 4 x * EulerProduct.mertensSecondSum (cutoffQ x) +
            2 * (Real.log (cutoffQ x) + 7) + 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hC₁.le
          · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [EulerProduct.mertensSecondSum_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
          · have hlog_le : ∀ q ∈ Q_fin, Real.log (2 * (q : ℝ)) / (q : ℝ) ≤
                2 * (Real.log (q : ℝ) / (q : ℝ)) := fun q hq ↦ by
              have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2
              have hqpos : (0 : ℝ) < q := by positivity
              rw [Real.log_mul (by norm_num) hqpos.ne', ← mul_div_assoc]
              have h2q : Real.log 2 ≤ Real.log (q : ℝ) :=
                Real.log_le_log zero_lt_two (by linarith)
              exact div_le_div_of_nonneg_right (by linarith) hqpos.le
            calc ∑ q ∈ Q_fin, Real.log (2 * (q : ℝ)) / (q : ℝ)
                ≤ ∑ q ∈ Q_fin, 2 * (Real.log (q : ℝ) / (q : ℝ)) :=
                  Finset.sum_le_sum hlog_le
              _ = 2 * ∑ q ∈ Q_fin, Real.log (q : ℝ) / (q : ℝ) := by
                  rw [← Finset.mul_sum]
              _ ≤ 2 * ∑ q ∈ Nat.primesLE ⌊cutoffQ x⌋₊,
                    Real.log (q : ℝ) / (q : ℝ) := by
                  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun p hp _ ↦ div_nonneg (Real.log_nonneg (by
                      exact_mod_cast (Nat.two_le_of_mem_primesLE hp).trans' (by norm_num)))
                      (Nat.cast_nonneg p))
              _ ≤ 2 * (Real.log (cutoffQ x) + 7) := by
                  have habs := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hQ_ge2
                  linarith [(abs_le.mp habs).2]
          · have hsub : Q_fin ⊆ Finset.Icc 1 ⌊cutoffQ x⌋₊ := fun q hq ↦ by
              have h1 := (Finset.mem_filter.mp hq).1
              exact Finset.mem_Icc.mpr ⟨(Nat.one_lt_of_mem_primesLE h1).le,
                Nat.le_of_mem_primesLE h1⟩
            calc ∑ q ∈ Q_fin, ((q : ℝ) ^ 2)⁻¹
                ≤ ∑ q ∈ Finset.Icc 1 ⌊cutoffQ x⌋₊, (1 / ((q : ℝ) ^ 2)) := by
                  simp_rw [← one_div]
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
              _ ≤ 2 := Nat.sum_inv_sq_Icc_le_two _
  have hmert_le : EulerProduct.mertensSecondSum (cutoffQ x) ≤
      Real.iterLog 4 x + Real.log 5 + 15 + EulerProduct.meisselMertensConstant := by
    have hmm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hQ_ge2
    have hlogQ : Real.log (cutoffQ x) = 5 * Real.iterLog 3 x := by
      rw [cutoffQ_def, Real.log_pow, Real.iterLog_succ 2 x]; norm_num
    have hllQ : Real.log (Real.log (cutoffQ x)) = Real.log 5 + Real.iterLog 4 x := by
      rw [hlogQ, Real.log_mul (by norm_num) (by linarith), Real.iterLog_succ 3 x]
    have hinv : 15 / Real.log (cutoffQ x) ≤ 15 := by
      have : 1 ≤ Real.log (cutoffQ x) := by rw [hlogQ]; linarith
      exact div_le_self (by norm_num) this
    linarith [(abs_le.mp hmm).2]
  have hlogQ_eq : Real.log (cutoffQ x) = 5 * Real.iterLog 3 x := by
    rw [cutoffQ_def, Real.log_pow, Real.iterLog_succ 2 x]; norm_num
  have hl4_sq_le : (Real.iterLog 4 x) ^ 2 ≤ 2 * Real.iterLog 3 x := by
    have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.iterLog 4 x) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hs
    have hexp : Real.exp (Real.iterLog 4 x) = Real.iterLog 3 x := by
      rw [Real.iterLog_succ 3 x, Real.exp_log (by linarith)]
    linarith [sq_nonneg (Real.iterLog 4 x)]
  have htail_le : (∑' q : ℕ, if q ∉ Q_fin then f q else 0) ≤ 7 := by
    have hle_pt : ∀ q : ℕ, (if q ∉ Q_fin then f q else 0) ≤
        4 * (Real.iterLog 2 x) ^ 2 *
          (if q.Prime ∧ cutoffQ x < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0) := by
      intro q
      by_cases hnq : q ∈ Q_fin
      · simp only [hnq, not_true_eq_false, ↓reduceIte]
        exact mul_nonneg (by positivity) (by split_ifs <;> positivity)
      · simp only [hnq, not_false_eq_true, ↓reduceIte, f]
        by_cases hf : q.Prime ∧ 5 ≤ q
        · have hgt : cutoffQ x < (q : ℝ) := by
            by_contra hle
            have hqQ : (q : ℝ) ≤ cutoffQ x := not_lt.mp hle
            exact hnq (Finset.mem_filter.mpr
              ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hqQ, hf.1⟩, hf.2⟩)
          have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hf.2
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          have ha : 0 ≤ Real.iterLog 2 x / ((q : ℝ) - 1) := div_nonneg hl2_pos.le hq1.le
          have hdiv : Real.iterLog 2 x / ((q : ℝ) - 1) ≤ 2 * Real.iterLog 2 x / (q : ℝ) := by
            rw [div_le_div_iff₀ hq1 (by positivity)]; nlinarith
          simp only [hf, hgt, and_self]
          calc poissonOccProb h (Real.iterLog 2 x / ((q : ℝ) - 1))
              ≤ (Real.iterLog 2 x / ((q : ℝ) - 1)) ^ 2 := poissonOccProb_le_sq h ha
            _ ≤ (2 * Real.iterLog 2 x / (q : ℝ)) ^ 2 := pow_le_pow_left₀ ha hdiv 2
            _ = 4 * (Real.iterLog 2 x) ^ 2 * (1 / (q : ℝ) ^ 2) := by ring
        · simp only [hf]
          exact mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have hsum1 : Summable fun q : ℕ ↦ if q ∉ Q_fin then f q else 0 :=
      Summable.of_nonneg_of_le (fun q ↦ by
        by_cases hnq : q ∈ Q_fin
        · simp [hnq]
        · simp only [hnq, not_false_eq_true, ↓reduceIte, f]
          by_cases hf : q.Prime ∧ 5 ≤ q
          · simp only [hf]
            have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hf.2
            exact poissonOccProb_nonneg h (div_nonneg hl2_pos.le (by linarith))
          · simp [hf]) hle_pt
        ((EulerProduct.summable_prime_gt_one_div_sq (cutoffQ x)).mul_left _)
    have htsum1 : (∑' q : ℕ, if q ∉ Q_fin then f q else 0) ≤
        4 * (Real.iterLog 2 x) ^ 2 *
          ∑' q : ℕ, if q.Prime ∧ cutoffQ x < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 := by
      simpa only [tsum_mul_left] using
        Summable.tsum_le_tsum hle_pt hsum1
          ((EulerProduct.summable_prime_gt_one_div_sq (cutoffQ x)).mul_left _)
    have hgt_bound := EulerProduct.tsum_prime_gt_one_div_sq_le hQ_gt
    have hlog4_le : Real.log 4 ≤ 2 := by
      calc Real.log 4 = Real.log (2 ^ 2) := by norm_num
        _ = 2 * Real.log 2 := Real.log_pow 2 2
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left Real.log_two_le_one zero_le_two
        _ = 2 := by ring
    have hprod_le : 4 * (Real.iterLog 2 x) ^ 2 *
        (4 * Real.log 4 / (cutoffQ x * Real.log (cutoffQ x))) ≤ 7 := by
      rw [hlogQ_eq, cutoffQ_def]
      have hden : (Real.iterLog 2 x) ^ 5 * 5 ≤
          (Real.iterLog 2 x) ^ 5 * (5 * Real.iterLog 3 x) := by
        nlinarith [hl3_ge, pow_pos hl2_pos 5]
      have hdiv : 4 * (Real.iterLog 2 x) ^ 2 *
          (4 * Real.log 4 / ((Real.iterLog 2 x) ^ 5 * (5 * Real.iterLog 3 x))) ≤
          4 * (Real.iterLog 2 x) ^ 2 * (8 / ((Real.iterLog 2 x) ^ 5 * 5)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by norm_num) (by linarith) (by positivity) hden) (by positivity)
      have hl2_ge1 : 1 ≤ Real.iterLog 2 x := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
      have hl2_3 : (1 : ℝ) ≤ (Real.iterLog 2 x) ^ 3 := one_le_pow₀ hl2_ge1
      have heq : 4 * (Real.iterLog 2 x) ^ 2 * (8 / ((Real.iterLog 2 x) ^ 5 * 5)) =
          (32 / 5 : ℝ) * ((Real.iterLog 2 x) ^ 3)⁻¹ := by
        field_simp; norm_num
      rw [heq] at hdiv
      have hinv : (32 / 5 : ℝ) * ((Real.iterLog 2 x) ^ 3)⁻¹ ≤ 32 / 5 * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ hl2_3
      linarith
    exact htsum1.trans ((mul_le_mul_of_nonneg_left hgt_bound (by positivity)).trans hprod_le)
  have htail_nn : 0 ≤ ∑' q : ℕ, if q ∉ Q_fin then f q else 0 :=
    tsum_nonneg fun q ↦ by
      by_cases hnq : q ∈ Q_fin
      · simp [hnq]
      · simp only [hnq, not_false_eq_true, ↓reduceIte, f]
        by_cases hf : q.Prime ∧ 5 ≤ q
        · simp only [hf]
          have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hf.2
          exact poissonOccProb_nonneg h (div_nonneg hl2_pos.le (by linarith))
        · simp [hf]
  have hl4_le_l3 : Real.iterLog 4 x ≤ Real.iterLog 3 x := iterLog_succ_le (by linarith)
  have hmm_le : EulerProduct.meisselMertensConstant ≤ 32 := by
    have hmm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (x := 2) le_rfl
    have hm2 := EulerProduct.mertensSecondSum_two
    have hll2_ge : -1 ≤ Real.log (Real.log 2) := by
      have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
        Real.log_le_log (by norm_num) Real.half_le_log_two
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
      linarith [Real.log_two_le_one]
    have h15 : 15 / Real.log 2 ≤ 30 := by
      have := Real.half_le_log_two
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith [(abs_le.mp hmm).1]
  have hconst_le : Real.log 5 + 15 + EulerProduct.meisselMertensConstant ≤ 52 := by
    have h1 : Real.log 5 ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hmert_prod : Real.iterLog 4 x * EulerProduct.mertensSecondSum (cutoffQ x) ≤
      54 * Real.iterLog 3 x := by
    calc Real.iterLog 4 x * EulerProduct.mertensSecondSum (cutoffQ x)
        ≤ Real.iterLog 4 x * (Real.iterLog 4 x + 52) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (Real.iterLog 4 x) ^ 2 + 52 * Real.iterLog 4 x := by ring
      _ ≤ 2 * Real.iterLog 3 x + 52 * Real.iterLog 3 x := by linarith
      _ = 54 * Real.iterLog 3 x := by ring
  have hmain_bound : ∑ q ∈ Q_fin,
      |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q| ≤
      81 * C₁ * Real.iterLog 3 x := by
    refine hmain_sum.trans ?_
    have h2 : 2 * (Real.log (cutoffQ x) + 7) + 2 ≤ 27 * Real.iterLog 3 x := by
      rw [hlogQ_eq]; linarith
    have h3 : Real.iterLog 4 x * EulerProduct.mertensSecondSum (cutoffQ x) +
        2 * (Real.log (cutoffQ x) + 7) + 2 ≤ 81 * Real.iterLog 3 x := by linarith
    calc C₁ * (Real.iterLog 4 x * EulerProduct.mertensSecondSum (cutoffQ x) +
          2 * (Real.log (cutoffQ x) + 7) + 2)
        ≤ C₁ * (81 * Real.iterLog 3 x) := mul_le_mul_of_nonneg_left h3 hC₁.le
      _ = 81 * C₁ * Real.iterLog 3 x := by ring
  have hdiff :
      ∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h q ω) ∂P - ∑' q : ℕ, f q =
      (∑ q ∈ Q_fin, (∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q)) -
        ∑' q : ℕ, if q ∉ Q_fin then f q else 0 := by
    rw [hInt_sum, htsum_split, Finset.sum_sub_distrib]; ring
  rw [hdiff]
  calc |(∑ q ∈ Q_fin, (∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q)) -
          ∑' q : ℕ, if q ∉ Q_fin then f q else 0|
      ≤ |∑ q ∈ Q_fin, (∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q)| +
          |∑' q : ℕ, if q ∉ Q_fin then f q else 0| := abs_sub _ _
    _ ≤ (∑ q ∈ Q_fin, |∫ ω, modelThresholdInd (cutoffY x) h q ω ∂P - f q|) +
          (∑' q : ℕ, if q ∉ Q_fin then f q else 0) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (by rw [abs_of_nonneg htail_nn])
    _ ≤ 81 * C₁ * Real.iterLog 3 x + 7 := add_le_add hmain_bound htail_le
    _ ≤ (81 * C₁ + 10) * Real.iterLog 3 x := by nlinarith

/-- **Coordinate-sum mean approximation (`eq:Zmean`)**: for `K ≥ 2`, the expected random-model
vector `E_B Z_i` agrees with `centerVec K x i` within `O_K(log_3 x)`. -/
theorem abs_integral_modelCoordSum_sub_centerVec_le (K : ℕ) (hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1),
      |∫ ω, modelCoordSum K x i ω ∂bernoulliPrimeMeasure (cutoffY x) -
          centerVec K x i| ≤ C * Real.iterLog 3 x := by
  obtain ⟨C, hC, hMean⟩ := abs_integral_sum_modelThreshold_sub_tsum_le (K + 1) (by omega)
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hMean, (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0]
    with x hx hl2_nn hl3_nn i
  let Q_fin := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)
  let P := bernoulliPrimeMeasure (cutoffY x)
  by_cases hi0 : i.1 = 0
  · let h₀ : Fin (K + 1) ⊕ Unit := Sum.inl ⟨0, by omega⟩
    have hZ : modelCoordSum K x i =
        fun ω ↦ ∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h₀ q ω := by
      ext ω
      rw [modelCoordSum_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [modelCoordInd_def, hi0, modelThresholdInd_def, h₀]
    have hC_eq : centerVec K x i =
        ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
          poissonOccProb h₀ (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0 := by
      simp only [centerVec_def, hi0, ↓reduceIte, centerW_def]
      congr 1; funext q
      split_ifs with hq
      · simp only [h₀, poissonOccProb_inl, zero_add, poissonTailProb_two]
        ring_nf
      · rfl
    rw [hZ, hC_eq]
    exact (hx h₀).trans (by nlinarith)
  · by_cases hi1 : i.1 = 1
    · let h₁ : Fin (K + 1) ⊕ Unit := Sum.inr ()
      have hZ : modelCoordSum K x i =
          fun ω ↦ ∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h₁ q ω := by
        ext ω
        rw [modelCoordSum_def]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp [modelCoordInd_def, hi1, modelThresholdInd_def, h₁]
      have hC_eq : centerVec K x i =
          ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
            poissonOccProb h₁ (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0 := by
        simp only [centerVec_def, hi1, ↓reduceIte, centerC_def, Nat.one_ne_zero]
        congr 1; funext q
        split_ifs with hq
        · simp only [h₁, poissonOccProb_inr, poissonTwoSidedProb_def]
          ring_nf
        · rfl
      rw [hZ, hC_eq]
      exact (hx h₁).trans (by nlinarith)
    · have hi2 : 2 ≤ i.1 := by omega
      have hik : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      let h_a : Fin (K + 1) ⊕ Unit := Sum.inl ⟨i.1 - 2, by omega⟩
      let h_b : Fin (K + 1) ⊕ Unit := Sum.inl ⟨i.1 - 1, by omega⟩
      have hZ : modelCoordSum K x i = fun ω ↦
          (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_a q ω) -
            (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_b q ω) := by
        ext ω
        rw [modelCoordSum_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [modelCoordInd_def, hi0, hi1, ↓reduceIte, modelThresholdInd_def, h_a, h_b]
        rw [show i.1 - 2 + 2 = i.1 by omega, show i.1 - 1 + 2 = i.1 + 1 by omega]
        by_cases hle1 : i.1 ≤ modelClassCountPlus (cutoffY x) q ω <;>
          by_cases hle2 : i.1 + 1 ≤ modelClassCountPlus (cutoffY x) q ω
        · have hne : modelClassCountPlus (cutoffY x) q ω ≠ i.1 := by omega
          simp [hle1, hle2, hne]
        · have heq : modelClassCountPlus (cutoffY x) q ω = i.1 := by omega
          simp [heq]
        · omega
        · have hne : modelClassCountPlus (cutoffY x) q ω ≠ i.1 := by omega
          simp [hle1, hle2, hne]
      have hSum_a := summable_poissonOccProb h_a hl2_nn
      have hSum_b := summable_poissonOccProb h_b hl2_nn
      have hC_eq : centerVec K x i =
          (∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
            poissonOccProb h_a (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0) -
          (∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
            poissonOccProb h_b (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0) := by
        rw [← hSum_a.tsum_sub hSum_b]
        simp only [centerVec_def, hi0, hi1, ↓reduceIte, centerB_def, ← tsum_mul_left]
        congr 1; funext q
        split_ifs with hq
        · simp only [h_a, h_b, poissonOccProb_inl]
          rw [show i.1 - 2 + 2 = i.1 by omega, show i.1 - 1 + 2 = i.1 + 1 by omega,
            poissonTailProb_sub_succ, poissonExactProb_def]
          ring
        · ring
      have hInt : ∫ ω, modelCoordSum K x i ω ∂P =
          (∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_a q ω) ∂P) -
            (∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_b q ω) ∂P) := by
        rw [hZ]
        exact integral_sub Integrable.of_finite Integrable.of_finite
      rw [hInt, hC_eq]
      have hsub_eq :
          (∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_a q ω) ∂P) -
            (∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_b q ω) ∂P) -
            ((∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
                poissonOccProb h_a (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0) -
              (∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
                poissonOccProb h_b (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)) =
          ((∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_a q ω) ∂P) -
            (∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
              poissonOccProb h_a (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)) -
          ((∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_b q ω) ∂P) -
            (∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
              poissonOccProb h_b (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)) := by
        ring
      rw [hsub_eq]
      calc |((∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_a q ω) ∂P) - _) -
              ((∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_b q ω) ∂P) - _)|
          ≤ |∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_a q ω) ∂P -
                ∑' q : ℕ, (if q.Prime ∧ 5 ≤ q then
                  poissonOccProb h_a (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)| +
              |∫ ω, (∑ q ∈ Q_fin, modelThresholdInd (cutoffY x) h_b q ω) ∂P -
                ∑' q : ℕ, (if q.Prime ∧ 5 ≤ q then
                  poissonOccProb h_b (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)| :=
            abs_sub _ _
        _ ≤ C * Real.iterLog 3 x + C * Real.iterLog 3 x := add_le_add (hx h_a) (hx h_b)
        _ = 2 * C * Real.iterLog 3 x := by ring

end LeCamAndModelMeans

end ProbabilityTheory

end
