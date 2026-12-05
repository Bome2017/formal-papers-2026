module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import PaperLib.NumberTheory.Analytic.VaalerApproximation
import PaperLib.NumberTheory.ExponentialSum.PowerPhase
import Papers.arxiv_2608_18356.CountingIntegral
import Papers.arxiv_2608_18356.MeanValue
import Papers.arxiv_2608_18356.SingularIntegral

/-!
# Asymptotics for the Floored Real-Exponent Waring Problem

Formalizes Corollary 1.2 (`\label{cor:Gbound2}`) from Ataleshvara Bhargava, *Mean Value Estimates
for a Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`), establishing the asymptotic formula for the
floored representation count $R_{s,\theta}(N)$ and the upper bound
$\widetilde{G}_1(\theta) \le \theta^2 + 9\theta^{3/2} + 1$ for every non-integer $\theta > 3$
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.18356».hasFloorWaringAsymptotic_of_general`: asymptotic formula for
  `floorWaringCount s θ N` under the general Diophantine-pair mean-value threshold.
- `Papers.«arxiv-2608.18356».hasFloorWaringAsymptotic_of_le`: asymptotic formula for
  `floorWaringCount s θ N` whenever `θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ (s : ℝ)`.
- `Papers.«arxiv-2608.18356».minVarsFloorWaring_le`: the bound
  `(minVarsFloorWaring θ : ℝ) ≤ θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) + 1` (`\label{cor:Gbound2}`).
- `Papers.«arxiv-2608.18356».not_hasFloorWaringAsymptotic_one` and
  `Papers.«arxiv-2608.18356».two_le_minVarsFloorWaring`: nontriviality witness
  `2 ≤ minVarsFloorWaring θ`.

## Source correspondence

Corresponds to Corollary 1.2 (`\label{cor:Gbound2}`, lines 136--144) in
`MeanValEstimates.tex` (`arXiv:2608.18356`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_18356

open CircleMethod MeasureTheory Set
open scoped BigOperators

/-! ### 1. Circle-method representation and second-moment bound for the floored sum -/

private lemma prod_stdExp_eq_stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, stdExp_add]

private lemma integral_Icc_half_stdExp_mul_int (m : ℤ) :
    ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), stdExp (α * (m : ℝ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  by_cases hm : m = 0
  · subst hm; simp; norm_num
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm]
    set G : ℝ → ℂ := fun α ↦ stdExp (α * (m : ℝ)) / c
    have hG_deriv : ∀ α ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt G (stdExp (α * (m : ℝ))) α := fun α _ ↦ by
      refine (((hasDerivAt_stdExp (α * (m : ℝ))).scomp α
        ((hasDerivAt_id α).mul_const (m : ℝ))).div_const c).congr_deriv ?_
      rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (by dsimp [G]; fun_prop) hG_deriv (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    dsimp [G]
    rw [← sub_div, show (1 / 2 : ℝ) * (m : ℝ) = (-1 / 2 : ℝ) * (m : ℝ) + (m : ℤ) by ring,
      stdExp_add_intCast, sub_self, zero_div]

private lemma floorWaringCount_eq_integral_Icc_half {s N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 < θ) :
    let P : ℝ := (2 * (N : ℝ)) ^ θ⁻¹
    (floorWaringCount s θ N : ℂ) =
      ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))) ^ s *
          stdExp (-α * (N : ℝ)) := by
  intro P
  have hPθ : P ^ θ = 2 * (N : ℝ) := Real.rpow_inv_rpow (by positivity) hθ.ne'
  let box : Finset ℕ := Finset.Icc 1 ⌊P⌋₊
  let B : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ box
  have hset_eq :
      {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N} =
        ↑(B.filter fun x ↦ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N) := by
    ext x; simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter]
    refine ⟨fun ⟨hx1, hxsum⟩ ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hx1 i, ?_⟩,
      hxsum⟩, fun ⟨hxB, hxsum⟩ ↦ ⟨fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1,
        hxsum⟩⟩
    have hsingle : ⌊(x i : ℝ) ^ θ⌋₊ ≤ N := (Finset.single_le_sum (f := fun j ↦ ⌊(x j : ℝ) ^ θ⌋₊)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hxsum
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)]
    have hlt_pow : (x i : ℝ) ^ θ < P ^ θ := (Nat.lt_floor_add_one _).trans_le
      ((by exact_mod_cast Nat.succ_le_succ hsingle : (⌊(x i : ℝ) ^ θ⌋₊ : ℝ) + 1 ≤ N + 1).trans
        (hPθ ▸ hN1))
    have hxi_pos : 0 < (x i : ℝ) := Nat.cast_pos.mpr (hx1 i)
    have hr := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hxi_pos θ).le hlt_pow (inv_pos.mpr hθ)
    rw [← Real.rpow_mul hxi_pos.le, mul_inv_cancel₀ hθ.ne', Real.rpow_one,
      Real.rpow_rpow_inv (by positivity) hθ.ne'] at hr
    exact Nat.le_floor hr.le
  have hcard : floorWaringCount s θ N =
      (B.filter fun x ↦ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N).card := by
    rw [floorWaringCount_def, hset_eq, Set.ncard_coe_finset]
  have hexpand : ∀ α : ℝ,
      (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))) ^ s *
          stdExp (-α * (N : ℝ)) =
        ∑ x ∈ B, stdExp (α * (((∑ i : Fin s, (⌊(x i : ℝ) ^ θ⌋₊ : ℤ)) - (N : ℤ) : ℤ) : ℝ)) :=
    fun α ↦ by
      have hpow : (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))) ^ s =
          ∑ x ∈ B, ∏ i : Fin s, stdExp (α * (⌊(x i : ℝ) ^ θ⌋₊ : ℝ)) := by
        simpa [B, box] using Finset.prod_univ_sum (fun (_ : Fin s) ↦ box)
          (fun _ x ↦ stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ)))
      rw [hpow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [prod_stdExp_eq_stdExp_sum Finset.univ _, ← stdExp_add]
      congr 1; push_cast; simp only [mul_sub, Finset.mul_sum]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun _ _ ↦
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc),
    Finset.sum_congr rfl fun x _ ↦ integral_Icc_half_stdExp_mul_int _,
    hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : (∑ i : Fin s, (⌊(x i : ℝ) ^ θ⌋₊ : ℤ)) - (N : ℤ) = 0 ↔
      ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N := by rw [sub_eq_zero]; exact_mod_cast Iff.rfl
  split_ifs with h1 h2 h2 <;> simp_all

private lemma integral_Icc_half_floorSum_norm_pow_le {θ P : ℝ} (hP : 1 ≤ P) {r : ℕ}
    (hr1 : 1 ≤ r) :
    ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 2) * (r : ℝ) *
        ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) := by
  let box : Finset ℕ := Finset.Icc 1 ⌊P⌋₊
  let F : ℝ → ℂ := fun α ↦ ∑ x ∈ box, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))
  let B : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ box
  have hexpand : ∀ α : ℝ, ((‖F α‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p ∈ B ×ˢ B, stdExp (α *
        (((∑ i : Fin r, (⌊(p.1 i : ℝ) ^ θ⌋₊ : ℤ)) -
          ∑ i : Fin r, (⌊(p.2 i : ℝ) ^ θ⌋₊ : ℤ) : ℤ) : ℝ)) := fun α ↦ by
    have hnorm : ((‖F α‖ ^ (2 * r) : ℝ) : ℂ) = F α ^ r * star (F α) ^ r := by
      rw [← mul_pow, Complex.star_def, Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, two_mul]
    have h1 : F α ^ r = ∑ x ∈ B, ∏ i : Fin r, stdExp (α * (⌊(x i : ℝ) ^ θ⌋₊ : ℝ)) := by
      simpa [B] using Finset.prod_univ_sum (fun (_ : Fin r) ↦ box)
        (fun _ x ↦ stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ)))
    have h2 : star (F α) ^ r = ∑ y ∈ B, ∏ i : Fin r, stdExp (-α * (⌊(y i : ℝ) ^ θ⌋₊ : ℝ)) := by
      have hst : star (F α) = ∑ y ∈ box, stdExp (-α * (⌊(y : ℝ) ^ θ⌋₊ : ℝ)) := by
        dsimp [F]; rw [map_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [← Complex.star_def, star_stdExp, neg_mul]
      rw [hst]
      simpa [B] using Finset.prod_univ_sum (fun (_ : Fin r) ↦ box)
        (fun _ y ↦ stdExp (-α * (⌊(y : ℝ) ^ θ⌋₊ : ℝ)))
    rw [hnorm, h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [prod_stdExp_eq_stdExp_sum Finset.univ _, prod_stdExp_eq_stdExp_sum Finset.univ _,
      ← stdExp_add]
    congr 1; push_cast; simp only [mul_sub, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib,
      ← sub_eq_add_neg]
  have hint_real : ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖F α‖ ^ (2 * r) =
      (((B ×ˢ B).filter fun p ↦
        ∑ i : Fin r, ⌊(p.1 i : ℝ) ^ θ⌋₊ = ∑ i : Fin r, ⌊(p.2 i : ℝ) ^ θ⌋₊).card : ℝ) := by
    have hint_eq : ((∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖F α‖ ^ (2 * r) : ℝ) : ℂ) =
        (((B ×ˢ B).filter fun p ↦
          ∑ i : Fin r, ⌊(p.1 i : ℝ) ^ θ⌋₊ = ∑ i : Fin r, ⌊(p.2 i : ℝ) ^ θ⌋₊).card : ℂ) := by
      rw [← integral_complex_ofReal]; simp_rw [hexpand]
      rw [integral_finsetSum _ fun p _ ↦
          (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc,
        Finset.sum_congr rfl fun p _ ↦ integral_Icc_half_stdExp_mul_int _,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hiff : (∑ i : Fin r, (⌊(p.1 i : ℝ) ^ θ⌋₊ : ℤ)) -
            ∑ i : Fin r, (⌊(p.2 i : ℝ) ^ θ⌋₊ : ℤ) = 0 ↔
          ∑ i : Fin r, ⌊(p.1 i : ℝ) ^ θ⌋₊ = ∑ i : Fin r, ⌊(p.2 i : ℝ) ^ θ⌋₊ := by
        rw [sub_eq_zero]; exact_mod_cast Iff.rfl
      split_ifs with h1 h2 h2 <;> simp_all
    exact_mod_cast hint_eq
  have hcount_le :
      ((B ×ˢ B).filter fun p ↦
        ∑ i : Fin r, ⌊(p.1 i : ℝ) ^ θ⌋₊ = ∑ i : Fin r, ⌊(p.2 i : ℝ) ^ θ⌋₊).card ≤
      mixedMomentDiagCount θ r 0 (intFinsetIoc 0 P) (r : ℝ) 0 := by
    rw [mixedMomentDiagCount_def, mixedMomentIntervalCount_def, mixedMomentCount_def]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (fun i : Fin r ↦ (p.1 i : ℤ), fun i : Fin r ↦ (p.2 i : ℤ))) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      have hmem_Ioc : ∀ x : ℕ, 1 ≤ x ∧ x ≤ ⌊P⌋₊ → (x : ℤ) ∈ intFinsetIoc 0 P := fun x hx ↦
        mem_intFinsetIoc.mpr ⟨by exact_mod_cast hx.1,
          (by exact_mod_cast hx.2 : ((x : ℤ) : ℝ) ≤ (⌊P⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))⟩
      rw [Finset.mem_coe, mem_mixedMomentSolFinset_of_le le_rfl]
      refine ⟨?_, fun i hi ↦ absurd i.isLt (not_lt.mpr hi), ?_, fun h0 ↦ absurd h0 (by decide)⟩
      · simp only [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun i ↦ hmem_Ioc _ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp.1.1 i)),
          fun i ↦ hmem_Ioc _ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp.1.2 i))⟩
      have hfl_eq : (∑ i : Fin r, (⌊(p.1 i : ℝ) ^ θ⌋₊ : ℝ)) =
          ∑ i : Fin r, (⌊(p.2 i : ℝ) ^ θ⌋₊ : ℝ) := by exact_mod_cast hp.2
      have hdecomp : ∀ a : ℝ, 0 ≤ a → a = (⌊a⌋₊ : ℝ) + Int.fract a := fun a ha ↦ by
        have h1 : (⌊a⌋₊ : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor ha
        rw [h1, Int.floor_add_fract]
      have hsum_eq : ∑ i : Fin r, ((((p.1 i : ℤ) : ℝ) ^ θ) - (((p.2 i : ℤ) : ℝ) ^ θ)) =
          ∑ i : Fin r, (Int.fract ((p.1 i : ℝ) ^ θ) - Int.fract ((p.2 i : ℝ) ^ θ)) := by
        calc ∑ i : Fin r, ((((p.1 i : ℤ) : ℝ) ^ θ) - (((p.2 i : ℤ) : ℝ) ^ θ))
            = ∑ i : Fin r, (((⌊(p.1 i : ℝ) ^ θ⌋₊ : ℝ) - (⌊(p.2 i : ℝ) ^ θ⌋₊ : ℝ)) +
                (Int.fract ((p.1 i : ℝ) ^ θ) - Int.fract ((p.2 i : ℝ) ^ θ))) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have h1 := hdecomp ((p.1 i : ℝ) ^ θ) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                have h2 := hdecomp ((p.2 i : ℝ) ^ θ) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                simp only [Int.cast_natCast]; linarith
          _ = ∑ i : Fin r, (Int.fract ((p.1 i : ℝ) ^ θ) - Int.fract ((p.2 i : ℝ) ^ θ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hfl_eq, sub_self, zero_add]
      rw [hsum_eq]
      have hlt_sum : ∑ i : Fin r, |Int.fract ((p.1 i : ℝ) ^ θ) - Int.fract ((p.2 i : ℝ) ^ θ)| <
          ∑ _i : Fin r, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr1⟩, Finset.mem_univ _⟩ fun i _ ↦
          abs_lt.mpr ⟨by linarith [Int.fract_nonneg ((p.1 i : ℝ) ^ θ),
              Int.fract_lt_one ((p.2 i : ℝ) ^ θ)],
            by linarith [Int.fract_lt_one ((p.1 i : ℝ) ^ θ),
              Int.fract_nonneg ((p.2 i : ℝ) ^ θ)]⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt_sum
      exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hlt_sum
    · intro p₁ _ p₂ _ hp
      ext i <;> [exact Nat.cast_injective (congrFun (Prod.ext_iff.mp hp).1 i);
        exact Nat.cast_injective (congrFun (Prod.ext_iff.mp hp).2 i)]
  have hdiag := mixedMomentDiagCount_zero_deg_le_integral θ r (intFinsetIoc 0 P)
    (by positivity : (0 : ℝ) < (r : ℝ)) 0
  have hsub : Set.Icc (-((2 * (r : ℝ))⁻¹)) ((2 * (r : ℝ))⁻¹) ⊆ Set.Icc (-1 : ℝ) 1 := by
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hinv : (2 * (r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact Set.Icc_subset_Icc (by linarith) hinv
  have hint_on : IntegrableOn (fun α : ℝ ↦ ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r))
      (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_realExpSumOn θ (intFinsetIoc 0 P)).norm.pow _).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmono := setIntegral_mono_set hint_on (.of_forall fun _ ↦ by positivity)
    hsub.eventuallySubset
  exact (hint_real.trans_le ((by exact_mod_cast hcount_le : _ ≤
      (mixedMomentDiagCount θ r 0 (intFinsetIoc 0 P) (r : ℝ) 0 : ℝ)).trans hdiag)).trans
    (mul_le_mul_of_nonneg_left hmono (by positivity))

/-! ### 2. Minor-arc sup bound via Abel summation and Vaaler approximation -/

private lemma stdExp_neg_mul_eq_add_integral {α u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    stdExp (-α * u) = stdExp (-α) + 2 * Real.pi * Complex.I * α *
      ∫ t in Set.Icc (0 : ℝ) 1, if u ≤ t then stdExp (-α * t) else 0 := by
  have hind_eq : (fun t : ℝ ↦ if u ≤ t then stdExp (-α * t) else 0) =
      (Set.Ici u).indicator (fun t : ℝ ↦ stdExp (-α * t)) := by
    ext t; simp [Set.indicator_apply, Set.mem_Ici]
  have hinter_eq : Set.Icc (0 : ℝ) 1 ∩ Set.Ici u = Set.Icc u 1 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨⟨_, ht1⟩, hut⟩ ↦ ⟨hut, ht1⟩, fun ⟨hut, ht1⟩ ↦ ⟨⟨hu0.trans hut, ht1⟩, hut⟩⟩
  rw [hind_eq, setIntegral_indicator measurableSet_Ici, hinter_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu1]
  have hderiv : ∀ t ∈ Set.uIcc u 1, HasDerivAt (fun s : ℝ ↦ stdExp (-α * s))
      (-(2 * Real.pi * Complex.I * α) * stdExp (-α * t)) t := fun t _ ↦ by
    refine ((hasDerivAt_stdExp (-α * t)).scomp t
      ((hasDerivAt_id t).const_mul (-α))).congr_deriv ?_
    rw [Complex.real_smul]; push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_const_mul, mul_one] at hftc
  linear_combination hftc

private lemma floorSum_eq_abel_integral (θ P α : ℝ) :
    ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ)) =
      stdExp (-α) * realExpSumOn θ (intFinsetIoc 0 P) α +
        2 * Real.pi * Complex.I * α *
          ∫ t in Set.Icc (0 : ℝ) 1,
            stdExp (-α * t) *
              ∑ x ∈ Finset.Icc 1 ⌊P⌋₊,
                (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℂ) else 0) *
                  stdExp (α * (x : ℝ) ^ θ) := by
  have hterm : ∀ x ∈ Finset.Icc 1 ⌊P⌋₊,
      stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ)) =
        stdExp (-α) * stdExp (α * (x : ℝ) ^ θ) +
          2 * Real.pi * Complex.I * α *
            ∫ t in Set.Icc (0 : ℝ) 1,
              (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℂ) else 0) *
                stdExp (-α * t) * stdExp (α * (x : ℝ) ^ θ) := fun x _ ↦ by
    have hfl_eq : (⌊(x : ℝ) ^ θ⌋₊ : ℝ) = (x : ℝ) ^ θ - Int.fract ((x : ℝ) ^ θ) := by
      have h1 : (⌊(x : ℝ) ^ θ⌋₊ : ℝ) = (⌊(x : ℝ) ^ θ⌋ : ℝ) := by
        exact_mod_cast Int.natCast_floor_eq_floor (Real.rpow_nonneg (Nat.cast_nonneg x) θ)
      linarith [Int.floor_add_fract ((x : ℝ) ^ θ)]
    rw [hfl_eq, mul_sub, sub_eq_add_neg, stdExp_add, ← neg_mul,
      stdExp_neg_mul_eq_add_integral (Int.fract_nonneg _) (Int.fract_lt_one _).le]
    have hint_mul : stdExp (α * (x : ℝ) ^ θ) *
          (∫ t in Set.Icc (0 : ℝ) 1, if Int.fract ((x : ℝ) ^ θ) ≤ t then stdExp (-α * t) else 0) =
        ∫ t in Set.Icc (0 : ℝ) 1, (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℂ) else 0) *
          stdExp (-α * t) * stdExp (α * (x : ℝ) ^ θ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by split_ifs <;> ring
    rw [mul_add, mul_left_comm (stdExp (α * (x : ℝ) ^ θ)) (2 * Real.pi * Complex.I * α),
      hint_mul, mul_comm (stdExp (α * (x : ℝ) ^ θ)) (stdExp (-α))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← realExpSumOn_Ioc_zero_eq_sum_Icc]
  congr 2
  have hint_x : ∀ x ∈ Finset.Icc 1 ⌊P⌋₊, IntegrableOn
      (fun t : ℝ ↦ (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℂ) else 0) *
        stdExp (-α * t) * stdExp (α * (x : ℝ) ^ θ)) (Set.Icc (0 : ℝ) 1) := fun x _ ↦ by
    rw [show (fun t : ℝ ↦ (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℂ) else 0) *
        stdExp (-α * t) * stdExp (α * (x : ℝ) ^ θ)) =
        (Set.Ici (Int.fract ((x : ℝ) ^ θ))).indicator
          (fun t : ℝ ↦ stdExp (-α * t) * stdExp (α * (x : ℝ) ^ θ)) from
      funext fun t ↦ by by_cases h : Int.fract ((x : ℝ) ^ θ) ≤ t <;> simp [Set.mem_Ici, h]]
    exact ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).indicator
      measurableSet_Ici
  rw [← integral_finsetSum _ hint_x]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma le_iff_distInt_sub_half_le {u t : ℝ} (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u ≤ t ↔ Real.distInt (u - t / 2) ≤ t / 2 := by
  refine ⟨fun hut ↦ (Real.distInt_le_abs_sub_int (u - t / 2) 0).trans
    (by simpa using abs_le.mpr ⟨by linarith, by linarith⟩), fun hdist ↦ ?_⟩
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (u - t / 2)
  have hbd := abs_le.mp (hm ▸ hdist)
  have hm_le : m ≤ 0 := by
    have : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    omega
  have hm_ge : -1 ≤ m := by
    have : (-2 : ℤ) < m := by exact_mod_cast (by linarith : (-2 : ℝ) < (m : ℝ))
    omega
  rcases (by omega : m = -1 ∨ m = 0) with rfl | rfl <;> push_cast at hbd <;> linarith

private lemma stdExp_int_mul_fract_sub_half (θ : ℝ) (x : ℕ) (h : ℤ) (t : ℝ) :
    stdExp ((h : ℝ) * (Int.fract ((x : ℝ) ^ θ) - t / 2)) =
      stdExp (-(h : ℝ) * (t / 2)) * stdExp ((h : ℝ) * (x : ℝ) ^ θ) := by
  have hfr : Int.fract ((x : ℝ) ^ θ) = (x : ℝ) ^ θ - (⌊(x : ℝ) ^ θ⌋ : ℤ) := by
    linarith [Int.floor_add_fract ((x : ℝ) ^ θ)]
  rw [hfr, show (h : ℝ) * ((x : ℝ) ^ θ - (⌊(x : ℝ) ^ θ⌋ : ℤ) - t / 2) =
    (-(h : ℝ) * (t / 2) + (h : ℝ) * (x : ℝ) ^ θ) + ((-(h * ⌊(x : ℝ) ^ θ⌋ : ℤ) : ℤ) : ℝ) by
      push_cast; ring, stdExp_add_intCast, stdExp_add]

private lemma norm_floorSum_minor_le {θ : ℝ} (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    ∃ σ_F : ℝ, 0 < σ_F ∧ ∃ C_F : ℝ, 0 < C_F ∧ ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      P ^ (-θ + 1 / 4) ≤ 1 / 2 ∧
        ∀ α : ℝ, P ^ (-θ + 1 / 4) ≤ |α| → |α| ≤ 1 / 2 →
          ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))‖ ≤ C_F * P ^ (1 - σ_F) := by
  have hθ1 : 1 < θ := by linarith
  have hθ_lt_ceil : θ < (Nat.ceil θ : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil θ) (by exact_mod_cast hθ_nint (Nat.ceil θ))
  let δ' : ℝ := ((Nat.ceil θ : ℝ) - θ) / 4
  have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
  obtain ⟨σ₁, hσ₁_pos, C₁, hC₁_pos, hsum_bd⟩ :=
    norm_sum_Icc_one_stdExp_rpow_le hθ1 hθ_nint (by norm_num : (0 : ℝ) < 1 / 4)
  let τ_J : ℝ := min (δ' / 2) (σ₁ / 4)
  have hτJ_pos : 0 < τ_J := lt_min (half_pos hδ'_pos) (by positivity)
  have hτ_le_δ' : τ_J ≤ δ' := (min_le_left _ _).trans (half_le_self hδ'_pos.le)
  let σ_F : ℝ := min τ_J (3 / 4 * σ₁)
  have hσF_pos : 0 < σ_F := lt_min hτJ_pos (by positivity)
  let C_S : ℝ := 5 * C₁ + 1
  let C_F : ℝ := C₁ + Real.pi * C_S
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hτJ_pos).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : 0 < θ - 1 / 4)).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨σ_F, hσF_pos, C_F, by positivity, max 1 (max M₁ M₂), le_max_left _ _, fun P hP ↦ ?_⟩
  have hP1 : 1 ≤ P := (le_max_left _ _).trans hP
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hP_τJ : 2 ≤ P ^ τ_J := hM₁ P ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  have hP_θ : 2 ≤ P ^ (θ - 1 / 4) := hM₂ P ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  have hδ₀_le_half : P ^ (-θ + 1 / 4) ≤ 1 / 2 := by
    rw [show -θ + 1 / 4 = -(θ - 1 / 4) by ring, Real.rpow_neg hP_pos.le]
    exact (inv_anti₀ zero_lt_two hP_θ).trans_eq (by norm_num)
  refine ⟨hδ₀_le_half, fun α hα_lo hα_hi ↦ ?_⟩
  let J : ℕ := ⌊P ^ τ_J⌋₊
  have hJ_le : (J : ℝ) ≤ P ^ τ_J := Nat.floor_le (by positivity)
  have hP_τJ_lt : P ^ τ_J < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP_δ'_ge2 : 2 ≤ P ^ (δ' / 2) :=
    hP_τJ.trans (Real.rpow_le_rpow_of_exponent_le hP1 (min_le_left _ _))
  have hα_bd : ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ≤ C₁ * P ^ (1 - σ₁) := by
    rw [realExpSumOn_Ioc_zero_eq_sum_Icc]
    exact hsum_bd P α hP1 hα_lo
      (hα_hi.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_rpow hP1 hδ'_pos.le)))
  have hfreq_h : ∀ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
      ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((h : ℝ) * (x : ℝ) ^ θ)‖ ≤ C₁ * P ^ (1 - σ₁) := by
    intro h hh; rw [Finset.mem_erase, Finset.mem_Icc] at hh
    have hh_ge1 : (1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast (Int.one_le_abs hh.1)
    have hh_le_J : |(h : ℝ)| ≤ (J : ℝ) := by exact_mod_cast (abs_le.mpr hh.2)
    exact hsum_bd P (h : ℝ) hP1 (hδ₀_le_half.trans (by linarith))
      (hh_le_J.trans (hJ_le.trans (Real.rpow_le_rpow_of_exponent_le hP1 hτ_le_δ')))
  have hfreq_αh : ∀ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
      ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((α + (h : ℝ)) * (x : ℝ) ^ θ)‖ ≤ C₁ * P ^ (1 - σ₁) := by
    intro h hh; rw [Finset.mem_erase, Finset.mem_Icc] at hh
    have hh_ge1 : (1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast (Int.one_le_abs hh.1)
    have hlo : P ^ (-θ + 1 / 4) ≤ |α + (h : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub (h : ℝ) (-α)
      rw [abs_neg, sub_neg_eq_add, add_comm (h : ℝ) α] at htri; linarith
    have hh_le_J : |(h : ℝ)| ≤ (J : ℝ) := by exact_mod_cast (abs_le.mpr hh.2)
    have hhi : |α + (h : ℝ)| ≤ P ^ δ' := by
      have h1 : |α + (h : ℝ)| ≤ 1 / 2 + P ^ (δ' / 2) := (abs_add_le _ _).trans (add_le_add hα_hi
        (hh_le_J.trans (hJ_le.trans (Real.rpow_le_rpow_of_exponent_le hP1 (min_le_left _ _)))))
      have h2 : 1 / 2 + P ^ (δ' / 2) ≤ P ^ (δ' / 2) * P ^ (δ' / 2) := by nlinarith
      exact h1.trans (h2.trans_eq (by rw [← Real.rpow_add hP_pos]; congr 1; ring))
    exact hsum_bd P (α + (h : ℝ)) hP1 hlo hhi
  let S : ℝ → ℂ := fun t ↦ ∑ x ∈ Finset.Icc 1 ⌊P⌋₊,
    (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℂ) else 0) * stdExp (α * (x : ℝ) ^ θ)
  have hS_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖S t‖ ≤ C_S * P ^ (1 - σ_F) := fun t ht ↦ by
    have ht0 : 0 ≤ t / 2 := by linarith [ht.1]
    have ht1 : t / 2 ≤ 1 / 2 := by linarith [ht.2]
    let y : ℕ → ℝ := fun x ↦ Int.fract ((x : ℝ) ^ θ) - t / 2
    let V : ℕ → ℝ := fun x ↦ t - vaalerSawtoothDiff J (t / 2) (y x)
    let E : ℕ → ℝ := fun x ↦ vaalerErrorSum J (t / 2) (y x)
    let T : ℂ := ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, (V x : ℂ) * stdExp (α * (x : ℝ) ^ θ)
    have hdiff_le : ‖S t - T‖ ≤ ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, E x := by
      have hsub_eq : S t - T = ∑ x ∈ Finset.Icc 1 ⌊P⌋₊,
          (((if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℝ) else 0) - V x : ℝ) : ℂ) *
            stdExp (α * (x : ℝ) ^ θ) := by
        dsimp [S, T]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp [sub_mul]
      rw [hsub_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hif : (if Int.fract ((x : ℝ) ^ θ) ≤ t then (1 : ℝ) else 0) =
          if Real.distInt (y x) ≤ t / 2 then (1 : ℝ) else 0 := by
        simp only [y, le_iff_distInt_sub_half_le ht.2 (Int.fract_nonneg _) (Int.fract_lt_one _)]
      rw [hif]
      simpa [V, E, show 2 * (t / 2) = t by ring] using
        abs_indicator_distInt_sub_vaaler_le J ht0 ht1 (y x)
    have hE_sum_eq : ((∑ x ∈ Finset.Icc 1 ⌊P⌋₊, E x : ℝ) : ℂ) =
        (((⌊P⌋₊ : ℝ) / ((J : ℝ) + 1) : ℝ) : ℂ) +
          ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            vaalerErrorSumCoeff J (t / 2) h * stdExp (-(h : ℝ) * (t / 2)) *
              ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((h : ℝ) * (x : ℝ) ^ θ) := by
      simp only [E, Complex.ofReal_sum]
      have hterm_E : ∀ x ∈ Finset.Icc 1 ⌊P⌋₊, (vaalerErrorSum J (t / 2) (y x) : ℂ) =
          1 / ((J : ℂ) + 1) + ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            vaalerErrorSumCoeff J (t / 2) h * stdExp (-(h : ℝ) * (t / 2)) *
              stdExp ((h : ℝ) * (x : ℝ) ^ θ) := fun x _ ↦ by
        rw [vaalerErrorSum_eq_inv_add_sum_stdExp]
        congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp [y]; rw [stdExp_int_mul_fract_sub_half]; ring
      rw [Finset.sum_congr rfl hterm_E, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, Finset.sum_comm]
      exact congr_arg₂ (· + ·) (by push_cast; ring)
        (Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum])
    have hcard_erase : (((Finset.Icc (-(J : ℤ)) J).erase 0).card : ℝ) = 2 * (J : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc,
        show (J + 1 - -(J : ℤ)).toNat - 1 = 2 * J by omega]
      push_cast; ring
    have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hE_nn : 0 ≤ ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, E x :=
      Finset.sum_nonneg fun x _ ↦ vaalerErrorSum_nonneg J (t / 2) (y x)
    have hE_bd : ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, E x ≤
        P / ((J : ℝ) + 1) + 2 * ((J : ℝ) / ((J : ℝ) + 1)) * (C₁ * P ^ (1 - σ₁)) := by
      rw [show ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, E x = ‖((∑ x ∈ Finset.Icc 1 ⌊P⌋₊, E x : ℝ) : ℂ)‖ from
        ((Complex.norm_real _).trans (Real.norm_of_nonneg hE_nn)).symm, hE_sum_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (Nat.floor_le hP_pos.le) hJ1_pos.le
      · refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (1 / ((J : ℝ) + 1)) * (C₁ * P ^ (1 - σ₁)))
            fun h hh ↦ ?_).trans_eq ?_)
        · rw [norm_mul, norm_mul, norm_stdExp, mul_one]
          exact mul_le_mul (norm_vaalerErrorSumCoeff_le J (t / 2) h) (hfreq_h h hh)
            (norm_nonneg _) (by positivity)
        · rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]; ring
    have hT_eq : T = (t : ℂ) * realExpSumOn θ (intFinsetIoc 0 P) α -
        ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
          vaalerDiffCoeff J (t / 2) h * stdExp (-(h : ℝ) * (t / 2)) *
            ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((α + (h : ℝ)) * (x : ℝ) ^ θ) := by
      have hV_term : ∀ x ∈ Finset.Icc 1 ⌊P⌋₊, (V x : ℂ) * stdExp (α * (x : ℝ) ^ θ) =
          (t : ℂ) * stdExp (α * (x : ℝ) ^ θ) -
            ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
              vaalerDiffCoeff J (t / 2) h * stdExp (-(h : ℝ) * (t / 2)) *
                stdExp ((α + (h : ℝ)) * (x : ℝ) ^ θ) := fun x _ ↦ by
        simp only [V, Complex.ofReal_sub, sub_mul, vaalerSawtoothDiff_eq_sum_stdExp, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp [y]; rw [mul_assoc, stdExp_int_mul_fract_sub_half,
          mul_assoc (vaalerDiffCoeff J (t / 2) h), mul_assoc _ (stdExp _), ← stdExp_add,
          show (h : ℝ) * (x : ℝ) ^ θ + α * (x : ℝ) ^ θ = (α + (h : ℝ)) * (x : ℝ) ^ θ by ring]
      dsimp [T]
      rw [Finset.sum_congr rfl hV_term, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← realExpSumOn_Ioc_zero_eq_sum_Icc, Finset.sum_comm]
      exact congr_arg₂ (· - ·) rfl (Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum])
    have hT_bd : ‖T‖ ≤ (1 + 2 * (J : ℝ)) * (C₁ * P ^ (1 - σ₁)) := by
      rw [hT_eq]; refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(t : ℂ) * realExpSumOn θ (intFinsetIoc 0 P) α‖ ≤ C₁ * P ^ (1 - σ₁) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hα_bd)
      have h2 : ‖∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            vaalerDiffCoeff J (t / 2) h * stdExp (-(h : ℝ) * (t / 2)) *
              ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((α + (h : ℝ)) * (x : ℝ) ^ θ)‖ ≤
          2 * (J : ℝ) * (C₁ * P ^ (1 - σ₁)) := by
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ C₁ * P ^ (1 - σ₁)) fun h hh ↦ ?_).trans_eq ?_)
        · have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
          have hcoef1 : ‖vaalerDiffCoeff J (t / 2) h‖ ≤ 1 :=
            ((norm_vaalerDiffCoeff_le_min_inv J ht0 hh0).trans (min_le_right _ _)).trans
              (div_le_one_of_le₀ (by exact_mod_cast Int.one_le_abs hh0) (abs_nonneg _))
          rw [norm_mul, norm_mul, norm_stdExp, mul_one]
          exact (mul_le_mul hcoef1 (hfreq_αh h hh) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        · rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      linarith
    have hpow_1 : (1 + 2 * (J : ℝ)) * (C₁ * P ^ (1 - σ₁)) ≤ 3 * C₁ * P ^ (1 - σ_F) := by
      have hJ_σ1 := hJ_le.trans (Real.rpow_le_rpow_of_exponent_le hP1 (min_le_right _ _))
      have h1_σ1 : (1 : ℝ) ≤ P ^ (σ₁ / 4) := Real.one_le_rpow hP1 (by positivity)
      have hprod : P ^ (σ₁ / 4) * P ^ (1 - σ₁) ≤ P ^ (1 - σ_F) := by
        rw [← Real.rpow_add hP_pos]
        exact Real.rpow_le_rpow_of_exponent_le hP1
          (by linarith [show σ_F ≤ 3 / 4 * σ₁ from min_le_right _ _])
      calc (1 + 2 * (J : ℝ)) * (C₁ * P ^ (1 - σ₁))
          ≤ (3 * P ^ (σ₁ / 4)) * (C₁ * P ^ (1 - σ₁)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 * C₁ * (P ^ (σ₁ / 4) * P ^ (1 - σ₁)) := by ring
        _ ≤ 3 * C₁ * P ^ (1 - σ_F) := by gcongr
    have hpow_2 : P / ((J : ℝ) + 1) ≤ P ^ (1 - σ_F) := by
      have hinv : ((J : ℝ) + 1)⁻¹ ≤ P ^ (-τ_J) := by
        rw [Real.rpow_neg hP_pos.le]; exact inv_anti₀ (by positivity) hP_τJ_lt.le
      calc P / ((J : ℝ) + 1) ≤ P * P ^ (-τ_J) := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hP_pos.le
        _ = P ^ (1 - τ_J) := by
            nth_rw 1 [← Real.rpow_one P]; rw [← Real.rpow_add hP_pos, ← sub_eq_add_neg]
        _ ≤ P ^ (1 - σ_F) := Real.rpow_le_rpow_of_exponent_le hP1
            (by linarith [show σ_F ≤ τ_J from min_le_left _ _])
    have hpow_3 : 2 * ((J : ℝ) / ((J : ℝ) + 1)) * (C₁ * P ^ (1 - σ₁)) ≤
        2 * C₁ * P ^ (1 - σ_F) := by
      have hJ_div : (J : ℝ) / ((J : ℝ) + 1) ≤ 1 := (div_le_one hJ1_pos).mpr (by linarith)
      have hP_mono : P ^ (1 - σ₁) ≤ P ^ (1 - σ_F) := Real.rpow_le_rpow_of_exponent_le hP1
        (by linarith [show σ_F ≤ 3 / 4 * σ₁ from min_le_right _ _])
      exact (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hP_mono hC₁_pos.le)
        (by positivity) zero_le_two).trans_eq (by ring)
    calc ‖S t‖ ≤ ‖T‖ + ‖S t - T‖ := by simpa using norm_add_le T (S t - T)
      _ ≤ C_S * P ^ (1 - σ_F) := by
          linarith [hT_bd, hdiff_le, hE_bd, hpow_1, hpow_2, hpow_3,
            show C_S * P ^ (1 - σ_F) = 3 * C₁ * P ^ (1 - σ_F) +
              (P ^ (1 - σ_F) + 2 * C₁ * P ^ (1 - σ_F)) by dsimp [C_S]; ring]
  rw [floorSum_eq_abel_integral θ P α]
  refine (norm_add_le _ _).trans ?_
  have hterm1 : ‖stdExp (-α) * realExpSumOn θ (intFinsetIoc 0 P) α‖ ≤ C₁ * P ^ (1 - σ_F) := by
    rw [norm_mul, norm_stdExp, one_mul]
    exact hα_bd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1
      (by linarith [show σ_F ≤ 3 / 4 * σ₁ from min_le_right _ _, hσ₁_pos])) hC₁_pos.le)
  have hterm2 : ‖2 * Real.pi * Complex.I * α *
        ∫ t in Set.Icc (0 : ℝ) 1, stdExp (-α * t) * S t‖ ≤ Real.pi * C_S * P ^ (1 - σ_F) := by
    have hcoeff : ‖(2 * Real.pi * Complex.I * α : ℂ)‖ ≤ Real.pi := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [Real.pi_pos, hα_hi]
    have hint_meas : IntegrableOn (fun t : ℝ ↦ stdExp (-α * t) * S t) (Set.Icc (0 : ℝ) 1) := by
      have hmeas : Measurable (fun t : ℝ ↦ stdExp (-α * t) * S t) :=
        (continuous_stdExp.comp (continuous_const.mul continuous_id)).measurable.mul
          (Finset.measurable_sum _ fun x _ ↦
            (Measurable.ite measurableSet_Ici measurable_const measurable_const).mul
              measurable_const)
      refine (integrableOn_const (C := (⌊P⌋₊ : ℝ)) isCompact_Icc.measure_lt_top.ne).mono'
        hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_stdExp, one_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]))
      rw [norm_mul, norm_stdExp, mul_one]; split_ifs <;> simp
    have hint_norm : ‖∫ t in Set.Icc (0 : ℝ) 1, stdExp (-α * t) * S t‖ ≤
        C_S * P ^ (1 - σ_F) := (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      hint_meas.norm (integrableOn_const (C := C_S * P ^ (1 - σ_F))
        isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      fun t ht ↦ by rw [norm_mul, norm_stdExp, one_mul]; exact hS_bd t ht).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul]; ring))
    rw [norm_mul]
    exact (mul_le_mul hcoeff hint_norm (norm_nonneg _) Real.pi_pos.le).trans_eq (by ring)
  exact (add_le_add hterm1 hterm2).trans_eq (by dsimp [C_F]; ring)

/-! ### 3. Major-arc comparison, combining arcs, and main Waring theorems -/

private lemma norm_pow_sub_pow_le (z w : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ∀ s : ℕ, ‖z ^ s - w ^ s‖ ≤ (s : ℝ) * R ^ (s - 1) * ‖z - w‖
  | 0 => by simp
  | s + 1 => by
    have hR : 0 ≤ R := (norm_nonneg z).trans hz
    rw [show z ^ (s + 1) - w ^ (s + 1) = (z - w) * z ^ s + w * (z ^ s - w ^ s) by ring,
      Nat.add_sub_cancel]
    have htri : ‖(z - w) * z ^ s + w * (z ^ s - w ^ s)‖ ≤
        ‖z - w‖ * ‖z‖ ^ s + ‖w‖ * ‖z ^ s - w ^ s‖ :=
      (norm_add_le ((z - w) * z ^ s) (w * (z ^ s - w ^ s))).trans_eq
        (by rw [norm_mul, norm_mul, norm_pow])
    calc ‖(z - w) * z ^ s + w * (z ^ s - w ^ s)‖
        ≤ ‖z - w‖ * R ^ s + R * ((s : ℝ) * R ^ (s - 1) * ‖z - w‖) := htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz s) (norm_nonneg _))
          (mul_le_mul hw (norm_pow_sub_pow_le z w hz hw s) (norm_nonneg _) hR))
      _ = ((s + 1 : ℕ) : ℝ) * R ^ s * ‖z - w‖ := by
          rcases s with _ | s
          · simp
          · rw [Nat.add_sub_cancel, pow_succ']; push_cast; ring

private lemma norm_floorSum_sub_realOscIntegral_le {θ P : ℝ} (hθ : 1 < θ) (hP : 1 ≤ P) (α : ℝ) :
    ‖(∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))) -
        realOscIntegral θ P α‖ ≤ 2 + 4 * Real.pi * |α| * P ^ θ := by
  have hdiff : ‖(∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))) -
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤ 2 * Real.pi * |α| * P := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * Real.pi * |α|)
      fun x _ ↦ ?_).trans ?_)
    · have hfl : (⌊(x : ℝ) ^ θ⌋₊ : ℝ) = (x : ℝ) ^ θ - Int.fract ((x : ℝ) ^ θ) := by
        have h1 : (⌊(x : ℝ) ^ θ⌋₊ : ℝ) = (⌊(x : ℝ) ^ θ⌋ : ℝ) := by
          exact_mod_cast Int.natCast_floor_eq_floor (Real.rpow_nonneg (Nat.cast_nonneg x) θ)
        linarith [Int.floor_add_fract ((x : ℝ) ^ θ)]
      have habs : |(⌊(x : ℝ) ^ θ⌋₊ : ℝ) - (x : ℝ) ^ θ| ≤ 1 := by
        rw [hfl, show (x : ℝ) ^ θ - Int.fract ((x : ℝ) ^ θ) - (x : ℝ) ^ θ =
          -Int.fract ((x : ℝ) ^ θ) by ring, abs_neg, abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
      refine (norm_stdExp_sub_stdExp_le _ _).trans ?_
      rw [← mul_sub, abs_mul, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) habs
    · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ P))
        (by positivity)).trans_eq (by ring)
  have hP_le : 2 * Real.pi * |α| * P ≤ 2 * Real.pi * |α| * P ^ θ := by
    gcongr; simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP hθ.le
  have htri := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hdiff (norm_sum_stdExp_rpow_sub_realOscIntegral_le hθ hP α))
  linarith

private lemma hasFloorWaringAsymptotic_of_full_moment {θ : ℝ} (hθ : 3 < θ)
    (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {r s : ℕ} (hr1 : 1 ≤ r) (hs_tail : 1 ≤ s - 2 * r)
    (hs_gt : θ < (s : ℝ))
    (hfull : ∀ ε > 0, ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε)) :
    HasFloorWaringAsymptotic s θ := by
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 1 < θ := by linarith
  have hs1 : 1 ≤ s := by omega
  have hs_split : (s - 2 * r) + 2 * r = s := Nat.sub_add_cancel (by omega)
  have hs_sub_cast : ((s - 2 * r : ℕ) : ℝ) = (s : ℝ) - 2 * (r : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨σ_F, hσF_pos, C_F, hCF_pos, P₀, hP₀_ge1, hminor⟩ := norm_floorSum_minor_le hθ hθ_nint
  obtain ⟨C₀, hC₀_pos, hfull_bd⟩ := hfull (σ_F / 2) (half_pos hσF_pos)
  obtain ⟨K_I, hKI_pos, hI_compl⟩ := setIntegral_compl_Icc_norm_realOscIntegral_pow_le hθ1 hs_gt
  let q : ℝ := (s : ℝ) / θ - 1
  have hq_pos : 0 < q := by dsimp [q]; rw [sub_pos, lt_div_iff₀ hθ0]; simpa using hs_gt
  let η_err : ℝ := min (1 / 2 : ℝ) (min (q / 4) (σ_F / 2))
  have hη_pos : 0 < η_err := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let C_maj : ℝ := 2 * (s : ℝ) * (2 + 4 * Real.pi)
  let C_Ft : ℝ := C_F ^ (s - 2 * r) * (Real.pi ^ 2 / 2 * (r : ℝ) * C₀)
  let C_err : ℝ := (2 : ℝ) ^ q * (C_maj + C_Ft + K_I)
  have hP_top : Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ)) ^ θ⁻¹) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hθ0)).comp
      (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
  have hP_neg_lim : Filter.Tendsto (fun N : ℕ ↦ C_err * ((2 * (N : ℝ)) ^ θ⁻¹) ^ (-η_err))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη_pos).comp hP_top).const_mul C_err
  have hev_err : ∀ᶠ N : ℕ in Filter.atTop,
      ‖((floorWaringCount s θ N : ℂ) / (((N : ℝ) ^ q : ℝ) : ℂ)) -
        (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          realOscIntegral θ ((2 * (N : ℝ)) ^ θ⁻¹) α ^ s * stdExp (-α * (N : ℝ))) /
            (((N : ℝ) ^ q : ℝ) : ℂ)‖ ≤ C_err * ((2 * (N : ℝ)) ^ θ⁻¹) ^ (-η_err) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      hP_top.eventually (Filter.eventually_ge_atTop P₀)] with N hN1 hP_ge
    set P : ℝ := (2 * (N : ℝ)) ^ θ⁻¹
    have hP1 : 1 ≤ P := hP₀_ge1.trans hP_ge
    have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hPθ : P ^ θ = 2 * (N : ℝ) := Real.rpow_inv_rpow (by positivity) hθ0.ne'
    let F : ℝ → ℂ := fun α ↦ ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (⌊(x : ℝ) ^ θ⌋₊ : ℝ))
    let I_osc : ℝ → ℂ := realOscIntegral θ P
    let δ₀ : ℝ := P ^ (-θ + 1 / 4)
    obtain ⟨hδ₀_half, hF_minor⟩ := hminor P hP_ge
    have hF_cont : Continuous F := by dsimp [F]; fun_prop
    have hI_cont : Continuous I_osc := continuous_realOscIntegral θ P
    let Φ : ℝ → ℂ := fun α ↦ (F α ^ s - I_osc α ^ s) * stdExp (-α * (N : ℝ))
    have hΦ_cont : Continuous Φ := ((hF_cont.pow s).sub (hI_cont.pow s)).mul (by fun_prop)
    have hM_sub : Set.Icc (-δ₀) δ₀ ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      Set.Icc_subset_Icc (by linarith) hδ₀_half
    have hT_sub : Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀ ⊆
        Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun _ hx ↦ hx.1
    have hInt_F : IntegrableOn (fun α ↦ F α ^ s * stdExp (-α * (N : ℝ)))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    have hInt_I : IntegrableOn (fun α ↦ I_osc α ^ s * stdExp (-α * (N : ℝ)))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    have hInt_Φ : IntegrableOn Φ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      hΦ_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hdiff_int : (floorWaringCount s θ N : ℂ) -
          (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), I_osc α ^ s * stdExp (-α * (N : ℝ))) =
        (∫ α in Set.Icc (-δ₀) δ₀, Φ α) +
          ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, Φ α := by
      rw [floorWaringCount_eq_integral_Icc_half hN1 hθ0, ← integral_sub hInt_F hInt_I,
        setIntegral_congr_fun (s := Set.Icc (-1 / 2 : ℝ) (1 / 2)) (μ := volume)
          measurableSet_Icc fun α _ ↦ (show F α ^ s * stdExp (-α * (N : ℝ)) -
            I_osc α ^ s * stdExp (-α * (N : ℝ)) = Φ α by dsimp [Φ]; ring)]
      nth_rw 1 [← Set.union_sdiff_cancel hM_sub]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
        (hInt_Φ.mono_set hM_sub) (hInt_Φ.mono_set hT_sub)
    have hMaj_bd : ‖∫ α in Set.Icc (-δ₀) δ₀, Φ α‖ ≤ C_maj * P ^ ((s : ℝ) - θ - η_err) := by
      have hbd_M : ∀ α ∈ Set.Icc (-δ₀) δ₀,
          ‖Φ α‖ ≤ (s : ℝ) * P ^ (s - 1) * ((2 + 4 * Real.pi) * P ^ (1 / 4 : ℝ)) := fun α hα ↦ by
        have hF_bd : ‖F α‖ ≤ P := (norm_sum_le _ _).trans (by
          simp only [norm_stdExp, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            mul_one]; exact Nat.floor_le hP_pos.le)
        have hdiff_FI : ‖F α - I_osc α‖ ≤ (2 + 4 * Real.pi) * P ^ (1 / 4 : ℝ) := by
          have h1 := norm_floorSum_sub_realOscIntegral_le hθ1 hP1 α
          have hαP : |α| * P ^ θ ≤ P ^ (1 / 4 : ℝ) :=
            (mul_le_mul_of_nonneg_right (abs_le.mpr hα) (Real.rpow_nonneg hP_pos.le θ)).trans_eq
              (by dsimp [δ₀]; rw [← Real.rpow_add hP_pos]; congr 1; ring)
          have h1_le : (1 : ℝ) ≤ P ^ (1 / 4 : ℝ) := Real.one_le_rpow hP1 (by norm_num)
          nlinarith [Real.pi_pos]
        calc ‖Φ α‖ = ‖F α ^ s - I_osc α ^ s‖ := by dsimp [Φ]; rw [norm_mul, norm_stdExp, mul_one]
          _ ≤ (s : ℝ) * P ^ (s - 1) * ‖F α - I_osc α‖ :=
              norm_pow_sub_pow_le (F α) (I_osc α) hF_bd (norm_realOscIntegral_le hP_pos.le α) s
          _ ≤ (s : ℝ) * P ^ (s - 1) * ((2 + 4 * Real.pi) * P ^ (1 / 4 : ℝ)) := by gcongr
      have hlen : ‖∫ α in Set.Icc (-δ₀) δ₀, Φ α‖ ≤
          C_maj * (P ^ (-θ + 1 / 4) * P ^ (s - 1) * P ^ (1 / 4 : ℝ)) :=
        (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          (hInt_Φ.mono_set hM_sub).norm (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          measurableSet_Icc hbd_M).trans_eq (by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (neg_le_self (by positivity)),
              smul_eq_mul]
            dsimp [C_maj, δ₀]; ring))
      have hexp_maj : P ^ (-θ + 1 / 4) * P ^ (s - 1) * P ^ (1 / 4 : ℝ) =
          P ^ ((s : ℝ) - θ - 1 / 2) := by
        rw [← Real.rpow_natCast P (s - 1), ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos,
          Nat.cast_sub hs1]; congr 1; push_cast; ring
      have hmono_maj : P ^ ((s : ℝ) - θ - 1 / 2) ≤ P ^ ((s : ℝ) - θ - η_err) :=
        Real.rpow_le_rpow_of_exponent_le hP1
          (by linarith [min_le_left (1 / 2 : ℝ) (min (q / 4) (σ_F / 2))])
      exact hlen.trans (mul_le_mul_of_nonneg_left (hexp_maj ▸ hmono_maj) (by positivity))
    have hiF : IntegrableOn (fun α : ℝ ↦ ‖F α‖ ^ s)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀) :=
      ((hF_cont.norm.pow s).continuousOn.integrableOn_compact isCompact_Icc).mono_set hT_sub
    have hTail_split : ‖∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, Φ α‖ ≤
        (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, ‖F α‖ ^ s) +
          ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, ‖I_osc α‖ ^ s := by
      have hiI : IntegrableOn (fun α : ℝ ↦ ‖I_osc α‖ ^ s)
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀) :=
        ((hI_cont.norm.pow s).continuousOn.integrableOn_compact isCompact_Icc).mono_set hT_sub
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hInt_Φ.mono_set hT_sub).norm (hiF.add hiI) (measurableSet_Icc.diff measurableSet_Icc)
        fun α _ ↦ by
          dsimp [Φ]; rw [norm_mul, norm_stdExp, mul_one, ← norm_pow, ← norm_pow]
          exact norm_sub_le _ _).trans_eq (integral_add hiF hiI))
    have hF_tail : ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, ‖F α‖ ^ s ≤
        C_Ft * P ^ ((s : ℝ) - θ - η_err) := by
      have hi_2r : IntegrableOn (fun α : ℝ ↦ ‖F α‖ ^ (2 * r)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
        (hF_cont.norm.pow (2 * r)).continuousOn.integrableOn_compact isCompact_Icc
      have hpt : ∀ α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀,
          ‖F α‖ ^ s ≤ (C_F * P ^ (1 - σ_F)) ^ (s - 2 * r) * ‖F α‖ ^ (2 * r) := fun α hα ↦ by
        have hlo : δ₀ ≤ |α| := by
          rcases not_and_or.mp (mt Set.mem_Icc.mpr hα.2) with h1 | h1
          · exact le_trans (by linarith [not_le.mp h1]) (neg_le_abs α)
          · exact (not_le.mp h1).le.trans (le_abs_self α)
        have hsup : ‖F α‖ ≤ C_F * P ^ (1 - σ_F) :=
          hF_minor α hlo (abs_le.mpr ⟨by linarith [hα.1.1], hα.1.2⟩)
        calc ‖F α‖ ^ s = ‖F α‖ ^ (s - 2 * r) * ‖F α‖ ^ (2 * r) := by rw [← pow_add, hs_split]
          _ ≤ (C_F * P ^ (1 - σ_F)) ^ (s - 2 * r) * ‖F α‖ ^ (2 * r) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsup _) (by positivity)
      have h1 : ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, ‖F α‖ ^ s ≤
          (C_F * P ^ (1 - σ_F)) ^ (s - 2 * r) *
            ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖F α‖ ^ (2 * r) := by
        have hm1 := setIntegral_mono_on hiF
          ((hi_2r.mono_set hT_sub).const_mul ((C_F * P ^ (1 - σ_F)) ^ (s - 2 * r)))
          (measurableSet_Icc.diff measurableSet_Icc) hpt
        rw [integral_const_mul] at hm1
        exact hm1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi_2r
          (.of_forall fun _ ↦ by positivity) hT_sub.eventuallySubset) (by positivity))
      have hmom : ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖F α‖ ^ (2 * r) ≤
          (Real.pi ^ 2 / 2) * (r : ℝ) * (C₀ * 1 * P ^ (2 * (r : ℝ) - θ + σ_F / 2)) :=
        (integral_Icc_half_floorSum_norm_pow_le hP1 hr1).trans
          (mul_le_mul_of_nonneg_left (hfull_bd P 1 hP1 le_rfl) (by positivity))
      have hexp_Ft : ((s - 2 * r : ℕ) : ℝ) * (1 - σ_F) + (2 * (r : ℝ) - θ + σ_F / 2) ≤
          (s : ℝ) - θ - η_err := by
        rw [hs_sub_cast]
        nlinarith [show η_err ≤ σ_F / 2 from (min_le_right _ _).trans (min_le_right _ _),
          show (1 : ℝ) ≤ (s : ℝ) - 2 * (r : ℝ) by
            linarith [(by exact_mod_cast hs_tail : (1 : ℝ) ≤ ((s - 2 * r : ℕ) : ℝ)), hs_sub_cast]]
      calc ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, ‖F α‖ ^ s
          ≤ (C_F * P ^ (1 - σ_F)) ^ (s - 2 * r) *
              ((Real.pi ^ 2 / 2) * (r : ℝ) * (C₀ * 1 * P ^ (2 * (r : ℝ) - θ + σ_F / 2))) :=
            h1.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
        _ = C_Ft * (P ^ (((s - 2 * r : ℕ) : ℝ) * (1 - σ_F)) *
              P ^ (2 * (r : ℝ) - θ + σ_F / 2)) := by
            rw [mul_pow, ← Real.rpow_natCast (P ^ (1 - σ_F)), ← Real.rpow_mul hP_pos.le,
              mul_comm (1 - σ_F)]
            dsimp [C_Ft]; ring
        _ = C_Ft * P ^ (((s - 2 * r : ℕ) : ℝ) * (1 - σ_F) + (2 * (r : ℝ) - θ + σ_F / 2)) := by
            rw [← Real.rpow_add hP_pos]
        _ ≤ C_Ft * P ^ ((s : ℝ) - θ - η_err) := by gcongr
    have hI_tail : ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, ‖I_osc α‖ ^ s ≤
        K_I * P ^ ((s : ℝ) - θ - η_err) := by
      have hi : IntegrableOn (fun α : ℝ ↦ ‖I_osc α‖ ^ s) (Set.Icc (-δ₀) δ₀)ᶜ := by
        simpa only [norm_pow] using
          (integrable_realOscIntegral_pow hθ1 hs_gt hP_pos.le).norm.integrableOn
            (s := (Set.Icc (-δ₀) δ₀)ᶜ)
      have hT_c : Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀ ⊆ (Set.Icc (-δ₀) δ₀)ᶜ :=
        fun _ hx ↦ hx.2
      have hm := (setIntegral_mono_set hi (.of_forall fun _ ↦ by positivity)
        hT_c.eventuallySubset).trans (hI_compl P hP_pos.le δ₀ (Real.rpow_pos_of_pos hP_pos _))
      have hexp_I : δ₀ ^ (1 - (s : ℝ) / θ) ≤ P ^ ((s : ℝ) - θ - η_err) := by
        dsimp [δ₀]; rw [← Real.rpow_mul hP_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
        have hid : (-θ + 1 / 4) * (1 - (s : ℝ) / θ) = (s : ℝ) - θ - q / 4 := by
          dsimp [q]; field_simp [hθ0.ne']; ring
        linarith [(min_le_right (1 / 2 : ℝ) _).trans (min_le_left (q / 4) (σ_F / 2))]
      exact hm.trans (mul_le_mul_of_nonneg_left hexp_I hKI_pos.le)
    have hnum_bd : ‖(floorWaringCount s θ N : ℂ) -
          ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), I_osc α ^ s * stdExp (-α * (N : ℝ))‖ ≤
        (C_maj + C_Ft + K_I) * P ^ ((s : ℝ) - θ - η_err) := by
      rw [hdiff_int]
      have h2 := hTail_split.trans (add_le_add hF_tail hI_tail)
      linarith [norm_add_le (∫ α in Set.Icc (-δ₀) δ₀, Φ α)
        (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Icc (-δ₀) δ₀, Φ α)]
    have hNq_pos : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hN_pos q
    have hPN : P ^ ((s : ℝ) - θ) = (2 : ℝ) ^ q * (N : ℝ) ^ q := by
      have hid : θ * q = (s : ℝ) - θ := by dsimp [q]; field_simp [hθ0.ne']
      rw [← hid, Real.rpow_mul hP_pos.le, hPθ, Real.mul_rpow two_pos.le hN_pos.le]
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hNq_pos.le]
    calc ‖(floorWaringCount s θ N : ℂ) -
            ∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2), I_osc α ^ s * stdExp (-α * (N : ℝ))‖ /
          (N : ℝ) ^ q
        ≤ ((C_maj + C_Ft + K_I) * (P ^ ((s : ℝ) - θ) * P ^ (-η_err))) / (N : ℝ) ^ q := by
          rw [← Real.rpow_add hP_pos, show (s : ℝ) - θ + -η_err = (s : ℝ) - θ - η_err by ring]
          exact div_le_div_of_nonneg_right hnum_bd hNq_pos.le
      _ = C_err * P ^ (-η_err) := by rw [hPN]; dsimp [C_err]; field_simp [hNq_pos.ne']
  have herr_lim : Filter.Tendsto (fun N : ℕ ↦
        ((floorWaringCount s θ N : ℂ) / (((N : ℝ) ^ q : ℝ) : ℂ)) -
        (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          realOscIntegral θ ((2 * (N : ℝ)) ^ θ⁻¹) α ^ s * stdExp (-α * (N : ℝ))) /
            (((N : ℝ) ^ q : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hev_err hP_neg_lim)
  have hlim_C : Filter.Tendsto
      (fun N : ℕ ↦ (floorWaringCount s θ N : ℂ) / (((N : ℝ) ^ q : ℝ) : ℂ))
      Filter.atTop (nhds (expectedFloorWaringConst s θ : ℂ)) := by
    have hsum := (tendsto_integral_realOscIntegral_pow_floor hθ1 hs_gt).add herr_lim
    rw [add_zero] at hsum; exact hsum.congr fun N ↦ by dsimp [q]; ring
  rw [hasFloorWaringAsymptotic_def]
  refine (Complex.continuous_re.continuousAt.tendsto.comp hlim_C).congr fun N ↦ ?_
  dsimp [q]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- **Floored real-exponent Waring asymptotic (general form)**: for any non-integer real `θ > 3`,
integer `3 ≤ n ≤ θ`, sequence of admissible Diophantine pairs `(m k, k)` (`3 ≤ k ≤ n`), integer
`r` satisfying the general threshold of `\label{thm:general}`, and `s > 2 * r`, the floored
representation count satisfies `HasFloorWaringAsymptotic s θ`. -/
theorem hasFloorWaringAsymptotic_of_general {θ : ℝ} (hθ : 3 < θ)
    (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {n : ℕ} (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ)
    (m : ℕ → ℕ) (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k)
    {r : ℕ}
    (hr : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
        2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) ≤ 2 * (r : ℝ))
    {s : ℕ} (hs_gt_2r : 2 * r < s) :
    HasFloorWaringAsymptotic s θ := by
  have hinv_gt1 : 1 < (1 - (n : ℝ)⁻¹)⁻¹ :=
    (one_lt_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))))).mpr
      (sub_lt_self 1 (inv_pos.mpr (by positivity)))
  have hceil : θ < (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) :=
    (lt_mul_of_one_lt_right (by linarith) hinv_gt1).trans_le (Nat.le_ceil _)
  have h1 : θ < (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
      ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) := by nlinarith
  have h2r_gt_θ : θ < 2 * (r : ℝ) := by
    linarith [show 0 ≤ 2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) by positivity]
  have hr1 : 1 ≤ r := by
    have h2r : (2 : ℝ) ≤ 2 * (r : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (r : ℝ))
  have hs_gt : θ < (s : ℝ) := by
    have h2r_lt_s : 2 * (r : ℝ) < (s : ℝ) := by exact_mod_cast hs_gt_2r
    linarith
  exact hasFloorWaringAsymptotic_of_full_moment hθ hθ_nint hr1 (by omega) hs_gt
    fun _ hε ↦ meanValue_general_full_of_ge hθ one_pos hn3 hnθ m hadm hr hε

/-- **Floored real-exponent Waring asymptotic (`\label{cor:Gbound2}`)**: for any non-integer real
`θ > 3` and any integer `s ≥ θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)`, the floored representation count
satisfies `HasFloorWaringAsymptotic s θ`. -/
theorem hasFloorWaringAsymptotic_of_le {θ : ℝ} (hθ : 3 < θ)
    (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {s : ℕ}
    (hs : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ (s : ℝ)) :
    HasFloorWaringAsymptotic s θ := by
  have hs10 : 10 ≤ s := by
    by_contra hlt; have : (s : ℝ) ≤ 9 := by exact_mod_cast (by omega : s ≤ 9)
    nlinarith [show 0 < 9 * θ ^ (3 / 2 : ℝ) by positivity]
  let r : ℕ := (s - 1) / 2
  have hs_gt : θ < (s : ℝ) := by nlinarith [show 0 ≤ 9 * θ ^ (3 / 2 : ℝ) by positivity]
  have hr_sharp : θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ +
      (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) ≤ 2 * (r : ℝ) := by
    have hcast : ((s - 2 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (by dsimp [r]; omega : s - 2 ≤ 2 * r)
    rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat] at hcast
    linarith [sharp_three_add_two_le_nine_bound hθ]
  exact hasFloorWaringAsymptotic_of_full_moment hθ hθ_nint (by dsimp [r]; omega)
    (by dsimp [r]; omega) hs_gt
    fun _ hε ↦ meanValue_sharp_gt_three_full_of_ge hθ one_pos hr_sharp hε

/-- **Corollary 1.2 (`\label{cor:Gbound2}`)**: for every non-integer real `θ > 3`,
`(minVarsFloorWaring θ : ℝ) ≤ θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) + 1`. -/
theorem minVarsFloorWaring_le {θ : ℝ} (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    (minVarsFloorWaring θ : ℝ) ≤ θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) + 1 := by
  refine minVarsFloorWaring_le_of_forall ⟨⌊θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)⌋₊ + 1, ?_, fun s hs ↦ ?_⟩
  · push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ))]
  · refine hasFloorWaringAsymptotic_of_le hθ hθ_nint ?_
    have hs' : (⌊θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
    linarith [Nat.lt_floor_add_one (θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ))]

/-- **Single-variable obstruction**: for every `θ > 1`, `HasFloorWaringAsymptotic 1 θ` fails
because gaps `⌊(N + 1) ^ θ⌋₊ - ⌊N ^ θ⌋₊` grow without bound. -/
theorem not_hasFloorWaringAsymptotic_one {θ : ℝ} (hθ : 1 < θ) :
    ¬ HasFloorWaringAsymptotic 1 θ := by
  intro hasymp
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hc_pos : 0 < expectedFloorWaringConst 1 θ := expectedFloorWaringConst_pos le_rfl hθ0
  have htend := (hasFloorWaringAsymptotic_def 1 θ).mp hasymp
  let seq : ℕ → ℕ := fun N ↦ ⌊(N : ℝ) ^ θ⌋₊ + 1
  have hgap_top : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ θ - (N : ℝ) ^ θ)
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun N : ℕ ↦ θ * (N : ℝ) ^ (θ - 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hθ0
        ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' _ ?_ hpow
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ θ) (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hθ0.le
    have hderiv : ∀ t ∈ Set.Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ θ) (θ * t ^ (θ - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_trans hN_pos ht.1).ne')
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t : ℝ ↦ θ * t ^ (θ - 1)) (by push_cast; linarith) hcont hderiv
    rw [show ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 by push_cast; ring, div_one] at hmv
    rw [← hmv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hc.1.le (sub_pos.mpr hθ).le)
      hθ0.le
  have hseq_top : Filter.Tendsto seq Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ θ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop (b : ℝ)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hbd : (b : ℝ) ≤ (N : ℝ) ^ θ := hN₀ N hN
    have hlt : (b : ℝ) < ((⌊(N : ℝ) ^ θ⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact lt_of_le_of_lt hbd (Nat.lt_floor_add_one _)
    exact_mod_cast hlt.le
  have hcomp := htend.comp hseq_top
  have hev_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (floorWaringCount 1 θ (seq N) : ℝ) / ((seq N : ℝ) ^ (((1 : ℕ) : ℝ) / θ - 1)) = 0 := by
    filter_upwards [hgap_top.eventually (Filter.eventually_ge_atTop (3 : ℝ))] with N hgap
    have hemp : {x : Fin 1 → ℕ | (∀ i, 1 ≤ x i) ∧
        ∑ i : Fin 1, ⌊(x i : ℝ) ^ θ⌋₊ = seq N} = ∅ := by
      ext x; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      intro _ hfl
      rcases le_or_gt (x 0) N with hxN | hxN
      · have hle : ⌊(x 0 : ℝ) ^ θ⌋₊ ≤ ⌊(N : ℝ) ^ θ⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxN) hθ0.le)
        dsimp [seq] at hfl; omega
      · have hle : ((N + 1 : ℕ) : ℝ) ^ θ ≤ (x 0 : ℝ) ^ θ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxN) hθ0.le
        have hfl_ge : ⌊((N + 1 : ℕ) : ℝ) ^ θ⌋₊ ≤ ⌊(x 0 : ℝ) ^ θ⌋₊ := Nat.floor_mono hle
        have hfl_ge2 : (⌊(N : ℝ) ^ θ⌋₊ + 2 : ℝ) ≤ (⌊(x 0 : ℝ) ^ θ⌋₊ : ℝ) := by
          have h1 : (⌊(N : ℝ) ^ θ⌋₊ : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
          have h2 : ((N + 1 : ℕ) : ℝ) ^ θ < (⌊((N + 1 : ℕ) : ℝ) ^ θ⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h3 : (⌊((N + 1 : ℕ) : ℝ) ^ θ⌋₊ : ℝ) ≤ (⌊(x 0 : ℝ) ^ θ⌋₊ : ℝ) := by
            exact_mod_cast hfl_ge
          linarith
        have hnat : ⌊(N : ℝ) ^ θ⌋₊ + 2 ≤ ⌊(x 0 : ℝ) ^ θ⌋₊ := by exact_mod_cast hfl_ge2
        dsimp [seq] at hfl; omega
    rw [floorWaringCount_def, hemp, Set.ncard_empty, Nat.cast_zero, zero_div]
  have hlim0 : Filter.Tendsto
      (fun N : ℕ ↦ (floorWaringCount 1 θ (seq N) : ℝ) / ((seq N : ℝ) ^ (((1 : ℕ) : ℝ) / θ - 1)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
  exact hc_pos.ne' (tendsto_nhds_unique hcomp hlim0)

/-- **Threshold attainment for `minVarsFloorWaring`**: for non-integer `θ > 3` and every integer
`s ≥ minVarsFloorWaring θ`, `HasFloorWaringAsymptotic s θ` holds. -/
theorem hasFloorWaringAsymptotic_of_minVarsFloorWaring_le {θ : ℝ} (hθ : 3 < θ)
    (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {s : ℕ} (hs : minVarsFloorWaring θ ≤ s) :
    HasFloorWaringAsymptotic s θ := by
  let S : Set ℕ := {s₀ : ℕ | ∀ m : ℕ, s₀ ≤ m → HasFloorWaringAsymptotic m θ}
  have hne : S.Nonempty := ⟨⌊θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)⌋₊ + 1, fun m hm ↦
    hasFloorWaringAsymptotic_of_le hθ hθ_nint (by
      have hm' : (⌊θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.lt_floor_add_one (θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ))])⟩
  exact Nat.sInf_mem hne s hs

/-- **Nontriviality witness for `minVarsFloorWaring`**: for non-integer `θ > 3`,
`2 ≤ minVarsFloorWaring θ`. -/
theorem two_le_minVarsFloorWaring {θ : ℝ} (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    2 ≤ minVarsFloorWaring θ := by
  by_contra hlt
  exact not_hasFloorWaringAsymptotic_one (by linarith : 1 < θ)
    (hasFloorWaringAsymptotic_of_minVarsFloorWaring_le hθ hθ_nint (by omega))

end Papers.arxiv_2608_18356
