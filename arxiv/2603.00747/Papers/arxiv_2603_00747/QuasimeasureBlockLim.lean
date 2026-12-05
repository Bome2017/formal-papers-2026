module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Papers.arxiv_2603_00747.AuxLemmas
public import Papers.arxiv_2603_00747.QuasimeasureSupport

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Egorov

/-!
# Quasimeasure Block Limits along Sparse Dyadic Sequences (Theorem 2)

Formalization of Section 3.2, Theorem 2 (`th-2-2`) of Anna Kazakova's `arXiv:2603.00747`, proved
under standard Lean axioms:

* `Papers.arxiv_2603_00747.th_2_2_local`: localized version on a dyadic cube `dyadicCube s mΔ`
  requiring convergence only on `dyadicCube s mΔ ∩ A` and
  `0 < dyadicVecHaar d (dyadicCube s mΔ ∩ A)`.
* `Papers.arxiv_2603_00747.th_2_2`: Theorem 2 (`th-2-2`), showing that under property P
  (`hN_P`) and bounded binary Hamming weight (`hN_pop`), convergence of `S_{N_i}` and
  `S_{N_i + 2^s}` to a common limit on `A` implies `∫_Δ W_{N_i 1} dτ → 0` for every dyadic cube
  `Δ` meeting `A` in positive Haar measure.

## Source correspondence

* `Kazakova.tex`, Section 3.2 (`th-2-2`, equations `(Eq:2:1)`,
  `(Eq:2-0)`, `(Eq:2:2)`, `(Eq:U-01)`–`(Eq:U-03)`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

private theorem card_parityZeroVecs {d : ℕ} (hd : 0 < d) :
    (parityZeroVecs d).card = 2 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let e : (Fin m → ZMod 2) ≃ {σ : Fin (m + 1) → ZMod 2 // σ ∈ parityZeroVecs (m + 1)} :=
    { toFun := fun τ ↦ ⟨Fin.cons (-∑ j : Fin m, τ j) τ,
        mem_parityZeroVecs.mpr (by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [neg_add_cancel])⟩
      invFun := fun σ ↦ Fin.tail σ.1
      left_inv := fun τ ↦ by ext j; simp
      right_inv := fun σ ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ by rfl) i
        have hsum : (∑ k : Fin (m + 1), σ.1 k) = 0 := mem_parityZeroVecs.mp σ.2
        rw [Fin.sum_univ_succ] at hsum
        exact (eq_neg_of_add_eq_zero_left hsum).symm }
  rw [Nat.succ_sub_one, ← Fintype.card_coe (parityZeroVecs (m + 1)), ← Fintype.card_congr e,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem card_piFinset_parityZeroVecs {d l : ℕ} (hd : 0 < d) :
    (Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d)).card = 2 ^ (l * (d - 1)) := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_parityZeroVecs hd, ← pow_mul, mul_comm]

private theorem ge_of_mem_equivBitIndices_of_two_pow_dvd {n q x : ℕ} (hdvd : 2 ^ q ∣ n)
    (hx : x ∈ Finset.equivBitIndices n) : q ≤ x := by
  rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hx
  rcases hdvd with ⟨t, rfl⟩
  rw [mul_comm (2 ^ q) t, Nat.testBit_mul_two_pow] at hx
  have hdec : decide (q ≤ x) = true := (Bool.and_eq_true _ _).mp hx |>.1
  exact of_decide_eq_true hdec

private theorem exists_bitExponents {n q : ℕ} (hdvd : 2 ^ q ∣ n) :
    ∃ k : Fin n.popcount → ℕ,
      StrictAnti k ∧ (∀ j : Fin n.popcount, q ≤ k j) ∧ (∑ j : Fin n.popcount, 2 ^ k j) = n := by
  let S := Finset.equivBitIndices n
  have hcard : S.card = n.popcount := (Nat.popcount_def n).symm
  let e : Fin n.popcount ≃o S := S.orderIsoOfFin hcard
  let k : Fin n.popcount → ℕ := fun j ↦ (e ⟨n.popcount - 1 - j.val, by
    have := j.isLt; omega⟩).1
  refine ⟨k, ?_, ?_, ?_⟩
  · intro a b hab
    have hidx : (⟨n.popcount - 1 - b.val, by have := b.isLt; omega⟩ : Fin n.popcount) <
        ⟨n.popcount - 1 - a.val, by have := a.isLt; omega⟩ := by
      change n.popcount - 1 - b.val < n.popcount - 1 - a.val
      have ha := a.isLt; have hb := b.isLt; have hlt : a.val < b.val := hab; omega
    exact e.strictMono hidx
  · intro j
    exact ge_of_mem_equivBitIndices_of_two_pow_dvd hdvd
      (e ⟨n.popcount - 1 - j.val, by have := j.isLt; omega⟩).2
  · have hsum : (∑ j : Fin n.popcount, 2 ^ k j) = ∑ x ∈ S, 2 ^ x := by
      refine Finset.sum_bij (fun j _ ↦ k j) ?_ ?_ ?_ ?_
      · intro j _; exact (e _).2
      · intro a _ b _ heq
        have he_eq : e ⟨n.popcount - 1 - a.val, by have := a.isLt; omega⟩ =
            e ⟨n.popcount - 1 - b.val, by have := b.isLt; omega⟩ := Subtype.ext heq
        have hidx_eq := congrArg Fin.val (e.injective he_eq)
        dsimp only at hidx_eq
        have ha := a.isLt; have hb := b.isLt
        exact Fin.ext (by omega)
      · intro x hx
        let j₀ := e.symm ⟨x, hx⟩
        refine ⟨⟨n.popcount - 1 - j₀.val, by have := j₀.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [k]
        have hrev : (⟨n.popcount - 1 - (n.popcount - 1 - j₀.val),
            by have := j₀.isLt; omega⟩ : Fin n.popcount) = j₀ := by
          ext; have := j₀.isLt; dsimp; omega
        rw [hrev]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      · intro _ _; rfl
    rw [hsum]
    change Finset.equivBitIndices.symm S = n
    exact Finset.equivBitIndices.symm_apply_apply n

private theorem sum_dyadicGenVec_pad {d l L : ℕ} (hlL : l ≤ L) (k_bit : Fin l → ℕ)
    (k₀ : ℕ) (σ : Fin l → Fin d → ZMod 2) :
    let k_pad : Fin L → ℕ := fun j ↦ if h : j.val < l then k_bit ⟨j.val, h⟩ else k₀
    let σ_pad : Fin L → Fin d → ZMod 2 := fun j ↦ if h : j.val < l then σ ⟨j.val, h⟩ else 0
    (∑ j : Fin L, dyadicGenVec (k_pad j) (σ_pad j)) =
      ∑ j : Fin l, dyadicGenVec (k_bit j) (σ j) := by
  intro k_pad σ_pad
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L)) (fun j ↦ j.val < l)]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ j.val < l),
      dyadicGenVec (k_pad j) (σ_pad j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : ¬ j.val < l := (Finset.mem_filter.mp hj).2
    have hσ0 : σ_pad j = 0 := by simp [σ_pad, hnot]
    rw [hσ0]
    ext q
    simp [dyadicGenVec_apply]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE hlL j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro a _ b _ heq; exact Fin.castLE_injective hlL heq
  · intro j hj
    have hjl : j.val < l := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val, hjl⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    simp [k_pad, σ_pad, j.isLt]

private theorem blockSum_eq_quasimeasureStepIntegral {d : ℕ} (c : WalshSeries d)
    {M s : ℕ} (hM_dvd : 2 ^ s ∣ M) {mΔ : Fin d → Fin (2 ^ s)} {g : DyadicVec d}
    (hg : g ∈ dyadicCube s mΔ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico M (M + 2 ^ s)), c n * walshVec n g =
      (2 : ℂ) ^ (s * d) * walshVec (fun _ ↦ M) g *
        quasimeasureStepIntegral (generatedQuasimeasure c) (max s (Nat.log 2 M + 1))
          ((dyadicCube s mΔ).indicator (walshVec (fun _ ↦ M))) := by
  classical
  let K₀ := max s (Nat.log 2 M + 1)
  let K := K₀ + 1
  have hM_lt_K₀ : M < 2 ^ K₀ := lt_of_lt_of_le
    (Nat.lt_pow_succ_log_self (by decide) M) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hs_le_K₀ : s ≤ K₀ := le_max_left _ _
  have hM_le_K : M + 2 ^ s ≤ 2 ^ K := by
    have h2s : 2 ^ s ≤ 2 ^ K₀ := Nat.pow_le_pow_right (by decide) hs_le_K₀
    have hpow : 2 ^ K = 2 ^ K₀ + 2 ^ K₀ := by dsimp only [K]; rw [pow_succ']; ring
    omega
  rw [← quasimeasureStepIntegral_generatedQuasimeasure_dirichletKernelVec_diff c
    (N₁ := fun _ ↦ M) (N₂ := fun _ ↦ M + 2 ^ s) (K := K)
    (fun _ ↦ ⟨Nat.le_add_right _ _, hM_le_K⟩) g]
  have hcoset : ∀ (x : DyadicVec d) (l : Fin d),
      x l + g l ∈ CantorDyadicGroup.dyadicSubgroup s ↔
        x l ∈ CantorDyadicGroup.dyadicEnumCoset s (mΔ l) := fun x l ↦ by
    have hgl : g l ∈ CantorDyadicGroup.dyadicEnumCoset s (mΔ l) := (mem_dyadicCube.mp hg) l
    rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hgl ⊢
    rw [CantorDyadicGroup.dyadicCoset_eq_iff.mpr hgl, CantorDyadicGroup.dyadicCoset_def,
      Set.mem_ofPred_eq, CantorDyadicGroup.sub_eq_add]
  have hint_eq : ∀ x : DyadicVec d,
      (∏ l : Fin d, (dirichletKernel (M + 2 ^ s) (x l + g l) -
        dirichletKernel M (x l + g l))) =
      ((2 : ℂ) ^ (s * d) * walshVec (fun _ ↦ M) g) *
        (dyadicCube s mΔ).indicator (walshVec (fun _ ↦ M)) x := fun x ↦ by
    have hfac : ∀ l : Fin d,
        dirichletKernel (M + 2 ^ s) (x l + g l) - dirichletKernel M (x l + g l) =
          (CantorDyadicGroup.walsh M (x l + g l) : ℂ) *
            if x l ∈ CantorDyadicGroup.dyadicEnumCoset s (mΔ l) then (2 : ℂ) ^ s else 0 :=
      fun l ↦ by
        rw [dirichletKernel_add_two_pow_sub hM_dvd, dirichletKernel_two_pow]
        congr 1
        exact if_congr (hcoset x l) rfl rfl
    simp_rw [hfac, Finset.prod_mul_distrib]
    have hwal :
        (∏ l : Fin d, (CantorDyadicGroup.walsh M (x l + g l) : ℂ)) =
          walshVec (fun _ ↦ M) g * walshVec (fun _ ↦ M) x := by
      have heq : (∏ l : Fin d, (CantorDyadicGroup.walsh M (x l + g l) : ℂ)) =
          walshVec (fun _ ↦ M) (x + g) := by
        rw [walshVec_def]; rfl
      rw [heq, walshVec_add, mul_comm]
    have hind :
        (∏ l : Fin d, if x l ∈ CantorDyadicGroup.dyadicEnumCoset s (mΔ l)
          then (2 : ℂ) ^ s else 0) =
          if x ∈ dyadicCube s mΔ then (2 : ℂ) ^ (s * d) else 0 := by
      by_cases hx : x ∈ dyadicCube s mΔ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
        have hterm : ∀ l : Fin d,
            (if x l ∈ CantorDyadicGroup.dyadicEnumCoset s (mΔ l) then (2 : ℂ) ^ s else 0) =
              (2 : ℂ) ^ s :=
          fun l ↦ ite_eq_left_iff.mpr fun h ↦ absurd ((mem_dyadicCube.mp hx) l) h
        rw [Finset.prod_congr rfl fun l _ ↦ hterm l, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
        rw [mem_dyadicCube] at hx
        push Not at hx
        obtain ⟨l₀, hl₀⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hl₀)
    rw [hwal, hind]
    by_cases hx : x ∈ dyadicCube s mΔ
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
      ring
    · simp [hx]
  simp_rw [hint_eq]
  rw [quasimeasureStepIntegral_smul]
  congr 1
  refine quasimeasureStepIntegral_eq_of_le (generatedQuasimeasure c) (Nat.le_succ K₀)
    fun m' x hx ↦ ?_
  let rep : DyadicVec d := fun l ↦ CantorDyadicGroup.dyadicEnumRep K₀ (m' l)
  have hrep : rep ∈ dyadicCube K₀ m' :=
    mem_dyadicCube.mpr fun l ↦ dyadicEnumRep_mem_dyadicEnumCoset K₀ (m' l)
  have hmem_iff : x ∈ dyadicCube s mΔ ↔ rep ∈ dyadicCube s mΔ := by
    simp only [mem_dyadicCube]
    refine forall_congr' fun l ↦ ?_
    have hxl := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp ((mem_dyadicCube.mp hx) l)
    have hrl := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp ((mem_dyadicCube.mp hrep) l)
    simp only [CantorDyadicGroup.mem_dyadicEnumCoset_iff]
    refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
    rw [hxl i (hi.trans_le hs_le_K₀), hrl i (hi.trans_le hs_le_K₀)]
  by_cases hxΔ : x ∈ dyadicCube s mΔ
  · have hrΔ : rep ∈ dyadicCube s mΔ := hmem_iff.mp hxΔ
    rw [Set.indicator_of_mem hxΔ, Set.indicator_of_mem hrΔ]
    exact walshVec_const_on_dyadicCube (fun _ ↦ hM_lt_K₀) m' hx
  · have hrΔ : rep ∉ dyadicCube s mΔ := fun h ↦ hxΔ (hmem_iff.mpr h)
    rw [Set.indicator_of_notMem hxΔ, Set.indicator_of_notMem hrΔ]

/-- Localized version of Theorem 2 (`th-2-2`) on a dyadic cube `dyadicCube s mΔ`, requiring
convergence only on `dyadicCube s mΔ ∩ A` and `0 < dyadicVecHaar d (dyadicCube s mΔ ∩ A)`
without a separate global positivity assumption on `A`. -/
theorem th_2_2_local {d : ℕ} (hd : 0 < d) {N : ℕ → ℕ}
    (hN_pos : ∀ i, 0 < N i)
    (hN_P : ∀ q : ℕ, ∀ᶠ i in atTop, 2 ^ q ∣ N i)
    (hN_pop : ∃ L : ℕ, ∀ i, (N i).popcount ≤ L)
    (A : Set (DyadicVec d)) (hA_meas : MeasurableSet A)
    (c : WalshSeries d)
    (s : ℕ) (mΔ : Fin d → Fin (2 ^ s))
    (hconv : ∀ g ∈ dyadicCube s mΔ ∩ A, ∃ L : ℂ,
      Tendsto (fun i ↦ cubicPartialSum c (N i) g) atTop (𝓝 L) ∧
      Tendsto (fun i ↦ cubicPartialSum c (N i + 2 ^ s) g) atTop (𝓝 L))
    (hΔA : 0 < dyadicVecHaar d (dyadicCube s mΔ ∩ A)) :
    Tendsto (fun i ↦ quasimeasureStepIntegral (generatedQuasimeasure c)
      (max s (Nat.log 2 (N i) + 1))
      ((dyadicCube s mΔ).indicator (walshVec (fun _ ↦ N i)))) atTop (𝓝 0) := by
  classical
  let f : ℕ → DyadicVec d → ℂ := fun i g ↦
    cubicPartialSum c (N i + 2 ^ s) g - cubicPartialSum c (N i) g
  let S₀ : Set (DyadicVec d) := dyadicCube s mΔ ∩ A
  have hS₀_meas : MeasurableSet S₀ := (dyadicCube_measurableSet s mΔ).inter hA_meas
  have hS₀_ne_top : dyadicVecHaar d S₀ ≠ ∞ := measure_ne_top (dyadicVecHaar d) S₀
  have hf_meas : ∀ i, StronglyMeasurable (f i) := fun i ↦
    ((continuous_cubicPartialSum c (N i + 2 ^ s)).sub
      (continuous_cubicPartialSum c (N i))).stronglyMeasurable
  have hf_ae : ∀ᵐ g ∂(dyadicVecHaar d),
      g ∈ S₀ → Tendsto (fun i ↦ f i g) atTop (𝓝 (0 : ℂ)) :=
    Filter.Eventually.of_forall fun g hg ↦ by
      obtain ⟨L, hL1, hL2⟩ := hconv g hg
      simpa [f, sub_self] using hL2.sub hL1
  have hδ_pos : 0 < dyadicVecHaar d S₀ / 2 := ENNReal.half_pos hΔA.ne'
  obtain ⟨t, ht_sub, ht_meas, ht_le, h_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf_meas stronglyMeasurable_const
      hS₀_meas hS₀_ne_top hf_ae hδ_pos
  let E : Set (DyadicVec d) := S₀ \ t
  have hE_sub : E ⊆ dyadicCube s mΔ := Set.sdiff_subset.trans Set.inter_subset_left
  have hE_meas : MeasurableSet E := hS₀_meas.diff ht_meas
  have hE_pos : 0 < dyadicVecHaar d E := by
    rw [measure_sdiff ht_sub ht_meas.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_pos_iff_lt.mpr (lt_of_le_of_lt ht_le (ENNReal.half_lt_self hΔA.ne' hS₀_ne_top))
  obtain ⟨L, hL⟩ := hN_pop
  obtain ⟨k₀, _, hlem2⟩ := lem_2 s mΔ hE_sub hE_meas hE_pos L
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_unif_ev : ∀ᶠ i in atTop, ∀ g ∈ E, ‖f i g‖ < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h_unif ε hε] with i hi g hg
    simpa [dist_zero_left] using hi g hg
  have h_ev := h_unif_ev.and (hN_P (max k₀ (s + 1)))
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp h_ev
  refine ⟨I₀, fun i hi ↦ ?_⟩
  obtain ⟨hf_bound, hN_dvd⟩ := hI₀ i hi
  rw [dist_zero_right]
  let l := (N i).popcount
  have hl_pos : 1 ≤ l := Nat.popcount_pos_iff.mpr (hN_pos i)
  have hl_le : l ≤ L := hL i
  obtain ⟨k_bit, hk_anti, hk_ge, hk_sum⟩ := exists_bitExponents hN_dvd
  let k_pad : Fin L → ℕ := fun j ↦ if h : j.val < l then k_bit ⟨j.val, h⟩ else k₀
  have hk_pad_ge : ∀ j : Fin L, k₀ ≤ k_pad j := fun j ↦ by
    dsimp only [k_pad]
    split_ifs with h
    · exact le_trans (le_max_left k₀ (s + 1)) (hk_ge ⟨j.val, h⟩)
    · exact le_rfl
  obtain ⟨g, hgΔ, hgE⟩ := hlem2 k_pad hk_pad_ge
  let S_σ := Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d)
  have hgE_bit : ∀ σ : Fin l → Fin d → ZMod 2,
      g + ∑ j : Fin l, dyadicGenVec (k_bit j) (σ j) ∈ E := fun σ ↦ by
    let σ_pad : Fin L → Fin d → ZMod 2 := fun j ↦ if h : j.val < l then σ ⟨j.val, h⟩ else 0
    have hsum_eq := sum_dyadicGenVec_pad hl_le k_bit k₀ σ
    dsimp only at hsum_eq
    rw [← hsum_eq]
    exact hgE σ_pad
  let r : ℕ := 2 ^ s - 1
  have hr : r < 2 ^ k_bit ⟨l - 1, Nat.sub_lt hl_pos Nat.one_pos⟩ := by
    have hs1_le : s + 1 ≤ k_bit ⟨l - 1, Nat.sub_lt hl_pos Nat.one_pos⟩ :=
      le_trans (le_max_right k₀ (s + 1)) (hk_ge _)
    have hpow1 : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self s)
    have hpow2 : 2 ^ (s + 1) ≤ 2 ^ k_bit ⟨l - 1, Nat.sub_lt hl_pos Nat.one_pos⟩ :=
      Nat.pow_le_pow_right (by decide) hs1_le
    have h2s_pos : 0 < 2 ^ s := by positivity
    omega
  have hM1 : (∑ j : Fin l, 2 ^ k_bit j) = N i := hk_sum
  have hM2_succ : (∑ j : Fin l, 2 ^ k_bit j) + r + 1 = N i + 2 ^ s := by
    have h2s_pos : 0 < 2 ^ s := by positivity
    dsimp only [r]
    omega
  have hIcc_eq : Finset.Icc (N i) (N i + r) = Finset.Ico (N i) (N i + 2 ^ s) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hlem1 := lem_1 hd hl_pos k_bit hk_anti r hr c g
  dsimp only at hlem1
  rw [hM2_succ, hM1, hIcc_eq] at hlem1
  have hS_σ_nonempty : S_σ.Nonempty := ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ by simp⟩
  have hnorm_lhs :
      ‖∑ σ ∈ S_σ, f i (g + ∑ j : Fin l, dyadicGenVec (k_bit j) (σ j))‖ <
        (2 : ℝ) ^ (l * (d - 1)) * ε := by
    have hle1 : ‖∑ σ ∈ S_σ, f i (g + ∑ j : Fin l, dyadicGenVec (k_bit j) (σ j))‖ ≤
        ∑ σ ∈ S_σ, ‖f i (g + ∑ j : Fin l, dyadicGenVec (k_bit j) (σ j))‖ := norm_sum_le _ _
    have hlt2 : (∑ σ ∈ S_σ, ‖f i (g + ∑ j : Fin l, dyadicGenVec (k_bit j) (σ j))‖) <
        ∑ _σ ∈ S_σ, ε :=
      Finset.sum_lt_sum_of_nonempty hS_σ_nonempty fun σ _ ↦ hf_bound _ (hgE_bit σ)
    have hcard : (∑ _σ ∈ S_σ, ε) = (2 : ℝ) ^ (l * (d - 1)) * ε := by
      rw [Finset.sum_const, nsmul_eq_mul, card_piFinset_parityZeroVecs hd]
      push_cast
      rfl
    exact (hle1.trans_lt hlt2).trans_eq hcard
  have hnorm_rhs :
      ‖(2 : ℂ) ^ (l * (d - 1)) *
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (N i) (N i + 2 ^ s)),
            c n * walshVec n g‖ =
        (2 : ℝ) ^ (l * (d - 1)) *
          ‖∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (N i) (N i + 2 ^ s)),
            c n * walshVec n g‖ := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
  have hblock_lt :
      ‖∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (N i) (N i + 2 ^ s)),
          c n * walshVec n g‖ < ε := by
    have hlt_mul : (2 : ℝ) ^ (l * (d - 1)) *
        ‖∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (N i) (N i + 2 ^ s)),
          c n * walshVec n g‖ < (2 : ℝ) ^ (l * (d - 1)) * ε := by
      rw [← hnorm_rhs, ← hlem1]
      exact hnorm_lhs
    exact lt_of_mul_lt_mul_left hlt_mul (by positivity)
  have hN_s_dvd : 2 ^ s ∣ N i :=
    dvd_trans (Nat.pow_dvd_pow 2 (le_trans (Nat.le_succ s) (le_max_right k₀ (s + 1)))) hN_dvd
  have hblock_eq := blockSum_eq_quasimeasureStepIntegral c hN_s_dvd hgΔ
  have hnorm_block :
      ‖∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (N i) (N i + 2 ^ s)),
          c n * walshVec n g‖ =
        (2 : ℝ) ^ (s * d) *
          ‖quasimeasureStepIntegral (generatedQuasimeasure c) (max s (Nat.log 2 (N i) + 1))
            ((dyadicCube s mΔ).indicator (walshVec (fun _ ↦ N i)))‖ := by
    rw [hblock_eq, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_walshVec, mul_one]
  have hle_final :
      ‖quasimeasureStepIntegral (generatedQuasimeasure c) (max s (Nat.log 2 (N i) + 1))
          ((dyadicCube s mΔ).indicator (walshVec (fun _ ↦ N i)))‖ ≤
        (2 : ℝ) ^ (s * d) *
          ‖quasimeasureStepIntegral (generatedQuasimeasure c) (max s (Nat.log 2 (N i) + 1))
            ((dyadicCube s mΔ).indicator (walshVec (fun _ ↦ N i)))‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  exact hle_final.trans_lt (hnorm_block ▸ hblock_lt)

/-- Theorem 2 (`th-2-2`, eq. `(Eq:2:2)`): if `N i` satisfies property P (`hN_P`) with bounded
binary Hamming weight (`hN_pop`) and the cubic partial sums `S_{N_i}(g)` and `S_{N_i + 2^s}(g)`
converge to a common finite limit on a positive-measure Borel set `A`, then
`∫_{Δ} W_{N_i 1} dτ → 0` for every dyadic cube `Δ` with `μ(Δ ∩ A) > 0`. -/
theorem th_2_2 (d : ℕ) (hd : 0 < d) (N : ℕ → ℕ)
    (hN_pos : ∀ i, 0 < N i)
    (hN_P : ∀ q : ℕ, ∀ᶠ i in atTop, 2 ^ q ∣ N i)
    (hN_pop : ∃ L : ℕ, ∀ i, (N i).popcount ≤ L)
    (A : Set (DyadicVec d)) (hA_meas : MeasurableSet A) (_hA_pos : 0 < dyadicVecHaar d A)
    (c : WalshSeries d)
    (hconv : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun i ↦ cubicPartialSum c (N i) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun i ↦ cubicPartialSum c (N i + 2 ^ s) g) atTop (𝓝 L))
    (s : ℕ) (mΔ : Fin d → Fin (2 ^ s)) (hΔA : 0 < dyadicVecHaar d (dyadicCube s mΔ ∩ A)) :
    Tendsto (fun i ↦ quasimeasureStepIntegral (generatedQuasimeasure c)
      (max s (Nat.log 2 (N i) + 1))
      ((dyadicCube s mΔ).indicator (walshVec (fun _ ↦ N i)))) atTop (𝓝 0) :=
  th_2_2_local hd hN_pos hN_P hN_pop A hA_meas c s mΔ
    (fun g hg ↦ let ⟨L, hL1, hL2⟩ := hconv g hg.2; ⟨L, hL1, hL2 s⟩) hΔA

end Papers.arxiv_2603_00747
