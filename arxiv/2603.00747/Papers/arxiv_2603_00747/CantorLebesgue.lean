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

public import Papers.arxiv_2603_00747.AuxLemmas
public import PaperLib.Data.Nat.Popcount

import Mathlib.MeasureTheory.Function.Egorov

/-!
# Cantor–Lebesgue Type Theorem and Unbounded Diagonal Coefficients (`arXiv:2603.00747`)

Formalization of Section 3.4 (`p-2-1`, Theorems 9 and 10) of Anna Kazakova's `arXiv:2603.00747`,
proved under standard Lean axioms:

* `theorem_1_1`: repaired Cantor–Lebesgue type theorem (`theorem-1-1`, eq. `(3.52)`) on a
  positive-measure Borel set `A ⊆ DyadicVec d`, adding the omitted property-`P` hypothesis
  (`∀ q, ∀ᶠ s in atTop, 2 ^ q ∣ n s`) and positivity (`∀ᶠ s in atTop, 0 < n s`) alongside
  bounded binary Hamming weight (`∃ L, ∀ s, (n s).popcount ≤ L`).
* `theorem_1_1_counterexample`: erratum counterexample showing that without property `P`,
  `A = {g | g 0 0 = 0}` (`d ≥ 2`) has positive Haar measure `2⁻¹` while `n s = 2 ^ (s + 1) + 1`
  has `(n s).popcount = 2` and a Walsh series converging over cubes to `0` on `A` has
  `c (fun _ ↦ n s) = 1`.
* `theorem_1_2`: everywhere cube-convergent double Walsh series (`d = 2`) whose diagonal
  coefficients along a prescribed block-end sequence `n` grow faster than `|B s|` in `limsup`
  (`theorem-1-2`).

## Source correspondence

* `Kazakova.tex`, Section 3.4 (`p-2-1`), `theorem-1-1`,
  equations `(3.51)`–`(3.55)`, `theorem-1-2`, and `(3.56)`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

/-! ### Auxiliary combinatorics and Egorov/Lemma-2 helpers -/

private theorem card_parityZeroVecs {d : ℕ} (hd : 0 < d) :
    (parityZeroVecs d).card = 2 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one, ← show (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]]
  refine (Finset.card_bij (fun τ _ ↦ Fin.cons (-(∑ i : Fin m, τ i)) τ)
    (fun τ _ ↦ by
      rw [mem_parityZeroVecs, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, neg_add_cancel])
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.succ)
    (fun σ hσ ↦ ⟨Fin.tail σ, Finset.mem_univ _, by
      rw [mem_parityZeroVecs, Fin.sum_univ_succ] at hσ
      rw [(eq_neg_of_add_eq_zero_left (by simpa [Fin.tail] using hσ)).symm]
      exact Fin.cons_self_tail σ⟩)).symm

private theorem continuous_cubicPartialSum' {d : ℕ} (c : WalshSeries d) (N : ℕ) :
    Continuous (cubicPartialSum c N) := by
  classical
  rw [show cubicPartialSum c N =
      fun g ↦ ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N), c n * walshVec n g from
    funext fun g ↦ by rw [cubicPartialSum_def, partialSum_def]]
  have hfin : ∀ s : Finset (Fin d → ℕ),
      Continuous (fun g : DyadicVec d ↦ ∑ n ∈ s, c n * walshVec n g) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (continuous_const.mul (continuous_walshVec a)).add ih
  exact hfin _

private theorem bit_ge_of_two_pow_dvd {n k₀ i : ℕ} (hdvd : 2 ^ k₀ ∣ n)
    (hi : i ∈ Finset.equivBitIndices n) : k₀ ≤ i := by
  by_contra hlt
  rcases dvd_trans (Nat.pow_dvd_pow 2 (Nat.lt_of_not_ge hlt)) hdvd with ⟨t, ht⟩
  have hdiv : n / 2 ^ i = 2 * t := by
    rw [show n = (2 * t) * 2 ^ i by rw [ht, pow_succ']; ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hbit : n.testBit i = true := by
    simpa [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] using hi
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv] at hbit
  simp at hbit

private theorem exists_strictAnti_bits {n k₀ : ℕ} (hdvd : 2 ^ k₀ ∣ n) :
    ∃ k : Fin n.popcount → ℕ, StrictAnti k ∧ (∀ j, k₀ ≤ k j) ∧
      (∑ j : Fin n.popcount, 2 ^ k j) = n := by
  let B := Finset.equivBitIndices n
  have hcard : B.card = n.popcount := (Nat.popcount_def n).symm
  let f : Fin n.popcount ↪o ℕ := B.orderEmbOfFin hcard
  let k : Fin n.popcount → ℕ := fun j ↦ f j.rev
  refine ⟨k, fun _ _ hij ↦ f.strictMono (Fin.rev_strictAnti hij),
    fun j ↦ bit_ge_of_two_pow_dvd hdvd (Finset.orderEmbOfFin_mem B hcard j.rev), ?_⟩
  have hsum : (∑ j : Fin n.popcount, 2 ^ k j) = ∑ i ∈ B, 2 ^ i := by
    refine Finset.sum_bij (fun j _ ↦ k j) (fun j _ ↦ Finset.orderEmbOfFin_mem B hcard j.rev)
      (fun _ _ _ _ h ↦ Fin.rev_injective (f.injective h)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : i ∈ Set.range f := by rwa [Finset.range_orderEmbOfFin B hcard]
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j.rev, Finset.mem_univ _, by simpa [k] using hj⟩
  rw [hsum]
  change Finset.equivBitIndices.symm B = n
  simp [B]

private theorem lem_2_pad {d : ℕ} {E : Set (DyadicVec d)} (hE_meas : MeasurableSet E)
    (hE_pos : 0 < dyadicVecHaar d E) (L : ℕ) :
    ∃ k₀ : ℕ, ∀ (l : ℕ), l ≤ L → ∀ (k : Fin l → ℕ), (∀ j, k₀ ≤ k j) →
      ∃ g : DyadicVec d, ∀ (σ : Fin l → Fin d → ZMod 2),
        g + ∑ j : Fin l, dyadicGenVec (k j) (σ j) ∈ E := by
  have hE_sub : E ⊆ dyadicCube 0 (fun _ ↦ 0) := fun g _ ↦ by
    rw [mem_dyadicCube]
    exact fun _ ↦ CantorDyadicGroup.mem_dyadicEnumCoset_iff.mpr fun _ hi ↦ by omega
  obtain ⟨k₀, _, hlem⟩ := lem_2 0 (fun _ ↦ 0) hE_sub hE_meas hE_pos L
  refine ⟨k₀, fun l hl k hk ↦ ?_⟩
  let k_pad : Fin L → ℕ := fun i ↦ if h : i.val < l then k ⟨i.val, h⟩ else k₀
  obtain ⟨g, _, hg⟩ := hlem k_pad fun i ↦ by
    dsimp only [k_pad]; split_ifs with h <;> [exact hk _; exact le_rfl]
  refine ⟨g, fun σ ↦ ?_⟩
  let σ_pad : Fin L → Fin d → ZMod 2 := fun i ↦ if h : i.val < l then σ ⟨i.val, h⟩ else 0
  let S : Finset (Fin L) := Finset.univ.filter fun i ↦ i.val < l
  have hrest : ∑ i ∈ Finset.univ \ S, dyadicGenVec (k_pad i) (σ_pad i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnot : ¬ (i.val < l) := by simpa [S] using (Finset.mem_sdiff.mp hi).2
      have hσ0 : σ_pad i = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hnot
      ext q; simp [hσ0, dyadicGenVec_apply]
  have hsum_eq :
      (∑ j : Fin l, dyadicGenVec (k j) (σ j)) =
        ∑ i : Fin L, dyadicGenVec (k_pad i) (σ_pad i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hrest, zero_add]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, j.isLt.trans_le hl⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ by dsimp only [k_pad, σ_pad]; split_ifs with hj <;> [rfl; exact absurd j.isLt hj]
  rw [hsum_eq]
  exact hg σ_pad

/-! ### Theorem 9 (repaired) and Theorem 9 counterexample -/

/-- Repaired Theorem 9 (`theorem-1-1`, eq. `(3.52)`): if a `d`-dimensional Walsh series `c`
converges over cubes at every point of a positive-measure Borel set `A ⊆ DyadicVec d`, and `n`
is a sequence of positive indices with uniformly bounded binary Hamming weight `(n s).popcount ≤ L`
and property `P` (`∀ q, ∀ᶠ s in atTop, 2 ^ q ∣ n s`), then `c (n s · 1) → 0`. -/
theorem theorem_1_1 {d : ℕ} (hd : 0 < d) (c : WalshSeries d) {A : Set (DyadicVec d)}
    (hA_meas : MeasurableSet A) (hA_pos : 0 < dyadicVecHaar d A)
    (hconv : ∀ g ∈ A, ConvergesOverCubesAt c g) {n : ℕ → ℕ}
    (hn_pop : ∃ L : ℕ, ∀ s, (n s).popcount ≤ L)
    (hn_P : ∀ q : ℕ, ∀ᶠ s in atTop, 2 ^ q ∣ n s)
    (hn_pos : ∀ᶠ s in atTop, 0 < n s) :
    Tendsto (fun s : ℕ ↦ c (fun _ ↦ n s)) atTop (𝓝 0) := by
  classical
  obtain ⟨L, hL⟩ := hn_pop
  have hconv' : ∀ g ∈ A, ∃ z : ℂ, ConvergesOverCubesTo c g z := fun g hg ↦
    convergesOverCubesAt_iff.mp (hconv g hg)
  let fN : ℕ → DyadicVec d → ℂ := fun N g ↦ if g ∈ A then cubicPartialSum c N g else 0
  let limFn : DyadicVec d → ℂ := fun g ↦
    if h : g ∈ A then Classical.choose (hconv' g h) else 0
  have hfN_meas : ∀ N : ℕ, AEStronglyMeasurable (fN N) (dyadicVecHaar d) := fun N ↦
    (Measurable.ite hA_meas (continuous_cubicPartialSum' c N).measurable
      measurable_const).aestronglyMeasurable
  have hlim_ae : ∀ᵐ g ∂(dyadicVecHaar d), Tendsto (fun N ↦ fN N g) atTop (𝓝 (limFn g)) :=
    Filter.Eventually.of_forall fun g ↦ by
      by_cases hg : g ∈ A
      · have ht := convergesOverCubesTo_iff.mp (Classical.choose_spec (hconv' g hg))
        simpa [fN, limFn, hg] using ht
      · simp [fN, limFn, hg]
  obtain ⟨t, ht_meas, ht_le, hunif⟩ := MeasureTheory.tendstoUniformlyOn_of_ae_tendsto' hfN_meas
    hlim_ae (ENNReal.half_pos hA_pos.ne')
  let E : Set (DyadicVec d) := A \ t
  have hE_pos : 0 < dyadicVecHaar d E := by
    by_contra h0
    have hsub : A ⊆ E ∪ t := fun g hg ↦ by
      by_cases hgt : g ∈ t <;> [exact Or.inr hgt; exact Or.inl ⟨hg, hgt⟩]
    have hle : dyadicVecHaar d A ≤ dyadicVecHaar d E + dyadicVecHaar d t :=
      (measure_mono hsub).trans (measure_union_le E t)
    rw [le_antisymm (not_lt.mp h0) bot_le, zero_add] at hle
    exact not_lt_of_ge (hle.trans ht_le) (ENNReal.half_lt_self hA_pos.ne' (measure_ne_top _ A))
  have hunif_E : TendstoUniformlyOn (fun N g ↦ cubicPartialSum c N g) limFn atTop E := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with N hN g hg
    simpa [fN, hg.1] using hN g hg.2
  obtain ⟨k₀, hk₀⟩ := lem_2_pad (hA_meas.diff ht_meas) hE_pos L
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_E (ε / 2) (half_pos hε))
  rw [← Filter.eventually_atTop]
  filter_upwards [hn_P (max k₀ N₀), hn_pos] with s hs_dvd hs_pos
  have hk₀_dvd : 2 ^ k₀ ∣ n s := dvd_trans (Nat.pow_dvd_pow 2 (le_max_left k₀ N₀)) hs_dvd
  have hN₀_lt : N₀ < n s := by
    have := Nat.lt_two_pow_self (n := N₀)
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right k₀ N₀)
    have := Nat.le_of_dvd hs_pos hs_dvd
    omega
  let l := (n s).popcount
  obtain ⟨k, hk_anti, hk_ge, hsum_k⟩ := exists_strictAnti_bits hk₀_dvd
  obtain ⟨t_s, ht_s⟩ := hk₀ l (hL s) k hk_ge
  have hlem1 := lem_1 hd (Nat.popcount_pos_iff.mpr hs_pos) k hk_anti 0 (by positivity) c t_s
  dsimp only at hlem1
  rw [hsum_k, add_zero] at hlem1
  let V := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (n s) (n s))
  let nsVec : Fin d → ℕ := fun _ ↦ n s
  have hns_mem : nsVec ∈ V := Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have hV_sum : (∑ m ∈ V, c m * walshVec m t_s) = c nsVec * walshVec nsVec t_s := by
    refine Finset.sum_eq_single nsVec (fun m hm hne ↦ False.elim <| hne <| funext fun j ↦ ?_)
      (fun hnot ↦ absurd hns_mem hnot)
    have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm j)
    dsimp only [nsVec]; omega
  rw [hV_sum] at hlem1
  let S_sig := Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d)
  have hS_ne : S_sig.Nonempty :=
    ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by rw [mem_parityZeroVecs]; simp⟩
  have hS_card : S_sig.card = 2 ^ (l * (d - 1)) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_parityZeroVecs hd, ← pow_mul, mul_comm]
  have hterm_lt : ∀ σ ∈ S_sig,
      ‖cubicPartialSum c (n s + 1) (t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j)) -
        cubicPartialSum c (n s) (t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j))‖ < ε := by
    intro σ _
    let x := t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j)
    have h1 := hN₀ (n s + 1) (by omega) x (ht_s σ)
    have h2 := hN₀ (n s) (by omega) x (ht_s σ)
    rw [← dist_eq_norm]
    calc dist (cubicPartialSum c (n s + 1) x) (cubicPartialSum c (n s) x)
        ≤ dist (limFn x) (cubicPartialSum c (n s + 1) x) +
          dist (limFn x) (cubicPartialSum c (n s) x) := by
            rw [dist_comm (limFn x)]; exact dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hsum_lt :
      ‖(2 : ℂ) ^ (l * (d - 1)) * (c nsVec * walshVec nsVec t_s)‖ <
        (2 : ℝ) ^ (l * (d - 1)) * ε := by
    rw [← hlem1]
    calc ‖∑ σ ∈ S_sig,
          (cubicPartialSum c (n s + 1) (t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j)) -
            cubicPartialSum c (n s) (t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j)))‖
        ≤ ∑ σ ∈ S_sig,
            ‖cubicPartialSum c (n s + 1) (t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j)) -
              cubicPartialSum c (n s) (t_s + ∑ j : Fin l, dyadicGenVec (k j) (σ j))‖ :=
          norm_sum_le _ _
      _ < ∑ _σ ∈ S_sig, ε := Finset.sum_lt_sum_of_nonempty hS_ne hterm_lt
      _ = (2 : ℝ) ^ (l * (d - 1)) * ε := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul]; push_cast; rfl
  have hnorm_lhs :
      ‖(2 : ℂ) ^ (l * (d - 1)) * (c nsVec * walshVec nsVec t_s)‖ =
        (2 : ℝ) ^ (l * (d - 1)) * ‖c nsVec‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_walshVec, mul_one]
  rw [hnorm_lhs] at hsum_lt
  simpa [dist_zero_right, nsVec] using lt_of_mul_lt_mul_left hsum_lt (by positivity)

/-- Erratum counterexample for Theorem 9 (`theorem-1-1`): without property `P`, for `d ≥ 2`,
the set `A = {g | g 0 0 = 0}` has positive Haar measure `2⁻¹`, `n s = 2 ^ (s + 1) + 1` satisfies
`(n s).popcount = 2`, and the series with `c (n s · 1) = 1` and
`c (Function.update (n s · 1) 0 (2 ^ (s + 1))) = -1` converges over cubes to `0` everywhere on `A`
while `c (n s · 1) = 1 ↛ 0`. -/
theorem theorem_1_1_counterexample {d : ℕ} (hd : 2 ≤ d) :
    let i0 : Fin d := ⟨0, by omega⟩
    let A : Set (DyadicVec d) := {g : DyadicVec d | g i0 0 = 0}
    let n : ℕ → ℕ := fun s ↦ 2 ^ (s + 1) + 1
    MeasurableSet A ∧ dyadicVecHaar d A = (2 : ℝ≥0∞)⁻¹ ∧ 0 < dyadicVecHaar d A ∧
      (∀ s : ℕ, (n s).popcount = 2) ∧
      ∃ c : WalshSeries d,
        (∀ g ∈ A, ConvergesOverCubesTo c g 0) ∧
        (∀ s : ℕ, c (fun _ ↦ n s) = 1) ∧
        ¬ Tendsto (fun s : ℕ ↦ c (fun _ ↦ n s)) atTop (𝓝 0) := by
  classical
  intro i0 A n
  have hd0 : 0 < d := by omega
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let kBox : Fin d → ℕ := fun l ↦ if l = i0 then 1 else 0
  let mBox : ∀ l : Fin d, Fin (2 ^ kBox l) := fun _ ↦ 0
  have hA_eq : A = dyadicBox kBox mBox := by
    ext g
    rw [mem_dyadicBox, Set.mem_ofPred_eq]
    refine ⟨fun hg l ↦ CantorDyadicGroup.mem_dyadicEnumCoset_iff.mpr fun j hj ↦ ?_, fun hg ↦ ?_⟩
    · by_cases hl : l = i0
      · have : kBox l = 1 := by simp [kBox, hl]
        have hj0 : j = 0 := by omega
        subst hj0; subst hl; simpa [mBox] using hg
      · have : kBox l = 0 := by simp [kBox, hl]
        omega
    · have h0 := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp (hg i0) 0 (by simp [kBox])
      simpa [mBox] using h0
  have hA_meas : MeasurableSet A := by rw [hA_eq]; exact dyadicBox_measurableSet kBox mBox
  have hA_haar : dyadicVecHaar d A = (2 : ℝ≥0∞)⁻¹ := by
    rw [hA_eq, dyadicVecHaar_dyadicBox, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : (∏ l ∈ Finset.univ.erase i0, (2 : ℝ≥0∞)⁻¹ ^ kBox l) = 1 :=
      Finset.prod_eq_one fun l hl ↦ by simp [kBox, Finset.ne_of_mem_erase hl]
    rw [hrest, mul_one]; simp [kBox]
  have hA_pos : 0 < dyadicVecHaar d A := by rw [hA_haar]; simp
  have hpop : ∀ s : ℕ, (n s).popcount = 2 := fun s ↦ by
    dsimp only [n]
    rw [show 2 ^ (s + 1) + 1 = 2 * 2 ^ s + 1 by ring]
    simp [Nat.popcount_def, Finset.equivBitIndices_apply]
  let u : ℕ → Fin d → ℕ := fun s _ ↦ n s
  let v : ℕ → Fin d → ℕ := fun s ↦ Function.update (fun _ ↦ n s) i0 (2 ^ (s + 1))
  have hu_inj : Function.Injective u := fun s t h ↦ by
    have h0 := congrFun h i0
    dsimp [u, n] at h0
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ (s + 1) = 2 ^ (t + 1))
    omega
  have hv_inj : Function.Injective v := fun s t h ↦ by
    have h1 := congrFun h i1
    simp only [v, Function.update_of_ne hi01, n] at h1
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ (s + 1) = 2 ^ (t + 1))
    omega
  have huv_ne : ∀ s t : ℕ, u s ≠ v t := fun s t h ↦ by
    have h0 := congrFun h i0
    simp only [u, v, Function.update_self, n] at h0
    have : (2 ^ (s + 1) + 1) % 2 = 1 := by rw [pow_succ']; omega
    have : (2 ^ (t + 1)) % 2 = 0 := by rw [pow_succ']; omega
    omega
  let c : WalshSeries d := fun m ↦
    if ∃ s, m = u s then 1 else if ∃ s, m = v s then -1 else 0
  have hc_u : ∀ s : ℕ, c (u s) = 1 := fun s ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨s, rfl⟩ h
  have hc_v : ∀ s : ℕ, c (v s) = -1 := fun s ↦ by
    have hnu : ¬ (∃ t, v s = u t) := fun ⟨t, ht⟩ ↦ huv_ne t s ht.symm
    dsimp only [c]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnu),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨s, rfl⟩ h)]
  have hwalsh_eq : ∀ g ∈ A, ∀ s : ℕ, walshVec (u s) g = walshVec (v s) g := fun g hg s ↦ by
    rw [walshVec_def, walshVec_def]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    by_cases hl : l = i0
    · subst hl
      have hdisj : 2 ^ (s + 1) &&& 1 = 0 := by
        rw [Nat.and_comm, Nat.one_and_eq_mod_two, pow_succ']; omega
      have hw1 : CantorDyadicGroup.walsh 1 (g i0) = 1 := by
        rw [show (1 : ℕ) = 2 ^ 0 by norm_num, CantorDyadicGroup.walsh_two_pow]
        simp [show g i0 0 = 0 from hg]
      simp [u, v, n, Nat.add_eq_xor_iff.mpr hdisj, CantorDyadicGroup.walsh_xor, hw1]
    · simp [u, v, hl]
  have hconv : ∀ g ∈ A, ConvergesOverCubesTo c g 0 := fun g hg ↦ by
    rw [convergesOverCubesTo_iff]
    have hzero : ∀ N : ℕ, cubicPartialSum c N g = 0 := fun N ↦ by
      simp only [cubicPartialSum_def, partialSum_def]
      let B := Fintype.piFinset (fun _ : Fin d ↦ Finset.range N)
      let T := (Finset.range N).filter fun s ↦ n s < N
      have hterm_eq : ∀ m ∈ B,
          c m * walshVec m g =
            ∑ s ∈ T, ((if m = u s then walshVec (u s) g else 0) +
              (if m = v s then -(walshVec (v s) g) else 0)) := fun m hm ↦ by
        have hm' := Fintype.mem_piFinset.mp hm
        have hlt_s : ∀ s, n s < N → s ∈ T := fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Nat.lt_two_pow_self (n := s + 1); dsimp [n] at hs; omega), hs⟩
        by_cases hu : ∃ s, m = u s
        · obtain ⟨s, rfl⟩ := hu
          have hs_T := hlt_s s (Finset.mem_range.mp (hm' i0))
          rw [hc_u s, one_mul, Finset.sum_eq_single s]
          · simp [huv_ne s s]
          · intro t _ hts
            simp [show u s ≠ u t from fun h ↦ hts (hu_inj h.symm), huv_ne s t]
          · exact fun h ↦ absurd hs_T h
        · by_cases hv : ∃ s, m = v s
          · obtain ⟨s, rfl⟩ := hv
            have hs_T := hlt_s s (by
              simpa [v, Function.update_of_ne hi01] using Finset.mem_range.mp (hm' i1))
            rw [hc_v s, neg_one_mul, Finset.sum_eq_single s]
            · simp [(huv_ne s s).symm]
            · intro t _ hts
              simp [(huv_ne t s).symm, show v s ≠ v t from fun h ↦ hts (hv_inj h.symm)]
            · exact fun h ↦ absurd hs_T h
          · simp only [c, hu, hv, ↓reduceIte, zero_mul]
            exact (Finset.sum_eq_zero fun s _ ↦ by
              simp [show m ≠ u s from fun h ↦ hu ⟨s, h⟩,
                show m ≠ v s from fun h ↦ hv ⟨s, h⟩]).symm
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_lt : n s < N := (Finset.mem_filter.mp hs).2
      have hu_mem : u s ∈ B := Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr hs_lt
      have hv_mem : v s ∈ B := Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (by
        by_cases hl : l = i0
        · subst hl; simp only [v, Function.update_self]; dsimp [n] at hs_lt; omega
        · simp [v, hl, hs_lt])
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hu_mem, hv_mem, ↓reduceIte]
      rw [hwalsh_eq g hg s, add_neg_cancel]
    simp_rw [hzero]
    exact tendsto_const_nhds
  refine ⟨hA_meas, hA_haar, hA_pos, hpop, c, hconv, hc_u, ?_⟩
  intro htend
  have hconst : Tendsto (fun s : ℕ ↦ c (fun _ ↦ n s)) atTop (𝓝 1) := by
    simp_rw [show ∀ s, c (fun _ ↦ n s) = 1 from hc_u]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst htend)

/-! ### Theorem 10 (`theorem-1-2`) -/

private theorem two_pow_dvd_add_one_of_testBit {q : ℕ} :
    ∀ {n : ℕ}, (∀ i < q, n.testBit i = true) → 2 ^ q ∣ n + 1 := by
  induction q with
  | zero => intro _ _; simp
  | succ q ih =>
    intro n hn
    have hmod : n % 2 = 1 := by simpa [Nat.testBit_zero] using hn 0 (Nat.zero_lt_succ q)
    rcases ih fun i hi ↦ by rw [← Nat.testBit_add_one]; exact hn _ (Nat.succ_lt_succ hi) with
      ⟨t, ht⟩
    exact ⟨t, by
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      rw [hn_eq, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) by ring, ht, pow_succ']; ring⟩

private theorem exists_subseq_theorem_1_2 (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hn : ∀ s i : ℕ, i < m s → (n s).testBit i = true) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, k + 2 ≤ m (φ k)) ∧
      (∀ k, 2 ^ (Nat.log 2 (n (φ k)) + 1) ≤ n (φ (k + 1))) := by
  have hbase : ∃ s : ℕ, 2 ≤ m s := (hm.eventually (eventually_ge_atTop 2)).exists
  have hstep : ∀ (k s : ℕ), ∃ s' : ℕ,
      s < s' ∧ k + 3 ≤ m s' ∧ 2 ^ (Nat.log 2 (n s) + 1) ≤ n s' := fun k s ↦ by
    let p := Nat.log 2 (n s)
    let hev := (eventually_ge_atTop (s + 1)).and
      (hm.eventually (eventually_ge_atTop (max (k + 3) (p + 2))))
    obtain ⟨s', hs', hm'⟩ := hev.exists
    have hle_ns := Nat.le_of_dvd (Nat.succ_pos _)
      (two_pow_dvd_add_one_of_testBit fun i hi ↦ hn s' i hi)
    have hpow_le := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_trans (le_max_right _ _) hm')
    have hpow_double : 2 ^ (p + 1) + 2 ^ (p + 1) = 2 ^ (p + 2) := by rw [pow_succ']; ring
    have hpow_pos : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
    exact ⟨s', by omega, le_trans (le_max_left _ _) hm', by dsimp only [p] at *; omega⟩
  let seq : ℕ → ℕ := Nat.rec hbase.choose fun k sk ↦ (hstep k sk).choose
  refine ⟨seq, strictMono_nat_of_lt_succ fun k ↦ (hstep k (seq k)).choose_spec.1,
    fun k ↦ Nat.casesOn k hbase.choose_spec fun k ↦ (hstep k (seq k)).choose_spec.2.1,
    fun k ↦ (hstep k (seq k)).choose_spec.2.2⟩

/-- Theorem 10 (`theorem-1-2`): for any sequence `n : ℕ → ℕ` whose lowest `m s → ∞` binary
digits are all `1` and any sequence `B : ℕ → ℝ` of nonzero reals, there exists a double Walsh
series `c : WalshSeries 2` converging over cubes at every point of `DyadicVec 2` such that
`limsup_{s → ∞} ‖c (n s · 1)‖ / |B s| = +∞`. -/
theorem theorem_1_2 (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hn : ∀ s i : ℕ, i < m s → (n s).testBit i = true)
    (B : ℕ → ℝ) (hB : ∀ s : ℕ, B s ≠ 0) :
    ∃ c : WalshSeries 2,
      (∀ g : DyadicVec 2, ConvergesOverCubesAt c g) ∧
      (∀ M : ℝ, ∃ᶠ s in atTop, M < ‖c (fun _ ↦ n s)‖ / |B s|) ∧
      Filter.limsup (fun s ↦ ((‖c (fun _ ↦ n s)‖ / |B s| : ℝ) : EReal)) atTop = ⊤ := by
  classical
  obtain ⟨φ, hφ_mono, hm_ge, hn_step⟩ := exists_subseq_theorem_1_2 m n hm hn
  have hn_mono : StrictMono (fun k ↦ n (φ k)) := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (n (φ k))) (hn_step k)
  let p : ℕ → ℕ := fun k ↦ Nat.log 2 (n (φ k))
  let M : ℕ → ℕ := fun k ↦ (2 ^ p k + n (φ k) + 1) / 2
  let d : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * |B (φ k)|
  have hm_ge2 : ∀ k, 2 ≤ m (φ k) := fun k ↦ le_trans (by omega) (hm_ge k)
  have hn_ge3 : ∀ k, 3 ≤ n (φ k) := fun k ↦ by
    have hle := Nat.le_of_dvd (Nat.succ_pos _)
      (two_pow_dvd_add_one_of_testBit fun i hi ↦ hn (φ k) i hi)
    have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hm_ge2 k)
    omega
  have hp_pos : ∀ k, 1 ≤ p k := fun k ↦
    Nat.le_log_of_pow_le (by decide) (by have := hn_ge3 k; omega)
  have hn_odd : ∀ k, n (φ k) % 2 = 1 := fun k ↦ by
    simpa [Nat.testBit_zero] using hn (φ k) 0 (by have := hm_ge2 k; omega)
  have heven_pow : ∀ k, (2 ^ p k) % 2 = 0 := fun k ↦ by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hp_pos k))
    rw [hr, pow_succ']; omega
  have hM_mul : ∀ k, 2 * M k = 2 ^ p k + n (φ k) + 1 := fun k ↦ by
    have h1 := heven_pow k; have h2 := hn_odd k; dsimp only [M]; omega
  have hpow_lt_n : ∀ k, 2 ^ p k < n (φ k) := fun k ↦ by
    have hle : 2 ^ p k ≤ n (φ k) := Nat.pow_log_le_self 2 (by have := hn_ge3 k; omega)
    have hne : 2 ^ p k ≠ n (φ k) := fun h ↦ by have h1 := heven_pow k; have h2 := hn_odd k; omega
    omega
  have hM_gt : ∀ k, 2 ^ p k < M k := fun k ↦ by
    have h1 := hM_mul k; have h2 := hpow_lt_n k; omega
  have hM_le : ∀ k, M k ≤ n (φ k) := fun k ↦ by
    have h1 := hM_mul k; have h2 := hpow_lt_n k; omega
  have hn_lt_pow : ∀ k, n (φ k) < 2 ^ (p k + 1) := fun k ↦
    Nat.lt_pow_succ_log_self (by decide) (n (φ k))
  let c₀ : ℕ → ℕ → ℂ := fun k α ↦
    if 2 ^ p k ≤ α ∧ α < M k then (d k : ℂ)
    else if M k ≤ α ∧ α ≤ n (φ k) then -(d k : ℂ)
    else 0
  let c : WalshSeries 2 := fun v ↦
    if h : ∃ k : ℕ, v 1 = n (φ k) then c₀ (Classical.choose h) (v 0) else 0
  have hc_of_eq : ∀ (v : Fin 2 → ℕ) (k : ℕ), v 1 = n (φ k) → c v = c₀ k (v 0) := fun v k hv ↦ by
    dsimp only [c]
    split_ifs with h
    · rw [hn_mono.injective ((Classical.choose_spec h).symm.trans hv)]
    · exact absurd ⟨k, hv⟩ h
  have hc_of_ne : ∀ v : Fin 2 → ℕ, (∀ k : ℕ, v 1 ≠ n (φ k)) → c v = 0 := fun v hne ↦ by
    dsimp only [c]; split_ifs with h <;> [exact absurd h.choose_spec (hne _); rfl]
  have hc₀_1 : ∀ k α, 2 ^ p k ≤ α → α < M k → c₀ k α = (d k : ℂ) := fun k α ha hb ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h
  have hc₀_2 : ∀ k α, M k ≤ α → α ≤ n (φ k) → c₀ k α = -(d k : ℂ) := fun k α ha hb ↦ by
    dsimp only [c₀]
    rw [ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h (not_lt_of_ge ha),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h]
  have hc₀_0 :
      ∀ k α, ¬ (2 ^ p k ≤ α ∧ α < M k) → ¬ (M k ≤ α ∧ α ≤ n (φ k)) → c₀ k α = 0 :=
    fun k α ha hb ↦ by
      dsimp only [c₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  have hc_diag : ∀ k : ℕ, c (fun _ ↦ n (φ k)) = -(d k : ℂ) := fun k ↦ by
    rw [hc_of_eq (fun _ ↦ n (φ k)) k rfl]
    exact hc₀_2 k (n (φ k)) (hM_le k) le_rfl
  have hsum_formula : ∀ (N : ℕ) (g : DyadicVec 2),
      cubicPartialSum c N g =
        ∑ k ∈ (Finset.range N).filter (fun k ↦ n (φ k) < N),
          (d k : ℂ) * (CantorDyadicGroup.walsh (n (φ k)) (g 1) : ℂ) *
            (2 * dirichletKernel (M k) (g 0) - dirichletKernel (2 ^ p k) (g 0) -
              dirichletKernel (n (φ k) + 1) (g 0)) := fun N g ↦ by
    simp only [cubicPartialSum_def, partialSum_def]
    have hbij : (∑ v ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.range N), c v * walshVec v g) =
        ∑ β ∈ Finset.range N, ∑ α ∈ Finset.range N, c ![α, β] * walshVec ![α, β] g := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun q _ ↦ ![q.2, q.1])
        (fun q hq ↦ Fintype.mem_piFinset.mpr fun l ↦ by
          rw [Finset.mem_product] at hq; fin_cases l <;> [exact hq.2; exact hq.1])
        (fun _ _ _ _ h ↦ Prod.ext (congrFun h 1) (congrFun h 0))
        (fun v hv ↦ ⟨(v 1, v 0), Finset.mem_product.mpr
          ⟨(Fintype.mem_piFinset.mp hv) 1, (Fintype.mem_piFinset.mp hv) 0⟩,
          by ext l; fin_cases l <;> rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    let T := (Finset.range N).filter (fun k ↦ n (φ k) < N)
    have hIm_sub : T.image (fun k ↦ n (φ k)) ⊆ Finset.range N := fun _ hβ ↦ by
      obtain ⟨_, hk, rfl⟩ := Finset.mem_image.mp hβ
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    rw [← Finset.sum_sdiff hIm_sub]
    have hzero : (∑ β ∈ Finset.range N \ T.image (fun k ↦ n (φ k)),
        ∑ α ∈ Finset.range N, c ![α, β] * walshVec ![α, β] g) = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ Finset.sum_eq_zero fun α _ ↦ by
        rw [hc_of_ne _ fun k hk ↦ by
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk
          have hlt : n (φ k) < N := hk ▸ Finset.mem_range.mp (Finset.mem_sdiff.mp hβ).1
          exact (Finset.mem_sdiff.mp hβ).2 (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt
              (hn_mono.id_le k) hlt), hlt⟩, hk.symm⟩), zero_mul]
    rw [hzero, zero_add, Finset.sum_image fun _ _ _ _ h ↦ hn_mono.injective h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    let I1 := Finset.Ico (2 ^ p k) (M k)
    let I2 := Finset.Ico (M k) (n (φ k) + 1)
    have hk_lt : n (φ k) < N := (Finset.mem_filter.mp hk).2
    have hU_sub : I1 ∪ I2 ⊆ Finset.range N := Finset.union_subset
      (fun α hα ↦ Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_Ico.mp hα).2 (le_trans (hM_le k) hk_lt.le)))
      (fun α hα ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hα).2 hk_lt))
    rw [← Finset.sum_sdiff hU_sub]
    have hrest :
        (∑ α ∈ Finset.range N \ (I1 ∪ I2), c ![α, n (φ k)] * walshVec ![α, n (φ k)] g) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        have hnot : α ∉ I1 ∪ I2 := (Finset.mem_sdiff.mp hα).2
        rw [Finset.mem_union, not_or, Finset.mem_Ico, Finset.mem_Ico] at hnot
        rw [hc_of_eq ![α, n (φ k)] k rfl, show (![α, n (φ k)] : Fin 2 → ℕ) 0 = α from rfl,
          hc₀_0 k α hnot.1 (fun ⟨h1, h2⟩ ↦ hnot.2 ⟨h1, Nat.lt_succ_of_le h2⟩), zero_mul]
    have hdir : ∀ a b : ℕ, a ≤ b → ∀ val : ℂ, (∀ α ∈ Finset.Ico a b, c₀ k α = val) →
        (∑ α ∈ Finset.Ico a b, c ![α, n (φ k)] * walshVec ![α, n (φ k)] g) =
          val * (CantorDyadicGroup.walsh (n (φ k)) (g 1) : ℂ) *
            (dirichletKernel b (g 0) - dirichletKernel a (g 0)) := fun a b hab val hval ↦ by
      have hterm : ∀ α ∈ Finset.Ico a b, c ![α, n (φ k)] * walshVec ![α, n (φ k)] g =
          val * (CantorDyadicGroup.walsh (n (φ k)) (g 1) : ℂ) *
            (CantorDyadicGroup.walsh α (g 0) : ℂ) := fun α hα ↦ by
        rw [hc_of_eq ![α, n (φ k)] k rfl, show (![α, n (φ k)] : Fin 2 → ℕ) 0 = α from rfl,
          hval α hα, walshVec_def, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hIco : Finset.range b \ Finset.range a = Finset.Ico a b := by
        ext α; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
      have hsplit := Finset.sum_sdiff (Finset.range_mono hab)
        (f := fun α ↦ (CantorDyadicGroup.walsh α (g 0) : ℂ))
      rw [hIco, ← dirichletKernel_eq_sum a, ← dirichletKernel_eq_sum b] at hsplit
      rw [eq_sub_of_add_eq hsplit]
    rw [hrest, zero_add, Finset.sum_union (Finset.disjoint_left.mpr fun α h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1 h2; omega),
      hdir _ _ (hM_gt k).le _ (fun α hα ↦ hc₀_1 k α (Finset.mem_Ico.mp hα).1
        (Finset.mem_Ico.mp hα).2),
      hdir _ _ (Nat.le_succ_of_le (hM_le k)) _ (fun α hα ↦ hc₀_2 k α
        (Finset.mem_Ico.mp hα).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hα).2))]
    ring
  have hfreq : ∀ R : ℝ, ∃ᶠ s in atTop, R < ‖c (fun _ ↦ n s)‖ / |B s| := fun R ↦ by
    rw [frequently_atTop]
    intro S
    obtain ⟨k, hk⟩ := exists_nat_gt (max (S : ℝ) R)
    have hkS : S ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk).le
    refine ⟨φ k, le_trans hkS (hφ_mono.id_le k), ?_⟩
    have hd_nn : 0 ≤ d k := mul_nonneg (by positivity) (abs_nonneg _)
    have hnorm_d : ‖c (fun _ ↦ n (φ k))‖ = ((k : ℝ) + 1) * |B (φ k)| := by
      rw [hc_diag k, norm_neg, Complex.norm_of_nonneg hd_nn]
    rw [hnorm_d, mul_div_cancel_right₀ _ (abs_pos.mpr (hB (φ k))).ne']
    exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hk) (by linarith)
  refine ⟨c, ?_, hfreq, ?_⟩
  · intro g
    rw [convergesOverCubesAt_iff]
    by_cases hg0 : g 0 = 0
    · refine ⟨0, convergesOverCubesTo_iff.mpr ?_⟩
      have hzero : ∀ N : ℕ, cubicPartialSum c N g = 0 := fun N ↦ by
        rw [hsum_formula N g]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hmem : g 0 ∈ CantorDyadicGroup.dyadicSubgroup (p k + 1) := by
          rw [hg0]; exact AddSubgroup.zero_mem _
        have hD1 := dirichletKernel_eq_self_of_mem_dyadicSubgroup
          (le_trans (hM_le k) (hn_lt_pow k).le) hmem
        have hD2 := dirichletKernel_eq_self_of_mem_dyadicSubgroup
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hmem
        have hD3 := dirichletKernel_eq_self_of_mem_dyadicSubgroup (hn_lt_pow k) hmem
        have hcast : 2 * (M k : ℂ) = ((2 ^ p k : ℕ) : ℂ) + ((n (φ k) + 1 : ℕ) : ℂ) := by
          exact_mod_cast (show 2 * M k = 2 ^ p k + (n (φ k) + 1) by have := hM_mul k; omega)
        rw [hD1, hD2, hD3, hcast]; ring
      simp_rw [hzero]; exact tendsto_const_nhds
    · let q := CantorDyadicGroup.firstNonzero (g 0) + 1
      have hgn : g 0 ∉ CantorDyadicGroup.dyadicSubgroup q := fun hmem ↦
        (by decide : (1 : ZMod 2) ≠ 0) ((CantorDyadicGroup.apply_firstNonzero_eq_one hg0).symm.trans
          (CantorDyadicGroup.mem_dyadicSubgroup_iff.mp hmem _ (Nat.lt_succ_self _)))
      have hterm0 : ∀ k ≥ q,
          2 * dirichletKernel (M k) (g 0) - dirichletKernel (2 ^ p k) (g 0) -
            dirichletKernel (n (φ k) + 1) (g 0) = 0 := fun k hk ↦ by
        have hmk : q + 2 ≤ m (φ k) := le_trans (by omega) (hm_ge k)
        have hdvd_n : 2 ^ (q + 1) ∣ n (φ k) + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega))
          (two_pow_dvd_add_one_of_testBit fun i hi ↦ hn (φ k) i hi)
        have hle_pow := le_trans (Nat.le_of_dvd (Nat.succ_pos _)
          (two_pow_dvd_add_one_of_testBit fun i hi ↦ hn (φ k) i hi)) (hn_lt_pow k)
        have hmp : m (φ k) ≤ p k + 1 := (Nat.pow_le_pow_iff_right (by decide)).mp hle_pow
        have hdvd_p : 2 ^ (q + 1) ∣ 2 ^ p k := Nat.pow_dvd_pow 2 (by omega)
        have hdvd_2M : 2 ^ (q + 1) ∣ 2 * M k := by
          rw [hM_mul k, add_assoc (2 ^ p k)]; exact dvd_add hdvd_p hdvd_n
        have hdvd_M : 2 ^ q ∣ M k := by
          rcases hdvd_2M with ⟨t, ht⟩
          exact ⟨t, mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) (by rw [ht, pow_succ']; ring)⟩
        rw [dirichletKernel_eq_zero_of_notMem_dyadicSubgroup hdvd_M hgn,
          dirichletKernel_eq_zero_of_notMem_dyadicSubgroup
            (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ q)) hdvd_p) hgn,
          dirichletKernel_eq_zero_of_notMem_dyadicSubgroup
            (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ q)) hdvd_n) hgn]
        norm_num
      refine ⟨∑ k ∈ Finset.range q, (d k : ℂ) * (CantorDyadicGroup.walsh (n (φ k)) (g 1) : ℂ) *
        (2 * dirichletKernel (M k) (g 0) - dirichletKernel (2 ^ p k) (g 0) -
          dirichletKernel (n (φ k) + 1) (g 0)), convergesOverCubesTo_iff.mpr ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n (φ q) + 1)] with N hN
      symm
      rw [hsum_formula N g]
      have hsub_range : Finset.range q ⊆ (Finset.range N).filter (fun k ↦ n (φ k) < N) :=
        fun k hk ↦ by
          have hnk : n (φ k) < N :=
            lt_of_le_of_lt (hn_mono.monotone (Finset.mem_range.mp hk).le) (by omega)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_of_le_of_lt (hn_mono.id_le k) hnk), hnk⟩
      rw [← Finset.sum_sdiff hsub_range]
      have hsdiff0 :
          (∑ k ∈ (Finset.range N).filter (fun k ↦ n (φ k) < N) \ Finset.range q,
            (d k : ℂ) * (CantorDyadicGroup.walsh (n (φ k)) (g 1) : ℂ) *
              (2 * dirichletKernel (M k) (g 0) - dirichletKernel (2 ^ p k) (g 0) -
                dirichletKernel (n (φ k) + 1) (g 0))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hterm0 k (by simpa using (Finset.mem_sdiff.mp hk).2), mul_zero]
      rw [hsdiff0, zero_add]
  · by_contra hlt_top
    have hex_R : ∀ x : EReal, x ≠ ⊤ → ∃ R : ℝ, x < (R : EReal) := fun x hx ↦ by
      induction x using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one r)⟩
      | top => exact absurd rfl hx
    obtain ⟨R, hR⟩ := hex_R _ hlt_top
    exact not_lt_of_ge (Filter.le_limsup_of_frequently_le
      ((hfreq R).mono fun s hs ↦ by exact_mod_cast hs.le)) hR

end Papers.arxiv_2603_00747
