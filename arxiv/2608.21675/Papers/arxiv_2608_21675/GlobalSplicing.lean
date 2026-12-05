module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Dense ascending waves: A
   resolution of the Alon-Spencer conjecture", arXiv:2608.21675,
   https://arxiv.org/abs/2608.21675. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21675.AlonSpencerUpper
public import Papers.arxiv_2608_21675.ScaleSelection

/-!
# Multiscale Wave Splicing and Resolution of the Alon–Spencer Conjecture

This module formalizes the multiscale wave-splicing argument of Section 4
and the main theorems of Section 1 of Yaping Mao's paper *Dense
ascending waves: A resolution of the Alon–Spencer conjecture* (`arXiv:2608.21675`): geometric scale
separation and inductive local-wave splicing (Proposition 4.3, ), the main
lower bound $g(n) \ge c (\log n)^2$ (Theorem 1.2, ), and the asymptotic
resolution $g(n) = \Theta((\log n)^2)$ of the Alon–Spencer conjecture (Corollary 4.4,
, and Conjecture 1.1, ).

## Main declarations

* `Papers.arxiv_2608_21675.multiscale_wave_splicing`: Proposition 4.3.
* `Papers.arxiv_2608_21675.dense_ascending_wave_lower_bound`: Theorem 1.2.
* `Papers.arxiv_2608_21675.denseWaveNumber_isTheta`: Corollary 4.4.
* `Papers.arxiv_2608_21675.alon_spencer_conjecture_true`: resolution of Conjecture 1.1.

## Source correspondence

* Section 1: Conjecture 1.1 and Theorem 1.2.
* Section 4: Proposition 4.3 and Corollary 4.4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21675

/-! ### Proposition 4.3: Geometric scale separation and multiscale wave splicing -/

private lemma sum_zpow_ratio_lt (k : ℕ) :
    ∑ a ∈ Finset.range k, (scaleRatio : ℝ) ^ (-((k - a : ℕ) : ℤ)) ≤ 1 / 127 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, scaleRatio] at ih ⊢
    have hlast : ((128 : ℕ) : ℝ) ^ (-(1 : ℤ)) = 1 / 128 := by norm_num
    rw [hlast]
    have h_shift : ∀ a ∈ Finset.range k,
        ((128 : ℕ) : ℝ) ^ (-((k + 1 - a : ℕ) : ℤ)) =
          (1 / 128 : ℝ) * ((128 : ℕ) : ℝ) ^ (-((k - a : ℕ) : ℤ)) := by
      intro a ha
      have ha' := Finset.mem_range.mp ha
      have hexp : -((k + 1 - a : ℕ) : ℤ) = (-1 : ℤ) + (-((k - a : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_add₀ (by norm_num)]
      norm_num
    rw [Finset.sum_congr rfl h_shift, ← Finset.mul_sum]
    linarith

/-- **Proposition 4.3**: if $x^* \in A$ is admissible at every scale
$i \in I \subseteq [N]$ and $L \ge 1$, then $A$ contains an ascending wave of length at least
$\frac{|I| L}{q}$. -/
theorem multiscale_wave_splicing {A : Finset ℤ} (hA : A.Nonempty) {n : ℕ}
    (hL : 1 ≤ stepParam n) {xStar : ℤ} (hxStar : xStar ∈ A)
    {I : Finset ℕ} (hI_pos : ∀ i ∈ I, 1 ≤ i)
    (hI_adm : ∀ i ∈ I, IsAdmissibleAtScale A hA n i xStar) :
    ∃ xs : List ℤ,
      (∀ x ∈ xs, x ∈ A) ∧
      IsAscendingWave xs ∧
      ((I.card * stepParam n : ℝ) / (scaleStep : ℝ)) ≤ (xs.length : ℝ) := by
  classical
  let L := stepParam n
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL1_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h_res_exists : ∃ r₀ ∈ Finset.range scaleStep,
      I.card ≤ scaleStep * (I.filter fun i ↦ i % scaleStep = r₀).card := by
    by_contra hall
    push Not at hall
    have hcover :
        I ⊆ (Finset.range scaleStep).biUnion fun r ↦ I.filter fun i ↦ i % scaleStep = r := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨i % scaleStep,
        Finset.mem_range.mpr (Nat.mod_lt i (by simp [scaleStep])),
        Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    by_cases hI_empty : I = ∅
    · subst hI_empty
      have h0 := hall 0 (Finset.mem_range.mpr (by simp [scaleStep]))
      simp at h0
    · have hrange_ne : (Finset.range scaleStep).Nonempty :=
        ⟨0, Finset.mem_range.mpr (by simp [scaleStep])⟩
      have hsum_lt :
          ∑ r ∈ Finset.range scaleStep,
            scaleStep * (I.filter fun i ↦ i % scaleStep = r).card <
          ∑ _r ∈ Finset.range scaleStep, I.card :=
        Finset.sum_lt_sum_of_nonempty hrange_ne fun r hr ↦ hall r hr
      have hcard_le : I.card ≤
          ∑ r ∈ Finset.range scaleStep, (I.filter fun i ↦ i % scaleStep = r).card :=
        le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
      rw [← Finset.mul_sum] at hsum_lt
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
      have hmul : scaleStep * I.card ≤
          scaleStep * ∑ r ∈ Finset.range scaleStep, (I.filter fun i ↦ i % scaleStep = r).card :=
        Nat.mul_le_mul_left scaleStep hcard_le
      omega
  rcases h_res_exists with ⟨r₀, _, hI'_card⟩
  let I' := I.filter fun i ↦ i % scaleStep = r₀
  let seq : List ℕ := I'.sort (· ≤ ·)
  have hseq_len : seq.length = I'.card := Finset.length_sort _
  have hseq_le : seq.Pairwise (· ≤ ·) := Finset.pairwise_sort I' (· ≤ ·)
  have hseq_nodup : seq.Nodup := Finset.sort_nodup I' (· ≤ ·)
  have hseq_lt : ∀ a b : ℕ, (ha : a < seq.length) → (hb : b < seq.length) → a < b →
      seq[a] < seq[b] := by
    intro a b ha hb hab
    have hle := (List.pairwise_iff_getElem.mp hseq_le) a b ha hb hab
    have hne : seq[a] ≠ seq[b] := hseq_nodup.getElem_inj_iff.ne.mpr (by omega)
    omega
  have hseq_mem : ∀ k : ℕ, (hk : k < seq.length) → seq[k] ∈ I' := by
    intro k hk
    exact (Finset.mem_sort _).mp (List.getElem_mem hk)
  have hseq_gap : ∀ a b : ℕ, (ha : a < seq.length) → (hb : b < seq.length) → a < b →
      seq[a] + scaleStep * (b - a) ≤ seq[b] := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.add_sub_cancel_left, mul_one]
      have hlt : seq[a] < seq[a + 1] := hseq_lt a (a + 1) (by omega) hb (by omega)
      have hmod1 : seq[a] % scaleStep = r₀ := (Finset.mem_filter.mp (hseq_mem a ha)).2
      have hmod2 : seq[a + 1] % scaleStep = r₀ := (Finset.mem_filter.mp (hseq_mem (a + 1) hb)).2
      dsimp only [scaleStep] at hmod1 hmod2 ⊢
      omega
    | succ d ih =>
      have hmid : a + 1 + d < seq.length := by omega
      have h1 := ih hmid (by omega)
      have hlt : seq[a + 1 + d] < seq[a + 1 + d + 1] :=
        hseq_lt (a + 1 + d) (a + 1 + d + 1) (by omega) hb (by omega)
      have hmod1 : seq[a + 1 + d] % scaleStep = r₀ :=
        (Finset.mem_filter.mp (hseq_mem (a + 1 + d) hmid)).2
      have hmod2 : seq[a + 1 + d + 1] % scaleStep = r₀ :=
        (Finset.mem_filter.mp (hseq_mem (a + 1 + d + 1) hb)).2
      have hstep : seq[a + 1 + d] + scaleStep ≤ seq[a + 1 + d + 1] := by
        dsimp only [scaleStep] at hmod1 hmod2 ⊢
        omega
      dsimp only [Nat.succ_eq_add_one] at h1 ⊢
      have hidx : a + 1 + (d + 1) = a + 1 + d + 1 := by omega
      simp only [hidx]
      have hmul_eq : scaleStep * (a + 1 + d + 1 - a) =
          scaleStep * (a + 1 + d - a) + scaleStep := by
        have : a + 1 + d + 1 - a = (a + 1 + d - a) + 1 := by omega
        rw [this, mul_add, mul_one]
      dsimp only [scaleStep] at h1 hmul_eq hstep ⊢
      omega
  have h_ind : ∀ k : ℕ, (hk : k ≤ seq.length) →
      ∃ xs : List ℤ,
        (∀ x ∈ xs, x ∈ A) ∧
        IsAscendingWave xs ∧
        xs.length = 1 + k * (L + 1) ∧
        xs[0]! = xStar ∧
        (xStar : ℝ) ≤ (xs[xs.length - 1]! : ℝ) ∧
        (xs[xs.length - 1]! : ℝ) - (xStar : ℝ) ≤
          16 * (L : ℝ) * ∑ a ∈ Finset.range k, workingScale (seq[a]!) ∧
        (∀ hk1 : 1 ≤ k,
          (xs[xs.length - 1]! : ℝ) - (xs[xs.length - 2]! : ℝ) ≤
            14 * workingScale (seq[k - 1]!)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[xStar], by simp [hxStar], isAscendingWave_singleton xStar, by simp, by simp,
        le_rfl, by simp, fun hk1 ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨xs, hxs_A, hxs_wave, hxs_len, hxs_start, hxs_ge, hxs_disp, hxs_last⟩ :=
        ih (by omega)
      have hk_lt : k < seq.length := by omega
      set i_k := seq[k]
      have hi_k_mem : i_k ∈ I := (Finset.mem_filter.mp (hseq_mem k hk_lt)).1
      have hi_k_ge1 : 1 ≤ i_k := hI_pos i_k hi_k_mem
      have hadm := hI_adm i_k hi_k_mem
      set D := workingScale i_k
      have hD_ge2 : 2 ≤ D := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ i_k := pow_le_pow_right₀ (by norm_num) hi_k_ge1
      have hD_pos : 0 < D := by linarith
      set y_k := xs[xs.length - 1]!
      have hy_k_eq : y_k = xs[xs.length - 1]'(by omega) :=
        getElem!_pos xs (xs.length - 1) (by omega)
      have hy_k_A : y_k ∈ A := by
        rw [hy_k_eq]
        exact hxs_A _ (List.getElem_mem _)
      have h_sum_prev_scales :
          ∑ a ∈ Finset.range k, workingScale (seq[a]!) ≤ (1 / 127 : ℝ) * D := by
        calc
          ∑ a ∈ Finset.range k, workingScale (seq[a]!) ≤
              ∑ a ∈ Finset.range k, (scaleRatio : ℝ) ^ (-((k - a : ℕ) : ℤ)) * D := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha' := Finset.mem_range.mp ha
            rw [getElem!_pos seq a (by omega)]
            have hgap := hseq_gap a k (by omega) hk_lt ha'
            have hpow1 : workingScale seq[a] ≤ (2 : ℝ) ^ (i_k - scaleStep * (k - a)) := by
              rw [workingScale_def]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have hpow2 : (2 : ℝ) ^ (i_k - scaleStep * (k - a)) =
                (scaleRatio : ℝ) ^ (-((k - a : ℕ) : ℤ)) * D := by
              have h_sub : (i_k : ℤ) - (scaleStep : ℤ) * ((k - a : ℕ) : ℤ) =
                  ((i_k - scaleStep * (k - a) : ℕ) : ℤ) := by
                rw [scaleStep_def] at hgap ⊢
                omega
              have h_2z : (2 : ℝ) ^ ((i_k - scaleStep * (k - a) : ℕ) : ℤ) =
                  (2 : ℝ) ^ (i_k - scaleStep * (k - a)) := zpow_natCast _ _
              have hratio : (scaleRatio : ℝ) = (2 : ℝ) ^ (scaleStep : ℤ) := by
                simp [scaleRatio_def, scaleStep_def]; norm_num
              simp only [D, workingScale_def]
              rw [← h_2z, hratio, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
              congr 1
              rw [scaleStep_def] at hgap ⊢
              omega
            linarith
          _ = (∑ a ∈ Finset.range k, (scaleRatio : ℝ) ^ (-((k - a : ℕ) : ℤ))) * D := by
            rw [← Finset.sum_mul]
          _ ≤ (1 / 127 : ℝ) * D :=
            mul_le_mul_of_nonneg_right (sum_zpow_ratio_lt k) (le_of_lt hD_pos)
      have hy_disp_bound : (y_k : ℝ) - (xStar : ℝ) ≤ mainWindowLen n i_k / 2 := by
        calc
          (y_k : ℝ) - (xStar : ℝ) ≤
              16 * (L : ℝ) * ∑ a ∈ Finset.range k, workingScale (seq[a]!) := hxs_disp
          _ ≤ 16 * (L : ℝ) * ((1 / 127 : ℝ) * D) := by gcongr
          _ ≤ 100 * D * (L : ℝ) := by nlinarith
          _ = mainWindowLen n i_k / 2 := by
            simp only [mainWindowLen_def, windowConst_def]
            ring
      have hJ_sub_buf : localWindow y_k D L ⊆
          Set.Icc (xStar : ℝ) ((xStar : ℝ) + bufferedWindowLen n i_k) := by
        intro z hz
        simp only [localWindow_def, localWindowConst_def, Set.mem_Icc] at hz ⊢
        simp only [bufferedWindowLen_def, mainWindowLen_def, windowConst_def] at hy_disp_bound ⊢
        constructor <;> nlinarith
      have hJ_dom : localWindow y_k D L ⊆ Set.Iic (A.max' hA : ℝ) := by
        intro z hz
        have hz' := hJ_sub_buf hz
        exact le_trans hz'.2 hadm.2.1
      have hJ_short : ∀ a ∈ gapLefts A, (gapInterval A a ∩ localWindow y_k D L).Nonempty →
          gapLengthReal A a < D :=
        fun a ha hne ↦ hadm.2.2.1 a ha (hne.mono (Set.inter_subset_inter_right _ hJ_sub_buf))
      have hJ_energy : shortGapEnergy A D (localWindow y_k D L) ≤ energyEps * D :=
        le_trans (shortGapEnergy_mono A (le_of_lt hD_pos) hJ_sub_buf) hadm.2.2.2
      obtain ⟨seg, hseg_A, hseg0, hseg_wave, hbridge_lo, hbridge_hi, hseg_steps⟩ :=
        exists_local_ascending_wave hA hy_k_A hD_ge2 hL hJ_dom hJ_short hJ_energy
      let segList : List ℤ := List.ofFn seg
      have hsegList_len : segList.length = L + 2 := List.length_ofFn
      have hsegList_A : ∀ x ∈ segList, x ∈ A := by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
        exact hseg_A j
      let xs' := spliceWaves xs segList
      have hxs'_len : xs'.length = 1 + (k + 1) * (L + 1) := by
        have h1 : 1 + k * (L + 1) + (L + 2) = (1 + (k + 1) * (L + 1)) + 1 := by ring
        rw [spliceWaves_length (by dsimp only [L] at hsegList_len; omega),
          hxs_len, hsegList_len, h1, Nat.add_sub_cancel]
      have hxs'_ge2 : 2 ≤ xs'.length := by
        have hmul : (k + 1) * (L + 1) = k * (L + 1) + (L + 1) := by ring
        rw [hxs'_len, hmul]
        omega
      have hxs'_A : ∀ x ∈ xs', x ∈ A := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hxs_A x hx1
        · exact hsegList_A x (List.mem_of_mem_tail hx2)
      have hxs'_wave : IsAscendingWave xs' := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hxs_eq : xs = [xStar] := by
            rcases xs with _ | ⟨a, _ | _⟩ <;> simp at hxs_len hxs_start
            simp [hxs_start]
          have hxStar_seg : xStar = seg 0 := by
            have : y_k = xStar := by simp [y_k, hxs_eq]
            linarith [hseg0]
          have hcons : seg 0 :: segList.tail = segList := by
            have hne : segList ≠ [] := by
              intro h; rw [h, List.length_nil] at hsegList_len; omega
            have h0 : segList.head hne = seg 0 := by simp [segList]
            rw [← h0]
            exact List.cons_head_tail hne
          rw [← hxStar_seg] at hcons
          have h_eq : xs' = segList := by
            simp only [xs', hxs_eq, spliceWaves_def, List.singleton_append]
            exact hcons
          rw [h_eq]
          exact hseg_wave
        · have hxs_len2 : 2 ≤ xs.length := by
            have : 1 ≤ k * (L + 1) := Nat.mul_pos hk_pos (by omega)
            omega
          refine hxs_wave.splice hseg_wave hxs_len2
            (by dsimp only [L] at hsegList_len; omega) ?_ ?_
          · have h0 : segList[0]'(by omega) = seg 0 := by simp [segList]
            rw [h0, hseg0, ← hy_k_eq]
          · have h0 : segList[0]'(by omega) = seg 0 := by simp [segList]
            have h1 : segList[1]'(by omega) = seg 1 := by simp [segList]
            rw [h0, h1, hseg0]
            have hprev_last := hxs_last hk_pos
            rw [getElem!_pos xs (xs.length - 2) (by omega)] at hprev_last
            have h_gap_prev : workingScale (seq[k - 1]!) ≤ (1 / 128 : ℝ) * D := by
              rw [getElem!_pos seq (k - 1) (by omega)]
              have hgap := hseq_gap (k - 1) k (by omega) hk_lt (by omega)
              have hpow1 : workingScale seq[k - 1] ≤ (2 : ℝ) ^ (i_k - scaleStep) := by
                rw [workingScale_def]
                refine pow_le_pow_right₀ (by norm_num) ?_
                rw [scaleStep_def] at hgap ⊢
                omega
              have hpow2 : (2 : ℝ) ^ (i_k - scaleStep) = (1 / 128 : ℝ) * D := by
                have h_sub : (i_k : ℤ) - (scaleStep : ℤ) = ((i_k - scaleStep : ℕ) : ℤ) := by
                  rw [scaleStep_def] at hgap ⊢
                  omega
                have h_2z : (2 : ℝ) ^ ((i_k - scaleStep : ℕ) : ℤ) =
                    (2 : ℝ) ^ (i_k - scaleStep) := zpow_natCast _ _
                rw [← h_2z, ← h_sub, zpow_sub₀ (by norm_num), zpow_natCast]
                simp only [scaleStep_def, D, workingScale_def]
                norm_num
                ring
              linarith
            have hcmp_r : (y_k : ℝ) - (xs[xs.length - 2]'(by omega) : ℝ) ≤
                (seg 1 : ℝ) - (y_k : ℝ) := by
              linarith
            rw [← hy_k_eq]
            exact_mod_cast hcmp_r
      have hxs'_start : xs'[0]! = xStar := by
        rw [getElem!_pos xs' 0 (by omega), spliceWaves_getElem_left (by omega),
          ← getElem!_pos xs 0 (by omega)]
        exact hxs_start
      have h_end_eq : xs'[xs'.length - 1]! = seg (Fin.last (L + 1)) := by
        have h1 : 1 + (k + 1) * (L + 1) = (1 + k * (L + 1)) + (L + 1) := by ring
        have hlen1 : xs'.length - 1 = xs.length + (L + 1) - 1 := by
          rw [hxs'_len, hxs_len, h1]
        have hlen2 : xs.length + (L + 1) - 1 < (spliceWaves xs segList).length := by
          rw [spliceWaves_length (by dsimp only [L] at hsegList_len; omega), hsegList_len]
          omega
        rw [getElem!_pos xs' (xs'.length - 1) (by omega)]
        have h_rw : xs'[xs'.length - 1]'(by omega) =
            (spliceWaves xs segList)[xs.length + (L + 1) - 1]'hlen2 := by
          congr 1
        rw [h_rw, spliceWaves_getElem_right (by dsimp only [L] at hsegList_len; omega) (by omega)]
        simp only [segList, List.getElem_ofFn]
        congr 1
      have h_seg_disp : (seg (Fin.last (L + 1)) : ℝ) - (y_k : ℝ) ≤ 16 * (L : ℝ) * D := by
        have htel : ∀ m : ℕ, (hm : m ≤ L) →
            (seg ⟨m + 1, by omega⟩ : ℝ) - (seg 1 : ℝ) ≤ (m : ℝ) * (14 * D) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hstep : (seg ⟨m + 1 + 1, by omega⟩ : ℝ) - (seg ⟨m + 1, by omega⟩ : ℝ) ≤ 14 * D :=
              (hseg_steps ⟨m, by omega⟩).2
            have ihm' := ihm (by omega)
            push_cast
            linarith
        have hL_tel := htel L le_rfl
        have hlast_eq : (⟨L + 1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := rfl
        rw [hlast_eq] at hL_tel
        nlinarith [hbridge_hi]
      have hxs'_ge : (xStar : ℝ) ≤ (xs'[xs'.length - 1]! : ℝ) := by
        rw [h_end_eq]
        have h01 : (0 : ℝ) < (seg 1 : ℝ) - (y_k : ℝ) := by linarith
        have htel_nonneg : ∀ m : ℕ, (hm : m ≤ L) →
            (seg 1 : ℝ) ≤ (seg ⟨m + 1, by omega⟩ : ℝ) := by
          intro m
          induction m with
          | zero => intro _; exact le_rfl
          | succ m ihm =>
            intro hm
            have hstep : 9 * D ≤
                (seg ⟨m + 1 + 1, by omega⟩ : ℝ) - (seg ⟨m + 1, by omega⟩ : ℝ) :=
              (hseg_steps ⟨m, by omega⟩).1
            have ihm' := ihm (by omega)
            linarith
        have hL_ge_seg1 := htel_nonneg L le_rfl
        have hlast_eq : (⟨L + 1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := rfl
        rw [hlast_eq] at hL_ge_seg1
        linarith
      have hxs'_disp : (xs'[xs'.length - 1]! : ℝ) - (xStar : ℝ) ≤
          16 * (L : ℝ) * ∑ a ∈ Finset.range (k + 1), workingScale (seq[a]!) := by
        rw [h_end_eq, Finset.sum_range_succ, mul_add, getElem!_pos seq k hk_lt]
        have hD_eq : workingScale seq[k] = D := rfl
        rw [hD_eq]
        linarith [hxs_disp, h_seg_disp]
      have hxs'_last : ∀ _ : 1 ≤ k + 1,
          (xs'[xs'.length - 1]! : ℝ) - (xs'[xs'.length - 2]! : ℝ) ≤
            14 * workingScale (seq[k + 1 - 1]!) := by
        intro _
        have h1 : 1 + (k + 1) * (L + 1) = ((1 + k * (L + 1)) + L - 1) + 2 := by
          have hmul : (k + 1) * (L + 1) = k * (L + 1) + (L + 1) := by ring
          rw [hmul]
          omega
        have hlen1 : xs'.length - 2 = xs.length + L - 1 := by
          rw [hxs'_len, hxs_len, h1, Nat.add_sub_cancel]
        have hlen2 : xs.length + L - 1 < (spliceWaves xs segList).length := by
          rw [spliceWaves_length (by dsimp only [L] at hsegList_len; omega), hsegList_len]
          omega
        rw [h_end_eq, Nat.add_sub_cancel, getElem!_pos seq k hk_lt,
          getElem!_pos xs' (xs'.length - 2) (by omega)]
        have h_rw : xs'[xs'.length - 2]'(by omega) =
            (spliceWaves xs segList)[xs.length + L - 1]'hlen2 := by congr 1
        rw [h_rw, spliceWaves_getElem_right (by dsimp only [L] at hsegList_len; omega) (by omega)]
        have hseg_L : segList[L]'(by omega) = seg (⟨L - 1, by omega⟩ : Fin L).succ.castSucc := by
          simp only [segList, List.getElem_ofFn]
          congr 1
          ext
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        have hseg_last : seg (Fin.last (L + 1)) =
            seg (⟨L - 1, by omega⟩ : Fin L).succ.succ := by
          congr 1
          ext
          simp only [Fin.val_last, Fin.val_succ]
          omega
        rw [hseg_L, hseg_last]
        exact (hseg_steps ⟨L - 1, by omega⟩).2
      exact ⟨xs', hxs'_A, hxs'_wave, hxs'_len, hxs'_start, hxs'_ge, hxs'_disp, hxs'_last⟩
  obtain ⟨xs, hxs_A, hxs_wave, hxs_len, _, _, _, _⟩ := h_ind seq.length le_rfl
  refine ⟨xs, hxs_A, hxs_wave, ?_⟩
  have hq_pos : (0 : ℝ) < (scaleStep : ℝ) := by simp [scaleStep_def]
  rw [div_le_iff₀ hq_pos, hxs_len, hseq_len]
  have hI_r : (I.card : ℝ) ≤ (scaleStep : ℝ) * (I'.card : ℝ) := by exact_mod_cast hI'_card
  have h1 : (I.card : ℝ) * (L : ℝ) ≤ (scaleStep : ℝ) * ((I'.card : ℝ) * (L : ℝ)) := by
    calc
      (I.card : ℝ) * (L : ℝ) ≤ ((scaleStep : ℝ) * (I'.card : ℝ)) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right hI_r (le_of_lt hL_pos)
      _ = (scaleStep : ℝ) * ((I'.card : ℝ) * (L : ℝ)) := by ring
  push_cast
  nlinarith

/-! ### Theorem 1.2, Corollary 4.4, and Resolution of Conjecture 1.1 -/

/-- **Theorem 1.2**: there is an absolute constant $c > 0$ such that for
every $n \in \mathbb{N}$, every set $A \subseteq [n]$ with $|A| \ge n / 2$ contains an ascending
wave of length at least $c (\log n)^2$. -/
theorem dense_ascending_wave_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ A : Finset ℤ, HasHalfDensity n A →
      ∃ xs : List ℤ,
        (∀ x ∈ xs, x ∈ A) ∧
        IsAscendingWave xs ∧
        c * (Real.log (n : ℝ)) ^ 2 ≤ (xs.length : ℝ) := by
  have h_large : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ A : Finset ℤ, HasHalfDensity n A →
        ∃ xs : List ℤ,
          (∀ x ∈ xs, x ∈ A) ∧
          IsAscendingWave xs ∧
          (logStepConst / (64 * (scaleStep : ℝ))) * (Real.log (n : ℝ)) ^ 2 ≤ (xs.length : ℝ) := by
    have h_log_tendsto : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h_ev_log : ∀ᶠ n : ℕ in Filter.atTop, 2 / logStepConst ≤ Real.log (n : ℝ) :=
      h_log_tendsto.eventually (Filter.eventually_ge_atTop (2 / logStepConst))
    filter_upwards [global_parameter_bounds, exists_common_admissible_point,
      Filter.eventually_ge_atTop 2, h_ev_log] with n hparams hcommon hn2 hlog_big A hdense
    have hA_ne : A.Nonempty := by
      rw [← Finset.card_pos]
      have h2 := (hasHalfDensity_iff_two_mul.mp hdense).2
      omega
    obtain ⟨xStar, hxStar, I, hI_sub, hI_adm, _, hI_log⟩ := hcommon hA_ne hdense
    have hI_pos : ∀ i ∈ I, 1 ≤ i := fun i hi ↦ (Finset.mem_Icc.mp (hI_sub hi)).1
    obtain ⟨xs, hxs_A, hxs_wave, hxs_len⟩ :=
      multiscale_wave_splicing hA_ne hparams.1 hxStar hI_pos hI_adm
    have hL_ge : (logStepConst / 2) * Real.log (n : ℝ) ≤ (stepParam n : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (logStepConst * Real.log (n : ℝ))
      have h1 : 2 ≤ logStepConst * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_big (le_of_lt logStepConst_pos)
        have h_eq : logStepConst * (2 / logStepConst) = 2 := by
          have := logStepConst_pos.ne'
          field_simp
        linarith
      have hcast : (stepParam n : ℝ) =
          (Nat.floor (logStepConst * Real.log (n : ℝ)) : ℝ) := rfl
      linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    refine ⟨xs, hxs_A, hxs_wave, ?_⟩
    have hq_pos : (0 : ℝ) < (scaleStep : ℝ) := by simp [scaleStep_def]
    calc
      (logStepConst / (64 * (scaleStep : ℝ))) * (Real.log (n : ℝ)) ^ 2 =
          (((1 / 32 : ℝ) * Real.log (n : ℝ)) * ((logStepConst / 2) * Real.log (n : ℝ))) /
            (scaleStep : ℝ) := by ring
      _ ≤ ((I.card : ℝ) * (stepParam n : ℝ)) / (scaleStep : ℝ) := by
        gcongr
        exact mul_nonneg (div_nonneg (le_of_lt logStepConst_pos) (by norm_num)) (le_of_lt hlog_pos)
      _ ≤ (xs.length : ℝ) := hxs_len
  rw [Filter.eventually_atTop] at h_large
  rcases h_large with ⟨n₀, hn₀⟩
  let N₀ := max n₀ 2
  let c₀ := min (logStepConst / (64 * (scaleStep : ℝ))) (1 / (Real.log (N₀ : ℝ)) ^ 2)
  have hlog_N0_pos : 0 < Real.log (N₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N₀ by omega))
  have hc₀_pos : 0 < c₀ :=
    lt_min (div_pos logStepConst_pos (by simp [scaleStep_def])) (by positivity)
  refine ⟨c₀, hc₀_pos, fun n A hdense ↦ ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · obtain ⟨xs, hxs_A, hxs_wave, hxs_len⟩ := hn₀ n (le_trans (le_max_left n₀ 2) hn_ge) A hdense
    refine ⟨xs, hxs_A, hxs_wave, ?_⟩
    have hc_le : c₀ ≤ logStepConst / (64 * (scaleStep : ℝ)) := min_le_left _ _
    exact le_trans (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)) hxs_len
  · push Not at hn_ge
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · refine ⟨[], by simp, isAscendingWave_nil, ?_⟩
      simp
    · have hA_ne : A.Nonempty := by
        rw [← Finset.card_pos]
        have h2 := (hasHalfDensity_iff_two_mul.mp hdense).2
        omega
      rcases hA_ne with ⟨a, ha⟩
      refine ⟨[a], by simp [ha], isAscendingWave_singleton a, ?_⟩
      simp only [List.length_singleton, Nat.cast_one]
      have hc_le : c₀ ≤ 1 / (Real.log (N₀ : ℝ)) ^ 2 := min_le_right _ _
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast le_of_lt hn_ge)
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (N₀ : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hlog_nonneg, abs_of_pos hlog_N0_pos]; exact hlog_le)
      calc
        c₀ * (Real.log (n : ℝ)) ^ 2 ≤
            (1 / (Real.log (N₀ : ℝ)) ^ 2) * (Real.log (N₀ : ℝ)) ^ 2 := by
          gcongr
        _ = 1 := by field_simp

/-- **Corollary 4.4**: $g(n) = \Theta((\log n)^2)$. -/
theorem denseWaveNumber_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ ↦ (denseWaveNumber n : ℝ))
      (fun n : ℕ ↦ (Real.log n) ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, _, hup⟩ := alon_spencer_upper_bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact hup n hn
  · obtain ⟨c, hc, hlow⟩ := dense_ascending_wave_lower_bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hk_le : Nat.ceil (c * (Real.log (n : ℝ)) ^ 2) ≤ denseWaveNumber n := by
      refine le_denseWaveNumber fun A hdense ↦ ?_
      obtain ⟨xs, hxs_A, hxs_wave, hxs_len⟩ := hlow n A hdense
      have hceil : Nat.ceil (c * (Real.log (n : ℝ)) ^ 2) ≤ xs.length :=
        Nat.ceil_le.mpr hxs_len
      have h_ex : ContainsWaveOfLength A xs.length := ⟨xs, hxs_A, hxs_wave, rfl⟩
      exact ContainsWaveOfLength.mono h_ex hceil
    have h_ceil_r : c * (Real.log (n : ℝ)) ^ 2 ≤ (denseWaveNumber n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk_le)
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith

/-- Resolution of **Conjecture 1.1**: the Alon–Spencer conjecture
$g(n) = \Theta((\log n)^2)$ holds unconditionally. -/
theorem alon_spencer_conjecture_true : alonSpencerConjecture :=
  denseWaveNumber_isTheta

end Papers.arxiv_2608_21675
