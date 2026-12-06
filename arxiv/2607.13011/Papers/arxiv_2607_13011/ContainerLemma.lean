module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13011.Defs
public import Papers.arxiv_2607_13011.ContainerAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The New Container Lemma (Lemma 1)

Proof of **Lemma 1 (New Container Lemma)** (`lem1`, `main.tex:397-464`) of Grigorescu–Nasa–Seth
(`arXiv:2607.13011`): for any `q`-uniform hypergraph `H` (`q = r + 1 ≥ 2`) on `n` vertices that
is `ε`-far from the `ρ`-independent set property, every independent set `I` in `H` admits an
index `1 ≤ t ≤ 8 ρ^(q-1) / (ε (q-1)!)` whose container `C_t(I)` is small:
`|C_t(I)| ≤ (ρ - t * ε (q-2)! / (4 ρ^(q-2) ln(ρ^(q-1) / (ε (q-1)!)))) * n`.

We prove both the exact-integer version (`newContainerLemma_of_nat_mul`, requiring only
`2 q ≤ ρ n` when `ρ n ∈ ℕ`) and the general real-`ρ` version (`newContainerLemma`, handling
non-integer `ρ n` with `cap = ⌈ρ n⌉₊`), as well as the container-size lower bound illustrating
near-tightness of the `ρ`-dependence (**Remark 1**, `remark:containerLemmaTightness`,
`main.tex:466-473`).

## Main results

* `Papers.arxiv_2607_13011.newContainerLemma_of_nat_mul`: Lemma 1 when `ρ n ∈ ℕ`.
* `Papers.arxiv_2607_13011.newContainerLemma`: Lemma 1 for arbitrary real `ρ ∈ (0, 1)`.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2607_13011

/-! ### Auxiliary Harmonic, Abel-Summation, and Layered-Subset Lemmas -/

/-- Elementary upper bound on the harmonic numbers: for `m ≥ 4`,
`∑ k ∈ Icc 1 m, 1 / k ≤ log m + 7 / 10`. -/
theorem harmonic_le_log_add_seven_tenths {m : ℕ} (hm : 4 ≤ m) :
    (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) ≤ Real.log (m : ℝ) + 7 / 10 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / (k : ℝ)) = 25 / 12 := by
      have hset : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
      rw [hset]
      norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [show (4 + 0 : ℕ) = 4 from rfl, hsum]
    push_cast
    rw [hlog4]
    linarith
  | succ d ih =>
    have hsplit : Finset.Icc 1 (4 + (d + 1)) = insert (4 + d + 1) (Finset.Icc 1 (4 + d)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (4 + d + 1) ∉ Finset.Icc 1 (4 + d) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    set k : ℕ := 4 + d
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by
        have he := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
        have halg : -(1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hk1_pos.ne']
          ring
        linarith
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) h1
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
      linarith
    have hih : (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) ≤ Real.log (k : ℝ) + 7 / 10 := ih
    have heq : ((4 + (d + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by simp [k, Nat.add_assoc]
    rw [heq]
    linarith

/-- Discrete Abel summation upper bound: if `a t ≥ 0`, `w` is nonnegative and decreasing on
`Icc 2 t₁` with `w 1 ≤ w 2`, and `∑ j ∈ Icc 1 t, a j ≤ C₀ + t * B` for all `t ∈ Icc 1 t₁`, then
`∑ t ∈ Icc 1 t₁, a t * w t ≤ C₀ * w 2 + B * (w 2 + ∑ t ∈ Icc 2 t₁, w t)`. -/
private theorem abel_sum_upper_bound {t₁ : ℕ} (ht₁ : 2 ≤ t₁)
    {a w : ℕ → ℝ} {C₀ B : ℝ}
    (ha : ∀ t ∈ Finset.Icc 1 t₁, 0 ≤ a t)
    (hw12 : w 1 ≤ w 2)
    (hw_anti : ∀ t, 2 ≤ t → t < t₁ → w (t + 1) ≤ w t)
    (hw_last : 0 ≤ w t₁)
    (hpart : ∀ t ∈ Finset.Icc 1 t₁, (∑ j ∈ Finset.Icc 1 t, a j) ≤ C₀ + (t : ℝ) * B) :
    (∑ t ∈ Finset.Icc 1 t₁, a t * w t) ≤
      C₀ * w 2 + B * (w 2 + ∑ t ∈ Finset.Icc 2 t₁, w t) := by
  let w' : ℕ → ℝ := fun t ↦ if t = 1 then w 2 else w t
  have hw'_ge : ∀ t ∈ Finset.Icc 1 t₁, w t ≤ w' t := by
    intro t _
    dsimp only [w']
    split_ifs with h
    · rw [h]; exact hw12
    · exact le_rfl
  have hw'_anti : ∀ t, 1 ≤ t → t < t₁ → w' (t + 1) ≤ w' t := by
    intro t ht1 htt
    dsimp only [w']
    by_cases h1 : t = 1
    · subst h1; simp
    · have ht2 : 2 ≤ t := by omega
      have hne1 : t + 1 ≠ 1 := by omega
      simp only [h1, hne1, ↓reduceIte]
      exact hw_anti t ht2 htt
  have hw'_last : 0 ≤ w' t₁ := by
    dsimp only [w']
    have hne : t₁ ≠ 1 := by omega
    simp [hne, hw_last]
  have hstep1 : (∑ t ∈ Finset.Icc 1 t₁, a t * w t) ≤ ∑ t ∈ Finset.Icc 1 t₁, a t * w' t :=
    Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hw'_ge t ht) (ha t ht)
  -- General Abel identity on Icc 1 m for m ≥ 1
  have habel : ∀ m : ℕ, 1 ≤ m →
      (∑ t ∈ Finset.Icc 1 m, a t * w' t) =
        (∑ j ∈ Finset.Icc 1 m, a j) * w' m +
          ∑ t ∈ Finset.Icc 1 (m - 1), (∑ j ∈ Finset.Icc 1 t, a j) * (w' t - w' (t + 1)) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit_main : Finset.Icc 1 (1 + (k + 1)) =
          insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_main : (1 + k + 1) ∉ Finset.Icc 1 (1 + k) := by simp
      have hsplit_idx : Finset.Icc 1 (1 + (k + 1) - 1) =
          insert (1 + k) (Finset.Icc 1 (1 + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_idx : (1 + k) ∉ Finset.Icc 1 (1 + k - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit_main, Finset.sum_insert hnot_main, ih, Finset.sum_insert hnot_main,
        hsplit_idx, Finset.sum_insert hnot_idx]
      have heq : 1 + (k + 1) = 1 + k + 1 := by omega
      rw [heq]
      ring
  have habel_const : ∀ m : ℕ, 1 ≤ m →
      (C₀ + (m : ℝ) * B) * w' m +
          ∑ t ∈ Finset.Icc 1 (m - 1), (C₀ + (t : ℝ) * B) * (w' t - w' (t + 1)) =
        C₀ * w' 1 + B * ∑ t ∈ Finset.Icc 1 m, w' t := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero => simp; ring
    | succ k ih =>
      have hsplit_main : Finset.Icc 1 (1 + (k + 1)) =
          insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_main : (1 + k + 1) ∉ Finset.Icc 1 (1 + k) := by simp
      have hsplit_idx : Finset.Icc 1 (1 + (k + 1) - 1) =
          insert (1 + k) (Finset.Icc 1 (1 + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_idx : (1 + k) ∉ Finset.Icc 1 (1 + k - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit_idx, Finset.sum_insert hnot_idx, hsplit_main, Finset.sum_insert hnot_main]
      have heq : 1 + (k + 1) = 1 + k + 1 := by omega
      rw [heq]
      push_cast at ih ⊢
      linarith [ih]
  have hstep2 : (∑ t ∈ Finset.Icc 1 t₁, a t * w' t) ≤
      C₀ * w' 1 + B * ∑ t ∈ Finset.Icc 1 t₁, w' t := by
    rw [habel t₁ (by omega), ← habel_const t₁ (by omega)]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (hpart t₁ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hw'_last
    · refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      have hdiff : 0 ≤ w' t - w' (t + 1) := sub_nonneg.mpr (hw'_anti t ht.1 (by omega))
      exact mul_le_mul_of_nonneg_right
        (hpart t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩)) hdiff
  have hw'1 : w' 1 = w 2 := by simp [w']
  have hsum_w' : ∑ t ∈ Finset.Icc 1 t₁, w' t = w 2 + ∑ t ∈ Finset.Icc 2 t₁, w t := by
    have hsplit : Finset.Icc 1 t₁ = insert 1 (Finset.Icc 2 t₁) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 t₁ := by simp
    rw [hsplit, Finset.sum_insert hnot, hw'1]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ 1 := by rw [Finset.mem_Icc] at ht; omega
    simp [w', hne]
  rw [hw'1, hsum_w'] at hstep2
  exact hstep1.trans hstep2

/-- Existence of a greedy layered subset `S` of size `cap` built bottom-up from an antitone chain
`C 0 ⊇ C 1 ⊇ ... ⊇ C t₁` with `C 0 = univ` (`main.tex:412`). For every `t ≤ t₁`, either `S ⊆ C t`
or `C t ⊆ S`, so `(S \ C t).card = cap - (C t).card`. -/
private theorem exists_layered_subset {V : Type*} [Fintype V] [DecidableEq V]
    (C : ℕ → Finset V) (hC0 : C 0 = Finset.univ) (hanti : Antitone C)
    (t₁ cap : ℕ) (hcap : cap ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = cap ∧
      ∀ t ≤ t₁, (S \ C t).card = cap - (C t).card := by
  by_cases hbig : cap ≤ (C t₁).card
  · obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq hbig
    refine ⟨S, hScard, fun t ht ↦ ?_⟩
    have hsub : S ⊆ C t := hSC.trans (hanti ht)
    have hle : cap ≤ (C t).card := hbig.trans (card_le_card (hanti ht))
    rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, Nat.sub_eq_zero_of_le hle]
  · have hlt : (C t₁).card < cap := lt_of_not_ge hbig
    -- Find the largest t₀ < t₁ with cap ≤ (C t₀).card
    have hne : ((Finset.range t₁).filter fun t ↦ cap ≤ (C t).card).Nonempty := by
      refine ⟨0, mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simpa [hC0] using hcap⟩⟩
      by_contra h0
      have ht0 : t₁ = 0 := by omega
      subst ht0
      simp [hC0] at hlt
      omega
    set t₀ := ((Finset.range t₁).filter fun t ↦ cap ≤ (C t).card).max' hne
    have ht₀_mem := mem_filter.mp (max'_mem _ hne)
    have ht₀_lt : t₀ < t₁ := Finset.mem_range.mp ht₀_mem.1
    have ht₀_ge : cap ≤ (C t₀).card := ht₀_mem.2
    have ht₀1_lt : (C (t₀ + 1)).card < cap := by
      by_cases heq : t₀ + 1 = t₁
      · rwa [heq]
      · by_contra hge
        have hmem : t₀ + 1 ∈ (Finset.range t₁).filter fun t ↦ cap ≤ (C t).card :=
          mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hge⟩
        have hle := le_max' _ _ hmem
        omega
    have hsub_step : C (t₀ + 1) ⊆ C t₀ := hanti (Nat.le_succ t₀)
    have hsdiff_card : cap - (C (t₀ + 1)).card ≤ (C t₀ \ C (t₀ + 1)).card := by
      rw [card_sdiff_of_subset hsub_step]
      omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hsdiff_card
    refine ⟨C (t₀ + 1) ∪ U, ?_, ?_⟩
    · have hdisj : Disjoint (C (t₀ + 1)) U :=
        disjoint_of_subset_right hUsub disjoint_sdiff_self_right
      rw [card_union_of_disjoint hdisj, hUcard]
      omega
    · intro t ht
      have hdisj : Disjoint (C (t₀ + 1)) U :=
        disjoint_of_subset_right hUsub disjoint_sdiff_self_right
      have hScard : (C (t₀ + 1) ∪ U).card = cap := by
        rw [card_union_of_disjoint hdisj, hUcard]; omega
      by_cases htt₀ : t ≤ t₀
      · have hsub : C (t₀ + 1) ∪ U ⊆ C t := by
          have h1 : C (t₀ + 1) ⊆ C t₀ := hsub_step
          have h2 : U ⊆ C t₀ := hUsub.trans sdiff_subset
          exact (union_subset h1 h2).trans (hanti htt₀)
        have hge : cap ≤ (C t).card := ht₀_ge.trans (card_le_card (hanti htt₀))
        rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, Nat.sub_eq_zero_of_le hge]
      · have hgt : t₀ + 1 ≤ t := by omega
        have hsub : C t ⊆ C (t₀ + 1) ∪ U := (hanti hgt).trans subset_union_left
        rw [card_sdiff_of_subset hsub, hScard]

/-- Edge-layer decomposition bound (`eqn3`, `main.tex:432-438`): for any antitone chain
`C 0 ⊇ C 1 ⊇ ... ⊇ C t₁` with `C 0 = univ` and any subset `S`,
`#(H.induce S).edges ≤ #(H.induce (S ∩ C t₁)).edges +
  ∑ t ∈ Icc 1 t₁, ∑ v ∈ S ∩ (C (t - 1) \ C t), (H.induce (S ∩ C (t - 1))).degree v`. -/
private theorem card_edges_induce_le_layer_sum {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) (C : ℕ → Finset V) (hC0 : C 0 = Finset.univ)
    (t₁ : ℕ) (S : Finset V) :
    (H.induce S).edges.card ≤
      (H.induce (S ∩ C t₁)).edges.card +
        ∑ t ∈ Finset.Icc 1 t₁,
          ∑ v ∈ S ∩ (C (t - 1) \ C t), (H.induce (S ∩ C (t - 1))).degree v := by
  let E₀ := (H.induce (S ∩ C t₁)).edges
  let Et : ℕ → Finset (Finset V) := fun t ↦
    (H.induce (S ∩ C (t - 1))).edges.filter fun e ↦ (e ∩ (S ∩ (C (t - 1) \ C t))).Nonempty
  have hcover : (H.induce S).edges ⊆ E₀ ∪ (Finset.Icc 1 t₁).biUnion Et := by
    intro e he
    rw [mem_union, mem_biUnion]
    by_cases heC : e ⊆ C t₁
    · left
      obtain ⟨heH, heS⟩ := UniformHypergraph.mem_induce_edges_iff.mp he
      exact UniformHypergraph.mem_induce_edges_iff.mpr ⟨heH, subset_inter heS heC⟩
    · right
      have hbad : ∃ t ∈ Finset.Icc 1 t₁, ¬ (e ⊆ C t) := by
        by_cases ht1 : t₁ = 0
        · subst ht1; exfalso; exact heC (hC0 ▸ subset_univ e)
        · exact ⟨t₁, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, heC⟩
      set s_bad := (Finset.Icc 1 t₁).filter fun t ↦ ¬ (e ⊆ C t)
      have hs_ne : s_bad.Nonempty := by
        obtain ⟨t, ht, hnt⟩ := hbad
        exact ⟨t, mem_filter.mpr ⟨ht, hnt⟩⟩
      set t := s_bad.min' hs_ne
      have ht_mem := mem_filter.mp (min'_mem s_bad hs_ne)
      have ht_icc := Finset.mem_Icc.mp ht_mem.1
      have hprev : e ⊆ C (t - 1) := by
        by_cases ht1 : t = 1
        · rw [ht1, Nat.sub_self, hC0]; exact subset_univ e
        · by_contra hnot
          have hmem : t - 1 ∈ s_bad :=
            mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩
          have hle := min'_le s_bad (t - 1) hmem
          omega
      obtain ⟨heH, heS⟩ := UniformHypergraph.mem_induce_edges_iff.mp he
      obtain ⟨v, hve, hvnot⟩ := Finset.not_subset.mp ht_mem.2
      refine ⟨t, ht_mem.1, mem_filter.mpr ⟨UniformHypergraph.mem_induce_edges_iff.mpr
        ⟨heH, subset_inter heS hprev⟩, ⟨v, mem_inter.mpr ⟨hve, mem_inter.mpr
          ⟨heS hve, mem_sdiff.mpr ⟨hprev hve, hvnot⟩⟩⟩⟩⟩⟩
  have hbound_t : ∀ t ∈ Finset.Icc 1 t₁,
      (Et t).card ≤ ∑ v ∈ S ∩ (C (t - 1) \ C t), (H.induce (S ∩ C (t - 1))).degree v := by
    intro t _
    have hsub : Et t ⊆ (S ∩ (C (t - 1) \ C t)).biUnion fun v ↦
        (H.induce (S ∩ C (t - 1))).incEdges v := by
      intro e he
      obtain ⟨heE, ⟨v, hv⟩⟩ := mem_filter.mp he
      rw [mem_inter] at hv
      exact mem_biUnion.mpr ⟨v, hv.2, UniformHypergraph.mem_incEdges_iff.mpr ⟨heE, hv.1⟩⟩
    calc
      (Et t).card
          ≤ ((S ∩ (C (t - 1) \ C t)).biUnion fun v ↦
              (H.induce (S ∩ C (t - 1))).incEdges v).card := card_le_card hsub
      _ ≤ ∑ v ∈ S ∩ (C (t - 1) \ C t), ((H.induce (S ∩ C (t - 1))).incEdges v).card :=
        card_biUnion_le
      _ = ∑ v ∈ S ∩ (C (t - 1) \ C t), (H.induce (S ∩ C (t - 1))).degree v := by
        simp [UniformHypergraph.degree_def]
  calc
    (H.induce S).edges.card
        ≤ (E₀ ∪ (Finset.Icc 1 t₁).biUnion Et).card := card_le_card hcover
    _ ≤ E₀.card + ((Finset.Icc 1 t₁).biUnion Et).card := card_union_le _ _
    _ ≤ E₀.card + ∑ t ∈ Finset.Icc 1 t₁, (Et t).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ E₀.card + ∑ t ∈ Finset.Icc 1 t₁,
          ∑ v ∈ S ∩ (C (t - 1) \ C t), (H.induce (S ∩ C (t - 1))).degree v :=
      Nat.add_le_add_left (Finset.sum_le_sum hbound_t) _

/-- Unified core engine for **Lemma 1 (New Container Lemma)** (`lem1`, `main.tex:397-464`),
parameterized by an abstract cap `cap` and rounding-slack parameter `C₀ ≥ 0` so both the exact
integer case (`C₀ = 0`) and the general real case (`C₀ = 1`) share one proof. -/
private theorem newContainerLemma_core {r : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V) {ρ ε C₀ : ℝ} {cap : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hV : 0 < Fintype.card V)
    (hcap_le_n : cap ≤ Fintype.card V)
    (hρn_le_cap : ρ * (Fintype.card V : ℝ) ≤ (cap : ℝ))
    (hcap_le_ρn_add : (cap : ℝ) ≤ ρ * (Fintype.card V : ℝ) + C₀)
    (hcap_pred_le : ((cap - 1 : ℕ) : ℝ) ≤ ρ * (Fintype.card V : ℝ))
    (hmargin : ρ * (Fintype.card V : ℝ) < 2 * ((cap - r : ℕ) : ℝ))
    (hε_small : ε < Real.exp (-8) * ρ ^ r / (r.factorial : ℝ))
    (hC₀_nn : 0 ≤ C₀)
    (hslack : (cap.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) /
        (4 * (ρ * (Fintype.card V : ℝ)) ^ (r + 1)) +
        C₀ * (2 * ρ ^ (r - 1) / (ε * (Fintype.card V : ℝ) * ((r - 1).factorial : ℝ))) <
        1 - (1 + (Real.log 8 + 7 / 10)) / 16 - 1 / 2)
    (hfar : IsFarFromRhoIndep H ρ ε)
    (I : Finset V) (hI : H.IsStrongIndep I) :
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ 8 * ρ ^ r / (ε * (r.factorial : ℝ)) ∧
      ((containerSet H cap I t).card : ℝ) ≤
        (ρ - (t : ℝ) * (ε * ((r - 1).factorial : ℝ) /
          (4 * ρ ^ (r - 1) * Real.log (ρ ^ r / (ε * (r.factorial : ℝ)))))) *
          (Fintype.card V : ℝ) := by
  set n := Fintype.card V
  let q := r + 1
  set R : ℝ := ρ ^ r / (ε * (r.factorial : ℝ))
  set L : ℝ := Real.log R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hrm1_fac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by positivity
  have hq_fac_pos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  -- Show R > exp 8, so L > 8
  have hR_gt : Real.exp 8 < R := by
    have h1 : ε * (r.factorial : ℝ) < Real.exp (-8) * ρ ^ r :=
      (lt_div_iff₀ hr_fac_pos).mp hε_small
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp 8 := Real.exp_pos 8
    have h2 : Real.exp 8 * (ε * (r.factorial : ℝ)) < ρ ^ r := by
      have hmul := mul_lt_mul_of_pos_left h1 hexp_pos
      have hcancel : Real.exp 8 * ((Real.exp 8)⁻¹ * ρ ^ r) = ρ ^ r := by
        rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul]
      linarith
    exact (lt_div_iff₀ (by positivity)).mpr h2
  have hR_pos : 0 < R := (Real.exp_pos 8).trans hR_gt
  have hL_gt8 : 8 < L := by
    have := Real.log_lt_log (Real.exp_pos 8) hR_gt
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  -- Non-triviality bound from IsFarFromRhoIndep: ε < 2 ρ^q / q! < 8 ρ^r / q!
  have hε_nontriv : ε < 2 * ρ ^ q / (q.factorial : ℝ) :=
    eps_lt_two_mul_rho_pow_div_factorial (by omega : 2 ≤ q) hρ0 hρ1 hV hfar
  set t₁ : ℕ := ⌊8 * R⌋₊
  have ht₁_le_real : (t₁ : ℝ) ≤ 8 * R := Nat.floor_le (by positivity)
  have ht₁_gt_sub : 8 * R - 1 < (t₁ : ℝ) := Nat.sub_one_lt_floor (8 * R)
  have ht₁_ge5 : 5 ≤ t₁ := by
    have he8 : (20 : ℝ) < Real.exp 8 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
        rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h1 8
      norm_num at h2
      linarith
    have h8R : (160 : ℝ) < 8 * R := by linarith
    have : (5 : ℝ) ≤ 8 * R := by linarith
    exact Nat.le_floor this
  -- Key lower bound: t₁ ≥ (8 r / q) * R = (8 * r / (r + 1)) * R
  have ht₁_ge_ratio : (8 * (r : ℝ) / (q : ℝ)) * R ≤ (t₁ : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have h8R_div_q : (1 : ℝ) ≤ 8 * R / (q : ℝ) := by
      rw [one_le_div hq_pos]
      have hq_fac : (q.factorial : ℝ) = (q : ℝ) * (r.factorial : ℝ) := by
        simp only [q, Nat.factorial_succ, Nat.cast_mul]
      have h1 : ε * (q.factorial : ℝ) < 2 * ρ ^ q := (lt_div_iff₀ hq_fac_pos).mp hε_nontriv
      have h2 : 2 * ρ ^ q < 8 * ρ ^ r := by
        have hpow : ρ ^ q = ρ ^ r * ρ := by rw [show q = r + 1 from rfl, pow_succ]
        rw [hpow]
        have hrpow : 0 < ρ ^ r := pow_pos hρ0 r
        nlinarith only [hρ0, hρ1, hrpow]
      have h3 : (q : ℝ) * (ε * (r.factorial : ℝ)) < 8 * ρ ^ r := by
        have hmul_eq : (q : ℝ) * (ε * (r.factorial : ℝ)) = ε * (q.factorial : ℝ) := by
          rw [hq_fac]; ring
        linarith
      have h4 : (q : ℝ) < 8 * R := by
        dsimp [R]
        rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have hdiff : 8 * R - (8 * (r : ℝ) / (q : ℝ)) * R = 8 * R / (q : ℝ) := by
      have hqr : (q : ℝ) = (r : ℝ) + 1 := by simp [q]
      field_simp [hq_pos.ne']
      rw [hqr]
      ring
    linarith
  -- Proof by contradiction
  by_contra hno
  push Not at hno
  set B : ℝ := ε * ((r - 1).factorial : ℝ) * (n : ℝ) / (4 * ρ ^ (r - 1) * L)
  have hB_pos : 0 < B := by positivity
  have hbig : ∀ t ∈ Finset.Icc 1 t₁,
      ρ * (n : ℝ) - (t : ℝ) * B < ((containerSet H cap I t).card : ℝ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_le : (t : ℝ) ≤ 8 * ρ ^ r / (ε * (r.factorial : ℝ)) := by
      have h1 : (t : ℝ) ≤ 8 * R := (Nat.cast_le.mpr ht.2).trans ht₁_le_real
      dsimp [R] at h1
      linarith [mul_div_assoc' (8 : ℝ) (ρ ^ r) (ε * (r.factorial : ℝ))]
    have h1 := hno t ht.1 ht_le
    have hrew : (ρ - (t : ℝ) * (ε * ((r - 1).factorial : ℝ) / (4 * ρ ^ (r - 1) * L))) * (n : ℝ) =
        ρ * (n : ℝ) - (t : ℝ) * B := by
      dsimp [B]; ring
    linarith
  -- Construct the layered subset S of size cap from C_0 ⊇ C_1 ⊇ ... ⊇ C_{t₁}
  obtain ⟨S, hScard, hSdiff⟩ := exists_layered_subset (containerSet H cap I)
    (containerSet_zero H cap I) (containerSet_antitone H cap I) t₁ cap hcap_le_n
  -- Step 1: Bound edges inside S₀ = S ∩ C_{t₁}
  set S₀ := S ∩ containerSet H cap I t₁
  have hE₀_bound : ((H.induce S₀).edges.card : ℝ) ≤
      (ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * (cap.choose q : ℝ) := by
    have hhand := sum_degree_induce_eq_mul_card_edges H S₀
    have hhand_r : ∑ v ∈ S₀, ((H.induce S₀).degree v : ℝ) =
        (q : ℝ) * ((H.induce S₀).edges.card : ℝ) := by exact_mod_cast hhand
    have hS₀_card : S₀.card ≤ cap := (card_le_card inter_subset_left).trans hScard.le
    have hdeg_all : ∀ v ∈ S₀, ((H.induce S₀).degree v : ℝ) ≤
        (ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * ((cap - 1).choose r : ℝ) := by
      intro v _
      have hprop2 := max_degree_le_of_containerSet hr H hρ0 (by omega : 1 ≤ t₁) hI hmargin
        inter_subset_right hS₀_card v
      have hcoef : 2 * (r : ℝ) / (ρ * (t₁ : ℝ)) ≤ ε * (q.factorial : ℝ) / (4 * ρ ^ q) := by
        have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast (show 0 < t₁ by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hq_fac : (q.factorial : ℝ) = (q : ℝ) * (r.factorial : ℝ) := by
          simp only [q, Nat.factorial_succ, Nat.cast_mul]
        have hpow : ρ ^ q = ρ ^ r * ρ := by rw [show q = r + 1 from rfl, pow_succ]
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have hmul := mul_le_mul_of_nonneg_left ht₁_ge_ratio
          (show 0 ≤ ε * (q.factorial : ℝ) * ρ by positivity)
        have hLHS : ε * (q.factorial : ℝ) * ρ * ((8 * (r : ℝ) / (q : ℝ)) * R) =
            2 * (r : ℝ) * (4 * ρ ^ q) := by
          dsimp [R]
          rw [hq_fac, hpow]
          field_simp [hq_pos.ne', hε0.ne', hr_fac_pos.ne']
          ring
        linarith
      exact hprop2.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    have hsum_le : (q : ℝ) * ((H.induce S₀).edges.card : ℝ) ≤
        (cap : ℝ) * ((ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * ((cap - 1).choose r : ℝ)) := by
      rw [← hhand_r]
      calc
        ∑ v ∈ S₀, ((H.induce S₀).degree v : ℝ)
            ≤ ∑ _v ∈ S₀, ((ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * ((cap - 1).choose r : ℝ)) :=
          Finset.sum_le_sum hdeg_all
        _ = (S₀.card : ℝ) * ((ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * ((cap - 1).choose r : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cap : ℝ) * ((ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * ((cap - 1).choose r : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS₀_card) (by positivity)
    have hbinom : (cap : ℝ) * ((cap - 1).choose r : ℝ) = (q : ℝ) * (cap.choose q : ℝ) := by
      by_cases hcap0 : cap = 0
      · subst hcap0; simp [q]
      · have hnat : cap * (cap - 1).choose r = cap.choose (r + 1) * (r + 1) := by
          have := Nat.add_one_mul_choose_eq (cap - 1) r
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hcap0)] at this
          linarith
        have hr' : (cap : ℝ) * ((cap - 1).choose r : ℝ) = (cap.choose q : ℝ) * (q : ℝ) := by
          exact_mod_cast hnat
        linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hrew : (cap : ℝ) * ((ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * ((cap - 1).choose r : ℝ)) =
        (q : ℝ) * ((ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * (cap.choose q : ℝ)) := by
      linear_combination (ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * hbinom
    rw [hrew] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hq_pos
  -- Step 2: Bound layer sums using Proposition 2 + Abel summation
  let a : ℕ → ℝ := fun t ↦ ((S ∩ (containerSet H cap I (t - 1) \ containerSet H cap I t)).card : ℝ)
  let w : ℕ → ℝ := fun t ↦
    if t = 1 then ((cap - 1).choose r : ℝ)
    else (2 * (r : ℝ) / (ρ * ((t - 1 : ℕ) : ℝ))) * ((cap - 1).choose r : ℝ)
  have hlayer_bound : ∀ t ∈ Finset.Icc 1 t₁,
      ((∑ v ∈ S ∩ (containerSet H cap I (t - 1) \ containerSet H cap I t),
          (H.induce (S ∩ containerSet H cap I (t - 1))).degree v : ℕ) : ℝ) ≤
        a t * w t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Nat.cast_sum]
    calc
      ∑ v ∈ S ∩ (containerSet H cap I (t - 1) \ containerSet H cap I t),
          ((H.induce (S ∩ containerSet H cap I (t - 1))).degree v : ℝ)
          ≤ ∑ _v ∈ S ∩ (containerSet H cap I (t - 1) \ containerSet H cap I t), w t := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hSc : (S ∩ containerSet H cap I (t - 1)).card ≤ cap :=
          (card_le_card inter_subset_left).trans hScard.le
        by_cases ht1 : t = 1
        · subst ht1
          simp only [w, ↓reduceIte]
          have hvS : v ∈ S ∩ containerSet H cap I 0 := by
            rw [mem_inter] at hv ⊢
            exact ⟨hv.1, (mem_sdiff.mp hv.2).1⟩
          have h1 := degree_induce_le_choose H (S ∩ containerSet H cap I 0) hvS
          have h2 : ((S ∩ containerSet H cap I 0).card - 1).choose r ≤ (cap - 1).choose r :=
            Nat.choose_le_choose r (Nat.sub_le_sub_right hSc 1)
          have h3 : (H.induce (S ∩ containerSet H cap I 0)).degree v ≤ (cap - 1).choose r := by
            simpa [Nat.add_sub_cancel] using h1.trans (by simpa [Nat.add_sub_cancel] using h2)
          exact_mod_cast h3
        · simp only [w, ht1, ↓reduceIte]
          exact max_degree_le_of_containerSet hr H hρ0 (by omega : 1 ≤ t - 1) hI hmargin
            inter_subset_right hSc v
      _ = a t * w t := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Partial sums of a_j equal |S \ C_t| ≤ C₀ + t * B
  have ha_part : ∀ t ∈ Finset.Icc 1 t₁, (∑ j ∈ Finset.Icc 1 t, a j) ≤ C₀ + (t : ℝ) * B := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hdisj_sum : ∀ k : ℕ,
        ∑ j ∈ Finset.Icc 1 k, (S ∩ (containerSet H cap I (j - 1) \ containerSet H cap I j)).card =
          (S \ containerSet H cap I k).card := by
      intro k
      induction k with
      | zero => simp [containerSet_zero, sdiff_eq_empty_iff_subset.mpr (subset_univ S)]
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (k + 1) ∉ Finset.Icc 1 k := by simp
        rw [hsplit, Finset.sum_insert hnot, ih, Nat.add_sub_cancel]
        have hsub : containerSet H cap I (k + 1) ⊆ containerSet H cap I k :=
          containerSet_step_subset H cap I k
        have hunion : S \ containerSet H cap I (k + 1) =
            (S ∩ (containerSet H cap I k \ containerSet H cap I (k + 1))) ∪
              (S \ containerSet H cap I k) := by
          ext x
          simp only [mem_sdiff, mem_union, mem_inter]
          constructor
          · rintro ⟨hxS, hxnot⟩
            by_cases hxk : x ∈ containerSet H cap I k
            · exact Or.inl ⟨hxS, hxk, hxnot⟩
            · exact Or.inr ⟨hxS, hxk⟩
          · rintro (⟨hxS, _, hxnot⟩ | ⟨hxS, hxnotk⟩)
            · exact ⟨hxS, hxnot⟩
            · exact ⟨hxS, fun h ↦ hxnotk (hsub h)⟩
        have hdisj : Disjoint (S ∩ (containerSet H cap I k \ containerSet H cap I (k + 1)))
            (S \ containerSet H cap I k) := by
          rw [disjoint_left]
          intro x hx1 hx2
          exact (mem_sdiff.mp hx2).2 (mem_sdiff.mp (mem_inter.mp hx1).2).1
        rw [hunion, card_union_of_disjoint hdisj]
    have hsum_nat : (∑ j ∈ Finset.Icc 1 t, a j) = ((S \ containerSet H cap I t).card : ℝ) := by
      dsimp only [a]
      rw [← Nat.cast_sum, hdisj_sum t]
    rw [hsum_nat, hSdiff t ht.2]
    by_cases hlt_c : (containerSet H cap I t).card < cap
    · rw [Nat.cast_sub hlt_c.le]
      have hgt_c := hbig t (Finset.mem_Icc.mpr ht)
      linarith
    · have h0 : cap - (containerSet H cap I t).card = 0 :=
        Nat.sub_eq_zero_of_le (le_of_not_gt hlt_c)
      rw [h0, Nat.cast_zero]
      positivity
  -- Apply Abel summation
  have hw12 : w 1 ≤ w 2 := by
    simp only [w, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (2 - 1 : ℕ) = 1 by omega,
      Nat.cast_one, mul_one]
    have hcoef : (1 : ℝ) ≤ 2 * (r : ℝ) / ρ := by
      rw [le_div_iff₀ hρ0]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hch_nn : (0 : ℝ) ≤ ((cap - 1).choose r : ℝ) := by positivity
    nlinarith
  have hw_anti : ∀ t, 2 ≤ t → t < t₁ → w (t + 1) ≤ w t := by
    intro t ht2 _
    simp only [w, show t ≠ 1 by omega, show t + 1 ≠ 1 by omega, Nat.add_sub_cancel, ↓reduceIte]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity)
      (mul_pos hρ0 (by exact_mod_cast (show 0 < t - 1 by omega)))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show t - 1 ≤ t by omega)) hρ0.le
  have hw_last : 0 ≤ w t₁ := by
    simp only [w, show t₁ ≠ 1 by omega, ↓reduceIte]
    positivity
  have habel := abel_sum_upper_bound (by omega : 2 ≤ t₁) (fun _ _ ↦ by positivity)
    hw12 hw_anti hw_last ha_part
  -- Combine edge bound
  have hedge_total : ((H.induce S).edges.card : ℝ) ≤
      (ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * (cap.choose q : ℝ) +
      (C₀ * w 2 + B * (w 2 + ∑ t ∈ Finset.Icc 2 t₁, w t)) := by
    have hraw := card_edges_induce_le_layer_sum H (containerSet H cap I)
      (containerSet_zero H cap I) t₁ S
    have hraw_r : ((H.induce S).edges.card : ℝ) ≤
        ((H.induce S₀).edges.card : ℝ) +
          ∑ t ∈ Finset.Icc 1 t₁,
            ((∑ v ∈ S ∩ (containerSet H cap I (t - 1) \ containerSet H cap I t),
                (H.induce (S ∩ containerSet H cap I (t - 1))).degree v : ℕ) : ℝ) := by
      exact_mod_cast hraw
    have hsum_layer : ∑ t ∈ Finset.Icc 1 t₁,
        ((∑ v ∈ S ∩ (containerSet H cap I (t - 1) \ containerSet H cap I t),
            (H.induce (S ∩ containerSet H cap I (t - 1))).degree v : ℕ) : ℝ) ≤
        ∑ t ∈ Finset.Icc 1 t₁, a t * w t := Finset.sum_le_sum hlayer_bound
    linarith
  -- Upper bound ((cap - 1).choose r : ℝ) ≤ (ρ * n)^r / r!
  have hch_pred : ((cap - 1).choose r : ℝ) ≤ (ρ * (n : ℝ)) ^ r / (r.factorial : ℝ) := by
    calc
      ((cap - 1).choose r : ℝ)
          ≤ ((cap - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := choose_le_pow_div_factorial (cap - 1) r
      _ ≤ (ρ * (n : ℝ)) ^ r / (r.factorial : ℝ) := by gcongr
  -- Bound w 2 and ∑_{t=2}^{t₁} w t in terms of ε * n^q
  have hr_fac_eq : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm 1 k, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hw2_bound : w 2 ≤ (2 * ρ ^ (r - 1) / ((r - 1).factorial : ℝ)) * (n : ℝ) ^ r := by
    simp only [w, show (2 : ℕ) ≠ 1 by omega, show (2 - 1 : ℕ) = 1 by omega, ↓reduceIte,
      Nat.cast_one, mul_one]
    have h1 := mul_le_mul_of_nonneg_left hch_pred (show 0 ≤ 2 * (r : ℝ) / ρ by positivity)
    have hrew : 2 * (r : ℝ) / ρ * ((ρ * (n : ℝ)) ^ r / (r.factorial : ℝ)) =
        (2 * ρ ^ (r - 1) / ((r - 1).factorial : ℝ)) * (n : ℝ) ^ r := by
      have hpow : ρ ^ r = ρ ^ (r - 1) * ρ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
        rw [add_comm 1 k, Nat.add_sub_cancel, pow_succ]
      rw [mul_pow, hpow, hr_fac_eq]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      field_simp [hρ0.ne', hr_pos.ne', hrm1_fac_pos.ne']
    linarith
  have hBw2_bound : B * w 2 ≤ (1 / (2 * L)) * (ε * (n : ℝ) ^ q) := by
    have h1 := mul_le_mul_of_nonneg_left hw2_bound hB_pos.le
    have hrew : B * ((2 * ρ ^ (r - 1) / ((r - 1).factorial : ℝ)) * (n : ℝ) ^ r) =
        (1 / (2 * L)) * (ε * (n : ℝ) ^ q) := by
      dsimp [B]
      have hnpow : (n : ℝ) ^ q = (n : ℝ) ^ r * (n : ℝ) := by rw [show q = r + 1 from rfl, pow_succ]
      rw [hnpow]
      have hρpow : 0 < ρ ^ (r - 1) := pow_pos hρ0 (r - 1)
      field_simp [hρpow.ne', hrm1_fac_pos.ne', hL_pos.ne']
      ring
    linarith
  have hC0w2_bound : C₀ * w 2 ≤
      C₀ * (2 * ρ ^ (r - 1) / (ε * (n : ℝ) * ((r - 1).factorial : ℝ))) * (ε * (n : ℝ) ^ q) := by
    have h1 := mul_le_mul_of_nonneg_left hw2_bound hC₀_nn
    have hrew : C₀ * ((2 * ρ ^ (r - 1) / ((r - 1).factorial : ℝ)) * (n : ℝ) ^ r) =
        C₀ * (2 * ρ ^ (r - 1) / (ε * (n : ℝ) * ((r - 1).factorial : ℝ))) * (ε * (n : ℝ) ^ q) := by
      have hnpow : (n : ℝ) ^ q = (n : ℝ) ^ r * (n : ℝ) := by rw [show q = r + 1 from rfl, pow_succ]
      rw [hnpow]
      field_simp [hε0.ne', hn_pos.ne', hrm1_fac_pos.ne']
    linarith
  have hsum_w_eq : ∑ t ∈ Finset.Icc 2 t₁, w t =
      w 2 * ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ) := by
    have hreindex : ∑ t ∈ Finset.Icc 2 t₁, w t =
        ∑ k ∈ Finset.Icc 1 (t₁ - 1), w (k + 1) := by
      refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Icc] at ht
        have : t - 1 + 1 = t := by omega
        rw [this]
    rw [hreindex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    simp only [w, show k + 1 ≠ 1 by omega, show (2 : ℕ) ≠ 1 by omega, show (2 - 1 : ℕ) = 1 by omega,
      Nat.add_sub_cancel, ↓reduceIte, Nat.cast_one, mul_one]
    field_simp [hρ0.ne', hk_pos.ne']
  have hharm : (∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ)) ≤
      L + Real.log 8 + 7 / 10 := by
    have h1 := harmonic_le_log_add_seven_tenths (by omega : 4 ≤ t₁ - 1)
    have hlog_le : Real.log ((t₁ - 1 : ℕ) : ℝ) ≤ L + Real.log 8 := by
      have hle : ((t₁ - 1 : ℕ) : ℝ) ≤ 8 * R := by
        have : ((t₁ - 1 : ℕ) : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast Nat.sub_le t₁ 1
        exact this.trans ht₁_le_real
      have hpos : (0 : ℝ) < ((t₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t₁ - 1 by omega)
      calc
        Real.log ((t₁ - 1 : ℕ) : ℝ) ≤ Real.log (8 * R) := Real.log_le_log hpos hle
        _ = Real.log 8 + Real.log R := Real.log_mul (by norm_num) hR_pos.ne'
        _ = L + Real.log 8 := by ring
    linarith
  have hterm3 : B * (w 2 + ∑ t ∈ Finset.Icc 2 t₁, w t) ≤
      ((1 / 2 : ℝ) + (1 + (Real.log 8 + 7 / 10)) / 16) * (ε * (n : ℝ) ^ q) := by
    rw [hsum_w_eq]
    have hfac : B * (w 2 + w 2 * ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ)) =
        (B * w 2) * (1 + ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ)) := by ring
    rw [hfac]
    have hsum_nn : 0 ≤ 1 + ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ) := by
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hstepA : (B * w 2) * (1 + ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ)) ≤
        ((1 / (2 * L)) * (ε * (n : ℝ) ^ q)) * (1 + L + Real.log 8 + 7 / 10) := by
      have h1 : 1 + ∑ k ∈ Finset.Icc 1 (t₁ - 1), (1 : ℝ) / (k : ℝ) ≤
          1 + L + Real.log 8 + 7 / 10 := by linarith
      exact mul_le_mul hBw2_bound h1 hsum_nn (by positivity)
    have hcoef_le : (1 / (2 * L)) * (1 + L + Real.log 8 + 7 / 10) ≤
        1 / 2 + (1 + (Real.log 8 + 7 / 10)) / 16 := by
      have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      have hrew : (1 / (2 * L)) * (1 + L + Real.log 8 + 7 / 10) =
          1 / 2 + (1 + (Real.log 8 + 7 / 10)) / (2 * L) := by
        field_simp [hL_pos.ne']
        ring
      rw [hrew]
      gcongr
      linarith
    have hstepB : ((1 / (2 * L)) * (ε * (n : ℝ) ^ q)) * (1 + L + Real.log 8 + 7 / 10) ≤
        (1 / 2 + (1 + (Real.log 8 + 7 / 10)) / 16) * (ε * (n : ℝ) ^ q) := by
      have heq : ((1 / (2 * L)) * (ε * (n : ℝ) ^ q)) * (1 + L + Real.log 8 + 7 / 10) =
          ((1 / (2 * L)) * (1 + L + Real.log 8 + 7 / 10)) * (ε * (n : ℝ) ^ q) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    exact hstepA.trans hstepB
  have hterm1 : (ε * (q.factorial : ℝ) / (4 * ρ ^ q)) * (cap.choose q : ℝ) =
      ((cap.choose q : ℝ) * (q.factorial : ℝ) / (4 * (ρ * (n : ℝ)) ^ q)) * (ε * (n : ℝ) ^ q) := by
    rw [mul_pow]
    have hρq : ρ ^ q ≠ 0 := (pow_pos hρ0 q).ne'
    have hnq : (n : ℝ) ^ q ≠ 0 := (pow_pos hn_pos q).ne'
    field_simp [hρq, hnq]
  have hlt_eps : ((H.induce S).edges.card : ℝ) < ε * (n : ℝ) ^ q := by
    have hsum_lt : ((H.induce S).edges.card : ℝ) ≤
        ((cap.choose q : ℝ) * (q.factorial : ℝ) / (4 * (ρ * (n : ℝ)) ^ q) +
          C₀ * (2 * ρ ^ (r - 1) / (ε * (n : ℝ) * ((r - 1).factorial : ℝ))) +
          (1 / 2 + (1 + (Real.log 8 + 7 / 10)) / 16)) * (ε * (n : ℝ) ^ q) := by
      linarith [hedge_total, hC0w2_bound, hterm3, hterm1]
    have hcoeff_lt1 : (cap.choose q : ℝ) * (q.factorial : ℝ) / (4 * (ρ * (n : ℝ)) ^ q) +
        C₀ * (2 * ρ ^ (r - 1) / (ε * (n : ℝ) * ((r - 1).factorial : ℝ))) +
        (1 / 2 + (1 + (Real.log 8 + 7 / 10)) / 16) < 1 := by linarith
    have hpos_rhs : 0 < ε * (n : ℝ) ^ q := by positivity
    exact hsum_lt.trans_lt (by simpa [one_mul] using mul_lt_mul_of_pos_right hcoeff_lt1 hpos_rhs)
  -- Contradicts hfar since S.card = cap ≥ ρ * n!
  have hfar_S : ε * (n : ℝ) ^ q ≤ ((H.induce S).edges.card : ℝ) :=
    (isFarFromRhoIndep_iff_forall_induce.mp hfar) S (by rwa [hScard])
  linarith

/-- **Lemma 1 (New Container Lemma — exact integer `ρ n`)** (`lem1`, `main.tex:397-464`):
for a `q`-uniform hypergraph `H` (`q = r + 1 ≥ 2`) on `n` vertices that is `ε`-far from the
`ρ`-independent set property, when `ρ * n = m` is a natural number satisfying `2 * (r + 1) ≤ ρ * n`
(explicit version of `q = o(ρ n)`) and `ε < exp (-8) * ρ^r / r!`, every independent set `I` in `H`
has an index `1 ≤ t ≤ 8 ρ^r / (ε r!)` with
`|C_t(I)| ≤ (ρ - t * ε (r - 1)! / (4 ρ^(r - 1) ln(ρ^r / (ε r!)))) * n`. -/
theorem newContainerLemma_of_nat_mul {r : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V) {ρ ε : ℝ} {m : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hV : 0 < Fintype.card V)
    (hm : (m : ℝ) = ρ * (Fintype.card V : ℝ))
    (hq_small : 2 * ((r + 1 : ℕ) : ℝ) ≤ ρ * (Fintype.card V : ℝ))
    (hε_small : ε < Real.exp (-8) * ρ ^ r / (r.factorial : ℝ))
    (hfar : IsFarFromRhoIndep H ρ ε)
    (I : Finset V) (hI : H.IsStrongIndep I) :
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ 8 * ρ ^ r / (ε * (r.factorial : ℝ)) ∧
      ((containerSet H m I t).card : ℝ) ≤
        (ρ - (t : ℝ) * (ε * ((r - 1).factorial : ℝ) /
          (4 * ρ ^ (r - 1) * Real.log (ρ ^ r / (ε * (r.factorial : ℝ)))))) *
          (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hm_le_n : m ≤ Fintype.card V := by
    have : (m : ℝ) < (Fintype.card V : ℝ) := by rw [hm]; nlinarith
    exact_mod_cast this.le
  have hr_le_m : r ≤ m := by
    have : (r : ℝ) ≤ (m : ℝ) := by rw [hm]; push_cast at hq_small; linarith
    exact_mod_cast this
  have hmargin : ρ * (Fintype.card V : ℝ) < 2 * ((m - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr_le_m, hm]
    push_cast at hq_small
    linarith
  have hm_pred : ((m - 1 : ℕ) : ℝ) ≤ ρ * (Fintype.card V : ℝ) := by
    have : (m - 1 : ℕ) ≤ m := Nat.sub_le m 1
    exact (Nat.cast_le.mpr this).trans hm.le
  have hslack : (m.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) /
        (4 * (ρ * (Fintype.card V : ℝ)) ^ (r + 1)) +
      0 * (2 * ρ ^ (r - 1) / (ε * (Fintype.card V : ℝ) * ((r - 1).factorial : ℝ))) <
      1 - (1 + (Real.log 8 + 7 / 10)) / 16 - 1 / 2 := by
    have hch : (m.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) ≤ (m : ℝ) ^ (r + 1) := by
      have hfac : (0 : ℝ) < ((r + 1).factorial : ℝ) := by positivity
      exact (le_div_iff₀ hfac).mp (choose_le_pow_div_factorial m (r + 1))
    have hterm1 : (m.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) /
        (4 * (ρ * (Fintype.card V : ℝ)) ^ (r + 1)) ≤ 1 / 4 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by rw [hm]; positivity
      rw [← hm, div_le_iff₀ (by positivity)]
      linarith
    have hlog8 : Real.log 8 < 2.08 := by
      have h1 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    linarith
  exact newContainerLemma_core hr H hρ0 hρ1 hε0 hV hm_le_n hm.symm.le
    (by linarith) hm_pred hmargin hε_small le_rfl hslack hfar I hI

/-- **Lemma 1 (New Container Lemma — general real `ρ ∈ (0, 1)`)** (`lem1`, `main.tex:397-464`):
for any `q`-uniform hypergraph `H` (`q = r + 1 ≥ 2`) on `n` vertices that is `ε`-far from the
`ρ`-independent set property, with `cap = ⌈ρ n⌉₊`, `100 q ≤ ρ n`,
`400 ρ^(q-2) / (ε (q-2)!) ≤ n`, and `ε < exp (-8) * ρ^(q-1) / (q-1)!`, every independent set `I`
admits an index `1 ≤ t ≤ 8 ρ^(q-1) / (ε (q-1)!)` with
`|C_t(I)| ≤ (ρ - t * ε (q-2)! / (4 ρ^(q-2) ln(ρ^(q-1) / (ε (q-1)!)))) * n`. -/
theorem newContainerLemma {r : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hV : 0 < Fintype.card V)
    (hq_small : 100 * ((r + 1 : ℕ) : ℝ) ≤ ρ * (Fintype.card V : ℝ))
    (hn_large : 400 * ρ ^ (r - 1) / (ε * ((r - 1).factorial : ℝ)) ≤ (Fintype.card V : ℝ))
    (hε_small : ε < Real.exp (-8) * ρ ^ r / (r.factorial : ℝ))
    (hfar : IsFarFromRhoIndep H ρ ε)
    (I : Finset V) (hI : H.IsStrongIndep I) :
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ 8 * ρ ^ r / (ε * (r.factorial : ℝ)) ∧
      ((containerSet H ⌈ρ * (Fintype.card V : ℝ)⌉₊ I t).card : ℝ) ≤
        (ρ - (t : ℝ) * (ε * ((r - 1).factorial : ℝ) /
          (4 * ρ ^ (r - 1) * Real.log (ρ ^ r / (ε * (r.factorial : ℝ)))))) *
          (Fintype.card V : ℝ) := by
  set n := Fintype.card V
  set cap := ⌈ρ * (n : ℝ)⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  have hcap_le_n : cap ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hρn_le_cap : ρ * (n : ℝ) ≤ (cap : ℝ) := Nat.le_ceil _
  have hcap_le_add1 : (cap : ℝ) ≤ ρ * (n : ℝ) + 1 := (Nat.ceil_lt_add_one hρn_pos.le).le
  have hcap_pos : 1 ≤ cap := by
    have : (1 : ℝ) < ρ * (n : ℝ) := by push_cast at hq_small; linarith
    exact_mod_cast (this.le.trans hρn_le_cap)
  have hcap_pred_le : ((cap - 1 : ℕ) : ℝ) ≤ ρ * (n : ℝ) := by
    rw [Nat.cast_sub hcap_pos, Nat.cast_one]
    linarith
  have hr_le_cap : r ≤ cap := by
    have : (r : ℝ) ≤ ρ * (n : ℝ) := by push_cast at hq_small; linarith
    exact_mod_cast (this.trans hρn_le_cap)
  have hmargin : ρ * (n : ℝ) < 2 * ((cap - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr_le_cap]
    push_cast at hq_small
    linarith
  have hslack : (cap.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) /
        (4 * (ρ * (n : ℝ)) ^ (r + 1)) +
      1 * (2 * ρ ^ (r - 1) / (ε * (n : ℝ) * ((r - 1).factorial : ℝ))) <
      1 - (1 + (Real.log 8 + 7 / 10)) / 16 - 1 / 2 := by
    have hterm1 : (cap.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) /
        (4 * (ρ * (n : ℝ)) ^ (r + 1)) ≤ 100 / (4 * 99) := by
      have hch : (cap.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) ≤ (cap : ℝ) ^ (r + 1) := by
        have hfac : (0 : ℝ) < ((r + 1).factorial : ℝ) := by positivity
        exact (le_div_iff₀ hfac).mp (choose_le_pow_div_factorial cap (r + 1))
      have hratio : (cap : ℝ) / (ρ * (n : ℝ)) ≤ 1 + 1 / (100 * ((r + 1 : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hρn_pos]
        have hinv : 1 ≤ (1 / (100 * ((r + 1 : ℕ) : ℝ))) * (ρ * (n : ℝ)) := by
          rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
          exact hq_small
        nlinarith
      have hpow_le : ((cap : ℝ) / (ρ * (n : ℝ))) ^ (r + 1) ≤ 100 / 99 := by
        have h1 : ((cap : ℝ) / (ρ * (n : ℝ))) ^ (r + 1) ≤
            (Real.exp (1 / (100 * ((r + 1 : ℕ) : ℝ)))) ^ (r + 1) := by
          gcongr
          exact hratio.trans (by linarith [Real.add_one_le_exp (1 / (100 * ((r + 1 : ℕ) : ℝ)))])
        have h2 : (Real.exp (1 / (100 * ((r + 1 : ℕ) : ℝ)))) ^ (r + 1) = Real.exp (1 / 100) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have hq_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          field_simp [hq_pos.ne']
        have h3 : Real.exp (1 / 100) ≤ 100 / 99 := by
          have hneg : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100)) := by
            linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
          rw [Real.exp_neg] at hneg
          have hexp_pos : 0 < Real.exp (1 / 100) := Real.exp_pos _
          have hmul := mul_le_mul_of_nonneg_right hneg hexp_pos.le
          rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
          linarith
        exact (h1.trans_eq h2).trans h3
      have hcap_pow : (cap : ℝ) ^ (r + 1) ≤ (100 / 99 : ℝ) * (ρ * (n : ℝ)) ^ (r + 1) := by
        rw [div_pow, div_le_iff₀ (pow_pos hρn_pos (r + 1))] at hpow_le
        exact hpow_le
      rw [div_le_iff₀ (by positivity)]
      have h4 : (cap : ℝ) ^ (r + 1) ≤ (100 / (4 * 99 : ℝ)) * (4 * (ρ * (n : ℝ)) ^ (r + 1)) := by
        linarith
      exact hch.trans h4
    have hterm2 : 1 * (2 * ρ ^ (r - 1) / (ε * (n : ℝ) * ((r - 1).factorial : ℝ))) ≤ 1 / 200 := by
      have hden : 0 < ε * (n : ℝ) * ((r - 1).factorial : ℝ) := by positivity
      rw [one_mul, div_le_iff₀ hden]
      have hfac_pos : (0 : ℝ) < ε * ((r - 1).factorial : ℝ) := by positivity
      have hmul := (div_le_iff₀ hfac_pos).mp hn_large
      nlinarith
    have hlog8 : Real.log 8 < 2.08 := by
      have h1 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    linarith
  exact newContainerLemma_core hr H hρ0 hρ1 hε0 hV hcap_le_n hρn_le_cap hcap_le_add1
    hcap_pred_le hmargin hε_small zero_le_one hslack hfar I hI

end Papers.arxiv_2607_13011
