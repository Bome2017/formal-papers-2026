module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.PeriodicEntropyGraph

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Countable

/-!
# Periodic-Point Entropy Approximation for Alternating-Order Subshifts

This module establishes, in Lean under standard Lean axioms, the elementary periodic-point
entropy lemma `symEntropy_eq_of_periodic_subset` used in the symbolic right-continuity proof for
alternating-order shift entropy:

* **Periodic-point entropy approximation (`symEntropy_eq_of_periodic_subset`)**: for a nonempty
  closed shift-invariant subset $Y \subseteq \Omega(a, b_0)$ ($a(0) = 1$, $b_0(0) = 2$) that
  contains every periodic point of $\Omega(a, b_0)$ whose forward orbit avoids $b_0$,
  `symEntropy Y = symEntropy (omegaSpace a b₀)`. The proof encodes allowed $(q k)$-blocks via
  the SCC reset-interval bundles from `PeriodicEntropyGraph`.

## Main declarations

* `Papers.arxiv_2610_03327.symEntropy_eq_of_periodic_subset`: equality of `symEntropy Y` and
  `symEntropy (omegaSpace a b₀)` when `Y` captures all periodic points avoiding the orbit of
  `b₀`.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`), Section 2.2 and Section 4.1–4.2 symbolic continuity
  preparation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Segment bundle indexing and cardinality bound -/

private def idxA {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1)))
    (i : ℕ) : ℕ :=
  if hi : i ≤ p.1.1 then (p.2 ⟨2 * i, by have := p.1.2; omega⟩).1 else q

private def idxB {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1)))
    (i : ℕ) : ℕ :=
  if hi : i ≤ p.1.1 then (p.2 ⟨2 * i + 1, by have := p.1.2; omega⟩).1 else q

private def idxE {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1)))
    (i : ℕ) : ℕ :=
  if i < p.1.1 then idxA p (i + 1) else q

private def idxValid {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1))) : Prop :=
  idxA p 0 = 0 ∧ (∀ i ≤ p.1.1, idxA p i ≤ idxB p i) ∧
    (∀ i < p.1.1, idxB p i < idxA p (i + 1)) ∧ idxB p p.1.1 < q

private theorem idxA_le_q {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1))) (i : ℕ) :
    idxA p i ≤ q := by
  dsimp [idxA]; split_ifs with hi
  · exact Nat.lt_succ_iff.mp (Fin.isLt _)
  · exact le_rfl

private theorem idxB_le_q {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1))) (i : ℕ) :
    idxB p i ≤ q := by
  dsimp [idxB]; split_ifs with hi
  · exact Nat.lt_succ_iff.mp (Fin.isLt _)
  · exact le_rfl

private theorem idxE_le_q {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1))) (i : ℕ) :
    idxE p i ≤ q := by
  dsimp [idxE]; split_ifs
  · exact idxA_le_q p (i + 1)
  · exact le_rfl

private theorem idxA_le_idxB_lt_idxE {M q : ℕ} {p : Fin M × (Fin (2 * M) → Fin (q + 1))}
    (hv : idxValid p) {i : ℕ} (hi : i ≤ p.1.1) :
    idxA p i ≤ idxB p i ∧ idxB p i < idxE p i := by
  refine ⟨hv.2.1 i hi, ?_⟩
  dsimp [idxE]; split_ifs with hic
  · exact hv.2.2.1 i hic
  · have : i = p.1.1 := by omega
    rw [this]; exact hv.2.2.2

private theorem exists_idx_interval_of_lt_q {M q : ℕ}
    {p : Fin M × (Fin (2 * M) → Fin (q + 1))} (hv : idxValid p) {t : ℕ} (ht : t < q) :
    ∃ i : Fin (p.1.1 + 1), idxA p i.1 ≤ t ∧ t < idxE p i.1 := by
  classical
  let S := (Finset.range (p.1.1 + 1)).filter fun i ↦ idxA p i ≤ t
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by rw [hv.1]; exact Nat.zero_le _⟩
  let i₀ := S.max' ⟨0, h0⟩
  have hi₀_mem := S.max'_mem ⟨0, h0⟩
  obtain ⟨hi₀_range, hi₀_le⟩ := Finset.mem_filter.mp hi₀_mem
  have hi₀_le_p : i₀ ≤ p.1.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_range)
  refine ⟨⟨i₀, Finset.mem_range.mp hi₀_range⟩, hi₀_le, ?_⟩
  dsimp only [idxE]; split_ifs with hic
  · by_contra hge
    have hi1_mem : i₀ + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩
    have := S.le_max' (i₀ + 1) hi1_mem
    omega
  · exact ht

private theorem idxE_eq_sum_lengths {M q : ℕ} (p : Fin M × (Fin (2 * M) → Fin (q + 1)))
    (hv : idxValid p) :
    (∑ i : Fin (p.1.1 + 1), (idxB p i.1 - idxA p i.1)) +
      (∑ i : Fin (p.1.1 + 1), (idxE p i.1 - idxB p i.1)) = q := by
  have hsum_single : ∀ n ≤ p.1.1,
      (∑ i ∈ Finset.range (n + 1), ((idxB p i - idxA p i) + (idxE p i - idxB p i))) =
        idxE p n := fun n hn ↦ by
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      have h1 := hv.2.1 0 (Nat.zero_le _)
      have h2 : idxB p 0 ≤ idxE p 0 := (idxA_le_idxB_lt_idxE hv (Nat.zero_le _)).2.le
      rw [hv.1, Nat.sub_zero]; omega
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := hv.2.1 (n + 1) hn
      have hn_lt : n < p.1.1 := by omega
      have hEn : idxE p n = idxA p (n + 1) := by dsimp [idxE]; rw [ite_eq_left hn_lt]
      have h2 : idxB p (n + 1) ≤ idxE p (n + 1) := (idxA_le_idxB_lt_idxE hv hn).2.le
      omega
  have hfin := hsum_single p.1.1 le_rfl
  have hEc : idxE p p.1.1 = q := by dsimp [idxE]; simp
  rw [hEc, Finset.sum_add_distrib] at hfin
  simpa only [Finset.sum_range, Fin.sum_univ_eq_sum_range] using hfin

private noncomputable abbrev sccSegType (a b₀ : ℕ → Sym) (k : ℕ) {M q : ℕ}
    (p : Fin M × (Fin (2 * M) → Fin (q + 1))) (i : Fin (p.1.1 + 1)) : Type :=
  Σ (w : wordFinsetAt (omegaSpace a b₀) k) (w' : wordFinsetAt (omegaSpace a b₀) k),
    {z : Fin ((idxB p i.1 - idxA p i.1) * k) → Sym //
      sameSCC a b₀ k w.1 w'.1 ∧
      ∀ hAB : idxA p i.1 < idxB p i.1,
        (cylSet (omegaSpace a b₀) z).Nonempty ∧
        (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
        cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z}

private noncomputable abbrev segBundleType (a b₀ : ℕ → Sym) (k : ℕ) {M q : ℕ}
    (p : Fin M × (Fin (2 * M) → Fin (q + 1))) : Type :=
  ∀ i : Fin (p.1.1 + 1),
    sccSegType a b₀ k p i × wordFinsetAt (omegaSpace a b₀) k ×
      (Fin (idxE p i.1 - idxB p i.1 - 1) → Fin 2)

private theorem sccSegType_card_le {a b₀ : ℕ → Sym} {Y : Set (ℕ → Sym)}
    (hper : ∀ p ∈ omegaSpace a b₀, (∃ m ≥ 1, shift m p = p) →
      (∀ j : ℕ, shift j p ≠ b₀) → p ∈ Y)
    {k M q q₀ : ℕ} (hk : 1 ≤ k)
    (hq₀ : 1 ≤ q₀ ∧ (∀ m ≥ 1, shift m b₀ = b₀ → shift q₀ b₀ = b₀))
    (p : Fin M × (Fin (2 * M) → Fin (q + 1))) (i : Fin (p.1.1 + 1)) :
    Nat.card (sccSegType a b₀ k p i) ≤
      (wordFinsetAt (omegaSpace a b₀) k).card * (wordFinsetAt (omegaSpace a b₀) k).card *
        ((Dynamics.oneSidedWordSet Y ((idxB p i.1 - idxA p i.1) * k)).ncard + q₀) := by
  let W := wordFinsetAt (omegaSpace a b₀) k
  let L := idxB p i.1 - idxA p i.1
  let B := (Dynamics.oneSidedWordSet Y (L * k)).ncard + q₀
  have hsingle : ∀ w w' : W,
      Nat.card {z : Fin (L * k) → Sym //
        sameSCC a b₀ k w.1 w'.1 ∧
        ∀ hAB : idxA p i.1 < idxB p i.1,
          (cylSet (omegaSpace a b₀) z).Nonempty ∧
          (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
          cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z} ≤ B := by
    intro w w'
    by_cases hAB : idxA p i.1 < idxB p i.1
    · have hL : 1 ≤ L := Nat.sub_pos_of_lt hAB
      by_cases hscc : sameSCC a b₀ k w.1 w'.1
      · let S_sub : Set (Fin (L * k) → Sym) := {z |
          (cylSet (omegaSpace a b₀) z).Nonempty ∧
          (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 hL⟩ = w.1 t) ∧
          cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z}
        have hinj : Function.Injective (fun z : {z : Fin (L * k) → Sym //
            sameSCC a b₀ k w.1 w'.1 ∧
            ∀ hAB : idxA p i.1 < idxB p i.1,
              (cylSet (omegaSpace a b₀) z).Nonempty ∧
              (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
              cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z} ↦
            (⟨z.1, z.2.2 hAB⟩ : S_sub)) := by
          intro z₁ z₂ hz
          exact Subtype.ext (congr_arg (Subtype.val : S_sub → Fin (L * k) → Sym) hz)
        calc Nat.card _
            ≤ Nat.card S_sub := Nat.card_le_card_of_injective _ hinj
          _ = S_sub.ncard := (Set.ncard_def S_sub).symm
          _ ≤ B := sccSeg_card_bound hper hk hL hq₀ w.2 (sameSCC_iff.mp hscc).2
      · have : IsEmpty {z : Fin (L * k) → Sym //
            sameSCC a b₀ k w.1 w'.1 ∧
            ∀ hAB : idxA p i.1 < idxB p i.1,
              (cylSet (omegaSpace a b₀) z).Nonempty ∧
              (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
              cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z} :=
          ⟨fun z ↦ hscc z.2.1⟩
        simp
    · have hL0 : L = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hAB)
      have hmul0 : L * k = 0 := by rw [hL0, zero_mul]
      have hsub_ss : Subsingleton (Fin (L * k) → Sym) :=
        ⟨fun f g ↦ funext fun t ↦ Fin.elim0 ⟨t.1, Nat.lt_of_lt_of_eq t.2 hmul0⟩⟩
      rcases isEmpty_or_nonempty {z : Fin (L * k) → Sym //
          sameSCC a b₀ k w.1 w'.1 ∧
          ∀ hAB : idxA p i.1 < idxB p i.1,
            (cylSet (omegaSpace a b₀) z).Nonempty ∧
            (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
            cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z} with hem | hne
      · simp
      · obtain ⟨z₀⟩ := hne
        rw [Nat.card_of_subsingleton z₀]
        exact hq₀.1.trans (Nat.le_add_left _ _)
  calc Nat.card (sccSegType a b₀ k p i)
      = ∑ w : W, Nat.card (Σ w' : W, {z : Fin (L * k) → Sym //
          sameSCC a b₀ k w.1 w'.1 ∧
          ∀ hAB : idxA p i.1 < idxB p i.1,
            (cylSet (omegaSpace a b₀) z).Nonempty ∧
            (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
            cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z}) := Nat.card_sigma
    _ = ∑ w : W, ∑ w' : W, Nat.card {z : Fin (L * k) → Sym //
          sameSCC a b₀ k w.1 w'.1 ∧
          ∀ hAB : idxA p i.1 < idxB p i.1,
            (cylSet (omegaSpace a b₀) z).Nonempty ∧
            (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
            cylSet (omegaSpace a b₀) w'.1 ⊆ imgInt a b₀ z} :=
        Finset.sum_congr rfl fun w _ ↦ Nat.card_sigma
    _ ≤ ∑ _w : W, ∑ _w' : W, B :=
        Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun w' _ ↦ hsingle w w'
    _ = W.card * W.card * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, ← mul_assoc]

/-! ### 2. Bundle extraction, injectivity, and `symEntropy_eq_of_periodic_subset` -/

private theorem extract_word_bundle {a b₀ : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b₀ 0 = .two)
    {k q M : ℕ} (hq1 : 1 ≤ q) (hM : (wordFinsetAt (omegaSpace a b₀) k).card = M)
    {u : Fin (q * k) → Sym} (hu : u ∈ wordFinsetAt (omegaSpace a b₀) (q * k)) :
    ∃ p : {p : Fin M × (Fin (2 * M) → Fin (q + 1)) // idxValid p},
      ∃ b : segBundleType a b₀ k p.1,
        ∀ i : Fin (p.1.1.1 + 1),
          (b i).1.2.2.1 = subWordAt u (idxA p.1 i.1) (idxB p.1 i.1) (idxB_le_q p.1 i.1) ∧
          (b i).2.1.1 = blockAt u (idxB p.1 i.1)
            ((idxA_le_idxB_lt_idxE p.2 (Nat.lt_succ_iff.mp i.2)).2.trans_le
              (idxE_le_q p.1 i.1)) ∧
          ∀ m : Fin (idxE p.1 i.1 - idxB p.1 i.1 - 1),
            bdryChoices ha0 hb0 (subWordAt u (idxB p.1 i.1) (idxB p.1 i.1 + 1 + m.1)
              (by have := m.2; have := idxE_le_q p.1 i.1; omega)) ((b i).2.2 m) =
            blockAt u (idxB p.1 i.1 + 1 + m.1)
              (by have := m.2; have := idxE_le_q p.1 i.1; omega) := by
  classical
  let X₀ := omegaSpace a b₀
  have hX₀_inv : MapsTo (shift 1) X₀ X₀ := mapsTo_shift_omegaSpace a b₀ 1
  obtain ⟨s, hs_lt, hs_strict, hs_eq⟩ := greedyResets_hits_q (a := a) (b := b₀) hq1 u
  have hs_step : ∀ j (hj : j < s),
      cylSet X₀ (blockAt u (greedyResets a b₀ k q u (j + 1)) (hs_lt (j + 1) (by omega))) ⊆
        imgInt a b₀ (subWordAt u (greedyResets a b₀ k q u j)
          (greedyResets a b₀ k q u (j + 1)) (hs_lt (j + 1) (by omega)).le) := by
    intro j hj
    rcases greedyResets_spec (a := a) (b := b₀) u j with ⟨hqj, _⟩ | ⟨hr', _, hsub, _⟩
    · exact absurd hqj (Nat.ne_of_lt (hs_lt (j + 1) (by omega)))
    · exact hsub
  have hs_min : ∀ j (hj : j ≤ s) (t : ℕ) (ht : t < q),
      greedyResets a b₀ k q u j < t → t < greedyResets a b₀ k q u (j + 1) →
        ¬ (cylSet X₀ (blockAt u t ht) ⊆
          imgInt a b₀ (subWordAt u (greedyResets a b₀ k q u j) t ht.le)) := by
    intro j _ t ht hrt htr1
    rcases greedyResets_spec (a := a) (b := b₀) u j with ⟨_, hno⟩ | ⟨_, _, _, hno⟩
    · exact hno t ht hrt
    · exact hno t ht hrt htr1
  let f : ℕ → Fin k → Sym := fun j ↦
    if h : j ≤ s then blockAt u (greedyResets a b₀ k q u j) (hs_lt j h) else (fun _ ↦ .one)
  have hf_eq : ∀ j (hj : j ≤ s), f j = blockAt u (greedyResets a b₀ k q u j) (hs_lt j hj) :=
    fun j hj ↦ dite_eq_left hj
  have hf_mem : ∀ j ≤ s, f j ∈ wordFinsetAt X₀ k := fun j hj ↦ by
    rw [hf_eq j hj]; exact blockAt_mem_wordFinsetAt hX₀_inv hu _
  have hreach : ∀ i j : ℕ, i ≤ j → j ≤ s →
      Relation.ReflTransGen (reachStep a b₀ k) (f i) (f j) := by
    intro i j hij hj
    rcases hij.eq_or_lt with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · rw [hf_eq i (hij.trans hj), hf_eq j hj]
      exact (scc_interval_chain_imgInt u hu hs_lt hs_strict hs_step hlt hj).2.2
  obtain ⟨c, hcM, p_seq, q_seq, hp0, hpq_le, hqc, hp_succ, hsame_scc, _⟩ :=
    scc_condense_partition f hf_mem hM hreach
  have hr_mono : ∀ i j : ℕ, i ≤ j → j ≤ s →
      greedyResets a b₀ k q u i ≤ greedyResets a b₀ k q u j := fun i j hij hj ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hs_strict i j hlt hj).le
  let g_coords : Fin (2 * M) → Fin (q + 1) := fun t ↦
    if ht : t.1 / 2 ≤ c then
      if t.1 % 2 = 0 then
        ⟨greedyResets a b₀ k q u (p_seq (t.1 / 2)),
          (hs_lt _ ((hpq_le _ ht).1.trans (hpq_le _ ht).2)).trans (Nat.lt_succ_self q)⟩
      else
        ⟨greedyResets a b₀ k q u (q_seq (t.1 / 2)),
          (hs_lt _ (hpq_le _ ht).2).trans (Nat.lt_succ_self q)⟩
    else ⟨0, Nat.zero_lt_succ q⟩
  let p : Fin M × (Fin (2 * M) → Fin (q + 1)) := (⟨c, hcM⟩, g_coords)
  have hidxA : ∀ i (hi : i ≤ c), idxA p i = greedyResets a b₀ k q u (p_seq i) := by
    intro i hi
    dsimp [idxA, p, g_coords]
    rw [dite_eq_left (hi : i ≤ c)]
    have hdiv : (2 * i) / 2 = i := by omega
    have hmod : (2 * i) % 2 = 0 := by omega
    simp only [hdiv, hmod, ↓reduceIte, dite_eq_left hi]
  have hidxB : ∀ i (hi : i ≤ c), idxB p i = greedyResets a b₀ k q u (q_seq i) := by
    intro i hi
    dsimp [idxB, p, g_coords]
    rw [dite_eq_left (hi : i ≤ c)]
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hmod : (2 * i + 1) % 2 = 1 := by omega
    simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, dite_eq_left hi]
  have hv : idxValid p := by
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rw [hidxA 0 (Nat.zero_le _), hp0, greedyResets_zero]
    · rw [hidxA i hi, hidxB i hi]
      exact hr_mono _ _ (hpq_le i hi).1 (hpq_le i hi).2
    · rw [hidxB i hi.le, hidxA (i + 1) hi, hp_succ i hi]
      refine hs_strict (q_seq i) (q_seq i + 1) (Nat.lt_succ_self _) ?_
      rw [← hp_succ i hi]
      exact (hpq_le (i + 1) hi).1.trans (hpq_le (i + 1) hi).2
    · rw [hidxB c le_rfl, hqc]
      exact hs_lt s le_rfl
  have hidxE : ∀ i (hi : i ≤ c), idxE p i = greedyResets a b₀ k q u (q_seq i + 1) := by
    intro i hi
    dsimp [idxE, p]; split_ifs with hic
    · rw [hidxA (i + 1) hic, hp_succ i hic]
    · have : i = c := by omega
      subst this; rw [hqc, hs_eq]
  have hchoose_bdry : ∀ i : Fin (p.1.1 + 1), ∀ m : Fin (idxE p i.1 - idxB p i.1 - 1),
      ∃ choice : Fin 2,
        bdryChoices ha0 hb0 (subWordAt u (idxB p i.1) (idxB p i.1 + 1 + m.1)
          (by have := m.2; have := idxE_le_q p i.1; omega)) choice =
        blockAt u (idxB p i.1 + 1 + m.1) (by have := m.2; have := idxE_le_q p i.1; omega) := by
    intro i m
    have hi_le : i.1 ≤ c := Nat.lt_succ_iff.mp i.2
    let t := idxB p i.1 + 1 + m.1
    have ht_lt_E : t < idxE p i.1 := by dsimp [t]; have := m.2; omega
    have ht_lt : t < q := ht_lt_E.trans_le (idxE_le_q p i.1)
    let v := subWordAt u (idxB p i.1) t ht_lt.le
    have hne_v : (cylSet X₀ v).Nonempty :=
      cylSet_nonempty_iff_mem_wordFinsetAt.mpr (subWordAt_mem_wordFinsetAt hX₀_inv hu _ _)
    have hit : (cylSet X₀ (blockAt u t ht_lt) ∩ imgInt a b₀ v).Nonempty := by
      obtain ⟨x, hx, hxu⟩ :=
        (Dynamics.mem_oneSidedWordSet_iff).mp (mem_wordFinsetAt_iff.mp hu)
      refine ⟨shift (t * k) x, mem_cylSet_iff.mpr
          ⟨shift_eq_iterate_one (t * k) x ▸ hX₀_inv.iterate (t * k) hx,
          funext fun j ↦ ?_⟩, ?_⟩
      · rw [prefixWord_apply, blockAt_apply, shift_apply,
          hxu ⟨t * k + j.1, mul_add_lt_mul ht_lt j.2⟩]
      · rw [mem_imgInt_iff]
        have hpre_eq : prependWord v (shift (t * k) x) = shift (idxB p i.1 * k) x := by
          ext n
          have hBt : idxB p i.1 ≤ t := by dsimp [t]; omega
          have hdiff : (t - idxB p i.1) * k + idxB p i.1 * k = t * k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hBt]
          by_cases hn : n < (t - idxB p i.1) * k
          · rw [prependWord_lt _ _ hn, shift_apply]
            dsimp only [v]; rw [subWordAt_apply]
            exact (hxu ⟨idxB p i.1 * k + n, add_lt_mul_of_sub ht_lt.le hn⟩).symm
          · rw [prependWord_ge _ _ (not_lt.mp hn), shift_apply, shift_apply]
            congr 1; omega
        rw [hpre_eq]
        exact shift_eq_iterate_one (idxB p i.1 * k) x ▸ hX₀_inv.iterate (idxB p i.1 * k) hx
    have hnsub : ¬ (cylSet X₀ (blockAt u t ht_lt) ⊆ imgInt a b₀ v) := by
      have hB := hidxB i.1 hi_le
      have hE := hidxE i.1 hi_le
      have hmin := hs_min (q_seq i.1) (hpq_le i.1 hi_le).2 t ht_lt (by dsimp [t]; omega) (by omega)
      dsimp only [v]
      rwa [imgInt_subWordAt_congr u ht_lt.le ht_lt.le hB rfl]
    exact mem_range_bdryChoices ha0 hb0 hne_v hit hnsub
  choose bdry_map hbdry_spec using hchoose_bdry
  let b : segBundleType a b₀ k p := fun i ↦
    have hi_le : i.1 ≤ c := Nat.lt_succ_iff.mp i.2
    have hAB_le := (idxA_le_idxB_lt_idxE hv hi_le).1
    have hBE_lt := (idxA_le_idxB_lt_idxE hv hi_le).2
    have hBq_lt : idxB p i.1 < q := hBE_lt.trans_le (idxE_le_q p i.1)
    have hAq_lt : idxA p i.1 < q := hAB_le.trans_lt hBq_lt
    let w : wordFinsetAt X₀ k := ⟨blockAt u (idxA p i.1) hAq_lt,
      blockAt_mem_wordFinsetAt hX₀_inv hu hAq_lt⟩
    let w' : wordFinsetAt X₀ k := ⟨blockAt u (idxB p i.1) hBq_lt,
      blockAt_mem_wordFinsetAt hX₀_inv hu hBq_lt⟩
    let z := subWordAt u (idxA p i.1) (idxB p i.1) hBq_lt.le
    have hscc_i : sameSCC a b₀ k w.1 w'.1 := by
      have h := hsame_scc i.1 hi_le
      rw [hf_eq _ ((hpq_le i.1 hi_le).1.trans (hpq_le i.1 hi_le).2),
        hf_eq _ (hpq_le i.1 hi_le).2] at h
      dsimp only [w, w']
      rw [blockAt_congr u hAq_lt _ (hidxA i.1 hi_le),
        blockAt_congr u hBq_lt _ (hidxB i.1 hi_le)]
      exact h
    have himp_i : ∀ hAB : idxA p i.1 < idxB p i.1,
        (cylSet X₀ z).Nonempty ∧
        (∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t) ∧
        cylSet X₀ w'.1 ⊆ imgInt a b₀ z := fun hAB ↦ by
      have hne_z : (cylSet X₀ z).Nonempty :=
        cylSet_nonempty_iff_mem_wordFinsetAt.mpr (subWordAt_mem_wordFinsetAt hX₀_inv hu _ _)
      have hpref_z : ∀ t : Fin k, z ⟨t.1, lt_mul_of_lt t.2 (Nat.sub_pos_of_lt hAB)⟩ = w.1 t :=
        fun t ↦ by dsimp only [z, w]; rw [subWordAt_apply, blockAt_apply]
      have hp_lt_q : p_seq i.1 < q_seq i.1 := by
        by_contra hge
        have heq_pq : p_seq i.1 = q_seq i.1 := le_antisymm (hpq_le i.1 hi_le).1 (not_lt.mp hge)
        rw [hidxA i.1 hi_le, hidxB i.1 hi_le, heq_pq] at hAB
        exact lt_irrefl _ hAB
      have hchain := (scc_interval_chain_imgInt u hu hs_lt hs_strict hs_step hp_lt_q
        (hpq_le i.1 hi_le).2).2.1
      refine ⟨hne_z, hpref_z, ?_⟩
      dsimp only [w', z]
      rw [blockAt_congr u hBq_lt _ (hidxB i.1 hi_le),
        imgInt_subWordAt_congr u hBq_lt.le _ (hidxA i.1 hi_le) (hidxB i.1 hi_le)]
      exact hchain
    (⟨w, w', z, hscc_i, himp_i⟩, w', bdry_map i)
  refine ⟨⟨p, hv⟩, b, fun i ↦ ⟨rfl, rfl, fun m ↦ hbdry_spec i m⟩⟩

private theorem word_eq_of_bundle_eq {a b₀ : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b₀ 0 = .two)
    {k q M : ℕ} (hk : 1 ≤ k) {p₁ p₂ : Fin M × (Fin (2 * M) → Fin (q + 1))}
    (hv₁ : idxValid p₁) (hp_eq : p₁ = p₂)
    {b₁ : segBundleType a b₀ k p₁} {b₂ : segBundleType a b₀ k p₂} (hb_eq : HEq b₁ b₂)
    {u₁ u₂ : Fin (q * k) → Sym}
    (hu₁ : ∀ i : Fin (p₁.1.1 + 1),
      (b₁ i).1.2.2.1 = subWordAt u₁ (idxA p₁ i.1) (idxB p₁ i.1) (idxB_le_q p₁ i.1) ∧
      (b₁ i).2.1.1 = blockAt u₁ (idxB p₁ i.1)
        ((idxA_le_idxB_lt_idxE hv₁ (Nat.lt_succ_iff.mp i.2)).2.trans_le (idxE_le_q p₁ i.1)) ∧
      ∀ m : Fin (idxE p₁ i.1 - idxB p₁ i.1 - 1),
        bdryChoices ha0 hb0 (subWordAt u₁ (idxB p₁ i.1) (idxB p₁ i.1 + 1 + m.1)
          (by have := m.2; have := idxE_le_q p₁ i.1; omega)) ((b₁ i).2.2 m) =
        blockAt u₁ (idxB p₁ i.1 + 1 + m.1)
          (by have := m.2; have := idxE_le_q p₁ i.1; omega))
    (hu₂ : ∀ i : Fin (p₂.1.1 + 1),
      (b₂ i).1.2.2.1 = subWordAt u₂ (idxA p₂ i.1) (idxB p₂ i.1) (idxB_le_q p₂ i.1) ∧
      (b₂ i).2.1.1 = blockAt u₂ (idxB p₂ i.1)
        ((idxA_le_idxB_lt_idxE (hp_eq ▸ hv₁) (Nat.lt_succ_iff.mp i.2)).2.trans_le
          (idxE_le_q p₂ i.1)) ∧
      ∀ m : Fin (idxE p₂ i.1 - idxB p₂ i.1 - 1),
        bdryChoices ha0 hb0 (subWordAt u₂ (idxB p₂ i.1) (idxB p₂ i.1 + 1 + m.1)
          (by have := m.2; have := idxE_le_q p₂ i.1; omega)) ((b₂ i).2.2 m) =
        blockAt u₂ (idxB p₂ i.1 + 1 + m.1)
          (by have := m.2; have := idxE_le_q p₂ i.1; omega)) :
    u₁ = u₂ := by
  subst hp_eq
  cases eq_of_heq hb_eq
  have hblk_seg : ∀ i : Fin (p₁.1.1 + 1), ∀ m : ℕ,
      (hm : m < idxE p₁ i.1 - idxB p₁ i.1) →
      blockAt u₁ (idxB p₁ i.1 + m)
        (by have := idxE_le_q p₁ i.1; omega) =
      blockAt u₂ (idxB p₁ i.1 + m)
        (by have := idxE_le_q p₁ i.1; omega) := by
    intro i m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        have h1 := (hu₁ i).2.1
        have h2 := (hu₂ i).2.1
        simpa only [Nat.add_zero] using h1.symm.trans h2
      | succ m =>
        let t := idxB p₁ i.1 + 1 + m
        have hm_sub : m < idxE p₁ i.1 - idxB p₁ i.1 - 1 := by omega
        have ht_le : t ≤ q := by dsimp [t]; have := idxE_le_q p₁ i.1; omega
        have hsub_eq : subWordAt u₁ (idxB p₁ i.1) t ht_le =
            subWordAt u₂ (idxB p₁ i.1) t ht_le := by
          ext j
          have hm_eq : t - idxB p₁ i.1 = m + 1 := by dsimp [t]; omega
          have hj_lt : j.1 < (m + 1) * k := j.2.trans_eq (by rw [hm_eq])
          let d := j.1 / k
          let r := j.1 % k
          have hd_lt : d < m + 1 := Nat.div_lt_of_lt_mul (hj_lt.trans_eq (Nat.mul_comm _ _))
          have hr_lt : r < k := Nat.mod_lt _ hk
          have hj_split : j.1 = d * k + r :=
            (Nat.div_add_mod j.1 k).symm.trans (by rw [Nat.mul_comm])
          have hblk_d := ih d hd_lt (by omega)
          have hcomp := congr_fun hblk_d ⟨r, hr_lt⟩
          rw [blockAt_apply, blockAt_apply] at hcomp
          rw [subWordAt_apply, subWordAt_apply]
          have hidx_eq : idxB p₁ i.1 * k + j.1 = (idxB p₁ i.1 + d) * k + r := by
            rw [hj_split, Nat.add_mul, add_assoc]
          convert hcomp using 2 <;> exact Fin.ext hidx_eq
        have h1 := (hu₁ i).2.2 ⟨m, hm_sub⟩
        have h2 := (hu₂ i).2.2 ⟨m, hm_sub⟩
        have heq_t : idxB p₁ i.1 + 1 + m = idxB p₁ i.1 + (m + 1) := by omega
        calc blockAt u₁ (idxB p₁ i.1 + (m + 1)) _
            = blockAt u₁ (idxB p₁ i.1 + 1 + m) _ := blockAt_congr u₁ _ _ heq_t.symm
          _ = bdryChoices ha0 hb0 (subWordAt u₁ (idxB p₁ i.1) t ht_le)
                ((b₁ i).2.2 ⟨m, hm_sub⟩) := h1.symm
          _ = bdryChoices ha0 hb0 (subWordAt u₂ (idxB p₁ i.1) t ht_le)
                ((b₁ i).2.2 ⟨m, hm_sub⟩) := by rw [hsub_eq]
          _ = blockAt u₂ (idxB p₁ i.1 + 1 + m) _ := h2
          _ = blockAt u₂ (idxB p₁ i.1 + (m + 1)) _ := blockAt_congr u₂ _ _ heq_t
  ext j
  have hqk : 0 < q * k := lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_right hqk
  let t := j.1 / k
  let r := j.1 % k
  have ht_lt_q : t < q := Nat.div_lt_of_lt_mul (j.2.trans_eq (Nat.mul_comm _ _))
  have hr_lt_k : r < k := Nat.mod_lt _ hk
  have hj_split : j.1 = t * k + r := (Nat.div_add_mod j.1 k).symm.trans (by rw [Nat.mul_comm])
  obtain ⟨i, hiA, hiE⟩ := exists_idx_interval_of_lt_q hv₁ ht_lt_q
  have hi_le : i.1 ≤ p₁.1.1 := Nat.lt_succ_iff.mp i.2
  have hB_lt_E := (idxA_le_idxB_lt_idxE hv₁ hi_le).2
  by_cases htB : t < idxB p₁ i.1
  · have hz_eq := (hu₁ i).1.symm.trans (hu₂ i).1
    have hidx_lt : (t - idxA p₁ i.1) * k + r < (idxB p₁ i.1 - idxA p₁ i.1) * k :=
      mul_add_lt_mul (by omega) hr_lt_k
    have hcomp := congr_fun hz_eq ⟨(t - idxA p₁ i.1) * k + r, hidx_lt⟩
    rw [subWordAt_apply, subWordAt_apply] at hcomp
    have hj_eq : idxA p₁ i.1 * k + ((t - idxA p₁ i.1) * k + r) = j.1 := by
      calc idxA p₁ i.1 * k + ((t - idxA p₁ i.1) * k + r)
          = (idxA p₁ i.1 + (t - idxA p₁ i.1)) * k + r := by rw [Nat.add_mul, add_assoc]
        _ = t * k + r := by rw [Nat.add_sub_of_le hiA]
        _ = j.1 := hj_split.symm
    convert hcomp using 2 <;> exact Fin.ext hj_eq.symm
  · have hBt : idxB p₁ i.1 ≤ t := not_lt.mp htB
    have hblk := hblk_seg i (t - idxB p₁ i.1) (by omega)
    have hcomp := congr_fun hblk ⟨r, hr_lt_k⟩
    rw [blockAt_apply, blockAt_apply] at hcomp
    have hj_eq : (idxB p₁ i.1 + (t - idxB p₁ i.1)) * k + r = j.1 := by
      rw [Nat.add_sub_of_le hBt, ← hj_split]
    convert hcomp using 2 <;> exact Fin.ext hj_eq.symm

private theorem real_card_sigma_le {α : Type*} [Finite α] {β : α → Type*}
    [∀ a, Finite (β a)] {B : ℝ} (hB : ∀ a, (Nat.card (β a) : ℝ) ≤ B) :
    (Nat.card (Σ a, β a) : ℝ) ≤ (Nat.card α : ℝ) * B := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.cast_sum]
  calc ∑ a : α, (Nat.card (β a) : ℝ)
      ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ ↦ hB a
    _ = (Nat.card α : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]

private theorem omegaSpace_wordCount_le_of_periodic_subset
    {a b₀ : ℕ → Sym} {Y : Set (ℕ → Sym)}
    (ha0 : a 0 = .one) (hb0 : b₀ 0 = .two)
    (hper : ∀ p ∈ omegaSpace a b₀, (∃ m ≥ 1, shift m p = p) →
      (∀ j : ℕ, shift j p ≠ b₀) → p ∈ Y)
    {k M q₀ : ℕ} (hk1 : 1 ≤ k)
    (hM : (wordFinsetAt (omegaSpace a b₀) k).card = M) (hM_pos : 1 ≤ M)
    (hq₀_pos : 1 ≤ q₀) (hq₀_spec : ∀ m ≥ 1, shift m b₀ = b₀ → shift q₀ b₀ = b₀)
    {R : ℝ} (hR : 0 ≤ R)
    (hY_word_Lk : ∀ L : ℕ, ((Dynamics.oneSidedWordSet Y (L * k)).ncard : ℝ) ≤
      Real.exp (((L * k : ℕ) : ℝ) * R))
    (q : ℕ) (hq1 : 1 ≤ q) :
    ((Dynamics.oneSidedWordSet (omegaSpace a b₀) (q * k)).ncard : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M) * ((q : ℝ) + 1) ^ (2 * M) *
        (2 : ℝ) ^ q * Real.exp (((q * k : ℕ) : ℝ) * R) := by
  classical
  let X₀ := omegaSpace a b₀
  rw [← card_wordFinsetAt (q * k)]
  let Idx := Fin M × (Fin (2 * M) → Fin (q + 1))
  let VIdx := {p : Idx // idxValid p}
  let Target := Σ p : VIdx, segBundleType a b₀ k p.1
  have hpack : ∀ u : wordFinsetAt X₀ (q * k),
      ∃ target : Target,
        ∀ i : Fin (target.1.1.1.1 + 1),
          (target.2 i).1.2.2.1 = subWordAt u.1 (idxA target.1.1 i.1) (idxB target.1.1 i.1)
            (idxB_le_q target.1.1 i.1) ∧
          (target.2 i).2.1.1 = blockAt u.1 (idxB target.1.1 i.1)
            ((idxA_le_idxB_lt_idxE target.1.2 (Nat.lt_succ_iff.mp i.2)).2.trans_le
              (idxE_le_q target.1.1 i.1)) ∧
          ∀ m : Fin (idxE target.1.1 i.1 - idxB target.1.1 i.1 - 1),
            bdryChoices ha0 hb0 (subWordAt u.1 (idxB target.1.1 i.1)
              (idxB target.1.1 i.1 + 1 + m.1)
              (by have := m.2; have := idxE_le_q target.1.1 i.1; omega)) ((target.2 i).2.2 m) =
            blockAt u.1 (idxB target.1.1 i.1 + 1 + m.1)
              (by have := m.2; have := idxE_le_q target.1.1 i.1; omega) := fun u ↦ by
    obtain ⟨p, b, hb⟩ := extract_word_bundle ha0 hb0 hq1 hM u.2
    exact ⟨⟨p, b⟩, hb⟩
  choose pack hpack_spec using hpack
  have hinj : Function.Injective pack := by
    intro u₁ u₂ heq
    have hp_sub : (pack u₁).1 = (pack u₂).1 := congr_arg Sigma.fst heq
    have hp : (pack u₁).1.1 = (pack u₂).1.1 := congr_arg Subtype.val hp_sub
    have hb : HEq (pack u₁).2 (pack u₂).2 := (Sigma.ext_iff.mp heq).2
    exact Subtype.ext (word_eq_of_bundle_eq ha0 hb0 hk1 (pack u₁).1.2 hp hb
      (hpack_spec u₁) (hpack_spec u₂))
  have hcard_le : (wordFinsetAt X₀ (q * k)).card ≤ Nat.card Target := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective pack hinj
  have hbundle_bound : ∀ p : VIdx,
      (Nat.card (segBundleType a b₀ k p.1) : ℝ) ≤
        ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M * (2 : ℝ) ^ q *
          Real.exp (((q * k : ℕ) : ℝ) * R) := fun ⟨p, hv⟩ ↦ by
    let c1 := p.1.1 + 1
    have hc1_le : c1 ≤ M := p.1.2
    let L_of : Fin c1 → ℕ := fun i ↦ idxB p i.1 - idxA p i.1
    let D_of : Fin c1 → ℕ := fun i ↦ idxE p i.1 - idxB p i.1
    have hcard_pi : (Nat.card (segBundleType a b₀ k p) : ℝ) =
        ∏ i : Fin c1,
          ((Nat.card (sccSegType a b₀ k p i) : ℝ) *
            ((M : ℝ) * (2 : ℝ) ^ (D_of i - 1))) := by
      dsimp only [segBundleType]
      rw [Nat.card_pi]
      push_cast
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_finsetCard,
        Nat.card_fun, Nat.card_fin, Nat.card_fin, hM]
      push_cast; ring
    have hterm_le : ∀ i : Fin c1,
        (Nat.card (sccSegType a b₀ k p i) : ℝ) *
          ((M : ℝ) * (2 : ℝ) ^ (D_of i - 1)) ≤
          ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) * (2 : ℝ) ^ (D_of i) *
            Real.exp (((L_of i * k : ℕ) : ℝ) * R) := fun i ↦ by
      have hscc_nat := sccSegType_card_le hper hk1 ⟨hq₀_pos, hq₀_spec⟩ p i
      rw [hM] at hscc_nat
      have hscc_r : (Nat.card (sccSegType a b₀ k p i) : ℝ) ≤
          (M : ℝ) ^ 2 * (1 + (q₀ : ℝ)) *
            Real.exp (((L_of i * k : ℕ) : ℝ) * R) := by
        have hexp_ge1 : 1 ≤ Real.exp (((L_of i * k : ℕ) : ℝ) * R) :=
          Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hR)
        have hcard_r : (Nat.card (sccSegType a b₀ k p i) : ℝ) ≤
            (M : ℝ) * (M : ℝ) * (((Dynamics.oneSidedWordSet Y (L_of i * k)).ncard : ℝ) +
              (q₀ : ℝ)) := by
          exact_mod_cast hscc_nat
        calc (Nat.card (sccSegType a b₀ k p i) : ℝ)
            ≤ (M : ℝ) * (M : ℝ) *
                (Real.exp (((L_of i * k : ℕ) : ℝ) * R) +
                  (q₀ : ℝ) * Real.exp (((L_of i * k : ℕ) : ℝ) * R)) := by
              refine hcard_r.trans ?_
              gcongr
              · exact hY_word_Lk (L_of i)
              · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hexp_ge1
          _ = (M : ℝ) ^ 2 * (1 + (q₀ : ℝ)) * Real.exp (((L_of i * k : ℕ) : ℝ) * R) := by ring
      have hpow2 : (2 : ℝ) ^ (D_of i - 1) ≤ (2 : ℝ) ^ (D_of i) :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1)
      calc (Nat.card (sccSegType a b₀ k p i) : ℝ) * ((M : ℝ) * (2 : ℝ) ^ (D_of i - 1))
          ≤ ((M : ℝ) ^ 2 * (1 + (q₀ : ℝ)) * Real.exp (((L_of i * k : ℕ) : ℝ) * R)) *
              ((M : ℝ) * (2 : ℝ) ^ (D_of i)) := by gcongr
        _ = ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) * (2 : ℝ) ^ (D_of i) *
              Real.exp (((L_of i * k : ℕ) : ℝ) * R) := by ring
    have hprod_le : (Nat.card (segBundleType a b₀ k p) : ℝ) ≤
        ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ c1 *
          ((2 : ℝ) ^ (∑ i : Fin c1, D_of i)) *
          Real.exp ((((∑ i : Fin c1, L_of i) * k : ℕ) : ℝ) * R) := by
      rw [hcard_pi]
      have hprod_finset : ∀ s : Finset (Fin c1),
          ∏ i ∈ s, ((Nat.card (sccSegType a b₀ k p i) : ℝ) *
            ((M : ℝ) * (2 : ℝ) ^ (D_of i - 1))) ≤
          ∏ i ∈ s, (((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) * (2 : ℝ) ^ (D_of i) *
            Real.exp (((L_of i * k : ℕ) : ℝ) * R)) := fun s ↦ by
        refine Finset.induction_on s (by simp) fun a s has ih ↦ ?_
        simp only [Finset.prod_insert has]
        exact mul_le_mul (hterm_le a) ih (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)
      calc ∏ i : Fin c1, ((Nat.card (sccSegType a b₀ k p i) : ℝ) *
              ((M : ℝ) * (2 : ℝ) ^ (D_of i - 1)))
          ≤ ∏ i : Fin c1, (((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) * (2 : ℝ) ^ (D_of i) *
              Real.exp (((L_of i * k : ℕ) : ℝ) * R)) :=
            hprod_finset Finset.univ
        _ = ((∏ _i : Fin c1, ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ)))) *
              (∏ i : Fin c1, (2 : ℝ) ^ (D_of i))) *
              (∏ i : Fin c1, Real.exp (((L_of i * k : ℕ) : ℝ) * R)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ c1 *
              ((2 : ℝ) ^ (∑ i : Fin c1, D_of i)) *
              Real.exp ((((∑ i : Fin c1, L_of i) * k : ℕ) : ℝ) * R) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
            congr 2; rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast; ring
    have hsum_eq := idxE_eq_sum_lengths p hv
    have hL_sum_le : ∑ i : Fin c1, L_of i ≤ q := by
      change ∑ i : Fin (p.1.1 + 1), (idxB p i.1 - idxA p i.1) ≤ q; omega
    have hD_sum_le : ∑ i : Fin c1, D_of i ≤ q := by
      change ∑ i : Fin (p.1.1 + 1), (idxE p i.1 - idxB p i.1) ≤ q; omega
    have hbase_ge1 : 1 ≤ (M : ℝ) ^ 3 * (1 + (q₀ : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
      have hq01 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀_pos
      have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hM1
      nlinarith
    calc (Nat.card (segBundleType a b₀ k p) : ℝ)
        ≤ ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ c1 * ((2 : ℝ) ^ (∑ i : Fin c1, D_of i)) *
            Real.exp ((((∑ i : Fin c1, L_of i) * k : ℕ) : ℝ) * R) := hprod_le
      _ ≤ ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M * (2 : ℝ) ^ q *
            Real.exp (((q * k : ℕ) : ℝ) * R) :=
          mul_le_mul
            (mul_le_mul (pow_le_pow_right₀ hbase_ge1 hc1_le)
              (pow_le_pow_right₀ (by norm_num) hD_sum_le) (by positivity) (by positivity))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.mul_le_mul_right k hL_sum_le)) hR))
            (by positivity) (by positivity)
  have hVIdx_card : (Nat.card VIdx : ℝ) ≤ (M : ℝ) * ((q : ℝ) + 1) ^ (2 * M) := by
    have hle_nat : Nat.card VIdx ≤ Nat.card Idx :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hidx_card : (Nat.card Idx : ℝ) = (M : ℝ) * ((q : ℝ) + 1) ^ (2 * M) := by
      dsimp only [Idx]
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      push_cast; rfl
    exact (Nat.cast_le.mpr hle_nat).trans_eq hidx_card
  have htarget_le := real_card_sigma_le hbundle_bound
  calc ((wordFinsetAt X₀ (q * k)).card : ℝ)
      ≤ (Nat.card Target : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (Nat.card VIdx : ℝ) * (((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M * (2 : ℝ) ^ q *
          Real.exp (((q * k : ℕ) : ℝ) * R)) := htarget_le
    _ ≤ ((M : ℝ) * ((q : ℝ) + 1) ^ (2 * M)) *
          (((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M * (2 : ℝ) ^ q *
            Real.exp (((q * k : ℕ) : ℝ) * R)) := by gcongr
    _ = ((M : ℝ) * ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M) * ((q : ℝ) + 1) ^ (2 * M) *
          (2 : ℝ) ^ q * Real.exp (((q * k : ℕ) : ℝ) * R) := by ring

/-- Elementary periodic-point entropy lemma: if a nonempty closed shift-invariant subset $Y$ of
`omegaSpace a b₀` ($a(0) = 1$, $b_0(0) = 2$) contains every periodic sequence in
`omegaSpace a b₀` whose forward orbit avoids $b_0$, then
`symEntropy Y = symEntropy (omegaSpace a b₀)`. -/
theorem symEntropy_eq_of_periodic_subset {a b₀ : ℕ → Sym} {Y : Set (ℕ → Sym)}
    (ha0 : a 0 = .one) (hb0 : b₀ 0 = .two) (_hY_cl : IsClosed Y)
    (hY_inv : MapsTo (shift 1) Y Y) (hY_sub : Y ⊆ omegaSpace a b₀) (hY_ne : Y.Nonempty)
    (hper : ∀ p ∈ omegaSpace a b₀, (∃ m ≥ 1, shift m p = p) →
      (∀ j : ℕ, shift j p ≠ b₀) → p ∈ Y) :
    symEntropy Y = symEntropy (omegaSpace a b₀) := by
  classical
  let X₀ := omegaSpace a b₀
  have hX₀_ne : X₀.Nonempty := omegaSpace_nonempty a b₀
  have hX₀_inv : MapsTo (shift 1) X₀ X₀ := mapsTo_shift_omegaSpace a b₀ 1
  have hle : symEntropy Y ≤ symEntropy X₀ := symEntropy_mono hY_sub
  refine le_antisymm hle (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  let δ' := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  let hY := symEntropy Y
  have hhY_nonneg : 0 ≤ hY := symEntropy_nonneg hY_ne
  have hY_inf : symEntropy Y < hY + δ' := by dsimp [hY]; linarith
  rw [symEntropy_eq_sInf hY_ne hY_inv] at hY_inf
  obtain ⟨_, ⟨m₀, hm₀1, rfl⟩, hm₀_lt⟩ := exists_lt_of_csInf_lt
    ((Set.nonempty_Ici (a := (1 : ℕ))).image _) hY_inf
  have hm₀_real_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀1
  obtain ⟨_, hm₀_exp⟩ := Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hY_ne m₀
  have hY_word_m₀ : ((Dynamics.oneSidedWordSet Y m₀).ncard : ℝ) ≤
      Real.exp ((m₀ : ℝ) * (hY + δ')) := by
    rw [← hm₀_exp, Real.exp_le_exp]
    exact (div_lt_iff₀ hm₀_real_pos).mp hm₀_lt |>.le.trans_eq (mul_comm _ _)
  have hY_inv_one : MapsTo Dynamics.oneSidedShift Y Y := by
    rwa [Dynamics.oneSidedShift_eq_fullShift]
  have hY_word_mult : ∀ N : ℕ, ((Dynamics.oneSidedWordSet Y (N * m₀)).ncard : ℝ) ≤
      Real.exp ((N * m₀ : ℕ) * (hY + δ')) := fun N ↦ by
    induction N with
    | zero =>
      rw [zero_mul, Dynamics.ncard_oneSidedWordSet_zero hY_ne]; simp
    | succ N ih =>
      rw [Nat.succ_mul]
      have hsub := Nat.cast_le (α := ℝ).mpr (Dynamics.ncard_oneSidedWordSet_add_le hY_inv_one
        (N * m₀) m₀)
      rw [Nat.cast_mul] at hsub
      have hmul := mul_le_mul ih hY_word_m₀ (by positivity) (by positivity)
      refine hsub.trans (hmul.trans_eq ?_)
      rw [← Real.exp_add]; congr 1; push_cast; ring
  obtain ⟨t, ht⟩ := exists_nat_gt (Real.log 2 / ((m₀ : ℝ) * δ'))
  let t₁ := max 1 t
  have ht₁1 : 1 ≤ t₁ := le_max_left 1 t
  let k := t₁ * m₀
  have hk1 : 1 ≤ k := Nat.mul_le_mul ht₁1 hm₀1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hlog2_k : Real.log 2 / (k : ℝ) < δ' := by
    rw [div_lt_iff₀ hk_pos]
    have hlt_t : Real.log 2 < (t : ℝ) * ((m₀ : ℝ) * δ') :=
      (div_lt_iff₀ (mul_pos hm₀_real_pos hδ')).mp ht
    have hmul_le : (t : ℝ) * ((m₀ : ℝ) * δ') ≤ (t₁ : ℝ) * ((m₀ : ℝ) * δ') :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right 1 t)) (mul_pos hm₀_real_pos hδ').le
    calc Real.log 2 < (t₁ : ℝ) * ((m₀ : ℝ) * δ') := hlt_t.trans_le hmul_le
      _ = δ' * (k : ℝ) := by dsimp [k]; push_cast; ring
  have hY_word_Lk : ∀ L : ℕ, ((Dynamics.oneSidedWordSet Y (L * k)).ncard : ℝ) ≤
      Real.exp (((L * k : ℕ) : ℝ) * (hY + δ')) := fun L ↦ by
    have heq : L * k = (L * t₁) * m₀ := by dsimp [k]; ring
    rw [heq]; exact hY_word_mult (L * t₁)
  let W := wordFinsetAt X₀ k
  let M := W.card
  have hM_pos : 1 ≤ M := Finset.card_pos.mpr
    ⟨prefixWord eZero k, cylSet_nonempty_iff_mem_wordFinsetAt.mp
      ⟨eZero, mem_cylSet_iff.mpr ⟨eZero_mem_omegaSpace a b₀, rfl⟩⟩⟩
  have hq₀_exists : ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ m ≥ 1, shift m b₀ = b₀ → shift q₀ b₀ = b₀ := by
    by_cases hper_b : ∃ q : ℕ, 1 ≤ q ∧ shift q b₀ = b₀
    · obtain ⟨q, hq1, hq⟩ := hper_b; exact ⟨q, hq1, fun _ _ _ ↦ hq⟩
    · exact ⟨1, le_rfl, fun m hm hbad ↦ (hper_b ⟨m, hm, hbad⟩).elim⟩
  obtain ⟨q₀, hq₀_pos, hq₀_spec⟩ := hq₀_exists
  let C_const : ℝ := (M : ℝ) * ((M : ℝ) ^ 3 * (1 + (q₀ : ℝ))) ^ M
  have hC_pos : 0 < C_const := by positivity
  let ε₀ := δ' - Real.log 2 / (k : ℝ)
  have hε₀_pos : 0 < ε₀ := sub_pos.mpr hlog2_k
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (max 0 (Real.log C_const) / (k * (ε₀ / 2)))
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (6 * (M : ℝ) / ((k : ℝ) * (ε₀ / 2)))
  let K := max 1 (max K₁ K₂)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  let q := K * K
  have hq1 : 1 ≤ q := Nat.mul_le_mul hK1 hK1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hbound_q : ((Dynamics.oneSidedWordSet X₀ (q * k)).ncard : ℝ) ≤
      C_const * ((q : ℝ) + 1) ^ (2 * M) * (2 : ℝ) ^ q *
        Real.exp (((q * k : ℕ) : ℝ) * (hY + δ')) :=
    omegaSpace_wordCount_le_of_periodic_subset ha0 hb0 hper hk1 rfl hM_pos hq₀_pos hq₀_spec
      (add_nonneg hhY_nonneg hδ'.le) hY_word_Lk q hq1
  have hlog_q1 : Real.log ((q : ℝ) + 1) ≤ 3 * (K : ℝ) := by
    have hq_le : (q : ℝ) + 1 ≤ 2 * (K : ℝ) ^ 2 := by
      have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
      have hKK : (q : ℝ) = (K : ℝ) ^ 2 := by dsimp [q]; push_cast; ring
      nlinarith
    have h2K_pos : 0 < 2 * (K : ℝ) ^ 2 := by positivity
    calc Real.log ((q : ℝ) + 1)
        ≤ Real.log (2 * (K : ℝ) ^ 2) := Real.log_le_log (by positivity) hq_le
      _ = Real.log 2 + 2 * Real.log (K : ℝ) := by
          rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hK_pos.ne'), Real.log_pow]; push_cast; ring
      _ ≤ (2 - 1) + 2 * ((K : ℝ) - 1) := by
          gcongr
          · exact Real.log_le_sub_one_of_pos zero_lt_two
          · exact Real.log_le_sub_one_of_pos hK_pos
      _ ≤ 3 * (K : ℝ) := by linarith
  have hlog_C_term : Real.log C_const / ((q : ℝ) * (k : ℝ)) < ε₀ / 2 := by
    have hK_gt : max 0 (Real.log C_const) / (k * (ε₀ / 2)) < K :=
      hK₁.trans_le (Nat.cast_le.mpr (le_max_left K₁ K₂ |>.trans (le_max_right 1 _)))
    have hle_K : max 0 (Real.log C_const) < (K : ℝ) * (k * (ε₀ / 2)) :=
      (div_lt_iff₀ (by positivity)).mp hK_gt
    have hle_q : Real.log C_const < (q : ℝ) * (k * (ε₀ / 2)) := by
      have hK_le_q : (K : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right K hK1
      calc Real.log C_const ≤ max 0 (Real.log C_const) := le_max_right _ _
        _ < (K : ℝ) * (k * (ε₀ / 2)) := hle_K
        _ ≤ (q : ℝ) * (k * (ε₀ / 2)) := mul_le_mul_of_nonneg_right hK_le_q (by positivity)
    rw [div_lt_iff₀ (mul_pos hq_pos hk_pos)]
    linarith
  have hlog_M_term : (2 * (M : ℝ)) * Real.log ((q : ℝ) + 1) / ((q : ℝ) * (k : ℝ)) < ε₀ / 2 := by
    have hK_gt : 6 * (M : ℝ) / ((k : ℝ) * (ε₀ / 2)) < K :=
      hK₂.trans_le (Nat.cast_le.mpr (le_max_right K₁ K₂ |>.trans (le_max_right 1 _)))
    have h6M_lt : 6 * (M : ℝ) < (K : ℝ) * ((k : ℝ) * (ε₀ / 2)) :=
      (div_lt_iff₀ (by positivity)).mp hK_gt
    have hnum_le : (2 * (M : ℝ)) * Real.log ((q : ℝ) + 1) ≤ 6 * (M : ℝ) * (K : ℝ) := by
      calc (2 * (M : ℝ)) * Real.log ((q : ℝ) + 1)
          ≤ (2 * (M : ℝ)) * (3 * (K : ℝ)) := mul_le_mul_of_nonneg_left hlog_q1 (by positivity)
        _ = 6 * (M : ℝ) * (K : ℝ) := by ring
    have h6MK_lt : 6 * (M : ℝ) * (K : ℝ) < (ε₀ / 2) * ((q : ℝ) * (k : ℝ)) := by
      have hq_eq : (q : ℝ) = (K : ℝ) * (K : ℝ) := by dsimp [q]; push_cast; ring
      calc 6 * (M : ℝ) * (K : ℝ)
          < ((K : ℝ) * ((k : ℝ) * (ε₀ / 2))) * (K : ℝ) :=
            mul_lt_mul_of_pos_right h6M_lt hK_pos
        _ = (ε₀ / 2) * ((q : ℝ) * (k : ℝ)) := by rw [hq_eq]; ring
    exact (div_lt_iff₀ (mul_pos hq_pos hk_pos)).mpr (hnum_le.trans_lt h6MK_lt)
  have hsym_le : symEntropy X₀ ≤
      Dynamics.oneSidedLogWordSeq X₀ (q * k) / ((q * k : ℕ) : ℝ) := by
    rw [symEntropy_eq_sInf hX₀_ne hX₀_inv]
    refine csInf_le ⟨0, ?_⟩ ⟨q * k, mem_Ici.mpr (Nat.mul_pos hq1 hk1), rfl⟩
    rintro _ ⟨n, hn1, rfl⟩
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
      (Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX₀_ne n).1)) (Nat.cast_nonneg n)
  obtain ⟨hX₀_card_ge1, hX₀_exp⟩ := Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX₀_ne (q * k)
  have hX₀_card_pos : (0 : ℝ) < ((Dynamics.oneSidedWordSet X₀ (q * k)).ncard : ℝ) :=
    Nat.cast_pos.mpr hX₀_card_ge1
  have hlog_bound := Real.log_le_log hX₀_card_pos hbound_q
  rw [← hX₀_exp, Real.log_exp] at hlog_bound
  have hrhs_eq :
      Real.log (C_const * ((q : ℝ) + 1) ^ (2 * M) * (2 : ℝ) ^ q *
        Real.exp (((q * k : ℕ) : ℝ) * (hY + δ'))) =
      Real.log C_const + (2 * (M : ℝ)) * Real.log ((q : ℝ) + 1) +
        (q : ℝ) * Real.log 2 + ((q * k : ℕ) : ℝ) * (hY + δ') := by
    have h1 : C_const * ((q : ℝ) + 1) ^ (2 * M) * (2 : ℝ) ^ q ≠ 0 := by positivity
    have h2 : Real.exp (((q * k : ℕ) : ℝ) * (hY + δ')) ≠ 0 := Real.exp_ne_zero _
    rw [Real.log_mul h1 h2, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast; ring
  rw [hrhs_eq] at hlog_bound
  have hqk_pos : (0 : ℝ) < ((q * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq1 hk1)
  have hdiv_bound := div_le_div_of_nonneg_right hlog_bound hqk_pos.le
  have hsplit_div :
      (Real.log C_const + (2 * (M : ℝ)) * Real.log ((q : ℝ) + 1) +
        (q : ℝ) * Real.log 2 + ((q * k : ℕ) : ℝ) * (hY + δ')) / ((q * k : ℕ) : ℝ) =
      Real.log C_const / ((q : ℝ) * (k : ℝ)) +
        (2 * (M : ℝ)) * Real.log ((q : ℝ) + 1) / ((q : ℝ) * (k : ℝ)) +
        Real.log 2 / (k : ℝ) + (hY + δ') := by
    have heq_qk : ((q * k : ℕ) : ℝ) = (q : ℝ) * (k : ℝ) := by push_cast; ring
    rw [heq_qk]
    field_simp [hq_pos.ne', hk_pos.ne']
  rw [hsplit_div] at hdiv_bound
  dsimp only [X₀, hY, ε₀, δ'] at hlog_C_term hlog_M_term hsym_le hdiv_bound ⊢
  linarith [hsym_le.trans hdiv_bound, hlog_C_term, hlog_M_term]

end Papers.arxiv_2610_03327
